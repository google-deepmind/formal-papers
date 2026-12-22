module

public import PaperLib.NumericalAnalysis.AnisotropicLagrange.Domain
public import PaperLib.NumericalAnalysis.AnisotropicLagrange.OneDim

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Two-Dimensional $\mathcal{Q}_k$ Interpolation, Inverse Inequalities, and Apel's Error Theorem

Two-dimensional tensor-product equispaced $\mathcal{Q}_k$ Lagrange basis and nodal interpolant on
axis-aligned rectangles `[ax, bx] × [ay, by_]`, directional $C^1$ stability and Ciarlet inverse
inequalities, and Apel's aspect-ratio-independent anisotropic $L^2$ and directional $H^1$
interpolation error estimates.

## Main declarations

* Tensor-product $\mathcal{Q}_k$ basis, interpolant, and polynomial space:
  `rectNode`, `rectBasis`, `lagrangeInterp2D`, `evalBivariatePoly`, `IsQkOn`,
  `lagrangeInterp2D_eq_iterated`, `lagrangeInterp2D_eq_iterated_swap`,
  `lagrangeInterp2D_eq_self_of_isQkOn`, `not_isQkOn_pow_succ`.
* Pointwise $L^\infty$, directional $C^1$ stability, and 2D Ciarlet inverse inequalities:
  `c1Deriv2DConst`, `abs_lagrangeInterp2D_le`, `abs_partialDerivX_lagrangeInterp2D_le_of_le`,
  `abs_partialDerivY_lagrangeInterp2D_le_of_le`, `l2NormSqOn_partialDerivX_le_of_isQkOn`,
  `l2NormSqOn_partialDerivY_le_of_isQkOn`, `l2NormSqOn_partialDerivX_le_linf_of_isQkOn`,
  `l2NormSqOn_partialDerivY_le_linf_of_isQkOn`.
* Apel's classical anisotropic $\mathcal{Q}_k$ error theorem:
  `apelL2Const`, `apelH1Const`, `l2NormSqOn_sub_lagrangeInterp2D_le_sum`,
  `l2NormSqOn_partialDerivX_sub_lagrangeInterp2D_le_sum`,
  `l2NormSqOn_partialDerivY_sub_lagrangeInterp2D_le_sum`, `l2NormOn_sub_lagrangeInterp2D_le_sum`,
  `l2NormOn_partialDerivX_sub_lagrangeInterp2D_le_sum`,
  `l2NormOn_partialDerivY_sub_lagrangeInterp2D_le_sum`, `anisotropic_interpolation_error`.

## References

* Jin Zhang, Yanhui Lv, *Finite element method for singularly perturbed problems with two
  parameters on a Bakhvalov-type mesh in 2D*, arXiv:2011.12718 (2020) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace FiniteElement.AnisotropicLagrange

open MeasureTheory Set
open scoped ContDiff

/-! ### 1. Two-Dimensional $\mathcal{Q}_k$ Basis, Interpolant, and Polynomial Space -/

section TensorLagrange2D

/-- Physical tensor-product Lagrange node `(localNode k ax bx s, localNode k ay by_ t)`. -/
noncomputable def rectNode (k : ℕ) (ax bx ay by_ : ℝ) (s t : Fin (k + 1)) : ℝ × ℝ :=
  (localNode k ax bx s, localNode k ay by_ t)

theorem rectNode_def (k : ℕ) (ax bx ay by_ : ℝ) (s t : Fin (k + 1)) :
    rectNode k ax bx ay by_ s t = (localNode k ax bx s, localNode k ay by_ t) := rfl

/-- Tensor-product degree-$k$ Lagrange basis function on `[ax, bx] × [ay, by_]`. -/
noncomputable def rectBasis (k : ℕ) (ax bx ay by_ : ℝ) (s t : Fin (k + 1)) (p : ℝ × ℝ) : ℝ :=
  scaledBasis k ax bx s p.1 * scaledBasis k ay by_ t p.2

theorem rectBasis_def (k : ℕ) (ax bx ay by_ : ℝ) (s t : Fin (k + 1)) (p : ℝ × ℝ) :
    rectBasis k ax bx ay by_ s t p =
      scaledBasis k ax bx s p.1 * scaledBasis k ay by_ t p.2 := rfl

/-- Two-dimensional $\mathcal{Q}_k$ nodal Lagrange interpolant on `[ax, bx] × [ay, by_]`. -/
noncomputable def lagrangeInterp2D (k : ℕ) (ax bx ay by_ : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ s : Fin (k + 1), ∑ t : Fin (k + 1),
    v (rectNode k ax bx ay by_ s t) * rectBasis k ax bx ay by_ s t p

theorem lagrangeInterp2D_def (k : ℕ) (ax bx ay by_ : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ v p = ∑ s : Fin (k + 1), ∑ t : Fin (k + 1),
      v (rectNode k ax bx ay by_ s t) * rectBasis k ax bx ay by_ s t p := rfl

/-- Evaluation of a bivariate polynomial `∑ m, ∑ n, c m n * x ^ m * y ^ n`. -/
def evalBivariatePoly {k : ℕ} (c : Fin (k + 1) → Fin (k + 1) → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ m : Fin (k + 1), ∑ n : Fin (k + 1), c m n * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ)

theorem evalBivariatePoly_def {k : ℕ} (c : Fin (k + 1) → Fin (k + 1) → ℝ) (p : ℝ × ℝ) :
    evalBivariatePoly c p =
      ∑ m : Fin (k + 1), ∑ n : Fin (k + 1), c m n * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ) := rfl

/-- Membership of `v` in $\mathcal{Q}_k$ restricted to `s`. -/
def IsQkOn (k : ℕ) (s : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ) : Prop :=
  ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ, ∀ p ∈ s, v p = evalBivariatePoly c p

theorem isQkOn_def (k : ℕ) (s : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ) :
    IsQkOn k s v ↔ ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ, ∀ p ∈ s, v p = evalBivariatePoly c p :=
  Iff.rfl

@[simp, grind =] theorem isQkOn_iff {k : ℕ} {s : Set (ℝ × ℝ)} {v : ℝ × ℝ → ℝ} :
    IsQkOn k s v ↔ ∃ c : Fin (k + 1) → Fin (k + 1) → ℝ, ∀ p ∈ s, v p = evalBivariatePoly c p :=
  Iff.rfl

@[simp, grind =] theorem rectNode_swap (k : ℕ) (ax bx ay by_ : ℝ) (s t : Fin (k + 1)) :
    (rectNode k ax bx ay by_ s t).swap = rectNode k ay by_ ax bx t s := rfl

@[simp, grind =] theorem rectBasis_comp_swap (k : ℕ) (ax bx ay by_ : ℝ) (s t : Fin (k + 1))
    (p : ℝ × ℝ) : rectBasis k ax bx ay by_ s t p.swap = rectBasis k ay by_ ax bx t s p := by
  simp [rectBasis_def, mul_comm]

theorem sum_rectBasis_eq_one (k : ℕ) (ax bx ay by_ : ℝ) (p : ℝ × ℝ) :
    ∑ s : Fin (k + 1), ∑ t : Fin (k + 1), rectBasis k ax bx ay by_ s t p = 1 := by
  simp only [rectBasis_def, ← Finset.mul_sum, sum_scaledBasis_eq_one, mul_one]

/-- Smoothness (`ContDiff ℝ n`) of `rectBasis k ax bx ay by_ s t`. -/
theorem contDiff_rectBasis {n : WithTop ℕ∞} (k : ℕ) (ax bx ay by_ : ℝ) (s t : Fin (k + 1)) :
    ContDiff ℝ n (rectBasis k ax bx ay by_ s t) :=
  ((contDiff_scaledBasis k ax bx s).comp contDiff_fst).mul
    ((contDiff_scaledBasis k ay by_ t).comp contDiff_snd)

/-- Smoothness (`ContDiff ℝ n`) of `lagrangeInterp2D k ax bx ay by_ v`. -/
theorem contDiff_lagrangeInterp2D {n : WithTop ℕ∞} (k : ℕ) (ax bx ay by_ : ℝ) (v : ℝ × ℝ → ℝ) :
    ContDiff ℝ n (lagrangeInterp2D k ax bx ay by_ v) :=
  ContDiff.sum fun s _ ↦ ContDiff.sum fun t _ ↦
    contDiff_const.mul (contDiff_rectBasis k ax bx ay by_ s t)

@[simp, grind =] theorem partialDerivX_rectBasis (k : ℕ) (ax bx ay by_ : ℝ)
    (s t : Fin (k + 1)) (p : ℝ × ℝ) : partialDerivX (rectBasis k ax bx ay by_ s t) p =
      deriv (scaledBasis k ax bx s) p.1 * scaledBasis k ay by_ t p.2 := by
  rw [partialDerivX_def]
  change deriv (fun x ↦ scaledBasis k ax bx s x * scaledBasis k ay by_ t p.2) p.1 = _
  rw [deriv_mul_const_field]

@[simp, grind =] theorem partialDerivY_rectBasis (k : ℕ) (ax bx ay by_ : ℝ)
    (s t : Fin (k + 1)) (p : ℝ × ℝ) : partialDerivY (rectBasis k ax bx ay by_ s t) p =
      scaledBasis k ax bx s p.1 * deriv (scaledBasis k ay by_ t) p.2 := by
  rw [partialDerivY_def]
  change deriv (fun y ↦ scaledBasis k ax bx s p.1 * scaledBasis k ay by_ t y) p.2 = _
  rw [deriv_const_mul_field]

/-- Additivity of `lagrangeInterp2D` in the interpolated function. -/
theorem lagrangeInterp2D_add (k : ℕ) (ax bx ay by_ : ℝ) (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ (fun q ↦ u q + v q) p =
      lagrangeInterp2D k ax bx ay by_ u p + lagrangeInterp2D k ax bx ay by_ v p := by
  simp only [lagrangeInterp2D_def, add_mul, Finset.sum_add_distrib]

/-- Subtraction linearity of `lagrangeInterp2D` in the interpolated function. -/
theorem lagrangeInterp2D_sub (k : ℕ) (ax bx ay by_ : ℝ) (u v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ (fun q ↦ u q - v q) p =
      lagrangeInterp2D k ax bx ay by_ u p - lagrangeInterp2D k ax bx ay by_ v p := by
  simp only [lagrangeInterp2D_def, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `lagrangeInterp2D` in the interpolated function. -/
theorem lagrangeInterp2D_const_mul (k : ℕ) (ax bx ay by_ c : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ (fun q ↦ c * v q) p =
      c * lagrangeInterp2D k ax bx ay by_ v p := by
  simp only [lagrangeInterp2D_def, mul_assoc, ← Finset.mul_sum]

/-- `lagrangeInterp2D` reproduces constant functions identically on `ℝ × ℝ`. -/
@[simp] theorem lagrangeInterp2D_const (k : ℕ) (ax bx ay by_ c : ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ (fun _ ↦ c) p = c := by
  rw [lagrangeInterp2D_def]
  have h1 : ∀ s : Fin (k + 1), (∑ t : Fin (k + 1), c * rectBasis k ax bx ay by_ s t p) =
      c * ∑ t : Fin (k + 1), rectBasis k ax bx ay by_ s t p := fun s ↦ by rw [Finset.mul_sum]
  simp_rw [h1]; rw [← Finset.mul_sum, sum_rectBasis_eq_one, mul_one]

/-- `lagrangeInterp2D` maps the zero function to `0`. -/
theorem lagrangeInterp2D_zero (k : ℕ) (ax bx ay by_ : ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ (fun _ ↦ 0) p = 0 := lagrangeInterp2D_const k ax bx ay by_ 0 p

@[simp, grind =] theorem lagrangeInterp2D_comp_swap (k : ℕ) (ax bx ay by_ : ℝ)
    (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : lagrangeInterp2D k ax bx ay by_ (v ∘ Prod.swap) p =
      lagrangeInterp2D k ay by_ ax bx v p.swap := by
  rw [lagrangeInterp2D_def, lagrangeInterp2D_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    rw [Function.comp_apply, rectNode_swap, rectBasis_comp_swap]

/-- Factorization of `lagrangeInterp2D` on separable products `q ↦ f q.1 * g q.2`. -/
theorem lagrangeInterp2D_mul_prod (k : ℕ) (ax bx ay by_ : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ (fun q ↦ f q.1 * g q.2) p =
      lagrangeInterp1D k ax bx f p.1 * lagrangeInterp1D k ay by_ g p.2 := by
  simp only [lagrangeInterp2D_def, lagrangeInterp1D_def, rectNode_def, rectBasis_def]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Iterated 1D factorization: outer `x`-interpolation of inner `y`-interpolation. -/
theorem lagrangeInterp2D_eq_iterated (k : ℕ) (ax bx ay by_ : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ v p = lagrangeInterp1D k ax bx
      (fun x ↦ lagrangeInterp1D k ay by_ (fun y ↦ v (x, y)) p.2) p.1 := by
  simp only [lagrangeInterp2D_def, lagrangeInterp1D_def, rectNode_def, rectBasis_def,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Iterated 1D factorization: outer `y`-interpolation of inner `x`-interpolation. -/
theorem lagrangeInterp2D_eq_iterated_swap (k : ℕ) (ax bx ay by_ : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ v p = lagrangeInterp1D k ay by_
      (fun y ↦ lagrangeInterp1D k ax bx (fun x ↦ v (x, y)) p.1) p.2 := by
  rw [lagrangeInterp2D_def, Finset.sum_comm]
  simp only [lagrangeInterp1D_def, rectNode_def, rectBasis_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every tensor-product node belongs to `rectSet ax bx ay by_` when `ax ≤ bx`, `ay ≤ by_`. -/
theorem rectNode_mem_rectSet (k : ℕ) {ax bx ay by_ : ℝ} (hx : ax ≤ bx) (hy : ay ≤ by_)
    (s t : Fin (k + 1)) : rectNode k ax bx ay by_ s t ∈ rectSet ax bx ay by_ := by
  have hs := localNode_mem_Icc k hx s; have ht := localNode_mem_Icc k hy t
  rw [rectNode_def, mem_rectSet_iff]; exact ⟨hs.1, hs.2, ht.1, ht.2⟩

@[simp, grind =] theorem rectBasis_eval_rectNode (k : ℕ) {ax bx ay by_ : ℝ} (hx : ax ≠ bx)
    (hy : ay ≠ by_) (s t s' t' : Fin (k + 1)) :
    rectBasis k ax bx ay by_ s t (rectNode k ax bx ay by_ s' t') =
      if s = s' ∧ t = t' then 1 else 0 := by
  rw [rectBasis_def, rectNode_def, scaledBasis_eval_localNode k hx,
    scaledBasis_eval_localNode k hy]
  split_ifs with h1 h2 h2 <;> simp_all

@[simp, grind =] theorem lagrangeInterp2D_eval_rectNode (k : ℕ) {ax bx ay by_ : ℝ}
    (hx : ax ≠ bx) (hy : ay ≠ by_) (v : ℝ × ℝ → ℝ) (s t : Fin (k + 1)) :
    lagrangeInterp2D k ax bx ay by_ v (rectNode k ax bx ay by_ s t) =
      v (rectNode k ax bx ay by_ s t) := by
  rw [lagrangeInterp2D_eq_iterated, rectNode_def,
    lagrangeInterp1D_eval_localNode k hx _ s, lagrangeInterp1D_eval_localNode k hy _ t]

/-- Congruence of `lagrangeInterp2D` when two functions agree on `rectSet ax bx ay by_`. -/
theorem lagrangeInterp2D_congr (k : ℕ) {ax bx ay by_ : ℝ} (hx : ax ≤ bx) (hy : ay ≤ by_)
    {u v : ℝ × ℝ → ℝ} (hEq : Set.EqOn u v (rectSet ax bx ay by_)) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ u p = lagrangeInterp2D k ax bx ay by_ v p := by
  rw [lagrangeInterp2D_def, lagrangeInterp2D_def]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
    by rw [hEq (rectNode_mem_rectSet k hx hy s t)]

@[simp, grind =] theorem lagrangeInterp2D_evalBivariatePoly (k : ℕ) {ax bx ay by_ : ℝ}
    (hx : ax ≠ bx) (hy : ay ≠ by_) (c : Fin (k + 1) → Fin (k + 1) → ℝ) (p : ℝ × ℝ) :
    lagrangeInterp2D k ax bx ay by_ (evalBivariatePoly c) p = evalBivariatePoly c p := by
  have h1 : ∀ n : Fin (k + 1), Polynomial.X ^ (n : ℕ) ∈ Polynomial.degreeLE ℝ k := fun n ↦
    Polynomial.mem_degreeLE.mpr <| (Polynomial.degree_X_pow_le (n : ℕ)).trans
      (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt))
  have hsum : ∀ (S : Finset (Fin (k + 1))) (F : Fin (k + 1) → ℝ × ℝ → ℝ),
      lagrangeInterp2D k ax bx ay by_ (fun q ↦ ∑ m ∈ S, F m q) p =
        ∑ m ∈ S, lagrangeInterp2D k ax bx ay by_ (F m) p := by
    intro S F; induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, lagrangeInterp2D_add, ih]
  rw [show (evalBivariatePoly c : ℝ × ℝ → ℝ) = fun q ↦
    ∑ m : Fin (k + 1), ∑ n : Fin (k + 1), c m n * (q.1 ^ (m : ℕ) * q.2 ^ (n : ℕ)) by
      ext q; simp only [evalBivariatePoly_def, mul_assoc], hsum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hsum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [lagrangeInterp2D_const_mul,
    lagrangeInterp2D_mul_prod k ax bx ay by_ (fun x ↦ x ^ (m : ℕ)) (fun y ↦ y ^ (n : ℕ)) p]
  have hm := lagrangeInterp1D_eval_poly k hx (Polynomial.X ^ (m : ℕ)) (h1 m) p.1
  have hn := lagrangeInterp1D_eval_poly k hy (Polynomial.X ^ (n : ℕ)) (h1 n) p.2
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hm hn; rw [hm, hn]

/-- Reproduction of functions in `IsQkOn k (rectSet ax bx ay by_)` (`ax < bx`, `ay < by_`). -/
theorem lagrangeInterp2D_eq_self_of_isQkOn (k : ℕ) {ax bx ay by_ : ℝ} (hx : ax < bx)
    (hy : ay < by_) {v : ℝ × ℝ → ℝ} (hv : IsQkOn k (rectSet ax bx ay by_) v)
    {p : ℝ × ℝ} (hp : p ∈ rectSet ax bx ay by_) :
    lagrangeInterp2D k ax bx ay by_ v p = v p := by
  rcases hv with ⟨c, hc⟩
  rw [lagrangeInterp2D_congr k hx.le hy.le hc p,
    lagrangeInterp2D_evalBivariatePoly k hx.ne hy.ne c p, hc p hp]

private lemma refBasis_eq_evalBivariate (k : ℕ) (ax bx : ℝ) (s : Fin (k + 1)) :
    ∃ a : Fin (k + 1) → ℝ, ∀ x : ℝ, scaledBasis k ax bx s x =
      ∑ m : Fin (k + 1), a m * x ^ (m : ℕ) := by
  let P : Polynomial ℝ := (Lagrange.basis Finset.univ (refNode k) s).comp
    (Polynomial.C (-ax / (bx - ax)) + Polynomial.X * Polynomial.C ((bx - ax)⁻¹))
  have hdeg0 : (Lagrange.basis Finset.univ (refNode k) s).degree ≤ k := by
    rw [Lagrange.degree_basis (injective_refNode k).injOn (Finset.mem_univ s)]; simp
  have hlin : (Polynomial.C (-ax / (bx - ax)) + Polynomial.X * Polynomial.C (bx - ax)⁻¹).natDegree ≤
      1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hP_deg : P.natDegree ≤ k := Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul (Polynomial.natDegree_le_of_degree_le hdeg0) hlin).trans (by simp))
  refine ⟨fun m ↦ P.coeff (m : ℕ), fun x ↦ ?_⟩
  have hEval : P.eval x = scaledBasis k ax bx s x := by
    simp only [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, scaledBasis_def, refBasis_def, refBasisPoly_def]
    congr 1; ring
  rw [← hEval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg),
    ← Fin.sum_univ_eq_sum_range (fun i ↦ P.coeff i * x ^ i)]

/-- For any `v`, `lagrangeInterp2D k ax bx ay by_ v` lies in `IsQkOn k s` on any set `s`. -/
theorem isQkOn_lagrangeInterp2D (k : ℕ) (ax bx ay by_ : ℝ) (v : ℝ × ℝ → ℝ)
    (s : Set (ℝ × ℝ)) : IsQkOn k s (lagrangeInterp2D k ax bx ay by_ v) := by
  choose ax_c hax_c using fun i : Fin (k + 1) ↦ refBasis_eq_evalBivariate k ax bx i
  choose ay_c hay_c using fun j : Fin (k + 1) ↦ refBasis_eq_evalBivariate k ay by_ j
  refine ⟨fun m n ↦ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      v (rectNode k ax bx ay by_ i j) * ax_c i m * ay_c j n, fun p _ ↦ ?_⟩
  rw [lagrangeInterp2D_def, evalBivariatePoly_def]; simp_rw [rectBasis_def, hax_c, hay_c]
  have hleft : ∀ i j : Fin (k + 1), v (rectNode k ax bx ay by_ i j) *
        ((∑ m : Fin (k + 1), ax_c i m * p.1 ^ (m : ℕ)) *
         (∑ n : Fin (k + 1), ay_c j n * p.2 ^ (n : ℕ))) =
      ∑ m : Fin (k + 1), ∑ n : Fin (k + 1), v (rectNode k ax bx ay by_ i j) *
        ax_c i m * ay_c j n * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ) := fun i j ↦ by
    rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hright : ∀ m n : Fin (k + 1), (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        v (rectNode k ax bx ay by_ i j) * ax_c i m * ay_c j n) * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), v (rectNode k ax bx ay by_ i j) *
        ax_c i m * ay_c j n * p.1 ^ (m : ℕ) * p.2 ^ (n : ℕ) := fun m n ↦ by simp [Finset.sum_mul]
  simp_rw [hleft, hright]
  exact ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
    ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))

section IsQkOnClosure
theorem isQkOn_zero (k : ℕ) (s : Set (ℝ × ℝ)) : IsQkOn k s 0 :=
  ⟨0, fun p _ ↦ by simp [evalBivariatePoly_def]⟩

theorem isQkOn_add {k : ℕ} {s : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (hu : IsQkOn k s u) (hv : IsQkOn k s v) : IsQkOn k s (u + v) := by
  rcases hu with ⟨c₁, hc₁⟩; rcases hv with ⟨c₂, hc₂⟩
  exact ⟨fun m n ↦ c₁ m n + c₂ m n, fun p hp ↦ by
    simp only [Pi.add_apply, hc₁ p hp, hc₂ p hp, evalBivariatePoly_def, add_mul,
      Finset.sum_add_distrib]⟩

theorem isQkOn_sub {k : ℕ} {s : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (hu : IsQkOn k s u) (hv : IsQkOn k s v) : IsQkOn k s (u - v) := by
  rcases hu with ⟨c₁, hc₁⟩; rcases hv with ⟨c₂, hc₂⟩
  exact ⟨fun m n ↦ c₁ m n - c₂ m n, fun p hp ↦ by
    simp only [Pi.sub_apply, hc₁ p hp, hc₂ p hp, evalBivariatePoly_def, sub_mul,
      Finset.sum_sub_distrib]⟩

theorem isQkOn_neg {k : ℕ} {s : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} (hu : IsQkOn k s u) :
    IsQkOn k s (-u) := by
  rcases hu with ⟨c, hc⟩; exact ⟨fun m n ↦ -c m n, fun p hp ↦ by
    simp only [Pi.neg_apply, hc p hp, evalBivariatePoly_def, neg_mul, Finset.sum_neg_distrib]⟩

theorem isQkOn_const_mul {k : ℕ} {s : Set (ℝ × ℝ)} (a : ℝ) {u : ℝ × ℝ → ℝ}
    (hu : IsQkOn k s u) : IsQkOn k s (fun p ↦ a * u p) := by
  rcases hu with ⟨c, hc⟩; exact ⟨fun m n ↦ a * c m n, fun p hp ↦ by
    simp only [hc p hp, evalBivariatePoly_def, mul_assoc, ← Finset.mul_sum]⟩

theorem isQkOn_mono {k : ℕ} {s t : Set (ℝ × ℝ)} (hst : s ⊆ t) {u : ℝ × ℝ → ℝ}
    (hu : IsQkOn k t u) : IsQkOn k s u := by
  rcases hu with ⟨c, hc⟩; exact ⟨c, fun p hp ↦ hc p (hst hp)⟩

theorem isQkOn_congr {k : ℕ} {s : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (huv : Set.EqOn u v s) (hu : IsQkOn k s u) : IsQkOn k s v := by
  rcases hu with ⟨c, hc⟩; exact ⟨c, fun p hp ↦ (huv hp).symm.trans (hc p hp)⟩

theorem isQkOn_comp_swap {k : ℕ} {s : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} (hu : IsQkOn k s u) :
    IsQkOn k (Prod.swap ⁻¹' s) (u ∘ Prod.swap) := by
  rcases hu with ⟨c, hc⟩; refine ⟨fun m n ↦ c n m, fun p hp ↦ ?_⟩
  rw [Function.comp_apply, hc p.swap hp, evalBivariatePoly_def, evalBivariatePoly_def,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]; ring
end IsQkOnClosure

/-- Non-tautology witness: `(x, y) ↦ x ^ (k + 1)` is not in `IsQkOn k (rectSet ax bx ay by_)`
whenever `ax < bx` and `ay < by_`. -/
theorem not_isQkOn_pow_succ (k : ℕ) {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_) :
    ¬ IsQkOn k (rectSet ax bx ay by_) (fun p ↦ p.1 ^ (k + 1)) := by
  rintro ⟨c, hc⟩
  let Q : Polynomial ℝ := ∑ m : Fin (k + 1),
    Polynomial.C (∑ n : Fin (k + 1), c m n * ay ^ (n : ℕ)) * Polynomial.X ^ (m : ℕ)
  let P : Polynomial ℝ := Polynomial.X ^ (k + 1) - Q
  have hdeg_sum : Q.natDegree ≤ k := Polynomial.natDegree_sum_le_of_forall_le
    (Finset.univ : Finset (Fin (k + 1))) (fun m ↦ Polynomial.C (∑ n : Fin (k + 1),
      c m n * ay ^ (n : ℕ)) * Polynomial.X ^ (m : ℕ)) fun m _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ m.isLt)
  have hP_ne : P ≠ 0 := by
    intro h0; have hcoeff := congrArg (fun R : Polynomial ℝ ↦ R.coeff (k + 1)) h0
    have hsum0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_sum.trans_lt (Nat.lt_succ_self k))
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, hsum0, sub_zero,
      Polynomial.coeff_zero, one_ne_zero] at hcoeff
  have hdegP : P.natDegree ≤ k + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hdeg_sum.trans (Nat.le_succ k)))
  have hroots : ∀ x ∈ Set.Icc ax bx, P.IsRoot x := fun x hx_mem ↦ by
    have hval := hc (x, ay) (mem_rectSet_iff.mpr ⟨hx_mem.1, hx_mem.2, le_rfl, hy.le⟩)
    simp only [evalBivariatePoly_def] at hval
    have hPval : P.eval x = x ^ (k + 1) - ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
        c m n * x ^ (m : ℕ) * ay ^ (n : ℕ) := by
      simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [Polynomial.IsRoot, hPval, hval, sub_self]
  let S : Finset ℝ := Finset.image (fun j : Fin (k + 2) ↦ ax + (j : ℝ) / (k + 1 : ℝ) * (bx - ax))
    Finset.univ
  have hinj : Function.Injective (fun j : Fin (k + 2) ↦
      ax + (j : ℝ) / (k + 1 : ℝ) * (bx - ax)) := fun i j hij ↦ by
    have h1 : (i : ℝ) / (k + 1 : ℝ) * (bx - ax) = (j : ℝ) / (k + 1 : ℝ) * (bx - ax) := by linarith
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ (by positivity)).mp
      ((mul_left_inj' (sub_pos.mpr hx).ne').mp h1)))
  have hS_sub : ∀ x ∈ S, x ∈ P.roots := fun x hxS ↦ by
    rw [Finset.mem_image] at hxS; rcases hxS with ⟨j, _, rfl⟩
    have hj0 : 0 ≤ (j : ℝ) / (k + 1 : ℝ) := by positivity
    have hj1 : (j : ℝ) / (k + 1 : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
    exact (Polynomial.mem_roots hP_ne).mpr (hroots _
      ⟨by nlinarith [sub_pos.mpr hx], by nlinarith [sub_pos.mpr hx]⟩)
  have hcard : P.roots.card ≤ k + 1 := (Polynomial.card_roots' P).trans hdegP
  have hle : k + 2 ≤ P.roots.card := by
    calc k + 2 = S.card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ P.roots.toFinset.card :=
          Finset.card_le_card fun x hxS ↦ Multiset.mem_toFinset.mpr (hS_sub x hxS)
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
  omega

end TensorLagrange2D

/-! ### 2. Pointwise $L^\infty$, Directional $C^1$ Stability, and 2D Ciarlet Inverse Bounds -/

section StabilityAndInverse2D

/-- Explicit positive $k$-only constant in the 2D directional $C^1$ derivative stability bound. -/
noncomputable def c1Deriv2DConst (k : ℕ) : ℝ :=
  (k + 1 : ℝ) ^ 2 * refBasisLinfConst k * refBasisDerivLinfConst k

theorem c1Deriv2DConst_def (k : ℕ) :
    c1Deriv2DConst k = (k + 1 : ℝ) ^ 2 * refBasisLinfConst k * refBasisDerivLinfConst k := rfl

theorem c1Deriv2DConst_pos (k : ℕ) : 0 < c1Deriv2DConst k := by
  rw [c1Deriv2DConst_def]; have h1 := refBasisLinfConst_pos k
  have h2 := refBasisDerivLinfConst_pos k; positivity

/-- Pointwise $L^\infty$ stability of `lagrangeInterp2D` from nodal bounds on
`rectSet ax bx ay by_`. -/
theorem abs_lagrangeInterp2D_le {k : ℕ} {ax bx ay by_ M : ℝ} (hx : ax < bx) (hy : ay < by_)
    {v : ℝ × ℝ → ℝ} (hv : ∀ s t : Fin (k + 1), |v (rectNode k ax bx ay by_ s t)| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ rectSet ax bx ay by_) :
    |lagrangeInterp2D k ax bx ay by_ v p| ≤
      (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 * M := by
  rw [mem_rectSet_iff] at hp; rw [lagrangeInterp2D_eq_iterated]
  have hrow : ∀ s : Fin (k + 1),
      |lagrangeInterp1D k ay by_ (fun y ↦ v (localNode k ax bx s, y)) p.2| ≤
        (k + 1 : ℝ) * refBasisLinfConst k * M := fun s ↦
    abs_lagrangeInterp1D_le hy (fun t ↦ hv s t) ⟨hp.2.2.1, hp.2.2.2⟩
  exact (abs_lagrangeInterp1D_le (k := k) hx (f := fun x ↦ lagrangeInterp1D k ay by_
    (fun y ↦ v (x, y)) p.2) (M := (k + 1 : ℝ) * refBasisLinfConst k * M)
    hrow ⟨hp.1, hp.2.1⟩).trans_eq (by ring)

private lemma partialDerivX_lagrangeInterp2D_eq_iterated_swap (k : ℕ) (ax bx ay by_ : ℝ)
    (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivX (lagrangeInterp2D k ax bx ay by_ v) p = ∑ t : Fin (k + 1),
      deriv (lagrangeInterp1D k ax bx (fun x ↦ v (x, localNode k ay by_ t))) p.1 *
        scaledBasis k ay by_ t p.2 := by
  have hfun : (fun x ↦ lagrangeInterp2D k ax bx ay by_ v (x, p.2)) = fun x ↦ ∑ t : Fin (k + 1),
      lagrangeInterp1D k ax bx (fun ξ ↦ v (ξ, localNode k ay by_ t)) x *
        scaledBasis k ay by_ t p.2 := by
    ext x; rw [lagrangeInterp2D_eq_iterated_swap, lagrangeInterp1D_def]
  rw [partialDerivX_def, hfun]
  exact (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (k + 1)))) fun t _ ↦
    (((contDiff_lagrangeInterp1D (n := (1 : ℕ)) k ax bx _).differentiable
      one_ne_zero p.1).hasDerivAt).mul_const (scaledBasis k ay by_ t p.2)).deriv

/-- **2D directional $C^1$ stability in $x$** on `rectSet ax bx ay by_`. -/
theorem abs_partialDerivX_lagrangeInterp2D_le_of_le (k : ℕ) {ax bx ay by_ M : ℝ}
    (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (1 : ℕ) v)
    (hM : ∀ q ∈ rectSet ax bx ay by_, |partialDerivX v q| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ rectSet ax bx ay by_) :
    |partialDerivX (lagrangeInterp2D k ax bx ay by_ v) p| ≤ c1Deriv2DConst k * M := by
  rw [mem_rectSet_iff] at hp; rw [partialDerivX_lagrangeInterp2D_eq_iterated_swap]
  calc |∑ t : Fin (k + 1),
        deriv (lagrangeInterp1D k ax bx (fun x ↦ v (x, localNode k ay by_ t))) p.1 *
          scaledBasis k ay by_ t p.2|
      ≤ ∑ t : Fin (k + 1),
          |deriv (lagrangeInterp1D k ax bx (fun x ↦ v (x, localNode k ay by_ t))) p.1 *
            scaledBasis k ay by_ t p.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin (k + 1),
          ((k + 1 : ℝ) * refBasisDerivLinfConst k * M) * refBasisLinfConst k := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hyt := localNode_mem_Icc k hy.le t
        have hM_slice : ∀ x ∈ Set.Icc ax bx,
            |deriv (fun ξ ↦ v (ξ, localNode k ay by_ t)) x| ≤ M := fun x hx_mem ↦
          hM (x, localNode k ay by_ t) (mem_rectSet_iff.mpr ⟨hx_mem.1, hx_mem.2, hyt.1, hyt.2⟩)
        rw [abs_mul]
        exact mul_le_mul (abs_deriv_lagrangeInterp1D_le_of_deriv_le k hx
            (hv.comp (contDiff_id.prodMk contDiff_const)) hM_slice ⟨hp.1, hp.2.1⟩)
          (abs_scaledBasis_le hy t ⟨hp.2.2.1, hp.2.2.2⟩) (abs_nonneg _) (mul_nonneg (mul_nonneg
            (Nat.cast_add_one_pos k).le (refBasisDerivLinfConst_pos k).le)
            ((abs_nonneg _).trans (hM_slice ax (Set.left_mem_Icc.mpr hx.le))))
    _ = c1Deriv2DConst k * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          c1Deriv2DConst_def]; push_cast; ring

/-- **2D directional $C^1$ stability in $y$** on `rectSet ax bx ay by_`. -/
theorem abs_partialDerivY_lagrangeInterp2D_le_of_le (k : ℕ) {ax bx ay by_ M : ℝ}
    (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (1 : ℕ) v)
    (hM : ∀ q ∈ rectSet ax bx ay by_, |partialDerivY v q| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ rectSet ax bx ay by_) :
    |partialDerivY (lagrangeInterp2D k ax bx ay by_ v) p| ≤ c1Deriv2DConst k * M := by
  have hv_swap : ContDiff ℝ (1 : ℕ) (v ∘ Prod.swap) :=
    hv.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hM_swap : ∀ q ∈ rectSet ay by_ ax bx, |partialDerivX (v ∘ Prod.swap) q| ≤ M := by
    intro q hq; rw [partialDerivX_comp_swap]; rw [mem_rectSet_iff] at hq
    exact hM q.swap (mem_rectSet_iff.mpr ⟨hq.2.2.1, hq.2.2.2, hq.1, hq.2.1⟩)
  have hp_swap : p.swap ∈ rectSet ay by_ ax bx := by
    rw [mem_rectSet_iff] at hp ⊢; exact ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩
  have hswap_eq : partialDerivY (lagrangeInterp2D k ax bx ay by_ v) p =
      partialDerivX (lagrangeInterp2D k ay by_ ax bx (v ∘ Prod.swap)) p.swap := by
    have hfun : lagrangeInterp2D k ay by_ ax bx (v ∘ Prod.swap) =
        (lagrangeInterp2D k ax bx ay by_ v) ∘ Prod.swap :=
      funext (lagrangeInterp2D_comp_swap k ay by_ ax bx v)
    rw [hfun, partialDerivX_comp_swap]; rfl
  rw [hswap_eq]; exact abs_partialDerivX_lagrangeInterp2D_le_of_le k hy hx hv_swap hM_swap hp_swap

/-- Squared $L^2$ directional $C^1$ stability bound in $x$ for `lagrangeInterp2D`. -/
theorem l2NormSqOn_partialDerivX_lagrangeInterp2D_le_of_deriv_le (k : ℕ) {ax bx ay by_ M : ℝ}
    (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (1 : ℕ) v)
    (hM : ∀ q ∈ rectSet ax bx ay by_, |partialDerivX v q| ≤ M) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivX (lagrangeInterp2D k ax bx ay by_ v)) ≤
      (c1Deriv2DConst k) ^ 2 * M ^ 2 * (bx - ax) * (by_ - ay) :=
  (l2NormSqOn_rectSet_le_of_forall_abs_le hx.le hy.le
    fun _ hp ↦ abs_partialDerivX_lagrangeInterp2D_le_of_le k hx hy hv hM hp).trans_eq (by ring)

/-- Squared $L^2$ directional $C^1$ stability bound in $y$ for `lagrangeInterp2D`. -/
theorem l2NormSqOn_partialDerivY_lagrangeInterp2D_le_of_deriv_le (k : ℕ) {ax bx ay by_ M : ℝ}
    (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ (1 : ℕ) v)
    (hM : ∀ q ∈ rectSet ax bx ay by_, |partialDerivY v q| ≤ M) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivY (lagrangeInterp2D k ax bx ay by_ v)) ≤
      (c1Deriv2DConst k) ^ 2 * M ^ 2 * (bx - ax) * (by_ - ay) :=
  (l2NormSqOn_rectSet_le_of_forall_abs_le hx.le hy.le
    fun _ hp ↦ abs_partialDerivY_lagrangeInterp2D_le_of_le k hx hy hv hM hp).trans_eq (by ring)

private lemma l2NormSqOn_rectSet_sepProd (ax bx ay by_ : ℝ) (hx : ax ≤ bx) (hy : ay ≤ by_)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    l2NormSqOn (rectSet ax bx ay by_) (fun p ↦ f p.1 * g p.2) =
      l2NormSq1D ax bx f * l2NormSq1D ay by_ g := by
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ (f p.1 * g p.2) ^ 2) (rectSet ax bx ay by_) :=
    (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).pow 2).continuousOn
      |>.integrableOn_compact (isCompact_rectSet ax bx ay by_)
  rw [l2NormSqOn_def, setIntegral_rectSet_eq_iterated hx hy hint]
  simp only [mul_pow, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    l2NormSq1D_def]

/-- Squared $L^2$ bound for `rectBasis` on `rectSet ax bx ay by_`. -/
theorem l2NormSqOn_rectBasis_le {k : ℕ} {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_)
    (s t : Fin (k + 1)) : l2NormSqOn (rectSet ax bx ay by_) (rectBasis k ax bx ay by_ s t) ≤
      (refBasisLinfConst k) ^ 4 * (bx - ax) * (by_ - ay) := by
  change l2NormSqOn (rectSet ax bx ay by_)
    (fun p ↦ scaledBasis k ax bx s p.1 * scaledBasis k ay by_ t p.2) ≤ _
  rw [l2NormSqOn_rectSet_sepProd ax bx ay by_ hx.le hy.le
    (contDiff_scaledBasis (n := 0) k ax bx s).continuous
    (contDiff_scaledBasis (n := 0) k ay by_ t).continuous]
  exact (mul_le_mul (l2NormSq1D_scaledBasis_le hx s) (l2NormSq1D_scaledBasis_le hy t)
    (l2NormSq1D_nonneg hy.le _)
    (mul_nonneg (sq_nonneg _) (sub_pos.mpr hx).le)).trans_eq (by ring)

/-- Squared $L^2$ bound for `partialDerivX (rectBasis ...)` on `rectSet ax bx ay by_`. -/
theorem l2NormSqOn_partialDerivX_rectBasis_le {k : ℕ} {ax bx ay by_ : ℝ} (hx : ax < bx)
    (hy : ay < by_) (s t : Fin (k + 1)) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivX (rectBasis k ax bx ay by_ s t)) ≤
      (refBasisDerivLinfConst k) ^ 2 * (refBasisLinfConst k) ^ 2 * (bx - ax)⁻¹ * (by_ - ay) := by
  rw [funext (partialDerivX_rectBasis k ax bx ay by_ s t),
    l2NormSqOn_rectSet_sepProd ax bx ay by_ hx.le hy.le
      ((contDiff_scaledBasis (n := (1 : ℕ)) k ax bx s).continuous_deriv le_rfl)
      (contDiff_scaledBasis (n := 0) k ay by_ t).continuous]
  exact (mul_le_mul (l2NormSq1D_deriv_scaledBasis_le hx s) (l2NormSq1D_scaledBasis_le hy t)
    (l2NormSq1D_nonneg hy.le _)
    (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hx).le))).trans_eq (by ring)

/-- Squared $L^2$ bound for `partialDerivY (rectBasis ...)` on `rectSet ax bx ay by_`. -/
theorem l2NormSqOn_partialDerivY_rectBasis_le {k : ℕ} {ax bx ay by_ : ℝ} (hx : ax < bx)
    (hy : ay < by_) (s t : Fin (k + 1)) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivY (rectBasis k ax bx ay by_ s t)) ≤
      (refBasisLinfConst k) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * (bx - ax) * (by_ - ay)⁻¹ := by
  rw [funext (partialDerivY_rectBasis k ax bx ay by_ s t),
    l2NormSqOn_rectSet_sepProd ax bx ay by_ hx.le hy.le
      (contDiff_scaledBasis (n := 0) k ax bx s).continuous
      ((contDiff_scaledBasis (n := (1 : ℕ)) k ay by_ t).continuous_deriv le_rfl)]
  exact (mul_le_mul (l2NormSq1D_scaledBasis_le hx s) (l2NormSq1D_deriv_scaledBasis_le hy t)
    (l2NormSq1D_nonneg hy.le _)
    (mul_nonneg (sq_nonneg _) (sub_pos.mpr hx).le)).trans_eq (by ring)

private lemma lagrangeInterp1D_slice_lagrangeInterp2D (k : ℕ) {ax bx ay by_ : ℝ} (hx : ax ≠ bx)
    (v : ℝ × ℝ → ℝ) (y : ℝ) :
    (fun x ↦ lagrangeInterp1D k ax bx (fun ξ ↦ lagrangeInterp2D k ax bx ay by_ v (ξ, y)) x) =
      fun x ↦ lagrangeInterp2D k ax bx ay by_ v (x, y) := by
  ext x; rw [lagrangeInterp1D_def]
  simp_rw [lagrangeInterp2D_eq_iterated_swap, lagrangeInterp1D_def]
  have hinner : ∀ s : Fin (k + 1), (∑ t : Fin (k + 1),
        (∑ s' : Fin (k + 1), v (localNode k ax bx s', localNode k ay by_ t) *
          scaledBasis k ax bx s' (localNode k ax bx s)) * scaledBasis k ay by_ t y) =
      ∑ t : Fin (k + 1), v (localNode k ax bx s, localNode k ay by_ t) *
        scaledBasis k ay by_ t y := fun s ↦
    Finset.sum_congr rfl fun t _ ↦ by simp [scaledBasis_eval_localNode k hx]
  simp_rw [hinner, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma intervalIntegrable_l2NormSq1D_of_continuous {ax bx ay by_ : ℝ}
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    IntervalIntegrable (fun y ↦ l2NormSq1D ax bx (fun x ↦ F (x, y))) volume ay by_ := by
  have hcont_fn : Continuous (Function.uncurry fun y x ↦ F (x, y) ^ 2) :=
    (hF.comp (continuous_snd.prodMk continuous_fst)).pow 2
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y x ↦ F (x, y) ^ 2) hcont_fn ax bx).intervalIntegrable ay by_

private lemma setIntegral_le_of_slice_x {ax bx ay by_ C : ℝ} (hx : ax ≤ bx) (hy : ay ≤ by_)
    {F G : ℝ × ℝ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hslice : ∀ y ∈ Set.Icc ay by_,
      l2NormSq1D ax bx (fun x ↦ F (x, y)) ≤ C * l2NormSq1D ax bx (fun x ↦ G (x, y))) :
    l2NormSqOn (rectSet ax bx ay by_) F ≤ C * l2NormSqOn (rectSet ax bx ay by_) G := by
  have hFi : IntegrableOn (fun p ↦ F p ^ 2) (rectSet ax bx ay by_) :=
    (hF.pow 2).continuousOn.integrableOn_compact (isCompact_rectSet ax bx ay by_)
  have hGi : IntegrableOn (fun p ↦ G p ^ 2) (rectSet ax bx ay by_) :=
    (hG.pow 2).continuousOn.integrableOn_compact (isCompact_rectSet ax bx ay by_)
  rw [l2NormSqOn_def, l2NormSqOn_def, setIntegral_rectSet_eq_iterated_swap hx hy hFi,
    setIntegral_rectSet_eq_iterated_swap hx hy hGi, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hy (intervalIntegrable_l2NormSq1D_of_continuous hF)
    ((intervalIntegrable_l2NormSq1D_of_continuous hG).const_mul _) hslice

/-- Aspect-ratio-independent 2D Ciarlet $H^1$–$L^2$ inverse inequality in $x$. -/
theorem l2NormSqOn_partialDerivX_lagrangeInterp2D_le_l2NormSqOn (k : ℕ) {ax bx ay by_ : ℝ}
    (hx : ax < bx) (hy : ay < by_) (v : ℝ × ℝ → ℝ) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivX (lagrangeInterp2D k ax bx ay by_ v)) ≤
      ciarletInv1DConst k * (bx - ax)⁻¹ ^ 2 *
        l2NormSqOn (rectSet ax bx ay by_) (lagrangeInterp2D k ax bx ay by_ v) :=
  setIntegral_le_of_slice_x hx.le hy.le
    (contDiff_partialDerivX (m := 0) (contDiff_lagrangeInterp2D k ax bx ay by_ v)).continuous
    (contDiff_lagrangeInterp2D (n := 0) k ax bx ay by_ v).continuous fun y _ ↦ by
      have h1d := l2NormSq1D_deriv_lagrangeInterp1D_le_l2NormSq1D k hx
        (fun x ↦ lagrangeInterp2D k ax bx ay by_ v (x, y))
      have hEq : lagrangeInterp1D k ax bx (fun x ↦ lagrangeInterp2D k ax bx ay by_ v (x, y)) =
          fun x ↦ lagrangeInterp2D k ax bx ay by_ v (x, y) :=
        lagrangeInterp1D_slice_lagrangeInterp2D k (ay := ay) (by_ := by_) hx.ne v y
      rw [hEq] at h1d; exact h1d

/-- Aspect-ratio-independent 2D Ciarlet $H^1$–$L^2$ inverse inequality in $x$ for `IsQkOn`. -/
theorem l2NormSqOn_partialDerivX_le_of_isQkOn (k : ℕ) {ax bx ay by_ : ℝ} (hx : ax < bx)
    (hy : ay < by_) {v : ℝ × ℝ → ℝ} (hv : IsQkOn k (rectSet ax bx ay by_) v) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivX v) ≤
      ciarletInv1DConst k * (bx - ax)⁻¹ ^ 2 * l2NormSqOn (rectSet ax bx ay by_) v := by
  let w := lagrangeInterp2D k ax bx ay by_ v
  have hEq : Set.EqOn w v (rectSet ax bx ay by_) := fun _ hp ↦
    lagrangeInterp2D_eq_self_of_isQkOn k hx hy hv hp
  have hdx_eq : l2NormSqOn (rectSet ax bx ay by_) (partialDerivX v) =
      l2NormSqOn (rectSet ax bx ay by_) (partialDerivX w) := by
    rw [l2NormSqOn_congr_set (rectSet_ae_eq_openRectSet ax bx ay by_),
      l2NormSqOn_congr (measurableSet_openRectSet ax bx ay by_)
        (fun _ hp ↦ partialDerivX_eq_of_hasC1ExtensionOn hEq.symm hp),
      ← l2NormSqOn_congr_set (rectSet_ae_eq_openRectSet ax bx ay by_)]
  rw [hdx_eq, ← l2NormSqOn_congr (measurableSet_rectSet ax bx ay by_) hEq]
  exact l2NormSqOn_partialDerivX_lagrangeInterp2D_le_l2NormSqOn k hx hy v

/-- Aspect-ratio-independent 2D Ciarlet $H^1$–$L^2$ inverse inequality in $y$. -/
theorem l2NormSqOn_partialDerivY_lagrangeInterp2D_le_l2NormSqOn (k : ℕ) {ax bx ay by_ : ℝ}
    (hx : ax < bx) (hy : ay < by_) (v : ℝ × ℝ → ℝ) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivY (lagrangeInterp2D k ax bx ay by_ v)) ≤
      ciarletInv1DConst k * (by_ - ay)⁻¹ ^ 2 *
        l2NormSqOn (rectSet ax bx ay by_) (lagrangeInterp2D k ax bx ay by_ v) := by
  have hfun : lagrangeInterp2D k ay by_ ax bx (v ∘ Prod.swap) =
      lagrangeInterp2D k ax bx ay by_ v ∘ Prod.swap :=
    funext (lagrangeInterp2D_comp_swap k ay by_ ax bx v)
  have hl2 : l2NormSqOn (rectSet ax bx ay by_) (lagrangeInterp2D k ax bx ay by_ v) =
      l2NormSqOn (rectSet ay by_ ax bx) (lagrangeInterp2D k ay by_ ax bx (v ∘ Prod.swap)) := by
    rw [hfun, ← preimage_swap_rectSet ax bx ay by_, l2NormSqOn_comp_swap]
  have hdy : l2NormSqOn (rectSet ax bx ay by_)
        (partialDerivY (lagrangeInterp2D k ax bx ay by_ v)) =
      l2NormSqOn (rectSet ay by_ ax bx)
        (partialDerivX (lagrangeInterp2D k ay by_ ax bx (v ∘ Prod.swap))) := by
    rw [← preimage_swap_rectSet ax bx ay by_, ← l2NormSqOn_comp_swap (rectSet ax bx ay by_)
      (partialDerivY (lagrangeInterp2D k ax bx ay by_ v))]
    congr 1; ext q; rw [hfun, partialDerivX_comp_swap, Function.comp_apply]
  rw [hdy, hl2]
  exact l2NormSqOn_partialDerivX_lagrangeInterp2D_le_l2NormSqOn k hy hx (v ∘ Prod.swap)

/-- Aspect-ratio-independent 2D Ciarlet $H^1$–$L^2$ inverse inequality in $y$ for `IsQkOn`. -/
theorem l2NormSqOn_partialDerivY_le_of_isQkOn (k : ℕ) {ax bx ay by_ : ℝ} (hx : ax < bx)
    (hy : ay < by_) {v : ℝ × ℝ → ℝ} (hv : IsQkOn k (rectSet ax bx ay by_) v) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivY v) ≤
      ciarletInv1DConst k * (by_ - ay)⁻¹ ^ 2 * l2NormSqOn (rectSet ax bx ay by_) v := by
  have hv_swap : IsQkOn k (rectSet ay by_ ax bx) (v ∘ Prod.swap) := by
    simpa [preimage_swap_rectSet] using isQkOn_comp_swap hv
  have hl2 : l2NormSqOn (rectSet ax bx ay by_) v =
      l2NormSqOn (rectSet ay by_ ax bx) (v ∘ Prod.swap) := by
    rw [← preimage_swap_rectSet ax bx ay by_, l2NormSqOn_comp_swap]
  have hdy : l2NormSqOn (rectSet ax bx ay by_) (partialDerivY v) =
      l2NormSqOn (rectSet ay by_ ax bx) (partialDerivX (v ∘ Prod.swap)) := by
    rw [← preimage_swap_rectSet ax bx ay by_, ← l2NormSqOn_comp_swap (rectSet ax bx ay by_)
      (partialDerivY v)]; congr 1
  rw [hdy, hl2]; exact l2NormSqOn_partialDerivX_le_of_isQkOn k hy hx hv_swap

/-- 2D Ciarlet $L^\infty$-to-$H^1$ inverse inequality in $x$ for `IsQkOn`. -/
theorem l2NormSqOn_partialDerivX_le_linf_of_isQkOn (k : ℕ) {ax bx ay by_ M : ℝ}
    (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ} (hv : IsQkOn k (rectSet ax bx ay by_) v)
    (hM : ∀ p ∈ rectSet ax bx ay by_, |v p| ≤ M) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivX v) ≤
      ciarletInv1DConst k * (bx - ax)⁻¹ * (by_ - ay) * M ^ 2 := by
  have hba : 0 < bx - ax := sub_pos.mpr hx
  calc l2NormSqOn (rectSet ax bx ay by_) (partialDerivX v)
      ≤ ciarletInv1DConst k * (bx - ax)⁻¹ ^ 2 * ((bx - ax) * (by_ - ay) * M ^ 2) :=
        (l2NormSqOn_partialDerivX_le_of_isQkOn k hx hy hv).trans (mul_le_mul_of_nonneg_left
          (l2NormSqOn_rectSet_le_of_forall_abs_le hx.le hy.le hM)
          (mul_nonneg (ciarletInv1DConst_pos k).le (sq_nonneg _)))
    _ = ciarletInv1DConst k * (bx - ax)⁻¹ * (by_ - ay) * M ^ 2 := by field_simp [hba.ne']

/-- 2D Ciarlet $L^\infty$-to-$H^1$ inverse inequality in $y$ for `IsQkOn`. -/
theorem l2NormSqOn_partialDerivY_le_linf_of_isQkOn (k : ℕ) {ax bx ay by_ M : ℝ}
    (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ} (hv : IsQkOn k (rectSet ax bx ay by_) v)
    (hM : ∀ p ∈ rectSet ax bx ay by_, |v p| ≤ M) :
    l2NormSqOn (rectSet ax bx ay by_) (partialDerivY v) ≤
      ciarletInv1DConst k * (bx - ax) * (by_ - ay)⁻¹ * M ^ 2 := by
  have hby : 0 < by_ - ay := sub_pos.mpr hy
  calc l2NormSqOn (rectSet ax bx ay by_) (partialDerivY v)
      ≤ ciarletInv1DConst k * (by_ - ay)⁻¹ ^ 2 * ((bx - ax) * (by_ - ay) * M ^ 2) :=
        (l2NormSqOn_partialDerivY_le_of_isQkOn k hx hy hv).trans (mul_le_mul_of_nonneg_left
          (l2NormSqOn_rectSet_le_of_forall_abs_le hx.le hy.le hM)
          (mul_nonneg (ciarletInv1DConst_pos k).le (sq_nonneg _)))
    _ = ciarletInv1DConst k * (bx - ax) * (by_ - ay)⁻¹ * M ^ 2 := by field_simp [hby.ne']

end StabilityAndInverse2D

/-! ### 3. Apel's Classical Anisotropic $\mathcal{Q}_k$ Interpolation Error Theorem -/

section ApelError2D

/-- Explicit positive $k$-only constant in Apel's anisotropic $L^2$-squared error estimate. -/
noncomputable def apelL2Const (k : ℕ) : ℝ :=
  max (2 * lagrangeL2Const1D k)
    (4 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 * lagrangeL2Const1D k)

theorem apelL2Const_def (k : ℕ) :
    apelL2Const k = max (2 * lagrangeL2Const1D k)
      (4 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 * lagrangeL2Const1D k) := rfl

theorem apelL2Const_pos (k : ℕ) : 0 < apelL2Const k := by
  rw [apelL2Const_def]; have h1 := lagrangeL2Const1D_pos k; exact lt_max_of_lt_left (by positivity)

/-- Explicit positive $k$-only constant in Apel's anisotropic directional $H^1$-squared estimate. -/
noncomputable def apelH1Const (k : ℕ) : ℝ :=
  max (2 * lagrangeH1Const1D k)
    (2 * (k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * lagrangeL2Const1D k)

theorem apelH1Const_def (k : ℕ) :
    apelH1Const k = max (2 * lagrangeH1Const1D k)
      (2 * (k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * lagrangeL2Const1D k) := rfl

theorem apelH1Const_pos (k : ℕ) : 0 < apelH1Const k := by
  rw [apelH1Const_def]; have h1 := lagrangeH1Const1D_pos k; exact lt_max_of_lt_left (by positivity)

private lemma contDiff_lagrangeInterp1D_x {n : WithTop ℕ∞} (k : ℕ) (ax bx : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ lagrangeInterp1D k ax bx (fun x ↦ f (x, p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ lagrangeInterp1D k ax bx (fun x ↦ f (x, p.2)) p.1) =
    fun p ↦ ∑ s : Fin (k + 1), f (localNode k ax bx s, p.2) * scaledBasis k ax bx s p.1 by
      ext p; rw [lagrangeInterp1D_def]]
  exact ContDiff.sum fun s _ ↦ (hf.comp (contDiff_const.prodMk contDiff_snd)).mul
    ((contDiff_scaledBasis k ax bx s).comp contDiff_fst)

private lemma contDiff_lagrangeInterp1D_y {n : WithTop ℕ∞} (k : ℕ) (ay by_ : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ lagrangeInterp1D k ay by_ (fun y ↦ f (p.1, y)) p.2) := by
  have h := (contDiff_lagrangeInterp1D_x k ay by_
    (hf.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff)).comp
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  exact h

private lemma iteratedPartialDeriv_eq_iteratedDeriv_fst (m : ℕ) {u : ℝ × ℝ → ℝ} (y : ℝ) :
    (fun x ↦ iteratedPartialDeriv m 0 u (x, y)) = iteratedDeriv m (fun x ↦ u (x, y)) := by
  ext x; rw [iteratedPartialDeriv_def]; simp

private lemma iteratedPartialDeriv_zero_succ_eq_iteratedDeriv (k : ℕ) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((1 + k : ℕ) : WithTop ℕ∞) u) :
    iteratedPartialDeriv 0 k (partialDerivX u) = iteratedPartialDeriv 1 k u := by
  ext p
  have hdx_cd : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (partialDerivX u) := contDiff_partialDerivX
    ((by congr 1; omega : ((1 + k : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞)) ▸ hu)
  have h1 : iteratedPartialDeriv 0 k (partialDerivX u) p =
      iteratedPartialDeriv k 0 (partialDerivY (u ∘ Prod.swap)) p.swap := by
    have hsw := iteratedPartialDeriv_comp_swap (i := k) (j := 0) (u := partialDerivX u)
      (by simpa using hdx_cd) p.swap
    have hfun : (partialDerivX u ∘ Prod.swap) = partialDerivY (u ∘ Prod.swap) := by ext q; simp
    rw [hfun] at hsw; simpa using hsw.symm
  have hcomm : ∀ (n : ℕ) (w : ℝ × ℝ → ℝ),
      iteratedPartialDeriv n 0 (partialDerivY w) = iteratedPartialDeriv n 1 w := fun n w ↦ by
    induction n with
    | zero => ext q; simp
    | succ n ihn =>
      ext q; rw [iteratedPartialDeriv_succ_left n 0, ihn, ← iteratedPartialDeriv_succ_left n 1]
  have h3 : iteratedPartialDeriv k 1 (u ∘ Prod.swap) p.swap = iteratedPartialDeriv 1 k u p := by
    have hcd_k1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u :=
      (by congr 1; omega : ((1 + k : ℕ) : WithTop ℕ∞) = ((k + 1 : ℕ) : WithTop ℕ∞)) ▸ hu
    simpa using iteratedPartialDeriv_comp_swap (i := k) (j := 1) hcd_k1 p.swap
  exact h1.trans ((congrFun (hcomm k (u ∘ Prod.swap)) p.swap).trans h3)

private lemma partialDerivX_lagrangeInterp1D_y (k : ℕ) (ay by_ : ℝ) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ (1 : ℕ) v) (p : ℝ × ℝ) :
    partialDerivX (fun q ↦ lagrangeInterp1D k ay by_ (fun y ↦ v (q.1, y)) q.2) p =
      lagrangeInterp1D k ay by_ (fun y ↦ partialDerivX v (p.1, y)) p.2 := by
  have hfun : (fun x ↦ lagrangeInterp1D k ay by_ (fun y ↦ v (x, y)) p.2) =
      fun x ↦ ∑ t : Fin (k + 1), v (x, localNode k ay by_ t) * scaledBasis k ay by_ t p.2 := by
    ext x; rw [lagrangeInterp1D_def]
  rw [partialDerivX_def, hfun]
  have hd : HasDerivAt (fun x ↦ ∑ t : Fin (k + 1),
        v (x, localNode k ay by_ t) * scaledBasis k ay by_ t p.2)
      (∑ t : Fin (k + 1),
        partialDerivX v (p.1, localNode k ay by_ t) * scaledBasis k ay by_ t p.2) p.1 :=
    HasDerivAt.fun_sum fun t _ ↦ (((hv.comp (contDiff_id.prodMk contDiff_const)).differentiable
      one_ne_zero p.1).hasDerivAt).mul_const _
  rw [hd.deriv, lagrangeInterp1D_def]

private lemma l2NormSqOn_sub_lagrangeInterp1D_x_le {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmk : m ≤ k + 1) {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (rectSet ax bx ay by_)
        (fun p ↦ v p - lagrangeInterp1D k ax bx (fun x ↦ v (x, p.2)) p.1) ≤
      lagrangeL2Const1D k * (bx - ax) ^ (2 * m) *
        l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv m 0 v) :=
  setIntegral_le_of_slice_x hx.le hy.le (hv.sub (contDiff_lagrangeInterp1D_x k ax bx hv)).continuous
    (contDiff_iteratedPartialDeriv (m := 0) (i := m) (j := 0) (by simpa using hv)).continuous
    fun y _ ↦ by
      have hv_y : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun x : ℝ ↦ v (x, y)) :=
        hv.comp (contDiff_id.prodMk contDiff_const)
      have h1d := l2NormSq1D_sub_lagrangeInterp1D_le hk hm hmk hx hv_y
      rwa [← iteratedPartialDeriv_eq_iteratedDeriv_fst m y] at h1d

private lemma l2NormSqOn_sub_lagrangeInterp1D_y_le {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmk : m ≤ k + 1) {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (rectSet ax bx ay by_)
        (fun p ↦ v p - lagrangeInterp1D k ay by_ (fun y ↦ v (p.1, y)) p.2) ≤
      lagrangeL2Const1D k * (by_ - ay) ^ (2 * m) *
        l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv 0 m v) := by
  have hv_sw : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (v ∘ Prod.swap) :=
    hv.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hle := l2NormSqOn_sub_lagrangeInterp1D_x_le hk hm hmk hy hx hv_sw
  have hlhs : l2NormSqOn (rectSet ay by_ ax bx)
        (fun p ↦ (v ∘ Prod.swap) p -
          lagrangeInterp1D k ay by_ (fun y ↦ (v ∘ Prod.swap) (y, p.2)) p.1) =
      l2NormSqOn (rectSet ax bx ay by_)
        (fun p ↦ v p - lagrangeInterp1D k ay by_ (fun y ↦ v (p.1, y)) p.2) := by
    rw [← preimage_swap_rectSet ax bx ay by_]
    exact l2NormSqOn_comp_swap (rectSet ax bx ay by_)
      (fun p ↦ v p - lagrangeInterp1D k ay by_ (fun y ↦ v (p.1, y)) p.2)
  have hrhs : l2NormSqOn (rectSet ay by_ ax bx) (iteratedPartialDeriv m 0 (v ∘ Prod.swap)) =
      l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv 0 m v) := by
    rw [← preimage_swap_rectSet ax bx ay by_,
      ← l2NormSqOn_comp_swap (rectSet ax bx ay by_) (iteratedPartialDeriv 0 m v),
      show iteratedPartialDeriv m 0 (v ∘ Prod.swap) = iteratedPartialDeriv 0 m v ∘ Prod.swap from
        funext fun q ↦ iteratedPartialDeriv_comp_swap (by simpa using hv) q]
  rwa [hlhs, hrhs] at hle

private lemma l2NormSqOn_sub_lagrangeInterp1D_y_derivX_le {k : ℕ} (hk : 1 ≤ k)
    {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (rectSet ax bx ay by_)
        (partialDerivX (fun q ↦ v q - lagrangeInterp1D k ay by_ (fun y ↦ v (q.1, y)) q.2)) ≤
      lagrangeL2Const1D k * (by_ - ay) ^ (2 * k) *
        l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv 1 k v) := by
  have hv1 : ContDiff ℝ (1 : ℕ) v := hv.of_le (Nat.cast_le.mpr (by omega))
  have hIy_cd : ContDiff ℝ (1 : ℕ) (fun q : ℝ × ℝ ↦
      lagrangeInterp1D k ay by_ (fun y ↦ v (q.1, y)) q.2) :=
    contDiff_lagrangeInterp1D_y k ay by_ hv1
  have hEq : partialDerivX (fun q ↦ v q - lagrangeInterp1D k ay by_ (fun y ↦ v (q.1, y)) q.2) =
      fun q ↦ partialDerivX v q -
        lagrangeInterp1D k ay by_ (fun y ↦ partialDerivX v (q.1, y)) q.2 := by
    ext q; let u2 : ℝ × ℝ → ℝ := fun r ↦ lagrangeInterp1D k ay by_ (fun y ↦ v (r.1, y)) r.2
    have hsub := partialDerivX_sub (u := v) (v := u2)
      ((hv1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero q.1)
      ((hIy_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero q.1)
    change partialDerivX (v - u2) q = _; rw [hsub, partialDerivX_lagrangeInterp1D_y k ay by_ hv1 q]
  rw [hEq]
  have hle := l2NormSqOn_sub_lagrangeInterp1D_y_le hk hk (Nat.le_succ k) hx hy
    (contDiff_partialDerivX hv)
  rwa [iteratedPartialDeriv_zero_succ_eq_iteratedDeriv k
    ((by congr 1; omega :
      ((k + 1 : ℕ) : WithTop ℕ∞) = ((1 + k : ℕ) : WithTop ℕ∞)) ▸ hv)] at hle

private lemma l2NormSqOn_partialDerivX_sub_lagrangeInterp1D_x_le {k m : ℕ} (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hmk : m ≤ k + 1) {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (rectSet ax bx ay by_)
        (partialDerivX (fun p ↦ v p - lagrangeInterp1D k ax bx (fun x ↦ v (x, p.2)) p.1)) ≤
      lagrangeH1Const1D k * (bx - ax) ^ (2 * (m - 1)) *
        l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv m 0 v) := by
  have hv1 : ContDiff ℝ (1 : ℕ) v := hv.of_le (Nat.cast_le.mpr hm)
  exact setIntegral_le_of_slice_x hx.le hy.le
    (contDiff_partialDerivX (m := 0) (hv1.sub (contDiff_lagrangeInterp1D_x k ax bx hv1))).continuous
    (contDiff_iteratedPartialDeriv (m := 0) (i := m) (j := 0) (by simpa using hv)).continuous
    fun y _ ↦ by
      have hv_y : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun x : ℝ ↦ v (x, y)) :=
        hv.comp (contDiff_id.prodMk contDiff_const)
      have h1d := l2NormSq1D_deriv_sub_lagrangeInterp1D_le hk hm hmk hx hv_y
      rwa [← iteratedPartialDeriv_eq_iteratedDeriv_fst m y] at h1d

private lemma l2NormSqOn_lagrangeInterp1D_x_slice_le {k : ℕ} {ax bx : ℝ} (hx : ax < bx)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g) :
    l2NormSq1D ax bx (lagrangeInterp1D k ax bx g) ≤
      2 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 *
        (l2NormSq1D ax bx g + (bx - ax) ^ 2 * l2NormSq1D ax bx (deriv g)) := by
  have hba : 0 < bx - ax := sub_pos.mpr hx
  let Msq : ℝ := 2 * (bx - ax)⁻¹ * l2NormSq1D ax bx g +
    2 * (bx - ax) * l2NormSq1D ax bx (deriv g)
  have hMsq0 : 0 ≤ Msq := add_nonneg
    (mul_nonneg (mul_nonneg two_pos.le (inv_nonneg.mpr hba.le)) (l2NormSq1D_nonneg hx.le _))
    (mul_nonneg (mul_nonneg two_pos.le hba.le) (l2NormSq1D_nonneg hx.le _))
  have hnode : ∀ s : Fin (k + 1), |g (localNode k ax bx s)| ≤ Real.sqrt Msq := fun s ↦ by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (sq_abs_le_l2NormSq1D_add_deriv hx hg (localNode_mem_Icc k hx.le s))
  calc l2NormSq1D ax bx (lagrangeInterp1D k ax bx g)
      ≤ ((k + 1 : ℝ) * refBasisLinfConst k * Real.sqrt Msq) ^ 2 * (bx - ax) :=
        l2NormSq1D_le_of_forall_abs_le hx.le (fun _ hm ↦ abs_lagrangeInterp1D_le hx hnode hm)
    _ = 2 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 *
          (l2NormSq1D ax bx g + (bx - ax) ^ 2 * l2NormSq1D ax bx (deriv g)) := by
        rw [mul_pow, Real.sq_sqrt hMsq0]; dsimp [Msq]; field_simp [hba.ne']

private lemma l2NormSqOn_lagrangeInterp1D_x_le {k : ℕ} {ax bx ay by_ : ℝ} (hx : ax < bx)
    (hy : ay < by_) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g) :
    l2NormSqOn (rectSet ax bx ay by_)
        (fun p ↦ lagrangeInterp1D k ax bx (fun x ↦ g (x, p.2)) p.1) ≤
      2 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 *
        (l2NormSqOn (rectSet ax bx ay by_) g +
          (bx - ax) ^ 2 * l2NormSqOn (rectSet ax bx ay by_) (partialDerivX g)) := by
  let Ig : ℝ × ℝ → ℝ := fun p ↦ lagrangeInterp1D k ax bx (fun x ↦ g (x, p.2)) p.1
  have hIg_cont : Continuous Ig := (contDiff_lagrangeInterp1D_x k ax bx hg).continuous
  have hdx_cont : Continuous (partialDerivX g) := (contDiff_partialDerivX (m := 0) hg).continuous
  have hIg_int : IntegrableOn (fun p ↦ Ig p ^ 2) (rectSet ax bx ay by_) :=
    (hIg_cont.pow 2).continuousOn.integrableOn_compact (isCompact_rectSet ax bx ay by_)
  have hg_int : IntegrableOn (fun p ↦ g p ^ 2) (rectSet ax bx ay by_) :=
    (hg.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_rectSet ax bx ay by_)
  have hdx_int : IntegrableOn (fun p ↦ partialDerivX g p ^ 2) (rectSet ax bx ay by_) :=
    (hdx_cont.pow 2).continuousOn.integrableOn_compact (isCompact_rectSet ax bx ay by_)
  have hlhs : l2NormSqOn (rectSet ax bx ay by_) Ig =
      ∫ y in ay..by_, l2NormSq1D ax bx (fun x ↦ Ig (x, y)) := by
    rw [l2NormSqOn_def, setIntegral_rectSet_eq_iterated_swap hx.le hy.le hIg_int]; rfl
  have hrhs1 : l2NormSqOn (rectSet ax bx ay by_) g =
      ∫ y in ay..by_, l2NormSq1D ax bx (fun x ↦ g (x, y)) := by
    rw [l2NormSqOn_def, setIntegral_rectSet_eq_iterated_swap hx.le hy.le hg_int]; rfl
  have hrhs2 : l2NormSqOn (rectSet ax bx ay by_) (partialDerivX g) =
      ∫ y in ay..by_, l2NormSq1D ax bx (fun x ↦ partialDerivX g (x, y)) := by
    rw [l2NormSqOn_def, setIntegral_rectSet_eq_iterated_swap hx.le hy.le hdx_int]; rfl
  have hint_g := intervalIntegrable_l2NormSq1D_of_continuous (ax := ax) (bx := bx) (ay := ay)
    (by_ := by_) hg.continuous
  have hint_dx := intervalIntegrable_l2NormSq1D_of_continuous (ax := ax) (bx := bx) (ay := ay)
    (by_ := by_) hdx_cont
  have hrhs_eq : 2 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 *
        (l2NormSqOn (rectSet ax bx ay by_) g +
          (bx - ax) ^ 2 * l2NormSqOn (rectSet ax bx ay by_) (partialDerivX g)) =
      ∫ y in ay..by_, 2 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 *
        (l2NormSq1D ax bx (fun x ↦ g (x, y)) +
          (bx - ax) ^ 2 * l2NormSq1D ax bx (fun x ↦ partialDerivX g (x, y))) := by
    rw [hrhs1, hrhs2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_g
      (hint_dx.const_mul _), ← intervalIntegral.integral_const_mul]
  change l2NormSqOn (rectSet ax bx ay by_) Ig ≤ _; rw [hlhs, hrhs_eq]
  refine intervalIntegral.integral_mono_on hy.le
    (intervalIntegrable_l2NormSq1D_of_continuous hIg_cont)
    ((hint_g.add (hint_dx.const_mul _)).const_mul _) fun y _ ↦ ?_
  have hg_y : ContDiff ℝ (1 : ℕ) (fun x : ℝ ↦ g (x, y)) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have hslice := l2NormSqOn_lagrangeInterp1D_x_slice_le (k := k) hx hg_y
  have hdx_eq : deriv (fun x : ℝ ↦ g (x, y)) = fun x : ℝ ↦ partialDerivX g (x, y) := by
    ext x; rw [partialDerivX_def]
  change l2NormSq1D ax bx (lagrangeInterp1D k ax bx (fun x ↦ g (x, y))) ≤ _
  rw [← hdx_eq]; exact hslice

private lemma sq_integral_abs_le_length_mul_l2 {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) : (∫ x in a..b, |f x|) ^ 2 ≤ (b - a) * l2NormSq1D a b f := by
  have hba : 0 < b - a := sub_pos.mpr hab; set I : ℝ := ∫ x in a..b, |f x|
  have hnonneg : 0 ≤ ∫ x in a..b, (|f x| - I / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have habs_int : IntervalIntegrable (fun x ↦ |f x|) volume a b := hf.abs.intervalIntegrable a b
  have hsq_int : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable a b
  rw [show (fun x ↦ (|f x| - I / (b - a)) ^ 2) =
      fun x ↦ (f x ^ 2 - 2 * (I / (b - a)) * |f x|) + (I / (b - a)) ^ 2 by
        ext x; have := sq_abs (f x); ring_nf; linarith,
    intervalIntegral.integral_add (hsq_int.sub (habs_int.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hsq_int (habs_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  rw [show (b - a) * (I / (b - a)) ^ 2 = I ^ 2 / (b - a) by field_simp [hba.ne'],
    show 2 * (I / (b - a)) * I = 2 * (I ^ 2 / (b - a)) by ring, ← l2NormSq1D_def] at hnonneg
  exact ((div_le_iff₀ hba).mp (by linarith)).trans_eq (mul_comm _ _)

private lemma l2NormSqOn_partialDerivX_lagrangeInterp1D_x_slice_le {k : ℕ} {ax bx : ℝ}
    (hx : ax < bx) {g : ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g) :
    l2NormSq1D ax bx (deriv (lagrangeInterp1D k ax bx g)) ≤
      (k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * l2NormSq1D ax bx (deriv g) := by
  have hba : 0 < bx - ax := sub_pos.mpr hx
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  let h : ℝ → ℝ := fun x ↦ g x - g ax
  have hh_eq : deriv (lagrangeInterp1D k ax bx g) = deriv (lagrangeInterp1D k ax bx h) := by
    rw [show lagrangeInterp1D k ax bx g = fun x ↦ lagrangeInterp1D k ax bx h x + g ax by
      ext x; simp [h, lagrangeInterp1D_sub]]
    ext x; rw [deriv_add_const]
  have hh_node : ∀ s : Fin (k + 1), h (localNode k ax bx s) ^ 2 ≤
      (bx - ax) * l2NormSq1D ax bx (deriv g) := fun s ↦ by
    have hmem := localNode_mem_Icc k hx.le s
    have habs : |h (localNode k ax bx s)| ≤ ∫ ξ in ax..bx, |deriv g ξ| := by
      have hftc : h (localNode k ax bx s) = ∫ ξ in ax..localNode k ax bx s, deriv g ξ :=
        (intervalIntegral.integral_deriv_eq_sub (fun ξ _ ↦ hg.differentiable one_ne_zero ξ)
          (hdg_cont.intervalIntegrable ax (localNode k ax bx s))).symm
      rw [hftc]
      exact (intervalIntegral.abs_integral_le_integral_abs hmem.1).trans
        (intervalIntegral.integral_mono_interval le_rfl hmem.1 hmem.2
          (ae_of_all _ fun _ ↦ abs_nonneg _) (hdg_cont.abs.intervalIntegrable ax bx))
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
      (sq_integral_abs_le_length_mul_l2 hx hdg_cont)
  have hderiv_sum : ∀ x : ℝ, deriv (lagrangeInterp1D k ax bx h) x =
      ∑ s : Fin (k + 1), h (localNode k ax bx s) * deriv (scaledBasis k ax bx s) x := fun x ↦
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (k + 1)))) fun s _ ↦
      (((contDiff_scaledBasis (n := (1 : ℕ)) k ax bx s).differentiable
        one_ne_zero x).hasDerivAt).const_mul (h (localNode k ax bx s))).deriv
  have hint_sum : ∀ s ∈ (Finset.univ : Finset (Fin (k + 1))), IntervalIntegrable
      (fun x ↦ (h (localNode k ax bx s) * deriv (scaledBasis k ax bx s) x) ^ 2) volume ax bx :=
    fun s _ ↦ ((((contDiff_scaledBasis (n := (1 : ℕ)) k ax bx s).continuous_deriv
      le_rfl).const_mul _).pow 2).intervalIntegrable ax bx
  rw [hh_eq, funext hderiv_sum]
  calc l2NormSq1D ax bx (fun x ↦ ∑ s : Fin (k + 1),
        h (localNode k ax bx s) * deriv (scaledBasis k ax bx s) x)
      ≤ (k + 1 : ℝ) * ∑ s : Fin (k + 1),
          l2NormSq1D ax bx (fun x ↦ h (localNode k ax bx s) * deriv (scaledBasis k ax bx s) x) := by
        simpa using l2NormSq1D_sum_le Finset.univ hx.le hint_sum
    _ ≤ (k + 1 : ℝ) * ∑ s : Fin (k + 1),
          ((bx - ax) * l2NormSq1D ax bx (deriv g)) *
            ((refBasisDerivLinfConst k) ^ 2 * (bx - ax)⁻¹) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
        rw [l2NormSq1D_const_mul]
        exact mul_le_mul (hh_node s) (l2NormSq1D_deriv_scaledBasis_le hx s)
          (l2NormSq1D_nonneg hx.le _) (mul_nonneg hba.le (l2NormSq1D_nonneg hx.le _))
    _ = (k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * l2NormSq1D ax bx (deriv g) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hba.ne']

private lemma l2NormSqOn_partialDerivX_lagrangeInterp1D_x_le {k : ℕ} {ax bx ay by_ : ℝ}
    (hx : ax < bx) (hy : ay < by_) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (1 : ℕ) g) :
    l2NormSqOn (rectSet ax bx ay by_)
        (partialDerivX (fun p ↦ lagrangeInterp1D k ax bx (fun x ↦ g (x, p.2)) p.1)) ≤
      (k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 *
        l2NormSqOn (rectSet ax bx ay by_) (partialDerivX g) :=
  setIntegral_le_of_slice_x hx.le hy.le
    (contDiff_partialDerivX (m := 0) (contDiff_lagrangeInterp1D_x k ax bx hg)).continuous
    (contDiff_partialDerivX (m := 0) hg).continuous fun y _ ↦ by
      have hg_y : ContDiff ℝ (1 : ℕ) (fun x : ℝ ↦ g (x, y)) :=
        hg.comp (contDiff_id.prodMk contDiff_const)
      have hslice := l2NormSqOn_partialDerivX_lagrangeInterp1D_x_slice_le (k := k) hx hg_y
      have hdx_eq : deriv (fun x : ℝ ↦ g (x, y)) = fun x : ℝ ↦ partialDerivX g (x, y) := by
        ext x; rw [partialDerivX_def]
      have hIg_eq : (fun x : ℝ ↦ partialDerivX
          (fun p ↦ lagrangeInterp1D k ax bx (fun ξ ↦ g (ξ, p.2)) p.1) (x, y)) =
          deriv (lagrangeInterp1D k ax bx fun x : ℝ ↦ g (x, y)) := by
        ext x; rw [partialDerivX_def]
      change l2NormSq1D ax bx (fun x ↦ partialDerivX
        (fun p ↦ lagrangeInterp1D k ax bx (fun ξ ↦ g (ξ, p.2)) p.1) (x, y)) ≤ _
      rw [hIg_eq, ← hdx_eq]; exact hslice

private lemma l2NormSqOn_add_le_of_continuous {D : Set (ℝ × ℝ)} (hDc : IsCompact D)
    {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    l2NormSqOn D (fun p ↦ u p + v p) ≤ 2 * l2NormSqOn D u + 2 * l2NormSqOn D v := by
  have hu2 : IntegrableOn (fun p ↦ u p ^ 2) D := (hu.pow 2).continuousOn.integrableOn_compact hDc
  have hv2 : IntegrableOn (fun p ↦ v p ^ 2) D := (hv.pow 2).continuousOn.integrableOn_compact hDc
  have huv2 : IntegrableOn (fun p ↦ (u p + v p) ^ 2) D :=
    ((hu.add hv).pow 2).continuousOn.integrableOn_compact hDc
  have h1 : l2NormSqOn D (fun p ↦ u p + v p) ≤ ∫ p in D, (2 * u p ^ 2 + 2 * v p ^ 2) :=
    setIntegral_mono_on huv2 ((hu2.const_mul 2).add (hv2.const_mul 2)) hDc.measurableSet
      fun p _ ↦ by nlinarith [sq_nonneg (u p - v p)]
  rwa [integral_add (hu2.const_mul 2) (hv2.const_mul 2), integral_const_mul,
    integral_const_mul] at h1

/-- **Apel's classical anisotropic $L^2$ interpolation error estimate** (`[Apel 1999, Thm. 2.7]`).
-/
theorem l2NormSqOn_sub_lagrangeInterp2D_le_sum {k : ℕ} (hk : 1 ≤ k) {ax bx ay by_ : ℝ}
    (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (rectSet ax bx ay by_) (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p) ≤
      apelL2Const k * ∑ i ∈ Finset.range (k + 2),
        (bx - ax) ^ (2 * (k + 1 - i)) * (by_ - ay) ^ (2 * i) *
          l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k + 1 - i) i v) := by
  let D := rectSet ax bx ay by_
  let g : ℝ × ℝ → ℝ := fun p ↦ v p - lagrangeInterp1D k ay by_ (fun y ↦ v (p.1, y)) p.2
  have hv1 : ContDiff ℝ (1 : ℕ) v := hv.of_le (Nat.cast_le.mpr (by omega))
  have hg_cd : ContDiff ℝ (1 : ℕ) g := hv1.sub (contDiff_lagrangeInterp1D_y k ay by_ hv1)
  let Ix_err : ℝ × ℝ → ℝ := fun p ↦ v p - lagrangeInterp1D k ax bx (fun x ↦ v (x, p.2)) p.1
  let Ix_g : ℝ × ℝ → ℝ := fun p ↦ lagrangeInterp1D k ax bx (fun x ↦ g (x, p.2)) p.1
  have hyoung : l2NormSqOn D (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p) ≤
      2 * l2NormSqOn D Ix_err + 2 * l2NormSqOn D Ix_g := by
    rw [show (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p) = fun p ↦ Ix_err p + Ix_g p by
      ext p; dsimp [Ix_err, Ix_g, g]; rw [lagrangeInterp2D_eq_iterated, lagrangeInterp1D_sub]; ring]
    exact l2NormSqOn_add_le_of_continuous (isCompact_rectSet ax bx ay by_)
      (hv1.sub (contDiff_lagrangeInterp1D_x k ax bx hv1)).continuous
      (contDiff_lagrangeInterp1D_x k ax bx hg_cd).continuous
  have h1 := l2NormSqOn_sub_lagrangeInterp1D_x_le hk (Nat.le_add_left 1 k) le_rfl hx hy hv
  have h2 := l2NormSqOn_lagrangeInterp1D_x_le (k := k) hx hy hg_cd
  have h2a := l2NormSqOn_sub_lagrangeInterp1D_y_le hk (Nat.le_add_left 1 k) le_rfl hx hy hv
  have h2b := l2NormSqOn_sub_lagrangeInterp1D_y_derivX_le hk hx hy hv
  let T : ℕ → ℝ := fun i ↦ (bx - ax) ^ (2 * (k + 1 - i)) * (by_ - ay) ^ (2 * i) *
    l2NormSqOn D (iteratedPartialDeriv (k + 1 - i) i v)
  have hT_nonneg : ∀ i : ℕ, 0 ≤ T i := fun i ↦ mul_nonneg (mul_nonneg
    (pow_nonneg (sub_pos.mpr hx).le _) (pow_nonneg (sub_pos.mpr hy).le _)) (l2NormSqOn_nonneg D _)
  have hT0 : l2NormSqOn D (iteratedPartialDeriv (k + 1) 0 v) * (bx - ax) ^ (2 * (k + 1)) = T 0 := by
    dsimp [T]; simp only [pow_zero, mul_one]; ring
  have hTk1 : l2NormSqOn D (iteratedPartialDeriv 0 (k + 1) v) * (by_ - ay) ^ (2 * (k + 1)) =
      T (k + 1) := by dsimp [T]; simp only [Nat.sub_self, mul_zero, pow_zero, one_mul]; ring
  have hTk : (bx - ax) ^ 2 * ((by_ - ay) ^ (2 * k) * l2NormSqOn D (iteratedPartialDeriv 1 k v)) =
      T k := by dsimp [T]; rw [show k + 1 - k = 1 by omega]; ring
  have hsum_ge : T 0 + T k + T (k + 1) ≤ ∑ i ∈ Finset.range (k + 2), T i := by
    have hsub : ({0, k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [show T 0 + T k + T (k + 1) = ∑ i ∈ ({0, k, k + 1} : Finset ℕ), T i by
      rw [Finset.sum_insert (by simp [show 0 ≠ k by omega]),
        Finset.sum_insert (by simp), Finset.sum_singleton]; ring]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hT_nonneg i
  have hC1 : 2 * lagrangeL2Const1D k ≤ apelL2Const k := le_max_left _ _
  have hC2 : 4 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 * lagrangeL2Const1D k ≤
      apelL2Const k := le_max_right _ _
  calc l2NormSqOn D (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)
      ≤ 2 * (lagrangeL2Const1D k * (bx - ax) ^ (2 * (k + 1)) *
          l2NormSqOn D (iteratedPartialDeriv (k + 1) 0 v)) +
        2 * (2 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 *
          (lagrangeL2Const1D k * (by_ - ay) ^ (2 * (k + 1)) *
            l2NormSqOn D (iteratedPartialDeriv 0 (k + 1) v) +
            (bx - ax) ^ 2 * (lagrangeL2Const1D k * (by_ - ay) ^ (2 * k) *
              l2NormSqOn D (iteratedPartialDeriv 1 k v)))) := by
        have h2bound := h2.trans (mul_le_mul_of_nonneg_left
          (add_le_add h2a (mul_le_mul_of_nonneg_left h2b (sq_nonneg _))) (by positivity))
        linarith [h1, h2bound]
    _ = (2 * lagrangeL2Const1D k) * T 0 +
          (4 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 * lagrangeL2Const1D k) * T (k + 1) +
          (4 * (k + 1 : ℝ) ^ 2 * (refBasisLinfConst k) ^ 2 * lagrangeL2Const1D k) * T k := by
        rw [← hT0, ← hTk1, ← hTk]; ring
    _ ≤ apelL2Const k * T 0 + apelL2Const k * T (k + 1) + apelL2Const k * T k :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC1 (hT_nonneg 0))
            (mul_le_mul_of_nonneg_right hC2 (hT_nonneg (k + 1))))
          (mul_le_mul_of_nonneg_right hC2 (hT_nonneg k))
    _ = apelL2Const k * (T 0 + T k + T (k + 1)) := by ring
    _ ≤ apelL2Const k * ∑ i ∈ Finset.range (k + 2), T i :=
        mul_le_mul_of_nonneg_left hsum_ge (apelL2Const_pos k).le

/-- **Apel's classical anisotropic $H^1$-in-$x$ error estimate** (`[Apel 1999, Thm. 2.7]`). -/
theorem l2NormSqOn_partialDerivX_sub_lagrangeInterp2D_le_sum {k : ℕ} (hk : 1 ≤ k)
    {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (rectSet ax bx ay by_)
        (partialDerivX (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) ≤
      apelH1Const k * ∑ i ∈ Finset.range (k + 1),
        (bx - ax) ^ (2 * (k - i)) * (by_ - ay) ^ (2 * i) *
          l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i + 1) i v) := by
  let D := rectSet ax bx ay by_
  let g : ℝ × ℝ → ℝ := fun p ↦ v p - lagrangeInterp1D k ay by_ (fun y ↦ v (p.1, y)) p.2
  have hv1 : ContDiff ℝ (1 : ℕ) v := hv.of_le (Nat.cast_le.mpr (by omega))
  have hg_cd : ContDiff ℝ (1 : ℕ) g := hv1.sub (contDiff_lagrangeInterp1D_y k ay by_ hv1)
  let Ix_err : ℝ × ℝ → ℝ := fun p ↦ v p - lagrangeInterp1D k ax bx (fun x ↦ v (x, p.2)) p.1
  let Ix_g : ℝ × ℝ → ℝ := fun p ↦ lagrangeInterp1D k ax bx (fun x ↦ g (x, p.2)) p.1
  have hIx_err_cd : ContDiff ℝ (1 : ℕ) Ix_err := hv1.sub (contDiff_lagrangeInterp1D_x k ax bx hv1)
  have hIx_g_cd : ContDiff ℝ (1 : ℕ) Ix_g := contDiff_lagrangeInterp1D_x k ax bx hg_cd
  have hsplit_dx : partialDerivX (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p) =
      fun p ↦ partialDerivX Ix_err p + partialDerivX Ix_g p := by
    ext p; rw [show (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p) =
      fun p ↦ Ix_err p + Ix_g p by
        ext q; dsimp [Ix_err, Ix_g, g]; rw [lagrangeInterp2D_eq_iterated, lagrangeInterp1D_sub]
        ring]
    exact partialDerivX_add
      ((hIx_err_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1)
      ((hIx_g_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero p.1)
  have hyoung : l2NormSqOn D
        (partialDerivX (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) ≤
      2 * l2NormSqOn D (partialDerivX Ix_err) + 2 * l2NormSqOn D (partialDerivX Ix_g) := by
    rw [hsplit_dx]; exact l2NormSqOn_add_le_of_continuous (isCompact_rectSet ax bx ay by_)
      (contDiff_partialDerivX (m := 0) hIx_err_cd).continuous
      (contDiff_partialDerivX (m := 0) hIx_g_cd).continuous
  have h1 := l2NormSqOn_partialDerivX_sub_lagrangeInterp1D_x_le hk (Nat.le_add_left 1 k) le_rfl
    hx hy hv
  have h2 := l2NormSqOn_partialDerivX_lagrangeInterp1D_x_le (k := k) hx hy hg_cd
  have h2b := l2NormSqOn_sub_lagrangeInterp1D_y_derivX_le hk hx hy hv
  let T : ℕ → ℝ := fun i ↦ (bx - ax) ^ (2 * (k - i)) * (by_ - ay) ^ (2 * i) *
    l2NormSqOn D (iteratedPartialDeriv (k - i + 1) i v)
  have hT_nonneg : ∀ i : ℕ, 0 ≤ T i := fun i ↦ mul_nonneg (mul_nonneg
    (pow_nonneg (sub_pos.mpr hx).le _) (pow_nonneg (sub_pos.mpr hy).le _)) (l2NormSqOn_nonneg D _)
  have hT0 : (bx - ax) ^ (2 * k) * l2NormSqOn D (iteratedPartialDeriv (k + 1) 0 v) = T 0 := by
    dsimp [T]; simp only [pow_zero, mul_one]
  have hTk : (by_ - ay) ^ (2 * k) * l2NormSqOn D (iteratedPartialDeriv 1 k v) = T k := by
    dsimp [T]; simp only [Nat.sub_self, mul_zero, pow_zero, one_mul]
  have hsum_ge : T 0 + T k ≤ ∑ i ∈ Finset.range (k + 1), T i := by
    have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [show T 0 + T k = ∑ i ∈ ({0, k} : Finset ℕ), T i by
      rw [Finset.sum_insert (by simp [show 0 ≠ k by omega]), Finset.sum_singleton]]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hT_nonneg i
  have hC1 : 2 * lagrangeH1Const1D k ≤ apelH1Const k := le_max_left _ _
  have hC2 : 2 * (k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * lagrangeL2Const1D k ≤
      apelH1Const k := le_max_right _ _
  calc l2NormSqOn D (partialDerivX (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p))
      ≤ 2 * (lagrangeH1Const1D k * (bx - ax) ^ (2 * k) *
          l2NormSqOn D (iteratedPartialDeriv (k + 1) 0 v)) +
        2 * ((k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 *
          (lagrangeL2Const1D k * (by_ - ay) ^ (2 * k) *
            l2NormSqOn D (iteratedPartialDeriv 1 k v))) := by
        have h1' : l2NormSqOn D (partialDerivX Ix_err) ≤
            lagrangeH1Const1D k * (bx - ax) ^ (2 * k) *
              l2NormSqOn D (iteratedPartialDeriv (k + 1) 0 v) := by
          simpa [Nat.add_sub_cancel] using h1
        have hdx_bound := h2.trans (mul_le_mul_of_nonneg_left h2b (by positivity))
        linarith [hyoung, h1', hdx_bound]
    _ = (2 * lagrangeH1Const1D k) * T 0 +
          (2 * (k + 1 : ℝ) ^ 2 * (refBasisDerivLinfConst k) ^ 2 * lagrangeL2Const1D k) * T k := by
        rw [← hT0, ← hTk]; ring
    _ ≤ apelH1Const k * T 0 + apelH1Const k * T k :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 (hT_nonneg 0))
          (mul_le_mul_of_nonneg_right hC2 (hT_nonneg k))
    _ = apelH1Const k * (T 0 + T k) := by ring
    _ ≤ apelH1Const k * ∑ i ∈ Finset.range (k + 1), T i :=
        mul_le_mul_of_nonneg_left hsum_ge (apelH1Const_pos k).le

/-- **Apel's classical anisotropic $H^1$-in-$y$ error estimate** (`[Apel 1999, Thm. 2.7]`). -/
theorem l2NormSqOn_partialDerivY_sub_lagrangeInterp2D_le_sum {k : ℕ} (hk : 1 ≤ k)
    {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormSqOn (rectSet ax bx ay by_)
        (partialDerivY (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) ≤
      apelH1Const k * ∑ i ∈ Finset.range (k + 1),
        (bx - ax) ^ (2 * (k - i)) * (by_ - ay) ^ (2 * i) *
          l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i) (i + 1) v) := by
  have hv_swap : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (v ∘ Prod.swap) :=
    hv.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hlhs_eq : l2NormSqOn (rectSet ax bx ay by_)
        (partialDerivY (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) =
      l2NormSqOn (rectSet ay by_ ax bx) (partialDerivX (fun p ↦ (v ∘ Prod.swap) p -
        lagrangeInterp2D k ay by_ ax bx (v ∘ Prod.swap) p)) := by
    rw [← preimage_swap_rectSet ax bx ay by_, ← l2NormSqOn_comp_swap (rectSet ax bx ay by_)
      (partialDerivY (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p))]
    congr 1; ext p; rw [Function.comp_apply, ← partialDerivX_comp_swap]
    congr 1; ext q; rw [Function.comp_apply, Function.comp_apply, lagrangeInterp2D_comp_swap]
  have hrhs_eq : (∑ i ∈ Finset.range (k + 1),
        (by_ - ay) ^ (2 * (k - i)) * (bx - ax) ^ (2 * i) *
          l2NormSqOn (rectSet ay by_ ax bx)
            (iteratedPartialDeriv (k - i + 1) i (v ∘ Prod.swap))) =
      ∑ i ∈ Finset.range (k + 1),
        (bx - ax) ^ (2 * (k - i)) * (by_ - ay) ^ (2 * i) *
          l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i) (i + 1) v) := by
    rw [← Finset.sum_range_reflect (fun i ↦
      (bx - ax) ^ (2 * (k - i)) * (by_ - ay) ^ (2 * i) *
        l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i) (i + 1) v)) (k + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + 1 - 1 - i = k - i by omega, show k - (k - i) = i by omega]
    have hcd_ij : ContDiff ℝ (((k - i + 1) + i : ℕ) : WithTop ℕ∞) v :=
      hv.of_le (Nat.cast_le.mpr (by omega))
    have hl2_swap : l2NormSqOn (rectSet ay by_ ax bx)
          (iteratedPartialDeriv (k - i + 1) i (v ∘ Prod.swap)) =
        l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv i (k - i + 1) v) := by
      rw [← preimage_swap_rectSet ax bx ay by_, ← l2NormSqOn_comp_swap (rectSet ax bx ay by_)
        (iteratedPartialDeriv i (k - i + 1) v)]
      congr 1; ext q; exact iteratedPartialDeriv_comp_swap hcd_ij q
    rw [hl2_swap, mul_comm ((by_ - ay) ^ (2 * (k - i))) ((bx - ax) ^ (2 * i))]
  rw [hlhs_eq, ← hrhs_eq]
  exact l2NormSqOn_partialDerivX_sub_lagrangeInterp2D_le_sum hk hy hx hv_swap

private lemma l2NormOn_le_sqrt_mul_sum {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (n : ℕ) (a : ℕ → ℝ) (f : ℕ → ℝ × ℝ → ℝ) (ha : ∀ i : ℕ, 0 ≤ a i)
    (hsq : l2NormSqOn D u ≤ C * ∑ i ∈ Finset.range n, a i ^ 2 * l2NormSqOn D (f i)) :
    l2NormOn D u ≤ Real.sqrt C * ∑ i ∈ Finset.range n, a i * l2NormOn D (f i) := by
  let A : ℕ → ℝ := fun i ↦ a i * l2NormOn D (f i)
  have hA_nonneg : ∀ i : ℕ, 0 ≤ A i := fun i ↦ mul_nonneg (ha i) (l2NormOn_nonneg D _)
  have hsum_sq : (∑ i ∈ Finset.range n, a i ^ 2 * l2NormSqOn D (f i)) ≤
      (∑ i ∈ Finset.range n, A i) ^ 2 := by
    have hterm : ∀ i ∈ Finset.range n, a i ^ 2 * l2NormSqOn D (f i) = A i ^ 2 := fun i _ ↦ by
      dsimp [A]; rw [mul_pow, sq_l2NormOn]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ ↦ hA_nonneg i)
  rw [l2NormOn_def]
  exact (Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_left hsum_sq hC))).trans_eq
    (by rw [Real.sqrt_mul hC, Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ hA_nonneg i)])

/-- Non-squared $L^2$ corollary of Apel's anisotropic error bound on `rectSet ax bx ay by_`. -/
theorem l2NormOn_sub_lagrangeInterp2D_le_sum {k : ℕ} (hk : 1 ≤ k) {ax bx ay by_ : ℝ}
    (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormOn (rectSet ax bx ay by_) (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p) ≤
      Real.sqrt (apelL2Const k) * ∑ i ∈ Finset.range (k + 2),
        (bx - ax) ^ (k + 1 - i) * (by_ - ay) ^ i *
          l2NormOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k + 1 - i) i v) := by
  have hsq : l2NormSqOn (rectSet ax bx ay by_)
        (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p) ≤
      apelL2Const k * ∑ i ∈ Finset.range (k + 2),
        ((bx - ax) ^ (k + 1 - i) * (by_ - ay) ^ i) ^ 2 *
          l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k + 1 - i) i v) :=
    (l2NormSqOn_sub_lagrangeInterp2D_le_sum hk hx hy hv).trans_eq <| congrArg
      (apelL2Const k * ·) <| Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2, mul_comm 2]
  simpa only [mul_assoc] using l2NormOn_le_sqrt_mul_sum (apelL2Const_pos k).le (k + 2)
    (fun i ↦ (bx - ax) ^ (k + 1 - i) * (by_ - ay) ^ i)
    (fun i ↦ iteratedPartialDeriv (k + 1 - i) i v)
    (fun i ↦ mul_nonneg (pow_nonneg (sub_pos.mpr hx).le _) (pow_nonneg (sub_pos.mpr hy).le _)) hsq

/-- Non-squared $H^1$-in-$x$ corollary of Apel's anisotropic error bound on `rectSet`. -/
theorem l2NormOn_partialDerivX_sub_lagrangeInterp2D_le_sum {k : ℕ} (hk : 1 ≤ k)
    {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormOn (rectSet ax bx ay by_)
        (partialDerivX (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) ≤
      Real.sqrt (apelH1Const k) * ∑ i ∈ Finset.range (k + 1),
        (bx - ax) ^ (k - i) * (by_ - ay) ^ i *
          l2NormOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i + 1) i v) := by
  have hsq : l2NormSqOn (rectSet ax bx ay by_)
        (partialDerivX (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) ≤
      apelH1Const k * ∑ i ∈ Finset.range (k + 1),
        ((bx - ax) ^ (k - i) * (by_ - ay) ^ i) ^ 2 *
          l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i + 1) i v) :=
    (l2NormSqOn_partialDerivX_sub_lagrangeInterp2D_le_sum hk hx hy hv).trans_eq <|
      congrArg (apelH1Const k * ·) <| Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2, mul_comm 2]
  simpa only [mul_assoc] using l2NormOn_le_sqrt_mul_sum (apelH1Const_pos k).le (k + 1)
    (fun i ↦ (bx - ax) ^ (k - i) * (by_ - ay) ^ i)
    (fun i ↦ iteratedPartialDeriv (k - i + 1) i v)
    (fun i ↦ mul_nonneg (pow_nonneg (sub_pos.mpr hx).le _) (pow_nonneg (sub_pos.mpr hy).le _)) hsq

/-- Non-squared $H^1$-in-$y$ corollary of Apel's anisotropic error bound on `rectSet`. -/
theorem l2NormOn_partialDerivY_sub_lagrangeInterp2D_le_sum {k : ℕ} (hk : 1 ≤ k)
    {ax bx ay by_ : ℝ} (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    l2NormOn (rectSet ax bx ay by_)
        (partialDerivY (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) ≤
      Real.sqrt (apelH1Const k) * ∑ i ∈ Finset.range (k + 1),
        (bx - ax) ^ (k - i) * (by_ - ay) ^ i *
          l2NormOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i) (i + 1) v) := by
  have hsq : l2NormSqOn (rectSet ax bx ay by_)
        (partialDerivY (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) ≤
      apelH1Const k * ∑ i ∈ Finset.range (k + 1),
        ((bx - ax) ^ (k - i) * (by_ - ay) ^ i) ^ 2 *
          l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i) (i + 1) v) :=
    (l2NormSqOn_partialDerivY_sub_lagrangeInterp2D_le_sum hk hx hy hv).trans_eq <|
      congrArg (apelH1Const k * ·) <| Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2, mul_comm 2]
  simpa only [mul_assoc] using l2NormOn_le_sqrt_mul_sum (apelH1Const_pos k).le (k + 1)
    (fun i ↦ (bx - ax) ^ (k - i) * (by_ - ay) ^ i)
    (fun i ↦ iteratedPartialDeriv (k - i) (i + 1) v)
    (fun i ↦ mul_nonneg (pow_nonneg (sub_pos.mpr hx).le _) (pow_nonneg (sub_pos.mpr hy).le _)) hsq

/-- Bundled **Apel's anisotropic $\mathcal{Q}_k$ interpolation error theorem**
(`[Apel 1999, Thm. 2.7]`) on `rectSet ax bx ay by_`. -/
theorem anisotropic_interpolation_error {k : ℕ} (hk : 1 ≤ k) {ax bx ay by_ : ℝ}
    (hx : ax < bx) (hy : ay < by_) {v : ℝ × ℝ → ℝ}
    (hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v) :
    0 < apelL2Const k ∧ 0 < apelH1Const k ∧
      l2NormSqOn (rectSet ax bx ay by_) (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p) ≤
        apelL2Const k * ∑ i ∈ Finset.range (k + 2),
          (bx - ax) ^ (2 * (k + 1 - i)) * (by_ - ay) ^ (2 * i) *
            l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k + 1 - i) i v) ∧
      l2NormSqOn (rectSet ax bx ay by_)
          (partialDerivX (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) ≤
        apelH1Const k * ∑ i ∈ Finset.range (k + 1),
          (bx - ax) ^ (2 * (k - i)) * (by_ - ay) ^ (2 * i) *
            l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i + 1) i v) ∧
      l2NormSqOn (rectSet ax bx ay by_)
          (partialDerivY (fun p ↦ v p - lagrangeInterp2D k ax bx ay by_ v p)) ≤
        apelH1Const k * ∑ i ∈ Finset.range (k + 1),
          (bx - ax) ^ (2 * (k - i)) * (by_ - ay) ^ (2 * i) *
            l2NormSqOn (rectSet ax bx ay by_) (iteratedPartialDeriv (k - i) (i + 1) v) :=
  ⟨apelL2Const_pos k, apelH1Const_pos k,
    l2NormSqOn_sub_lagrangeInterp2D_le_sum hk hx hy hv,
    l2NormSqOn_partialDerivX_sub_lagrangeInterp2D_le_sum hk hx hy hv,
    l2NormSqOn_partialDerivY_sub_lagrangeInterp2D_le_sum hk hx hy hv⟩

end ApelError2D

end FiniteElement.AnisotropicLagrange
