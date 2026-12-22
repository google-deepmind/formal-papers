module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.EdgeConcave
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.Analysis.Calculus.Gradient

/-!
# Coordinatewise and Uniform alphaBB Underestimators and Differential Calculus

Coordinatewise and uniform `αBB` quadratic underestimators on Euclidean hyperboxes
`Optimization.closedBox l u`, exact box underestimation, parameter monotonicity, corner exactness,
midpoint and squared-diameter separation bounds, branch-and-bound infimum sandwiches, and first-
and second-order differential and coordinate-Hessian calculus bridging `Optimization.hessianMatrix`
and `TauCeti.hessianOperator`.

## Main declarations

* **Underestimators & envelope bounds**: `Optimization.alphaBBUnderestimator`,
  `Optimization.alphaBBUnderestimator_def`, `Optimization.alphaBBUnderestimator_apply`,
  `Optimization.alphaBBUnderestimator_zero`, `Optimization.alphaBBUniform`,
  `Optimization.alphaBBUniform_def`, `Optimization.alphaBBUniform_apply`,
  `Optimization.alphaBBUniform_zero`, `Optimization.alphaBBUnderestimator_le`,
  `Optimization.alphaBBUniform_le`, `Optimization.alphaBBUnderestimator_le_of_le`,
  `Optimization.alphaBBUniform_le_of_le`, `Optimization.alphaBBUnderestimator_eq_of_corner`,
  `Optimization.alphaBBUniform_eq_of_corner`, `Optimization.alphaBBUnderestimator_eq_iff_corner`,
  `Optimization.alphaBBUniform_eq_iff_corner`, `Optimization.alphaBBUnderestimator_vertex_eq`,
  `Optimization.sub_alphaBBUnderestimator_le`, `Optimization.sub_alphaBBUnderestimator_midpoint`,
  `Optimization.sub_alphaBBUniform_le_diam_sq`, `Optimization.sub_alphaBBUniform_midpoint_diam_sq`,
  `Optimization.sInf_alphaBBUnderestimator_le`, `Optimization.le_sInf_alphaBBUnderestimator`.
* **Differential & coordinate Hessian calculus**:
  `Optimization.hessianMatrix_eq_inner_hessianOperator`,
  `Optimization.toEuclideanCLM_hessianMatrix`, `Optimization.inner_hessianOperator_eq_dotProduct`,
  `Optimization.inner_hessianOperator_self_eq_dotProduct`,
  `Optimization.isSymm_hessianMatrix_of_differentiableAt`,
  `Optimization.isHermitian_hessianMatrix_of_differentiableAt`,
  `Optimization.isHermitian_hessianMatrix`, `Optimization.continuousAt_hessianMatrix`,
  `Optimization.hasFDerivAt_alphaBBUnderestimator`,
  `Optimization.hasGradientAt_alphaBBUnderestimator`,
  `Optimization.differentiableAt_alphaBBUnderestimator`,
  `Optimization.differentiableAt_gradient_alphaBBUnderestimator`,
  `Optimization.contDiffAt_alphaBBUnderestimator`, `Optimization.contDiff_alphaBBUnderestimator`,
  `Optimization.gradient_alphaBBUnderestimator`, `Optimization.gradient_alphaBBUniform`,
  `Optimization.hessianOperator_alphaBBUnderestimator`,
  `Optimization.hessianOperator_alphaBBUniform`,
  `Optimization.inner_hessianOperator_alphaBBUnderestimator`,
  `Optimization.inner_hessianOperator_alphaBBUniform`,
  `Optimization.hessianMatrix_alphaBBUnderestimator`, `Optimization.hessianMatrix_alphaBBUniform`.

## References

* Krishan Kumar, Ashutosh Sharma, Gauransh Dingwani, Nikhil Gupta, Vaishnavi Gupta, et al.,
  *INTHOP: A Second-Order Globally Convergent Method for Nonconvex Optimization*,
  arXiv:2510.22342 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter InnerProductSpace Matrix Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Optimization

/-! ### 1. alphaBB Underestimators and Box Envelope Bounds -/

section Underestimator

variable {n : ℕ}

/-- Coordinatewise `αBB` quadratic underestimator of `f` on `closedBox l u` with nonnegative
curvature shift parameters `α : Fin n → ℝ`. -/
def alphaBBUnderestimator (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u α : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ∑ i : Fin n, α i * (l i - x i) * (u i - x i)

/-- Definitional unfolding of `Optimization.alphaBBUnderestimator`. -/
theorem alphaBBUnderestimator_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u α : Fin n → ℝ) :
    alphaBBUnderestimator f l u α =
      fun x ↦ f x + ∑ i : Fin n, α i * (l i - x i) * (u i - x i) := rfl

/-- Coordinate evaluation of `Optimization.alphaBBUnderestimator`. -/
@[simp, grind =]
theorem alphaBBUnderestimator_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u α : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    alphaBBUnderestimator f l u α x = f x + ∑ i : Fin n, α i * (l i - x i) * (u i - x i) := rfl

/-- Zero curvature parameters leave `f` unchanged in `Optimization.alphaBBUnderestimator`. -/
@[simp, grind =]
theorem alphaBBUnderestimator_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u : Fin n → ℝ) :
    alphaBBUnderestimator f l u 0 = f := by
  ext x; simp [alphaBBUnderestimator_apply]

/-- Uniform `αBB` quadratic underestimator of `f` on `closedBox l u` with scalar parameter
`α : ℝ`. -/
def alphaBBUniform (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u : Fin n → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  alphaBBUnderestimator f l u (fun _ ↦ α) x

/-- Definitional identification of `Optimization.alphaBBUniform` via `alphaBBUnderestimator`. -/
theorem alphaBBUniform_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u : Fin n → ℝ) (α : ℝ) :
    alphaBBUniform f l u α = alphaBBUnderestimator f l u (fun _ ↦ α) := rfl

/-- Evaluation formula for `Optimization.alphaBBUniform`. -/
@[simp, grind =]
theorem alphaBBUniform_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u : Fin n → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    alphaBBUniform f l u α x = f x + α * ∑ i : Fin n, (l i - x i) * (u i - x i) := by
  simp only [alphaBBUniform, alphaBBUnderestimator_apply, Finset.mul_sum, mul_assoc]

/-- Zero curvature parameter leaves `f` unchanged in `Optimization.alphaBBUniform`. -/
@[simp, grind =]
theorem alphaBBUniform_zero (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u : Fin n → ℝ) :
    alphaBBUniform f l u 0 = f := by
  ext x; simp [alphaBBUniform_apply]

private lemma coord_penalty_nonpos {a b t : ℝ} (ht : t ∈ Icc a b) :
    (a - t) * (b - t) ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht.1) (sub_nonneg.2 ht.2)

private lemma coord_penalty_eq_midpoint_sub (a b t : ℝ) :
    (a - t) * (b - t) = (t - (a + b) / 2) ^ 2 - (b - a) ^ 2 / 4 := by
  ring

/-- On `Optimization.closedBox l u`, `alphaBBUnderestimator` underestimates `f` whenever
`∀ i, 0 ≤ α i`. -/
theorem alphaBBUnderestimator_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBox l u) :
    alphaBBUnderestimator f l u α x ≤ f x := by
  have hsum : ∑ i : Fin n, α i * (l i - x i) * (u i - x i) ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
    rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (hα i) (coord_penalty_nonpos (hx i))
  rw [alphaBBUnderestimator_apply]; linarith

/-- On `Optimization.closedBox l u`, `alphaBBUniform` underestimates `f` whenever `0 ≤ α`. -/
theorem alphaBBUniform_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ} {α : ℝ}
    (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBox l u) :
    alphaBBUniform f l u α x ≤ f x := alphaBBUnderestimator_le (fun _ ↦ hα) hx

/-- Monotonicity of `alphaBBUnderestimator` on `closedBox l u`: larger parameters `α₂ ≥ α₁`
produce tighter-below (smaller) underestimators. -/
theorem alphaBBUnderestimator_le_of_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u α₁ α₂ : Fin n → ℝ}
    (hα : ∀ i, α₁ i ≤ α₂ i) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBox l u) :
    alphaBBUnderestimator f l u α₂ x ≤ alphaBBUnderestimator f l u α₁ x := by
  simp only [alphaBBUnderestimator_apply]
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
  rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonpos_right (hα i) (coord_penalty_nonpos (hx i))

/-- Monotonicity of `alphaBBUniform` on `closedBox l u` in the scalar parameter `α`. -/
theorem alphaBBUniform_le_of_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ}
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBox l u) :
    alphaBBUniform f l u α₂ x ≤ alphaBBUniform f l u α₁ x :=
  alphaBBUnderestimator_le_of_le (fun _ ↦ hα) hx

/-- Exactness of `alphaBBUnderestimator` at every corner vertex of `closedBox l u`. -/
theorem alphaBBUnderestimator_eq_of_corner {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u α : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, x i = l i ∨ x i = u i) :
    alphaBBUnderestimator f l u α x = f x := by
  have hzero : ∀ i : Fin n, α i * (l i - x i) * (u i - x i) = 0 := fun i ↦ by
    rcases hx i with h | h <;> simp [h]
  simp [alphaBBUnderestimator_apply, hzero]

/-- Exactness of `alphaBBUniform` at every corner vertex of `closedBox l u`. -/
theorem alphaBBUniform_eq_of_corner {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ}
    (α : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, x i = l i ∨ x i = u i) :
    alphaBBUniform f l u α x = f x := alphaBBUnderestimator_eq_of_corner hx

/-- Under `∀ i, 0 < α i`, `alphaBBUnderestimator` coincides with `f` on `closedBox l u` if and
only if `x` is a corner vertex of `closedBox l u`. -/
theorem alphaBBUnderestimator_eq_iff_corner {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u α : Fin n → ℝ} (hα : ∀ i, 0 < α i) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedBox l u) :
    alphaBBUnderestimator f l u α x = f x ↔ ∀ i, x i = l i ∨ x i = u i := by
  refine ⟨fun heq i ↦ ?_, alphaBBUnderestimator_eq_of_corner⟩
  have hsum : ∑ j : Fin n, α j * (l j - x j) * (u j - x j) = 0 := by
    rw [alphaBBUnderestimator_apply] at heq; linarith
  have hnonpos : ∀ j ∈ Finset.univ, α j * (l j - x j) * (u j - x j) ≤ 0 := fun j _ ↦ by
    rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (hα j).le (coord_penalty_nonpos (hx j))
  have hi : α i * (l i - x i) * (u i - x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hsum i (Finset.mem_univ i)
  rw [mul_assoc, mul_eq_zero, mul_eq_zero] at hi
  rcases hi with h0 | h0 | h0
  · exact absurd h0 (hα i).ne'
  · exact Or.inl (sub_eq_zero.1 h0).symm
  · exact Or.inr (sub_eq_zero.1 h0).symm

/-- Under `0 < α`, `alphaBBUniform` coincides with `f` on `closedBox l u` if and only if `x` is
a corner vertex of `closedBox l u`. -/
theorem alphaBBUniform_eq_iff_corner {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ}
    {α : ℝ} (hα : 0 < α) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBox l u) :
    alphaBBUniform f l u α x = f x ↔ ∀ i, x i = l i ∨ x i = u i :=
  alphaBBUnderestimator_eq_iff_corner (fun _ ↦ hα) hx

/-- Corner vertex exactness for a bundled `Optimization.Hyperbox`. -/
theorem alphaBBUnderestimator_vertex_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (B : Hyperbox n)
    (α : Fin n → ℝ) (S : Finset (Fin n)) :
    alphaBBUnderestimator f B.lower B.upper α (B.vertex S) = f (B.vertex S) :=
  alphaBBUnderestimator_eq_of_corner fun i ↦ by rw [Hyperbox.vertex_apply]; split_ifs <;> simp

/-- Global separation upper bound: for `∀ i, 0 ≤ α i`, the underestimation gap
`f x - alphaBBUnderestimator f l u α x` never exceeds `∑ i, α i * (u i - l i) ^ 2 / 4`. -/
theorem sub_alphaBBUnderestimator_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (x : EuclideanSpace ℝ (Fin n)) :
    f x - alphaBBUnderestimator f l u α x ≤ ∑ i : Fin n, α i * (u i - l i) ^ 2 / 4 := by
  have hid : f x - alphaBBUnderestimator f l u α x =
      ∑ i : Fin n, α i * (u i - l i) ^ 2 / 4 -
        ∑ i : Fin n, α i * (x i - (l i + u i) / 2) ^ 2 := by
    rw [alphaBBUnderestimator_apply, ← Finset.sum_sub_distrib]
    have hneg : -(∑ i : Fin n, α i * (l i - x i) * (u i - x i)) =
        ∑ i : Fin n, (α i * (u i - l i) ^ 2 / 4 - α i * (x i - (l i + u i) / 2) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, coord_penalty_eq_midpoint_sub]; ring
    linarith
  have hsq : 0 ≤ ∑ i : Fin n, α i * (x i - (l i + u i) / 2) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (sq_nonneg _)
  linarith

/-- Exact midpoint separation gap for `alphaBBUnderestimator`. -/
theorem sub_alphaBBUnderestimator_midpoint (f : EuclideanSpace ℝ (Fin n) → ℝ) (l u α : Fin n → ℝ) :
    let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (l i + u i) / 2)
    f m - alphaBBUnderestimator f l u α m = ∑ i : Fin n, α i * (u i - l i) ^ 2 / 4 := by
  intro m
  rw [alphaBBUnderestimator_apply]
  have hterm : ∀ i : Fin n, α i * (l i - m i) * (u i - m i) = -(α i * (u i - l i) ^ 2 / 4) :=
    fun i ↦ by change α i * (l i - (l i + u i) / 2) * (u i - (l i + u i) / 2) = _; ring
  simp [hterm, Finset.sum_neg_distrib]

private lemma sum_uniform_gap {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) (α : ℝ) :
    ∑ i : Fin n, α * (u i - l i) ^ 2 / 4 = α * Metric.diam (closedBox l u) ^ 2 / 4 := by
  have hdiam : ∑ i : Fin n, (u i - l i) ^ 2 = Metric.diam (closedBox l u) ^ 2 := by
    rw [diam_closedBox_eq_sqrt hlu, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [← hdiam, Finset.mul_sum, Finset.sum_div]

/-- Separation upper bound in terms of squared Euclidean box diameter for `alphaBBUniform`. -/
theorem sub_alphaBBUniform_le_diam_sq {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ}
    {α : ℝ} (hα : 0 ≤ α) (hlu : ∀ i, l i ≤ u i) (x : EuclideanSpace ℝ (Fin n)) :
    f x - alphaBBUniform f l u α x ≤ α * Metric.diam (closedBox l u) ^ 2 / 4 := by
  simpa only [alphaBBUniform_def, sum_uniform_gap hlu α] using
    sub_alphaBBUnderestimator_le (f := f) (l := l) (u := u) (fun _ ↦ hα) x

/-- Exact midpoint separation gap in terms of squared box diameter for `alphaBBUniform`. -/
theorem sub_alphaBBUniform_midpoint_diam_sq (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i) (α : ℝ) :
    let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (l i + u i) / 2)
    f m - alphaBBUniform f l u α m = α * Metric.diam (closedBox l u) ^ 2 / 4 := by
  intro m
  simpa only [alphaBBUniform_def, sum_uniform_gap hlu α] using
    sub_alphaBBUnderestimator_midpoint f l u (fun _ ↦ α)

/-- Lower bound monotonicity for branch-and-bound: the infimum of `alphaBBUnderestimator` over a
nonempty closed box is at most the infimum of `f`, provided `alphaBBUnderestimator` is bounded below
on `closedBox l u`. -/
theorem sInf_alphaBBUnderestimator_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u α : Fin n → ℝ}
    (hlu : ∀ i, l i ≤ u i) (hα : ∀ i, 0 ≤ α i)
    (hbdd : BddBelow (alphaBBUnderestimator f l u α '' closedBox l u)) :
    sInf (alphaBBUnderestimator f l u α '' closedBox l u) ≤ sInf (f '' closedBox l u) := by
  have hne : (f '' closedBox l u).Nonempty := (nonempty_closedBox hlu).image f
  refine le_csInf hne ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans (alphaBBUnderestimator_le hα hx)

/-- Quantitative branch-and-bound lower bound sandwich: when `f` is bounded below on
`closedBox l u`, the infimum of `alphaBBUnderestimator` lies at most
`∑ i, α i * (u i - l i) ^ 2 / 4` below `sInf (f '' closedBox l u)`. -/
theorem le_sInf_alphaBBUnderestimator {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u α : Fin n → ℝ}
    (hlu : ∀ i, l i ≤ u i) (hα : ∀ i, 0 ≤ α i) (hbdd : BddBelow (f '' closedBox l u)) :
    sInf (f '' closedBox l u) - ∑ i : Fin n, α i * (u i - l i) ^ 2 / 4 ≤
      sInf (alphaBBUnderestimator f l u α '' closedBox l u) := by
  have hne : (alphaBBUnderestimator f l u α '' closedBox l u).Nonempty :=
    (nonempty_closedBox hlu).image _
  refine le_csInf hne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hfx : sInf (f '' closedBox l u) ≤ f x := csInf_le hbdd ⟨x, hx, rfl⟩
  have hgap := sub_alphaBBUnderestimator_le hα x (f := f) (l := l) (u := u)
  linarith

end Underestimator

/-! ### 2. Differential Calculus and Coordinate Hessian Matrix Bridge -/

section Calculus

variable {n : ℕ}

/-- Identification between `Optimization.hessianMatrix f x i j` and
`⟪TauCeti.hessianOperator f x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ` when `f`
is locally differentiable near `x` and `gradient f` is differentiable at `x`. -/
theorem hessianMatrix_eq_inner_hessianOperator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) x) (i j : Fin n) :
    hessianMatrix f x i j =
      ⟪TauCeti.hessianOperator f x (EuclideanSpace.single j 1),
        EuclideanSpace.single i 1⟫_ℝ := by
  have hsym := PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt hf hg
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  change ⟪TauCeti.hessianOperator f x (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ =
    ⟪EuclideanSpace.single i 1,
      TauCeti.hessianOperator f x (EuclideanSpace.single j 1)⟫_ℝ at hsym
  rw [hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left, hsym, real_inner_comm]

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
  have hs := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v).symm
  simp_rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply] at hs
  exact hs

private lemma toEuclideanCLM_apply_coord (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A v i = ∑ j : Fin n, A i j * v j := by
  have h := congrArg (fun z : Fin n → ℝ ↦ z i) (Matrix.ofLp_toEuclideanCLM (n := Fin n) A v)
  rw [Matrix.mulVec, dotProduct] at h
  exact h

/-- Exact identification between `Matrix.toEuclideanCLM (hessianMatrix f x)` and
`TauCeti.hessianOperator f x` when `f` is locally differentiable near `x` and `gradient f` is
differentiable at `x`. -/
theorem toEuclideanCLM_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) x) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) =
      TauCeti.hessianOperator f x := by
  ext v i
  rw [toEuclideanCLM_apply_coord]
  conv_rhs => rw [euclideanSpace_eq_sum_single v, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessianMatrix_eq_inner_hessianOperator hf hg]
  simp [EuclideanSpace.inner_single_right, mul_comm]

/-- Quadratic-form identity connecting `TauCeti.hessianOperator` and `Optimization.hessianMatrix`
without regularity assumptions. -/
theorem inner_hessianOperator_self_eq_dotProduct (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    ⟪TauCeti.hessianOperator f x v, v⟫_ℝ = v.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ v.ofLp) := by
  rw [TauCeti.inner_hessianOperator_left, fderiv_fderiv_eq_dotProduct_mulVec]

/-- Bilinear form identity connecting `TauCeti.hessianOperator` and `Optimization.hessianMatrix`
when `f` is locally differentiable near `x` and `gradient f` is differentiable at `x`. -/
theorem inner_hessianOperator_eq_dotProduct {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) x) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪TauCeti.hessianOperator f x v, w⟫_ℝ = w.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ v.ofLp) := by
  rw [← toEuclideanCLM_hessianMatrix hf hg, real_inner_comm, Matrix.inner_toEuclideanCLM]

/-- Symmetry of `Optimization.hessianMatrix` when `f` is locally differentiable near `x` and
`gradient f` is differentiable at `x`. -/
theorem isSymm_hessianMatrix_of_differentiableAt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) x) : (hessianMatrix f x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_eq_inner_hessianOperator hf hg,
    hessianMatrix_eq_inner_hessianOperator hf hg]
  simpa [ContinuousLinearMap.coe_coe, real_inner_comm] using
    (PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt hf hg)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Hermiticity of `Optimization.hessianMatrix` when `f` is locally differentiable near `x` and
`gradient f` is differentiable at `x`. -/
theorem isHermitian_hessianMatrix_of_differentiableAt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) x) : (hessianMatrix f x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hessianMatrix_of_differentiableAt hf hg)

/-- Hermiticity of `Optimization.hessianMatrix` at any `C²` point. -/
theorem isHermitian_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMatrix f x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (hessianMatrix_isSymm hf)

/-- Continuity of `x ↦ hessianMatrix f x` at any `C²` point. -/
theorem continuousAt_hessianMatrix {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (hessianMatrix f) x := by
  have hop : ContinuousAt (TauCeti.hessianOperator f) x := by
    have hfn : TauCeti.hessianOperator f = fderiv ℝ (gradient f) :=
      funext fun y ↦ (TauCeti.fderiv_gradient f y).symm
    rw [hfn]; exact hf.continuousAt_fderiv_gradient le_rfl
  change ContinuousAt (fun y i j ↦ hessianMatrix f y i j) x
  rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
  simp_rw [hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left]
  exact (hop.clm_apply continuousAt_const).inner continuousAt_const

private lemma hasFDerivAt_alphaBBPenalty (l u α : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, α i * (l i - y i) * (u i - y i))
      (innerSL ℝ (WithLp.toLp 2 fun i ↦ α i * (2 * x i - (l i + u i)))) x := by
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ α i * (l i - y i) * (u i - y i))
        ((α i * (2 * x i - (l i + u i))) • EuclideanSpace.proj i) x := fun i ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ α i * (l i - t)) (-α i) (x i : ℝ) := by
      simpa using ((hasDerivAt_id (x i : ℝ)).const_sub (l i)).const_mul (α i)
    have h2 : HasDerivAt (fun t : ℝ ↦ u i - t) (-1) (x i : ℝ) := by
      simpa using (hasDerivAt_id (x i : ℝ)).const_sub (u i)
    have hm : HasDerivAt (fun t : ℝ ↦ α i * (l i - t) * (u i - t))
        (α i * (2 * x i - (l i + u i))) (x i) := by convert h1.mul h2 using 1; ring
    exact hm.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv ?_
  ext v
  simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul,
    innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Fréchet derivative of `Optimization.alphaBBUnderestimator`. -/
theorem hasFDerivAt_alphaBBUnderestimator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {l u α : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (alphaBBUnderestimator f l u α)
      (f' + innerSL ℝ (WithLp.toLp 2 fun i ↦ α i * (2 * x i - (l i + u i)))) x :=
  hf.fun_add (hasFDerivAt_alphaBBPenalty l u α x)

/-- Gradient relation for `Optimization.alphaBBUnderestimator`. -/
theorem hasGradientAt_alphaBBUnderestimator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n)} {l u α : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f g x) :
    HasGradientAt (alphaBBUnderestimator f l u α)
      (g + WithLp.toLp 2 fun i ↦ α i * (2 * x i - (l i + u i))) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  convert hasFDerivAt_alphaBBUnderestimator (l := l) (u := u) (α := α) hf using 1
  ext v; simp [InnerProductSpace.toDual_apply_apply]

/-- Differentiability of `alphaBBUnderestimator` at `x` from differentiability of `f`. -/
theorem differentiableAt_alphaBBUnderestimator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u α : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (alphaBBUnderestimator f l u α) x :=
  (hasFDerivAt_alphaBBUnderestimator hf.hasFDerivAt).differentiableAt

/-- Local `C^m` smoothness preservation for `Optimization.alphaBBUnderestimator`. -/
theorem contDiffAt_alphaBBUnderestimator {m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u α : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ m f x) :
    ContDiffAt ℝ m (alphaBBUnderestimator f l u α) x := by
  have hq : ContDiff ℝ m (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, α i * (l i - y i) * (u i - y i)) :=
    ContDiff.sum fun i _ ↦
      (contDiff_const.mul (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)).mul
        (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)
  exact hf.add hq.contDiffAt

/-- Global `C^m` smoothness preservation for `Optimization.alphaBBUnderestimator`. -/
theorem contDiff_alphaBBUnderestimator {m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u α : Fin n → ℝ) (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (alphaBBUnderestimator f l u α) :=
  contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_alphaBBUnderestimator l u α (hf.contDiffAt (x := x))

/-- Explicit gradient formula for `Optimization.alphaBBUnderestimator`. -/
theorem gradient_alphaBBUnderestimator {f : EuclideanSpace ℝ (Fin n) → ℝ} (l u α : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    gradient (alphaBBUnderestimator f l u α) x =
      gradient f x + WithLp.toLp 2 fun i ↦ α i * (2 * x i - (l i + u i)) :=
  (hasGradientAt_alphaBBUnderestimator hf.hasGradientAt).gradient

/-- Explicit gradient formula for `Optimization.alphaBBUniform`. -/
theorem gradient_alphaBBUniform {f : EuclideanSpace ℝ (Fin n) → ℝ} (l u : Fin n → ℝ) (α : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    gradient (alphaBBUniform f l u α) x =
      gradient f x + α • (2 • x - WithLp.toLp 2 (l + u)) := by
  rw [alphaBBUniform_def, gradient_alphaBBUnderestimator l u (fun _ ↦ α) hf]
  congr 1
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, Pi.add_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]

private lemma hasFDerivAt_alphaBBPenaltyGrad (l u α : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 fun i ↦ α i * (2 * y i - (l i + u i)))
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Matrix.diagonal fun i ↦ 2 * α i)) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 fun i ↦ α i * (2 * y i - (l i + u i))) =
      fun y ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Matrix.diagonal fun i ↦ 2 * α i) y +
        WithLp.toLp 2 fun i ↦ -(α i * (l i + u i)) := by
    ext y i
    rw [PiLp.add_apply, toEuclideanCLM_apply_coord]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    ring
  rw [heq]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (Matrix.diagonal fun i ↦ 2 * α i)).hasFDerivAt.add_const _

/-- Explicit Hessian operator formula for `Optimization.alphaBBUnderestimator` when `f` is
locally differentiable near `x` and `gradient f` is differentiable at `x`. -/
theorem hessianOperator_alphaBBUnderestimator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u α : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ (gradient f) x) :
    TauCeti.hessianOperator (alphaBBUnderestimator f l u α) x =
      TauCeti.hessianOperator f x +
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Matrix.diagonal fun i ↦ 2 * α i) := by
  have hev : gradient (alphaBBUnderestimator f l u α) =ᶠ[𝓝 x]
      fun y ↦ gradient f y + WithLp.toLp 2 fun i ↦ α i * (2 * y i - (l i + u i)) :=
    hf.mono fun y hy ↦ gradient_alphaBBUnderestimator l u α hy
  have hgrad : HasFDerivAt (gradient f) (TauCeti.hessianOperator f x) x := by
    rw [← TauCeti.fderiv_gradient]; exact hg.hasFDerivAt
  have hsum := (hgrad.add (hasFDerivAt_alphaBBPenaltyGrad l u α x)).congr_of_eventuallyEq hev
  rw [← TauCeti.fderiv_gradient, hsum.fderiv]

/-- Explicit Hessian operator formula for `Optimization.alphaBBUniform` when `f` is locally
differentiable near `x` and `gradient f` is differentiable at `x`. -/
theorem hessianOperator_alphaBBUniform {f : EuclideanSpace ℝ (Fin n) → ℝ} (l u : Fin n → ℝ)
    (α : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) x) :
    TauCeti.hessianOperator (alphaBBUniform f l u α) x =
      TauCeti.hessianOperator f x +
        (2 * α) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [alphaBBUniform_def, hessianOperator_alphaBBUnderestimator l u (fun _ ↦ α) hf hg]
  congr 1
  ext v i
  rw [toEuclideanCLM_apply_coord]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    PiLp.smul_apply, smul_eq_mul]

/-- Hessian quadratic-form shift identity for `Optimization.alphaBBUnderestimator`. -/
theorem inner_hessianOperator_alphaBBUnderestimator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u α : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ (gradient f) x)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪TauCeti.hessianOperator (alphaBBUnderestimator f l u α) x v, v⟫_ℝ =
      ⟪TauCeti.hessianOperator f x v, v⟫_ℝ + ∑ i : Fin n, 2 * α i * v i ^ 2 := by
  rw [hessianOperator_alphaBBUnderestimator l u α hf hg, FunLike.coe_add,
    Pi.add_apply, inner_add_left]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanCLM_apply_coord]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  ring

/-- Hessian quadratic-form shift identity for `Optimization.alphaBBUniform`. -/
theorem inner_hessianOperator_alphaBBUniform {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u : Fin n → ℝ) (α : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ (gradient f) x)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪TauCeti.hessianOperator (alphaBBUniform f l u α) x v, v⟫_ℝ =
      ⟪TauCeti.hessianOperator f x v, v⟫_ℝ + 2 * α * ‖v‖ ^ 2 := by
  rw [hessianOperator_alphaBBUniform l u α hf hg, FunLike.coe_add,
    Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, mul_assoc]

/-- Differentiability of `gradient (alphaBBUnderestimator f l u α)` at `x` when `f` is locally
differentiable near `x` and `gradient f` is differentiable at `x`. -/
theorem differentiableAt_gradient_alphaBBUnderestimator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u α : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ (gradient f) x) :
    DifferentiableAt ℝ (gradient (alphaBBUnderestimator f l u α)) x := by
  have hev : gradient (alphaBBUnderestimator f l u α) =ᶠ[𝓝 x]
      fun y ↦ gradient f y + WithLp.toLp 2 fun i ↦ α i * (2 * y i - (l i + u i)) :=
    hf.mono fun y hy ↦ gradient_alphaBBUnderestimator l u α hy
  exact (hg.add (hasFDerivAt_alphaBBPenaltyGrad l u α x).differentiableAt).congr_of_eventuallyEq
    hev

/-- Coordinate Hessian matrix formula for `Optimization.alphaBBUnderestimator`. -/
theorem hessianMatrix_alphaBBUnderestimator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (l u α : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ (gradient f) x) :
    hessianMatrix (alphaBBUnderestimator f l u α) x =
      hessianMatrix f x + Matrix.diagonal (fun i ↦ 2 * α i) := by
  have huf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (alphaBBUnderestimator f l u α) y :=
    hf.mono fun y hy ↦ differentiableAt_alphaBBUnderestimator l u α hy
  have hug : DifferentiableAt ℝ (gradient (alphaBBUnderestimator f l u α)) x :=
    differentiableAt_gradient_alphaBBUnderestimator l u α hf hg
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
  rw [map_add, toEuclideanCLM_hessianMatrix huf hug,
    toEuclideanCLM_hessianMatrix hf hg,
    hessianOperator_alphaBBUnderestimator l u α hf hg]

/-- Coordinate Hessian matrix formula for `Optimization.alphaBBUniform`. -/
theorem hessianMatrix_alphaBBUniform {f : EuclideanSpace ℝ (Fin n) → ℝ} (l u : Fin n → ℝ)
    (α : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) x) :
    hessianMatrix (alphaBBUniform f l u α) x =
      hessianMatrix f x + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [alphaBBUniform_def, hessianMatrix_alphaBBUnderestimator l u (fun _ ↦ α) hf hg]
  congr 1
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

end Calculus

end Optimization
