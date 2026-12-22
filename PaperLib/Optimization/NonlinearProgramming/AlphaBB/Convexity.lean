module

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.NonlinearProgramming.AlphaBB.Basic

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Hessian

/-!
# Maranas–Floudas Convexity Characterization and Lipschitz Criteria for alphaBB

Second-order convexity and strong-convexity characterizations for coordinatewise and uniform `αBB`
underestimators (`Optimization.alphaBBUnderestimator`, `Optimization.alphaBBUniform`) over closed
Euclidean hyperboxes `Optimization.closedBox l u`:

1. **General Hessian-operator convexity criteria**:
   `Optimization.convexOn_of_hessianOperator_nonneg`,
   `Optimization.strongConvexOn_of_hessianOperator_ge`, and the strict-box necessary condition
   `Optimization.hessianOperator_nonneg_of_convexOn_closedBox`.
2. **Maranas–Floudas characterization**: coordinatewise and uniform sufficiency criteria on
   arbitrary closed boxes (via `TauCeti.hessianOperator`, `Matrix.PosSemidef`,
   `IsHermitian.minEigenvalue`, and `Matrix.minEigenvalue`), strong convexity shifts, and full
   necessary-and-sufficient characterizations on strict boxes (`∀ i, l i < u i`), culminating in
   `Optimization.nonneg_and_convexOn_alphaBBUniform_iff_sInf`.
3. **Lipschitz sufficiency criteria**: first-order `L`-smooth convexity and strong-convexity bounds
   (`TauCeti.HasLipschitzGrad`) and second-order `ρ`-Lipschitz-Hessian midpoint curvature bounds
   (`PaperLib.Optimization.HasLipschitzHessian`).
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` quadratic saddle witnesses verifying
   convexification at `α = 1`, failure for every `α < 1` (and `α = 1 / 2`), strictly tighter
   coordinatewise `α = ![0, 1]`, and degenerate-box boundary behavior.

## Main declarations

* `Optimization.convexOn_of_hessianOperator_nonneg`,
  `Optimization.strongConvexOn_of_hessianOperator_ge`,
  `Optimization.hessianOperator_nonneg_of_convexOn_closedBox`.
* `Optimization.convexOn_alphaBBUnderestimator_of_hessianOperator`,
  `Optimization.convexOn_alphaBBUnderestimator_of_posSemidef`,
  `Optimization.convexOn_alphaBBUnderestimator_of_minEigenvalue`,
  `Optimization.convexOn_alphaBBUniform_of_hessianOperator`,
  `Optimization.convexOn_alphaBBUniform_of_contDiff`,
  `Optimization.convexOn_alphaBBUniform_of_isHermitian_minEigenvalue`,
  `Optimization.convexOn_alphaBBUniform_of_minEigenvalue`,
  `Optimization.strongConvexOn_alphaBBUniform_of_minEigenvalue`.
* `Optimization.convexOn_alphaBBUnderestimator_iff`,
  `Optimization.convexOn_alphaBBUnderestimator_iff_posSemidef`,
  `Optimization.convexOn_alphaBBUniform_iff`,
  `Optimization.convexOn_alphaBBUniform_iff_minEigenvalue`,
  `Optimization.nonneg_and_convexOn_alphaBBUniform_iff`,
  `Optimization.nonneg_and_convexOn_alphaBBUniform_iff_sInf`.
* `Optimization.strongConvexOn_alphaBBUniform_of_hasLipschitzGrad`,
  `Optimization.convexOn_alphaBBUniform_of_hasLipschitzGrad`,
  `Optimization.convexOn_alphaBBUniform_of_hasLipschitzHessian`.
* `Optimization.alphaBB_quad_saddle_convex_witness_fin_two`,
  `Optimization.not_convexOn_alphaBB_quad_saddle_of_lt_one`,
  `Optimization.not_convexOn_alphaBB_quad_saddle_half_fin_two`,
  `Optimization.alphaBB_nonuniform_tighter_witness_fin_two`,
  `Optimization.convexOn_alphaBBUniform_degenerate_box_witness_fin_two`.

## References

* Krishan Kumar, Ashutosh Sharma, Gauransh Dingwani, Nikhil Gupta, Vaishnavi Gupta, et al.,
  *INTHOP: A Second-Order Globally Convergent Method for Nonconvex Optimization*,
  arXiv:2510.22342 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Matrix Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ContDiff RealInnerProductSpace

namespace Optimization

/-! ### 1. General Second-Order Convexity Criteria -/

section MaranasFloudas

private lemma contDiffAt_two_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x :=
  ⟨((hf.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt one_ne_zero,
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero⟩

private lemma convexOn_of_shifted_hessianOperator_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    {μ : ℝ} (hg_diff : ∀ x ∈ s, DifferentiableAt ℝ g x)
    (hg_grad : ∀ x ∈ s, DifferentiableAt ℝ (gradient g) x)
    (hcurv : ∀ x ∈ s, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator g x v, v⟫_ℝ) :
    ConvexOn ℝ s (fun x ↦ g x - μ / 2 * ‖x‖ ^ 2) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let ℓ : ℝ → E := AffineMap.lineMap x y
  let φ : ℝ → ℝ := fun t ↦ g (ℓ t) - μ / 2 * ‖ℓ t‖ ^ 2
  let φ' : ℝ → ℝ := fun t ↦ ⟪y - x, gradient g (ℓ t) - μ • ℓ t⟫_ℝ
  let φ'' : ℝ → ℝ := fun t ↦
    ⟪y - x, TauCeti.hessianOperator g (ℓ t) (y - x) - μ • (y - x)⟫_ℝ
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ s := fun t ht ↦ hs.lineMap_mem hx hy ht
  have hℓ : ∀ t : ℝ, HasDerivAt ℓ (y - x) t := fun _ ↦ AffineMap.hasDerivAt_lineMap
  have h₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hg1 : HasDerivAt (g ∘ ℓ) ⟪y - x, gradient g (ℓ t)⟫_ℝ t := by
      have h := ((hg_diff _ (hmaps t ht)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t (hℓ t)
      simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h
    have hq1 : HasDerivAt (fun s ↦ μ / 2 * ‖ℓ s‖ ^ 2) ⟪y - x, μ • ℓ t⟫_ℝ t := by
      have h := ((TauCeti.hasGradientAt_mul_norm_sq_add μ 0 (ℓ t)).hasFDerivAt).comp_hasDerivAt
        t (hℓ t)
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm,
        real_inner_smul_right, add_zero] using h
    exact (hg1.fun_sub hq1).congr_deriv (by dsimp only [φ']; rw [inner_sub_right])
  have h₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hH : HasFDerivAt (gradient g) (TauCeti.hessianOperator g (ℓ t)) (ℓ t) := by
      rw [← TauCeti.fderiv_gradient]; exact (hg_grad _ (hmaps t ht)).hasFDerivAt
    have hlin : HasDerivAt (fun s ↦ gradient g (ℓ s) - μ • ℓ s)
        (TauCeti.hessianOperator g (ℓ t) (y - x) - μ • (y - x)) t :=
      (hH.comp_hasDerivAt t (hℓ t)).sub ((hℓ t).const_smul μ)
    have h := (innerSL ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t hlin
    simpa only [Function.comp_def, innerSL_apply_apply] using h
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (h₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (h₁ t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (h₂ t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ ?_)
    have hle := hcurv _ (hmaps t (interior_subset ht)) (y - x)
    rw [real_inner_comm] at hle
    dsimp only [φ'']
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have hmid := hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ha hb hab
  simpa [φ, ℓ, smul_eq_mul, mul_zero, zero_add, AffineMap.lineMap_apply_module,
    show 1 - b = a by linarith] using hmid

/-- **Second-order convexity criterion on arbitrary convex sets**: if `g` and `gradient g` are
differentiable at every point of a convex set `s` and `0 ≤ ⟪TauCeti.hessianOperator g x v, v⟫_ℝ`
on `s`, then `g` is convex on `s`. -/
theorem convexOn_of_hessianOperator_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    (hg_diff : ∀ x ∈ s, DifferentiableAt ℝ g x)
    (hg_grad : ∀ x ∈ s, DifferentiableAt ℝ (gradient g) x)
    (hpos : ∀ x ∈ s, ∀ v, 0 ≤ ⟪TauCeti.hessianOperator g x v, v⟫_ℝ) :
    ConvexOn ℝ s g := by
  simpa using convexOn_of_shifted_hessianOperator_nonneg hs (μ := 0) hg_diff hg_grad
    fun x hx v ↦ by simpa using hpos x hx v

/-- **Second-order strong convexity criterion on arbitrary convex sets**: if `g` and `gradient g`
are differentiable on a convex set `s` and `μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator g x v, v⟫_ℝ`
on `s`, then `g` is `μ`-strongly convex on `s`. -/
theorem strongConvexOn_of_hessianOperator_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} (hs : Convex ℝ s) {g : E → ℝ}
    {μ : ℝ} (hg_diff : ∀ x ∈ s, DifferentiableAt ℝ g x)
    (hg_grad : ∀ x ∈ s, DifferentiableAt ℝ (gradient g) x)
    (hcurv : ∀ x ∈ s, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator g x v, v⟫_ℝ) :
    StrongConvexOn s μ g :=
  strongConvexOn_iff_convex.mpr
    (convexOn_of_shifted_hessianOperator_nonneg hs hg_diff hg_grad hcurv)

/-- **Necessary second-order Hessian positivity on strict closed boxes**: if `∀ i, l i < u i`,
`g` is `C²` at every point of `closedBox l u`, and `g` is convex on `closedBox l u`, then
`0 ≤ ⟪TauCeti.hessianOperator g x v, v⟫_ℝ` for all `x ∈ closedBox l u` and all `v`. -/
theorem hessianOperator_nonneg_of_convexOn_closedBox {n : ℕ} {l u : Fin n → ℝ}
    (hlu : ∀ i, l i < u i) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ (closedBox l u) g)
    (hg : ∀ x ∈ closedBox l u, ContDiffAt ℝ 2 g x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBox l u) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪TauCeti.hessianOperator g x v, v⟫_ℝ := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋂ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) ⁻¹' Ioo (l i) (u i)
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hU_sub : U ⊆ closedBox l u := fun y hy i ↦
    Ioo_subset_Icc_self (by simpa [U] using mem_iInter.mp hy i)
  have hU_nonneg : ∀ y ∈ U, 0 ≤ ⟪TauCeti.hessianOperator g y v, v⟫_ℝ := fun y hy ↦ by
    have hdiff := contDiffAt_two_diff (hg y (hU_sub hy))
    have hH : HasFDerivAt (gradient g) (TauCeti.hessianOperator g y) y := by
      rw [← TauCeti.fderiv_gradient]; exact hdiff.2.hasFDerivAt
    exact (hconv.isPositive_of_hasFDerivAt_gradient (mem_of_superset (hU_open.mem_nhds hy) hU_sub)
      hdiff.1 hH).2 v
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ (l i + u i) / 2
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • m
  have hγ_mem : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    rw [mem_iInter]
    intro i
    have hxi := hx i
    have hmi : l i < m i ∧ m i < u i := ⟨by dsimp [m]; linarith [hlu i],
      by dsimp [m]; linarith [hlu i]⟩
    have hcoord : γ t i = (1 - t) * x i + t * m i := rfl
    rw [mem_preimage, hcoord, mem_Ioo]
    exact ⟨by nlinarith [ht.1, ht.2, hxi.1, hmi.1], by nlinarith [ht.1, ht.2, hxi.2, hmi.2]⟩
  have hγ_tend : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
    have h0 : γ 0 = x := by simp [γ]
    exact (Continuous.tendsto' (by fun_prop) 0 x h0).mono_left nhdsWithin_le_nhds
  have hcont_quad : ContinuousAt (fun y ↦ ⟪TauCeti.hessianOperator g y v, v⟫_ℝ) x := by
    have hfn : TauCeti.hessianOperator g = fderiv ℝ (gradient g) :=
      funext fun y ↦ (TauCeti.fderiv_gradient g y).symm
    rw [hfn]
    exact ((hg x hx).continuousAt_fderiv_gradient le_rfl).clm_apply continuousAt_const |>.inner
      continuousAt_const
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ ⟪TauCeti.hessianOperator g (γ t) v, v⟫_ℝ := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact hU_nonneg (γ t) (hγ_mem t ht)
  exact ge_of_tendsto (hcont_quad.tendsto.comp hγ_tend) hev

/-! ### 2. Maranas–Floudas Convexity Characterization -/

variable {n : ℕ}

private lemma differentiable_underestimator_on_box {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u α : Fin n → ℝ}
    (hf : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x) :
    (∀ x ∈ closedBox l u, DifferentiableAt ℝ (alphaBBUnderestimator f l u α) x) ∧
      (∀ x ∈ closedBox l u, DifferentiableAt ℝ (gradient (alphaBBUnderestimator f l u α)) x) :=
  ⟨fun x hx ↦ differentiableAt_alphaBBUnderestimator l u α (hf x hx).1.self_of_nhds,
    fun x hx ↦ differentiableAt_gradient_alphaBBUnderestimator l u α (hf x hx).1 (hf x hx).2⟩

/-- **Maranas–Floudas sufficiency (coordinatewise, operator form)**: if on `closedBox l u`, `f` is
locally differentiable with differentiable gradient and
`0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ + ∑ i, 2 * α i * v i ^ 2` for all `x ∈ closedBox l u`
and `v`, then `alphaBBUnderestimator f l u α` is convex on `closedBox l u`. -/
theorem convexOn_alphaBBUnderestimator_of_hessianOperator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u α : Fin n → ℝ}
    (hf : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x)
    (hcurv : ∀ x ∈ closedBox l u, ∀ v : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ + ∑ i : Fin n, 2 * α i * v i ^ 2) :
    ConvexOn ℝ (closedBox l u) (alphaBBUnderestimator f l u α) := by
  have hd := differentiable_underestimator_on_box (l := l) (u := u) (α := α) hf
  refine convexOn_of_hessianOperator_nonneg (convex_closedBox l u) hd.1 hd.2 fun x hx v ↦ ?_
  rw [inner_hessianOperator_alphaBBUnderestimator l u α (hf x hx).1 (hf x hx).2 v]
  exact hcurv x hx v

/-- **Maranas–Floudas sufficiency (coordinatewise, matrix PSD form)**: if
`hessianMatrix f x + Matrix.diagonal (fun i ↦ 2 * α i)` is positive semidefinite at every
`x ∈ closedBox l u`, then `alphaBBUnderestimator f l u α` is convex on `closedBox l u`. -/
theorem convexOn_alphaBBUnderestimator_of_posSemidef {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u α : Fin n → ℝ}
    (hf : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x)
    (hpsd : ∀ x ∈ closedBox l u,
      (hessianMatrix f x + Matrix.diagonal (fun i ↦ 2 * α i)).PosSemidef) :
    ConvexOn ℝ (closedBox l u) (alphaBBUnderestimator f l u α) := by
  refine convexOn_alphaBBUnderestimator_of_hessianOperator hf fun x hx v ↦ ?_
  have hquad := (hpsd x hx).dotProduct_mulVec_nonneg v.ofLp
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add,
    ← inner_hessianOperator_eq_dotProduct (hf x hx).1 (hf x hx).2 v v] at hquad
  have hdiag : v.ofLp ⬝ᵥ ((Matrix.diagonal fun i ↦ 2 * α i) *ᵥ v.ofLp) =
      ∑ i : Fin n, 2 * α i * v i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, mul_assoc]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Maranas–Floudas sufficiency (coordinatewise, `minEigenvalue` form)**: in positive dimension
`[NeZero n]`, if `∀ x ∈ closedBox l u, ∀ i, -Matrix.minEigenvalue (hessianMatrix f x) / 2 ≤ α i`,
then `alphaBBUnderestimator f l u α` is convex on `closedBox l u`. -/
theorem convexOn_alphaBBUnderestimator_of_minEigenvalue [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u α : Fin n → ℝ}
    (hf : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x)
    (hα : ∀ x ∈ closedBox l u, ∀ i, -Matrix.minEigenvalue (hessianMatrix f x) / 2 ≤ α i) :
    ConvexOn ℝ (closedBox l u) (alphaBBUnderestimator f l u α) := by
  refine convexOn_alphaBBUnderestimator_of_hessianOperator hf fun x hx v ↦ ?_
  have hH := isHermitian_hessianMatrix_of_differentiableAt (hf x hx).1 (hf x hx).2
  have heig : Matrix.minEigenvalue (hessianMatrix f x) * (v.ofLp ⬝ᵥ v.ofLp) ≤
      ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := by
    rw [Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hH,
      inner_hessianOperator_eq_dotProduct (hf x hx).1 (hf x hx).2 v v]
    exact hH.minEigenvalue_mul_dotProduct_le v.ofLp
  have hsum : -Matrix.minEigenvalue (hessianMatrix f x) * (v.ofLp ⬝ᵥ v.ofLp) ≤
      ∑ i : Fin n, 2 * α i * v i ^ 2 := by
    rw [neg_mul, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : -Matrix.minEigenvalue (hessianMatrix f x) ≤ 2 * α i := by linarith [hα x hx i]
    nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (v i)),
      show v.ofLp i * v.ofLp i = v i ^ 2 by ring]
  linarith

private lemma sum_two_mul_sq_eq (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, 2 * α * v i ^ 2 = 2 * α * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- **Maranas–Floudas sufficiency (uniform, operator form)**. -/
theorem convexOn_alphaBBUniform_of_hessianOperator {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u : Fin n → ℝ} {α : ℝ}
    (hf : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x)
    (hcurv : ∀ x ∈ closedBox l u, ∀ v : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ + 2 * α * ‖v‖ ^ 2) :
    ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α) := by
  rw [alphaBBUniform_def]
  exact convexOn_alphaBBUnderestimator_of_hessianOperator hf fun x hx v ↦ by
    rw [sum_two_mul_sq_eq]; exact hcurv x hx v

/-- **Maranas–Floudas sufficiency (uniform, `ContDiff ℝ 2` form)**. -/
theorem convexOn_alphaBBUniform_of_contDiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u : Fin n → ℝ} {α : ℝ} (hf : ContDiff ℝ 2 f)
    (hcurv : ∀ x ∈ closedBox l u, ∀ v : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ + 2 * α * ‖v‖ ^ 2) :
    ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α) :=
  convexOn_alphaBBUniform_of_hessianOperator
    (fun x _ ↦ contDiffAt_two_diff (hf.contDiffAt (x := x))) hcurv

/-- **Maranas–Floudas sufficiency (uniform, `IsHermitian.minEigenvalue` form)**. -/
theorem convexOn_alphaBBUniform_of_isHermitian_minEigenvalue [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ} {α : ℝ}
    (hf : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x)
    (hHx : ∀ x ∈ closedBox l u, (hessianMatrix f x).IsHermitian)
    (hα : ∀ (x : EuclideanSpace ℝ (Fin n)) (_hx : x ∈ closedBox l u),
      -(hHx x _hx).minEigenvalue / 2 ≤ α) :
    ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α) := by
  rw [alphaBBUniform_def]
  refine convexOn_alphaBBUnderestimator_of_minEigenvalue hf fun x hx _ ↦ ?_
  rw [Matrix.minEigenvalue_eq_isHermitian_minEigenvalue (hHx x hx)]; exact hα x hx

/-- **Maranas–Floudas sufficiency (uniform, `Matrix.minEigenvalue` form)**. -/
theorem convexOn_alphaBBUniform_of_minEigenvalue [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ} {α : ℝ}
    (hf : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x)
    (hα : ∀ x ∈ closedBox l u, -Matrix.minEigenvalue (hessianMatrix f x) / 2 ≤ α) :
    ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α) := by
  rw [alphaBBUniform_def]
  exact convexOn_alphaBBUnderestimator_of_minEigenvalue hf fun x hx _ ↦ hα x hx

/-- **Maranas–Floudas strong convexity sufficiency (uniform, `Matrix.minEigenvalue` form)**:
if `(μ - Matrix.minEigenvalue (hessianMatrix f x)) / 2 ≤ α` on `closedBox l u`, then
`alphaBBUniform f l u α` is `μ`-strongly convex on `closedBox l u`. -/
theorem strongConvexOn_alphaBBUniform_of_minEigenvalue [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ} {α μ : ℝ}
    (hf : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x)
    (hα : ∀ x ∈ closedBox l u, (μ - Matrix.minEigenvalue (hessianMatrix f x)) / 2 ≤ α) :
    StrongConvexOn (closedBox l u) μ (alphaBBUniform f l u α) := by
  have hd := differentiable_underestimator_on_box (l := l) (u := u) (α := fun _ ↦ α) hf
  rw [← alphaBBUniform_def] at hd
  refine strongConvexOn_of_hessianOperator_ge (convex_closedBox l u) hd.1 hd.2 fun x hx v ↦ ?_
  rw [inner_hessianOperator_alphaBBUniform l u α (hf x hx).1 (hf x hx).2 v]
  have hH := isHermitian_hessianMatrix_of_differentiableAt (hf x hx).1 (hf x hx).2
  have heig : Matrix.minEigenvalue (hessianMatrix f x) * ‖v‖ ^ 2 ≤
      ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := by
    rw [Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hH,
      inner_hessianOperator_eq_dotProduct (hf x hx).1 (hf x hx).2 v v]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, dotProduct,
      ← pow_two] using hH.minEigenvalue_mul_dotProduct_le v.ofLp
  have hle : μ ≤ Matrix.minEigenvalue (hessianMatrix f x) + 2 * α := by linarith [hα x hx]
  nlinarith [sq_nonneg ‖v‖]

/-- **Maranas–Floudas necessity and sufficiency (coordinatewise, operator form)** on strict
boxes `∀ i, l i < u i` for locally `C²` functions. -/
theorem convexOn_alphaBBUnderestimator_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u α : Fin n → ℝ} (hlu : ∀ i, l i < u i)
    (hf : ∀ x ∈ closedBox l u, ContDiffAt ℝ 2 f x) :
    ConvexOn ℝ (closedBox l u) (alphaBBUnderestimator f l u α) ↔
      ∀ x ∈ closedBox l u, ∀ v : EuclideanSpace ℝ (Fin n),
        0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ + ∑ i : Fin n, 2 * α i * v i ^ 2 := by
  refine ⟨fun hconv x hx v ↦ ?_,
    convexOn_alphaBBUnderestimator_of_hessianOperator fun x hx ↦ contDiffAt_two_diff (hf x hx)⟩
  have hpos := hessianOperator_nonneg_of_convexOn_closedBox hlu hconv
    (fun y hy ↦ contDiffAt_alphaBBUnderestimator l u α (hf y hy)) hx v
  have hdiff := contDiffAt_two_diff (hf x hx)
  rwa [inner_hessianOperator_alphaBBUnderestimator l u α hdiff.1 hdiff.2 v] at hpos

/-- **Maranas–Floudas necessity and sufficiency (coordinatewise, matrix PSD form)** on strict
boxes `∀ i, l i < u i` for locally `C²` functions. -/
theorem convexOn_alphaBBUnderestimator_iff_posSemidef {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u α : Fin n → ℝ} (hlu : ∀ i, l i < u i)
    (hf : ∀ x ∈ closedBox l u, ContDiffAt ℝ 2 f x) :
    ConvexOn ℝ (closedBox l u) (alphaBBUnderestimator f l u α) ↔
      ∀ x ∈ closedBox l u,
        (hessianMatrix f x + Matrix.diagonal (fun i ↦ 2 * α i)).PosSemidef := by
  refine ⟨fun hconv x hx ↦ ?_,
    convexOn_alphaBBUnderestimator_of_posSemidef fun x hx ↦ contDiffAt_two_diff (hf x hx)⟩
  have hH : (hessianMatrix f x + Matrix.diagonal (fun i ↦ 2 * α i)).IsHermitian :=
    (isHermitian_hessianMatrix (hf x hx)).add
      (Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ rfl))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  have hdiff := contDiffAt_two_diff (hf x hx)
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add,
    ← inner_hessianOperator_eq_dotProduct hdiff.1 hdiff.2 (WithLp.toLp 2 v) (WithLp.toLp 2 v)]
  have hpos := (convexOn_alphaBBUnderestimator_iff hlu hf).mp hconv x hx (WithLp.toLp 2 v)
  have hdiag : v ⬝ᵥ ((Matrix.diagonal fun i ↦ 2 * α i) *ᵥ v) =
      ∑ i : Fin n, 2 * α i * v i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiag]; exact hpos

/-- **Maranas–Floudas necessity and sufficiency (uniform, operator form)** on strict boxes
`∀ i, l i < u i`. -/
theorem convexOn_alphaBBUniform_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {l u : Fin n → ℝ} {α : ℝ} (hlu : ∀ i, l i < u i)
    (hf : ∀ x ∈ closedBox l u, ContDiffAt ℝ 2 f x) :
    ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α) ↔
      ∀ x ∈ closedBox l u, ∀ v : EuclideanSpace ℝ (Fin n),
        0 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ + 2 * α * ‖v‖ ^ 2 := by
  rw [alphaBBUniform_def, convexOn_alphaBBUnderestimator_iff hlu hf]
  refine forall₃_congr fun x _ v ↦ by rw [sum_two_mul_sq_eq]

/-- **Maranas–Floudas necessity and sufficiency (uniform, `Matrix.minEigenvalue` form)** on
strict boxes `∀ i, l i < u i` in positive dimension `[NeZero n]`. -/
theorem convexOn_alphaBBUniform_iff_minEigenvalue [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ} {α : ℝ} (hlu : ∀ i, l i < u i)
    (hf : ∀ x ∈ closedBox l u, ContDiffAt ℝ 2 f x) :
    ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α) ↔
      ∀ x ∈ closedBox l u, -Matrix.minEigenvalue (hessianMatrix f x) / 2 ≤ α := by
  refine ⟨fun hconv x hx ↦ ?_,
    convexOn_alphaBBUniform_of_minEigenvalue fun x hx ↦ contDiffAt_two_diff (hf x hx)⟩
  have hpsd := (convexOn_alphaBBUnderestimator_iff_posSemidef hlu hf).mp
    (by simpa only [alphaBBUniform_def] using hconv) x hx
  have heq_mat : hessianMatrix f x + Matrix.diagonal (fun _ ↦ 2 * α) =
      hessianMatrix f x + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hsym : (hessianMatrix f x + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
    ((isHermitian_hessianMatrix (hf x hx)).add
      (Matrix.isHermitian_one.smul (star_trivial _))).isSymm
  rw [heq_mat, ← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym,
    Matrix.minEigenvalue_add_smul_one] at hpsd
  linarith

/-- **Maranas–Floudas convex underestimator characterization (pointwise form)**: on a strict box
`∀ i, l i < u i` in positive dimension `[NeZero n]`, `alphaBBUniform f l u α` is a convex
underestimator with `0 ≤ α` if and only if
`max 0 (-Matrix.minEigenvalue (hessianMatrix f x) / 2) ≤ α` for all `x ∈ closedBox l u`. -/
theorem nonneg_and_convexOn_alphaBBUniform_iff [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ} {α : ℝ} (hlu : ∀ i, l i < u i)
    (hf : ∀ x ∈ closedBox l u, ContDiffAt ℝ 2 f x) :
    (0 ≤ α ∧ ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α)) ↔
      ∀ x ∈ closedBox l u, max 0 (-Matrix.minEigenvalue (hessianMatrix f x) / 2) ≤ α := by
  rw [convexOn_alphaBBUniform_iff_minEigenvalue hlu hf]
  refine ⟨fun ⟨h0, hmin⟩ x hx ↦ max_le h0 (hmin x hx), fun h ↦ ?_⟩
  have hm := midpoint_mem_closedBox fun i ↦ (hlu i).le
  exact ⟨(le_max_left 0 _).trans (h _ hm), fun x hx ↦ (le_max_right 0 _).trans (h x hx)⟩

/-- **Maranas–Floudas convex underestimator threshold formula (infimum form)**: on a strict
compact box `∀ i, l i < u i` in positive dimension `[NeZero n]`, `0 ≤ α` and
`ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α)` hold simultaneously if and only if
`max 0 (-sInf ((fun x ↦ Matrix.minEigenvalue (hessianMatrix f x)) '' closedBox l u) / 2) ≤ α`.
-/
theorem nonneg_and_convexOn_alphaBBUniform_iff_sInf [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ} {α : ℝ} (hlu : ∀ i, l i < u i)
    (hf : ∀ x ∈ closedBox l u, ContDiffAt ℝ 2 f x) :
    (0 ≤ α ∧ ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α)) ↔
      max 0 (-(sInf ((fun x ↦ Matrix.minEigenvalue (hessianMatrix f x)) '' closedBox l u)) / 2) ≤
        α := by
  rw [nonneg_and_convexOn_alphaBBUniform_iff hlu hf]
  have hcont : ContinuousOn (fun x ↦ Matrix.minEigenvalue (hessianMatrix f x)) (closedBox l u) := by
    intro x hx
    exact (Matrix.continuous_minEigenvalue.continuousAt.comp
      (continuousAt_hessianMatrix (hf x hx))).continuousWithinAt
  have hne : (closedBox l u).Nonempty := nonempty_closedBox fun i ↦ (hlu i).le
  obtain ⟨x₀, hx₀, hx₀_min⟩ := (isCompact_closedBox l u).exists_isMinOn hne hcont
  have hbdd : BddBelow ((fun x ↦ Matrix.minEigenvalue (hessianMatrix f x)) '' closedBox l u) := by
    refine ⟨Matrix.minEigenvalue (hessianMatrix f x₀), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hx₀_min hy
  have hsInf : sInf ((fun x ↦ Matrix.minEigenvalue (hessianMatrix f x)) '' closedBox l u) =
      Matrix.minEigenvalue (hessianMatrix f x₀) := by
    refine le_antisymm (csInf_le hbdd ⟨x₀, hx₀, rfl⟩) (le_csInf (hne.image _) ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hx₀_min hy
  rw [hsInf]
  refine ⟨fun h ↦ h x₀ hx₀, fun h x hx ↦ ?_⟩
  have hle : Matrix.minEigenvalue (hessianMatrix f x₀) ≤
      Matrix.minEigenvalue (hessianMatrix f x) := hx₀_min hx
  exact (max_le_max_left 0 (by linarith)).trans h

/-! ### 3. First-Order and Second-Order Lipschitz Sufficiency Criteria -/

/-- **First-order `L`-smooth strong-convexity criterion**: if `f` has `L`-Lipschitz gradient `g`
(`TauCeti.HasLipschitzGrad L f g`), then `alphaBBUniform f l u α` is `(2 * α - L)`-strongly
convex on `closedBox l u` for every `α : ℝ` (without requiring second differentiability). -/
theorem strongConvexOn_alphaBBUniform_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (l u : Fin n → ℝ) (α : ℝ) (hf : TauCeti.HasLipschitzGrad L f g) :
    StrongConvexOn (closedBox l u) (2 * α - L) (alphaBBUniform f l u α) := by
  let g_α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ g x + α • (2 • x - WithLp.toLp 2 (l + u))
  have hg_α : ∀ x ∈ closedBox l u, HasGradientAt (alphaBBUniform f l u α) (g_α x) x := by
    intro x _
    rw [alphaBBUniform_def]
    have hf_grad : HasGradientAt f (g x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (hf.hasFDerivAt x).congr_fderiv (by ext v; simp)
    have h := hasGradientAt_alphaBBUnderestimator (l := l) (u := u) (α := fun _ ↦ α) hf_grad
    convert h using 1
    ext i
    simp only [g_α, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Pi.add_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt (convex_closedBox l u) hg_α]
  intro x _ y _
  have hdiff : g_α y - g_α x = (g y - g x) + (2 * α) • (y - x) := by
    ext i
    simp only [g_α, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcs : -(L * ‖y - x‖ ^ 2) ≤ ⟪g y - g x, y - x⟫_ℝ := by
    have h1 := abs_real_inner_le_norm (g y - g x) (y - x)
    have h2 : ‖g y - g x‖ * ‖y - x‖ ≤ L * ‖y - x‖ ^ 2 := by
      nlinarith [hf.lipschitz y x, norm_nonneg (y - x)]
    linarith [(abs_le.1 (h1.trans h2)).1]
  nlinarith

/-- **First-order `L`-smooth convexity criterion**: if `f` has `L`-Lipschitz gradient `g` and
`L / 2 ≤ α`, then `alphaBBUniform f l u α` is convex on `closedBox l u`. -/
theorem convexOn_alphaBBUniform_of_hasLipschitzGrad {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {l u : Fin n → ℝ} {α : ℝ} (hf : TauCeti.HasLipschitzGrad L f g) (hα : L / 2 ≤ α) :
    ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α) :=
  strongConvexOn_zero.mp ((strongConvexOn_alphaBBUniform_of_hasLipschitzGrad l u α hf).mono
    (by linarith))

/-- **Lipschitz-Hessian midpoint convexity criterion**: in positive dimension `[NeZero n]`, if
`∀ i, l i ≤ u i`, `f` has `ρ`-Lipschitz Hessian (`PaperLib.Optimization.HasLipschitzHessian ρ f`),
and
`(-Matrix.minEigenvalue (hessianMatrix f m) + ρ * (Metric.diam (closedBox l u) / 2)) / 2 ≤ α`
at the box midpoint `m`, then `alphaBBUniform f l u α` is convex on `closedBox l u`. -/
theorem convexOn_alphaBBUniform_of_hasLipschitzHessian [NeZero n] {ρ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {l u : Fin n → ℝ} {α : ℝ}
    (hlu : ∀ i, l i ≤ u i) (hf : PaperLib.Optimization.HasLipschitzHessian ρ f)
    (hα : let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (l i + u i) / 2)
      (-Matrix.minEigenvalue (hessianMatrix f m) + ρ * (Metric.diam (closedBox l u) / 2)) / 2 ≤
        α) :
    ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u α) := by
  dsimp only at hα
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (l i + u i) / 2)
  have hf_diff : ∀ y, DifferentiableAt ℝ f y := hf.differentiable
  have hg_diff : ∀ y, DifferentiableAt ℝ (gradient f) y := hf.differentiable_gradient
  have hdiff : ∀ x ∈ closedBox l u,
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (gradient f) x :=
    fun x _ ↦ ⟨Eventually.of_forall hf_diff, hg_diff x⟩
  refine convexOn_alphaBBUniform_of_hessianOperator hdiff fun x hx v ↦ ?_
  have hHm : (hessianMatrix f m).IsHermitian :=
    isHermitian_hessianMatrix_of_differentiableAt (Eventually.of_forall hf_diff) (hg_diff m)
  have heig : Matrix.minEigenvalue (hessianMatrix f m) * ‖v‖ ^ 2 ≤
      ⟪TauCeti.hessianOperator f m v, v⟫_ℝ := by
    rw [Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hHm,
      inner_hessianOperator_eq_dotProduct (Eventually.of_forall hf_diff) (hg_diff m) v v]
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, dotProduct,
      ← pow_two] using hHm.minEigenvalue_mul_dotProduct_le v.ofLp
  have hosc : |⟪TauCeti.hessianOperator f x v - TauCeti.hessianOperator f m v, v⟫_ℝ| ≤
      ρ * (Metric.diam (closedBox l u) / 2) * ‖v‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm
      (TauCeti.hessianOperator f x v - TauCeti.hessianOperator f m v) v
    have h2 : ‖TauCeti.hessianOperator f x v - TauCeti.hessianOperator f m v‖ ≤
        ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f m‖ * ‖v‖ :=
      (TauCeti.hessianOperator f x - TauCeti.hessianOperator f m).le_opNorm v
    have h3 : ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f m‖ ≤
        ρ * (Metric.diam (closedBox l u) / 2) :=
      (hf.lipschitz_hessian x m).trans (mul_le_mul_of_nonneg_left
        (norm_sub_midpoint_le_half_diam hlu hx) hf.nonneg)
    have h4 : ‖TauCeti.hessianOperator f x v - TauCeti.hessianOperator f m v‖ * ‖v‖ ≤
        (ρ * (Metric.diam (closedBox l u) / 2) * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg v)))
        (norm_nonneg v)
    exact h1.trans (h4.trans_eq (by ring))
  rw [inner_sub_left] at hosc
  have hdiff_le := (abs_le.1 hosc).1
  nlinarith [sq_nonneg ‖v‖]

end MaranasFloudas

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma contDiff_quadSaddle :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 ^ 2) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2)

private lemma hasGradientAt_quadSaddle (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2)
      (WithLp.toLp 2 ![2 * x 0, -2 * x 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)]
  have hd0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hd1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2)
      ((x 0 • (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          x 0 • (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) -
        (x 1 • (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          x 1 • (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) x := by
    convert (hd0.fun_mul hd0).fun_sub (hd1.fun_mul hd1) using 1
    · ext y; simp [pow_two]
    · simp
  refine hsub.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma hessianMatrix_quadSaddle (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2) x =
      Matrix.diagonal ![2, -2] := by
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2) =
      fun y ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![2, -2]) y := by
    ext y i
    rw [(hasGradientAt_quadSaddle y).gradient]
    have hcoord := congrArg (fun z : Fin 2 → ℝ ↦ z i)
      (Matrix.ofLp_toEuclideanCLM (n := Fin 2) (Matrix.diagonal ![2, -2]) y)
    rw [Matrix.mulVec_diagonal] at hcoord
    rw [hcoord]
    fin_cases i <;> simp
  have hf : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 - z 1 ^ 2) y :=
    Filter.Eventually.of_forall fun y ↦ (hasGradientAt_quadSaddle y).differentiableAt
  have hg_fderiv : HasFDerivAt
      (gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![2, -2])) x := by
    rw [hgrad]
    exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (Matrix.diagonal ![2, -2])).hasFDerivAt
  have hH : TauCeti.hessianOperator (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2) x =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (Matrix.diagonal ![2, -2]) := by
    rw [← TauCeti.fderiv_gradient, hg_fderiv.fderiv]
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ))
  rw [toEuclideanCLM_hessianMatrix hf hg_fderiv.differentiableAt, hH]

private lemma minEigenvalue_hessianMatrix_quadSaddle (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.minEigenvalue
      (hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 - y 1 ^ 2) x) = -2 := by
  rw [hessianMatrix_quadSaddle, Matrix.minEigenvalue_diagonal]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2)))
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num)

/-- **Positive `Fin 2` witness**: on `[0, 1]²`, the nonconvex saddle `f(x) = x₀² - x₁²` has
Hessian minimum eigenvalue `-2`, is not convex on `[0, 1]²`, and its uniform `αBB` underestimator
with `α = 1` simplifies to `2 * x₀² - x₀ - x₁`, is convex, and underestimates `f` on `[0, 1]²`.
-/
theorem alphaBB_quad_saddle_convex_witness_fin_two :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 - x 1 ^ 2
    let l : Fin 2 → ℝ := fun _ ↦ 0
    let u : Fin 2 → ℝ := fun _ ↦ 1
    (∀ x : EuclideanSpace ℝ (Fin 2), Matrix.minEigenvalue (hessianMatrix f x) = -2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        alphaBBUniform f l u 1 x = 2 * x 0 ^ 2 - x 0 - x 1) ∧
      ConvexOn ℝ (closedBox l u) (alphaBBUniform f l u 1) ∧
      (∀ x ∈ closedBox l u, alphaBBUniform f l u 1 x ≤ f x) ∧
      ¬ ConvexOn ℝ (closedBox l u) f := by
  intro f l u
  refine ⟨minEigenvalue_hessianMatrix_quadSaddle, fun x ↦ by
      simp only [alphaBBUniform_apply, Fin.sum_univ_two, l, u, f]; ring,
    convexOn_alphaBBUniform_of_minEigenvalue
      (fun x _ ↦ contDiffAt_two_diff (contDiff_quadSaddle.contDiffAt (x := x)))
      (fun x _ ↦ by rw [minEigenvalue_hessianMatrix_quadSaddle]; norm_num),
    fun x hx ↦ alphaBBUniform_le zero_le_one hx, fun hconv ↦ ?_⟩
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have ha : a ∈ closedBox l u := fun i ↦ by fin_cases i <;> simp [l, u, a]
  have hb : b ∈ closedBox l u := fun i ↦ by fin_cases i <;> simp [l, u, b]
  have hineq := hconv.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : f ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) = -(1 / 4 : ℝ) := by
    simp [f, a, b]; norm_num
  have hval : (1 / 2 : ℝ) • f a + (1 / 2 : ℝ) • f b = -(1 / 2 : ℝ) := by simp [f, a, b]
  linarith

/-- **Sharpness witness (`α < 1`)**: on `[0, 1]²`, `alphaBBUniform` for `f(x) = x₀² - x₁²` fails
convexity whenever `α < 1`. -/
theorem not_convexOn_alphaBB_quad_saddle_of_lt_one {α : ℝ} (hα : α < 1) :
    ¬ ConvexOn ℝ (closedBox (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1))
      (alphaBBUniform (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 ^ 2)
        (fun _ ↦ 0) (fun _ ↦ 1) α) := by
  intro hconv
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBox (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1) :=
    fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hle := (convexOn_alphaBBUniform_iff_minEigenvalue (fun _ ↦ zero_lt_one)
    fun x _ ↦ contDiff_quadSaddle.contDiffAt (x := x)).mp hconv 0 h0
  rw [minEigenvalue_hessianMatrix_quadSaddle] at hle; linarith

/-- **Sharpness witness (`α = 1 / 2`)**: on `[0, 1]²`, `alphaBBUniform` with `α = 1 / 2` for
`f(x) = x₀² - x₁²` fails convexity. -/
theorem not_convexOn_alphaBB_quad_saddle_half_fin_two :
    ¬ ConvexOn ℝ (closedBox (fun _ : Fin 2 ↦ 0) (fun _ : Fin 2 ↦ 1))
      (alphaBBUniform (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 ^ 2)
        (fun _ ↦ 0) (fun _ ↦ 1) (1 / 2)) :=
  not_convexOn_alphaBB_quad_saddle_of_lt_one (by norm_num)

/-- **Coordinatewise `αBB` witness**: on `[0, 1]²`, taking `α = ![0, 1]` yields the tighter
convex underestimator `x₀² - x₁` of `x₀² - x₁²`. -/
theorem alphaBB_nonuniform_tighter_witness_fin_two :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 - x 1 ^ 2
    let l : Fin 2 → ℝ := fun _ ↦ 0
    let u : Fin 2 → ℝ := fun _ ↦ 1
    let α : Fin 2 → ℝ := ![0, 1]
    (∀ x : EuclideanSpace ℝ (Fin 2), alphaBBUnderestimator f l u α x = x 0 ^ 2 - x 1) ∧
      ConvexOn ℝ (closedBox l u) (alphaBBUnderestimator f l u α) ∧
      (∀ x ∈ closedBox l u, alphaBBUnderestimator f l u α x ≤ f x) ∧
      (∀ x ∈ closedBox l u, alphaBBUniform f l u 1 x ≤ alphaBBUnderestimator f l u α x) := by
  intro f l u α
  refine ⟨fun x ↦ by
      simp only [alphaBBUnderestimator_apply, Fin.sum_univ_two, l, u, α, f,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
    convexOn_alphaBBUnderestimator_of_hessianOperator
      (fun x _ ↦ contDiffAt_two_diff (contDiff_quadSaddle.contDiffAt (x := x))) fun x _ v ↦ ?_,
    fun x hx ↦ alphaBBUnderestimator_le (fun i ↦ by fin_cases i <;> norm_num [α]) hx,
    fun x hx ↦ by
      rw [alphaBBUniform_def]
      exact alphaBBUnderestimator_le_of_le (fun i ↦ by fin_cases i <;> norm_num [α]) hx⟩
  have hdiff := contDiffAt_two_diff (contDiff_quadSaddle.contDiffAt (x := x))
  have hq : ⟪TauCeti.hessianOperator f x v, v⟫_ℝ = 2 * v 0 ^ 2 - 2 * v 1 ^ 2 := by
    rw [inner_hessianOperator_eq_dotProduct hdiff.1 hdiff.2 v v, hessianMatrix_quadSaddle]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  rw [hq, Fin.sum_univ_two]; simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (v 0)]

/-- **Degenerate-box boundary witness**: on the single-point box `closedBox 0 0 = {0}`,
`alphaBBUniform` for `f(x) = x₀² - x₁²` with `α = 0` is vacuously convex even though `0 < 1`,
confirming that the strictness hypothesis `∀ i, l i < u i` is essential in the Maranas–Floudas
converse theorem. -/
theorem convexOn_alphaBBUniform_degenerate_box_witness_fin_two :
    ConvexOn ℝ (closedBox (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ))
      (alphaBBUniform (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 - x 1 ^ 2) 0 0 0) := by
  refine ⟨convex_closedBox 0 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : x = 0 := by ext i; exact le_antisymm (hx i).2 (hx i).1
  have hy0 : y = 0 := by ext i; exact le_antisymm (hy i).2 (hy i).1
  subst hx0 hy0; simp

end Witnesses

end Optimization
