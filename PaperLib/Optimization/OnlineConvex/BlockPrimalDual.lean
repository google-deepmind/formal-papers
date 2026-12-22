module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Blockwise Primal-Dual Online Convex Optimization Bounds

Reusable primitives for blockwise primal-dual online convex optimization over dependent Euclidean
product spaces `PiLp 2 E` and dual box domains `[0, Λ_max]^m`:

1. **Single-block embeddings (`Optimization.blockSingle`)**: coordinate-block injection
   `WithLp.toLp 2 (Pi.single i v)` in `PiLp 2 E`, coordinate evaluation, linearity, `ℓ²`-norm
   isometry, and left/right inner-product identities.
2. **Block gradients (`Optimization.blockGradient`)**: blockwise components `(gradient f x) i` of
   Hilbert-space gradients on `PiLp 2 E`, coordinate norm bounds, and `ℓ²` squared-norm
   decomposition.
3. **Blockwise projected updates onto `Optimization.productSet`**: coordinate-splitting formula
   `Optimization.metricProj_productSet_sub_blockSingle` showing that a single-block step changes
   only the updated coordinate block, and the one-step squared-distance bound
   `Optimization.norm_metricProj_sub_blockSingle_sq_le`.
4. **First-order convexity and Lipschitz-gradient inequalities**: tangent-plane lower bound
   `Optimization.add_inner_gradient_sub_le_of_convexOn` on arbitrary convex subsets, Lipschitz
   continuity from bounded gradients `Optimization.abs_sub_le_of_convexOn_norm_gradient_le`, and
   smoothness bounds `Optimization.inner_gradient_sub_le_of_lipschitz` and
   `Optimization.norm_blockGradient_sub_le_of_lipschitz`.
5. **Dual box projections (`Optimization.dualBox`) and unclipped constraint bounds**: geometry and
   `√m * Λ_max` norm bound on `[0, Λ_max]^m`, explicit coordinatewise box projection formula
   `Optimization.metricProj_dualBox_apply`, one-step dual drift inequality
   `Optimization.norm_metricProj_dualBox_sub_sq_le`, pseudo-gradient norm bound
   `Optimization.norm_blockPseudoGradient_le`, and the telescoping cumulative constraint bound
   `Optimization.sum_le_div_alpha_of_unclipped_dualBox` when dual updates do not clip above
   `Λ_max`.
6. **Step-size power-law identities and counterexamples**: algebraic identities for
   `α = (T : ℝ) ^ (-c)` (`Optimization.inv_tpow_neg_eq`, `Optimization.tpow_neg_mul_nat_eq`)
   and sharpness counterexamples for upper dual-box clipping and convexity.

## Main declarations

- **Single-block embeddings**: `Optimization.blockSingle`, `Optimization.blockSingle_def`,
  `Optimization.blockSingle_apply_self`, `Optimization.blockSingle_apply_of_ne`,
  `Optimization.blockSingle_apply_of_ne'`, `Optimization.blockSingle_apply`,
  `Optimization.blockSingle_zero`, `Optimization.blockSingle_add`, `Optimization.blockSingle_smul`,
  `Optimization.blockSingle_neg`, `Optimization.blockSingle_sub`, `Optimization.norm_blockSingle`,
  `Optimization.inner_blockSingle_left`, `Optimization.inner_blockSingle_right`.
- **Blockwise gradients**: `Optimization.blockGradient`, `Optimization.blockGradient_def`,
  `Optimization.blockGradient_apply`, `Optimization.norm_blockGradient_le`,
  `Optimization.sum_norm_blockGradient_sq`, `Optimization.inner_blockGradient_eq`,
  `Optimization.inner_gradient_eq_sum_blockGradient`.
- **Blockwise projected steps**: `Optimization.metricProj_productSet_sub_blockSingle`,
  `Optimization.metricProj_productSet_sub_blockSingle_self`,
  `Optimization.metricProj_productSet_sub_blockSingle_of_ne`,
  `Optimization.norm_metricProj_sub_sq_le`, `Optimization.norm_metricProj_sub_blockSingle_sq_le`.
- **Convexity and smoothness gradient inequalities**:
  `Optimization.add_inner_gradient_sub_le_of_convexOn`,
  `Optimization.abs_sub_le_of_convexOn_norm_gradient_le`,
  `Optimization.abs_sub_le_of_convexOn_differentiableOn_norm_gradient_le`,
  `Optimization.inner_gradient_sub_le_of_lipschitz`,
  `Optimization.inner_gradient_sub_apply_le_of_lipschitz`,
  `Optimization.norm_blockGradient_sub_le_of_lipschitz`.
- **Dual box projections and constraint bounds**: `Optimization.dualBox`,
  `Optimization.dualBox_def`, `Optimization.mem_dualBox_iff`, `Optimization.nonempty_dualBox`,
  `Optimization.isClosed_dualBox`, `Optimization.convex_dualBox`,
  `Optimization.norm_le_sqrt_mul_of_mem_dualBox`, `Optimization.metricProj_dualBox_apply`,
  `Optimization.metricProj_dualBox_apply_eq_min_max`,
  `Optimization.norm_metricProj_dualBox_sub_sq_le`, `Optimization.norm_blockPseudoGradient_le`,
  `Optimization.sum_le_div_alpha_of_unclipped_dualBox`,
  `Optimization.sum_le_div_alpha_of_unclipped_dualBox_fin`.
- **Step-size power-law identities**: `Optimization.inv_tpow_neg_eq`,
  `Optimization.div_tpow_neg_eq`, `Optimization.tpow_neg_mul_nat_eq`.
- **Sharpness counterexamples**:
  `Optimization.exists_dualBox_clipped_gt_div_alpha`,
  `Optimization.exists_nonconvex_not_inner_gradient_sub_le`.

## References

* Zhaoye Pan, Haozhe Lei, Fan Zuo, Zilin Bian, Tao Li, *Distributed Online Convex Optimization
  with Nonseparable Costs and Constraints*, arXiv:2602.10452 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Optimization

/-! ### Single-block embeddings in `PiLp 2 E` -/

section BlockSingle

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}

/-- Embed a local vector `v : E i` into the `i`-th coordinate block of `PiLp 2 E`, padding all
other blocks with `0`. -/
@[expose] def blockSingle [∀ i, Zero (E i)] (i : ι) (v : E i) : PiLp 2 E :=
  WithLp.toLp 2 (Pi.single i v)

/-- Definitional unfolding of `Optimization.blockSingle`. -/
theorem blockSingle_def [∀ i, Zero (E i)] (i : ι) (v : E i) :
    blockSingle i v = WithLp.toLp 2 (Pi.single i v) := rfl

private lemma blockSingle_eq_piLpSingle [∀ i, Zero (E i)] (i : ι) (v : E i) :
    blockSingle i v = PiLp.single 2 i v := rfl

/-- Evaluating `blockSingle i v` at its own block `i` returns `v`. -/
@[simp, grind =]
theorem blockSingle_apply_self [∀ i, Zero (E i)] (i : ι) (v : E i) :
    blockSingle i v i = v :=
  Pi.single_eq_same i v

/-- Evaluating `blockSingle i v` at a distinct block `j ≠ i` returns `0`. -/
@[simp]
theorem blockSingle_apply_of_ne [∀ i, Zero (E i)] {i j : ι} (hij : j ≠ i) (v : E i) :
    blockSingle i v j = 0 :=
  Pi.single_eq_of_ne hij v

/-- Evaluating `blockSingle i v` at a distinct block `i ≠ j` returns `0`. -/
theorem blockSingle_apply_of_ne' [∀ i, Zero (E i)] {i j : ι} (hij : i ≠ j) (v : E i) :
    blockSingle i v j = 0 :=
  Pi.single_eq_of_ne' hij v

/-- Coordinatewise formula for `blockSingle i v`. -/
theorem blockSingle_apply [∀ i, Zero (E i)] (i j : ι) (v : E i) :
    blockSingle i v j = if h : j = i then h ▸ v else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- `blockSingle i 0` vanishes in `PiLp 2 E`. -/
@[simp]
theorem blockSingle_zero [∀ i, AddCommGroup (E i)] (i : ι) :
    (blockSingle i (0 : E i) : PiLp 2 E) = 0 := by
  rw [blockSingle_eq_piLpSingle, PiLp.single_eq_zero_iff]

/-- Additivity of `blockSingle i` in the block vector. -/
theorem blockSingle_add [∀ i, AddCommGroup (E i)] (i : ι) (u v : E i) :
    blockSingle i (u + v) = blockSingle i u + blockSingle i v :=
  PiLp.single_add 2 i

/-- Scalar homogeneity of `blockSingle i`. -/
theorem blockSingle_smul [∀ i, NormedAddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (i : ι) (c : ℝ) (v : E i) :
    blockSingle i (c • v) = c • blockSingle i v := by
  ext j
  rw [PiLp.smul_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

/-- Negation of `blockSingle i v`. -/
theorem blockSingle_neg [∀ i, AddCommGroup (E i)] (i : ι) (v : E i) :
    blockSingle i (-v) = -blockSingle i v :=
  PiLp.single_neg 2 i

/-- Subtraction of `blockSingle i`. -/
theorem blockSingle_sub [∀ i, AddCommGroup (E i)] (i : ι) (u v : E i) :
    blockSingle i (u - v) = blockSingle i u - blockSingle i v :=
  PiLp.single_sub 2 i

section NormInner

variable [Fintype ι] [∀ i, NormedAddCommGroup (E i)]

/-- The `ℓ²`-product norm of `blockSingle i v` equals `‖v‖`. -/
@[simp]
theorem norm_blockSingle (i : ι) (v : E i) : ‖blockSingle i v‖ = ‖v‖ := by
  rw [blockSingle_eq_piLpSingle, PiLp.norm_single]

variable [∀ i, InnerProductSpace ℝ (E i)]

/-- Inner product of `blockSingle i v` on the left with `x : PiLp 2 E`. -/
@[simp]
theorem inner_blockSingle_left (i : ι) (v : E i) (x : PiLp 2 E) :
    ⟪blockSingle i v, x⟫_ℝ = ⟪v, x i⟫_ℝ := by
  rw [PiLp.inner_apply]
  exact (Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)).trans (by simp)

/-- Inner product of `x : PiLp 2 E` with `blockSingle i v` on the right. -/
@[simp]
theorem inner_blockSingle_right (x : PiLp 2 E) (i : ι) (v : E i) :
    ⟪x, blockSingle i v⟫_ℝ = ⟪x i, v⟫_ℝ := by
  rw [real_inner_comm, inner_blockSingle_left, real_inner_comm]

end NormInner

end BlockSingle

/-! ### Blockwise gradients in `PiLp 2 E` -/

section BlockGradient

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- The `i`-th coordinate block `(gradient f x) i` of the Hilbert-space gradient of
`f : PiLp 2 E → ℝ` at `x : PiLp 2 E`. -/
@[expose] noncomputable def blockGradient (f : PiLp 2 E → ℝ) (i : ι) (x : PiLp 2 E) : E i :=
  (gradient f x) i

/-- Definitional unfolding of `Optimization.blockGradient`. -/
theorem blockGradient_def (f : PiLp 2 E → ℝ) (i : ι) (x : PiLp 2 E) :
    blockGradient f i x = (gradient f x) i := rfl

/-- Coordinate application of `Optimization.blockGradient`. -/
@[simp, grind =]
theorem blockGradient_apply (f : PiLp 2 E → ℝ) (i : ι) (x : PiLp 2 E) :
    blockGradient f i x = (gradient f x) i := rfl

/-- Each block gradient norm is bounded above by the full gradient norm. -/
theorem norm_blockGradient_le (f : PiLp 2 E → ℝ) (i : ι) (x : PiLp 2 E) :
    ‖blockGradient f i x‖ ≤ ‖gradient f x‖ := by
  rw [blockGradient_apply]
  exact PiLp.norm_apply_le (gradient f x) i

/-- The sum of squared block gradient norms equals the squared full gradient norm. -/
theorem sum_norm_blockGradient_sq (f : PiLp 2 E → ℝ) (x : PiLp 2 E) :
    ∑ i : ι, ‖blockGradient f i x‖ ^ 2 = ‖gradient f x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Pairing `blockGradient f i x` with `d : E i` equals pairing `gradient f x` with
`blockSingle i d`. -/
theorem inner_blockGradient_eq [DecidableEq ι] (f : PiLp 2 E → ℝ) (i : ι)
    (x : PiLp 2 E) (d : E i) :
    ⟪blockGradient f i x, d⟫_ℝ = ⟪gradient f x, blockSingle i d⟫_ℝ := by
  rw [inner_blockSingle_right, blockGradient_apply]

/-- Full gradient inner product `⟪gradient f x, v⟫_ℝ` decomposed as a sum over blocks. -/
theorem inner_gradient_eq_sum_blockGradient (f : PiLp 2 E → ℝ) (x v : PiLp 2 E) :
    ⟪gradient f x, v⟫_ℝ = ∑ i : ι, ⟪blockGradient f i x, v i⟫_ℝ := by
  rw [PiLp.inner_apply]
  rfl

end BlockGradient

/-! ### Blockwise projected gradient steps onto `productSet` -/

section BlockProjectedStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Updating a feasible point `u ∈ productSet X` along a single block step `- α • blockSingle i d`
and projecting back onto `productSet X` updates only the `i`-th coordinate block. -/
theorem metricProj_productSet_sub_blockSingle {X : ∀ k, Set (E k)}
    (hX : ∀ k, (X k).Nonempty ∧ IsClosed (X k) ∧ Convex ℝ (X k))
    {u : PiLp 2 E} (hu : u ∈ productSet X) (α : ℝ) (i : ι) (d : E i) (j : ι) :
    metricProj (productSet X) (u - α • blockSingle i d) j =
      if h : j = i then h ▸ metricProj (X i) (u i - α • d) else u j := by
  rw [metricProj_productSet (fun k ↦ (hX k).1) (fun k ↦ (hX k).2.1) (fun k ↦ (hX k).2.2)]
  split_ifs with hij
  · subst hij
    simp [PiLp.sub_apply, PiLp.smul_apply]
  · simp [PiLp.sub_apply, PiLp.smul_apply, hij, metricProj_eq_self (hu j)]

/-- Updated-block evaluation of `metricProj (productSet X) (u - α • blockSingle i d)`. -/
theorem metricProj_productSet_sub_blockSingle_self {X : ∀ k, Set (E k)}
    (hX : ∀ k, (X k).Nonempty ∧ IsClosed (X k) ∧ Convex ℝ (X k))
    {u : PiLp 2 E} (hu : u ∈ productSet X) (α : ℝ) (i : ι) (d : E i) :
    metricProj (productSet X) (u - α • blockSingle i d) i =
      metricProj (X i) (u i - α • d) := by
  rw [metricProj_productSet_sub_blockSingle hX hu α i d i, dite_eq_left rfl]

/-- Unchanged-block evaluation of `metricProj (productSet X) (u - α • blockSingle i d)` for
`j ≠ i`. -/
theorem metricProj_productSet_sub_blockSingle_of_ne {X : ∀ k, Set (E k)}
    (hX : ∀ k, (X k).Nonempty ∧ IsClosed (X k) ∧ Convex ℝ (X k))
    {u : PiLp 2 E} (hu : u ∈ productSet X) (α : ℝ) {i j : ι} (hij : j ≠ i) (d : E i) :
    metricProj (productSet X) (u - α • blockSingle i d) j = u j := by
  rw [metricProj_productSet_sub_blockSingle hX hu α i d j, dite_eq_right hij]

/-- Squared-distance non-expansiveness of `metricProj Ω` relative to any `x_star ∈ Ω`.
When `Ω` is nonempty, closed, and convex this is the standard projection inequality; otherwise
`metricProj Ω` defaults to `id`, for which the inequality holds trivially. -/
theorem norm_metricProj_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} {x_star : H} (hx_star : x_star ∈ Ω) (z : H) :
    ‖metricProj Ω z - x_star‖ ^ 2 ≤ ‖z - x_star‖ ^ 2 := by
  have hlip : ‖metricProj Ω z - x_star‖ ≤ ‖z - x_star‖ := by
    have h := (lipschitzWith_one_metricProj Ω).norm_sub_le z x_star
    simpa [metricProj_eq_self hx_star] using h
  exact sq_le_sq' (by linarith [norm_nonneg (metricProj Ω z - x_star), norm_nonneg (z - x_star)])
    hlip

/-- One-step squared-distance bound for a projected single-block gradient step onto `productSet X`
relative to any feasible comparator `x_star ∈ productSet X`. (When `productSet X` is not nonempty,
closed, and convex, `metricProj (productSet X)` defaults to `id`.) -/
theorem norm_metricProj_sub_blockSingle_sq_le {X : ∀ k, Set (E k)}
    (u : PiLp 2 E) (α : ℝ) (i : ι) (d : E i)
    {x_star : PiLp 2 E} (hx_star : x_star ∈ productSet X) :
    ‖metricProj (productSet X) (u - α • blockSingle i d) - x_star‖ ^ 2 ≤
      ‖u - x_star‖ ^ 2 - 2 * α * ⟪d, u i - x_star i⟫_ℝ + α ^ 2 * ‖d‖ ^ 2 := by
  calc
    ‖metricProj (productSet X) (u - α • blockSingle i d) - x_star‖ ^ 2
        ≤ ‖(u - α • blockSingle i d) - x_star‖ ^ 2 :=
      norm_metricProj_sub_sq_le hx_star (u - α • blockSingle i d)
    _ = ‖(u - x_star) - α • blockSingle i d‖ ^ 2 := by rw [sub_right_comm]
    _ = ‖u - x_star‖ ^ 2 - 2 * ⟪u - x_star, α • blockSingle i d⟫_ℝ +
          ‖α • blockSingle i d‖ ^ 2 := norm_sub_sq_real _ _
    _ = ‖u - x_star‖ ^ 2 - 2 * α * ⟪d, u i - x_star i⟫_ℝ + α ^ 2 * ‖d‖ ^ 2 := by
      rw [inner_smul_right, inner_blockSingle_right, PiLp.sub_apply,
        real_inner_comm (u i - x_star i) d, norm_smul, norm_blockSingle, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring

end BlockProjectedStep

/-! ### Convexity and smoothness gradient inequalities on inner product spaces -/

section ConvexAndSmoothGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order convexity inequality on an arbitrary convex subset `S`: if `f` is convex on `S`
and differentiable at `x ∈ S`, then `f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y` for all `y ∈ S`. -/
theorem add_inner_gradient_sub_le_of_convexOn {S : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hdiff : DifferentiableAt ℝ f x) :
    f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    intro t ht
    have hconv := hf.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt] at hconv
    have hmul : f (x + t • (y - x)) - f x ≤ t * (f y - f x) := by linarith
    calc
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ t⁻¹ * (t * (f y - f x)) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.1.le)
      _ = f y - f x := by field_simp [ht.1.ne']
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const (y - x)
    simpa using h.const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪gradient f x, y - x⟫_ℝ 0 := by
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hdiff.hasFDerivAt
    have hc := hf0.comp_hasDerivAt 0 hline
    rwa [← inner_gradient_left] at hc
  have htend := hcomp.tendsto_slope_zero_right
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at htend
  have hlim : ⟪gradient f x, y - x⟫_ℝ ≤ f y - f x :=
    le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  linarith

/-- Lipschitz bound on a convex set `S` from bounded gradients: if `f` is convex on `S`,
differentiable at every point of `S`, and `‖gradient f z‖ ≤ G` for all `z ∈ S`, then
`|f x - f y| ≤ G * ‖x - y‖` for all `x, y ∈ S`. -/
theorem abs_sub_le_of_convexOn_norm_gradient_le {S : Set E} {f : E → ℝ} {G : ℝ}
    (hf : ConvexOn ℝ S f) (hdiff : ∀ z ∈ S, DifferentiableAt ℝ f z)
    (hG : ∀ z ∈ S, ‖gradient f z‖ ≤ G) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ G * ‖x - y‖ := by
  have h1 : f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y :=
    add_inner_gradient_sub_le_of_convexOn hf hx hy (hdiff x hx)
  have h2 : f y + ⟪gradient f y, x - y⟫_ℝ ≤ f x :=
    add_inner_gradient_sub_le_of_convexOn hf hy hx (hdiff y hy)
  have hb1 : -⟪gradient f x, y - x⟫_ℝ ≤ G * ‖x - y‖ := by
    rw [← inner_neg_right, neg_sub]
    calc
      ⟪gradient f x, x - y⟫_ℝ ≤ ‖gradient f x‖ * ‖x - y‖ := real_inner_le_norm _ _
      _ ≤ G * ‖x - y‖ := mul_le_mul_of_nonneg_right (hG x hx) (norm_nonneg _)
  have hb2 : -⟪gradient f y, x - y⟫_ℝ ≤ G * ‖x - y‖ := by
    rw [← inner_neg_right, neg_sub, norm_sub_rev]
    calc
      ⟪gradient f y, y - x⟫_ℝ ≤ ‖gradient f y‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ G * ‖y - x‖ := mul_le_mul_of_nonneg_right (hG y hy) (norm_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lipschitz bound on an open convex set `S` from `DifferentiableOn ℝ f S` and bounded
gradients `‖gradient f z‖ ≤ G`. -/
theorem abs_sub_le_of_convexOn_differentiableOn_norm_gradient_le {S : Set E} {f : E → ℝ} {G : ℝ}
    (hS : IsOpen S) (hf : ConvexOn ℝ S f) (hdiff : DifferentiableOn ℝ f S)
    (hG : ∀ z ∈ S, ‖gradient f z‖ ≤ G) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ G * ‖x - y‖ :=
  abs_sub_le_of_convexOn_norm_gradient_le hf
    (fun _ hz ↦ hdiff.differentiableAt (hS.mem_nhds hz)) hG hx hy

/-- Gradient difference norm bound for functions with `L`-Lipschitz gradient:
`‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖`. -/
theorem inner_gradient_sub_le_of_lipschitz {f : E → ℝ} {L : NNReal}
    (hL : LipschitzWith L (gradient f)) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  simpa [dist_eq_norm] using hL.dist_le_mul x y

/-- Inner-product pairing bound on gradient differences for functions with `L`-Lipschitz gradient:
`⟪gradient f x - gradient f y, z⟫_ℝ ≤ L * ‖x - y‖ * ‖z‖`. -/
theorem inner_gradient_sub_apply_le_of_lipschitz {f : E → ℝ} {L : NNReal}
    (hL : LipschitzWith L (gradient f)) (x y z : E) :
    ⟪gradient f x - gradient f y, z⟫_ℝ ≤ (L : ℝ) * ‖x - y‖ * ‖z‖ :=
  (real_inner_le_norm (gradient f x - gradient f y) z).trans
    (mul_le_mul_of_nonneg_right (inner_gradient_sub_le_of_lipschitz hL x y) (norm_nonneg z))

/-- Blockwise gradient Lipschitz bound on `PiLp 2 E`: if `gradient f` is `L`-Lipschitz, then
`‖blockGradient f i x - blockGradient f i y‖ ≤ L * ‖x - y‖`. -/
theorem norm_blockGradient_sub_le_of_lipschitz {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {f : PiLp 2 E → ℝ} {L : NNReal} (hL : LipschitzWith L (gradient f))
    (i : ι) (x y : PiLp 2 E) :
    ‖blockGradient f i x - blockGradient f i y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  have hpi : blockGradient f i x - blockGradient f i y = (gradient f x - gradient f y) i := rfl
  rw [hpi]
  exact (PiLp.norm_apply_le (gradient f x - gradient f y) i).trans
    (inner_gradient_sub_le_of_lipschitz hL x y)

end ConvexAndSmoothGradient

/-! ### Dual box projections and unclipped cumulative constraint bounds -/

section DualBox

/-- Dual box `[0, Λ_max]^m` inside `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def dualBox (m : ℕ) (Λ_max : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  productSet fun _ : Fin m ↦ Set.Icc (0 : ℝ) Λ_max

/-- Definitional unfolding of `Optimization.dualBox`. -/
theorem dualBox_def (m : ℕ) (Λ_max : ℝ) :
    dualBox m Λ_max = productSet fun _ : Fin m ↦ Set.Icc (0 : ℝ) Λ_max := rfl

/-- Coordinatewise membership characterization of `Optimization.dualBox`. -/
theorem mem_dualBox_iff {m : ℕ} {Λ_max : ℝ} {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ dualBox m Λ_max ↔ ∀ k : Fin m, 0 ≤ lam k ∧ lam k ≤ Λ_max := Iff.rfl

/-- `dualBox m Λ_max` is nonempty whenever `0 ≤ Λ_max`. -/
theorem nonempty_dualBox {m : ℕ} {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max) :
    (dualBox m Λ_max).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, hΛ⟩⟩

/-- `dualBox m Λ_max` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_dualBox (m : ℕ) (Λ_max : ℝ) : IsClosed (dualBox m Λ_max) :=
  isClosed_productSet fun _ ↦ isClosed_Icc

/-- `dualBox m Λ_max` is convex in `EuclideanSpace ℝ (Fin m)`. -/
theorem convex_dualBox (m : ℕ) (Λ_max : ℝ) : Convex ℝ (dualBox m Λ_max) :=
  convex_productSet fun _ ↦ convex_Icc 0 Λ_max

/-- Euclidean norm bound on `dualBox m Λ_max`: every `lam ∈ dualBox m Λ_max` satisfies
`‖lam‖ ≤ Real.sqrt m * Λ_max` whenever `0 ≤ Λ_max`. -/
theorem norm_le_sqrt_mul_of_mem_dualBox {m : ℕ} {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max)
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ dualBox m Λ_max) :
    ‖lam‖ ≤ Real.sqrt m * Λ_max := by
  have hsq : ‖lam‖ ^ 2 ≤ (Real.sqrt m * Λ_max) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc
      ∑ k : Fin m, ‖lam k‖ ^ 2 = ∑ k : Fin m, (lam k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _ : Fin m, Λ_max ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk := (mem_dualBox_iff.mp hlam) k
        exact sq_le_sq' (by linarith) hk.2
      _ = (m : ℝ) * Λ_max ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg m) hΛ)

private lemma metricProj_Icc_zero {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max) (t : ℝ) :
    metricProj (Set.Icc (0 : ℝ) Λ_max) t = max (min t Λ_max) 0 := by
  symm
  have hne : (Set.Icc (0 : ℝ) Λ_max).Nonempty := ⟨0, le_rfl, hΛ⟩
  rw [eq_metricProj_iff hne isClosed_Icc (convex_Icc 0 Λ_max)]
  refine ⟨⟨le_max_right _ _, max_le (min_le_right _ _) hΛ⟩, fun y hy ↦ ?_⟩
  rcases hy with ⟨hy0, hyΛ⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  rcases le_total t 0 with ht0 | ht0
  · rw [min_eq_left (ht0.trans hΛ), max_eq_right ht0]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht0) (sub_nonneg.mpr hy0)
  · rcases le_total t Λ_max with htΛ | htΛ
    · rw [min_eq_left htΛ, max_eq_left ht0, sub_self, zero_mul]
    · rw [min_eq_right htΛ, max_eq_left hΛ]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htΛ) (sub_nonpos.mpr hyΛ)

/-- Coordinatewise formula for metric projection onto `dualBox m Λ_max`: when `0 ≤ Λ_max`,
`(metricProj (dualBox m Λ_max) lam) k = max (min (lam k) Λ_max) 0`. -/
theorem metricProj_dualBox_apply {m : ℕ} {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max)
    (lam : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    metricProj (dualBox m Λ_max) lam k = max (min (lam k) Λ_max) 0 := by
  have hne : ∀ _ : Fin m, (Set.Icc (0 : ℝ) Λ_max).Nonempty := fun _ ↦ ⟨0, le_rfl, hΛ⟩
  rw [dualBox_def, metricProj_productSet hne (fun _ ↦ isClosed_Icc) (fun _ ↦ convex_Icc 0 Λ_max)]
  exact metricProj_Icc_zero hΛ (lam k)

/-- Equivalent `min (max (lam k) 0) Λ_max` coordinatewise formula for projection onto
`dualBox m Λ_max`. -/
theorem metricProj_dualBox_apply_eq_min_max {m : ℕ} {Λ_max : ℝ} (hΛ : 0 ≤ Λ_max)
    (lam : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    metricProj (dualBox m Λ_max) lam k = min (max (lam k) 0) Λ_max := by
  rw [metricProj_dualBox_apply hΛ]
  rcases le_total (lam k) 0 with h0 | h0
  · simp only [min_eq_left (h0.trans hΛ), max_eq_right h0, min_eq_left hΛ]
  · rcases le_total (lam k) Λ_max with hΛ' | hΛ'
    · simp only [min_eq_left hΛ', max_eq_left h0]
    · simp only [min_eq_right hΛ', max_eq_left hΛ, max_eq_left h0]

/-- One-step squared-distance bound for a projected dual ascent step onto `dualBox m Λ_max`
relative to any dual comparator `lam_star ∈ dualBox m Λ_max`. -/
theorem norm_metricProj_dualBox_sub_sq_le {m : ℕ} {Λ_max : ℝ}
    (lam : EuclideanSpace ℝ (Fin m)) (α : ℝ) (g : EuclideanSpace ℝ (Fin m))
    {lam_star : EuclideanSpace ℝ (Fin m)} (hlam_star : lam_star ∈ dualBox m Λ_max) :
    ‖metricProj (dualBox m Λ_max) (lam + α • g) - lam_star‖ ^ 2 ≤
      ‖lam - lam_star‖ ^ 2 + 2 * α * ⟪g, lam - lam_star⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
  calc
    ‖metricProj (dualBox m Λ_max) (lam + α • g) - lam_star‖ ^ 2
        ≤ ‖(lam + α • g) - lam_star‖ ^ 2 :=
      norm_metricProj_sub_sq_le hlam_star (lam + α • g)
    _ = ‖(lam - lam_star) + α • g‖ ^ 2 := by rw [add_sub_right_comm]
    _ = ‖lam - lam_star‖ ^ 2 + 2 * ⟪lam - lam_star, α • g⟫_ℝ + ‖α • g‖ ^ 2 :=
      norm_add_sq_real _ _
    _ = ‖lam - lam_star‖ ^ 2 + 2 * α * ⟪g, lam - lam_star⟫_ℝ + α ^ 2 * ‖g‖ ^ 2 := by
      rw [inner_smul_right, real_inner_comm (lam - lam_star) g, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring

/-- Norm bound on the blockwise primal Lagrangian pseudo-gradient
`blockGradient f i x + ∑ k : Fin m, lam k • blockGradient (g k) i x` when `lam ∈ dualBox m Λ_max`.
-/
theorem norm_blockPseudoGradient_le {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {m : ℕ} {Λ_max G_f G_g : ℝ} (hΛ : 0 ≤ Λ_max) (hGg : 0 ≤ G_g)
    (f : PiLp 2 E → ℝ) (g : Fin m → PiLp 2 E → ℝ) (i : ι) (x : PiLp 2 E)
    {lam : EuclideanSpace ℝ (Fin m)} (hlam : lam ∈ dualBox m Λ_max)
    (hf : ‖gradient f x‖ ≤ G_f) (hg : ∑ k : Fin m, ‖gradient (g k) x‖ ^ 2 ≤ G_g ^ 2) :
    ‖blockGradient f i x + ∑ k : Fin m, lam k • blockGradient (g k) i x‖ ≤
      G_f + Real.sqrt m * Λ_max * G_g := by
  have htri : ‖blockGradient f i x + ∑ k : Fin m, lam k • blockGradient (g k) i x‖ ≤
      ‖blockGradient f i x‖ + ∑ k : Fin m, ‖lam k • blockGradient (g k) i x‖ := by
    calc
      ‖blockGradient f i x + ∑ k : Fin m, lam k • blockGradient (g k) i x‖
          ≤ ‖blockGradient f i x‖ + ‖∑ k : Fin m, lam k • blockGradient (g k) i x‖ :=
        norm_add_le _ _
      _ ≤ ‖blockGradient f i x‖ + ∑ k : Fin m, ‖lam k • blockGradient (g k) i x‖ := by
        gcongr
        exact norm_sum_le _ _
  have hf_blk : ‖blockGradient f i x‖ ≤ G_f := (norm_blockGradient_le f i x).trans hf
  have hsum_cs : ∑ k : Fin m, ‖lam k • blockGradient (g k) i x‖ ≤
      ‖lam‖ * Real.sqrt (∑ k : Fin m, ‖blockGradient (g k) i x‖ ^ 2) := by
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦ |lam k|
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦ ‖blockGradient (g k) i x‖
    have huv : ∑ k : Fin m, ‖lam k • blockGradient (g k) i x‖ = ⟪u, v⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, mul_comm]
    have hu_norm : ‖u‖ = ‖lam‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [u]
    have hv_norm : ‖v‖ = Real.sqrt (∑ k : Fin m, ‖blockGradient (g k) i x‖ ^ 2) := by
      rw [PiLp.norm_eq_of_L2]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ ?_)
      simp [v]
    rw [huv, ← hu_norm, ← hv_norm]
    exact real_inner_le_norm u v
  have hg_blk : Real.sqrt (∑ k : Fin m, ‖blockGradient (g k) i x‖ ^ 2) ≤ G_g := by
    refine Real.sqrt_le_iff.mpr ⟨hGg, ?_⟩
    calc
      ∑ k : Fin m, ‖blockGradient (g k) i x‖ ^ 2 ≤ ∑ k : Fin m, ‖gradient (g k) x‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hnn : 0 ≤ ‖blockGradient (g k) i x‖ + ‖gradient (g k) x‖ :=
          add_nonneg (norm_nonneg _) (norm_nonneg _)
        exact sq_le_sq' (by linarith) (norm_blockGradient_le (g k) i x)
      _ ≤ G_g ^ 2 := hg
  have hlam_norm := norm_le_sqrt_mul_of_mem_dualBox hΛ hlam
  have hmul : ‖lam‖ * Real.sqrt (∑ k : Fin m, ‖blockGradient (g k) i x‖ ^ 2) ≤
      (Real.sqrt m * Λ_max) * G_g :=
    mul_le_mul hlam_norm hg_blk (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg m) hΛ)
  linarith

/-- Telescoping cumulative constraint bound for unclipped projected dual updates onto
`dualBox m Λ_max`: if `0 ≤ Λ_max`, `0 < α`, dual iterates start at `0` in coordinate `k`,
consensus preserves the agent sum `∑ i, lam_hat i t k = ∑ i, lam i t k`, and no step clips above
`Λ_max` (`lam_hat i t k + α * g t (xhat i t) k ≤ Λ_max`), then
`∑ t ∈ Finset.range T, (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, g t (xhat i t) k ≤ Λ_max / α`. -/
theorem sum_le_div_alpha_of_unclipped_dualBox {ι X : Type*} [Fintype ι] [Nonempty ι]
    {m : ℕ} {Λ_max α : ℝ} (hΛ : 0 ≤ Λ_max) (hα : 0 < α) (T : ℕ)
    (lam lam_hat : ι → ℕ → EuclideanSpace ℝ (Fin m)) (xhat : ι → ℕ → X)
    (g : ℕ → X → EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (hlam0 : ∀ i, lam i 0 k = 0)
    (hupdate : ∀ t < T, ∀ i,
      lam i (t + 1) = metricProj (dualBox m Λ_max) (lam_hat i t + α • g t (xhat i t)))
    (hsum : ∀ t < T, ∑ i : ι, lam_hat i t k = ∑ i : ι, lam i t k)
    (hunclip : ∀ t < T, ∀ i, lam_hat i t k + α * g t (xhat i t) k ≤ Λ_max) :
    ∑ t ∈ Finset.range T, (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, g t (xhat i t) k ≤
      Λ_max / α := by
  have hstep : ∀ t < T,
      α * ∑ i : ι, g t (xhat i t) k ≤ (∑ i : ι, lam i (t + 1) k) - ∑ i : ι, lam i t k := by
    intro t ht
    have hpt : ∀ i : ι, lam_hat i t k + α * g t (xhat i t) k ≤ lam i (t + 1) k := by
      intro i
      have hup := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v k) (hupdate t ht i)
      rw [metricProj_dualBox_apply hΛ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        min_eq_left (hunclip t ht i)] at hup
      rw [hup]
      exact le_max_left _ 0
    have hsum_step : ∑ i : ι, (lam_hat i t k + α * g t (xhat i t) k) ≤
        ∑ i : ι, lam i (t + 1) k :=
      Finset.sum_le_sum fun i _ ↦ hpt i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum t ht] at hsum_step
    linarith
  have htel : α * ∑ t ∈ Finset.range T, ∑ i : ι, g t (xhat i t) k ≤
      ∑ i : ι, lam i T k := by
    rw [Finset.mul_sum]
    calc
      ∑ t ∈ Finset.range T, α * ∑ i : ι, g t (xhat i t) k
          ≤ ∑ t ∈ Finset.range T, ((∑ i : ι, lam i (t + 1) k) - ∑ i : ι, lam i t k) :=
        Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = (∑ i : ι, lam i T k) - ∑ i : ι, lam i 0 k :=
        Finset.sum_range_sub (fun t ↦ ∑ i : ι, lam i t k) T
      _ = ∑ i : ι, lam i T k := by simp [hlam0]
  have htop : ∀ i : ι, lam i T k ≤ Λ_max := by
    intro i
    cases T with
    | zero =>
      rw [hlam0 i]
      exact hΛ
    | succ t =>
      rw [hupdate t (Nat.lt_succ_self t) i]
      exact ((metricProj_mem (nonempty_dualBox hΛ) (isClosed_dualBox m Λ_max)
        (convex_dualBox m Λ_max) _) k).2
  have hsum_top : ∑ i : ι, lam i T k ≤ (Fintype.card ι : ℝ) * Λ_max := by
    calc
      ∑ i : ι, lam i T k ≤ ∑ _ : ι, Λ_max := Finset.sum_le_sum fun i _ ↦ htop i
      _ = (Fintype.card ι : ℝ) * Λ_max := by simp
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Finset.mul_sum, one_div, inv_mul_le_iff₀ hNpos]
  rw [div_eq_mul_inv, mul_comm Λ_max α⁻¹]
  have hcomb : α * ∑ t ∈ Finset.range T, ∑ i : ι, g t (xhat i t) k ≤
      (Fintype.card ι : ℝ) * Λ_max := htel.trans hsum_top
  calc
    ∑ t ∈ Finset.range T, ∑ i : ι, g t (xhat i t) k
        = α⁻¹ * (α * ∑ t ∈ Finset.range T, ∑ i : ι, g t (xhat i t) k) := by
          field_simp [hα.ne']
    _ ≤ α⁻¹ * ((Fintype.card ι : ℝ) * Λ_max) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hα.le)
    _ = (Fintype.card ι : ℝ) * (α⁻¹ * Λ_max) := by ring

/-- Specialization of `sum_le_div_alpha_of_unclipped_dualBox` to `N` agents indexed by `Fin N`. -/
theorem sum_le_div_alpha_of_unclipped_dualBox_fin {X : Type*}
    {N m : ℕ} (hN : 0 < N) {Λ_max α : ℝ} (hΛ : 0 ≤ Λ_max) (hα : 0 < α) (T : ℕ)
    (lam lam_hat : Fin N → ℕ → EuclideanSpace ℝ (Fin m)) (xhat : Fin N → ℕ → X)
    (g : ℕ → X → EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (hlam0 : ∀ i, lam i 0 k = 0)
    (hupdate : ∀ t < T, ∀ i,
      lam i (t + 1) = metricProj (dualBox m Λ_max) (lam_hat i t + α • g t (xhat i t)))
    (hsum : ∀ t < T, ∑ i : Fin N, lam_hat i t k = ∑ i : Fin N, lam i t k)
    (hunclip : ∀ t < T, ∀ i, lam_hat i t k + α * g t (xhat i t) k ≤ Λ_max) :
    ∑ t ∈ Finset.range T, (1 / (N : ℝ)) * ∑ i : Fin N, g t (xhat i t) k ≤ Λ_max / α := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  simpa using sum_le_div_alpha_of_unclipped_dualBox hΛ hα T lam lam_hat xhat g k
    hlam0 hupdate hsum hunclip

end DualBox

/-! ### Step-size negative-power algebraic identities -/

section StepSizePowerIdentities

/-- Reciprocal identity for negative real powers of a natural number horizon `T`:
`(1 : ℝ) / (T : ℝ) ^ (-c) = (T : ℝ) ^ c`. -/
theorem inv_tpow_neg_eq (T : ℕ) (c : ℝ) :
    (1 : ℝ) / (T : ℝ) ^ (-c) = (T : ℝ) ^ c := by
  rw [Real.rpow_neg (Nat.cast_nonneg T), one_div, inv_inv]

/-- Quotient identity for negative real powers of `T`:
`a / (T : ℝ) ^ (-c) = a * (T : ℝ) ^ c`. -/
theorem div_tpow_neg_eq (a : ℝ) (T : ℕ) (c : ℝ) :
    a / (T : ℝ) ^ (-c) = a * (T : ℝ) ^ c := by
  rw [div_eq_mul_one_div, inv_tpow_neg_eq]

/-- Horizon-product identity for negative real powers of `T` when `1 ≤ T`:
`(T : ℝ) ^ (-c) * (T : ℝ) = (T : ℝ) ^ (1 - c)`. -/
theorem tpow_neg_mul_nat_eq {T : ℕ} (hT : 1 ≤ T) (c : ℝ) :
    (T : ℝ) ^ (-c) * (T : ℝ) = (T : ℝ) ^ (1 - c) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  calc
    (T : ℝ) ^ (-c) * (T : ℝ) = (T : ℝ) ^ (-c) * (T : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
    _ = (T : ℝ) ^ (-c + 1) := (Real.rpow_add hTpos (-c) 1).symm
    _ = (T : ℝ) ^ (1 - c) := by rw [neg_add_eq_sub]

end StepSizePowerIdentities

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma hasGradientAt_of_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {v x : E}
    (hf : HasFDerivAt f (innerSL ℝ v) x) : HasGradientAt f v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

private lemma hasGradientAt_norm_sq_add_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasGradientAt (fun z : E ↦ ‖z‖ ^ 2 + ⟪c, z⟫_ℝ) ((2 : ℝ) • x + c) x := by
  refine hasGradientAt_of_hasFDerivAt_innerSL ?_
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := (innerSL ℝ c).hasFDerivAt (x := x)
  refine (h1.add h2).congr_fderiv ?_
  ext w
  simp

/-- Concrete non-vacuity witness on `Fin 2` exercising `blockSingle`, `blockGradient`,
`metricProj_productSet_sub_blockSingle`, `norm_metricProj_sub_blockSingle_sq_le`,
`add_inner_gradient_sub_le_of_convexOn`, `inner_gradient_sub_le_of_lipschitz`, `dualBox`,
`metricProj_dualBox_apply`, `norm_le_sqrt_mul_of_mem_dualBox`,
`sum_le_div_alpha_of_unclipped_dualBox_fin`, `inv_tpow_neg_eq`, and `tpow_neg_mul_nat_eq`. -/
theorem blockPrimalDual_finTwo_witness :
    let X : ∀ _ : Fin 2, Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ) / 2, -(1 / 2)]
    let x_star : EuclideanSpace ℝ (Fin 2) := 0
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -2]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 + ⟪c, z⟫_ℝ
    let d : ℝ := blockGradient f 0 u
    let u_next : EuclideanSpace ℝ (Fin 2) :=
      metricProj (productSet X) (u - (1 / 2 : ℝ) • blockSingle 0 d)
    let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    u ∈ productSet X ∧
      x_star ∈ productSet X ∧
      d = 2 ∧
      u_next = WithLp.toLp 2 ![-(1 / 2 : ℝ), -(1 / 2)] ∧
      ‖u_next - x_star‖ ^ 2 ≤
        ‖u - x_star‖ ^ 2 - 2 * (1 / 2 : ℝ) * ⟪d, u 0 - x_star 0⟫_ℝ +
          (1 / 2 : ℝ) ^ 2 * ‖d‖ ^ 2 ∧
      f u + ⟪gradient f u, x_star - u⟫_ℝ ≤ f x_star ∧
      LipschitzWith 2 (gradient f) ∧
      lam₀ ∈ dualBox 2 3 ∧
      ‖lam₀‖ ≤ Real.sqrt 2 * 3 ∧
      metricProj (dualBox 2 3) (WithLp.toLp 2 ![(-1 : ℝ), 4]) =
        WithLp.toLp 2 ![(0 : ℝ), 3] ∧
      (1 : ℝ) / (4 : ℕ) ^ (-(1 / 2 : ℝ)) = (4 : ℕ) ^ (1 / 2 : ℝ) ∧
      (4 : ℕ) ^ (-(1 / 2 : ℝ)) * ((4 : ℕ) : ℝ) = (4 : ℕ) ^ (1 - (1 / 2 : ℝ)) := by
  intro X u x_star c f d u_next lam₀
  have hX : ∀ k : Fin 2, (X k).Nonempty ∧ IsClosed (X k) ∧ Convex ℝ (X k) :=
    fun _ ↦ ⟨⟨0, by change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num⟩,
      isClosed_Icc, convex_Icc (-1) 1⟩
  have hu : u ∈ productSet X := fun k ↦ by
    fin_cases k
    · change (1 : ℝ) / 2 ∈ Set.Icc (-1 : ℝ) 1; norm_num
    · change -(1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
  have hx_star : x_star ∈ productSet X := fun k ↦ by
    dsimp [X, x_star]
    norm_num
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2), gradient f z = (2 : ℝ) • z + c :=
    fun z ↦ (hasGradientAt_norm_sq_add_inner c z).gradient
  have hd_eq : d = 2 := by
    change blockGradient f 0 u = 2
    rw [blockGradient_apply, hgrad u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num [u, c]
  have hu_next : u_next = WithLp.toLp 2 ![-(1 / 2 : ℝ), -(1 / 2)] := by
    have hu_next_def : u_next =
        metricProj (productSet X) (u - (1 / 2 : ℝ) • blockSingle 0 (2 : ℝ)) := by
      dsimp only [u_next]
      rw [hd_eq]
    rw [hu_next_def]
    ext j
    rw [metricProj_productSet_sub_blockSingle hX hu (1 / 2) 0 (2 : ℝ) j]
    fin_cases j <;> dsimp
    · have hmem : u 0 - (1 / 2 : ℝ) * 2 ∈ X 0 := by
        change (1 : ℝ) / 2 - (1 / 2 : ℝ) * 2 ∈ Set.Icc (-1 : ℝ) 1
        norm_num
      rw [metricProj_eq_self hmem]
      norm_num [u]
    · simp [u]
  have hstep_le : ‖u_next - x_star‖ ^ 2 ≤
      ‖u - x_star‖ ^ 2 - 2 * (1 / 2 : ℝ) * ⟪d, u 0 - x_star 0⟫_ℝ +
        (1 / 2 : ℝ) ^ 2 * ‖d‖ ^ 2 :=
    norm_metricProj_sub_blockSingle_sq_le u (1 / 2) 0 d hx_star
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have hnorm : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hid : ‖a • x + b • y‖ ^ 2 =
          a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right]
        simp only [starRingEnd_apply, star_trivial]
        have ha1 : a ^ 2 - a = -(a * b) := by nlinarith
        have hb1 : b ^ 2 - b = -(a * b) := by nlinarith
        linear_combination ‖x‖ ^ 2 * ha1 + ‖y‖ ^ 2 * hb1
      have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hlin : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪c, z⟫_ℝ) :=
      (innerₗ (EuclideanSpace ℝ (Fin 2)) c).convexOn convex_univ
    exact hnorm.add hlin
  have hf_tan : f u + ⟪gradient f u, x_star - u⟫_ℝ ≤ f x_star :=
    add_inner_gradient_sub_le_of_convexOn hf_conv (Set.mem_univ u) (Set.mem_univ x_star)
      (hasGradientAt_norm_sq_add_inner c u).differentiableAt
  have hf_lip : LipschitzWith 2 (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, hgrad x, hgrad y]
    have hsub : ((2 : ℝ) • x + c) - ((2 : ℝ) • y + c) = (2 : ℝ) • (x - y) := by module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hlam₀_mem : lam₀ ∈ dualBox 2 3 := fun k ↦ by
    fin_cases k
    · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 3; norm_num
    · change (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 3; norm_num
  have hlam₀_norm : ‖lam₀‖ ≤ Real.sqrt 2 * 3 :=
    norm_le_sqrt_mul_of_mem_dualBox (by norm_num) hlam₀_mem
  have hbox : metricProj (dualBox 2 3) (WithLp.toLp 2 ![(-1 : ℝ), 4]) =
      WithLp.toLp 2 ![(0 : ℝ), 3] := by
    ext k
    rw [metricProj_dualBox_apply (by norm_num)]
    fin_cases k <;> norm_num
  exact ⟨hu, hx_star, hd_eq, hu_next, hstep_le, hf_tan, hf_lip, hlam₀_mem, hlam₀_norm, hbox,
    inv_tpow_neg_eq 4 (1 / 2), tpow_neg_mul_nat_eq (by decide : 1 ≤ 4) (1 / 2)⟩

/-- Concrete unclipped 2-agent rollout witness on `Fin 2` exercising
`sum_le_div_alpha_of_unclipped_dualBox_fin`. -/
theorem unclipped_dualBox_finTwo_witness :
    let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ i ↦
      WithLp.toLp 2 ![(i : ℝ) + 1, 0]
    ∑ t ∈ Finset.range 1, (1 / (2 : ℝ)) * ∑ i : Fin 2, g t i 0 ≤ (3 : ℝ) / (1 / 2) := by
  intro g
  let lam : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2) := fun i t ↦
    if t = 0 then 0 else WithLp.toLp 2 ![((i : ℝ) + 1) / 2, 0]
  let lam_hat : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
  refine sum_le_div_alpha_of_unclipped_dualBox_fin (by decide : 0 < 2)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 1 / 2) 1 lam lam_hat
    (fun i _ ↦ i) g 0 ?_ ?_ ?_ ?_
  · intro i
    simp [lam]
  · intro t ht i
    have ht0 : t = 0 := Nat.lt_one_iff.mp ht
    subst ht0
    ext k
    rw [metricProj_dualBox_apply (by norm_num)]
    fin_cases k <;> dsimp
    · simp only [lam, lam_hat, g, Nat.add_one_ne_zero, ↓reduceIte]
      fin_cases i <;> norm_num
    · simp only [lam, lam_hat, g, Nat.add_one_ne_zero, ↓reduceIte]
      norm_num
  · intro t ht
    have ht0 : t = 0 := Nat.lt_one_iff.mp ht
    subst ht0
    simp [lam, lam_hat]
  · intro t ht i
    have ht0 : t = 0 := Nat.lt_one_iff.mp ht
    subst ht0
    simp only [lam_hat, g, PiLp.zero_apply, zero_add]
    fin_cases i <;> norm_num

/-- Sharpness witness for `norm_le_sqrt_mul_of_mem_dualBox` on `Fin 2`: the corner `(1, 1)` in
`dualBox 2 1` attains equality `‖lam‖ = Real.sqrt 2 * 1`. -/
theorem dualBox_norm_bound_sharp_witness :
    let lam : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    lam ∈ dualBox 2 1 ∧ ‖lam‖ = Real.sqrt 2 * 1 := by
  intro lam
  have hmem : lam ∈ dualBox 2 1 := fun k ↦ by fin_cases k <;> simp [lam]
  have hnorm : ‖lam‖ = Real.sqrt 2 * 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [lam]
    norm_num
  exact ⟨hmem, hnorm⟩

/-- Sharpness witness for the unclipped hypothesis in `sum_le_div_alpha_of_unclipped_dualBox` on
`Fin 2`: when agents' dual updates clip above `Λ_max = 1`, the average constraint sum exceeds
`Λ_max / α`. -/
theorem exists_dualBox_clipped_gt_div_alpha :
    ∃ (lam lam_hat : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1))
      (g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      (∀ i, lam i 0 0 = 0) ∧
      (∀ t < 1, ∀ i,
        lam i (t + 1) = metricProj (dualBox 1 1) (lam_hat i t + (1 : ℝ) • g t i)) ∧
      (∀ t < 1, ∑ i : Fin 2, lam_hat i t 0 = ∑ i : Fin 2, lam i t 0) ∧
      ¬ (∀ t < 1, ∀ i, lam_hat i t 0 + 1 * g t i 0 ≤ 1) ∧
      (1 : ℝ) / 1 < ∑ t ∈ Finset.range 1, (1 / (2 : ℝ)) * ∑ i : Fin 2, g t i 0 := by
  let lam : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ t ↦
    if t = 0 then 0 else WithLp.toLp 2 ![(1 : ℝ)]
  let lam_hat : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ i ↦
    WithLp.toLp 2 ![(i : ℝ) + 2]
  refine ⟨lam, lam_hat, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [lam]
  · intro t ht i
    have ht0 : t = 0 := Nat.lt_one_iff.mp ht
    subst ht0
    ext k
    fin_cases k
    rw [metricProj_dualBox_apply (by norm_num)]
    simp only [lam, lam_hat, g, Nat.add_one_ne_zero, ↓reduceIte]
    fin_cases i <;> norm_num
  · intro t ht
    have ht0 : t = 0 := Nat.lt_one_iff.mp ht
    subst ht0
    simp [lam, lam_hat]
  · intro hunclip
    have h0 := hunclip 0 Nat.zero_lt_one 0
    simp only [lam_hat, g, PiLp.zero_apply, zero_add, one_mul, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, CharP.cast_eq_zero, Matrix.cons_val_fin_one] at h0
    norm_num at h0
  · simp only [g, Finset.range_one, Finset.sum_singleton, Fin.sum_univ_two,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, zero_add, Nat.one_mod,
      Nat.cast_one, Matrix.cons_val_fin_one]
    norm_num

/-- Sharpness witness for convexity in `add_inner_gradient_sub_le_of_convexOn` on `Fin 2`: the
strictly concave quadratic `z ↦ -‖z‖ ^ 2` violates `f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y`. -/
theorem exists_nonconvex_not_inner_gradient_sub_le :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ -‖z‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    DifferentiableAt ℝ f x ∧ f y < f x + ⟪gradient f x, y - x⟫_ℝ := by
  intro f x y
  have hgrad : HasGradientAt f (-(2 : ℝ) • x) x := by
    refine hasGradientAt_of_hasFDerivAt_innerSL ?_
    refine (hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.congr_fderiv ?_
    ext w
    simp
  have hlt : f y < f x + ⟪gradient f x, y - x⟫_ℝ := by
    rw [hgrad.gradient]
    have hnormy : ‖y‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [y]
    simp only [f, x, smul_zero, neg_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, inner_zero_left, add_zero]
    linarith
  exact ⟨hgrad.differentiableAt, hlt⟩

end Witnesses

end Optimization
