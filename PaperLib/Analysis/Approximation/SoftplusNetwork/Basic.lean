/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-Layer Neural Network Classes on the Unit Cube

Develops the theory of bounded two-layer neural network classes on the unit cube
$[0, 1]^d \subset \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), bridging `ShallowNetwork.Params`
and `Real.rescaledSoftplus`:

1. **Unit cube and parameter metric (`unitClosedCube`, `TwoLayerNetParams`)**:
   the closed unit cube $[0, 1]^d$, parameter tuples `TwoLayerNetParams d m` with output bias,
   output weights, hidden directions, and thresholds, an explicit bridge `toShallowParams` to
   `ShallowNetwork.Params`, and an isometric equivalence `paramEquiv` with
   $\mathbb{R} \times \ell^1(\mathrm{Fin}\,m) \times (\ell^1(\mathrm{Fin}\,d))^m \times
   \ell^\infty(\mathrm{Fin}\,m)$ endowing `TwoLayerNetParams d m` with a canonical separable
   `MetricSpace` structure.
2. **Evaluation, exact gradient, and function classes**:
   `eval`, `hasGradientAt_eval`, `gradient_eval`, `hasFDerivAt_eval`, `fderiv_eval`,
   generalized admissible parameter sets `admissibleParams d m B_bias B_weight B_thresh`, and the
   function classes `twoLayerClass φ d m B_bias B_weight B_thresh` and
   `sqClass φ d m B_bias B_weight B_thresh`, together with membership of `0` (for
   $d \ge 1$ and nonnegative bounds) and emptiness sharpness at $d = 0, m \ge 1$.
3. **Uniform $W^{1,\infty}$ bounds and countable pointwise density**:
   uniform bounds $|u(x)| \le B_{\mathrm{bias}} + (1 + B_{\mathrm{thresh}} + \ln 2 / \tau)
   B_{\mathrm{weight}}$ (and $B_{\mathrm{bias}} + (2 + B_{\mathrm{thresh}}) B_{\mathrm{weight}}$
   for $\tau \ge 1$), $\|\nabla u(x)\| \le B_{\mathrm{weight}}$, and $|u(x)|^2 \le
   (B_{\mathrm{bias}} + (2 + B_{\mathrm{thresh}}) B_{\mathrm{weight}})^2$ on $[0, 1]^d$ for
   $\phi = \mathrm{sp}_\tau$, continuity in parameters, and countable sequential pointwise density
   of `twoLayerClass` and `sqClass`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.SoftplusNetwork.unitClosedCube`, `PaperLib.SoftplusNetwork.isCompact_unitClosedCube`,
  `PaperLib.SoftplusNetwork.abs_inner_le_sum_abs_of_mem_unitClosedCube`,
  `PaperLib.SoftplusNetwork.norm_le_sum_abs_ofLp`.
* `PaperLib.SoftplusNetwork.TwoLayerNetParams`, `PaperLib.SoftplusNetwork.ParamTuple`,
  `PaperLib.SoftplusNetwork.TwoLayerNetParams.toShallowParams`,
  `PaperLib.SoftplusNetwork.TwoLayerNetParams.paramEquiv`,
  `PaperLib.SoftplusNetwork.TwoLayerNetParams.isometry_paramEquiv`.
* `PaperLib.SoftplusNetwork.eval`, `PaperLib.SoftplusNetwork.eval_eq_bias_add_shallowEval`,
  `PaperLib.SoftplusNetwork.contDiff_eval`, `PaperLib.SoftplusNetwork.hasGradientAt_eval`,
  `PaperLib.SoftplusNetwork.gradient_eval`, `PaperLib.SoftplusNetwork.fderiv_eval`.
* `PaperLib.SoftplusNetwork.admissibleParams`, `PaperLib.SoftplusNetwork.twoLayerClass`,
  `PaperLib.SoftplusNetwork.sqClass`, `PaperLib.SoftplusNetwork.zero_mem_twoLayerClass`,
  `PaperLib.SoftplusNetwork.zero_mem_sqClass`.
* `PaperLib.SoftplusNetwork.abs_inner_sub_threshold_le`,
  `PaperLib.SoftplusNetwork.abs_eval_rescaledSoftplus_le`,
  `PaperLib.SoftplusNetwork.abs_eval_rescaledSoftplus_le_of_one_le`,
  `PaperLib.SoftplusNetwork.norm_gradient_eval_rescaledSoftplus_le`,
  `PaperLib.SoftplusNetwork.abs_gradient_eval_rescaledSoftplus_coord_le`,
  `PaperLib.SoftplusNetwork.max_abs_eval_norm_gradient_rescaledSoftplus_le`,
  `PaperLib.SoftplusNetwork.abs_sq_le_of_mem_sqClass`.
* `PaperLib.SoftplusNetwork.continuous_eval_params`,
  `PaperLib.SoftplusNetwork.continuous_gradient_eval_rescaledSoftplus_params`,
  `PaperLib.SoftplusNetwork.exists_countable_pointwise_tendsto_twoLayerClass`,
  `PaperLib.SoftplusNetwork.exists_countable_pointwise_tendsto_sqClass`.

## References

* A. R. Barron, *Universal approximation bounds for superpositions of a sigmoidal function*,
  IEEE Trans. Inform. Theory 39 (1993), 930–945.
* F. Cucker and S. Smale, *On the mathematical foundations of learning*, Bull. Amer. Math. Soc.
  39 (2001), 1–49.
* A. Pinkus, *Ridge Functions*, Cambridge University Press, 2015.
* M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press, 2019.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace PaperLib.SoftplusNetwork

/-! ### 1. The Closed Unit Cube $[0, 1]^d$ -/

section UnitCube

/-- The closed unit cube $[0, 1]^d \subset \mathbb{R}^d$. -/
@[expose] def unitClosedCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x.ofLp j ∈ Icc (0 : ℝ) 1}

/-- Definitional expansion of `PaperLib.SoftplusNetwork.unitClosedCube`. -/
theorem unitClosedCube_def (d : ℕ) :
    unitClosedCube d = {x | ∀ j : Fin d, x.ofLp j ∈ Icc (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_unitClosedCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitClosedCube d ↔ ∀ j : Fin d, x.ofLp j ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- The origin belongs to `unitClosedCube d`. -/
theorem zero_mem_unitClosedCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitClosedCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- `unitClosedCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitClosedCube (d : ℕ) : IsCompact (unitClosedCube d) := by
  have heq : unitClosedCube d = (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
      Set.pi Set.univ (fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_unitClosedCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  rw [heq]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isClosedEmbedding.isCompact_preimage
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- On `unitClosedCube d`, `|⟪w, x⟫_ℝ| ≤ ∑ j, |w_j|`. -/
theorem abs_inner_le_sum_abs_of_mem_unitClosedCube {d : ℕ} {w x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitClosedCube d) :
    |⟪w, x⟫_ℝ| ≤ ∑ j : Fin d, |w.ofLp j| := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  calc |∑ j : Fin d, x.ofLp j * w.ofLp j|
      ≤ ∑ j : Fin d, |x.ofLp j * w.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |x.ofLp j| * |w.ofLp j| := by simp [abs_mul]
    _ ≤ ∑ j : Fin d, 1 * |w.ofLp j| := Finset.sum_le_sum fun j _ ↦ by
        gcongr; rw [abs_of_nonneg (hx j).1]; exact (hx j).2
    _ = ∑ j : Fin d, |w.ofLp j| := by simp

/-- Euclidean $\ell^2$ norm is bounded above by the $\ell^1$ coordinate sum. -/
theorem norm_le_sum_abs_ofLp {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ≤ ∑ j : Fin d, |w.ofLp j| := by
  have hnonneg : 0 ≤ ∑ j : Fin d, |w.ofLp j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨hnonneg, ?_⟩
  simp_rw [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

end UnitCube

/-! ### 2. Two-Layer Network Parameters and Product Metric Space -/

section Parameters

/-- Parameters of a two-layer neural network of input dimension `d` and width `m` with scalar
output bias `bias`, output weights `weights`, hidden directions `dirs`, and thresholds
`thresholds`. -/
@[ext]
structure TwoLayerNetParams (d m : ℕ) where
  /-- Scalar output bias $c \in \mathbb{R}$. -/
  bias : ℝ
  /-- Output-layer weights $\gamma_i \in \mathbb{R}$. -/
  weights : Fin m → ℝ
  /-- Hidden-layer direction vectors $w_i \in \mathbb{R}^d$. -/
  dirs : Fin m → EuclideanSpace ℝ (Fin d)
  /-- Hidden-layer scalar thresholds $t_i \in \mathbb{R}$. -/
  thresholds : Fin m → ℝ

/-- Product metric model for `TwoLayerNetParams d m`:
$\mathbb{R} \times \ell^1(\mathrm{Fin}\,m) \times (\ell^1(\mathrm{Fin}\,d))^m \times
\ell^\infty(\mathrm{Fin}\,m)$. -/
abbrev ParamTuple (d m : ℕ) : Type :=
  ℝ × PiLp 1 (fun _ : Fin m ↦ ℝ) × (Fin m → PiLp 1 (fun _ : Fin d ↦ ℝ)) × (Fin m → ℝ)

namespace TwoLayerNetParams

/-- All-zero parameters for a width-`m` two-layer network on `ℝ^d`. -/
@[expose] def zero (d m : ℕ) : TwoLayerNetParams d m where
  bias := 0; weights := 0; dirs := 0; thresholds := 0

@[simp, grind =] theorem zero_bias (d m : ℕ) : (zero d m).bias = 0 := rfl

@[simp, grind =] theorem zero_weights (d m : ℕ) : (zero d m).weights = 0 := rfl

@[simp, grind =] theorem zero_dirs (d m : ℕ) : (zero d m).dirs = 0 := rfl

@[simp, grind =] theorem zero_thresholds (d m : ℕ) : (zero d m).thresholds = 0 := rfl

/-- Canonical `Inhabited` instance for `TwoLayerNetParams d m`. -/
instance instInhabited (d m : ℕ) : Inhabited (TwoLayerNetParams d m) := ⟨zero d m⟩

/-- Convert `TwoLayerNetParams d m` into `ShallowNetwork.Params d m` by setting hidden biases to
`-p.thresholds`. -/
@[expose] def toShallowParams {d m : ℕ} (p : TwoLayerNetParams d m) :
    ShallowNetwork.Params d m where
  weights := p.weights; dirs := p.dirs; biases i := -p.thresholds i

@[simp, grind =] theorem toShallowParams_weights {d m : ℕ} (p : TwoLayerNetParams d m) :
    p.toShallowParams.weights = p.weights := rfl

@[simp, grind =] theorem toShallowParams_dirs {d m : ℕ} (p : TwoLayerNetParams d m) :
    p.toShallowParams.dirs = p.dirs := rfl

@[simp, grind =] theorem toShallowParams_biases {d m : ℕ} (p : TwoLayerNetParams d m) (i : Fin m) :
    p.toShallowParams.biases i = -p.thresholds i := rfl

/-- Explicit equivalence between `TwoLayerNetParams d m` and `ParamTuple d m`. -/
@[expose] def paramEquiv (d m : ℕ) : TwoLayerNetParams d m ≃ ParamTuple d m where
  toFun p :=
    (p.bias, WithLp.toLp 1 p.weights, fun i ↦ WithLp.toLp 1 (p.dirs i).ofLp, p.thresholds)
  invFun θ :=
    { bias := θ.1, weights := θ.2.1.ofLp,
      dirs := fun i ↦ WithLp.toLp 2 (θ.2.2.1 i).ofLp, thresholds := θ.2.2.2 }
  left_inv p := by ext <;> rfl
  right_inv θ := by rcases θ with ⟨c, γ, w, t⟩; rfl

@[simp, grind =] theorem paramEquiv_apply_fst {d m : ℕ} (p : TwoLayerNetParams d m) :
    (paramEquiv d m p).1 = p.bias := rfl

@[simp, grind =] theorem paramEquiv_apply_weights {d m : ℕ} (p : TwoLayerNetParams d m) :
    (paramEquiv d m p).2.1 = WithLp.toLp 1 p.weights := rfl

@[simp, grind =] theorem paramEquiv_apply_dirs {d m : ℕ} (p : TwoLayerNetParams d m) (i : Fin m) :
    (paramEquiv d m p).2.2.1 i = WithLp.toLp 1 (p.dirs i).ofLp := rfl

@[simp, grind =] theorem paramEquiv_apply_thresholds {d m : ℕ} (p : TwoLayerNetParams d m) :
    (paramEquiv d m p).2.2.2 = p.thresholds := rfl

/-- Canonical `MetricSpace` structure on `TwoLayerNetParams d m` induced by `paramEquiv`. -/
instance instMetricSpace (d m : ℕ) : MetricSpace (TwoLayerNetParams d m) :=
  MetricSpace.induced (paramEquiv d m) (paramEquiv d m).injective inferInstance

/-- `paramEquiv d m` is an isometry onto `ParamTuple d m`. -/
theorem isometry_paramEquiv (d m : ℕ) : Isometry (paramEquiv d m) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `TwoLayerNetParams d m` has second-countable topology. -/
instance instSecondCountableTopology (d m : ℕ) :
    SecondCountableTopology (TwoLayerNetParams d m) :=
  (isometry_paramEquiv d m).isUniformInducing.isInducing.secondCountableTopology

/-- Bias distance bound from `dist p p'`. -/
theorem abs_bias_sub_le_dist {d m : ℕ} (p p' : TwoLayerNetParams d m) :
    |p.bias - p'.bias| ≤ dist p p' := by
  change dist (paramEquiv d m p).1 (paramEquiv d m p').1 ≤
    dist (paramEquiv d m p) (paramEquiv d m p')
  exact le_max_left _ _

/-- Output-weight $\ell^1$ distance bound from `dist p p'`. -/
theorem sum_abs_weights_sub_le_dist {d m : ℕ} (p p' : TwoLayerNetParams d m) :
    ∑ i : Fin m, |p.weights i - p'.weights i| ≤ dist p p' := by
  have h : dist (WithLp.toLp 1 p.weights) (WithLp.toLp 1 p'.weights) ≤ dist p p' :=
    (le_max_left _ _).trans (le_max_right _ _)
  rwa [PiLp.dist_eq_of_L1] at h

/-- Hidden-direction $\ell^1$ distance bound from `dist p p'`. -/
theorem sum_abs_dirs_sub_le_dist {d m : ℕ} (p p' : TwoLayerNetParams d m) (i : Fin m) :
    ∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| ≤ dist p p' := by
  have h1 : dist ((paramEquiv d m p).2.2.1 i) ((paramEquiv d m p').2.2.1 i) ≤
      dist (paramEquiv d m p).2.2.1 (paramEquiv d m p').2.2.1 :=
    dist_le_pi_dist (paramEquiv d m p).2.2.1 (paramEquiv d m p').2.2.1 i
  have h2 : dist (paramEquiv d m p).2.2.1 (paramEquiv d m p').2.2.1 ≤ dist p p' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h := h1.trans h2
  rw [paramEquiv_apply_dirs, paramEquiv_apply_dirs, PiLp.dist_eq_of_L1] at h
  exact h

/-- Hidden-direction Euclidean $\ell^2$ distance bound from `dist p p'`. -/
theorem norm_dirs_sub_le_dist {d m : ℕ} (p p' : TwoLayerNetParams d m) (i : Fin m) :
    ‖p.dirs i - p'.dirs i‖ ≤ dist p p' :=
  (norm_le_sum_abs_ofLp (p.dirs i - p'.dirs i)).trans (sum_abs_dirs_sub_le_dist p p' i)

/-- Threshold distance bound from `dist p p'`. -/
theorem abs_thresholds_sub_le_dist {d m : ℕ} (p p' : TwoLayerNetParams d m) (i : Fin m) :
    |p.thresholds i - p'.thresholds i| ≤ dist p p' := by
  have h1 : dist (p.thresholds i) (p'.thresholds i) ≤ dist p.thresholds p'.thresholds :=
    dist_le_pi_dist p.thresholds p'.thresholds i
  have h2 : dist p.thresholds p'.thresholds ≤ dist p p' :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  simpa [Real.dist_eq] using h1.trans h2

end TwoLayerNetParams

end Parameters

/-! ### 3. Network Evaluation, Exact Gradient, and Function Classes -/

section EvaluationAndClasses

variable {d m : ℕ}

/-- Evaluation of a two-layer neural network with activation $\phi$:
`eval φ p x = p.bias + ∑ i, p.weights i * φ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)`. -/
@[expose] def eval (φ : ℝ → ℝ) (p : TwoLayerNetParams d m) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.bias + ∑ i : Fin m, p.weights i * φ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)

/-- Definitional expansion of `PaperLib.SoftplusNetwork.eval`. -/
theorem eval_def (φ : ℝ → ℝ) (p : TwoLayerNetParams d m) (x : EuclideanSpace ℝ (Fin d)) :
    eval φ p x = p.bias + ∑ i : Fin m, p.weights i * φ (⟪p.dirs i, x⟫_ℝ - p.thresholds i) := rfl

/-- Bridge to `ShallowNetwork.eval`:
`eval φ p x = p.bias + ShallowNetwork.eval φ p.toShallowParams x`. -/
theorem eval_eq_bias_add_shallowEval (φ : ℝ → ℝ) (p : TwoLayerNetParams d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    eval φ p x = p.bias + ShallowNetwork.eval φ p.toShallowParams x := by
  rw [eval_def, ShallowNetwork.eval_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ShallowNetwork.ridgeAtom_def, TwoLayerNetParams.toShallowParams_weights,
    TwoLayerNetParams.toShallowParams_dirs, TwoLayerNetParams.toShallowParams_biases,
    sub_eq_add_neg]

@[simp, grind =] theorem eval_zero_params (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eval φ (TwoLayerNetParams.zero d m) x = 0 := by simp [eval_def]

/-- Smoothness (`C^n`) of `eval φ p` for $C^n$ activation $\phi$. -/
theorem contDiff_eval {n : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ)
    (p : TwoLayerNetParams d m) : ContDiff ℝ n (eval φ p) := by
  have heq : eval φ p = fun x ↦ p.bias + ShallowNetwork.eval φ p.toShallowParams x :=
    funext (eval_eq_bias_add_shallowEval φ p)
  rw [heq]; exact contDiff_const.add (ShallowNetwork.contDiff_eval hφ p.toShallowParams)

/-- Continuity of `eval φ p` for continuous activation $\phi$. -/
theorem continuous_eval {φ : ℝ → ℝ} (hφ : Continuous φ) (p : TwoLayerNetParams d m) :
    Continuous (eval φ p) :=
  (contDiff_eval (contDiff_zero.mpr hφ) p).continuous

/-- Exact gradient of `eval φ p` at `x` for differentiable activation $\phi$. -/
theorem hasGradientAt_eval {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (p : TwoLayerNetParams d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (eval φ p)
      (∑ i : Fin m, (p.weights i * deriv φ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)) • p.dirs i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  have hfun : eval φ p =
      fun y ↦ p.bias + ∑ i : Fin m, p.weights i * φ (⟪p.dirs i, y⟫_ℝ - p.thresholds i) :=
    funext (eval_def φ p)
  rw [hfun]
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin m, p.weights i * φ (⟪p.dirs i, y⟫_ℝ - p.thresholds i))
      (∑ i : Fin m, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        ((p.weights i * deriv φ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)) • p.dirs i)) x := by
    refine HasFDerivAt.fun_sum (𝕜 := ℝ) fun i _ ↦ ?_
    have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪p.dirs i, y⟫_ℝ - p.thresholds i)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (p.dirs i)) x := by
      have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪p.dirs i, y⟫_ℝ) =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (p.dirs i) :=
        funext fun y ↦ (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := p.dirs i) (y := y)).symm
      simpa only [hlin] using
        (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (p.dirs i)).hasFDerivAt).sub_const
          (p.thresholds i)
    have hcomp := (hφ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)).hasDerivAt.comp_hasFDerivAt x hinner
    rw [map_smul]
    simpa only [Function.comp_def, smul_smul] using hcomp.const_mul (p.weights i)
  simpa only [zero_add] using (hasFDerivAt_const p.bias x).fun_add hsum

/-- Closed-form gradient formula for `eval φ p`. -/
theorem gradient_eval {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (p : TwoLayerNetParams d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (eval φ p) x =
      ∑ i : Fin m, (p.weights i * deriv φ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)) • p.dirs i :=
  (hasGradientAt_eval hφ p x).gradient

/-- Exact Fréchet derivative of `eval φ p`. -/
theorem hasFDerivAt_eval {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (p : TwoLayerNetParams d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (eval φ p)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (eval φ p) x)) x := by
  rw [gradient_eval hφ p x]; exact (hasGradientAt_eval hφ p x).hasFDerivAt

/-- Closed-form Fréchet derivative formula for `eval φ p`. -/
theorem fderiv_eval {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (p : TwoLayerNetParams d m)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (eval φ p) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient (eval φ p) x) :=
  (hasFDerivAt_eval hφ p x).fderiv

/-- Admissible parameter set with bias bound `B_bias`, output-weight $\ell^1$ bound `B_weight`,
unit $\ell^1$ hidden directions, and threshold bound `B_thresh`:
$|c| \le B_{\mathrm{bias}}$, $\|w_i\|_1 = 1$, $|t_i| \le B_{\mathrm{thresh}}$, and
$\sum_{i=1}^m |\gamma_i| \le B_{\mathrm{weight}}$. -/
@[expose] def admissibleParams (d m : ℕ) (B_bias B_weight B_thresh : ℝ) :
    Set (TwoLayerNetParams d m) :=
  {p | |p.bias| ≤ B_bias ∧ (∀ i : Fin m, ∑ j : Fin d, |(p.dirs i).ofLp j| = 1) ∧
    (∀ i : Fin m, |p.thresholds i| ≤ B_thresh) ∧ ∑ i : Fin m, |p.weights i| ≤ B_weight}

/-- Definitional expansion of `PaperLib.SoftplusNetwork.admissibleParams`. -/
theorem admissibleParams_def (d m : ℕ) (B_bias B_weight B_thresh : ℝ) :
    admissibleParams d m B_bias B_weight B_thresh =
      {p | |p.bias| ≤ B_bias ∧ (∀ i : Fin m, ∑ j : Fin d, |(p.dirs i).ofLp j| = 1) ∧
        (∀ i : Fin m, |p.thresholds i| ≤ B_thresh) ∧ ∑ i : Fin m, |p.weights i| ≤ B_weight} :=
  rfl

@[simp, grind =] theorem mem_admissibleParams {B_bias B_weight B_thresh : ℝ}
    {p : TwoLayerNetParams d m} :
    p ∈ admissibleParams d m B_bias B_weight B_thresh ↔
      |p.bias| ≤ B_bias ∧ (∀ i : Fin m, ∑ j : Fin d, |(p.dirs i).ofLp j| = 1) ∧
        (∀ i : Fin m, |p.thresholds i| ≤ B_thresh) ∧ ∑ i : Fin m, |p.weights i| ≤ B_weight :=
  Iff.rfl

/-- Every admissible direction vector has Euclidean norm at most $1$. -/
theorem norm_dirs_le_one_of_mem_admissibleParams {B_bias B_weight B_thresh : ℝ}
    {p : TwoLayerNetParams d m} (hp : p ∈ admissibleParams d m B_bias B_weight B_thresh)
    (i : Fin m) : ‖p.dirs i‖ ≤ 1 :=
  (norm_le_sum_abs_ofLp (p.dirs i)).trans_eq (hp.2.1 i)

/-- On `unitClosedCube d`, every affine pre-activation of an admissible network lies in
$[-(1 + B_{\mathrm{thresh}}), 1 + B_{\mathrm{thresh}}]$. -/
theorem abs_inner_sub_threshold_le {B_bias B_weight B_thresh : ℝ}
    {p : TwoLayerNetParams d m} (hp : p ∈ admissibleParams d m B_bias B_weight B_thresh)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitClosedCube d) (i : Fin m) :
    |⟪p.dirs i, x⟫_ℝ - p.thresholds i| ≤ 1 + B_thresh := by
  have h1 : |⟪p.dirs i, x⟫_ℝ| ≤ 1 :=
    (abs_inner_le_sum_abs_of_mem_unitClosedCube hx).trans_eq (hp.2.1 i)
  linarith [abs_sub (⟪p.dirs i, x⟫_ℝ) (p.thresholds i), hp.2.2.1 i]

/-- In dimension $d = 0$ with width $m \ge 1$, the $\ell^1$-sphere condition renders
`admissibleParams 0 m B_bias B_weight B_thresh` empty. -/
theorem admissibleParams_zero_dim_eq_empty {m : ℕ} (hm : 1 ≤ m)
    (B_bias B_weight B_thresh : ℝ) :
    admissibleParams 0 m B_bias B_weight B_thresh = ∅ := by
  ext p
  simp only [mem_admissibleParams, Set.mem_empty_iff_false, iff_false]
  intro hp; have h := hp.2.1 ⟨0, hm⟩; simp at h

/-- Two-layer neural network function class
$\mathcal{F}_{\phi, m}(B_{\mathrm{bias}}, B_{\mathrm{weight}}, B_{\mathrm{thresh}})$ on
$\mathbb{R}^d$. -/
@[expose] def twoLayerClass (φ : ℝ → ℝ) (d m : ℕ) (B_bias B_weight B_thresh : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {u | ∃ p ∈ admissibleParams d m B_bias B_weight B_thresh, eval φ p = u}

/-- Definitional expansion of `PaperLib.SoftplusNetwork.twoLayerClass`. -/
theorem twoLayerClass_def (φ : ℝ → ℝ) (d m : ℕ) (B_bias B_weight B_thresh : ℝ) :
    twoLayerClass φ d m B_bias B_weight B_thresh =
      {u | ∃ p ∈ admissibleParams d m B_bias B_weight B_thresh, eval φ p = u} := rfl

@[simp, grind =] theorem mem_twoLayerClass {φ : ℝ → ℝ} {B_bias B_weight B_thresh : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    u ∈ twoLayerClass φ d m B_bias B_weight B_thresh ↔
      ∃ p ∈ admissibleParams d m B_bias B_weight B_thresh, eval φ p = u := Iff.rfl

/-- Squared function class
$\mathcal{F}^2_{\phi, m}(B_{\mathrm{bias}}, B_{\mathrm{weight}}, B_{\mathrm{thresh}}) =
\{u^2 : u \in \mathcal{F}_{\phi, m}(B_{\mathrm{bias}}, B_{\mathrm{weight}}, B_{\mathrm{thresh}})\}$.
-/
@[expose] def sqClass (φ : ℝ → ℝ) (d m : ℕ) (B_bias B_weight B_thresh : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {g | ∃ u ∈ twoLayerClass φ d m B_bias B_weight B_thresh, (fun x ↦ (u x) ^ 2) = g}

/-- Definitional expansion of `PaperLib.SoftplusNetwork.sqClass`. -/
theorem sqClass_def (φ : ℝ → ℝ) (d m : ℕ) (B_bias B_weight B_thresh : ℝ) :
    sqClass φ d m B_bias B_weight B_thresh =
      {g | ∃ u ∈ twoLayerClass φ d m B_bias B_weight B_thresh, (fun x ↦ (u x) ^ 2) = g} := rfl

@[simp, grind =] theorem mem_sqClass {φ : ℝ → ℝ} {B_bias B_weight B_thresh : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    g ∈ sqClass φ d m B_bias B_weight B_thresh ↔
      ∃ u ∈ twoLayerClass φ d m B_bias B_weight B_thresh, (fun x ↦ (u x) ^ 2) = g := Iff.rfl

/-- Canonical admissible parameter tuple realizing the zero function when $d \ge 1$ and the
parameter bounds are nonnegative. -/
@[expose] def zeroFunctionParams {d : ℕ} (hd : 1 ≤ d) (m : ℕ) : TwoLayerNetParams d m where
  bias := 0
  weights := 0
  dirs := fun _ ↦ WithLp.toLp 2 (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ))
  thresholds := 0

/-- `zeroFunctionParams hd m` is admissible whenever `B_bias`, `B_weight`, and `B_thresh` are
nonnegative. -/
theorem zeroFunctionParams_mem_admissibleParams {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {B_bias B_weight B_thresh : ℝ} (hB_bias : 0 ≤ B_bias) (hB_weight : 0 ≤ B_weight)
    (hB_thresh : 0 ≤ B_thresh) :
    zeroFunctionParams hd m ∈ admissibleParams d m B_bias B_weight B_thresh := by
  refine ⟨?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩
  · simp only [zeroFunctionParams, abs_zero]; exact hB_bias
  · change ∑ j : Fin d, |Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ) j| = 1
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [zeroFunctionParams, Pi.zero_apply, abs_zero]; exact hB_thresh
  · simp only [zeroFunctionParams, Pi.zero_apply, abs_zero, Finset.sum_const_zero]
    exact hB_weight

/-- Evaluating `zeroFunctionParams hd m` yields the zero function. -/
@[simp, grind =] theorem eval_zeroFunctionParams {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : eval φ (zeroFunctionParams hd m) x = 0 := by
  simp [eval_def, zeroFunctionParams]

/-- The zero function belongs to `twoLayerClass φ d m B_bias B_weight B_thresh` whenever $d \ge 1$
and the parameter bounds are nonnegative. -/
theorem zero_mem_twoLayerClass (φ : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {B_bias B_weight B_thresh : ℝ} (hB_bias : 0 ≤ B_bias) (hB_weight : 0 ≤ B_weight)
    (hB_thresh : 0 ≤ B_thresh) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ twoLayerClass φ d m B_bias B_weight B_thresh :=
  ⟨zeroFunctionParams hd m,
    zeroFunctionParams_mem_admissibleParams hd m hB_bias hB_weight hB_thresh,
    funext (eval_zeroFunctionParams hd m φ)⟩

/-- The zero function belongs to `sqClass φ d m B_bias B_weight B_thresh` whenever $d \ge 1$ and
the parameter bounds are nonnegative. -/
theorem zero_mem_sqClass (φ : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {B_bias B_weight B_thresh : ℝ} (hB_bias : 0 ≤ B_bias) (hB_weight : 0 ≤ B_weight)
    (hB_thresh : 0 ≤ B_thresh) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ sqClass φ d m B_bias B_weight B_thresh :=
  ⟨0, zero_mem_twoLayerClass φ hd m hB_bias hB_weight hB_thresh, by ext x; simp⟩

end EvaluationAndClasses

/-! ### 4. Uniform $W^{1,\infty}([0, 1]^d)$ Bounds for Softplus Networks -/

section UniformBounds

variable {d m : ℕ}

/-- Uniform $L^\infty([0, 1]^d)$ bound for rescaled Softplus networks with $\tau > 0$:
$|u(x)| \le B_{\mathrm{bias}} + (1 + B_{\mathrm{thresh}} + \ln 2 / \tau) B_{\mathrm{weight}}$. -/
theorem abs_eval_rescaledSoftplus_le {τ B_bias B_weight B_thresh : ℝ} (hτ : 0 < τ)
    (hB_thresh : 0 ≤ B_thresh) {p : TwoLayerNetParams d m}
    (hp : p ∈ admissibleParams d m B_bias B_weight B_thresh)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitClosedCube d) :
    |eval (Real.rescaledSoftplus τ) p x| ≤
      B_bias + (1 + B_thresh + Real.log 2 / τ) * B_weight := by
  rw [eval_def]
  have hC : 0 ≤ 1 + B_thresh + Real.log 2 / τ := by
    have : 0 ≤ Real.log 2 / τ := div_nonneg (Real.log_nonneg one_le_two) hτ.le
    linarith
  calc |p.bias + ∑ i : Fin m, p.weights i *
          Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)|
      ≤ |p.bias| + |∑ i : Fin m, p.weights i *
          Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)| := abs_add_le _ _
    _ ≤ B_bias + ∑ i : Fin m, |p.weights i| *
          |Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)| := by
        gcongr
        · exact hp.1
        · calc |∑ i, p.weights i * _| ≤ ∑ i, |p.weights i * _| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i, |p.weights i| * |_| := by simp [abs_mul]
    _ ≤ B_bias + ∑ i : Fin m, |p.weights i| * (1 + B_thresh + Real.log 2 / τ) := by
        gcongr with i _
        exact Real.abs_rescaledSoftplus_le_of_abs_le hτ
          (abs_inner_sub_threshold_le hp hx i)
    _ = B_bias + (1 + B_thresh + Real.log 2 / τ) * ∑ i : Fin m, |p.weights i| := by
        rw [← Finset.sum_mul]; ring
    _ ≤ B_bias + (1 + B_thresh + Real.log 2 / τ) * B_weight := by gcongr; exact hp.2.2.2

/-- Uniform $L^\infty([0, 1]^d)$ bound
$|u(x)| \le B_{\mathrm{bias}} + (2 + B_{\mathrm{thresh}}) B_{\mathrm{weight}}$ for $\tau \ge 1$. -/
theorem abs_eval_rescaledSoftplus_le_of_one_le {τ B_bias B_weight B_thresh : ℝ} (hτ : 1 ≤ τ)
    (hB_thresh : 0 ≤ B_thresh) {p : TwoLayerNetParams d m}
    (hp : p ∈ admissibleParams d m B_bias B_weight B_thresh)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitClosedCube d) :
    |eval (Real.rescaledSoftplus τ) p x| ≤ B_bias + (2 + B_thresh) * B_weight := by
  have hτ0 : 0 < τ := by linarith
  have hBw : 0 ≤ B_weight := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hp.2.2.2
  have hlog : Real.log 2 / τ ≤ 1 := by
    have h1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    exact (div_le_one hτ0).mpr (h1.le.trans hτ)
  nlinarith [abs_eval_rescaledSoftplus_le hτ0 hB_thresh hp hx]

/-- Uniform Euclidean gradient bound `‖gradient (eval (rescaledSoftplus τ) p) x‖ ≤ B_weight`
everywhere on $\mathbb{R}^d$. -/
theorem norm_gradient_eval_rescaledSoftplus_le (τ : ℝ) {B_bias B_weight B_thresh : ℝ}
    {p : TwoLayerNetParams d m} (hp : p ∈ admissibleParams d m B_bias B_weight B_thresh)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ≤ B_weight := by
  rw [gradient_eval (Real.differentiable_rescaledSoftplus τ) p x]
  calc ‖∑ i : Fin m, (p.weights i *
          deriv (Real.rescaledSoftplus τ) (⟪p.dirs i, x⟫_ℝ - p.thresholds i)) • p.dirs i‖
      ≤ ∑ i : Fin m, ‖(p.weights i *
          deriv (Real.rescaledSoftplus τ) (⟪p.dirs i, x⟫_ℝ - p.thresholds i)) • p.dirs i‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin m, |p.weights i| *
          |deriv (Real.rescaledSoftplus τ) (⟪p.dirs i, x⟫_ℝ - p.thresholds i)| * ‖p.dirs i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ ∑ i : Fin m, |p.weights i| * 1 * 1 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.abs_deriv_rescaledSoftplus_le_one τ _) (abs_nonneg _))
          (norm_dirs_le_one_of_mem_admissibleParams hp i) (norm_nonneg _) (by positivity)
    _ = ∑ i : Fin m, |p.weights i| := by simp
    _ ≤ B_weight := hp.2.2.2

/-- Uniform partial-derivative bound `|(∇u(x))_j| ≤ B_weight` everywhere on $\mathbb{R}^d$. -/
theorem abs_gradient_eval_rescaledSoftplus_coord_le (τ : ℝ) {B_bias B_weight B_thresh : ℝ}
    {p : TwoLayerNetParams d m} (hp : p ∈ admissibleParams d m B_bias B_weight B_thresh)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |(gradient (eval (Real.rescaledSoftplus τ) p) x).ofLp j| ≤ B_weight := by
  have hcoord : |(gradient (eval (Real.rescaledSoftplus τ) p) x).ofLp j| ≤
      ‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (gradient (eval (Real.rescaledSoftplus τ) p) x) j
  exact hcoord.trans (norm_gradient_eval_rescaledSoftplus_le τ hp x)

/-- Combined uniform $W^{1,\infty}([0, 1]^d)$ bound
`max |u x| ‖∇u x‖ ≤ B_bias + (2 + B_thresh) * B_weight` for $\tau \ge 1$. -/
theorem max_abs_eval_norm_gradient_rescaledSoftplus_le {τ B_bias B_weight B_thresh : ℝ}
    (hτ : 1 ≤ τ) (hB_thresh : 0 ≤ B_thresh) {p : TwoLayerNetParams d m}
    (hp : p ∈ admissibleParams d m B_bias B_weight B_thresh)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitClosedCube d) :
    max |eval (Real.rescaledSoftplus τ) p x| ‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ≤
      B_bias + (2 + B_thresh) * B_weight := by
  have hBb : 0 ≤ B_bias := (abs_nonneg _).trans hp.1
  have hBw : 0 ≤ B_weight := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hp.2.2.2
  refine max_le (abs_eval_rescaledSoftplus_le_of_one_le hτ hB_thresh hp hx) ?_
  calc ‖gradient (eval (Real.rescaledSoftplus τ) p) x‖
      ≤ B_weight := norm_gradient_eval_rescaledSoftplus_le τ hp x
    _ ≤ (2 + B_thresh) * B_weight := le_mul_of_one_le_left hBw (by linarith)
    _ ≤ B_bias + (2 + B_thresh) * B_weight := le_add_of_nonneg_left hBb

/-- Uniform $L^\infty([0, 1]^d)$ bound `(B_bias + (2 + B_thresh) * B_weight)^2` on
`sqClass (rescaledSoftplus τ) d m B_bias B_weight B_thresh` for $\tau \ge 1$. -/
theorem abs_sq_le_of_mem_sqClass {τ B_bias B_weight B_thresh : ℝ} (hτ : 1 ≤ τ)
    (hB_thresh : 0 ≤ B_thresh) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : g ∈ sqClass (Real.rescaledSoftplus τ) d m B_bias B_weight B_thresh)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitClosedCube d) :
    |g x| ≤ (B_bias + (2 + B_thresh) * B_weight) ^ 2 := by
  rcases hg with ⟨u, ⟨p, hp, rfl⟩, rfl⟩
  change |(eval (Real.rescaledSoftplus τ) p x) ^ 2| ≤ (B_bias + (2 + B_thresh) * B_weight) ^ 2
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_eval_rescaledSoftplus_le_of_one_le hτ hB_thresh hp hx) 2

end UniformBounds

/-! ### 5. Parameter Continuity and Countable Sequential Pointwise Density -/

section ContinuityAndSeparability

variable {d m : ℕ}

private lemma continuous_finset_sum_aux {X M ι : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) (f : ι → X → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a t hat ih =>
      simp_rw [Finset.sum_insert hat]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_bias : Continuous (fun p : TwoLayerNetParams d m ↦ p.bias) :=
  continuous_fst.comp (TwoLayerNetParams.isometry_paramEquiv d m).continuous

private lemma continuous_weights_apply (i : Fin m) :
    Continuous (fun p : TwoLayerNetParams d m ↦ p.weights i) :=
  (PiLp.continuous_apply 1 _ i).comp
    (continuous_fst.comp (continuous_snd.comp
      (TwoLayerNetParams.isometry_paramEquiv d m).continuous))

private lemma continuous_thresholds_apply (i : Fin m) :
    Continuous (fun p : TwoLayerNetParams d m ↦ p.thresholds i) :=
  (continuous_apply i).comp
    (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (TwoLayerNetParams.isometry_paramEquiv d m).continuous)))

private lemma continuous_dirs_apply (i : Fin m) :
    Continuous (fun p : TwoLayerNetParams d m ↦ p.dirs i) :=
  (PiLp.homeomorph 2 _).symm.continuous.comp
    ((PiLp.homeomorph 1 _).continuous.comp
      ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp (TwoLayerNetParams.isometry_paramEquiv d m).continuous)))))

/-- Continuity of `p ↦ eval φ p x` in the network parameters for any continuous activation
$\phi$. -/
theorem continuous_eval_params {φ : ℝ → ℝ} (hφ : Continuous φ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : TwoLayerNetParams d m ↦ eval φ p x) := by
  simp_rw [eval_def]
  refine continuous_bias.add (continuous_finset_sum_aux Finset.univ _ fun i _ ↦ ?_)
  exact (continuous_weights_apply i).mul
    (hφ.comp (((continuous_dirs_apply i).inner continuous_const).sub
      (continuous_thresholds_apply i)))

/-- Continuity of `p ↦ gradient (eval (rescaledSoftplus τ) p) x` in the network parameters. -/
theorem continuous_gradient_eval_rescaledSoftplus_params (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : TwoLayerNetParams d m ↦ gradient (eval (Real.rescaledSoftplus τ) p) x) := by
  simp_rw [gradient_eval (Real.differentiable_rescaledSoftplus τ) _ x]
  refine continuous_finset_sum_aux Finset.univ _ fun i _ ↦ ?_
  exact ((continuous_weights_apply i).mul
    ((Real.continuous_deriv_rescaledSoftplus τ).comp
      (((continuous_dirs_apply i).inner continuous_const).sub
        (continuous_thresholds_apply i)))).smul (continuous_dirs_apply i)

/-- Countable sequential pointwise density of `twoLayerClass φ d m B_bias B_weight B_thresh` for
any continuous activation $\phi$. -/
theorem exists_countable_pointwise_tendsto_twoLayerClass {φ : ℝ → ℝ} (hφ : Continuous φ)
    (d m : ℕ) (B_bias B_weight B_thresh : ℝ) :
    ∃ D ⊆ twoLayerClass φ d m B_bias B_weight B_thresh, D.Countable ∧
      ∀ u ∈ twoLayerClass φ d m B_bias B_weight B_thresh,
        ∃ seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ n, seq n ∈ D) ∧ ∀ x, Tendsto (fun n ↦ seq n x) atTop (nhds (u x)) := by
  obtain ⟨S, hSc, hSdense⟩ :=
    TopologicalSpace.exists_countable_dense (admissibleParams d m B_bias B_weight B_thresh)
  refine ⟨(fun p : admissibleParams d m B_bias B_weight B_thresh ↦ eval φ p.val) '' S, ?_,
    hSc.image _, ?_⟩
  · rintro _ ⟨p, _, rfl⟩; exact ⟨p.val, p.property, rfl⟩
  · rintro u ⟨p, hp, rfl⟩
    obtain ⟨seq, hseq_mem, hseq_lim⟩ :=
      mem_closure_iff_seq_limit.mp (hSdense ⟨p, hp⟩)
    refine ⟨fun n ↦ eval φ (seq n).val, fun n ↦ ⟨seq n, hseq_mem n, rfl⟩, fun x ↦ ?_⟩
    have hlim' : Tendsto (fun n ↦ (seq n).val) atTop (nhds p) :=
      continuous_subtypeVal.continuousAt.tendsto.comp hseq_lim
    exact ((continuous_eval_params hφ x).continuousAt.tendsto).comp hlim'

/-- Countable sequential pointwise density of `sqClass φ d m B_bias B_weight B_thresh` for any
continuous activation $\phi$. -/
theorem exists_countable_pointwise_tendsto_sqClass {φ : ℝ → ℝ} (hφ : Continuous φ)
    (d m : ℕ) (B_bias B_weight B_thresh : ℝ) :
    ∃ D ⊆ sqClass φ d m B_bias B_weight B_thresh, D.Countable ∧
      ∀ g ∈ sqClass φ d m B_bias B_weight B_thresh,
        ∃ seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ n, seq n ∈ D) ∧ ∀ x, Tendsto (fun n ↦ seq n x) atTop (nhds (g x)) := by
  obtain ⟨D₀, hD₀_sub, hD₀_count, hD₀_dense⟩ :=
    exists_countable_pointwise_tendsto_twoLayerClass hφ d m B_bias B_weight B_thresh
  refine ⟨(fun u x ↦ (u x) ^ 2) '' D₀, ?_, hD₀_count.image _, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hD₀_sub hu, rfl⟩
  · rintro g ⟨u, hu, rfl⟩
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := hD₀_dense u hu
    exact ⟨fun n x ↦ (seq n x) ^ 2, fun n ↦ ⟨seq n, hseq_mem n, rfl⟩,
      fun x ↦ (hseq_lim x).pow 2⟩

end ContinuityAndSeparability

section NonVacuity

example :
    let p : TwoLayerNetParams 2 1 :=
      { bias := 1
        weights := fun _ ↦ 2
        dirs := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        thresholds := fun _ ↦ 3 / 2 }
    p ∈ admissibleParams 2 1 1 2 (3 / 2) ∧
      eval (Real.rescaledSoftplus 1) p ∈
        twoLayerClass (Real.rescaledSoftplus 1) 2 1 1 2 (3 / 2) ∧
      (fun x ↦ (eval (Real.rescaledSoftplus 1) p x) ^ 2) ∈
        sqClass (Real.rescaledSoftplus 1) 2 1 1 2 (3 / 2) ∧
      |eval (Real.rescaledSoftplus 1) p 0| ≤ 1 + (2 + 3 / 2) * 2 ∧
      ‖gradient (eval (Real.rescaledSoftplus 1) p) 0‖ ≤ 2 := by
  intro p
  have hp : p ∈ admissibleParams 2 1 1 2 (3 / 2) := by
    refine ⟨by norm_num [p], fun _ ↦ ?_, fun _ ↦ by norm_num [p], by norm_num [p]⟩
    simp [p]
  exact ⟨hp, ⟨p, hp, rfl⟩, ⟨eval (Real.rescaledSoftplus 1) p, ⟨p, hp, rfl⟩, rfl⟩,
    abs_eval_rescaledSoftplus_le_of_one_le le_rfl (by norm_num) hp (zero_mem_unitClosedCube 2),
    norm_gradient_eval_rescaledSoftplus_le 1 hp 0⟩

end NonVacuity

end PaperLib.SoftplusNetwork
