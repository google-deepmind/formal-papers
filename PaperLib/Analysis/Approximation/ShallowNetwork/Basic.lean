module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Shallow Ridge Networks: Parameters, Evaluation, Hypothesis Spaces, and Partition Hyperplanes

Foundational Layer 3 theory for single-hidden-layer (shallow) neural networks on Euclidean space
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`): parameter spaces and flattening equivalence, ridge
atoms and network evaluation with $C^n$ regularity, width-$N$ classes and their union as the
ridge-atom hypothesis submodule, partition hyperplanes with exact distance and guarded density,
and canonical `Real.tanh` properties with nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ShallowNetwork.Params`, `ShallowNetwork.Params.zero`, `ShallowNetwork.Params.withWeights`,
  `ShallowNetwork.Params.single`, `ShallowNetwork.Params.pad`, `ShallowNetwork.Params.append`,
  `ShallowNetwork.flatten`, `ShallowNetwork.unflatten`, `ShallowNetwork.flattenEquiv`: parameter
  tuples, structural operations, and explicit flattening `Params d N ≃ (Fin (N * d + (N + N)) → ℝ)`.
* `ShallowNetwork.ridgeAtom`, `ShallowNetwork.eval`, `ShallowNetwork.continuous_ridgeAtom`,
  `ShallowNetwork.contDiff_ridgeAtom`, `ShallowNetwork.continuous_eval`,
  `ShallowNetwork.contDiff_eval`: ridge atoms, network evaluation, and $C^n$ regularity.
* `ShallowNetwork.widthClass`, `ShallowNetwork.hypothesisSpace`, `ShallowNetwork.widthClass_mono`,
  `ShallowNetwork.iUnion_widthClass_eq_hypothesisSpace`,
  `ShallowNetwork.biUnion_pos_widthClass_eq_hypothesisSpace`: width-$N$ classes and span.
* `ShallowNetwork.partitionHyperplane`, `ShallowNetwork.hyperplaneDistance`,
  `ShallowNetwork.projectToHyperplane`,
  `ShallowNetwork.closedBall_inter_partitionHyperplane_nonempty_iff`,
  `ShallowNetwork.infDist_partitionHyperplane_eq`, `ShallowNetwork.hyperplaneDensity`,
  `ShallowNetwork.hyperplaneDensity_eq_card_closedBall_inter`, `ShallowNetwork.centeredBias`,
  `ShallowNetwork.hyperplaneDensity_centeredBias_ge`: hyperplane geometry and guarded density.
* `ShallowNetwork.abs_tanh_lt_one`, `ShallowNetwork.abs_tanh_le_one`,
  `ShallowNetwork.contDiff_tanh`, `ShallowNetwork.tanh_nonconstant`,
  `ShallowNetwork.abs_ridgeAtom_tanh_lt_one`, `ShallowNetwork.contDiff_ridgeAtom_tanh`,
  `ShallowNetwork.contDiff_eval_tanh`, `ShallowNetwork.abs_eval_tanh_le`,
  `ShallowNetwork.abs_eval_tanh_lt`: canonical `Real.tanh` activation properties and bounds.

## References

* Mingxing Weng, Zhiping Mao, Jie Shen, *Deep collocation method: A framework for solving PDEs
  using neural networks with error control*, arXiv:2502.17203 (2025) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace

namespace ShallowNetwork

/-! ### Parameter spaces and flattening equivalence -/

section Parameters

/-- Parameters of a single-hidden-layer (shallow) neural network of input dimension `d` and
width `N`: output coefficients `weights`, hidden-layer directions `dirs`, and biases `biases`. -/
@[ext]
structure Params (d N : ℕ) where
  /-- Output-layer scalar coefficients `c_i`. -/
  weights : Fin N → ℝ
  /-- Hidden-layer direction vectors `w_i ∈ ℝ^d`. -/
  dirs : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Hidden-layer scalar biases `b_i`. -/
  biases : Fin N → ℝ

namespace Params

/-- All-zero parameters for a width-`N` shallow network on `ℝ^d`. -/
def zero (d N : ℕ) : Params d N where
  weights := 0; dirs := 0; biases := 0

@[simp, grind =] theorem zero_weights (d N : ℕ) : (Params.zero d N).weights = 0 := by rfl

@[simp, grind =] theorem zero_dirs (d N : ℕ) : (Params.zero d N).dirs = 0 := by rfl

@[simp, grind =] theorem zero_biases (d N : ℕ) : (Params.zero d N).biases = 0 := by rfl

/-- Canonical `Inhabited` instance for `Params d N`, witnessed by `Params.zero d N`. -/
instance instInhabitedParams (d N : ℕ) : Inhabited (Params d N) := ⟨Params.zero d N⟩

variable {d M N : ℕ}

/-- Replace the output-layer coefficients of `P` with `w`, leaving `dirs` and `biases` fixed. -/
def withWeights (P : Params d N) (w : Fin N → ℝ) : Params d N where
  weights := w; dirs := P.dirs; biases := P.biases

@[simp, grind =] theorem withWeights_weights (P : Params d N) (w : Fin N → ℝ) :
    (P.withWeights w).weights = w := by rfl

@[simp, grind =] theorem withWeights_dirs (P : Params d N) (w : Fin N → ℝ) :
    (P.withWeights w).dirs = P.dirs := by rfl

@[simp, grind =] theorem withWeights_biases (P : Params d N) (w : Fin N → ℝ) :
    (P.withWeights w).biases = P.biases := by rfl

@[simp, grind =] theorem withWeights_self (P : Params d N) :
    P.withWeights P.weights = P := by ext <;> rfl

@[simp, grind =] theorem withWeights_withWeights (P : Params d N) (w₁ w₂ : Fin N → ℝ) :
    (P.withWeights w₁).withWeights w₂ = P.withWeights w₂ := by rfl

/-- Single-neuron parameter tuple with output weight `c`, direction `w`, and bias `b`. -/
def single (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : Params d 1 where
  weights := fun _ ↦ c; dirs := fun _ ↦ w; biases := fun _ ↦ b

@[simp, grind =] theorem single_weights (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (i : Fin 1) : (Params.single c w b).weights i = c := by rfl

@[simp, grind =] theorem single_dirs (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (i : Fin 1) : (Params.single c w b).dirs i = w := by rfl

@[simp, grind =] theorem single_biases (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (i : Fin 1) : (Params.single c w b).biases i = b := by rfl

/-- Resize a width-`M` tuple to width `N` by zero-padding coordinates `i ≥ M` (or truncating when
`N < M`). -/
def pad (P : Params d M) (N : ℕ) : Params d N where
  weights i := if hi : i.val < M then P.weights ⟨i.val, hi⟩ else 0
  dirs i := if hi : i.val < M then P.dirs ⟨i.val, hi⟩ else 0
  biases i := if hi : i.val < M then P.biases ⟨i.val, hi⟩ else 0

@[simp, grind =] theorem pad_weights_castLE (P : Params d M) (h : M ≤ N) (i : Fin M) :
    (P.pad N).weights (Fin.castLE h i) = P.weights i := by simp [pad]

@[simp, grind =] theorem pad_weights_of_ge (P : Params d M) {i : Fin N} (hi : M ≤ i.val) :
    (P.pad N).weights i = 0 := by simp [pad, not_lt.mpr hi]

@[simp, grind =] theorem pad_dirs_castLE (P : Params d M) (h : M ≤ N) (i : Fin M) :
    (P.pad N).dirs (Fin.castLE h i) = P.dirs i := by simp [pad]

@[simp, grind =] theorem pad_dirs_of_ge (P : Params d M) {i : Fin N} (hi : M ≤ i.val) :
    (P.pad N).dirs i = 0 := by simp [pad, not_lt.mpr hi]

@[simp, grind =] theorem pad_biases_castLE (P : Params d M) (h : M ≤ N) (i : Fin M) :
    (P.pad N).biases (Fin.castLE h i) = P.biases i := by simp [pad]

@[simp, grind =] theorem pad_biases_of_ge (P : Params d M) {i : Fin N} (hi : M ≤ i.val) :
    (P.pad N).biases i = 0 := by simp [pad, not_lt.mpr hi]

/-- Concatenate a width-`M` tuple and a width-`N` tuple into a width-`(M + N)` tuple. -/
def append (P : Params d M) (Q : Params d N) : Params d (M + N) where
  weights := Fin.append P.weights Q.weights
  dirs := Fin.append P.dirs Q.dirs
  biases := Fin.append P.biases Q.biases

@[simp, grind =] theorem append_weights_castAdd (P : Params d M) (Q : Params d N) (i : Fin M) :
    (P.append Q).weights (Fin.castAdd N i) = P.weights i := by simp [append]

@[simp, grind =] theorem append_weights_natAdd (P : Params d M) (Q : Params d N) (j : Fin N) :
    (P.append Q).weights (Fin.natAdd M j) = Q.weights j :=
  Fin.append_right P.weights Q.weights j

@[simp, grind =] theorem append_dirs_castAdd (P : Params d M) (Q : Params d N) (i : Fin M) :
    (P.append Q).dirs (Fin.castAdd N i) = P.dirs i := by simp [append]

@[simp, grind =] theorem append_dirs_natAdd (P : Params d M) (Q : Params d N) (j : Fin N) :
    (P.append Q).dirs (Fin.natAdd M j) = Q.dirs j :=
  Fin.append_right P.dirs Q.dirs j

@[simp, grind =] theorem append_biases_castAdd (P : Params d M) (Q : Params d N) (i : Fin M) :
    (P.append Q).biases (Fin.castAdd N i) = P.biases i := by simp [append]

@[simp, grind =] theorem append_biases_natAdd (P : Params d M) (Q : Params d N) (j : Fin N) :
    (P.append Q).biases (Fin.natAdd M j) = Q.biases j :=
  Fin.append_right P.biases Q.biases j

end Params

variable {d N : ℕ}

/-- Flatten `P : Params d N` into `Fin (N * d + (N + N)) → ℝ`: hidden directions first via
`finProdFinEquiv`, then hidden biases, then output weights. -/
def flatten (P : Params d N) : Fin (N * d + (N + N)) → ℝ :=
  Fin.append
    (fun k ↦ (P.dirs (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2)
    (Fin.append P.biases P.weights)

/-- Definitional equation for `ShallowNetwork.flatten`. -/
theorem flatten_def (P : Params d N) :
    flatten P = Fin.append
      (fun k ↦ (P.dirs (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2)
      (Fin.append P.biases P.weights) := by rfl

@[simp, grind =] theorem flatten_castAdd (P : Params d N) (k : Fin (N * d)) :
    flatten P (Fin.castAdd (N + N) k) =
      (P.dirs (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2 := by
  rw [flatten_def, Fin.append_left]

@[simp, grind =] theorem flatten_natAdd_castAdd (P : Params d N) (i : Fin N) :
    flatten P (Fin.natAdd (N * d) (Fin.castAdd N i)) = P.biases i := by
  rw [flatten_def, Fin.append_right, Fin.append_left]

/-- `Fin.natAdd`-indexed output-weight coordinate of `flatten P` (kept out of `@[simp]` because
`Fin.natAdd_eq_addNat` reduces `Fin.natAdd N i` to `i.addNat N`; use `flatten_natAdd_addNat` for
`simp` normal form). -/
@[grind =] theorem flatten_natAdd_natAdd (P : Params d N) (i : Fin N) :
    flatten P (Fin.natAdd (N * d) (Fin.natAdd N i)) = P.weights i := by
  rw [flatten_def, Fin.append_right, Fin.append_right]

@[simp, grind =] theorem flatten_natAdd_addNat (P : Params d N) (i : Fin N) :
    flatten P (Fin.natAdd (N * d) (i.addNat N)) = P.weights i := by
  rw [← Fin.natAdd_eq_addNat]; exact flatten_natAdd_natAdd P i

/-- Evaluating `flatten P` at the paired direction index `(i, j)` recovers coordinate `j` of
`P.dirs i`. -/
theorem flatten_castAdd_finProdFinEquiv (P : Params d N) (i : Fin N) (j : Fin d) :
    flatten P (Fin.castAdd (N + N) (finProdFinEquiv (i, j))) = (P.dirs i).ofLp j := by simp

/-- Unflatten a coordinate vector `θ : Fin (N * d + (N + N)) → ℝ` back into `Params d N`. -/
def unflatten (θ : Fin (N * d + (N + N)) → ℝ) : Params d N where
  weights i := θ (Fin.natAdd (N * d) (Fin.natAdd N i))
  dirs i := WithLp.toLp 2 (fun j : Fin d ↦ θ (Fin.castAdd (N + N) (finProdFinEquiv (i, j))))
  biases i := θ (Fin.natAdd (N * d) (Fin.castAdd N i))

@[simp, grind =] theorem unflatten_weights (θ : Fin (N * d + (N + N)) → ℝ) (i : Fin N) :
    (unflatten θ).weights i = θ (Fin.natAdd (N * d) (Fin.natAdd N i)) := by rfl

@[simp, grind =] theorem unflatten_dirs (θ : Fin (N * d + (N + N)) → ℝ) (i : Fin N) (j : Fin d) :
    ((unflatten θ).dirs i).ofLp j = θ (Fin.castAdd (N + N) (finProdFinEquiv (i, j))) := by rfl

@[simp, grind =] theorem unflatten_biases (θ : Fin (N * d + (N + N)) → ℝ) (i : Fin N) :
    (unflatten θ).biases i = θ (Fin.natAdd (N * d) (Fin.castAdd N i)) := by rfl

@[simp, grind =] theorem unflatten_flatten (P : Params d N) : unflatten (flatten P) = P := by
  ext i j <;> simp

@[simp, grind =] theorem flatten_unflatten (θ : Fin (N * d + (N + N)) → ℝ) :
    flatten (unflatten θ) = θ := by
  funext k
  refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
  · rw [flatten_castAdd, unflatten_dirs, Prod.mk.eta, Equiv.apply_symm_apply]
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k₂
    · rw [flatten_natAdd_castAdd, unflatten_biases]
    · rw [flatten_natAdd_natAdd, unflatten_weights]

/-- Explicit flattening equivalence `Params d N ≃ (Fin (N * d + (N + N)) → ℝ)`. -/
def flattenEquiv (d N : ℕ) : Params d N ≃ (Fin (N * d + (N + N)) → ℝ) where
  toFun := flatten; invFun := unflatten
  left_inv := unflatten_flatten; right_inv := flatten_unflatten

@[simp, grind =] theorem flattenEquiv_apply (P : Params d N) :
    flattenEquiv d N P = flatten P := by rfl

@[simp, grind =] theorem flattenEquiv_symm_apply (θ : Fin (N * d + (N + N)) → ℝ) :
    (flattenEquiv d N).symm θ = unflatten θ := by rfl

@[simp, grind =] theorem flatten_zero (d N : ℕ) : flatten (Params.zero d N) = 0 := by
  funext k
  refine Fin.addCases (fun k₁ ↦ by rw [flatten_castAdd]; simp) (fun k₂ ↦ ?_) k
  exact Fin.addCases (fun i ↦ by rw [flatten_natAdd_castAdd]; simp)
    (fun i ↦ by rw [flatten_natAdd_natAdd]; simp) k₂

end Parameters

/-! ### Ridge atoms, network evaluation, and smoothness -/

section Evaluation

variable {d M N : ℕ}

/-- Scalar ridge atom `x ↦ σ (⟪w, x⟫_ℝ + b)` on `EuclideanSpace ℝ (Fin d)`. -/
def ridgeAtom (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σ (⟪w, x⟫_ℝ + b)

/-- Definitional equation for `ShallowNetwork.ridgeAtom`. -/
theorem ridgeAtom_def (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ridgeAtom σ w b x = σ (⟪w, x⟫_ℝ + b) := by rfl

@[simp, grind =] theorem ridgeAtom_zero_dir (σ : ℝ → ℝ) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ridgeAtom σ 0 b x = σ b := by simp [ridgeAtom_def]

@[simp, grind =] theorem ridgeAtom_at_zero (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ridgeAtom σ w b 0 = σ b := by simp [ridgeAtom_def]

/-- Smoothness (`C^n` for arbitrary `n : WithTop ℕ∞`) of a ridge atom for `C^n` activation `σ`. -/
theorem contDiff_ridgeAtom {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : ContDiff ℝ n (ridgeAtom σ w b) := by
  have heq : ridgeAtom σ w b = fun x ↦ σ (⟪w, x⟫_ℝ + b) := funext fun _ ↦ ridgeAtom_def ..
  rw [heq]; exact hσ.comp ((contDiff_const.inner ℝ contDiff_id).add contDiff_const)

/-- Continuity of a ridge atom for continuous activation `σ`. -/
theorem continuous_ridgeAtom {σ : ℝ → ℝ} (hσ : Continuous σ)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : Continuous (ridgeAtom σ w b) :=
  (contDiff_ridgeAtom (contDiff_zero.mpr hσ) w b).continuous

/-- Evaluation of a shallow network with activation `σ` and parameters `P` at `x ∈ ℝ^d`:
`eval σ P x = ∑ i, P.weights i * σ (⟪P.dirs i, x⟫_ℝ + P.biases i)`. -/
def eval (σ : ℝ → ℝ) (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, P.weights i * ridgeAtom σ (P.dirs i) (P.biases i) x

/-- Definitional equation for `ShallowNetwork.eval`. -/
theorem eval_def (σ : ℝ → ℝ) (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) :
    eval σ P x = ∑ i : Fin N, P.weights i * ridgeAtom σ (P.dirs i) (P.biases i) x := by rfl

@[simp, grind =] theorem eval_zero_width (σ : ℝ → ℝ) (P : Params d 0)
    (x : EuclideanSpace ℝ (Fin d)) : eval σ P x = 0 := by simp [eval_def]

@[simp, grind =] theorem eval_zero (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eval σ (Params.zero d N) x = 0 := by simp [eval_def]

@[simp, grind =] theorem eval_withWeights_zero (σ : ℝ → ℝ) (P : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) : eval σ (P.withWeights 0) x = 0 := by simp [eval_def]

@[simp, grind =] theorem eval_withWeights_smul (σ : ℝ → ℝ) (P : Params d N) (c : ℝ)
    (w : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eval σ (P.withWeights (c • w)) x = c * eval σ (P.withWeights w) x := by
  simp [eval_def, Finset.mul_sum, mul_assoc]

@[simp, grind =] theorem eval_withWeights_add (σ : ℝ → ℝ) (P : Params d N) (w₁ w₂ : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eval σ (P.withWeights (w₁ + w₂)) x =
      eval σ (P.withWeights w₁) x + eval σ (P.withWeights w₂) x := by
  simp [eval_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem eval_single (σ : ℝ → ℝ) (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eval σ (Params.single c w b) x = c * ridgeAtom σ w b x := by simp [eval_def]

/-- Scaling the output weights of `P` scales network evaluation linearly. -/
theorem eval_smul_weights (σ : ℝ → ℝ) (P : Params d N) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eval σ (P.withWeights (c • P.weights)) x = c * eval σ P x := by
  rw [eval_withWeights_smul, Params.withWeights_self]

/-- Zero-padding to width `N ≥ M` preserves network evaluation. -/
theorem eval_pad (σ : ℝ → ℝ) (P : Params d M) (h : M ≤ N) (x : EuclideanSpace ℝ (Fin d)) :
    eval σ (P.pad N) x = eval σ P x := by
  rw [eval_def, eval_def]
  have hsub :
      ∑ i ∈ Finset.univ.map (Fin.castLEEmb h),
        (P.pad N).weights i * ridgeAtom σ ((P.pad N).dirs i) ((P.pad N).biases i) x =
      ∑ i : Fin N,
        (P.pad N).weights i * ridgeAtom σ ((P.pad N).dirs i) ((P.pad N).biases i) x := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hge : M ≤ i.val := by
      by_contra hlt; push Not at hlt
      exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [Params.pad_weights_of_ge P hge]
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (P.pad N).weights (Fin.castLE h i) *
      ridgeAtom σ ((P.pad N).dirs (Fin.castLE h i)) ((P.pad N).biases (Fin.castLE h i)) x = _
  rw [Params.pad_weights_castLE, Params.pad_dirs_castLE, Params.pad_biases_castLE]

@[simp, grind =] theorem eval_append (σ : ℝ → ℝ) (P : Params d M) (Q : Params d N)
    (x : EuclideanSpace ℝ (Fin d)) :
    eval σ (P.append Q) x = eval σ P x + eval σ Q x := by
  rw [eval_def, eval_def, eval_def, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- Pointwise triangle-inequality bound for network evaluation. -/
theorem abs_eval_le_sum (σ : ℝ → ℝ) (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) :
    |eval σ P x| ≤ ∑ i : Fin N, |P.weights i| * |ridgeAtom σ (P.dirs i) (P.biases i) x| := by
  rw [eval_def]
  calc |∑ i : Fin N, P.weights i * ridgeAtom σ (P.dirs i) (P.biases i) x|
      ≤ ∑ i : Fin N, |P.weights i * ridgeAtom σ (P.dirs i) (P.biases i) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, |P.weights i| * |ridgeAtom σ (P.dirs i) (P.biases i) x| := by simp [abs_mul]

/-- Uniform bound on network evaluation when `|σ t| ≤ C` everywhere. -/
theorem abs_eval_le_of_bound {σ : ℝ → ℝ} {C : ℝ} (hσ : ∀ t : ℝ, |σ t| ≤ C)
    (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) :
    |eval σ P x| ≤ C * ∑ i : Fin N, |P.weights i| := by
  calc |eval σ P x|
      ≤ ∑ i : Fin N, |P.weights i| * |ridgeAtom σ (P.dirs i) (P.biases i) x| :=
        abs_eval_le_sum σ P x
    _ ≤ ∑ i : Fin N, |P.weights i| * C :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hσ _) (abs_nonneg _)
    _ = C * ∑ i : Fin N, |P.weights i| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Smoothness (`C^n` for arbitrary `n : WithTop ℕ∞`) of shallow-network evaluation for `C^n`
activation `σ`. -/
theorem contDiff_eval {n : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ n σ) (P : Params d N) :
    ContDiff ℝ n (eval σ P) := by
  have heq : eval σ P =
      fun x ↦ ∑ i : Fin N, P.weights i * ridgeAtom σ (P.dirs i) (P.biases i) x :=
    funext fun x ↦ eval_def σ P x
  rw [heq]; exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_ridgeAtom hσ ..)

/-- Continuity of shallow-network evaluation for continuous activation `σ`. -/
theorem continuous_eval {σ : ℝ → ℝ} (hσ : Continuous σ) (P : Params d N) :
    Continuous (eval σ P) :=
  (contDiff_eval (contDiff_zero.mpr hσ) P).continuous

end Evaluation

/-! ### Width-`N` classes and the hypothesis space -/

section WidthClass

/-- Real-valued functions on `ℝ^d` realizable by a width-`N` shallow network with activation `σ`. -/
def widthClass (d : ℕ) (σ : ℝ → ℝ) (N : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ P : Params d N, eval σ P = f}

/-- Definitional equation for `ShallowNetwork.widthClass`. -/
theorem widthClass_def (d : ℕ) (σ : ℝ → ℝ) (N : ℕ) :
    widthClass d σ N = {f | ∃ P : Params d N, eval σ P = f} := by rfl

@[simp, grind =] theorem mem_widthClass {d N : ℕ} {σ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ widthClass d σ N ↔ ∃ P : Params d N, eval σ P = f := by rfl

@[simp, grind =] theorem widthClass_zero (d : ℕ) (σ : ℝ → ℝ) : widthClass d σ 0 = {0} := by
  ext f; simp only [mem_widthClass, Set.mem_singleton_iff]
  exact ⟨fun ⟨P, h⟩ ↦ h ▸ funext (eval_zero_width σ P),
    fun h ↦ h ▸ ⟨Params.zero d 0, funext (eval_zero_width σ _)⟩⟩

/-- Every realized network belongs to its width class. -/
theorem eval_mem_widthClass {d N : ℕ} (σ : ℝ → ℝ) (P : Params d N) :
    eval σ P ∈ widthClass d σ N := ⟨P, rfl⟩

/-- Width classes are nested monotonically in the width via zero-padding. -/
theorem widthClass_mono {d M N : ℕ} {σ : ℝ → ℝ} (h : M ≤ N) :
    widthClass d σ M ⊆ widthClass d σ N := fun _ ⟨P, hf⟩ ↦
  ⟨P.pad N, hf ▸ funext (eval_pad σ P h)⟩

/-- The zero function belongs to every width class `widthClass d σ N`. -/
theorem zero_mem_widthClass (d : ℕ) (σ : ℝ → ℝ) (N : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ widthClass d σ N :=
  ⟨Params.zero d N, funext (eval_zero σ)⟩

/-- Scalar multiples preserve every width class. -/
theorem smul_mem_widthClass {d N : ℕ} {σ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ widthClass d σ N) (c : ℝ) : c • f ∈ widthClass d σ N := by
  rcases hf with ⟨P, rfl⟩
  exact ⟨P.withWeights (c • P.weights), funext (eval_smul_weights σ P c)⟩

/-- Adding a width-`M` network and a width-`N` network yields a width-`(M + N)` network. -/
theorem add_mem_widthClass {d M N : ℕ} {σ : ℝ → ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ widthClass d σ M) (hg : g ∈ widthClass d σ N) :
    f + g ∈ widthClass d σ (M + N) := by
  rcases hf with ⟨P, rfl⟩; rcases hg with ⟨Q, rfl⟩
  exact ⟨P.append Q, funext (eval_append σ P Q)⟩

/-- Every ridge atom lies in the width-`1` class (and hence every width class `N ≥ 1`). -/
theorem ridgeAtom_mem_widthClass_one {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) : ridgeAtom σ w b ∈ widthClass d σ 1 :=
  ⟨Params.single 1 w b, by funext x; simp⟩

/-- The unbounded-width shallow-network hypothesis space on `ℝ^d`: the real linear span of all
ridge atoms `x ↦ σ (⟪w, x⟫_ℝ + b)`. -/
def hypothesisSpace (d : ℕ) (σ : ℝ → ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), f = ridgeAtom σ w b}

/-- Definitional equation for `ShallowNetwork.hypothesisSpace`. -/
theorem hypothesisSpace_def (d : ℕ) (σ : ℝ → ℝ) :
    hypothesisSpace d σ =
      Submodule.span ℝ {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), f = ridgeAtom σ w b} := by
  rfl

/-- Every ridge atom belongs to `hypothesisSpace d σ`. -/
theorem ridgeAtom_mem_hypothesisSpace {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) : ridgeAtom σ w b ∈ hypothesisSpace d σ :=
  Submodule.subset_span ⟨w, b, rfl⟩

/-- Every finite-width shallow network belongs to `hypothesisSpace d σ`. -/
theorem eval_mem_hypothesisSpace {d N : ℕ} (σ : ℝ → ℝ) (P : Params d N) :
    eval σ P ∈ hypothesisSpace d σ := by
  have heq : eval σ P =
      ∑ i : Fin N, P.weights i • ridgeAtom σ (P.dirs i) (P.biases i) := by
    funext x; simp [eval_def]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (ridgeAtom_mem_hypothesisSpace σ (P.dirs i) (P.biases i))

/-- Every width-`N` class is contained in `hypothesisSpace d σ`. -/
theorem widthClass_subset_hypothesisSpace (d : ℕ) (σ : ℝ → ℝ) (N : ℕ) :
    widthClass d σ N ⊆ (hypothesisSpace d σ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) :=
  fun _ ⟨P, hf⟩ ↦ hf ▸ eval_mem_hypothesisSpace σ P

/-- The union of all width-`N` classes (`N ∈ ℕ`) coincides with `hypothesisSpace d σ`. -/
theorem iUnion_widthClass_eq_hypothesisSpace (d : ℕ) (σ : ℝ → ℝ) :
    (⋃ N : ℕ, widthClass d σ N) =
      (hypothesisSpace d σ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) := by
  apply Set.Subset.antisymm (Set.iUnion_subset (widthClass_subset_hypothesisSpace d σ))
  intro f hf; rw [SetLike.mem_coe, hypothesisSpace_def] at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨w, b, rfl⟩
    exact Set.mem_iUnion.mpr ⟨1, ridgeAtom_mem_widthClass_one σ w b⟩
  | zero => exact Set.mem_iUnion.mpr ⟨0, zero_mem_widthClass d σ 0⟩
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    rcases Set.mem_iUnion.mp ih₁ with ⟨M, hM⟩; rcases Set.mem_iUnion.mp ih₂ with ⟨N, hN⟩
    exact Set.mem_iUnion.mpr ⟨M + N, add_mem_widthClass hM hN⟩
  | smul c g _ ih =>
    rcases Set.mem_iUnion.mp ih with ⟨N, hN⟩
    exact Set.mem_iUnion.mpr ⟨N, smul_mem_widthClass hN c⟩

/-- The union of positive-width classes (`N ≥ 1`) coincides with `hypothesisSpace d σ`. -/
theorem biUnion_pos_widthClass_eq_hypothesisSpace (d : ℕ) (σ : ℝ → ℝ) :
    (⋃ N ≥ 1, widthClass d σ N) =
      (hypothesisSpace d σ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) := by
  rw [← iUnion_widthClass_eq_hypothesisSpace d σ]
  apply Set.Subset.antisymm (Set.iUnion₂_subset fun N _ ↦ Set.subset_iUnion (widthClass d σ) N)
  refine Set.iUnion_subset fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact (widthClass_mono (Nat.zero_le 1)).trans
      (Set.subset_biUnion_of_mem (u := widthClass d σ) (s := {n : ℕ | 1 ≤ n}) (le_refl 1))
  · exact Set.subset_biUnion_of_mem (u := widthClass d σ) (s := {n : ℕ | 1 ≤ n}) hpos

/-- Membership in `hypothesisSpace d σ` is equivalent to realizability at some finite width. -/
theorem mem_hypothesisSpace_iff_exists_params {d : ℕ} {σ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ hypothesisSpace d σ ↔ ∃ (N : ℕ) (P : Params d N), eval σ P = f := by
  rw [← SetLike.mem_coe, ← iUnion_widthClass_eq_hypothesisSpace d σ]; simp

end WidthClass

/-! ### Partition hyperplanes, orthogonal distance, guarded density, and centered bias -/

section Hyperplanes

variable {d N : ℕ}

/-- Partition hyperplane `{x ∈ ℝ^d | ⟪w, x⟫_ℝ + b = 0}` associated to direction `w` and bias `b`. -/
def partitionHyperplane (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪w, x⟫_ℝ + b = 0}

/-- Definitional equation for `ShallowNetwork.partitionHyperplane`. -/
theorem partitionHyperplane_def (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    partitionHyperplane w b = {x | ⟪w, x⟫_ℝ + b = 0} := by rfl

@[simp, grind =] theorem mem_partitionHyperplane {w x : EuclideanSpace ℝ (Fin d)} {b : ℝ} :
    x ∈ partitionHyperplane w b ↔ ⟪w, x⟫_ℝ + b = 0 := by rfl

/-- Degenerate zero-direction hyperplane: `Set.univ` when `b = 0`, and `∅` otherwise. -/
theorem partitionHyperplane_zero_dir (b : ℝ) :
    partitionHyperplane (0 : EuclideanSpace ℝ (Fin d)) b =
      if b = 0 then Set.univ else ∅ := by
  ext x; by_cases hb : b = 0 <;> simp [hb]

/-- Every partition hyperplane is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_partitionHyperplane (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    IsClosed (partitionHyperplane w b) :=
  isClosed_eq ((continuous_const.inner continuous_id).add continuous_const) continuous_const

/-- Signed-residual quotient `|⟪w, x⟫_ℝ + b| / ‖w‖`, equal to the Euclidean distance from `x`
to `partitionHyperplane w b` whenever `w ≠ 0`. At `w = 0`, Lean's division totalizes to `0`; all
geometric theorems guard explicitly with `w ≠ 0`. -/
def hyperplaneDistance (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |⟪w, x⟫_ℝ + b| / ‖w‖

/-- Definitional equation for `ShallowNetwork.hyperplaneDistance`. -/
theorem hyperplaneDistance_def (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hyperplaneDistance w b x = |⟪w, x⟫_ℝ + b| / ‖w‖ := by rfl

@[simp, grind =] theorem hyperplaneDistance_zero_dir (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hyperplaneDistance (0 : EuclideanSpace ℝ (Fin d)) b x = 0 := by simp [hyperplaneDistance_def]

/-- `hyperplaneDistance` is always nonnegative. -/
theorem hyperplaneDistance_nonneg (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ hyperplaneDistance w b x := by
  rw [hyperplaneDistance_def]; positivity

/-- For `w ≠ 0`, `hyperplaneDistance w b x = 0` iff `x ∈ partitionHyperplane w b`. -/
theorem hyperplaneDistance_eq_zero_iff {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0)
    (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hyperplaneDistance w b x = 0 ↔ x ∈ partitionHyperplane w b := by
  rw [hyperplaneDistance_def, div_eq_zero_iff, abs_eq_zero, norm_eq_zero]; simp [hw]

/-- Cauchy–Schwarz lower bound: for `w ≠ 0` and any `y ∈ partitionHyperplane w b`,
`hyperplaneDistance w b x ≤ dist x y`. -/
theorem hyperplaneDistance_le_dist_of_mem {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0)
    {b : ℝ} {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ partitionHyperplane w b) :
    hyperplaneDistance w b x ≤ dist x y := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hb : b = -⟪w, y⟫_ℝ := eq_neg_of_add_eq_zero_right (mem_partitionHyperplane.mp hy)
  rw [hyperplaneDistance_def, div_le_iff₀ hwpos, dist_eq_norm]
  calc |⟪w, x⟫_ℝ + b|
      = |⟪w, x - y⟫_ℝ| := by rw [hb, inner_sub_right, sub_eq_add_neg]
    _ ≤ ‖w‖ * ‖x - y‖ := abs_real_inner_le_norm w (x - y)
    _ = ‖x - y‖ * ‖w‖ := mul_comm _ _

/-- Orthogonal projection of `x` onto `partitionHyperplane w b`:
`x - ((⟪w, x⟫_ℝ + b) / ‖w‖ ^ 2) • w`. -/
def projectToHyperplane (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - ((⟪w, x⟫_ℝ + b) / ‖w‖ ^ 2) • w

/-- Definitional equation for `ShallowNetwork.projectToHyperplane`. -/
theorem projectToHyperplane_def (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    projectToHyperplane w b x = x - ((⟪w, x⟫_ℝ + b) / ‖w‖ ^ 2) • w := by rfl

/-- For `w ≠ 0`, `projectToHyperplane w b x` lies on `partitionHyperplane w b`. -/
theorem projectToHyperplane_mem {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    projectToHyperplane w b x ∈ partitionHyperplane w b := by
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [mem_partitionHyperplane, projectToHyperplane_def, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hwn]; ring

/-- For `w ≠ 0`, `dist x (projectToHyperplane w b x) = hyperplaneDistance w b x`. -/
theorem dist_projectToHyperplane {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dist x (projectToHyperplane w b x) = hyperplaneDistance w b x := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [projectToHyperplane_def, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos (pow_pos hwpos 2), sq, hyperplaneDistance_def]
  field_simp [hwpos.ne']

/-- **Exact ball-hyperplane intersection criterion.** For any nonzero normal `w ≠ 0`, bias `b`,
center `x`, and radius `τ : ℝ`, `Metric.closedBall x τ ∩ partitionHyperplane w b` is nonempty
if and only if `hyperplaneDistance w b x ≤ τ` (including `τ < 0`, where both sides are false). -/
theorem closedBall_inter_partitionHyperplane_nonempty_iff {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ≠ 0) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    (Metric.closedBall x τ ∩ partitionHyperplane w b).Nonempty ↔
      hyperplaneDistance w b x ≤ τ := by
  refine ⟨fun ⟨y, hyB, hyH⟩ ↦ (hyperplaneDistance_le_dist_of_mem hw hyH).trans
      (by rw [dist_comm]; exact Metric.mem_closedBall.mp hyB),
    fun hle ↦ ⟨projectToHyperplane w b x, ?_, projectToHyperplane_mem hw b x⟩⟩
  rw [Metric.mem_closedBall, dist_comm, dist_projectToHyperplane hw b x]; exact hle

/-- For `w ≠ 0`, `Metric.infDist x (partitionHyperplane w b)` equals `hyperplaneDistance w b x`. -/
theorem infDist_partitionHyperplane_eq {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0)
    (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (partitionHyperplane w b) = hyperplaneDistance w b x := by
  have hne : (partitionHyperplane w b).Nonempty :=
    ⟨projectToHyperplane w b x, projectToHyperplane_mem hw b x⟩
  exact le_antisymm
    ((Metric.infDist_le_dist_of_mem (projectToHyperplane_mem hw b x)).trans_eq
      (dist_projectToHyperplane hw b x))
    ((Metric.le_infDist hne).mpr fun _ hy ↦ hyperplaneDistance_le_dist_of_mem hw hy)

/-- Fraction of nonzero hidden-layer hyperplanes `{y | ⟪W i, y⟫_ℝ + b i = 0}` within distance
`τ` of `x`. Explicitly guarded against both `N = 0` (returns `0`) and `W i = 0` (zero weight
vectors never spuriously match `hyperplaneDistance 0 (b i) x = 0 ≤ τ`). -/
def hyperplaneDensity (τ : ℝ) (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if N = 0 then 0
  else ((Finset.univ.filter fun i ↦ W i ≠ 0 ∧ hyperplaneDistance (W i) (b i) x ≤ τ).card : ℝ) /
    (N : ℝ)

/-- Definitional equation for `ShallowNetwork.hyperplaneDensity`. -/
theorem hyperplaneDensity_def (τ : ℝ) (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hyperplaneDensity τ W b x =
      if N = 0 then 0
      else ((Finset.univ.filter fun i ↦
        W i ≠ 0 ∧ hyperplaneDistance (W i) (b i) x ≤ τ).card : ℝ) / (N : ℝ) := by rfl

@[simp, grind =] theorem hyperplaneDensity_zero_width (τ : ℝ)
    (W : Fin 0 → EuclideanSpace ℝ (Fin d)) (b : Fin 0 → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hyperplaneDensity τ W b x = 0 := by
  simp [hyperplaneDensity_def]

/-- `hyperplaneDensity` is always nonnegative. -/
theorem hyperplaneDensity_nonneg (τ : ℝ) (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ hyperplaneDensity τ W b x := by
  rw [hyperplaneDensity_def]; split_ifs <;> positivity

/-- `hyperplaneDensity` is always at most `1`. -/
theorem hyperplaneDensity_le_one (τ : ℝ) (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hyperplaneDensity τ W b x ≤ 1 := by
  rw [hyperplaneDensity_def]; split_ifs with hN
  · norm_num
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin N)

/-- `hyperplaneDensity` is monotone in the radius `τ`. -/
theorem hyperplaneDensity_mono {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hyperplaneDensity τ₁ W b x ≤ hyperplaneDensity τ₂ W b x := by
  rw [hyperplaneDensity_def, hyperplaneDensity_def]; split_ifs with hN
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hi.2.trans hτ⟩

/-- If every hidden direction vanishes, `hyperplaneDensity` is identically `0` regardless of `τ`
or biases `b`. -/
theorem hyperplaneDensity_eq_zero_of_all_zero_dir (τ : ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hW : ∀ i, W i = 0) :
    hyperplaneDensity τ W b x = 0 := by
  rw [hyperplaneDensity_def]; split_ifs with hN
  · rfl
  · have hcard : (Finset.univ.filter fun i ↦
        W i ≠ 0 ∧ hyperplaneDistance (W i) (b i) x ≤ τ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun i _ h ↦ h.1 (hW i)
    rw [hcard, Nat.cast_zero, zero_div]

/-- When `0 < N` and all directions are nonzero (`∀ i, W i ≠ 0`), `hyperplaneDensity` counts
exactly the fraction of partition hyperplanes intersecting `Metric.closedBall x τ` (valid for
all `τ : ℝ`, including `τ < 0`). -/
theorem hyperplaneDensity_eq_card_closedBall_inter (hN : 0 < N) (τ : ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hW : ∀ i, W i ≠ 0) :
    hyperplaneDensity τ W b x =
      ((@Finset.filter (Fin N)
        (fun i ↦ (Metric.closedBall x τ ∩ partitionHyperplane (W i) (b i)).Nonempty)
        (Classical.decPred _) Finset.univ).card : ℝ) / (N : ℝ) := by
  rw [hyperplaneDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne']
  have hfilt : (Finset.univ.filter fun i ↦ W i ≠ 0 ∧ hyperplaneDistance (W i) (b i) x ≤ τ) =
      @Finset.filter (Fin N)
        (fun i ↦ (Metric.closedBall x τ ∩ partitionHyperplane (W i) (b i)).Nonempty)
        (Classical.decPred _) Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [closedBall_inter_partitionHyperplane_nonempty_iff (hW i)]; simp [hW i]
  rw [hfilt]

/-- Centered bias `b = -⟪w, x₀⟫_ℝ` making `partitionHyperplane w b` pass through `x₀`. -/
def centeredBias (w x₀ : EuclideanSpace ℝ (Fin d)) : ℝ := -⟪w, x₀⟫_ℝ

/-- Definitional equation for `ShallowNetwork.centeredBias`. -/
theorem centeredBias_def (w x₀ : EuclideanSpace ℝ (Fin d)) :
    centeredBias w x₀ = -⟪w, x₀⟫_ℝ := by rfl

@[simp, grind =] theorem centeredBias_zero_left (x₀ : EuclideanSpace ℝ (Fin d)) :
    centeredBias (0 : EuclideanSpace ℝ (Fin d)) x₀ = 0 := by simp [centeredBias_def]

@[simp, grind =] theorem centeredBias_zero_right (w : EuclideanSpace ℝ (Fin d)) :
    centeredBias w 0 = 0 := by simp [centeredBias_def]

/-- The anchor point `x₀` always lies on the hyperplane with bias `centeredBias w x₀`. -/
theorem mem_partitionHyperplane_centeredBias (w x₀ : EuclideanSpace ℝ (Fin d)) :
    x₀ ∈ partitionHyperplane w (centeredBias w x₀) := by simp [centeredBias_def]

/-- For `w ≠ 0`, the distance from `x` to the centered hyperplane through `x₀` is at most
`dist x x₀` (by Cauchy–Schwarz). -/
theorem hyperplaneDistance_centeredBias_le {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    hyperplaneDistance w (centeredBias w x₀) x ≤ dist x x₀ :=
  hyperplaneDistance_le_dist_of_mem hw (mem_partitionHyperplane_centeredBias w x₀)

/-- Density lower bound for centered biases: whenever `0 < N`, the fraction of nonzero
directions whose anchor point `xBase i` lies within distance `τ` of `x` lower-bounds
`hyperplaneDensity`. -/
theorem hyperplaneDensity_centeredBias_ge (hN : 0 < N) (τ : ℝ)
    (W xBase : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ((Finset.univ.filter fun i ↦ W i ≠ 0 ∧ dist x (xBase i) ≤ τ).card : ℝ) / (N : ℝ) ≤
      hyperplaneDensity τ W (fun i ↦ centeredBias (W i) (xBase i)) x := by
  rw [hyperplaneDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  refine Nat.cast_le.mpr (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1, (hyperplaneDistance_centeredBias_le hi.1 (xBase i) x).trans hi.2⟩

end Hyperplanes

/-! ### Canonical `Real.tanh` activation properties -/

section TanhProperties

/-- Strict uniform bound `|Real.tanh t| < 1` for every `t : ℝ`. -/
theorem abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 := Real.abs_tanh_lt_one t

/-- Non-strict uniform bound `|Real.tanh t| ≤ 1` for every `t : ℝ`. -/
theorem abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := (Real.abs_tanh_lt_one t).le

/-- Smoothness (`C^∞`) of the canonical hyperbolic tangent activation `Real.tanh`. -/
theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := Real.contDiff_tanh

/-- Non-constancy of `Real.tanh`: `Real.tanh 0 ≠ Real.tanh 1`. -/
theorem tanh_nonconstant : Real.tanh 0 ≠ Real.tanh 1 :=
  (Real.tanh_strictMono (zero_lt_one' ℝ)).ne

variable {d N : ℕ}

/-- Every `Real.tanh` ridge atom is strictly bounded in magnitude by `1`. -/
theorem abs_ridgeAtom_tanh_lt_one (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : |ridgeAtom Real.tanh w b x| < 1 := Real.abs_tanh_lt_one _

/-- Every `Real.tanh` ridge atom is `C^n` for arbitrary `n : WithTop ℕ∞`. -/
theorem contDiff_ridgeAtom_tanh {n : WithTop ℕ∞} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ContDiff ℝ n (ridgeAtom Real.tanh w b) := contDiff_ridgeAtom Real.contDiff_tanh w b

/-- Every shallow `Real.tanh` network is `C^n` for arbitrary `n : WithTop ℕ∞`. -/
theorem contDiff_eval_tanh {n : WithTop ℕ∞} (P : Params d N) :
    ContDiff ℝ n (eval Real.tanh P) := contDiff_eval Real.contDiff_tanh P

/-- Pointwise evaluation of a `Real.tanh` network is bounded by the `ℓ¹` norm of its weights. -/
theorem abs_eval_tanh_le (P : Params d N) (x : EuclideanSpace ℝ (Fin d)) :
    |eval Real.tanh P x| ≤ ∑ i : Fin N, |P.weights i| := by
  simpa using abs_eval_le_of_bound abs_tanh_le_one P x

/-- Whenever at least one output weight is nonzero, a `Real.tanh` network's magnitude is
strictly less than the `ℓ¹` norm of its output weights. -/
theorem abs_eval_tanh_lt (P : Params d N) (x : EuclideanSpace ℝ (Fin d))
    (hP : ∃ i : Fin N, P.weights i ≠ 0) :
    |eval Real.tanh P x| < ∑ i : Fin N, |P.weights i| := by
  obtain ⟨i₀, hi₀⟩ := hP
  calc |eval Real.tanh P x|
      ≤ ∑ i : Fin N, |P.weights i| * |ridgeAtom Real.tanh (P.dirs i) (P.biases i) x| :=
        abs_eval_le_sum Real.tanh P x
    _ < ∑ i : Fin N, |P.weights i| :=
        Finset.sum_lt_sum (fun i _ ↦ mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_le_one _))
          ⟨i₀, Finset.mem_univ i₀, mul_lt_of_lt_one_right (abs_pos.mpr hi₀) (abs_tanh_lt_one _)⟩

end TanhProperties

/-! ### Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private def e0Fin2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private def e1Fin2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private lemma e0Fin2_ne_zero : e0Fin2 ≠ 0 := fun h ↦ by
  have h0 : e0Fin2.ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := by rw [h]
  norm_num [e0Fin2] at h0

private lemma norm_e0Fin2 : ‖e0Fin2‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [e0Fin2, Fin.sum_univ_two]

private lemma inner_e0_e0 : ⟪e0Fin2, e0Fin2⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e0Fin2, one_pow]

private lemma inner_e0_e1 : ⟪e0Fin2, e1Fin2⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e0Fin2, e1Fin2]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `e₁` lies on `{x | ⟪e₀, x⟫_ℝ + 0 = 0}`. -/
theorem witness_mem_partitionHyperplane_fin2 :
    ∃ (w x : EuclideanSpace ℝ (Fin 2)) (b : ℝ), w ≠ 0 ∧ x ∈ partitionHyperplane w b :=
  ⟨e0Fin2, e1Fin2, 0, e0Fin2_ne_zero, by simp [inner_e0_e1]⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: `e₀` misses `{x | ⟪e₀, x⟫_ℝ + 0 = 0}`. -/
theorem witness_not_mem_partitionHyperplane_fin2 :
    ∃ (w x : EuclideanSpace ℝ (Fin 2)) (b : ℝ), w ≠ 0 ∧ x ∉ partitionHyperplane w b :=
  ⟨e0Fin2, e0Fin2, 0, e0Fin2_ne_zero, by simp [e0Fin2_ne_zero]⟩

/-- Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` for
`closedBall_inter_partitionHyperplane_nonempty_iff`: `{x | ⟪e₀, x⟫_ℝ - 1 = 0}` intersects
`Metric.closedBall 0 1` but misses `Metric.closedBall 0 (1 / 2)`. -/
theorem witness_closedBall_inter_partitionHyperplane_fin2 :
    ∃ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
          partitionHyperplane w (-1)).Nonempty ∧
      ¬ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∩
          partitionHyperplane w (-1)).Nonempty := by
  refine ⟨e0Fin2, e0Fin2_ne_zero, ?_, ?_⟩
  · rw [closedBall_inter_partitionHyperplane_nonempty_iff e0Fin2_ne_zero,
      hyperplaneDistance_def, inner_zero_right, zero_add, abs_neg, abs_one, norm_e0Fin2, div_one]
  · rw [closedBall_inter_partitionHyperplane_nonempty_iff e0Fin2_ne_zero,
      hyperplaneDistance_def, inner_zero_right, zero_add, abs_neg, abs_one, norm_e0Fin2, div_one]
    norm_num

/-- Sharpness witness for the zero-direction guard in `hyperplaneDensity`: a zero weight vector
`w = 0` with `b = 1` has totalized `hyperplaneDistance 0 1 0 = 0 ≤ 0`, yet does NOT contribute
to `hyperplaneDensity`, yielding density `0`. -/
theorem witness_hyperplaneDensity_zero_dir_excluded_fin2 :
    hyperplaneDistance (0 : EuclideanSpace ℝ (Fin 2)) 1 0 ≤ 0 ∧
      hyperplaneDensity (0 : ℝ) (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun _ : Fin 1 ↦ (1 : ℝ)) 0 = 0 :=
  ⟨by simp, hyperplaneDensity_eq_zero_of_all_zero_dir _ _ _ _ fun _ ↦ rfl⟩

/-- Mixed witness on `EuclideanSpace ℝ (Fin 2)`: with `W 0 = 0, b 0 = 1` and `W 1 = e₀, b 1 = 0`,
only the nonzero direction contributes at `x = 0, τ = 0`, giving `hyperplaneDensity = 1 / 2`. -/
theorem witness_hyperplaneDensity_half_fin2 :
    ∃ (W : Fin 2 → EuclideanSpace ℝ (Fin 2)) (b : Fin 2 → ℝ),
      W 0 = 0 ∧ b 0 = 1 ∧ W 1 ≠ 0 ∧ hyperplaneDensity (0 : ℝ) W b 0 = 1 / 2 := by
  refine ⟨![(0 : EuclideanSpace ℝ (Fin 2)), e0Fin2], ![(1 : ℝ), 0], rfl, rfl, e0Fin2_ne_zero, ?_⟩
  rw [hyperplaneDensity_def]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
      (![(0 : EuclideanSpace ℝ (Fin 2)), e0Fin2] i) ≠ 0 ∧
        hyperplaneDistance (![(0 : EuclideanSpace ℝ (Fin 2)), e0Fin2] i)
          (![(1 : ℝ), 0] i) 0 ≤ 0) = {1} := by
    ext i; fin_cases i
    · simp
    · simp [e0Fin2_ne_zero, hyperplaneDistance_def]
  rw [hfilt]; norm_num

/-- Non-vacuity witness for `widthClass` and `hypothesisSpace` on `EuclideanSpace ℝ (Fin 2)`:
a single `Real.tanh` neuron lies in `widthClass 2 Real.tanh 1` but outside
`widthClass 2 Real.tanh 0 = {0}`. -/
theorem witness_widthClass_nontrivial_fin2 :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      f ∈ widthClass 2 Real.tanh 1 ∧ f ∉ widthClass 2 Real.tanh 0 := by
  refine ⟨ridgeAtom Real.tanh e0Fin2 0, ridgeAtom_mem_widthClass_one Real.tanh e0Fin2 0, ?_⟩
  rw [widthClass_zero, Set.mem_singleton_iff]
  intro h
  have h1 : ridgeAtom Real.tanh e0Fin2 0 e0Fin2 = 0 := congrFun h e0Fin2
  rw [ridgeAtom_def, inner_e0_e0, add_zero] at h1
  exact tanh_nonconstant (by rw [Real.tanh_zero, h1])

end Witnesses

end ShallowNetwork
