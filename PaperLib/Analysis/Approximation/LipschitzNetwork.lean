/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import TauCeti.Geometry.Neuromanifold.MLP.Parameters

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Euclidean Neural Network Carriers and Global Spectral-Norm Lipschitz Bound

Develops finite-dimensional Euclidean multilayer perceptrons (`NeuralNetwork.EuclideanMLP`),
affine parameter spaces (`NeuralNetwork.EuclideanMLP.Params`), prefix and full forward evaluation
(`NeuralNetwork.EuclideanMLP.evalPrefix`, `NeuralNetwork.EuclideanMLP.eval`), canonical embedding
into `TauCeti.Neuromanifold.MLPSpec` (`NeuralNetwork.EuclideanMLP.toMLPSpec`,
`NeuralNetwork.EuclideanMLP.toMLPSpecParams`,
`NeuralNetwork.EuclideanMLP.eval_eq_mlpspec_evalPrefix`), and the global spectral-norm Lipschitz
bound (`NeuralNetwork.EuclideanMLP.lipschitzWith_eval`).

## Main declarations

* `Matrix.l2_opNorm_finOne`: exact `ℓ²` operator norm of a `1 × 1` real matrix.
* `NeuralNetwork.EuclideanMLP`, `NeuralNetwork.EuclideanMLP.Params`,
  `NeuralNetwork.EuclideanMLP.evalPrefix`, `NeuralNetwork.EuclideanMLP.evalPrefix_zero`,
  `NeuralNetwork.EuclideanMLP.evalPrefix_succ`, `NeuralNetwork.EuclideanMLP.eval`,
  `NeuralNetwork.EuclideanMLP.eval_def`, `NeuralNetwork.EuclideanMLP.eval_depth_zero`,
  `NeuralNetwork.EuclideanMLP.eval_succ`, `NeuralNetwork.EuclideanMLP.toMLPSpec`,
  `NeuralNetwork.EuclideanMLP.toMLPSpecParams`,
  `NeuralNetwork.EuclideanMLP.eval_eq_mlpspec_evalPrefix`: depth-`L` Euclidean multilayer
  perceptrons and correspondence with `TauCeti.Neuromanifold.MLPSpec`.
* `NeuralNetwork.EuclideanMLP.lipschitzWith_eval`: global `ℓ²` Lipschitz continuity of
  `EuclideanMLP.eval` with constant `∏ ℓ, ‖(θ ℓ).1‖₊` when every activation is `1`-Lipschitz.

## References

* Maksym Shamrai, *Closed-Form Robustness Bounds for Second-Order Pruning of Neural Controller
  Policies*, arXiv:2507.02953 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace Matrix

/-- The `ℓ²` operator norm of a `1 × 1` real matrix `A` equals `|A 0 0|`. -/
theorem l2_opNorm_finOne (A : Matrix (Fin 1) (Fin 1) ℝ) : ‖A‖ = |A 0 0| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg (A 0 0)) fun x ↦ ?_
    have hnorm_x : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    have hnorm_Ax : ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (A *ᵥ x)‖ = |A 0 0 * x 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Matrix.mulVec, dotProduct, Real.sqrt_sq_eq_abs]
    change ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (A *ᵥ x)‖ ≤ |A 0 0| * ‖x‖
    rw [hnorm_Ax, hnorm_x, abs_mul]
  · simpa using Matrix.norm_apply_le_l2_opNorm A 0 0

end Matrix

/-! ### 1. Euclidean Multilayer Perceptrons and Prefix Evaluation -/

namespace NeuralNetwork

/-- A finite-dimensional real multilayer perceptron specification of depth `L` with Euclidean
spaces at every layer and an explicit scalar activation at each layer `ℓ : Fin L`. -/
@[ext]
structure EuclideanMLP (L : ℕ) where
  /-- Layer widths `d₀, …, d_L`. -/
  width : Fin (L + 1) → ℕ
  /-- Scalar activation function applied coordinatewise at layer `ℓ`. -/
  activation : Fin L → ℝ → ℝ

namespace EuclideanMLP

section Evaluation

open TauCeti.Neuromanifold (MLPSpec)

variable {L : ℕ}

/-- Affine parameter space of a Euclidean MLP: a weight matrix `W_ℓ` and bias vector `b_ℓ` for
each layer `ℓ : Fin L`. -/
abbrev Params (M : EuclideanMLP L) : Type :=
  (ℓ : Fin L) →
    Matrix (Fin (M.width ℓ.succ)) (Fin (M.width ℓ.castSucc)) ℝ ×
      EuclideanSpace ℝ (Fin (M.width ℓ.succ))

/-- Prefix evaluation of a Euclidean MLP: `h₀ = x` and
`h_{ℓ+1} = compMap (σ_ℓ) (W_ℓ h_ℓ + b_ℓ)`. -/
@[expose] def evalPrefix (M : EuclideanMLP L) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    (i : Fin (L + 1)) → EuclideanSpace ℝ (Fin (M.width i)) :=
  Fin.induction x fun ℓ h ↦
    EuclideanSpace.compMap (M.activation ℓ)
      (WithLp.toLp 2 ((θ ℓ).1 *ᵥ (h : EuclideanSpace ℝ _)) + (θ ℓ).2)

/-- The zeroth prefix of `EuclideanMLP.evalPrefix` is the input vector. -/
@[simp]
theorem evalPrefix_zero (M : EuclideanMLP L) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    M.evalPrefix θ x 0 = x :=
  Fin.induction_zero ..

/-- Recursive step of `EuclideanMLP.evalPrefix`. -/
@[simp]
theorem evalPrefix_succ (M : EuclideanMLP L) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) (ℓ : Fin L) :
    M.evalPrefix θ x ℓ.succ =
      EuclideanSpace.compMap (M.activation ℓ)
        (WithLp.toLp 2 ((θ ℓ).1 *ᵥ M.evalPrefix θ x ℓ.castSucc) + (θ ℓ).2) :=
  Fin.induction_succ ..

/-- Full forward evaluation of a Euclidean MLP at layer `Fin.last L`. -/
@[expose] def eval (M : EuclideanMLP L) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    EuclideanSpace ℝ (Fin (M.width (Fin.last L))) :=
  M.evalPrefix θ x (Fin.last L)

/-- Definitional unfolding of `EuclideanMLP.eval`. -/
theorem eval_def (M : EuclideanMLP L) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    M.eval θ x = M.evalPrefix θ x (Fin.last L) :=
  rfl

/-- A depth-zero Euclidean MLP evaluates to the identity map. -/
@[simp]
theorem eval_depth_zero (M : EuclideanMLP 0) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    M.eval θ x = x :=
  M.evalPrefix_zero θ x

/-- Evaluation of a positive-depth Euclidean MLP applies the final layer to the last hidden
prefix. -/
theorem eval_succ (M : EuclideanMLP (L + 1)) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    M.eval θ x =
      EuclideanSpace.compMap (M.activation (Fin.last L))
        (WithLp.toLp 2 ((θ (Fin.last L)).1 *ᵥ M.evalPrefix θ x (Fin.last L).castSucc) +
          (θ (Fin.last L)).2) :=
  M.evalPrefix_succ θ x (Fin.last L)

/-- Embeds a depth-`L` `EuclideanMLP` into `TauCeti.Neuromanifold.MLPSpec ℝ (L + 1)` by
appending a dummy affine output layer of width `M.width (Fin.last L)`. -/
@[expose] def toMLPSpec (M : EuclideanMLP L) : MLPSpec ℝ (L + 1) where
  width := Fin.snoc M.width (M.width (Fin.last L))
  activation ℓ := M.activation ℓ

private lemma snoc_width_eq (M : EuclideanMLP L) (j : Fin (L + 1)) :
    M.toMLPSpec.width j.castSucc = M.width j := by
  simp [toMLPSpec]

/-- Transports parameters `θ : M.Params` to parameters of `M.toMLPSpec` with an identity output
layer. -/
@[expose] def toMLPSpecParams (M : EuclideanMLP L) (θ : M.Params) : M.toMLPSpec.Parameters :=
  fun p ↦
    if h : p.val < L then
      let ℓ : Fin L := ⟨p.val, h⟩
      have hp0 : M.toMLPSpec.width p.castSucc = M.width ℓ.castSucc := by
        have hp_eq : p = ℓ.castSucc := Fin.ext rfl
        rw [hp_eq]
        exact snoc_width_eq M ℓ.castSucc
      have hp1 : M.toMLPSpec.width p.succ = M.width ℓ.succ := by
        have hp_eq : p.succ = ℓ.succ.castSucc := Fin.ext rfl
        rw [hp_eq]
        exact snoc_width_eq M ℓ.succ
      (fun r c ↦ (θ ℓ).1 (Fin.cast hp1 r) (Fin.cast hp0 c),
        fun r ↦ (θ ℓ).2 (Fin.cast hp1 r))
    else
      have hpL : p.val = L := by
        have hp_lt := p.isLt
        omega
      have hp0 : M.toMLPSpec.width p.castSucc = M.width (Fin.last L) := by
        have hp_eq : p = Fin.last L := Fin.ext (by simp [hpL])
        rw [hp_eq]
        exact snoc_width_eq M (Fin.last L)
      have hp1 : M.toMLPSpec.width p.succ = M.width (Fin.last L) := by
        have hp_eq : p.succ = Fin.last (L + 1) := Fin.ext (by simp [hpL])
        rw [hp_eq]
        simp [toMLPSpec]
      (fun r c ↦ if Fin.cast hp1 r = Fin.cast hp0 c then 1 else 0, 0)

private theorem evalPrefix_eq_mlpspec_evalPrefix (M : EuclideanMLP L) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) (j : Fin (L + 1)) (i : Fin (M.width j)) :
    M.evalPrefix θ x j i =
      M.toMLPSpec.evalPrefix (M.toMLPSpecParams θ)
        (fun k ↦ x (Fin.cast (snoc_width_eq M 0) k))
        j.castSucc
        (Fin.cast (snoc_width_eq M j).symm i) := by
  induction j using Fin.induction with
  | zero =>
    change x.ofLp i =
      M.toMLPSpec.evalPrefix (M.toMLPSpecParams θ)
        (fun k ↦ x.ofLp (Fin.cast (snoc_width_eq M 0) k)) 0
        (Fin.cast (snoc_width_eq M 0).symm i)
    rw [MLPSpec.evalPrefix_zero]
    exact congrArg x.ofLp (Fin.ext rfl)
  | succ ℓ ih =>
    rw [evalPrefix_succ, EuclideanSpace.compMap_apply]
    simp only [PiLp.add_apply]
    have hspec_succ :
        M.toMLPSpec.evalPrefix (M.toMLPSpecParams θ)
          (fun k ↦ x (Fin.cast (snoc_width_eq M 0) k))
          (ℓ.succ : Fin (L + 1)).castSucc
          (Fin.cast (snoc_width_eq M ℓ.succ).symm i) =
        M.activation ℓ
          (((M.toMLPSpecParams θ ℓ.castSucc).1 *ᵥ
              M.toMLPSpec.evalPrefix (M.toMLPSpecParams θ)
                (fun k ↦ x (Fin.cast (snoc_width_eq M 0) k))
                ℓ.castSucc.castSucc)
              (Fin.cast (snoc_width_eq M ℓ.succ).symm i) +
            (M.toMLPSpecParams θ ℓ.castSucc).2
              (Fin.cast (snoc_width_eq M ℓ.succ).symm i)) := by
      have hsucc := congrFun
        (MLPSpec.evalPrefix_succ M.toMLPSpec (M.toMLPSpecParams θ)
          (fun k ↦ x (Fin.cast (snoc_width_eq M 0) k)) ℓ.castSucc)
        (Fin.cast (snoc_width_eq M ℓ.succ).symm i)
      rw [MLPSpec.layerActivation_castSucc] at hsucc
      exact hsucc
    rw [hspec_succ]
    congr 1
    have hlt : (ℓ.castSucc : Fin (L + 1)).val < L := ℓ.isLt
    dsimp only [toMLPSpecParams]
    split_ifs
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv (Fin.castOrderIso (snoc_width_eq M ℓ.castSucc).symm).toEquiv _ _
      fun c ↦ ?_
    have hmat : ∀ (k : Fin L) (hk : k = ℓ) (n₁ n₂ : ℕ)
        (h1 : n₁ = M.width k.succ) (h2 : M.width ℓ.succ = n₁)
        (h3 : n₂ = M.width k.castSucc) (h4 : M.width ℓ.castSucc = n₂),
        (θ k).1 (Fin.cast h1 (Fin.cast h2 i)) (Fin.cast h3 (Fin.cast h4 c)) = (θ ℓ).1 i c := by
      rintro k rfl n₁ n₂ h1 h2 h3 h4
      rfl
    change (θ ℓ).1 i c *
        (M.evalPrefix θ x ℓ.castSucc).ofLp c =
      (θ ⟨(ℓ.castSucc : Fin (L + 1)).val, hlt⟩).1 (Fin.cast _ (Fin.cast _ i))
          (Fin.cast _ (Fin.cast (snoc_width_eq M ℓ.castSucc).symm c)) *
        M.toMLPSpec.evalPrefix (M.toMLPSpecParams θ)
          (fun k ↦ x.ofLp (Fin.cast (snoc_width_eq M 0) k))
          ℓ.castSucc.castSucc (Fin.cast (snoc_width_eq M ℓ.castSucc).symm c)
    rw [ih c, hmat ⟨(ℓ.castSucc : Fin (L + 1)).val, hlt⟩ rfl]

/-- `EuclideanMLP.eval` agrees coordinatewise with the `(Fin.last L).castSucc` prefix evaluation of
the embedded `TauCeti.Neuromanifold.MLPSpec`. -/
theorem eval_eq_mlpspec_evalPrefix (M : EuclideanMLP L) (θ : M.Params)
    (x : EuclideanSpace ℝ (Fin (M.width 0))) :
    (M.eval θ x).ofLp = fun i ↦
      M.toMLPSpec.evalPrefix (M.toMLPSpecParams θ)
        (fun k ↦ x (Fin.cast (by simp [toMLPSpec]) k))
        (Fin.last L).castSucc
        (Fin.cast (by simp [toMLPSpec]) i) := by
  ext i
  exact evalPrefix_eq_mlpspec_evalPrefix M θ x (Fin.last L) i

end Evaluation

/-! ### 2. Spectral-Norm Global Lipschitz Bound and Layerwise Perturbation Bounds -/

section SpectralLipschitz

variable {L : ℕ}

private lemma lipschitzWith_evalPrefix (M : EuclideanMLP L) (θ : M.Params)
    (hact : ∀ ℓ, LipschitzWith 1 (M.activation ℓ)) (i : Fin (L + 1)) :
    LipschitzWith
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < i), ‖(θ ℓ).1‖₊)
      (fun x ↦ M.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    have hempty : Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < 0) = ∅ := by
      ext ℓ
      simp
    have hid : (fun x : EuclideanSpace ℝ (Fin (M.width 0)) ↦ M.evalPrefix θ x 0) = id :=
      funext fun x ↦ evalPrefix_zero M θ x
    rw [hempty, Finset.prod_empty, hid]
    exact LipschitzWith.id
  | succ ℓ₀ ih =>
    have hsplit : Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < ℓ₀.succ) =
        insert ℓ₀ (Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < ℓ₀.castSucc)) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      exact le_iff_eq_or_lt
    have hnotMem : ℓ₀ ∉ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < ℓ₀.castSucc) := by
      simp
    rw [hsplit, Finset.prod_insert hnotMem]
    have hstep : LipschitzWith ‖(θ ℓ₀).1‖₊
        (fun v : EuclideanSpace ℝ (Fin (M.width ℓ₀.castSucc)) ↦
          EuclideanSpace.compMap (M.activation ℓ₀)
            (WithLp.toLp 2 ((θ ℓ₀).1 *ᵥ v) + (θ ℓ₀).2)) := by
      have hlin : LipschitzWith ‖(θ ℓ₀).1‖₊
          (fun v : EuclideanSpace ℝ (Fin (M.width ℓ₀.castSucc)) ↦
            WithLp.toLp 2 ((θ ℓ₀).1 *ᵥ v)) := by
        refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : WithLp.toLp 2 ((θ ℓ₀).1 *ᵥ u) - WithLp.toLp 2 ((θ ℓ₀).1 *ᵥ v) =
            WithLp.toLp 2 ((θ ℓ₀).1 *ᵥ (u - v)) := by
          ext j
          simp [Matrix.mulVec_sub]
        rw [hsub]
        exact (θ ℓ₀).1.l2_opNorm_mulVec (u - v)
      have hadd : LipschitzWith 1
          (fun w : EuclideanSpace ℝ (Fin (M.width ℓ₀.succ)) ↦ w + (θ ℓ₀).2) :=
        LipschitzWith.of_dist_le_mul fun u v ↦ by simp [dist_eq_norm]
      simpa only [Function.comp_def, one_mul] using
        (EuclideanSpace.lipschitzWith_compMap (hact ℓ₀)).comp (hadd.comp hlin)
    simpa only [Function.comp_def, evalPrefix_succ] using hstep.comp ih

/-- **Global spectral-norm Lipschitz bound for Euclidean MLPs**: when every layer activation is
`1`-Lipschitz, `M.eval θ` is Lipschitz with constant `∏ ℓ, ‖(θ ℓ).1‖₊` in the `ℓ²` operator norm.
-/
theorem lipschitzWith_eval (M : EuclideanMLP L) (θ : M.Params)
    (hact : ∀ ℓ, LipschitzWith 1 (M.activation ℓ)) :
    LipschitzWith (∏ ℓ : Fin L, ‖(θ ℓ).1‖₊) (M.eval θ) := by
  have huniv : Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.castSucc < Fin.last L) = Finset.univ := by
    ext ℓ
    simp [Fin.castSucc_lt_last]
  have h := lipschitzWith_evalPrefix M θ hact (Fin.last L)
  rwa [huniv] at h

end SpectralLipschitz

end EuclideanMLP

end NeuralNetwork
