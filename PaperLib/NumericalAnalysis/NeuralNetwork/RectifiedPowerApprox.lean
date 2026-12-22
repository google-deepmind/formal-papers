/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import PaperLib.NumericalAnalysis.NeuralNetwork.ResNet
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.L2Bracketing
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Rectified-Power Neural Networks: Smoothness, Complexity, and Covering Bounds

Feedforward neural networks (`NeuralNetwork.ANN`) with rectified power ($B$-spline / RePU)
activations $\sigma_p(x) = \max(x, 0)^p$ ($p \in \mathbb{N}$), building on `NeuralNetwork.reluPow`:
1. **Activation regularity (`reluPow`)**: $\sigma_p$ is globally $C^m$ for $m + 1 \le p$.
2. **Pseudo-dimension bounds (Bartlett–Harvey–Liaw–Mehrabian 2019, Theorem 7)**:
   $O(S L \log S + S L^2 \log(p + 1))$ for fixed architectures and architecture unions.
3. **Population $L^2(\mu)$ covering numbers from pseudo-dimension**:
   $\log \mathcal{N}(\varepsilon, \mathcal{F}, L^2(\mu)) \le
   C \, d \log(B\sqrt{\mu(\Omega)}/\varepsilon + 2)$ on every finite measure space.
4. **ReLU smoothness obstruction**: non-affine depth-2 `relu` networks fail $C^1$ and $C^{1,1}$.

## Main declarations

- `NeuralNetwork.deriv_reluPow`, `NeuralNetwork.contDiff_reluPow`,
  `NeuralNetwork.ANN.contDiff_realizeEuclidScalar_reluPow`.
- `NeuralNetwork.reluPowArchClass`, `NeuralNetwork.reluPowEuclidArchClass`,
  `NeuralNetwork.boundedReluPowArchClass`, `NeuralNetwork.boundedReluPowEuclidClass`,
  `NeuralNetwork.maskedReluPowArchClass`, `NeuralNetwork.maskedReluPowEuclidClass`,
  `NeuralNetwork.ANN.hasPseudoDimLe_reluPowEuclidArchClass`,
  `NeuralNetwork.hasPseudoDimLe_boundedReluPowEuclidClass`,
  `NeuralNetwork.ANN.hasPseudoDimLe_maskedReluPowEuclidClass`.
- `NeuralNetwork.toLpSet`, `NeuralNetwork.dist_toLp_eq_l2Norm`,
  `NeuralNetwork.exists_finset_l2Norm_cover_of_hasPseudoDimLe`,
  `NeuralNetwork.coveringNumber_toLpSet_le_of_hasPseudoDimLe`.
- `NeuralNetwork.not_differentiableAt_relu_sub`, `NeuralNetwork.not_contDiffOn_one_relu_sub`,
  `NeuralNetwork.not_lipschitzOnWith_deriv_relu_sub`,
  `NeuralNetwork.exists_ann_relu_not_contDiffOn_one`.

## References

* Ruofan Wu, Jiawei Qiao, Mingzhe Wu, Wen Yu, Ming Zheng, et al., *Neural Frailty Machine:
  Beyond proportional hazard assumption in neural survival regressions*, arXiv:2303.10358 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

/-! ### 1. Rectified Power Activation and $C^m$ Smoothness -/

section ReluPow

lemma reluPow_zero (x : ℝ) : reluPow 0 x = 1 := reluPow_zero_exp x

@[simp, grind =] lemma reluPow_one_eq_relu : reluPow 1 = relu := funext reluPow_one

lemma reluPow_one_apply (x : ℝ) : reluPow 1 x = relu x := reluPow_one x

lemma reluPow_of_nonpos {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : x ≤ 0) : reluPow p x = 0 :=
  reluPow_eq_zero_of_nonpos (by omega) hx

lemma reluPow_of_nonneg (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : reluPow p x = x ^ p :=
  reluPow_eq_pow_of_nonneg p hx

lemma reluPow_le_abs_pow (p : ℕ) (x : ℝ) : reluPow p x ≤ |x| ^ p := by
  rcases le_total 0 x with hx | hx
  · rw [reluPow_of_nonneg p hx, abs_of_nonneg hx]
  · rw [reluPow_def, relu_eq_zero_of_nonpos hx]; exact pow_le_pow_left₀ le_rfl (abs_nonneg x) p

/-- Derivative of `reluPow p` for `2 ≤ p`. -/
theorem deriv_reluPow {p : ℕ} (hp : 2 ≤ p) :
    deriv (reluPow p) = fun x ↦ (p : ℝ) * reluPow (p - 1) x :=
  funext fun x ↦ (hasDerivAt_reluPow hp x).deriv

/-- `reluPow p` is `ContDiff ℝ m` whenever `m + 1 ≤ p`. -/
theorem contDiff_reluPow {m p : ℕ} (hmp : m + 1 ≤ p) : ContDiff ℝ m (reluPow p) := by
  induction m generalizing p with
  | zero => exact contDiff_zero.mpr (continuous_reluPow p)
  | succ m ih =>
    push_cast; rw [contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_reluPow (by omega) x).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [deriv_reluPow (by omega)]; exact contDiff_const.mul (ih (p := p - 1) (by omega))

/-- Every `ANNChain` realized with `reluPow p` is `ContDiff ℝ m` whenever `m + 1 ≤ p`. -/
theorem ANNChain.contDiff_realize_reluPow {d_in d_out : ℕ} (c : ANNChain d_in d_out)
    {m p : ℕ} (hmp : m + 1 ≤ p) : ContDiff ℝ m (c.realize (reluPow p)) :=
  c.contDiff_realize (contDiff_reluPow hmp)

/-- Every `ANN` realized with `reluPow p` is `ContDiff ℝ m` whenever `m + 1 ≤ p`. -/
theorem ANN.contDiff_realize_reluPow (Φ : ANN) {m p : ℕ} (hmp : m + 1 ≤ p) :
    ContDiff ℝ m (Φ.realize (reluPow p)) := Φ.contDiff_realize (contDiff_reluPow hmp)

/-- Every scalar Euclidean `ANN` realized with `reluPow p` is `ContDiff ℝ m` for `m + 1 ≤ p`. -/
theorem ANN.contDiff_realizeEuclidScalar_reluPow (Φ : ANN) {m p d : ℕ} (hmp : m + 1 ≤ p)
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ContDiff ℝ m (Φ.realizeEuclidScalar (reluPow p) hin hout) :=
  Φ.contDiff_realizeEuclidScalar (contDiff_reluPow hmp) hin hout

end ReluPow

/-! ### 2. Rectified-Power Architecture Classes and BHLM (2019, Theorem 7) Pseudo-Dimension -/

section PseudoDimension

/-- Scalar functions `(Fin z → ℝ) → ℝ` realized by `reluPow p` networks of shape `dims`. -/
def reluPowArchClass (p z : ℕ) (dims : List ℕ) : Set ((Fin z → ℝ) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
    Φ.dims = dims ∧ f = fun x ↦ Φ.realizeAt (reluPow p) hin hout x 0}

lemma reluPowArchClass_def (p z : ℕ) (dims : List ℕ) :
    reluPowArchClass p z dims =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.dims = dims ∧ f = fun x ↦ Φ.realizeAt (reluPow p) hin hout x 0} := rfl

@[simp, grind =] theorem reluPowArchClass_one (z : ℕ) (dims : List ℕ) :
    reluPowArchClass 1 z dims = reluArchClass z dims := by
  ext f; simp [reluPowArchClass_def, reluArchClass_def]

/-- Scalar functions `EuclideanSpace ℝ (Fin z) → ℝ` realized by `reluPow p` networks of shape
`dims`. -/
def reluPowEuclidArchClass (p z : ℕ) (dims : List ℕ) : Set (EuclideanSpace ℝ (Fin z) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
    Φ.dims = dims ∧ f = Φ.realizeEuclidScalar (reluPow p) hin hout}

lemma reluPowEuclidArchClass_def (p z : ℕ) (dims : List ℕ) :
    reluPowEuclidArchClass p z dims =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.dims = dims ∧ f = Φ.realizeEuclidScalar (reluPow p) hin hout} := rfl

@[simp, grind =] theorem reluPowEuclidArchClass_one (z : ℕ) (dims : List ℕ) :
    reluPowEuclidArchClass 1 z dims = reluEuclidArchClass z dims := by
  ext f; simp [reluPowEuclidArchClass_def, reluEuclidArchClass_def]

/-- Union of `reluPow p` realizations on `Fin z → ℝ` with positive widths, `paramCount ≤ S_max`,
and `length ≤ L_max`. -/
def boundedReluPowArchClass (p z S_max L_max : ℕ) : Set ((Fin z → ℝ) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
    Φ.HasPosDims ∧ Φ.paramCount ≤ S_max ∧ Φ.length ≤ L_max ∧
      f = fun x ↦ Φ.realizeAt (reluPow p) hin hout x 0}

lemma boundedReluPowArchClass_def (p z S_max L_max : ℕ) :
    boundedReluPowArchClass p z S_max L_max =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.HasPosDims ∧ Φ.paramCount ≤ S_max ∧ Φ.length ≤ L_max ∧
          f = fun x ↦ Φ.realizeAt (reluPow p) hin hout x 0} := rfl

/-- Union of `reluPow p` Euclidean scalar realizations with positive widths, `paramCount ≤ S_max`,
and `length ≤ L_max`. -/
def boundedReluPowEuclidClass (p z S_max L_max : ℕ) : Set (EuclideanSpace ℝ (Fin z) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
    Φ.HasPosDims ∧ Φ.paramCount ≤ S_max ∧ Φ.length ≤ L_max ∧
      f = Φ.realizeEuclidScalar (reluPow p) hin hout}

lemma boundedReluPowEuclidClass_def (p z S_max L_max : ℕ) :
    boundedReluPowEuclidClass p z S_max L_max =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.HasPosDims ∧ Φ.paramCount ≤ S_max ∧ Φ.length ≤ L_max ∧
          f = Φ.realizeEuclidScalar (reluPow p) hin hout} := rfl

/-- Sparse-masked `reluPow p` coordinate scalar class with `S` free parameters (`slot`). -/
def maskedReluPowArchClass (p z S : ℕ) (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z)
    (hout₀ : Φ₀.outDim = 1) (slot : Fin Φ₀.chain.paramCount → Option (Fin S)) :
    Set ((Fin z → ℝ) → ℝ) :=
  {f | ∃ θ : Fin S → ℝ,
    f = fun x ↦ castVec hout₀.symm
      ((Φ₀.chain.ofParams fun q ↦ (slot q).elim 0 θ).realize (reluPow p)
        (castVec hin₀ x)) 0}

lemma maskedReluPowArchClass_def (p z S : ℕ) (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z)
    (hout₀ : Φ₀.outDim = 1) (slot : Fin Φ₀.chain.paramCount → Option (Fin S)) :
    maskedReluPowArchClass p z S Φ₀ hin₀ hout₀ slot =
      {f | ∃ θ : Fin S → ℝ,
        f = fun x ↦ castVec hout₀.symm
          ((Φ₀.chain.ofParams fun q ↦ (slot q).elim 0 θ).realize (reluPow p)
            (castVec hin₀ x)) 0} := rfl

/-- Sparse-masked `reluPow p` Euclidean scalar class with `S` free parameters (`slot`). -/
def maskedReluPowEuclidClass (p z S : ℕ) (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z)
    (hout₀ : Φ₀.outDim = 1) (slot : Fin Φ₀.chain.paramCount → Option (Fin S)) :
    Set (EuclideanSpace ℝ (Fin z) → ℝ) :=
  {f | ∃ θ : Fin S → ℝ,
    f = (ANN.mk Φ₀.inDim Φ₀.outDim
      (Φ₀.chain.ofParams fun q ↦ (slot q).elim 0 θ)).realizeEuclidScalar
      (reluPow p) hin₀ hout₀}

lemma maskedReluPowEuclidClass_def (p z S : ℕ) (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z)
    (hout₀ : Φ₀.outDim = 1) (slot : Fin Φ₀.chain.paramCount → Option (Fin S)) :
    maskedReluPowEuclidClass p z S Φ₀ hin₀ hout₀ slot =
      {f | ∃ θ : Fin S → ℝ,
        f = (ANN.mk Φ₀.inDim Φ₀.outDim
          (Φ₀.chain.ofParams fun q ↦ (slot q).elim 0 θ)).realizeEuclidScalar
          (reluPow p) hin₀ hout₀} := rfl

theorem maskedReluPowEuclidClass_subset_reluPowEuclidArchClass (p z S : ℕ) (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (slot : Fin Φ₀.chain.paramCount → Option (Fin S)) :
    maskedReluPowEuclidClass p z S Φ₀ hin₀ hout₀ slot ⊆ reluPowEuclidArchClass p z Φ₀.dims := by
  rintro _ ⟨θ, rfl⟩
  exact ⟨⟨Φ₀.inDim, Φ₀.outDim, Φ₀.chain.ofParams fun q ↦ (slot q).elim 0 θ⟩,
    hin₀, hout₀, ANNChain.dims_ofParams _ _, rfl⟩

theorem mem_reluPowArchClass_iff_exists_params {p z : ℕ} (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) {f : (Fin z → ℝ) → ℝ} :
    f ∈ reluPowArchClass p z Φ₀.dims ↔
      ∃ θ : Fin Φ₀.chain.paramCount → ℝ,
        f = fun x ↦ castVec hout₀.symm
          ((Φ₀.chain.ofParams θ).realize (reluPow p) (castVec hin₀ x)) 0 := by
  rcases Φ₀ with ⟨m₀, n₀, c₀⟩; dsimp only at hin₀ hout₀ ⊢; subst hin₀ hout₀
  refine ⟨?_, fun ⟨θ, h⟩ ↦ ⟨⟨m₀, 1, c₀.ofParams θ⟩, rfl, rfl, c₀.dims_ofParams θ, h⟩⟩
  rintro ⟨⟨m, n, c⟩, hin, hout, hdims, rfl⟩; dsimp only at hin hout hdims; subst hin hout
  obtain ⟨θ, rfl⟩ := c₀.exists_ofParams_eq_of_dims_eq c hdims
  exact ⟨θ, funext fun x ↦ by simp [ANN.realize_mk]⟩

private lemma totalDegree_optionPoly {S : ℕ} (v : Option (Fin S)) :
    (v.elim (0 : MvPolynomial (Fin S) ℝ) MvPolynomial.X).totalDegree ≤ 1 := by
  cases v <;> simp

private lemma eval_optionPoly {S : ℕ} (θ : Fin S → ℝ) (v : Option (Fin S)) :
    MvPolynomial.eval θ (v.elim (0 : MvPolynomial (Fin S) ℝ) MvPolynomial.X) = v.elim 0 θ := by
  cases v <;> simp

private noncomputable def affineLayerPolyRpow {S m d_in d_out : ℕ}
    (vars : Fin (d_out * (d_in + 1)) → Option (Fin S))
    (Q : Fin m → Fin d_in → MvPolynomial (Fin S) ℝ)
    (r : Fin m) (u : Fin d_out) : MvPolynomial (Fin S) ℝ :=
  (∑ j : Fin d_in,
      (vars (finProdFinEquiv (u, j.castSucc))).elim 0 MvPolynomial.X * Q r j) +
    (vars (finProdFinEquiv (u, Fin.last d_in))).elim 0 MvPolynomial.X

private lemma totalDegree_affineLayerPolyRpow_le {S m d_in d_out D : ℕ}
    (vars : Fin (d_out * (d_in + 1)) → Option (Fin S))
    (Q : Fin m → Fin d_in → MvPolynomial (Fin S) ℝ)
    (hQ : ∀ r j, (Q r j).totalDegree ≤ D) (r : Fin m) (u : Fin d_out) :
    (affineLayerPolyRpow vars Q r u).totalDegree ≤ D + 1 := by
  classical
  refine (MvPolynomial.totalDegree_add _ _).trans
    (max_le ?_ ((totalDegree_optionPoly _).trans (Nat.le_add_left _ _)))
  refine Finset.sum_induction
    (fun j : Fin d_in ↦
      (vars (finProdFinEquiv (u, j.castSucc))).elim 0 MvPolynomial.X * Q r j)
    (fun q : MvPolynomial (Fin S) ℝ ↦ MvPolynomial.totalDegree q ≤ D + 1)
    (fun _ _ ha hb ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le ha hb))
    (by simp) fun j _ ↦ ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    have := totalDegree_optionPoly (vars (finProdFinEquiv (u, j.castSucc)))
    have := hQ r j; omega)

private def polyDegBound (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => p * (polyDegBound p l + 1)

private lemma polyDegBound_add_one_le_pow {p l : ℕ} :
    polyDegBound p l + 1 ≤ (p + 1) ^ (l + 1) := by
  have haux : ∀ k, polyDegBound p k + 1 ≤ (p + 1) ^ k := fun k ↦ by
    induction k with
    | zero => simp [polyDegBound]
    | succ k ih =>
      calc polyDegBound p (k + 1) + 1 = p * (polyDegBound p k + 1) + 1 := rfl
        _ ≤ p * (p + 1) ^ k + (p + 1) ^ k :=
            Nat.add_le_add (Nat.mul_le_mul_left p ih) (Nat.one_le_pow k (p + 1) (by omega))
        _ = (p + 1) ^ (k + 1) := by ring
  exact (haux l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ l))

private theorem chain_piecewise_poly_partition_reluPow {p S m d_in d_out : ℕ} (hp : 1 ≤ p)
    (c₀ : ANNChain d_in d_out) (vars : Fin c₀.paramCount → Option (Fin S)) (s₀ : ℕ)
    {ι : Type} [Fintype ι] (R : ι → Set (Fin S → ℝ))
    (Q : ι → Fin m → Fin d_in → MvPolynomial (Fin S) ℝ)
    (hcov : ∀ θ : Fin S → ℝ, ∃ idx : ι, θ ∈ R idx)
    (hQ_deg : ∀ idx r j, (Q idx r j).totalDegree ≤ polyDegBound p s₀) :
    ∃ (κ : Type) (_ : Fintype κ) (R' : κ → Set (Fin S → ℝ))
      (Q' : κ → Fin m → Fin d_out → MvPolynomial (Fin S) ℝ),
      Fintype.card κ ≤ Fintype.card ι *
        ∏ l ∈ Finset.range (c₀.length - 1),
          (2 * (m * c₀.dimAt (l + 1)) * (p + 1) ^ (s₀ + l + 1) + 3) ^ S ∧
      (∀ θ : Fin S → ℝ, ∃ k : κ, θ ∈ R' k) ∧
      (∀ k r u, (Q' k r u).totalDegree ≤ polyDegBound p (s₀ + c₀.length - 1) + 1) ∧
      (∀ k θ, θ ∈ R' k → ∃ idx : ι, θ ∈ R idx ∧ ∀ r u,
        (c₀.ofParams fun q ↦ (vars q).elim 0 θ).realize (reluPow p)
            (fun j ↦ MvPolynomial.eval θ (Q idx r j)) u =
          MvPolynomial.eval θ (Q' k r u)) := by
  classical
  induction c₀ generalizing s₀ ι with
  | single L₀ =>
    exact ⟨ι, inferInstance, R, fun k r u ↦ affineLayerPolyRpow vars (Q k) r u, by simp, hcov,
      fun k r u ↦ by simpa [ANNChain.length_single] using
        totalDegree_affineLayerPolyRpow_le vars (Q k) (hQ_deg k) r u,
      fun k θ hθ ↦ ⟨k, hθ, fun r u ↦ by
        simp [affineLayerPolyRpow, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
          eval_optionPoly]⟩⟩
  | @cons d_in k_hid d_out head₀ tail₀ ih =>
    let vars_h : Fin (k_hid * (d_in + 1)) → Option (Fin S) :=
      fun q ↦ vars (Fin.castAdd tail₀.paramCount q)
    let vars_t : Fin tail₀.paramCount → Option (Fin S) :=
      fun q ↦ vars (Fin.natAdd (k_hid * (d_in + 1)) q)
    let P_pre : ι → Fin (m * k_hid) → MvPolynomial (Fin S) ℝ := fun idx ru ↦
      affineLayerPolyRpow vars_h (Q idx) (finProdFinEquiv.symm ru).1 (finProdFinEquiv.symm ru).2
    have hP_deg : ∀ idx ru, (P_pre idx ru).totalDegree ≤ polyDegBound p s₀ + 1 := fun idx _ ↦
      totalDegree_affineLayerPolyRpow_le vars_h (Q idx) (hQ_deg idx) _ _
    let ι₁ : Type := Σ idx : ι, {γ // γ ∈ MvPolynomial.signPatterns (P_pre idx)}
    let R₁ : ι₁ → Set (Fin S → ℝ) := fun s ↦
      {θ ∈ R s.1 | (fun ru ↦ decide (0 < MvPolynomial.eval θ (P_pre s.1 ru))) = s.2.val}
    let Q₁ : ι₁ → Fin m → Fin k_hid → MvPolynomial (Fin S) ℝ := fun s r u ↦
      if s.2.val (finProdFinEquiv (r, u)) then (P_pre s.1 (finProdFinEquiv (r, u))) ^ p else 0
    have hcov₁ : ∀ θ : Fin S → ℝ, ∃ s : ι₁, θ ∈ R₁ s := fun θ ↦
      let ⟨idx, hidx⟩ := hcov θ
      ⟨⟨idx, ⟨_, MvPolynomial.mem_signPatterns_iff.mpr ⟨θ, fun _ ↦ rfl⟩⟩⟩, hidx, rfl⟩
    have hQ₁_deg : ∀ s r u, (Q₁ s r u).totalDegree ≤ polyDegBound p (s₀ + 1) := fun s r u ↦ by
      dsimp only [Q₁]; split_ifs
      · exact (MvPolynomial.totalDegree_pow _ p).trans
          (Nat.mul_le_mul_left p (hP_deg s.1 (finProdFinEquiv (r, u))))
      · simp
    have hcard₁ : Fintype.card ι₁ ≤
        Fintype.card ι * (2 * (m * k_hid) * (p + 1) ^ (s₀ + 1) + 3) ^ S := by
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_coe]
      exact (Finset.sum_le_sum fun idx _ ↦
        MvPolynomial.card_signPatterns_le_mul_pow (P_pre idx) fun ru ↦
          (hP_deg idx ru).trans polyDegBound_add_one_le_pow).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
    obtain ⟨κ, hκ_fin, R', Q', hκ_card, hcov', hQ'_deg, hreal⟩ :=
      ih vars_t (s₀ + 1) R₁ Q₁ hcov₁ hQ₁_deg
    refine ⟨κ, hκ_fin, R', Q', ?_, hcov', fun k r u ↦ (hQ'_deg k r u).trans_eq
      (by rw [ANNChain.length_cons]; congr 2; omega), fun k θ hθ ↦ ?_⟩
    · have := tail₀.one_le_length
      have hprod_eq : ∏ l ∈ Finset.range ((ANNChain.cons head₀ tail₀).length - 1),
            (2 * (m * (ANNChain.cons head₀ tail₀).dimAt (l + 1)) * (p + 1) ^ (s₀ + l + 1) + 3) ^
              S =
          (2 * (m * k_hid) * (p + 1) ^ (s₀ + 1) + 3) ^ S *
            ∏ l ∈ Finset.range (tail₀.length - 1),
              (2 * (m * tail₀.dimAt (l + 1)) * (p + 1) ^ (s₀ + 1 + l + 1) + 3) ^ S := by
        conv_lhs => rw [ANNChain.length_cons, Nat.add_sub_cancel,
          show tail₀.length = (tail₀.length - 1) + 1 by omega, Finset.prod_range_succ']
        rw [mul_comm]; congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_
        simp only [ANNChain.dimAt_cons_succ, show s₀ + (l + 1) + 1 = s₀ + 1 + l + 1 by omega]
      rw [hprod_eq, ← mul_assoc]; exact hκ_card.trans (Nat.mul_le_mul_right _ hcard₁)
    · obtain ⟨s, ⟨hθR, hθγ⟩, htail_eq⟩ := hreal k θ hθ
      refine ⟨s.1, hθR, fun r u ↦ ?_⟩
      have hhead_eq : multidimAct (reluPow p)
          ((AffineLayer.ofParams fun q ↦ (vars_h q).elim 0 θ).eval
            (fun j ↦ MvPolynomial.eval θ (Q s.1 r j))) =
          fun w ↦ MvPolynomial.eval θ (Q₁ s r w) := by
        ext w
        have hev : (AffineLayer.ofParams fun q ↦ (vars_h q).elim 0 θ).eval
            (fun j ↦ MvPolynomial.eval θ (Q s.1 r j)) w =
            MvPolynomial.eval θ (P_pre s.1 (finProdFinEquiv (r, w))) := by
          dsimp only [P_pre]
          rw [Equiv.symm_apply_apply]
          simp [affineLayerPolyRpow, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
            eval_optionPoly]
        rw [multidimAct_apply, hev, reluPow_def,
          show relu (MvPolynomial.eval θ (P_pre s.1 (finProdFinEquiv (r, w)))) =
            if decide (0 < MvPolynomial.eval θ (P_pre s.1 (finProdFinEquiv (r, w))))
            then MvPolynomial.eval θ (P_pre s.1 (finProdFinEquiv (r, w))) else 0 by
            by_cases h : 0 < MvPolynomial.eval θ (P_pre s.1 (finProdFinEquiv (r, w)))
            · simp [h, relu_eq_self_of_nonneg h.le]
            · simp [h, relu_eq_zero_of_nonpos (le_of_not_gt h)],
          congrFun hθγ (finProdFinEquiv (r, w))]
        dsimp only [Q₁]; split_ifs <;> simp [zero_pow (by omega : p ≠ 0)]
      change (tail₀.ofParams fun q ↦ (vars_t q).elim 0 θ).realize (reluPow p)
          (multidimAct (reluPow p) ((AffineLayer.ofParams fun q ↦ (vars_h q).elim 0 θ).eval
            (fun j ↦ MvPolynomial.eval θ (Q s.1 r j)))) u = MvPolynomial.eval θ (Q' k r u)
      rw [hhead_eq]; exact htail_eq r u

private lemma ANN.two_mul_length_le_paramCount_of_hasPosDims {Φ : ANN} (hpos : Φ.HasPosDims) :
    2 * Φ.length ≤ Φ.paramCount := by
  have hp : ∀ k ≤ Φ.length, 1 ≤ Φ.dimAt k := fun k hk ↦ (Φ.hasPosDims_iff.mp hpos) k hk
  calc 2 * Φ.length = ∑ _k ∈ Finset.range Φ.length, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1) :=
      Finset.sum_le_sum fun k hk ↦ by
        have := Finset.mem_range.mp hk
        have := hp (k + 1) (by omega); have := hp k (by omega); nlinarith
    _ = Φ.paramCount := Φ.paramCount_eq_sum_dimAt.symm

private lemma ANN.dimAt_le_paramCount_of_hasPosDims {Φ : ANN} (hpos : Φ.HasPosDims)
    {i : ℕ} (hi : i ≤ Φ.length) : Φ.dimAt i ≤ Φ.paramCount := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · have := (Φ.hasPosDims_iff.mp hpos) 1 Φ.one_le_length
    exact (by nlinarith : Φ.dimAt 0 ≤ Φ.dimAt 1 * (Φ.dimAt 0 + 1)).trans <|
      (Finset.single_le_sum (f := fun k ↦ Φ.dimAt (k + 1) * (Φ.dimAt k + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr Φ.one_le_length)).trans_eq
        Φ.paramCount_eq_sum_dimAt.symm
  · have := (Φ.hasPosDims_iff.mp hpos) (i - 1) (by omega)
    calc Φ.dimAt i = Φ.dimAt ((i - 1) + 1) := by congr 1; omega
      _ ≤ Φ.dimAt ((i - 1) + 1) * (Φ.dimAt (i - 1) + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ Φ.paramCount := (Finset.single_le_sum (f := fun k ↦ Φ.dimAt (k + 1) * (Φ.dimAt k + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans_eq
          Φ.paramCount_eq_sum_dimAt.symm

namespace ANN

/-- Layer-by-layer threshold-pattern bound for `reluPowArchClass p z Φ₀.dims`. -/
theorem card_thresholdPatterns_reluPowArchClass_le_prod {p z m : ℕ} (hp : 1 ≤ p) (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (x : Fin m → Fin z → ℝ) (y : Fin m → ℝ) :
    (thresholdPatterns (reluPowArchClass p z Φ₀.dims) x y).card ≤
      (∏ l ∈ Finset.range (Φ₀.length - 1),
        (2 * (m * Φ₀.dimAt (l + 1)) * (p + 1) ^ (l + 1) + 3) ^ Φ₀.paramCount) *
        (2 * m * (p + 1) ^ Φ₀.length + 3) ^ Φ₀.paramCount := by
  classical
  rcases Φ₀ with ⟨m₀, n₀, c₀⟩; let S := c₀.paramCount
  let Q₀ : Unit → Fin m → Fin m₀ → MvPolynomial (Fin S) ℝ :=
    fun _ r j ↦ MvPolynomial.C (castVec hin₀ (x r) j)
  obtain ⟨κ, hκ_fin, R', Q', hκ_card, hcov', hQ'_deg, hreal⟩ :=
    chain_piecewise_poly_partition_reluPow hp c₀ some 0 (fun _ : Unit ↦ Set.univ) Q₀
      (fun θ ↦ ⟨(), Set.mem_univ θ⟩) (fun _ _ _ ↦ by simp [Q₀, MvPolynomial.totalDegree_C])
  let P_out : κ → Fin m → MvPolynomial (Fin S) ℝ :=
    fun k r ↦ Q' k r ((0 : Fin 1).cast hout₀.symm) + MvPolynomial.C (-y r)
  have hP_out_deg : ∀ k r, (P_out k r).totalDegree ≤ (p + 1) ^ c₀.length := fun k r ↦
    (MvPolynomial.totalDegree_add _ _).trans <| max_le ((by
      simpa [Nat.sub_add_cancel c₀.one_le_length] using
        (hQ'_deg k r ((0 : Fin 1).cast hout₀.symm)).trans polyDegBound_add_one_le_pow))
      (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _)
  have hsub : thresholdPatterns (reluPowArchClass p z (ANN.mk m₀ n₀ c₀).dims) x y ⊆
      (@Finset.univ κ hκ_fin).biUnion fun k ↦ MvPolynomial.signPatterns (P_out k) := by
    intro γ hγ
    obtain ⟨f, hf, hγf⟩ := mem_thresholdPatterns_iff.mp hγ
    obtain ⟨θ, rfl⟩ := (mem_reluPowArchClass_iff_exists_params ⟨m₀, n₀, c₀⟩ hin₀ hout₀).mp hf
    obtain ⟨k, hθk⟩ := hcov' θ; obtain ⟨_, -, hout_eq⟩ := hreal k θ hθk
    refine Finset.mem_biUnion.mpr ⟨k, @Finset.mem_univ κ hκ_fin k,
      MvPolynomial.mem_signPatterns_iff.mpr ⟨θ, fun r ↦ ?_⟩⟩
    have hev : castVec hout₀.symm
        ((c₀.ofParams θ).realize (reluPow p) (castVec hin₀ (x r))) 0 =
        MvPolynomial.eval θ (Q' k r ((0 : Fin 1).cast hout₀.symm)) := by
      have hcast : (fun j ↦ MvPolynomial.eval θ (Q₀ () r j)) = castVec hin₀ (x r) :=
        funext fun j ↦ by simp [Q₀, castVec_apply]
      rw [castVec_apply, ← hcast]
      exact hout_eq r ((0 : Fin 1).cast hout₀.symm)
    rw [← hγf r]; refine decide_eq_decide.mpr ?_; dsimp only; rw [hev]
    simp only [P_out, map_add, MvPolynomial.eval_C]; constructor <;> intro h <;> linarith
  calc (thresholdPatterns (reluPowArchClass p z (ANN.mk m₀ n₀ c₀).dims) x y).card
      ≤ ∑ k ∈ @Finset.univ κ hκ_fin, (MvPolynomial.signPatterns (P_out k)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ @Fintype.card κ hκ_fin * (2 * m * (p + 1) ^ c₀.length + 3) ^ S :=
        (Finset.sum_le_sum fun k _ ↦
          MvPolynomial.card_signPatterns_le_mul_pow (P_out k) (hP_out_deg k)).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul]; rfl)
    _ ≤ _ := by
        simp only [ANN.length_mk, ANN.dimAt_mk, ANN.paramCount_mk]
        exact Nat.mul_le_mul_right _ (by simpa [S] using hκ_card)

/-- Under `Φ₀.HasPosDims`, `1 ≤ p`, and `1 ≤ m`,
`(thresholdPatterns (reluPowArchClass p z Φ₀.dims) x y).card ≤ (5 * m * S^2 * (p+1)^L)^(S*L)`. -/
theorem card_thresholdPatterns_reluPowArchClass_le_pow {p z m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (Φ₀ : ANN) (hpos : Φ₀.HasPosDims) (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (x : Fin m → Fin z → ℝ) (y : Fin m → ℝ) :
    (thresholdPatterns (reluPowArchClass p z Φ₀.dims) x y).card ≤
      (5 * m * Φ₀.paramCount ^ 2 * (p + 1) ^ Φ₀.length) ^ (Φ₀.paramCount * Φ₀.length) := by
  let S := Φ₀.paramCount; let L := Φ₀.length
  have hL_pos : 1 ≤ L := Φ₀.one_le_length
  have := Φ₀.two_mul_length_le_paramCount_of_hasPosDims hpos
  have hS2_pos : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
  have hpL_pos : 1 ≤ (p + 1) ^ L := Nat.one_le_pow L (p + 1) (by omega)
  have hmS2pL_pos : 1 ≤ m * S ^ 2 * (p + 1) ^ L := Nat.mul_pos (Nat.mul_pos hm hS2_pos) hpL_pos
  have hfac_hid : ∀ l ∈ Finset.range (L - 1),
      (2 * (m * Φ₀.dimAt (l + 1)) * (p + 1) ^ (l + 1) + 3) ^ S ≤
        (5 * m * S ^ 2 * (p + 1) ^ L) ^ S := fun l hl ↦ Nat.pow_le_pow_left (by
    have hl1_le : l + 1 ≤ L := by rw [Finset.mem_range] at hl; omega
    have hd_S2 : Φ₀.dimAt (l + 1) ≤ S ^ 2 :=
      (Φ₀.dimAt_le_paramCount_of_hasPosDims hpos hl1_le).trans (by nlinarith)
    have : (m * Φ₀.dimAt (l + 1)) * (p + 1) ^ (l + 1) ≤ m * S ^ 2 * (p + 1) ^ L :=
      Nat.mul_le_mul (Nat.mul_le_mul_left m hd_S2) (Nat.pow_le_pow_right (by omega) hl1_le)
    linarith) S
  have hfac_out : (2 * m * (p + 1) ^ L + 3) ^ S ≤ (5 * m * S ^ 2 * (p + 1) ^ L) ^ S :=
    Nat.pow_le_pow_left (by
      have : m * (p + 1) ^ L ≤ m * S ^ 2 * (p + 1) ^ L := by
        simpa using Nat.mul_le_mul_right ((p + 1) ^ L) (Nat.mul_le_mul_left m hS2_pos)
      linarith) S
  calc (thresholdPatterns (reluPowArchClass p z Φ₀.dims) x y).card
      ≤ (((5 * m * S ^ 2 * (p + 1) ^ L) ^ S) ^ (Finset.range (L - 1)).card) *
          (5 * m * S ^ 2 * (p + 1) ^ L) ^ S :=
        (card_thresholdPatterns_reluPowArchClass_le_prod hp Φ₀ hin₀ hout₀ x y).trans
          (Nat.mul_le_mul (Finset.prod_le_pow_card _ _ _ hfac_hid) hfac_out)
    _ = (5 * m * S ^ 2 * (p + 1) ^ L) ^ (S * L) := by
        rw [Finset.card_range, ← pow_succ, Nat.sub_add_cancel hL_pos, ← pow_mul]

end ANN

private lemma hasPseudoDimLe_comp {α β : Type*} {ℱ : Set (α → ℝ)} {d : ℕ}
    (h : ProbabilityTheory.HasPseudoDimLe ℱ d) (φ : β → α) :
    ProbabilityTheory.HasPseudoDimLe ((fun f ↦ f ∘ φ) '' ℱ) d := by
  rw [ProbabilityTheory.hasPseudoDimLe_iff] at h ⊢
  exact fun {x y} hshat ↦ h (x := fun r ↦ φ (x r)) (y := y) fun γ ↦ by
    obtain ⟨_, ⟨f, hf, rfl⟩, hγ⟩ := hshat γ; exact ⟨f, hf, hγ⟩

private lemma hasPseudoDimLe_of_pseudoShatters_le {α : Type*} {ℱ : Set (α → ℝ)} {B : ℝ}
    (h : ∀ {m : ℕ} {x : Fin m → α} {y : Fin m → ℝ},
      ProbabilityTheory.PseudoShatters ℱ x y → (m : ℝ) ≤ B) :
    ProbabilityTheory.HasPseudoDimLe ℱ ⌊B⌋₊ := by
  rw [ProbabilityTheory.hasPseudoDimLe_iff]
  intro x y hshat; have hm := h hshat; have := Nat.lt_floor_add_one B; push_cast at hm; linarith

private lemma solve_bhlm_rpow_ineq {m S L p k_mul : ℕ} (hS : 2 ≤ S) (hL : 1 ≤ L) (hp : 1 ≤ p)
    (hk1 : 1 ≤ k_mul) (hk6 : k_mul ≤ 6) (hLS : L ≤ S)
    (hpow : 2 ^ m ≤ (5 * m * S ^ 2 * (p + 1) ^ L) ^ (k_mul * S * L)) :
    (m : ℝ) ≤ (33 * (k_mul : ℝ)) * (S : ℝ) * (L : ℝ) * Real.log (S : ℝ) +
      (3 * (k_mul : ℝ)) * (S : ℝ) * (L : ℝ) ^ 2 * Real.log ((p : ℝ) + 1) := by
  have hS_real : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hL_real : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hk_real : (1 : ℝ) ≤ k_mul := by exact_mod_cast hk1
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogp : 0 < Real.log ((p : ℝ) + 1) := Real.log_pos (by linarith)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ S); simp only [Nat.cast_zero]; positivity
  have hpow_real : (2 : ℝ) ^ m ≤
      ((5 : ℝ) * m * S ^ 2 * ((p : ℝ) + 1) ^ L) ^ (k_mul * S * L) := by exact_mod_cast hpow
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  let A : ℝ := (k_mul : ℝ) * S * L / Real.log 2; let B : ℝ := 5 * (S : ℝ) ^ 2
  have hA_pos : 0 < A := by positivity
  have hm_le_AB : (m : ℝ) ≤ A * Real.log (B * m) + A * L * Real.log ((p : ℝ) + 1) := by
    have h := Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h
    push_cast at h; rw [show 5 * (m : ℝ) * S ^ 2 = B * m by dsimp [B]; ring] at h
    have h2 := div_le_div_of_nonneg_right h (by linarith : 0 ≤ Real.log 2)
    rw [mul_div_cancel_right₀ _ (by linarith : Real.log 2 ≠ 0)] at h2
    exact h2.trans_eq (by dsimp [A]; ring)
  have hm_le_twoA : (m : ℝ) ≤
      2 * A * Real.log (2 * A * B) + 2 * A * L * Real.log ((p : ℝ) + 1) := by
    have hsplit : Real.log (B * m) ≤ Real.log (2 * A * B) + (m : ℝ) / (2 * A) - 1 := by
      rw [show B * m = (2 * A * B) * ((m : ℝ) / (2 * A)) by field_simp [hA_pos.ne'],
        Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / (2 * A) by positivity)]
    have := mul_le_mul_of_nonneg_left hsplit hA_pos.le
    have : A * (Real.log (2 * A * B) + m / (2 * A) - 1) =
        A * Real.log (2 * A * B) + m / 2 - A := by field_simp [hA_pos.ne']
    linarith
  have htwoA_le : 2 * A ≤ 3 * (k_mul : ℝ) * S * L := by
    have hlt : 2 / Real.log 2 < 3 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    exact (by dsimp [A]; ring : 2 * A = (2 / Real.log 2) * ((k_mul : ℝ) * S * L)).le.trans <|
      (mul_le_mul_of_nonneg_right hlt.le (by positivity)).trans_eq (by ring)
  have hL_le_S : (L : ℝ) ≤ S := by exact_mod_cast hLS
  have hk_le6 : (k_mul : ℝ) ≤ 6 := by exact_mod_cast hk6
  have htwoAB_le_S11 : 2 * A * B ≤ (S : ℝ) ^ 11 := by
    have h1 := mul_le_mul_of_nonneg_right htwoA_le (by positivity : 0 ≤ B)
    have hLS3 : (L : ℝ) * S ^ 3 ≤ (S : ℝ) ^ 4 := by
      simpa [pow_succ'] using mul_le_mul_of_nonneg_right hL_le_S (by positivity : 0 ≤ (S : ℝ) ^ 3)
    have h2 : 3 * (k_mul : ℝ) * S * L * (5 * (S : ℝ) ^ 2) ≤ 90 * (S : ℝ) ^ 4 :=
      (by ring : 3 * (k_mul : ℝ) * S * L * (5 * (S : ℝ) ^ 2) =
        (3 * (k_mul : ℝ) * 5) * ((L : ℝ) * S ^ 3)).le.trans
        (mul_le_mul (by linarith) hLS3 (by positivity) (by norm_num))
    have h3 : (128 : ℝ) ≤ (S : ℝ) ^ 7 :=
      (by norm_num : (128 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hS_real 7)
    have h4 : 90 * (S : ℝ) ^ 4 ≤ (S : ℝ) ^ 11 :=
      (by nlinarith [show 0 ≤ (S : ℝ) ^ 4 by positivity] :
        90 * (S : ℝ) ^ 4 ≤ 128 * (S : ℝ) ^ 4).trans
        ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (by ring))
    dsimp [B] at h1; linarith
  have hlog_twoAB : Real.log (2 * A * B) ≤ 11 * Real.log S :=
    (Real.log_le_log (by positivity) htwoAB_le_S11).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog_twoAB_nonneg : 0 ≤ Real.log (2 * A * B) := Real.log_nonneg <| by
    have hSL : 2 ≤ (k_mul : ℝ) * S * L := (by ring : (2 : ℝ) = 1 * 2 * 1).le.trans (by gcongr)
    have hA_ge : 1 ≤ 2 * A := by
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      rw [show 2 * A = 2 * ((k_mul : ℝ) * S * L) / Real.log 2 by dsimp [A]; ring,
        le_div_iff₀ (by linarith)]; linarith
    have : 20 ≤ B := by dsimp [B]; nlinarith
    nlinarith
  have hterm1 : 2 * A * Real.log (2 * A * B) ≤ (33 * (k_mul : ℝ)) * S * L * Real.log S :=
    (mul_le_mul htwoA_le hlog_twoAB hlog_twoAB_nonneg (by positivity)).trans_eq (by ring)
  have hterm2 : 2 * A * L * Real.log ((p : ℝ) + 1) ≤
      (3 * (k_mul : ℝ)) * S * L ^ 2 * Real.log ((p : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htwoA_le (by positivity : (0 : ℝ) ≤ L)) hlogp.le).trans_eq
      (by ring)
  linarith

namespace ANN

/-- **Bartlett–Harvey–Liaw–Mehrabian (2019), Theorem 7** (coordinate input space `Fin z → ℝ`). -/
theorem pseudoShatters_reluPowArchClass_le {p z m : ℕ} (hp : 1 ≤ p) (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) (hS : 2 ≤ Φ₀.paramCount)
    {x : Fin m → Fin z → ℝ} {y : Fin m → ℝ}
    (hshat : ProbabilityTheory.PseudoShatters (reluPowArchClass p z Φ₀.dims) x y) :
    (m : ℝ) ≤ 33 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) * Real.log (Φ₀.paramCount : ℝ) +
      3 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1) := by
  let S := Φ₀.paramCount; let L := Φ₀.length
  have hL_ge : 1 ≤ L := Φ₀.one_le_length
  have hS_real : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hL_real : (1 : ℝ) ≤ L := by exact_mod_cast hL_ge
  have hlogS : (2 / 3 : ℝ) < Real.log S :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) hS_real)
  have hlogp : 0 ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp])
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero]; positivity
  by_cases hpos : Φ₀.HasPosDims
  · have := Φ₀.two_mul_length_le_paramCount_of_hasPosDims hpos
    have hpow_nat : 2 ^ m ≤ (5 * m * S ^ 2 * (p + 1) ^ L) ^ (1 * S * L) := by
      rw [one_mul, ← pseudoShatters_iff_card_thresholdPatterns_eq.mp hshat]
      exact card_thresholdPatterns_reluPowArchClass_le_pow hp hm_pos Φ₀ hpos hin₀ hout₀ x y
    simpa using solve_bhlm_rpow_ineq hS hL_ge hp le_rfl (by decide) (by omega) hpow_nat
  · obtain ⟨l, hl_le, hdim0⟩ : ∃ l ≤ L, Φ₀.dimAt l = 0 := by
      rw [Φ₀.hasPosDims_iff] at hpos; push Not at hpos
      obtain ⟨l, hl, hle0⟩ := hpos; exact ⟨l, hl, Nat.eq_zero_of_le_zero hle0⟩
    have hl_lt : l < L := lt_of_le_of_ne hl_le fun h ↦ by
      rw [h, Φ₀.dimAt_length, hout₀] at hdim0; exact Nat.one_ne_zero hdim0
    have hm_le_one : m ≤ 1 := by
      by_contra! hm
      let i₀ : Fin m := ⟨0, by omega⟩; let i₁ : Fin m := ⟨1, by omega⟩
      have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
      have hconst : ∀ f ∈ reluPowArchClass p z Φ₀.dims, f (x i₀) = f (x i₁) := fun f hf ↦ by
        obtain ⟨θ, rfl⟩ := (mem_reluPowArchClass_iff_exists_params Φ₀ hin₀ hout₀).mp hf
        have hdim_θ : (Φ₀.chain.ofParams θ).dimAt l = 0 := by
          rw [ANNChain.dimAt_eq_getD, ANNChain.dims_ofParams, ← ANNChain.dimAt_eq_getD]
          exact hdim0
        have hl_θ : l < (Φ₀.chain.ofParams θ).length :=
          (ANNChain.length_ofParams Φ₀.chain θ).symm ▸ hl_lt
        simp only [castVec_apply, (Φ₀.chain.ofParams θ).realize_eq_of_dimAt_eq_zero (reluPow p)
          hl_θ hdim_θ (castVec hin₀ (x i₀)) (castVec hin₀ (x i₁))]
      rcases le_total (y i₀) (y i₁) with hy | hy
      · obtain ⟨f, hf, hγ⟩ := hshat (fun r ↦ decide (r = i₁))
        have h0 := le_of_not_gt ((hγ i₀).not.mpr (by simp [hne]))
        have h1 := (hγ i₁).mpr (by simp); rw [← hconst f hf] at h1; linarith
      · obtain ⟨f, hf, hγ⟩ := hshat (fun r ↦ decide (r = i₀))
        have h0 := (hγ i₀).mpr (by simp)
        have h1 := le_of_not_gt ((hγ i₁).not.mpr (by simp [hne.symm]))
        rw [hconst f hf] at h0; linarith
    have hm_real : (m : ℝ) ≤ 1 := by exact_mod_cast hm_le_one
    have hSL : 2 ≤ (S : ℝ) * L := by nlinarith
    have hfirst : 1 ≤ 33 * (S : ℝ) * L * Real.log S := by nlinarith
    linarith [show 0 ≤ 3 * (S : ℝ) * L ^ 2 * Real.log ((p : ℝ) + 1) by positivity]

/-- Pollard pseudo-dimension bound for `reluPowArchClass p z Φ₀.dims`. -/
theorem hasPseudoDimLe_reluPowArchClass {p z : ℕ} (hp : 1 ≤ p) (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) (hS : 2 ≤ Φ₀.paramCount) :
    ProbabilityTheory.HasPseudoDimLe (reluPowArchClass p z Φ₀.dims)
      ⌊33 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) * Real.log (Φ₀.paramCount : ℝ) +
        3 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊ :=
  hasPseudoDimLe_of_pseudoShatters_le (pseudoShatters_reluPowArchClass_le hp Φ₀ hin₀ hout₀ hS)

/-- Pollard pseudo-dimension bound for `reluPowEuclidArchClass p z Φ₀.dims`. -/
theorem hasPseudoDimLe_reluPowEuclidArchClass {p z : ℕ} (hp : 1 ≤ p) (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) (hS : 2 ≤ Φ₀.paramCount) :
    ProbabilityTheory.HasPseudoDimLe (reluPowEuclidArchClass p z Φ₀.dims)
      ⌊33 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) * Real.log (Φ₀.paramCount : ℝ) +
        3 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊ := by
  have heq : reluPowEuclidArchClass p z Φ₀.dims =
      (fun f ↦ f ∘ WithLp.ofLp) '' reluPowArchClass p z Φ₀.dims := by
    ext f; refine ⟨?_, ?_⟩
    · rintro ⟨Φ, hin, hout, hdims, rfl⟩; exact ⟨_, ⟨Φ, hin, hout, hdims, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨Φ, hin, hout, hdims, rfl⟩, rfl⟩; exact ⟨Φ, hin, hout, hdims, rfl⟩
  exact heq ▸ hasPseudoDimLe_comp (hasPseudoDimLe_reluPowArchClass hp Φ₀ hin₀ hout₀ hS) _

/-- Layer-by-layer threshold-pattern bound for `maskedReluPowArchClass`. -/
theorem card_thresholdPatterns_maskedReluPowArchClass_le_prod {p z S m : ℕ} (hp : 1 ≤ p)
    (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (slot : Fin Φ₀.chain.paramCount → Option (Fin S))
    (x : Fin m → Fin z → ℝ) (y : Fin m → ℝ) :
    (thresholdPatterns (maskedReluPowArchClass p z S Φ₀ hin₀ hout₀ slot) x y).card ≤
      (∏ l ∈ Finset.range (Φ₀.length - 1),
        (2 * (m * Φ₀.dimAt (l + 1)) * (p + 1) ^ (l + 1) + 3) ^ S) *
        (2 * m * (p + 1) ^ Φ₀.length + 3) ^ S := by
  classical
  rcases Φ₀ with ⟨m₀, n₀, c₀⟩
  let Q₀ : Unit → Fin m → Fin m₀ → MvPolynomial (Fin S) ℝ :=
    fun _ r j ↦ MvPolynomial.C (castVec hin₀ (x r) j)
  obtain ⟨κ, hκ_fin, R', Q', hκ_card, hcov', hQ'_deg, hreal⟩ :=
    chain_piecewise_poly_partition_reluPow hp c₀ slot 0 (fun _ : Unit ↦ Set.univ) Q₀
      (fun θ ↦ ⟨(), Set.mem_univ θ⟩) (fun _ _ _ ↦ by simp [Q₀, MvPolynomial.totalDegree_C])
  let P_out : κ → Fin m → MvPolynomial (Fin S) ℝ :=
    fun k r ↦ Q' k r ((0 : Fin 1).cast hout₀.symm) + MvPolynomial.C (-y r)
  have hP_out_deg : ∀ k r, (P_out k r).totalDegree ≤ (p + 1) ^ c₀.length := fun k r ↦
    (MvPolynomial.totalDegree_add _ _).trans <| max_le ((by
      simpa [Nat.sub_add_cancel c₀.one_le_length] using
        (hQ'_deg k r ((0 : Fin 1).cast hout₀.symm)).trans polyDegBound_add_one_le_pow))
      (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _)
  have hsub :
      thresholdPatterns (maskedReluPowArchClass p z S ⟨m₀, n₀, c₀⟩ hin₀ hout₀ slot) x y ⊆
        (@Finset.univ κ hκ_fin).biUnion fun k ↦ MvPolynomial.signPatterns (P_out k) := by
    intro γ hγ
    obtain ⟨f, ⟨θ, rfl⟩, hγf⟩ := mem_thresholdPatterns_iff.mp hγ
    obtain ⟨k, hθk⟩ := hcov' θ; obtain ⟨_, -, hout_eq⟩ := hreal k θ hθk
    refine Finset.mem_biUnion.mpr ⟨k, @Finset.mem_univ κ hκ_fin k,
      MvPolynomial.mem_signPatterns_iff.mpr ⟨θ, fun r ↦ ?_⟩⟩
    have hev : castVec hout₀.symm
        ((c₀.ofParams fun q ↦ (slot q).elim 0 θ).realize (reluPow p) (castVec hin₀ (x r))) 0 =
        MvPolynomial.eval θ (Q' k r ((0 : Fin 1).cast hout₀.symm)) := by
      have hcast : (fun j ↦ MvPolynomial.eval θ (Q₀ () r j)) = castVec hin₀ (x r) :=
        funext fun j ↦ by simp [Q₀, castVec_apply]
      rw [castVec_apply, ← hcast]
      exact hout_eq r ((0 : Fin 1).cast hout₀.symm)
    rw [← hγf r]; refine decide_eq_decide.mpr ?_; dsimp only; rw [hev]
    simp only [P_out, map_add, MvPolynomial.eval_C]; constructor <;> intro h <;> linarith
  calc (thresholdPatterns (maskedReluPowArchClass p z S ⟨m₀, n₀, c₀⟩ hin₀ hout₀ slot) x y).card
      ≤ ∑ k ∈ @Finset.univ κ hκ_fin, (MvPolynomial.signPatterns (P_out k)).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ @Fintype.card κ hκ_fin * (2 * m * (p + 1) ^ c₀.length + 3) ^ S :=
        (Finset.sum_le_sum fun k _ ↦
          MvPolynomial.card_signPatterns_le_mul_pow (P_out k) (hP_out_deg k)).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul]; rfl)
    _ ≤ _ := by
        simp only [ANN.length_mk, ANN.dimAt_mk]
        exact Nat.mul_le_mul_right _ (by simpa using hκ_card)

/-- Power bound on threshold patterns for masked sparse rectified-power architectures. -/
theorem card_thresholdPatterns_maskedReluPowArchClass_le_pow {p z S m : ℕ} (hp : 1 ≤ p)
    (hm : 1 ≤ m) (hS : 1 ≤ S) (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (hdim : ∀ l, 1 ≤ l → l < Φ₀.length → Φ₀.dimAt l ≤ S ^ 2)
    (slot : Fin Φ₀.chain.paramCount → Option (Fin S))
    (x : Fin m → Fin z → ℝ) (y : Fin m → ℝ) :
    (thresholdPatterns (maskedReluPowArchClass p z S Φ₀ hin₀ hout₀ slot) x y).card ≤
      (5 * m * S ^ 2 * (p + 1) ^ Φ₀.length) ^ (S * Φ₀.length) := by
  let L := Φ₀.length
  have hL_pos : 1 ≤ L := Φ₀.one_le_length
  have hS2_pos : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS
  have hpL_pos : 1 ≤ (p + 1) ^ L := Nat.one_le_pow L (p + 1) (by omega)
  have hmS2pL_pos : 1 ≤ m * S ^ 2 * (p + 1) ^ L := Nat.mul_pos (Nat.mul_pos hm hS2_pos) hpL_pos
  have hfac_hid : ∀ l ∈ Finset.range (L - 1),
      (2 * (m * Φ₀.dimAt (l + 1)) * (p + 1) ^ (l + 1) + 3) ^ S ≤
        (5 * m * S ^ 2 * (p + 1) ^ L) ^ S := fun l hl ↦ Nat.pow_le_pow_left (by
    have hl1_lt : l + 1 < L := by rw [Finset.mem_range] at hl; omega
    have hd_S2 : Φ₀.dimAt (l + 1) ≤ S ^ 2 := hdim (l + 1) (Nat.succ_le_succ (Nat.zero_le _)) hl1_lt
    have : (m * Φ₀.dimAt (l + 1)) * (p + 1) ^ (l + 1) ≤ m * S ^ 2 * (p + 1) ^ L :=
      Nat.mul_le_mul (Nat.mul_le_mul_left m hd_S2) (Nat.pow_le_pow_right (by omega) hl1_lt.le)
    linarith) S
  have hfac_out : (2 * m * (p + 1) ^ L + 3) ^ S ≤ (5 * m * S ^ 2 * (p + 1) ^ L) ^ S :=
    Nat.pow_le_pow_left (by
      have : m * (p + 1) ^ L ≤ m * S ^ 2 * (p + 1) ^ L := by
        simpa using Nat.mul_le_mul_right ((p + 1) ^ L) (Nat.mul_le_mul_left m hS2_pos)
      linarith) S
  calc (thresholdPatterns (maskedReluPowArchClass p z S Φ₀ hin₀ hout₀ slot) x y).card
      ≤ (((5 * m * S ^ 2 * (p + 1) ^ L) ^ S) ^ (Finset.range (L - 1)).card) *
          (5 * m * S ^ 2 * (p + 1) ^ L) ^ S :=
        (card_thresholdPatterns_maskedReluPowArchClass_le_prod hp Φ₀ hin₀ hout₀ slot x y).trans
          (Nat.mul_le_mul (Finset.prod_le_pow_card _ _ _ hfac_hid) hfac_out)
    _ = (5 * m * S ^ 2 * (p + 1) ^ L) ^ (S * L) := by
        rw [Finset.card_range, ← pow_succ, Nat.sub_add_cancel hL_pos, ← pow_mul]

/-- **Bartlett–Harvey–Liaw–Mehrabian (2019), Theorem 7** for masked sparse `reluPow` classes. -/
theorem pseudoShatters_maskedReluPowArchClass_le {p z S m : ℕ} (hp : 1 ≤ p) (hS : 2 ≤ S)
    (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (hL : Φ₀.length ≤ S) (hdim : ∀ l, 1 ≤ l → l < Φ₀.length → Φ₀.dimAt l ≤ S ^ 2)
    (slot : Fin Φ₀.chain.paramCount → Option (Fin S))
    {x : Fin m → Fin z → ℝ} {y : Fin m → ℝ}
    (hshat :
      ProbabilityTheory.PseudoShatters (maskedReluPowArchClass p z S Φ₀ hin₀ hout₀ slot) x y) :
    (m : ℝ) ≤ 33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
      3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1) := by
  have hS_real : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hlogS : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by linarith)
  have hlogp : 0 ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp])
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero]; positivity
  have hpow_nat : 2 ^ m ≤ (5 * m * S ^ 2 * (p + 1) ^ Φ₀.length) ^ (1 * S * Φ₀.length) := by
    rw [one_mul, ← pseudoShatters_iff_card_thresholdPatterns_eq.mp hshat]
    exact card_thresholdPatterns_maskedReluPowArchClass_le_pow hp hm_pos (by omega)
      Φ₀ hin₀ hout₀ hdim slot x y
  simpa using solve_bhlm_rpow_ineq hS Φ₀.one_le_length hp le_rfl (by decide) hL hpow_nat

/-- Pollard pseudo-dimension bound for `maskedReluPowArchClass`. -/
theorem hasPseudoDimLe_maskedReluPowArchClass {p z S : ℕ} (hp : 1 ≤ p) (hS : 2 ≤ S)
    (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (hL : Φ₀.length ≤ S) (hdim : ∀ l, 1 ≤ l → l < Φ₀.length → Φ₀.dimAt l ≤ S ^ 2)
    (slot : Fin Φ₀.chain.paramCount → Option (Fin S)) :
    ProbabilityTheory.HasPseudoDimLe (maskedReluPowArchClass p z S Φ₀ hin₀ hout₀ slot)
      ⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
        3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊ :=
  hasPseudoDimLe_of_pseudoShatters_le
    (pseudoShatters_maskedReluPowArchClass_le hp hS Φ₀ hin₀ hout₀ hL hdim slot)

/-- Pollard pseudo-dimension bound for `maskedReluPowEuclidClass`. -/
theorem hasPseudoDimLe_maskedReluPowEuclidClass {p z S : ℕ} (hp : 1 ≤ p) (hS : 2 ≤ S)
    (Φ₀ : ANN) (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (hL : Φ₀.length ≤ S) (hdim : ∀ l, 1 ≤ l → l < Φ₀.length → Φ₀.dimAt l ≤ S ^ 2)
    (slot : Fin Φ₀.chain.paramCount → Option (Fin S)) :
    ProbabilityTheory.HasPseudoDimLe (maskedReluPowEuclidClass p z S Φ₀ hin₀ hout₀ slot)
      ⌊33 * (S : ℝ) * (Φ₀.length : ℝ) * Real.log (S : ℝ) +
        3 * (S : ℝ) * (Φ₀.length : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊ := by
  have heq : maskedReluPowEuclidClass p z S Φ₀ hin₀ hout₀ slot =
      (fun f ↦ f ∘ WithLp.ofLp) '' maskedReluPowArchClass p z S Φ₀ hin₀ hout₀ slot := by
    ext f; refine ⟨?_, ?_⟩
    · rintro ⟨θ, rfl⟩; exact ⟨_, ⟨θ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩; exact ⟨θ, rfl⟩
  exact heq ▸ hasPseudoDimLe_comp
    (hasPseudoDimLe_maskedReluPowArchClass hp hS Φ₀ hin₀ hout₀ hL hdim slot) _

end ANN

/-- **Bartlett–Harvey–Liaw–Mehrabian (2019), Theorem 7** for architecture unions
`boundedReluPowArchClass p z S_max L_max`. -/
theorem pseudoShatters_boundedReluPowArchClass_le {p z S_max L_max m : ℕ}
    (hp : 1 ≤ p) (hS : 2 ≤ S_max) (hL : 1 ≤ L_max)
    {x : Fin m → Fin z → ℝ} {y : Fin m → ℝ}
    (hshat : ProbabilityTheory.PseudoShatters (boundedReluPowArchClass p z S_max L_max) x y) :
    (m : ℝ) ≤ 132 * (S_max : ℝ) * (L_max : ℝ) * Real.log (S_max : ℝ) +
      12 * (S_max : ℝ) * (L_max : ℝ) ^ 2 * Real.log ((p : ℝ) + 1) := by
  classical
  let L_eff := min L_max S_max
  have hLeff_ge : 1 ≤ L_eff := Nat.le_min.mpr ⟨hL, by omega⟩
  have hLeff_le_L : L_eff ≤ L_max := Nat.min_le_left _ _
  have hLeff_le_S : L_eff ≤ S_max := Nat.min_le_right _ _
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have : (2 : ℝ) ≤ S_max := by exact_mod_cast hS
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ S_max)
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ p + 1)
    simp only [Nat.cast_zero]; positivity
  let Code := Fin (L_eff + 2) × (Fin (L_eff + 1) → Fin (S_max + 1))
  let encode : List ℕ → Code := fun dims ↦
    (⟨min dims.length (L_eff + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
     fun i ↦ ⟨min (dims.getD i.val 0) S_max, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  let repNet : Code → Option ANN := fun code ↦
    if h : ∃ Φ : ANN, Φ.inDim = z ∧ Φ.outDim = 1 ∧ Φ.HasPosDims ∧
        Φ.paramCount ≤ S_max ∧ Φ.length ≤ L_max ∧ encode Φ.dims = code
    then some (Classical.choose h) else none
  have hdims_getD_le : ∀ Φ : ANN, Φ.HasPosDims → Φ.paramCount ≤ S_max → ∀ i,
      Φ.dims.getD i 0 ≤ S_max := fun Φ hpos hΦS i ↦ by
    rw [← Φ.dimAt_def]
    by_cases hi : i ≤ Φ.length
    · exact (Φ.dimAt_le_paramCount_of_hasPosDims hpos hi).trans hΦS
    · rw [Φ.dimAt_eq_zero_of_gt (by omega)]; exact Nat.zero_le _
  let codePatSet : Code → Finset (Fin m → Bool) := fun code ↦ match repNet code with
    | none => ∅
    | some Φ₀ => thresholdPatterns (reluPowArchClass p z Φ₀.dims) x y
  have hsub : thresholdPatterns (boundedReluPowArchClass p z S_max L_max) x y ⊆
      Finset.univ.biUnion codePatSet := by
    intro γ hγ
    obtain ⟨f, ⟨Φ, hin, hout, hpos, hΦS, hΦL, rfl⟩, hγf⟩ := mem_thresholdPatterns_iff.mp hγ
    have := Φ.two_mul_length_le_paramCount_of_hasPosDims hpos
    have hex : ∃ Φ' : ANN, Φ'.inDim = z ∧ Φ'.outDim = 1 ∧ Φ'.HasPosDims ∧
        Φ'.paramCount ≤ S_max ∧ Φ'.length ≤ L_max ∧ encode Φ'.dims = encode Φ.dims :=
      ⟨Φ, hin, hout, hpos, hΦS, hΦL, rfl⟩
    obtain ⟨hin₀, hout₀, hpos₀, hΦ₀S, hΦ₀L, henc⟩ := Classical.choose_spec hex
    have := (Classical.choose hex).two_mul_length_le_paramCount_of_hasPosDims hpos₀
    have hdims_eq : (Classical.choose hex).dims = Φ.dims := by
      have hlen_eq : (Classical.choose hex).dims.length = Φ.dims.length := by
        have hc := congrArg (fun c : Code ↦ c.1.val) henc
        have hm1 : (Classical.choose hex).dims.length ≤ L_eff + 1 := by
          rw [(Classical.choose hex).length_dims]; omega
        have hm2 : Φ.dims.length ≤ L_eff + 1 := by rw [Φ.length_dims]; omega
        dsimp only [encode] at hc; rwa [Nat.min_eq_left hm1, Nat.min_eq_left hm2] at hc
      refine List.ext_getElem hlen_eq fun i hi₁ hi₂ ↦ ?_
      have hi_lt : i < L_eff + 1 := by rw [(Classical.choose hex).length_dims] at hi₁; omega
      have hget := congrArg (fun c : Code ↦ (c.2 ⟨i, hi_lt⟩).val) henc
      dsimp only [encode] at hget
      rw [Nat.min_eq_left (hdims_getD_le _ hpos₀ hΦ₀S i),
        Nat.min_eq_left (hdims_getD_le _ hpos hΦS i)] at hget
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂] using hget
    refine Finset.mem_biUnion.mpr ⟨encode Φ.dims, Finset.mem_univ _, ?_⟩
    dsimp only [codePatSet]
    rw [show repNet (encode Φ.dims) = some (Classical.choose hex) from
      dite_eq_left_of_eq_true (eq_true hex)]
    exact mem_thresholdPatterns_iff.mpr ⟨_, ⟨Φ, hin, hout, hdims_eq.symm, rfl⟩, hγf⟩
  let B_base := 5 * m * S_max ^ 2 * (p + 1) ^ L_eff
  have hB_ge : S_max + 2 ≤ B_base := by
    have hpL : 2 ≤ (p + 1) ^ L_eff := (by omega : 2 ≤ p + 1).trans (Nat.le_self_pow (by omega) _)
    have hS2 : S_max ≤ S_max ^ 2 := Nat.le_self_pow (by decide) S_max
    have : 5 * 1 * S_max ^ 2 * 2 ≤ B_base :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hm_pos)) hpL
    omega
  have hterm_le : ∀ code : Code, (codePatSet code).card ≤ B_base ^ (S_max * L_eff) := fun c ↦ by
    dsimp only [codePatSet, repNet]; split_ifs with hex
    · obtain ⟨hin₀, hout₀, hpos₀, hΦ₀S, hΦ₀L, _⟩ := Classical.choose_spec hex
      have := (Classical.choose hex).two_mul_length_le_paramCount_of_hasPosDims hpos₀
      have hL₀_eff : (Classical.choose hex).length ≤ L_eff := Nat.le_min.mpr ⟨hΦ₀L, by omega⟩
      exact ((Classical.choose hex).card_thresholdPatterns_reluPowArchClass_le_pow
        hp hm_pos hpos₀ hin₀ hout₀ x y).trans ((Nat.pow_le_pow_left (Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hΦ₀S 2))
          (Nat.pow_le_pow_right (by omega) hL₀_eff)) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul hΦ₀S hL₀_eff)))
    · simp
  have hcode_card : Fintype.card Code ≤ B_base ^ (3 * L_eff) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h2L : ∀ n, 1 ≤ n → n + 2 ≤ 3 ^ n := fun n hn ↦ by
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
        · decide
        · have := ih hn_pos; have := Nat.one_le_pow n 3 (by decide); nlinarith [pow_succ 3 n]
    have h1 : L_eff + 2 ≤ B_base ^ L_eff :=
      (h2L L_eff hLeff_ge).trans (Nat.pow_le_pow_left (by omega : 3 ≤ B_base) L_eff)
    have h2 : (S_max + 1) ^ (L_eff + 1) ≤ B_base ^ (2 * L_eff) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.mul_le_mul h1 h2).trans_eq (by rw [← pow_add]; ring_nf)
  have hpow_nat : 2 ^ m ≤ B_base ^ (4 * S_max * L_eff) := by
    calc 2 ^ m = (thresholdPatterns (boundedReluPowArchClass p z S_max L_max) x y).card :=
          (pseudoShatters_iff_card_thresholdPatterns_eq.mp hshat).symm
      _ ≤ (Finset.univ.biUnion codePatSet).card := Finset.card_le_card hsub
      _ ≤ ∑ code : Code, (codePatSet code).card := Finset.card_biUnion_le
      _ ≤ Fintype.card Code * B_base ^ (S_max * L_eff) :=
          (Finset.sum_le_sum fun c _ ↦ hterm_le c).trans_eq (by simp)
      _ ≤ B_base ^ (3 * L_eff) * B_base ^ (S_max * L_eff) := Nat.mul_le_mul_right _ hcode_card
      _ = B_base ^ (3 * L_eff + S_max * L_eff) := (pow_add _ _ _).symm
      _ ≤ B_base ^ (4 * S_max * L_eff) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hsolve := solve_bhlm_rpow_ineq hS hLeff_ge hp (by decide) (by decide) hLeff_le_S hpow_nat
  push_cast at hsolve
  have hLeff_real : (L_eff : ℝ) ≤ L_max := by exact_mod_cast hLeff_le_L
  have hS_real : (2 : ℝ) ≤ S_max := by exact_mod_cast hS
  have hlogp : 0 ≤ Real.log ((p : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ p by exact_mod_cast hp])
  have h1 : 132 * (S_max : ℝ) * L_eff * Real.log S_max ≤
      132 * (S_max : ℝ) * L_max * Real.log S_max := by gcongr
  have h2 : 12 * (S_max : ℝ) * L_eff ^ 2 * Real.log ((p : ℝ) + 1) ≤
      12 * (S_max : ℝ) * L_max ^ 2 * Real.log ((p : ℝ) + 1) := by gcongr
  linarith

/-- Pollard pseudo-dimension bound for `boundedReluPowArchClass p z S_max L_max`. -/
theorem hasPseudoDimLe_boundedReluPowArchClass {p z S_max L_max : ℕ}
    (hp : 1 ≤ p) (hS : 2 ≤ S_max) (hL : 1 ≤ L_max) :
    ProbabilityTheory.HasPseudoDimLe (boundedReluPowArchClass p z S_max L_max)
      ⌊132 * (S_max : ℝ) * (L_max : ℝ) * Real.log (S_max : ℝ) +
        12 * (S_max : ℝ) * (L_max : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊ :=
  hasPseudoDimLe_of_pseudoShatters_le (pseudoShatters_boundedReluPowArchClass_le hp hS hL)

/-- Pollard pseudo-dimension bound for `boundedReluPowEuclidClass p z S_max L_max`. -/
theorem hasPseudoDimLe_boundedReluPowEuclidClass {p z S_max L_max : ℕ}
    (hp : 1 ≤ p) (hS : 2 ≤ S_max) (hL : 1 ≤ L_max) :
    ProbabilityTheory.HasPseudoDimLe (boundedReluPowEuclidClass p z S_max L_max)
      ⌊132 * (S_max : ℝ) * (L_max : ℝ) * Real.log (S_max : ℝ) +
        12 * (S_max : ℝ) * (L_max : ℝ) ^ 2 * Real.log ((p : ℝ) + 1)⌋₊ := by
  have heq : boundedReluPowEuclidClass p z S_max L_max =
      (fun f ↦ f ∘ WithLp.ofLp) '' boundedReluPowArchClass p z S_max L_max := by
    ext f; refine ⟨?_, ?_⟩
    · rintro ⟨Φ, hin, hout, hpos, hΦS, hΦL, rfl⟩
      exact ⟨_, ⟨Φ, hin, hout, hpos, hΦS, hΦL, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨Φ, hin, hout, hpos, hΦS, hΦL, rfl⟩, rfl⟩
      exact ⟨Φ, hin, hout, hpos, hΦS, hΦL, rfl⟩
  exact heq ▸ hasPseudoDimLe_comp (hasPseudoDimLe_boundedReluPowArchClass hp hS hL) _

end PseudoDimension

/-! ### 3. Population $L^2(\mu)$ Covering Numbers from Pseudo-Dimension -/

section PopulationL2Covering

open MeasureTheory Filter Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- Canonical image of a function class `ℱ : Set (α → ℝ)` inside `MeasureTheory.Lp ℝ 2 μ`. -/
def toLpSet {α : Type*} [MeasurableSpace α] (μ : Measure α) (ℱ : Set (α → ℝ)) :
    Set (MeasureTheory.Lp ℝ 2 μ) :=
  {u | ∃ (f : α → ℝ) (hf : MeasureTheory.MemLp f 2 μ), f ∈ ℱ ∧ hf.toLp f = u}

lemma toLpSet_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (ℱ : Set (α → ℝ)) :
    toLpSet μ ℱ =
      {u | ∃ (f : α → ℝ) (hf : MeasureTheory.MemLp f 2 μ), f ∈ ℱ ∧ hf.toLp f = u} := rfl

/-- The `Lp ℝ 2 μ` distance between `hf.toLp f` and `hg.toLp g` equals `l2Norm μ (f - g)`. -/
theorem dist_toLp_eq_l2Norm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf : MeasureTheory.MemLp f 2 μ) (hg : MeasureTheory.MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = ProbabilityTheory.l2Norm μ (f - g) := by
  have hsub := hf.sub hg
  rw [dist_eq_norm, (hf.toLp_sub hg).symm, MeasureTheory.Lp.norm_toLp (f - g) hsub,
    MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by norm_num) ENNReal.ofNat_ne_top hsub.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hint_eq :
      ∫⁻ a, (‖(f - g) a‖ₑ) ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ a, ((f - g) a) ^ 2 ∂μ) := by
    have hsq_int := hsub.integrable_sq
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsq_int.aestronglyMeasurable, ENNReal.ofReal_toReal]
    · refine lintegral_congr fun a ↦ ?_
      rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; norm_cast; exact sq_abs _
    · exact ne_of_lt <| (lintegral_congr fun a ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]).trans_lt
        hsq_int.hasFiniteIntegral
  rw [hint_eq, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ProbabilityTheory.l2Norm_def, Real.sqrt_eq_rpow]
  norm_num

private lemma log_card_separated_prob_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : ProbabilityTheory.HasPseudoDimLe ℱ d) (hd : 1 ≤ d)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ} (hε : 0 < ε) (hεB : ε < 2 * B)
    {D : Finset (α → ℝ)} (hD_sub : (D : Set (α → ℝ)) ⊆ ℱ)
    (hD_sep : ∀ f ∈ D, ∀ g ∈ D, f ≠ g → ε < ProbabilityTheory.l2Norm P (f - g)) :
    Real.log (D.card : ℝ) ≤ 38 * (d : ℝ) * Real.log (B / ε + 2) := by
  classical
  have hBE2_pos : 0 < Real.log (B / ε + 2) := Real.log_pos (by linarith [div_pos hB hε])
  rcases le_or_gt D.card 1 with hM_le1 | hM_ge2
  · rcases Nat.eq_zero_or_pos D.card with h0 | hpos
    · simp only [h0, Nat.cast_zero, Real.log_zero]; positivity
    · simp only [show D.card = 1 by omega, Nat.cast_one, Real.log_one]; positivity
  let k : ℕ := ⌈(32 * B ^ 4 / ε ^ 4) * (2 * Real.log D.card + 1)⌉₊ + d
  have hk_ge : (32 * B ^ 4 / ε ^ 4) * (2 * Real.log D.card + 1) ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ d)
  have hk_pos : 0 < k := by omega
  let eD : ↥D ≃ Fin D.card := D.equivFin
  let f : Fin D.card → α → ℝ := fun r ↦ (eD.symm r).val
  let pairs : Finset (Fin D.card × Fin D.card) := (Finset.univ : Finset (Fin D.card)).offDiag
  let bad : Fin D.card × Fin D.card → Set (Fin k → α) := fun rs ↦ {x : Fin k → α | ε ^ 2 / 2 ≤
    |ProbabilityTheory.empiricalExpectation x (fun a ↦ (f rs.1 a - f rs.2 a) ^ 2) -
      ∫ a, (f rs.1 a - f rs.2 a) ^ 2 ∂P|}
  have hM_pos : (0 : ℝ) < D.card := Nat.cast_pos.mpr (by omega)
  have hbad_le : ∀ rs ∈ pairs,
      (Measure.pi fun _ : Fin k ↦ P).real (bad rs) ≤ (D.card : ℝ)⁻¹ ^ 2 := fun rs _ ↦ by
    have hf₁ := hD_sub (eD.symm rs.1).property; have hf₂ := hD_sub (eD.symm rs.2).property
    have hhoef :=
      ProbabilityTheory.measureReal_abs_empiricalExpectation_sub_integral_ge_le_hoeffding
        (P := P) hk_pos (((hmeas _ hf₁).sub (hmeas _ hf₂)).pow_const 2)
        (a := 0) (b := 4 * B ^ 2) (by positivity)
        (ae_of_all P fun a ↦ by
          have hdiff : |f rs.1 a - f rs.2 a| ≤ 2 * B :=
            (abs_sub (f rs.1 a) (f rs.2 a)).trans (by linarith [hbdd _ hf₁ a, hbdd _ hf₂ a])
          exact ⟨sq_nonneg _, (sq_abs (f rs.1 a - f rs.2 a)).symm.le.trans
            ((pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (by ring))⟩)
        (t := ε ^ 2 / 2) (by positivity)
    have hexp_arg : -2 * (k : ℝ) * (ε ^ 2 / 2) ^ 2 / (4 * B ^ 2 - 0) ^ 2 ≤
        -(2 * Real.log D.card + 1) := by
      have hB4 : B ^ 4 ≠ 0 := (pow_pos hB 4).ne'; have hε4 : ε ^ 4 ≠ 0 := (pow_pos hε 4).ne'
      rw [show -2 * (k : ℝ) * (ε ^ 2 / 2) ^ 2 / (4 * B ^ 2 - 0) ^ 2 =
          -(k : ℝ) * (ε ^ 4 / (32 * B ^ 4)) by field_simp; ring]
      have := mul_le_mul_of_nonneg_right hk_ge (by positivity : 0 ≤ ε ^ 4 / (32 * B ^ 4))
      have : (32 * B ^ 4 / ε ^ 4) * (2 * Real.log D.card + 1) * (ε ^ 4 / (32 * B ^ 4)) =
          2 * Real.log D.card + 1 := by field_simp
      linarith
    have he2 : 2 * (Real.exp 1)⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)])
        (by positivity)).trans_eq (mul_inv_cancel₀ (Real.exp_pos 1).ne')
    calc (Measure.pi fun _ : Fin k ↦ P).real (bad rs)
        ≤ 2 * Real.exp (-2 * (k : ℝ) * (ε ^ 2 / 2) ^ 2 / (4 * B ^ 2 - 0) ^ 2) := hhoef
      _ ≤ 2 * Real.exp (-(2 * Real.log D.card + 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) zero_le_two
      _ = (2 * (Real.exp 1)⁻¹) * (D.card : ℝ)⁻¹ ^ 2 := by
          rw [show -(2 * Real.log D.card + 1) = -1 + -Real.log ((D.card : ℝ) ^ 2) by
              rw [Real.log_pow]; push_cast; ring,
            Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity)]; ring
      _ ≤ 1 * (D.card : ℝ)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right he2 (by positivity)
      _ = (D.card : ℝ)⁻¹ ^ 2 := one_mul _
  have hsum_lt_one : ∑ rs ∈ pairs, (Measure.pi fun _ : Fin k ↦ P).real (bad rs) < 1 := by
    have hcard_off : (pairs.card : ℝ) ≤ (D.card : ℝ) * ((D.card : ℝ) - 1) := by
      have hnat : pairs.card ≤ D.card * (D.card - 1) := by
        simp [pairs, Finset.offDiag_card, Nat.mul_sub_left_distrib]
      simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ D.card)] using
        (by exact_mod_cast hnat : (pairs.card : ℝ) ≤ ((D.card * (D.card - 1) : ℕ) : ℝ))
    have h1 := (Finset.sum_le_sum hbad_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : (pairs.card : ℝ) * (D.card : ℝ)⁻¹ ^ 2 ≤ 1 - (D.card : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_right hcard_off (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
    exact (h1.trans h2).trans_lt (sub_lt_self 1 (inv_pos.mpr hM_pos))
  obtain ⟨x, hx_not_mem⟩ : ∃ x : Fin k → α, ∀ rs ∈ pairs, x ∉ bad rs := by
    by_contra! hall
    have h1 : (⋃ rs ∈ pairs, bad rs) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun z ↦ let ⟨rs, hrs, hz⟩ := hall z; Set.mem_biUnion hrs hz
    exact hsum_lt_one.not_ge
      ((h1 ▸ probReal_univ : (Measure.pi fun _ : Fin k ↦ P).real (⋃ rs ∈ pairs, bad rs) = 1) ▸
        measureReal_biUnion_finset_le pairs bad)
  have hx_sep : ∀ r s : Fin D.card, r ≠ s → ∃ i : Fin k, ε / 2 < |f r (x i) - f s (x i)| := by
    intro r s hne
    have hlt_abs : |ProbabilityTheory.empiricalExpectation x (fun a ↦ (f r a - f s a) ^ 2) -
        ∫ a, (f r a - f s a) ^ 2 ∂P| < ε ^ 2 / 2 := not_le.mp <|
      hx_not_mem (r, s) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ r, Finset.mem_univ s, hne⟩)
    have hint_gt : ε ^ 2 < ∫ a, (f r a - f s a) ^ 2 ∂P := by
      change ε ^ 2 < ∫ a, ((f r - f s) a) ^ 2 ∂P
      rw [← ProbabilityTheory.l2Norm_sq P (f r - f s)]
      exact pow_lt_pow_left₀ (hD_sep _ (eD.symm r).property _ (eD.symm s).property
        (fun heq ↦ hne (eD.symm.injective (Subtype.ext heq)))) hε.le two_ne_zero
    have hemp_gt : ε ^ 2 / 2 <
        ProbabilityTheory.empiricalExpectation x (fun a ↦ (f r a - f s a) ^ 2) :=
      by linarith [(abs_sub_lt_iff.mp hlt_abs).2]
    by_contra! hall_i
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hle :
        ProbabilityTheory.empiricalExpectation x (fun a ↦ (f r a - f s a) ^ 2) ≤ ε ^ 2 / 2 := by
      rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
      have hpt : ∀ i : Fin k, (f r (x i) - f s (x i)) ^ 2 ≤ ε ^ 2 / 2 := fun i ↦ by
        have := (sq_abs (f r (x i) - f s (x i))).symm.le.trans
          (pow_le_pow_left₀ (abs_nonneg _) (hall_i i) 2)
        nlinarith
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
        (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hk_ne])
    linarith
  let ε₂ : ℝ≥0 := ⟨ε / 2, by positivity⟩; let ev : (α → ℝ) → (Fin k → ℝ) := fun g i ↦ g (x i)
  have hev_inj : Set.InjOn ev (D : Set (α → ℝ)) := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    by_contra hne
    obtain ⟨i, hi⟩ := hx_sep (eD ⟨g₁, hg₁⟩) (eD ⟨g₂, hg₂⟩)
      (fun h ↦ hne (congrArg Subtype.val (eD.injective h)))
    have := congrFun heq i; simp only [f, ev, Equiv.symm_apply_apply] at hi this
    rw [this, sub_self, abs_zero] at hi; linarith
  have hev_sep : Set.Pairwise (ev '' (D : Set (α → ℝ))) (fun u v ↦ (ε₂ : ℝ≥0∞) < edist u v) := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ hne
    obtain ⟨i, hi⟩ := hx_sep (eD ⟨g₁, hg₁⟩) (eD ⟨g₂, hg₂⟩)
      (fun h ↦ hne (congrArg (fun q : ↥D ↦ ev q.val) (eD.injective h)))
    simp only [f, Equiv.symm_apply_apply] at hi
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
      (hi.trans_le ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist (ev g₁) (ev g₂) i)))
  have hpack_nat : D.card ≤ ∑ j ∈ Finset.range (d + 1), (k * ⌊2 * B / (ε / 2)⌋₊).choose j := by
    have hle : (D.card : ℕ∞) ≤ Metric.packingNumber ε₂ (ProbabilityTheory.evalSet ℱ x) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← hev_inj.encard_image]
      exact Metric.IsSeparated.encard_le_packingNumber (ProbabilityTheory.evalSet_mono hD_sub x)
        hev_sep
    exact Nat.cast_le.mp (hle.trans (hpdim.packingNumber_evalSet_le_sum_choose hbdd
      (show (0 : ℝ) < ε₂ by change 0 < ε / 2; linarith) x))
  have hM_le_cov : (D.card : ℝ) ≤ (4 * Real.exp 1 * k * B / (ε * d)) ^ d := by
    have hK_pos : 1 ≤ ⌊2 * B / (ε / 2)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one, one_le_div (by positivity)]; linarith)
    have h1 := ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd
      ((Nat.le_add_left d _).trans (Nat.le_mul_of_pos_right k hK_pos))
    refine (by exact_mod_cast hpack_nat : (D.card : ℝ) ≤ _).trans
      (h1.trans (pow_le_pow_left₀ (by positivity) ?_ d))
    have hfl : (⌊2 * B / (ε / 2)⌋₊ : ℝ) ≤ 4 * B / ε :=
      (Nat.floor_le (by positivity)).trans_eq (by field_simp [hε.ne']; ring)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    calc Real.exp 1 * ((k * ⌊2 * B / (ε / 2)⌋₊ : ℕ) : ℝ) / d
        = Real.exp 1 * k * (⌊2 * B / (ε / 2)⌋₊ : ℝ) / d := by push_cast; ring
      _ ≤ Real.exp 1 * k * (4 * B / ε) / d := by gcongr
      _ = 4 * Real.exp 1 * k * B / (ε * d) := by field_simp [hε.ne', hd_pos.ne']
  have hlogM_gt : (2 / 3 : ℝ) < Real.log D.card :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hM_ge2))
  have hk_le : (k : ℝ) ≤ 128 * (B / ε) ^ 4 * Real.log D.card + 2 * d := by
    have hceil_lt := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ (32 * B ^ 4 / ε ^ 4) * (2 * Real.log D.card + 1))).le
    have h1_le : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hk_cast : (k : ℝ) = (⌈(32 * B ^ 4 / ε ^ 4) * (2 * Real.log D.card + 1)⌉₊ : ℝ) + d := by
      dsimp [k]; push_cast; rfl
    calc (k : ℝ) ≤ (32 * B ^ 4 / ε ^ 4) * (2 * Real.log D.card + 1) + 1 + d := by linarith
      _ ≤ 32 * (B / ε) ^ 4 * (4 * Real.log D.card) + d + d := by
          rw [show 32 * B ^ 4 / ε ^ 4 = 32 * (B / ε) ^ 4 by rw [div_pow]; ring]
          nlinarith [show 0 ≤ (B / ε) ^ 4 by positivity]
      _ = 128 * (B / ε) ^ 4 * Real.log D.card + 2 * d := by ring
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hBE_pos : 0 < B / ε := div_pos hB hε
  have hBE2_ge : (2 : ℝ) ≤ B / ε + 2 := by linarith
  have hbase_le : 4 * Real.exp 1 * k * B / (ε * d) ≤
      1560 * (B / ε + 2) ^ 5 * (Real.log D.card / d + 1) := by
    have he_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hkd_le : (k : ℝ) / d ≤ 130 * (B / ε + 2) ^ 4 * (Real.log D.card / d + 1) := by
      have hdiv : (k : ℝ) / d ≤ 128 * (B / ε) ^ 4 * (Real.log D.card / d) + 2 :=
        (div_le_iff₀ hd_pos).mpr (hk_le.trans_eq (by field_simp [hd_pos.ne']))
      have hBE4_le : (B / ε) ^ 4 ≤ (B / ε + 2) ^ 4 := pow_le_pow_left₀ hBE_pos.le (by linarith) 4
      have : (2 : ℝ) ≤ 2 * (B / ε + 2) ^ 4 := by
        linarith [show (1 : ℝ) ≤ (B / ε + 2) ^ 4 from one_le_pow₀ (by linarith)]
      nlinarith [div_nonneg (show 0 ≤ Real.log D.card by linarith) hd_pos.le]
    rw [show 4 * Real.exp 1 * k * B / (ε * d) = 4 * Real.exp 1 * (B / ε) * (k / d) by
      field_simp [hε.ne', hd_pos.ne']]
    calc 4 * Real.exp 1 * (B / ε) * (k / d)
        ≤ 4 * 3 * (B / ε + 2) * (130 * (B / ε + 2) ^ 4 * (Real.log D.card / d + 1)) := by
          have : 0 ≤ (k : ℝ) / d := div_nonneg (Nat.cast_nonneg k) hd_pos.le
          have : B / ε ≤ B / ε + 2 := by linarith
          gcongr
      _ = 1560 * (B / ε + 2) ^ 5 * (Real.log D.card / d + 1) := by ring
  let u : ℝ := Real.log D.card / d
  have hlog_u : Real.log (u + 1) ≤ u / 2 + Real.log 2 :=
    (Real.log_le_log (by positivity) (by linarith [Real.add_one_le_exp (u / 2)] :
      u + 1 ≤ 2 * Real.exp (u / 2))).trans_eq
      (by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring)
  have hlog_1560 : Real.log 1560 ≤ 12 * Real.log (B / ε + 2) :=
    (Real.log_le_log (by norm_num) ((by norm_num : (1560 : ℝ) ≤ 2 ^ 12).trans
      (pow_le_pow_left₀ (by norm_num) hBE2_ge 12))).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog_split : Real.log (1560 * (B / ε + 2) ^ 5 * (u + 1)) ≤
      18 * Real.log (B / ε + 2) + u / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    have := Real.log_le_log (by norm_num) hBE2_ge; push_cast; linarith
  have hlog_ineq : Real.log D.card ≤ (d : ℝ) * Real.log (1560 * (B / ε + 2) ^ 5 * (u + 1)) := by
    have h1 := Real.log_le_log (by positivity)
      (hM_le_cov.trans (pow_le_pow_left₀ (by positivity) hbase_le d))
    rwa [Real.log_pow] at h1
  have hfinal : Real.log D.card ≤ 18 * (d : ℝ) * Real.log (B / ε + 2) + Real.log D.card / 2 :=
    hlog_ineq.trans ((mul_le_mul_of_nonneg_left hlog_split hd_pos.le).trans_eq
      (by rw [mul_add, ← mul_div_assoc, mul_div_cancel₀ _ hd_pos.ne']; ring))
  linarith

private lemma exists_finset_l2Norm_cover_prob {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : ProbabilityTheory.HasPseudoDimLe ℱ d) (hd : 1 ≤ d)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset (α → ℝ), (G : Set (α → ℝ)) ⊆ ℱ ∧
      (∀ f ∈ ℱ, ∃ g ∈ G, ProbabilityTheory.l2Norm P (f - g) ≤ ε) ∧
      Real.log (G.card : ℝ) ≤ 38 * (d : ℝ) * Real.log (B / ε + 2) := by
  classical
  have hlogBE2_pos : 0 < Real.log (B / ε + 2) := Real.log_pos (by linarith [div_pos hB hε])
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨∅, by simp, fun _ hf ↦ False.elim hf,
      by simp only [Finset.card_empty, Nat.cast_zero, Real.log_zero]; positivity⟩
  by_cases hεB : 2 * B ≤ ε
  · refine ⟨{f₀}, by simpa using hf₀, fun f hf ↦ ⟨f₀, Finset.mem_singleton_self _, ?_⟩,
      by simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity⟩
    rw [ProbabilityTheory.l2Norm_def]
    have hpt : ∀ a, (f a - f₀ a) ^ 2 ≤ ε ^ 2 := fun a ↦ (sq_abs _).symm.le.trans <|
      pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [hbdd f hf a, hbdd f₀ hf₀ a])) 2
    have hint : Integrable (fun a ↦ (f a - f₀ a) ^ 2) P :=
      Integrable.of_bound (((hmeas f hf).sub (hmeas f₀ hf₀)).pow_const 2).aestronglyMeasurable
        (ε ^ 2) (ae_of_all P fun a ↦ by simpa [Real.norm_eq_abs] using hpt a)
    exact (Real.sqrt_le_sqrt
      ((integral_mono hint (integrable_const _) hpt).trans_eq (by simp))).trans_eq
      (Real.sqrt_sq hε.le)
  push Not at hεB
  let IsSep : Finset (α → ℝ) → Prop := fun D ↦
    (D : Set (α → ℝ)) ⊆ ℱ ∧ ∀ f ∈ D, ∀ g ∈ D, f ≠ g → ε < ProbabilityTheory.l2Norm P (f - g)
  let N_max : ℕ := ⌊Real.exp (38 * (d : ℝ) * Real.log (B / ε + 2))⌋₊
  have hcard_le_Nmax : ∀ D : Finset (α → ℝ), IsSep D → D.card ≤ N_max := fun D hD ↦ by
    rcases Nat.eq_zero_or_pos D.card with h0 | hpos
    · omega
    · exact Nat.le_floor <| (Real.exp_log (Nat.cast_pos.mpr hpos)).symm ▸ Real.exp_le_exp.mpr
        (log_card_separated_prob_le P hpdim hd hmeas hB hbdd hε hεB hD.1 hD.2)
  have hsing : IsSep {f₀} := ⟨by simpa using hf₀, fun _ hf _ hg hne ↦ by
    simp only [Finset.mem_singleton] at hf hg; exact (hne (hf.trans hg.symm)).elim⟩
  let validCards : Finset ℕ :=
    (Finset.Icc 1 N_max).filter fun k ↦ ∃ D : Finset (α → ℝ), IsSep D ∧ D.card = k
  have h1_mem : 1 ∈ validCards := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hcard_le_Nmax {f₀} hsing⟩, {f₀}, hsing, Finset.card_singleton _⟩
  let k_best := validCards.max' ⟨1, h1_mem⟩
  obtain ⟨G, hG_sep, hG_card⟩ := (Finset.mem_filter.mp (Finset.max'_mem validCards ⟨1, h1_mem⟩)).2
  refine ⟨G, hG_sep.1, fun f hf ↦ ?_,
    log_card_separated_prob_le P hpdim hd hmeas hB hbdd hε hεB hG_sep.1 hG_sep.2⟩
  by_cases hfG : f ∈ G
  · exact ⟨f, hfG, by simp [hε.le]⟩
  · by_contra! hfar
    have hG'_sep : IsSep (insert f G) := by
      refine ⟨by simpa using Set.insert_subset hf hG_sep.1, fun u hu v hv huv ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huG <;>
        rcases Finset.mem_insert.mp hv with rfl | hvG
      · exact (huv rfl).elim
      · exact hfar v hvG
      · rw [← neg_sub, ProbabilityTheory.l2Norm_neg]; exact hfar u huG
      · exact hG_sep.2 u huG v hvG huv
    have hG'_card : (insert f G).card = k_best + 1 := by
      rw [Finset.card_insert_of_notMem hfG, hG_card]
    have := Finset.le_max' validCards (k_best + 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hG'_card ▸ hcard_le_Nmax _ hG'_sep⟩,
        insert f G, hG'_sep, hG'_card⟩)
    omega

/-- **Population $L^2(\mu)$ Finite Cover from Pseudo-Dimension (Pollard 1984 / Haussler 1995)**:
for any finite measure `μ` on `α` and uniformly `B`-bounded measurable `ℱ` (`B > 0`) with
`HasPseudoDimLe ℱ d` (`1 ≤ d`), every `ε > 0` admits a finite `ε`-net `G ⊆ ℱ` in
`ProbabilityTheory.l2Norm μ` with
`Real.log G.card ≤ 38 * d * Real.log ((B * √(μ.real Set.univ)) / ε + 2)`. -/
theorem exists_finset_l2Norm_cover_of_hasPseudoDimLe {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : ProbabilityTheory.HasPseudoDimLe ℱ d) (hd : 1 ≤ d)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset (α → ℝ), (G : Set (α → ℝ)) ⊆ ℱ ∧
      (∀ f ∈ ℱ, ∃ g ∈ G, ProbabilityTheory.l2Norm μ (f - g) ≤ ε) ∧
      Real.log (G.card : ℝ) ≤
        38 * (d : ℝ) * Real.log ((B * Real.sqrt (μ.real Set.univ)) / ε + 2) := by
  classical
  have hlog2_pos : 0 < Real.log ((B * Real.sqrt (μ.real Set.univ)) / ε + 2) :=
    Real.log_pos (by linarith [show 0 ≤ (B * Real.sqrt (μ.real Set.univ)) / ε by positivity])
  rcases ℱ.eq_empty_or_nonempty with rfl | ⟨f₀, hf₀⟩
  · exact ⟨∅, by simp, fun _ hf ↦ False.elim hf,
      by simp only [Finset.card_empty, Nat.cast_zero, Real.log_zero]; positivity⟩
  by_cases hμ_zero : μ Set.univ = 0
  · refine ⟨{f₀}, by simpa using hf₀, fun f hf ↦ ⟨f₀, Finset.mem_singleton_self _, ?_⟩,
      by simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity⟩
    rw [Measure.measure_univ_eq_zero.mp hμ_zero, ProbabilityTheory.l2Norm_def]; simp [hε.le]
  have hμ_real_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ_zero (measure_ne_top μ Set.univ)
  let P : Measure α := (μ Set.univ)⁻¹ • μ
  have instProbP : IsProbabilityMeasure P := ⟨by
    dsimp [P]
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_zero (measure_ne_top μ Set.univ)]⟩
  let ε₀ : ℝ := ε / Real.sqrt (μ.real Set.univ)
  obtain ⟨G, hG_sub, hG_cov, hG_log⟩ := exists_finset_l2Norm_cover_prob P hpdim hd hmeas hB hbdd
    (div_pos hε (Real.sqrt_pos.mpr hμ_real_pos))
  have hratio : B / ε₀ = (B * Real.sqrt (μ.real Set.univ)) / ε := by
    dsimp [ε₀]; field_simp [hε.ne', (Real.sqrt_pos.mpr hμ_real_pos).ne']
  refine ⟨G, hG_sub, fun f hf ↦ ?_, hratio ▸ hG_log⟩
  obtain ⟨g, hgG, hdistP⟩ := hG_cov f hf
  refine ⟨g, hgG, ?_⟩
  have hnorm_rel : ProbabilityTheory.l2Norm μ (f - g) =
      Real.sqrt (μ.real Set.univ) * ProbabilityTheory.l2Norm P (f - g) := by
    change √(∫ a, ((f - g) a) ^ 2 ∂μ) =
      √(μ.real Set.univ) * √(∫ x, ((f - g) x) ^ 2 ∂((μ Set.univ)⁻¹ • μ))
    rw [integral_smul_measure, ENNReal.toReal_inv,
      show (μ Set.univ).toReal = μ.real Set.univ from rfl,
      smul_eq_mul, Real.sqrt_mul (inv_nonneg.mpr hμ_real_pos.le), Real.sqrt_inv,
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hμ_real_pos).ne']
  rw [hnorm_rel, ← le_div_iff₀' (Real.sqrt_pos.mpr hμ_real_pos)]
  exact hdistP

/-- **Population $L^2(\mu)$ Metric Covering Number Bound** on `MeasureTheory.Lp ℝ 2 μ`. -/
theorem coveringNumber_toLpSet_le_of_hasPseudoDimLe {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : ProbabilityTheory.HasPseudoDimLe ℱ d) (hd : 1 ≤ d)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hB : 0 < B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    Metric.coveringNumber (Real.toNNReal ε) (toLpSet μ ℱ) ≤
      ENNReal.ofReal (Real.exp
        (38 * (d : ℝ) * Real.log ((B * Real.sqrt (μ.real Set.univ)) / ε + 2))) := by
  classical
  obtain ⟨G, hG_sub, hG_cov, hG_log⟩ :=
    exists_finset_l2Norm_cover_of_hasPseudoDimLe μ hpdim hd hmeas hB hbdd hε
  have hmemLp : ∀ f ∈ ℱ, MeasureTheory.MemLp f 2 μ := fun f hf ↦
    MeasureTheory.MemLp.of_bound (hmeas f hf).aestronglyMeasurable B
      (ae_of_all μ fun a ↦ by simpa [Real.norm_eq_abs] using hbdd f hf a)
  let G_lp : Finset (MeasureTheory.Lp ℝ 2 μ) :=
    G.attach.image fun g ↦ (hmemLp g.val (hG_sub g.property)).toLp g.val
  have hG_lp_sub : (G_lp : Set (MeasureTheory.Lp ℝ 2 μ)) ⊆ toLpSet μ ℱ := by
    rintro _ hmem
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
    exact ⟨g.val, hmemLp g.val (hG_sub g.property), hG_sub g.property, rfl⟩
  have hG_lp_cov : Metric.IsCover (Real.toNNReal ε) (toLpSet μ ℱ)
      (G_lp : Set (MeasureTheory.Lp ℝ 2 μ)) := by
    rintro _ ⟨f, hf_lp, hfℱ, rfl⟩
    obtain ⟨g, hgG, hdist⟩ := hG_cov f hfℱ
    refine ⟨(hmemLp g (hG_sub hgG)).toLp g,
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨g, hgG⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
    change edist (hf_lp.toLp f) ((hmemLp g (hG_sub hgG)).toLp g) ≤ ↑(Real.toNNReal ε)
    rw [edist_dist, dist_toLp_eq_l2Norm μ hf_lp (hmemLp g (hG_sub hgG)),
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
    exact ENNReal.ofReal_le_ofReal hdist
  have hcov_le := (hG_lp_cov.coveringNumber_le_encard hG_lp_sub).trans_eq
    (Set.encard_coe_eq_coe_finsetCard G_lp)
  have hcard_le : (G_lp.card : ℝ) ≤
      Real.exp (38 * (d : ℝ) * Real.log ((B * Real.sqrt (μ.real Set.univ)) / ε + 2)) := by
    have h1 : (G_lp.card : ℝ) ≤ G.card := by exact_mod_cast (Finset.card_image_le.trans (by simp))
    rcases Nat.eq_zero_or_pos G.card with h0 | hpos
    · exact (by simpa [h0] using h1 : (G_lp.card : ℝ) ≤ 0).trans (Real.exp_pos _).le
    · exact h1.trans ((Real.exp_log (Nat.cast_pos.mpr hpos)).symm ▸ Real.exp_le_exp.mpr hG_log)
  calc (Metric.coveringNumber (Real.toNNReal ε) (toLpSet μ ℱ) : ℝ≥0∞)
      ≤ ((G_lp.card : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_le.mpr hcov_le
    _ = ENNReal.ofReal (G_lp.card : ℝ) := by rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hcard_le

end PopulationL2Covering

/-! ### 5. Piecewise-Linear ReLU Smoothness Obstruction -/

section ReluObstruction

/-- The shifted ReLU function `x ↦ relu (x - c)` is not differentiable at `x = c`. -/
theorem not_differentiableAt_relu_sub (c : ℝ) :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ relu (x - c)) c := by
  intro hdiff
  have hright : HasDerivWithinAt (fun x : ℝ ↦ relu (x - c)) 1 (Set.Ioi c) c :=
    ((hasDerivAt_id c).sub_const c).hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
        relu_eq_self_of_nonneg (sub_nonneg.mpr (le_of_lt hx))) (by simp)
  have hleft : HasDerivWithinAt (fun x : ℝ ↦ relu (x - c)) 0 (Set.Iio c) c :=
    (hasDerivAt_const c (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
        relu_eq_zero_of_nonpos (sub_nonpos.mpr (le_of_lt hx))) (by simp)
  have hd1 := UniqueDiffWithinAt.eq_deriv (Set.Ioi c) (uniqueDiffWithinAt_Ioi c)
    hdiff.hasDerivAt.hasDerivWithinAt hright
  have hd0 := UniqueDiffWithinAt.eq_deriv (Set.Iio c) (uniqueDiffWithinAt_Iio c)
    hdiff.hasDerivAt.hasDerivWithinAt hleft
  linarith

/-- On `[a, b]` with interior kink `c ∈ (a, b)`, `x ↦ relu (x - c)` fails `ContDiffOn ℝ 1`. -/
theorem not_contDiffOn_one_relu_sub {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    ¬ ContDiffOn ℝ 1 (fun x : ℝ ↦ relu (x - c)) (Set.Icc a b) := fun hcd ↦
  not_differentiableAt_relu_sub c
    (((hcd.differentiableOn one_ne_zero) c ⟨hac.le, hcb.le⟩).differentiableAt
      (Filter.mem_of_superset (Ioo_mem_nhds hac hcb) Set.Ioo_subset_Icc_self))

/-- On `[a, b]` with `c ∈ (a, b)`, `deriv (fun x ↦ relu (x - c))` is not `LipschitzOnWith K`. -/
theorem not_lipschitzOnWith_deriv_relu_sub {a b c : ℝ} (hac : a < c) (hcb : c < b) (K : NNReal) :
    ¬ LipschitzOnWith K (deriv (fun x : ℝ ↦ relu (x - c))) (Set.Icc a b) := by
  intro hlip
  let δ : ℝ := min ((c - a) / 2) (min ((b - c) / 2) (1 / (4 * ((K : ℝ) + 1))))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hδ_b : δ ≤ (b - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_a : δ ≤ (c - a) / 2 := min_le_left _ _
  have hx_deriv : deriv (fun t : ℝ ↦ relu (t - c)) (c + δ) = 1 :=
    (((hasDerivAt_id (c + δ)).sub_const c).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : c < c + δ)) fun t ht ↦
        relu_eq_self_of_nonneg (sub_nonneg.mpr (le_of_lt ht)))).deriv
  have hy_deriv : deriv (fun t : ℝ ↦ relu (t - c)) (c - δ) = 0 :=
    ((hasDerivAt_const (c - δ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds (by linarith : c - δ < c)) fun t ht ↦
        relu_eq_zero_of_nonpos (sub_nonpos.mpr (le_of_lt ht)))).deriv
  have hdist :=
    hlip.dist_le_mul (c + δ) ⟨by linarith, by linarith⟩ (c - δ) ⟨by linarith, by linarith⟩
  rw [hx_deriv, hy_deriv, Real.dist_eq, Real.dist_eq, show (1 : ℝ) - 0 = 1 by norm_num, abs_one,
    show (c + δ) - (c - δ) = 2 * δ by ring, abs_of_pos (by linarith)] at hdist
  have hδ_le : δ ≤ 1 / (4 * ((K : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hbound : (K : ℝ) * (2 * δ) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hδ_le (show 0 ≤ 2 * (K : ℝ) by linarith)
    calc (K : ℝ) * (2 * δ) = (2 * (K : ℝ)) * δ := by ring
      _ ≤ (2 * (K : ℝ)) * (1 / (4 * ((K : ℝ) + 1))) := this
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

/-- Network-level ReLU smoothness obstruction on every non-degenerate box in `ℝ^d`. -/
theorem exists_ann_relu_not_contDiffOn_one {d : ℕ} (hd : 1 ≤ d) {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.HasPosDims ∧ Φ.length = 2 ∧ Φ.paramCount = d + 3 ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        Φ.realizeEuclidScalar relu hin hout x =
          relu (x.ofLp ⟨0, hd⟩ - (a ⟨0, hd⟩ + b ⟨0, hd⟩) / 2)) ∧
      ¬ ContDiffOn ℝ 1 (Φ.realizeEuclidScalar relu hin hout)
        {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Set.Icc (a i) (b i)} := by
  let c₀ : ℝ := (a ⟨0, hd⟩ + b ⟨0, hd⟩) / 2
  let L₁ : AffineLayer d 1 :=
    { weight := Matrix.of fun _ j ↦ if j = ⟨0, hd⟩ then (1 : ℝ) else 0, bias := fun _ ↦ -c₀ }
  let L₂ : AffineLayer 1 1 := { weight := (1 : Matrix (Fin 1) (Fin 1) ℝ), bias := 0 }
  let Φ : ANN := ANN.mk d 1 (ANNChain.cons L₁ (ANNChain.single L₂))
  have hreal : ∀ x : EuclideanSpace ℝ (Fin d),
      Φ.realizeEuclidScalar relu rfl rfl x = relu (x.ofLp ⟨0, hd⟩ - c₀) := fun x ↦ by
    simp only [Φ, ANN.realizeEuclidScalar_def, ANN.realizeAt_rfl, ANN.realize_mk,
      ANNChain.realize_cons, ANNChain.realize_single, L₁, L₂, AffineLayer.eval_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, one_mul, Pi.add_apply, Pi.zero_apply, add_zero, multidimAct_apply]
    have hsum : (∑ j : Fin d, (if j = ⟨0, hd⟩ then (1 : ℝ) else 0) * x.ofLp j) =
        x.ofLp ⟨0, hd⟩ :=
      (Finset.sum_eq_single ⟨0, hd⟩ (fun j _ hj ↦ by simp [hj])
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp)
    rw [hsum, ← sub_eq_add_neg]
  refine ⟨Φ, rfl, rfl, ?_, rfl, by simp [Φ], hreal, fun hcd ↦ ?_⟩
  · rw [ANN.hasPosDims_iff]; intro k hk
    simp only [Φ, ANN.length_mk, ANNChain.length_cons, ANNChain.length_single] at hk
    match k with
    | 0 => exact hd | 1 => exact Nat.zero_lt_one | 2 => exact Nat.zero_lt_one | _ + 3 => omega
  · let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
      WithLp.toLp 2 (fun i : Fin d ↦ if i = ⟨0, hd⟩ then t else a i)
    have hγ_cd : ContDiff ℝ 1 γ :=
      (PiLp.contDiff_toLp (p := 2)).comp <| contDiff_pi.mpr fun i ↦ by
        by_cases hi : i = ⟨0, hd⟩
        · simp only [hi, ↓reduceIte]; exact contDiff_id
        · simp only [hi, ↓reduceIte]; exact contDiff_const
    have hγ_maps : Set.MapsTo γ (Set.Icc (a ⟨0, hd⟩) (b ⟨0, hd⟩))
        {x : EuclideanSpace ℝ (Fin d) | ∀ i, x.ofLp i ∈ Set.Icc (a i) (b i)} := fun t ht i ↦ by
      by_cases hi : i = ⟨0, hd⟩
      · simpa [γ, hi] using ht
      · simpa [γ, hi] using Set.mem_Icc.mpr ⟨le_rfl, (hab i).le⟩
    have hcomp :
        ContDiffOn ℝ 1 (fun t : ℝ ↦ relu (t - c₀)) (Set.Icc (a ⟨0, hd⟩) (b ⟨0, hd⟩)) := by
      have : (fun t : ℝ ↦ relu (t - c₀)) = (Φ.realizeEuclidScalar relu rfl rfl) ∘ γ := by
        ext t; exact (hreal (γ t)).symm
      exact this ▸ hcd.comp hγ_cd.contDiffOn hγ_maps
    exact not_contDiffOn_one_relu_sub (by dsimp [c₀]; linarith [hab ⟨0, hd⟩])
      (by dsimp [c₀]; linarith [hab ⟨0, hd⟩]) hcomp

end ReluObstruction

end NeuralNetwork
