module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Non-Polynomial Universal Approximation for Single-Hidden-Layer Neural Networks

This module establishes (under standard Lean axioms) the Pinkus (1999) /
Leshno--Lin--Pinkus--Schocken (1993) universal approximation theorem for single-hidden-layer
feedforward neural networks with arbitrary continuous non-polynomial activation functions,
together with its smooth-activation specialization, canonical zero-bias and multi-output
single-hidden-layer architectures, and a sharp Chebyshev lower bound showing that polynomial
activations of degree at most `m` fail to approximate `x ↦ x ^ (m + 1)` on `[0, 1]`.

## Main declarations

- **Polynomial activation predicate and derivative criterion**:
  `NeuralNetwork.IsPolynomialFun`, `NeuralNetwork.isPolynomialFun_def`,
  `NeuralNetwork.isPolynomialFun_iff`,
  `NeuralNetwork.isPolynomialFun_of_iteratedDeriv_eq_zero`.
- **Zero-bias and multi-output single-hidden-layer architectures**:
  `NeuralNetwork.ANN.singleHiddenLayerZeroBias`,
  `NeuralNetwork.ANN.singleHiddenLayerZeroBias_def`,
  `NeuralNetwork.ANN.inDim_singleHiddenLayerZeroBias`,
  `NeuralNetwork.ANN.outDim_singleHiddenLayerZeroBias`,
  `NeuralNetwork.ANN.length_singleHiddenLayerZeroBias`,
  `NeuralNetwork.ANN.dims_singleHiddenLayerZeroBias`,
  `NeuralNetwork.ANN.realize_singleHiddenLayerZeroBias`,
  `NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias`,
  `NeuralNetwork.ANN.singleHiddenLayerMulti`,
  `NeuralNetwork.ANN.singleHiddenLayerMulti_def`,
  `NeuralNetwork.ANN.inDim_singleHiddenLayerMulti`,
  `NeuralNetwork.ANN.outDim_singleHiddenLayerMulti`,
  `NeuralNetwork.ANN.length_singleHiddenLayerMulti`,
  `NeuralNetwork.ANN.dims_singleHiddenLayerMulti`,
  `NeuralNetwork.ANN.realize_singleHiddenLayerMulti`,
  `NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply`,
  `NeuralNetwork.ANN.realizeEuclidVec_singleHiddenLayerMulti`.
- **Universal approximation theorems and polynomial non-universality sharpness**:
  `NeuralNetwork.exists_singleHiddenLayerZeroBias_smooth_approx_compact`,
  `NeuralNetwork.exists_singleHiddenLayerZeroBias_approx_compact_of_not_polynomial`,
  `NeuralNetwork.exists_singleHiddenLayer_approx_compact_of_not_polynomial`,
  `NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial`,
  `NeuralNetwork.exists_singleHiddenLayerMulti_realizeEuclidVec_approx_compact_of_not_polynomial`,
  `NeuralNetwork.not_exists_singleHiddenLayer_polynomial_approx_Icc`,
  `NeuralNetwork.not_exists_singleHiddenLayer_isPolynomialFun_approx_Icc`.

## References

* Kelly Maggs, Celia Hacker, Bastian Rieck, *Simplicial Representation Learning with Neural
  $k$-Forms*, arXiv:2312.08515 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ContDiff Convolution Topology
open MeasureTheory

namespace NeuralNetwork

/-! ### Polynomial Functions and Iterated Derivative Criterion -/

section PolynomialCriterion

/-- A scalar activation `σ : ℝ → ℝ` is a polynomial function if it agrees everywhere on `ℝ` with
the evaluation of some univariate real polynomial `p : Polynomial ℝ`. -/
def IsPolynomialFun (σ : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x = σ x

lemma isPolynomialFun_def (σ : ℝ → ℝ) :
    IsPolynomialFun σ ↔ ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x = σ x :=
  Iff.rfl

@[simp, grind =]
theorem isPolynomialFun_iff (σ : ℝ → ℝ) :
    IsPolynomialFun σ ↔ ∃ p : Polynomial ℝ, ∀ x : ℝ, p.eval x = σ x :=
  Iff.rfl

private noncomputable def polyAntideriv (q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (q.natDegree + 1),
    Polynomial.monomial (i + 1) (q.coeff i / ((i : ℝ) + 1))

private lemma hasDerivAt_polyAntideriv (q : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ (polyAntideriv q).eval t) (q.eval x) x := by
  have hsum : (fun t ↦ (polyAntideriv q).eval t) =
      fun t ↦ ∑ i ∈ Finset.range (q.natDegree + 1),
        (q.coeff i / ((i : ℝ) + 1)) * t ^ (i + 1) := by
    ext t
    simp [polyAntideriv, Polynomial.eval_finsetSum]
  rw [hsum, q.eval_eq_sum_range]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hp := (hasDerivAt_pow (i + 1) x).const_mul (q.coeff i / ((i : ℝ) + 1))
  have hne : (i : ℝ) + 1 ≠ 0 := by positivity
  convert hp using 1
  push_cast
  field_simp [hne]

private lemma natDegree_polyAntideriv_le (q : Polynomial ℝ) :
    (polyAntideriv q).natDegree ≤ q.natDegree + 1 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.add_le_add_right hi 1)

private lemma isConst_of_deriv_eq_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hderiv : ∀ x : ℝ, deriv f x = 0) (x y : ℝ) : f x = f y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hlt hf.continuous.continuousOn hf.differentiableOn
    rw [hderiv c, eq_comm, div_eq_zero_iff] at hc
    rcases hc with hsub | hne <;> linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hgt hf.continuous.continuousOn hf.differentiableOn
    rw [hderiv c, eq_comm, div_eq_zero_iff] at hc
    rcases hc with hsub | hne <;> linarith

private lemma exists_polynomial_natDegree_le_of_iteratedDeriv_eq_zero :
    ∀ {m : ℕ} {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ → (∀ x : ℝ, iteratedDeriv m σ x = 0) →
      ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ x : ℝ, p.eval x = σ x
  | 0, σ, _, hm =>
    ⟨0, by simp, fun x ↦ by simpa [iteratedDeriv_zero] using (hm x).symm⟩
  | m + 1, σ, hσ, hm => by
    have hσ' : ContDiff ℝ ∞ (deriv σ) := contDiff_infty_iff_deriv.mp hσ |>.2
    have hm' : ∀ x : ℝ, iteratedDeriv m (deriv σ) x = 0 := fun x ↦ by
      rw [← iteratedDeriv_succ']
      exact hm x
    obtain ⟨q, hq_deg, hq_eq⟩ := exists_polynomial_natDegree_le_of_iteratedDeriv_eq_zero hσ' hm'
    let Q := polyAntideriv q
    let c := σ 0 - Q.eval 0
    let p := Q + Polynomial.C c
    have hdiff_deriv : ∀ x : ℝ, deriv (fun t ↦ σ t - p.eval t) x = 0 := fun x ↦ by
      have hd1 : HasDerivAt σ (deriv σ x) x :=
        (hσ.differentiable (by simp)).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun t ↦ p.eval t) (q.eval x) x := by
        have hp_fn : (fun t ↦ p.eval t) = fun t ↦ Q.eval t + c := by
          ext t; simp [p, Polynomial.eval_add, Polynomial.eval_C]
        rw [hp_fn]
        exact (hasDerivAt_polyAntideriv q x).add_const c
      rw [(hd1.fun_sub hd2).deriv, hq_eq x, sub_self]
    have hconst_diff : ∀ x : ℝ, σ x - p.eval x = σ 0 - p.eval 0 := fun x ↦
      isConst_of_deriv_eq_zero
        ((hσ.differentiable (by simp)).sub (Polynomial.differentiable p)) hdiff_deriv x 0
    refine ⟨p, ?_, fun x ↦ ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
      exact (natDegree_polyAntideriv_le q).trans (Nat.add_le_add_right hq_deg 1)
    · have h0 : σ 0 - p.eval 0 = 0 := by simp [p, c, Polynomial.eval_add, Polynomial.eval_C]
      linarith [hconst_diff x]

/-- If `σ : ℝ → ℝ` is smooth (`ContDiff ℝ ∞ σ`) and its `m`-th iterated derivative vanishes
everywhere on `ℝ`, then `σ` is a polynomial function. -/
theorem isPolynomialFun_of_iteratedDeriv_eq_zero {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {m : ℕ} (hm : ∀ x : ℝ, iteratedDeriv m σ x = 0) :
    IsPolynomialFun σ := by
  obtain ⟨p, _, hp⟩ := exists_polynomial_natDegree_le_of_iteratedDeriv_eq_zero hσ hm
  exact ⟨p, hp⟩

end PolynomialCriterion

/-! ### Zero-Bias and Multi-Output Single-Hidden-Layer Networks -/

section SingleHiddenVariants

namespace ANN

/-- Canonical single-hidden-layer scalar-output feedforward network (`ℝ^d → ℝ^N → ℝ^1`) with
zero outer bias: `x ↦ ∑ k, w₂ k * a ((W₁ *ᵥ x) k + b₁ k)`. -/
def singleHiddenLayerZeroBias {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) : ANN :=
  singleHiddenLayer W₁ b₁ w₂ 0

lemma singleHiddenLayerZeroBias_def {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) :
    singleHiddenLayerZeroBias W₁ b₁ w₂ = singleHiddenLayer W₁ b₁ w₂ 0 := rfl

@[simp, grind =]
lemma inDim_singleHiddenLayerZeroBias {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) : (singleHiddenLayerZeroBias W₁ b₁ w₂).inDim = d := rfl

@[simp, grind =]
lemma outDim_singleHiddenLayerZeroBias {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) : (singleHiddenLayerZeroBias W₁ b₁ w₂).outDim = 1 := rfl

/-- Output dimension of `ANN.singleHiddenLayerZeroBias` is `1 ≠ 0`, enabling `0` indexing. -/
instance instNeZeroOutDimSingleHiddenLayerZeroBias {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) : NeZero (singleHiddenLayerZeroBias W₁ b₁ w₂).outDim :=
  ⟨Nat.one_ne_zero⟩

@[simp, grind =]
lemma length_singleHiddenLayerZeroBias {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) : (singleHiddenLayerZeroBias W₁ b₁ w₂).length = 2 := rfl

@[simp, grind =]
lemma dims_singleHiddenLayerZeroBias {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) : (singleHiddenLayerZeroBias W₁ b₁ w₂).dims = [d, N, 1] := rfl

/-- Coordinate scalar realization of `ANN.singleHiddenLayerZeroBias`. -/
@[simp, grind =]
theorem realize_singleHiddenLayerZeroBias {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ w₂ : Fin N → ℝ) (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (singleHiddenLayerZeroBias W₁ b₁ w₂).realize a x 0 =
      ∑ k : Fin N, w₂ k * a ((W₁.mulVec x) k + b₁ k) := by
  change (singleHiddenLayer W₁ b₁ w₂ 0).realize a x 0 = _
  simp

/-- Euclidean scalar realization of `ANN.singleHiddenLayerZeroBias`. -/
@[grind =]
theorem realizeEuclidScalar_singleHiddenLayerZeroBias {d N : ℕ}
    (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar a rfl rfl x =
      ∑ k : Fin N, w₂ k * a ((W₁.mulVec x.ofLp) k + b₁ k) :=
  (realizeEuclidScalar_singleHiddenLayer W₁ b₁ w₂ 0 a x).trans (by simp)

/-- Canonical single-hidden-layer multi-output feedforward network (`ℝ^d → ℝ^N → ℝ^ℓ`) with
hidden weight matrix `W₁`, hidden bias `b₁`, readout weight matrix `W₂`, and zero outer bias,
realizing `x ↦ W₂ *ᵥ (multidimAct a (W₁ *ᵥ x + b₁))`. -/
def singleHiddenLayerMulti {d N ℓ : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ) : ANN :=
  ⟨d, ℓ, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, 0⟩)⟩

lemma singleHiddenLayerMulti_def {d N ℓ : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ) :
    singleHiddenLayerMulti W₁ b₁ W₂ =
      ⟨d, ℓ, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, 0⟩)⟩ := rfl

@[simp, grind =]
lemma inDim_singleHiddenLayerMulti {d N ℓ : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ) :
    (singleHiddenLayerMulti W₁ b₁ W₂).inDim = d := rfl

@[simp, grind =]
lemma outDim_singleHiddenLayerMulti {d N ℓ : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ) :
    (singleHiddenLayerMulti W₁ b₁ W₂).outDim = ℓ := rfl

@[simp, grind =]
lemma length_singleHiddenLayerMulti {d N ℓ : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ) :
    (singleHiddenLayerMulti W₁ b₁ W₂).length = 2 := rfl

@[simp, grind =]
lemma dims_singleHiddenLayerMulti {d N ℓ : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ) :
    (singleHiddenLayerMulti W₁ b₁ W₂).dims = [d, N, ℓ] := rfl

/-- Coordinate realization of `ANN.singleHiddenLayerMulti`. -/
@[simp, grind =]
theorem realize_singleHiddenLayerMulti {d N ℓ : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ) (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (singleHiddenLayerMulti W₁ b₁ W₂).realize a x =
      W₂.mulVec (multidimAct a (W₁.mulVec x + b₁)) := by
  ext j
  simp [singleHiddenLayerMulti, AffineLayer.eval_def]

/-- Componentwise coordinate realization of `ANN.singleHiddenLayerMulti`. -/
@[simp, grind =]
theorem realize_singleHiddenLayerMulti_apply {d N ℓ : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ) (a : ℝ → ℝ) (x : Fin d → ℝ) (j : Fin ℓ) :
    (singleHiddenLayerMulti W₁ b₁ W₂).realize a x j =
      ∑ k : Fin N, W₂ j k * a ((W₁.mulVec x) k + b₁ k) := by
  simp [realize_singleHiddenLayerMulti, Matrix.mulVec, dotProduct]

/-- Euclidean vector realization of `ANN.singleHiddenLayerMulti` when `inDim = outDim = d`. -/
@[grind =]
theorem realizeEuclidVec_singleHiddenLayerMulti {d N : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin d) (Fin N) ℝ) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (singleHiddenLayerMulti W₁ b₁ W₂).realizeEuclidVec a rfl rfl x =
      WithLp.toLp 2 (W₂.mulVec (multidimAct a (W₁.mulVec x.ofLp + b₁))) := by
  ext j
  change (singleHiddenLayerMulti W₁ b₁ W₂).realize a x.ofLp j = _
  rw [realize_singleHiddenLayerMulti]

end ANN

end SingleHiddenVariants

/-! ### Uniform Closure Calculus and Smooth Non-Polynomial Universal Approximation -/

section SmoothNonPolynomial

private def ZeroBiasSet (d : ℕ) (σ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {u | ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ),
    u = (ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl}

private lemma zero_mem_zeroBiasSet (d : ℕ) (σ : ℝ → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ ZeroBiasSet d σ :=
  ⟨0, 0, 0, 0, funext fun x ↦ by
    rw [Pi.zero_apply, ANN.realizeEuclidScalar_singleHiddenLayerZeroBias]
    simp⟩

private lemma add_mem_zeroBiasSet {d : ℕ} {σ : ℝ → ℝ} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ ZeroBiasSet d σ) (hv : v ∈ ZeroBiasSet d σ) : u + v ∈ ZeroBiasSet d σ := by
  rcases hu with ⟨N₁, W₁, b₁, w₂, rfl⟩
  rcases hv with ⟨N₂, W₁', b₁', w₂', rfl⟩
  let W : Matrix (Fin (N₁ + N₂)) (Fin d) ℝ :=
    Matrix.of fun k j ↦ Fin.addCases (fun i ↦ W₁ i j) (fun i ↦ W₁' i j) k
  refine ⟨N₁ + N₂, W, Fin.addCases b₁ b₁', Fin.addCases w₂ w₂', funext fun x ↦ ?_⟩
  change (ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl x +
      (ANN.singleHiddenLayerZeroBias W₁' b₁' w₂').realizeEuclidScalar σ rfl rfl x = _
  rw [ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
    ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
    ANN.realizeEuclidScalar_singleHiddenLayerZeroBias, Fin.sum_univ_add]
  have hl : ∀ i : Fin N₁, (W.mulVec x.ofLp) (Fin.castAdd N₂ i) = (W₁.mulVec x.ofLp) i :=
    fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
  have hr : ∀ i : Fin N₂, (W.mulVec x.ofLp) (Fin.natAdd N₁ i) = (W₁'.mulVec x.ofLp) i :=
    fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
  simp only [Fin.addCases_left, Fin.addCases_right, hl, hr]

private lemma smul_mem_zeroBiasSet {d : ℕ} {σ : ℝ → ℝ} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ ZeroBiasSet d σ) : c • u ∈ ZeroBiasSet d σ := by
  rcases hu with ⟨N, W₁, b₁, w₂, rfl⟩
  refine ⟨N, W₁, b₁, fun k ↦ c * w₂ k, funext fun x ↦ ?_⟩
  change c * (ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl x = _
  rw [ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
    ANN.realizeEuclidScalar_singleHiddenLayerZeroBias, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma ridge_mem_zeroBiasSet {d : ℕ} (σ : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ σ (@inner ℝ _ _ w x + θ)) ∈ ZeroBiasSet d σ := by
  let W₁ : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ w.ofLp j
  refine ⟨1, W₁, fun _ ↦ θ, fun _ ↦ 1, funext fun x ↦ ?_⟩
  rw [ANN.realizeEuclidScalar_singleHiddenLayerZeroBias, Fin.sum_univ_one]
  have hmul : (W₁.mulVec x.ofLp) 0 = @inner ℝ _ _ w x := by
    simp only [W₁, Matrix.mulVec, dotProduct, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hmul, one_mul]

private def InClosureOn {E : Type*} (K : Set E) (F : Set (E → ℝ)) (g : E → ℝ) : Prop :=
  ∀ δ > 0, ∃ u ∈ F, ∀ x ∈ K, |u x - g x| < δ

private lemma subset_inClosureOn {E : Type*} {K : Set E} {F : Set (E → ℝ)} {g : E → ℝ}
    (hg : g ∈ F) : InClosureOn K F g :=
  fun δ hδ ↦ ⟨g, hg, fun _ _ ↦ by simpa using hδ⟩

private lemma zero_mem_inClosureOn {E : Type*} {K : Set E} {F : Set (E → ℝ)}
    (h0 : (0 : E → ℝ) ∈ F) : InClosureOn K F 0 :=
  subset_inClosureOn h0

private lemma add_mem_inClosureOn {E : Type*} {K : Set E} {F : Set (E → ℝ)}
    (hadd : ∀ {u v}, u ∈ F → v ∈ F → u + v ∈ F) {g₁ g₂ : E → ℝ}
    (hg₁ : InClosureOn K F g₁) (hg₂ : InClosureOn K F g₂) :
    InClosureOn K F (g₁ + g₂) := fun δ hδ ↦ by
  obtain ⟨u₁, hu₁, h₁⟩ := hg₁ (δ / 2) (half_pos hδ)
  obtain ⟨u₂, hu₂, h₂⟩ := hg₂ (δ / 2) (half_pos hδ)
  refine ⟨u₁ + u₂, hadd hu₁ hu₂, fun x hx ↦ ?_⟩
  simp only [Pi.add_apply]
  calc
    |(u₁ x + u₂ x) - (g₁ x + g₂ x)| ≤ |u₁ x - g₁ x| + |u₂ x - g₂ x| := by
      simpa [add_sub_add_comm] using abs_add_le (u₁ x - g₁ x) (u₂ x - g₂ x)
    _ < δ / 2 + δ / 2 := add_lt_add (h₁ x hx) (h₂ x hx)
    _ = δ := add_halves δ

private lemma smul_mem_inClosureOn {E : Type*} {K : Set E} {F : Set (E → ℝ)}
    (h0 : (0 : E → ℝ) ∈ F) (hsmul : ∀ (c : ℝ) {u}, u ∈ F → c • u ∈ F)
    (c : ℝ) {g : E → ℝ} (hg : InClosureOn K F g) :
    InClosureOn K F (c • g) := fun δ hδ ↦ by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using zero_mem_inClosureOn (K := K) h0 δ hδ
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨u, hu, h⟩ := hg (δ / |c|) (div_pos hδ hc_pos)
    refine ⟨c • u, hsmul c hu, fun x hx ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    exact (mul_lt_mul_of_pos_left (h x hx) hc_pos).trans_eq (mul_div_cancel₀ δ hc_pos.ne')

private lemma inClosureOn_of_tendsto_uniform {E : Type*} {K : Set E} {F : Set (E → ℝ)}
    {g : ℕ → E → ℝ} {g_lim : E → ℝ} (hg : ∀ n, InClosureOn K F (g n))
    (hlim : ∀ η > 0, ∃ n, ∀ x ∈ K, |g n x - g_lim x| < η) :
    InClosureOn K F g_lim := fun δ hδ ↦ by
  obtain ⟨n, hn⟩ := hlim (δ / 2) (half_pos hδ)
  obtain ⟨u, hu, hu_n⟩ := hg n (δ / 2) (half_pos hδ)
  refine ⟨u, hu, fun x hx ↦ ?_⟩
  calc
    |u x - g_lim x| ≤ |u x - g n x| + |g n x - g_lim x| := by
      simpa [sub_add_sub_cancel] using abs_add_le (u x - g n x) (g n x - g_lim x)
    _ < δ / 2 + δ / 2 := add_lt_add (hu_n x hx) (hn x hx)
    _ = δ := add_halves δ

private lemma inner_single_one_eq {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ _ _ (EuclideanSpace.single i (1 : ℝ)) x = x.ofLp i := by
  simp [EuclideanSpace.inner_single_left]

private lemma contDiff_iteratedDeriv_infty :
    ∀ (k : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (iteratedDeriv k g)
  | 0, g, hg => by simpa [iteratedDeriv_zero] using hg
  | k + 1, g, hg => by
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_infty k (contDiff_infty_iff_deriv.mp hg).2

private lemma deriv_inClosureOn_of_smooth {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ F)
    (hadd : ∀ {u v}, u ∈ F → v ∈ F → u + v ∈ F)
    (hsmul : ∀ (c : ℝ) {u}, u ∈ F → c • u ∈ F)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {k : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → ℝ} (hP : ContinuousOn P K)
    (i : Fin d) (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (h_all : ∀ t : ℝ, InClosureOn K F (fun x ↦
      P x * iteratedDeriv k g (@inner ℝ _ _ (w + t • EuclideanSpace.single i 1) x + θ))) :
    InClosureOn K F (fun x ↦
      P x * x.ofLp i * iteratedDeriv (k + 1) g (@inner ℝ _ _ w x + θ)) := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact fun δ hδ ↦ ⟨0, h0, fun _ hx ↦ False.elim hx⟩
  · have hP_bdd : ∃ B_P ≥ 0, ∀ x ∈ K, |P x| ≤ B_P := by
      obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hP.norm).isBounded.subset_closedBall 0
      refine ⟨max B 0, le_max_right _ _, fun x hx ↦ ?_⟩
      have hxB := hB ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at hxB
      exact hxB.trans (le_max_left _ _)
    obtain ⟨B_P, hBP_nonneg, hBP⟩ := hP_bdd
    have ha_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    have hu_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ @inner ℝ _ _ w x + θ) :=
      (continuous_const.inner (𝕜 := ℝ) continuous_id).add continuous_const
    obtain ⟨Ba0, hBa0⟩ := (hK.image ha_cont.norm).isBounded.subset_closedBall 0
    obtain ⟨Bu0, hBu0⟩ := (hK.image hu_cont.norm).isBounded.subset_closedBall 0
    let B_a := max Ba0 0
    let B_u := max Bu0 0
    have hBa : ∀ x ∈ K, |x.ofLp i| ≤ B_a := fun x hx ↦ by
      have hxB := hBa0 ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at hxB
      exact hxB.trans (le_max_left _ _)
    have hBu : ∀ x ∈ K, |@inner ℝ _ _ w x + θ| ≤ B_u := fun x hx ↦ by
      have hxB := hBu0 ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at hxB
      exact hxB.trans (le_max_left _ _)
    let R := B_u + B_a + 1
    have hg2_cont : Continuous (iteratedDeriv (k + 2) g) :=
      (contDiff_iteratedDeriv_infty (k + 2) hg).continuous
    obtain ⟨M0, hM0⟩ :=
      (isCompact_Icc.image hg2_cont.norm).isBounded.subset_closedBall (0 : ℝ)
    let M₂ := max M0 0
    have hM2_nonneg : 0 ≤ M₂ := le_max_right _ _
    have hM2 : ∀ z ∈ Set.Icc (-R) R, |iteratedDeriv (k + 2) g z| ≤ M₂ := fun z hz ↦ by
      have hzB := hM0 ⟨z, hz, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at hzB
      exact hzB.trans (le_max_left _ _)
    have hlip : ∀ z₁ ∈ Set.Icc (-R) R, ∀ z₂ ∈ Set.Icc (-R) R,
        |iteratedDeriv (k + 1) g z₁ - iteratedDeriv (k + 1) g z₂| ≤ M₂ * |z₁ - z₂| := by
      intro z₁ hz₁ z₂ hz₂
      have hdiff1 : Differentiable ℝ (iteratedDeriv (k + 1) g) :=
        (contDiff_iteratedDeriv_infty (k + 1) hg).differentiable (by simp)
      have hderiv1 : ∀ z ∈ Set.Icc (-R) R,
          HasDerivWithinAt (iteratedDeriv (k + 1) g) (iteratedDeriv (k + 2) g z)
            (Set.Icc (-R) R) z := fun z _ ↦ by
        have hd := (hdiff1 z).hasDerivAt.hasDerivWithinAt (s := Set.Icc (-R) R)
        rwa [← iteratedDeriv_succ] at hd
      simpa [Real.norm_eq_abs] using
        (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv1
          (fun z hz ↦ by simpa [Real.norm_eq_abs] using hM2 z hz) hz₂ hz₁
    let φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      P x * iteratedDeriv k g (@inner ℝ _ _ (w + t • EuclideanSpace.single i 1) x + θ)
    have hdq_mem : ∀ n : ℕ, InClosureOn K F
        (fun x ↦ (φ (1 / ((n : ℝ) + 1)) x - φ 0 x) / (1 / ((n : ℝ) + 1))) := fun n ↦ by
      let h : ℝ := 1 / ((n : ℝ) + 1)
      have h_eq : (fun x ↦ (φ h x - φ 0 x) / h) = h⁻¹ • φ h + (-h⁻¹) • φ 0 := by
        ext x; simp [div_eq_inv_mul]; ring
      rw [h_eq]
      exact add_mem_inClosureOn hadd (smul_mem_inClosureOn h0 hsmul h⁻¹ (h_all h))
        (smul_mem_inClosureOn h0 hsmul (-h⁻¹) (h_all 0))
    refine inClosureOn_of_tendsto_uniform hdq_mem fun η hη ↦ ?_
    let C := B_P * B_a ^ 2 * M₂ + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (C / η)
    refine ⟨n, fun x hx ↦ ?_⟩
    let h : ℝ := 1 / ((n : ℝ) + 1)
    have hh_pos : 0 < h := by dsimp [h]; positivity
    have hh_le_one : h ≤ 1 := by
      dsimp [h]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    let u₀ := @inner ℝ _ _ w x + θ
    let a₀ := x.ofLp i
    have harg : ∀ t : ℝ, @inner ℝ _ _ (w + t • EuclideanSpace.single i 1) x + θ = u₀ + t * a₀ :=
      fun t ↦ by
        simp only [u₀, a₀, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          inner_single_one_eq]
        ring
    let ψ : ℝ → ℝ := fun t ↦ iteratedDeriv k g (u₀ + t * a₀)
    have hψ_diff : Differentiable ℝ ψ := fun t ↦
      ((contDiff_iteratedDeriv_infty k hg).differentiable (by simp) _).comp t
        ((differentiable_id.mul_const a₀).const_add u₀ t)
    have hψ_deriv : ∀ t : ℝ, deriv ψ t = a₀ * iteratedDeriv (k + 1) g (u₀ + t * a₀) := fun t ↦ by
      have hd1 : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g (u₀ + t * a₀))
          (u₀ + t * a₀) := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_infty k hg).differentiable (by simp) _).hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ u₀ + s * a₀) a₀ t := by
        simpa using ((hasDerivAt_id t).mul_const a₀).const_add u₀
      exact (hd1.comp t hd2).deriv.trans (mul_comm _ _)
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ :=
      exists_deriv_eq_slope ψ hh_pos hψ_diff.continuous.continuousOn hψ_diff.differentiableOn
    have hξ_abs : |ξ| ≤ h := by
      rw [abs_of_pos hξ_mem.1]
      exact hξ_mem.2.le
    have hmem_Icc : ∀ s : ℝ, |s| ≤ 1 → u₀ + s * a₀ ∈ Set.Icc (-R) R := fun s hs ↦ by
      have h1 : |u₀ + s * a₀| ≤ R := by
        calc
          |u₀ + s * a₀| ≤ |u₀| + |s * a₀| := abs_add_le _ _
          _ = |u₀| + |s| * |a₀| := by rw [abs_mul]
          _ ≤ B_u + 1 * B_a := add_le_add (hBu x hx)
              (mul_le_mul hs (hBa x hx) (abs_nonneg _) zero_le_one)
          _ ≤ R := by dsimp [R]; linarith
      exact abs_le.mp h1
    have h_quot_eq : (φ h x - φ 0 x) / h = P x * (a₀ * iteratedDeriv (k + 1) g (u₀ + ξ * a₀)) := by
      have h1 : φ h x - φ 0 x = P x * (ψ h - ψ 0) := by
        dsimp [φ, ψ]; rw [harg h, harg 0]; ring
      rw [h1, mul_div_assoc, show (ψ h - ψ 0) / h = (ψ h - ψ 0) / (h - 0) by ring,
        ← hξ_slope, hψ_deriv ξ]
    rw [h_quot_eq]
    have hdiff_bound :
        |P x * (a₀ * iteratedDeriv (k + 1) g (u₀ + ξ * a₀)) -
          P x * a₀ * iteratedDeriv (k + 1) g u₀| ≤ B_P * B_a ^ 2 * M₂ * h := by
      have hfactor :
          P x * (a₀ * iteratedDeriv (k + 1) g (u₀ + ξ * a₀)) -
            P x * a₀ * iteratedDeriv (k + 1) g u₀ =
          P x * a₀ * (iteratedDeriv (k + 1) g (u₀ + ξ * a₀) - iteratedDeriv (k + 1) g u₀) := by
        ring
      rw [hfactor, abs_mul, abs_mul]
      have hlip_ξ : |iteratedDeriv (k + 1) g (u₀ + ξ * a₀) - iteratedDeriv (k + 1) g u₀| ≤
          M₂ * (h * B_a) := by
        have h1 := hlip (u₀ + ξ * a₀) (hmem_Icc ξ (hξ_abs.trans hh_le_one))
          u₀ (by simpa using hmem_Icc 0 (by norm_num))
        have h2 : |u₀ + ξ * a₀ - u₀| ≤ h * B_a := by
          rw [add_sub_cancel_left, abs_mul]
          exact mul_le_mul hξ_abs (hBa x hx) (abs_nonneg _) hh_pos.le
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hM2_nonneg)
      calc
        |P x| * |a₀| * |iteratedDeriv (k + 1) g (u₀ + ξ * a₀) - iteratedDeriv (k + 1) g u₀|
        _ ≤ B_P * B_a * (M₂ * (h * B_a)) :=
          mul_le_mul (mul_le_mul (hBP x hx) (hBa x hx) (abs_nonneg _) hBP_nonneg)
            hlip_ξ (abs_nonneg _) (by positivity)
        _ = B_P * B_a ^ 2 * M₂ * h := by ring
    have hCh_lt : C * h < η := by
      dsimp [h]
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      have hn' : C < (n : ℝ) * η := (div_lt_iff₀ hη).mp hn
      nlinarith
    calc
      |P x * (a₀ * iteratedDeriv (k + 1) g (u₀ + ξ * a₀)) -
        P x * a₀ * iteratedDeriv (k + 1) g u₀|
      _ ≤ B_P * B_a ^ 2 * M₂ * h := hdiff_bound
      _ ≤ C * h := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hh_pos.le
      _ < η := hCh_lt

private lemma monomial_mul_iteratedDeriv_mem_inClosureOn {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ F)
    (hadd : ∀ {u v}, u ∈ F → v ∈ F → u + v ∈ F)
    (hsmul : ∀ (c : ℝ) {u}, u ∈ F → c • u ∈ F)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hridge : ∀ (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ),
      InClosureOn K F (fun x ↦ g (@inner ℝ _ _ w x + θ))) :
    ∀ (n : ℕ) (α : Fin d → ℕ), (∑ j : Fin d, α j) = n →
      ∀ (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ),
        InClosureOn K F (fun x ↦
          (∏ j : Fin d, (x.ofLp j) ^ (α j)) * iteratedDeriv n g (@inner ℝ _ _ w x + θ))
  | 0, α, hα, w, θ => by
    have hα0 : ∀ j : Fin d, α j = 0 := fun j ↦
      Finset.sum_eq_zero_iff.mp hα j (Finset.mem_univ j)
    simpa [hα0, iteratedDeriv_zero] using hridge w θ
  | m + 1, α, hα, w, θ => by
    have hpos : 0 < ∑ j : Fin d, α j := by omega
    obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp hpos
    let β : Fin d → ℕ := Function.update α i (α i - 1)
    have hβ_sum : (∑ j : Fin d, β j) = m := by
      have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      have hsplit' := Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
      have herase : ∑ j ∈ Finset.univ.erase i, β j = ∑ j ∈ Finset.univ.erase i, α j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [herase] at hsplit'
      dsimp only [β] at hsplit' ⊢
      simp only [Function.update_self] at hsplit'
      omega
    have hα_upd : α = Function.update β i (β i + 1) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [β]; omega
      · simp [β, hj]
    have hP_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ j : Fin d, (x.ofLp j) ^ (β j)) K := by
      refine Continuous.continuousOn ?_
      fun_prop
    have ih := fun t : ℝ ↦ monomial_mul_iteratedDeriv_mem_inClosureOn hK h0 hadd hsmul hg hridge
      m β hβ_sum (w + t • EuclideanSpace.single i 1) θ
    have hstep := deriv_inClosureOn_of_smooth hK h0 hadd hsmul hg hP_cont i w θ ih
    have hprod_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∏ j : Fin d, (x.ofLp j) ^ (α j)) * iteratedDeriv (m + 1) g (@inner ℝ _ _ w x + θ)) =
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (∏ j : Fin d, (x.ofLp j) ^ (β j)) * x.ofLp i *
            iteratedDeriv (m + 1) g (@inner ℝ _ _ w x + θ)) := by
      ext x
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have herase : ∏ j ∈ Finset.univ.erase i, (x.ofLp j) ^ (α j) =
          ∏ j ∈ Finset.univ.erase i, (x.ofLp j) ^ (β j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [hα_upd, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hi_eq : (x.ofLp i) ^ (α i) = (x.ofLp i) ^ (β i) * x.ofLp i := by
        rw [hα_upd, Function.update_self, pow_succ]
      rw [herase, hi_eq]
      ring
    rwa [hprod_eq]

private noncomputable def monomialGen {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (α : Fin d → ℕ) : C(K, ℝ) :=
  ⟨fun x ↦ ∏ j : Fin d, (x.val.ofLp j) ^ (α j), by fun_prop⟩

private lemma exists_approx_compact_of_monomial_inClosureOn {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ F)
    (hadd : ∀ {u v}, u ∈ F → v ∈ F → u + v ∈ F)
    (hsmul : ∀ (c : ℝ) {u}, u ∈ F → c • u ∈ F)
    (hmon : ∀ α : Fin d → ℕ, InClosureOn K F (fun x ↦ ∏ j : Fin d, (x.ofLp j) ^ (α j)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ F, ∀ x ∈ K, |u x - f x| < ε := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, h0, fun _ hx ↦ False.elim hx⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let G : Set C(K, ℝ) := {g | ∃ α : Fin d → ℕ, g = monomialGen K α}
    have hone : (1 : C(K, ℝ)) ∈ Submodule.span ℝ G :=
      Submodule.subset_span ⟨0, by ext x; simp [monomialGen]⟩
    have hmul : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ ∈ Submodule.span ℝ G := by
      rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
      have hprod : monomialGen K α * monomialGen K β = monomialGen K (α + β) := by
        ext x; simp [monomialGen, ← Finset.prod_mul_distrib, pow_add]
      rw [hprod]; exact Submodule.subset_span ⟨α + β, rfl⟩
    have hsep : ∀ x y : K, x ≠ y → ∃ g ∈ Submodule.span ℝ G, g x ≠ g y := fun x y hxy ↦ by
      have hex : ∃ i : Fin d, x.val i ≠ y.val i := by
        by_contra! hall; exact Subtype.coe_ne_coe.mpr hxy (PiLp.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      let α : Fin d → ℕ := fun i ↦ if i = i₀ then 1 else 0
      refine ⟨monomialGen K α, Submodule.subset_span ⟨α, rfl⟩, ?_⟩
      have heval : ∀ z : K, monomialGen K α z = z.val i₀ := fun z ↦ by
        simp only [monomialGen, ContinuousMap.coe_mk, α]
        rw [Finset.prod_eq_single i₀]
        · simp
        · intro i _ hi; simp [hi]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
      rwa [heval x, heval y]
    let A : Subalgebra ℝ C(K, ℝ) :=
      (Submodule.span ℝ G).toSubalgebra hone fun _ _ ha hb ↦ by
        induction ha using Submodule.span_induction with
        | mem g₁ hg₁ =>
          induction hb using Submodule.span_induction with
          | mem g₂ hg₂ => exact hmul g₁ hg₁ g₂ hg₂
          | zero => simp
          | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
          | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
        | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
    have hA_sep : A.SeparatesPoints := fun x y hxy ↦ by
      obtain ⟨g, hg, hne⟩ := hsep x y hxy
      exact ⟨g, ⟨g, hg, rfl⟩, hne⟩
    let extK : C(K, ℝ) → EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ Function.extend Subtype.val q 0
    have hextK : ∀ (q : C(K, ℝ)) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K),
        extK q x = q ⟨x, hx⟩ := fun q x hx ↦
      Subtype.val_injective.extend_apply q 0 ⟨x, hx⟩
    have hspan : ∀ p ∈ Submodule.span ℝ G, InClosureOn K F (extK p) := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem g hg =>
        rcases hg with ⟨α, rfl⟩
        intro δ hδ
        obtain ⟨u, hu, h⟩ := hmon α δ hδ
        refine ⟨u, hu, fun x hx ↦ ?_⟩
        rw [hextK _ x hx]
        exact h x hx
      | zero =>
        intro δ hδ
        refine ⟨0, h0, fun x hx ↦ ?_⟩
        rw [hextK _ x hx]
        simp [hδ]
      | add p q _ _ ih₁ ih₂ =>
        intro δ hδ
        obtain ⟨u₁, hu₁, h₁⟩ := ih₁ (δ / 2) (half_pos hδ)
        obtain ⟨u₂, hu₂, h₂⟩ := ih₂ (δ / 2) (half_pos hδ)
        refine ⟨u₁ + u₂, hadd hu₁ hu₂, fun x hx ↦ ?_⟩
        have h₁' := h₁ x hx
        have h₂' := h₂ x hx
        rw [hextK _ x hx] at h₁' h₂' ⊢
        simp only [Pi.add_apply, add_apply]
        calc
          |(u₁ x + u₂ x) - (p ⟨x, hx⟩ + q ⟨x, hx⟩)| ≤
              |u₁ x - p ⟨x, hx⟩| + |u₂ x - q ⟨x, hx⟩| := by
            simpa [add_sub_add_comm] using abs_add_le (u₁ x - p ⟨x, hx⟩) (u₂ x - q ⟨x, hx⟩)
          _ < δ / 2 + δ / 2 := add_lt_add h₁' h₂'
          _ = δ := add_halves δ
      | smul c p _ ih =>
        intro δ hδ
        rcases eq_or_ne c 0 with rfl | hc
        · refine ⟨0, h0, fun x hx ↦ ?_⟩
          rw [hextK _ x hx]
          simp [hδ]
        · have hc_pos : 0 < |c| := abs_pos.mpr hc
          obtain ⟨u, hu, h⟩ := ih (δ / |c|) (div_pos hδ hc_pos)
          refine ⟨c • u, hsmul c hu, fun x hx ↦ ?_⟩
          have h' := h x hx
          rw [hextK _ x hx] at h' ⊢
          simp only [Pi.smul_apply, smul_eq_mul, smul_apply]
          rw [← mul_sub, abs_mul]
          exact (mul_lt_mul_of_pos_left h' hc_pos).trans_eq (mul_div_cancel₀ δ hc_pos.ne')
    let fK : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨⟨p, hp⟩, hpf⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA_sep fK
        (ε / 2) (half_pos hε)
    obtain ⟨u, hu, hnet⟩ := hspan p hp (ε / 2) (half_pos hε)
    refine ⟨u, hu, fun x hx ↦ ?_⟩
    have hnet' : |u x - p ⟨x, hx⟩| < ε / 2 := by simpa [hextK p x hx] using hnet x hx
    have hp_pt : |p ⟨x, hx⟩ - f x| < ε / 2 := by
      have hle := ContinuousMap.norm_coe_le_norm (p - fK) ⟨x, hx⟩
      rw [sub_apply, Real.norm_eq_abs] at hle
      exact lt_of_le_of_lt hle hpf
    calc
      |u x - f x| ≤ |u x - p ⟨x, hx⟩| + |p ⟨x, hx⟩ - f x| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u x - p ⟨x, hx⟩) (p ⟨x, hx⟩ - f x)
      _ < ε / 2 + ε / 2 := add_lt_add hnet' hp_pt
      _ = ε := add_halves ε

/-- **Smooth Non-Polynomial Universal Approximation Theorem**: if `σ : ℝ → ℝ` is infinitely
differentiable (`ContDiff ℝ ∞ σ`) and is not a polynomial function (`¬ IsPolynomialFun σ`), then
on every compact set `K ⊆ EuclideanSpace ℝ (Fin d)`, every continuous function
`f : EuclideanSpace ℝ (Fin d) → ℝ` on `K` can be uniformly approximated within any `ε > 0` by a
zero-outer-bias single-hidden-layer network `ANN.singleHiddenLayerZeroBias`. -/
theorem exists_singleHiddenLayerZeroBias_smooth_approx_compact {d : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hnotpoly : ¬ IsPolynomialFun σ)
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ),
      ∀ x ∈ K,
        |(ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl x - f x| < ε := by
  let F := ZeroBiasSet d σ
  have h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ F := zero_mem_zeroBiasSet d σ
  have hadd : ∀ {u v}, u ∈ F → v ∈ F → u + v ∈ F := add_mem_zeroBiasSet
  have hsmul : ∀ (c : ℝ) {u}, u ∈ F → c • u ∈ F := smul_mem_zeroBiasSet
  have hridge : ∀ (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ),
      InClosureOn K F (fun x ↦ σ (@inner ℝ _ _ w x + θ)) := fun w θ ↦
    subset_inClosureOn (ridge_mem_zeroBiasSet σ w θ)
  have hmon : ∀ α : Fin d → ℕ, InClosureOn K F (fun x ↦ ∏ j : Fin d, (x.ofLp j) ^ (α j)) := by
    intro α
    let m := ∑ j : Fin d, α j
    have hex : ∃ θ_m : ℝ, iteratedDeriv m σ θ_m ≠ 0 := by
      by_contra! hall
      exact hnotpoly (isPolynomialFun_of_iteratedDeriv_eq_zero hσ hall)
    obtain ⟨θ_m, hθ_m⟩ := hex
    have hm := monomial_mul_iteratedDeriv_mem_inClosureOn hK h0 hadd hsmul hσ hridge m α rfl 0 θ_m
    have hsm := smul_mem_inClosureOn h0 hsmul (iteratedDeriv m σ θ_m)⁻¹ hm
    have heq : (iteratedDeriv m σ θ_m)⁻¹ • (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∏ j : Fin d, (x.ofLp j) ^ (α j)) *
          iteratedDeriv m σ (@inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin d)) x + θ_m)) =
        fun x ↦ ∏ j : Fin d, (x.ofLp j) ^ (α j) := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, inner_zero_left, zero_add]
      rw [mul_left_comm, inv_mul_cancel₀ hθ_m, mul_one]
    rwa [heq] at hsm
  obtain ⟨_, ⟨N, W₁, b₁, w₂, rfl⟩, happrox⟩ :=
    exists_approx_compact_of_monomial_inClosureOn hK h0 hadd hsmul hmon hf hε
  exact ⟨N, W₁, b₁, w₂, happrox⟩

end SmoothNonPolynomial

/-! ### Continuous Non-Polynomial Universal Approximation (Pinkus 1999, Theorem 3.1) -/

section ContinuousNonPolynomial

private noncomputable def stdBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private noncomputable def mollify (n : ℕ) (σ : ℝ → ℝ) : ℝ → ℝ :=
  ((stdBump n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] σ

private lemma contDiff_mollify (n : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    ContDiff ℝ ∞ (mollify n σ) :=
  (stdBump n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (stdBump n).contDiff_normed hσ.locallyIntegrable

private lemma tendsto_mollify {σ : ℝ → ℝ} (hσ : Continuous σ) (x : ℝ) :
    Filter.Tendsto (fun n ↦ mollify n σ x) Filter.atTop (𝓝 (σ x)) := by
  have hrOut : Filter.Tendsto (fun n ↦ (stdBump n).rOut) Filter.atTop (𝓝 0) := by
    simpa [stdBump, one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ContDiffBump.convolution_tendsto_right_of_continuous hrOut hσ x

private lemma mollify_eq_intervalIntegral (n : ℕ) (σ : ℝ → ℝ) (y : ℝ) :
    mollify n σ y = ∫ t in (-1 : ℝ)..1, ((stdBump n).normed volume t) * σ (y - t) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  have hsupp : t ∉ Function.support ((stdBump n).normed volume) := by
    rw [(stdBump n).support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have hrOut : (stdBump n).rOut ≤ 1 := by
      dsimp [stdBump]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    intro hlt
    have habs : |t| < 1 := hlt.trans_le hrOut
    have hmem : t ∈ Set.Ioc (-1 : ℝ) 1 := ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
    exact ht hmem
  rw [Function.notMem_support.mp hsupp, zero_mul]

private lemma exists_riemann_approx_mollify (n : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    {R δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (t c : Fin K → ℝ),
      ∀ y ∈ Set.Icc (-R) R, |(∑ k : Fin K, c k * σ (y - t k)) - mollify n σ y| < δ := by
  let ψ := (stdBump n).normed volume
  have hψ_cont : Continuous ψ := ((stdBump n).contDiff_normed (n := (⊤ : ℕ∞))).continuous
  let G : ℝ × ℝ → ℝ := fun p ↦ ψ p.2 * σ (p.1 - p.2)
  have hG_cont : Continuous G := by dsimp [G]; fun_prop
  have huc : UniformContinuousOn G (Set.Icc (-R) R ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont.continuousOn
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / 4) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / η)
  have hK_pos : 0 < K := Nat.cast_pos.mp ((div_pos (by norm_num) hη).trans hK)
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let h : ℝ := 2 / (K : ℝ)
  have hh_pos : 0 < h := div_pos (by norm_num) hK_real
  have hh_lt : h < η :=
    (div_lt_iff₀ hK_real).mpr ((div_lt_iff₀ hη).mp hK |>.trans_eq (mul_comm (K : ℝ) η))
  let node : ℕ → ℝ := fun k ↦ -1 + (k : ℝ) * h
  have hKh : (K : ℝ) * h = 2 := mul_div_cancel₀ 2 hK_real.ne'
  have hnode_mem : ∀ k ≤ K, node k ∈ Set.Icc (-1 : ℝ) 1 := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
    exact ⟨by dsimp [node]; nlinarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [node]; nlinarith⟩
  refine ⟨K, fun k ↦ node k, fun k ↦ h * ψ (node k), fun y hy ↦ ?_⟩
  rw [mollify_eq_intervalIntegral]
  have hsplit : (∫ t in (-1 : ℝ)..1, G (y, t)) =
      ∑ k ∈ Finset.range K, ∫ t in (node k)..(node (k + 1)), G (y, t) := by
    have h0 : node 0 = -1 := by simp [node]
    have hK_eq : node K = 1 := by dsimp [node]; linarith
    rw [← h0, ← hK_eq]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hG_cont.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ ↦ Set.mem_univ _) |>.intervalIntegrable _ _)).symm
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (h * ψ (node k)) * σ (y - node k)) K, hsplit]
  have hdiff :
      (∑ k ∈ Finset.range K, (h * ψ (node k)) * σ (y - node k)) -
        (∑ k ∈ Finset.range K, ∫ t in (node k)..(node (k + 1)), G (y, t)) =
      ∑ k ∈ Finset.range K, ∫ t in (node k)..(node (k + 1)), (G (y, node k) - G (y, t)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstep : node (k + 1) - node k = h := by dsimp [node]; push_cast; ring
    have hint_const : (∫ _t in (node k)..(node (k + 1)), G (y, node k)) =
        (h * ψ (node k)) * σ (y - node k) := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
      dsimp [G]; ring
    have hint_sub :
        (∫ _t in (node k)..(node (k + 1)), G (y, node k)) -
          (∫ t in (node k)..(node (k + 1)), G (y, t)) =
        ∫ t in (node k)..(node (k + 1)), (G (y, node k) - G (y, t)) :=
      (intervalIntegral.integral_sub intervalIntegrable_const
        ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
    rw [← hint_const, hint_sub]
  rw [hdiff]
  have hterm : ∀ k ∈ Finset.range K,
      |∫ t in (node k)..(node (k + 1)), (G (y, node k) - G (y, t))| ≤ (δ / 4) * h := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hle : node k ≤ node (k + 1) := by dsimp [node]; push_cast; linarith
    have hstep : node (k + 1) - node k = h := by dsimp [node]; push_cast; ring
    have hbound : ∀ t ∈ Set.uIoc (node k) (node (k + 1)),
        ‖G (y, node k) - G (y, t)‖ ≤ δ / 4 := fun t ht ↦ by
      rw [Set.uIoc_of_le hle] at ht
      have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨(hnode_mem k hk.le).1.trans ht.1.le, ht.2.trans (hnode_mem (k + 1) hk).2⟩
      have hdist : dist (y, node k) (y, t) < η := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        exact max_lt hη (lt_of_le_of_lt (by linarith [ht.2, hstep]) hh_lt)
      rw [Real.norm_eq_abs]
      exact (hmod (y, node k) ⟨hy, hnode_mem k hk.le⟩ (y, t) ⟨hy, ht_mem⟩ hdist).le
    simpa [Real.norm_eq_abs, hstep, abs_of_pos hh_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc
    |∑ k ∈ Finset.range K, ∫ t in (node k)..(node (k + 1)), (G (y, node k) - G (y, t))|
    _ ≤ ∑ k ∈ Finset.range K, |∫ t in (node k)..(node (k + 1)), (G (y, node k) - G (y, t))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range K, (δ / 4) * h := Finset.sum_le_sum hterm
    _ = (K : ℝ) * ((δ / 4) * h) := by simp
    _ = δ / 2 := by
      have : (K : ℝ) * ((δ / 4) * h) = (δ / 4) * ((K : ℝ) * h) := by ring
      rw [this, hKh]; ring
    _ < δ := half_lt_self hδ

private lemma exists_mollify_iteratedDeriv_ne_zero {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hnotpoly : ¬ IsPolynomialFun σ) (m : ℕ) :
    ∃ (n : ℕ) (θ_m : ℝ), iteratedDeriv m (mollify n σ) θ_m ≠ 0 := by
  by_contra! hall
  have hpoly_n : ∀ n : ℕ, ∃ p : Polynomial ℝ,
      p.natDegree ≤ m ∧ ∀ x : ℝ, p.eval x = mollify n σ x := fun n ↦
    exists_polynomial_natDegree_le_of_iteratedDeriv_eq_zero (contDiff_mollify n hσ) (hall n)
  choose p hp_deg hp_eq using hpoly_n
  let s : Finset ℕ := Finset.range (m + 1)
  let v : ℕ → ℝ := Nat.cast
  have hvs : Set.InjOn v s := Nat.cast_injective.injOn
  let P : Polynomial ℝ := Lagrange.interpolate s v (fun k ↦ σ (v k))
  have hlim : ∀ x : ℝ, Filter.Tendsto (fun n ↦ (p n).eval x) Filter.atTop (𝓝 (P.eval x)) := by
    intro x
    have hp_interp : ∀ n : ℕ, (p n).eval x =
        ∑ k ∈ s, mollify n σ (v k) * (Lagrange.basis s v k).eval x := fun n ↦ by
      have hdeg_lt : (p n).degree < s.card := by
        rw [Finset.card_range]
        refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hp_deg n))
      rw [Lagrange.eq_interpolate hvs hdeg_lt, Lagrange.interpolate_apply,
        Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, hp_eq n (v k)]
    simp_rw [hp_interp]
    dsimp only [P]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    have hsum_tendsto : ∀ u : Finset ℕ, Filter.Tendsto
        (fun n ↦ ∑ k ∈ u, mollify n σ (v k) * (Lagrange.basis s v k).eval x) Filter.atTop
        (𝓝 (∑ i ∈ u, (Polynomial.C (σ (v i)) * Lagrange.basis s v i).eval x)) := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        refine Filter.Tendsto.add ?_ ih
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        exact (tendsto_mollify hσ (v a)).mul tendsto_const_nhds
    exact hsum_tendsto s
  refine hnotpoly ⟨P, fun x ↦ ?_⟩
  have hlim' : Filter.Tendsto (fun n ↦ (p n).eval x) Filter.atTop (𝓝 (σ x)) := by
    simpa [hp_eq] using tendsto_mollify hσ x
  exact tendsto_nhds_unique (hlim x) hlim'

/-- **Pinkus (1999) / Leshno--Lin--Pinkus--Schocken (1993) Universal Approximation Theorem
(Zero Outer Bias)**: for any continuous non-polynomial activation `σ : ℝ → ℝ` (`Continuous σ`,
`¬ IsPolynomialFun σ`), any compact set `K ⊆ EuclideanSpace ℝ (Fin d)`, any continuous function
`f : EuclideanSpace ℝ (Fin d) → ℝ` on `K`, and any `ε > 0`, there exist `N : ℕ`,
`W₁ : Matrix (Fin N) (Fin d) ℝ`, and `b₁ w₂ : Fin N → ℝ` such that
`|(ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl x - f x| < ε`
for all `x ∈ K`. -/
theorem exists_singleHiddenLayerZeroBias_approx_compact_of_not_polynomial {d : ℕ}
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ IsPolynomialFun σ)
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ),
      ∀ x ∈ K,
        |(ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl x - f x| < ε := by
  let F := ZeroBiasSet d σ
  have h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ F := zero_mem_zeroBiasSet d σ
  have hadd : ∀ {u v}, u ∈ F → v ∈ F → u + v ∈ F := add_mem_zeroBiasSet
  have hsmul : ∀ (c : ℝ) {u}, u ∈ F → c • u ∈ F := smul_mem_zeroBiasSet
  have hmoll_ridge : ∀ (n : ℕ) (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ),
      InClosureOn K F (fun x ↦ mollify n σ (@inner ℝ _ _ w x + θ)) := by
    intro n w θ δ hδ
    have hu_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ @inner ℝ _ _ w z + θ) :=
      (continuous_const.inner (𝕜 := ℝ) continuous_id).add continuous_const
    obtain ⟨M0, hM0⟩ := (hK.image hu_cont.norm).isBounded.subset_closedBall (0 : ℝ)
    let R := max M0 1
    have hmem_Icc : ∀ x ∈ K, @inner ℝ _ _ w x + θ ∈ Set.Icc (-R) R := fun x hx ↦ by
      have hxB := hM0 ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at hxB
      exact abs_le.mp (hxB.trans (le_max_left _ _))
    obtain ⟨K_r, t_r, c_r, hriem⟩ := exists_riemann_approx_mollify n hσ hδ
    let W₁ : Matrix (Fin K_r) (Fin d) ℝ := Matrix.of fun _ j ↦ w.ofLp j
    let b₁ : Fin K_r → ℝ := fun k ↦ θ - t_r k
    refine ⟨(ANN.singleHiddenLayerZeroBias W₁ b₁ c_r).realizeEuclidScalar σ rfl rfl,
      ⟨K_r, W₁, b₁, c_r, rfl⟩, fun x hx ↦ ?_⟩
    have heval : (ANN.singleHiddenLayerZeroBias W₁ b₁ c_r).realizeEuclidScalar σ rfl rfl x =
        ∑ k : Fin K_r, c_r k * σ ((@inner ℝ _ _ w x + θ) - t_r k) := by
      rw [ANN.realizeEuclidScalar_singleHiddenLayerZeroBias]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : (W₁.mulVec x.ofLp) k = @inner ℝ _ _ w x := by
        simp only [W₁, Matrix.mulVec, dotProduct, Matrix.of_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hmul]
      congr 2
      dsimp [b₁]
      ring
    calc
      |(ANN.singleHiddenLayerZeroBias W₁ b₁ c_r).realizeEuclidScalar σ rfl rfl x -
        mollify n σ (@inner ℝ _ _ w x + θ)|
      _ = |∑ k : Fin K_r, c_r k * σ ((@inner ℝ _ _ w x + θ) - t_r k) -
          mollify n σ (@inner ℝ _ _ w x + θ)| := by rw [heval]
      _ < δ := hriem (@inner ℝ _ _ w x + θ) (hmem_Icc x hx)
  have hmon : ∀ α : Fin d → ℕ, InClosureOn K F (fun x ↦ ∏ j : Fin d, (x.ofLp j) ^ (α j)) := by
    intro α
    let m := ∑ j : Fin d, α j
    obtain ⟨n, θ_m, hθ_m⟩ := exists_mollify_iteratedDeriv_ne_zero hσ hnotpoly m
    have hm := monomial_mul_iteratedDeriv_mem_inClosureOn hK h0 hadd hsmul
      (contDiff_mollify n hσ) (hmoll_ridge n) m α rfl 0 θ_m
    have hsm := smul_mem_inClosureOn h0 hsmul (iteratedDeriv m (mollify n σ) θ_m)⁻¹ hm
    have heq : (iteratedDeriv m (mollify n σ) θ_m)⁻¹ • (fun x : EuclideanSpace ℝ (Fin d) ↦
        (∏ j : Fin d, (x.ofLp j) ^ (α j)) *
          iteratedDeriv m (mollify n σ) (@inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin d)) x + θ_m)) =
        fun x ↦ ∏ j : Fin d, (x.ofLp j) ^ (α j) := by
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, inner_zero_left, zero_add]
      rw [mul_left_comm, inv_mul_cancel₀ hθ_m, mul_one]
    rwa [heq] at hsm
  obtain ⟨_, ⟨N, W₁, b₁, w₂, rfl⟩, happrox⟩ :=
    exists_approx_compact_of_monomial_inClosureOn hK h0 hadd hsmul hmon hf hε
  exact ⟨N, W₁, b₁, w₂, happrox⟩

/-- **Pinkus (1999) / Leshno--Lin--Pinkus--Schocken (1993) Universal Approximation Theorem
(Scalar Output)**: for any continuous non-polynomial activation `σ : ℝ → ℝ`, compact set
`K ⊆ EuclideanSpace ℝ (Fin d)`, continuous `f : EuclideanSpace ℝ (Fin d) → ℝ` on `K`, and
`ε > 0`, there exist `N : ℕ`, `W₁ : Matrix (Fin N) (Fin d) ℝ`, `b₁ w₂ : Fin N → ℝ`, and `b₂ : ℝ`
approximating `f` uniformly within `ε` on `K`. -/
theorem exists_singleHiddenLayer_approx_compact_of_not_polynomial {d : ℕ}
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ IsPolynomialFun σ)
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ x ∈ K,
        |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ rfl rfl x - f x| < ε := by
  obtain ⟨N, W₁, b₁, w₂, happrox⟩ :=
    exists_singleHiddenLayerZeroBias_approx_compact_of_not_polynomial hσ hnotpoly hK hf hε
  exact ⟨N, W₁, b₁, w₂, 0, happrox⟩

/-- **Pinkus (1999) / Leshno--Lin--Pinkus--Schocken (1993) Multi-Output Universal Approximation
Theorem**: for any continuous non-polynomial activation `σ : ℝ → ℝ`, dimensions `d ℓ : ℕ`, compact
set `K ⊆ EuclideanSpace ℝ (Fin d)`, componentwise continuous map
`f : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ)`, and `ε > 0`, there exist `N : ℕ`,
`W₁ : Matrix (Fin N) (Fin d) ℝ`, `b₁ : Fin N → ℝ`, and `W₂ : Matrix (Fin ℓ) (Fin N) ℝ` such that
`(ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x.ofLp` approximates `f x` uniformly within `ε` on
`K` both in the Euclidean `ℓ²` norm on `EuclideanSpace ℝ (Fin ℓ)` and in every output coordinate
`j : Fin ℓ`. -/
theorem exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial {d : ℕ}
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ IsPolynomialFun σ) :
    ∀ {ℓ : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
      {f : EuclideanSpace ℝ (Fin d) → (Fin ℓ → ℝ)} {ε : ℝ},
      IsCompact K → (∀ j : Fin ℓ, ContinuousOn (fun x ↦ f x j) K) → 0 < ε →
      ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
        (W₂ : Matrix (Fin ℓ) (Fin N) ℝ),
        ∀ x ∈ K,
          ‖WithLp.toLp 2
              (fun j : Fin ℓ ↦ (ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x.ofLp j) -
            WithLp.toLp 2 (f x)‖ < ε ∧
          ∀ j : Fin ℓ, |(ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x.ofLp j - f x j| < ε
  | 0, _, f, _, _, _, hε =>
    ⟨0, 0, 0, 0, fun x _ ↦ ⟨by
      have hzero : (WithLp.toLp 2 (fun j : Fin 0 ↦
          (ANN.singleHiddenLayerMulti (0 : Matrix (Fin 0) (Fin d) ℝ) 0 0).realize σ x.ofLp j) :
          EuclideanSpace ℝ (Fin 0)) - WithLp.toLp 2 (f x) = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
      exact hε, fun j ↦ j.elim0⟩⟩
  | ℓ + 1, K, f, ε, hK, hf, hε => by
    obtain ⟨N₁, W₁', b₁', W₂', hhead⟩ :=
      exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial hσ hnotpoly
        (f := fun x (j : Fin ℓ) ↦ f x j.castSucc) hK (fun j ↦ hf j.castSucc) (half_pos hε)
    obtain ⟨N₂, W₁'', b₁'', w₂'', hlast⟩ :=
      exists_singleHiddenLayerZeroBias_approx_compact_of_not_polynomial hσ hnotpoly
        (f := fun x ↦ f x (Fin.last ℓ)) hK (hf (Fin.last ℓ)) (half_pos hε)
    let W₁ : Matrix (Fin (N₁ + N₂)) (Fin d) ℝ :=
      Matrix.of fun k j ↦ Fin.addCases (fun i ↦ W₁' i j) (fun i ↦ W₁'' i j) k
    let b₁ : Fin (N₁ + N₂) → ℝ := Fin.addCases b₁' b₁''
    let W₂ : Matrix (Fin (ℓ + 1)) (Fin (N₁ + N₂)) ℝ :=
      Matrix.of fun r k ↦
        Fin.lastCases
          (Fin.addCases (fun _ ↦ 0) (fun i ↦ w₂'' i) k)
          (fun j ↦ Fin.addCases (fun i ↦ W₂' j i) (fun _ ↦ 0) k)
          r
    refine ⟨N₁ + N₂, W₁, b₁, W₂, fun x hx ↦ ?_⟩
    have hl_mv : ∀ i : Fin N₁, (W₁.mulVec x.ofLp) (Fin.castAdd N₂ i) = (W₁'.mulVec x.ofLp) i :=
      fun i ↦ by simp [W₁, Matrix.mulVec, dotProduct]
    have hr_mv : ∀ i : Fin N₂, (W₁.mulVec x.ofLp) (Fin.natAdd N₁ i) = (W₁''.mulVec x.ofLp) i :=
      fun i ↦ by simp [W₁, Matrix.mulVec, dotProduct]
    have hcoord_cast : ∀ j : Fin ℓ,
        (ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x.ofLp j.castSucc =
        (ANN.singleHiddenLayerMulti W₁' b₁' W₂').realize σ x.ofLp j := fun j ↦ by
      rw [ANN.realize_singleHiddenLayerMulti_apply, ANN.realize_singleHiddenLayerMulti_apply,
        Fin.sum_univ_add]
      simp [W₂, b₁, hl_mv, hr_mv]
    have hcoord_last :
        (ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x.ofLp (Fin.last ℓ) =
        (ANN.singleHiddenLayerZeroBias W₁'' b₁'' w₂'').realizeEuclidScalar σ rfl rfl x := by
      rw [ANN.realize_singleHiddenLayerMulti_apply,
        ANN.realizeEuclidScalar_singleHiddenLayerZeroBias, Fin.sum_univ_add]
      simp [W₂, b₁, hl_mv, hr_mv]
    let diffVec : EuclideanSpace ℝ (Fin (ℓ + 1)) :=
      WithLp.toLp 2 (fun r : Fin (ℓ + 1) ↦
        (ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x.ofLp r - f x r)
    let headVec : EuclideanSpace ℝ (Fin (ℓ + 1)) :=
      WithLp.toLp 2 (Fin.lastCases 0 (fun j : Fin ℓ ↦
        (ANN.singleHiddenLayerMulti W₁' b₁' W₂').realize σ x.ofLp j - f x j.castSucc))
    let tailVec : EuclideanSpace ℝ (Fin (ℓ + 1)) :=
      WithLp.toLp 2 (Fin.lastCases
        ((ANN.singleHiddenLayerZeroBias W₁'' b₁'' w₂'').realizeEuclidScalar σ rfl rfl x -
          f x (Fin.last ℓ))
        (fun _ ↦ 0))
    have hdecomp : diffVec = headVec + tailVec := by
      ext r
      refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · simp [diffVec, headVec, tailVec, hcoord_last]
      · simp [diffVec, headVec, tailVec, hcoord_cast]
    let headPrev : EuclideanSpace ℝ (Fin ℓ) :=
      WithLp.toLp 2 (fun j : Fin ℓ ↦
        (ANN.singleHiddenLayerMulti W₁' b₁' W₂').realize σ x.ofLp j - f x j.castSucc)
    have hhead_prev_norm : ‖headPrev‖ < ε / 2 := (hhead x hx).1
    have hhead_norm : ‖headVec‖ < ε / 2 := by
      have hsq : ‖headVec‖ ^ 2 = ‖headPrev‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_castSucc,
          headVec, headPrev]
      have hle : ‖headVec‖ ≤ ‖headPrev‖ := by
        nlinarith [norm_nonneg headVec, norm_nonneg headPrev]
      exact hle.trans_lt hhead_prev_norm
    have htail_norm : ‖tailVec‖ < ε / 2 := by
      have hsq : ‖tailVec‖ ^ 2 =
          ((ANN.singleHiddenLayerZeroBias W₁'' b₁'' w₂'').realizeEuclidScalar σ rfl rfl x -
            f x (Fin.last ℓ)) ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_castSucc, tailVec]
      have hle : ‖tailVec‖ ≤
          |(ANN.singleHiddenLayerZeroBias W₁'' b₁'' w₂'').realizeEuclidScalar σ rfl rfl x -
            f x (Fin.last ℓ)| := by
        nlinarith [norm_nonneg tailVec, abs_nonneg
          ((ANN.singleHiddenLayerZeroBias W₁'' b₁'' w₂'').realizeEuclidScalar σ rfl rfl x -
            f x (Fin.last ℓ)), sq_abs
          ((ANN.singleHiddenLayerZeroBias W₁'' b₁'' w₂'').realizeEuclidScalar σ rfl rfl x -
            f x (Fin.last ℓ))]
      exact hle.trans_lt (hlast x hx)
    have hnorm_lt : ‖diffVec‖ < ε := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans_lt ((add_lt_add hhead_norm htail_norm).trans_eq (add_halves ε))
    refine ⟨hnorm_lt, fun r ↦ ?_⟩
    have hcomp :
        |(ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ x.ofLp r - f x r| ≤ ‖diffVec‖ := by
      simpa [diffVec, Real.norm_eq_abs] using PiLp.norm_apply_le diffVec r
    exact hcomp.trans_lt hnorm_lt

/-- **Pinkus (1999) Vector-Field Universal Approximation on `EuclideanSpace ℝ (Fin d)`**:
for any continuous non-polynomial activation `σ : ℝ → ℝ`, compact set
`K ⊆ EuclideanSpace ℝ (Fin d)`, continuous vector field
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` on `K`, and `ε > 0`, there exist `N : ℕ`,
`W₁ : Matrix (Fin N) (Fin d) ℝ`, `b₁ : Fin N → ℝ`, and `W₂ : Matrix (Fin d) (Fin N) ℝ` such that
`‖(ANN.singleHiddenLayerMulti W₁ b₁ W₂).realizeEuclidVec σ rfl rfl x - f x‖ < ε` for all `x ∈ K`. -/
theorem exists_singleHiddenLayerMulti_realizeEuclidVec_approx_compact_of_not_polynomial {d : ℕ}
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ IsPolynomialFun σ)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin d) (Fin N) ℝ),
      ∀ x ∈ K,
        ‖((ANN.singleHiddenLayerMulti W₁ b₁ W₂).realizeEuclidVec σ rfl rfl x :
            EuclideanSpace ℝ (Fin d)) - f x‖ < ε := by
  have hf_coord : ∀ j : Fin d, ContinuousOn (fun x ↦ (f x).ofLp j) K := fun j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).continuousOn.comp hf
      (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
    exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial hσ hnotpoly hK hf_coord hε
  exact ⟨N, W₁, b₁, W₂, fun x hx ↦ (happrox x hx).1⟩

end ContinuousNonPolynomial

/-! ### Sharpness Counterexample: Polynomial Activations Cannot Approximate Higher Monomials -/

section PolynomialSharpness

private noncomputable def chebPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => 2 * Polynomial.X * chebPoly (n + 1) - chebPoly n

private lemma eval_chebPoly_cos :
    ∀ (n : ℕ) (θ : ℝ), (chebPoly n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebPoly]
  | 1, θ => by simp [chebPoly]
  | n + 2, θ => by
    simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, eval_chebPoly_cos (n + 1) θ, eval_chebPoly_cos n θ]
    have hcos : Real.cos (((n + 2 : ℕ) : ℝ) * θ) + Real.cos ((n : ℝ) * θ) =
        2 * Real.cos θ * Real.cos (((n + 1 : ℕ) : ℝ) * θ) := by
      have h1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    linarith

private lemma leadingCoeff_sub_of_lt {p q : Polynomial ℝ} (hlt : q.natDegree < p.natDegree) :
    (p - q).leadingCoeff = p.leadingCoeff := by
  rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff,
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.coeff_sub,
    Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_zero]

private lemma natDegree_lt_of_coeff_eq_zero {p : Polynomial ℝ} {n : ℕ} (hn : 0 < n)
    (hcoeff : ∀ k : ℕ, n ≤ k → p.coeff k = 0) : p.natDegree < n := by
  by_contra! hge
  have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.mp (hcoeff p.natDegree hge)
  rw [hp0, Polynomial.natDegree_zero] at hge
  omega

private lemma natDegree_and_leadingCoeff_chebPoly :
    ∀ n : ℕ, (chebPoly (n + 1)).natDegree = n + 1 ∧
      (chebPoly (n + 1)).leadingCoeff = (2 : ℝ) ^ n
  | 0 => by simp [chebPoly]
  | 1 => by
    have h2 : chebPoly 2 = Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 1 := by
      simp only [chebPoly, Polynomial.C_ofNat, Polynomial.C_1]
      ring
    rw [h2]
    have hdeg : (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
    have hlt : (Polynomial.C (1 : ℝ)).natDegree <
        (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2).natDegree := by
      rw [hdeg, Polynomial.natDegree_C]; norm_num
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg]
    · rw [leadingCoeff_sub_of_lt hlt, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_X_pow, mul_one, pow_one]
  | n + 2 => by
    obtain ⟨ih_deg, ih_lc⟩ := natDegree_and_leadingCoeff_chebPoly (n + 1)
    obtain ⟨ih0_deg, _⟩ := natDegree_and_leadingCoeff_chebPoly n
    have hmain : 2 * Polynomial.X * chebPoly (n + 2) =
        (Polynomial.C (2 : ℝ) * Polynomial.X) * chebPoly (n + 2) := by
      simp only [Polynomial.C_ofNat, mul_assoc]
    have hcheb_ne : chebPoly (n + 2) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at ih_deg
      omega
    have hcx_ne : Polynomial.C (2 : ℝ) * Polynomial.X ≠ 0 :=
      mul_ne_zero (by norm_num) Polynomial.X_ne_zero
    have hdeg_main : (2 * Polynomial.X * chebPoly (n + 2)).natDegree = n + 3 := by
      rw [hmain, Polynomial.natDegree_mul hcx_ne hcheb_ne,
        Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X, ih_deg]
      omega
    have hlt : (chebPoly (n + 1)).natDegree < (2 * Polynomial.X * chebPoly (n + 2)).natDegree := by
      rw [hdeg_main, ih0_deg]; omega
    refine ⟨?_, ?_⟩
    · change (2 * Polynomial.X * chebPoly (n + 2) - chebPoly (n + 1)).natDegree = n + 3
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg_main]
    · change (2 * Polynomial.X * chebPoly (n + 2) - chebPoly (n + 1)).leadingCoeff =
        (2 : ℝ) ^ (n + 2)
      rw [leadingCoeff_sub_of_lt hlt, hmain, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X,
        mul_one, ih_lc]
      ring

private lemma exists_poly_lower_bound_Icc (m : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ m) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 1 / (2 : ℝ) ^ (2 * m + 1) ≤ |P.eval x - x ^ (m + 1)| := by
  by_contra! hall
  obtain ⟨hcheb_deg, hcheb_lc⟩ := natDegree_and_leadingCoeff_chebPoly m
  let lin : Polynomial ℝ := Polynomial.C 2 * Polynomial.X - Polynomial.C 1
  have hlin_deg : lin.natDegree = 1 := by
    have hlt :
        (Polynomial.C (1 : ℝ)).natDegree < (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X, Polynomial.natDegree_C]
      norm_num
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
  have hlin_lc : lin.leadingCoeff = 2 := by
    have hlt :
        (Polynomial.C (1 : ℝ)).natDegree < (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X, Polynomial.natDegree_C]
      norm_num
    rw [leadingCoeff_sub_of_lt hlt, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_X, mul_one]
  let c₀ : ℝ := 1 / (2 : ℝ) ^ (2 * m + 1)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let Q : Polynomial ℝ := Polynomial.C c₀ * (chebPoly (m + 1)).comp lin
  have hQ_deg : Q.natDegree = m + 1 := by
    rw [Polynomial.natDegree_C_mul hc₀_pos.ne', Polynomial.natDegree_comp, hcheb_deg, hlin_deg,
      mul_one]
  have hQ_lc : Q.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [hlin_deg]; norm_num), hcheb_lc, hlin_lc, hcheb_deg]
    dsimp [c₀]
    rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
    exact one_div_mul_cancel (by positivity)
  let R : Polynomial ℝ := Polynomial.X ^ (m + 1) - P
  have hR_lt : P.natDegree < (Polynomial.X ^ (m + 1) : Polynomial ℝ).natDegree := by
    rw [Polynomial.natDegree_X_pow]; omega
  have hR_deg : R.natDegree = m + 1 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hR_lt, Polynomial.natDegree_X_pow]
  have hR_lc : R.leadingCoeff = 1 := by
    rw [leadingCoeff_sub_of_lt hR_lt, Polynomial.leadingCoeff_X_pow]
  let D : Polynomial ℝ := Q - R
  have hD_deg : D.natDegree ≤ m := by
    suffices D.natDegree < m + 1 by omega
    refine natDegree_lt_of_coeff_eq_zero (Nat.succ_pos m) fun N hN ↦ ?_
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hN with rfl | hgt
    · have h1 : Q.coeff (m + 1) = 1 := by rw [← hQ_deg]; exact hQ_lc
      have h2 : R.coeff (m + 1) = 1 := by rw [← hR_deg]; exact hR_lc
      rw [h1, h2, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hR_deg.trans_lt hgt), sub_self]
  let pt : Fin (m + 2) → ℝ := fun k ↦ (1 + Real.cos ((k : ℝ) * Real.pi / ((m : ℝ) + 1))) / 2
  have hpt_mem : ∀ k : Fin (m + 2), pt k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by dsimp [pt]; linarith [Real.neg_one_le_cos ((k : ℝ) * Real.pi / ((m : ℝ) + 1))],
     by dsimp [pt]; linarith [Real.cos_le_one ((k : ℝ) * Real.pi / ((m : ℝ) + 1))]⟩
  have hpt_anti : StrictAnti pt := fun j k hjk ↦ by
    dsimp [pt]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hj_nonneg : 0 ≤ (j : ℝ) * Real.pi / ((m : ℝ) + 1) := by positivity
    have hk_le : (k : ℝ) * Real.pi / ((m : ℝ) + 1) ≤ Real.pi := by
      rw [div_le_iff₀ hm1]
      have hk_cast : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      nlinarith [Real.pi_pos]
    have hlt : (j : ℝ) * Real.pi / ((m : ℝ) + 1) < (k : ℝ) * Real.pi / ((m : ℝ) + 1) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) Real.pi_pos) hm1
    have hj_le : (j : ℝ) * Real.pi / ((m : ℝ) + 1) ≤ Real.pi := hlt.le.trans hk_le
    linarith [Real.strictAntiOn_cos ⟨hj_nonneg, hj_le⟩ ⟨hj_nonneg.trans hlt.le, hk_le⟩ hlt]
  have hQ_pt : ∀ k : Fin (m + 2), Q.eval (pt k) = (-1 : ℝ) ^ (k : ℕ) * c₀ := fun k ↦ by
    have hlin_eval : lin.eval (pt k) = Real.cos ((k : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
      simp only [lin, pt, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      ring
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hlin_eval,
      eval_chebPoly_cos]
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hang : ((m + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / ((m : ℝ) + 1)) = (k : ℝ) * Real.pi := by
      push_cast; field_simp [hne]
    rw [hang, Real.cos_nat_mul_pi]
    ring
  have hD_sign : ∀ k : Fin (m + 2),
      (Even (k : ℕ) → 0 < D.eval (pt k)) ∧ (Odd (k : ℕ) → D.eval (pt k) < 0) := fun k ↦ by
    have hR_lt_c₀ : |R.eval (pt k)| < c₀ := by
      have h := hall (pt k) (hpt_mem k)
      simpa [R, c₀, abs_sub_comm] using h
    have hR_bounds := abs_lt.mp hR_lt_c₀
    have hD_eq : D.eval (pt k) = (-1 : ℝ) ^ (k : ℕ) * c₀ - R.eval (pt k) := by
      simp [D, Polynomial.eval_sub, hQ_pt k]
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · rw [hD_eq, hev.neg_one_pow, one_mul]; linarith
    · rw [hD_eq, hodd.neg_one_pow, neg_one_mul]; linarith
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have hpos := (hD_sign 0).1 Even.zero
    simp [h0] at hpos
  have hex_root : ∀ i : Fin (m + 1), ∃ r ∈ Set.Ioo (pt i.succ) (pt i.castSucc), D.eval r = 0 := by
    intro i
    have hlt_pt : pt i.succ < pt i.castSucc := hpt_anti Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun x ↦ D.eval x) (Set.Icc (pt i.succ) (pt i.castSucc)) :=
      (Polynomial.continuous D).continuousOn
    rcases Nat.even_or_odd (i : ℕ) with hev | hodd
    · have h1 : D.eval (pt i.succ) < 0 := (hD_sign i.succ).2 (by simpa using hev.add_one)
      have h2 : 0 < D.eval (pt i.castSucc) := (hD_sign i.castSucc).1 (by simpa using hev)
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Ioo hlt_pt.le hcont (Set.mem_Ioo.mpr ⟨h1, h2⟩)
      exact ⟨r, hr_mem, hr_eq⟩
    · have h1 : 0 < D.eval (pt i.succ) := (hD_sign i.succ).1 (by simpa using hodd.add_one)
      have h2 : D.eval (pt i.castSucc) < 0 := (hD_sign i.castSucc).2 (by simpa using hodd)
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Ioo' hlt_pt.le hcont (Set.mem_Ioo.mpr ⟨h2, h1⟩)
      exact ⟨r, hr_mem, hr_eq⟩
  choose root hroot_mem hroot_eq using hex_root
  have hroot_inj : Function.Injective root := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      have hpt_le : pt j.castSucc ≤ pt i.succ := hpt_anti.antitone hle
      have h1 := (hroot_mem i).1
      have h2 := (hroot_mem j).2
      rw [hij] at h1
      linarith
    · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
      have hpt_le : pt i.castSucc ≤ pt j.succ := hpt_anti.antitone hle
      have h1 := (hroot_mem j).1
      have h2 := (hroot_mem i).2
      rw [← hij] at h1
      linarith
  have hsub : (Finset.univ.image root).val ≤ D.roots := by
    rw [Multiset.le_iff_count]
    intro r
    by_cases hr : r ∈ Finset.univ.image root
    · rw [Finset.mem_image] at hr
      rcases hr with ⟨i, _, rfl⟩
      have hcnt1 : Multiset.count (root i) (Finset.univ.image root).val ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp (Finset.nodup _) (root i)
      have hcnt2 : 1 ≤ Multiset.count (root i) D.roots :=
        Nat.one_le_iff_ne_zero.mpr
          ((Multiset.count_pos.mpr ((Polynomial.mem_roots hD_ne).mpr (hroot_eq i))).ne')
      exact hcnt1.trans hcnt2
    · have h0 : Multiset.count r (Finset.univ.image root).val = 0 :=
        Multiset.count_eq_zero.mpr hr
      rw [h0]
      exact Nat.zero_le _
  have hcard_le : m + 1 ≤ D.natDegree := by
    have h1 : (Finset.univ.image root).card = m + 1 := by
      rw [Finset.card_image_of_injective _ hroot_inj, Finset.card_fin]
    have h2 : (Finset.univ.image root).card ≤ D.roots.card := Multiset.card_le_card hsub
    exact (h1 ▸ h2).trans (Polynomial.card_roots' D)
  omega

/-- **Polynomial Activation Non-Universality (Sharpness Counterexample)**: if `σ : ℝ → ℝ` is a
polynomial function of degree at most `m`, then on the compact unit interval `Set.Icc (0 : ℝ) 1`,
no single-hidden-layer `σ`-network can uniformly approximate `x ↦ x ^ (m + 1)` within
`1 / 2 ^ (2 * m + 1)`. -/
theorem not_exists_singleHiddenLayer_polynomial_approx_Icc {σ : ℝ → ℝ} {m : ℕ}
    (hσ : ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ x : ℝ, p.eval x = σ x)
    (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      1 / (2 : ℝ) ^ (2 * m + 1) ≤
        |(ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize σ (fun _ ↦ x) 0 - x ^ (m + 1)| := by
  obtain ⟨p, hp_deg, hp_eq⟩ := hσ
  let P : Polynomial ℝ :=
    (∑ k : Fin N, Polynomial.C (w₂ k) *
      p.comp (Polynomial.C (w₁ k) * Polynomial.X + Polynomial.C (b₁ k))) + Polynomial.C b₂
  have hP_deg : P.natDegree ≤ m := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun k _ ↦ ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
    have haff_deg : (Polynomial.C (w₁ k) * Polynomial.X + Polynomial.C (b₁ k)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ haff_deg).trans (by simpa using hp_deg)
  obtain ⟨x, hx, hbound⟩ := exists_poly_lower_bound_Icc m P hP_deg
  refine ⟨x, hx, ?_⟩
  have hP_eval : P.eval x = (ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize σ (fun _ ↦ x) 0 := by
    rw [ANN.realize_singleHiddenLayer1D]
    simp [P, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, hp_eq, add_comm]
  rwa [← hP_eval]

/-- Corollary of `not_exists_singleHiddenLayer_polynomial_approx_Icc` for any `IsPolynomialFun σ`:
there exist a degree `d` and margin `ε > 0` such that `x ↦ x ^ d` cannot be uniformly
approximated on `Set.Icc (0 : ℝ) 1` within `ε` by any single-hidden-layer `σ`-network. -/
theorem not_exists_singleHiddenLayer_isPolynomialFun_approx_Icc {σ : ℝ → ℝ}
    (hσ : IsPolynomialFun σ) :
    ∃ (d : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        ∃ x ∈ Set.Icc (0 : ℝ) 1,
          ε ≤ |(ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize σ (fun _ ↦ x) 0 - x ^ d| := by
  obtain ⟨p, hp⟩ := hσ
  refine ⟨p.natDegree + 1, 1 / (2 : ℝ) ^ (2 * p.natDegree + 1), by positivity,
    fun N w₁ b₁ w₂ b₂ ↦ ?_⟩
  exact not_exists_singleHiddenLayer_polynomial_approx_Icc ⟨p, le_rfl, hp⟩ N w₁ b₁ w₂ b₂

end PolynomialSharpness

end NeuralNetwork
