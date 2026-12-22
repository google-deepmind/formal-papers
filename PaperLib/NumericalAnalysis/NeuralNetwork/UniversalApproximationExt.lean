module

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Universal Approximation for Single-Hidden-Layer Smooth Feedforward Networks

This module establishes the universal approximation theorem under standard Lean axioms on arbitrary
compact subsets
`K : Set (EuclideanSpace ℝ (Fin d))` for single-hidden-layer (`length = 2`) feedforward artificial
neural networks (`NeuralNetwork.ANN`) equipped with the smooth activation `Real.tanh`:

1. **General `(d, n)` Euclidean realizations and single-hidden-layer constructors**:
   `ANN.realizeEuclid` extends `ANN.realizeEuclidVec` to distinct input and output dimensions
   `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)` with continuity and `ContDiff ℝ k`
   regularity; `singleHiddenScalarANN` and `singleHiddenVecANN` construct depth-2 scalar and
   multi-output networks with full structural and evaluation `@[simp, grind =]` APIs.
2. **Non-polynomiality of `Real.tanh` and univariate monomial synthesis**:
   using `|Real.tanh x| < 1`, `Real.tanh 0 ≠ Real.tanh 1`, Lagrange Taylor remainder, and
   polynomial growth at infinity, `exists_iteratedDeriv_tanh_ne_zero` shows that every iterated
   derivative `iteratedDeriv k Real.tanh` is nonvanishing; combining `fwdDiff` (`k`-th forward
   differences) with Taylor expansion of order `k` around a point where `tanh^{(k)}(c) ≠ 0`
   uniformly approximates `t ↦ t ^ k` on `[-R, R]`.
3. **Subset-sum polarization and multivariate Stone–Weierstrass synthesis**:
   the exact polarization identity `polarization_prod_eq_sum_pow` expresses every monomial product
   `k! * ∏ r, y r` as a signed sum of `k`-th powers `(∑ r ∈ S, y r) ^ k`, decomposing every
   multivariate polynomial into a constant plus ridge powers `(w ⬝ᵥ x) ^ k` (`k ≥ 1`); applying
   Stone–Weierstrass on the compact subtype `K` yields uniform scalar and multi-output universal
   approximation (`exists_singleHiddenScalarANN_tanh_approx`,
   `exists_singleHiddenVecANN_tanh_approx_pi`, `exists_singleHiddenVecANN_tanh_approx`,
   `exists_singleHiddenEuclidVec_tanh_approx_pi`, `exists_singleHiddenEuclidVec_tanh_approx`).
4. **Non-vacuity and compactness-sharpness witnesses**:
   an active approximation witness for `x ↦ |x 0 - 1 / 2|` on the unit interval of
   `EuclideanSpace ℝ (Fin 1)`, together with global boundedness of `Real.tanh` realizations of depth
   `≥ 2` and sharpness counterexamples on non-compact `Set.univ` for `1 ≤ d`.

## Main declarations

- **Euclidean realizations and depth-2 architectures**:
  `NeuralNetwork.ANN.realizeEuclid`, `NeuralNetwork.ANN.continuous_realizeEuclid`,
  `NeuralNetwork.ANN.contDiff_realizeEuclid`, `NeuralNetwork.ANN.contDiff_realizeEuclid_tanh`,
  `NeuralNetwork.singleHiddenScalarANN`, `NeuralNetwork.singleHiddenScalarANN_realize`,
  `NeuralNetwork.singleHiddenScalarANN_realizeEuclidScalar`,
  `NeuralNetwork.singleHiddenScalarANN_realizeEuclidScalar_coord`,
  `NeuralNetwork.singleHiddenVecANN`, `NeuralNetwork.singleHiddenVecANN_realizeEuclid_apply`,
  `NeuralNetwork.singleHiddenVecANN_realizeEuclid_apply_coord`,
  `NeuralNetwork.singleHiddenVecANN_realizeEuclidVec_apply`.
- **Analytic `Real.tanh` derivatives, forward-difference monomials, and polarization**:
  `NeuralNetwork.abs_tanh_le_one`,
  `NeuralNetwork.exists_iteratedDeriv_tanh_ne_zero`,
  `NeuralNetwork.exists_tanh_linComb_approx_pow`,
  `NeuralNetwork.polarization_prod_eq_sum_pow`.
- **Universal approximation theorems**:
  `NeuralNetwork.exists_mvPolynomial_approx_on_compact`,
  `NeuralNetwork.exists_singleHiddenScalarANN_params_tanh_approx`,
  `NeuralNetwork.exists_singleHiddenScalarANN_tanh_approx`,
  `NeuralNetwork.exists_singleHiddenVecANN_params_tanh_approx_pi`,
  `NeuralNetwork.exists_singleHiddenVecANN_tanh_approx_pi`,
  `NeuralNetwork.exists_singleHiddenVecANN_tanh_approx`,
  `NeuralNetwork.exists_singleHiddenEuclidVec_tanh_approx_pi`,
  `NeuralNetwork.exists_singleHiddenEuclidVec_tanh_approx`.
- **Non-vacuity and sharpness witnesses**:
  `NeuralNetwork.exists_singleHiddenScalarANN_tanh_approx_unitInterval`,
  `NeuralNetwork.exists_bound_realize_tanh_of_two_le_length`,
  `NeuralNetwork.exists_bound_realizeEuclidScalar_tanh_of_two_le_length`,
  `NeuralNetwork.not_exists_ann_two_le_length_tanh_approx_coord_univ`,
  `NeuralNetwork.not_exists_singleHiddenScalarANN_tanh_approx_coord_univ`,
  `NeuralNetwork.not_exists_ann_tanh_approx_sq_coord_univ`.

## References

* Nathan Gaby, Xiaojing Ye, Haomin Zhou, *Neural Control of Parametric Solutions for
  High-dimensional Evolution PDEs*, arXiv:2302.00045 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace NeuralNetwork

/-! ### General `(d, n)` Euclidean Realizations and Single-Hidden-Layer Architectures -/

section Architectures

namespace ANN

/-- Euclidean realization `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)` of an `ANN` with
`Φ.inDim = d` and `Φ.outDim = n`, extending `ANN.realizeEuclidVec` to distinct input and output
dimensions. -/
def realizeEuclid (Φ : ANN) (a : ℝ → ℝ) {d n : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Φ.realizeAt a hin hout x.ofLp)

lemma realizeEuclid_def (Φ : ANN) (a : ℝ → ℝ) {d n : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclid a hin hout x = WithLp.toLp 2 (Φ.realizeAt a hin hout x.ofLp) := rfl

@[simp, grind =]
lemma ofLp_realizeEuclid (Φ : ANN) (a : ℝ → ℝ) {d n : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Φ.realizeEuclid a hin hout x).ofLp = Φ.realizeAt a hin hout x.ofLp := rfl

lemma realizeEuclid_apply (Φ : ANN) (a : ℝ → ℝ) {d n : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Φ.realizeEuclid a hin hout x i = Φ.realizeAt a hin hout x.ofLp i := rfl

lemma realizeEuclid_eq_realizeEuclidVec (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    Φ.realizeEuclid a hin hout = Φ.realizeEuclidVec a hin hout := rfl

/-- For every continuous activation `a : ℝ → ℝ`, `Φ.realizeEuclid a hin hout` is continuous. -/
theorem continuous_realizeEuclid (Φ : ANN) {a : ℝ → ℝ} (ha : Continuous a) {d n : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = n) :
    Continuous (Φ.realizeEuclid a hin hout) :=
  (PiLp.continuous_toLp 2 _).comp
    ((Φ.continuous_realizeAt ha hin hout).comp (PiLp.continuous_ofLp 2 _))

/-- If the activation `a : ℝ → ℝ` is `ContDiff ℝ k`, then `Φ.realizeEuclid a hin hout` is
`ContDiff ℝ k`. -/
theorem contDiff_realizeEuclid (Φ : ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) {d n : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = n) :
    ContDiff ℝ k (Φ.realizeEuclid a hin hout) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((Φ.contDiff_realizeAt ha hin hout).comp (PiLp.contDiff_ofLp (p := 2)))

/-- Every `Real.tanh`-activated Euclidean realization `Φ.realizeEuclid Real.tanh hin hout` is
`ContDiff ℝ k` for every regularity order `k` (including `k = ⊤`). -/
theorem contDiff_realizeEuclid_tanh (Φ : ANN) {k : WithTop ℕ∞} {d n : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = n) :
    ContDiff ℝ k (Φ.realizeEuclid Real.tanh hin hout) :=
  Φ.contDiff_realizeEuclid contDiff_tanh hin hout

end ANN

private lemma inner_equiv_symm_eq_sum {d : ℕ} (v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪(WithLp.equiv 2 (Fin d → ℝ)).symm v, x⟫_ℝ = ∑ k : Fin d, v k * x k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [WithLp.equiv_symm_apply, WithLp.ofLp_toLp, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (x.ofLp k) (v k)

/-- Single-hidden-layer scalar-output feedforward network `ℝ^d → ℝ^w → ℝ¹` (`length = 2`,
`inDim = d`, `outDim = 1`) with hidden weight matrix `W₁`, hidden bias vector `b₁`, output weight
vector `w₂`, and scalar output bias `b₂`. -/
def singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (w₂ : Fin w → ℝ) (b₂ : ℝ) : ANN :=
  ⟨d, 1, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨Matrix.of fun _ j ↦ w₂ j, fun _ ↦ b₂⟩)⟩

lemma singleHiddenScalarANN_def (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (w₂ : Fin w → ℝ) (b₂ : ℝ) :
    singleHiddenScalarANN d w W₁ b₁ w₂ b₂ =
      ⟨d, 1, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨Matrix.of fun _ j ↦ w₂ j, fun _ ↦ b₂⟩)⟩ :=
  rfl

@[simp, grind =]
lemma inDim_singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ w₂ : Fin w → ℝ)
    (b₂ : ℝ) : (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).inDim = d := rfl

@[simp, grind =]
lemma outDim_singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ w₂ : Fin w → ℝ)
    (b₂ : ℝ) : (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).outDim = 1 := rfl

@[simp, grind =]
lemma length_singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ w₂ : Fin w → ℝ)
    (b₂ : ℝ) : (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).length = 2 := rfl

@[simp, grind =]
lemma hiddenLength_singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ) :
    (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).hiddenLength = 1 := rfl

@[simp, grind =]
lemma dims_singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ w₂ : Fin w → ℝ)
    (b₂ : ℝ) : (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).dims = [d, w, 1] := rfl

@[simp, grind =]
lemma hiddenDim_singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ) :
    (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).hiddenDim = [w] := rfl

@[simp, grind =]
lemma dimAt_one_singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ) :
    (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).dimAt 1 = w := rfl

@[simp, grind =]
lemma paramCount_singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ) :
    (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).paramCount = w * (d + 1) + (w + 1) := by
  simp [singleHiddenScalarANN_def]

@[simp, grind =]
lemma hasPosDims_singleHiddenScalarANN (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ) :
    (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).HasPosDims ↔ 0 < d ∧ 0 < w := by
  simp [singleHiddenScalarANN_def]

@[simp, grind =]
lemma singleHiddenScalarANN_realize_apply (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ) (a : ℝ → ℝ) (x : Fin d → ℝ) (i : Fin 1) :
    (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).realize a x i =
      (∑ j : Fin w, w₂ j * a ((∑ k : Fin d, W₁ j k * x k) + b₁ j)) + b₂ := by
  simp [singleHiddenScalarANN_def, Matrix.mulVec, dotProduct]

/-- Coordinate-space realization of `singleHiddenScalarANN`. -/
theorem singleHiddenScalarANN_realize (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ) (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).realize a x =
      fun _ ↦ (∑ j : Fin w, w₂ j * a ((∑ k : Fin d, W₁ j k * x k) + b₁ j)) + b₂ := by
  ext i
  exact singleHiddenScalarANN_realize_apply d w W₁ b₁ w₂ b₂ a x i

/-- Euclidean scalar realization of `singleHiddenScalarANN` in coordinate-sum form. -/
theorem singleHiddenScalarANN_realizeEuclidScalar_coord (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ) (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).realizeEuclidScalar a rfl rfl x =
      (∑ j : Fin w, w₂ j * a ((∑ k : Fin d, W₁ j k * x k) + b₁ j)) + b₂ :=
  singleHiddenScalarANN_realize_apply d w W₁ b₁ w₂ b₂ a x.ofLp (0 : Fin 1)

/-- Euclidean scalar realization of `singleHiddenScalarANN` in inner-product ridge form. -/
@[grind =]
theorem singleHiddenScalarANN_realizeEuclidScalar (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ) (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).realizeEuclidScalar a rfl rfl x =
      (∑ j : Fin w, w₂ j * a (⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (W₁ j), x⟫_ℝ + b₁ j)) + b₂ := by
  refine (singleHiddenScalarANN_realizeEuclidScalar_coord d w W₁ b₁ w₂ b₂ a x).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_equiv_symm_eq_sum]

/-- Single-hidden-layer vector-output feedforward network `ℝ^d → ℝ^w → ℝ^n` (`length = 2`,
`inDim = d`, `outDim = n`) with hidden weight matrix `W₁`, hidden bias vector `b₁`, output weight
matrix `W₂`, and output bias vector `b₂`. -/
def singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) : ANN :=
  ⟨d, n, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, b₂⟩)⟩

lemma singleHiddenVecANN_def (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    singleHiddenVecANN d n w W₁ b₁ W₂ b₂ =
      ⟨d, n, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, b₂⟩)⟩ := rfl

@[simp, grind =]
lemma inDim_singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).inDim = d := rfl

@[simp, grind =]
lemma outDim_singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).outDim = n := rfl

@[simp, grind =]
lemma length_singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).length = 2 := rfl

@[simp, grind =]
lemma hiddenLength_singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).hiddenLength = 1 := rfl

@[simp, grind =]
lemma dims_singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).dims = [d, w, n] := rfl

@[simp, grind =]
lemma hiddenDim_singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).hiddenDim = [w] := rfl

@[simp, grind =]
lemma dimAt_one_singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).dimAt 1 = w := rfl

@[simp, grind =]
lemma paramCount_singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).paramCount = w * (d + 1) + n * (w + 1) := rfl

@[simp, grind =]
lemma hasPosDims_singleHiddenVecANN (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
    (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).HasPosDims ↔ 0 < d ∧ 0 < w ∧ 0 < n := by
  simp [singleHiddenVecANN_def]

@[simp, grind =]
lemma singleHiddenVecANN_realize_apply (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ : Fin w → ℝ) (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ)
    (a : ℝ → ℝ) (x : Fin d → ℝ) (i : Fin n) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).realize a x i =
      (∑ j : Fin w, W₂ i j * a ((∑ k : Fin d, W₁ j k * x k) + b₁ j)) + b₂ i := by
  simp [singleHiddenVecANN_def, Matrix.mulVec, dotProduct]

/-- Coordinate `i : Fin n` of the general `(d, n)` Euclidean realization of `singleHiddenVecANN`
in coordinate-sum form. -/
theorem singleHiddenVecANN_realizeEuclid_apply_coord (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ : Fin w → ℝ) (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).realizeEuclid a rfl rfl x i =
      (∑ j : Fin w, W₂ i j * a ((∑ k : Fin d, W₁ j k * x k) + b₁ j)) + b₂ i := by
  change (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).realize a x.ofLp i = _
  exact singleHiddenVecANN_realize_apply d n w W₁ b₁ W₂ b₂ a x.ofLp i

/-- Coordinate `i : Fin n` of the general `(d, n)` Euclidean realization of `singleHiddenVecANN`
in inner-product ridge form. -/
@[grind =]
theorem singleHiddenVecANN_realizeEuclid_apply (d n w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ : Fin w → ℝ) (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (singleHiddenVecANN d n w W₁ b₁ W₂ b₂).realizeEuclid a rfl rfl x i =
      (∑ j : Fin w, W₂ i j * a (⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (W₁ j), x⟫_ℝ + b₁ j)) +
        b₂ i := by
  refine (singleHiddenVecANN_realizeEuclid_apply_coord d n w W₁ b₁ W₂ b₂ a x i).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_equiv_symm_eq_sum]

/-- Coordinate `i : Fin d` of `ANN.realizeEuclidVec` (`n = d`) for `singleHiddenVecANN` in
inner-product ridge form. -/
@[grind =]
theorem singleHiddenVecANN_realizeEuclidVec_apply (d w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ)
    (b₁ : Fin w → ℝ) (W₂ : Matrix (Fin d) (Fin w) ℝ) (b₂ : Fin d → ℝ)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (singleHiddenVecANN d d w W₁ b₁ W₂ b₂).realizeEuclidVec a rfl rfl x i =
      (∑ j : Fin w, W₂ i j * a (⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (W₁ j), x⟫_ℝ + b₁ j)) +
        b₂ i :=
  singleHiddenVecANN_realizeEuclid_apply d d w W₁ b₁ W₂ b₂ a x i

end Architectures

/-! ### Step 1: Boundedness and Non-Polynomiality of `Real.tanh` -/

section TanhDerivatives

/-- Uniform unit bound `|Real.tanh x| ≤ 1` on `ℝ`. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  (Real.abs_tanh_lt_one x).le

private lemma tanh_zero_ne_tanh_one : Real.tanh 0 ≠ Real.tanh 1 := by
  rw [Real.tanh_zero, Real.tanh_eq_sinh_div_cosh]
  have hsinh : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact (div_pos hsinh (Real.cosh_pos 1)).ne

/-- For every derivative order `k : ℕ`, there exists `c : ℝ` such that
`iteratedDeriv k Real.tanh c ≠ 0`. -/
theorem exists_iteratedDeriv_tanh_ne_zero (k : ℕ) :
    ∃ c : ℝ, iteratedDeriv k Real.tanh c ≠ 0 := by
  by_contra h
  push Not at h
  cases k with
  | zero =>
    apply tanh_zero_ne_tanh_one
    simpa [iteratedDeriv_zero] using (h 0).trans (h 1).symm
  | succ n =>
    let P : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1),
      Polynomial.C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i Real.tanh 0) * Polynomial.X ^ i
    have hP (t : ℝ) : Real.tanh t = P.eval t := by
      have hev : P.eval t = ∑ i ∈ Finset.range (n + 1),
          (i.factorial : ℝ)⁻¹ * iteratedDeriv i Real.tanh 0 * t ^ i := by
        change Polynomial.evalRingHom t P = _
        simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
      rw [hev]
      rcases eq_or_ne (0 : ℝ) t with rfl | ht
      · rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi])
          (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]
        simp [iteratedDeriv_zero]
      · obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht
          (contDiff_tanh (k := (n + 1 : ℕ))).contDiffOn
        rw [h x', zero_mul, zero_div, sub_eq_zero, taylor_within_apply] at hx'
        rw [hx']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
          (contDiff_tanh (k := (i : ℕ))).contDiffAt Set.left_mem_uIcc]
        simp [smul_eq_mul]
        ring
    have hdeg : P.degree ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have htend := Polynomial.abs_tendsto_atTop_iff.mpr hpos
      obtain ⟨t, ht⟩ := ((Filter.tendsto_atTop.mp htend) 2).exists
      have hle : |P.eval t| ≤ 1 := by rw [← hP t]; exact abs_tanh_le_one t
      linarith
    apply tanh_zero_ne_tanh_one
    rw [hP 0, hP 1, Polynomial.eq_C_of_degree_le_zero hdeg]
    simp

end TanhDerivatives

/-! ### Step 2: Finite-Difference Synthesis of Univariate Monomials on `[-R, R]` -/

section MonomialSynthesis

open scoped fwdDiff

private lemma tanh_taylor_remainder_bound (c : ℝ) (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |u| ≤ B →
      |Real.tanh (c + u) -
          ∑ i ∈ Finset.range (k + 1), (i.factorial : ℝ)⁻¹ * iteratedDeriv i Real.tanh c * u ^ i| ≤
        M * |u| ^ (k + 1) := by
  have hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Real.tanh := contDiff_tanh
  have hcont : Continuous (iteratedDeriv (k + 1) Real.tanh) :=
    hcd.continuous_iteratedDeriv (k + 1) le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := c - B) (b := c + B)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun u hu ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [add_zero, Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0)]
    simp [iteratedDeriv_zero]
  · have hne : c ≠ c + u := fun h ↦ hu0 (add_left_cancel (h.symm.trans (add_zero c).symm))
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
      (contDiff_tanh (k := (k + 1 : ℕ))).contDiffOn
    have htay : taylorWithinEval Real.tanh k (Set.uIcc c (c + u)) c (c + u) =
        ∑ i ∈ Finset.range (k + 1), (i.factorial : ℝ)⁻¹ * iteratedDeriv i Real.tanh c * u ^ i := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (contDiff_tanh (k := (i : ℕ))).contDiffAt Set.left_mem_uIcc]
      simp only [add_sub_cancel_left, smul_eq_mul]
      ring
    rw [htay, add_sub_cancel_left] at hrem
    rw [hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hx'mem : x' ∈ Set.Icc (c - B) (c + B) := by
      have h1 : x' ∈ Set.uIcc c (c + u) := ⟨hx'.1.le, hx'.2.le⟩
      rw [abs_le] at hu
      rcases le_total c (c + u) with hle | hle
      · rw [Set.uIcc_of_le hle] at h1
        exact ⟨by linarith [h1.1, hB], by linarith [h1.2, hu.2]⟩
      · rw [Set.uIcc_of_ge hle] at h1
        exact ⟨by linarith [h1.1, hu.1], by linarith [h1.2, hB]⟩
    have hMx' : |iteratedDeriv (k + 1) Real.tanh x'| ≤ max M₀ 0 := by
      have hbd : |iteratedDeriv (k + 1) Real.tanh x'| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using hM₀ x' hx'mem
      exact hbd.trans (le_max_left M₀ 0)
    have hfac1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    calc |iteratedDeriv (k + 1) Real.tanh x'| * |u| ^ (k + 1) / ((k + 1).factorial : ℝ)
        ≤ |iteratedDeriv (k + 1) Real.tanh x'| * |u| ^ (k + 1) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac1
      _ = |iteratedDeriv (k + 1) Real.tanh x'| * |u| ^ (k + 1) := div_one _
      _ ≤ max M₀ 0 * |u| ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hMx' (pow_nonneg (abs_nonneg u) _)

/-- Uniform approximation of the monomial `t ↦ t ^ k` on `[-R, R]` (`0 < R`) by a finite linear
combination of shifted-and-scaled `Real.tanh` ridge units `t ↦ Real.tanh (a j * t + b j)`. -/
theorem exists_tanh_linComb_approx_pow (k : ℕ) {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : ℕ) (a b α : Fin w → ℝ),
      ∀ t ∈ Set.Icc (-R) R, |(∑ j : Fin w, α j * Real.tanh (a j * t + b j)) - t ^ k| < ε := by
  obtain ⟨c, hc⟩ := exists_iteratedDeriv_tanh_ne_zero k
  set B : ℝ := ((k : ℝ) + 1) * R
  have hBpos : 0 < B := by positivity
  obtain ⟨M, hM0, hrem⟩ := tanh_taylor_remainder_bound c k hBpos.le
  let E : ℝ → ℝ := fun u ↦ Real.tanh (c + u) -
    ∑ i ∈ Finset.range (k + 1), (i.factorial : ℝ)⁻¹ * iteratedDeriv i Real.tanh c * u ^ i
  set K_const : ℝ := (2 : ℝ) ^ k * M * B ^ (k + 1) / |iteratedDeriv k Real.tanh c|
  have hK0 : 0 ≤ K_const := by positivity
  set h : ℝ := min 1 ((ε / 2) / (K_const + 1))
  have hhpos : 0 < h := lt_min zero_lt_one (by positivity)
  have hhle1 : h ≤ 1 := min_le_left _ _
  set D : ℝ := iteratedDeriv k Real.tanh c * h ^ k
  have hDne : D ≠ 0 := mul_ne_zero hc (pow_ne_zero k hhpos.ne')
  refine ⟨k + 1, fun j ↦ (j.val : ℝ) * h, fun _ ↦ c,
    fun j ↦ ((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) / D, fun t ht ↦ ?_⟩
  let φ : ℝ → ℝ := fun r ↦ Real.tanh (c + r * (h * t))
  let polyLow : ℝ → ℝ := fun r ↦
    ∑ i ∈ Finset.range k, ((i.factorial : ℝ)⁻¹ * iteratedDeriv i Real.tanh c * (h * t) ^ i) * r ^ i
  let polyTop : ℝ → ℝ := fun r ↦
    ((k.factorial : ℝ)⁻¹ * iteratedDeriv k Real.tanh c * (h * t) ^ k) • (r ^ k)
  let remFun : ℝ → ℝ := fun r ↦ E (r * (h * t))
  have hdecomp : φ = (polyLow + polyTop) + remFun := by
    ext r
    simp only [φ, polyLow, polyTop, remFun, E, Pi.add_apply, smul_eq_mul]
    rw [Finset.sum_range_succ]
    have hpow_eq (i : ℕ) : (r * (h * t)) ^ i = (h * t) ^ i * r ^ i := by ring
    have hsum_eq :
        (∑ i ∈ Finset.range k,
          (i.factorial : ℝ)⁻¹ * iteratedDeriv i Real.tanh c * (r * (h * t)) ^ i) =
        ∑ i ∈ Finset.range k,
          ((i.factorial : ℝ)⁻¹ * iteratedDeriv i Real.tanh c * (h * t) ^ i) * r ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpow_eq]; ring
    rw [hsum_eq, hpow_eq k]
    ring
  have hlow0 : (Δ_[(1 : ℝ)]^[k] polyLow) 0 = 0 := by
    have := fwdDiff_iter_sum_mul_pow_eq_zero (n := k)
      (fun i ↦ (i.factorial : ℝ)⁻¹ * iteratedDeriv i Real.tanh c * (h * t) ^ i)
    exact congrFun this 0
  have htop_val : (Δ_[(1 : ℝ)]^[k] polyTop) 0 = D * t ^ k := by
    change (Δ_[(1 : ℝ)]^[k] (((k.factorial : ℝ)⁻¹ * iteratedDeriv k Real.tanh c * (h * t) ^ k) •
      fun r : ℝ ↦ r ^ k)) 0 = _
    rw [fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial, Pi.smul_apply, Pi.natCast_apply,
      smul_eq_mul]
    simp only [D]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
    field_simp [hfac]
    ring
  have hφ_sum : (Δ_[(1 : ℝ)]^[k] φ) 0 =
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) *
          Real.tanh (((j.val : ℝ) * h) * t + c) := by
    rw [fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [φ, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    congr 2
    ring
  have hrem_sum : (Δ_[(1 : ℝ)]^[k] remFun) 0 =
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) * E ((j.val : ℝ) * (h * t)) := by
    rw [fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [remFun, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
  have hiter_eq : (Δ_[(1 : ℝ)]^[k] φ) 0 = D * t ^ k + (Δ_[(1 : ℝ)]^[k] remFun) 0 := by
    rw [hdecomp, fwdDiff_iter_add, fwdDiff_iter_add]
    simp only [Pi.add_apply, hlow0, htop_val, zero_add]
  have herr_eq :
      (∑ j : Fin (k + 1),
        (((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) / D) *
          Real.tanh (((j.val : ℝ) * h) * t + c)) - t ^ k =
      ((Δ_[(1 : ℝ)]^[k] remFun) 0) / D := by
    have hsum_div :
        (∑ j : Fin (k + 1),
          (((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) / D) *
            Real.tanh (((j.val : ℝ) * h) * t + c)) =
        ((Δ_[(1 : ℝ)]^[k] φ) 0) / D := by
      rw [hφ_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum_div, hiter_eq, add_div, mul_div_cancel_left₀ _ hDne, add_sub_cancel_left]
  rw [herr_eq, hrem_sum, abs_div]
  have ht_abs : |t| ≤ R := abs_le.mpr ht
  have hterm_bd (j : Fin (k + 1)) :
      |((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) * E ((j.val : ℝ) * (h * t))| ≤
        (k.choose j.val : ℝ) * (M * (B * h) ^ (k + 1)) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hjle : (j.val : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast j.isLt.le
    have hu_le_Bh : |(j.val : ℝ) * (h * t)| ≤ B * h := by
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos hhpos]
      calc (j.val : ℝ) * (h * |t|)
          = ((j.val : ℝ) * |t|) * h := by ring
        _ ≤ (((k : ℝ) + 1) * R) * h := by gcongr
    have hu_le_B : |(j.val : ℝ) * (h * t)| ≤ B :=
      hu_le_Bh.trans (mul_le_of_le_one_right hBpos.le hhle1)
    exact (hrem _ hu_le_B).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_le_Bh _) hM0)
  have hsum_choose : (∑ j : Fin (k + 1), (k.choose j.val : ℝ)) = (2 : ℝ) ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (k.choose j : ℝ))]
    exact_mod_cast Nat.sum_range_choose k
  have hnum_bd :
      |∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) * E ((j.val : ℝ) * (h * t))| ≤
      (2 : ℝ) ^ k * M * B ^ (k + 1) * h ^ (k + 1) := by
    calc |∑ j : Fin (k + 1),
            ((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) * E ((j.val : ℝ) * (h * t))|
        ≤ ∑ j : Fin (k + 1),
            |((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) * E ((j.val : ℝ) * (h * t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (k + 1), (k.choose j.val : ℝ) * (M * (B * h) ^ (k + 1)) :=
          Finset.sum_le_sum fun j _ ↦ hterm_bd j
      _ = (∑ j : Fin (k + 1), (k.choose j.val : ℝ)) * (M * (B * h) ^ (k + 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ k * M * B ^ (k + 1) * h ^ (k + 1) := by
          rw [hsum_choose, mul_pow]
          ring
  have hD_abs : |D| = |iteratedDeriv k Real.tanh c| * h ^ k := by
    simp only [D, abs_mul, abs_pow, abs_of_pos hhpos]
  have hD_pos : 0 < |D| := abs_pos.mpr hDne
  have hquot_eq :
      ((2 : ℝ) ^ k * M * B ^ (k + 1) * h ^ (k + 1)) / |D| = K_const * h := by
    rw [hD_abs]
    have hhk : h ^ k ≠ 0 := pow_ne_zero k hhpos.ne'
    have hhc : |iteratedDeriv k Real.tanh c| ≠ 0 := abs_ne_zero.mpr hc
    simp only [K_const]
    field_simp [hhk, hhc]
    ring
  have hhlt : h ≤ (ε / 2) / (K_const + 1) := min_le_right _ _
  calc |∑ j : Fin (k + 1),
          ((-1 : ℝ) ^ (k - j.val) * (k.choose j.val : ℝ)) * E ((j.val : ℝ) * (h * t))| / |D|
      ≤ ((2 : ℝ) ^ k * M * B ^ (k + 1) * h ^ (k + 1)) / |D| :=
        div_le_div_of_nonneg_right hnum_bd hD_pos.le
    _ = K_const * h := hquot_eq
    _ ≤ K_const * ((ε / 2) / (K_const + 1)) := mul_le_mul_of_nonneg_left hhlt hK0
    _ < (K_const + 1) * ((ε / 2) / (K_const + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one K_const) (by positivity)
    _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
    _ < ε := half_lt_self hε

end MonomialSynthesis

/-! ### Step 3: Exact Subset-Sum Polarization and Ridge-Power Span of Polynomials -/

section Polarization

/-- Exact polarization identity expressing `k! * ∏ r : Fin k, y r` as a signed sum of `k`-th
powers of subset sums `∑ r ∈ S, y r`. -/
theorem polarization_prod_eq_sum_pow {k : ℕ} (y : Fin k → ℝ) :
    (k.factorial : ℝ) * ∏ r : Fin k, y r =
      ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * (∑ r ∈ S, y r) ^ k := by
  have hpow (S : Finset (Fin k)) :
      (∑ r ∈ S, y r) ^ k =
        ∑ σ : Fin k → Fin k, if (∀ i, σ i ∈ S) then ∏ i : Fin k, y (σ i) else 0 := by
    have hsub : (∑ r ∈ S, y r) = ∑ r : Fin k, if r ∈ S then y r else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext r
      simp
    rw [hsub]
    have hexp : (∑ r : Fin k, if r ∈ S then y r else 0) ^ k =
        ∏ _i : Fin k, (∑ r : Fin k, if r ∈ S then y r else 0) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hexp, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : ∀ i, σ i ∈ S
    · rw [ite_eq_left hσ]
      exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hσ i)
    · rw [ite_eq_right hσ]
      push Not at hσ
      obtain ⟨i₀, hi₀⟩ := hσ
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (σ : Fin k → Fin k) :
      (∑ S : Finset (Fin k),
        (-1 : ℝ) ^ (k - S.card) * (if ∀ i, σ i ∈ S then ∏ i : Fin k, y (σ i) else 0)) =
      if Function.Bijective σ then ∏ r : Fin k, y r else 0 := by
    have hfactor :
        (∑ S : Finset (Fin k),
          (-1 : ℝ) ^ (k - S.card) * (if ∀ i, σ i ∈ S then ∏ i : Fin k, y (σ i) else 0)) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ Finset.univ.image σ ⊆ S),
          (-1 : ℝ) ^ (k - S.card)) * ∏ i : Fin k, y (σ i) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hsub_iff : Finset.univ.image σ ⊆ S ↔ ∀ i, σ i ∈ S := by
        simpa using Finset.image_subset_iff (s := Finset.univ) (t := S) (f := σ)
      by_cases hcond : ∀ i, σ i ∈ S
      · have hcond' : Finset.univ.image σ ⊆ S := hsub_iff.mpr hcond
        simp [hcond, hcond']
      · have hcond' : ¬ Finset.univ.image σ ⊆ S := mt hsub_iff.mp hcond
        simp [hcond, hcond']
    rw [hfactor]
    let I : Finset (Fin k) := Finset.univ.image σ
    let A : Finset (Fin k) := Finset.univ \ I
    have hdisj : Disjoint I A := disjoint_sdiff_self_right
    have hunion : I ∪ A = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
    have hcard_sum : I.card + A.card = k := by
      have h1 := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have hbij_powerset :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ I ⊆ S), (-1 : ℝ) ^ (k - S.card)) =
        ∑ T ∈ A.powerset, (-1 : ℝ) ^ (A.card - T.card) := by
      refine Finset.sum_bij (fun S _ ↦ S \ I) ?_ ?_ ?_ ?_
      · intro S _
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
        rw [← Finset.union_sdiff_of_subset hS₁, ← Finset.union_sdiff_of_subset hS₂, heq]
      · intro T hT
        rw [Finset.mem_powerset] at hT
        have hdisjT : Disjoint I T := Disjoint.mono_right hT hdisj
        refine ⟨I ∪ T, ?_, Finset.union_sdiff_cancel_left hdisjT⟩
        simp
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hScard : S.card = I.card + (S \ I).card := by
          have := Finset.card_union_of_disjoint (disjoint_sdiff_self_right : Disjoint I (S \ I))
          rwa [Finset.union_sdiff_of_subset hS] at this
        have hsub_eq : k - S.card = A.card - (S \ I).card := by omega
        rw [hsub_eq]
    have halt :
        (∑ T ∈ A.powerset, (-1 : ℝ) ^ (A.card - T.card)) = if A.card = 0 then 1 else 0 := by
      rw [Finset.sum_powerset]
      have hstep :
          (∑ m ∈ Finset.range (A.card + 1),
            ∑ T ∈ A.powersetCard m, (-1 : ℝ) ^ (A.card - T.card)) =
          ∑ m ∈ Finset.range (A.card + 1),
            (1 : ℝ) ^ m * (-1 : ℝ) ^ (A.card - m) * (A.card.choose m : ℝ) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hc :
            (∑ T ∈ A.powersetCard m, (-1 : ℝ) ^ (A.card - T.card)) =
            ∑ _T ∈ A.powersetCard m, (-1 : ℝ) ^ (A.card - m) :=
          Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
        rw [hc, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, one_pow, one_mul,
          mul_comm]
      rw [hstep, ← add_pow, add_neg_cancel]
      rcases Nat.eq_zero_or_pos A.card with h0 | hpos
      · simp [h0]
      · simp [hpos.ne', zero_pow hpos.ne']
    rw [hbij_powerset, halt]
    have hA0_iff : A.card = 0 ↔ Function.Bijective σ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro hsub
        have hsurj : Function.Surjective σ := fun b ↦ by
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hsub (Finset.mem_univ b))
          exact ⟨a, ha⟩
        exact Finite.surjective_iff_bijective.mp hsurj
      · intro hbij b _
        obtain ⟨a, rfl⟩ := hbij.2 b
        exact Finset.mem_image_of_mem σ (Finset.mem_univ a)
    by_cases hbij : Function.Bijective σ
    · have hA0 : A.card = 0 := hA0_iff.mpr hbij
      rw [ite_eq_left hA0, ite_eq_left hbij, one_mul]
      let e : Equiv.Perm (Fin k) := Equiv.ofBijective σ hbij
      exact Equiv.prod_comp e y
    · have hAne : ¬ A.card = 0 := mt hA0_iff.mp hbij
      rw [ite_eq_right hAne, ite_eq_right hbij, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hcount :
      (∑ _σ ∈ Finset.univ.filter (fun σ : Fin k → Fin k ↦ Function.Bijective σ),
        ∏ r : Fin k, y r) =
      ∑ _e : Equiv.Perm (Fin k), ∏ r : Fin k, y r := by
    refine Finset.sum_bij (fun σ hσ ↦ Equiv.ofBijective σ (Finset.mem_filter.mp hσ).2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro σ₁ _ σ₂ _ heq
      funext i
      exact Equiv.congr_fun heq i
    · intro e _
      exact ⟨⇑e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩, by ext i; rfl⟩
    · intro _ _; rfl
  rw [hcount, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private def ridgePowConstGenerators (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {fun _ ↦ 1} ∪
    {f | ∃ (k : ℕ) (_ : 1 ≤ k) (v : Fin d → ℝ),
      f = fun x ↦ (∑ q : Fin d, v q * x q) ^ k}

private lemma mvPolynomial_mem_span_listProd (d : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    p ∈ Submodule.span ℝ {q : MvPolynomial (Fin d) ℝ |
      ∃ l : List (Fin d), q = (l.map MvPolynomial.X).prod} := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ Submodule.span ℝ
        {q | ∃ l : List (Fin d), q = (l.map MvPolynomial.X).prod} :=
      Submodule.subset_span ⟨[], by simp⟩
    have ha : MvPolynomial.C a = a • (1 : MvPolynomial (Fin d) ℝ) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [ha]
    exact Submodule.smul_mem _ a h1
  | add p₁ p₂ hp₁ hp₂ => exact Submodule.add_mem _ hp₁ hp₂
  | mul_X q i hq =>
    induction hq using Submodule.span_induction with
    | mem r hr =>
      rcases hr with ⟨l, rfl⟩
      refine Submodule.subset_span ⟨l ++ [i], ?_⟩
      simp [List.prod_append]
    | zero => simp
    | add r₁ r₂ _ _ ih₁ ih₂ =>
      rw [add_mul]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c r _ ih =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c ih

private lemma mvPolynomial_eval_mem_span_ridgePow (d : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) ∈
      Submodule.span ℝ (ridgePowConstGenerators d) := by
  let ev : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
    { toFun := fun q x ↦ MvPolynomial.eval x.ofLp q
      map_add' := fun q₁ q₂ ↦ funext fun _ ↦ map_add _ q₁ q₂
      map_smul' := fun c q ↦ funext fun _ ↦ by
        simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  change ev p ∈ _
  have hmem := Submodule.mem_map_of_mem (f := ev) (mvPolynomial_mem_span_listProd d p)
  rw [Submodule.map_span] at hmem
  refine (Submodule.span_le.mpr ?_) hmem
  rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
  cases l with
  | nil =>
    refine Submodule.subset_span (Or.inl ?_)
    ext x
    simp [ev]
  | cons head tail =>
    set l' := head :: tail
    set k := l'.length
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le tail.length)
    have hlist_eval : ∀ (m : List (Fin d)) (x : EuclideanSpace ℝ (Fin d)),
        MvPolynomial.eval x.ofLp (m.map MvPolynomial.X).prod =
          ∏ r : Fin m.length, x (m.get r) := by
      intro m x
      induction m with
      | nil => simp
      | cons a m ih => simp [Fin.prod_univ_succ, ih]
    have hprod_eval (x : EuclideanSpace ℝ (Fin d)) :
        ev (l'.map MvPolynomial.X).prod x = ∏ r : Fin k, x (l'.get r) :=
      hlist_eval l' x
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
    have hlin (S : Finset (Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
        ∑ r ∈ S, x (l'.get r) =
          ∑ q : Fin d, ((S.filter fun r ↦ l'.get r = q).card : ℝ) * x q := by
      have h1 : ∀ r ∈ S, x (l'.get r) =
          ∑ q : Fin d, (if l'.get r = q then (1 : ℝ) else 0) * x q := fun r _ ↦ by
        rw [Finset.sum_eq_single (l'.get r)]
        · simp
        · intro q _ hq
          rw [ite_eq_right hq.symm, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfn_eq :
        ev (l'.map MvPolynomial.X).prod =
          ∑ S : Finset (Fin k),
            ((k.factorial : ℝ)⁻¹ * (-1 : ℝ) ^ (k - S.card)) •
              (fun x : EuclideanSpace ℝ (Fin d) ↦
                (∑ q : Fin d, ((S.filter fun r ↦ l'.get r = q).card : ℝ) * x q) ^ k) := by
      ext x
      rw [hprod_eval x, Finset.sum_apply]
      have hpol := polarization_prod_eq_sum_pow (fun r : Fin k ↦ x (l'.get r))
      have hdiv : ∏ r : Fin k, x (l'.get r) =
          (k.factorial : ℝ)⁻¹ *
            ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * (∑ r ∈ S, x (l'.get r)) ^ k := by
        rw [← hpol, inv_mul_cancel_left₀ hfac_ne]
      rw [hdiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, hlin S x]
      ring
    rw [hfn_eq]
    refine Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ?_))
    exact ⟨k, hk1, fun q ↦ ((S.filter fun r ↦ l'.get r = q).card : ℝ), rfl⟩

end Polarization

/-! ### Step 4: Stone–Weierstrass and Universal Approximation Theorems -/

section UniversalApproximation

/-- Multivariate Stone–Weierstrass theorem on an arbitrary compact subset of
`EuclideanSpace ℝ (Fin d)`: every real-valued function continuous on `K` can be uniformly
approximated on `K` by a multivariate polynomial. -/
theorem exists_mvPolynomial_approx_on_compact (d : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ x ∈ K, |MvPolynomial.eval x.ofLp p - f x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coordMap (i : Fin d) : C(K, ℝ) :=
    ⟨fun x : K ↦ (x : EuclideanSpace ℝ (Fin d)) i,
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal)⟩
  let φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] C(K, ℝ) := MvPolynomial.aeval coordMap
  let A : Subalgebra ℝ C(K, ℝ) := φ.range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : EuclideanSpace ℝ (Fin d)).ofLp ≠ (y : EuclideanSpace ℝ (Fin d)).ofLp :=
      fun heq ↦ hxy (Subtype.ext (WithLp.ofLp_injective 2 heq))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨_, ⟨φ (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    simpa [φ, coordMap] using hi
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hsep (K.domRestrict f) hf.domRestrict ε hε
  obtain ⟨p, hp⟩ := g.property
  refine ⟨p, fun x hx ↦ ?_⟩
  have hφ : ∀ q : MvPolynomial (Fin d) ℝ, (φ q) ⟨x, hx⟩ = MvPolynomial.eval x.ofLp q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X q₁ i ih => simp [map_mul, ih, φ, coordMap]
  have hval : (g : C(K, ℝ)) ⟨x, hx⟩ = MvPolynomial.eval x.ofLp p :=
    (congrFun (congrArg DFunLike.coe hp.symm) ⟨x, hx⟩).trans (hφ p)
  have hg_x := hg ⟨x, hx⟩
  rw [Real.norm_eq_abs, hval] at hg_x
  exact hg_x

private def singleHiddenScalarRealizable (d : ℕ) (a : ℝ → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {g | ∃ (w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ),
    g = (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).realizeEuclidScalar a rfl rfl}
  zero_mem' := ⟨0, 0, 0, 0, 0, by
    ext x
    simp⟩
  add_mem' := by
    rintro _ _ ⟨w₁, W₁, b₁, u₁, c₁, rfl⟩ ⟨w₂, W₂, b₂, u₂, c₂, rfl⟩
    refine ⟨w₁ + w₂,
      Matrix.of (fun j k ↦ Fin.addCases (fun i ↦ W₁ i k) (fun i ↦ W₂ i k) j),
      Fin.append b₁ b₂, Fin.append u₁ u₂, c₁ + c₂, ?_⟩
    ext x
    change (singleHiddenScalarANN d w₁ W₁ b₁ u₁ c₁).realizeEuclidScalar a rfl rfl x +
        (singleHiddenScalarANN d w₂ W₂ b₂ u₂ c₂).realizeEuclidScalar a rfl rfl x =
      (singleHiddenScalarANN d (w₁ + w₂)
        (Matrix.of (fun j k ↦ Fin.addCases (fun i ↦ W₁ i k) (fun i ↦ W₂ i k) j))
        (Fin.append b₁ b₂) (Fin.append u₁ u₂) (c₁ + c₂)).realizeEuclidScalar a rfl rfl x
    rw [singleHiddenScalarANN_realizeEuclidScalar_coord,
      singleHiddenScalarANN_realizeEuclidScalar_coord,
      singleHiddenScalarANN_realizeEuclidScalar_coord, Fin.sum_univ_add]
    simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
      Fin.append_right]
    ring
  smul_mem' := by
    rintro r _ ⟨w, W₁, b₁, w₂, b₂, rfl⟩
    refine ⟨w, W₁, b₁, r • w₂, r * b₂, ?_⟩
    ext x
    change r * (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).realizeEuclidScalar a rfl rfl x =
      (singleHiddenScalarANN d w W₁ b₁ (r • w₂) (r * b₂)).realizeEuclidScalar a rfl rfl x
    rw [singleHiddenScalarANN_realizeEuclidScalar_coord,
      singleHiddenScalarANN_realizeEuclidScalar_coord]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma const_mem_singleHiddenScalarRealizable (d : ℕ) (a : ℝ → ℝ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ singleHiddenScalarRealizable d a :=
  ⟨0, 0, 0, 0, c, by ext x; simp⟩

private lemma linComb_ridge_mem_singleHiddenScalarRealizable (d w : ℕ) (a : ℝ → ℝ)
    (v : Fin d → ℝ) (s b α : Fin w → ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin w, α j * a (s j * (∑ q : Fin d, v q * x q) + b j)) ∈
      singleHiddenScalarRealizable d a := by
  refine ⟨w, Matrix.of (fun j q ↦ s j * v q), b, α, 0, ?_⟩
  ext x
  rw [singleHiddenScalarANN_realizeEuclidScalar_coord]
  simp only [Matrix.of_apply, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun q _ ↦ by ring

private lemma exists_singleHiddenScalarRealizable_approx_span (d : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hS : ∀ g ∈ S, ∀ η > 0, ∃ h ∈ singleHiddenScalarRealizable d Real.tanh,
      ∀ x ∈ K, |h x - g x| < η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ Submodule.span ℝ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ singleHiddenScalarRealizable d Real.tanh, ∀ x ∈ K, |h x - f x| < ε := by
  induction hf using Submodule.span_induction generalizing ε with
  | mem g hg => exact hS g hg ε hε
  | zero =>
    refine ⟨0, zero_mem _, fun x _ ↦ ?_⟩
    simpa using hε
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨h₁, hh₁, hb₁⟩ := ih₁ (half_pos hε)
    obtain ⟨h₂, hh₂, hb₂⟩ := ih₂ (half_pos hε)
    refine ⟨h₁ + h₂, add_mem hh₁ hh₂, fun x hx ↦ ?_⟩
    change |(h₁ x + h₂ x) - (g₁ x + g₂ x)| < ε
    have htri : |(h₁ x + h₂ x) - (g₁ x + g₂ x)| ≤ |h₁ x - g₁ x| + |h₂ x - g₂ x| := by
      rw [show (h₁ x + h₂ x) - (g₁ x + g₂ x) = (h₁ x - g₁ x) + (h₂ x - g₂ x) by ring]
      exact abs_add_le _ _
    linarith [hb₁ x hx, hb₂ x hx]
  | smul c g _ ih =>
    have hden : 0 < |c| + 1 := by positivity
    obtain ⟨h, hh, hb⟩ := ih (div_pos hε hden)
    refine ⟨c • h, Submodule.smul_mem _ c hh, fun x hx ↦ ?_⟩
    change |c * h x - c * g x| < ε
    rw [← mul_sub, abs_mul]
    calc |c| * |h x - g x|
        ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (hb x hx).le (abs_nonneg c)
      _ < (|c| + 1) * (ε / (|c| + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one |c|) (div_pos hε hden)
      _ = ε := mul_div_cancel₀ ε hden.ne'

/-- Concrete-parameter universal approximation theorem for single-hidden-layer `Real.tanh`
networks on arbitrary compact subsets of `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_singleHiddenScalarANN_params_tanh_approx (d : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ w₂ : Fin w → ℝ) (b₂ : ℝ),
      ∀ x ∈ K,
        |(singleHiddenScalarANN d w W₁ b₁ w₂ b₂).realizeEuclidScalar Real.tanh rfl rfl x -
          f x| < ε := by
  obtain ⟨p, hp⟩ := exists_mvPolynomial_approx_on_compact d hK hf (half_pos hε)
  have hgen : ∀ g ∈ ridgePowConstGenerators d, ∀ η > 0,
      ∃ h ∈ singleHiddenScalarRealizable d Real.tanh, ∀ x ∈ K, |h x - g x| < η := by
    rintro g (rfl | ⟨k, _, v, rfl⟩) η hη
    · refine ⟨fun _ ↦ 1, const_mem_singleHiddenScalarRealizable d Real.tanh 1, fun _ _ ↦ ?_⟩
      simpa using hη
    · have hlin_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ q : Fin d, v q * x q) := by
        fun_prop
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hlin_cont.continuousOn
      set R : ℝ := max B 1
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
      obtain ⟨w, a, b, α, happrox⟩ := exists_tanh_linComb_approx_pow k hRpos hη
      refine ⟨_, linComb_ridge_mem_singleHiddenScalarRealizable d w Real.tanh v a b α,
        fun x hx ↦ ?_⟩
      have hB_abs : |∑ q : Fin d, v q * x q| ≤ B := by
        simpa [Real.norm_eq_abs] using hB x hx
      have hmemR : (∑ q : Fin d, v q * x q) ∈ Set.Icc (-R) R :=
        abs_le.mp (hB_abs.trans (le_max_left B 1))
      exact happrox _ hmemR
  obtain ⟨h, ⟨w, W₁, b₁, w₂, b₂, rfl⟩, hh⟩ := exists_singleHiddenScalarRealizable_approx_span d
    hgen (mvPolynomial_eval_mem_span_ridgePow d p) (half_pos hε)
  refine ⟨w, W₁, b₁, w₂, b₂, fun x hx ↦ ?_⟩
  set g := (singleHiddenScalarANN d w W₁ b₁ w₂ b₂).realizeEuclidScalar Real.tanh rfl rfl
  calc |g x - f x|
      = |(g x - MvPolynomial.eval x.ofLp p) + (MvPolynomial.eval x.ofLp p - f x)| := by ring_nf
    _ ≤ |g x - MvPolynomial.eval x.ofLp p| + |MvPolynomial.eval x.ofLp p - f x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hh x hx) (hp x hx)
    _ = ε := add_halves ε

/-- Universal approximation theorem for single-hidden-layer scalar `Real.tanh` networks on
arbitrary compact subsets `K : Set (EuclideanSpace ℝ (Fin d))`. -/
theorem exists_singleHiddenScalarANN_tanh_approx (d : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ANN, ∃ (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ x ∈ K, |Φ.realizeEuclidScalar Real.tanh hin hout x - f x| < ε := by
  obtain ⟨w, W₁, b₁, w₂, b₂, happrox⟩ :=
    exists_singleHiddenScalarANN_params_tanh_approx d hK hf hε
  exact ⟨singleHiddenScalarANN d w W₁ b₁ w₂ b₂, rfl, rfl, rfl, happrox⟩

/-- Concrete-parameter coordinatewise universal approximation theorem for single-hidden-layer
multi-output `Real.tanh` networks mapping `EuclideanSpace ℝ (Fin d)` to
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_singleHiddenVecANN_params_tanh_approx_pi (d n : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : ℕ) (W₁ : Matrix (Fin w) (Fin d) ℝ) (b₁ : Fin w → ℝ)
      (W₂ : Matrix (Fin n) (Fin w) ℝ) (b₂ : Fin n → ℝ),
      ∀ x ∈ K, ∀ i : Fin n,
        |(singleHiddenVecANN d n w W₁ b₁ W₂ b₂).realizeEuclid Real.tanh rfl rfl x i -
          f x i| < ε := by
  have hcoord (i : Fin n) : ContinuousOn (fun x ↦ f x i) K :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hf
  choose w W₁ b₁ w₂ b₂ happrox using fun i : Fin n ↦
    exists_singleHiddenScalarANN_params_tanh_approx d hK (hcoord i) hε
  let Wtot : ℕ := ∑ i : Fin n, w i
  let e : (Σ i : Fin n, Fin (w i)) ≃ Fin Wtot := finSigmaFinEquiv
  let W₁_tot : Matrix (Fin Wtot) (Fin d) ℝ :=
    Matrix.of fun k q ↦ W₁ (e.symm k).1 (e.symm k).2 q
  let b₁_tot : Fin Wtot → ℝ := fun k ↦ b₁ (e.symm k).1 (e.symm k).2
  let W₂_tot : Matrix (Fin n) (Fin Wtot) ℝ :=
    Matrix.of fun i k ↦ if h : (e.symm k).1 = i then w₂ i (h ▸ (e.symm k).2) else 0
  refine ⟨Wtot, W₁_tot, b₁_tot, W₂_tot, b₂, fun x hx i ↦ ?_⟩
  have heval :
      (singleHiddenVecANN d n Wtot W₁_tot b₁_tot W₂_tot b₂).realizeEuclid Real.tanh rfl rfl x i =
      (singleHiddenScalarANN d (w i) (W₁ i) (b₁ i) (w₂ i) (b₂ i)).realizeEuclidScalar Real.tanh
        rfl rfl x := by
    rw [singleHiddenVecANN_realizeEuclid_apply_coord,
      singleHiddenScalarANN_realizeEuclidScalar_coord]
    congr 1
    rw [← e.sum_comp, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [W₂_tot, W₁_tot, b₁_tot, Matrix.of_apply]
      rw [e.symm_apply_apply ⟨i, j⟩]
      simp
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [W₂_tot, Matrix.of_apply]
      rw [e.symm_apply_apply ⟨i', j⟩]
      simp [hi']
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [heval]
  exact happrox i x hx

/-- Coordinatewise universal approximation theorem for single-hidden-layer multi-output
`Real.tanh` networks on arbitrary compact subsets `K : Set (EuclideanSpace ℝ (Fin d))`. -/
theorem exists_singleHiddenVecANN_tanh_approx_pi (d n : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ANN, ∃ (hin : Φ.inDim = d) (hout : Φ.outDim = n),
      Φ.length = 2 ∧
      ∀ x ∈ K, ∀ i : Fin n, |Φ.realizeEuclid Real.tanh hin hout x i - f x i| < ε := by
  obtain ⟨w, W₁, b₁, W₂, b₂, happrox⟩ :=
    exists_singleHiddenVecANN_params_tanh_approx_pi d n hK hf hε
  exact ⟨singleHiddenVecANN d n w W₁ b₁ W₂ b₂, rfl, rfl, rfl, happrox⟩

/-- Euclidean-norm universal approximation theorem for single-hidden-layer multi-output
`Real.tanh` networks on arbitrary compact subsets `K : Set (EuclideanSpace ℝ (Fin d))`. -/
theorem exists_singleHiddenVecANN_tanh_approx (d n : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ANN, ∃ (hin : Φ.inDim = d) (hout : Φ.outDim = n),
      Φ.length = 2 ∧ ∀ x ∈ K, ‖Φ.realizeEuclid Real.tanh hin hout x - f x‖ < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨singleHiddenVecANN d 0 0 0 0 0 0, rfl, rfl, rfl, fun x _ ↦ ?_⟩
    rw [EuclideanSpace.norm_eq]
    simpa using hε
  · have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    obtain ⟨Φ, hin, hout, hlen, hpi⟩ :=
      exists_singleHiddenVecANN_tanh_approx_pi d n hK hf (div_pos hε hsqrt)
    refine ⟨Φ, hin, hout, hlen, fun x hx ↦ ?_⟩
    have hsq_lt : ‖Φ.realizeEuclid Real.tanh hin hout x - f x‖ ^ 2 < ε ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
      calc ∑ i : Fin n, (Φ.realizeEuclid Real.tanh hin hout x i - f x i) ^ 2
          < ∑ _i : Fin n, (ε / Real.sqrt (n : ℝ)) ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
            have hi := hpi x hx i
            exact sq_lt_sq.mpr (by rwa [abs_of_pos (div_pos hε hsqrt)])
        _ = (n : ℝ) * (ε ^ 2 / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
              Real.sq_sqrt (Nat.cast_nonneg n)]
        _ = ε ^ 2 := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
    nlinarith [norm_nonneg (Φ.realizeEuclid Real.tanh hin hout x - f x)]

/-- Coordinatewise universal approximation theorem for `ANN.realizeEuclidVec` (`n = d`) using
single-hidden-layer `Real.tanh` networks on compact subsets of `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_singleHiddenEuclidVec_tanh_approx_pi (d : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ANN, ∃ (hin : Φ.inDim = d) (hout : Φ.outDim = d),
      Φ.length = 2 ∧
      ∀ x ∈ K, ∀ i : Fin d, |Φ.realizeEuclidVec Real.tanh hin hout x i - f x i| < ε :=
  exists_singleHiddenVecANN_tanh_approx_pi d d hK hf hε

/-- Euclidean-norm universal approximation theorem for `ANN.realizeEuclidVec` (`n = d`) using
single-hidden-layer `Real.tanh` networks on compact subsets of `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_singleHiddenEuclidVec_tanh_approx (d : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ANN, ∃ (hin : Φ.inDim = d) (hout : Φ.outDim = d),
      Φ.length = 2 ∧ ∀ x ∈ K, ‖Φ.realizeEuclidVec Real.tanh hin hout x - f x‖ < ε :=
  exists_singleHiddenVecANN_tanh_approx d d hK hf hε

end UniversalApproximation

/-! ### Non-Vacuity and Compactness-Sharpness Witnesses -/

section Witnesses

/-- Active positive witness on `EuclideanSpace ℝ (Fin 1)`: on the compact unit interval
`K = {x | x 0 ∈ Set.Icc 0 1}`, the non-differentiable continuous tent target
`x ↦ |x 0 - 1 / 2|` is uniformly approximated within `1 / 10` by a smooth (`ContDiff ℝ ⊤`)
depth-2 `Real.tanh` network. -/
theorem exists_singleHiddenScalarANN_tanh_approx_unitInterval :
    ∃ Φ : ANN, ∃ (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧
      ContDiff ℝ ⊤ (Φ.realizeEuclidScalar Real.tanh hin hout) ∧
      ∀ x ∈ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1},
        |Φ.realizeEuclidScalar Real.tanh hin hout x - (|x 0 - 1 / 2|)| < 1 / 10 := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  have hKeq : K = (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨x 0, hx, ?_⟩
      ext i
      fin_cases i
      rfl
    · rintro ⟨t, ht, rfl⟩
      exact ht
  have hK : IsCompact K := by
    rw [hKeq]
    exact isCompact_Icc.image
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id))
  have hf : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0 - 1 / 2|) :=
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).sub continuous_const).abs
  obtain ⟨Φ, hin, hout, hlen, happrox⟩ :=
    exists_singleHiddenScalarANN_tanh_approx 1 hK hf.continuousOn (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨Φ, hin, hout, hlen, Φ.contDiff_realizeEuclidScalar_tanh hin hout, happrox⟩

/-- Global boundedness of `Real.tanh`-activated network realizations of depth `2 ≤ Φ.length`
(at least one hidden layer) across all of `Fin Φ.inDim → ℝ`. -/
theorem exists_bound_realize_tanh_of_two_le_length (Φ : ANN) (hL : 2 ≤ Φ.length) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin Φ.inDim → ℝ, ∀ i : Fin Φ.outDim,
      |Φ.realize Real.tanh x i| ≤ M := by
  rcases Φ with ⟨m, n, c⟩
  match c with
  | .single _ =>
    simp only [ANN.length_mk, ANNChain.length_single] at hL
    omega
  | @ANNChain.cons _ l₁ _ head tail =>
    let Q : Set (Fin l₁ → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
    have hQ : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hmemQ (x : Fin m → ℝ) : multidimAct Real.tanh (head.eval x) ∈ Q := fun j _ ↦
      abs_le.mp (abs_tanh_le_one _)
    have hcont : Continuous (tail.realize Real.tanh) :=
      tail.continuous_realize (contDiff_tanh (k := (0 : ℕ))).continuous
    obtain ⟨M₀, hM₀⟩ := hQ.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun x i ↦ ?_⟩
    have hnorm := hM₀ (multidimAct Real.tanh (head.eval x)) (hmemQ x)
    calc |ANN.realize ⟨m, n, ANNChain.cons head tail⟩ Real.tanh x i|
        = |tail.realize Real.tanh (multidimAct Real.tanh (head.eval x)) i| := rfl
      _ ≤ ‖tail.realize Real.tanh (multidimAct Real.tanh (head.eval x))‖ := by
          simpa [Real.norm_eq_abs] using
            norm_le_pi_norm (tail.realize Real.tanh (multidimAct Real.tanh (head.eval x))) i
      _ ≤ M₀ := hnorm
      _ ≤ max M₀ 0 := le_max_left _ _

/-- Every `Real.tanh`-activated scalar Euclidean realization of depth `2 ≤ Φ.length` is globally
bounded on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_bound_realizeEuclidScalar_tanh_of_two_le_length (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (hL : 2 ≤ Φ.length) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      |Φ.realizeEuclidScalar Real.tanh hin hout x| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_realize_tanh_of_two_le_length Φ hL
  refine ⟨M, hM0, fun x ↦ ?_⟩
  rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply]
  exact hM (castVec hin x.ofLp) ((0 : Fin 1).cast hout.symm)

/-- Compactness-sharpness counterexample for hidden-layer `Real.tanh` networks: for `1 ≤ d`, the
continuous coordinate projection `x ↦ x ⟨0, hd⟩` cannot be uniformly approximated within `1` on
non-compact `Set.univ` by any `Real.tanh`-activated `ANN` of depth `2 ≤ Φ.length`. -/
theorem not_exists_ann_two_le_length_tanh_approx_coord_univ {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ Φ : ANN, ∃ (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      2 ≤ Φ.length ∧
      ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        |Φ.realizeEuclidScalar Real.tanh hin hout x - x ⟨0, hd⟩| < 1 := by
  rintro ⟨Φ, hin, hout, hL, happrox⟩
  obtain ⟨M, hM0, hM⟩ := exists_bound_realizeEuclidScalar_tanh_of_two_le_length Φ hin hout hL
  let i₀ : Fin d := ⟨0, hd⟩
  let x : EuclideanSpace ℝ (Fin d) := (M + 2) • EuclideanSpace.single i₀ (1 : ℝ)
  have hx0 : x i₀ = M + 2 := by simp [x, i₀]
  have hlt := happrox x (Set.mem_univ x)
  have hbd := hM x
  rw [hx0] at hlt
  have htri : M + 2 ≤ |Φ.realizeEuclidScalar Real.tanh hin hout x| +
      |Φ.realizeEuclidScalar Real.tanh hin hout x - (M + 2)| := by
    calc M + 2
        = |Φ.realizeEuclidScalar Real.tanh hin hout x -
            (Φ.realizeEuclidScalar Real.tanh hin hout x - (M + 2))| := by
            rw [sub_sub_cancel, abs_of_pos (by linarith)]
      _ ≤ |Φ.realizeEuclidScalar Real.tanh hin hout x| +
            |Φ.realizeEuclidScalar Real.tanh hin hout x - (M + 2)| := abs_sub _ _
  linarith

/-- Specialization of compactness sharpness to single-hidden-layer (`Φ.length = 2`) `Real.tanh`
networks: dropping `IsCompact K` in `exists_singleHiddenScalarANN_tanh_approx` fails on `Set.univ`
for `1 ≤ d` and `f x = x ⟨0, hd⟩`. -/
theorem not_exists_singleHiddenScalarANN_tanh_approx_coord_univ {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ Φ : ANN, ∃ (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧
      ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        |Φ.realizeEuclidScalar Real.tanh hin hout x - x ⟨0, hd⟩| < 1 := by
  rintro ⟨Φ, hin, hout, hL, happrox⟩
  exact not_exists_ann_two_le_length_tanh_approx_coord_univ hd ⟨Φ, hin, hout, hL.ge, happrox⟩

/-- Arbitrary-depth compactness sharpness: even allowing depth-1 (unactivated affine) networks,
for `1 ≤ d` the continuous quadratic `x ↦ (x ⟨0, hd⟩) ^ 2` cannot be uniformly approximated within
`1` on non-compact `Set.univ` by any `Real.tanh`-activated `ANN` of any depth. -/
theorem not_exists_ann_tanh_approx_sq_coord_univ {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ Φ : ANN, ∃ (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        |Φ.realizeEuclidScalar Real.tanh hin hout x - (x ⟨0, hd⟩) ^ 2| < 1 := by
  rintro ⟨⟨m, n, c⟩, hin, hout, happrox⟩
  dsimp only at hin hout
  rcases hin.symm with rfl
  rcases hout with rfl
  let i₀ : Fin d := ⟨0, hd⟩
  by_cases hL : 2 ≤ (ANN.mk d 1 c).length
  · obtain ⟨M, hM0, hM⟩ :=
      exists_bound_realizeEuclidScalar_tanh_of_two_le_length ⟨d, 1, c⟩ rfl rfl hL
    let x : EuclideanSpace ℝ (Fin d) := (M + 2) • EuclideanSpace.single i₀ (1 : ℝ)
    have hx0 : x i₀ = M + 2 := by simp [x, i₀]
    have hlt := happrox x (Set.mem_univ x)
    have hbd := hM x
    rw [hx0] at hlt
    have hsq : M + 2 ≤ (M + 2) ^ 2 := by nlinarith
    have htri : (M + 2) ^ 2 ≤ |(ANN.mk d 1 c).realizeEuclidScalar Real.tanh rfl rfl x| +
        |(ANN.mk d 1 c).realizeEuclidScalar Real.tanh rfl rfl x - (M + 2) ^ 2| := by
      calc (M + 2) ^ 2
          = |(ANN.mk d 1 c).realizeEuclidScalar Real.tanh rfl rfl x -
              ((ANN.mk d 1 c).realizeEuclidScalar Real.tanh rfl rfl x - (M + 2) ^ 2)| := by
              rw [sub_sub_cancel, abs_of_pos (by positivity)]
        _ ≤ _ := abs_sub _ _
    linarith
  · have hL1 : (ANN.mk d 1 c).length = 1 := by have := (ANN.mk d 1 c).one_le_length; omega
    cases c with
    | cons _ tail =>
      have := tail.one_le_length
      change tail.length + 1 = 1 at hL1
      omega
    | single L =>
      let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
      have hlin (t : ℝ) :
          (ANN.mk d 1 (ANNChain.single L)).realizeEuclidScalar Real.tanh rfl rfl (t • e₀) =
            L.weight 0 i₀ * t + L.bias 0 := by
        simp only [ANN.realizeEuclidScalar_apply, ANN.realizeAt_rfl, ANN.realize_mk,
          ANNChain.realize_single, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
        congr 1
        rw [Finset.sum_eq_single i₀]
        · simp [e₀]
        · intro j _ hj; simp [e₀, hj]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      set a := L.weight 0 i₀
      set b := L.bias 0
      set t := |a| + |b| + 3
      have ht0 : (t • e₀) i₀ = t := by simp [e₀]
      have hlt := happrox (t • e₀) (Set.mem_univ _)
      rw [hlin t, ht0] at hlt
      have htpos : 1 ≤ t := by simp only [t]; linarith [abs_nonneg a, abs_nonneg b]
      have hab : a * t + b ≤ (|a| + |b|) * t := by
        have hat : a * t ≤ |a| * t := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith)
        have hbt : b ≤ |b| * t :=
          (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg b) htpos)
        linarith
      have hgap : (|a| + |b|) * t + 2 ≤ t ^ 2 := by
        simp only [t]
        nlinarith [abs_nonneg a, abs_nonneg b]
      rw [abs_lt] at hlt
      linarith

end Witnesses

end NeuralNetwork
