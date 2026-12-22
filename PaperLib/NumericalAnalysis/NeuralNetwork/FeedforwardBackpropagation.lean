module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Feedforward

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Reverse-Mode Backpropagation for Multilayer Feedforward Neural Networks

This module proves exact reverse-mode automatic differentiation (backpropagation) across arbitrary
depth `k` for real multilayer feedforward neural networks `FeedforwardNet ℝ k`, together with
squared-error loss calculus, chain-rule partial derivatives with respect to weights, biases, and
intermediate layer activations, and flat parameter-space Fréchet derivatives. All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.NeuralNetwork.FeedforwardNet.squaredErrorCost`: squared Euclidean loss
  `∑ j, (a j - y j) ^ 2`.
* `PaperLib.NeuralNetwork.FeedforwardNet.DifferentiableAlong`: differentiability of each layer
  activation `A.activation ℓ` at every realized pre-activation `A.preActivation θ a₀ ℓ j`.
* `PaperLib.NeuralNetwork.FeedforwardNet.activationSensitivity`: backward recursion computing the
  partial derivatives `∂L / ∂a_u^{(m)}` for every layer `0 ≤ m ≤ k`.
* `PaperLib.NeuralNetwork.FeedforwardNet.backpropError`: local backpropagated error signal
  `δ_j^{(ℓ+1)} = σ_{ℓ+1}'(z_j^{(ℓ+1)}) * (∂L / ∂a_j^{(ℓ+1)})`.
* `PaperLib.NeuralNetwork.FeedforwardNet.lossGrad`: flattened gradient vector of an arbitrary
  differentiable loss on `A.ParameterIndex`.
* `PaperLib.NeuralNetwork.FeedforwardNet.layerCost`,
  `PaperLib.NeuralNetwork.FeedforwardNet.outputCost`: squared-error cost at an arbitrary layer `m`
  and at the output layer `k`.
* `PaperLib.NeuralNetwork.FeedforwardNet.outputCostGrad`: flat gradient vector on `A.ParameterIndex`
  assembling all weight and bias partial derivatives of `outputCost`.

## Main results

* `PaperLib.NeuralNetwork.FeedforwardNet.hasFDerivAt_comp_evalFrom`: Fréchet derivative of
  `L ∘ A.evalFrom θ m` at `A.evalLayer θ a₀ m` for every layer `0 ≤ m ≤ k`.
* `PaperLib.NeuralNetwork.FeedforwardNet.hasDerivAt_activation`,
  `PaperLib.NeuralNetwork.FeedforwardNet.hasDerivAt_weight`,
  `PaperLib.NeuralNetwork.FeedforwardNet.hasDerivAt_bias`: exact partial derivatives of a composed
  differentiable loss `L` with respect to any layer activation, connection weight, or neuron bias.
* `PaperLib.NeuralNetwork.FeedforwardNet.hasFDerivAt_parameterVec`: joint Fréchet derivative with
  respect to the full flattened parameter vector `p : A.ParameterIndex → ℝ`.
* `PaperLib.NeuralNetwork.FeedforwardNet.hasDerivAt_outputCost_weight`,
  `PaperLib.NeuralNetwork.FeedforwardNet.hasDerivAt_outputCost_bias`,
  `PaperLib.NeuralNetwork.FeedforwardNet.hasDerivAt_outputCost_activation`,
  `PaperLib.NeuralNetwork.FeedforwardNet.hasDerivAt_layerCost_weight`,
  `PaperLib.NeuralNetwork.FeedforwardNet.hasDerivAt_layerCost_bias`,
  `PaperLib.NeuralNetwork.FeedforwardNet.hasDerivAt_layerCost_prev_activation`: squared-error
  backpropagation formulas and chain-rule factorizations.

## References

* R. Hecht-Nielsen, *Theory of the Backpropagation Neural Network*, in *Neural Networks for
  Perception*, Academic Press, 1992, 65–93, doi:10.1016/B978-0-12-741252-8.50010-8.
* C. F. Higham and D. J. Higham, *Deep Learning: An Introduction for Applied Mathematicians*,
  SIAM Review 61 (2019), no. 4, 860–891, doi:10.1137/18M1165748.
* M. Anthony and P. L. Bartlett, *Neural Network Learning: Theoretical Foundations*, Cambridge
  University Press, 2009, ISBN 978-0-521-11862-0.
* Mee Seong Im, Venkat R. Dasari, *Computational complexity reduction of deep neural networks*,
  arXiv:2207.14620 (2022) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped BigOperators

namespace PaperLib
namespace NeuralNetwork
namespace FeedforwardNet

section SquaredError

/-- Squared-error cost `∑ j, (a j - y j) ^ 2` between activation vector `a` and target vector
`y`. -/
def squaredErrorCost {m : ℕ} (a y : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (a j - y j) ^ 2

/-- Coordinate-sum expression for `squaredErrorCost`. -/
theorem squaredErrorCost_eq_sum {m : ℕ} (a y : Fin m → ℝ) :
    squaredErrorCost a y = ∑ j : Fin m, (a j - y j) ^ 2 := (rfl)

/-- The squared-error cost is nonnegative. -/
theorem squaredErrorCost_nonneg {m : ℕ} (a y : Fin m → ℝ) :
    0 ≤ squaredErrorCost a y :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (a j - y j)

@[simp]
theorem squaredErrorCost_self {m : ℕ} (y : Fin m → ℝ) :
    squaredErrorCost y y = 0 := by
  simp only [squaredErrorCost, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]

/-- The squared-error cost vanishes if and only if `a = y`. -/
theorem squaredErrorCost_eq_zero_iff {m : ℕ} {a y : Fin m → ℝ} :
    squaredErrorCost a y = 0 ↔ a = y := by
  constructor
  · intro h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (a j - y j))).mp h
    funext j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j (Finset.mem_univ j)))
  · rintro rfl
    exact squaredErrorCost_self a

/-- Auxiliary: derivative of updating coordinate `u` in a product space. -/
private theorem hasFDerivAt_functionUpdate {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (u : ι) :
    HasFDerivAt (Function.update a u)
      (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι ↦ ℝ) u) (a u) := by
  classical
  have hpi : HasFDerivAt (Function.update a u)
      (ContinuousLinearMap.pi fun i : ι ↦
        if i = u then ContinuousLinearMap.id ℝ ℝ else 0) (a u) := by
    rw [hasFDerivAt_pi]
    intro i
    by_cases hi : i = u
    · subst hi
      simp only [↓reduceIte, Function.update_self]
      exact hasFDerivAt_id (a i)
    · simp only [hi, ↓reduceIte, Function.update_of_ne hi]
      exact hasFDerivAt_const (a i) (a u)
  convert hpi using 1
  ext i
  by_cases hi : i = u
  · subst hi
    simp only [ContinuousLinearMap.single_apply, Pi.single_eq_same,
      ContinuousLinearMap.pi_apply, ↓reduceIte, ContinuousLinearMap.id_apply]
  · simp only [ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hi,
      ContinuousLinearMap.pi_apply, hi, ↓reduceIte, zero_apply]

private theorem ite_eq_pi_single {ι : Type*} [DecidableEq ι] (u : ι) :
    (fun j : ι ↦ if u = j then (1 : ℝ) else 0) = Pi.single u 1 := by
  funext j
  by_cases h : j = u
  · subst h; simp only [↓reduceIte, Pi.single_eq_same]
  · simp only [Ne.symm h, ↓reduceIte, Pi.single_eq_of_ne h]

/-- Auxiliary: coordinate scalar derivative from a Fréchet derivative on `Fin n → ℝ`. -/
private theorem hasDerivAt_update_of_hasFDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {df : (Fin n → ℝ) →L[ℝ] ℝ} {a : Fin n → ℝ} (hf : HasFDerivAt f df a) (u : Fin n) :
    HasDerivAt (fun t ↦ f (Function.update a u t)) (df (Pi.single u 1)) (a u) := by
  have hupd := hasFDerivAt_functionUpdate a u
  have hf' : HasFDerivAt f df (Function.update a u (a u)) := by
    rwa [Function.update_eq_self]
  have hcomp := (hf'.comp (a u) hupd).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.single_apply] using hcomp

/-- Fréchet derivative of the squared-error cost `a ↦ ∑ j, (a j - y j) ^ 2`. -/
theorem hasFDerivAt_squaredErrorCost {m : ℕ} (a y : Fin m → ℝ) :
    HasFDerivAt (fun x ↦ squaredErrorCost x y)
      (∑ j : Fin m,
        (2 * (a j - y j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a := by
  have hfn : (fun x ↦ squaredErrorCost x y) = fun x ↦ ∑ j : Fin m, (x j - y j) ^ 2 :=
    funext fun x ↦ squaredErrorCost_eq_sum x y
  rw [hfn]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hproj : HasFDerivAt (fun x : Fin m → ℝ ↦ x j - y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) a :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt).sub_const (y j)
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (a j - y j)) (a j - y j) := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
      hasDerivAt_pow 2 (a j - y j)
  exact hsq.comp_hasFDerivAt a hproj

/-- Partial derivative of the squared-error cost with respect to activation `a_j`:
`∂C / ∂a_j = 2 * (a_j - y_j)`. -/
theorem hasDerivAt_squaredErrorCost_coord {m : ℕ} (a y : Fin m → ℝ) (j : Fin m) :
    HasDerivAt (fun t ↦ squaredErrorCost (Function.update a j t) y)
      (2 * (a j - y j)) (a j) := by
  have h := hasDerivAt_update_of_hasFDerivAt (hasFDerivAt_squaredErrorCost a y) j
  convert h using 1
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, mul_one]
  · intro i _ hij
    simp only [Pi.single_eq_of_ne hij, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Closed-form `deriv` of `squaredErrorCost` with respect to coordinate `a_j`. -/
theorem deriv_squaredErrorCost_coord {m : ℕ} (a y : Fin m → ℝ) (j : Fin m) :
    deriv (fun t ↦ squaredErrorCost (Function.update a j t) y) (a j) = 2 * (a j - y j) :=
  (hasDerivAt_squaredErrorCost_coord a y j).deriv

end SquaredError

section Backprop

variable {k : ℕ}

/-- Smoothness hypothesis for reverse-mode differentiation along the trajectory `(θ, a₀)`: every
layer activation `A.activation ℓ` is differentiable at every realized pre-activation
`A.preActivation θ a₀ ℓ j`. -/
def DifferentiableAlong (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) : Prop :=
  ∀ (ℓ : Fin k) (j : Fin (A.width ℓ.succ)),
    DifferentiableAt ℝ (A.activation ℓ) (A.preActivation θ a₀ ℓ j)

/-- Globally differentiable layer activations satisfy `DifferentiableAlong` along every trajectory.
-/
theorem differentiableAlong_of_differentiable (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (h : ∀ ℓ : Fin k, Differentiable ℝ (A.activation ℓ)) :
    A.DifferentiableAlong θ a₀ :=
  fun ℓ j ↦ (h ℓ) (A.preActivation θ a₀ ℓ j)

/-- A uniform real logistic-sigmoid network is differentiable along every trajectory `(θ, a₀)`. -/
theorem differentiableAlong_uniform_sigmoid (width : Fin (k + 1) → ℕ)
    (θ : (uniform width Real.sigmoid).Parameters) (a₀ : Fin (width 0) → ℝ) :
    (uniform width Real.sigmoid).DifferentiableAlong θ a₀ :=
  differentiableAlong_of_differentiable _ θ a₀ fun _ ↦ differentiable_sigmoid

/-- Backward-recursive sensitivity vectors `∂L / ∂a^{(m)}` for `0 ≤ m ≤ k`, initialized at
`gOut : Fin (A.width (Fin.last k)) → ℝ` on the output layer and propagated via
`(∂L / ∂a^{(ℓ)})_u = ∑_j W_{j,u}^{(ℓ)} * σ_{ℓ+1}'(z_j^{(ℓ+1)}) * (∂L / ∂a^{(ℓ+1)})_j`. -/
noncomputable def activationSensitivity (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (gOut : Fin (A.width (Fin.last k)) → ℝ) :
    (m : Fin (k + 1)) → Fin (A.width m) → ℝ :=
  Fin.reverseInduction gOut fun ℓ g u ↦
    ∑ j : Fin (A.width ℓ.succ),
      (θ ℓ).1 j u * (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j) * g j)

/-- Local backpropagated error signal (adjoint pre-activation sensitivity)
`δ_j^{(ℓ+1)} = σ_{ℓ+1}'(z_j^{(ℓ+1)}) * (∂L / ∂a_j^{(ℓ+1)})` at layer `ℓ + 1`. -/
noncomputable def backpropError (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (gOut : Fin (A.width (Fin.last k)) → ℝ) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) : ℝ :=
  deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j) *
    A.activationSensitivity θ a₀ gOut ℓ.succ j

@[simp]
theorem activationSensitivity_last (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (gOut : Fin (A.width (Fin.last k)) → ℝ) :
    A.activationSensitivity θ a₀ gOut (Fin.last k) = gOut := by
  simp only [activationSensitivity, Fin.reverseInduction_last]

/-- Multi-path backward recurrence expressing the sensitivity with respect to neuron `u` in layer
`ℓ` as a sum over all neurons `j` in layer `ℓ + 1`. -/
theorem activationSensitivity_castSucc (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (gOut : Fin (A.width (Fin.last k)) → ℝ) (ℓ : Fin k)
    (u : Fin (A.width ℓ.castSucc)) :
    A.activationSensitivity θ a₀ gOut ℓ.castSucc u =
      ∑ j : Fin (A.width ℓ.succ), (θ ℓ).1 j u * A.backpropError θ a₀ gOut ℓ j := by
  simp only [activationSensitivity, Fin.reverseInduction_castSucc, backpropError]

/-- Matrix-transpose form of backpropagation: `∂L / ∂a^{(ℓ)} = (W^{(ℓ)})ᵀ *ᵥ δ^{(ℓ+1)}`. -/
theorem activationSensitivity_castSucc_eq_transpose_mulVec (A : FeedforwardNet ℝ k)
    (θ : A.Parameters) (a₀ : Fin (A.width 0) → ℝ) (gOut : Fin (A.width (Fin.last k)) → ℝ)
    (ℓ : Fin k) :
    A.activationSensitivity θ a₀ gOut ℓ.castSucc =
      (θ ℓ).1ᵀ *ᵥ A.backpropError θ a₀ gOut ℓ := by
  funext u
  rw [activationSensitivity_castSucc]
  simp only [mulVec, dotProduct, transpose_apply]

/-- Auxiliary: Fréchet derivative of a single layer `A.stepLayer θ ℓ` with respect to its input
activation vector `a`. -/
private theorem hasFDerivAt_stepLayer_input (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k)
    (hℓ : ∀ j : Fin (A.width ℓ.succ),
      DifferentiableAt ℝ (A.activation ℓ) (A.preActivation θ a₀ ℓ j)) :
    HasFDerivAt (A.stepLayer θ ℓ)
      (ContinuousLinearMap.pi fun j : Fin (A.width ℓ.succ) ↦
        deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j) •
          (∑ u : Fin (A.width ℓ.castSucc),
            (θ ℓ).1 j u •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (A.width ℓ.castSucc) ↦ ℝ) u))
      (A.evalLayer θ a₀ ℓ.castSucc) := by
  rw [hasFDerivAt_pi]
  intro j
  have haff :
      HasFDerivAt (fun a : Fin (A.width ℓ.castSucc) → ℝ ↦ ∑ u, (θ ℓ).1 j u * a u + (θ ℓ).2 j)
        (∑ u : Fin (A.width ℓ.castSucc),
          (θ ℓ).1 j u •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (A.width ℓ.castSucc) ↦ ℝ) u)
        (A.evalLayer θ a₀ ℓ.castSucc) := by
    have hsum :
        HasFDerivAt (fun a : Fin (A.width ℓ.castSucc) → ℝ ↦ ∑ u, (θ ℓ).1 j u * a u)
          (∑ u : Fin (A.width ℓ.castSucc),
            (θ ℓ).1 j u •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (A.width ℓ.castSucc) ↦ ℝ) u)
          (A.evalLayer θ a₀ ℓ.castSucc) :=
      HasFDerivAt.fun_sum fun u _ ↦
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (A.width ℓ.castSucc) ↦ ℝ) u).hasFDerivAt).const_mul ((θ ℓ).1 j u)
    exact hsum.add_const ((θ ℓ).2 j)
  have hact : HasDerivAt (A.activation ℓ)
      (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j))
      ((fun a : Fin (A.width ℓ.castSucc) → ℝ ↦ ∑ u, (θ ℓ).1 j u * a u + (θ ℓ).2 j)
        (A.evalLayer θ a₀ ℓ.castSucc)) := by
    simpa only [← A.preActivation_coord θ a₀ ℓ j] using (hℓ j).hasDerivAt
  have hc := hact.comp_hasFDerivAt (A.evalLayer θ a₀ ℓ.castSucc) haff
  have hfn : (fun a ↦ A.stepLayer θ ℓ a j) =
      A.activation ℓ ∘ fun a : Fin (A.width ℓ.castSucc) → ℝ ↦
        ∑ u, (θ ℓ).1 j u * a u + (θ ℓ).2 j :=
    funext fun a ↦ A.stepLayer_coord θ ℓ a j
  rwa [← hfn] at hc

/-- Reverse-mode Fréchet derivative theorem across all layers `0 ≤ m ≤ k`: for any loss `L`
differentiable at the output `A.eval θ a₀`, the composition `a ↦ L (A.evalFrom θ m a)` has Fréchet
derivative `v ↦ ∑ u, activationSensitivity m u * v u` at `A.evalLayer θ a₀ m`. -/
theorem hasFDerivAt_comp_evalFrom (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) {L : (Fin (A.width (Fin.last k)) → ℝ) → ℝ}
    {dL : (Fin (A.width (Fin.last k)) → ℝ) →L[ℝ] ℝ} (hdiff : A.DifferentiableAlong θ a₀)
    (hL : HasFDerivAt L dL (A.eval θ a₀)) (m : Fin (k + 1)) :
    HasFDerivAt (fun a ↦ L (A.evalFrom θ m a))
      (∑ u : Fin (A.width m),
        A.activationSensitivity θ a₀ (fun j ↦ dL (Pi.single j 1)) m u •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (A.width m) ↦ ℝ) u)
      (A.evalLayer θ a₀ m) := by
  induction m using Fin.reverseInduction with
  | last =>
    have hdL :
        dL = ∑ u : Fin (A.width (Fin.last k)),
          dL (Pi.single u 1) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (A.width (Fin.last k)) ↦ ℝ) u := by
      ext v
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      conv_lhs => rw [pi_eq_sum_univ v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_smul, smul_eq_mul, ite_eq_pi_single u, mul_comm]
    simpa only [evalFrom_last, activationSensitivity_last, ← eval_eq_evalLayer_last, ← hdL] using
      hL
  | cast ℓ ih =>
    have hstep := A.hasFDerivAt_stepLayer_input θ a₀ ℓ (hdiff ℓ)
    have hih : HasFDerivAt (fun a ↦ L (A.evalFrom θ ℓ.succ a))
        (∑ j : Fin (A.width ℓ.succ),
          A.activationSensitivity θ a₀ (fun r ↦ dL (Pi.single r 1)) ℓ.succ j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (A.width ℓ.succ) ↦ ℝ) j)
        (A.stepLayer θ ℓ (A.evalLayer θ a₀ ℓ.castSucc)) := by
      simpa only [← evalLayer_succ_eq_stepLayer] using ih
    have hcomp := hih.comp (A.evalLayer θ a₀ ℓ.castSucc) hstep
    simp only [Function.comp_def, ← evalFrom_castSucc] at hcomp
    convert hcomp using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, smul_eq_mul,
      activationSensitivity_castSucc, backpropError]
    calc
      ∑ u : Fin (A.width ℓ.castSucc),
          (∑ j : Fin (A.width ℓ.succ),
            (θ ℓ).1 j u *
              (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j) *
                A.activationSensitivity θ a₀ (fun r ↦ dL (Pi.single r 1)) ℓ.succ j)) * v u
        = ∑ u : Fin (A.width ℓ.castSucc), ∑ j : Fin (A.width ℓ.succ),
            A.activationSensitivity θ a₀ (fun r ↦ dL (Pi.single r 1)) ℓ.succ j *
              (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j) * ((θ ℓ).1 j u * v u)) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin (A.width ℓ.succ),
            A.activationSensitivity θ a₀ (fun r ↦ dL (Pi.single r 1)) ℓ.succ j *
              (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j) *
                ∑ u : Fin (A.width ℓ.castSucc), (θ ℓ).1 j u * v u) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Partial derivative of `L ∘ A.evalFrom θ m` with respect to a single activation `a_u^{(m)}`
at any layer `0 ≤ m ≤ k`. -/
theorem hasDerivAt_activation (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) {L : (Fin (A.width (Fin.last k)) → ℝ) → ℝ}
    {dL : (Fin (A.width (Fin.last k)) → ℝ) →L[ℝ] ℝ} (hdiff : A.DifferentiableAlong θ a₀)
    (hL : HasFDerivAt L dL (A.eval θ a₀)) (m : Fin (k + 1)) (u : Fin (A.width m)) :
    HasDerivAt (fun t ↦ L (A.evalFrom θ m (Function.update (A.evalLayer θ a₀ m) u t)))
      (A.activationSensitivity θ a₀ (fun j ↦ dL (Pi.single j 1)) m u)
      (A.evalLayer θ a₀ m u) := by
  have h := hasDerivAt_update_of_hasFDerivAt (A.hasFDerivAt_comp_evalFrom θ a₀ hdiff hL m) u
  convert h using 1
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single u]
  · simp only [Pi.single_eq_same, mul_one]
  · intro i _ hiu
    simp only [Pi.single_eq_of_ne hiu, mul_zero]
  · intro hu
    exact (hu (Finset.mem_univ u)).elim

/-- Partial derivative of a pre-activation `z_j^{(ℓ+1)}` with respect to weight `w_{j,u}^{(ℓ)}`:
`∂z_j^{(ℓ+1)} / ∂w_{j,u}^{(ℓ)} = a_u^{(ℓ)}`. -/
theorem hasDerivAt_preActivation_weight (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k) (j : Fin (A.width ℓ.succ))
    (u : Fin (A.width ℓ.castSucc)) :
    HasDerivAt (fun t ↦ A.preActivation (A.updateWeight θ ℓ j u t) a₀ ℓ j)
      (A.evalLayer θ a₀ ℓ.castSucc u) ((θ ℓ).1 j u) := by
  simp only [A.preActivation_updateWeight_same θ a₀ ℓ j u]
  have hsub : HasDerivAt (fun t : ℝ ↦ t - (θ ℓ).1 j u) 1 ((θ ℓ).1 j u) :=
    (hasDerivAt_id' ((θ ℓ).1 j u)).sub_const ((θ ℓ).1 j u)
  simpa only [one_mul] using
    (hsub.mul_const (A.evalLayer θ a₀ ℓ.castSucc u)).const_add (A.preActivation θ a₀ ℓ j)

/-- Partial derivative of a pre-activation `z_j^{(ℓ+1)}` with respect to bias `b_j^{(ℓ)}`:
`∂z_j^{(ℓ+1)} / ∂b_j^{(ℓ)} = 1`. -/
theorem hasDerivAt_preActivation_bias (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) :
    HasDerivAt (fun t ↦ A.preActivation (A.updateBias θ ℓ j t) a₀ ℓ j) 1 ((θ ℓ).2 j) := by
  simp only [A.preActivation_updateBias_same_eq_add_sub θ a₀ ℓ j]
  exact ((hasDerivAt_id' ((θ ℓ).2 j)).sub_const ((θ ℓ).2 j)).const_add (A.preActivation θ a₀ ℓ j)

/-- Partial derivative of a pre-activation `z_j^{(ℓ+1)}` with respect to previous-layer activation
`a_u^{(ℓ)}`: `∂z_j^{(ℓ+1)} / ∂a_u^{(ℓ)} = w_{j,u}^{(ℓ)}`. -/
theorem hasDerivAt_dense_coord {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (a : Fin n → ℝ) (j : Fin m) (u : Fin n) :
    HasDerivAt (fun t ↦ TauCeti.Neuromanifold.dense (W, b) (Function.update a u t) j)
      (W j u) (a u) := by
  have hlin : HasFDerivAt (fun x : Fin n → ℝ ↦ TauCeti.Neuromanifold.dense (W, b) x j)
      (∑ i : Fin n, W j i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) a := by
    have hsum : HasFDerivAt (fun x : Fin n → ℝ ↦ ∑ i : Fin n, W j i * x i)
        (∑ i : Fin n, W j i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) a :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt).const_mul
          (W j i)
    have hfn : (fun x : Fin n → ℝ ↦ TauCeti.Neuromanifold.dense (W, b) x j) =
        fun x ↦ (∑ i : Fin n, W j i * x i) + b j :=
      funext fun x ↦ TauCeti.Neuromanifold.dense_apply_apply W b x j
    rw [hfn]
    exact hsum.add_const (b j)
  have h := hasDerivAt_update_of_hasFDerivAt hlin u
  convert h using 1
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single u]
  · simp only [Pi.single_eq_same, mul_one]
  · intro i _ hiu
    simp only [Pi.single_eq_of_ne hiu, mul_zero]
  · intro hu
    exact (hu (Finset.mem_univ u)).elim

/-- Exact reverse-mode backpropagation formula for any connection weight `w_{j,u}^{(ℓ)}` at any
layer `ℓ : Fin k`:
`∂(L(A.eval θ a₀)) / ∂w_{j,u}^{(ℓ)} = a_u^{(ℓ)} * σ_{ℓ+1}'(z_j^{(ℓ+1)}) * (∂L / ∂a_j^{(ℓ+1)})`. -/
theorem hasDerivAt_weight (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) {L : (Fin (A.width (Fin.last k)) → ℝ) → ℝ}
    {dL : (Fin (A.width (Fin.last k)) → ℝ) →L[ℝ] ℝ} (hdiff : A.DifferentiableAlong θ a₀)
    (hL : HasFDerivAt L dL (A.eval θ a₀)) (ℓ : Fin k) (j : Fin (A.width ℓ.succ))
    (u : Fin (A.width ℓ.castSucc)) :
    HasDerivAt (fun t ↦ L (A.eval (A.updateWeight θ ℓ j u t) a₀))
      (A.evalLayer θ a₀ ℓ.castSucc u *
        A.backpropError θ a₀ (fun r ↦ dL (Pi.single r 1)) ℓ j)
      ((θ ℓ).1 j u) := by
  have hz := A.hasDerivAt_preActivation_weight θ a₀ ℓ j u
  have hσ : HasDerivAt (A.activation ℓ)
      (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j))
      (A.preActivation (A.updateWeight θ ℓ j u ((θ ℓ).1 j u)) a₀ ℓ j) := by
    rw [updateWeight_self]
    exact (hdiff ℓ j).hasDerivAt
  have ha : HasDerivAt
      (fun s ↦ L (A.evalFrom θ ℓ.succ (Function.update (A.evalLayer θ a₀ ℓ.succ) j s)))
      (A.activationSensitivity θ a₀ (fun r ↦ dL (Pi.single r 1)) ℓ.succ j)
      (A.activation ℓ (A.preActivation (A.updateWeight θ ℓ j u ((θ ℓ).1 j u)) a₀ ℓ j)) := by
    rw [updateWeight_self, ← evalLayer_succ_coord]
    exact A.hasDerivAt_activation θ a₀ hdiff hL ℓ.succ j
  have hcomp := (ha.comp _ hσ).comp ((θ ℓ).1 j u) hz
  have hfn : (fun t ↦ L (A.eval (A.updateWeight θ ℓ j u t) a₀)) =
      ((fun s ↦ L (A.evalFrom θ ℓ.succ (Function.update (A.evalLayer θ a₀ ℓ.succ) j s))) ∘
        A.activation ℓ) ∘ (fun t ↦ A.preActivation (A.updateWeight θ ℓ j u t) a₀ ℓ j) := by
    funext t
    simp only [Function.comp_apply, A.eval_updateWeight_eq]
  rw [hfn]
  convert hcomp using 1
  simp only [backpropError]
  ring

/-- Exact reverse-mode backpropagation formula for any neuron bias `b_j^{(ℓ)}` at any layer
`ℓ : Fin k`:
`∂(L(A.eval θ a₀)) / ∂b_j^{(ℓ)} = σ_{ℓ+1}'(z_j^{(ℓ+1)}) * (∂L / ∂a_j^{(ℓ+1)})`. -/
theorem hasDerivAt_bias (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) {L : (Fin (A.width (Fin.last k)) → ℝ) → ℝ}
    {dL : (Fin (A.width (Fin.last k)) → ℝ) →L[ℝ] ℝ} (hdiff : A.DifferentiableAlong θ a₀)
    (hL : HasFDerivAt L dL (A.eval θ a₀)) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) :
    HasDerivAt (fun t ↦ L (A.eval (A.updateBias θ ℓ j t) a₀))
      (A.backpropError θ a₀ (fun r ↦ dL (Pi.single r 1)) ℓ j)
      ((θ ℓ).2 j) := by
  have hz := A.hasDerivAt_preActivation_bias θ a₀ ℓ j
  have hσ : HasDerivAt (A.activation ℓ)
      (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j))
      (A.preActivation (A.updateBias θ ℓ j ((θ ℓ).2 j)) a₀ ℓ j) := by
    rw [updateBias_self]
    exact (hdiff ℓ j).hasDerivAt
  have ha : HasDerivAt
      (fun s ↦ L (A.evalFrom θ ℓ.succ (Function.update (A.evalLayer θ a₀ ℓ.succ) j s)))
      (A.activationSensitivity θ a₀ (fun r ↦ dL (Pi.single r 1)) ℓ.succ j)
      (A.activation ℓ (A.preActivation (A.updateBias θ ℓ j ((θ ℓ).2 j)) a₀ ℓ j)) := by
    rw [updateBias_self, ← evalLayer_succ_coord]
    exact A.hasDerivAt_activation θ a₀ hdiff hL ℓ.succ j
  have hcomp := (ha.comp _ hσ).comp ((θ ℓ).2 j) hz
  have hfn : (fun t ↦ L (A.eval (A.updateBias θ ℓ j t) a₀)) =
      ((fun s ↦ L (A.evalFrom θ ℓ.succ (Function.update (A.evalLayer θ a₀ ℓ.succ) j s))) ∘
        A.activation ℓ) ∘ (fun t ↦ A.preActivation (A.updateBias θ ℓ j t) a₀ ℓ j) := by
    funext t
    simp only [Function.comp_apply, A.eval_updateBias_eq]
  rw [hfn]
  convert hcomp using 1
  simp only [backpropError]
  ring

/-- Flat gradient vector on `A.ParameterIndex` pairing every weight index `(ℓ, j, u)` with
`a_u^{(ℓ)} * δ_j^{(ℓ+1)}` and every bias index `(ℓ, j)` with `δ_j^{(ℓ+1)}`. -/
noncomputable def lossGrad (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (gOut : Fin (A.width (Fin.last k)) → ℝ) :
    A.ParameterIndex → ℝ :=
  Sum.elim
    (fun idx ↦ A.evalLayer θ a₀ idx.1.castSucc idx.2.2 *
      A.backpropError θ a₀ gOut idx.1 idx.2.1)
    (fun idx ↦ A.backpropError θ a₀ gOut idx.1 idx.2)

@[simp]
theorem lossGrad_weight (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (gOut : Fin (A.width (Fin.last k)) → ℝ) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc)) :
    A.lossGrad θ a₀ gOut (Sum.inl ⟨ℓ, j, u⟩) =
      A.evalLayer θ a₀ ℓ.castSucc u * A.backpropError θ a₀ gOut ℓ j := (rfl)

@[simp]
theorem lossGrad_bias (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (gOut : Fin (A.width (Fin.last k)) → ℝ) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) :
    A.lossGrad θ a₀ gOut (Sum.inr ⟨ℓ, j⟩) = A.backpropError θ a₀ gOut ℓ j := (rfl)

/-- Joint Fréchet differentiability of `p ↦ A.evalLayer (A.parameterEquiv.symm p) a₀ m` at
`p = A.parameterEquiv θ`. -/
private theorem hasFDerivAt_evalLayer_paramVec (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (hdiff : A.DifferentiableAlong θ a₀) (m : Fin (k + 1)) :
    ∃ dm : (A.ParameterIndex → ℝ) →L[ℝ] (Fin (A.width m) → ℝ),
      HasFDerivAt (fun p ↦ A.evalLayer (A.parameterEquiv.symm p) a₀ m) dm
        (A.parameterEquiv θ) := by
  induction m using Fin.induction with
  | zero =>
    exact ⟨0, by simpa only [evalLayer_zero] using hasFDerivAt_const a₀ (A.parameterEquiv θ)⟩
  | succ ℓ ih =>
    rcases ih with ⟨dprev, hdprev⟩
    have hcoord : ∀ j : Fin (A.width ℓ.succ),
        ∃ dj : (A.ParameterIndex → ℝ) →L[ℝ] ℝ,
          HasFDerivAt (fun p ↦ A.evalLayer (A.parameterEquiv.symm p) a₀ ℓ.succ j) dj
            (A.parameterEquiv θ) := by
      intro j
      have hsum : DifferentiableAt ℝ
          (fun p : A.ParameterIndex → ℝ ↦
            ∑ u : Fin (A.width ℓ.castSucc),
              p (Sum.inl ⟨ℓ, j, u⟩) *
                A.evalLayer (A.parameterEquiv.symm p) a₀ ℓ.castSucc u)
          (A.parameterEquiv θ) := by
        refine DifferentiableAt.fun_sum fun u _ ↦ ?_
        have hw := (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : A.ParameterIndex ↦ ℝ) (Sum.inl ⟨ℓ, j, u⟩)).differentiableAt
          (x := A.parameterEquiv θ)
        have ha := ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (A.width ℓ.castSucc) ↦ ℝ) u).hasFDerivAt.comp
          (A.parameterEquiv θ) hdprev).differentiableAt
        exact hw.mul ha
      have hds := hsum.hasFDerivAt
      have hb := (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : A.ParameterIndex ↦ ℝ) (Sum.inr ⟨ℓ, j⟩)).hasFDerivAt
        (x := A.parameterEquiv θ)
      have hadd := hds.add hb
      have hfn : (fun p : A.ParameterIndex → ℝ ↦
          A.preActivation (A.parameterEquiv.symm p) a₀ ℓ j) =
          (fun p ↦ ∑ u : Fin (A.width ℓ.castSucc),
            p (Sum.inl ⟨ℓ, j, u⟩) * A.evalLayer (A.parameterEquiv.symm p) a₀ ℓ.castSucc u) +
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : A.ParameterIndex ↦ ℝ) (Sum.inr ⟨ℓ, j⟩)) := by
        funext p
        simp only [preActivation_coord, parameterEquiv_symm_fst, parameterEquiv_symm_snd,
          Pi.add_apply, ContinuousLinearMap.proj_apply]
      rw [← hfn] at hadd
      have hσ : HasDerivAt (A.activation ℓ)
          (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j))
          (A.preActivation (A.parameterEquiv.symm (A.parameterEquiv θ)) a₀ ℓ j) := by
        rw [Equiv.symm_apply_apply]
        exact (hdiff ℓ j).hasDerivAt
      have hj := hσ.comp_hasFDerivAt (A.parameterEquiv θ) hadd
      have heval : (fun p ↦ A.evalLayer (A.parameterEquiv.symm p) a₀ ℓ.succ j) =
          A.activation ℓ ∘ fun p ↦ A.preActivation (A.parameterEquiv.symm p) a₀ ℓ j :=
        funext fun p ↦ A.evalLayer_succ_coord (A.parameterEquiv.symm p) a₀ ℓ j
      rw [← heval] at hj
      exact ⟨_, hj⟩
    choose dj hdj using hcoord
    exact ⟨ContinuousLinearMap.pi dj, hasFDerivAt_pi.mpr hdj⟩

/-- Joint Fréchet derivative of `p ↦ L (A.eval (A.parameterEquiv.symm p) a₀)` with respect to the
entire flattened parameter vector `p : A.ParameterIndex → ℝ`: its directional derivative along `Δ`
is `∑ idx, A.lossGrad θ a₀ gOut idx * Δ idx`. -/
theorem hasFDerivAt_parameterVec (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) {L : (Fin (A.width (Fin.last k)) → ℝ) → ℝ}
    {dL : (Fin (A.width (Fin.last k)) → ℝ) →L[ℝ] ℝ} (hdiff : A.DifferentiableAlong θ a₀)
    (hL : HasFDerivAt L dL (A.eval θ a₀)) :
    HasFDerivAt (fun p ↦ L (A.eval (A.parameterEquiv.symm p) a₀))
      (∑ idx : A.ParameterIndex,
        A.lossGrad θ a₀ (fun r ↦ dL (Pi.single r 1)) idx •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A.ParameterIndex ↦ ℝ) idx)
      (A.parameterEquiv θ) := by
  classical
  rcases A.hasFDerivAt_evalLayer_paramVec θ a₀ hdiff (Fin.last k) with ⟨dout, hdout⟩
  have hL' : HasFDerivAt L dL
      (A.evalLayer (A.parameterEquiv.symm (A.parameterEquiv θ)) a₀ (Fin.last k)) := by
    rw [Equiv.symm_apply_apply, ← eval_eq_evalLayer_last]
    exact hL
  have hcomp : HasFDerivAt (fun p ↦ L (A.eval (A.parameterEquiv.symm p) a₀))
      (dL.comp dout) (A.parameterEquiv θ) := by
    simpa only [Function.comp_def, eval_eq_evalLayer_last] using
      hL'.comp (A.parameterEquiv θ) hdout
  -- Identify every basis coordinate of `dL.comp dout` via the single-parameter derivatives.
  have hbasis : ∀ idx : A.ParameterIndex,
      (dL.comp dout) (Pi.single idx 1) =
        A.lossGrad θ a₀ (fun r ↦ dL (Pi.single r 1)) idx := by
    intro idx
    have hupd := hasFDerivAt_functionUpdate (A.parameterEquiv θ) idx
    have h1 : HasDerivAt
        (fun t ↦ L (A.eval
          (A.parameterEquiv.symm (Function.update (A.parameterEquiv θ) idx t)) a₀))
        ((dL.comp dout) (Pi.single idx 1)) (A.parameterEquiv θ idx) := by
      have hcomp' : HasFDerivAt (fun p ↦ L (A.eval (A.parameterEquiv.symm p) a₀)) (dL.comp dout)
          (Function.update (A.parameterEquiv θ) idx (A.parameterEquiv θ idx)) := by
        rwa [Function.update_eq_self]
      have hc := (hcomp'.comp (A.parameterEquiv θ idx) hupd).hasDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.single_apply] using hc
    rcases idx with ⟨ℓ, j, u⟩ | ⟨ℓ, j⟩
    · have hw := A.hasDerivAt_weight θ a₀ hdiff hL ℓ j u
      have hsymm : ∀ t, A.parameterEquiv.symm
          (Function.update (A.parameterEquiv θ) (Sum.inl ⟨ℓ, j, u⟩) t) =
          A.updateWeight θ ℓ j u t :=
        fun t ↦ A.parameterEquiv.injective (by simp only [Equiv.apply_symm_apply,
          parameterEquiv_updateWeight])
      simp only [hsymm, parameterEquiv_inl] at h1
      rw [lossGrad_weight]
      exact h1.unique hw
    · have hb := A.hasDerivAt_bias θ a₀ hdiff hL ℓ j
      have hsymm : ∀ t, A.parameterEquiv.symm
          (Function.update (A.parameterEquiv θ) (Sum.inr ⟨ℓ, j⟩) t) =
          A.updateBias θ ℓ j t :=
        fun t ↦ A.parameterEquiv.injective (by simp only [Equiv.apply_symm_apply,
          parameterEquiv_updateBias])
      simp only [hsymm, parameterEquiv_inr] at h1
      rw [lossGrad_bias]
      exact h1.unique hb
  convert hcomp using 1
  ext Δ
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  conv_rhs => rw [pi_eq_sum_univ Δ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul, smul_eq_mul, ite_eq_pi_single idx, hbasis idx, mul_comm]

/-! ### Squared-error backpropagation formulas -/

/-- Squared-error cost `C_m = ∑ j, (a_j^{(m)} - y_j) ^ 2` evaluated at layer `m`. -/
def layerCost (A : FeedforwardNet ℝ k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → ℝ)
    (m : Fin (k + 1)) (y : Fin (A.width m) → ℝ) : ℝ :=
  squaredErrorCost (A.evalLayer θ a₀ m) y

/-- Output-layer squared-error cost `C_k = ∑ j, (a_j^{(k)} - y_j) ^ 2`. -/
def outputCost (A : FeedforwardNet ℝ k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → ℝ)
    (y : Fin (A.width (Fin.last k)) → ℝ) : ℝ :=
  squaredErrorCost (A.eval θ a₀) y

/-- Expression of `layerCost` as `squaredErrorCost` at `A.evalLayer θ a₀ m`. -/
theorem layerCost_eq_squaredErrorCost (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (m : Fin (k + 1)) (y : Fin (A.width m) → ℝ) :
    A.layerCost θ a₀ m y = squaredErrorCost (A.evalLayer θ a₀ m) y := (rfl)

/-- Expression of `outputCost` as `squaredErrorCost` at `A.eval θ a₀`. -/
theorem outputCost_eq_squaredErrorCost (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ) :
    A.outputCost θ a₀ y = squaredErrorCost (A.eval θ a₀) y := (rfl)

@[simp]
theorem layerCost_last (A : FeedforwardNet ℝ k) (θ : A.Parameters) (a₀ : Fin (A.width 0) → ℝ)
    (y : Fin (A.width (Fin.last k)) → ℝ) :
    A.layerCost θ a₀ (Fin.last k) y = A.outputCost θ a₀ y := by
  rw [layerCost_eq_squaredErrorCost, outputCost_eq_squaredErrorCost, eval_eq_evalLayer_last]

/-- Backpropagated output-cost error vector `δ_j^{(ℓ+1)}` for squared-error loss against `y`. -/
noncomputable def outputCostError (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) : ℝ :=
  A.backpropError θ a₀ (fun r ↦ 2 * (A.eval θ a₀ r - y r)) ℓ j

/-- Relation between `outputCostError` and general `backpropError`. -/
theorem outputCostError_eq_backpropError (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ) (ℓ : Fin k)
    (j : Fin (A.width ℓ.succ)) :
    A.outputCostError θ a₀ y ℓ j =
      A.backpropError θ a₀ (fun r ↦ 2 * (A.eval θ a₀ r - y r)) ℓ j := (rfl)

/-- Flat gradient vector `∇C_k` of the output squared-error cost across all weights and biases. -/
noncomputable def outputCostGrad (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ) :
    A.ParameterIndex → ℝ :=
  A.lossGrad θ a₀ (fun r ↦ 2 * (A.eval θ a₀ r - y r))

private theorem squaredErrorCost_fderiv_single {m : ℕ} (a y : Fin m → ℝ) (r : Fin m) :
    (∑ j : Fin m,
      (2 * (a j - y j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) (Pi.single r 1) =
      2 * (a r - y r) := by
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · simp only [Pi.single_eq_same, mul_one]
  · intro i _ hir
    simp only [Pi.single_eq_of_ne hir, mul_zero]
  · intro hr
    exact (hr (Finset.mem_univ r)).elim

/-- Partial derivative of `outputCost` with respect to any weight `w_{j,u}^{(ℓ)}` (`ℓ : Fin k`). -/
theorem hasDerivAt_outputCost_weight (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ)
    (hdiff : A.DifferentiableAlong θ a₀) (ℓ : Fin k) (j : Fin (A.width ℓ.succ))
    (u : Fin (A.width ℓ.castSucc)) :
    HasDerivAt (fun t ↦ A.outputCost (A.updateWeight θ ℓ j u t) a₀ y)
      (A.evalLayer θ a₀ ℓ.castSucc u * A.outputCostError θ a₀ y ℓ j)
      ((θ ℓ).1 j u) := by
  have h := A.hasDerivAt_weight θ a₀ hdiff (hasFDerivAt_squaredErrorCost (A.eval θ a₀) y) ℓ j u
  simpa only [outputCost, outputCostError, squaredErrorCost_fderiv_single] using h

/-- Partial derivative of `outputCost` with respect to any bias `b_j^{(ℓ)}` (`ℓ : Fin k`). -/
theorem hasDerivAt_outputCost_bias (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ)
    (hdiff : A.DifferentiableAlong θ a₀) (ℓ : Fin k) (j : Fin (A.width ℓ.succ)) :
    HasDerivAt (fun t ↦ A.outputCost (A.updateBias θ ℓ j t) a₀ y)
      (A.outputCostError θ a₀ y ℓ j)
      ((θ ℓ).2 j) := by
  have h := A.hasDerivAt_bias θ a₀ hdiff (hasFDerivAt_squaredErrorCost (A.eval θ a₀) y) ℓ j
  simpa only [outputCost, outputCostError, squaredErrorCost_fderiv_single] using h

/-- Partial derivative of `outputCost` with respect to any activation `a_u^{(m)}` (`0 ≤ m ≤ k`). -/
theorem hasDerivAt_outputCost_activation (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ)
    (hdiff : A.DifferentiableAlong θ a₀) (m : Fin (k + 1)) (u : Fin (A.width m)) :
    HasDerivAt
      (fun t ↦ squaredErrorCost (A.evalFrom θ m (Function.update (A.evalLayer θ a₀ m) u t)) y)
      (A.activationSensitivity θ a₀ (fun r ↦ 2 * (A.eval θ a₀ r - y r)) m u)
      (A.evalLayer θ a₀ m u) := by
  have h := A.hasDerivAt_activation θ a₀ hdiff (hasFDerivAt_squaredErrorCost (A.eval θ a₀) y) m u
  simpa only [squaredErrorCost_fderiv_single] using h

/-- Full Fréchet derivative of `outputCost` with respect to the flattened parameter vector. -/
theorem hasFDerivAt_outputCost_parameterVec (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last k)) → ℝ)
    (hdiff : A.DifferentiableAlong θ a₀) :
    HasFDerivAt (fun p ↦ A.outputCost (A.parameterEquiv.symm p) a₀ y)
      (∑ idx : A.ParameterIndex,
        A.outputCostGrad θ a₀ y idx •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A.ParameterIndex ↦ ℝ) idx)
      (A.parameterEquiv θ) := by
  have h := A.hasFDerivAt_parameterVec θ a₀ hdiff (hasFDerivAt_squaredErrorCost (A.eval θ a₀) y)
  simpa only [outputCost, outputCostGrad, squaredErrorCost_fderiv_single] using h

/-- Exact partial derivative of the local layer-`ℓ + 1` squared cost `C_{ℓ+1}` with respect to an
incoming weight `w_{j,u}^{(ℓ)}`:
`∂C_{ℓ+1} / ∂w_{j,u}^{(ℓ)} = a_u^{(ℓ)} * σ_{ℓ+1}'(z_j^{(ℓ+1)}) * (2 * (a_j^{(ℓ+1)} - y_j))`. -/
theorem hasDerivAt_layerCost_weight (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k) (y : Fin (A.width ℓ.succ) → ℝ)
    (j : Fin (A.width ℓ.succ)) (u : Fin (A.width ℓ.castSucc))
    (hσ : DifferentiableAt ℝ (A.activation ℓ) (A.preActivation θ a₀ ℓ j)) :
    HasDerivAt (fun t ↦ A.layerCost (A.updateWeight θ ℓ j u t) a₀ ℓ.succ y)
      (A.evalLayer θ a₀ ℓ.castSucc u *
        deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j) *
        (2 * (A.evalLayer θ a₀ ℓ.succ j - y j)))
      ((θ ℓ).1 j u) := by
  have hz := A.hasDerivAt_preActivation_weight θ a₀ ℓ j u
  have hact : HasDerivAt (A.activation ℓ)
      (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j))
      (A.preActivation (A.updateWeight θ ℓ j u ((θ ℓ).1 j u)) a₀ ℓ j) := by
    rw [updateWeight_self]
    exact hσ.hasDerivAt
  have hcost : HasDerivAt
      (fun s ↦ squaredErrorCost (Function.update (A.evalLayer θ a₀ ℓ.succ) j s) y)
      (2 * (A.evalLayer θ a₀ ℓ.succ j - y j))
      (A.activation ℓ (A.preActivation (A.updateWeight θ ℓ j u ((θ ℓ).1 j u)) a₀ ℓ j)) := by
    rw [updateWeight_self, ← evalLayer_succ_coord]
    exact hasDerivAt_squaredErrorCost_coord (A.evalLayer θ a₀ ℓ.succ) y j
  have hcomp := (hcost.comp _ hact).comp ((θ ℓ).1 j u) hz
  have hfn : (fun t ↦ A.layerCost (A.updateWeight θ ℓ j u t) a₀ ℓ.succ y) =
      ((fun s ↦ squaredErrorCost (Function.update (A.evalLayer θ a₀ ℓ.succ) j s) y) ∘
        A.activation ℓ) ∘ (fun t ↦ A.preActivation (A.updateWeight θ ℓ j u t) a₀ ℓ j) := by
    funext t
    simp only [Function.comp_apply, layerCost, A.evalLayer_succ_updateWeight]
  rw [hfn]
  convert hcomp using 1
  ring

/-- Exact partial derivative of the local layer-`ℓ + 1` squared cost `C_{ℓ+1}` with respect to bias
`b_j^{(ℓ)}`: `∂C_{ℓ+1} / ∂b_j^{(ℓ)} = σ_{ℓ+1}'(z_j^{(ℓ+1)}) * (2 * (a_j^{(ℓ+1)} - y_j))`. -/
theorem hasDerivAt_layerCost_bias (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k) (y : Fin (A.width ℓ.succ) → ℝ)
    (j : Fin (A.width ℓ.succ))
    (hσ : DifferentiableAt ℝ (A.activation ℓ) (A.preActivation θ a₀ ℓ j)) :
    HasDerivAt (fun t ↦ A.layerCost (A.updateBias θ ℓ j t) a₀ ℓ.succ y)
      (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j) *
        (2 * (A.evalLayer θ a₀ ℓ.succ j - y j)))
      ((θ ℓ).2 j) := by
  have hz := A.hasDerivAt_preActivation_bias θ a₀ ℓ j
  have hact : HasDerivAt (A.activation ℓ)
      (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j))
      (A.preActivation (A.updateBias θ ℓ j ((θ ℓ).2 j)) a₀ ℓ j) := by
    rw [updateBias_self]
    exact hσ.hasDerivAt
  have hcost : HasDerivAt
      (fun s ↦ squaredErrorCost (Function.update (A.evalLayer θ a₀ ℓ.succ) j s) y)
      (2 * (A.evalLayer θ a₀ ℓ.succ j - y j))
      (A.activation ℓ (A.preActivation (A.updateBias θ ℓ j ((θ ℓ).2 j)) a₀ ℓ j)) := by
    rw [updateBias_self, ← evalLayer_succ_coord]
    exact hasDerivAt_squaredErrorCost_coord (A.evalLayer θ a₀ ℓ.succ) y j
  have hcomp := (hcost.comp _ hact).comp ((θ ℓ).2 j) hz
  have hfn : (fun t ↦ A.layerCost (A.updateBias θ ℓ j t) a₀ ℓ.succ y) =
      ((fun s ↦ squaredErrorCost (Function.update (A.evalLayer θ a₀ ℓ.succ) j s) y) ∘
        A.activation ℓ) ∘ (fun t ↦ A.preActivation (A.updateBias θ ℓ j t) a₀ ℓ j) := by
    funext t
    simp only [Function.comp_apply, layerCost, A.evalLayer_succ_updateBias]
  rw [hfn]
  convert hcomp using 1
  ring

/-- Multi-path partial derivative of a layer's squared cost `C_{ℓ+1}` with respect to an activation
`a_u^{(ℓ)}` in the preceding layer:
`∂C_{ℓ+1} / ∂a_u^{(ℓ)} = ∑_j w_{j,u}^{(ℓ)} * σ_{ℓ+1}'(z_j^{(ℓ+1)}) * (2 * (a_j^{(ℓ+1)} - y_j))`. -/
theorem hasDerivAt_layerCost_prev_activation (A : FeedforwardNet ℝ k) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (ℓ : Fin k) (y : Fin (A.width ℓ.succ) → ℝ)
    (u : Fin (A.width ℓ.castSucc))
    (hσ : ∀ j : Fin (A.width ℓ.succ),
      DifferentiableAt ℝ (A.activation ℓ) (A.preActivation θ a₀ ℓ j)) :
    HasDerivAt
      (fun t ↦ squaredErrorCost
        (A.stepLayer θ ℓ (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u t)) y)
      (∑ j : Fin (A.width ℓ.succ),
        (θ ℓ).1 j u * deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j) *
          (2 * (A.evalLayer θ a₀ ℓ.succ j - y j)))
      (A.evalLayer θ a₀ ℓ.castSucc u) := by
  have hsum_fn :
      (fun t ↦ squaredErrorCost
        (A.stepLayer θ ℓ (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u t)) y) =
      fun t ↦ ∑ j : Fin (A.width ℓ.succ),
        (A.stepLayer θ ℓ (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u t) j - y j) ^ 2 :=
    funext fun t ↦ squaredErrorCost_eq_sum _ y
  rw [hsum_fn]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hz : HasDerivAt
      (fun t ↦ TauCeti.Neuromanifold.dense (θ ℓ)
        (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u t) j)
      ((θ ℓ).1 j u) (A.evalLayer θ a₀ ℓ.castSucc u) :=
    hasDerivAt_dense_coord (θ ℓ).1 (θ ℓ).2 (A.evalLayer θ a₀ ℓ.castSucc) j u
  have hact : HasDerivAt (A.activation ℓ)
      (deriv (A.activation ℓ) (A.preActivation θ a₀ ℓ j))
      (TauCeti.Neuromanifold.dense (θ ℓ)
        (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u (A.evalLayer θ a₀ ℓ.castSucc u)) j) := by
    rw [Function.update_eq_self, ← preActivation_eq_dense]
    exact (hσ j).hasDerivAt
  have hsq : HasDerivAt (fun s : ℝ ↦ (s - y j) ^ 2)
      (2 * (A.evalLayer θ a₀ ℓ.succ j - y j))
      (A.activation ℓ (TauCeti.Neuromanifold.dense (θ ℓ)
        (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u (A.evalLayer θ a₀ ℓ.castSucc u)) j)) := by
    have hpt : A.activation ℓ (TauCeti.Neuromanifold.dense (θ ℓ)
        (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u (A.evalLayer θ a₀ ℓ.castSucc u)) j) =
        A.evalLayer θ a₀ ℓ.succ j := by
      rw [Function.update_eq_self, ← preActivation_eq_dense, ← evalLayer_succ_coord]
    rw [hpt]
    have hsub : HasDerivAt (fun s : ℝ ↦ s - y j) 1 (A.evalLayer θ a₀ ℓ.succ j) :=
      (hasDerivAt_id' (A.evalLayer θ a₀ ℓ.succ j)).sub_const (y j)
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2)
        (2 * (A.evalLayer θ a₀ ℓ.succ j - y j)) (A.evalLayer θ a₀ ℓ.succ j - y j) := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
        hasDerivAt_pow 2 (A.evalLayer θ a₀ ℓ.succ j - y j)
    simpa only [Function.comp_def, mul_one] using hpow.comp (A.evalLayer θ a₀ ℓ.succ j) hsub
  have hcomp := (hsq.comp _ hact).comp (A.evalLayer θ a₀ ℓ.castSucc u) hz
  have hfn : (fun t ↦
      (A.stepLayer θ ℓ (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u t) j - y j) ^ 2) =
      ((fun s : ℝ ↦ (s - y j) ^ 2) ∘ A.activation ℓ) ∘
        (fun t ↦ TauCeti.Neuromanifold.dense (θ ℓ)
          (Function.update (A.evalLayer θ a₀ ℓ.castSucc) u t) j) := by
    funext t
    rw [Function.comp_apply, Function.comp_apply, stepLayer_coord,
      TauCeti.Neuromanifold.dense_apply_apply]
  rw [hfn]
  convert hcomp using 1
  ring

/-- Explicit closed form for the output-layer backpropagated error in depth `k + 1`:
`δ_j^{(k+1)} = σ_{k+1}'(z_j^{(k+1)}) * (2 * (a_j^{(k+1)} - y_j))`. -/
@[simp]
theorem outputCostError_last (A : FeedforwardNet ℝ (k + 1)) (θ : A.Parameters)
    (a₀ : Fin (A.width 0) → ℝ) (y : Fin (A.width (Fin.last (k + 1))) → ℝ)
    (j : Fin (A.width (Fin.last (k + 1)))) :
    A.outputCostError θ a₀ y (Fin.last k) j =
      deriv (A.activation (Fin.last k)) (A.preActivation θ a₀ (Fin.last k) j) *
        (2 * (A.eval θ a₀ j - y j)) := by
  simp only [outputCostError, backpropError, Fin.succ_last, activationSensitivity_last]

/-- Logistic-sigmoid specialization of the output-layer weight derivative:
`∂C / ∂w_{j,u}^{(last)} = a_u * (a_j * (1 - a_j)) * (2 * (a_j - y_j))`. -/
theorem deriv_outputCost_last_weight_uniform_sigmoid (width : Fin (k + 2) → ℕ)
    (θ : (uniform width Real.sigmoid).Parameters) (a₀ : Fin (width 0) → ℝ)
    (y : Fin (width (Fin.last (k + 1))) → ℝ) (j : Fin (width (Fin.last (k + 1))))
    (u : Fin (width (Fin.last k).castSucc)) :
    let A := uniform width Real.sigmoid
    deriv (fun t ↦ A.outputCost (A.updateWeight θ (Fin.last k) j u t) a₀ y)
        ((θ (Fin.last k)).1 j u) =
      A.evalLayer θ a₀ (Fin.last k).castSucc u *
        (A.eval θ a₀ j * (1 - A.eval θ a₀ j)) *
        (2 * (A.eval θ a₀ j - y j)) := by
  intro A
  have hd := (A.hasDerivAt_outputCost_weight θ a₀ y
    (differentiableAlong_uniform_sigmoid width θ a₀) (Fin.last k) j u).deriv
  rw [hd, A.outputCostError_last θ a₀ y j]
  have hact : A.activation (Fin.last k) = Real.sigmoid := rfl
  have hev : A.eval θ a₀ j = Real.sigmoid (A.preActivation θ a₀ (Fin.last k) j) := by
    rw [A.eval_eq_evalLayer_last θ a₀]
    exact (A.evalLayer_succ_coord θ a₀ (Fin.last k) j).trans (by rw [hact])
  have hder : deriv (A.activation (Fin.last k)) (A.preActivation θ a₀ (Fin.last k) j) =
      A.eval θ a₀ j * (1 - A.eval θ a₀ j) := by
    rw [hact, Real.deriv_sigmoid, hev]
  rw [hder]
  ring

end Backprop

end FeedforwardNet
end NeuralNetwork
end PaperLib
