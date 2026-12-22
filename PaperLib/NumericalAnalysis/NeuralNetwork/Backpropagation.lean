module

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reverse-Mode Backpropagation for Feedforward Artificial Neural Networks

This module formalizes layerwise feedforward artificial neural network (ANN) evaluation, forward
pre- and post-activation traces, reverse-mode backpropagation sensitivities (`adjointAt`), and
exact Fréchet and partial derivative theorems for differentiable activations, with specializations
to the squared-error loss (`sqErrorLoss`) and `Real.softplus`-activated networks.

## Main declarations

- `NeuralNetwork.hadamard` (`hadamard_def`, `hadamard_apply`, `hadamard_comm`, `hadamard_assoc`,
  `hadamard_add_left`, `hadamard_add_right`, `hadamard_smul_left`, `hadamard_smul_right`).
- `NeuralNetwork.ANNChain.realizeLayerwise`, `NeuralNetwork.ANNChain.realizeLayerwise_eq_realize`,
  `NeuralNetwork.ANNChain.hiddenAct`, `NeuralNetwork.ANN.realizeLayerwise`,
  `NeuralNetwork.ANN.realizeLayerwise_eq_realize`, `NeuralNetwork.ANNChain.postActAt`,
  `NeuralNetwork.ANNChain.preActAt`, `NeuralNetwork.ANNChain.postActAt_length`,
  `NeuralNetwork.ANNChain.tailRealizeFrom`, `NeuralNetwork.ANNChain.tailRealizeFrom_length`,
  `NeuralNetwork.ANNChain.tailRealizeFrom_postActAt`.
- `NeuralNetwork.sqErrorLoss` (`sqErrorLoss_nonneg`, `sqErrorLoss_eq_zero_iff`),
  `NeuralNetwork.dotCLM`, `NeuralNetwork.hasFDerivAt_sqErrorLoss`,
  `NeuralNetwork.ANNChain.adjointAt` (`adjointAt_length`, `adjointAt_lt`),
  `NeuralNetwork.ANNChain.tailLossFrom`.
- `NeuralNetwork.ANNChain.hasFDerivAt_tailLossFrom`,
  `NeuralNetwork.ANNChain.fderiv_tailLossFrom_apply_single`,
  `NeuralNetwork.ANNChain.hasDerivAt_tailLossFrom_line`,
  `NeuralNetwork.ANNChain.partialDeriv_tailLossFrom_eq_adjointAt`,
  `NeuralNetwork.ANNChain.hasFDerivAt_sqErrorLoss_realizeLayerwise`,
  `NeuralNetwork.ANNChain.partialDeriv_sqErrorLoss_realizeLayerwise`,
  `NeuralNetwork.ANNChain.hasFDerivAt_sqErrorLoss_realize`,
  `NeuralNetwork.ANNChain.hasFDerivAt_sqErrorLoss_realize_softplus`,
  `NeuralNetwork.ANN.hasFDerivAt_sqErrorLoss_realize_softplus`.
- `NeuralNetwork.twoLayerSoftplusNet`, `NeuralNetwork.exists_twoLayer_softplus_backprop_witness`,
  `NeuralNetwork.nonconvexSoftplusNet`, `NeuralNetwork.exists_not_convexOn_sqErrorLoss_softplus`.

## References

* Stefan Frei, Jan Reichle, Stefan Volkwein, *A non-intrusive neural-network based BFGS
  algorithm for parameter estimation in non-stationary elasticity*, arXiv:2312.17373 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace NeuralNetwork

open scoped Matrix

/-! ### 1. Hadamard Product -/

section Hadamard

/-- Coordinatewise Hadamard (Schur) product `(u ∘ v) j = u j * v j` on `ι → ℝ`. -/
def hadamard {ι : Type*} (u v : ι → ℝ) : ι → ℝ := fun j ↦ u j * v j

/-- Definitional unfolding of `NeuralNetwork.hadamard`. -/
lemma hadamard_def {ι : Type*} (u v : ι → ℝ) : hadamard u v = fun j ↦ u j * v j := rfl

@[simp, grind =]
lemma hadamard_apply {ι : Type*} (u v : ι → ℝ) (j : ι) : hadamard u v j = u j * v j := rfl

/-- Commutativity of the Hadamard product. -/
theorem hadamard_comm {ι : Type*} (u v : ι → ℝ) : hadamard u v = hadamard v u := by
  ext j; exact mul_comm (u j) (v j)

/-- Associativity of the Hadamard product. -/
theorem hadamard_assoc {ι : Type*} (u v w : ι → ℝ) :
    hadamard (hadamard u v) w = hadamard u (hadamard v w) := by
  ext j; exact mul_assoc (u j) (v j) (w j)

/-- Left distributivity of the Hadamard product over addition. -/
theorem hadamard_add_left {ι : Type*} (u v w : ι → ℝ) :
    hadamard (u + v) w = hadamard u w + hadamard v w := by ext j; exact add_mul (u j) (v j) (w j)

/-- Right distributivity of the Hadamard product over addition. -/
theorem hadamard_add_right {ι : Type*} (u v w : ι → ℝ) :
    hadamard u (v + w) = hadamard u v + hadamard u w := by ext j; exact mul_add (u j) (v j) (w j)

/-- Left scalar compatibility of the Hadamard product. -/
theorem hadamard_smul_left {ι : Type*} (c : ℝ) (u v : ι → ℝ) :
    hadamard (c • u) v = c • hadamard u v := by ext j; exact mul_assoc c (u j) (v j)

/-- Right scalar compatibility of the Hadamard product. -/
theorem hadamard_smul_right {ι : Type*} (c : ℝ) (u v : ι → ℝ) :
    hadamard u (c • v) = c • hadamard u v := by
  ext j; simp only [hadamard_apply, Pi.smul_apply, smul_eq_mul]; ring

end Hadamard

/-! ### 2. Layerwise Realizations and Forward Activation Trace -/

section ForwardTrace

namespace ANNChain

/-- Layerwise realization of an `ANNChain` with per-layer activation schedule `σ : ℕ → ℝ → ℝ`,
applying `σ l` after layer `l` (for `0 ≤ l < c.length`). -/
def realizeLayerwise : {m n : ℕ} → ANNChain m n → (ℕ → ℝ → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, single L, σ, x => multidimAct (σ 0) (L.eval x)
  | _, _, cons head tail, σ, x =>
      tail.realizeLayerwise (fun k ↦ σ (k + 1)) (multidimAct (σ 0) (head.eval x))

@[simp, grind =]
lemma realizeLayerwise_single {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ)
    (x : Fin m → ℝ) : (single L).realizeLayerwise σ x = multidimAct (σ 0) (L.eval x) := rfl

@[simp, grind =]
lemma realizeLayerwise_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (cons head tail).realizeLayerwise σ x =
      tail.realizeLayerwise (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) := rfl

@[simp, grind =]
lemma realizeLayerwise_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n)
    (σ : ℕ → ℝ → ℝ) (x : Fin m' → ℝ) :
    (c.cast hm hn).realizeLayerwise σ x =
      castVec hn.symm (c.realizeLayerwise σ (castVec hm x)) := by
  subst hm; subst hn; rfl

/-- When `σ k = a` on all hidden layers (`k < c.length - 1`) and `σ (c.length - 1) = id` on the
final layer, `c.realizeLayerwise σ` coincides with `c.realize a`. -/
theorem realizeLayerwise_eq_realize {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (a : ℝ → ℝ) (hhidden : ∀ k < c.length - 1, σ k = a)
    (hlast : σ (c.length - 1) = id) (x : Fin m → ℝ) :
    c.realizeLayerwise σ x = c.realize a x := by
  induction c generalizing σ with
  | single L =>
    simp only [length_single, Nat.sub_self] at hlast
    rw [realizeLayerwise_single, hlast, multidimAct_id, realize_single]
  | cons head tail ih =>
    have hpos : 0 < tail.length := tail.one_le_length
    have h0 : σ 0 = a := hhidden 0 (by simpa [length_cons] using hpos)
    have htail_hid : ∀ k < tail.length - 1, σ (k + 1) = a := fun k hk ↦
      hhidden (k + 1) (by rw [length_cons]; omega)
    have htail_last : σ ((tail.length - 1) + 1) = id := by
      have hidx : (tail.length - 1) + 1 = (cons head tail).length - 1 := by
        rw [length_cons]; omega
      rwa [hidx]
    rw [realizeLayerwise_cons, h0, realize_cons]
    exact ih (fun k ↦ σ (k + 1)) htail_hid htail_last _

/-- Canonical layerwise activation schedule using `a` on hidden layers and `id` on the final
output layer of `c`. -/
def hiddenAct {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  if k < c.length - 1 then a else id

lemma hiddenAct_def {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (k : ℕ) :
    c.hiddenAct a k = if k < c.length - 1 then a else id := rfl

@[simp, grind =]
lemma hiddenAct_of_lt {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) {k : ℕ}
    (hk : k < c.length - 1) : c.hiddenAct a k = a := by simp [hiddenAct_def, hk]

@[simp, grind =]
lemma hiddenAct_last {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) :
    c.hiddenAct a (c.length - 1) = id := by simp [hiddenAct_def]

@[simp, grind =]
theorem realizeLayerwise_hiddenAct {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    c.realizeLayerwise (c.hiddenAct a) x = c.realize a x :=
  c.realizeLayerwise_eq_realize (c.hiddenAct a) a
    (fun _ hk ↦ c.hiddenAct_of_lt a hk) (c.hiddenAct_last a) x

/-- Forward post-activation vector `a^l ∈ Fin (c.dimAt l) → ℝ` at layer index `l`, with
`a^0 = x` and `a^{l+1} = multidimAct (σ l) ((c.layerAt l).eval a^l)`. -/
def postActAt {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (l : ℕ) → Fin (c.dimAt l) → ℝ
  | 0 => x
  | l + 1 => multidimAct (σ l) ((c.layerAt l).eval (c.postActAt σ x l))

/-- Forward pre-activation vector `z^{l+1} = (c.layerAt l).eval a^l ∈ Fin (c.dimAt (l + 1)) → ℝ`
entering layer `l`'s activation `σ l`. -/
def preActAt {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    Fin (c.dimAt (l + 1)) → ℝ := (c.layerAt l).eval (c.postActAt σ x l)

lemma preActAt_def {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    c.preActAt σ x l = (c.layerAt l).eval (c.postActAt σ x l) := rfl

@[simp, grind =]
lemma postActAt_zero {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    c.postActAt σ x 0 = x := rfl

@[simp, grind =]
lemma postActAt_succ {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    c.postActAt σ x (l + 1) = multidimAct (σ l) (c.preActAt σ x l) := rfl

@[simp, grind =]
lemma preActAt_single_zero {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (single L).preActAt σ x 0 = L.eval x := rfl

@[simp, grind =]
lemma postActAt_single_one {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (single L).postActAt σ x 1 = multidimAct (σ 0) (L.eval x) := rfl

lemma postActAt_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    (cons head tail).postActAt σ x (l + 1) =
      tail.postActAt (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l := by
  induction l with
  | zero => rfl
  | succ l' ih =>
    change multidimAct (σ (l' + 1))
        ((tail.layerAt l').eval ((cons head tail).postActAt σ x (l' + 1))) =
      multidimAct (σ (l' + 1)) ((tail.layerAt l').eval
        (tail.postActAt (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l'))
    rw [ih]

lemma preActAt_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) (l : ℕ) :
    (cons head tail).preActAt σ x (l + 1) =
      tail.preActAt (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l := by
  change (tail.layerAt l).eval ((cons head tail).postActAt σ x (l + 1)) =
    (tail.layerAt l).eval
      (tail.postActAt (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l)
  rw [postActAt_cons_succ]

/-- At the output layer `l = c.length`, `c.postActAt σ x c.length` equals `c.realizeLayerwise σ x`
transported along `c.dimAt_length`. -/
theorem postActAt_length {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    c.postActAt σ x c.length = castVec c.dimAt_length (c.realizeLayerwise σ x) := by
  induction c generalizing σ with
  | single L => rfl
  | cons head tail ih =>
    exact (postActAt_cons_succ head tail σ x tail.length).trans
      (ih (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)))

/-- Tail subnetwork realization mapping a level-`l` state `a ∈ Fin (c.dimAt l) → ℝ` forward
through layers `l, ..., c.length - 1` to the network output space `Fin n → ℝ`. Returns `0` for
out-of-range indices `l > c.length`. -/
def tailRealizeFrom : {m n : ℕ} → (c : ANNChain m n) → (σ : ℕ → ℝ → ℝ) → (l : ℕ) →
    (Fin (c.dimAt l) → ℝ) → (Fin n → ℝ)
  | _, _, single L, σ, 0, a => (single L).realizeLayerwise σ a
  | _, _, single _, _, 1, a => a
  | _, _, single _, _, _ + 2, _ => 0
  | _, _, cons head tail, σ, 0, a => (cons head tail).realizeLayerwise σ a
  | _, _, cons _ tail, σ, l + 1, a => tail.tailRealizeFrom (fun k ↦ σ (k + 1)) l a

@[simp, grind =]
lemma tailRealizeFrom_zero {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (a : Fin m → ℝ) :
    c.tailRealizeFrom σ 0 a = c.realizeLayerwise σ a := by cases c <;> rfl

lemma tailRealizeFrom_zero_eq {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) :
    c.tailRealizeFrom σ 0 = c.realizeLayerwise σ := by
  funext a; exact tailRealizeFrom_zero c σ a

@[simp, grind =]
lemma tailRealizeFrom_single_one {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ)
    (a : Fin n → ℝ) : (single L).tailRealizeFrom σ 1 a = a := rfl

@[simp, grind =]
lemma tailRealizeFrom_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (l : ℕ) (a : Fin (tail.dimAt l) → ℝ) :
    (cons head tail).tailRealizeFrom σ (l + 1) a =
      tail.tailRealizeFrom (fun j ↦ σ (j + 1)) l a := rfl

/-- At `l = c.length`, `c.tailRealizeFrom σ c.length` is the dimension cast
`castVec c.dimAt_length.symm`. -/
theorem tailRealizeFrom_length {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (a : Fin (c.dimAt c.length) → ℝ) :
    c.tailRealizeFrom σ c.length a = castVec c.dimAt_length.symm a := by
  induction c generalizing σ with
  | single L => rfl
  | cons head tail ih =>
    exact (tailRealizeFrom_cons_succ head tail σ tail.length a).trans (ih (fun j ↦ σ (j + 1)) a)

/-- One-step forward decomposition of `tailRealizeFrom`: for `l < c.length`, passing `a` through
layer `l` and then `tailRealizeFrom ... (l + 1)` equals `tailRealizeFrom ... l a`. -/
theorem tailRealizeFrom_step {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) {l : ℕ}
    (hl : l < c.length) (a : Fin (c.dimAt l) → ℝ) :
    c.tailRealizeFrom σ l a =
      c.tailRealizeFrom σ (l + 1) (multidimAct (σ l) ((c.layerAt l).eval a)) := by
  induction c generalizing σ l with
  | single L =>
    have hl0 : l = 0 := by simp only [length_single] at hl; omega
    subst hl0; rfl
  | cons head tail ih =>
    cases l with
    | zero => cases tail <;> rfl
    | succ l' =>
      have hl' : l' < tail.length := by simp only [length_cons] at hl; omega
      exact ih (fun j ↦ σ (j + 1)) hl' a

/-- Consistency of forward post-activations with `tailRealizeFrom`: for every `l ≤ c.length`,
evaluating `c.tailRealizeFrom σ l` at `c.postActAt σ x l` yields `c.realizeLayerwise σ x`. -/
theorem tailRealizeFrom_postActAt {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (x : Fin m → ℝ) {l : ℕ} (hl : l ≤ c.length) :
    c.tailRealizeFrom σ l (c.postActAt σ x l) = c.realizeLayerwise σ x := by
  induction l with
  | zero => rw [postActAt_zero, tailRealizeFrom_zero]
  | succ l' ih =>
    have hl' : l' < c.length := Nat.lt_of_succ_le hl
    rw [postActAt_succ, preActAt_def, ← tailRealizeFrom_step c σ hl', ih hl'.le]

end ANNChain

namespace ANN

/-- Layerwise realization `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)` of an `ANN` with per-layer
activation schedule `σ : ℕ → ℝ → ℝ`. -/
def realizeLayerwise (Φ : ANN) (σ : ℕ → ℝ → ℝ) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  Φ.chain.realizeLayerwise σ x

@[simp, grind =]
lemma realizeLayerwise_mk (m n : ℕ) (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (ANN.mk m n c).realizeLayerwise σ x = c.realizeLayerwise σ x := rfl

@[simp, grind =]
lemma realizeLayerwise_single {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ) (x : Fin m → ℝ) :
    (single L).realizeLayerwise σ x = multidimAct (σ 0) (L.eval x) := rfl

/-- When `σ k = a` on all hidden layers (`k < Φ.length - 1`) and `σ (Φ.length - 1) = id`,
`Φ.realizeLayerwise σ` coincides with `Φ.realize a`. -/
theorem realizeLayerwise_eq_realize (Φ : ANN) (σ : ℕ → ℝ → ℝ) (a : ℝ → ℝ)
    (hhidden : ∀ k < Φ.length - 1, σ k = a) (hlast : σ (Φ.length - 1) = id)
    (x : Fin Φ.inDim → ℝ) :
    Φ.realizeLayerwise σ x = Φ.realize a x :=
  Φ.chain.realizeLayerwise_eq_realize σ a hhidden hlast x

end ANN

end ForwardTrace

/-! ### 3. Squared-Error Loss, Euclidean Dot Linear Map, and Adjoint Recursion -/

section LossAndAdjoint

/-- Half squared-error loss `(1 / 2) ∑ i, (a i - y i)^2` between prediction `a` and target `y`. -/
def sqErrorLoss {n : ℕ} (y a : Fin n → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, (a i - y i) ^ 2

/-- Definitional unfolding of `NeuralNetwork.sqErrorLoss`. -/
lemma sqErrorLoss_def {n : ℕ} (y a : Fin n → ℝ) :
    sqErrorLoss y a = (1 / 2 : ℝ) * ∑ i : Fin n, (a i - y i) ^ 2 := rfl

/-- Nonnegativity of `sqErrorLoss`. -/
theorem sqErrorLoss_nonneg {n : ℕ} (y a : Fin n → ℝ) : 0 ≤ sqErrorLoss y a :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact-zero characterization: `sqErrorLoss y a = 0` if and only if `a = y`. -/
theorem sqErrorLoss_eq_zero_iff {n : ℕ} (y a : Fin n → ℝ) : sqErrorLoss y a = 0 ↔ a = y := by
  rw [sqErrorLoss_def, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h; ext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _; rw [h, sub_self, sq, mul_zero]

/-- Continuous linear functional `h ↦ v ⬝ᵥ h` on `Fin n → ℝ`. -/
def dotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

/-- Definitional unfolding of `NeuralNetwork.dotCLM`. -/
lemma dotCLM_def {n : ℕ} (v : Fin n → ℝ) :
    dotCLM v =
      ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := rfl

@[simp, grind =]
lemma dotCLM_apply {n : ℕ} (v h : Fin n → ℝ) : dotCLM v h = v ⬝ᵥ h := by
  simp [dotCLM_def, dotProduct]

/-- Evaluating `dotCLM v` at a standard basis vector `Pi.single j 1` yields `v j`. -/
@[grind =]
lemma dotCLM_apply_single {n : ℕ} (v : Fin n → ℝ) (j : Fin n) :
    dotCLM v (Pi.single j (1 : ℝ)) = v j := by rw [dotCLM_apply, dotProduct_single, mul_one]

/-- Additivity of `dotCLM` in the coefficient vector. -/
theorem dotCLM_add {n : ℕ} (u v : Fin n → ℝ) :
    dotCLM (u + v) = dotCLM u + dotCLM v := by ext h; simp

/-- Subtraction compatibility of `dotCLM` in the coefficient vector. -/
theorem dotCLM_sub {n : ℕ} (u v : Fin n → ℝ) :
    dotCLM (u - v) = dotCLM u - dotCLM v := by ext h; simp

/-- Scalar multiplication compatibility of `dotCLM` in the coefficient vector. -/
theorem dotCLM_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    dotCLM (c • v) = c • dotCLM v := by ext h; simp [smul_dotProduct]

/-- Exact Fréchet derivative of the half squared-error loss `sqErrorLoss y` at `a`:
`D (sqErrorLoss y)(a) = dotCLM (a - y)`. -/
theorem hasFDerivAt_sqErrorLoss {n : ℕ} (y a : Fin n → ℝ) :
    HasFDerivAt (sqErrorLoss y) (dotCLM (a - y)) a := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun u : Fin n → ℝ ↦ (u i - y i) ^ 2)
      ((2 * (a i - y i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) a := by
    intro i
    have hdiff : HasFDerivAt (fun u : Fin n → ℝ ↦ u i - y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) a :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.sub_const
        (y i)
    simpa [pow_one, mul_assoc, smul_smul] using hdiff.pow 2
  have hsum : HasFDerivAt (fun u : Fin n → ℝ ↦ ∑ i : Fin n, (u i - y i) ^ 2)
      (∑ i : Fin n, (2 * (a i - y i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) a :=
    HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  have hscaled := hsum.const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • ∑ i : Fin n, (2 * (a i - y i)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i = dotCLM (a - y) := by
    ext h
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, dotCLM_apply, dotProduct, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rwa [hclm] at hscaled

namespace ANNChain

/-- Backward backpropagation adjoint (sensitivity) vector `ρ^l ∈ Fin (c.dimAt l) → ℝ` at layer
level `l`, initialized at `l = c.length` by `gL (c.realizeLayerwise σ x)` and propagated
recursively backward via `ρ^l = (W^{l+1})ᵀ (ρ^{l+1} ∘ σ'_l(z^{l+1}))`. Returns `0` for `l >
c.length`. -/
def adjointAt : {m n : ℕ} → (c : ANNChain m n) → (σ : ℕ → ℝ → ℝ) →
    ((Fin n → ℝ) → (Fin n → ℝ)) → (Fin m → ℝ) → (l : ℕ) → Fin (c.dimAt l) → ℝ
  | _, _, single L, σ, gL, x, 0 =>
      L.weight.transpose.mulVec
        (hadamard (gL (multidimAct (σ 0) (L.eval x))) (fun i ↦ deriv (σ 0) (L.eval x i)))
  | _, _, single L, σ, gL, x, 1 => gL (multidimAct (σ 0) (L.eval x))
  | _, _, single _, _, _, _, _ + 2 => 0
  | _, _, cons head tail, σ, gL, x, 0 =>
      head.weight.transpose.mulVec
        (hadamard (tail.adjointAt (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) 0)
          (fun i ↦ deriv (σ 0) (head.eval x i)))
  | _, _, cons head tail, σ, gL, x, l + 1 =>
      tail.adjointAt (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) l

@[simp, grind =]
lemma adjointAt_single_zero {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    (single L).adjointAt σ gL x 0 =
      L.weight.transpose.mulVec
        (hadamard (gL (multidimAct (σ 0) (L.eval x)))
          (fun i ↦ deriv (σ 0) (L.eval x i))) := rfl

@[simp, grind =]
lemma adjointAt_single_one {m n : ℕ} (L : AffineLayer m n) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    (single L).adjointAt σ gL x 1 = gL (multidimAct (σ 0) (L.eval x)) := rfl

@[simp, grind =]
lemma adjointAt_cons_zero {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    (cons head tail).adjointAt σ gL x 0 =
      head.weight.transpose.mulVec
        (hadamard (tail.adjointAt (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) 0)
          (fun i ↦ deriv (σ 0) (head.eval x i))) := rfl

@[simp, grind =]
lemma adjointAt_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) (l : ℕ) :
    (cons head tail).adjointAt σ gL x (l + 1) =
      tail.adjointAt (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) l := rfl

/-- Boundary condition of the backward adjoint recursion at `l = c.length`:
`c.adjointAt σ gL x c.length = castVec c.dimAt_length (gL (c.realizeLayerwise σ x))`. -/
theorem adjointAt_length {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    c.adjointAt σ gL x c.length = castVec c.dimAt_length (gL (c.realizeLayerwise σ x)) := by
  induction c generalizing σ with
  | single L => rfl
  | cons head tail ih =>
    exact (adjointAt_cons_succ head tail σ gL x tail.length).trans
      (ih (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)))

/-- Recursive backpropagation step for every layer index `l < c.length`:
`ρ^l = (W^{l+1})ᵀ (ρ^{l+1} ∘ σ'_l(z^{l+1}))`. -/
theorem adjointAt_lt {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) {l : ℕ} (hl : l < c.length) :
    c.adjointAt σ gL x l =
      (c.layerAt l).weight.transpose.mulVec
        (hadamard (c.adjointAt σ gL x (l + 1)) (fun i ↦ deriv (σ l) (c.preActAt σ x l i))) := by
  induction c generalizing σ l with
  | single L =>
    have hl0 : l = 0 := by simp only [length_single] at hl; omega
    subst hl0; rfl
  | cons head tail ih =>
    cases l with
    | zero => rfl
    | succ l' =>
      have hl' : l' < tail.length := by simp only [length_cons] at hl; omega
      have hpre : ∀ i : Fin (tail.dimAt (l' + 1)),
          (cons head tail).preActAt σ x (l' + 1) i =
            tail.preActAt (fun j ↦ σ (j + 1)) (multidimAct (σ 0) (head.eval x)) l' i :=
        fun i ↦ congrFun (preActAt_cons_succ head tail σ x l') i
      change tail.adjointAt (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) l' =
        (tail.layerAt l').weight.transpose.mulVec
          (hadamard (tail.adjointAt (fun j ↦ σ (j + 1)) gL
            (multidimAct (σ 0) (head.eval x)) (l' + 1))
            (fun i ↦ deriv (σ (l' + 1)) ((cons head tail).preActAt σ x (l' + 1) i)))
      simp_rw [hpre]
      exact ih (fun j ↦ σ (j + 1)) gL (multidimAct (σ 0) (head.eval x)) hl'

/-- Tail objective functional `a ↦ Φ (c.tailRealizeFrom σ l a)` viewing the outer objective `Φ`
as a function of the level-`l` activation vector `a ∈ Fin (c.dimAt l) → ℝ`. -/
def tailLossFrom {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (l : ℕ) (a : Fin (c.dimAt l) → ℝ) : ℝ :=
  Φ (c.tailRealizeFrom σ l a)

lemma tailLossFrom_def {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (l : ℕ) (a : Fin (c.dimAt l) → ℝ) :
    c.tailLossFrom σ Φ l a = Φ (c.tailRealizeFrom σ l a) := rfl

@[simp, grind =]
lemma tailLossFrom_apply {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (l : ℕ) (a : Fin (c.dimAt l) → ℝ) :
    c.tailLossFrom σ Φ l a = Φ (c.tailRealizeFrom σ l a) := rfl

@[simp, grind =]
lemma tailLossFrom_zero {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (a : Fin m → ℝ) : c.tailLossFrom σ Φ 0 a = Φ (c.realizeLayerwise σ a) := by
  change Φ (c.tailRealizeFrom σ 0 a) = Φ (c.realizeLayerwise σ a)
  rw [tailRealizeFrom_zero]

@[simp, grind =]
lemma tailLossFrom_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ) (l : ℕ) (a : Fin (tail.dimAt l) → ℝ) :
    (cons head tail).tailLossFrom σ Φ (l + 1) a =
      tail.tailLossFrom (fun j ↦ σ (j + 1)) Φ l a := rfl

end ANNChain

end LossAndAdjoint

/-! ### 4. Main Backpropagation Theorems and Specializations -/

section BackpropTheorems

private def weightCLM {m n : ℕ} (L : AffineLayer m n) : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dotCLM (L.weight i)

private lemma weightCLM_apply {m n : ℕ} (L : AffineLayer m n) (h : Fin m → ℝ) :
    weightCLM L h = L.weight.mulVec h := by
  ext i; simp [weightCLM, Matrix.mulVec]

private lemma hasFDerivAt_affineLayer_eval {m n : ℕ} (L : AffineLayer m n) (a : Fin m → ℝ) :
    HasFDerivAt L.eval (weightCLM L) a := by
  have heq : L.eval = fun u ↦ weightCLM L u + L.bias := by
    ext u i; rw [AffineLayer.eval_apply, Pi.add_apply, weightCLM_apply]
  rw [heq]
  exact (weightCLM L).hasFDerivAt.add_const L.bias

private def diagCLM {n : ℕ} (d : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    d i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

private lemma diagCLM_apply {n : ℕ} (d h : Fin n → ℝ) : diagCLM d h = hadamard d h := by
  ext i; simp [diagCLM]

private lemma hasFDerivAt_multidimAct {n : ℕ} (s : ℝ → ℝ) (z : Fin n → ℝ)
    (hs : ∀ i : Fin n, DifferentiableAt ℝ s (z i)) :
    HasFDerivAt (multidimAct s) (diagCLM (fun i ↦ deriv s (z i))) z := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hcomp : HasFDerivAt s (ContinuousLinearMap.toSpanSingleton ℝ (deriv s (z i))) (z i) :=
    hasDerivAt_iff_hasFDerivAt.mp (hs i).hasDerivAt
  have hproj : HasFDerivAt (fun u : Fin n → ℝ ↦ u i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  have h1 := hcomp.comp z hproj
  have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (deriv s (z i))).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) =
      deriv s (z i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
    ext h; simp [smul_eq_mul, mul_comm]
  rwa [hclm] at h1

private lemma dotProduct_hadamard_right {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    u ⬝ᵥ hadamard v w = hadamard u v ⬝ᵥ w := by
  simp only [dotProduct, hadamard_apply, mul_assoc]

private lemma hasFDerivAt_comp_layer {p q : ℕ} (L : AffineLayer p q) (s : ℝ → ℝ)
    (Ψ : (Fin q → ℝ) → ℝ) (ρ : Fin q → ℝ) (a : Fin p → ℝ)
    (hΨ : HasFDerivAt Ψ (dotCLM ρ) (multidimAct s (L.eval a)))
    (hs : ∀ i : Fin q, DifferentiableAt ℝ s (L.eval a i)) :
    HasFDerivAt (fun u ↦ Ψ (multidimAct s (L.eval u)))
      (dotCLM (L.weight.transpose.mulVec (hadamard ρ (fun i ↦ deriv s (L.eval a i))))) a := by
  have hcomp := hΨ.comp a ((hasFDerivAt_multidimAct s (L.eval a) hs).comp a
    (hasFDerivAt_affineLayer_eval L a))
  have hclm : (dotCLM ρ).comp ((diagCLM (fun i ↦ deriv s (L.eval a i))).comp (weightCLM L)) =
      dotCLM (L.weight.transpose.mulVec (hadamard ρ (fun i ↦ deriv s (L.eval a i)))) := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, dotCLM_apply, diagCLM_apply, weightCLM_apply]
    rw [dotProduct_hadamard_right, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rwa [hclm] at hcomp

namespace ANNChain

/-- **Main Backpropagation Theorem**: whenever the outer objective `Φ` has Fréchet derivative
`dotCLM (gL (c.realizeLayerwise σ x))` at `c.realizeLayerwise σ x` and every layer activation
`σ l` (`l < c.length`) is differentiable at the forward pre-activations `c.preActAt σ x l i`,
the tail objective `c.tailLossFrom σ Φ l` has Fréchet derivative `dotCLM (c.adjointAt σ gL x l)`
at the forward post-activation `c.postActAt σ x l` for every `0 ≤ l ≤ c.length`. -/
theorem hasFDerivAt_tailLossFrom {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (Φ : (Fin n → ℝ) → ℝ) (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ)
    (hΦ : HasFDerivAt Φ (dotCLM (gL (c.realizeLayerwise σ x))) (c.realizeLayerwise σ x))
    (hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (c.preActAt σ x l i))
    {l : ℕ} (hl : l ≤ c.length) :
    HasFDerivAt (c.tailLossFrom σ Φ l) (dotCLM (c.adjointAt σ gL x l))
      (c.postActAt σ x l) := by
  induction c generalizing σ l with
  | single L =>
    have hcases : l = 0 ∨ l = 1 := by simp only [length_single] at hl; omega
    rcases hcases with rfl | rfl
    · exact hasFDerivAt_comp_layer L (σ 0) Φ (gL (multidimAct (σ 0) (L.eval x))) x
        (by simpa [realizeLayerwise_single] using hΦ) (hσ 0 (by simp [length_single]))
    · change HasFDerivAt Φ (dotCLM (gL (multidimAct (σ 0) (L.eval x))))
        (multidimAct (σ 0) (L.eval x))
      simpa [realizeLayerwise_single] using hΦ
  | cons head tail ih =>
    let σ' : ℕ → ℝ → ℝ := fun j ↦ σ (j + 1)
    let x' : Fin _ → ℝ := multidimAct (σ 0) (head.eval x)
    have hΦ' : HasFDerivAt Φ (dotCLM (gL (tail.realizeLayerwise σ' x')))
        (tail.realizeLayerwise σ' x') := by simpa [realizeLayerwise_cons] using hΦ
    have hσ' : ∀ k < tail.length, ∀ i : Fin (tail.dimAt (k + 1)),
        DifferentiableAt ℝ (σ' k) (tail.preActAt σ' x' k i) := fun k hk i ↦ by
      have hk' : k + 1 < (cons head tail).length := by rw [length_cons]; omega
      simpa only [preActAt_cons_succ] using hσ (k + 1) hk' i
    cases l with
    | zero =>
      have ih0 := ih σ' Φ gL x' hΦ' hσ' (Nat.zero_le _)
      rw [postActAt_zero] at ih0
      have hres := hasFDerivAt_comp_layer head (σ 0) (tail.tailLossFrom σ' Φ 0)
        (tail.adjointAt σ' gL x' 0) x ih0 (hσ 0 (length_pos _))
      have hfun : (fun u : Fin _ → ℝ ↦ (cons head tail).tailLossFrom σ Φ 0 u) =
          fun u ↦ tail.tailLossFrom σ' Φ 0 (multidimAct (σ 0) (head.eval u)) := by
        cases tail <;> rfl
      have hres' : HasFDerivAt (fun u : Fin _ → ℝ ↦ (cons head tail).tailLossFrom σ Φ 0 u)
          (dotCLM ((cons head tail).adjointAt σ gL x 0)) ((cons head tail).postActAt σ x 0) := by
        rw [hfun]; exact hres
      exact hres'
    | succ l' =>
      have hl' : l' ≤ tail.length := by simp only [length_cons] at hl; omega
      rw [postActAt_cons_succ, adjointAt_cons_succ]
      exact ih σ' Φ gL x' hΦ' hσ' hl'

/-- Evaluating the Fréchet derivative of `c.tailLossFrom σ Φ l` at `c.postActAt σ x l` along the
standard basis vector `Pi.single j 1` yields `c.adjointAt σ gL x l j`. -/
theorem fderiv_tailLossFrom_apply_single {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (Φ : (Fin n → ℝ) → ℝ) (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ)
    (hΦ : HasFDerivAt Φ (dotCLM (gL (c.realizeLayerwise σ x))) (c.realizeLayerwise σ x))
    (hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (c.preActAt σ x l i))
    {l : ℕ} (hl : l ≤ c.length) (j : Fin (c.dimAt l)) :
    fderiv ℝ (c.tailLossFrom σ Φ l) (c.postActAt σ x l) (Pi.single j (1 : ℝ)) =
      c.adjointAt σ gL x l j := by
  rw [(c.hasFDerivAt_tailLossFrom σ Φ gL x hΦ hσ hl).fderiv, dotCLM_apply_single]

/-- Directional derivative along the `j`-th coordinate vector `Pi.single j 1` of the tail
objective `c.tailLossFrom σ Φ l` at `c.postActAt σ x l`. -/
theorem hasDerivAt_tailLossFrom_line {m n : ℕ} (c : ANNChain m n) (σ : ℕ → ℝ → ℝ)
    (Φ : (Fin n → ℝ) → ℝ) (gL : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ)
    (hΦ : HasFDerivAt Φ (dotCLM (gL (c.realizeLayerwise σ x))) (c.realizeLayerwise σ x))
    (hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (c.preActAt σ x l i))
    {l : ℕ} (hl : l ≤ c.length) (j : Fin (c.dimAt l)) :
    HasDerivAt (fun t : ℝ ↦ c.tailLossFrom σ Φ l (c.postActAt σ x l + t • Pi.single j 1))
      (c.adjointAt σ gL x l j) 0 := by
  have hline0 : HasDerivAt (fun t : ℝ ↦ c.postActAt σ x l + t • Pi.single j (1 : ℝ))
      (Pi.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add
      (c.postActAt σ x l)
  have hline := hasDerivAt_iff_hasFDerivAt.mp hline0
  have hf := c.hasFDerivAt_tailLossFrom σ Φ gL x hΦ hσ hl
  rw [show c.postActAt σ x l = c.postActAt σ x l + (0 : ℝ) • Pi.single j (1 : ℝ) by simp] at hf
  have hcomp := hf.comp 0 hline
  have hclm : (dotCLM (c.adjointAt σ gL x l)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j (1 : ℝ))) =
      ContinuousLinearMap.toSpanSingleton ℝ (c.adjointAt σ gL x l j) := by
    ext; simp
  rw [hasDerivAt_iff_hasFDerivAt]
  rwa [hclm] at hcomp

/-- Corollary: the directional partial derivative of `c.tailLossFrom σ Φ l` at
`c.postActAt σ x l` along `Pi.single j 1` equals `c.adjointAt σ gL x l j`. -/
theorem partialDeriv_tailLossFrom_eq_adjointAt {m n : ℕ} (c : ANNChain m n)
    (σ : ℕ → ℝ → ℝ) (Φ : (Fin n → ℝ) → ℝ) (gL : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin m → ℝ)
    (hΦ : HasFDerivAt Φ (dotCLM (gL (c.realizeLayerwise σ x))) (c.realizeLayerwise σ x))
    (hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (c.preActAt σ x l i))
    {l : ℕ} (hl : l ≤ c.length) (j : Fin (c.dimAt l)) :
    deriv (fun t : ℝ ↦ c.tailLossFrom σ Φ l (c.postActAt σ x l + t • Pi.single j 1)) 0 =
      c.adjointAt σ gL x l j :=
  (c.hasDerivAt_tailLossFrom_line σ Φ gL x hΦ hσ hl j).deriv

/-- Layerwise backpropagation for the half squared-error loss `sqErrorLoss y` across all layers
`l ≤ c.length`. -/
theorem hasFDerivAt_sqErrorLoss_tailLossFrom {m n : ℕ} (c : ANNChain m n)
    (σ : ℕ → ℝ → ℝ) (y : Fin n → ℝ) (x : Fin m → ℝ)
    (hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (c.preActAt σ x l i))
    {l : ℕ} (hl : l ≤ c.length) :
    HasFDerivAt (c.tailLossFrom σ (sqErrorLoss y) l)
      (dotCLM (c.adjointAt σ (fun a ↦ a - y) x l)) (c.postActAt σ x l) :=
  c.hasFDerivAt_tailLossFrom σ (sqErrorLoss y) (fun a ↦ a - y) x
    (hasFDerivAt_sqErrorLoss y (c.realizeLayerwise σ x)) hσ hl

/-- Input-space Fréchet derivative of `p ↦ sqErrorLoss y (c.realizeLayerwise σ p)` equals
`dotCLM (c.adjointAt σ (fun a ↦ a - y) x 0)`. -/
theorem hasFDerivAt_sqErrorLoss_realizeLayerwise {m n : ℕ} (c : ANNChain m n)
    (σ : ℕ → ℝ → ℝ) (y : Fin n → ℝ) (x : Fin m → ℝ)
    (hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (c.preActAt σ x l i)) :
    HasFDerivAt (fun p ↦ sqErrorLoss y (c.realizeLayerwise σ p))
      (dotCLM (c.adjointAt σ (fun a ↦ a - y) x 0)) x := by
  have h0 := c.hasFDerivAt_sqErrorLoss_tailLossFrom σ y x hσ (Nat.zero_le _)
  rw [postActAt_zero] at h0
  have hfun : (fun p : Fin m → ℝ ↦ sqErrorLoss y (c.realizeLayerwise σ p)) =
      c.tailLossFrom σ (sqErrorLoss y) 0 := by
    ext p
    change sqErrorLoss y (c.realizeLayerwise σ p) = sqErrorLoss y (c.tailRealizeFrom σ 0 p)
    rw [tailRealizeFrom_zero]
  rwa [hfun]

/-- Coordinatewise partial derivative of `p ↦ sqErrorLoss y (c.realizeLayerwise σ p)` at `x`
along `Pi.single j 1` equals `c.adjointAt σ (fun a ↦ a - y) x 0 j`. -/
theorem partialDeriv_sqErrorLoss_realizeLayerwise {m n : ℕ} (c : ANNChain m n)
    (σ : ℕ → ℝ → ℝ) (y : Fin n → ℝ) (x : Fin m → ℝ)
    (hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (σ l) (c.preActAt σ x l i))
    (j : Fin m) :
    deriv (fun t : ℝ ↦ sqErrorLoss y (c.realizeLayerwise σ (x + t • Pi.single j 1))) 0 =
      c.adjointAt σ (fun a ↦ a - y) x 0 j := by
  let j0 : Fin (c.dimAt 0) := j
  have h0 := c.partialDeriv_tailLossFrom_eq_adjointAt σ (sqErrorLoss y) (fun a ↦ a - y) x
    (hasFDerivAt_sqErrorLoss y (c.realizeLayerwise σ x)) hσ (Nat.zero_le _) j0
  have hfun : (fun t : ℝ ↦ sqErrorLoss y (c.realizeLayerwise σ (x + t • Pi.single j 1))) =
      fun t : ℝ ↦ c.tailLossFrom σ (sqErrorLoss y) 0 (c.postActAt σ x 0 + t • Pi.single j0 1) := by
    funext t
    let x0 : Fin m → ℝ := x + t • Pi.single j (1 : ℝ)
    change sqErrorLoss y (c.realizeLayerwise σ x0) = sqErrorLoss y (c.tailRealizeFrom σ 0 x0)
    rw [c.tailRealizeFrom_zero σ x0]
  rw [hfun]
  exact h0

/-- Fréchet derivative of `p ↦ sqErrorLoss y (c.realize a p)` for any everywhere-differentiable
hidden-layer activation `a : ℝ → ℝ`. -/
theorem hasFDerivAt_sqErrorLoss_realize {m n : ℕ} (c : ANNChain m n)
    {a : ℝ → ℝ} (ha : Differentiable ℝ a) (y : Fin n → ℝ) (x : Fin m → ℝ) :
    HasFDerivAt (fun p ↦ sqErrorLoss y (c.realize a p))
      (dotCLM (c.adjointAt (c.hiddenAct a) (fun u ↦ u - y) x 0)) x := by
  have hσ : ∀ l < c.length, ∀ i : Fin (c.dimAt (l + 1)),
      DifferentiableAt ℝ (c.hiddenAct a l) (c.preActAt (c.hiddenAct a) x l i) := by
    intro l _ _
    rw [hiddenAct_def]
    split_ifs
    · exact ha _
    · exact differentiableAt_id
  simpa only [realizeLayerwise_hiddenAct] using
    c.hasFDerivAt_sqErrorLoss_realizeLayerwise (c.hiddenAct a) y x hσ

/-- Unconditional Fréchet derivative of `p ↦ sqErrorLoss y (c.realize Real.softplus p)` computed
via reverse-mode backpropagation (using `Real.softplus` on hidden layers and `id` on the final
layer). -/
theorem hasFDerivAt_sqErrorLoss_realize_softplus {m n : ℕ} (c : ANNChain m n)
    (y : Fin n → ℝ) (x : Fin m → ℝ) :
    HasFDerivAt (fun p ↦ sqErrorLoss y (c.realize Real.softplus p))
      (dotCLM (c.adjointAt (c.hiddenAct Real.softplus) (fun u ↦ u - y) x 0)) x :=
  c.hasFDerivAt_sqErrorLoss_realize Real.differentiable_softplus y x

end ANNChain

namespace ANN

/-- Unconditional Fréchet derivative of `p ↦ sqErrorLoss y (Φ.realize Real.softplus p)` for any
bundled `ANN`, computed by reverse-mode backpropagation through `Φ.chain`. -/
theorem hasFDerivAt_sqErrorLoss_realize_softplus (Φ : ANN)
    (y : Fin Φ.outDim → ℝ) (x : Fin Φ.inDim → ℝ) :
    HasFDerivAt (fun p ↦ sqErrorLoss y (Φ.realize Real.softplus p))
      (dotCLM (Φ.chain.adjointAt (Φ.chain.hiddenAct Real.softplus) (fun u ↦ u - y) x 0)) x :=
  Φ.chain.hasFDerivAt_sqErrorLoss_realize_softplus y x

end ANN

end BackpropTheorems

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- First layer weight matrix for the concrete 2-layer witness `twoLayerSoftplusNet`. -/
def twoLayerW1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => -1 | _, _ => 1

/-- Second layer weight matrix for the concrete 2-layer witness `twoLayerSoftplusNet`. -/
def twoLayerW2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 2 | _, _ => 1

/-- Explicit depth-2 positive-dimension `ANN` (`ℝ² → ℝ² → ℝ²`) for backpropagation verification. -/
abbrev twoLayerSoftplusNet : ANN :=
  ⟨2, 2, ANNChain.cons ⟨twoLayerW1, 0⟩ (ANNChain.single ⟨twoLayerW2, 0⟩)⟩

/-- Explicit closed-form gradient of `sqErrorLoss y (twoLayerSoftplusNet.realize Real.softplus ·)`
at input `x`. -/
def twoLayerSoftplusGrad (y x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let z0 : ℝ := x 0 + 2 * x 1
  let z1 : ℝ := -x 0 + x 1
  let a0 : ℝ := Real.softplus z0
  let a1 : ℝ := Real.softplus z1
  let r0 : ℝ := a0 - a1 - y 0
  let r1 : ℝ := 2 * a0 + a1 - y 1
  let q0 : ℝ := (r0 + 2 * r1) * (Real.exp z0 / (1 + Real.exp z0))
  let q1 : ℝ := (-r0 + r1) * (Real.exp z1 / (1 + Real.exp z1))
  fun j ↦ if j = 0 then q0 - q1 else 2 * q0 + q1

private lemma twoLayerSoftplusNet_adjoint_eq (y x : Fin 2 → ℝ) :
    twoLayerSoftplusNet.chain.adjointAt
        (twoLayerSoftplusNet.chain.hiddenAct Real.softplus) (fun u ↦ u - y) x 0 =
      twoLayerSoftplusGrad y x := by
  have hhid0 : twoLayerSoftplusNet.chain.hiddenAct Real.softplus 0 = Real.softplus := by
    apply ANNChain.hiddenAct_of_lt; simp [twoLayerSoftplusNet]
  have hhid1 : twoLayerSoftplusNet.chain.hiddenAct Real.softplus 1 = id := by
    simpa [twoLayerSoftplusNet] using twoLayerSoftplusNet.chain.hiddenAct_last Real.softplus
  ext j
  fin_cases j <;>
    simp only [ANNChain.adjointAt_cons_zero, ANNChain.adjointAt_single_zero,
      hhid0, hhid1, twoLayerSoftplusGrad] <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoLayerW1, twoLayerW2,
      AffineLayer.eval_apply, Function.swap] <;>
    ring

/-- Concrete 2-layer `softplus` non-vacuity witness on `Fin 2 → ℝ`: `HasPosDims` holds, the
backpropagation adjoint equals the explicit closed-form gradient `twoLayerSoftplusGrad y x`,
gives the exact Fréchet derivative of `sqErrorLoss y (twoLayerSoftplusNet.realize Real.softplus ·)`
at every `(x, y)`, and evaluates at `(0, 0)` to `((3 / 2) * log 2, (15 / 2) * log 2)`. -/
theorem exists_twoLayer_softplus_backprop_witness :
    twoLayerSoftplusNet.length = 2 ∧
    twoLayerSoftplusNet.HasPosDims ∧
    (∀ y x : Fin 2 → ℝ,
      HasFDerivAt (fun p ↦ sqErrorLoss y (twoLayerSoftplusNet.realize Real.softplus p))
        (dotCLM (twoLayerSoftplusGrad y x)) x ∧
      twoLayerSoftplusNet.chain.adjointAt
        (twoLayerSoftplusNet.chain.hiddenAct Real.softplus) (fun u ↦ u - y) x 0 =
        twoLayerSoftplusGrad y x) ∧
    twoLayerSoftplusGrad 0 0 0 = (3 / 2 : ℝ) * Real.log 2 ∧
    twoLayerSoftplusGrad 0 0 1 = (15 / 2 : ℝ) * Real.log 2 := by
  refine ⟨rfl, ?_, fun y x ↦ ?_, ?_, ?_⟩
  · simp [twoLayerSoftplusNet]
  · have hadj := twoLayerSoftplusNet_adjoint_eq y x
    refine ⟨?_, hadj⟩
    simpa only [hadj] using twoLayerSoftplusNet.hasFDerivAt_sqErrorLoss_realize_softplus y x
  · simp [twoLayerSoftplusGrad, Real.softplus_zero]; ring
  · simp [twoLayerSoftplusGrad, Real.softplus_zero]; ring

/-- Explicit depth-2 positive-dimension `ANN` (`ℝ¹ → ℝ¹ → ℝ¹`) realizing `p ↦ Real.softplus (p 0)`
and witnessing non-convexity of the squared-error softplus loss. -/
abbrev nonconvexSoftplusNet : ANN :=
  ⟨1, 1, ANNChain.cons ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
    (ANNChain.single ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩)⟩

private lemma nonconvexSoftplusNet_realize (p : Fin 1 → ℝ) :
    nonconvexSoftplusNet.realize Real.softplus p = fun _ ↦ Real.softplus (p 0) := by
  ext i; fin_cases i; simp [nonconvexSoftplusNet, AffineLayer.eval_apply]

/-- Sharpness witness: there exists a positive-dimension `softplus` network `N` (`ℝ¹ → ℝ¹ → ℝ¹`)
and target `y` such that `p ↦ sqErrorLoss y (N.realize Real.softplus p)` is not convex on
`Set.univ`. -/
theorem exists_not_convexOn_sqErrorLoss_softplus :
    ∃ (N : ANN) (y : Fin N.outDim → ℝ),
      N.HasPosDims ∧
      ¬ ConvexOn ℝ Set.univ (fun p ↦ sqErrorLoss y (N.realize Real.softplus p)) := by
  let y : Fin 1 → ℝ := fun _ ↦ 20
  refine ⟨nonconvexSoftplusNet, y, by simp [nonconvexSoftplusNet], fun hc ↦ ?_⟩
  let p₀ : Fin 1 → ℝ := fun _ ↦ -Real.log 9
  let p₁ : Fin 1 → ℝ := fun _ ↦ Real.log 9
  have hmid : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁ = 0 := by ext i; simp [p₀, p₁]
  have hconv := hc.2 (Set.mem_univ p₀) (Set.mem_univ p₁)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only at hconv
  have hconv' : sqErrorLoss y (nonconvexSoftplusNet.realize Real.softplus 0) ≤
      (1 / 2 : ℝ) * sqErrorLoss y (nonconvexSoftplusNet.realize Real.softplus p₀) +
        (1 / 2 : ℝ) * sqErrorLoss y (nonconvexSoftplusNet.realize Real.softplus p₁) := by
    simpa only [hmid, smul_eq_mul] using hconv
  have hloss : ∀ t : ℝ, sqErrorLoss y (nonconvexSoftplusNet.realize Real.softplus (fun _ ↦ t)) =
      (1 / 2 : ℝ) * (Real.softplus t - 20) ^ 2 := by
    intro t; rw [sqErrorLoss_def, nonconvexSoftplusNet_realize]; simp [y]
  have h0 : sqErrorLoss y (nonconvexSoftplusNet.realize Real.softplus 0) =
      (1 / 2 : ℝ) * (Real.log 2 - 20) ^ 2 := by
    have h := hloss 0
    change sqErrorLoss y (nonconvexSoftplusNet.realize Real.softplus 0) = _ at h
    simpa [Real.softplus_zero] using h
  have hm : sqErrorLoss y (nonconvexSoftplusNet.realize Real.softplus p₀) =
      (1 / 2 : ℝ) * (Real.log (10 / 9) - 20) ^ 2 := by
    have hs : Real.softplus (-Real.log 9) = Real.log (10 / 9) := by
      rw [Real.softplus_def, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    simpa [p₀, hs] using hloss (-Real.log 9)
  have hp : sqErrorLoss y (nonconvexSoftplusNet.realize Real.softplus p₁) =
      (1 / 2 : ℝ) * (Real.log 10 - 20) ^ 2 := by
    have hs : Real.softplus (Real.log 9) = Real.log 10 := by
      rw [Real.softplus_def, Real.exp_log (by norm_num)]; norm_num
    simpa [p₁, hs] using hloss (Real.log 9)
  rw [h0, hm, hp] at hconv'
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp 1 < 25 / 9 := by linarith [Real.exp_one_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp_gt
  have hlog10_9_pos : 0 < Real.log (10 / 9) := Real.log_pos (by norm_num)
  have hlog10_9_lt : Real.log (10 / 9) < 1 := by
    simpa [Real.log_exp] using
      Real.log_lt_log (by norm_num) (by linarith : (10 / 9 : ℝ) < Real.exp 1)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog10_lt : Real.log 10 < 4 := by
    have h4 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    have h16 : (10 : ℝ) < Real.exp 4 := by
      have h2p : (16 : ℝ) < (Real.exp 1) ^ 4 := by nlinarith
      have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by simp [← Real.exp_natCast_mul]
      linarith
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h16
  have hlog25_9 : 1 < Real.log (25 / 9) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hdiff : 1 < Real.log (10 / 9) + Real.log 10 - 2 * Real.log 2 := by
    have hsum : Real.log (10 / 9) + Real.log 10 = Real.log (100 / 9) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2l : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]; norm_num
    have hsub : Real.log (100 / 9) - Real.log 4 = Real.log (25 / 9) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    linarith
  have hsq1 : Real.log (10 / 9) ^ 2 < 1 := by nlinarith
  have hsq2 : Real.log 10 ^ 2 < 16 := by nlinarith
  nlinarith [sq_nonneg (Real.log 2)]

end Witnesses

end NeuralNetwork
