module

public import PaperLib.Optimization.InputConvexNetwork.Basic

/-!
# Partially Input Convex Neural Networks (PICNN Type I and Type II)

Reusable optimization infrastructure for partially input convex neural networks (PICNNs)
with an unconstrained auxiliary feature stream `v^{(l)}` and an input-convex decision-variable
stream `h^{(l)}`, covering both the gated architecture (Type I, `PicnnGated`) and the simplified
additive architecture (Type II, `PicnnAdditive`), together with their exact fixed-auxiliary-input
reductions to `Ficnn`.

## Main declarations

- **Hadamard product and diagonal scaling**: `Optimization.hadamard`, `hadamard_one_right`,
  `hadamard_one_left`, `hadamard_comm`, `mulVec_hadamard_eq_mul_diagonal`, `mul_diagonal_nonneg`.
- **PICNN Type I (`PicnnGated`)**: `Optimization.PicnnGated`, `PicnnGated.evalAux`,
  `PicnnGated.evalFirstXGate`, `PicnnGated.evalInterHGate`, `PicnnGated.evalInterXGate`,
  `PicnnGated.evalHidden`, `PicnnGated.eval`, `PicnnGated.evalScalar`,
  `PicnnGated.IsNonnegWeights`, `PicnnGated.IsSkipFree`, `PicnnGated.IsNonnegFirstSkip`,
  `PicnnGated.toFicnn`, `PicnnGated.evalHidden_eq_toFicnn`, `PicnnGated.eval_eq_toFicnn`,
  `PicnnGated.evalScalar_eq_toFicnn`, `PicnnGated.totalHiddenNeurons_toFicnn`,
  `PicnnGated.isNonnegWeights_toFicnn`, `PicnnGated.isSkipFree_toFicnn`,
  `PicnnGated.isNonnegInputWeights_toFicnn`, `PicnnGated.convexOn_evalHidden`,
  `PicnnGated.convexOn_eval`, `PicnnGated.convexOn_eval_relu`, `PicnnGated.convexOn_evalScalar`,
  `PicnnGated.convexOn_evalScalar_relu`, `PicnnGated.monotone_eval_of_isSkipFree`,
  `PicnnGated.convexOn_eval_comp_of_isSkipFree`.
- **PICNN Type II (`PicnnAdditive`)**: `Optimization.PicnnAdditive`, `PicnnAdditive.evalAux`,
  `PicnnAdditive.evalHidden`, `PicnnAdditive.eval`, `PicnnAdditive.evalScalar`,
  `PicnnAdditive.IsNonnegWeights`, `PicnnAdditive.IsSkipFree`, `PicnnAdditive.IsNonnegFirstSkip`,
  `PicnnAdditive.toPicnnGated`, `PicnnAdditive.eval_eq_toPicnnGated`, `PicnnAdditive.toFicnn`,
  `PicnnAdditive.evalHidden_eq_toFicnn`, `PicnnAdditive.eval_eq_toFicnn`,
  `PicnnAdditive.evalScalar_eq_toFicnn`, `PicnnAdditive.totalHiddenNeurons_toFicnn`,
  `PicnnAdditive.isNonnegWeights_toFicnn`, `PicnnAdditive.isSkipFree_toFicnn`,
  `PicnnAdditive.isNonnegInputWeights_toFicnn`, `PicnnAdditive.convexOn_evalHidden`,
  `PicnnAdditive.convexOn_eval`, `PicnnAdditive.convexOn_eval_relu`,
  `PicnnAdditive.convexOn_evalScalar`, `PicnnAdditive.convexOn_evalScalar_relu`,
  `PicnnAdditive.monotone_eval_of_isSkipFree`, `PicnnAdditive.convexOn_eval_comp_of_isSkipFree`.
- **Nontrivial `Fin 2` witnesses**: `exists_picnnGated_isNonnegWeights_fin2`,
  `exists_picnnGated_not_isNonnegWeights_fin2`, `exists_picnnGated_isSkipFree_and_not_fin2`,
  `exists_picnnGated_isNonnegFirstSkip_and_not_fin2`, `exists_picnnAdditive_isNonnegWeights_fin2`,
  `exists_picnnAdditive_not_isNonnegWeights_fin2`, `exists_picnnAdditive_isSkipFree_and_not_fin2`,
  `exists_picnnAdditive_isNonnegFirstSkip_and_not_fin2`,
  `exists_picnn_convex_in_x_not_convex_in_y_fin2`, `exists_picnnGated_neg_gate_not_convex_fin2`.

## References

* Amirhossein Taghvaei, Bamdad Hosseini, *An Optimal Transport Formulation of Bayes' Law for
  Nonlinear Filtering Algorithms*, arXiv:2203.11869 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace Optimization

/-! ### 1. Hadamard Product and Diagonal Scaling Helpers -/

section HadamardHelpers

/-- Coordinatewise (Hadamard) product `a ⊙ b` of two real vectors on an index type `ι`. -/
def hadamard {ι : Type*} (a b : ι → ℝ) : ι → ℝ := fun i ↦ a i * b i

theorem hadamard_def {ι : Type*} (a b : ι → ℝ) : hadamard a b = fun i ↦ a i * b i := rfl

@[simp, grind =]
theorem hadamard_apply {ι : Type*} (a b : ι → ℝ) (i : ι) : hadamard a b i = a i * b i := rfl

/-- Right multiplicative identity for the Hadamard product. -/
@[simp]
theorem hadamard_one_right {ι : Type*} (a : ι → ℝ) : hadamard a 1 = a :=
  funext fun i ↦ mul_one (a i)

/-- Left multiplicative identity for the Hadamard product. -/
@[simp]
theorem hadamard_one_left {ι : Type*} (a : ι → ℝ) : hadamard 1 a = a :=
  funext fun i ↦ one_mul (a i)

/-- Commutativity of the Hadamard product. -/
theorem hadamard_comm {ι : Type*} (a b : ι → ℝ) : hadamard a b = hadamard b a :=
  funext fun i ↦ mul_comm (a i) (b i)

/-- Left multiplication of `u ⊙ g` by `W` equals left multiplication of `u` by the
column-scaled matrix `W * Matrix.diagonal g`. -/
theorem mulVec_hadamard_eq_mul_diagonal {m n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (u g : n → ℝ) :
    W *ᵥ hadamard u g = (W * Matrix.diagonal g) *ᵥ u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, hadamard_apply, Matrix.mul_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Column-scaling an entrywise nonnegative matrix `W` by a nonnegative vector `g` preserves
entrywise nonnegativity. -/
theorem mul_diagonal_nonneg {m n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix m n ℝ} {g : n → ℝ} (hW : ∀ i j, 0 ≤ W i j) (hg : ∀ j, 0 ≤ g j) :
    ∀ i j, 0 ≤ (W * Matrix.diagonal g) i j := fun i j ↦ by
  rw [Matrix.mul_diagonal]
  exact mul_nonneg (hW i j) (hg j)

end HadamardHelpers

/-! ### 2. PICNN Type I — Gated Architecture (`PicnnGated`) -/

/-- Type I (gated) partially input convex neural network (PICNN) of depth `L = k + 2` with convex
input dimension `nIn`, output dimension `nOut`, convex hidden widths `hWidth : Fin (k + 1) → ℕ`,
and auxiliary stream widths `vWidth : Fin (k + 2) → ℕ` starting at `v^{(0)} = y`. -/
@[ext]
structure PicnnGated {k : ℕ} (nIn nOut : ℕ) (hWidth : Fin (k + 1) → ℕ)
    (vWidth : Fin (k + 2) → ℕ) where
  /-- Auxiliary stream weight matrices `W_v^{(l+1)}` for `l : Fin (k + 1)`. -/
  auxWeight : (l : Fin (k + 1)) → Matrix (Fin (vWidth l.succ)) (Fin (vWidth l.castSucc)) ℝ
  /-- Auxiliary stream bias vectors `b_v^{(l+1)}` for `l : Fin (k + 1)`. -/
  auxBias : (l : Fin (k + 1)) → Fin (vWidth l.succ) → ℝ
  /-- Input-to-first-hidden-layer weight matrix `S^{(1)}`. -/
  firstSkip : Matrix (Fin (hWidth 0)) (Fin nIn) ℝ
  /-- First hidden layer auxiliary-to-convex weight matrix `W_{vh}^{(1)}`. -/
  firstAuxToHid : Matrix (Fin (hWidth 0)) (Fin (vWidth 0)) ℝ
  /-- First hidden layer bias vector `b_h^{(1)}`. -/
  firstBias : Fin (hWidth 0) → ℝ
  /-- First hidden layer input-gate weight matrix `W_{v \tilde x}^{(1)}`. -/
  firstXGateWeight : Matrix (Fin nIn) (Fin (vWidth 0)) ℝ
  /-- First hidden layer input-gate bias vector `b_{v \tilde x}^{(1)}`. -/
  firstXGateBias : Fin nIn → ℝ
  /-- Inter-hidden-layer convex weight matrices `W_h^{(l+2)}` for `l : Fin k`. -/
  interWeight : (l : Fin k) → Matrix (Fin (hWidth l.succ)) (Fin (hWidth l.castSucc)) ℝ
  /-- Input skip-connection weight matrices `S^{(l+2)}` for `l : Fin k`. -/
  interSkip : (l : Fin k) → Matrix (Fin (hWidth l.succ)) (Fin nIn) ℝ
  /-- Auxiliary-to-convex weight matrices `W_{vh}^{(l+2)}` for `l : Fin k`. -/
  interAuxToHid : (l : Fin k) → Matrix (Fin (hWidth l.succ)) (Fin (vWidth l.castSucc.succ)) ℝ
  /-- Hidden layer bias vectors `b_h^{(l+2)}` for `l : Fin k`. -/
  interBias : (l : Fin k) → Fin (hWidth l.succ) → ℝ
  /-- Hidden-state gate weight matrices `W_{v \tilde h}^{(l+2)}` for `l : Fin k`. -/
  interHGateWeight :
    (l : Fin k) → Matrix (Fin (hWidth l.castSucc)) (Fin (vWidth l.castSucc.succ)) ℝ
  /-- Hidden-state gate bias vectors `b_{v \tilde h}^{(l+2)}` for `l : Fin k`. -/
  interHGateBias : (l : Fin k) → Fin (hWidth l.castSucc) → ℝ
  /-- Input-skip gate weight matrices `W_{v \tilde x}^{(l+2)}` for `l : Fin k`. -/
  interXGateWeight : (l : Fin k) → Matrix (Fin nIn) (Fin (vWidth l.castSucc.succ)) ℝ
  /-- Input-skip gate bias vectors `b_{v \tilde x}^{(l+2)}` for `l : Fin k`. -/
  interXGateBias : (l : Fin k) → Fin nIn → ℝ
  /-- Output layer convex weight matrix `W_h^{(L)}`. -/
  outWeight : Matrix (Fin nOut) (Fin (hWidth (Fin.last k))) ℝ
  /-- Output layer skip-connection weight matrix `S^{(L)}`. -/
  outSkip : Matrix (Fin nOut) (Fin nIn) ℝ
  /-- Output layer auxiliary-to-convex weight matrix `W_{vh}^{(L)}`. -/
  outAuxToHid : Matrix (Fin nOut) (Fin (vWidth (Fin.last (k + 1)))) ℝ
  /-- Output layer bias vector `b_h^{(L)}`. -/
  outBias : Fin nOut → ℝ

namespace PicnnGated

section BasicAPI

variable {k nIn nOut : ℕ} {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
variable (net : PicnnGated nIn nOut hWidth vWidth)

/-- Auxiliary stream `v^{(0)}, …, v^{(L-1)}` under activation `σ₁` starting from `v^{(0)} = y`. -/
def evalAux (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) : (l : Fin (k + 2)) → Fin (vWidth l) → ℝ :=
  Fin.induction y (fun l v i ↦ σ₁ ((net.auxWeight l *ᵥ v + net.auxBias l) i))

@[simp, grind =]
theorem evalAux_zero (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) : net.evalAux σ₁ y 0 = y :=
  Fin.induction_zero ..

@[simp, grind =]
theorem evalAux_succ (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin (k + 1)) :
    net.evalAux σ₁ y l.succ =
      fun i ↦ σ₁ ((net.auxWeight l *ᵥ net.evalAux σ₁ y l.castSucc + net.auxBias l) i) :=
  Fin.induction_succ ..

/-- First-layer input gate `\tilde{x}^{(1)} = W_{v \tilde x}^{(1)} y + b_{v \tilde x}^{(1)}`. -/
def evalFirstXGate (y : Fin (vWidth 0) → ℝ) : Fin nIn → ℝ :=
  net.firstXGateWeight *ᵥ y + net.firstXGateBias

theorem evalFirstXGate_def (y : Fin (vWidth 0) → ℝ) :
    net.evalFirstXGate y = net.firstXGateWeight *ᵥ y + net.firstXGateBias := rfl

@[simp, grind =]
theorem evalFirstXGate_apply (y : Fin (vWidth 0) → ℝ) (j : Fin nIn) :
    net.evalFirstXGate y j = (net.firstXGateWeight *ᵥ y + net.firstXGateBias) j := rfl

/-- Hidden-state gate `\tilde{h}^{(l+2)} = σ₃(W_{v \tilde h}^{(l+2)} v^{(l+1)} + b)` at `l`. -/
def evalInterHGate (σ₁ σ₃ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin k) :
    Fin (hWidth l.castSucc) → ℝ :=
  fun i ↦ σ₃ ((net.interHGateWeight l *ᵥ net.evalAux σ₁ y l.castSucc.succ +
    net.interHGateBias l) i)

theorem evalInterHGate_def (σ₁ σ₃ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin k) :
    net.evalInterHGate σ₁ σ₃ y l =
      fun i ↦ σ₃ ((net.interHGateWeight l *ᵥ net.evalAux σ₁ y l.castSucc.succ +
        net.interHGateBias l) i) := rfl

@[simp, grind =]
theorem evalInterHGate_apply (σ₁ σ₃ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin k)
    (i : Fin (hWidth l.castSucc)) :
    net.evalInterHGate σ₁ σ₃ y l i =
      σ₃ ((net.interHGateWeight l *ᵥ net.evalAux σ₁ y l.castSucc.succ +
        net.interHGateBias l) i) := rfl

/-- Input-skip gate `\tilde{x}^{(l+2)} = W_{v \tilde x}^{(l+2)} v^{(l+1)} + b` at `l`. -/
def evalInterXGate (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin k) : Fin nIn → ℝ :=
  net.interXGateWeight l *ᵥ net.evalAux σ₁ y l.castSucc.succ + net.interXGateBias l

theorem evalInterXGate_def (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin k) :
    net.evalInterXGate σ₁ y l =
      net.interXGateWeight l *ᵥ net.evalAux σ₁ y l.castSucc.succ + net.interXGateBias l := rfl

@[simp, grind =]
theorem evalInterXGate_apply (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin k) (j : Fin nIn) :
    net.evalInterXGate σ₁ y l j =
      (net.interXGateWeight l *ᵥ net.evalAux σ₁ y l.castSucc.succ + net.interXGateBias l) j := rfl

/-- Convex hidden layers `h^{(1)}, …, h^{(L-1)}` under activations `σ₁`, `σ₂`, `σ₃`. -/
def evalHidden (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    (l : Fin (k + 1)) → Fin (hWidth l) → ℝ :=
  Fin.induction
    (fun i ↦ σ₂ ((net.firstSkip *ᵥ hadamard x (net.evalFirstXGate y) +
      net.firstAuxToHid *ᵥ y + net.firstBias) i))
    (fun l h i ↦ σ₂ ((net.interWeight l *ᵥ hadamard h (net.evalInterHGate σ₁ σ₃ y l) +
      net.interSkip l *ᵥ hadamard x (net.evalInterXGate σ₁ y l) +
      net.interAuxToHid l *ᵥ net.evalAux σ₁ y l.castSucc.succ + net.interBias l) i))

@[simp, grind =]
theorem evalHidden_zero (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.evalHidden σ₁ σ₂ σ₃ x y 0 =
      fun i ↦ σ₂ ((net.firstSkip *ᵥ hadamard x (net.evalFirstXGate y) +
        net.firstAuxToHid *ᵥ y + net.firstBias) i) :=
  Fin.induction_zero ..

@[simp, grind =]
theorem evalHidden_succ (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ)
    (l : Fin k) :
    net.evalHidden σ₁ σ₂ σ₃ x y l.succ =
      fun i ↦ σ₂ ((net.interWeight l *ᵥ
          hadamard (net.evalHidden σ₁ σ₂ σ₃ x y l.castSucc) (net.evalInterHGate σ₁ σ₃ y l) +
        net.interSkip l *ᵥ hadamard x (net.evalInterXGate σ₁ y l) +
        net.interAuxToHid l *ᵥ net.evalAux σ₁ y l.castSucc.succ + net.interBias l) i) :=
  Fin.induction_succ ..

/-- Forward pass of a `PicnnGated` with affine output layer
`W_h^{(L)} h^{(L-1)} + S^{(L)} x + W_{vh}^{(L)} v^{(L-1)} + b_h^{(L)}`. -/
def eval (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) : Fin nOut → ℝ :=
  net.outWeight *ᵥ net.evalHidden σ₁ σ₂ σ₃ x y (Fin.last k) + net.outSkip *ᵥ x +
    net.outAuxToHid *ᵥ net.evalAux σ₁ y (Fin.last (k + 1)) + net.outBias

theorem eval_def (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.eval σ₁ σ₂ σ₃ x y =
      net.outWeight *ᵥ net.evalHidden σ₁ σ₂ σ₃ x y (Fin.last k) + net.outSkip *ᵥ x +
        net.outAuxToHid *ᵥ net.evalAux σ₁ y (Fin.last (k + 1)) + net.outBias := rfl

@[simp, grind =]
theorem eval_apply (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) (j : Fin nOut) :
    net.eval σ₁ σ₂ σ₃ x y j =
      (net.outWeight *ᵥ net.evalHidden σ₁ σ₂ σ₃ x y (Fin.last k) + net.outSkip *ᵥ x +
        net.outAuxToHid *ᵥ net.evalAux σ₁ y (Fin.last (k + 1)) + net.outBias) j := rfl

/-- All convex inter-layer weights `W_h^{(l+2)}` and output weights `W_h^{(L)}` are nonnegative. -/
def IsNonnegWeights : Prop :=
  (∀ l i j, 0 ≤ net.interWeight l i j) ∧ (∀ i j, 0 ≤ net.outWeight i j)

@[simp, grind =]
theorem isNonnegWeights_iff :
    net.IsNonnegWeights ↔
      (∀ l i j, 0 ≤ net.interWeight l i j) ∧ (∀ i j, 0 ≤ net.outWeight i j) := Iff.rfl

/-- All direct skip-connection matrices beyond layer 1 vanish (`S^{(l+2)} = 0`, `S^{(L)} = 0`). -/
def IsSkipFree : Prop := (∀ l, net.interSkip l = 0) ∧ net.outSkip = 0

@[simp, grind =]
theorem isSkipFree_iff :
    net.IsSkipFree ↔ (∀ l, net.interSkip l = 0) ∧ net.outSkip = 0 := Iff.rfl

/-- The first-layer input weight matrix `S^{(1)}` is entrywise nonnegative. -/
def IsNonnegFirstSkip : Prop := ∀ i j, 0 ≤ net.firstSkip i j

@[simp, grind =]
theorem isNonnegFirstSkip_iff :
    net.IsNonnegFirstSkip ↔ ∀ i j, 0 ≤ net.firstSkip i j := Iff.rfl

/-- Fixing `σ₁`, `σ₃`, and `y` folds the auxiliary stream and Hadamard gates of `net` into an
equivalent `Ficnn` of identical convex-path widths `hWidth`. -/
@[simps -fullyApplied]
def toFicnn (σ₁ σ₃ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) : Ficnn nIn nOut hWidth where
  firstSkip := net.firstSkip * Matrix.diagonal (net.evalFirstXGate y)
  firstBias := net.firstAuxToHid *ᵥ y + net.firstBias
  interWeight l := net.interWeight l * Matrix.diagonal (net.evalInterHGate σ₁ σ₃ y l)
  interSkip l := net.interSkip l * Matrix.diagonal (net.evalInterXGate σ₁ y l)
  interBias l := net.interAuxToHid l *ᵥ net.evalAux σ₁ y l.castSucc.succ + net.interBias l
  outWeight := net.outWeight
  outSkip := net.outSkip
  outBias := net.outAuxToHid *ᵥ net.evalAux σ₁ y (Fin.last (k + 1)) + net.outBias

/-- Every convex hidden layer of `net` at fixed `y` equals that of `net.toFicnn σ₁ σ₃ y`. -/
theorem evalHidden_eq_toFicnn (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ)
    (l : Fin (k + 1)) :
    net.evalHidden σ₁ σ₂ σ₃ x y l = (net.toFicnn σ₁ σ₃ y).evalHidden σ₂ x l := by
  induction l using Fin.induction with
  | zero =>
    funext i
    rw [evalHidden_zero, Ficnn.evalHidden_zero, toFicnn_firstSkip, toFicnn_firstBias,
      ← mulVec_hadamard_eq_mul_diagonal, add_assoc]
  | succ l ih =>
    funext i
    rw [evalHidden_succ, Ficnn.evalHidden_succ, ih, toFicnn_interWeight, toFicnn_interSkip,
      toFicnn_interBias, ← mulVec_hadamard_eq_mul_diagonal, ← mulVec_hadamard_eq_mul_diagonal,
      add_assoc]

/-- The output of `net` at fixed `y` equals the output of `net.toFicnn σ₁ σ₃ y`. -/
theorem eval_eq_toFicnn (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.eval σ₁ σ₂ σ₃ x y = (net.toFicnn σ₁ σ₃ y).eval σ₂ x := by
  rw [eval_def, Ficnn.eval_def, evalHidden_eq_toFicnn, toFicnn_outWeight, toFicnn_outSkip,
    toFicnn_outBias, add_assoc]

/-- The reduced `Ficnn` has hidden neuron count `∑ l, hWidth l`, independent of `vWidth`. -/
theorem totalHiddenNeurons_toFicnn (σ₁ σ₃ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) :
    (net.toFicnn σ₁ σ₃ y).totalHiddenNeurons = ∑ l : Fin (k + 1), hWidth l :=
  (net.toFicnn σ₁ σ₃ y).totalHiddenNeurons_def

/-- Nonnegativity of convex weights and `σ₃ ≥ 0` preserve `Ficnn.IsNonnegWeights`. -/
theorem isNonnegWeights_toFicnn {net : PicnnGated nIn nOut hWidth vWidth}
    {σ₁ σ₃ : ℝ → ℝ} {y : Fin (vWidth 0) → ℝ} (hW : net.IsNonnegWeights) (hσ₃ : ∀ t, 0 ≤ σ₃ t) :
    (net.toFicnn σ₁ σ₃ y).IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]
  refine ⟨fun l i j ↦ ?_, hW.2⟩
  rw [toFicnn_interWeight]
  exact mul_diagonal_nonneg (hW.1 l) (fun r ↦ hσ₃ _) i j

/-- Skip-freeness of `PicnnGated` is preserved by `toFicnn`. -/
theorem isSkipFree_toFicnn {net : PicnnGated nIn nOut hWidth vWidth}
    {σ₁ σ₃ : ℝ → ℝ} {y : Fin (vWidth 0) → ℝ} (hsf : net.IsSkipFree) :
    (net.toFicnn σ₁ σ₃ y).IsSkipFree := by
  rw [Ficnn.isSkipFree_iff]
  refine ⟨fun l ↦ ?_, hsf.2⟩
  rw [toFicnn_interSkip]
  dsimp only
  rw [hsf.1 l, Matrix.zero_mul]

/-- A skip-free `PicnnGated` with nonnegative `S^{(1)}` and nonnegative first-layer input gate
reduces to a `Ficnn` with nonnegative input weights. -/
theorem isNonnegInputWeights_toFicnn {net : PicnnGated nIn nOut hWidth vWidth}
    {σ₁ σ₃ : ℝ → ℝ} {y : Fin (vWidth 0) → ℝ} (hsf : net.IsSkipFree)
    (hfirst : net.IsNonnegFirstSkip) (hgate : ∀ j, 0 ≤ net.evalFirstXGate y j) :
    (net.toFicnn σ₁ σ₃ y).IsNonnegInputWeights :=
  Ficnn.isNonnegInputWeights_of_isSkipFree (isSkipFree_toFicnn hsf)
    (mul_diagonal_nonneg hfirst hgate)

/-- Every convex hidden neuron of a `PicnnGated` with nonnegative convex weights, `σ₃ ≥ 0`, and
convex nondecreasing `σ₂` is globally convex in `x` for any fixed `y` and `σ₁`. -/
theorem convexOn_evalHidden {σ₁ σ₂ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂)
    (hσ₃ : ∀ t, 0 ≤ σ₃ t) (l : Fin (k + 1)) (i : Fin (hWidth l)) :
    ConvexOn ℝ Set.univ (fun x ↦ net.evalHidden σ₁ σ₂ σ₃ x y l i) := by
  have hfn : (fun x ↦ net.evalHidden σ₁ σ₂ σ₃ x y l i) =
      (fun x ↦ (net.toFicnn σ₁ σ₃ y).evalHidden σ₂ x l i) :=
    funext fun x ↦ congrFun (net.evalHidden_eq_toFicnn σ₁ σ₂ σ₃ x y l) i
  rw [hfn]
  exact (net.toFicnn σ₁ σ₃ y).convexOn_evalHidden
    (isNonnegWeights_toFicnn hW hσ₃) hσ₂_conv hσ₂_mono l i

/-- Every output coordinate of a `PicnnGated` with nonnegative convex weights, `σ₃ ≥ 0`, and convex
nondecreasing `σ₂` is globally convex in `x` for any fixed `y` and `σ₁`. -/
theorem convexOn_eval {σ₁ σ₂ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂)
    (hσ₃ : ∀ t, 0 ≤ σ₃ t) (j : Fin nOut) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval σ₁ σ₂ σ₃ x y j) := by
  have hfn : (fun x ↦ net.eval σ₁ σ₂ σ₃ x y j) =
      (fun x ↦ (net.toFicnn σ₁ σ₃ y).eval σ₂ x j) :=
    funext fun x ↦ congrFun (net.eval_eq_toFicnn σ₁ σ₂ σ₃ x y) j
  rw [hfn]
  exact (net.toFicnn σ₁ σ₃ y).convexOn_eval
    (isNonnegWeights_toFicnn hW hσ₃) hσ₂_conv hσ₂_mono j

/-- ReLU specialization of `PicnnGated.convexOn_eval`. -/
theorem convexOn_eval_relu {σ₁ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₃ : ∀ t, 0 ≤ σ₃ t) (j : Fin nOut) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval σ₁ Real.relu σ₃ x y j) :=
  net.convexOn_eval y hW convexOn_relu Real.relu_mono hσ₃ j

/-- A skip-free `PicnnGated` with nonnegative convex weights, nonnegative `S^{(1)}`, nonnegative
first-layer input gate at `y`, `σ₃ ≥ 0`, and nondecreasing `σ₂` is monotone in `x`. -/
theorem monotone_eval_of_isSkipFree {σ₁ σ₂ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hsf : net.IsSkipFree) (hfirst : net.IsNonnegFirstSkip)
    (hgate : ∀ j, 0 ≤ net.evalFirstXGate y j) (hσ₂_mono : Monotone σ₂) (hσ₃ : ∀ t, 0 ≤ σ₃ t) :
    Monotone (fun x ↦ net.eval σ₁ σ₂ σ₃ x y) := by
  have hfn : (fun x ↦ net.eval σ₁ σ₂ σ₃ x y) = (net.toFicnn σ₁ σ₃ y).eval σ₂ :=
    funext fun x ↦ net.eval_eq_toFicnn σ₁ σ₂ σ₃ x y
  rw [hfn]
  exact (net.toFicnn σ₁ σ₃ y).monotone_eval
    (isNonnegWeights_toFicnn hW hσ₃) (isNonnegInputWeights_toFicnn hsf hfirst hgate) hσ₂_mono

/-- Composition of a skip-free monotone `PicnnGated` decoder (for fixed `y`) with any
coordinatewise convex encoder `g : E → Fin nIn → ℝ` on a convex set `s` is convex on `s`. -/
theorem convexOn_eval_comp_of_isSkipFree {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {σ₁ σ₂ σ₃ : ℝ → ℝ} {s : Set E} {g : E → Fin nIn → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hsf : net.IsSkipFree) (hfirst : net.IsNonnegFirstSkip)
    (hgate : ∀ r, 0 ≤ net.evalFirstXGate y r)
    (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂) (hσ₃ : ∀ t, 0 ≤ σ₃ t)
    (hs : Convex ℝ s) (hg : ∀ r, ConvexOn ℝ s (fun e ↦ g e r)) (j : Fin nOut) :
    ConvexOn ℝ s (fun e ↦ net.eval σ₁ σ₂ σ₃ (g e) y j) := by
  have hfn : (fun e ↦ net.eval σ₁ σ₂ σ₃ (g e) y j) =
      (fun e ↦ (net.toFicnn σ₁ σ₃ y).eval σ₂ (g e) j) :=
    funext fun e ↦ congrFun (net.eval_eq_toFicnn σ₁ σ₂ σ₃ (g e) y) j
  rw [hfn]
  exact (net.toFicnn σ₁ σ₃ y).convexOn_eval_comp
    (isNonnegWeights_toFicnn hW hσ₃) (isNonnegInputWeights_toFicnn hsf hfirst hgate)
    hσ₂_conv hσ₂_mono hs hg j

end BasicAPI

section ScalarAPI

variable {k nIn : ℕ} {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
variable (net : PicnnGated nIn 1 hWidth vWidth)

/-- Scalar evaluation of a single-output `PicnnGated` (`nOut = 1`). -/
def evalScalar (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) : ℝ :=
  net.eval σ₁ σ₂ σ₃ x y 0

theorem evalScalar_def (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.evalScalar σ₁ σ₂ σ₃ x y = net.eval σ₁ σ₂ σ₃ x y 0 := rfl

/-- Scalar version of `PicnnGated.eval_eq_toFicnn`. -/
theorem evalScalar_eq_toFicnn (σ₁ σ₂ σ₃ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.evalScalar σ₁ σ₂ σ₃ x y = (net.toFicnn σ₁ σ₃ y).evalScalar σ₂ x := by
  rw [evalScalar_def, Ficnn.evalScalar_def, eval_eq_toFicnn]

/-- Scalar version of `PicnnGated.convexOn_eval`. -/
theorem convexOn_evalScalar {σ₁ σ₂ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂)
    (hσ₃ : ∀ t, 0 ≤ σ₃ t) :
    ConvexOn ℝ Set.univ (fun x ↦ net.evalScalar σ₁ σ₂ σ₃ x y) :=
  net.convexOn_eval y hW hσ₂_conv hσ₂_mono hσ₃ 0

/-- Scalar ReLU version of `PicnnGated.convexOn_eval`. -/
theorem convexOn_evalScalar_relu {σ₁ σ₃ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₃ : ∀ t, 0 ≤ σ₃ t) :
    ConvexOn ℝ Set.univ (fun x ↦ net.evalScalar σ₁ Real.relu σ₃ x y) :=
  net.convexOn_eval_relu y hW hσ₃ 0

end ScalarAPI

end PicnnGated

/-! ### 3. PICNN Type II — Additive Architecture (`PicnnAdditive`) -/

/-- Type II (additive) partially input convex neural network (PICNN) of depth `L = k + 2` with
convex input dimension `nIn`, output dimension `nOut`, convex hidden widths
`hWidth : Fin (k + 1) → ℕ`, and auxiliary stream widths `vWidth : Fin (k + 2) → ℕ`. The auxiliary
stream couples to the convex stream purely through additive terms without Hadamard gates. -/
@[ext]
structure PicnnAdditive {k : ℕ} (nIn nOut : ℕ) (hWidth : Fin (k + 1) → ℕ)
    (vWidth : Fin (k + 2) → ℕ) where
  /-- Auxiliary stream weight matrices `W_v^{(l+1)}` for `l : Fin (k + 1)`. -/
  auxWeight : (l : Fin (k + 1)) → Matrix (Fin (vWidth l.succ)) (Fin (vWidth l.castSucc)) ℝ
  /-- Auxiliary stream bias vectors `b_v^{(l+1)}` for `l : Fin (k + 1)`. -/
  auxBias : (l : Fin (k + 1)) → Fin (vWidth l.succ) → ℝ
  /-- Input-to-first-hidden-layer weight matrix `S^{(1)}`. -/
  firstSkip : Matrix (Fin (hWidth 0)) (Fin nIn) ℝ
  /-- First hidden layer auxiliary-to-convex weight matrix `W_{vh}^{(1)}`. -/
  firstAuxToHid : Matrix (Fin (hWidth 0)) (Fin (vWidth 0)) ℝ
  /-- First hidden layer bias vector `b_h^{(1)}`. -/
  firstBias : Fin (hWidth 0) → ℝ
  /-- Inter-hidden-layer convex weight matrices `W_h^{(l+2)}` for `l : Fin k`. -/
  interWeight : (l : Fin k) → Matrix (Fin (hWidth l.succ)) (Fin (hWidth l.castSucc)) ℝ
  /-- Input skip-connection weight matrices `S^{(l+2)}` for `l : Fin k`. -/
  interSkip : (l : Fin k) → Matrix (Fin (hWidth l.succ)) (Fin nIn) ℝ
  /-- Auxiliary-to-convex weight matrices `W_{vh}^{(l+2)}` for `l : Fin k`. -/
  interAuxToHid : (l : Fin k) → Matrix (Fin (hWidth l.succ)) (Fin (vWidth l.castSucc.succ)) ℝ
  /-- Hidden layer bias vectors `b_h^{(l+2)}` for `l : Fin k`. -/
  interBias : (l : Fin k) → Fin (hWidth l.succ) → ℝ
  /-- Output layer convex weight matrix `W_h^{(L)}`. -/
  outWeight : Matrix (Fin nOut) (Fin (hWidth (Fin.last k))) ℝ
  /-- Output layer skip-connection weight matrix `S^{(L)}`. -/
  outSkip : Matrix (Fin nOut) (Fin nIn) ℝ
  /-- Output layer auxiliary-to-convex weight matrix `W_{vh}^{(L)}`. -/
  outAuxToHid : Matrix (Fin nOut) (Fin (vWidth (Fin.last (k + 1)))) ℝ
  /-- Output layer bias vector `b_h^{(L)}`. -/
  outBias : Fin nOut → ℝ

namespace PicnnAdditive

section BasicAPI

variable {k nIn nOut : ℕ} {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
variable (net : PicnnAdditive nIn nOut hWidth vWidth)

/-- Auxiliary stream `v^{(0)}, …, v^{(L-1)}` under activation `σ₁` starting from `v^{(0)} = y`. -/
def evalAux (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) : (l : Fin (k + 2)) → Fin (vWidth l) → ℝ :=
  Fin.induction y (fun l v i ↦ σ₁ ((net.auxWeight l *ᵥ v + net.auxBias l) i))

@[simp, grind =]
theorem evalAux_zero (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) : net.evalAux σ₁ y 0 = y :=
  Fin.induction_zero ..

@[simp, grind =]
theorem evalAux_succ (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin (k + 1)) :
    net.evalAux σ₁ y l.succ =
      fun i ↦ σ₁ ((net.auxWeight l *ᵥ net.evalAux σ₁ y l.castSucc + net.auxBias l) i) :=
  Fin.induction_succ ..

/-- Convex hidden layers `h^{(1)}, …, h^{(L-1)}` under activations `σ₁`, `σ₂`. -/
def evalHidden (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    (l : Fin (k + 1)) → Fin (hWidth l) → ℝ :=
  Fin.induction
    (fun i ↦ σ₂ ((net.firstSkip *ᵥ x + net.firstAuxToHid *ᵥ y + net.firstBias) i))
    (fun l h i ↦ σ₂ ((net.interWeight l *ᵥ h + net.interSkip l *ᵥ x +
      net.interAuxToHid l *ᵥ net.evalAux σ₁ y l.castSucc.succ + net.interBias l) i))

@[simp, grind =]
theorem evalHidden_zero (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.evalHidden σ₁ σ₂ x y 0 =
      fun i ↦ σ₂ ((net.firstSkip *ᵥ x + net.firstAuxToHid *ᵥ y + net.firstBias) i) :=
  Fin.induction_zero ..

@[simp, grind =]
theorem evalHidden_succ (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin k) :
    net.evalHidden σ₁ σ₂ x y l.succ =
      fun i ↦ σ₂ ((net.interWeight l *ᵥ net.evalHidden σ₁ σ₂ x y l.castSucc +
        net.interSkip l *ᵥ x +
        net.interAuxToHid l *ᵥ net.evalAux σ₁ y l.castSucc.succ + net.interBias l) i) :=
  Fin.induction_succ ..

/-- Forward pass of a `PicnnAdditive` with affine output layer
`W_h^{(L)} h^{(L-1)} + S^{(L)} x + W_{vh}^{(L)} v^{(L-1)} + b_h^{(L)}`. -/
def eval (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) : Fin nOut → ℝ :=
  net.outWeight *ᵥ net.evalHidden σ₁ σ₂ x y (Fin.last k) + net.outSkip *ᵥ x +
    net.outAuxToHid *ᵥ net.evalAux σ₁ y (Fin.last (k + 1)) + net.outBias

theorem eval_def (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.eval σ₁ σ₂ x y =
      net.outWeight *ᵥ net.evalHidden σ₁ σ₂ x y (Fin.last k) + net.outSkip *ᵥ x +
        net.outAuxToHid *ᵥ net.evalAux σ₁ y (Fin.last (k + 1)) + net.outBias := rfl

@[simp, grind =]
theorem eval_apply (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) (j : Fin nOut) :
    net.eval σ₁ σ₂ x y j =
      (net.outWeight *ᵥ net.evalHidden σ₁ σ₂ x y (Fin.last k) + net.outSkip *ᵥ x +
        net.outAuxToHid *ᵥ net.evalAux σ₁ y (Fin.last (k + 1)) + net.outBias) j := rfl

/-- All convex inter-layer weights `W_h^{(l+2)}` and output weights `W_h^{(L)}` are nonnegative. -/
def IsNonnegWeights : Prop :=
  (∀ l i j, 0 ≤ net.interWeight l i j) ∧ (∀ i j, 0 ≤ net.outWeight i j)

@[simp, grind =]
theorem isNonnegWeights_iff :
    net.IsNonnegWeights ↔
      (∀ l i j, 0 ≤ net.interWeight l i j) ∧ (∀ i j, 0 ≤ net.outWeight i j) := Iff.rfl

/-- All direct skip-connection matrices beyond layer 1 vanish (`S^{(l+2)} = 0`, `S^{(L)} = 0`). -/
def IsSkipFree : Prop := (∀ l, net.interSkip l = 0) ∧ net.outSkip = 0

@[simp, grind =]
theorem isSkipFree_iff :
    net.IsSkipFree ↔ (∀ l, net.interSkip l = 0) ∧ net.outSkip = 0 := Iff.rfl

/-- The first-layer input weight matrix `S^{(1)}` is entrywise nonnegative. -/
def IsNonnegFirstSkip : Prop := ∀ i j, 0 ≤ net.firstSkip i j

@[simp, grind =]
theorem isNonnegFirstSkip_iff :
    net.IsNonnegFirstSkip ↔ ∀ i j, 0 ≤ net.firstSkip i j := Iff.rfl

/-- Exact embedding of `PicnnAdditive` into `PicnnGated` by setting all gate weight matrices to `0`
and all gate bias vectors to `1`. -/
def toPicnnGated : PicnnGated nIn nOut hWidth vWidth where
  auxWeight := net.auxWeight
  auxBias := net.auxBias
  firstSkip := net.firstSkip
  firstAuxToHid := net.firstAuxToHid
  firstBias := net.firstBias
  firstXGateWeight := 0
  firstXGateBias := 1
  interWeight := net.interWeight
  interSkip := net.interSkip
  interAuxToHid := net.interAuxToHid
  interBias := net.interBias
  interHGateWeight := fun _ ↦ 0
  interHGateBias := fun _ ↦ 1
  interXGateWeight := fun _ ↦ 0
  interXGateBias := fun _ ↦ 1
  outWeight := net.outWeight
  outSkip := net.outSkip
  outAuxToHid := net.outAuxToHid
  outBias := net.outBias

private lemma evalAux_toPicnnGated (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) (l : Fin (k + 2)) :
    net.toPicnnGated.evalAux σ₁ y l = net.evalAux σ₁ y l := by
  induction l using Fin.induction with
  | zero => rw [PicnnGated.evalAux_zero, evalAux_zero]
  | succ l ih =>
    funext i
    rw [PicnnGated.evalAux_succ, evalAux_succ, ih]
    rfl

private lemma evalHidden_eq_toPicnnGated (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ)
    (y : Fin (vWidth 0) → ℝ) (l : Fin (k + 1)) :
    net.evalHidden σ₁ σ₂ x y l = net.toPicnnGated.evalHidden σ₁ σ₂ id x y l := by
  induction l using Fin.induction with
  | zero =>
    funext i
    have hgate : net.toPicnnGated.evalFirstXGate y = 1 := by
      rw [PicnnGated.evalFirstXGate_def]; simp [toPicnnGated]
    rw [evalHidden_zero, PicnnGated.evalHidden_zero, hgate, hadamard_one_right]; rfl
  | succ l ih =>
    funext i
    have hhgate : net.toPicnnGated.evalInterHGate σ₁ id y l = 1 := by
      funext r; rw [PicnnGated.evalInterHGate_apply]; simp [toPicnnGated]
    have hxgate : net.toPicnnGated.evalInterXGate σ₁ y l = 1 := by
      rw [PicnnGated.evalInterXGate_def]; simp [toPicnnGated]
    rw [evalHidden_succ, PicnnGated.evalHidden_succ, ← ih, hhgate, hxgate,
      hadamard_one_right, hadamard_one_right, evalAux_toPicnnGated]; rfl

/-- `PicnnAdditive.toPicnnGated` preserves forward evaluation identically with `σ₃ = id`. -/
theorem eval_eq_toPicnnGated (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.eval σ₁ σ₂ x y = net.toPicnnGated.eval σ₁ σ₂ id x y := by
  rw [eval_def, PicnnGated.eval_def, evalHidden_eq_toPicnnGated, evalAux_toPicnnGated]; rfl

/-- Direct fixed-`y` reduction of `PicnnAdditive` to an equivalent `Ficnn` of identical convex-path
widths `hWidth`, absorbing the auxiliary stream into the layer biases. -/
@[simps -fullyApplied]
def toFicnn (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) : Ficnn nIn nOut hWidth where
  firstSkip := net.firstSkip
  firstBias := net.firstAuxToHid *ᵥ y + net.firstBias
  interWeight := net.interWeight
  interSkip := net.interSkip
  interBias l := net.interAuxToHid l *ᵥ net.evalAux σ₁ y l.castSucc.succ + net.interBias l
  outWeight := net.outWeight
  outSkip := net.outSkip
  outBias := net.outAuxToHid *ᵥ net.evalAux σ₁ y (Fin.last (k + 1)) + net.outBias

/-- Every convex hidden layer of `net` at fixed `y` equals that of `net.toFicnn σ₁ y`. -/
theorem evalHidden_eq_toFicnn (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ)
    (l : Fin (k + 1)) :
    net.evalHidden σ₁ σ₂ x y l = (net.toFicnn σ₁ y).evalHidden σ₂ x l := by
  induction l using Fin.induction with
  | zero =>
    funext i
    rw [evalHidden_zero, Ficnn.evalHidden_zero, toFicnn_firstSkip, toFicnn_firstBias, add_assoc]
  | succ l ih =>
    funext i
    rw [evalHidden_succ, Ficnn.evalHidden_succ, ih, toFicnn_interWeight, toFicnn_interSkip,
      toFicnn_interBias, add_assoc]

/-- The output of `net` at fixed `y` equals the output of `net.toFicnn σ₁ y`. -/
theorem eval_eq_toFicnn (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.eval σ₁ σ₂ x y = (net.toFicnn σ₁ y).eval σ₂ x := by
  rw [eval_def, Ficnn.eval_def, evalHidden_eq_toFicnn, toFicnn_outWeight, toFicnn_outSkip,
    toFicnn_outBias, add_assoc]

/-- The reduced `Ficnn` has hidden neuron count `∑ l, hWidth l`, independent of `vWidth`. -/
theorem totalHiddenNeurons_toFicnn (σ₁ : ℝ → ℝ) (y : Fin (vWidth 0) → ℝ) :
    (net.toFicnn σ₁ y).totalHiddenNeurons = ∑ l : Fin (k + 1), hWidth l :=
  (net.toFicnn σ₁ y).totalHiddenNeurons_def

/-- Nonnegativity of convex weights in `PicnnAdditive` is preserved identically by `toFicnn`. -/
theorem isNonnegWeights_toFicnn {net : PicnnAdditive nIn nOut hWidth vWidth}
    {σ₁ : ℝ → ℝ} {y : Fin (vWidth 0) → ℝ} (hW : net.IsNonnegWeights) :
    (net.toFicnn σ₁ y).IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]; exact hW

/-- Skip-freeness of `PicnnAdditive` is preserved identically by `toFicnn`. -/
theorem isSkipFree_toFicnn {net : PicnnAdditive nIn nOut hWidth vWidth}
    {σ₁ : ℝ → ℝ} {y : Fin (vWidth 0) → ℝ} (hsf : net.IsSkipFree) :
    (net.toFicnn σ₁ y).IsSkipFree := by
  rw [Ficnn.isSkipFree_iff]; exact hsf

/-- A skip-free `PicnnAdditive` with nonnegative `S^{(1)}` unconditionally reduces to a `Ficnn`
with nonnegative input weights, with no gate sign hypothesis. -/
theorem isNonnegInputWeights_toFicnn {net : PicnnAdditive nIn nOut hWidth vWidth}
    {σ₁ : ℝ → ℝ} {y : Fin (vWidth 0) → ℝ} (hsf : net.IsSkipFree)
    (hfirst : net.IsNonnegFirstSkip) :
    (net.toFicnn σ₁ y).IsNonnegInputWeights :=
  Ficnn.isNonnegInputWeights_of_isSkipFree (isSkipFree_toFicnn hsf) hfirst

/-- Every convex hidden neuron of a `PicnnAdditive` with nonnegative convex weights and convex
nondecreasing `σ₂` is globally convex in `x` for any fixed `y` and `σ₁`. -/
theorem convexOn_evalHidden {σ₁ σ₂ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂)
    (l : Fin (k + 1)) (i : Fin (hWidth l)) :
    ConvexOn ℝ Set.univ (fun x ↦ net.evalHidden σ₁ σ₂ x y l i) := by
  have hfn : (fun x ↦ net.evalHidden σ₁ σ₂ x y l i) =
      (fun x ↦ (net.toFicnn σ₁ y).evalHidden σ₂ x l i) :=
    funext fun x ↦ congrFun (net.evalHidden_eq_toFicnn σ₁ σ₂ x y l) i
  rw [hfn]
  exact (net.toFicnn σ₁ y).convexOn_evalHidden (isNonnegWeights_toFicnn hW) hσ₂_conv hσ₂_mono l i

/-- Every output coordinate of a `PicnnAdditive` with nonnegative convex weights and convex
nondecreasing `σ₂` is globally convex in `x` for any fixed `y` and `σ₁`. -/
theorem convexOn_eval {σ₁ σ₂ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂)
    (j : Fin nOut) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval σ₁ σ₂ x y j) := by
  have hfn : (fun x ↦ net.eval σ₁ σ₂ x y j) = (fun x ↦ (net.toFicnn σ₁ y).eval σ₂ x j) :=
    funext fun x ↦ congrFun (net.eval_eq_toFicnn σ₁ σ₂ x y) j
  rw [hfn]
  exact (net.toFicnn σ₁ y).convexOn_eval (isNonnegWeights_toFicnn hW) hσ₂_conv hσ₂_mono j

/-- ReLU specialization of `PicnnAdditive.convexOn_eval`. -/
theorem convexOn_eval_relu {σ₁ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ) (hW : net.IsNonnegWeights)
    (j : Fin nOut) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval σ₁ Real.relu x y j) :=
  net.convexOn_eval y hW convexOn_relu Real.relu_mono j

/-- A skip-free `PicnnAdditive` with nonnegative convex weights, nonnegative `S^{(1)}`, and
nondecreasing `σ₂` is coordinatewise monotone in `x` for any fixed `y` and `σ₁`. -/
theorem monotone_eval_of_isSkipFree {σ₁ σ₂ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hsf : net.IsSkipFree) (hfirst : net.IsNonnegFirstSkip)
    (hσ₂_mono : Monotone σ₂) :
    Monotone (fun x ↦ net.eval σ₁ σ₂ x y) := by
  have hfn : (fun x ↦ net.eval σ₁ σ₂ x y) = (net.toFicnn σ₁ y).eval σ₂ :=
    funext fun x ↦ net.eval_eq_toFicnn σ₁ σ₂ x y
  rw [hfn]
  exact (net.toFicnn σ₁ y).monotone_eval
    (isNonnegWeights_toFicnn hW) (isNonnegInputWeights_toFicnn hsf hfirst) hσ₂_mono

/-- Composition of a skip-free monotone `PicnnAdditive` decoder (for fixed `y`) with any
coordinatewise convex encoder `g : E → Fin nIn → ℝ` on a convex set `s` is convex on `s`. -/
theorem convexOn_eval_comp_of_isSkipFree {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {σ₁ σ₂ : ℝ → ℝ} {s : Set E} {g : E → Fin nIn → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hsf : net.IsSkipFree) (hfirst : net.IsNonnegFirstSkip)
    (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂)
    (hs : Convex ℝ s) (hg : ∀ r, ConvexOn ℝ s (fun e ↦ g e r)) (j : Fin nOut) :
    ConvexOn ℝ s (fun e ↦ net.eval σ₁ σ₂ (g e) y j) := by
  have hfn : (fun e ↦ net.eval σ₁ σ₂ (g e) y j) =
      (fun e ↦ (net.toFicnn σ₁ y).eval σ₂ (g e) j) :=
    funext fun e ↦ congrFun (net.eval_eq_toFicnn σ₁ σ₂ (g e) y) j
  rw [hfn]
  exact (net.toFicnn σ₁ y).convexOn_eval_comp
    (isNonnegWeights_toFicnn hW) (isNonnegInputWeights_toFicnn hsf hfirst)
    hσ₂_conv hσ₂_mono hs hg j

end BasicAPI

section ScalarAPI

variable {k nIn : ℕ} {hWidth : Fin (k + 1) → ℕ} {vWidth : Fin (k + 2) → ℕ}
variable (net : PicnnAdditive nIn 1 hWidth vWidth)

/-- Scalar evaluation of a single-output `PicnnAdditive` (`nOut = 1`). -/
def evalScalar (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) : ℝ :=
  net.eval σ₁ σ₂ x y 0

theorem evalScalar_def (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.evalScalar σ₁ σ₂ x y = net.eval σ₁ σ₂ x y 0 := rfl

/-- Scalar version of `PicnnAdditive.eval_eq_toFicnn`. -/
theorem evalScalar_eq_toFicnn (σ₁ σ₂ : ℝ → ℝ) (x : Fin nIn → ℝ) (y : Fin (vWidth 0) → ℝ) :
    net.evalScalar σ₁ σ₂ x y = (net.toFicnn σ₁ y).evalScalar σ₂ x := by
  rw [evalScalar_def, Ficnn.evalScalar_def, eval_eq_toFicnn]

/-- Scalar version of `PicnnAdditive.convexOn_eval`. -/
theorem convexOn_evalScalar {σ₁ σ₂ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ)
    (hW : net.IsNonnegWeights) (hσ₂_conv : ConvexOn ℝ Set.univ σ₂) (hσ₂_mono : Monotone σ₂) :
    ConvexOn ℝ Set.univ (fun x ↦ net.evalScalar σ₁ σ₂ x y) :=
  net.convexOn_eval y hW hσ₂_conv hσ₂_mono 0

/-- Scalar ReLU version of `PicnnAdditive.convexOn_eval`. -/
theorem convexOn_evalScalar_relu {σ₁ : ℝ → ℝ} (y : Fin (vWidth 0) → ℝ) (hW : net.IsNonnegWeights) :
    ConvexOn ℝ Set.univ (fun x ↦ net.evalScalar σ₁ Real.relu x y) :=
  net.convexOn_eval_relu y hW 0

end ScalarAPI

end PicnnAdditive

/-! ### 4. Nontrivial `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def idMat2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0

private def negIdMat2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 0

private lemma idMat2_nonneg (i j : Fin 2) : 0 ≤ idMat2 i j := by
  simp only [idMat2, Matrix.of_apply]; split_ifs <;> norm_num

private lemma idMat2_mulVec (v : Fin 2 → ℝ) : idMat2 *ᵥ v = v := by
  funext i; fin_cases i <;> simp [idMat2, Matrix.mulVec, dotProduct]

private lemma negIdMat2_mulVec (v : Fin 2 → ℝ) : negIdMat2 *ᵥ v = -v := by
  funext i; fin_cases i <;> simp [negIdMat2, Matrix.mulVec, dotProduct]

private def mkPicnnAdditive2 (Waux S1 Wh Wout Sout WvhOut : Matrix (Fin 2) (Fin 2) ℝ) :
    PicnnAdditive (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2) where
  auxWeight := fun _ ↦ Waux
  auxBias := fun _ ↦ 0
  firstSkip := S1
  firstAuxToHid := 0
  firstBias := 0
  interWeight := fun _ ↦ Wh
  interSkip := fun _ ↦ 0
  interAuxToHid := fun _ ↦ 0
  interBias := fun _ ↦ 0
  outWeight := Wout
  outSkip := Sout
  outAuxToHid := WvhOut
  outBias := 0

/-- Positive witness for `PicnnAdditive.IsNonnegWeights` on `Fin 2`. -/
theorem exists_picnnAdditive_isNonnegWeights_fin2 :
    ∃ net : PicnnAdditive (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2),
      net.IsNonnegWeights ∧
      net.eval Real.relu Real.relu (fun i ↦ if i = 0 then 1 else 2) 0 ≠ 0 := by
  let net := mkPicnnAdditive2 idMat2 idMat2 idMat2 idMat2 0 0
  refine ⟨net, ⟨fun _ ↦ idMat2_nonneg, idMat2_nonneg⟩, fun h0 ↦ ?_⟩
  have hcoord : net.eval Real.relu Real.relu (fun i ↦ if i = 0 then 1 else 2) 0 0 = 0 :=
    congrFun h0 0
  rw [PicnnAdditive.eval_apply, show Fin.last 1 = (0 : Fin 1).succ from rfl,
    PicnnAdditive.evalHidden_succ, show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
    PicnnAdditive.evalHidden_zero] at hcoord
  simp only [net, mkPicnnAdditive2, idMat2_mulVec, Matrix.zero_mulVec, Pi.add_apply,
    Pi.zero_apply, add_zero, Fin.isValue, ↓reduceIte] at hcoord
  norm_num [Real.relu_def] at hcoord

/-- Negative witness for `PicnnAdditive.IsNonnegWeights` on `Fin 2`. -/
theorem exists_picnnAdditive_not_isNonnegWeights_fin2 :
    ∃ net : PicnnAdditive (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), ¬ net.IsNonnegWeights := by
  refine ⟨mkPicnnAdditive2 0 0 0 negIdMat2 0 0, fun hW ↦ ?_⟩
  have hneg : (0 : ℝ) ≤ negIdMat2 0 0 := hW.2 0 0
  simp only [negIdMat2, Matrix.of_apply, Fin.isValue, ↓reduceIte] at hneg
  norm_num at hneg

/-- Positive and negative witnesses for `PicnnAdditive.IsSkipFree` on `Fin 2`. -/
theorem exists_picnnAdditive_isSkipFree_and_not_fin2 :
    (∃ net : PicnnAdditive (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), net.IsSkipFree) ∧
    (∃ net : PicnnAdditive (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), ¬ net.IsSkipFree) := by
  refine ⟨⟨mkPicnnAdditive2 idMat2 idMat2 idMat2 idMat2 0 0, ⟨fun _ ↦ rfl, rfl⟩⟩,
    ⟨mkPicnnAdditive2 0 0 0 0 idMat2 0, fun hsf ↦ ?_⟩⟩
  have h00 : idMat2 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun hsf.2 0) 0
  simp only [idMat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Matrix.zero_apply] at h00
  norm_num at h00

/-- Positive and negative witnesses for `PicnnAdditive.IsNonnegFirstSkip` on `Fin 2`. -/
theorem exists_picnnAdditive_isNonnegFirstSkip_and_not_fin2 :
    (∃ net : PicnnAdditive (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), net.IsNonnegFirstSkip) ∧
    (∃ net : PicnnAdditive (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), ¬ net.IsNonnegFirstSkip) := by
  refine ⟨⟨mkPicnnAdditive2 0 idMat2 0 0 0 0, idMat2_nonneg⟩,
    ⟨mkPicnnAdditive2 0 negIdMat2 0 0 0 0, fun hfirst ↦ ?_⟩⟩
  have hneg : (0 : ℝ) ≤ negIdMat2 0 0 := hfirst 0 0
  simp only [negIdMat2, Matrix.of_apply, Fin.isValue, ↓reduceIte] at hneg
  norm_num at hneg

/-- Positive witness for `PicnnGated.IsNonnegWeights` on `Fin 2`. -/
theorem exists_picnnGated_isNonnegWeights_fin2 :
    ∃ net : PicnnGated (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2),
      net.IsNonnegWeights ∧
      net.eval Real.relu Real.relu id (fun i ↦ if i = 0 then 1 else 2) 0 ≠ 0 := by
  obtain ⟨base, hW, hne⟩ := exists_picnnAdditive_isNonnegWeights_fin2
  exact ⟨base.toPicnnGated, hW, by rwa [← base.eval_eq_toPicnnGated]⟩

/-- Negative witness for `PicnnGated.IsNonnegWeights` on `Fin 2`. -/
theorem exists_picnnGated_not_isNonnegWeights_fin2 :
    ∃ net : PicnnGated (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), ¬ net.IsNonnegWeights := by
  obtain ⟨base, hnot⟩ := exists_picnnAdditive_not_isNonnegWeights_fin2
  exact ⟨base.toPicnnGated, hnot⟩

/-- Positive and negative witnesses for `PicnnGated.IsSkipFree` on `Fin 2`. -/
theorem exists_picnnGated_isSkipFree_and_not_fin2 :
    (∃ net : PicnnGated (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), net.IsSkipFree) ∧
    (∃ net : PicnnGated (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), ¬ net.IsSkipFree) := by
  obtain ⟨⟨b₁, h₁⟩, ⟨b₂, h₂⟩⟩ := exists_picnnAdditive_isSkipFree_and_not_fin2
  exact ⟨⟨b₁.toPicnnGated, h₁⟩, ⟨b₂.toPicnnGated, h₂⟩⟩

/-- Positive and negative witnesses for `PicnnGated.IsNonnegFirstSkip` on `Fin 2`. -/
theorem exists_picnnGated_isNonnegFirstSkip_and_not_fin2 :
    (∃ net : PicnnGated (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), net.IsNonnegFirstSkip) ∧
    (∃ net : PicnnGated (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2), ¬ net.IsNonnegFirstSkip) := by
  obtain ⟨⟨b₁, h₁⟩, ⟨b₂, h₂⟩⟩ := exists_picnnAdditive_isNonnegFirstSkip_and_not_fin2
  exact ⟨⟨b₁.toPicnnGated, h₁⟩, ⟨b₂.toPicnnGated, h₂⟩⟩

/-- Partial-convexity witness on `Fin 2`: a `PicnnAdditive` (and its `PicnnGated` embedding) with
nonnegative convex weights is globally convex in `x` for every auxiliary input `y`, while failing
to be convex in the auxiliary variable `y` at `x = 0` (`y ↦ -Real.relu (y 0)`). -/
theorem exists_picnn_convex_in_x_not_convex_in_y_fin2 :
    ∃ net : PicnnAdditive (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2),
      net.IsNonnegWeights ∧
      (∀ y, ConvexOn ℝ Set.univ (fun x ↦ net.eval Real.relu Real.relu x y 0)) ∧
      ¬ ConvexOn ℝ Set.univ (fun y ↦ net.eval Real.relu Real.relu 0 y 0) ∧
      ¬ ConvexOn ℝ Set.univ (fun y ↦ net.toPicnnGated.eval Real.relu Real.relu id 0 y 0) := by
  let net := mkPicnnAdditive2 idMat2 idMat2 idMat2 idMat2 0 negIdMat2
  have hW : net.IsNonnegWeights := ⟨fun _ ↦ idMat2_nonneg, idMat2_nonneg⟩
  have haux : ∀ y : Fin 2 → ℝ,
      net.evalAux Real.relu y (Fin.last 2) = fun i ↦ Real.relu (y i) := fun y ↦ by
    funext i
    rw [show Fin.last 2 = (1 : Fin 2).succ from rfl, PicnnAdditive.evalAux_succ,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, PicnnAdditive.evalAux_succ,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, PicnnAdditive.evalAux_zero]
    simp only [net, mkPicnnAdditive2, idMat2_mulVec, Pi.add_apply, Pi.zero_apply, add_zero]
    exact Real.relu_of_nonneg (Real.relu_nonneg _)
  have heval0 : ∀ y : Fin 2 → ℝ, net.eval Real.relu Real.relu 0 y 0 = -Real.relu (y 0) := fun y ↦ by
    rw [PicnnAdditive.eval_apply, haux,
      show Fin.last 1 = (0 : Fin 1).succ from rfl, PicnnAdditive.evalHidden_succ,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, PicnnAdditive.evalHidden_zero]
    simp only [net, mkPicnnAdditive2, idMat2_mulVec, negIdMat2_mulVec, Matrix.mulVec_zero,
      Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, Pi.neg_apply, add_zero]
    simp [Real.relu_def]
  have hnot_add : ¬ ConvexOn ℝ Set.univ (fun y ↦ net.eval Real.relu Real.relu 0 y 0) := by
    intro hconv
    let y₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
    let y₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hineq := hconv.2 (Set.mem_univ y₁) (Set.mem_univ y₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [heval0, smul_eq_mul, Pi.add_apply, Pi.smul_apply, y₁, y₂, Fin.isValue,
      ↓reduceIte] at hineq
    norm_num [Real.relu_def] at hineq
  refine ⟨net, hW, fun y ↦ net.convexOn_eval_relu y hW 0, hnot_add, ?_⟩
  have hfn : (fun y ↦ net.toPicnnGated.eval Real.relu Real.relu id 0 y 0) =
      (fun y ↦ net.eval Real.relu Real.relu 0 y 0) :=
    funext fun y ↦ congrFun (net.eval_eq_toPicnnGated Real.relu Real.relu 0 y).symm 0
  rw [hfn]
  exact hnot_add

/-- Sharpness witness for `PicnnGated.convexOn_eval` on `Fin 2`: dropping `∀ t, 0 ≤ σ₃ t` breaks
convexity in `x` even when `net.IsNonnegWeights` holds and `σ₂ = Real.relu`
(`x ↦ Real.relu (1 - Real.relu (x 0))`). -/
theorem exists_picnnGated_neg_gate_not_convex_fin2 :
    ∃ net : PicnnGated (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2),
      net.IsNonnegWeights ∧
      ¬ ConvexOn ℝ Set.univ (fun x ↦ net.eval Real.relu Real.relu id x 0 0) := by
  let net : PicnnGated (k := 1) 2 2 (fun _ ↦ 2) (fun _ ↦ 2) :=
    { auxWeight := fun _ ↦ 0, auxBias := fun _ ↦ 0
      firstSkip := idMat2, firstAuxToHid := 0, firstBias := 0
      firstXGateWeight := 0, firstXGateBias := 1
      interWeight := fun _ ↦ idMat2, interSkip := fun _ ↦ 0
      interAuxToHid := fun _ ↦ 0, interBias := fun _ _ ↦ 1
      interHGateWeight := fun _ ↦ 0, interHGateBias := fun _ _ ↦ -1
      interXGateWeight := fun _ ↦ 0, interXGateBias := fun _ ↦ 0
      outWeight := idMat2, outSkip := 0, outAuxToHid := 0, outBias := 0 }
  have hW : net.IsNonnegWeights := ⟨fun _ ↦ idMat2_nonneg, idMat2_nonneg⟩
  have heval : ∀ x : Fin 2 → ℝ,
      net.eval Real.relu Real.relu id x 0 0 = Real.relu (1 - Real.relu (x 0)) := fun x ↦ by
    rw [PicnnGated.eval_apply, show Fin.last 1 = (0 : Fin 1).succ from rfl,
      PicnnGated.evalHidden_succ, show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      PicnnGated.evalHidden_zero]
    simp only [net, PicnnGated.evalFirstXGate_def, PicnnGated.evalInterHGate_def,
      PicnnGated.evalInterXGate_def, Matrix.zero_mulVec, zero_add, idMat2_mulVec,
      hadamard_one_right, Pi.add_apply, Pi.zero_apply, add_zero, id_eq]
    have hneg : hadamard (fun i ↦ Real.relu (x i)) (fun _ ↦ (-1 : ℝ)) 0 = -Real.relu (x 0) := by
      simp [hadamard_apply]
    rw [hneg]
    ring_nf
  refine ⟨net, hW, fun hconv ↦ ?_⟩
  let x₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  let x₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hineq := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [heval, smul_eq_mul, Pi.add_apply, Pi.smul_apply, x₁, x₂, Fin.isValue,
    ↓reduceIte] at hineq
  norm_num [Real.relu_def] at hineq

end Witnesses

end Optimization
