module

public import PaperLib.Analysis.Approximation.BarronRidge
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

/-!
# Input Convex Neural Networks, Big-$M$ ReLU Reformulations, and Orthant Projection

Optimization infrastructure for fully input convex neural networks (FICNNs),
exact mixed-integer Big-$M$ reformulations of multilayer ReLU perceptrons (bridged directly to
`TauCeti.Neuromanifold.MLPSpec`), and Euclidean projection onto the nonnegative orthant.

## Main declarations

- **ReLU convexity and nonnegative matrix-vector helpers**: `Optimization.convexOn_relu`,
  `Optimization.convexOn_comp_monotone`, `Optimization.mulVec_mono_of_nonneg`,
  `Optimization.convexOn_mulVec`, `Optimization.convexOn_mulVec_add_affine`.
- **Fully input convex neural networks**: `Optimization.Ficnn`, `Optimization.Ficnn.evalHidden`,
  `Optimization.Ficnn.preAct`, `Optimization.Ficnn.evalHidden_eq_comp_preAct`,
  `Optimization.Ficnn.eval`, `Optimization.Ficnn.evalScalar`,
  `Optimization.Ficnn.totalHiddenNeurons`, `Optimization.Ficnn.IsNonnegWeights`,
  `Optimization.Ficnn.IsNonnegInputWeights`, `Optimization.Ficnn.IsSkipFree`,
  `Optimization.Ficnn.isNonnegInputWeights_of_isSkipFree`.
- **FICNN convexity, monotonicity, and composition**: `Optimization.Ficnn.convexOn_evalHidden`,
  `Optimization.Ficnn.convexOn_eval`, `Optimization.Ficnn.convexOn_eval_relu`,
  `Optimization.Ficnn.convexOn_evalScalar`, `Optimization.Ficnn.convexOn_evalScalar_relu`,
  `Optimization.Ficnn.monotone_evalHidden`, `Optimization.Ficnn.monotone_eval`,
  `Optimization.Ficnn.convexOn_eval_comp`.
- **Big-$M$ MILP ReLU reformulation on `TauCeti.Neuromanifold.MLPSpec`**:
  `Optimization.IsReluBigMNeuron`, `Optimization.IsReluBigMNeuron.eq_relu`,
  `Optimization.IsReluBigMNeuron.slack_eq_relu_neg`,
  `Optimization.exists_isReluBigMNeuron_of_bounds`, `Optimization.IsMlpBigMFeasible`,
  `Optimization.evalPrefix_eq_of_isMlpBigMFeasible`,
  `Optimization.eq_realize_of_isMlpBigMFeasible`,
  `Optimization.exists_isMlpBigMFeasible_of_bounds`,
  `Optimization.exists_isMlpBigMFeasible_iff`.
- **Nonnegative orthant Euclidean projection**: `Optimization.nonnegProj`,
  `Optimization.nonnegProj_nonneg`, `Optimization.nonnegProj_eq_self`,
  `Optimization.nonnegProj_idem`, `Optimization.nonnegProj_mono`,
  `Optimization.half_sum_sq_nonnegProj_add_le`,
  `Optimization.isMinOn_half_sum_sq_nonnegProj`,
  `Optimization.eq_nonnegProj_of_isMinOn_half_sum_sq`.
- **Nontrivial `Fin 2` witnesses**: `Optimization.exists_ficnn_isNonnegWeights_fin2`,
  `Optimization.exists_ficnn_not_isNonnegWeights_not_convex_fin2`,
  `Optimization.exists_ficnn_isNonnegInputWeights_fin2`,
  `Optimization.exists_ficnn_not_isNonnegInputWeights_fin2`,
  `Optimization.exists_ficnn_isSkipFree_fin2`,
  `Optimization.exists_ficnn_not_isSkipFree_fin2`,
  `Optimization.exists_isReluBigMNeuron_witness`,
  `Optimization.not_isReluBigMNeuron_fractional_witness`,
  `Optimization.exists_isMlpBigMFeasible_fin2`,
  `Optimization.not_isMlpBigMFeasible_fractional_fin2`.

## References

* Thiago Serra, Christian Tjandraatmadja, Srikumar Ramalingam, *Bounding and Counting Linear
  Regions of Deep Neural Networks*, arXiv:1711.02114 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix

namespace Optimization

/-! ### 1. ReLU Convexity and Matrix-Vector Convexity Helpers -/

section ConvexityHelpers

/-- The scalar ReLU activation `Real.relu` is convex on `ℝ`. -/
theorem convexOn_relu : ConvexOn ℝ Set.univ Real.relu := by
  have h : Real.relu = (fun _ : ℝ ↦ (0 : ℝ)) ⊔ id := funext Real.relu_def
  rw [h]
  exact (convexOn_const (0 : ℝ) convex_univ).sup (convexOn_id convex_univ)

/-- Composing a convex function `g` with a globally convex, nondecreasing scalar activation `σ`
yields a convex function on the same domain `s`. -/
theorem convexOn_comp_monotone {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Set E} {σ : ℝ → ℝ} {g : E → ℝ}
    (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ) (hg : ConvexOn ℝ s g) :
    ConvexOn ℝ s (σ ∘ g) :=
  ⟨hg.1, fun _ hx _ hy _ _ ha hb hab ↦
    (hσ_mono (hg.2 hx hy ha hb hab)).trans
      (hσ_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)⟩

/-- Left multiplication by a matrix with entrywise nonnegative entries is monotone with respect to
the coordinatewise order. -/
theorem mulVec_mono_of_nonneg {m n : Type*} [Fintype n]
    {W : Matrix m n ℝ} (hW : ∀ i j, 0 ≤ W i j) {u v : n → ℝ} (huv : u ≤ v) :
    W *ᵥ u ≤ W *ᵥ v := fun i ↦ by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (hW i j)

/-- A nonnegative linear combination `W *ᵥ f e` of coordinatewise convex functions on a convex set
`s` is coordinatewise convex on `s`. -/
theorem convexOn_mulVec {E m n : Type*} [AddCommMonoid E] [SMul ℝ E] [Fintype n]
    {s : Set E} (hs : Convex ℝ s) {W : Matrix m n ℝ} (hW : ∀ i j, 0 ≤ W i j)
    {f : E → n → ℝ} (hf : ∀ j, ConvexOn ℝ s (fun e ↦ f e j)) (i : m) :
    ConvexOn ℝ s (fun e ↦ (W *ᵥ f e) i) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hfj := (hf j).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hfj
  calc W i j * f (a • x + b • y) j
      ≤ W i j * (a * f x j + b * f y j) := mul_le_mul_of_nonneg_left hfj (hW i j)
    _ = a * (W i j * f x j) + b * (W i j * f y j) := by ring

/-- For an entrywise nonnegative matrix `W`, unconstrained skip matrix `S`, bias `b`, and
coordinatewise convex `f` on a convex set `s`, each coordinate of `x ↦ W *ᵥ f x + S *ᵥ x + b`
is convex on `s`. -/
theorem convexOn_mulVec_add_affine {m n d : Type*} [Fintype n] [Fintype d]
    {s : Set (d → ℝ)} (hs : Convex ℝ s)
    {W : Matrix m n ℝ} (hW : ∀ i j, 0 ≤ W i j)
    (S : Matrix m d ℝ) (b : m → ℝ)
    {f : (d → ℝ) → n → ℝ} (hf : ∀ j, ConvexOn ℝ s (fun x ↦ f x j)) (i : m) :
    ConvexOn ℝ s (fun x ↦ (W *ᵥ f x + S *ᵥ x + b) i) := by
  refine ⟨hs, fun x hx y hy a c ha hc hac ↦ ?_⟩
  have hW_step := (convexOn_mulVec hs hW hf i).2 hx hy ha hc hac
  have hS_lin : (S *ᵥ (a • x + c • y)) i = a * (S *ᵥ x) i + c * (S *ᵥ y) i := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb_eq : b i = a * b i + c * b i := by rw [← add_mul, hac, one_mul]
  simp only [Pi.add_apply, smul_eq_mul] at hW_step ⊢
  rw [hS_lin]
  linarith

private lemma convexOn_affine_mulVec {m d : Type*} [Fintype d]
    {s : Set (d → ℝ)} (hs : Convex ℝ s) (S : Matrix m d ℝ) (b : m → ℝ) (i : m) :
    ConvexOn ℝ s (fun x ↦ (S *ᵥ x + b) i) := by
  refine ⟨hs, fun x _ y _ a c _ _ hac ↦ ?_⟩
  have hS_lin : (S *ᵥ (a • x + c • y)) i = a * (S *ᵥ x) i + c * (S *ᵥ y) i := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb_eq : b i = a * b i + c * b i := by rw [← add_mul, hac, one_mul]
  simp only [Pi.add_apply, smul_eq_mul]
  rw [hS_lin]
  linarith

end ConvexityHelpers

/-! ### 2. Fully Input Convex Neural Network (`Ficnn`) -/

/-- A fully input convex neural network (FICNN) parameter bundle with input dimension `nIn`,
output dimension `nOut`, `k + 1` hidden layers of widths `width : Fin (k + 1) → ℕ`, direct input
skip connections to every hidden and output layer, and an affine output layer (corresponding to
total depth `L = k + 2`). Structural nonnegativity constraints are modeled separately via
`Ficnn.IsNonnegWeights`, `Ficnn.IsNonnegInputWeights`, and `Ficnn.IsSkipFree`. -/
@[ext]
structure Ficnn {k : ℕ} (nIn nOut : ℕ) (width : Fin (k + 1) → ℕ) where
  /-- Input-to-first-hidden-layer weight matrix `S^{(1)}`. -/
  firstSkip : Matrix (Fin (width 0)) (Fin nIn) ℝ
  /-- First hidden layer bias vector `b^{(1)}`. -/
  firstBias : Fin (width 0) → ℝ
  /-- Inter-hidden-layer weight matrices `W^{(l+2)}` for `l : Fin k`. -/
  interWeight : (l : Fin k) → Matrix (Fin (width l.succ)) (Fin (width l.castSucc)) ℝ
  /-- Input skip-connection weight matrices `S^{(l+2)}` for `l : Fin k`. -/
  interSkip : (l : Fin k) → Matrix (Fin (width l.succ)) (Fin nIn) ℝ
  /-- Hidden layer bias vectors `b^{(l+2)}` for `l : Fin k`. -/
  interBias : (l : Fin k) → Fin (width l.succ) → ℝ
  /-- Output layer weight matrix `W^{(L)}`. -/
  outWeight : Matrix (Fin nOut) (Fin (width (Fin.last k))) ℝ
  /-- Output layer skip-connection weight matrix `S^{(L)}`. -/
  outSkip : Matrix (Fin nOut) (Fin nIn) ℝ
  /-- Output layer bias vector `b^{(L)}`. -/
  outBias : Fin nOut → ℝ

namespace Ficnn

section BasicAPI

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Forward evaluation of all hidden layers of a `Ficnn` under scalar activation `σ`, defined
recursively by `h^{(1)} = σ(S^{(1)} x + b^{(1)})` and
`h^{(l+2)} = σ(W^{(l+2)} h^{(l+1)} + S^{(l+2)} x + b^{(l+2)})`. -/
def evalHidden (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    (l : Fin (k + 1)) → Fin (width l) → ℝ :=
  Fin.induction
    (fun i ↦ σ ((net.firstSkip *ᵥ x + net.firstBias) i))
    (fun l h i ↦ σ ((net.interWeight l *ᵥ h + net.interSkip l *ᵥ x + net.interBias l) i))

@[simp, grind =]
theorem evalHidden_zero (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    net.evalHidden σ x 0 = fun i ↦ σ ((net.firstSkip *ᵥ x + net.firstBias) i) :=
  Fin.induction_zero ..

@[simp, grind =]
theorem evalHidden_succ (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ)
    (l : Fin k) :
    net.evalHidden σ x l.succ =
      fun i ↦ σ ((net.interWeight l *ᵥ net.evalHidden σ x l.castSucc +
        net.interSkip l *ᵥ x + net.interBias l) i) :=
  Fin.induction_succ ..

/-- Pre-activation vector at hidden layer `l : Fin (k + 1)` of a `Ficnn` under scalar activation
`σ`: `a^{(1)} = S^{(1)} x + b^{(1)}` and
`a^{(l+2)} = W^{(l+2)} h^{(l+1)} + S^{(l+2)} x + b^{(l+2)}`. -/
def preAct (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    (l : Fin (k + 1)) → Fin (width l) → ℝ :=
  Fin.cases
    (net.firstSkip *ᵥ x + net.firstBias)
    (fun l ↦ net.interWeight l *ᵥ net.evalHidden σ x l.castSucc +
      net.interSkip l *ᵥ x + net.interBias l)

@[simp, grind =]
theorem preAct_zero (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    net.preAct σ x 0 = net.firstSkip *ᵥ x + net.firstBias :=
  Fin.cases_zero ..

@[simp, grind =]
theorem preAct_succ (net : Ficnn nIn nOut width) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (l : Fin k) :
    net.preAct σ x l.succ =
      net.interWeight l *ᵥ net.evalHidden σ x l.castSucc +
        net.interSkip l *ᵥ x + net.interBias l :=
  Fin.cases_succ ..

/-- Every hidden layer activation equals `σ` applied coordinatewise to its pre-activation. -/
theorem evalHidden_eq_comp_preAct (net : Ficnn nIn nOut width) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (l : Fin (k + 1)) :
    net.evalHidden σ x l = σ ∘ net.preAct σ x l := by
  cases l using Fin.cases with
  | zero => simp [Function.comp_def]
  | succ l => simp [Function.comp_def]

/-- Forward pass of a `Ficnn` with scalar hidden activation `σ` and affine output layer
`W^{(L)} h^{(L-1)} + S^{(L)} x + b^{(L)}`. -/
def eval (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) : Fin nOut → ℝ :=
  net.outWeight *ᵥ net.evalHidden σ x (Fin.last k) + net.outSkip *ᵥ x + net.outBias

theorem eval_def (net : Ficnn nIn nOut width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    net.eval σ x =
      net.outWeight *ᵥ net.evalHidden σ x (Fin.last k) + net.outSkip *ᵥ x + net.outBias :=
  rfl

@[simp, grind =]
theorem eval_apply (net : Ficnn nIn nOut width) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) (j : Fin nOut) :
    net.eval σ x j =
      (net.outWeight *ᵥ net.evalHidden σ x (Fin.last k) + net.outSkip *ᵥ x + net.outBias) j :=
  rfl

/-- Scalar evaluation of a single-output `Ficnn` (`nOut = 1`). -/
def evalScalar (net : Ficnn nIn 1 width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) : ℝ :=
  net.eval σ x 0

theorem evalScalar_def (net : Ficnn nIn 1 width) (σ : ℝ → ℝ) (x : Fin nIn → ℝ) :
    net.evalScalar σ x = net.eval σ x 0 :=
  rfl

/-- Total number of hidden neurons across all `k + 1` hidden layers of a `Ficnn`. -/
def totalHiddenNeurons (_ : Ficnn nIn nOut width) : ℕ :=
  ∑ l : Fin (k + 1), width l

theorem totalHiddenNeurons_def (net : Ficnn nIn nOut width) :
    net.totalHiddenNeurons = ∑ l : Fin (k + 1), width l :=
  rfl

/-- All inter-layer hidden weights `W^{(l+2)}` and output weights `W^{(L)}` are entrywise
nonnegative. -/
def IsNonnegWeights (net : Ficnn nIn nOut width) : Prop :=
  (∀ l i j, 0 ≤ net.interWeight l i j) ∧ (∀ i j, 0 ≤ net.outWeight i j)

theorem isNonnegWeights_def (net : Ficnn nIn nOut width) :
    net.IsNonnegWeights =
      ((∀ l i j, 0 ≤ net.interWeight l i j) ∧ (∀ i j, 0 ≤ net.outWeight i j)) :=
  rfl

@[simp, grind =]
theorem isNonnegWeights_iff (net : Ficnn nIn nOut width) :
    net.IsNonnegWeights ↔
      (∀ l i j, 0 ≤ net.interWeight l i j) ∧ (∀ i j, 0 ≤ net.outWeight i j) :=
  Iff.rfl

/-- All input-facing weight matrices `S^{(1)}`, `S^{(l+2)}`, and `S^{(L)}` are entrywise
nonnegative. -/
def IsNonnegInputWeights (net : Ficnn nIn nOut width) : Prop :=
  (∀ i j, 0 ≤ net.firstSkip i j) ∧ (∀ l i j, 0 ≤ net.interSkip l i j) ∧
    (∀ i j, 0 ≤ net.outSkip i j)

theorem isNonnegInputWeights_def (net : Ficnn nIn nOut width) :
    net.IsNonnegInputWeights =
      ((∀ i j, 0 ≤ net.firstSkip i j) ∧ (∀ l i j, 0 ≤ net.interSkip l i j) ∧
        (∀ i j, 0 ≤ net.outSkip i j)) :=
  rfl

@[simp, grind =]
theorem isNonnegInputWeights_iff (net : Ficnn nIn nOut width) :
    net.IsNonnegInputWeights ↔
      (∀ i j, 0 ≤ net.firstSkip i j) ∧ (∀ l i j, 0 ≤ net.interSkip l i j) ∧
        (∀ i j, 0 ≤ net.outSkip i j) :=
  Iff.rfl

/-- A `Ficnn` is skip-free if all direct skip-connection matrices beyond layer 1 vanish:
`S^{(l+2)} = 0` for every `l : Fin k` and `S^{(L)} = 0`. -/
def IsSkipFree (net : Ficnn nIn nOut width) : Prop :=
  (∀ l, net.interSkip l = 0) ∧ net.outSkip = 0

theorem isSkipFree_def (net : Ficnn nIn nOut width) :
    net.IsSkipFree = ((∀ l, net.interSkip l = 0) ∧ net.outSkip = 0) :=
  rfl

@[simp, grind =]
theorem isSkipFree_iff (net : Ficnn nIn nOut width) :
    net.IsSkipFree ↔ (∀ l, net.interSkip l = 0) ∧ net.outSkip = 0 :=
  Iff.rfl

/-- A skip-free `Ficnn` with entrywise nonnegative first-layer matrix `S^{(1)}` has all
input-facing weight matrices nonnegative. -/
theorem isNonnegInputWeights_of_isSkipFree {net : Ficnn nIn nOut width}
    (hsf : net.IsSkipFree) (hfirst : ∀ i j, 0 ≤ net.firstSkip i j) :
    net.IsNonnegInputWeights :=
  ⟨hfirst, fun l i j ↦ by simp [hsf.1 l], fun i j ↦ by simp [hsf.2]⟩

end BasicAPI

/-! ### 3. FICNN Convexity, Monotonicity, and Composition Theorems -/

section ConvexityAndMonotonicity

variable {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}

/-- Every hidden neuron of a `Ficnn` with nonnegative inter-layer weights and a convex,
nondecreasing activation `σ` is convex as a function of the input `x : Fin nIn → ℝ`. -/
theorem convexOn_evalHidden (net : Ficnn nIn nOut width) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (l : Fin (k + 1)) (i : Fin (width l)) :
    ConvexOn ℝ Set.univ (fun x ↦ net.evalHidden σ x l i) := by
  induction l using Fin.induction with
  | zero =>
    change ConvexOn ℝ Set.univ (σ ∘ fun x ↦ (net.firstSkip *ᵥ x + net.firstBias) i)
    exact convexOn_comp_monotone hσ_conv hσ_mono
      (convexOn_affine_mulVec convex_univ net.firstSkip net.firstBias i)
  | succ l ih =>
    change ConvexOn ℝ Set.univ
      (σ ∘ fun x ↦ (net.interWeight l *ᵥ net.evalHidden σ x l.castSucc +
        net.interSkip l *ᵥ x + net.interBias l) i)
    exact convexOn_comp_monotone hσ_conv hσ_mono
      (convexOn_mulVec_add_affine convex_univ (hW.1 l) (net.interSkip l) (net.interBias l) ih i)

/-- Every output coordinate of a `Ficnn` with nonnegative inter-layer weights and a convex,
nondecreasing activation `σ` is globally convex on `Fin nIn → ℝ`. -/
theorem convexOn_eval (net : Ficnn nIn nOut width) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (j : Fin nOut) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval σ x j) :=
  convexOn_mulVec_add_affine convex_univ hW.2 net.outSkip net.outBias
    (net.convexOn_evalHidden hW hσ_conv hσ_mono (Fin.last k)) j

/-- Every output coordinate of a ReLU `Ficnn` with nonnegative inter-layer weights is globally
convex on `Fin nIn → ℝ`. -/
theorem convexOn_eval_relu (net : Ficnn nIn nOut width)
    (hW : net.IsNonnegWeights) (j : Fin nOut) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval Real.relu x j) :=
  net.convexOn_eval hW convexOn_relu Real.relu_mono j

/-- A single-output `Ficnn` with nonnegative inter-layer weights and convex nondecreasing
activation `σ` defines a globally convex scalar function. -/
theorem convexOn_evalScalar (net : Ficnn nIn 1 width) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ) :
    ConvexOn ℝ Set.univ (net.evalScalar σ) :=
  net.convexOn_eval hW hσ_conv hσ_mono 0

/-- A single-output ReLU `Ficnn` with nonnegative inter-layer weights defines a globally convex
scalar function. -/
theorem convexOn_evalScalar_relu (net : Ficnn nIn 1 width) (hW : net.IsNonnegWeights) :
    ConvexOn ℝ Set.univ (net.evalScalar Real.relu) :=
  net.convexOn_eval_relu hW 0

/-- Every hidden layer of a `Ficnn` with nonnegative inter-layer weights, nonnegative input
weights, and nondecreasing activation `σ` is coordinatewise monotone in the input. -/
theorem monotone_evalHidden (net : Ficnn nIn nOut width) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hS : net.IsNonnegInputWeights) (hσ_mono : Monotone σ)
    (l : Fin (k + 1)) :
    Monotone (fun x ↦ net.evalHidden σ x l) := by
  induction l using Fin.induction with
  | zero =>
    intro u v huv i
    simp only [evalHidden_zero, Pi.add_apply]
    exact hσ_mono (add_le_add (mulVec_mono_of_nonneg hS.1 huv i) le_rfl)
  | succ l ih =>
    intro u v huv i
    simp only [evalHidden_succ, Pi.add_apply]
    exact hσ_mono (add_le_add
      (add_le_add (mulVec_mono_of_nonneg (hW.1 l) (ih huv) i)
        (mulVec_mono_of_nonneg (hS.2.1 l) huv i)) le_rfl)

/-- A `Ficnn` with nonnegative inter-layer weights, nonnegative input weights, and nondecreasing
activation `σ` is coordinatewise monotone in the input. -/
theorem monotone_eval (net : Ficnn nIn nOut width) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hS : net.IsNonnegInputWeights) (hσ_mono : Monotone σ) :
    Monotone (net.eval σ) := fun u v huv j ↦ by
  simp only [eval_apply, Pi.add_apply]
  exact add_le_add
    (add_le_add
      (mulVec_mono_of_nonneg hW.2 (net.monotone_evalHidden hW hS hσ_mono (Fin.last k) huv) j)
      (mulVec_mono_of_nonneg hS.2.2 huv j)) le_rfl

/-- Composition of a monotone `Ficnn` (nonnegative inter-layer and input weights, convex
nondecreasing activation `σ`) with any coordinatewise convex map `g : E → Fin nIn → ℝ` on a
convex set `s` is coordinatewise convex on `s`. -/
theorem convexOn_eval_comp {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (net : Ficnn nIn nOut width) {σ : ℝ → ℝ} {s : Set E} {g : E → Fin nIn → ℝ}
    (hW : net.IsNonnegWeights) (hS : net.IsNonnegInputWeights)
    (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (hs : Convex ℝ s) (hg : ∀ r, ConvexOn ℝ s (fun e ↦ g e r)) (j : Fin nOut) :
    ConvexOn ℝ s (fun e ↦ net.eval σ (g e) j) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle : g (a • x + b • y) ≤ a • g x + b • g y := fun r ↦ (hg r).2 hx hy ha hb hab
  exact (net.monotone_eval hW hS hσ_mono hle j).trans
    ((net.convexOn_eval hW hσ_conv hσ_mono j).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

end ConvexityAndMonotonicity

end Ficnn

/-! ### 4. Big-$M$ MILP ReLU Reformulation on `TauCeti.Neuromanifold.MLPSpec` -/

section BigMReformulation

/-- Single-neuron Big-$M$ MILP encoding of the ReLU relation `h = max(0, a)` with slack variable
`s = max(0, -a)`, binary indicator `z ∈ {0, 1}`, and pre-activation bounds `L`, `U`. -/
def IsReluBigMNeuron (L U a h s z : ℝ) : Prop :=
  h - s = a ∧ 0 ≤ h ∧ h ≤ U * z ∧ 0 ≤ s ∧ s ≤ -L * (1 - z) ∧ (z = 0 ∨ z = 1)

theorem isReluBigMNeuron_def (L U a h s z : ℝ) :
    IsReluBigMNeuron L U a h s z =
      (h - s = a ∧ 0 ≤ h ∧ h ≤ U * z ∧ 0 ≤ s ∧ s ≤ -L * (1 - z) ∧
        (z = 0 ∨ z = 1)) :=
  rfl

@[simp, grind =]
theorem isReluBigMNeuron_iff (L U a h s z : ℝ) :
    IsReluBigMNeuron L U a h s z ↔
      h - s = a ∧ 0 ≤ h ∧ h ≤ U * z ∧ 0 ≤ s ∧ s ≤ -L * (1 - z) ∧
        (z = 0 ∨ z = 1) :=
  Iff.rfl

/-- Unconditional soundness of the Big-$M$ ReLU neuron constraints: every feasible tuple satisfies
`h = Real.relu a`, regardless of the constants `L` and `U`. -/
theorem IsReluBigMNeuron.eq_relu {L U a h s z : ℝ}
    (hbm : IsReluBigMNeuron L U a h s z) : h = Real.relu a := by
  rcases hbm with ⟨heq, hh0, hhU, hs0, hsL, rfl | rfl⟩
  · have hh : h = 0 := le_antisymm (by simpa using hhU) hh0
    have ha : a ≤ 0 := by linarith
    rw [hh, Real.relu_of_nonpos ha]
  · have hs : s = 0 := le_antisymm (by simpa using hsL) hs0
    have ha : 0 ≤ a := by linarith
    rw [Real.relu_of_nonneg ha]
    linarith

/-- Every feasible Big-$M$ ReLU neuron tuple has slack `s = Real.relu (-a)`. -/
theorem IsReluBigMNeuron.slack_eq_relu_neg {L U a h s z : ℝ}
    (hbm : IsReluBigMNeuron L U a h s z) : s = Real.relu (-a) := by
  have hh := hbm.eq_relu
  have hsub := Real.relu_sub_relu_neg a
  linarith [hbm.1]

/-- Completeness of the single-neuron Big-$M$ ReLU encoding: whenever `L ≤ a ≤ U`, there exists
a binary indicator `z ∈ {0, 1}` satisfying
`IsReluBigMNeuron L U a (Real.relu a) (Real.relu (-a)) z` (requiring no additional sign
restriction on `L` or `U`). -/
theorem exists_isReluBigMNeuron_of_bounds {L U a : ℝ} (hLa : L ≤ a) (haU : a ≤ U) :
    ∃ z, IsReluBigMNeuron L U a (Real.relu a) (Real.relu (-a)) z := by
  by_cases ha : 0 ≤ a
  · refine ⟨1, Real.relu_sub_relu_neg a, Real.relu_nonneg a, ?_, Real.relu_nonneg (-a), ?_,
      Or.inr rfl⟩
    · rw [Real.relu_of_nonneg ha, mul_one]; exact haU
    · rw [Real.relu_of_nonpos (by linarith)]; simp
  · push Not at ha
    refine ⟨0, Real.relu_sub_relu_neg a, Real.relu_nonneg a, ?_, Real.relu_nonneg (-a), ?_,
      Or.inl rfl⟩
    · rw [Real.relu_of_nonpos ha.le, mul_zero]
    · rw [Real.relu_of_nonneg (by linarith)]; linarith

/-- Feasibility predicate for the multi-layer Big-$M$ MILP reformulation of a depth-`(k + 1)`
multilayer perceptron `A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)` with affine parameters `θ`,
hidden pre-activation bounds `lBound`, `uBound`, and output bounds `lOut`, `uOut`. -/
def IsMlpBigMFeasible {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (lOut uOut : Fin (A.width (Fin.last (k + 1))) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) : Prop :=
  h 0 = x ∧
  (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
    IsReluBigMNeuron (lBound l j) (uBound l j)
      (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
      (h l.succ j) (s l j) (z l j)) ∧
  y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2 ∧
  (∀ j, lOut j ≤ y j ∧ y j ≤ uOut j)

theorem isMlpBigMFeasible_def {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (lOut uOut : Fin (A.width (Fin.last (k + 1))) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsMlpBigMFeasible A θ lBound uBound lOut uOut x h s z y =
      (h 0 = x ∧
        (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
          IsReluBigMNeuron (lBound l j) (uBound l j)
            (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
            (h l.succ j) (s l j) (z l j)) ∧
        y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2 ∧
        (∀ j, lOut j ≤ y j ∧ y j ≤ uOut j)) :=
  rfl

@[simp, grind =]
theorem isMlpBigMFeasible_iff {k : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1))
    (θ : A.Parameters)
    (lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (lOut uOut : Fin (A.width (Fin.last (k + 1))) → ℝ)
    (x : Fin (A.width 0) → ℝ)
    (h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ)
    (s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ)
    (y : Fin (A.width (Fin.last (k + 1))) → ℝ) :
    IsMlpBigMFeasible A θ lBound uBound lOut uOut x h s z y ↔
      h 0 = x ∧
      (∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
        IsReluBigMNeuron (lBound l j) (uBound l j)
          (((θ l.castSucc).1 *ᵥ h l.castSucc + (θ l.castSucc).2) j)
          (h l.succ j) (s l j) (z l j)) ∧
      y = (θ (Fin.last k)).1 *ᵥ h (Fin.last k) + (θ (Fin.last k)).2 ∧
      (∀ j, lOut j ≤ y j ∧ y j ≤ uOut j) :=
  Iff.rfl

/-- Every feasible Big-$M$ tuple for a ReLU `MLPSpec` reproduces the exact forward prefix
activations `A.evalPrefix θ x` at every layer `0, …, k`. -/
theorem evalPrefix_eq_of_isMlpBigMFeasible {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {lOut uOut : Fin (A.width (Fin.last (k + 1))) → ℝ}
    {x : Fin (A.width 0) → ℝ}
    {h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
    {s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {y : Fin (A.width (Fin.last (k + 1))) → ℝ}
    (hfeas : IsMlpBigMFeasible A θ lBound uBound lOut uOut x h s z y)
    (i : Fin (k + 1)) :
    h i = A.evalPrefix θ x i.castSucc := by
  induction i using Fin.induction with
  | zero => exact hfeas.1.trans (A.evalPrefix_zero θ x).symm
  | succ l ih =>
    funext j
    have hEq := (hfeas.2.1 l j).eq_relu
    rw [ih] at hEq
    change h l.succ j = A.evalPrefix θ x l.castSucc.succ j
    rw [A.evalPrefix_succ, A.layerActivation_castSucc, hact l]
    simpa [Pi.add_apply] using hEq

/-- Soundness of the multi-layer Big-$M$ ReLU MLP reformulation: every feasible tuple yields the
exact network output `y = A.realize θ x`. -/
theorem eq_realize_of_isMlpBigMFeasible {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {lOut uOut : Fin (A.width (Fin.last (k + 1))) → ℝ}
    {x : Fin (A.width 0) → ℝ}
    {h : (i : Fin (k + 1)) → Fin (A.width i.castSucc) → ℝ}
    {s z : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {y : Fin (A.width (Fin.last (k + 1))) → ℝ}
    (hfeas : IsMlpBigMFeasible A θ lBound uBound lOut uOut x h s z y) :
    y = A.realize θ x := by
  rw [hfeas.2.2.1, evalPrefix_eq_of_isMlpBigMFeasible hact hfeas (Fin.last k), A.realize_succ]

/-- Completeness of the multi-layer Big-$M$ ReLU MLP reformulation: whenever valid pre-activation
bounds and output bounds hold along `A.evalPrefix θ x`, there exist hidden activations `h`, slacks
`s`, and binary variables `z` witnessing `IsMlpBigMFeasible` at `y = A.realize θ x`. -/
theorem exists_isMlpBigMFeasible_of_bounds {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {lOut uOut : Fin (A.width (Fin.last (k + 1))) → ℝ}
    {x : Fin (A.width 0) → ℝ}
    (hpre : ∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
      lBound l j ≤ ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc +
        (θ l.castSucc).2) j ∧
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2) j ≤
        uBound l j)
    (hout : ∀ j, lOut j ≤ A.realize θ x j ∧ A.realize θ x j ≤ uOut j) :
    ∃ h s z, IsMlpBigMFeasible A θ lBound uBound lOut uOut x h s z (A.realize θ x) := by
  let a : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ :=
    fun l ↦ (θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2
  have hz : ∀ l j, ∃ z, IsReluBigMNeuron (lBound l j) (uBound l j) (a l j)
      (Real.relu (a l j)) (Real.relu (-(a l j))) z :=
    fun l j ↦ exists_isReluBigMNeuron_of_bounds (hpre l j).1 (hpre l j).2
  choose z hz using hz
  refine ⟨fun i ↦ A.evalPrefix θ x i.castSucc, fun l j ↦ Real.relu (-(a l j)), z,
    A.evalPrefix_zero θ x, ?_, A.realize_succ θ x, hout⟩
  intro l j
  have hact_eq : A.evalPrefix θ x l.succ.castSucc j = Real.relu (a l j) := by
    change A.evalPrefix θ x l.castSucc.succ j = Real.relu (a l j)
    rw [A.evalPrefix_succ, A.layerActivation_castSucc, hact l]
    rfl
  dsimp only
  rw [hact_eq]
  exact hz l j

/-- Exact equivalence of the Big-$M$ MILP feasible outputs and the forward pass `A.realize θ x`
under valid pre-activation and output bounds. -/
theorem exists_isMlpBigMFeasible_iff {k : ℕ}
    {A : TauCeti.Neuromanifold.MLPSpec ℝ (k + 1)}
    (hact : ∀ l : Fin k, A.activation l = Real.relu) {θ : A.Parameters}
    {lBound uBound : (l : Fin k) → Fin (A.width l.castSucc.succ) → ℝ}
    {lOut uOut : Fin (A.width (Fin.last (k + 1))) → ℝ}
    {x : Fin (A.width 0) → ℝ} {y : Fin (A.width (Fin.last (k + 1))) → ℝ}
    (hpre : ∀ (l : Fin k) (j : Fin (A.width l.castSucc.succ)),
      lBound l j ≤ ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc +
        (θ l.castSucc).2) j ∧
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc + (θ l.castSucc).2) j ≤
        uBound l j)
    (hout : ∀ j, lOut j ≤ A.realize θ x j ∧ A.realize θ x j ≤ uOut j) :
    (∃ h s z, IsMlpBigMFeasible A θ lBound uBound lOut uOut x h s z y) ↔ y = A.realize θ x :=
  ⟨fun ⟨_, _, _, hfeas⟩ ↦ eq_realize_of_isMlpBigMFeasible hact hfeas,
    fun hy ↦ hy ▸ exists_isMlpBigMFeasible_of_bounds hact hpre hout⟩

end BigMReformulation

/-! ### 5. Nonnegative Orthant Euclidean Projection -/

section NonnegOrthantProjection

/-- Coordinatewise Euclidean projection onto the nonnegative orthant, clamping negative entries
to zero via `Real.relu`. -/
def nonnegProj {ι : Type*} (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ Real.relu (y i)

theorem nonnegProj_def {ι : Type*} (y : ι → ℝ) :
    nonnegProj y = fun i ↦ Real.relu (y i) :=
  rfl

@[simp, grind =]
theorem nonnegProj_apply {ι : Type*} (y : ι → ℝ) (i : ι) :
    nonnegProj y i = Real.relu (y i) :=
  rfl

/-- Every coordinate of `nonnegProj y` is nonnegative. -/
theorem nonnegProj_nonneg {ι : Type*} (y : ι → ℝ) (i : ι) : 0 ≤ nonnegProj y i :=
  Real.relu_nonneg (y i)

/-- `nonnegProj` fixes every coordinatewise nonnegative vector. -/
theorem nonnegProj_eq_self {ι : Type*} {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i) :
    nonnegProj y = y :=
  funext fun i ↦ Real.relu_of_nonneg (hy i)

/-- `nonnegProj` is idempotent. -/
@[simp]
theorem nonnegProj_idem {ι : Type*} (y : ι → ℝ) :
    nonnegProj (nonnegProj y) = nonnegProj y :=
  nonnegProj_eq_self (nonnegProj_nonneg y)

/-- `nonnegProj` is coordinatewise monotone. -/
theorem nonnegProj_mono {ι : Type*} : Monotone (nonnegProj (ι := ι)) :=
  fun _ _ huv i ↦ Real.relu_mono (huv i)

/-- Pythagorean inequality for projection onto the nonnegative orthant: for every nonnegative `x`,
`(1/2) ‖nonnegProj y - y‖² + (1/2) ‖x - nonnegProj y‖² ≤ (1/2) ‖x - y‖²`. -/
theorem half_sum_sq_nonnegProj_add_le {ι : Type*} [Fintype ι] (y : ι → ℝ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (1 / 2 : ℝ) * ∑ i, (nonnegProj y i - y i) ^ 2 +
      (1 / 2 : ℝ) * ∑ i, (x i - nonnegProj y i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i, (x i - y i) ^ 2 := by
  have hcoord : ∀ i, (nonnegProj y i - y i) ^ 2 + (x i - nonnegProj y i) ^ 2 ≤
      (x i - y i) ^ 2 := fun i ↦ by
    have hcross : 0 ≤ (x i - nonnegProj y i) * (nonnegProj y i - y i) := by
      rcases le_total 0 (y i) with hy | hy
      · rw [nonnegProj_apply, Real.relu_of_nonneg hy, sub_self, mul_zero]
      · rw [nonnegProj_apply, Real.relu_of_nonpos hy, sub_zero, zero_sub]
        exact mul_nonneg (hx i) (neg_nonneg.mpr hy)
    linarith [show (x i - y i) ^ 2 = (nonnegProj y i - y i) ^ 2 + (x i - nonnegProj y i) ^ 2 +
      2 * ((x i - nonnegProj y i) * (nonnegProj y i - y i)) by ring]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- `nonnegProj y` minimizes the half squared Euclidean distance `(1/2) ∑ i, (x i - y i) ^ 2`
over the nonnegative orthant `{x | ∀ i, 0 ≤ x i}`. -/
theorem isMinOn_half_sum_sq_nonnegProj {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    IsMinOn (fun x : ι → ℝ ↦ (1 / 2 : ℝ) * ∑ i, (x i - y i) ^ 2)
      {x : ι → ℝ | ∀ i, 0 ≤ x i} (nonnegProj y) := fun x hx ↦ by
  have hpyth := half_sum_sq_nonnegProj_add_le y hx
  have hsq : 0 ≤ (1 / 2 : ℝ) * ∑ i, (x i - nonnegProj y i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  change (1 / 2 : ℝ) * ∑ i, (nonnegProj y i - y i) ^ 2 ≤
    (1 / 2 : ℝ) * ∑ i, (x i - y i) ^ 2
  linarith

/-- Uniqueness of the Euclidean projection onto the nonnegative orthant: any minimizer of
`(1/2) ∑ i, (x i - y i) ^ 2` over `{x | ∀ i, 0 ≤ x i}` equals `nonnegProj y`. -/
theorem eq_nonnegProj_of_isMinOn_half_sum_sq {ι : Type*} [Fintype ι] {y x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i)
    (hmin : IsMinOn (fun z : ι → ℝ ↦ (1 / 2 : ℝ) * ∑ i, (z i - y i) ^ 2)
      {z : ι → ℝ | ∀ i, 0 ≤ z i} x) :
    x = nonnegProj y := by
  have hle : (1 / 2 : ℝ) * ∑ i, (x i - y i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i, (nonnegProj y i - y i) ^ 2 :=
    hmin (nonnegProj_nonneg y)
  have hpyth := half_sum_sq_nonnegProj_add_le y hx
  have hsum_zero : ∑ i : ι, (x i - nonnegProj y i) ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  funext i
  have hi : (x i - nonnegProj y i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

end NonnegOrthantProjection

/-! ### 6. Nontrivial `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial positive witness for `Ficnn.IsNonnegWeights` on `Fin 2` with nonzero evaluation and
globally convex output. -/
theorem exists_ficnn_isNonnegWeights_fin2 :
    ∃ net : Ficnn (k := 1) 2 2 (fun _ ↦ 2),
      net.IsNonnegWeights ∧
      net.eval Real.relu (fun i : Fin 2 ↦ if i = 0 then 1 else 2) ≠ 0 ∧
      ConvexOn ℝ Set.univ (fun x ↦ net.eval Real.relu x 0) := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let net : Ficnn (k := 1) 2 2 (fun _ ↦ 2) :=
    { firstSkip := I2
      firstBias := 0
      interWeight := fun _ ↦ I2
      interSkip := fun _ ↦ 0
      interBias := fun _ ↦ 0
      outWeight := I2
      outSkip := 0
      outBias := 0 }
  have hW : net.IsNonnegWeights := by
    refine ⟨fun _ i j ↦ ?_, fun i j ↦ ?_⟩ <;> simp only [net, I2, Matrix.of_apply] <;>
      split_ifs <;> norm_num
  refine ⟨net, hW, ?_, net.convexOn_eval_relu hW 0⟩
  intro h0
  have hcoord : net.eval Real.relu (fun i : Fin 2 ↦ if i = 0 then 1 else 2) 0 = 0 :=
    congrFun h0 0
  rw [Ficnn.eval_apply, show Fin.last 1 = (0 : Fin 1).succ from rfl, Ficnn.evalHidden_succ,
    show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, Ficnn.evalHidden_zero] at hcoord
  simp only [net, I2, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
    Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue] at hcoord
  norm_num [Real.relu_def] at hcoord

/-- Sharpness witness on `Fin 2`: violating `Ficnn.IsNonnegWeights` produces a ReLU `Ficnn`
whose output `x ↦ -Real.relu (x 0)` is strictly non-convex on `ℝ²`. -/
theorem exists_ficnn_not_isNonnegWeights_not_convex_fin2 :
    ∃ net : Ficnn (k := 1) 2 1 (fun _ ↦ 2),
      ¬ net.IsNonnegWeights ∧
      ¬ ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ net.eval Real.relu x 0) := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let Wout : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 0
  let net : Ficnn (k := 1) 2 1 (fun _ ↦ 2) :=
    { firstSkip := I2
      firstBias := 0
      interWeight := fun _ ↦ I2
      interSkip := fun _ ↦ 0
      interBias := fun _ ↦ 0
      outWeight := Wout
      outSkip := 0
      outBias := 0 }
  have heval : ∀ x : Fin 2 → ℝ, net.eval Real.relu x 0 = -Real.relu (x 0) := fun x ↦ by
    rw [Ficnn.eval_apply, show Fin.last 1 = (0 : Fin 1).succ from rfl, Ficnn.evalHidden_succ,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, Ficnn.evalHidden_zero]
    simp only [net, I2, Wout, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
      Pi.zero_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue]
    simp [Real.relu_of_nonneg (Real.relu_nonneg _)]
  refine ⟨net, ?_, ?_⟩
  · intro hW
    have hneg : (0 : ℝ) ≤ net.outWeight 0 0 := hW.2 0 0
    simp only [net, Wout, Matrix.of_apply, Fin.isValue, ↓reduceIte] at hneg
    norm_num at hneg
  · intro hconv
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [heval, smul_eq_mul, Pi.add_apply, Pi.smul_apply, x, y, Fin.isValue,
      ↓reduceIte] at hineq
    norm_num [Real.relu_def] at hineq

/-- Positive witness for `Ficnn.IsNonnegInputWeights` on `Fin 2`. -/
theorem exists_ficnn_isNonnegInputWeights_fin2 :
    ∃ net : Ficnn (k := 1) 2 2 (fun _ ↦ 2), net.IsNonnegInputWeights := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  refine ⟨⟨I2, 0, fun _ ↦ I2, fun _ ↦ I2, fun _ ↦ 0, I2, I2, 0⟩, ?_⟩
  refine ⟨fun i j ↦ ?_, fun _ i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp only [I2, Matrix.of_apply] <;> split_ifs <;> norm_num

/-- Negative witness for `Ficnn.IsNonnegInputWeights` on `Fin 2`. -/
theorem exists_ficnn_not_isNonnegInputWeights_fin2 :
    ∃ net : Ficnn (k := 1) 2 2 (fun _ ↦ 2), ¬ net.IsNonnegInputWeights := by
  let negI2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 0
  refine ⟨⟨negI2, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, 0, 0, 0⟩, fun h ↦ ?_⟩
  have h00 := h.1 0 0
  simp only [negI2, Matrix.of_apply, Fin.isValue, ↓reduceIte] at h00
  norm_num at h00

/-- Positive witness for `Ficnn.IsSkipFree` on `Fin 2`. -/
theorem exists_ficnn_isSkipFree_fin2 :
    ∃ net : Ficnn (k := 1) 2 2 (fun _ ↦ 2), net.IsSkipFree := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  exact ⟨⟨I2, 0, fun _ ↦ I2, fun _ ↦ 0, fun _ ↦ 0, I2, 0, 0⟩,
    ⟨fun _ ↦ rfl, rfl⟩⟩

/-- Negative witness for `Ficnn.IsSkipFree` on `Fin 2`. -/
theorem exists_ficnn_not_isSkipFree_fin2 :
    ∃ net : Ficnn (k := 1) 2 2 (fun _ ↦ 2), ¬ net.IsSkipFree := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  refine ⟨⟨I2, 0, fun _ ↦ I2, fun _ ↦ 0, fun _ ↦ 0, I2, I2, 0⟩, fun h ↦ ?_⟩
  have h00 : I2 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h.2 0) 0
  simp only [I2, Matrix.of_apply, Fin.isValue, ↓reduceIte, Matrix.zero_apply] at h00
  norm_num at h00

/-- Positive witnesses for `IsReluBigMNeuron` in both the active (`z = 1`) and inactive (`z = 0`)
regimes. -/
theorem exists_isReluBigMNeuron_witness :
    IsReluBigMNeuron (-2) 3 1 1 0 1 ∧ IsReluBigMNeuron (-2) 3 (-1) 0 1 0 := by
  refine ⟨?_, ?_⟩ <;> simp only [isReluBigMNeuron_iff] <;> norm_num

/-- Sharpness witness for `IsReluBigMNeuron`: fractional `z = 1 / 2` violates the binary
integrality constraint even when every linear Big-$M$ inequality holds and `h ≠ Real.relu a`. -/
theorem not_isReluBigMNeuron_fractional_witness :
    ¬ IsReluBigMNeuron (-2) 2 0 1 1 (1 / 2) := by
  simp only [isReluBigMNeuron_iff]
  rintro ⟨_, _, _, _, _, h0 | h1⟩
  · norm_num at h0
  · norm_num at h1

/-- Positive witness for `IsMlpBigMFeasible` on a nontrivial 2-layer `Fin 2` ReLU MLP. -/
theorem exists_isMlpBigMFeasible_fin2 :
    ∃ (A : TauCeti.Neuromanifold.MLPSpec ℝ 2) (θ : A.Parameters)
      (lBound uBound : (l : Fin 1) → Fin (A.width l.castSucc.succ) → ℝ)
      (lOut uOut : Fin (A.width (Fin.last 2)) → ℝ)
      (x : Fin (A.width 0) → ℝ) (h : (i : Fin 2) → Fin (A.width i.castSucc) → ℝ)
      (s z : (l : Fin 1) → Fin (A.width l.castSucc.succ) → ℝ),
      (∀ l : Fin 1, A.activation l = Real.relu) ∧
      IsMlpBigMFeasible A θ lBound uBound lOut uOut x h s z (A.realize θ x) ∧
      A.realize θ x ≠ 0 := by
  let A : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
    { width := fun _ ↦ 2
      activation := fun _ ↦ Real.relu }
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let θ : A.Parameters := fun _ ↦ (I2, 0)
  let x : Fin (A.width 0) → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hact : ∀ l : Fin 1, A.activation l = Real.relu := fun _ ↦ rfl
  have hreal : ∀ j : Fin 2, A.realize θ x j = Real.relu (x j) := fun j ↦ by
    rw [A.realize_succ, show (Fin.last 1).castSucc = (0 : Fin 1).castSucc.succ from rfl,
      A.evalPrefix_succ, A.layerActivation_castSucc, hact 0,
      show (0 : Fin 1).castSucc.castSucc = (0 : Fin 3) from rfl, A.evalPrefix_zero]
    fin_cases j <;> simp [θ, I2, Matrix.mulVec, dotProduct]
  have hpre : ∀ (l : Fin 1) (j : Fin (A.width l.castSucc.succ)),
      (-2 : ℝ) ≤ ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc +
        (θ l.castSucc).2) j ∧
      ((θ l.castSucc).1 *ᵥ A.evalPrefix θ x l.castSucc.castSucc +
        (θ l.castSucc).2) j ≤ 2 := by
    intro l j
    fin_cases l; fin_cases j <;>
      simp [A, θ, I2, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hout : ∀ j : Fin (A.width (Fin.last 2)),
      (-2 : ℝ) ≤ A.realize θ x j ∧ A.realize θ x j ≤ 2 := by
    intro j
    rw [hreal j]
    fin_cases j
    · simp [x, Real.relu_def]
      norm_num
    · simp [x, Real.relu_def]
  obtain ⟨h, s, z, hfeas⟩ := exists_isMlpBigMFeasible_of_bounds hact hpre hout
  refine ⟨A, θ, fun _ _ ↦ -2, fun _ _ ↦ 2, fun _ ↦ -2, fun _ ↦ 2, x, h, s, z,
    hact, hfeas, ?_⟩
  intro h0
  have h00 : A.realize θ x 0 = 0 := congrFun h0 0
  rw [hreal 0] at h00
  simp only [x, Fin.isValue, ↓reduceIte] at h00
  norm_num [Real.relu_def] at h00

/-- Negative witness for `IsMlpBigMFeasible` on a nontrivial 2-layer `Fin 2` ReLU MLP when a
fractional indicator `z = 1 / 2` is supplied. -/
theorem not_isMlpBigMFeasible_fractional_fin2 :
    ∃ (A : TauCeti.Neuromanifold.MLPSpec ℝ 2) (θ : A.Parameters)
      (lBound uBound : (l : Fin 1) → Fin (A.width l.castSucc.succ) → ℝ)
      (lOut uOut : Fin (A.width (Fin.last 2)) → ℝ)
      (x : Fin (A.width 0) → ℝ) (h : (i : Fin 2) → Fin (A.width i.castSucc) → ℝ)
      (s z : (l : Fin 1) → Fin (A.width l.castSucc.succ) → ℝ)
      (y : Fin (A.width (Fin.last 2)) → ℝ),
      ¬ IsMlpBigMFeasible A θ lBound uBound lOut uOut x h s z y := by
  let A : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
    { width := fun _ ↦ 2
      activation := fun _ ↦ Real.relu }
  refine ⟨A, fun _ ↦ (0, 0), fun _ _ ↦ -2, fun _ _ ↦ 2, fun _ ↦ -2, fun _ ↦ 2, 0,
    fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 1 / 2, 0, fun hfeas ↦ ?_⟩
  rcases (hfeas.2.1 0 0).2.2.2.2.2 with h0 | h1
  · norm_num at h0
  · norm_num at h1

end Witnesses

end Optimization
