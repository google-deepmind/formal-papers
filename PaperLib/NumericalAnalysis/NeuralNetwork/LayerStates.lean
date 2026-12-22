module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.LinearRelaxation
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

import Mathlib.Tactic.Linarith

/-!
# Layerwise Activation States and Vector Affine Bound Primitives

Reusable mathematical infrastructure under standard Lean axioms for intermediate activation states
of feedforward neural networks (`ANNChain` and `ANN`) and matrix-vector affine bound propagation:

1. **Layerwise intermediate pre- and post-activation states**:
   `ANNChain.preAct`, `ANNChain.postAct`, `ANN.preAct`, and `ANN.postAct`, together with step
   relations (`postAct_succ`, `preAct_eq_layerAt_eval_postAct`, `preAct_succ`) and realization
   identities (`realize_eq_preAct_last`, `realize_eq_layerAt_eval_postAct`).
2. **Vector affine bounds (`AffineVecBound`)**: matrix-vector lower and upper affine bounds
   `matL *ᵥ x + biasL ≤ f x ≤ matU *ᵥ x + biasU`, identity bounds, output dimension casting,
   backward propagation through an `AffineLayer` (`affineStep`), signed composition via `matPos`
   and `matNeg` (`comp`), neuronwise diagonal linear-relaxation substitution (`actStep`), and
   closed-form `IntervalBox` concretization (`concretize`, `mem_concretize`).

## Main declarations

- `NeuralNetwork.ANNChain.preAct`, `NeuralNetwork.ANNChain.postAct`,
  `NeuralNetwork.ANNChain.realize_eq_preAct_last`,
  `NeuralNetwork.ANNChain.realize_eq_layerAt_eval_postAct`,
  `NeuralNetwork.ANN.preAct`, `NeuralNetwork.ANN.postAct`,
  `NeuralNetwork.ANN.realize_eq_layerAt_eval_postAct`.
- `NumericalAnalysis.AffineVecBound`, `NumericalAnalysis.AffineVecBound.IsSoundOn`,
  `NumericalAnalysis.AffineVecBound.affineStep`, `NumericalAnalysis.AffineVecBound.comp`,
  `NumericalAnalysis.AffineVecBound.diagRelax`, `NumericalAnalysis.AffineVecBound.actStep`,
  `NumericalAnalysis.AffineVecBound.concretize`, `NumericalAnalysis.AffineVecBound.mem_concretize`.

## References

* Francisco Eiras, Adel Bibi, Rudy Bunel, Krishnamurthy Dj Dvijotham, Philip H.S. Torr, et al.,
  *Efficient Error Certification for Physics-Informed Neural Networks*, arXiv:2305.10157 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

open scoped Matrix

/-! ### Layerwise Intermediate Pre- and Post-Activation States -/

section LayerStates

namespace ANNChain

/-- Pre-activation state `y^{(k+1)} ∈ ℝ^{dimAt (k+1)}` at layer index `k` of an `ANNChain`.
Returns `0` for out-of-range indices `k ≥ c.length`. -/
def preAct : {m n : ℕ} → (c : ANNChain m n) → (σ : ℝ → ℝ) → (k : ℕ) →
    (Fin m → ℝ) → Fin (c.dimAt (k + 1)) → ℝ
  | _, _, single L, _, 0, x => L.eval x
  | _, _, single _, _, _ + 1, _ => 0
  | _, _, cons head _, _, 0, x => head.eval x
  | _, _, cons head tail, σ, k + 1, x => tail.preAct σ k (multidimAct σ (head.eval x))

@[grind =]
lemma preAct_single_zero {m n : ℕ} (L : AffineLayer m n) (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    (single L).preAct σ 0 x = L.eval x := by rfl

@[simp, grind =]
lemma preAct_single_succ {m n : ℕ} (L : AffineLayer m n) (σ : ℝ → ℝ) (k : ℕ)
    (x : Fin m → ℝ) : (single L).preAct σ (k + 1) x = 0 := by rfl

@[grind =]
lemma preAct_cons_zero {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℝ → ℝ) (x : Fin m → ℝ) : (cons head tail).preAct σ 0 x = head.eval x := by rfl

@[simp, grind =]
lemma preAct_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℝ → ℝ) (j : ℕ) (x : Fin m → ℝ) :
    (cons head tail).preAct σ (j + 1) x = tail.preAct σ j (multidimAct σ (head.eval x)) := by rfl

@[simp, grind =]
lemma preAct_zero {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    c.preAct σ 0 x = (c.layerAt 0).eval x := by
  cases c <;> rfl

/-- Out-of-range pre-activation vectors vanish for `k ≥ c.length`. -/
theorem preAct_eq_zero_of_le {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) {k : ℕ}
    (hk : c.length ≤ k) (x : Fin m → ℝ) : c.preAct σ k x = 0 := by
  induction c generalizing k with
  | single L =>
    cases k with
    | zero => simp at hk
    | succ k' => rfl
  | cons head tail ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      exact ih (by simp only [length_cons] at hk; omega) _

/-- Post-activation state `z^{(k)} ∈ ℝ^{dimAt k}` at stage `k` of an `ANNChain`, with
`z^{(0)} = x`. Returns `0` for `k ≥ c.length`. -/
def postAct : {m n : ℕ} → (c : ANNChain m n) → (σ : ℝ → ℝ) → (k : ℕ) →
    (Fin m → ℝ) → Fin (c.dimAt k) → ℝ
  | _, _, single _, _, 0, x => x
  | _, _, single _, _, _ + 1, _ => 0
  | _, _, cons _ _, _, 0, x => x
  | _, _, cons head tail, σ, k + 1, x => tail.postAct σ k (multidimAct σ (head.eval x))

@[grind =]
lemma postAct_single_zero {m n : ℕ} (L : AffineLayer m n) (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    (single L).postAct σ 0 x = x := by rfl

@[simp, grind =]
lemma postAct_single_succ {m n : ℕ} (L : AffineLayer m n) (σ : ℝ → ℝ) (k : ℕ)
    (x : Fin m → ℝ) : (single L).postAct σ (k + 1) x = 0 := by rfl

@[grind =]
lemma postAct_cons_zero {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℝ → ℝ) (x : Fin m → ℝ) : (cons head tail).postAct σ 0 x = x := by rfl

@[simp, grind =]
lemma postAct_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (σ : ℝ → ℝ) (j : ℕ) (x : Fin m → ℝ) :
    (cons head tail).postAct σ (j + 1) x = tail.postAct σ j (multidimAct σ (head.eval x)) := by rfl

@[simp, grind =]
theorem postAct_zero {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    c.postAct σ 0 x = x := by
  cases c <;> rfl

/-- Out-of-range post-activation vectors vanish for `k ≥ c.length`. -/
theorem postAct_eq_zero_of_le {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) {k : ℕ}
    (hk : c.length ≤ k) (x : Fin m → ℝ) : c.postAct σ k x = 0 := by
  induction c generalizing k with
  | single L =>
    cases k with
    | zero => simp at hk
    | succ k' => rfl
  | cons head tail ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      exact ih (by simp only [length_cons] at hk; omega) _

/-- Hidden-layer post-activation recursion: `z^{(k+1)} = σ(y^{(k)})` for `k + 1 < c.length`. -/
theorem postAct_succ {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) {k : ℕ}
    (hk : k + 1 < c.length) (x : Fin m → ℝ) :
    c.postAct σ (k + 1) x = multidimAct σ (c.preAct σ k x) := by
  induction c generalizing k with
  | single L =>
    simp only [length_single] at hk
    omega
  | cons head tail ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [length_cons] at hk
      exact ih (by omega) _

/-- Pre-activation equals affine evaluation of the preceding post-activation state for all
`k < c.length`. -/
theorem preAct_eq_layerAt_eval_postAct {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) {k : ℕ}
    (hk : k < c.length) (x : Fin m → ℝ) :
    c.preAct σ k x = (c.layerAt k).eval (c.postAct σ k x) := by
  induction c generalizing k with
  | single L =>
    cases k with
    | zero => rfl
    | succ k' => simp at hk
  | cons head tail ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [length_cons] at hk
      exact ih (by omega) _

/-- Pre-activation at layer `k + 1` equals `(c.layerAt (k + 1)).eval (c.postAct σ (k + 1) x)`
whenever `k + 1 < c.length`. -/
theorem preAct_succ {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) {k : ℕ}
    (hk : k + 1 < c.length) (x : Fin m → ℝ) :
    c.preAct σ (k + 1) x = (c.layerAt (k + 1)).eval (c.postAct σ (k + 1) x) :=
  c.preAct_eq_layerAt_eval_postAct σ hk x

/-- Output dimension equality linking the final layer index `c.length - 1 + 1` to `n`. -/
lemma dimAt_length_sub_one_add_one {m n : ℕ} (c : ANNChain m n) :
    c.dimAt (c.length - 1 + 1) = n := by
  rw [Nat.sub_add_cancel c.one_le_length, c.dimAt_length]

private lemma length_cons_sub_one {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).length - 1 = (tail.length - 1) + 1 := by
  simp only [length_cons]
  have := tail.one_le_length
  omega

private lemma castVec_preAct_congr {m n d : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) (x : Fin m → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : c.dimAt (k₁ + 1) = d) (h₂ : c.dimAt (k₂ + 1) = d) :
    castVec h₁.symm (c.preAct σ k₁ x) = castVec h₂.symm (c.preAct σ k₂ x) := by
  subst hk
  rfl

/-- Network realization equals the final pre-activation state, transported along
`c.dimAt (c.length - 1 + 1) = n`. -/
theorem realize_eq_preAct_last {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    c.realize σ x =
      castVec c.dimAt_length_sub_one_add_one.symm (c.preAct σ (c.length - 1) x) := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    have hk := length_cons_sub_one head tail
    rw [realize_cons, ih (multidimAct σ (head.eval x)),
      castVec_preAct_congr (cons head tail) σ x hk
        (cons head tail).dimAt_length_sub_one_add_one
        (hk ▸ (cons head tail).dimAt_length_sub_one_add_one)]
    rfl

/-- Network realization equals the final affine layer applied to the last post-activation state. -/
theorem realize_eq_layerAt_eval_postAct {m n : ℕ} (c : ANNChain m n) (σ : ℝ → ℝ)
    (x : Fin m → ℝ) :
    c.realize σ x =
      castVec c.dimAt_length_sub_one_add_one.symm
        ((c.layerAt (c.length - 1)).eval (c.postAct σ (c.length - 1) x)) := by
  have hlt : c.length - 1 < c.length := by
    have := c.one_le_length
    omega
  rw [c.realize_eq_preAct_last σ x, c.preAct_eq_layerAt_eval_postAct σ hlt x]

end ANNChain

namespace ANN

/-- Pre-activation state `y^{(k+1)}` at layer index `k` of an `ANN`. -/
def preAct (Φ : ANN) (σ : ℝ → ℝ) (k : ℕ) (x : Fin Φ.inDim → ℝ) :
    Fin (Φ.dimAt (k + 1)) → ℝ :=
  Φ.chain.preAct σ k x

lemma preAct_def (Φ : ANN) (σ : ℝ → ℝ) (k : ℕ) (x : Fin Φ.inDim → ℝ) :
    Φ.preAct σ k x = Φ.chain.preAct σ k x := by rfl

@[simp, grind =]
lemma preAct_mk (m n : ℕ) (c : ANNChain m n) (σ : ℝ → ℝ) (k : ℕ) (x : Fin m → ℝ) :
    (ANN.mk m n c).preAct σ k x = c.preAct σ k x := by rfl

@[simp, grind =]
lemma preAct_zero (Φ : ANN) (σ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.preAct σ 0 x = (Φ.layerAt 0).eval x :=
  Φ.chain.preAct_zero σ x

theorem preAct_eq_zero_of_le (Φ : ANN) (σ : ℝ → ℝ) {k : ℕ} (hk : Φ.length ≤ k)
    (x : Fin Φ.inDim → ℝ) : Φ.preAct σ k x = 0 :=
  Φ.chain.preAct_eq_zero_of_le σ hk x

/-- Post-activation state `z^{(k)}` at stage `k` of an `ANN`, with `z^{(0)} = x`. -/
def postAct (Φ : ANN) (σ : ℝ → ℝ) (k : ℕ) (x : Fin Φ.inDim → ℝ) :
    Fin (Φ.dimAt k) → ℝ :=
  Φ.chain.postAct σ k x

lemma postAct_def (Φ : ANN) (σ : ℝ → ℝ) (k : ℕ) (x : Fin Φ.inDim → ℝ) :
    Φ.postAct σ k x = Φ.chain.postAct σ k x := by rfl

@[simp, grind =]
lemma postAct_mk (m n : ℕ) (c : ANNChain m n) (σ : ℝ → ℝ) (k : ℕ) (x : Fin m → ℝ) :
    (ANN.mk m n c).postAct σ k x = c.postAct σ k x := by rfl

@[simp, grind =]
theorem postAct_zero (Φ : ANN) (σ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.postAct σ 0 x = x :=
  Φ.chain.postAct_zero σ x

theorem postAct_eq_zero_of_le (Φ : ANN) (σ : ℝ → ℝ) {k : ℕ} (hk : Φ.length ≤ k)
    (x : Fin Φ.inDim → ℝ) : Φ.postAct σ k x = 0 :=
  Φ.chain.postAct_eq_zero_of_le σ hk x

/-- Hidden-layer post-activation recursion for `ANN`. -/
theorem postAct_succ (Φ : ANN) (σ : ℝ → ℝ) {k : ℕ} (hk : k + 1 < Φ.length)
    (x : Fin Φ.inDim → ℝ) :
    Φ.postAct σ (k + 1) x = multidimAct σ (Φ.preAct σ k x) :=
  Φ.chain.postAct_succ σ hk x

/-- Pre-activation equals affine evaluation of the preceding post-activation state for all
`k < Φ.length`. -/
theorem preAct_eq_layerAt_eval_postAct (Φ : ANN) (σ : ℝ → ℝ) {k : ℕ} (hk : k < Φ.length)
    (x : Fin Φ.inDim → ℝ) :
    Φ.preAct σ k x = (Φ.layerAt k).eval (Φ.postAct σ k x) :=
  Φ.chain.preAct_eq_layerAt_eval_postAct σ hk x

/-- Pre-activation at layer `k + 1` equals `(Φ.layerAt (k + 1)).eval (Φ.postAct σ (k + 1) x)`
whenever `k + 1 < Φ.length`. -/
theorem preAct_succ (Φ : ANN) (σ : ℝ → ℝ) {k : ℕ} (hk : k + 1 < Φ.length)
    (x : Fin Φ.inDim → ℝ) :
    Φ.preAct σ (k + 1) x = (Φ.layerAt (k + 1)).eval (Φ.postAct σ (k + 1) x) :=
  Φ.chain.preAct_succ σ hk x

/-- Network realization equals the final affine layer applied to the last post-activation state. -/
theorem realize_eq_layerAt_eval_postAct (Φ : ANN) (σ : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.realize σ x =
      castVec Φ.chain.dimAt_length_sub_one_add_one.symm
        ((Φ.layerAt (Φ.length - 1)).eval (Φ.postAct σ (Φ.length - 1) x)) :=
  Φ.chain.realize_eq_layerAt_eval_postAct σ x

end ANN

end LayerStates

end NeuralNetwork

namespace NumericalAnalysis

open NeuralNetwork
open scoped Matrix

noncomputable section

/-! ### Vector Affine Bounds and Backward Propagation Primitives -/

section AffineVecBoundSection

/-- Matrix-vector lower and upper affine bounds `matL *ᵥ x + biasL` and `matU *ᵥ x + biasU`
for maps `(Fin dIn → ℝ) → (Fin dOut → ℝ)`. -/
@[ext]
structure AffineVecBound (dOut dIn : ℕ) where
  /-- Lower bounding weight matrix. -/
  matL : Matrix (Fin dOut) (Fin dIn) ℝ
  /-- Upper bounding weight matrix. -/
  matU : Matrix (Fin dOut) (Fin dIn) ℝ
  /-- Lower bounding bias vector. -/
  biasL : Fin dOut → ℝ
  /-- Upper bounding bias vector. -/
  biasU : Fin dOut → ℝ

namespace AffineVecBound

/-- Evaluate the lower affine bound `Ab.matL *ᵥ x + Ab.biasL`. -/
def lowerEval {dOut dIn : ℕ} (Ab : AffineVecBound dOut dIn) (x : Fin dIn → ℝ) :
    Fin dOut → ℝ :=
  Ab.matL *ᵥ x + Ab.biasL

/-- Evaluate the upper affine bound `Ab.matU *ᵥ x + Ab.biasU`. -/
def upperEval {dOut dIn : ℕ} (Ab : AffineVecBound dOut dIn) (x : Fin dIn → ℝ) :
    Fin dOut → ℝ :=
  Ab.matU *ᵥ x + Ab.biasU

/-- Definitional formula for `AffineVecBound.lowerEval`. -/
theorem lowerEval_def {dOut dIn : ℕ} (Ab : AffineVecBound dOut dIn) (x : Fin dIn → ℝ) :
    Ab.lowerEval x = Ab.matL *ᵥ x + Ab.biasL := by rfl

/-- Definitional formula for `AffineVecBound.upperEval`. -/
theorem upperEval_def {dOut dIn : ℕ} (Ab : AffineVecBound dOut dIn) (x : Fin dIn → ℝ) :
    Ab.upperEval x = Ab.matU *ᵥ x + Ab.biasU := by rfl

/-- Coordinate evaluation of `AffineVecBound.lowerEval`. -/
@[simp, grind =]
lemma lowerEval_apply {dOut dIn : ℕ} (Ab : AffineVecBound dOut dIn) (x : Fin dIn → ℝ)
    (j : Fin dOut) : Ab.lowerEval x j = Ab.matL j ⬝ᵥ x + Ab.biasL j := by rfl

/-- Coordinate evaluation of `AffineVecBound.upperEval`. -/
@[simp, grind =]
lemma upperEval_apply {dOut dIn : ℕ} (Ab : AffineVecBound dOut dIn) (x : Fin dIn → ℝ)
    (j : Fin dOut) : Ab.upperEval x j = Ab.matU j ⬝ᵥ x + Ab.biasU j := by rfl

@[simp, grind =]
lemma lowerEval_mk {dOut dIn : ℕ} (matL matU : Matrix (Fin dOut) (Fin dIn) ℝ)
    (biasL biasU : Fin dOut → ℝ) (x : Fin dIn → ℝ) :
    (AffineVecBound.mk matL matU biasL biasU).lowerEval x = matL *ᵥ x + biasL := by rfl

@[simp, grind =]
lemma upperEval_mk {dOut dIn : ℕ} (matL matU : Matrix (Fin dOut) (Fin dIn) ℝ)
    (biasL biasU : Fin dOut → ℝ) (x : Fin dIn → ℝ) :
    (AffineVecBound.mk matL matU biasL biasU).upperEval x = matU *ᵥ x + biasU := by rfl

/-- Soundness of an `AffineVecBound` for `f : (Fin dIn → ℝ) → (Fin dOut → ℝ)` over `C`. -/
@[expose] def IsSoundOn {dOut dIn : ℕ} (f : (Fin dIn → ℝ) → (Fin dOut → ℝ))
    (C : Set (Fin dIn → ℝ)) (B : AffineVecBound dOut dIn) : Prop :=
  ∀ x ∈ C, ∀ j : Fin dOut, B.lowerEval x j ≤ f x j ∧ f x j ≤ B.upperEval x j

/-- Definitional formula for `AffineVecBound.IsSoundOn`. -/
theorem isSoundOn_def {dOut dIn : ℕ} (f : (Fin dIn → ℝ) → (Fin dOut → ℝ))
    (C : Set (Fin dIn → ℝ)) (B : AffineVecBound dOut dIn) :
    B.IsSoundOn f C ↔
      ∀ x ∈ C, ∀ j : Fin dOut, B.lowerEval x j ≤ f x j ∧ f x j ≤ B.upperEval x j := by rfl

/-- `AffineVecBound dOut dIn` is nontrivial whenever `dOut ≠ 0`. -/
instance instNontrivial {dOut dIn : ℕ} [NeZero dOut] :
    Nontrivial (AffineVecBound dOut dIn) :=
  ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, fun _ ↦ 1, fun _ ↦ 1⟩, fun h ↦ by
    have hb : (0 : Fin dOut → ℝ) = fun _ ↦ 1 := congrArg biasL h
    have h0 := congrFun hb ⟨0, Nat.pos_of_ne_zero (NeZero.ne dOut)⟩
    norm_num at h0⟩⟩

/-- Exact identity bound `x ↦ x` in `ℝ^d`. -/
def id (d : ℕ) : AffineVecBound d d where
  matL := 1
  matU := 1
  biasL := 0
  biasU := 0

@[simp, grind =] lemma id_matL (d : ℕ) : (id d).matL = 1 := by rfl

@[simp, grind =] lemma id_matU (d : ℕ) : (id d).matU = 1 := by rfl

@[simp, grind =] lemma id_biasL (d : ℕ) : (id d).biasL = 0 := by rfl

@[simp, grind =] lemma id_biasU (d : ℕ) : (id d).biasU = 0 := by rfl

@[simp, grind =]
lemma id_lowerEval {d : ℕ} (x : Fin d → ℝ) : (id d).lowerEval x = x := by
  rw [lowerEval_def, id]; simp

@[simp, grind =]
lemma id_upperEval {d : ℕ} (x : Fin d → ℝ) : (id d).upperEval x = x := by
  rw [upperEval_def, id]; simp

/-- The identity bound `AffineVecBound.id d` is sound for `fun x ↦ x` on any set `C`. -/
theorem id_soundOn {d : ℕ} (C : Set (Fin d → ℝ)) : (id d).IsSoundOn (fun x ↦ x) C := by
  intro x _ j; rw [id_lowerEval, id_upperEval]; exact ⟨le_rfl, le_rfl⟩

/-- Transport the output dimension of an `AffineVecBound` along `h : dOut' = dOut`. -/
def castOut {dOut' dOut dIn : ℕ} (h : dOut' = dOut)
    (Ab : AffineVecBound dOut dIn) : AffineVecBound dOut' dIn where
  matL := Matrix.of fun i j ↦ Ab.matL (i.cast h) j
  matU := Matrix.of fun i j ↦ Ab.matU (i.cast h) j
  biasL := castVec h Ab.biasL
  biasU := castVec h Ab.biasU

@[simp, grind =] lemma castOut_matL_apply {dOut' dOut dIn : ℕ} (h : dOut' = dOut)
    (Ab : AffineVecBound dOut dIn) (i : Fin dOut') (j : Fin dIn) :
    (Ab.castOut h).matL i j = Ab.matL (i.cast h) j := by rfl

@[simp, grind =] lemma castOut_matU_apply {dOut' dOut dIn : ℕ} (h : dOut' = dOut)
    (Ab : AffineVecBound dOut dIn) (i : Fin dOut') (j : Fin dIn) :
    (Ab.castOut h).matU i j = Ab.matU (i.cast h) j := by rfl

@[simp, grind =] lemma castOut_biasL_apply {dOut' dOut dIn : ℕ} (h : dOut' = dOut)
    (Ab : AffineVecBound dOut dIn) (i : Fin dOut') :
    (Ab.castOut h).biasL i = Ab.biasL (i.cast h) := by rfl

@[simp, grind =] lemma castOut_biasU_apply {dOut' dOut dIn : ℕ} (h : dOut' = dOut)
    (Ab : AffineVecBound dOut dIn) (i : Fin dOut') :
    (Ab.castOut h).biasU i = Ab.biasU (i.cast h) := by rfl

@[simp, grind =]
lemma castOut_lowerEval {dOut' dOut dIn : ℕ} (h : dOut' = dOut)
    (Ab : AffineVecBound dOut dIn) (x : Fin dIn → ℝ) :
    (Ab.castOut h).lowerEval x = castVec h (Ab.lowerEval x) := by
  subst h; rfl

@[simp, grind =]
lemma castOut_upperEval {dOut' dOut dIn : ℕ} (h : dOut' = dOut)
    (Ab : AffineVecBound dOut dIn) (x : Fin dIn → ℝ) :
    (Ab.castOut h).upperEval x = castVec h (Ab.upperEval x) := by
  subst h; rfl

/-- Exact affine bound representation of an `AffineLayer m n`. -/
def ofAffineLayer {m n : ℕ} (L : AffineLayer m n) : AffineVecBound n m where
  matL := L.weight
  matU := L.weight
  biasL := L.bias
  biasU := L.bias

@[simp, grind =]
lemma ofAffineLayer_lowerEval {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    (ofAffineLayer L).lowerEval x = L.eval x := by rfl

@[simp, grind =]
lemma ofAffineLayer_upperEval {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    (ofAffineLayer L).upperEval x = L.eval x := by rfl

/-- `ofAffineLayer L` is an exact sound bound for `L.eval` on any domain `C`. -/
theorem ofAffineLayer_soundOn {m n : ℕ} (L : AffineLayer m n) (C : Set (Fin m → ℝ)) :
    (ofAffineLayer L).IsSoundOn L.eval C := by
  intro x _ j; rw [ofAffineLayer_lowerEval, ofAffineLayer_upperEval]; exact ⟨le_rfl, le_rfl⟩

/-- Backward propagation of `Ab : AffineVecBound dOut dMid` through `L : AffineLayer dIn dMid`,
substituting `y = L.weight *ᵥ x + L.bias`. -/
def affineStep {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) : AffineVecBound dOut dIn where
  matL := Ab.matL * L.weight
  matU := Ab.matU * L.weight
  biasL := Ab.matL *ᵥ L.bias + Ab.biasL
  biasU := Ab.matU *ᵥ L.bias + Ab.biasU

@[simp, grind =] lemma affineStep_matL {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) : (Ab.affineStep L).matL = Ab.matL * L.weight := by rfl

@[simp, grind =] lemma affineStep_matU {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) : (Ab.affineStep L).matU = Ab.matU * L.weight := by rfl

@[simp, grind =] lemma affineStep_biasL {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) : (Ab.affineStep L).biasL = Ab.matL *ᵥ L.bias + Ab.biasL := by rfl

@[simp, grind =] lemma affineStep_biasU {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) : (Ab.affineStep L).biasU = Ab.matU *ᵥ L.bias + Ab.biasU := by rfl

/-- Definitional formula for `AffineVecBound.affineStep`. -/
theorem affineStep_def {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) :
    Ab.affineStep L =
      ⟨Ab.matL * L.weight, Ab.matU * L.weight,
        Ab.matL *ᵥ L.bias + Ab.biasL, Ab.matU *ᵥ L.bias + Ab.biasU⟩ := by rfl

/-- Lower evaluation of `Ab.affineStep L` at `x` equals `Ab.lowerEval (L.eval x)`. -/
@[simp, grind =]
theorem affineStep_lowerEval {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) (x : Fin dIn → ℝ) :
    (Ab.affineStep L).lowerEval x = Ab.lowerEval (L.eval x) := by
  rw [lowerEval_def, lowerEval_def, affineStep, AffineLayer.eval_def,
    Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel_nf

/-- Upper evaluation of `Ab.affineStep L` at `x` equals `Ab.upperEval (L.eval x)`. -/
@[simp, grind =]
theorem affineStep_upperEval {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) (x : Fin dIn → ℝ) :
    (Ab.affineStep L).upperEval x = Ab.upperEval (L.eval x) := by
  rw [upperEval_def, upperEval_def, affineStep, AffineLayer.eval_def,
    Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel_nf

/-- Pointwise soundness preservation under `affineStep`. -/
theorem affineStep_sound {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) {x : Fin dIn → ℝ} {val : Fin dOut → ℝ}
    (h : ∀ j, Ab.lowerEval (L.eval x) j ≤ val j ∧ val j ≤ Ab.upperEval (L.eval x) j) :
    ∀ j, (Ab.affineStep L).lowerEval x j ≤ val j ∧ val j ≤ (Ab.affineStep L).upperEval x j := by
  intro j; rw [affineStep_lowerEval, affineStep_upperEval]; exact h j

/-- Soundness of `Ab.affineStep L` for `f ∘ L.eval` on `C₀` whenever `Ab` is sound for `f` on
`C₁` and `L.eval` maps `C₀` into `C₁`. -/
theorem affineStep_soundOn {dOut dMid dIn : ℕ} (Ab : AffineVecBound dOut dMid)
    (L : AffineLayer dIn dMid) {f : (Fin dMid → ℝ) → (Fin dOut → ℝ)}
    {C₀ : Set (Fin dIn → ℝ)} {C₁ : Set (Fin dMid → ℝ)}
    (hmap : ∀ x ∈ C₀, L.eval x ∈ C₁) (hf : Ab.IsSoundOn f C₁) :
    (Ab.affineStep L).IsSoundOn (fun x ↦ f (L.eval x)) C₀ :=
  fun x hx ↦ Ab.affineStep_sound L (hf (L.eval x) (hmap x hx))

/-- Signed affine composition `Ab₂.comp Ab₁` using `matPos` and `matNeg`. -/
def comp {dOut dMid dIn : ℕ} (Ab₂ : AffineVecBound dOut dMid)
    (Ab₁ : AffineVecBound dMid dIn) : AffineVecBound dOut dIn where
  matL := matPos Ab₂.matL * Ab₁.matL + matNeg Ab₂.matL * Ab₁.matU
  matU := matPos Ab₂.matU * Ab₁.matU + matNeg Ab₂.matU * Ab₁.matL
  biasL := matPos Ab₂.matL *ᵥ Ab₁.biasL + matNeg Ab₂.matL *ᵥ Ab₁.biasU + Ab₂.biasL
  biasU := matPos Ab₂.matU *ᵥ Ab₁.biasU + matNeg Ab₂.matU *ᵥ Ab₁.biasL + Ab₂.biasU

/-- Definitional formula for `AffineVecBound.comp`. -/
theorem comp_def {dOut dMid dIn : ℕ} (Ab₂ : AffineVecBound dOut dMid)
    (Ab₁ : AffineVecBound dMid dIn) :
    Ab₂.comp Ab₁ =
      ⟨matPos Ab₂.matL * Ab₁.matL + matNeg Ab₂.matL * Ab₁.matU,
       matPos Ab₂.matU * Ab₁.matU + matNeg Ab₂.matU * Ab₁.matL,
       matPos Ab₂.matL *ᵥ Ab₁.biasL + matNeg Ab₂.matL *ᵥ Ab₁.biasU + Ab₂.biasL,
       matPos Ab₂.matU *ᵥ Ab₁.biasU + matNeg Ab₂.matU *ᵥ Ab₁.biasL + Ab₂.biasU⟩ := by rfl

/-- Pointwise soundness preservation under `AffineVecBound.comp`. -/
theorem comp_sound {dOut dMid dIn : ℕ} (Ab₂ : AffineVecBound dOut dMid)
    (Ab₁ : AffineVecBound dMid dIn) {x : Fin dIn → ℝ} {y : Fin dMid → ℝ} {val : Fin dOut → ℝ}
    (hy : ∀ i, Ab₁.lowerEval x i ≤ y i ∧ y i ≤ Ab₁.upperEval x i)
    (hval : ∀ j, Ab₂.lowerEval y j ≤ val j ∧ val j ≤ Ab₂.upperEval y j) :
    ∀ j, (Ab₂.comp Ab₁).lowerEval x j ≤ val j ∧ val j ≤ (Ab₂.comp Ab₁).upperEval x j := by
  intro j
  have hL := (affine_mulVec_bounds Ab₂.matL Ab₁.matL Ab₁.matU Ab₁.biasL Ab₁.biasU
    (fun i ↦ (hy i).1) (fun i ↦ (hy i).2) j).1
  have hU := (affine_mulVec_bounds Ab₂.matU Ab₁.matL Ab₁.matU Ab₁.biasL Ab₁.biasU
    (fun i ↦ (hy i).1) (fun i ↦ (hy i).2) j).2
  obtain ⟨hvL, hvU⟩ := hval j
  rw [lowerEval_apply] at hvL
  rw [upperEval_apply] at hvU
  simp only [Pi.add_apply, Matrix.mulVec] at hL hU
  rw [lowerEval_apply, upperEval_apply, comp_def]
  simp only [Pi.add_apply, Matrix.mulVec]
  exact ⟨by linarith, by linarith⟩

/-- Soundness of `Ab₂.comp Ab₁` for `f₂ ∘ f₁` on `C₀`. -/
theorem comp_soundOn {dOut dMid dIn : ℕ} (Ab₂ : AffineVecBound dOut dMid)
    (Ab₁ : AffineVecBound dMid dIn) {f₁ : (Fin dIn → ℝ) → (Fin dMid → ℝ)}
    {f₂ : (Fin dMid → ℝ) → (Fin dOut → ℝ)}
    {C₀ : Set (Fin dIn → ℝ)} {C₁ : Set (Fin dMid → ℝ)}
    (hmap : ∀ x ∈ C₀, f₁ x ∈ C₁) (hf₁ : Ab₁.IsSoundOn f₁ C₀) (hf₂ : Ab₂.IsSoundOn f₂ C₁) :
    (Ab₂.comp Ab₁).IsSoundOn (fun x ↦ f₂ (f₁ x)) C₀ :=
  fun x hx ↦ comp_sound Ab₂ Ab₁ (hf₁ x hx) (hf₂ (f₁ x) (hmap x hx))

/-- Diagonal `AffineVecBound` induced by neuronwise 1D `LinearRelaxation`s of `σ` over `B`. -/
def diagRelax {d : ℕ} {σ : ℝ → ℝ} (B : IntervalBox d)
    (R : ∀ i : Fin d, LinearRelaxation σ (B.lo i) (B.hi i)) : AffineVecBound d d where
  matL := Matrix.diagonal fun i ↦ (R i).lower.slope
  matU := Matrix.diagonal fun i ↦ (R i).upper.slope
  biasL := fun i ↦ (R i).lower.intercept
  biasU := fun i ↦ (R i).upper.intercept

@[grind =]
lemma diagRelax_lowerEval_apply {d : ℕ} {σ : ℝ → ℝ} (B : IntervalBox d)
    (R : ∀ i : Fin d, LinearRelaxation σ (B.lo i) (B.hi i)) (y : Fin d → ℝ) (i : Fin d) :
    (diagRelax B R).lowerEval y i = (R i).lower.eval (y i) := by
  rw [lowerEval_def, diagRelax, Pi.add_apply, Matrix.mulVec_diagonal, AffineFun.eval_def]

@[grind =]
lemma diagRelax_upperEval_apply {d : ℕ} {σ : ℝ → ℝ} (B : IntervalBox d)
    (R : ∀ i : Fin d, LinearRelaxation σ (B.lo i) (B.hi i)) (y : Fin d → ℝ) (i : Fin d) :
    (diagRelax B R).upperEval y i = (R i).upper.eval (y i) := by
  rw [upperEval_def, diagRelax, Pi.add_apply, Matrix.mulVec_diagonal, AffineFun.eval_def]

/-- `diagRelax B R` is sound for `multidimAct σ` on `{y | B.mem y}`. -/
theorem diagRelax_soundOn {d : ℕ} {σ : ℝ → ℝ} (B : IntervalBox d)
    (R : ∀ i : Fin d, LinearRelaxation σ (B.lo i) (B.hi i)) :
    (diagRelax B R).IsSoundOn (multidimAct σ) {y | B.mem y} := by
  intro y hy i
  rw [diagRelax_lowerEval_apply, diagRelax_upperEval_apply, multidimAct_apply]
  exact ⟨(R i).lower_le (y i) (hy i), (R i).le_upper (y i) (hy i)⟩

/-- Backward CROWN substitution through elementwise activation `multidimAct σ` given
pre-activation bounds `B` and neuronwise `LinearRelaxation`s `R`. -/
def actStep {dOut dMid : ℕ} {σ : ℝ → ℝ} (Ab : AffineVecBound dOut dMid)
    (B : IntervalBox dMid)
    (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i)) :
    AffineVecBound dOut dMid :=
  Ab.comp (diagRelax B R)

/-- Definitional formula for `AffineVecBound.actStep`. -/
theorem actStep_def {dOut dMid : ℕ} {σ : ℝ → ℝ} (Ab : AffineVecBound dOut dMid)
    (B : IntervalBox dMid) (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i)) :
    Ab.actStep B R = Ab.comp (diagRelax B R) := by rfl

/-- Entrywise formula for the lower matrix of `Ab.actStep B R`. -/
@[simp, grind =]
theorem actStep_matL_apply {dOut dMid : ℕ} {σ : ℝ → ℝ} (Ab : AffineVecBound dOut dMid)
    (B : IntervalBox dMid) (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i))
    (i : Fin dOut) (j : Fin dMid) :
    (Ab.actStep B R).matL i j =
      posPart (Ab.matL i j) * (R j).lower.slope +
        negPart (Ab.matL i j) * (R j).upper.slope := by
  rw [actStep_def, comp_def]
  simp [diagRelax, Matrix.mul_diagonal]

/-- Entrywise formula for the upper matrix of `Ab.actStep B R`. -/
@[simp, grind =]
theorem actStep_matU_apply {dOut dMid : ℕ} {σ : ℝ → ℝ} (Ab : AffineVecBound dOut dMid)
    (B : IntervalBox dMid) (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i))
    (i : Fin dOut) (j : Fin dMid) :
    (Ab.actStep B R).matU i j =
      posPart (Ab.matU i j) * (R j).upper.slope +
        negPart (Ab.matU i j) * (R j).lower.slope := by
  rw [actStep_def, comp_def]
  simp [diagRelax, Matrix.mul_diagonal]

/-- Entrywise formula for the lower bias of `Ab.actStep B R`. -/
@[simp, grind =]
theorem actStep_biasL_apply {dOut dMid : ℕ} {σ : ℝ → ℝ} (Ab : AffineVecBound dOut dMid)
    (B : IntervalBox dMid) (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i))
    (i : Fin dOut) :
    (Ab.actStep B R).biasL i =
      (∑ j : Fin dMid, posPart (Ab.matL i j) * (R j).lower.intercept) +
        (∑ j : Fin dMid, negPart (Ab.matL i j) * (R j).upper.intercept) + Ab.biasL i := by
  rw [actStep_def, comp_def]
  simp [diagRelax, Matrix.mulVec, dotProduct]

/-- Entrywise formula for the upper bias of `Ab.actStep B R`. -/
@[simp, grind =]
theorem actStep_biasU_apply {dOut dMid : ℕ} {σ : ℝ → ℝ} (Ab : AffineVecBound dOut dMid)
    (B : IntervalBox dMid) (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i))
    (i : Fin dOut) :
    (Ab.actStep B R).biasU i =
      (∑ j : Fin dMid, posPart (Ab.matU i j) * (R j).upper.intercept) +
        (∑ j : Fin dMid, negPart (Ab.matU i j) * (R j).lower.intercept) + Ab.biasU i := by
  rw [actStep_def, comp_def]
  simp [diagRelax, Matrix.mulVec, dotProduct]

/-- Pointwise soundness preservation under `actStep`. -/
theorem actStep_sound {dOut dMid : ℕ} {σ : ℝ → ℝ} (Ab : AffineVecBound dOut dMid)
    (B : IntervalBox dMid) (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i))
    {y : Fin dMid → ℝ} (hy : B.mem y) {val : Fin dOut → ℝ}
    (hval : ∀ j,
      Ab.lowerEval (multidimAct σ y) j ≤ val j ∧ val j ≤ Ab.upperEval (multidimAct σ y) j) :
    ∀ j, (Ab.actStep B R).lowerEval y j ≤ val j ∧ val j ≤ (Ab.actStep B R).upperEval y j :=
  comp_sound Ab (diagRelax B R) (diagRelax_soundOn B R y hy) hval

/-- Soundness of `Ab.actStep B R` for `f ∘ multidimAct σ` on `{y | B.mem y}` whenever `Ab` is
sound for `f` on `C₁` and `multidimAct σ` maps `{y | B.mem y}` into `C₁`. -/
theorem actStep_soundOn {dOut dMid : ℕ} {σ : ℝ → ℝ} (Ab : AffineVecBound dOut dMid)
    (B : IntervalBox dMid) (R : ∀ i : Fin dMid, LinearRelaxation σ (B.lo i) (B.hi i))
    {f : (Fin dMid → ℝ) → (Fin dOut → ℝ)} {C₁ : Set (Fin dMid → ℝ)}
    (hmap : ∀ y, B.mem y → multidimAct σ y ∈ C₁) (hf : Ab.IsSoundOn f C₁) :
    (Ab.actStep B R).IsSoundOn (fun y ↦ f (multidimAct σ y)) {y | B.mem y} :=
  comp_soundOn Ab (diagRelax B R) hmap (diagRelax_soundOn B R) hf

/-- Closed-form box concretization of an `AffineVecBound` over `B : IntervalBox dIn` using
`IntervalBox.affineBoxMin` and `IntervalBox.affineBoxMax`. Uses `max` on the upper endpoint to
guarantee the box ordering invariant `lo i ≤ hi i` even for arbitrary `Ab`; whenever `Ab` is
sound for some function on `B`, the upper endpoint equals `B.affineBoxMax (Ab.matU i) (Ab.biasU i)`
exactly (`concretize_hi_eq`). -/
def concretize {dOut dIn : ℕ} (B : IntervalBox dIn) (Ab : AffineVecBound dOut dIn) :
    IntervalBox dOut where
  lo := fun i ↦ B.affineBoxMin (Ab.matL i) (Ab.biasL i)
  hi := fun i ↦ max (B.affineBoxMin (Ab.matL i) (Ab.biasL i))
    (B.affineBoxMax (Ab.matU i) (Ab.biasU i))
  le := fun _ ↦ le_max_left _ _

/-- Lower endpoint of `Ab.concretize B`. -/
@[simp, grind =]
lemma concretize_lo {dOut dIn : ℕ} (B : IntervalBox dIn) (Ab : AffineVecBound dOut dIn)
    (i : Fin dOut) :
    (Ab.concretize B).lo i = B.affineBoxMin (Ab.matL i) (Ab.biasL i) := by rfl

/-- When `Ab` is sound for `f` on `{y | B.mem y}`, the upper endpoint of `Ab.concretize B`
equals `B.affineBoxMax (Ab.matU i) (Ab.biasU i)`. -/
theorem concretize_hi_eq {dOut dIn : ℕ} (B : IntervalBox dIn) (Ab : AffineVecBound dOut dIn)
    {f : (Fin dIn → ℝ) → (Fin dOut → ℝ)} (hsound : Ab.IsSoundOn f {y | B.mem y})
    (i : Fin dOut) :
    (Ab.concretize B).hi i = B.affineBoxMax (Ab.matU i) (Ab.biasU i) := by
  have hlo := B.affineBoxMin_le (Ab.matL i) (Ab.biasL i) B.mem_lo
  have hhi := B.le_affineBoxMax (Ab.matU i) (Ab.biasU i) B.mem_lo
  obtain ⟨hfl, hfu⟩ := hsound B.lo B.mem_lo i
  rw [lowerEval_apply] at hfl
  rw [upperEval_apply] at hfu
  exact max_eq_right (le_trans hlo (le_trans hfl (le_trans hfu hhi)))

/-- Soundness of box concretization: if `Ab` is sound for `f` on `B`, then `(Ab.concretize B).mem
(f x)` holds for every `x ∈ B`. -/
theorem mem_concretize {dOut dIn : ℕ} (B : IntervalBox dIn) (Ab : AffineVecBound dOut dIn)
    {f : (Fin dIn → ℝ) → (Fin dOut → ℝ)} (x : Fin dIn → ℝ) (hx : B.mem x)
    (hsound : Ab.IsSoundOn f {y | B.mem y}) :
    (Ab.concretize B).mem (f x) := by
  intro i
  obtain ⟨hfl, hfu⟩ := hsound x hx i
  rw [lowerEval_apply] at hfl
  rw [upperEval_apply] at hfu
  have hmin := B.affineBoxMin_le (Ab.matL i) (Ab.biasL i) hx
  have hmax := B.le_affineBoxMax (Ab.matU i) (Ab.biasU i) hx
  rw [concretize_lo, concretize_hi_eq B Ab hsound i]
  exact ⟨le_trans hmin hfl, le_trans hfu hmax⟩

end AffineVecBound

end AffineVecBoundSection


end

end NumericalAnalysis
