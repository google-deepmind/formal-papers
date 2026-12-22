module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ReLU Neural Network Activation Regions and Piecewise Affine Linearity

This module extends `PaperLib.NumericalAnalysis.NeuralNetwork.Operations` with:
1. Layerwise hidden activations `hiddenActivation`, pre-activations `preActivation`, and tail
   networks `tailChain` / `tailANN` with exact realization recurrence lemmas.
2. ReLU activation patterns `ActivationPattern`, `activationPattern`, and activation pieces
   `activationPiece`.
3. Proofs of Hanin–Rolnick's fundamental structural properties: every ReLU activation piece is
   convex (`convex_activationPiece`) and restricts `Φ.realize relu` to an affine-linear map
   (`exists_affine_on_activationPiece`), together with non-vacuity and separation witnesses
   (`exists_activationPiece_separation_witness`).

## Main declarations

* `NeuralNetwork.ANNChain.hiddenActivation`, `NeuralNetwork.ANNChain.preActivation`,
  `NeuralNetwork.ANNChain.tailChain`, `NeuralNetwork.ANN.hiddenActivation`,
  `NeuralNetwork.ANN.preActivation`, `NeuralNetwork.ANN.tailANN`,
  `NeuralNetwork.ANN.realize_tailChain_hiddenActivation`.
* `NeuralNetwork.ANN.reluSign`, `NeuralNetwork.ANN.ActivationPattern`,
  `NeuralNetwork.ANN.activationPattern`, `NeuralNetwork.ANN.activationPiece`.
* `NeuralNetwork.ANN.convex_activationPiece`, `NeuralNetwork.ANN.exists_affine_on_activationPiece`.

## References

* Johannes Gründler, Moritz Maibaum, Philipp Petersen, *Certified and accurate computation of
  function space norms of deep neural networks*, arXiv:2603.06431 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace NeuralNetwork

/-! ### Layerwise Activations, Pre-Activations, and Tail Networks -/

namespace ANNChain

/-- Hidden activation vector `x^{(k)}(u)` at layer `k ≤ c.hiddenLength` of an `ANNChain`,
with `x^{(0)}(u) = u` and `x^{(k+1)}(u) = multidimAct a ((c.layerAt k).eval (x^{(k)}(u)))`. -/
@[expose] def hiddenActivation : {m n : ℕ} → (c : ANNChain m n) → (ℝ → ℝ) → (k : ℕ) →
    (Fin m → ℝ) → Fin (c.dimAt k) → ℝ
  | _, _, _, _, 0, u => u
  | _, _, single _, _, _ + 1, _ => fun _ ↦ 0
  | _, _, cons head tail, a, k + 1, u => tail.hiddenActivation a k (multidimAct a (head.eval u))

@[simp, grind =]
lemma hiddenActivation_zero {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (u : Fin m → ℝ) :
    c.hiddenActivation a 0 u = u := by
  cases c <;> rfl

@[simp, grind =]
lemma hiddenActivation_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℝ → ℝ) (j : ℕ) (u : Fin m → ℝ) :
    (cons head tail).hiddenActivation a (j + 1) u =
      tail.hiddenActivation a j (multidimAct a (head.eval u)) := rfl

/-- Pre-activation vector `z^{(k)}(u)` at layer `1 ≤ k ≤ c.length` of an `ANNChain`,
with `z^{(k+1)}(u) = (c.layerAt k).eval (x^{(k)}(u))`. -/
@[expose] def preActivation : {m n : ℕ} → (c : ANNChain m n) → (ℝ → ℝ) → (k : ℕ) →
    (Fin m → ℝ) → Fin (c.dimAt k) → ℝ
  | _, _, _, _, 0, u => u
  | _, _, single L, _, 1, u => L.eval u
  | _, _, single _, _, _ + 2, _ => fun _ ↦ 0
  | _, _, cons head _, _, 1, u => head.eval u
  | _, _, cons head tail, a, k + 2, u =>
      tail.preActivation a (k + 1) (multidimAct a (head.eval u))

@[simp, grind =]
lemma preActivation_zero {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) (u : Fin m → ℝ) :
    c.preActivation a 0 u = u := by
  cases c <;> rfl

@[simp, grind =]
lemma preActivation_cons_one {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℝ → ℝ) (u : Fin m → ℝ) :
    (cons head tail).preActivation a 1 u = head.eval u := rfl

@[simp, grind =]
lemma preActivation_cons_add_two {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℝ → ℝ) (j : ℕ) (u : Fin m → ℝ) :
    (cons head tail).preActivation a (j + 2) u =
      tail.preActivation a (j + 1) (multidimAct a (head.eval u)) := rfl

theorem preActivation_succ_eq_layerAt_eval {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    {k : ℕ} (hk : k < c.length) (u : Fin m → ℝ) :
    c.preActivation a (k + 1) u = (c.layerAt k).eval (c.hiddenActivation a k u) := by
  induction c generalizing k with
  | single L =>
    have hk0 : k = 0 := by simp only [length_single] at hk; omega
    subst hk0; rfl
  | cons head tail ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hk' : k' < tail.length := by simp only [length_cons] at hk; omega
      exact ih hk' (multidimAct a (head.eval u))

theorem hiddenActivation_succ_eq_multidimAct {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    {k : ℕ} (hk : k < c.hiddenLength) (u : Fin m → ℝ) :
    c.hiddenActivation a (k + 1) u = multidimAct a (c.preActivation a (k + 1) u) := by
  induction c generalizing k with
  | single _ => simp at hk
  | cons head tail ih =>
    cases k with
    | zero =>
      rw [hiddenActivation_cons_succ, tail.hiddenActivation_zero, preActivation_cons_one]; rfl
    | succ k' =>
      have hk' : k' < tail.hiddenLength := by
        have h1 := tail.one_le_length
        simp only [hiddenLength_def, length_cons] at hk ⊢
        omega
      exact ih hk' (multidimAct a (head.eval u))

private lemma preActivation_cast {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (u : Fin m → ℝ) (j : Fin (c.dimAt k₁)) :
    c.preActivation a k₁ u j = c.preActivation a k₂ u (j.cast (congrArg c.dimAt hk)) := by
  subst hk; rfl

theorem preActivation_length_apply {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    (u : Fin m → ℝ) (i : Fin n) :
    c.preActivation a c.length u (i.cast c.dimAt_length.symm) = c.realize a u i := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    have h1 : (cons head tail).length = (tail.length - 1) + 2 := by
      have := tail.one_le_length; rw [length_cons]; omega
    have h2 : (tail.length - 1) + 1 = tail.length := by
      have := tail.one_le_length; omega
    rw [preActivation_cast (cons head tail) a h1 u]
    have hstep : (cons head tail).preActivation a ((tail.length - 1) + 2) u
        ((i.cast (cons head tail).dimAt_length.symm).cast (congrArg _ h1)) =
      tail.preActivation a tail.length (multidimAct a (head.eval u))
        (i.cast tail.dimAt_length.symm) := by
      have hd : ∀ (k : ℕ) (hk : k = tail.length),
          tail.preActivation a k (multidimAct a (head.eval u))
            (i.cast (hk ▸ tail.dimAt_length).symm) =
          tail.preActivation a tail.length (multidimAct a (head.eval u))
            (i.cast tail.dimAt_length.symm) := by
        intro k hk; subst hk; rfl
      exact hd ((tail.length - 1) + 1) h2
    exact hstep.trans (ih (multidimAct a (head.eval u)) i)

/-- The `ℓ`-th tail sub-chain consisting of layers `ℓ, ..., c.length - 1` (defaulting to the
zero single layer for `ℓ ≥ c.length`). -/
@[expose] def tailChain : {m n : ℕ} → (c : ANNChain m n) → (ℓ : ℕ) → ANNChain (c.dimAt ℓ) n
  | _, _, single L, 0 => single L
  | _, _, single _, _ + 1 => single ⟨0, 0⟩
  | _, _, cons head tail, 0 => cons head tail
  | _, _, cons _ tail, ℓ + 1 => tail.tailChain ℓ

@[simp, grind =]
lemma tailChain_zero {m n : ℕ} (c : ANNChain m n) : c.tailChain 0 = c := by
  cases c <;> rfl

@[simp, grind =]
lemma tailChain_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) (ℓ : ℕ) :
    (cons head tail).tailChain (ℓ + 1) = tail.tailChain ℓ := rfl

lemma length_tailChain {m n : ℕ} (c : ANNChain m n) {ℓ : ℕ} (hℓ : ℓ ≤ c.hiddenLength) :
    (c.tailChain ℓ).length = c.length - ℓ := by
  induction c generalizing ℓ with
  | single L =>
    have h0 : ℓ = 0 := by simp at hℓ; omega
    subst h0; rfl
  | cons head tail ih =>
    cases ℓ with
    | zero => rfl
    | succ ℓ' =>
      have hℓ' : ℓ' ≤ tail.hiddenLength := by
        have h1 := tail.one_le_length
        simp only [hiddenLength_def, length_cons] at hℓ ⊢
        omega
      simpa [tailChain_cons_succ, length_cons] using ih hℓ'

private theorem realize_tailChain_hiddenLength_aux {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ) :
    ∀ (ℓ : ℕ) (hℓ : ℓ = c.hiddenLength) (x : Fin (c.dimAt ℓ) → ℝ),
      (c.tailChain ℓ).realize a x =
        castVec (by rw [hℓ, hiddenLength_def, Nat.sub_add_cancel c.one_le_length, dimAt_length])
          ((c.layerAt ℓ).eval x) := by
  induction c with
  | single L =>
    intro ℓ hℓ x
    have h0 : ℓ = 0 := by simpa using hℓ
    subst h0; rfl
  | cons head tail ih =>
    intro ℓ hℓ x
    cases ℓ with
    | zero =>
      rw [hiddenLength_cons] at hℓ
      have := tail.one_le_length
      omega
    | succ r =>
      have hr : r = tail.hiddenLength := by
        rw [hiddenLength_cons] at hℓ
        have h1 := tail.one_le_length
        rw [hiddenLength_def]
        omega
      exact ih r hr x

theorem realize_tailChain_hiddenLength {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    (x : Fin (c.dimAt c.hiddenLength) → ℝ) :
    (c.tailChain c.hiddenLength).realize a x =
      castVec (by rw [hiddenLength_def, Nat.sub_add_cancel c.one_le_length, dimAt_length])
        ((c.layerAt c.hiddenLength).eval x) :=
  realize_tailChain_hiddenLength_aux c a c.hiddenLength rfl x

theorem realize_tailChain_step {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    {ℓ : ℕ} (hℓ : ℓ < c.hiddenLength) (x : Fin (c.dimAt ℓ) → ℝ) :
    (c.tailChain ℓ).realize a x =
      (c.tailChain (ℓ + 1)).realize a (multidimAct a ((c.layerAt ℓ).eval x)) := by
  induction c generalizing ℓ with
  | single _ => simp at hℓ
  | cons head tail ih =>
    cases ℓ with
    | zero =>
      rw [tailChain_zero, tailChain_cons_succ, tailChain_zero, layerAt_cons_zero]
      exact realize_cons head tail a x
    | succ ℓ' =>
      have hℓ' : ℓ' < tail.hiddenLength := by
        have h1 := tail.one_le_length
        simp only [hiddenLength_def, length_cons] at hℓ ⊢
        omega
      exact ih hℓ' x

theorem realize_tailChain_hiddenActivation {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    {ℓ : ℕ} (hℓ : ℓ ≤ c.hiddenLength) (u : Fin m → ℝ) :
    (c.tailChain ℓ).realize a (c.hiddenActivation a ℓ u) = c.realize a u := by
  induction c generalizing ℓ with
  | single L =>
    have h0 : ℓ = 0 := by simp at hℓ; omega
    subst h0; rfl
  | cons head tail ih =>
    cases ℓ with
    | zero => rfl
    | succ ℓ' =>
      have hℓ' : ℓ' ≤ tail.hiddenLength := by
        have h1 := tail.one_le_length
        simp only [hiddenLength_def, length_cons] at hℓ ⊢
        omega
      exact ih hℓ' (multidimAct a (head.eval u))

end ANNChain

namespace ANN

/-- Hidden activation vector `x^{(k)}(u)` at layer `k ≤ Φ.hiddenLength` of an `ANN`. -/
@[expose] def hiddenActivation (Φ : ANN) (a : ℝ → ℝ) (k : ℕ) (u : Fin Φ.inDim → ℝ) :
    Fin (Φ.dimAt k) → ℝ :=
  Φ.chain.hiddenActivation a k u

lemma hiddenActivation_def (Φ : ANN) (a : ℝ → ℝ) (k : ℕ) (u : Fin Φ.inDim → ℝ) :
    Φ.hiddenActivation a k u = Φ.chain.hiddenActivation a k u := rfl

@[simp, grind =]
lemma hiddenActivation_zero (Φ : ANN) (a : ℝ → ℝ) (u : Fin Φ.inDim → ℝ) :
    Φ.hiddenActivation a 0 u = u :=
  Φ.chain.hiddenActivation_zero a u

/-- Pre-activation vector `z^{(k)}(u)` at layer `1 ≤ k ≤ Φ.length` of an `ANN`. -/
@[expose] def preActivation (Φ : ANN) (a : ℝ → ℝ) (k : ℕ) (u : Fin Φ.inDim → ℝ) :
    Fin (Φ.dimAt k) → ℝ :=
  Φ.chain.preActivation a k u

lemma preActivation_def (Φ : ANN) (a : ℝ → ℝ) (k : ℕ) (u : Fin Φ.inDim → ℝ) :
    Φ.preActivation a k u = Φ.chain.preActivation a k u := rfl

theorem preActivation_succ_eq_layerAt_eval (Φ : ANN) (a : ℝ → ℝ) {k : ℕ}
    (hk : k < Φ.length) (u : Fin Φ.inDim → ℝ) :
    Φ.preActivation a (k + 1) u = (Φ.layerAt k).eval (Φ.hiddenActivation a k u) :=
  Φ.chain.preActivation_succ_eq_layerAt_eval a hk u

theorem hiddenActivation_succ_eq_multidimAct (Φ : ANN) (a : ℝ → ℝ) {k : ℕ}
    (hk : k < Φ.hiddenLength) (u : Fin Φ.inDim → ℝ) :
    Φ.hiddenActivation a (k + 1) u = multidimAct a (Φ.preActivation a (k + 1) u) :=
  Φ.chain.hiddenActivation_succ_eq_multidimAct a hk u

theorem preActivation_length_apply (Φ : ANN) (a : ℝ → ℝ) (u : Fin Φ.inDim → ℝ)
    (i : Fin Φ.outDim) :
    Φ.preActivation a Φ.length u (i.cast Φ.chain.dimAt_length.symm) = Φ.realize a u i :=
  Φ.chain.preActivation_length_apply a u i

/-- The `ℓ`-th tail neural network `Φ^{(ℓ)} : ℝ^{d_ℓ} → ℝ^{d_{L+1}}`. -/
@[expose] def tailANN (Φ : ANN) (ℓ : ℕ) : ANN :=
  ⟨Φ.dimAt ℓ, Φ.outDim, Φ.chain.tailChain ℓ⟩

lemma tailANN_def (Φ : ANN) (ℓ : ℕ) :
    Φ.tailANN ℓ = ⟨Φ.dimAt ℓ, Φ.outDim, Φ.chain.tailChain ℓ⟩ := rfl

@[simp, grind =]
lemma tailANN_zero (Φ : ANN) : Φ.tailANN 0 = Φ := by
  rcases Φ with ⟨m, n, c⟩
  simp [tailANN]

theorem realize_tailChain_hiddenActivation (Φ : ANN) (a : ℝ → ℝ) {ℓ : ℕ}
    (hℓ : ℓ ≤ Φ.hiddenLength) (u : Fin Φ.inDim → ℝ) :
    (Φ.tailANN ℓ).realize a (Φ.hiddenActivation a ℓ u) = Φ.realize a u :=
  Φ.chain.realize_tailChain_hiddenActivation a hℓ u

/-! ### ReLU Activation Patterns and Activation Pieces -/

/-- Binary sign `{0, 1}` of a ReLU value (`1` if `0 < x`, `0` if `x ≤ 0`). -/
@[expose] noncomputable def reluSign (x : ℝ) : Fin 2 :=
  if 0 < x then 1 else 0

lemma reluSign_def (x : ℝ) : reluSign x = if 0 < x then 1 else 0 := rfl

@[simp, grind =]
lemma reluSign_eq_one_iff {x : ℝ} : reluSign x = 1 ↔ 0 < x := by
  by_cases hx : 0 < x <;> simp [reluSign, hx]

@[simp, grind =]
lemma reluSign_eq_zero_iff {x : ℝ} : reluSign x = 0 ↔ x ≤ 0 := by
  by_cases hx : 0 < x <;> simp [reluSign, hx, not_lt.mp]

@[simp, grind =]
lemma reluSign_relu (x : ℝ) : reluSign (relu x) = reluSign x := by
  by_cases hx : 0 < x
  · rw [relu_eq_self_of_nonneg hx.le]
  · rw [relu_eq_zero_of_nonpos (not_lt.mp hx), reluSign_eq_zero_iff.mpr le_rfl,
      reluSign_eq_zero_iff.mpr (not_lt.mp hx)]

lemma coe_reluSign_eq_real_sign_relu (x : ℝ) :
    ((reluSign (relu x) : ℕ) : ℝ) = Real.sign (relu x) := by
  rw [reluSign_relu]
  by_cases hx : 0 < x
  · have hr : 0 < relu x := by rw [relu_eq_self_of_nonneg hx.le]; exact hx
    rw [reluSign_eq_one_iff.mpr hx, Real.sign_of_pos hr]
    norm_num
  · have hr : relu x = 0 := relu_eq_zero_of_nonpos (not_lt.mp hx)
    rw [reluSign_eq_zero_iff.mpr (not_lt.mp hx), hr, Real.sign_zero]
    norm_num

/-- The space `∏_{ℓ=1}^L {0, 1}^{d_ℓ}` of hidden-layer ReLU activation patterns of `Φ`. -/
@[expose] def ActivationPattern (Φ : ANN) : Type :=
  ∀ ℓ : Fin Φ.hiddenLength, Fin (Φ.dimAt (ℓ.val + 1)) → Fin 2

/-- Activation pattern `𝔄_Φ(u)` recording `reluSign (x^{(ℓ+1)}(u))` across all hidden layers. -/
@[expose] noncomputable def activationPattern (Φ : ANN) (u : Fin Φ.inDim → ℝ) :
    ActivationPattern Φ :=
  fun ℓ j ↦ reluSign (Φ.hiddenActivation relu (ℓ.val + 1) u j)

lemma activationPattern_def (Φ : ANN) (u : Fin Φ.inDim → ℝ) :
    Φ.activationPattern u =
      fun ℓ j ↦ reluSign (Φ.hiddenActivation relu (ℓ.val + 1) u j) := rfl

@[simp, grind =]
lemma activationPattern_apply (Φ : ANN) (u : Fin Φ.inDim → ℝ) (ℓ : Fin Φ.hiddenLength)
    (j : Fin (Φ.dimAt (ℓ.val + 1))) :
    Φ.activationPattern u ℓ j = reluSign (Φ.hiddenActivation relu (ℓ.val + 1) u j) := rfl

/-- Activation piece `ℜ_Φ(a) = {u ∈ ℝ^{d_0} | 𝔄_Φ(u) = a}` associated to pattern `a`. -/
@[expose] def activationPiece (Φ : ANN) (a : ActivationPattern Φ) : Set (Fin Φ.inDim → ℝ) :=
  {u | Φ.activationPattern u = a}

lemma activationPiece_def (Φ : ANN) (a : ActivationPattern Φ) :
    Φ.activationPiece a = {u | Φ.activationPattern u = a} := rfl

@[simp, grind =]
lemma mem_activationPiece_iff {Φ : ANN} {a : ActivationPattern Φ} {u : Fin Φ.inDim → ℝ} :
    u ∈ Φ.activationPiece a ↔ Φ.activationPattern u = a := Iff.rfl

private noncomputable def chainPattern {m n : ℕ} (c : ANNChain m n) (u : Fin m → ℝ)
    (ℓ : Fin c.hiddenLength) (j : Fin (c.dimAt (ℓ.val + 1))) : Fin 2 :=
  reluSign (c.hiddenActivation relu (ℓ.val + 1) u j)

private def chainPiece {m n : ℕ} (c : ANNChain m n)
    (a : ∀ ℓ : Fin c.hiddenLength, Fin (c.dimAt (ℓ.val + 1)) → Fin 2) : Set (Fin m → ℝ) :=
  {u | chainPattern c u = a}

private lemma chainPattern_apply {m n : ℕ} (c : ANNChain m n) (u : Fin m → ℝ)
    (ℓ : Fin c.hiddenLength) (j : Fin (c.dimAt (ℓ.val + 1))) :
    chainPattern c u ℓ j = reluSign (c.hiddenActivation relu (ℓ.val + 1) u j) := rfl

private lemma affineLayer_eval_convexComb {m n : ℕ} (L : AffineLayer m n)
    (u v : Fin m → ℝ) {α β : ℝ} (hαβ : α + β = 1) :
    L.eval (α • u + β • v) = α • L.eval u + β • L.eval v := by
  ext j
  simp only [AffineLayer.eval_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  have hsum : ∑ r, L.weight j r * (α * u r + β * v r) =
      α * (∑ r, L.weight j r * u r) + β * (∑ r, L.weight j r * v r) := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm _ α, mul_left_comm _ β,
      ← Finset.mul_sum]
  rw [hsum]
  have hb : L.bias j = α * L.bias j + β * L.bias j := by
    calc L.bias j = 1 * L.bias j := (one_mul _).symm
      _ = (α + β) * L.bias j := by rw [hαβ]
      _ = α * L.bias j + β * L.bias j := add_mul _ _ _
  linarith

private theorem convex_and_affine_chainPiece :
    ∀ {m n : ℕ} (c : ANNChain m n)
      (a : ∀ ℓ : Fin c.hiddenLength, Fin (c.dimAt (ℓ.val + 1)) → Fin 2),
      Convex ℝ (chainPiece c a) ∧
        ∃ (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ),
          ∀ u ∈ chainPiece c a, c.realize relu u = A.mulVec u + b
  | m, n, .single L, a => by
    have hpiece : chainPiece (.single L) a = Set.univ := by
      ext u
      refine ⟨fun _ ↦ trivial, fun _ ↦ funext fun ℓ ↦ ?_⟩
      exact Fin.elim0 (ℓ.cast (ANNChain.hiddenLength_single L))
    rw [hpiece]
    exact ⟨convex_univ, L.weight, L.bias, fun u _ ↦ rfl⟩
  | m, n, .cons (k := k) head tail, a => by
    let a0 : Fin k → Fin 2 := a ⟨0, by simp [ANNChain.hiddenLength_cons, tail.length_pos]⟩
    let aTail : ∀ ℓ : Fin tail.hiddenLength, Fin (tail.dimAt (ℓ.val + 1)) → Fin 2 :=
      fun ℓ j ↦ a ⟨ℓ.val + 1, by
        have hlt : ℓ.val < tail.length - 1 := ℓ.isLt
        rw [ANNChain.hiddenLength_cons]
        omega⟩ j
    obtain ⟨hconvTail, Atail, btail, haffTail⟩ := convex_and_affine_chainPiece tail aTail
    let S1 : Set (Fin m → ℝ) := {u | ∀ j, reluSign (head.eval u j) = a0 j}
    have hconvS1 : Convex ℝ S1 := by
      intro u hu v hv α β hα hβ hαβ j
      have heval : head.eval (α • u + β • v) j = α * head.eval u j + β * head.eval v j := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          congrFun (affineLayer_eval_convexComb head u v hαβ) j
      have ha0 : a0 j = 0 ∨ a0 j = 1 := by
        obtain ⟨v, hv⟩ := a0 j
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv0 | hv1
        · exact .inl (Fin.ext (Nat.lt_one_iff.mp hv0))
        · exact .inr (Fin.ext hv1)
      rcases ha0 with h01 | h01
      · have hu0 : head.eval u j ≤ 0 := reluSign_eq_zero_iff.mp ((hu j).trans h01)
        have hv0 : head.eval v j ≤ 0 := reluSign_eq_zero_iff.mp ((hv j).trans h01)
        have hcomb : α * head.eval u j + β * head.eval v j ≤ 0 := by nlinarith
        rw [h01, reluSign_eq_zero_iff, heval]
        exact hcomb
      · have hu1 : 0 < head.eval u j := reluSign_eq_one_iff.mp ((hu j).trans h01)
        have hv1 : 0 < head.eval v j := reluSign_eq_one_iff.mp ((hv j).trans h01)
        have hcomb : 0 < α * head.eval u j + β * head.eval v j := by
          rcases eq_or_lt_of_le hα with rfl | hαpos
          · simp only [zero_add] at hαβ; rw [hαβ]; linarith
          · exact add_pos_of_pos_of_nonneg (mul_pos hαpos hu1) (mul_nonneg hβ hv1.le)
        rw [h01, reluSign_eq_one_iff, heval]
        exact hcomb
    let D0 : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun j ↦ ((a0 j : ℕ) : ℝ))
    let T0 : AffineLayer m k := ⟨D0 * head.weight, D0.mulVec head.bias⟩
    have hT0_eq : ∀ u ∈ S1, multidimAct relu (head.eval u) = T0.eval u := by
      intro u hu
      ext j
      rw [multidimAct_apply]
      have hT0_eval : T0.eval u j = ((a0 j : ℕ) : ℝ) * head.eval u j := by
        change ((D0 * head.weight).mulVec u + D0.mulVec head.bias) j =
          ((a0 j : ℕ) : ℝ) * head.eval u j
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, ← AffineLayer.eval_def,
          Matrix.mulVec_diagonal]
      rw [hT0_eval]
      have ha0 : a0 j = 0 ∨ a0 j = 1 := by
        obtain ⟨v, hv⟩ := a0 j
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv0 | hv1
        · exact .inl (Fin.ext (Nat.lt_one_iff.mp hv0))
        · exact .inr (Fin.ext hv1)
      rcases ha0 with h01 | h01
      · have hu0 : head.eval u j ≤ 0 := reluSign_eq_zero_iff.mp ((hu j).trans h01)
        rw [h01, relu_eq_zero_of_nonpos hu0]
        simp
      · have hu1 : 0 < head.eval u j := reluSign_eq_one_iff.mp ((hu j).trans h01)
        rw [h01, relu_eq_self_of_nonneg hu1.le]
        simp
    have hpiece_eq :
        chainPiece (.cons head tail) a = S1 ∩ {u | T0.eval u ∈ chainPiece tail aTail} := by
      ext u
      constructor
      · intro hu
        have huS1 : u ∈ S1 := by
          intro j
          have h0 := congrFun
            (congrFun hu ⟨0, by simp [ANNChain.hiddenLength_cons, tail.length_pos]⟩) j
          dsimp only [chainPattern] at h0
          rw [ANNChain.hiddenActivation_cons_succ, tail.hiddenActivation_zero,
            multidimAct_apply, reluSign_relu] at h0
          exact h0
        refine ⟨huS1, ?_⟩
        funext ℓ j
        have hlt : ℓ.val < tail.length - 1 := ℓ.isLt
        have hℓ := congrFun (congrFun hu ⟨ℓ.val + 1, by
          simp only [ANNChain.hiddenLength_cons]; omega⟩) j
        dsimp only [chainPattern] at hℓ
        rw [ANNChain.hiddenActivation_cons_succ, hT0_eq u huS1] at hℓ
        exact hℓ
      · rintro ⟨huS1, huTail⟩
        funext ℓ j
        rcases ℓ with ⟨r, hr⟩
        cases r with
        | zero =>
          dsimp only [chainPattern]
          rw [ANNChain.hiddenActivation_cons_succ, tail.hiddenActivation_zero]
          change reluSign (multidimAct relu (head.eval u) ⟨j.val, j.isLt⟩) = _
          rw [multidimAct_apply, reluSign_relu]
          exact huS1 ⟨j.val, j.isLt⟩
        | succ r' =>
          have hrlt : r' < tail.hiddenLength := by
            have h1 := tail.one_le_length
            rw [ANNChain.hiddenLength_def]
            rw [ANNChain.hiddenLength_cons] at hr
            omega
          have ht := congrFun (congrFun huTail ⟨r', hrlt⟩) j
          dsimp only [chainPattern] at ht ⊢
          rw [ANNChain.hiddenActivation_cons_succ, hT0_eq u huS1]
          exact ht
    rw [hpiece_eq]
    refine ⟨hconvS1.inter ?_, Atail * T0.weight, Atail.mulVec T0.bias + btail, fun u hu ↦ ?_⟩
    · intro u hu v hv α β hα hβ hαβ
      change T0.eval (α • u + β • v) ∈ chainPiece tail aTail
      rw [affineLayer_eval_convexComb T0 u v hαβ]
      exact hconvTail hu hv hα hβ hαβ
    · rw [ANNChain.realize_cons, hT0_eq u hu.1, haffTail _ hu.2]
      simp only [AffineLayer.eval_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- **Hanin–Rolnick (2019, Lemma 1)**: every ReLU activation piece `ℜ_Φ(a)` is convex. -/
theorem convex_activationPiece (Φ : ANN) (a : ActivationPattern Φ) :
    Convex ℝ (Φ.activationPiece a) :=
  (convex_and_affine_chainPiece Φ.chain a).1

/-- **Hanin–Rolnick (2019, Lemma 3)**: on every ReLU activation piece `ℜ_Φ(a)`, the network
realization `Φ.realize relu` coincides with an affine-linear map `x ↦ A x + b`. -/
theorem exists_affine_on_activationPiece (Φ : ANN) (a : ActivationPattern Φ) :
    ∃ (A : Matrix (Fin Φ.outDim) (Fin Φ.inDim) ℝ) (b : Fin Φ.outDim → ℝ),
      ∀ u ∈ Φ.activationPiece a, Φ.realize relu u = A.mulVec u + b :=
  (convex_and_affine_chainPiece Φ.chain a).2

/-! ### Non-Vacuity and Separation Witnesses -/

/-- Non-vacuity and separation witness for `activationPattern` and `activationPiece`: there exists a
ReLU neural network admitting two distinct nonempty activation pieces. -/
theorem exists_activationPiece_separation_witness :
    ∃ (Φ : ANN) (a₁ a₂ : ActivationPattern Φ),
      a₁ ≠ a₂ ∧ (Φ.activationPiece a₁).Nonempty ∧ (Φ.activationPiece a₂).Nonempty := by
  let L₁ : AffineLayer 1 1 := ⟨1, 0⟩
  let L₂ : AffineLayer 1 1 := ⟨1, 0⟩
  let Φ : ANN := ⟨1, 1, ANNChain.cons L₁ (ANNChain.single L₂)⟩
  let u₁ : Fin 1 → ℝ := fun _ ↦ 1
  let u₂ : Fin 1 → ℝ := fun _ ↦ -1
  refine ⟨Φ, Φ.activationPattern u₁, Φ.activationPattern u₂, ?_, ⟨u₁, rfl⟩, ⟨u₂, rfl⟩⟩
  intro h
  have h0 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
  have hpat : ∀ u : Fin 1 → ℝ,
      Φ.activationPattern u ⟨0, by decide⟩ ⟨0, by decide⟩ = reluSign (u 0) := by
    intro u
    rw [activationPattern_apply, hiddenActivation_def]
    change reluSign
      ((ANNChain.cons L₁ (ANNChain.single L₂)).hiddenActivation relu 1 u ⟨0, by decide⟩) =
        reluSign (u 0)
    rw [ANNChain.hiddenActivation_cons_succ, ANNChain.hiddenActivation_zero]
    change reluSign (relu (L₁.eval u 0)) = reluSign (u 0)
    rw [reluSign_relu, AffineLayer.eval_apply]
    have heval : L₁.weight.mulVec u 0 + L₁.bias 0 = u 0 := by
      change (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec u 0 + (0 : Fin 1 → ℝ) 0 = u 0
      rw [Matrix.one_mulVec, Pi.zero_apply, add_zero]
    rw [heval]
  have h1 : Φ.activationPattern u₁ ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
    rw [hpat u₁, reluSign_eq_one_iff]
    exact zero_lt_one
  have h2 : Φ.activationPattern u₂ ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
    rw [hpat u₂, reluSign_eq_zero_iff]
    norm_num
  rw [h1, h2] at h0
  exact absurd h0 (by decide)

end ANN

end NeuralNetwork
