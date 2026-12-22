/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.SignPattern
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pseudo-Dimension and Threshold-Pattern Bounds for ReLU Neural Networks

This module establishes the piecewise-polynomial parameter-space partition for feedforward ReLU
artificial neural networks (`NeuralNetwork.ANN` with activation `NeuralNetwork.relu`) and proves
**Bartlett, Harvey, Liaw, and Mehrabian (2019), Theorem 6**: any scalar-output ReLU neural network
architecture with `S ≥ 2` total parameters and depth `L ≥ 1` has Pollard pseudo-dimension
(`ProbabilityTheory.HasPseudoDimLe`) at most `O(S * L * log S)` (with explicit universal constant
`24`).

## Main declarations

- `NeuralNetwork.AffineLayer.ofParams`, `NeuralNetwork.AffineLayer.ofParams_surjective`,
  `NeuralNetwork.ANNChain.ofParams`, `NeuralNetwork.ANNChain.exists_ofParams_eq_of_dims_eq`:
  explicit coordinate parameterization `Fin Φ₀.paramCount → ℝ` surjective onto all networks sharing
  a given architecture tuple `dims`.
- `NeuralNetwork.reluArchClass`, `NeuralNetwork.mem_reluArchClass_iff`,
  `NeuralNetwork.reluEuclidArchClass`, `NeuralNetwork.mem_reluEuclidArchClass_iff`:
  scalar function classes on `Fin z → ℝ` and `EuclideanSpace ℝ (Fin z)` realized by ReLU networks
  of fixed architecture `dims`.
- `NeuralNetwork.thresholdPatterns`, `NeuralNetwork.mem_thresholdPatterns_iff`,
  `NeuralNetwork.pseudoShatters_iff_card_thresholdPatterns_eq`:
  realized strict threshold sign patterns `fun r ↦ decide (y r < f (x r))` and their exact
  equivalence with `ProbabilityTheory.PseudoShatters`.
- `NeuralNetwork.ANN.card_thresholdPatterns_reluArchClass_le_prod`,
  `NeuralNetwork.ANN.card_thresholdPatterns_reluArchClass_le_pow`:
  layer-by-layer piecewise-polynomial threshold-pattern bounds via `MvPolynomial.signPatterns`.
- `NeuralNetwork.ANN.pseudoShatters_reluArchClass_le`,
  `NeuralNetwork.ANN.pseudoShatters_reluEuclidArchClass_le`,
  `NeuralNetwork.ANN.hasPseudoDimLe_reluArchClass`,
  `NeuralNetwork.ANN.hasPseudoDimLe_reluEuclidArchClass`:
  **Bartlett–Harvey–Liaw–Mehrabian (2019), Theorem 6** (`(m : ℝ) ≤ 24 * S * L * Real.log S`) on
  both coordinate and Euclidean input spaces, valid unconditionally across all architectures with
  `2 ≤ Φ₀.paramCount` (including degenerate zero-width hidden or input layers).
- `NeuralNetwork.exists_pseudoShatters_reluArchClass_two`,
  `NeuralNetwork.not_pseudoShatters_reluArchClass_one_one_three`:
  nontrivial positive and negative pseudo-shattering witnesses for `reluArchClass 1 [1, 1]`.

## References

* Nathan Gaby, Fumin Zhang, Xiaojing Ye, *Lyapunov-Net: A Deep Neural Network Architecture for
  Lyapunov Function Approximation*, arXiv:2109.13359 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

/-! ### 1. Explicit Coordinate Parameterization of Affine Layers and Chains -/

namespace AffineLayer

/-- Construct an `AffineLayer m n` from a flat parameter vector `θ : Fin (n * (m + 1)) → ℝ`,
encoding row `i`'s weights in the first `m` entries and bias in entry `Fin.last m` via
`finProdFinEquiv : Fin n × Fin (m + 1) ≃ Fin (n * (m + 1))`. -/
def ofParams {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) : AffineLayer m n where
  weight i j := θ (finProdFinEquiv (i, j.castSucc))
  bias i := θ (finProdFinEquiv (i, Fin.last m))

lemma ofParams_def {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) :
    ofParams θ = ⟨fun i j ↦ θ (finProdFinEquiv (i, j.castSucc)),
      fun i ↦ θ (finProdFinEquiv (i, Fin.last m))⟩ := rfl

@[simp, grind =]
lemma weight_ofParams {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) (i : Fin n) (j : Fin m) :
    (ofParams θ).weight i j = θ (finProdFinEquiv (i, j.castSucc)) := rfl

@[simp, grind =]
lemma bias_ofParams {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) (i : Fin n) :
    (ofParams θ).bias i = θ (finProdFinEquiv (i, Fin.last m)) := rfl

@[grind =]
lemma eval_ofParams_apply {m n : ℕ} (θ : Fin (n * (m + 1)) → ℝ) (x : Fin m → ℝ) (i : Fin n) :
    (ofParams θ).eval x i =
      (∑ j : Fin m, θ (finProdFinEquiv (i, j.castSucc)) * x j) +
        θ (finProdFinEquiv (i, Fin.last m)) := rfl

/-- Every `AffineLayer m n` is realized by a parameter vector in `Fin (n * (m + 1)) → ℝ`. -/
theorem ofParams_surjective {m n : ℕ} : Function.Surjective (ofParams (m := m) (n := n)) := by
  intro L
  let θ : Fin (n * (m + 1)) → ℝ := fun p ↦
    Fin.lastCases (L.bias (finProdFinEquiv.symm p).1)
      (L.weight (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2
  refine ⟨θ, ?_⟩
  ext i j
  · change Fin.lastCases (L.bias (finProdFinEquiv.symm (finProdFinEquiv (i, j.castSucc))).1)
      (L.weight (finProdFinEquiv.symm (finProdFinEquiv (i, j.castSucc))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i, j.castSucc))).2 = L.weight i j
    rw [Equiv.symm_apply_apply]
    simp
  · change Fin.lastCases (L.bias (finProdFinEquiv.symm (finProdFinEquiv (i, Fin.last m))).1)
      (L.weight (finProdFinEquiv.symm (finProdFinEquiv (i, Fin.last m))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i, Fin.last m))).2 = L.bias i
    rw [Equiv.symm_apply_apply]
    simp

end AffineLayer

namespace ANNChain

/-- Populate an `ANNChain m n` of the same layer-width shape as a template chain `c₀` from a flat
parameter vector `θ : Fin c₀.paramCount → ℝ`. -/
def ofParams : {m n : ℕ} → (c₀ : ANNChain m n) → (Fin c₀.paramCount → ℝ) → ANNChain m n
  | _, _, single _, θ => single (AffineLayer.ofParams θ)
  | m, _, @cons _ k _ _ tail₀, θ =>
      cons (AffineLayer.ofParams fun p ↦ θ (Fin.castAdd tail₀.paramCount p))
        (tail₀.ofParams fun q ↦ θ (Fin.natAdd (k * (m + 1)) q))

@[simp, grind =]
lemma ofParams_single {m n : ℕ} (L₀ : AffineLayer m n) (θ : Fin (n * (m + 1)) → ℝ) :
    (single L₀).ofParams θ = single (AffineLayer.ofParams θ) := rfl

@[simp, grind =]
lemma ofParams_cons {m k n : ℕ} (head₀ : AffineLayer m k) (tail₀ : ANNChain k n)
    (θ : Fin (k * (m + 1) + tail₀.paramCount) → ℝ) :
    (cons head₀ tail₀).ofParams θ =
      cons (AffineLayer.ofParams fun p ↦ θ (Fin.castAdd tail₀.paramCount p))
        (tail₀.ofParams fun q ↦ θ (Fin.natAdd (k * (m + 1)) q)) := rfl

@[simp, grind =]
lemma dims_ofParams {m n : ℕ} (c₀ : ANNChain m n) (θ : Fin c₀.paramCount → ℝ) :
    (c₀.ofParams θ).dims = c₀.dims := by
  induction c₀ with
  | single _ => rfl
  | cons head₀ tail₀ ih =>
    change _ :: (tail₀.ofParams _).dims = _ :: tail₀.dims
    rw [ih]

@[simp, grind =]
lemma length_ofParams {m n : ℕ} (c₀ : ANNChain m n) (θ : Fin c₀.paramCount → ℝ) :
    (c₀.ofParams θ).length = c₀.length := by
  induction c₀ with
  | single _ => rfl
  | cons head₀ tail₀ ih =>
    change (tail₀.ofParams _).length + 1 = tail₀.length + 1
    rw [ih]

@[simp, grind =]
lemma paramCount_ofParams {m n : ℕ} (c₀ : ANNChain m n) (θ : Fin c₀.paramCount → ℝ) :
    (c₀.ofParams θ).paramCount = c₀.paramCount := by
  induction c₀ with
  | single _ => rfl
  | cons head₀ tail₀ ih =>
    change _ + (tail₀.ofParams _).paramCount = _ + tail₀.paramCount
    rw [ih]; rfl

/-- Any `ANNChain m n` sharing the dimension tuple `c₀.dims` is realized as `c₀.ofParams θ` for
some parameter vector `θ : Fin c₀.paramCount → ℝ`. -/
theorem exists_ofParams_eq_of_dims_eq {m n : ℕ} (c₀ c : ANNChain m n) (hdims : c.dims = c₀.dims) :
    ∃ θ : Fin c₀.paramCount → ℝ, c₀.ofParams θ = c := by
  induction c₀ with
  | single L₀ =>
    cases c with
    | single L =>
      obtain ⟨θ, hθ⟩ := AffineLayer.ofParams_surjective L
      exact ⟨θ, by simp [hθ]⟩
    | cons _ tail =>
      have hlen := congrArg List.length hdims
      have := tail.one_le_length
      simp only [dims_cons, dims_single, List.length_cons, length_dims, List.length_nil] at hlen
      omega
  | @cons m k₀ n head₀ tail₀ ih =>
    cases c with
    | single _ =>
      have hlen := congrArg List.length hdims
      have := tail₀.one_le_length
      simp only [dims_cons, dims_single, List.length_cons, length_dims, List.length_nil] at hlen
      omega
    | @cons _ k _ head tail =>
      have htail_dims : tail.dims = tail₀.dims := (List.cons.inj hdims).2
      have hk : k = k₀ := by
        rw [← tail.dimAt_zero, ← tail₀.dimAt_zero, dimAt_eq_getD, dimAt_eq_getD, htail_dims]
      subst hk
      obtain ⟨θ_h, hθ_h⟩ := AffineLayer.ofParams_surjective head
      obtain ⟨θ_t, hθ_t⟩ := ih tail htail_dims
      refine ⟨Fin.addCases θ_h θ_t, ?_⟩
      simp [hθ_h, hθ_t]

/-- If a layer dimension `c.dimAt l = 0` occurs at some `l < c.length`, then `c.realize a` is
constant on `Fin m → ℝ` because activations pass through the subsingleton `Fin 0 → ℝ`. -/
theorem realize_eq_of_dimAt_eq_zero {m n : ℕ} (c : ANNChain m n) (a : ℝ → ℝ)
    {l : ℕ} (hl : l < c.length) (hzero : c.dimAt l = 0) (x₁ x₂ : Fin m → ℝ) :
    c.realize a x₁ = c.realize a x₂ := by
  induction c generalizing l with
  | single L =>
    simp only [length_single] at hl
    obtain rfl : l = 0 := by omega
    simp only [dimAt_zero] at hzero
    subst hzero
    rw [Subsingleton.elim x₁ x₂]
  | @cons m k n head tail ih =>
    cases l with
    | zero =>
      simp only [dimAt_zero] at hzero
      subst hzero
      rw [Subsingleton.elim x₁ x₂]
    | succ l' =>
      simp only [length_cons] at hl
      simp only [dimAt_cons_succ] at hzero
      exact ih (by omega) hzero _ _

end ANNChain

/-! ### 2. Scalar ReLU Architecture Classes and Threshold Shattering API -/

/-- Class of scalar functions `(Fin z → ℝ) → ℝ` realized by feedforward ReLU neural networks
`Φ : ANN` with dimension tuple `Φ.dims = dims`, input dimension `z`, and output dimension `1`. -/
def reluArchClass (z : ℕ) (dims : List ℕ) : Set ((Fin z → ℝ) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
    Φ.dims = dims ∧ f = fun x ↦ Φ.realizeAt relu hin hout x 0}

lemma reluArchClass_def (z : ℕ) (dims : List ℕ) :
    reluArchClass z dims =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.dims = dims ∧ f = fun x ↦ Φ.realizeAt relu hin hout x 0} := rfl

@[simp, grind =]
theorem mem_reluArchClass_iff {z : ℕ} {dims : List ℕ} {f : (Fin z → ℝ) → ℝ} :
    f ∈ reluArchClass z dims ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.dims = dims ∧ f = fun x ↦ Φ.realizeAt relu hin hout x 0 := Iff.rfl

/-- Class of scalar functions `EuclideanSpace ℝ (Fin z) → ℝ` realized by feedforward ReLU neural
networks `Φ : ANN` with dimension tuple `Φ.dims = dims`, input dimension `z`, and output dimension
`1`. -/
def reluEuclidArchClass (z : ℕ) (dims : List ℕ) : Set (EuclideanSpace ℝ (Fin z) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
    Φ.dims = dims ∧ f = Φ.realizeEuclidScalar relu hin hout}

lemma reluEuclidArchClass_def (z : ℕ) (dims : List ℕ) :
    reluEuclidArchClass z dims =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.dims = dims ∧ f = Φ.realizeEuclidScalar relu hin hout} := rfl

@[simp, grind =]
theorem mem_reluEuclidArchClass_iff {z : ℕ} {dims : List ℕ}
    {f : EuclideanSpace ℝ (Fin z) → ℝ} :
    f ∈ reluEuclidArchClass z dims ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.dims = dims ∧ f = Φ.realizeEuclidScalar relu hin hout := Iff.rfl

/-- Given a reference network `Φ₀ : ANN` with `Φ₀.inDim = z` and `Φ₀.outDim = 1`, `reluArchClass z
Φ₀.dims` is precisely the image of `Fin Φ₀.chain.paramCount → ℝ` under `(Φ₀.chain.ofParams θ)`
realized with `relu` (transported along `hin₀` and `hout₀`). -/
theorem mem_reluArchClass_iff_exists_params {z : ℕ} (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) {f : (Fin z → ℝ) → ℝ} :
    f ∈ reluArchClass z Φ₀.dims ↔
      ∃ θ : Fin Φ₀.chain.paramCount → ℝ,
        f = fun x ↦ castVec hout₀.symm
          ((Φ₀.chain.ofParams θ).realize relu (castVec hin₀ x)) 0 := by
  rcases Φ₀ with ⟨m₀, n₀, c₀⟩
  dsimp only at hin₀ hout₀ ⊢
  subst hin₀; subst hout₀
  constructor
  · rintro ⟨⟨m, n, c⟩, hin, hout, hdims, rfl⟩
    dsimp only at hin hout hdims
    subst hin; subst hout
    obtain ⟨θ, rfl⟩ := c₀.exists_ofParams_eq_of_dims_eq c hdims
    exact ⟨θ, rfl⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨⟨m₀, 1, c₀.ofParams θ⟩, rfl, rfl, c₀.dims_ofParams θ, rfl⟩

/-- Finite set of strict threshold sign patterns `fun r ↦ decide (y r < f (x r))` realized on a
sample `x : Fin m → α` with thresholds `y : Fin m → ℝ` by functions `f ∈ ℱ`. -/
noncomputable def thresholdPatterns {α : Type*} (ℱ : Set (α → ℝ)) {m : ℕ}
    (x : Fin m → α) (y : Fin m → ℝ) : Finset (Fin m → Bool) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun γ : Fin m → Bool ↦ ∃ f ∈ ℱ, (fun r ↦ decide (y r < f (x r))) = γ

lemma thresholdPatterns_def {α : Type*} (ℱ : Set (α → ℝ)) {m : ℕ}
    (x : Fin m → α) (y : Fin m → ℝ) :
    let _ := Classical.propDecidable
    thresholdPatterns ℱ x y =
      Finset.univ.filter fun γ : Fin m → Bool ↦ ∃ f ∈ ℱ, (fun r ↦ decide (y r < f (x r))) = γ :=
  rfl

@[simp, grind =]
theorem mem_thresholdPatterns_iff {α : Type*} {ℱ : Set (α → ℝ)} {m : ℕ}
    {x : Fin m → α} {y : Fin m → ℝ} {γ : Fin m → Bool} :
    γ ∈ thresholdPatterns ℱ x y ↔ ∃ f ∈ ℱ, ∀ r : Fin m, decide (y r < f (x r)) = γ r := by
  let _ := Classical.propDecidable
  simp [thresholdPatterns_def, funext_iff]

theorem card_thresholdPatterns_le_two_pow {α : Type*} (ℱ : Set (α → ℝ)) {m : ℕ}
    (x : Fin m → α) (y : Fin m → ℝ) :
    (thresholdPatterns ℱ x y).card ≤ 2 ^ m := by
  classical
  exact (Finset.card_le_univ _).trans_eq (by simp)

/-- `ProbabilityTheory.PseudoShatters ℱ x y` holds iff `thresholdPatterns ℱ x y` equals the full
Boolean cube `Finset.univ` (equivalently has cardinality `2 ^ m`). -/
theorem pseudoShatters_iff_card_thresholdPatterns_eq {α : Type*} {ℱ : Set (α → ℝ)} {m : ℕ}
    {x : Fin m → α} {y : Fin m → ℝ} :
    ProbabilityTheory.PseudoShatters ℱ x y ↔ (thresholdPatterns ℱ x y).card = 2 ^ m := by
  classical
  have hmem : (∀ γ : Fin m → Bool, γ ∈ thresholdPatterns ℱ x y) ↔
      ProbabilityTheory.PseudoShatters ℱ x y := by
    rw [ProbabilityTheory.pseudoShatters_iff]
    refine forall_congr' fun γ ↦ ?_
    rw [mem_thresholdPatterns_iff]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
    cases hγ : γ r <;> simp
  rw [← hmem]
  constructor
  · intro hall
    have heq : thresholdPatterns ℱ x y = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hall
    simp [heq]
  · intro hcard γ
    have heq : thresholdPatterns ℱ x y = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard])
    simp [heq]

/-! ### 3. Layer-by-Layer Piecewise-Polynomial Parameter Partition -/

section LayerPartition

/-- Exact piecewise-linear threshold representation of `NeuralNetwork.relu`: for every `z : ℝ`
(including `z = 0`), `relu z = if decide (0 < z) then z else 0`. -/
private lemma relu_eq_ite_decide_pos (z : ℝ) :
    relu z = if decide (0 < z) then z else 0 := by
  by_cases h : 0 < z
  · simp [relu_def, h, le_of_lt h]
  · simp [relu_def, h, le_of_not_gt h]

private lemma totalDegree_sum_le {σ : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {d : ℕ} (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Affine pre-activation polynomial `(W *ᵥ Q_r + B)_u` in ambient parameter variables `Fin S`. -/
private noncomputable def affineLayerPoly {S m d_in d_out : ℕ}
    (vars : Fin (d_out * (d_in + 1)) → Fin S)
    (Q : Fin m → Fin d_in → MvPolynomial (Fin S) ℝ)
    (r : Fin m) (u : Fin d_out) : MvPolynomial (Fin S) ℝ :=
  (∑ j : Fin d_in, MvPolynomial.X (vars (finProdFinEquiv (u, j.castSucc))) * Q r j) +
    MvPolynomial.X (vars (finProdFinEquiv (u, Fin.last d_in)))

private lemma eval_affineLayerPoly {S m d_in d_out : ℕ}
    (vars : Fin (d_out * (d_in + 1)) → Fin S)
    (Q : Fin m → Fin d_in → MvPolynomial (Fin S) ℝ)
    (θ : Fin S → ℝ) (r : Fin m) (u : Fin d_out) :
    MvPolynomial.eval θ (affineLayerPoly vars Q r u) =
      (AffineLayer.ofParams (θ ∘ vars)).eval (fun j ↦ MvPolynomial.eval θ (Q r j)) u := by
  simp [affineLayerPoly, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, map_add, map_sum,
    map_mul]

private lemma totalDegree_affineLayerPoly_le {S m d_in d_out D : ℕ}
    (vars : Fin (d_out * (d_in + 1)) → Fin S)
    (Q : Fin m → Fin d_in → MvPolynomial (Fin S) ℝ)
    (hQ : ∀ r j, (Q r j).totalDegree ≤ D) (r : Fin m) (u : Fin d_out) :
    (affineLayerPoly vars Q r u).totalDegree ≤ D + 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine totalDegree_sum_le Finset.univ _ fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hX : (MvPolynomial.X (vars (finProdFinEquiv (u, j.castSucc))) :
        MvPolynomial (Fin S) ℝ).totalDegree ≤ 1 := by simp
    have hQr := hQ r j
    omega
  · have hX : (MvPolynomial.X (vars (finProdFinEquiv (u, Fin.last d_in))) :
        MvPolynomial (Fin S) ℝ).totalDegree ≤ 1 := by simp
    omega

/-- Forward inductive piecewise-polynomial representation along any `c₀ : ANNChain d_in d_out`:
if `Fin S → ℝ` is covered by `Fintype.card ι` regions on each of which the `m` input vectors have
polynomial coordinates of degree `≤ D`, then `Fin S → ℝ` can be refined into at most
`Fintype.card ι * ∏ l ∈ range (c₀.length - 1), (2 * m * c₀.dimAt (l + 1) * (D + l + 1) + 3) ^ S`
regions on each of which the network outputs `(c₀.ofParams (θ ∘ vars)).realize relu (...)` are
polynomials of total degree `≤ D + c₀.length`. -/
private theorem chain_piecewise_poly_partition {S m d_in d_out : ℕ}
    (c₀ : ANNChain d_in d_out) (vars : Fin c₀.paramCount → Fin S) (D : ℕ)
    {ι : Type} [Fintype ι] (R : ι → Set (Fin S → ℝ))
    (Q : ι → Fin m → Fin d_in → MvPolynomial (Fin S) ℝ)
    (hcov : ∀ θ : Fin S → ℝ, ∃ idx : ι, θ ∈ R idx)
    (hQ_deg : ∀ idx r j, (Q idx r j).totalDegree ≤ D) :
    ∃ (κ : Type) (_ : Fintype κ) (R' : κ → Set (Fin S → ℝ))
      (Q' : κ → Fin m → Fin d_out → MvPolynomial (Fin S) ℝ),
      Fintype.card κ ≤ Fintype.card ι *
        ∏ l ∈ Finset.range (c₀.length - 1),
          (2 * (m * c₀.dimAt (l + 1)) * (D + l + 1) + 3) ^ S ∧
      (∀ θ : Fin S → ℝ, ∃ k : κ, θ ∈ R' k) ∧
      (∀ k r u, (Q' k r u).totalDegree ≤ D + c₀.length) ∧
      (∀ k θ, θ ∈ R' k → ∃ idx : ι, θ ∈ R idx ∧ ∀ r u,
        (c₀.ofParams (θ ∘ vars)).realize relu (fun j ↦ MvPolynomial.eval θ (Q idx r j)) u =
          MvPolynomial.eval θ (Q' k r u)) := by
  classical
  induction c₀ generalizing D ι with
  | single L₀ =>
    refine ⟨ι, inferInstance, R, fun k r u ↦ affineLayerPoly vars (Q k) r u,
      by simp, hcov, ?_, ?_⟩
    · intro k r u
      simpa [ANNChain.length_single] using
        totalDegree_affineLayerPoly_le vars (Q k) (hQ_deg k) r u
    · intro k θ hθ
      exact ⟨k, hθ, fun r u ↦ (eval_affineLayerPoly vars (Q k) θ r u).symm⟩
  | @cons d_in k_hid d_out head₀ tail₀ ih =>
    let vars_h : Fin (k_hid * (d_in + 1)) → Fin S :=
      fun p ↦ vars (Fin.castAdd tail₀.paramCount p)
    let vars_t : Fin tail₀.paramCount → Fin S :=
      fun q ↦ vars (Fin.natAdd (k_hid * (d_in + 1)) q)
    let P_pre : ι → Fin (m * k_hid) → MvPolynomial (Fin S) ℝ :=
      fun idx ru ↦ affineLayerPoly vars_h (Q idx)
        (finProdFinEquiv.symm ru).1 (finProdFinEquiv.symm ru).2
    have hP_deg : ∀ idx ru, (P_pre idx ru).totalDegree ≤ D + 1 := fun idx ru ↦
      totalDegree_affineLayerPoly_le vars_h (Q idx) (hQ_deg idx) _ _
    let ι₁ : Type := Σ idx : ι, {γ // γ ∈ MvPolynomial.signPatterns (P_pre idx)}
    let R₁ : ι₁ → Set (Fin S → ℝ) := fun s ↦
      {θ ∈ R s.1 | (fun ru ↦ decide (0 < MvPolynomial.eval θ (P_pre s.1 ru))) = s.2.val}
    let Q₁ : ι₁ → Fin m → Fin k_hid → MvPolynomial (Fin S) ℝ := fun s r u ↦
      if s.2.val (finProdFinEquiv (r, u)) then P_pre s.1 (finProdFinEquiv (r, u)) else 0
    have hcov₁ : ∀ θ : Fin S → ℝ, ∃ s : ι₁, θ ∈ R₁ s := fun θ ↦ by
      obtain ⟨idx, hidx⟩ := hcov θ
      refine ⟨⟨idx, ⟨fun ru ↦ decide (0 < MvPolynomial.eval θ (P_pre idx ru)),
        MvPolynomial.mem_signPatterns_iff.mpr ⟨θ, fun _ ↦ rfl⟩⟩⟩, hidx, rfl⟩
    have hQ₁_deg : ∀ s r u, (Q₁ s r u).totalDegree ≤ D + 1 := fun s r u ↦ by
      dsimp only [Q₁]
      split_ifs
      · exact hP_deg s.1 (finProdFinEquiv (r, u))
      · simp
    have hcard₁ : Fintype.card ι₁ ≤
        Fintype.card ι * (2 * (m * k_hid) * (D + 1) + 3) ^ S := by
      rw [Fintype.card_sigma]
      calc ∑ idx : ι, Fintype.card {γ // γ ∈ MvPolynomial.signPatterns (P_pre idx)}
          ≤ ∑ _idx : ι, (2 * (m * k_hid) * (D + 1) + 3) ^ S :=
            Finset.sum_le_sum fun idx _ ↦ by
              rw [Fintype.card_coe]
              exact MvPolynomial.card_signPatterns_le_mul_pow (P_pre idx) (hP_deg idx)
        _ = Fintype.card ι * (2 * (m * k_hid) * (D + 1) + 3) ^ S := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    obtain ⟨κ, hκ_fin, R', Q', hκ_card, hcov', hQ'_deg, hreal⟩ :=
      ih vars_t (D + 1) R₁ Q₁ hcov₁ hQ₁_deg
    refine ⟨κ, hκ_fin, R', Q', ?_, hcov', ?_, ?_⟩
    · have hprod_eq :
          ∏ l ∈ Finset.range ((ANNChain.cons head₀ tail₀).length - 1),
            (2 * (m * (ANNChain.cons head₀ tail₀).dimAt (l + 1)) * (D + l + 1) + 3) ^ S =
          (2 * (m * k_hid) * (D + 1) + 3) ^ S *
            ∏ l ∈ Finset.range (tail₀.length - 1),
              (2 * (m * tail₀.dimAt (l + 1)) * (D + 1 + l + 1) + 3) ^ S := by
        have hlen_pos : 1 ≤ tail₀.length := tail₀.one_le_length
        conv_lhs =>
          rw [ANNChain.length_cons, Nat.add_sub_cancel,
            show tail₀.length = (tail₀.length - 1) + 1 by omega, Finset.prod_range_succ']
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        simp only [ANNChain.dimAt_cons_succ]
        congr 2; ring
      rw [hprod_eq, ← mul_assoc]
      exact hκ_card.trans (Nat.mul_le_mul_right _ hcard₁)
    · intro k r u
      simpa [ANNChain.length_cons, Nat.add_assoc, Nat.add_comm 1] using hQ'_deg k r u
    · intro k θ hθ
      obtain ⟨s, ⟨hθR, hθγ⟩, htail_eq⟩ := hreal k θ hθ
      refine ⟨s.1, hθR, fun r u ↦ ?_⟩
      have hhead_eq : multidimAct relu
          ((AffineLayer.ofParams (θ ∘ vars_h)).eval
            (fun j ↦ MvPolynomial.eval θ (Q s.1 r j))) =
          fun w ↦ MvPolynomial.eval θ (Q₁ s r w) := by
        ext w
        have hP_eq : P_pre s.1 (finProdFinEquiv (r, w)) = affineLayerPoly vars_h (Q s.1) r w := by
          dsimp only [P_pre]
          rw [Equiv.symm_apply_apply]
        have hev : (AffineLayer.ofParams (θ ∘ vars_h)).eval
            (fun j ↦ MvPolynomial.eval θ (Q s.1 r j)) w =
            MvPolynomial.eval θ (P_pre s.1 (finProdFinEquiv (r, w))) := by
          rw [hP_eq]
          exact (eval_affineLayerPoly vars_h (Q s.1) θ r w).symm
        have hγw : decide (0 < MvPolynomial.eval θ (P_pre s.1 (finProdFinEquiv (r, w)))) =
            s.2.val (finProdFinEquiv (r, w)) := congrFun hθγ (finProdFinEquiv (r, w))
        rw [multidimAct_apply, hev, relu_eq_ite_decide_pos, hγw]
        dsimp only [Q₁]
        split_ifs <;> simp
      change (tail₀.ofParams (θ ∘ vars_t)).realize relu
          (multidimAct relu ((AffineLayer.ofParams (θ ∘ vars_h)).eval
            (fun j ↦ MvPolynomial.eval θ (Q s.1 r j)))) u =
          MvPolynomial.eval θ (Q' k r u)
      rw [hhead_eq]
      exact htail_eq r u

end LayerPartition

/-! ### 4. Threshold-Pattern and Pseudo-Dimension Bounds (BHLM 2019, Theorem 6) -/

namespace ANN

/-- **Layer-by-Layer Threshold-Pattern Bound (Bartlett–Harvey–Liaw–Mehrabian 2019, Lemma 17)**:
for any reference scalar-output architecture `Φ₀ : ANN` (`Φ₀.inDim = z`, `Φ₀.outDim = 1`), depth
`L = Φ₀.length`, and parameter count `S = Φ₀.paramCount`, the number of strict threshold patterns
realized on `m` sample points `(x, y)` by `reluArchClass z Φ₀.dims` is at most
`(∏ l ∈ range (L - 1), (2 * (m * Φ₀.dimAt (l + 1)) * (l + 1) + 3) ^ S) * (2 * m * L + 3) ^ S`. -/
theorem card_thresholdPatterns_reluArchClass_le_prod {z m : ℕ} (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (x : Fin m → Fin z → ℝ) (y : Fin m → ℝ) :
    (thresholdPatterns (reluArchClass z Φ₀.dims) x y).card ≤
      (∏ l ∈ Finset.range (Φ₀.length - 1),
        (2 * (m * Φ₀.dimAt (l + 1)) * (l + 1) + 3) ^ Φ₀.paramCount) *
        (2 * m * Φ₀.length + 3) ^ Φ₀.paramCount := by
  classical
  rcases Φ₀ with ⟨m₀, n₀, c₀⟩
  let S := c₀.paramCount
  let Q₀ : Unit → Fin m → Fin m₀ → MvPolynomial (Fin S) ℝ :=
    fun _ r j ↦ MvPolynomial.C (castVec hin₀ (x r) j)
  obtain ⟨κ, hκ_fin, R', Q', hκ_card, hcov', hQ'_deg, hreal⟩ :=
    chain_piecewise_poly_partition c₀ id 0 (fun _ : Unit ↦ Set.univ) Q₀
      (fun θ ↦ ⟨(), Set.mem_univ θ⟩) (fun _ _ _ ↦ by simp [Q₀, MvPolynomial.totalDegree_C])
  let P_out : κ → Fin m → MvPolynomial (Fin S) ℝ :=
    fun k r ↦ Q' k r ((0 : Fin 1).cast hout₀.symm) + MvPolynomial.C (-y r)
  have hP_out_deg : ∀ k r, (P_out k r).totalDegree ≤ c₀.length := fun k r ↦ by
    dsimp only [P_out]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simpa using hQ'_deg k r ((0 : Fin 1).cast hout₀.symm)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  have hsub : thresholdPatterns (reluArchClass z (ANN.mk m₀ n₀ c₀).dims) x y ⊆
      (@Finset.univ κ hκ_fin).biUnion fun k ↦ MvPolynomial.signPatterns (P_out k) := by
    intro γ hγ
    obtain ⟨f, hf, hγf⟩ := mem_thresholdPatterns_iff.mp hγ
    obtain ⟨θ, rfl⟩ := (mem_reluArchClass_iff_exists_params ⟨m₀, n₀, c₀⟩ hin₀ hout₀).mp hf
    obtain ⟨k, hθk⟩ := hcov' θ
    obtain ⟨_, -, hout_eq⟩ := hreal k θ hθk
    refine Finset.mem_biUnion.mpr ⟨k, @Finset.mem_univ κ hκ_fin k,
      MvPolynomial.mem_signPatterns_iff.mpr ⟨θ, fun r ↦ ?_⟩⟩
    have hQ₀_ev : (fun j ↦ MvPolynomial.eval θ (Q₀ () r j)) = castVec hin₀ (x r) := by
      ext j; simp [Q₀]
    have hev : castVec hout₀.symm
        ((c₀.ofParams θ).realize relu (castVec hin₀ (x r))) 0 =
        MvPolynomial.eval θ (Q' k r ((0 : Fin 1).cast hout₀.symm)) := by
      rw [castVec_apply, ← hQ₀_ev]
      exact hout_eq r ((0 : Fin 1).cast hout₀.symm)
    rw [← hγf r]
    refine decide_eq_decide.mpr ?_
    dsimp only
    rw [hev]
    simp only [P_out, map_add, MvPolynomial.eval_C]
    constructor <;> intro h <;> linarith
  calc (thresholdPatterns (reluArchClass z (ANN.mk m₀ n₀ c₀).dims) x y).card
      ≤ ((@Finset.univ κ hκ_fin).biUnion fun k ↦ MvPolynomial.signPatterns (P_out k)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ @Finset.univ κ hκ_fin, (MvPolynomial.signPatterns (P_out k)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ @Finset.univ κ hκ_fin, (2 * m * c₀.length + 3) ^ S :=
        Finset.sum_le_sum fun k _ ↦
          MvPolynomial.card_signPatterns_le_mul_pow (P_out k) (hP_out_deg k)
    _ = (@Finset.univ κ hκ_fin).card * (2 * m * c₀.length + 3) ^ S := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = @Fintype.card κ hκ_fin * (2 * m * c₀.length + 3) ^ S := rfl
    _ ≤ (∏ l ∈ Finset.range ((ANN.mk m₀ n₀ c₀).length - 1),
          (2 * (m * (ANN.mk m₀ n₀ c₀).dimAt (l + 1)) * (l + 1) + 3) ^
            (ANN.mk m₀ n₀ c₀).paramCount) *
          (2 * m * (ANN.mk m₀ n₀ c₀).length + 3) ^ (ANN.mk m₀ n₀ c₀).paramCount := by
        simp only [ANN.length_mk, ANN.dimAt_mk, ANN.paramCount_mk]
        refine Nat.mul_le_mul_right _ ?_
        simpa [S] using hκ_card

/-- Under `Φ₀.HasPosDims` and `1 ≤ m`, every layer width `Φ₀.dimAt l` and depth `L = Φ₀.length`
are bounded by `S = Φ₀.paramCount`, collapsing the product in
`card_thresholdPatterns_reluArchClass_le_prod` to `(5 * m * S ^ 2) ^ (S * L)`. -/
theorem card_thresholdPatterns_reluArchClass_le_pow {z m : ℕ} (hm : 1 ≤ m) (Φ₀ : ANN)
    (hpos : Φ₀.HasPosDims) (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1)
    (x : Fin m → Fin z → ℝ) (y : Fin m → ℝ) :
    (thresholdPatterns (reluArchClass z Φ₀.dims) x y).card ≤
      (5 * m * Φ₀.paramCount ^ 2) ^ (Φ₀.paramCount * Φ₀.length) := by
  let S := Φ₀.paramCount
  let L := Φ₀.length
  have hL_pos : 1 ≤ L := Φ₀.one_le_length
  have hdim_pos : ∀ k ≤ L, 1 ≤ Φ₀.dimAt k := fun k hk ↦ (Φ₀.hasPosDims_iff.mp hpos) k hk
  have hS_sum : S = ∑ k ∈ Finset.range L, Φ₀.dimAt (k + 1) * (Φ₀.dimAt k + 1) :=
    Φ₀.paramCount_eq_sum_dimAt
  have htwo_L_le_S : 2 * L ≤ S := by
    have hterm : ∀ k ∈ Finset.range L, 2 ≤ Φ₀.dimAt (k + 1) * (Φ₀.dimAt k + 1) := fun k hk ↦ by
      have hk_lt : k < L := Finset.mem_range.mp hk
      have h1 := hdim_pos (k + 1) (by omega)
      have h0 := hdim_pos k (by omega)
      nlinarith
    calc 2 * L = ∑ _k ∈ Finset.range L, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ k ∈ Finset.range L, Φ₀.dimAt (k + 1) * (Φ₀.dimAt k + 1) := Finset.sum_le_sum hterm
      _ = S := hS_sum.symm
  have hL_le_S : L ≤ S := by omega
  have hS_pos : 1 ≤ S := by omega
  have hdim_le_S : ∀ l ∈ Finset.range (L - 1), Φ₀.dimAt (l + 1) ≤ S := fun l hl ↦ by
    have hl_lt : l < L := by rw [Finset.mem_range] at hl; omega
    have hmem : l ∈ Finset.range L := Finset.mem_range.mpr hl_lt
    have h0 := hdim_pos l (by omega)
    calc Φ₀.dimAt (l + 1) ≤ Φ₀.dimAt (l + 1) * (Φ₀.dimAt l + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ ∑ k ∈ Finset.range L, Φ₀.dimAt (k + 1) * (Φ₀.dimAt k + 1) :=
          Finset.single_le_sum (f := fun k ↦ Φ₀.dimAt (k + 1) * (Φ₀.dimAt k + 1))
            (fun _ _ ↦ Nat.zero_le _) hmem
      _ = S := hS_sum.symm
  have hmS2_pos : 1 ≤ m * S ^ 2 := Nat.mul_pos hm (pow_pos hS_pos 2)
  have hfac_hid : ∀ l ∈ Finset.range (L - 1),
      (2 * (m * Φ₀.dimAt (l + 1)) * (l + 1) + 3) ^ S ≤ (5 * m * S ^ 2) ^ S := fun l hl ↦ by
    refine Nat.pow_le_pow_left ?_ S
    have hd_le : Φ₀.dimAt (l + 1) ≤ S := hdim_le_S l hl
    have hl1_le : l + 1 ≤ S := by rw [Finset.mem_range] at hl; omega
    have hprod_le : (m * Φ₀.dimAt (l + 1)) * (l + 1) ≤ m * S ^ 2 := by
      calc (m * Φ₀.dimAt (l + 1)) * (l + 1) = m * (Φ₀.dimAt (l + 1) * (l + 1)) := by ring
        _ ≤ m * (S * S) := Nat.mul_le_mul_left m (Nat.mul_le_mul hd_le hl1_le)
        _ = m * S ^ 2 := by ring
    linarith
  have hfac_out : (2 * m * L + 3) ^ S ≤ (5 * m * S ^ 2) ^ S := by
    refine Nat.pow_le_pow_left ?_ S
    have hL_S2 : L ≤ S ^ 2 := by nlinarith
    have hmL : m * L ≤ m * S ^ 2 := Nat.mul_le_mul_left m hL_S2
    linarith
  calc (thresholdPatterns (reluArchClass z Φ₀.dims) x y).card
      ≤ (∏ l ∈ Finset.range (L - 1),
          (2 * (m * Φ₀.dimAt (l + 1)) * (l + 1) + 3) ^ S) * (2 * m * L + 3) ^ S :=
        card_thresholdPatterns_reluArchClass_le_prod Φ₀ hin₀ hout₀ x y
    _ ≤ (((5 * m * S ^ 2) ^ S) ^ (Finset.range (L - 1)).card) * (5 * m * S ^ 2) ^ S :=
        Nat.mul_le_mul (Finset.prod_le_pow_card _ _ _ hfac_hid) hfac_out
    _ = ((5 * m * S ^ 2) ^ S) ^ (L - 1) * (5 * m * S ^ 2) ^ S := by simp
    _ = ((5 * m * S ^ 2) ^ S) ^ ((L - 1) + 1) := (pow_succ ((5 * m * S ^ 2) ^ S) (L - 1)).symm
    _ = (5 * m * S ^ 2) ^ (S * L) := by
        rw [Nat.sub_add_cancel hL_pos, ← pow_mul]

/-- A class of constant real-valued functions cannot pseudo-shatter `2` or more points. -/
private lemma le_one_of_pseudoShatters_const {α : Type*} {ℱ : Set (α → ℝ)}
    (hconst : ∀ f ∈ ℱ, ∀ a₁ a₂ : α, f a₁ = f a₂)
    {m : ℕ} {x : Fin m → α} {y : Fin m → ℝ} (hshat : ProbabilityTheory.PseudoShatters ℱ x y) :
    m ≤ 1 := by
  by_contra! hm
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    simp [i₀, i₁] at hval
  rcases le_total (y i₀) (y i₁) with hy | hy
  · obtain ⟨f, hf, hγ⟩ := hshat (fun r ↦ decide (r = i₁))
    have h0 : f (x i₀) ≤ y i₀ := le_of_not_gt ((hγ i₀).not.mpr (by simp [hne]))
    have h1 : y i₁ < f (x i₁) := (hγ i₁).mpr (by simp)
    rw [hconst f hf (x i₁) (x i₀)] at h1
    linarith
  · obtain ⟨f, hf, hγ⟩ := hshat (fun r ↦ decide (r = i₀))
    have h0 : y i₀ < f (x i₀) := (hγ i₀).mpr (by simp)
    have h1 : f (x i₁) ≤ y i₁ := le_of_not_gt ((hγ i₁).not.mpr (by simp [hne.symm]))
    rw [hconst f hf (x i₀) (x i₁)] at h0
    linarith

/-- **Bartlett–Harvey–Liaw–Mehrabian (2019), Theorem 6** (coordinate input space `Fin z → ℝ`):
for every scalar-output architecture `Φ₀ : ANN` (`Φ₀.inDim = z`, `Φ₀.outDim = 1`) with parameter
count `S = Φ₀.paramCount ≥ 2` and depth `L = Φ₀.length`, if `reluArchClass z Φ₀.dims`
pseudo-shatters `m` points `(x, y)`, then
`(m : ℝ) ≤ 24 * (S : ℝ) * (L : ℝ) * Real.log (S : ℝ)`. -/
theorem pseudoShatters_reluArchClass_le {z m : ℕ} (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) (hS : 2 ≤ Φ₀.paramCount)
    {x : Fin m → Fin z → ℝ} {y : Fin m → ℝ}
    (hshat : ProbabilityTheory.PseudoShatters (reluArchClass z Φ₀.dims) x y) :
    (m : ℝ) ≤ 24 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) * Real.log (Φ₀.paramCount : ℝ) := by
  let S := Φ₀.paramCount
  let L := Φ₀.length
  have hL_ge : 1 ≤ L := Φ₀.one_le_length
  have hS_real : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hL_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogS : (2 / 3 : ℝ) < Real.log (S : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hS_real)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero]
    positivity
  by_cases hpos : Φ₀.HasPosDims
  · have htwo_L_le_S : 2 * L ≤ S := by
      have hdim_pos : ∀ k ≤ L, 1 ≤ Φ₀.dimAt k := fun k hk ↦ (Φ₀.hasPosDims_iff.mp hpos) k hk
      calc 2 * L = ∑ _k ∈ Finset.range L, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ k ∈ Finset.range L, Φ₀.dimAt (k + 1) * (Φ₀.dimAt k + 1) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk_lt := Finset.mem_range.mp hk
            have := hdim_pos (k + 1) (by omega)
            have := hdim_pos k (by omega)
            nlinarith
        _ = S := Φ₀.paramCount_eq_sum_dimAt.symm
    have hL_le_S : (L : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show L ≤ S by omega)
    have hcard_eq : (thresholdPatterns (reluArchClass z Φ₀.dims) x y).card = 2 ^ m :=
      pseudoShatters_iff_card_thresholdPatterns_eq.mp hshat
    have hpow_nat : 2 ^ m ≤ (5 * m * S ^ 2) ^ (S * L) :=
      hcard_eq ▸ card_thresholdPatterns_reluArchClass_le_pow hm_pos Φ₀ hpos hin₀ hout₀ x y
    have hpow_real : (2 : ℝ) ^ m ≤ ((5 : ℝ) * (m : ℝ) * (S : ℝ) ^ 2) ^ (S * L) := by
      exact_mod_cast hpow_nat
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hlog_ineq : (m : ℝ) * Real.log 2 ≤
        (S : ℝ) * (L : ℝ) * Real.log ((5 : ℝ) * (m : ℝ) * (S : ℝ) ^ 2) := by
      have h := Real.log_le_log (by positivity) hpow_real
      simpa [Real.log_pow, Nat.cast_mul, mul_assoc] using h
    let A : ℝ := (S : ℝ) * (L : ℝ) / Real.log 2
    let B : ℝ := 5 * (S : ℝ) ^ 2
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    have hm_le_AB : (m : ℝ) ≤ A * Real.log (B * (m : ℝ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      have heq : B * (m : ℝ) = (5 : ℝ) * (m : ℝ) * (S : ℝ) ^ 2 := by dsimp [B]; ring
      simpa [heq, mul_assoc] using hlog_ineq
    have hlog_split : Real.log (B * (m : ℝ)) ≤
        Real.log (2 * A * B) + (m : ℝ) / (2 * A) - 1 := by
      have hprod : B * (m : ℝ) = (2 * A * B) * ((m : ℝ) / (2 * A)) := by
        field_simp [hA_pos.ne']
      rw [hprod, Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / (2 * A) by positivity)]
    have hm_le_twoA : (m : ℝ) ≤ 2 * A * Real.log (2 * A * B) := by
      have h1 : (m : ℝ) ≤ A * (Real.log (2 * A * B) + (m : ℝ) / (2 * A) - 1) :=
        hm_le_AB.trans (mul_le_mul_of_nonneg_left hlog_split hA_pos.le)
      have h2 : A * (Real.log (2 * A * B) + (m : ℝ) / (2 * A) - 1) =
          A * Real.log (2 * A * B) + (m : ℝ) / 2 - A := by
        field_simp [hA_pos.ne']
      linarith
    have htwo_div_log2 : 2 / Real.log 2 < 3 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hSL_nonneg : 0 ≤ (S : ℝ) * (L : ℝ) := by positivity
    have htwoA_le : 2 * A ≤ 3 * (S : ℝ) * (L : ℝ) := by
      calc 2 * A = (2 / Real.log 2) * ((S : ℝ) * (L : ℝ)) := by dsimp [A]; ring
        _ ≤ 3 * ((S : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right htwo_div_log2.le hSL_nonneg
        _ = 3 * (S : ℝ) * (L : ℝ) := by ring
    have htwoAB_le_S8 : 2 * A * B ≤ (S : ℝ) ^ 8 := by
      have h1 : 2 * A * B ≤ 3 * (S : ℝ) * (L : ℝ) * (5 * (S : ℝ) ^ 2) := by
        dsimp only [B]
        exact mul_le_mul_of_nonneg_right htwoA_le (by positivity)
      have h2 : 3 * (S : ℝ) * (L : ℝ) * (5 * (S : ℝ) ^ 2) ≤ 15 * (S : ℝ) ^ 4 := by
        have : (L : ℝ) * (S : ℝ) ^ 3 ≤ (S : ℝ) * (S : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hL_le_S (by positivity)
        nlinarith
      have h3 : (16 : ℝ) ≤ (S : ℝ) ^ 4 := by
        have : (2 : ℝ) ^ 4 ≤ (S : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hS_real 4
        norm_num at this; exact this
      have h4 : 15 * (S : ℝ) ^ 4 ≤ (S : ℝ) ^ 8 := by
        have hpos4 : 0 ≤ (S : ℝ) ^ 4 := by positivity
        nlinarith
      linarith
    have hlog_twoAB : Real.log (2 * A * B) ≤ 8 * Real.log (S : ℝ) := by
      calc Real.log (2 * A * B) ≤ Real.log ((S : ℝ) ^ 8) :=
            Real.log_le_log (by positivity) htwoAB_le_S8
        _ = 8 * Real.log (S : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_twoAB_nonneg : 0 ≤ Real.log (2 * A * B) := by
      refine Real.log_nonneg ?_
      have hA_ge : 1 ≤ 2 * A := by
        have hSL_ge : 2 ≤ (S : ℝ) * (L : ℝ) := by nlinarith
        have hlog2_le : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        rw [show 2 * A = 2 * ((S : ℝ) * (L : ℝ)) / Real.log 2 by dsimp [A]; ring]
        rw [le_div_iff₀ (by linarith)]
        linarith
      have hB_ge : 20 ≤ B := by dsimp [B]; nlinarith
      nlinarith
    calc (m : ℝ) ≤ (2 * A) * Real.log (2 * A * B) := hm_le_twoA
      _ ≤ (3 * (S : ℝ) * (L : ℝ)) * (8 * Real.log (S : ℝ)) :=
        mul_le_mul htwoA_le hlog_twoAB hlog_twoAB_nonneg (by positivity)
      _ = 24 * (S : ℝ) * (L : ℝ) * Real.log (S : ℝ) := by ring
  · obtain ⟨l, hl_le, hdim0⟩ : ∃ l ≤ L, Φ₀.dimAt l = 0 := by
      rw [Φ₀.hasPosDims_iff] at hpos
      push Not at hpos
      obtain ⟨l, hl, hle0⟩ := hpos
      exact ⟨l, hl, Nat.eq_zero_of_le_zero hle0⟩
    have hl_lt : l < L := by
      refine lt_of_le_of_ne hl_le ?_
      rintro rfl
      have hlen_dim : Φ₀.dimAt L = 1 := by
        dsimp only [L]
        rw [Φ₀.dimAt_length, hout₀]
      omega
    have hm_le_one : m ≤ 1 := by
      refine le_one_of_pseudoShatters_const (fun f hf x₁ x₂ ↦ ?_) hshat
      obtain ⟨θ, rfl⟩ := (mem_reluArchClass_iff_exists_params Φ₀ hin₀ hout₀).mp hf
      have hdim_θ : (Φ₀.chain.ofParams θ).dimAt l = 0 := by
        rw [ANNChain.dimAt_eq_getD, ANNChain.dims_ofParams, ← ANNChain.dimAt_eq_getD]
        exact hdim0
      have hl_θ : l < (Φ₀.chain.ofParams θ).length := by
        rw [ANNChain.length_ofParams]
        exact hl_lt
      have hreq := (Φ₀.chain.ofParams θ).realize_eq_of_dimAt_eq_zero relu hl_θ hdim_θ
        (castVec hin₀ x₁) (castVec hin₀ x₂)
      exact congrArg (fun v ↦ castVec hout₀.symm v 0) hreq
    have hm1_real : (m : ℝ) ≤ 1 := by exact_mod_cast hm_le_one
    have hSL_ge : (2 : ℝ) ≤ (S : ℝ) * (L : ℝ) := by nlinarith
    have hprod_ge : (1 : ℝ) ≤ 24 * (S : ℝ) * (L : ℝ) * Real.log (S : ℝ) := by
      have : (2 : ℝ) * (2 / 3 : ℝ) ≤ ((S : ℝ) * (L : ℝ)) * Real.log (S : ℝ) :=
        mul_le_mul hSL_ge hlogS.le (by norm_num) (by positivity)
      linarith
    exact hm1_real.trans hprod_ge

/-- Euclidean-space version of `pseudoShatters_reluArchClass_le`: pseudo-shattering `m` points in
`EuclideanSpace ℝ (Fin z)` by `reluEuclidArchClass z Φ₀.dims` (with `2 ≤ Φ₀.paramCount`) implies
`(m : ℝ) ≤ 24 * Φ₀.paramCount * Φ₀.length * Real.log Φ₀.paramCount`. -/
theorem pseudoShatters_reluEuclidArchClass_le {z m : ℕ} (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) (hS : 2 ≤ Φ₀.paramCount)
    {x : Fin m → EuclideanSpace ℝ (Fin z)} {y : Fin m → ℝ}
    (hshat : ProbabilityTheory.PseudoShatters (reluEuclidArchClass z Φ₀.dims) x y) :
    (m : ℝ) ≤ 24 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) * Real.log (Φ₀.paramCount : ℝ) := by
  refine pseudoShatters_reluArchClass_le Φ₀ hin₀ hout₀ hS (x := fun r ↦ (x r).ofLp) (y := y)
    fun γ ↦ ?_
  obtain ⟨f, ⟨Φ, hin, hout, hdims, rfl⟩, hγ⟩ := hshat γ
  exact ⟨fun u ↦ Φ.realizeAt relu hin hout u 0, ⟨Φ, hin, hout, hdims, rfl⟩, hγ⟩

/-- Explicit `ProbabilityTheory.HasPseudoDimLe` corollary of
**Bartlett–Harvey–Liaw–Mehrabian (2019), Theorem 6** for `reluArchClass z Φ₀.dims`. -/
theorem hasPseudoDimLe_reluArchClass {z : ℕ} (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) (hS : 2 ≤ Φ₀.paramCount) :
    ProbabilityTheory.HasPseudoDimLe (reluArchClass z Φ₀.dims)
      ⌊24 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) * Real.log (Φ₀.paramCount : ℝ)⌋₊ := by
  rw [ProbabilityTheory.hasPseudoDimLe_iff]
  intro x y hshat
  exact Nat.not_succ_le_self _
    (Nat.le_floor (pseudoShatters_reluArchClass_le Φ₀ hin₀ hout₀ hS hshat))

/-- Explicit `ProbabilityTheory.HasPseudoDimLe` corollary of
**Bartlett–Harvey–Liaw–Mehrabian (2019), Theorem 6** for `reluEuclidArchClass z Φ₀.dims` on
`EuclideanSpace ℝ (Fin z)`. -/
theorem hasPseudoDimLe_reluEuclidArchClass {z : ℕ} (Φ₀ : ANN)
    (hin₀ : Φ₀.inDim = z) (hout₀ : Φ₀.outDim = 1) (hS : 2 ≤ Φ₀.paramCount) :
    ProbabilityTheory.HasPseudoDimLe (reluEuclidArchClass z Φ₀.dims)
      ⌊24 * (Φ₀.paramCount : ℝ) * (Φ₀.length : ℝ) * Real.log (Φ₀.paramCount : ℝ)⌋₊ := by
  rw [ProbabilityTheory.hasPseudoDimLe_iff]
  intro x y hshat
  exact Nat.not_succ_le_self _
    (Nat.le_floor (pseudoShatters_reluEuclidArchClass_le Φ₀ hin₀ hout₀ hS hshat))

end ANN

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: the 1D single-layer affine architecture `reluArchClass 1 [1, 1]`
(`paramCount = 2`, `length = 1`) pseudo-shatters `m = 2` distinct points `0` and `1` with zero
thresholds. -/
theorem exists_pseudoShatters_reluArchClass_two :
    ∃ (x : Fin 2 → Fin 1 → ℝ) (y : Fin 2 → ℝ),
      ProbabilityTheory.PseudoShatters (reluArchClass 1 [1, 1]) x y := by
  refine ⟨fun r _ ↦ if r = 0 then 0 else 1, fun _ ↦ 0, fun γ ↦ ?_⟩
  let b : ℝ := if γ 0 then 1 else -1
  let w : ℝ := (if γ 1 then 1 else -1) - b
  let L : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ w, fun _ ↦ b⟩
  refine ⟨fun u ↦ (ANN.single L).realizeAt relu (m := 1) (n := 1) rfl rfl u 0,
    ⟨ANN.single L, rfl, rfl, rfl, rfl⟩, fun r ↦ ?_⟩
  fin_cases r
  · have hev : (ANN.single L).realizeAt relu (m := 1) (n := 1) rfl rfl (fun _ ↦ (0 : ℝ)) 0 = b := by
      change L.eval (fun _ ↦ (0 : ℝ)) 0 = b
      simp [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, L]
    simp only [Fin.zero_eta, ↓reduceIte, hev]
    cases h0 : γ 0 <;> simp [b, h0]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hev : (ANN.single L).realizeAt relu (m := 1) (n := 1) rfl rfl (fun _ ↦ (1 : ℝ)) 0 =
        w + b := by
      change L.eval (fun _ ↦ (1 : ℝ)) 0 = w + b
      simp [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, L]
    simp only [Fin.mk_one, h10, ↓reduceIte, hev]
    cases h1 : γ 1 <;> simp [w, b, h1]

/-- Negative witness: `reluArchClass 1 [1, 1]` (affine functions `x ↦ w x + b` on `ℝ`) cannot
pseudo-shatter `3` collinear points `0 < 1 < 2` with zero thresholds. -/
theorem not_pseudoShatters_reluArchClass_one_one_three :
    ¬ ProbabilityTheory.PseudoShatters (reluArchClass 1 [1, 1])
      (fun r : Fin 3 ↦ fun _ : Fin 1 ↦ (r : ℝ)) (fun _ : Fin 3 ↦ 0) := by
  intro hshat
  let γ : Fin 3 → Bool := ![true, false, true]
  obtain ⟨f, ⟨⟨m, n, c⟩, hin, hout, hdims, rfl⟩, hγ⟩ := hshat γ
  dsimp only at hin hout hdims
  subst hin; subst hout
  cases c with
  | single L =>
    have h0 : 0 < L.weight 0 0 * 0 + L.bias 0 := by
      simpa [ANN.realizeAt_apply, ANN.realize_mk, ANNChain.realize_single, AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct, γ] using (hγ 0).mpr rfl
    have h1 : L.weight 0 0 * 1 + L.bias 0 ≤ 0 := by
      have := (hγ 1).not.mpr (by decide : γ 1 ≠ true)
      simpa [ANN.realizeAt_apply, ANN.realize_mk, ANNChain.realize_single, AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct, not_lt] using this
    have h2 : 0 < L.weight 0 0 * 2 + L.bias 0 := by
      simpa [ANN.realizeAt_apply, ANN.realize_mk, ANNChain.realize_single, AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct, γ] using (hγ 2).mpr rfl
    linarith
  | cons _ tail =>
    have hlen := congrArg List.length hdims
    have := tail.one_le_length
    simp only [ANN.dims_mk, ANNChain.dims_cons, List.length_cons, ANNChain.length_dims] at hlen
    norm_num at hlen
    omega

end NeuralNetwork

end
