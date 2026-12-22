module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import PaperLib.NumericalAnalysis.NeuralNetwork.TanhApproximation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.Set.Card

/-!
# Sparse Feedforward ReLU Classes and Simplicial Partitions of Unity

This module develops quantitative sparsity and parameter-magnitude invariants for feedforward
artificial neural networks (`NeuralNetwork.ANN`), introduces the quantitative feedforward ReLU
network class `NeuralNetwork.InReluClass` (`\mathcal{F}_{\mathrm{NN}}`), and proves the exact
Freudenthal–Kuhn simplicial ReLU hat partition-of-unity identity on unit cubes and Cartesian grids
under standard Lean axioms.

## Main declarations

- **Layer and network sparsity / entry bounds (`namespace NeuralNetwork`)**:
  `AffineLayer.nonzeroCount`, `AffineLayer.nonzeroCount_eq_nonzeroParamCount`,
  `AffineLayer.maxAbsEntry`, `AffineLayer.nonzeroCount_le_paramCount`,
  `AffineLayer.nonzeroCount_le_three_mul`, `AffineLayer.maxAbsEntry_le_iff`,
  `ANNChain.maxAbsParam`, `ANN.maxAbsParam`,
  `ANN.zero_le_maxAbsParam`, `ANN.maxAbsParam_le_iff`,
  `InScalarReluClass`, `InReluClass`.
- **Hypercubes, uniform cell-center grids, and simplicial hat partition of unity**:
  `hypercube`, `uniformGridCoord`, `gridIndexEquiv`, `uniformGridPoint`,
  `simplicialHat`, `simplicialHat_nonneg`, `simplicialHat_le_one`,
  `simplicialHat_eq_zero_of_one_le_abs`, `sum_simplicialHat_unitCube`, `sum_simplicialHat_grid`.

## References

* Adrien Weihs, Jingmin Sun, Zecheng Zhang, Hayden Schaeffer, *A Deep Learning Framework for
  Multi-Operator Learning: Architectures and Approximation Theory*, arXiv:2510.25379 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

open MeasureTheory

/-! ### Layer and Network Sparsity and Maximum Entry Bounds -/

namespace AffineLayer

/-- Number of nonzero scalar entries `‖W‖₀ + ‖b‖₀` in an `AffineLayer m n`. -/
noncomputable def nonzeroCount {m n : ℕ} (L : AffineLayer m n) : ℕ :=
  Set.ncard {ij : Fin n × Fin m | L.weight ij.1 ij.2 ≠ 0} +
    Set.ncard {i : Fin n | L.bias i ≠ 0}

lemma nonzeroCount_def {m n : ℕ} (L : AffineLayer m n) :
    L.nonzeroCount =
      Set.ncard {ij : Fin n × Fin m | L.weight ij.1 ij.2 ≠ 0} +
        Set.ncard {i : Fin n | L.bias i ≠ 0} := by rfl

private lemma ncard_ne_zero_eq_sum_nzInd {α : Type*} [Fintype α] (f : α → ℝ) :
    Set.ncard {a : α | f a ≠ 0} = ∑ a : α, nzInd (f a) := by
  classical
  have hcard : Set.ncard {a : α | f a ≠ 0} = (Finset.univ.filter fun a ↦ f a ≠ 0).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext a; simp
  rw [hcard, Finset.card_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : f a = 0
  · simp [ha]
  · simp [ha, nzInd_of_ne_zero ha]

/-- Equivalence between `Set.ncard`-based `AffineLayer.nonzeroCount` and indicator-sum
`AffineLayer.nonzeroParamCount`. -/
theorem nonzeroCount_eq_nonzeroParamCount {m n : ℕ} (L : AffineLayer m n) :
    L.nonzeroCount = L.nonzeroParamCount := by
  rw [nonzeroCount_def, nonzeroParamCount_def, nnzWeight_def, nnzBias_def,
    ncard_ne_zero_eq_sum_nzInd, ncard_ne_zero_eq_sum_nzInd, Fintype.sum_prod_type]

/-- Maximum absolute weight or bias entry `max(0, ‖W‖_{∞,∞}, ‖b‖_∞)` of an `AffineLayer m n`. -/
noncomputable def maxAbsEntry {m n : ℕ} (L : AffineLayer m n) : ℝ :=
  max (Finset.univ.fold max 0 fun ij : Fin n × Fin m ↦ |L.weight ij.1 ij.2|)
    (Finset.univ.fold max 0 fun i : Fin n ↦ |L.bias i|)

lemma maxAbsEntry_def {m n : ℕ} (L : AffineLayer m n) :
    L.maxAbsEntry =
      max (Finset.univ.fold max 0 fun ij : Fin n × Fin m ↦ |L.weight ij.1 ij.2|)
        (Finset.univ.fold max 0 fun i : Fin n ↦ |L.bias i|) := by rfl

/-- The sparse parameter count of an affine layer never exceeds its dense `paramCount`. -/
theorem nonzeroCount_le_paramCount {m n : ℕ} (L : AffineLayer m n) :
    L.nonzeroCount ≤ L.paramCount := by
  rw [nonzeroCount_def, paramCount_eq]
  have hw : Set.ncard {ij : Fin n × Fin m | L.weight ij.1 ij.2 ≠ 0} ≤ n * m := by
    calc Set.ncard {ij : Fin n × Fin m | L.weight ij.1 ij.2 ≠ 0}
        ≤ Set.ncard (Set.univ : Set (Fin n × Fin m)) := Set.ncard_le_ncard (Set.subset_univ _)
      _ = n * m := by simp [Set.ncard_univ]
  have hb : Set.ncard {i : Fin n | L.bias i ≠ 0} ≤ n := by
    calc Set.ncard {i : Fin n | L.bias i ≠ 0}
        ≤ Set.ncard (Set.univ : Set (Fin n)) := Set.ncard_le_ncard (Set.subset_univ _)
      _ = n := by simp [Set.ncard_univ]
  calc Set.ncard {ij : Fin n × Fin m | L.weight ij.1 ij.2 ≠ 0} +
        Set.ncard {i : Fin n | L.bias i ≠ 0}
      ≤ n * m + n := add_le_add hw hb
    _ = n * (m + 1) := by ring

/-- Any affine layer `ℝ^m → ℝ^n` (`0 < m`) with at most two nonzero weight columns per row has at
most `3 * n` nonzero scalar parameters. -/
theorem nonzeroCount_le_three_mul {m n : ℕ} (hm : 0 < m) (L : AffineLayer m n)
    (hrow : ∀ i : Fin n, ∃ j₁ j₂ : Fin m, ∀ j : Fin m, j ≠ j₁ → j ≠ j₂ → L.weight i j = 0) :
    L.nonzeroCount ≤ 3 * n := by
  classical
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  choose j₁ hrest using hrow
  choose j₂ hzero using hrest
  let φ : Fin n ⊕ Fin n → Fin n × Fin m :=
    Sum.elim (fun i ↦ (i, j₁ i)) (fun i ↦ (i, j₂ i))
  have hsub : {ij : Fin n × Fin m | L.weight ij.1 ij.2 ≠ 0} ⊆ Set.range φ := by
    rintro ⟨i, j⟩ hij
    by_cases h1 : j = j₁ i
    · exact ⟨Sum.inl i, by simp [φ, h1]⟩
    · by_cases h2 : j = j₂ i
      · exact ⟨Sum.inr i, by simp [φ, h2]⟩
      · exact (hij (hzero i j h1 h2)).elim
  have hw : Set.ncard {ij : Fin n × Fin m | L.weight ij.1 ij.2 ≠ 0} ≤ 2 * n := by
    calc Set.ncard {ij : Fin n × Fin m | L.weight ij.1 ij.2 ≠ 0}
        ≤ Set.ncard (Set.range φ) := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Set.ncard (φ '' Set.univ) := by rw [Set.image_univ]
      _ ≤ Set.ncard (Set.univ : Set (Fin n ⊕ Fin n)) := Set.ncard_image_le (Set.toFinite _)
      _ = 2 * n := by simp [Set.ncard_univ, two_mul]
  have hb : Set.ncard {i : Fin n | L.bias i ≠ 0} ≤ n := by
    calc Set.ncard {i : Fin n | L.bias i ≠ 0}
        ≤ Set.ncard (Set.univ : Set (Fin n)) := Set.ncard_le_ncard (Set.subset_univ _)
      _ = n := by simp [Set.ncard_univ]
  rw [nonzeroCount_def]
  omega

/-- Characterization of `L.maxAbsEntry ≤ κ` in terms of entrywise weight and bias bounds. -/
theorem maxAbsEntry_le_iff {m n : ℕ} (L : AffineLayer m n) (κ : ℝ) :
    L.maxAbsEntry ≤ κ ↔
      0 ≤ κ ∧ (∀ (i : Fin n) (j : Fin m), |L.weight i j| ≤ κ) ∧ ∀ i : Fin n, |L.bias i| ≤ κ := by
  rw [maxAbsEntry_def, max_le_iff, Finset.fold_max_le, Finset.fold_max_le]
  constructor
  · rintro ⟨⟨h0, hw⟩, _, hb⟩
    exact ⟨h0, fun i j ↦ hw (i, j) (Finset.mem_univ _), fun i ↦ hb i (Finset.mem_univ _)⟩
  · rintro ⟨h0, hw, hb⟩
    exact ⟨⟨h0, fun ij _ ↦ hw ij.1 ij.2⟩, h0, fun i _ ↦ hb i⟩

lemma zero_le_maxAbsEntry {m n : ℕ} (L : AffineLayer m n) : 0 ≤ L.maxAbsEntry :=
  ((L.maxAbsEntry_le_iff L.maxAbsEntry).mp le_rfl).1

end AffineLayer

namespace ANNChain

/-- Maximum absolute weight or bias entry across all affine layers of an `ANNChain`. -/
noncomputable def maxAbsParam : {m n : ℕ} → ANNChain m n → ℝ
  | _, _, single L => L.maxAbsEntry
  | _, _, cons head tail => max head.maxAbsEntry tail.maxAbsParam

@[simp, grind =]
lemma maxAbsParam_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).maxAbsParam = L.maxAbsEntry := by rfl

@[simp, grind =]
lemma maxAbsParam_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).maxAbsParam = max head.maxAbsEntry tail.maxAbsParam := by rfl

@[simp, grind =]
lemma maxAbsParam_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) :
    (c.cast hm hn).maxAbsParam = c.maxAbsParam := by
  subst hm; subst hn; rfl

lemma zero_le_maxAbsParam {m n : ℕ} (c : ANNChain m n) : 0 ≤ c.maxAbsParam := by
  induction c with
  | single L => exact L.zero_le_maxAbsEntry
  | cons head _ _ => exact le_max_of_le_left head.zero_le_maxAbsEntry

lemma maxAbsParam_le_iff {m n : ℕ} (c : ANNChain m n) (κ : ℝ) :
    c.maxAbsParam ≤ κ ↔
      0 ≤ κ ∧ ∀ ℓ < c.length,
        (∀ i j, |(c.layerAt ℓ).weight i j| ≤ κ) ∧ ∀ i, |(c.layerAt ℓ).bias i| ≤ κ := by
  induction c with
  | single L =>
    rw [maxAbsParam_single, L.maxAbsEntry_le_iff]
    constructor
    · rintro ⟨h0, hw, hb⟩
      refine ⟨h0, fun ℓ hℓ ↦ ?_⟩
      have hℓ0 : ℓ = 0 := by simp at hℓ; omega
      subst hℓ0; exact ⟨hw, hb⟩
    · rintro ⟨h0, h⟩
      obtain ⟨hw, hb⟩ := h 0 (by simp)
      exact ⟨h0, hw, hb⟩
  | cons head tail ih =>
    rw [maxAbsParam_cons, max_le_iff, head.maxAbsEntry_le_iff, ih]
    constructor
    · rintro ⟨⟨h0, hw0, hb0⟩, _, htail⟩
      refine ⟨h0, fun ℓ hℓ ↦ ?_⟩
      cases ℓ with
      | zero => exact ⟨hw0, hb0⟩
      | succ ℓ' => exact htail ℓ' (by simp at hℓ; omega)
    · rintro ⟨h0, h⟩
      obtain ⟨hw0, hb0⟩ := h 0 (by simp)
      exact ⟨⟨h0, hw0, hb0⟩, h0, fun ℓ' hℓ' ↦ h (ℓ' + 1) (by simp; omega)⟩

end ANNChain

namespace ANN

/-- Maximum absolute weight or bias entry `max_ℓ max(‖W_ℓ‖_{∞,∞}, ‖b_ℓ‖_∞)` of a bundled `ANN`. -/
noncomputable def maxAbsParam (Φ : ANN) : ℝ := Φ.chain.maxAbsParam

lemma maxAbsParam_def (Φ : ANN) : Φ.maxAbsParam = Φ.chain.maxAbsParam := by rfl

@[simp, grind =]
lemma maxAbsParam_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).maxAbsParam = c.maxAbsParam := by rfl

/-- Every network has nonnegative maximum parameter magnitude `0 ≤ Φ.maxAbsParam`. -/
theorem zero_le_maxAbsParam (Φ : ANN) : 0 ≤ Φ.maxAbsParam :=
  Φ.chain.zero_le_maxAbsParam

/-- Characterization of `Φ.maxAbsParam ≤ κ` via layerwise `ℓ^∞` bounds on weights and biases. -/
theorem maxAbsParam_le_iff (Φ : ANN) (κ : ℝ) :
    Φ.maxAbsParam ≤ κ ↔
      0 ≤ κ ∧ ∀ ℓ < Φ.length,
        (∀ i j, |(Φ.layerAt ℓ).weight i j| ≤ κ) ∧ ∀ i, |(Φ.layerAt ℓ).bias i| ≤ κ :=
  Φ.chain.maxAbsParam_le_iff κ

end ANN

/-- Quantitative scalar feedforward ReLU network class
`\mathcal{F}_{\mathrm{NN}}(\Omega; d, 1, L, p, K, \kappa, R)` consisting of scalar functions on
`EuclideanSpace ℝ (Fin d)` realized by a depth-`L` ReLU network of hidden width `≤ p`, sparse
parameter count `≤ K`, parameter magnitude `≤ κ`, and uniform bound `≤ R` on `Ω`. -/
def InScalarReluClass {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (L p K : ℕ) (κ R : ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
    (∀ x, q x = Φ.realizeEuclidScalar relu hin hout x) ∧
    Φ.length = L ∧
    Φ.maxHiddenWidth ≤ p ∧
    Φ.nonzeroParamCount ≤ K ∧
    Φ.maxAbsParam ≤ κ ∧
    ∀ x ∈ Ω, |q x| ≤ R

lemma inScalarReluClass_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (L p K : ℕ) (κ R : ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    InScalarReluClass Ω L p K κ R q ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
        (∀ x, q x = Φ.realizeEuclidScalar relu hin hout x) ∧
        Φ.length = L ∧ Φ.maxHiddenWidth ≤ p ∧ Φ.nonzeroParamCount ≤ K ∧
        Φ.maxAbsParam ≤ κ ∧ ∀ x ∈ Ω, |q x| ≤ R := by rfl

/-- Quantitative vector-valued feedforward ReLU network class
`\mathcal{F}_{\mathrm{NN}}(\Omega; d_1, d_2, L, p, K, \kappa, R)` whose `d₂` scalar coordinate
functions each belong to `InScalarReluClass Ω L p K κ R`. -/
def InReluClass {d₁ d₂ : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d₁)))
    (L p K : ℕ) (κ R : ℝ) (q : Fin d₂ → (EuclideanSpace ℝ (Fin d₁) → ℝ)) : Prop :=
  ∀ r : Fin d₂, InScalarReluClass Ω L p K κ R (q r)

@[simp, grind =]
lemma inReluClass_iff {d₁ d₂ : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d₁))}
    {L p K : ℕ} {κ R : ℝ} {q : Fin d₂ → (EuclideanSpace ℝ (Fin d₁) → ℝ)} :
    InReluClass Ω L p K κ R q ↔ ∀ r : Fin d₂, InScalarReluClass Ω L p K κ R (q r) := by rfl

/-! ### Hypercubes, Uniform Cell-Center Grids, and Simplicial Hat Partition of Unity -/

/-- Closed coordinate hypercube `[-γ, γ]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
def hypercube (d : ℕ) (γ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-γ) γ}

lemma hypercube_def (d : ℕ) (γ : ℝ) :
    hypercube d γ = {x | ∀ i : Fin d, x i ∈ Set.Icc (-γ) γ} := by rfl

@[simp, grind =]
lemma mem_hypercube_iff {d : ℕ} {γ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ hypercube d γ ↔ ∀ i : Fin d, x i ∈ Set.Icc (-γ) γ := by rfl

/-- One-dimensional uniform cell-center coordinate `-γ + (j + 1/2) * (2γ / N)` in `[-γ, γ]`. -/
noncomputable def uniformGridCoord (γ : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  -γ + ((j : ℝ) + 1 / 2) * (2 * γ / (N : ℝ))

lemma uniformGridCoord_def (γ : ℝ) (N : ℕ) (j : Fin N) :
    uniformGridCoord γ N j = -γ + ((j : ℝ) + 1 / 2) * (2 * γ / (N : ℝ)) := by rfl

lemma uniformGridCoord_mem_Icc {γ : ℝ} (hγ : 0 ≤ γ) {N : ℕ} (j : Fin N) :
    uniformGridCoord γ N j ∈ Set.Icc (-γ) γ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hj_hi : (j : ℝ) + 1 / 2 ≤ (N : ℝ) := by
    have hj_lt : (j : ℕ) + 1 ≤ N := j.isLt
    have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj_lt
    linarith
  rw [uniformGridCoord_def, Set.mem_Icc]
  constructor
  · have : 0 ≤ ((j : ℝ) + 1 / 2) * (2 * γ / (N : ℝ)) := by positivity
    linarith
  · have hmul : ((j : ℝ) + 1 / 2) * (2 * γ / (N : ℝ)) ≤ 2 * γ := by
      calc ((j : ℝ) + 1 / 2) * (2 * γ / (N : ℝ))
          = ((j : ℝ) + 1 / 2) * (2 * γ) / (N : ℝ) := by ring
        _ ≤ (N : ℝ) * (2 * γ) / (N : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj_hi (by positivity)) hNpos.le
        _ = 2 * γ := mul_div_cancel_left₀ (2 * γ) hNpos.ne'
    linarith

/-- Consecutive 1D grid points are separated by exact spacing `2 * γ / N`. -/
theorem uniformGridCoord_succ_sub (γ : ℝ) {N : ℕ} (j : ℕ) (hj : j + 1 < N) :
    uniformGridCoord γ N ⟨j + 1, hj⟩ - uniformGridCoord γ N ⟨j, Nat.lt_of_succ_lt hj⟩ =
      2 * γ / (N : ℝ) := by
  simp only [uniformGridCoord_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Canonical equivalence indexing the `N^d` Cartesian grid multi-indices `Fin d → Fin N`. -/
noncomputable def gridIndexEquiv (d N : ℕ) : Fin (N ^ d) ≃ (Fin d → Fin N) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The `k`-th point of the uniform `N^d` cell-center grid in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uniformGridPoint (d : ℕ) (γ : ℝ) (N : ℕ) (k : Fin (N ^ d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ uniformGridCoord γ N (gridIndexEquiv d N k i)

lemma uniformGridPoint_apply (d : ℕ) (γ : ℝ) (N : ℕ) (k : Fin (N ^ d)) (i : Fin d) :
    uniformGridPoint d γ N k i = uniformGridCoord γ N (gridIndexEquiv d N k i) := by rfl

lemma uniformGridPoint_mem_hypercube {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {N : ℕ} (k : Fin (N ^ d)) :
    uniformGridPoint d γ N k ∈ hypercube d γ := fun i ↦
  uniformGridCoord_mem_Icc hγ (gridIndexEquiv d N k i)

private lemma zero_le_fold_max {α : Type*} [Fintype α] (f : α → ℝ) :
    0 ≤ Finset.univ.fold max 0 f :=
  ((Finset.fold_max_le (c := Finset.univ.fold max 0 f)).mp le_rfl).1

private lemma le_fold_max_univ {α : Type*} [Fintype α] (f : α → ℝ) (a : α) :
    f a ≤ Finset.univ.fold max 0 f :=
  ((Finset.fold_max_le (c := Finset.univ.fold max 0 f)).mp le_rfl).2 a (Finset.mem_univ a)

/-- Multivariate Freudenthal–Kuhn simplicial ReLU hat function
`ϕ_d(y) = relu(1 - max_i relu(y_i) - max_i relu(-y_i))`. -/
noncomputable def simplicialHat {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  relu (1 - Finset.univ.fold max 0 (fun i : Fin d ↦ relu (y i)) -
    Finset.univ.fold max 0 (fun i : Fin d ↦ relu (-y i)))

lemma simplicialHat_def {d : ℕ} (y : Fin d → ℝ) :
    simplicialHat y =
      relu (1 - Finset.univ.fold max 0 (fun i : Fin d ↦ relu (y i)) -
        Finset.univ.fold max 0 (fun i : Fin d ↦ relu (-y i))) := by rfl

/-- The simplicial hat function is everywhere nonnegative. -/
theorem simplicialHat_nonneg {d : ℕ} (y : Fin d → ℝ) : 0 ≤ simplicialHat y :=
  relu_nonneg _

/-- The simplicial hat function is everywhere bounded above by `1`. -/
theorem simplicialHat_le_one {d : ℕ} (y : Fin d → ℝ) : simplicialHat y ≤ 1 := by
  rw [simplicialHat_def, relu_def, max_le_iff]
  have h1 := zero_le_fold_max (fun i : Fin d ↦ relu (y i))
  have h2 := zero_le_fold_max (fun i : Fin d ↦ relu (-y i))
  exact ⟨by linarith, zero_le_one⟩

/-- If `1 ≤ |y i|` for some coordinate `i`, then `simplicialHat y = 0`. -/
theorem simplicialHat_eq_zero_of_one_le_abs {d : ℕ} {y : Fin d → ℝ} {i : Fin d}
    (hi : 1 ≤ |y i|) : simplicialHat y = 0 := by
  rw [simplicialHat_def]
  apply relu_eq_zero_of_nonpos
  have h1 := zero_le_fold_max (fun j : Fin d ↦ relu (y j))
  have h2 := zero_le_fold_max (fun j : Fin d ↦ relu (-y j))
  rcases le_abs.mp hi with hy | hy
  · have hpos : 1 ≤ relu (y i) := le_trans hy (le_max_left _ _)
    have hmax := le_fold_max_univ (fun j : Fin d ↦ relu (y j)) i
    linarith
  · have hneg : 1 ≤ relu (-y i) := le_trans hy (le_max_left _ _)
    have hmax := le_fold_max_univ (fun j : Fin d ↦ relu (-y j)) i
    linarith

/-- **Freudenthal–Kuhn Simplicial Partition of Unity on `[0, 1]^d`**: summing `simplicialHat`
over the `2^d` vertices `b ∈ {0, 1}^d` yields identically `1` on `[0, 1]^d`. -/
theorem sum_simplicialHat_unitCube {d : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ i : Fin d, θ i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ b : Fin d → Bool, simplicialHat (fun i ↦ θ i - if b i then 1 else 0)) = 1 := by
  let L : (Fin d → Bool) → ℝ := fun b ↦
    Finset.univ.fold max 0 (fun i : Fin d ↦ if b i then 0 else θ i)
  let U : (Fin d → Bool) → ℝ := fun b ↦
    1 - Finset.univ.fold max 0 (fun i : Fin d ↦ if b i then 1 - θ i else 0)
  have hhat : ∀ b : Fin d → Bool,
      simplicialHat (fun i ↦ θ i - if b i then 1 else 0) = relu (U b - L b) := by
    intro b
    rw [simplicialHat_def]
    have hp : (fun i : Fin d ↦ relu (θ i - if b i then 1 else 0)) =
        fun i : Fin d ↦ if b i then 0 else θ i := by
      ext i; obtain ⟨h0, h1⟩ := hθ i
      cases b i
      · simp [relu_eq_self_of_nonneg h0]
      · simp [relu_eq_zero_of_nonpos (by linarith : θ i - 1 ≤ 0)]
    have hm : (fun i : Fin d ↦ relu (-(θ i - if b i then 1 else 0))) =
        fun i : Fin d ↦ if b i then 1 - θ i else 0 := by
      ext i; obtain ⟨h0, h1⟩ := hθ i
      cases b i
      · simp [relu_eq_zero_of_nonpos (by linarith : -θ i ≤ 0)]
      · have hneg : -(θ i - 1) = 1 - θ i := by ring
        simp [hneg, relu_eq_self_of_nonneg (by linarith : 0 ≤ 1 - θ i)]
    rw [hp, hm]; dsimp [U, L]; ring_nf
  have hmem : ∀ (b : Fin d → Bool) (t : ℝ),
      t ∈ Set.Ioc (L b) (U b) ↔ t ∈ Set.Ioc (0 : ℝ) 1 ∧ b = fun i ↦ decide (t ≤ θ i) := by
    intro b t
    simp only [Set.mem_Ioc, L, U, Finset.fold_max_lt, Finset.mem_univ, forall_true_left]
    have hU : (t ≤ 1 - Finset.univ.fold max 0 (fun i : Fin d ↦ if b i then 1 - θ i else 0)) ↔
        Finset.univ.fold max 0 (fun i : Fin d ↦ if b i then 1 - θ i else 0) ≤ 1 - t :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hU, Finset.fold_max_le]
    simp only [Finset.mem_univ, forall_true_left]
    constructor
    · rintro ⟨⟨ht0, hlt⟩, ht1, hle⟩
      refine ⟨⟨ht0, by linarith⟩, funext fun i ↦ ?_⟩
      cases hbi : b i
      · have hi := hlt i; simp [hbi] at hi; simpa [hbi] using not_le_of_gt hi
      · have hi := hle i; simp [hbi] at hi; simpa [hbi] using (by linarith : t ≤ θ i)
    · rintro ⟨⟨ht0, ht1⟩, rfl⟩
      refine ⟨⟨ht0, fun i ↦ ?_⟩, by linarith, fun i ↦ ?_⟩
      · by_cases hti : t ≤ θ i
        · simp only [hti, decide_true, ↓reduceIte]; exact ht0
        · simp only [hti, decide_false, Bool.false_eq_true, ↓reduceIte]; exact lt_of_not_ge hti
      · by_cases hti : t ≤ θ i
        · simp only [hti, decide_true, ↓reduceIte]; linarith
        · simp only [hti, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → Bool))
      (fun b ↦ Set.Ioc (L b) (U b)) := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    exact hne (((hmem b₁ t).mp ht1).2.trans ((hmem b₂ t).mp ht2).2.symm)
  have hunion : (⋃ b ∈ (Finset.univ : Finset (Fin d → Bool)), Set.Ioc (L b) (U b)) =
      Set.Ioc (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨fun ⟨b, ht⟩ ↦ ((hmem b t).mp ht).1,
      fun ht ↦ ⟨fun i ↦ decide (t ≤ θ i), (hmem _ t).mpr ⟨ht, rfl⟩⟩⟩
  have hvol : ENNReal.ofReal
      (∑ b : Fin d → Bool, simplicialHat (fun i ↦ θ i - if b i then 1 else 0)) =
      ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ ↦ simplicialHat_nonneg _]
    have hcongr : ∀ b ∈ (Finset.univ : Finset (Fin d → Bool)),
        ENNReal.ofReal (simplicialHat (fun i ↦ θ i - if b i then 1 else 0)) =
          volume (Set.Ioc (L b) (U b)) := by
      intro b _
      rw [Real.volume_Ioc, hhat b, relu_def]
      rcases le_total 0 (U b - L b) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    rw [Finset.sum_congr rfl hcongr, ← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc,
      hunion, Real.volume_Ioc, sub_zero]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (Finset.sum_nonneg fun b _ ↦ simplicialHat_nonneg _) zero_le_one).mp hvol

/-- **Freudenthal–Kuhn Simplicial Partition of Unity on `[0, N - 1]^d`** (`N ≥ 2`): summing
`simplicialHat (z - m)` over all `m : Fin d → Fin N` yields identically `1`. -/
theorem sum_simplicialHat_grid {d N : ℕ} (hN : 2 ≤ N) {z : Fin d → ℝ}
    (hz : ∀ i : Fin d, z i ∈ Set.Icc (0 : ℝ) ((N : ℝ) - 1)) :
    (∑ m : Fin d → Fin N, simplicialHat (fun i ↦ z i - (m i : ℝ))) = 1 := by
  let k : Fin d → ℕ := fun i ↦ min (Nat.floor (z i)) (N - 2)
  let θ : Fin d → ℝ := fun i ↦ z i - (k i : ℝ)
  have hk_le : ∀ i, k i ≤ N - 2 := fun i ↦ Nat.min_le_right _ _
  have hθ : ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; obtain ⟨hz0, hz1⟩ := hz i; dsimp [θ, k]
    by_cases hfl : Nat.floor (z i) ≤ N - 2
    · rw [min_eq_left hfl, Set.mem_Icc]
      have hlo := Nat.floor_le hz0
      have hhi := (Nat.lt_floor_add_one (z i)).le
      exact ⟨by linarith, by linarith⟩
    · push Not at hfl
      rw [min_eq_right hfl.le, Set.mem_Icc]
      have hge : ((N - 2 + 1 : ℕ) : ℝ) ≤ z i := by
        exact_mod_cast (Nat.le_floor_iff hz0).mp hfl
      have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub hN]; norm_num
      have hcast1 : ((N - 2 + 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_add, hcast]; push_cast; ring
      rw [hcast]; exact ⟨by linarith, by linarith⟩
  let emb : (Fin d → Bool) → (Fin d → Fin N) := fun b i ↦
    ⟨k i + (if b i then 1 else 0), by have := hk_le i; cases b i <;> simp <;> omega⟩
  have hinj : Function.Injective emb := by
    intro b₁ b₂ h; ext i
    have hi : (emb b₁ i : ℕ) = (emb b₂ i : ℕ) := congrArg Fin.val (congrFun h i)
    dsimp [emb] at hi
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp [hb1, hb2] at hi <;> rfl
  have hvanish : ∀ m ∉ Finset.univ.image emb,
      simplicialHat (fun i ↦ z i - (m i : ℝ)) = 0 := by
    intro m hm
    have hex : ∃ i : Fin d, (m i : ℕ) ≠ k i ∧ (m i : ℕ) ≠ k i + 1 := by
      by_contra hall; push Not at hall; apply hm
      rw [Finset.mem_image]
      refine ⟨fun i ↦ decide ((m i : ℕ) = k i + 1), Finset.mem_univ _, ?_⟩
      ext i; dsimp [emb]
      by_cases h0 : (m i : ℕ) = k i
      · simp [h0]
      · simp [hall i h0]
    obtain ⟨i, hne0, hne1⟩ := hex
    obtain ⟨hθ0, hθ1⟩ := hθ i
    apply simplicialHat_eq_zero_of_one_le_abs (i := i)
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have hmr : (m i : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast hlt
      have hzi : z i = (k i : ℝ) + θ i := by dsimp [θ]; ring
      exact le_trans (by linarith : 1 ≤ z i - (m i : ℝ)) (le_abs_self _)
    · have hge : k i + 2 ≤ (m i : ℕ) := by omega
      have hmr : (k i : ℝ) + 2 ≤ (m i : ℝ) := by exact_mod_cast hge
      have hzi : z i = (k i : ℝ) + θ i := by dsimp [θ]; ring
      exact le_trans (by linarith : 1 ≤ -(z i - (m i : ℝ))) (neg_le_abs _)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) fun m _ hm ↦ hvanish m hm,
    Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  have hcongr : ∀ b : Fin d → Bool,
      simplicialHat (fun i ↦ z i - ((emb b i : Fin N) : ℝ)) =
        simplicialHat (fun i ↦ θ i - if b i then 1 else 0) := by
    intro b; congr 1; ext i; dsimp [emb, θ]; cases b i <;> simp [sub_sub]
  simp_rw [hcongr]
  exact sum_simplicialHat_unitCube hθ

end NeuralNetwork
