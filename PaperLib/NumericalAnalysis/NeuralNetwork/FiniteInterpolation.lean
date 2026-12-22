module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Roots

/-!
# Exact Finite-Set Interpolation by Depth-2 ReLU Neural Networks

This module establishes exact finite-set interpolation by depth-2 feedforward neural networks
with rectified linear unit (ReLU) activation `NeuralNetwork.relu`: any injective tuple of `k`
points in `ℝ^N` (either coordinate space `Fin N → ℝ` or Euclidean space
`EuclideanSpace ℝ (Fin N)`) and arbitrary target vectors in `ℝ^M` can be interpolated exactly by
a depth-2 ReLU network of hidden width `3 * k` and parameter count
`(3 * k) * (N + 1) + M * (3 * k + 1)`. Conversely, injectivity of the input tuple is necessary
for exact realization under any activation function and any network architecture.

## Main declarations

- **One-dimensional ReLU hat function**: `NeuralNetwork.reluHat`, `NeuralNetwork.reluHat_def`,
  `NeuralNetwork.reluHat_eq_max`, `NeuralNetwork.reluHat_self`,
  `NeuralNetwork.reluHat_eq_zero_of_abs_sub_ge`, `NeuralNetwork.reluHat_nonneg`,
  `NeuralNetwork.reluHat_le_one`, `NeuralNetwork.continuous_reluHat`.
- **Depth-2 hat-interpolation network**: `NeuralNetwork.ANN.hatInterpRelu`,
  `NeuralNetwork.ANN.hatInterpRelu_def`, `NeuralNetwork.ANN.inDim_hatInterpRelu`,
  `NeuralNetwork.ANN.outDim_hatInterpRelu`, `NeuralNetwork.ANN.length_hatInterpRelu`,
  `NeuralNetwork.ANN.hiddenLength_hatInterpRelu`, `NeuralNetwork.ANN.dimAt_hatInterpRelu_one`,
  `NeuralNetwork.ANN.dims_hatInterpRelu`, `NeuralNetwork.ANN.paramCount_hatInterpRelu`,
  `NeuralNetwork.ANN.hasPosDims_hatInterpRelu`, `NeuralNetwork.ANN.realize_hatInterpRelu`,
  `NeuralNetwork.ANN.realize_hatInterpRelu_eq_of_sep`.
- **Finite-set interpolation theorems**:
  `NeuralNetwork.ANN.exists_depthTwo_relu_interpolation`,
  `NeuralNetwork.ANN.exists_depthTwo_relu_interpolation_euclid`.
- **Sharpness and two-point witnesses**:
  `NeuralNetwork.ANN.not_exists_realize_of_noninjective`,
  `NeuralNetwork.ANN.not_exists_realize_euclid_of_noninjective`,
  `NeuralNetwork.ANN.exists_not_realize_finTwo`,
  `NeuralNetwork.ANN.exists_depthTwo_relu_interpolation_finTwo`.

## References

* Haitz Sáez de Ocáriz Borde, Anastasis Kratsios, Marc T. Law, Xiaowen Dong, Michael Bronstein,
  *Neural Spacetimes for DAG Representation Learning*, arXiv:2408.13885 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

/-! ### One-Dimensional ReLU Hat Function -/

section ReluHat

/-- One-dimensional ReLU hat bump centered at `s` with half-width parameter `δ`:
`relu ((u - s) / δ + 1) - 2 * relu ((u - s) / δ) + relu ((u - s) / δ - 1)`. -/
noncomputable def reluHat (s δ u : ℝ) : ℝ :=
  relu ((u - s) / δ + 1) - 2 * relu ((u - s) / δ) + relu ((u - s) / δ - 1)

lemma reluHat_def (s δ u : ℝ) :
    reluHat s δ u =
      relu ((u - s) / δ + 1) - 2 * relu ((u - s) / δ) + relu ((u - s) / δ - 1) :=
  rfl

/-- Closed-form expression `reluHat s δ u = max 0 (1 - |(u - s) / δ|)`. -/
theorem reluHat_eq_max (s δ u : ℝ) : reluHat s δ u = max 0 (1 - |(u - s) / δ|) := by
  rw [reluHat_def, relu_def, relu_def, relu_def]
  set t : ℝ := (u - s) / δ
  rcases le_total t (-1) with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  · rcases le_total t 0 with h2 | h2
    · rw [max_eq_left (by linarith), max_eq_right h2, max_eq_right (by linarith),
        abs_of_nonpos h2, max_eq_right (by linarith)]
      ring
    · rcases le_total t 1 with h3 | h3
      · rw [max_eq_left (by linarith), max_eq_left h2, max_eq_right (by linarith),
          abs_of_nonneg h2, max_eq_right (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_left h2, max_eq_left (by linarith),
          abs_of_nonneg h2, max_eq_left (by linarith)]
        ring

/-- Evaluation of `reluHat` at its center equals `1`. -/
@[simp, grind =]
theorem reluHat_self (s δ : ℝ) : reluHat s δ s = 1 := by
  rw [reluHat_eq_max, sub_self, zero_div, abs_zero, sub_zero, max_eq_right zero_le_one]

/-- When `0 < δ`, `reluHat s δ u` vanishes whenever `|u - s| ≥ δ`. -/
theorem reluHat_eq_zero_of_abs_sub_ge {s δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ |u - s|) :
    reluHat s δ u = 0 := by
  rw [reluHat_eq_max, abs_div, abs_of_pos hδ]
  have hge : 1 ≤ |u - s| / δ := (one_le_div hδ).mpr hu
  exact max_eq_left (by linarith)

/-- `reluHat` is everywhere nonnegative. -/
theorem reluHat_nonneg (s δ u : ℝ) : 0 ≤ reluHat s δ u := by
  rw [reluHat_eq_max]
  exact le_max_left _ _

/-- `reluHat` is bounded above by `1`. -/
theorem reluHat_le_one (s δ u : ℝ) : reluHat s δ u ≤ 1 := by
  rw [reluHat_eq_max]
  exact max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

/-- For any fixed `s` and `δ`, `reluHat s δ` is continuous on `ℝ`. -/
theorem continuous_reluHat (s δ : ℝ) : Continuous (reluHat s δ) := by
  change Continuous fun u : ℝ ↦ reluHat s δ u
  simp_rw [reluHat_def]
  have hlin : Continuous fun u : ℝ ↦ (u - s) / δ := (continuous_id.sub continuous_const).div_const δ
  exact ((continuous_relu.comp (hlin.add continuous_const)).sub
    (continuous_const.mul (continuous_relu.comp hlin))).add
    (continuous_relu.comp (hlin.sub continuous_const))

end ReluHat

namespace ANN

/-! ### Depth-2 Hat Interpolation Network -/

section HatInterpNet

/-- Depth-2 feedforward ReLU network of input dimension `N`, hidden width `3 * k`, and output
dimension `M` realizing `x ↦ ∑ i : Fin k, (fun m ↦ y i m * reluHat (s i) δ (w ⬝ᵥ x))`. -/
noncomputable def hatInterpRelu {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ) (δ : ℝ)
    (y : Fin k → Fin M → ℝ) : ANN :=
  ANN.mk N M
    (ANNChain.cons
      ⟨Matrix.of fun _ r ↦ w r / δ,
       fun idx ↦
         let p := finProdFinEquiv.symm idx;
         -(s p.2) / δ + (if p.1 = (0 : Fin 3) then 1 else if p.1 = 1 then 0 else -1)⟩
      (ANNChain.single
        ⟨Matrix.of fun m idx ↦
          let p := finProdFinEquiv.symm idx;
          y p.2 m * (if p.1 = (0 : Fin 3) then 1 else if p.1 = 1 then -2 else 1),
         0⟩))

lemma hatInterpRelu_def {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ) (δ : ℝ)
    (y : Fin k → Fin M → ℝ) :
    hatInterpRelu w s δ y =
      ANN.mk N M
        (ANNChain.cons
          ⟨Matrix.of fun _ r ↦ w r / δ,
           fun idx ↦
             let p := finProdFinEquiv.symm idx;
             -(s p.2) / δ + (if p.1 = (0 : Fin 3) then 1 else if p.1 = 1 then 0 else -1)⟩
          (ANNChain.single
            ⟨Matrix.of fun m idx ↦
              let p := finProdFinEquiv.symm idx;
              y p.2 m * (if p.1 = (0 : Fin 3) then 1 else if p.1 = 1 then -2 else 1),
             0⟩)) :=
  rfl

@[simp, grind =] lemma inDim_hatInterpRelu {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ)
    (δ : ℝ) (y : Fin k → Fin M → ℝ) : (hatInterpRelu w s δ y).inDim = N := rfl

@[simp, grind =] lemma outDim_hatInterpRelu {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ)
    (δ : ℝ) (y : Fin k → Fin M → ℝ) : (hatInterpRelu w s δ y).outDim = M := rfl

@[simp, grind =] lemma length_hatInterpRelu {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ)
    (δ : ℝ) (y : Fin k → Fin M → ℝ) : (hatInterpRelu w s δ y).length = 2 := rfl

@[simp, grind =] lemma hiddenLength_hatInterpRelu {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ)
    (δ : ℝ) (y : Fin k → Fin M → ℝ) : (hatInterpRelu w s δ y).hiddenLength = 1 := rfl

@[simp, grind =] lemma dimAt_hatInterpRelu_one {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ)
    (δ : ℝ) (y : Fin k → Fin M → ℝ) : (hatInterpRelu w s δ y).dimAt 1 = 3 * k := rfl

@[simp, grind =] lemma dims_hatInterpRelu {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ)
    (δ : ℝ) (y : Fin k → Fin M → ℝ) : (hatInterpRelu w s δ y).dims = [N, 3 * k, M] := rfl

@[simp, grind =] lemma paramCount_hatInterpRelu {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ)
    (δ : ℝ) (y : Fin k → Fin M → ℝ) :
    (hatInterpRelu w s δ y).paramCount = (3 * k) * (N + 1) + M * (3 * k + 1) := rfl

@[simp, grind =] lemma hasPosDims_hatInterpRelu {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ)
    (δ : ℝ) (y : Fin k → Fin M → ℝ) :
    (hatInterpRelu w s δ y).HasPosDims ↔ 0 < N ∧ 0 < k ∧ 0 < M := by
  rw [hatInterpRelu_def, hasPosDims_mk, ANNChain.hasPosDims_cons, ANNChain.hasPosDims_single]
  omega

/-- Coordinate realization of `hatInterpRelu w s δ y` under `relu`:
`(hatInterpRelu w s δ y).realize relu x m = ∑ i : Fin k, y i m * reluHat (s i) δ (w ⬝ᵥ x)`. -/
@[simp, grind =]
theorem realize_hatInterpRelu {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ) (δ : ℝ)
    (y : Fin k → Fin M → ℝ) (x : Fin N → ℝ) (m : Fin M) :
    (hatInterpRelu w s δ y).realize relu x m =
      ∑ i : Fin k, y i m * reluHat (s i) δ (w ⬝ᵥ x) := by
  dsimp only [hatInterpRelu]
  rw [realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, Pi.zero_apply, add_zero]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.symm_apply_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, multidimAct_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  have harg (c : ℝ) : (∑ r : Fin N, (w r / δ) * x r) + (-(s i) / δ + c) =
      ((∑ r : Fin N, w r * x r) - s i) / δ + c := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, neg_div]
    ring
  simp_rw [harg, add_zero, ← sub_eq_add_neg, reluHat_def]
  ring

/-- When `δ > 0`, `s i = w ⬝ᵥ x i`, and projected centers are `δ`-separated,
`hatInterpRelu w s δ y` interpolates `(x i, y i)` exactly. -/
theorem realize_hatInterpRelu_eq_of_sep {k N M : ℕ} (w : Fin N → ℝ) (s : Fin k → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (x : Fin k → Fin N → ℝ) (y : Fin k → Fin M → ℝ)
    (hs : ∀ i : Fin k, s i = w ⬝ᵥ x i)
    (hsep : ∀ i j : Fin k, i ≠ j → δ ≤ |s i - s j|) (i : Fin k) :
    (hatInterpRelu w s δ y).realize relu (x i) = y i := by
  refine funext fun (m : Fin M) ↦ ?_
  rw [realize_hatInterpRelu]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans
    ?_
  · rw [← hs i, reluHat_eq_zero_of_abs_sub_ge hδ (hsep i j hji.symm), mul_zero]
  · rw [← hs i, reluHat_self, mul_one]

end HatInterpNet

/-! ### Finite-Set Interpolation Theorems -/

section FiniteInterpolation

/-- Separating linear functional lemma: for any injective finite family `x : Fin k → Fin N → ℝ`,
there exists `w : Fin N → ℝ` whose dot products `i ↦ w ⬝ᵥ x i` are pairwise distinct. -/
private lemma exists_separating_weight {k N : ℕ} (x : Fin k → Fin N → ℝ)
    (hx : Function.Injective x) :
    ∃ w : Fin N → ℝ, ∀ i j : Fin k, i ≠ j → w ⬝ᵥ x i ≠ w ⬝ᵥ x j := by
  classical
  let p : Fin k → Fin k → Polynomial ℝ := fun i j ↦
    ∑ r : Fin N, Polynomial.C (x i r - x j r) * Polynomial.X ^ (r : ℕ)
  have hp_ne : ∀ i j : Fin k, i ≠ j → p i j ≠ 0 := fun i j hij ↦ by
    have hxne : x i ≠ x j := fun h ↦ hij (hx h)
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hxne
    intro hp0
    have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff (r₀ : ℕ)) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hcoeff
    exact hr₀ (sub_eq_zero.mp hcoeff)
  let pairs : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 ≠ q.2
  let badRoots : Finset ℝ := pairs.biUnion fun q ↦ (p q.1 q.2).roots.toFinset
  let t : ℝ := if h : badRoots.Nonempty then badRoots.max' h + 1 else 0
  have ht_notMem : t ∉ badRoots := by
    intro ht
    by_cases hne : badRoots.Nonempty
    · have hle : t ≤ badRoots.max' hne := Finset.le_max' badRoots t ht
      simp only [t, hne, ↓reduceDIte] at hle
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at ht
      exact Finset.notMem_empty t ht
  refine ⟨fun r ↦ t ^ (r : ℕ), fun i j hij hdot ↦ ?_⟩
  have hroot : (p i j).IsRoot t := by
    rw [Polynomial.IsRoot, Polynomial.eval_finsetSum]
    have hsum :
        ∑ r : Fin N, Polynomial.eval t (Polynomial.C (x i r - x j r) * Polynomial.X ^ (r : ℕ)) =
          (∑ r : Fin N, t ^ (r : ℕ) * x i r) - (∑ r : Fin N, t ^ (r : ℕ) * x j r) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hsum]
    exact sub_eq_zero.mpr hdot
  have ht_mem : t ∈ badRoots := by
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hp_ne i j hij)]
    exact hroot
  exact ht_notMem ht_mem

/-- **Exact finite-set interpolation on coordinate space**: every injective family
`x : Fin k → Fin N → ℝ` and arbitrary targets `y : Fin k → Fin M → ℝ` are interpolated exactly by
a depth-2 ReLU neural network `Φ` with `Φ.inDim = N`, `Φ.outDim = M`, `Φ.length = 2`,
hidden width `Φ.dimAt 1 = 3 * k`, strictly positive dimensions whenever `0 < k`, `0 < N`, and
`0 < M`, and parameter count `(3 * k) * (N + 1) + M * (3 * k + 1)`. -/
theorem exists_depthTwo_relu_interpolation {k N M : ℕ} (x : Fin k → Fin N → ℝ)
    (hx : Function.Injective x) (y : Fin k → Fin M → ℝ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = N) (hout : Φ.outDim = M),
      Φ.length = 2 ∧
      Φ.dimAt 1 = 3 * k ∧
      (0 < k → 0 < N → 0 < M → Φ.HasPosDims) ∧
      Φ.paramCount = (3 * k) * (N + 1) + M * (3 * k + 1) ∧
      ∀ i : Fin k, Φ.realizeAt relu hin hout (x i) = y i := by
  classical
  obtain ⟨w, hw⟩ := exists_separating_weight x hx
  let s : Fin k → ℝ := fun i ↦ w ⬝ᵥ x i
  let gaps : Finset ℝ :=
    (Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 ≠ q.2).image fun q ↦ |s q.1 - s q.2|
  let δ : ℝ := if h : gaps.Nonempty then gaps.min' h / 2 else 1
  have hδ_pos : 0 < δ := by
    by_cases hne : gaps.Nonempty
    · simp only [δ, hne, ↓reduceDIte]
      have hmem : gaps.min' hne ∈ gaps := Finset.min'_mem gaps hne
      rcases Finset.mem_image.mp hmem with ⟨⟨i, j⟩, hij, hval⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have hgap : 0 < |s i - s j| := abs_pos.mpr (sub_ne_zero.mpr (hw i j hij))
      linarith
    · simp [δ, hne]
  have hsep : ∀ i j : Fin k, i ≠ j → δ ≤ |s i - s j| := fun i j hij ↦ by
    have hmem : |s i - s j| ∈ gaps :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    have hne : gaps.Nonempty := ⟨|s i - s j|, hmem⟩
    have hle : gaps.min' hne ≤ |s i - s j| := Finset.min'_le gaps _ hmem
    have hmin_nonneg : 0 ≤ gaps.min' hne := by
      rcases Finset.mem_image.mp (Finset.min'_mem gaps hne) with ⟨_, _, hval⟩
      rw [← hval]
      exact abs_nonneg _
    simp only [δ, hne, ↓reduceDIte]
    exact (half_le_self hmin_nonneg).trans hle
  refine ⟨hatInterpRelu w s δ y, inDim_hatInterpRelu w s δ y, outDim_hatInterpRelu w s δ y,
    length_hatInterpRelu w s δ y, dimAt_hatInterpRelu_one w s δ y, ?_,
    paramCount_hatInterpRelu w s δ y, ?_⟩
  · intro hk hN hM
    exact (hasPosDims_hatInterpRelu w s δ y).mpr ⟨hN, hk, hM⟩
  · intro i
    simp only [realizeAt_def]
    exact realize_hatInterpRelu_eq_of_sep w s hδ_pos x y (fun _ ↦ rfl) hsep i

/-- **Exact finite-set interpolation on Euclidean space**: every injective family
`x : Fin k → EuclideanSpace ℝ (Fin N)` and arbitrary targets `y : Fin k → EuclideanSpace ℝ (Fin M)`
are interpolated exactly by a depth-2 ReLU neural network `Φ` with `Φ.inDim = N`, `Φ.outDim = M`,
`Φ.length = 2`, hidden width `Φ.dimAt 1 = 3 * k`, strictly positive dimensions whenever `0 < k`,
`0 < N`, and `0 < M`, and parameter count `(3 * k) * (N + 1) + M * (3 * k + 1)`. -/
theorem exists_depthTwo_relu_interpolation_euclid {k N M : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin N)) (hx : Function.Injective x)
    (y : Fin k → EuclideanSpace ℝ (Fin M)) :
    ∃ (Φ : ANN) (hin : Φ.inDim = N) (hout : Φ.outDim = M),
      Φ.length = 2 ∧
      Φ.dimAt 1 = 3 * k ∧
      (0 < k → 0 < N → 0 < M → Φ.HasPosDims) ∧
      Φ.paramCount = (3 * k) * (N + 1) + M * (3 * k + 1) ∧
      ∀ i : Fin k, WithLp.toLp 2 (Φ.realizeAt relu hin hout (x i).ofLp) = y i := by
  have hx' : Function.Injective (fun i ↦ (x i).ofLp) := fun i j h ↦
    hx (WithLp.ofLp_injective 2 h)
  obtain ⟨Φ, hin, hout, hlen, hdim, hpos, hparam, hinterp⟩ :=
    exists_depthTwo_relu_interpolation (fun i ↦ (x i).ofLp) hx' (fun i ↦ (y i).ofLp)
  refine ⟨Φ, hin, hout, hlen, hdim, hpos, hparam, fun i ↦ ?_⟩
  exact congrArg (WithLp.toLp 2) (hinterp i)

end FiniteInterpolation

/-! ### Sharpness and Two-Point Witnesses -/

section SharpnessWitnesses

/-- Sharpness of injectivity on coordinate space: if `x i = x j` while `y i ≠ y j`, then no
feedforward neural network `Φ` under any activation `a : ℝ → ℝ` can satisfy
`Φ.realizeAt a hin hout (x p) = y p` for all `p : Fin k`. -/
theorem not_exists_realize_of_noninjective {k N M : ℕ}
    {x : Fin k → Fin N → ℝ} {y : Fin k → Fin M → ℝ} {i j : Fin k}
    (hx : x i = x j) (hy : y i ≠ y j) (a : ℝ → ℝ) (Φ : ANN)
    (hin : Φ.inDim = N) (hout : Φ.outDim = M) :
    ¬ ∀ p : Fin k, Φ.realizeAt a hin hout (x p) = y p := by
  intro h
  exact hy (by rw [← h i, hx, h j])

/-- Sharpness of injectivity on Euclidean space: if `x i = x j` while `y i ≠ y j`, then no
feedforward neural network `Φ` under any activation `a : ℝ → ℝ` can interpolate `(x p, y p)`
for all `p : Fin k`. -/
theorem not_exists_realize_euclid_of_noninjective {k N M : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin N)} {y : Fin k → EuclideanSpace ℝ (Fin M)} {i j : Fin k}
    (hx : x i = x j) (hy : y i ≠ y j) (a : ℝ → ℝ) (Φ : ANN)
    (hin : Φ.inDim = N) (hout : Φ.outDim = M) :
    ¬ ∀ p : Fin k, WithLp.toLp 2 (Φ.realizeAt a hin hout (x p).ofLp) = y p := by
  intro h
  exact hy (by rw [← h i, hx, h j])

/-- Concrete `Fin 2` impossibility witness: the non-injective two-point data
`x 0 = x 1 = 0` and `y 0 = 0 ≠ 1 = y 1` cannot be realized by any `ANN` under any activation. -/
theorem exists_not_realize_finTwo :
    ∃ (x : Fin 2 → Fin 1 → ℝ) (y : Fin 2 → Fin 1 → ℝ),
      x 0 = x 1 ∧ y 0 ≠ y 1 ∧
      ∀ (a : ℝ → ℝ) (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
        ¬ ∀ p : Fin 2, Φ.realizeAt a hin hout (x p) = y p := by
  let x : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
  let y : Fin 2 → Fin 1 → ℝ := fun p _ ↦ (p : ℝ)
  have hy : y 0 ≠ y 1 := by
    intro h
    have h0 := congrFun h 0
    simp [y] at h0
  exact ⟨x, y, rfl, hy,
    fun a Φ hin hout ↦ not_exists_realize_of_noninjective (i := 0) (j := 1) rfl hy a Φ hin hout⟩

/-- Concrete `Fin 2` non-vacuity positive witness: two distinct points in `ℝ^2` with nontrivial
targets in `ℝ^2` are interpolated exactly by a depth-2 positive-dimension ReLU network of hidden
width `6` and parameter count `32`. -/
theorem exists_depthTwo_relu_interpolation_finTwo :
    ∃ (x : Fin 2 → Fin 2 → ℝ) (y : Fin 2 → Fin 2 → ℝ)
      (Φ : ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 2),
      Φ.length = 2 ∧ Φ.dimAt 1 = 6 ∧ Φ.HasPosDims ∧ Φ.paramCount = 32 ∧
      ∀ i : Fin 2, Φ.realizeAt relu hin hout (x i) = y i := by
  let x : Fin 2 → Fin 2 → ℝ := fun i r ↦ if r = 0 then (i : ℝ) else 0
  let y : Fin 2 → Fin 2 → ℝ := fun i m ↦ if i = 0 then (if m = 0 then 1 else 2)
    else (if m = 0 then 3 else -1)
  have hx : Function.Injective x := fun i j hij ↦ by
    have h0 := congrFun hij 0
    fin_cases i <;> fin_cases j <;> simp [x] at h0 ⊢
  obtain ⟨Φ, hin, hout, hlen, hdim, hpos, hparam, hinterp⟩ :=
    exists_depthTwo_relu_interpolation x hx y
  exact ⟨x, y, Φ, hin, hout, hlen, hdim, hpos (by decide) (by decide) (by decide), hparam, hinterp⟩

end SharpnessWitnesses

end ANN

end NeuralNetwork
