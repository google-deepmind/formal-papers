module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Representation

/-!
# Width Invariants, ReLU Clipping, Sawtooth, Squaring, and Multiplication Networks

This module develops foundational arithmetic building blocks for deep ReLU artificial neural
networks (`NeuralNetwork.ANN`):

1. **Maximum hidden width and parameter bound**: `ANN.maxHiddenWidth`,
   `ANN.dimAt_le_maxHiddenWidth`, `ANN.maxHiddenWidth_comp`, `ANN.paramCount_le_of_maxHiddenWidth`,
   and width-preservation lemmas under composition, parallelization, depth extension, and
   equal-depth summation.
2. **ReLU clipping**: `ANN.clipRelu` (depth-2, hidden width 2) realizing `x ↦ max (-B) (min B x)`
   for `0 ≤ B`, together with its range bound, `1`-contractivity, and the two-hidden-layer
   clipping identity `relu_two_layer_clip_eq`.
3. **Telgarsky sawtooth, Yarotsky squaring, and multiplication networks**: `tentMap`,
   `ANN.tentRelu`, `sawtooth`, `ANN.sawtoothRelu`, `ANN.yarotskySquareRelu`, `ANN.mulRelu`,
   `ANN.prodUnitRelu`, and `ANN.prodRelu`.

## Main declarations

- Width invariant: `NeuralNetwork.ANN.maxHiddenWidth`,
  `NeuralNetwork.ANN.dimAt_le_maxHiddenWidth`, `NeuralNetwork.ANN.maxHiddenWidth_comp`,
  `NeuralNetwork.ANN.paramCount_le_of_maxHiddenWidth_gen`,
  `NeuralNetwork.ANN.paramCount_le_of_maxHiddenWidth`.
- Clipping: `NeuralNetwork.ANN.clipRelu`, `NeuralNetwork.ANN.realizeAt_clipRelu`,
  `NeuralNetwork.ANN.abs_realizeAt_clipRelu_le`, `NeuralNetwork.ANN.abs_realizeAt_clipRelu_sub_le`,
  `NeuralNetwork.relu_two_layer_clip_eq`.
- Sawtooth, squaring, and products: `NeuralNetwork.tentMap`, `NeuralNetwork.ANN.tentRelu`,
  `NeuralNetwork.sawtooth`, `NeuralNetwork.ANN.sawtoothRelu`,
  `NeuralNetwork.ANN.yarotskySquareRelu`, `NeuralNetwork.ANN.realizeAt_yarotskySquareRelu`,
  `NeuralNetwork.ANN.abs_realizeAt_yarotskySquareRelu_sub_le`, `NeuralNetwork.ANN.mulRelu`,
  `NeuralNetwork.ANN.abs_realizeAt_mulRelu_sub_le`, `NeuralNetwork.ANN.prodUnitRelu`,
  `NeuralNetwork.ANN.realizeAt_prodUnitRelu_spec`, `NeuralNetwork.ANN.prodRelu`,
  `NeuralNetwork.ANN.abs_realizeAt_prodRelu_sub_le`.

## References

* Shakil Rafi, Joshua Lee Padgett, Ukash Nakarmi, *Towards an Algebraic Framework For
  Approximating Functions Using Neural Network Polynomials*, arXiv:2402.01058 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Maximum Hidden Width and Parameter Bound -/

namespace ANN

/-- Maximum width among all hidden layers `1 ≤ k < Φ.length` of an `ANN` (returning `0` if `Φ`
has no hidden layers). -/
def maxHiddenWidth (Φ : ANN) : ℕ :=
  (Finset.Ico 1 Φ.length).sup Φ.dimAt

lemma maxHiddenWidth_def (Φ : ANN) :
    Φ.maxHiddenWidth = (Finset.Ico 1 Φ.length).sup Φ.dimAt := rfl

lemma dimAt_le_maxHiddenWidth (Φ : ANN) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Φ.length) :
    Φ.dimAt k ≤ Φ.maxHiddenWidth :=
  Finset.le_sup (f := Φ.dimAt) (Finset.mem_Ico.mpr ⟨hk₁, hk₂⟩)

lemma maxHiddenWidth_le_iff (Φ : ANN) {w : ℕ} :
    Φ.maxHiddenWidth ≤ w ↔ ∀ k, 1 ≤ k → k < Φ.length → Φ.dimAt k ≤ w := by
  simp [maxHiddenWidth_def, Finset.sup_le_iff]

@[simp, grind =] lemma maxHiddenWidth_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).maxHiddenWidth = 0 := by simp [maxHiddenWidth_def]

@[simp, grind =] lemma maxHiddenWidth_mk_single {m n : ℕ} (L : AffineLayer m n) :
    (ANN.mk m n (ANNChain.single L)).maxHiddenWidth = 0 := maxHiddenWidth_single L

@[simp, grind =] lemma maxHiddenWidth_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : (affineANN W B).maxHiddenWidth = 0 := maxHiddenWidth_single ⟨W, B⟩

@[simp, grind =] lemma maxHiddenWidth_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).maxHiddenWidth = 0 := maxHiddenWidth_affineANN W 0

@[simp, grind =] lemma maxHiddenWidth_scalarMul (r : ℝ) (Φ : ANN) :
    (scalarMul r Φ).maxHiddenWidth = Φ.maxHiddenWidth := by
  simp only [maxHiddenWidth_def, length_scalarMul]
  exact Finset.sup_congr rfl fun k _ ↦ dimAt_scalarMul r Φ k

private lemma maxHiddenWidth_depthTwo {m k n : ℕ} (L₁ : AffineLayer m k) (L₂ : AffineLayer k n) :
    (ANN.mk m n (ANNChain.cons L₁ (ANNChain.single L₂))).maxHiddenWidth = k := by
  have hlen : (ANN.mk m n (ANNChain.cons L₁ (ANNChain.single L₂))).length = 2 := rfl
  rw [maxHiddenWidth_def, hlen]
  have hset : Finset.Ico 1 2 = {1} := by decide
  rw [hset, Finset.sup_singleton]; rfl

/-- Maximum hidden width of a serial composition equals the maximum of the two constituent
maximum hidden widths. -/
@[simp, grind =]
theorem maxHiddenWidth_comp (Φ₁ Φ₂ : ANN) (h : Φ₁.inDim = Φ₂.outDim) :
    (Φ₁.comp Φ₂ h).maxHiddenWidth = max Φ₁.maxHiddenWidth Φ₂.maxHiddenWidth := by
  have h1 := Φ₁.one_le_length; have h2 := Φ₂.one_le_length
  apply le_antisymm
  · rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
    rw [length_comp] at hk₂; rw [dimAt_comp]
    split_ifs with hlt
    · exact le_trans (Φ₂.dimAt_le_maxHiddenWidth hk₁ hlt) (le_max_right _ _)
    · exact le_trans (Φ₁.dimAt_le_maxHiddenWidth (by omega) (by omega)) (le_max_left _ _)
  · refine max_le ?_ ?_
    · rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
      have hdim : (Φ₁.comp Φ₂ h).dimAt (k + Φ₂.length - 1) = Φ₁.dimAt k := by
        rw [dimAt_comp, ite_eq_right (by omega)]; congr 1; omega
      rw [← hdim]
      exact (Φ₁.comp Φ₂ h).dimAt_le_maxHiddenWidth (by omega) (by rw [length_comp]; omega)
    · rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
      rw [← dimAt_comp_of_lt Φ₁ Φ₂ h hk₂]
      exact (Φ₁.comp Φ₂ h).dimAt_le_maxHiddenWidth hk₁ (by rw [length_comp]; omega)

private lemma maxHiddenWidth_mk_comp {m k n : ℕ} (c₁ : ANNChain k n) (c₂ : ANNChain m k) :
    (ANN.mk m n (c₁.comp c₂)).maxHiddenWidth =
      max (ANN.mk k n c₁).maxHiddenWidth (ANN.mk m k c₂).maxHiddenWidth :=
  maxHiddenWidth_comp (ANN.mk k n c₁) (ANN.mk m k c₂) rfl

lemma maxHiddenWidth_parallel₂_le (Φ₁ Φ₂ : ANN) (h : Φ₁.length = Φ₂.length) :
    (Φ₁.parallel₂ Φ₂ h).maxHiddenWidth ≤ Φ₁.maxHiddenWidth + Φ₂.maxHiddenWidth := by
  rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
  rw [length_parallel₂] at hk₂; rw [dimAt_parallel₂]
  exact Nat.add_le_add (Φ₁.dimAt_le_maxHiddenWidth hk₁ hk₂)
    (Φ₂.dimAt_le_maxHiddenWidth hk₁ (h ▸ hk₂))

lemma maxHiddenWidth_idReluIter_le (d k : ℕ) : (idReluIter d k).maxHiddenWidth ≤ 2 * d := by
  rw [maxHiddenWidth_le_iff]; intro i hi₁ hi₂
  rw [length_idReluIter] at hi₂; rw [dimAt_idReluIter d k i (by omega)]; split_ifs <;> omega

lemma maxHiddenWidth_extendDepth_le (Φ : ANN) (L' : ℕ) :
    (extendDepth Φ L').maxHiddenWidth ≤ max Φ.maxHiddenWidth (2 * Φ.outDim) := by
  rw [extendDepth_def, maxHiddenWidth_comp, max_comm]
  exact max_le_max_left _ (maxHiddenWidth_idReluIter_le Φ.outDim _)

lemma maxHiddenWidth_concRelu_le {d : ℕ} (Φ₁ Φ₂ : ANN) (h₁ : Φ₁.inDim = d) (h₂ : Φ₂.outDim = d) :
    (concRelu Φ₁ Φ₂ h₁ h₂).maxHiddenWidth ≤
      max Φ₁.maxHiddenWidth (max Φ₂.maxHiddenWidth (2 * d)) := by
  have hid : (idRelu d).maxHiddenWidth ≤ 2 * d := by
    rw [maxHiddenWidth_le_iff]; intro k hk₁ hk₂
    rw [length_idRelu] at hk₂; have hk : k = 1 := by omega
    subst hk; simp
  have h12 := maxHiddenWidth_comp Φ₁ (idRelu d) (h₁.trans (outDim_idRelu d).symm)
  have h123 : (concRelu Φ₁ Φ₂ h₁ h₂).maxHiddenWidth =
      max (Φ₁.comp (idRelu d) (h₁.trans (outDim_idRelu d).symm)).maxHiddenWidth
        Φ₂.maxHiddenWidth :=
    maxHiddenWidth_comp (Φ₁.comp (idRelu d) (h₁.trans (outDim_idRelu d).symm)) Φ₂
      ((inDim_comp _ _ _).trans ((inDim_idRelu d).trans h₂.symm))
  rw [h123, h12]
  exact max_le (max_le (le_max_left _ _)
    (le_trans hid (le_trans (le_max_right _ _) (le_max_right _ _))))
    (le_trans (le_max_left _ _) (le_max_right _ _))

lemma maxHiddenWidth_sumSameLength_le {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)
    (hpos : 1 ≤ L) :
    (sumSameLength L m d Φ hL hin hout).maxHiddenWidth ≤ ∑ k : Fin n, (Φ k).maxHiddenWidth := by
  rw [maxHiddenWidth_le_iff]; intro i hi₁ hi₂
  rw [length_sumSameLength L m d Φ hL hin hout hpos] at hi₂
  rw [dimAt_sumSameLength_of_lt L m d Φ hL hin hout hi₁ hi₂]
  exact Finset.sum_le_sum fun k _ ↦ (Φ k).dimAt_le_maxHiddenWidth hi₁ (by rw [hL k]; exact hi₂)

/-- General parameter-count upper bound in terms of `Φ.maxHiddenWidth` and `Φ.hiddenLength`
for any ANN with at least one hidden layer (`1 ≤ Φ.hiddenLength`). -/
theorem paramCount_le_of_maxHiddenWidth_gen (Φ : ANN) (hh : 1 ≤ Φ.hiddenLength) :
    Φ.paramCount ≤
      Φ.maxHiddenWidth * (Φ.inDim + 1) +
        (Φ.maxHiddenWidth ^ 2 + Φ.maxHiddenWidth) * (Φ.hiddenLength - 1) +
        Φ.outDim * (Φ.maxHiddenWidth + 1) := by
  have hL : 2 ≤ Φ.length := by rw [hiddenLength_def] at hh; omega
  rw [paramCount_eq_sum_dimAt, show Φ.length = (Φ.length - 1) + 1 by omega, Finset.sum_range_succ,
    show Φ.length - 1 = (Φ.length - 2) + 1 by omega, Finset.sum_range_succ']
  have hfirst : Φ.dimAt (0 + 1) * (Φ.dimAt 0 + 1) ≤ Φ.maxHiddenWidth * (Φ.inDim + 1) := by
    rw [zero_add, dimAt_zero]
    exact Nat.mul_le_mul_right _ (Φ.dimAt_le_maxHiddenWidth le_rfl (by omega))
  have hlast : Φ.dimAt (Φ.length - 2 + 1 + 1) * (Φ.dimAt (Φ.length - 2 + 1) + 1) ≤
      Φ.outDim * (Φ.maxHiddenWidth + 1) := by
    rw [show Φ.length - 2 + 1 + 1 = Φ.length by omega, dimAt_length]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Φ.dimAt_le_maxHiddenWidth (by omega) (by omega)) 1)
  have hmid : ∑ k ∈ Finset.range (Φ.length - 2),
      Φ.dimAt (k + 1 + 1) * (Φ.dimAt (k + 1) + 1) ≤
      (Φ.maxHiddenWidth ^ 2 + Φ.maxHiddenWidth) * (Φ.hiddenLength - 1) := by
    have hcard : ∑ _k ∈ Finset.range (Φ.length - 2),
        (Φ.maxHiddenWidth ^ 2 + Φ.maxHiddenWidth) =
        (Φ.maxHiddenWidth ^ 2 + Φ.maxHiddenWidth) * (Φ.hiddenLength - 1) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hiddenLength_def, mul_comm]; congr 1
    rw [← hcard]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    calc Φ.dimAt (k + 1 + 1) * (Φ.dimAt (k + 1) + 1)
        ≤ Φ.maxHiddenWidth * (Φ.maxHiddenWidth + 1) :=
          Nat.mul_le_mul (Φ.dimAt_le_maxHiddenWidth (by omega) (by omega))
            (Nat.add_le_add_right (Φ.dimAt_le_maxHiddenWidth (by omega) (by omega)) 1)
      _ = Φ.maxHiddenWidth ^ 2 + Φ.maxHiddenWidth := by ring
  omega

/-- Parameter-count upper bound in terms of `Φ.maxHiddenWidth` and `Φ.hiddenLength` for scalar
output networks (`Φ.outDim = 1`) with `1 ≤ Φ.hiddenLength`. -/
theorem paramCount_le_of_maxHiddenWidth (Φ : ANN) (hout : Φ.outDim = 1)
    (hh : 1 ≤ Φ.hiddenLength) :
    Φ.paramCount ≤
      Φ.maxHiddenWidth * (Φ.inDim + 1) +
        (Φ.maxHiddenWidth ^ 2 + Φ.maxHiddenWidth) * (Φ.hiddenLength - 1) +
        (Φ.maxHiddenWidth + 1) := by
  simpa [hout] using Φ.paramCount_le_of_maxHiddenWidth_gen hh

/-! ### ReLU Clipping Network -/

/-- Depth-2 chain realizing `x ↦ max (-B) (min B x)` under `relu` for `0 ≤ B`. -/
def clipReluChain (B : ℝ) : ANNChain 1 1 :=
  ANNChain.cons ⟨Matrix.of fun _ _ ↦ 1, fun i ↦ if i = (0 : Fin 2) then B else -B⟩
    (ANNChain.single ⟨Matrix.of fun _ j ↦ if j = (0 : Fin 2) then 1 else -1, fun _ ↦ -B⟩)

/-- Depth-2 ReLU clipping network of hidden width `2` realizing `x ↦ max (-B) (min B x)` when
`0 ≤ B`. -/
def clipRelu (B : ℝ) : ANN :=
  ANN.mk 1 1 (clipReluChain B)

@[simp, grind =] lemma inDim_clipRelu (B : ℝ) : (clipRelu B).inDim = 1 := rfl

@[simp, grind =] lemma outDim_clipRelu (B : ℝ) : (clipRelu B).outDim = 1 := rfl

@[simp, grind =] lemma length_clipRelu (B : ℝ) : (clipRelu B).length = 2 := rfl

@[simp, grind =] lemma hiddenLength_clipRelu (B : ℝ) : (clipRelu B).hiddenLength = 1 := rfl

@[simp, grind =] lemma dimAt_clipRelu_one (B : ℝ) : (clipRelu B).dimAt 1 = 2 := rfl

@[simp, grind =] lemma paramCount_clipRelu (B : ℝ) : (clipRelu B).paramCount = 7 := rfl

@[simp, grind =] lemma maxHiddenWidth_clipRelu (B : ℝ) : (clipRelu B).maxHiddenWidth = 2 :=
  maxHiddenWidth_depthTwo _ _

/-- Realization of `ANN.clipRelu B` under `relu`: equals `max (-B) (min B (x 0))` for `0 ≤ B`. -/
@[grind =]
theorem realizeAt_clipRelu {B : ℝ} (hB : 0 ≤ B) (x : Fin 1 → ℝ) :
    (clipRelu B).realizeAt relu (inDim_clipRelu B) (outDim_clipRelu B) x 0 =
      max (-B) (min B (x 0)) := by
  have heval : (clipReluChain B).realize relu x 0 = relu (x 0 + B) - relu (x 0 - B) - B := by
    simp only [clipReluChain, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply,
      multidimAct_apply, Fin.isValue, ↓reduceIte, one_mul, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      neg_mul, ← sub_eq_add_neg]
  change (clipReluChain B).realize relu x 0 = _
  rw [heval, relu_def, relu_def]
  rcases le_total (x 0) (-B) with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_left h1]; ring
  · rcases le_total (x 0) B with h2 | h2
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_right h2, max_eq_right h1]
      ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_left h2,
        max_eq_right (by linarith)]; ring

/-- The output of `ANN.clipRelu B` lies in `[-B, B]` for every `0 ≤ B`. -/
theorem abs_realizeAt_clipRelu_le {B : ℝ} (hB : 0 ≤ B) (x : Fin 1 → ℝ) :
    |(clipRelu B).realizeAt relu (inDim_clipRelu B) (outDim_clipRelu B) x 0| ≤ B := by
  rw [realizeAt_clipRelu hB, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Clipping to `[-B, B]` is `1`-contractive toward any target `t ∈ [-B, B]`. -/
theorem abs_realizeAt_clipRelu_sub_le {B : ℝ} (hB : 0 ≤ B) (y : Fin 1 → ℝ) {t : ℝ}
    (ht : |t| ≤ B) :
    |(clipRelu B).realizeAt relu (inDim_clipRelu B) (outDim_clipRelu B) y 0 - t| ≤ |y 0 - t| := by
  rw [realizeAt_clipRelu hB]; rw [abs_le] at ht
  rcases le_total (y 0) (-B) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rcases le_total (y 0) B with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith

end ANN

/-- Two-hidden-layer ReLU clipping identity:
`-relu (B - relu x) + relu (B - relu (-x)) = max (-B) (min B x)` for `0 ≤ B`. -/
theorem relu_two_layer_clip_eq {B : ℝ} (hB : 0 ≤ B) (x : ℝ) :
    -relu (B - relu x) + relu (B - relu (-x)) = max (-B) (min B x) := by
  simp only [relu_def]
  rcases le_total x (-B) with h1 | h1
  · rw [max_eq_right (by linarith : x ≤ 0), sub_zero, max_eq_left hB,
      max_eq_left (by linarith : 0 ≤ -x), max_eq_right (by linarith : B - -x ≤ 0),
      min_eq_right (by linarith : x ≤ B), max_eq_left h1]; ring
  · rcases le_total x 0 with h2 | h2
    · rw [max_eq_right h2, sub_zero, max_eq_left hB, max_eq_left (by linarith : 0 ≤ -x),
        max_eq_left (by linarith : 0 ≤ B - -x), min_eq_right (by linarith : x ≤ B),
        max_eq_right h1]; ring
    · rcases le_total x B with h3 | h3
      · rw [max_eq_left h2, max_eq_left (by linarith : 0 ≤ B - x),
          max_eq_right (by linarith : -x ≤ 0), sub_zero, max_eq_left hB,
          min_eq_right h3, max_eq_right h1]; ring
      · rw [max_eq_left h2, max_eq_right (by linarith : B - x ≤ 0),
          max_eq_right (by linarith : -x ≤ 0), sub_zero, max_eq_left hB,
          min_eq_left h3, max_eq_right (by linarith : -B ≤ B)]; ring

/-! ### Telgarsky Sawtooth, Yarotsky Squaring, and Multiplication Networks -/

/-- Symmetric tent map `x ↦ 2 relu(x) - 4 relu(x - 1/2) + 2 relu(x - 1)`. -/
noncomputable def tentMap (x : ℝ) : ℝ :=
  2 * relu x - 4 * relu (x - 1 / 2) + 2 * relu (x - 1)

lemma tentMap_def (x : ℝ) :
    tentMap x = 2 * relu x - 4 * relu (x - 1 / 2) + 2 * relu (x - 1) := rfl

lemma tentMap_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : tentMap x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tentMap_def, relu_def, relu_def, relu_def]
  rcases le_total x (1 / 2 : ℝ) with h | h
  · rw [max_eq_left hx.1, max_eq_right (by linarith), max_eq_right (by linarith)]
    constructor <;> linarith [hx.1]
  · rw [max_eq_left hx.1, max_eq_left (by linarith), max_eq_right (by linarith [hx.2])]
    constructor <;> linarith [hx.2]

lemma sub_sq_eq_quarter_tentMap {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x - x ^ 2 = 4⁻¹ * tentMap x + 4⁻¹ * (tentMap x - (tentMap x) ^ 2) := by
  rw [tentMap_def, relu_def, relu_def, relu_def]
  rcases le_total x (1 / 2 : ℝ) with h | h
  · rw [max_eq_left hx.1, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_left hx.1, max_eq_left (by linarith), max_eq_right (by linarith [hx.2])]; ring

/-- Telgarsky `k`-fold sawtooth function `tentMap^[k]`. -/
noncomputable def sawtooth (k : ℕ) (x : ℝ) : ℝ := tentMap^[k] x

lemma sawtooth_def (k : ℕ) (x : ℝ) : sawtooth k x = tentMap^[k] x := rfl

@[simp, grind =] lemma sawtooth_zero (x : ℝ) : sawtooth 0 x = x := rfl

@[simp, grind =] lemma sawtooth_succ (k : ℕ) (x : ℝ) :
    sawtooth (k + 1) x = tentMap (sawtooth k x) := Function.iterate_succ_apply' tentMap k x

lemma sawtooth_mem_Icc (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    sawtooth k x ∈ Set.Icc (0 : ℝ) 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [sawtooth_succ]; exact tentMap_mem_Icc ih

lemma yarotsky_sum_sub_sq (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (x - ∑ k ∈ Finset.range m, (4⁻¹ : ℝ) ^ (k + 1) * sawtooth (k + 1) x) - x ^ 2 =
      (4⁻¹ : ℝ) ^ m * (sawtooth m x - (sawtooth m x) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hrec := congrArg ((4⁻¹ : ℝ) ^ m * ·) (sub_sq_eq_quarter_tentMap (sawtooth_mem_Icc m hx))
    rw [← sawtooth_succ, mul_add, ← mul_assoc, ← mul_assoc, ← pow_succ] at hrec
    linarith

namespace ANN

/-- Depth-2, width-3 chain realizing `tentMap` under `relu`. -/
noncomputable def tentChain : ANNChain 1 1 :=
  ANNChain.cons
    ⟨Matrix.of fun _ _ ↦ 1, fun i ↦ if i = (0 : Fin 3) then 0 else if i = 1 then -(1 / 2) else -1⟩
    (ANNChain.single
      ⟨Matrix.of fun _ j ↦ if j = (0 : Fin 3) then 2 else if j = 1 then -4 else 2, 0⟩)

/-- Depth-2, width-3 ReLU network realizing `tentMap`. -/
noncomputable def tentRelu : ANN := ANN.mk 1 1 tentChain

@[simp, grind =] lemma inDim_tentRelu : tentRelu.inDim = 1 := rfl

@[simp, grind =] lemma outDim_tentRelu : tentRelu.outDim = 1 := rfl

@[simp, grind =] lemma length_tentRelu : tentRelu.length = 2 := rfl

@[simp, grind =] lemma maxHiddenWidth_tentRelu : tentRelu.maxHiddenWidth = 3 :=
  maxHiddenWidth_depthTwo _ _

private lemma realize_tentChain (x : Fin 1 → ℝ) : tentChain.realize relu x 0 = tentMap (x 0) := by
  simp only [tentChain, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, multidimAct_apply, Fin.isValue, ↓reduceIte, one_mul, add_zero, Fin.reduceEq,
    ← sub_eq_add_neg, tentMap_def]
  ring

/-- `ANN.tentRelu` realizes `tentMap` under `relu`. -/
@[grind =]
theorem realizeAt_tentRelu (x : Fin 1 → ℝ) :
    tentRelu.realizeAt relu inDim_tentRelu outDim_tentRelu x 0 = tentMap (x 0) :=
  realize_tentChain x

/-- Recursive chain builder for the `k`-fold Telgarsky sawtooth network. -/
noncomputable def sawtoothChain : ℕ → ANNChain 1 1
  | 0 => ANNChain.single ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
  | k + 1 => tentChain.comp (sawtoothChain k)

/-- `k`-fold Telgarsky sawtooth ReLU network of depth `k + 1` and hidden width `≤ 3`. -/
noncomputable def sawtoothRelu (k : ℕ) : ANN := ANN.mk 1 1 (sawtoothChain k)

@[simp, grind =] lemma inDim_sawtoothRelu (k : ℕ) : (sawtoothRelu k).inDim = 1 := rfl

@[simp, grind =] lemma outDim_sawtoothRelu (k : ℕ) : (sawtoothRelu k).outDim = 1 := rfl

@[simp, grind =] lemma length_sawtoothRelu : ∀ k, (sawtoothRelu k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    have ih := length_sawtoothRelu k
    change (tentChain.comp (sawtoothChain k)).length = k + 2
    rw [ANNChain.length_comp]; change 2 + (sawtoothRelu k).length - 1 = k + 2; omega

lemma maxHiddenWidth_sawtoothRelu_le : ∀ k, (sawtoothRelu k).maxHiddenWidth ≤ 3
  | 0 => by change (matrixANN (1 : Matrix (Fin 1) (Fin 1) ℝ)).maxHiddenWidth ≤ 3; simp
  | k + 1 => by
    change (ANN.mk 1 1 (tentChain.comp (sawtoothChain k))).maxHiddenWidth ≤ 3
    rw [maxHiddenWidth_mk_comp]
    exact max_le (le_of_eq maxHiddenWidth_tentRelu) (maxHiddenWidth_sawtoothRelu_le k)

/-- `ANN.sawtoothRelu k` realizes `sawtooth k` under `relu`. -/
@[grind =]
theorem realizeAt_sawtoothRelu : ∀ (k : ℕ) (x : Fin 1 → ℝ),
    (sawtoothRelu k).realizeAt relu (inDim_sawtoothRelu k) (outDim_sawtoothRelu k) x 0 =
      sawtooth k (x 0)
  | 0, x => by change (sawtoothChain 0).realize relu x 0 = x 0; simp [sawtoothChain]
  | k + 1, x => by
    change (tentChain.comp (sawtoothChain k)).realize relu x 0 = sawtooth (k + 1) (x 0)
    rw [ANNChain.realize_comp, realize_tentChain, sawtooth_succ]
    exact congrArg tentMap (realizeAt_sawtoothRelu k x)

/-- Depth-2, width-5 chain realizing `(y, s) ↦ (tentMap y, s - c * tentMap y)`. -/
noncomputable def yarotskyStepChain (c : ℝ) : ANNChain 2 2 :=
  ANNChain.cons
    ⟨Matrix.of fun i j ↦
      if i = (0 : Fin 5) ∨ i = 1 ∨ i = 2 then (if j = (0 : Fin 2) then 1 else 0)
      else if i = 3 then (if j = 1 then 1 else 0)
      else (if j = 1 then -1 else 0),
     fun i ↦ if i = 1 then -(1 / 2) else if i = 2 then -1 else 0⟩
    (ANNChain.single
      ⟨Matrix.of fun i j ↦
        if i = (0 : Fin 2) then
          (if j = (0 : Fin 5) then 2 else if j = 1 then -4 else if j = 2 then 2 else 0)
        else
          (if j = 0 then -2 * c else if j = 1 then 4 * c else if j = 2 then -2 * c
            else if j = 3 then 1 else -1),
       0⟩)

private lemma realize_yarotskyStepChain (c : ℝ) (v : Fin 2 → ℝ) :
    (yarotskyStepChain c).realize relu v 0 = tentMap (v 0) ∧
    (yarotskyStepChain c).realize relu v 1 = v 1 - c * tentMap (v 0) := by
  have hrel := relu_sub_relu_neg (v 1)
  constructor
  · simp only [yarotskyStepChain, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, true_or, or_true, or_self, add_zero, zero_add, zero_mul, one_mul,
      ← sub_eq_add_neg, tentMap_def]
    ring
  · simp only [yarotskyStepChain, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, true_or, or_true, or_self, add_zero, zero_add, zero_mul, one_mul, neg_mul,
      ← sub_eq_add_neg, zero_sub, tentMap_def]
    linarith

/-- Recursive chain builder for the Yarotsky squaring state `(sawtooth k x, partial sum)`. -/
noncomputable def yarotskyIterChain : ℕ → ANNChain 1 2
  | 0 => ANNChain.single ⟨Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ), 0⟩
  | k + 1 => (yarotskyStepChain ((4⁻¹ : ℝ) ^ (k + 1))).comp (yarotskyIterChain k)

private lemma length_yarotskyIterChain : ∀ k, (yarotskyIterChain k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    rw [yarotskyIterChain, ANNChain.length_comp, length_yarotskyIterChain k]
    change 2 + (k + 1) - 1 = k + 2; omega

private lemma maxHiddenWidth_yarotskyIterChain_le :
    ∀ k, (ANN.mk 1 2 (yarotskyIterChain k)).maxHiddenWidth ≤ 5
  | 0 => by
    change (matrixANN (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))).maxHiddenWidth ≤ 5; simp
  | k + 1 => by
    rw [yarotskyIterChain, maxHiddenWidth_mk_comp]
    exact max_le (le_of_eq (maxHiddenWidth_depthTwo _ _)) (maxHiddenWidth_yarotskyIterChain_le k)

private lemma realize_yarotskyIterChain : ∀ (k : ℕ) (x : Fin 1 → ℝ),
    (yarotskyIterChain k).realize relu x 0 = sawtooth k (x 0) ∧
    (yarotskyIterChain k).realize relu x 1 =
      x 0 - ∑ j ∈ Finset.range k, (4⁻¹ : ℝ) ^ (j + 1) * sawtooth (j + 1) (x 0)
  | 0, x => by simp [yarotskyIterChain, Matrix.mulVec, dotProduct]
  | k + 1, x => by
    obtain ⟨ih0, ih1⟩ := realize_yarotskyIterChain k x
    have hstep := realize_yarotskyStepChain ((4⁻¹ : ℝ) ^ (k + 1))
      ((yarotskyIterChain k).realize relu x)
    constructor
    · rw [yarotskyIterChain, ANNChain.realize_comp, hstep.1, ih0, sawtooth_succ]
    · rw [yarotskyIterChain, ANNChain.realize_comp, hstep.2, ih0, ih1, Finset.sum_range_succ,
        sawtooth_succ]; ring

/-- Chain for the Yarotsky ReLU squaring network. -/
noncomputable def yarotskySquareChain (m : ℕ) : ANNChain 1 1 :=
  (ANNChain.single ⟨Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 1 then (1 : ℝ) else 0, 0⟩).comp
    (yarotskyIterChain m)

/-- Yarotsky ReLU squaring network of depth `m + 1` and hidden width `≤ 5` approximating `x ↦ x^2`
on `[0, 1]` to accuracy `4⁻¹ ^ (m + 1)`. -/
noncomputable def yarotskySquareRelu (m : ℕ) : ANN := ANN.mk 1 1 (yarotskySquareChain m)

@[simp, grind =] lemma inDim_yarotskySquareRelu (m : ℕ) : (yarotskySquareRelu m).inDim = 1 := rfl

@[simp, grind =] lemma outDim_yarotskySquareRelu (m : ℕ) : (yarotskySquareRelu m).outDim = 1 := rfl

@[simp, grind =] lemma length_yarotskySquareRelu (m : ℕ) :
    (yarotskySquareRelu m).length = m + 1 := by
  change (yarotskySquareChain m).length = m + 1
  rw [yarotskySquareChain, ANNChain.length_comp, ANNChain.length_single, length_yarotskyIterChain]
  omega

lemma maxHiddenWidth_yarotskySquareRelu_le (m : ℕ) :
    (yarotskySquareRelu m).maxHiddenWidth ≤ 5 := by
  change (ANN.mk 1 1 (yarotskySquareChain m)).maxHiddenWidth ≤ 5
  rw [yarotskySquareChain, maxHiddenWidth_mk_comp, maxHiddenWidth_mk_single, zero_max]
  exact maxHiddenWidth_yarotskyIterChain_le m

/-- Exact realization formula for `ANN.yarotskySquareRelu m`. -/
theorem realizeAt_yarotskySquareRelu (m : ℕ) (x : Fin 1 → ℝ) :
    (yarotskySquareRelu m).realizeAt relu (inDim_yarotskySquareRelu m)
      (outDim_yarotskySquareRelu m) x 0 =
      x 0 - ∑ k ∈ Finset.range m, (4⁻¹ : ℝ) ^ (k + 1) * sawtooth (k + 1) (x 0) := by
  change (yarotskySquareChain m).realize relu x 0 = _
  rw [yarotskySquareChain, ANNChain.realize_comp, ANNChain.realize_single]
  simp only [AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Pi.add_apply, Pi.zero_apply, Fin.isValue, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte,
    zero_mul, one_mul, zero_add, add_zero]
  exact (realize_yarotskyIterChain m x).2

/-- Uniform approximation error of `ANN.yarotskySquareRelu m` on `[0, 1]`. -/
theorem abs_realizeAt_yarotskySquareRelu_sub_le (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(yarotskySquareRelu m).realizeAt relu (inDim_yarotskySquareRelu m)
      (outDim_yarotskySquareRelu m) ![x] 0 - x ^ 2| ≤ (4⁻¹ : ℝ) ^ (m + 1) := by
  have hx0 : (![x] : Fin 1 → ℝ) 0 = x := rfl
  rw [realizeAt_yarotskySquareRelu, hx0, yarotsky_sum_sub_sq m hx]
  have hy := sawtooth_mem_Icc m hx
  have h0 : 0 ≤ sawtooth m x - (sawtooth m x) ^ 2 := by nlinarith [hy.1, hy.2]
  have hle : sawtooth m x - (sawtooth m x) ^ 2 ≤ 4⁻¹ := by
    nlinarith [sq_nonneg (sawtooth m x - 2⁻¹)]
  have hpow : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ m := by positivity
  rw [abs_of_nonneg (mul_nonneg hpow h0), pow_succ]
  exact mul_le_mul_of_nonneg_left hle hpow

/-- Depth-2, width-4 chain realizing `(x, y) ↦ (|x + y| / (2 B), |x - y| / (2 B))`. -/
noncomputable def absSumDiffChain (B : ℝ) : ANNChain 2 2 :=
  ANNChain.cons
    ⟨Matrix.of fun i j ↦
      if i = (0 : Fin 4) then (2 * B)⁻¹
      else if i = 1 then -(2 * B)⁻¹
      else if i = 2 then (if j = (0 : Fin 2) then (2 * B)⁻¹ else -(2 * B)⁻¹)
      else (if j = 0 then -(2 * B)⁻¹ else (2 * B)⁻¹),
     0⟩
    (ANNChain.single
      ⟨Matrix.of fun i j ↦
        if i = (0 : Fin 2) then (if j = (0 : Fin 4) ∨ j = 1 then 1 else 0)
        else (if j = 2 ∨ j = 3 then 1 else 0),
       0⟩)

private lemma relu_add_relu_neg (t : ℝ) : relu t + relu (-t) = |t| := by
  rw [relu_def, relu_def]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, max_eq_right (by linarith), add_zero, abs_of_nonneg ht]
  · rw [max_eq_right ht, max_eq_left (by linarith), zero_add, abs_of_nonpos ht]

private lemma realize_absSumDiffChain {B : ℝ} (hB : 0 < B) (v : Fin 2 → ℝ) :
    (absSumDiffChain B).realize relu v 0 = |v 0 + v 1| / (2 * B) ∧
    (absSumDiffChain B).realize relu v 1 = |v 0 - v 1| / (2 * B) := by
  have hpos : 0 < 2 * B := by linarith
  have hneg1 : -(2 * B)⁻¹ * v 0 + -(2 * B)⁻¹ * v 1 = -((2 * B)⁻¹ * (v 0 + v 1)) := by ring
  have hpos1 : (2 * B)⁻¹ * v 0 + (2 * B)⁻¹ * v 1 = (2 * B)⁻¹ * (v 0 + v 1) := by ring
  have hneg2 : -(2 * B)⁻¹ * v 0 + (2 * B)⁻¹ * v 1 = -((2 * B)⁻¹ * (v 0 - v 1)) := by ring
  have hpos2 : (2 * B)⁻¹ * v 0 + -(2 * B)⁻¹ * v 1 = (2 * B)⁻¹ * (v 0 - v 1) := by ring
  constructor
  · simp only [absSumDiffChain, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, true_or, or_true, or_self, add_zero, zero_mul, one_mul]
    rw [hpos1, hneg1, relu_add_relu_neg, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_eq_div]
  · simp only [absSumDiffChain, ANNChain.realize_cons, ANNChain.realize_single,
      AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.of_apply, Pi.add_apply, Pi.zero_apply, multidimAct_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, true_or, or_true, or_self, add_zero, zero_add, zero_mul, one_mul]
    rw [hpos2, hneg2, relu_add_relu_neg, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_eq_div]

/-- Chain for the ReLU multiplication network `mulRelu B m`. -/
noncomputable def mulReluChain (B : ℝ) (m : ℕ) : ANNChain 2 1 :=
  let sqPair := (yarotskySquareChain m).parallel₂ (yarotskySquareChain m) rfl
  let readout : ANNChain 2 1 :=
    ANNChain.single ⟨Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
      if j = 0 then B ^ 2 else -(B ^ 2), 0⟩
  (readout.comp sqPair).comp (absSumDiffChain B)

/-- ReLU multiplication network `mulRelu B m` of depth `m + 2` and hidden width `≤ 10`
approximating `(x, y) ↦ x * y` on `[-B, B]^2` via
`x * y = B^2 * ((|x + y| / (2 B))^2 - (|x - y| / (2 B))^2)`. -/
noncomputable def mulRelu (B : ℝ) (m : ℕ) : ANN := ANN.mk 2 1 (mulReluChain B m)

@[simp, grind =] lemma inDim_mulRelu (B : ℝ) (m : ℕ) : (mulRelu B m).inDim = 2 := rfl

@[simp, grind =] lemma outDim_mulRelu (B : ℝ) (m : ℕ) : (mulRelu B m).outDim = 1 := rfl

@[simp, grind =] lemma length_mulRelu (B : ℝ) (m : ℕ) : (mulRelu B m).length = m + 2 := by
  change (mulReluChain B m).length = m + 2
  rw [mulReluChain, ANNChain.length_comp, ANNChain.length_comp, ANNChain.length_single,
    ANNChain.length_parallel₂]
  have h1 : (yarotskySquareChain m).length = m + 1 := length_yarotskySquareRelu m
  have h2 : (absSumDiffChain B).length = 2 := rfl
  omega

lemma maxHiddenWidth_mulRelu_le (B : ℝ) (m : ℕ) : (mulRelu B m).maxHiddenWidth ≤ 10 := by
  change (ANN.mk 2 1 (mulReluChain B m)).maxHiddenWidth ≤ 10
  rw [mulReluChain, maxHiddenWidth_mk_comp, maxHiddenWidth_mk_comp, maxHiddenWidth_mk_single,
    zero_max]
  refine max_le ?_ (le_trans (le_of_eq (maxHiddenWidth_depthTwo _ _)) (by omega))
  exact le_trans (maxHiddenWidth_parallel₂_le (yarotskySquareRelu m) (yarotskySquareRelu m) rfl)
    (Nat.add_le_add (maxHiddenWidth_yarotskySquareRelu_le m)
      (maxHiddenWidth_yarotskySquareRelu_le m))

/-- Uniform approximation error of `ANN.mulRelu B m` on `[-B, B]^2`:
`|(mulRelu B m).realizeAt relu _ _ ![x, y] 0 - x * y| ≤ 2 * B^2 * 4⁻¹ ^ (m + 1)`. -/
theorem abs_realizeAt_mulRelu_sub_le {B : ℝ} (hB : 0 < B) (m : ℕ) {x y : ℝ}
    (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |(mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m) ![x, y] 0 - x * y| ≤
      2 * B ^ 2 * (4⁻¹ : ℝ) ^ (m + 1) := by
  set a : ℝ := |x + y| / (2 * B)
  set b : ℝ := |x - y| / (2 * B)
  have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) (by linarith),
      (div_le_one (by linarith)).mpr (le_trans (abs_add_le x y) (by linarith))⟩
  have hb : b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) (by linarith),
      (div_le_one (by linarith)).mpr (le_trans (abs_sub x y) (by linarith))⟩
  have hpol : B ^ 2 * (a ^ 2 - b ^ 2) = x * y := by
    have hBne : B ≠ 0 := ne_of_gt hB
    simp only [a, b, div_pow, sq_abs]; field_simp; ring
  have hab := realize_absSumDiffChain hB ![x, y]
  have hvec : (absSumDiffChain B).realize relu ![x, y] = Fin.append ![a] ![b] := by
    ext i; fin_cases i
    · change (absSumDiffChain B).realize relu ![x, y] 0 = a; simpa [a] using hab.1
    · change (absSumDiffChain B).realize relu ![x, y] 1 = b; simpa [b] using hab.2
  have heval : (mulRelu B m).realizeAt relu (inDim_mulRelu B m) (outDim_mulRelu B m) ![x, y] 0 =
      B ^ 2 * ((yarotskySquareChain m).realize relu ![a] 0 -
        (yarotskySquareChain m).realize relu ![b] 0) := by
    change (mulReluChain B m).realize relu ![x, y] 0 = _
    rw [mulReluChain, ANNChain.realize_comp, ANNChain.realize_comp, hvec,
      ANNChain.realize_parallel₂, ANNChain.realize_single]
    simp only [AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Pi.add_apply, Pi.zero_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      add_zero]
    change B ^ 2 * (yarotskySquareChain m).realize relu ![a] 0 +
      -(B ^ 2) * (yarotskySquareChain m).realize relu ![b] 0 = _
    ring
  rw [heval, ← hpol]
  set sa := (yarotskySquareChain m).realize relu ![a] 0
  set sb := (yarotskySquareChain m).realize relu ![b] 0
  have hdiff : B ^ 2 * (sa - sb) - B ^ 2 * (a ^ 2 - b ^ 2) =
      B ^ 2 * ((sa - a ^ 2) - (sb - b ^ 2)) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (sq_nonneg B)]
  have hea : |sa - a ^ 2| ≤ (4⁻¹ : ℝ) ^ (m + 1) := abs_realizeAt_yarotskySquareRelu_sub_le m ha
  have heb : |sb - b ^ 2| ≤ (4⁻¹ : ℝ) ^ (m + 1) := abs_realizeAt_yarotskySquareRelu_sub_le m hb
  calc B ^ 2 * |(sa - a ^ 2) - (sb - b ^ 2)|
      ≤ B ^ 2 * ((4⁻¹ : ℝ) ^ (m + 1) + (4⁻¹ : ℝ) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (le_trans (abs_sub _ _) (add_le_add hea heb)) (sq_nonneg B)
    _ = 2 * B ^ 2 * (4⁻¹ : ℝ) ^ (m + 1) := by ring

/-- Chain for clipped unit-interval multiplication. -/
noncomputable def clipMulUnitChain (m : ℕ) : ANNChain 2 1 :=
  (clipReluChain 1).comp (mulReluChain 1 m)

private lemma length_clipMulUnitChain (m : ℕ) : (clipMulUnitChain m).length = m + 3 := by
  rw [clipMulUnitChain, ANNChain.length_comp]
  have h1 : (clipReluChain 1).length = 2 := rfl
  have h2 : (mulReluChain 1 m).length = m + 2 := length_mulRelu 1 m
  omega

private lemma maxHiddenWidth_clipMulUnitChain_le (m : ℕ) :
    (ANN.mk 2 1 (clipMulUnitChain m)).maxHiddenWidth ≤ 10 := by
  rw [clipMulUnitChain, maxHiddenWidth_mk_comp]
  exact max_le (le_trans (le_of_eq (maxHiddenWidth_clipRelu 1)) (by omega))
    (maxHiddenWidth_mulRelu_le 1 m)

/-- Recursive chain builder for the `j`-fold unit-interval ReLU product network. -/
noncomputable def prodUnitReluChain : (j : ℕ) → ℕ → ANNChain j 1
  | 0, _ => ANNChain.single ⟨(0 : Matrix (Fin 1) (Fin 0) ℝ), fun _ ↦ 1⟩
  | 1, _ => ANNChain.single ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩
  | j + 2, m =>
    let prev := prodUnitReluChain (j + 1) m
    let par := prev.parallel₂ (idReluIterChain 1 (prev.length - 1))
      (by
        have hlen : (idReluIterChain 1 (prev.length - 1)).length = (prev.length - 1) + 1 :=
          length_idReluIter 1 (prev.length - 1)
        have h1 := prev.one_le_length; omega)
    (clipMulUnitChain m).comp par

/-- Iterated product network `prodUnitRelu j m` approximating `(x₀, ..., x_{j-1}) ↦ ∏ i, x i`
on `[-1, 1]^j` with output clipped to `[-1, 1]`, depth `≤ j * (m + 2) + 1`, and hidden width
`≤ 2 * j + 10`. -/
noncomputable def prodUnitRelu (j m : ℕ) : ANN := ANN.mk j 1 (prodUnitReluChain j m)

@[simp, grind =] lemma inDim_prodUnitRelu (j m : ℕ) : (prodUnitRelu j m).inDim = j := rfl

@[simp, grind =] lemma outDim_prodUnitRelu (j m : ℕ) : (prodUnitRelu j m).outDim = 1 := rfl

lemma length_prodUnitRelu_le : ∀ j m, (prodUnitRelu j m).length ≤ j * (m + 2) + 1
  | 0, _ => by simp [prodUnitRelu, prodUnitReluChain]
  | 1, _ => by simp [prodUnitRelu, prodUnitReluChain]
  | j + 2, m => by
    have ih : (prodUnitReluChain (j + 1) m).length ≤ (j + 1) * (m + 2) + 1 :=
      length_prodUnitRelu_le (j + 1) m
    have h1 := (prodUnitReluChain (j + 1) m).one_le_length
    change (prodUnitReluChain (j + 2) m).length ≤ _
    rw [prodUnitReluChain, ANNChain.length_comp, ANNChain.length_parallel₂,
      length_clipMulUnitChain]
    have hmul : (j + 2) * (m + 2) + 1 = ((j + 1) * (m + 2) + 1) + (m + 2) := by ring
    omega

lemma maxHiddenWidth_prodUnitRelu_le : ∀ j m, (prodUnitRelu j m).maxHiddenWidth ≤ 2 * j + 10
  | 0, _ => by
    change (affineANN (0 : Matrix (Fin 1) (Fin 0) ℝ) (fun _ ↦ 1)).maxHiddenWidth ≤ 10; simp
  | 1, _ => by
    change (matrixANN (1 : Matrix (Fin 1) (Fin 1) ℝ)).maxHiddenWidth ≤ 12; simp
  | j + 2, m => by
    have ih := maxHiddenWidth_prodUnitRelu_le (j + 1) m
    change (ANN.mk (j + 2) 1 (prodUnitReluChain (j + 2) m)).maxHiddenWidth ≤ _
    rw [prodUnitReluChain, maxHiddenWidth_mk_comp]
    refine max_le (le_trans (maxHiddenWidth_clipMulUnitChain_le m) (by omega)) ?_
    have hpar := maxHiddenWidth_parallel₂_le (prodUnitRelu (j + 1) m)
      (idReluIter 1 ((prodUnitRelu (j + 1) m).length - 1))
      (by rw [length_idReluIter]; have := (prodUnitRelu (j + 1) m).one_le_length; omega)
    have hid := maxHiddenWidth_idReluIter_le 1 ((prodUnitRelu (j + 1) m).length - 1)
    exact le_trans hpar (by omega)

private lemma abs_prod_le_one : ∀ {j : ℕ} (x : Fin j → ℝ),
    (∀ i, |x i| ≤ 1) → |∏ i : Fin j, x i| ≤ 1
  | 0, _, _ => by simp
  | j + 1, x, hx => by
    rw [Fin.prod_univ_castSucc, abs_mul]
    have ih := abs_prod_le_one (fun i : Fin j ↦ x i.castSucc) (fun i ↦ hx i.castSucc)
    calc |∏ i : Fin j, x i.castSucc| * |x (Fin.last j)|
        ≤ 1 * 1 := mul_le_mul ih (hx (Fin.last j)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma realize_prodUnitReluChain_spec : ∀ (j m : ℕ) (x : Fin j → ℝ),
    (∀ i, |x i| ≤ 1) →
    |(prodUnitReluChain j m).realize relu x 0| ≤ 1 ∧
    |(prodUnitReluChain j m).realize relu x 0 - ∏ i : Fin j, x i| ≤
      (j : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1))
  | 0, m, x, _ => by
    have h0 : (prodUnitReluChain 0 m).realize relu x 0 = 1 := by simp [prodUnitReluChain]
    rw [h0]; simp
  | 1, m, x, hx => by
    have h1 : (prodUnitReluChain 1 m).realize relu x 0 = x 0 := by simp [prodUnitReluChain]
    rw [h1]; refine ⟨hx 0, ?_⟩; rw [Fin.prod_univ_one, sub_self, abs_zero]; positivity
  | j + 2, m, x, hx => by
    let xInit : Fin (j + 1) → ℝ := fun i ↦ x i.castSucc
    let xLast : ℝ := x (Fin.last (j + 1))
    have hxInit : ∀ i, |xInit i| ≤ 1 := fun i ↦ hx i.castSucc
    have hxLast : |xLast| ≤ 1 := hx (Fin.last (j + 1))
    obtain ⟨ihBnd, ihErr⟩ := realize_prodUnitReluChain_spec (j + 1) m xInit hxInit
    set p : ℝ := (prodUnitReluChain (j + 1) m).realize relu xInit 0
    set P : ℝ := ∏ i : Fin (j + 1), xInit i
    have hProd : ∏ i : Fin (j + 2), x i = P * xLast := Fin.prod_univ_castSucc x
    have hPBnd : |P| ≤ 1 := abs_prod_le_one xInit hxInit
    have hPfull : |P * xLast| ≤ 1 := by
      rw [abs_mul]
      calc |P| * |xLast| ≤ 1 * 1 := mul_le_mul hPBnd hxLast (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have happ : x = Fin.append xInit ![xLast] := by
      ext i; refine Fin.lastCases ?_ (fun i₁ ↦ ?_) i
      · have hlast : Fin.last (j + 1) = Fin.natAdd (j + 1) (0 : Fin 1) := by apply Fin.ext; simp
        rw [hlast, Fin.append_right]; rfl
      · have hcast : i₁.castSucc = Fin.castAdd 1 i₁ := by apply Fin.ext; simp
        rw [hcast, Fin.append_left]; simp [xInit, hcast]
    have hpair : (prodUnitReluChain (j + 2) m).realize relu x 0 =
        (clipRelu 1).realizeAt relu (inDim_clipRelu 1) (outDim_clipRelu 1)
          ((mulRelu 1 m).realizeAt relu (inDim_mulRelu 1 m) (outDim_mulRelu 1 m)
            ![p, xLast]) 0 := by
      rw [prodUnitReluChain, ANNChain.realize_comp, happ, ANNChain.realize_parallel₂]
      have hid : (idReluIterChain 1 ((prodUnitReluChain (j + 1) m).length - 1)).realize relu
          ![xLast] = ![xLast] := realize_idReluIter 1 _ ![xLast]
      rw [hid]
      have hvec : Fin.append ((prodUnitReluChain (j + 1) m).realize relu xInit) ![xLast] =
          ![p, xLast] := by ext i; fin_cases i <;> rfl
      rw [hvec, clipMulUnitChain, ANNChain.realize_comp]; rfl
    rw [hpair, hProd]
    refine ⟨abs_realizeAt_clipRelu_le zero_le_one _, ?_⟩
    set mv := (mulRelu 1 m).realizeAt relu (inDim_mulRelu 1 m) (outDim_mulRelu 1 m) ![p, xLast]
    have hclip := abs_realizeAt_clipRelu_sub_le zero_le_one mv hPfull
    have hmul := abs_realizeAt_mulRelu_sub_le zero_lt_one m ihBnd hxLast
    have htri : |mv 0 - P * xLast| ≤ |mv 0 - p * xLast| + |p - P| * |xLast| := by
      calc |mv 0 - P * xLast|
          = |(mv 0 - p * xLast) + (p - P) * xLast| := by ring_nf
        _ ≤ |mv 0 - p * xLast| + |(p - P) * xLast| := abs_add_le _ _
        _ = |mv 0 - p * xLast| + |p - P| * |xLast| := by rw [abs_mul]
    have hstep1 : |p - P| * |xLast| ≤ ((j + 1 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) :=
      le_trans (mul_le_of_le_one_right (abs_nonneg _) hxLast) ihErr
    calc |(clipRelu 1).realizeAt relu (inDim_clipRelu 1) (outDim_clipRelu 1) mv 0 - P * xLast|
        ≤ |mv 0 - P * xLast| := hclip
      _ ≤ 2 * 1 ^ 2 * (4⁻¹ : ℝ) ^ (m + 1) +
            ((j + 1 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := le_trans htri (add_le_add hmul hstep1)
      _ = ((j + 2 : ℕ) : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := by push_cast; ring

/-- Accuracy and range bound for `ANN.prodUnitRelu j m` on `[-1, 1]^j`. -/
theorem realizeAt_prodUnitRelu_spec (j m : ℕ) (x : Fin j → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |(prodUnitRelu j m).realizeAt relu (inDim_prodUnitRelu j m) (outDim_prodUnitRelu j m) x 0| ≤ 1 ∧
    |(prodUnitRelu j m).realizeAt relu (inDim_prodUnitRelu j m) (outDim_prodUnitRelu j m) x 0 -
      ∏ i : Fin j, x i| ≤ (j : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) :=
  realize_prodUnitReluChain_spec j m x hx

/-- General `j`-fold ReLU product network on `[-B, B]^j` obtained by rescaling `prodUnitRelu`. -/
noncomputable def prodRelu (j : ℕ) (B : ℝ) (m : ℕ) : ANN :=
  scalarMul (B ^ j)
    ((prodUnitRelu j m).comp
      (matrixANN (B⁻¹ • (1 : Matrix (Fin j) (Fin j) ℝ)))
      (by rw [inDim_prodUnitRelu, outDim_matrixANN]))

@[simp, grind =] lemma inDim_prodRelu (j : ℕ) (B : ℝ) (m : ℕ) : (prodRelu j B m).inDim = j := rfl

@[simp, grind =] lemma outDim_prodRelu (j : ℕ) (B : ℝ) (m : ℕ) : (prodRelu j B m).outDim = 1 := rfl

lemma length_prodRelu_le (j : ℕ) (B : ℝ) (m : ℕ) :
    (prodRelu j B m).length ≤ j * (m + 2) + 1 := by
  have hlen : (prodRelu j B m).length = (prodUnitRelu j m).length := by
    change (scalarMul (B ^ j) ((prodUnitRelu j m).comp (matrixANN _) _)).length = _
    rw [length_scalarMul, length_comp, length_matrixANN]
    have := (prodUnitRelu j m).one_le_length; omega
  rw [hlen]; exact length_prodUnitRelu_le j m

lemma maxHiddenWidth_prodRelu_le (j : ℕ) (B : ℝ) (m : ℕ) :
    (prodRelu j B m).maxHiddenWidth ≤ 2 * j + 10 := by
  change (scalarMul (B ^ j) ((prodUnitRelu j m).comp (matrixANN _) _)).maxHiddenWidth ≤ _
  rw [maxHiddenWidth_scalarMul, maxHiddenWidth_comp, maxHiddenWidth_matrixANN, max_zero]
  exact maxHiddenWidth_prodUnitRelu_le j m

/-- Uniform approximation error of `ANN.prodRelu j B m` on `[-B, B]^j` for `0 < B`. -/
theorem abs_realizeAt_prodRelu_sub_le (j : ℕ) {B : ℝ} (hB : 0 < B) (m : ℕ) (x : Fin j → ℝ)
    (hx : ∀ i, |x i| ≤ B) :
    |(prodRelu j B m).realizeAt relu (inDim_prodRelu j B m) (outDim_prodRelu j B m) x 0 -
      ∏ i : Fin j, x i| ≤ B ^ j * (j : ℝ) * (2 * (4⁻¹ : ℝ) ^ (m + 1)) := by
  have hBne : B ≠ 0 := ne_of_gt hB
  let y : Fin j → ℝ := fun i ↦ B⁻¹ * x i
  have hy : ∀ i, |y i| ≤ 1 := fun i ↦ by
    simp only [y, abs_mul, abs_inv, abs_of_pos hB]; exact (inv_mul_le_one₀ hB).mpr (hx i)
  have hprod : B ^ j * ∏ i : Fin j, y i = ∏ i : Fin j, x i := by
    simp only [y, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hBne, one_pow, one_mul]
  have heval : (prodRelu j B m).realizeAt relu (inDim_prodRelu j B m) (outDim_prodRelu j B m) x 0 =
      B ^ j * (prodUnitRelu j m).realizeAt relu (inDim_prodUnitRelu j m) (outDim_prodUnitRelu j m)
        y 0 := by
    have hsmul := realizeAt_scalarMul (B ^ j) ((prodUnitRelu j m).comp
      (matrixANN (B⁻¹ • (1 : Matrix (Fin j) (Fin j) ℝ)))
      (by rw [inDim_prodUnitRelu, outDim_matrixANN])) relu
      (inDim_prodRelu j B m) (outDim_prodRelu j B m) x
    have hcomp := realizeAt_comp (prodUnitRelu j m)
      (matrixANN (B⁻¹ • (1 : Matrix (Fin j) (Fin j) ℝ)))
      (by rw [inDim_prodUnitRelu, outDim_matrixANN]) relu rfl rfl
      (inDim_prodUnitRelu j m) (outDim_prodUnitRelu j m) x
    have hmat :
        (matrixANN (B⁻¹ • (1 : Matrix (Fin j) (Fin j) ℝ))).realizeAt relu rfl rfl x = y := by
      change (matrixANN (B⁻¹ • (1 : Matrix (Fin j) (Fin j) ℝ))).realize relu x = y
      rw [realize_matrixANN, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
    have hfull : (prodRelu j B m).realizeAt relu (inDim_prodRelu j B m)
        (outDim_prodRelu j B m) x = B ^ j •
        (prodUnitRelu j m).realizeAt relu (inDim_prodUnitRelu j m) (outDim_prodUnitRelu j m) y :=
      hsmul.trans (congrArg (B ^ j • ·) (hcomp.trans (congrArg _ hmat)))
    exact congrFun hfull (0 : Fin 1)
  rw [heval, ← hprod, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hB) j), mul_assoc]
  exact mul_le_mul_of_nonneg_left (realizeAt_prodUnitRelu_spec j m y hy).2
    (pow_nonneg (le_of_lt hB) j)

end ANN

end NeuralNetwork
