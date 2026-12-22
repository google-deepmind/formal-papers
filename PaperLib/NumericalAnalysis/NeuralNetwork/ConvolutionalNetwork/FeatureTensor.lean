module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ConvolutionalNetwork.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Multi-Channel 2D Feature Tensors, Equivalences, and Integer-Indexed Zero-Padding

This module develops multi-channel two-dimensional feature-tensor representations on
`Fin C → Matrix (Fin H) (Fin W) ℝ`, together with equivalences to flattened coordinate vectors
(`Fin (C * H * W) → ℝ`), channel-stacked state matrices (`Matrix (Fin (C * H)) (Fin W) ℝ`), and
pixel-major layouts (`Fin H → Fin W → Fin C → ℝ`), channel concatenation, integer-indexed 2D
zero-padding (`PaperLib.NeuralNetwork.intZeroPad2D`), convolutional output dimensions
(`PaperLib.NeuralNetwork.convOutSize`), spatial shifts, constant fields, and entrywise feature
activations:

1. **Feature-tensor equivalences and channel concatenation**:
   `PaperLib.NeuralNetwork.feature2DIndexEquiv`, `PaperLib.NeuralNetwork.feature2DVectorEquiv`,
   `PaperLib.NeuralNetwork.feature2DMatrixEquiv`, `PaperLib.NeuralNetwork.feature2DPixelEquiv`,
   `PaperLib.NeuralNetwork.concatChannels2D`, `PaperLib.NeuralNetwork.concatChannels2DEquiv`,
   `PaperLib.NeuralNetwork.rowStackFinEquiv`, and the row-stacking compatibility theorem
   `PaperLib.NeuralNetwork.feature2DMatrixEquiv_concatChannels2D`.
2. **Integer-indexed 2D zero-padding and output dimensions**:
   `PaperLib.NeuralNetwork.intZeroPad2D` extending `Matrix (Fin H) (Fin W) ℝ` to `ℤ × ℤ`, its
   bridge `PaperLib.NeuralNetwork.zeroPad2D_feature2DPixelEquiv` to
   `PaperLib.NeuralNetwork.zeroPad2D`, and `PaperLib.NeuralNetwork.convOutSize` with bridges to
   `PaperLib.NeuralNetwork.validOutDim` and `PaperLib.NeuralNetwork.samePadTotal`.
3. **Spatial shifts, constant fields, and activations**: `PaperLib.NeuralNetwork.shiftFeature2D`,
   `PaperLib.NeuralNetwork.constFeature2D`, and `PaperLib.NeuralNetwork.actFeature2D`.

## Main definitions

- Feature-tensor equivalences and channel concatenation:
  `PaperLib.NeuralNetwork.feature2DIndexEquiv`, `PaperLib.NeuralNetwork.feature2DVectorEquiv`,
  `PaperLib.NeuralNetwork.feature2DMatrixEquiv`, `PaperLib.NeuralNetwork.feature2DPixelEquiv`,
  `PaperLib.NeuralNetwork.concatChannels2D`, `PaperLib.NeuralNetwork.concatChannels2DEquiv`,
  `PaperLib.NeuralNetwork.rowStackFinEquiv`.
- Integer-indexed zero-padding and output dimensions:
  `PaperLib.NeuralNetwork.intZeroPad2D`, `PaperLib.NeuralNetwork.convOutSize`.
- Spatial feature operators and activations:
  `PaperLib.NeuralNetwork.shiftFeature2D`, `PaperLib.NeuralNetwork.constFeature2D`,
  `PaperLib.NeuralNetwork.actFeature2D`.

## Main results

- Equivalences and row-stacking compatibility:
  `PaperLib.NeuralNetwork.continuous_feature2DVectorEquiv`,
  `PaperLib.NeuralNetwork.continuous_feature2DVectorEquiv_symm`,
  `PaperLib.NeuralNetwork.feature2DVectorEquiv_finProdFinEquiv`,
  `PaperLib.NeuralNetwork.continuous_feature2DMatrixEquiv`,
  `PaperLib.NeuralNetwork.continuous_feature2DMatrixEquiv_symm`,
  `PaperLib.NeuralNetwork.continuous_feature2DPixelEquiv`,
  `PaperLib.NeuralNetwork.continuous_feature2DPixelEquiv_symm`,
  `PaperLib.NeuralNetwork.continuous_concatChannels2D`,
  `PaperLib.NeuralNetwork.feature2DMatrixEquiv_concatChannels2D`.
- Integer-indexed zero-padding and output dimensions:
  `PaperLib.NeuralNetwork.intZeroPad2D_of_inBounds`,
  `PaperLib.NeuralNetwork.intZeroPad2D_of_outOfBounds`,
  `PaperLib.NeuralNetwork.intZeroPad2D_natCast`,
  `PaperLib.NeuralNetwork.continuous_intZeroPad2D`,
  `PaperLib.NeuralNetwork.zeroPad2D_feature2DPixelEquiv`,
  `PaperLib.NeuralNetwork.convOutSize_zero_stride`,
  `PaperLib.NeuralNetwork.convOutSize_pos_iff`,
  `PaperLib.NeuralNetwork.convOutSize_same_odd`,
  `PaperLib.NeuralNetwork.convOutSize_valid_unit_stride`,
  `PaperLib.NeuralNetwork.convOutSize_valid_unit_stride_eq_validOutDim`,
  `PaperLib.NeuralNetwork.convOutSize_padded_unit_stride_eq_validOutDim`,
  `PaperLib.NeuralNetwork.convOutSize_same_odd_eq_validOutDim`.
- Spatial feature operators and activations:
  `PaperLib.NeuralNetwork.intZeroPad2D_shiftFeature2D`,
  `PaperLib.NeuralNetwork.actFeature2D_id`, `PaperLib.NeuralNetwork.actFeature2D_comp`,
  `PaperLib.NeuralNetwork.continuous_actFeature2D`,
  `PaperLib.NeuralNetwork.feature2DVectorEquiv_actFeature2D`.

## References

- S. G. Mallat, *A Wavelet Tour of Signal Processing*, Academic Press, San Diego, CA, 1999,
  `doi:10.1016/b978-0-12-466606-1.x5000-4`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`.
- D.-X. Zhou, *Universality of deep convolutional neural networks*, Appl. Comput. Harmon. Anal.
  **48** (2019), 787–794, `doi:10.1016/j.acha.2019.06.004`.
- C. F. Higham and D. J. Higham, *Deep Learning: An Introduction for Applied Mathematicians*,
  SIAM Review (2019), `doi:10.1137/18m1165748`.
* Ali Vaziri, Huazhen Fang, *Optimal Inferential Control of Convolutional Neural Networks*,
  arXiv:2410.09663 (2024) (source licensed under CC BY 4.0).
-/

public section

section
open NeuralNetwork

namespace PaperLib.NeuralNetwork

/-! ### Multi-Channel 2D Feature Tensors and Linear Equivalences -/

section FeatureEquivalences

/-- Row-major index bijection `(Fin C × Fin H × Fin W) ≃ Fin (C * H * W)` sending `(c, i, j)`
to `finProdFinEquiv (finProdFinEquiv (c, i), j)`, with numerical value `(c * H + i) * W + j`. -/
def feature2DIndexEquiv (C H W : ℕ) : (Fin C × Fin H × Fin W) ≃ Fin (C * H * W) :=
  ((Equiv.prodAssoc (Fin C) (Fin H) (Fin W)).symm.trans
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin W)))).trans finProdFinEquiv

lemma feature2DIndexEquiv_def (C H W : ℕ) (c : Fin C) (i : Fin H) (j : Fin W) :
    feature2DIndexEquiv C H W (c, i, j) = finProdFinEquiv (finProdFinEquiv (c, i), j) := by
  rfl

/-- Linear equivalence flattening a `C`-channel `H × W` feature tensor
`Fin C → Matrix (Fin H) (Fin W) ℝ` into a row-major coordinate vector `Fin (C * H * W) → ℝ`. -/
def feature2DVectorEquiv (C H W : ℕ) :
    (Fin C → Matrix (Fin H) (Fin W) ℝ) ≃ₗ[ℝ] (Fin (C * H * W) → ℝ) where
  toFun x p :=
    let q := (feature2DIndexEquiv C H W).symm p
    x q.1 q.2.1 q.2.2
  invFun v c := Matrix.of fun i j ↦ v (feature2DIndexEquiv C H W (c, i, j))
  left_inv x := by ext c i j; simp [Matrix.of_apply]
  right_inv v := by ext p; simp [Matrix.of_apply]
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl

@[simp, grind =]
lemma feature2DVectorEquiv_apply (C H W : ℕ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ)
    (p : Fin (C * H * W)) :
    feature2DVectorEquiv C H W x p =
      x ((feature2DIndexEquiv C H W).symm p).1
        ((feature2DIndexEquiv C H W).symm p).2.1
        ((feature2DIndexEquiv C H W).symm p).2.2 := by
  rfl

@[simp, grind =]
lemma feature2DVectorEquiv_symm_apply (C H W : ℕ) (v : Fin (C * H * W) → ℝ)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    (feature2DVectorEquiv C H W).symm v c i j = v (feature2DIndexEquiv C H W (c, i, j)) := by
  rfl

/-- Evaluating `feature2DVectorEquiv C H W x` at `feature2DIndexEquiv C H W (c, i, j)` recovers
entry `x c i j`. -/
@[grind =]
lemma feature2DVectorEquiv_indexEquiv (C H W : ℕ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    feature2DVectorEquiv C H W x (feature2DIndexEquiv C H W (c, i, j)) = x c i j := by
  simp

/-- Row-major vectorization `feature2DVectorEquiv C H W` is continuous. -/
theorem continuous_feature2DVectorEquiv (C H W : ℕ) :
    Continuous (feature2DVectorEquiv C H W) :=
  continuous_pi fun p ↦
    (continuous_apply ((feature2DIndexEquiv C H W).symm p).1).matrix_elem
      ((feature2DIndexEquiv C H W).symm p).2.1 ((feature2DIndexEquiv C H W).symm p).2.2

/-- Unflattening `(feature2DVectorEquiv C H W).symm` is continuous. -/
theorem continuous_feature2DVectorEquiv_symm (C H W : ℕ) :
    Continuous (feature2DVectorEquiv C H W).symm :=
  continuous_pi fun c ↦ continuous_matrix fun i j ↦
    continuous_apply (feature2DIndexEquiv C H W (c, i, j))

/-- Linear equivalence packing a `C`-channel `H × W` feature tensor
`Fin C → Matrix (Fin H) (Fin W) ℝ` vertically along the row axis into a single
`Matrix (Fin (C * H)) (Fin W) ℝ`. -/
def feature2DMatrixEquiv (C H W : ℕ) :
    (Fin C → Matrix (Fin H) (Fin W) ℝ) ≃ₗ[ℝ] Matrix (Fin (C * H)) (Fin W) ℝ where
  toFun x := Matrix.of fun r j ↦ x (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 j
  invFun M c := Matrix.of fun i j ↦ M (finProdFinEquiv (c, i)) j
  left_inv x := by
    ext c i j
    change x (finProdFinEquiv.symm (finProdFinEquiv (c, i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (c, i))).2 j = x c i j
    rw [Equiv.symm_apply_apply]
  right_inv M := by
    ext r j
    change M (finProdFinEquiv (finProdFinEquiv.symm r)) j = M r j
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := by ext r j; rfl
  map_smul' _ _ := by ext r j; rfl

@[simp, grind =]
lemma feature2DMatrixEquiv_apply (C H W : ℕ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ)
    (r : Fin (C * H)) (j : Fin W) :
    feature2DMatrixEquiv C H W x r j =
      x (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 j := by
  rfl

@[simp, grind =]
lemma feature2DMatrixEquiv_symm_apply (C H W : ℕ) (M : Matrix (Fin (C * H)) (Fin W) ℝ)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    (feature2DMatrixEquiv C H W).symm M c i j = M (finProdFinEquiv (c, i)) j := by
  rfl

/-- Evaluating `feature2DMatrixEquiv C H W x` at `(finProdFinEquiv (c, i), j)` recovers
`x c i j`. -/
@[grind =]
lemma feature2DMatrixEquiv_finProdFinEquiv (C H W : ℕ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    feature2DMatrixEquiv C H W x (finProdFinEquiv (c, i)) j = x c i j := by
  change x (finProdFinEquiv.symm (finProdFinEquiv (c, i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (c, i))).2 j = x c i j
  rw [Equiv.symm_apply_apply]

/-- Compatibility of `feature2DVectorEquiv` and `feature2DMatrixEquiv`: flattening `x` and
indexing at `finProdFinEquiv (r, j)` recovers entry `(r, j)` of `feature2DMatrixEquiv C H W x`. -/
theorem feature2DVectorEquiv_finProdFinEquiv (C H W : ℕ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ)
    (r : Fin (C * H)) (j : Fin W) :
    feature2DVectorEquiv C H W x (finProdFinEquiv (r, j)) =
      feature2DMatrixEquiv C H W x r j := by
  obtain ⟨⟨c, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [feature2DMatrixEquiv_finProdFinEquiv]
  exact feature2DVectorEquiv_indexEquiv C H W x c i j

/-- Matrix-state channel packing `feature2DMatrixEquiv C H W` is continuous. -/
theorem continuous_feature2DMatrixEquiv (C H W : ℕ) :
    Continuous (feature2DMatrixEquiv C H W) :=
  continuous_matrix fun r j ↦
    (continuous_apply (finProdFinEquiv.symm r).1).matrix_elem (finProdFinEquiv.symm r).2 j

/-- Unpacking `(feature2DMatrixEquiv C H W).symm` is continuous. -/
theorem continuous_feature2DMatrixEquiv_symm (C H W : ℕ) :
    Continuous (feature2DMatrixEquiv C H W).symm :=
  continuous_pi fun c ↦ continuous_matrix fun i j ↦
    continuous_id.matrix_elem (finProdFinEquiv (c, i)) j

/-- Linear equivalence reindexing a channel-first `Fin C → Matrix (Fin H) (Fin W) ℝ` feature
tensor into the pixel-major layout `Fin H → Fin W → Fin C → ℝ`. -/
def feature2DPixelEquiv (C H W : ℕ) :
    (Fin C → Matrix (Fin H) (Fin W) ℝ) ≃ₗ[ℝ] (Fin H → Fin W → Fin C → ℝ) where
  toFun x i j c := x c i j
  invFun y c := Matrix.of fun i j ↦ y i j c
  left_inv x := by ext c i j; rfl
  right_inv y := by ext i j c; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma feature2DPixelEquiv_def (C H W : ℕ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    feature2DPixelEquiv C H W x = fun i j c ↦ x c i j := by
  rfl

@[simp, grind =]
lemma feature2DPixelEquiv_apply (C H W : ℕ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ)
    (i : Fin H) (j : Fin W) (c : Fin C) :
    feature2DPixelEquiv C H W x i j c = x c i j := by
  rfl

@[simp, grind =]
lemma feature2DPixelEquiv_symm_apply (C H W : ℕ) (y : Fin H → Fin W → Fin C → ℝ)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    (feature2DPixelEquiv C H W).symm y c i j = y i j c := by
  rfl

/-- Pixel-major reindexing `feature2DPixelEquiv C H W` is continuous. -/
theorem continuous_feature2DPixelEquiv (C H W : ℕ) :
    Continuous (feature2DPixelEquiv C H W) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun c ↦
    (continuous_apply c).matrix_elem i j

/-- Inverse pixel-major reindexing `(feature2DPixelEquiv C H W).symm` is continuous. -/
theorem continuous_feature2DPixelEquiv_symm (C H W : ℕ) :
    Continuous (feature2DPixelEquiv C H W).symm :=
  continuous_pi fun c ↦ continuous_matrix fun i j ↦
    (continuous_apply c).comp ((continuous_apply j).comp (continuous_apply i))

section Concat
variable {C₁ C₂ H W : ℕ}

/-- Concatenate a `C₁`-channel feature tensor `x` and a `C₂`-channel feature tensor `u` on a
common `H × W` spatial grid into a `(C₁ + C₂)`-channel feature tensor via `Fin.addCases`. -/
def concatChannels2D
    (x : Fin C₁ → Matrix (Fin H) (Fin W) ℝ) (u : Fin C₂ → Matrix (Fin H) (Fin W) ℝ) :
    Fin (C₁ + C₂) → Matrix (Fin H) (Fin W) ℝ :=
  Fin.addCases x u

lemma concatChannels2D_def
    (x : Fin C₁ → Matrix (Fin H) (Fin W) ℝ) (u : Fin C₂ → Matrix (Fin H) (Fin W) ℝ) :
    concatChannels2D x u = Fin.addCases x u := by rfl

@[simp, grind =]
lemma concatChannels2D_castAdd
    (x : Fin C₁ → Matrix (Fin H) (Fin W) ℝ) (u : Fin C₂ → Matrix (Fin H) (Fin W) ℝ)
    (c : Fin C₁) :
    concatChannels2D x u (Fin.castAdd C₂ c) = x c := by
  exact Fin.addCases_left c

@[simp, grind =]
lemma concatChannels2D_natAdd
    (x : Fin C₁ → Matrix (Fin H) (Fin W) ℝ) (u : Fin C₂ → Matrix (Fin H) (Fin W) ℝ)
    (c : Fin C₂) :
    concatChannels2D x u (Fin.natAdd C₁ c) = u c := by
  exact Fin.addCases_right c

@[simp, grind =]
lemma concatChannels2D_zero :
    concatChannels2D (0 : Fin C₁ → Matrix (Fin H) (Fin W) ℝ)
      (0 : Fin C₂ → Matrix (Fin H) (Fin W) ℝ) = 0 := by
  ext c i j; refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c <;> simp

@[simp, grind =]
lemma concatChannels2D_add
    (x₁ x₂ : Fin C₁ → Matrix (Fin H) (Fin W) ℝ) (u₁ u₂ : Fin C₂ → Matrix (Fin H) (Fin W) ℝ) :
    concatChannels2D (x₁ + x₂) (u₁ + u₂) = concatChannels2D x₁ u₁ + concatChannels2D x₂ u₂ := by
  ext c i j; refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c <;> simp

@[simp, grind =]
lemma concatChannels2D_smul (r : ℝ)
    (x : Fin C₁ → Matrix (Fin H) (Fin W) ℝ) (u : Fin C₂ → Matrix (Fin H) (Fin W) ℝ) :
    concatChannels2D (r • x) (r • u) = r • concatChannels2D x u := by
  ext c i j; refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c <;> simp

/-- Channel concatenation `(x, u) ↦ concatChannels2D x u` is jointly continuous. -/
theorem continuous_concatChannels2D :
    Continuous fun p : (Fin C₁ → Matrix (Fin H) (Fin W) ℝ) ×
      (Fin C₂ → Matrix (Fin H) (Fin W) ℝ) ↦ concatChannels2D p.1 p.2 := by
  refine continuous_pi fun c ↦ Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c
  · have hfun : (fun p : (Fin C₁ → Matrix (Fin H) (Fin W) ℝ) ×
        (Fin C₂ → Matrix (Fin H) (Fin W) ℝ) ↦ concatChannels2D p.1 p.2 (Fin.castAdd C₂ c₁)) =
        fun p ↦ p.1 c₁ := funext fun p ↦ concatChannels2D_castAdd p.1 p.2 c₁
    rw [hfun]
    exact (continuous_apply c₁).comp continuous_fst
  · have hfun : (fun p : (Fin C₁ → Matrix (Fin H) (Fin W) ℝ) ×
        (Fin C₂ → Matrix (Fin H) (Fin W) ℝ) ↦ concatChannels2D p.1 p.2 (Fin.natAdd C₁ c₂)) =
        fun p ↦ p.2 c₂ := funext fun p ↦ concatChannels2D_natAdd p.1 p.2 c₂
    rw [hfun]
    exact (continuous_apply c₂).comp continuous_snd

end Concat

/-- Channel concatenation `concatChannels2D` bundled as a linear equivalence between the product
feature space and `Fin (C₁ + C₂) → Matrix (Fin H) (Fin W) ℝ`. -/
def concatChannels2DEquiv (C₁ C₂ H W : ℕ) :
    ((Fin C₁ → Matrix (Fin H) (Fin W) ℝ) × (Fin C₂ → Matrix (Fin H) (Fin W) ℝ)) ≃ₗ[ℝ]
      (Fin (C₁ + C₂) → Matrix (Fin H) (Fin W) ℝ) where
  toFun p := concatChannels2D p.1 p.2
  invFun z := (fun c₁ ↦ z (Fin.castAdd C₂ c₁), fun c₂ ↦ z (Fin.natAdd C₁ c₂))
  left_inv p := by ext c i j <;> simp
  right_inv z := by
    ext c i j; refine Fin.addCases (fun c₁ ↦ ?_) (fun c₂ ↦ ?_) c <;> simp
  map_add' p q := concatChannels2D_add p.1 q.1 p.2 q.2
  map_smul' r p := concatChannels2D_smul r p.1 p.2

@[simp, grind =]
lemma concatChannels2DEquiv_apply (C₁ C₂ H W : ℕ)
    (p : (Fin C₁ → Matrix (Fin H) (Fin W) ℝ) × (Fin C₂ → Matrix (Fin H) (Fin W) ℝ)) :
    concatChannels2DEquiv C₁ C₂ H W p = concatChannels2D p.1 p.2 := by rfl

@[simp, grind =]
lemma concatChannels2DEquiv_symm_apply (C₁ C₂ H W : ℕ)
    (z : Fin (C₁ + C₂) → Matrix (Fin H) (Fin W) ℝ) :
    (concatChannels2DEquiv C₁ C₂ H W).symm z =
      (fun c₁ ↦ z (Fin.castAdd C₂ c₁), fun c₂ ↦ z (Fin.natAdd C₁ c₂)) := by rfl

/-- Row-block index equivalence `Fin (C₁ * H) ⊕ Fin (C₂ * H) ≃ Fin ((C₁ + C₂) * H)` induced by
`finSumFinEquiv` and right distributivity `(C₁ + C₂) * H = C₁ * H + C₂ * H`. -/
def rowStackFinEquiv (C₁ C₂ H : ℕ) : Fin (C₁ * H) ⊕ Fin (C₂ * H) ≃ Fin ((C₁ + C₂) * H) :=
  finSumFinEquiv.trans (finCongr (Nat.add_mul C₁ C₂ H).symm)

lemma rowStackFinEquiv_def (C₁ C₂ H : ℕ) :
    rowStackFinEquiv C₁ C₂ H = finSumFinEquiv.trans (finCongr (Nat.add_mul C₁ C₂ H).symm) := by
  rfl

@[simp, grind =]
lemma rowStackFinEquiv_inl {C₁ C₂ H : ℕ} (r : Fin (C₁ * H)) :
    rowStackFinEquiv C₁ C₂ H (Sum.inl r) =
      (Fin.castAdd (C₂ * H) r).cast (Nat.add_mul C₁ C₂ H).symm := by rfl

@[simp, grind =]
lemma rowStackFinEquiv_inr {C₁ C₂ H : ℕ} (r : Fin (C₂ * H)) :
    rowStackFinEquiv C₁ C₂ H (Sum.inr r) =
      (Fin.natAdd (C₁ * H) r).cast (Nat.add_mul C₁ C₂ H).symm := by rfl

/-- Under `feature2DMatrixEquiv`, channel concatenation `concatChannels2D x u` coincides
identically with vertical row-stacking `Matrix.fromRows` reindexed along `rowStackFinEquiv`. -/
theorem feature2DMatrixEquiv_concatChannels2D {C₁ C₂ H W : ℕ}
    (x : Fin C₁ → Matrix (Fin H) (Fin W) ℝ) (u : Fin C₂ → Matrix (Fin H) (Fin W) ℝ) :
    feature2DMatrixEquiv (C₁ + C₂) H W (concatChannels2D x u) =
      (Matrix.fromRows (feature2DMatrixEquiv C₁ H W x) (feature2DMatrixEquiv C₂ H W u)).reindex
        (rowStackFinEquiv C₁ C₂ H) (Equiv.refl (Fin W)) := by
  ext r j
  obtain ⟨s, rfl⟩ := (rowStackFinEquiv C₁ C₂ H).surjective r
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.refl_symm,
    Equiv.refl_apply]
  rcases s with r₁ | r₂
  · obtain ⟨⟨c₁, i⟩, rfl⟩ := finProdFinEquiv.surjective r₁
    have hidx : rowStackFinEquiv C₁ C₂ H (Sum.inl (finProdFinEquiv (c₁, i))) =
        finProdFinEquiv (Fin.castAdd C₂ c₁, i) := by ext; simp
    rw [hidx, feature2DMatrixEquiv_finProdFinEquiv, concatChannels2D_castAdd,
      Matrix.fromRows_apply_inl, feature2DMatrixEquiv_finProdFinEquiv]
  · obtain ⟨⟨c₂, i⟩, rfl⟩ := finProdFinEquiv.surjective r₂
    have hidx : rowStackFinEquiv C₁ C₂ H (Sum.inr (finProdFinEquiv (c₂, i))) =
        finProdFinEquiv (Fin.natAdd C₁ c₂, i) := by
      ext
      dsimp [rowStackFinEquiv, finSumFinEquiv, finProdFinEquiv]
      ring
    rw [hidx, feature2DMatrixEquiv_finProdFinEquiv, concatChannels2D_natAdd,
      Matrix.fromRows_apply_inr, feature2DMatrixEquiv_finProdFinEquiv]

end FeatureEquivalences

/-! ### Integer-Indexed Zero-Padding and Output Dimensions -/

section IntZeroPadAndOutSize

section IntZeroPad
variable {H W : ℕ}

/-- Safe integer-indexed two-dimensional zero-padding of `M : Matrix (Fin H) (Fin W) ℝ`,
returning `M ⟨r.toNat, _⟩ ⟨c.toNat, _⟩` when `0 ≤ r < H` and `0 ≤ c < W`, and `0` otherwise. -/
def intZeroPad2D (M : Matrix (Fin H) (Fin W) ℝ) (r c : ℤ) : ℝ :=
  if h : 0 ≤ r ∧ r < (H : ℤ) ∧ 0 ≤ c ∧ c < (W : ℤ) then
    M ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩
  else
    0

lemma intZeroPad2D_def (M : Matrix (Fin H) (Fin W) ℝ) (r c : ℤ) :
    intZeroPad2D M r c =
      if h : 0 ≤ r ∧ r < (H : ℤ) ∧ 0 ≤ c ∧ c < (W : ℤ) then
        M ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩
      else 0 := by rfl

/-- Inside `[0, H) × [0, W)`, `intZeroPad2D M r c` evaluates to
`M ⟨r.toNat, _⟩ ⟨c.toNat, _⟩`. -/
lemma intZeroPad2D_of_inBounds (M : Matrix (Fin H) (Fin W) ℝ) {r c : ℤ}
    (hr₀ : 0 ≤ r) (hr₁ : r < (H : ℤ)) (hc₀ : 0 ≤ c) (hc₁ : c < (W : ℤ)) :
    intZeroPad2D M r c = M ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩ := by
  exact dite_eq_left ⟨hr₀, hr₁, hc₀, hc₁⟩

/-- Outside `[0, H) × [0, W)`, `intZeroPad2D M r c` vanishes. -/
theorem intZeroPad2D_of_outOfBounds (M : Matrix (Fin H) (Fin W) ℝ) {r c : ℤ}
    (h : ¬ (0 ≤ r ∧ r < (H : ℤ) ∧ 0 ≤ c ∧ c < (W : ℤ))) :
    intZeroPad2D M r c = 0 := by
  exact dite_eq_right h

/-- On valid grid coordinates `(i, j) : Fin H × Fin W`, `intZeroPad2D` recovers `M i j`. -/
@[simp, grind =]
theorem intZeroPad2D_natCast (M : Matrix (Fin H) (Fin W) ℝ) (i : Fin H) (j : Fin W) :
    intZeroPad2D M (i.val : ℤ) (j.val : ℤ) = M i j := by
  simp [intZeroPad2D_of_inBounds M (Int.natCast_nonneg i.val) (Int.ofNat_lt.mpr i.isLt)
    (Int.natCast_nonneg j.val) (Int.ofNat_lt.mpr j.isLt)]

/-- Zero-padding the zero matrix vanishes everywhere on `ℤ × ℤ`. -/
@[simp, grind =]
theorem intZeroPad2D_zero (r c : ℤ) :
    intZeroPad2D (0 : Matrix (Fin H) (Fin W) ℝ) r c = 0 := by
  by_cases h : 0 ≤ r ∧ r < (H : ℤ) ∧ 0 ≤ c ∧ c < (W : ℤ) <;> simp [intZeroPad2D, h]

/-- Integer-indexed zero-padding `intZeroPad2D` is additive in the input matrix `M`. -/
@[simp, grind =]
theorem intZeroPad2D_add (M N : Matrix (Fin H) (Fin W) ℝ) (r c : ℤ) :
    intZeroPad2D (M + N) r c = intZeroPad2D M r c + intZeroPad2D N r c := by
  by_cases h : 0 ≤ r ∧ r < (H : ℤ) ∧ 0 ≤ c ∧ c < (W : ℤ) <;> simp [intZeroPad2D, h]

/-- Integer-indexed zero-padding `intZeroPad2D` is homogeneous under real scalar
multiplication. -/
@[simp, grind =]
theorem intZeroPad2D_smul (a : ℝ) (M : Matrix (Fin H) (Fin W) ℝ) (r c : ℤ) :
    intZeroPad2D (a • M) r c = a * intZeroPad2D M r c := by
  by_cases h : 0 ≤ r ∧ r < (H : ℤ) ∧ 0 ≤ c ∧ c < (W : ℤ) <;> simp [intZeroPad2D, h]

/-- For every lattice coordinate `(r, c) : ℤ × ℤ`, `M ↦ intZeroPad2D M r c` is continuous. -/
theorem continuous_intZeroPad2D (r c : ℤ) :
    Continuous fun M : Matrix (Fin H) (Fin W) ℝ ↦ intZeroPad2D M r c := by
  by_cases h : 0 ≤ r ∧ r < (H : ℤ) ∧ 0 ≤ c ∧ c < (W : ℤ)
  · have hfun : (fun M : Matrix (Fin H) (Fin W) ℝ ↦ intZeroPad2D M r c) =
        fun M ↦ M ⟨r.toNat, by omega⟩ ⟨c.toNat, by omega⟩ :=
      funext fun M ↦ dite_eq_left h
    rw [hfun]
    exact continuous_id.matrix_elem _ _
  · have hfun : (fun M : Matrix (Fin H) (Fin W) ℝ ↦ intZeroPad2D M r c) = fun _ ↦ 0 :=
      funext fun M ↦ dite_eq_right h
    rw [hfun]
    exact continuous_const

end IntZeroPad

/-- Exact bridge relating buffer zero-padding `zeroPad2D` on `Fin inH → Fin inW → Fin ch → ℝ`
to integer-indexed zero-padding `intZeroPad2D` via `feature2DPixelEquiv`. -/
@[grind =]
theorem zeroPad2D_feature2DPixelEquiv (padTop padLeft outH outW : ℕ)
    {inH inW ch : ℕ} (x : Fin ch → Matrix (Fin inH) (Fin inW) ℝ)
    (r : Fin outH) (s : Fin outW) (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW (feature2DPixelEquiv ch inH inW x) r s c =
      intZeroPad2D (x c) ((r.val : ℤ) - (padTop : ℤ)) ((s.val : ℤ) - (padLeft : ℤ)) := by
  by_cases h : padTop ≤ r.val ∧ r.val < padTop + inH ∧ padLeft ≤ s.val ∧ s.val < padLeft + inW
  · have hz : 0 ≤ (r.val : ℤ) - (padTop : ℤ) ∧ (r.val : ℤ) - (padTop : ℤ) < (inH : ℤ) ∧
        0 ≤ (s.val : ℤ) - (padLeft : ℤ) ∧ (s.val : ℤ) - (padLeft : ℤ) < (inW : ℤ) := by omega
    rw [zeroPad2D_apply, dite_eq_left h, feature2DPixelEquiv_apply,
      intZeroPad2D_of_inBounds (x c) hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
    congr 1 <;> ext <;> dsimp <;> omega
  · have hz : ¬ (0 ≤ (r.val : ℤ) - (padTop : ℤ) ∧ (r.val : ℤ) - (padTop : ℤ) < (inH : ℤ) ∧
        0 ≤ (s.val : ℤ) - (padLeft : ℤ) ∧ (s.val : ℤ) - (padLeft : ℤ) < (inW : ℤ)) := by omega
    rw [zeroPad2D_apply, dite_eq_right h, intZeroPad2D_of_outOfBounds (x c) hz]

/-- Spatial output dimension `(inSize + 2 * pad - kernel) / stride + 1` of a 1D/2D axis of a
convolutional layer, guarded to return `0` when `stride = 0` or `inSize + 2 * pad < kernel`. -/
def convOutSize (inSize pad kernel stride : ℕ) : ℕ :=
  if 0 < stride ∧ kernel ≤ inSize + 2 * pad then
    (inSize + 2 * pad - kernel) / stride + 1
  else
    0

lemma convOutSize_def (inSize pad kernel stride : ℕ) :
    convOutSize inSize pad kernel stride =
      if 0 < stride ∧ kernel ≤ inSize + 2 * pad then
        (inSize + 2 * pad - kernel) / stride + 1
      else 0 := by rfl

/-- When `stride = 0`, `convOutSize` is guarded to return `0`. -/
@[simp, grind =]
theorem convOutSize_zero_stride (inSize pad kernel : ℕ) :
    convOutSize inSize pad kernel 0 = 0 := by rfl

/-- Explicit quotient formula for `convOutSize` when `0 < stride` and
`kernel ≤ inSize + 2 * pad`. -/
lemma convOutSize_of_pos_of_le {inSize pad kernel stride : ℕ}
    (hs : 0 < stride) (hk : kernel ≤ inSize + 2 * pad) :
    convOutSize inSize pad kernel stride = (inSize + 2 * pad - kernel) / stride + 1 := by
  exact ite_eq_left ⟨hs, hk⟩

/-- When the kernel exceeds the padded input size, `convOutSize` returns `0`. -/
lemma convOutSize_eq_zero_of_gt {inSize pad kernel stride : ℕ}
    (hk : inSize + 2 * pad < kernel) :
    convOutSize inSize pad kernel stride = 0 := by
  exact ite_eq_right fun h ↦ Nat.not_le_of_gt hk h.2

/-- `convOutSize` is strictly positive iff `0 < stride` and `kernel ≤ inSize + 2 * pad`. -/
theorem convOutSize_pos_iff {inSize pad kernel stride : ℕ} :
    0 < convOutSize inSize pad kernel stride ↔ 0 < stride ∧ kernel ≤ inSize + 2 * pad := by
  by_cases h : 0 < stride ∧ kernel ≤ inSize + 2 * pad <;> simp [convOutSize, h]

/-- Same-padding preservation: an odd kernel width `2 * pad + 1` with padding `pad` and unit
stride `1` preserves every spatial dimension `inSize`. -/
@[simp, grind =]
theorem convOutSize_same_odd (inSize pad : ℕ) :
    convOutSize inSize pad (2 * pad + 1) 1 = inSize := by
  cases inSize with
  | zero => simp [convOutSize]
  | succ n => rw [convOutSize_of_pos_of_le Nat.one_pos (by omega)]; omega

/-- Unpadded (`pad = 0`) unit-stride (`stride = 1`) output size equals `inSize + 1 - kernel`. -/
theorem convOutSize_valid_unit_stride (inSize kernel : ℕ) :
    convOutSize inSize 0 kernel 1 = inSize + 1 - kernel := by
  by_cases hle : kernel ≤ inSize
  · rw [convOutSize_of_pos_of_le Nat.one_pos (by omega)]; omega
  · rw [convOutSize_eq_zero_of_gt (by omega)]; omega

/-- Dimension bridge identifying unpadded unit-stride `convOutSize` with `validOutDim`. -/
theorem convOutSize_valid_unit_stride_eq_validOutDim (inSize kernel : ℕ) :
    convOutSize inSize 0 kernel 1 = validOutDim inSize kernel := by
  rw [convOutSize_valid_unit_stride, validOutDim_def]

/-- Dimension bridge identifying symmetrically padded unit-stride `convOutSize` with
`validOutDim (inSize + 2 * pad) kernel`. -/
theorem convOutSize_padded_unit_stride_eq_validOutDim (inSize pad kernel : ℕ) :
    convOutSize inSize pad kernel 1 = validOutDim (inSize + 2 * pad) kernel := by
  rw [validOutDim_def]
  by_cases hle : kernel ≤ inSize + 2 * pad
  · rw [convOutSize_of_pos_of_le Nat.one_pos hle]; omega
  · rw [convOutSize_eq_zero_of_gt (by omega)]; omega

/-- Dimension bridge identifying odd-kernel same-padded `convOutSize` with `validOutDim` under
`samePadTotal`. -/
theorem convOutSize_same_odd_eq_validOutDim (inSize pad : ℕ) :
    convOutSize inSize (samePadBefore (2 * pad + 1)) (2 * pad + 1) 1 =
      validOutDim (inSize + samePadTotal (2 * pad + 1)) (2 * pad + 1) := by
  rw [samePadBefore_two_mul_add_one, convOutSize_same_odd, validOutDim_samePad (by omega)]

end IntZeroPadAndOutSize

/-! ### Spatial Shifts, Constant Fields, and Entrywise Activations -/

section SpatialFeatureOps

/-- Zero-padded spatial shift of a multi-channel 2D feature tensor `x` by integer lattice offset
`(δr, δc) : ℤ × ℤ`. -/
def shiftFeature2D {C H W : ℕ} (δr δc : ℤ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    Fin C → Matrix (Fin H) (Fin W) ℝ :=
  fun c ↦ Matrix.of fun i j ↦ intZeroPad2D (x c) ((i.val : ℤ) - δr) ((j.val : ℤ) - δc)

lemma shiftFeature2D_def {C H W : ℕ} (δr δc : ℤ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    shiftFeature2D δr δc x =
      fun c ↦ Matrix.of fun i j ↦ intZeroPad2D (x c) ((i.val : ℤ) - δr) ((j.val : ℤ) - δc) := by
  rfl

@[simp, grind =]
lemma shiftFeature2D_apply {C H W : ℕ} (δr δc : ℤ) (x : Fin C → Matrix (Fin H) (Fin W) ℝ)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    shiftFeature2D δr δc x c i j = intZeroPad2D (x c) ((i.val : ℤ) - δr) ((j.val : ℤ) - δc) := by
  rfl

/-- If every nonzero pixel `(i₀, j₀)` of `x` stays inside `[0, H) × [0, W)` upon shifting by
`(δr, δc)`, then `intZeroPad2D` of `shiftFeature2D δr δc x` translates lattice coordinates
identically across all of `ℤ × ℤ`. -/
theorem intZeroPad2D_shiftFeature2D {C H W : ℕ} {δr δc : ℤ}
    {x : Fin C → Matrix (Fin H) (Fin W) ℝ}
    (hsupp : ∀ (c : Fin C) (i₀ : Fin H) (j₀ : Fin W), x c i₀ j₀ ≠ 0 →
      0 ≤ (i₀.val : ℤ) + δr ∧ (i₀.val : ℤ) + δr < (H : ℤ) ∧
      0 ≤ (j₀.val : ℤ) + δc ∧ (j₀.val : ℤ) + δc < (W : ℤ))
    (c : Fin C) (r s : ℤ) :
    intZeroPad2D (shiftFeature2D δr δc x c) r s = intZeroPad2D (x c) (r - δr) (s - δc) := by
  by_cases hrs : 0 ≤ r ∧ r < (H : ℤ) ∧ 0 ≤ s ∧ s < (W : ℤ)
  · rcases hrs with ⟨hr₀, hr₁, hs₀, hs₁⟩
    rw [intZeroPad2D_of_inBounds _ hr₀ hr₁ hs₀ hs₁, shiftFeature2D_apply]
    have hre : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr₀
    have hse : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg hs₀
    rw [hre, hse]
  · rw [intZeroPad2D_of_outOfBounds _ hrs]
    by_cases hshift : 0 ≤ r - δr ∧ r - δr < (H : ℤ) ∧ 0 ≤ s - δc ∧ s - δc < (W : ℤ)
    · rcases hshift with ⟨hr₀, hr₁, hs₀, hs₁⟩
      rw [intZeroPad2D_of_inBounds _ hr₀ hr₁ hs₀ hs₁]
      symm
      by_contra hnz
      have hb := hsupp c ⟨(r - δr).toNat, by omega⟩ ⟨(s - δc).toNat, by omega⟩ hnz
      dsimp only at hb
      exact hrs ⟨by omega, by omega, by omega, by omega⟩
    · rw [intZeroPad2D_of_outOfBounds _ hshift]

/-- Spatially constant `C`-channel feature tensor on `Fin H × Fin W` with per-channel value
`val c`. -/
def constFeature2D (H W : ℕ) {C : ℕ} (val : Fin C → ℝ) :
    Fin C → Matrix (Fin H) (Fin W) ℝ :=
  fun c ↦ Matrix.of fun _ _ ↦ val c

lemma constFeature2D_def (H W : ℕ) {C : ℕ} (val : Fin C → ℝ) :
    constFeature2D H W val = fun c ↦ Matrix.of fun _ _ ↦ val c := by rfl

@[simp, grind =]
lemma constFeature2D_apply (H W : ℕ) {C : ℕ} (val : Fin C → ℝ)
    (c : Fin C) (i : Fin H) (j : Fin W) :
    constFeature2D H W val c i j = val c := by rfl

/-- Entrywise activation of a multi-channel 2D feature tensor by `a : ℝ → ℝ`. -/
def actFeature2D (a : ℝ → ℝ) {C H W : ℕ}
    (x : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    Fin C → Matrix (Fin H) (Fin W) ℝ :=
  fun c ↦ Matrix.of fun i j ↦ a (x c i j)

lemma actFeature2D_def (a : ℝ → ℝ) {C H W : ℕ}
    (x : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    actFeature2D a x = fun c ↦ Matrix.of fun i j ↦ a (x c i j) := by rfl

@[simp, grind =]
lemma actFeature2D_apply (a : ℝ → ℝ) {C H W : ℕ}
    (x : Fin C → Matrix (Fin H) (Fin W) ℝ) (c : Fin C) (i : Fin H) (j : Fin W) :
    actFeature2D a x c i j = a (x c i j) := by rfl

/-- Entrywise activation by `id` acts as the identity on multi-channel 2D feature tensors. -/
@[simp, grind =]
theorem actFeature2D_id {C H W : ℕ} (x : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    actFeature2D id x = x := by ext c i j; rfl

/-- Entrywise feature activation respects composition of scalar activation functions. -/
@[simp, grind =]
theorem actFeature2D_comp (a b : ℝ → ℝ) {C H W : ℕ}
    (x : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    actFeature2D (a ∘ b) x = actFeature2D a (actFeature2D b x) := by ext c i j; rfl

/-- If `a : ℝ → ℝ` is continuous, then `actFeature2D a` is continuous on feature space. -/
theorem continuous_actFeature2D {a : ℝ → ℝ} (ha : Continuous a) {C H W : ℕ} :
    Continuous (actFeature2D a (C := C) (H := H) (W := W)) :=
  continuous_pi fun c ↦ continuous_matrix fun i j ↦
    ha.comp ((continuous_apply c).matrix_elem i j)

/-- Row-major flattening intertwines `actFeature2D a` with `multidimAct a`. -/
@[simp, grind =]
theorem feature2DVectorEquiv_actFeature2D (a : ℝ → ℝ) {C H W : ℕ}
    (x : Fin C → Matrix (Fin H) (Fin W) ℝ) :
    feature2DVectorEquiv C H W (actFeature2D a x) =
      multidimAct a (feature2DVectorEquiv C H W x) := by ext p; rfl

end SpatialFeatureOps

end PaperLib.NeuralNetwork

end
