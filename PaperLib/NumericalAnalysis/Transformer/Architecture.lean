module

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Transformer Encoder-Decoder Architecture

This module formalizes layer normalization, positionwise feed-forward and residual sublayers,
encoder and decoder layers and stacks, and the full sequence-to-sequence Transformer
encoder-decoder architecture with sigmoid output bounds, `ContDiff` smoothness, and exact
autoregressive causal invariance:

1. **Layer normalization (`coordMean`, `coordVar`, `layerNorm`, `LayerNormAffine`)**: per-token
   mean and variance, affine normalization `(γ, β)`, `0 < coordVar x + eps` (`0 < eps`),
   `ContDiff ℝ r` smoothness, shift invariance (`0 < d`), zero-sum centering (`0 < d`), and
   `ℓ²` norm bound `‖WithLp.toLp 2 (layerNorm eps 1 0 x)‖ ≤ √d` (`0 < eps`).
2. **Feed-forward and residual sublayers (`residualSublayer`, `residualSublayerSeq`,
   `FeedForwardSublayer`)**: Post-LN residual wrappers `norm (x + sub)` and two-layer positionwise
   networks `fc2 ∘ act ∘ fc1`, with `ContDiff ℝ r` smoothness.
3. **Encoder and decoder layers and stacks (`TransformerEncoderLayer`, `TransformerDecoderLayer`)**:
   Post-LN encoder blocks (`fullMask m m`), Post-LN decoder blocks (`causalMask m` self-attention
   and `fullMask m n` cross-attention), `List` stacks `evalStack`, joint `ContDiff ℝ r`
   smoothness, and causal invariance `eval_causal_congr` / `evalStack_causal_congr`.
4. **Full encoder-decoder Transformer (`SequenceTransformer`)**: affine embeddings, additive
   positional encodings, encoder/decoder stacks, linear output `eval`, sigmoid output `evalSigmoid`
   in `(0, 1)` (`[0, 1]`), joint `ContDiff ℝ r` and `ContDiff ℝ ⊤` (`Real.tanh`) smoothness, and
   exact causal invariance.
5. **Non-vacuity witness (`exists_sequenceTransformer_evalSigmoid_causal_invariant`)**: nontrivial
   `SequenceTransformer 2 2 2 1 2 2 2 2 2` with `Real.tanh` and `eps = 1`.

## Main declarations

- `NeuralNetwork.coordMean`, `NeuralNetwork.coordMean_def`, `NeuralNetwork.coordMean_add_const`,
  `NeuralNetwork.contDiff_coordMean`, `NeuralNetwork.coordVar`, `NeuralNetwork.coordVar_def`,
  `NeuralNetwork.coordVar_nonneg`, `NeuralNetwork.coordVar_add_pos`,
  `NeuralNetwork.coordVar_add_const`, `NeuralNetwork.contDiff_coordVar`.
- `NeuralNetwork.layerNorm`, `NeuralNetwork.layerNorm_def`, `NeuralNetwork.layerNorm_apply`,
  `NeuralNetwork.contDiff_layerNorm`, `NeuralNetwork.layerNorm_add_const`,
  `NeuralNetwork.sum_layerNorm_unit_eq_zero`, `NeuralNetwork.norm_toLp_layerNorm_unit_le`,
  `NeuralNetwork.LayerNormAffine`, `NeuralNetwork.LayerNormAffine.eval`,
  `NeuralNetwork.LayerNormAffine.contDiff_eval`.
- `NeuralNetwork.residualSublayer`, `NeuralNetwork.residualSublayerSeq`,
  `NeuralNetwork.FeedForwardSublayer`, `NeuralNetwork.FeedForwardSublayer.eval`,
  `NeuralNetwork.FeedForwardSublayer.evalSeq`, `NeuralNetwork.FeedForwardSublayer.contDiff_eval`,
  `NeuralNetwork.FeedForwardSublayer.contDiff_evalSeq`.
- `NeuralNetwork.TransformerEncoderLayer`, `NeuralNetwork.TransformerEncoderLayer.eval`,
  `NeuralNetwork.TransformerEncoderLayer.evalStack`,
  `NeuralNetwork.TransformerEncoderLayer.contDiff_eval`,
  `NeuralNetwork.TransformerEncoderLayer.contDiff_evalStack`.
- `NeuralNetwork.TransformerDecoderLayer`, `NeuralNetwork.TransformerDecoderLayer.eval`,
  `NeuralNetwork.TransformerDecoderLayer.evalStack`,
  `NeuralNetwork.TransformerDecoderLayer.contDiff_eval`,
  `NeuralNetwork.TransformerDecoderLayer.contDiff_evalStack`,
  `NeuralNetwork.TransformerDecoderLayer.eval_causal_congr`,
  `NeuralNetwork.TransformerDecoderLayer.evalStack_causal_congr`.
- `NeuralNetwork.SequenceTransformer`, `NeuralNetwork.SequenceTransformer.encode`,
  `NeuralNetwork.SequenceTransformer.decode`, `NeuralNetwork.SequenceTransformer.eval`,
  `NeuralNetwork.SequenceTransformer.evalSigmoid`,
  `NeuralNetwork.SequenceTransformer.evalSigmoid_pos`,
  `NeuralNetwork.SequenceTransformer.evalSigmoid_lt_one`,
  `NeuralNetwork.SequenceTransformer.evalSigmoid_mem_Icc`,
  `NeuralNetwork.SequenceTransformer.contDiff_eval`,
  `NeuralNetwork.SequenceTransformer.contDiff_evalSigmoid`,
  `NeuralNetwork.SequenceTransformer.contDiff_evalSigmoid_tanh`,
  `NeuralNetwork.SequenceTransformer.eval_causal_congr`,
  `NeuralNetwork.SequenceTransformer.evalSigmoid_causal_congr`.
- `NeuralNetwork.exists_sequenceTransformer_evalSigmoid_causal_invariant`.

## References

* Gage MacLin, Venanzio Cichella, Andrew Patterson, Irene Gregory, *Real-Time Optimal Control
  via Transformer Networks and Bernstein Polynomials*, arXiv:2511.15588 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Layer Normalization -/

section LayerNorm

/-- Arithmetic mean `(∑ i : Fin d, x i) / d` across feature coordinates (`0` when `d = 0`). -/
noncomputable def coordMean {d : ℕ} (x : Fin d → ℝ) : ℝ := (∑ i : Fin d, x i) / d

/-- Definitional expansion of `NeuralNetwork.coordMean`. -/
lemma coordMean_def {d : ℕ} (x : Fin d → ℝ) : coordMean x = (∑ i : Fin d, x i) / d := rfl

@[simp, grind =]
lemma coordMean_zero (x : Fin 0 → ℝ) : coordMean x = 0 := by simp [coordMean_def]

/-- For `0 < d`, the coordinate mean of a constant vector `fun _ ↦ c` equals `c`. -/
theorem coordMean_const {d : ℕ} (hd : 0 < d) (c : ℝ) : coordMean (fun _ : Fin d ↦ c) = c := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [coordMean_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hd0]

/-- Shift equivariance of `coordMean` for `0 < d`. -/
theorem coordMean_add_const {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (c : ℝ) :
    coordMean (fun i ↦ x i + c) = coordMean x + c := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [coordMean_def, coordMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hd0]

private lemma contDiff_coordMean_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Fin d → ℝ} {r : WithTop ℕ∞} (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (fun x ↦ coordMean (f x)) := by
  change ContDiff ℝ r (fun x ↦ (∑ i : Fin d, f x i) / d)
  exact (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp hf).div_const _

/-- `coordMean` is `ContDiff ℝ r` on `Fin d → ℝ` for every regularity order `r`. -/
theorem contDiff_coordMean (d : ℕ) {r : WithTop ℕ∞} : ContDiff ℝ r (coordMean (d := d)) :=
  contDiff_coordMean_comp contDiff_id

/-- Empirical coordinate variance `(∑ i, (x i - coordMean x) ^ 2) / d` (`0` at `d = 0`). -/
noncomputable def coordVar {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, (x i - coordMean x) ^ 2) / d

/-- Definitional expansion of `NeuralNetwork.coordVar`. -/
lemma coordVar_def {d : ℕ} (x : Fin d → ℝ) :
    coordVar x = (∑ i : Fin d, (x i - coordMean x) ^ 2) / d := rfl

@[simp, grind =]
lemma coordVar_zero (x : Fin 0 → ℝ) : coordVar x = 0 := by simp [coordVar_def]

/-- For `0 < d`, the coordinate variance of a constant vector `fun _ ↦ c` is `0`. -/
theorem coordVar_const {d : ℕ} (hd : 0 < d) (c : ℝ) : coordVar (fun _ : Fin d ↦ c) = 0 := by
  rw [coordVar_def, coordMean_const hd]
  simp

/-- Coordinate variance is always nonnegative. -/
theorem coordVar_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ coordVar x := by
  rw [coordVar_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg d)

/-- Regularized variance `coordVar x + eps` is strictly positive whenever `0 < eps`. -/
theorem coordVar_add_pos {d : ℕ} (x : Fin d → ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 < coordVar x + eps :=
  add_pos_of_nonneg_of_pos (coordVar_nonneg x) heps

/-- Sum of squared deviations from `coordMean x` equals `(d : ℝ) * coordVar x`. -/
theorem sum_sq_sub_coordMean_eq {d : ℕ} (x : Fin d → ℝ) :
    ∑ i : Fin d, (x i - coordMean x) ^ 2 = d * coordVar x := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [coordVar_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd)]

/-- Shift invariance of `coordVar` for `0 < d`. -/
theorem coordVar_add_const {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) (c : ℝ) :
    coordVar (fun i ↦ x i + c) = coordVar x := by
  rw [coordVar_def, coordVar_def, coordMean_add_const hd]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring_nf

private lemma contDiff_coordVar_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f : E → Fin d → ℝ} {r : WithTop ℕ∞} (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (fun x ↦ coordVar (f x)) := by
  change ContDiff ℝ r (fun x ↦ (∑ i : Fin d, (f x i - coordMean (f x)) ^ 2) / d)
  refine (ContDiff.sum fun i _ ↦ ?_).div_const _
  exact (((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp hf).sub
    (contDiff_coordMean_comp hf)).pow 2

/-- `coordVar` is `ContDiff ℝ r` on `Fin d → ℝ` for every regularity order `r`. -/
theorem contDiff_coordVar (d : ℕ) {r : WithTop ℕ∞} : ContDiff ℝ r (coordVar (d := d)) :=
  contDiff_coordVar_comp contDiff_id

/-- Regularized layer normalization `γ i * ((x i - coordMean x) / √(coordVar x + eps)) + β i`.
Smoothness and norm bounds require `0 < eps`. -/
noncomputable def layerNorm {d : ℕ} (eps : ℝ) (γ β x : Fin d → ℝ) (i : Fin d) : ℝ :=
  γ i * ((x i - coordMean x) / Real.sqrt (coordVar x + eps)) + β i

/-- Vector-valued definitional expansion of `NeuralNetwork.layerNorm`. -/
lemma layerNorm_def {d : ℕ} (eps : ℝ) (γ β x : Fin d → ℝ) :
    layerNorm eps γ β x =
      fun i ↦ γ i * ((x i - coordMean x) / Real.sqrt (coordVar x + eps)) + β i := rfl

@[simp, grind =]
lemma layerNorm_apply {d : ℕ} (eps : ℝ) (γ β x : Fin d → ℝ) (i : Fin d) :
    layerNorm eps γ β x i =
      γ i * ((x i - coordMean x) / Real.sqrt (coordVar x + eps)) + β i := rfl

private lemma contDiff_layerNorm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {eps : ℝ} (heps : 0 < eps) (γ β : Fin d → ℝ)
    {f : E → Fin d → ℝ} {r : WithTop ℕ∞} (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (fun x ↦ layerNorm eps γ β (f x)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ r fun x ↦
    γ i * ((f x i - coordMean (f x)) / Real.sqrt (coordVar (f x) + eps)) + β i
  have hden : ContDiff ℝ r fun x ↦ Real.sqrt (coordVar (f x) + eps) :=
    ((contDiff_coordVar_comp hf).add contDiff_const).sqrt
      fun x ↦ (coordVar_add_pos (f x) heps).ne'
  have hfrac : ContDiff ℝ r fun x ↦
      (f x i - coordMean (f x)) / Real.sqrt (coordVar (f x) + eps) :=
    (((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp hf).sub (contDiff_coordMean_comp hf)).div
      hden fun x ↦ (Real.sqrt_pos.mpr (coordVar_add_pos (f x) heps)).ne'
  exact (contDiff_const.mul hfrac).add contDiff_const

/-- `layerNorm eps γ β` is `ContDiff ℝ r` on `Fin d → ℝ` whenever `0 < eps`. -/
theorem contDiff_layerNorm {d : ℕ} {eps : ℝ} (heps : 0 < eps) (γ β : Fin d → ℝ)
    {r : WithTop ℕ∞} : ContDiff ℝ r (layerNorm eps γ β) :=
  contDiff_layerNorm_comp heps γ β contDiff_id

/-- Shift invariance of `layerNorm` for `0 < d`. -/
theorem layerNorm_add_const {d : ℕ} (hd : 0 < d) (eps : ℝ) (γ β x : Fin d → ℝ) (c : ℝ) :
    layerNorm eps γ β (fun i ↦ x i + c) = layerNorm eps γ β x := by
  ext i
  rw [layerNorm_apply, layerNorm_apply, coordMean_add_const hd, coordVar_add_const hd]
  ring_nf

/-- Zero-sum centering of unit-gain, zero-bias `layerNorm` for `0 < d`. -/
theorem sum_layerNorm_unit_eq_zero {d : ℕ} (hd : 0 < d) (eps : ℝ) (x : Fin d → ℝ) :
    ∑ i : Fin d, layerNorm eps 1 0 x i = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [layerNorm_apply, Pi.one_apply, one_mul, Pi.zero_apply, add_zero]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    coordMean_def, mul_div_cancel₀ _ hd0, sub_self, zero_div]

/-- Euclidean `ℓ²` norm bound for unit-gain, zero-bias `layerNorm` when `0 < eps`. -/
theorem norm_toLp_layerNorm_unit_le {d : ℕ} {eps : ℝ} (heps : 0 < eps) (x : Fin d → ℝ) :
    ‖WithLp.toLp 2 (layerNorm eps 1 0 x)‖ ≤ Real.sqrt d := by
  have hpos : 0 < coordVar x + eps := coordVar_add_pos x heps
  have hsum : ∑ i : Fin d, (layerNorm eps 1 0 x i) ^ 2 ≤ d := by
    calc
      ∑ i : Fin d, (layerNorm eps 1 0 x i) ^ 2
        = ∑ i : Fin d, (x i - coordMean x) ^ 2 / (coordVar x + eps) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [layerNorm_apply, Pi.one_apply, Pi.zero_apply, one_mul, add_zero, div_pow,
            Real.sq_sqrt hpos.le]
      _ = (∑ i : Fin d, (x i - coordMean x) ^ 2) / (coordVar x + eps) :=
          (Finset.sum_div _ _ _).symm
      _ = (d : ℝ) * coordVar x / (coordVar x + eps) := by rw [sum_sq_sub_coordMean_eq]
      _ ≤ (d : ℝ) := by
          rw [div_le_iff₀ hpos]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right heps.le) (Nat.cast_nonneg d)
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_sqrt hsum

/-- Learnable affine layer-normalization module storing scale `gain` and shift `bias`. -/
@[ext]
structure LayerNormAffine (d : ℕ) where
  /-- Coordinatewise multiplicative scale vector `γ ∈ ℝ^d`. -/
  gain : Fin d → ℝ
  /-- Coordinatewise additive shift vector `β ∈ ℝ^d`. -/
  bias : Fin d → ℝ

namespace LayerNormAffine
section
variable {d : ℕ}

/-- Apply `LayerNormAffine` with stabilizer `eps` to `x : Fin d → ℝ`. -/
noncomputable def eval (L : LayerNormAffine d) (eps : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  layerNorm eps L.gain L.bias x

lemma eval_def (L : LayerNormAffine d) (eps : ℝ) (x : Fin d → ℝ) :
    L.eval eps x = layerNorm eps L.gain L.bias x := rfl

@[simp, grind =]
lemma eval_apply (L : LayerNormAffine d) (eps : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    L.eval eps x i = layerNorm eps L.gain L.bias x i := rfl

private lemma contDiff_eval_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : LayerNormAffine d) {eps : ℝ} (heps : 0 < eps)
    {f : E → Fin d → ℝ} {r : WithTop ℕ∞} (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (fun x ↦ L.eval eps (f x)) :=
  contDiff_layerNorm_comp heps L.gain L.bias hf

/-- `L.eval eps` is `ContDiff ℝ r` on `Fin d → ℝ` whenever `0 < eps`. -/
theorem contDiff_eval (L : LayerNormAffine d) {eps : ℝ} (heps : 0 < eps) {r : WithTop ℕ∞} :
    ContDiff ℝ r (L.eval eps) :=
  contDiff_layerNorm heps L.gain L.bias

end
end LayerNormAffine

end LayerNorm

/-! ### Positionwise Feed-Forward and Residual Sublayers -/

section Sublayers
section
variable {m d : ℕ}

/-- Post-LN residual sublayer wrapper `norm.eval eps (x + sub)`. -/
noncomputable def residualSublayer (norm : LayerNormAffine d) (eps : ℝ)
    (x sub : Fin d → ℝ) : Fin d → ℝ :=
  norm.eval eps (x + sub)

lemma residualSublayer_def (norm : LayerNormAffine d) (eps : ℝ) (x sub : Fin d → ℝ) :
    residualSublayer norm eps x sub = norm.eval eps (x + sub) := rfl

@[simp, grind =]
lemma residualSublayer_apply (norm : LayerNormAffine d) (eps : ℝ) (x sub : Fin d → ℝ)
    (i : Fin d) : residualSublayer norm eps x sub i = norm.eval eps (x + sub) i := rfl

private lemma contDiff_residualSublayer_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (norm : LayerNormAffine d) {eps : ℝ} (heps : 0 < eps)
    {f g : E → Fin d → ℝ} {r : WithTop ℕ∞} (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) :
    ContDiff ℝ r (fun z ↦ residualSublayer norm eps (f z) (g z)) :=
  norm.contDiff_eval_comp heps (hf.add hg)

/-- `residualSublayer norm eps` is `ContDiff ℝ r` jointly in `(x, sub)` whenever `0 < eps`. -/
theorem contDiff_residualSublayer (norm : LayerNormAffine d) {eps : ℝ} (heps : 0 < eps)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ residualSublayer norm eps p.1 p.2) :=
  contDiff_residualSublayer_comp norm heps contDiff_fst contDiff_snd

/-- Sequence-wise Post-LN residual sublayer applying `residualSublayer norm eps` row-by-row. -/
noncomputable def residualSublayerSeq (norm : LayerNormAffine d) (eps : ℝ)
    (X sub : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  fun i ↦ residualSublayer norm eps (X i) (sub i)

lemma residualSublayerSeq_def (norm : LayerNormAffine d) (eps : ℝ)
    (X sub : Fin m → Fin d → ℝ) :
    residualSublayerSeq norm eps X sub = fun i ↦ residualSublayer norm eps (X i) (sub i) := rfl

@[simp, grind =]
lemma residualSublayerSeq_apply (norm : LayerNormAffine d) (eps : ℝ)
    (X sub : Fin m → Fin d → ℝ) (i : Fin m) :
    residualSublayerSeq norm eps X sub i = residualSublayer norm eps (X i) (sub i) := rfl

private lemma contDiff_residualSublayerSeq_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (norm : LayerNormAffine d) {eps : ℝ} (heps : 0 < eps)
    {F G : E → Fin m → Fin d → ℝ} {r : WithTop ℕ∞}
    (hF : ContDiff ℝ r F) (hG : ContDiff ℝ r G) :
    ContDiff ℝ r (fun z ↦ residualSublayerSeq norm eps (F z) (G z)) :=
  contDiff_pi.mpr fun i ↦
    contDiff_residualSublayer_comp norm heps
      ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d → ℝ) i).comp hF)
      ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d → ℝ) i).comp hG)

/-- `residualSublayerSeq norm eps` is `ContDiff ℝ r` jointly in `(X, sub)` whenever `0 < eps`. -/
theorem contDiff_residualSublayerSeq (norm : LayerNormAffine d) {eps : ℝ} (heps : 0 < eps)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin m → Fin d → ℝ) × (Fin m → Fin d → ℝ) ↦
      residualSublayerSeq norm eps p.1 p.2) :=
  contDiff_residualSublayerSeq_comp norm heps contDiff_fst contDiff_snd

end

/-- Positionwise two-layer feed-forward sublayer `x ↦ fc2.eval (act (fc1.eval x))`. -/
@[ext]
structure FeedForwardSublayer (d_model d_ff : ℕ) where
  /-- First affine expansion layer mapping `ℝ^{d_model}` to `ℝ^{d_ff}`. -/
  fc1 : AffineLayer d_model d_ff
  /-- Second affine contraction layer mapping `ℝ^{d_ff}` back to `ℝ^{d_model}`. -/
  fc2 : AffineLayer d_ff d_model

namespace FeedForwardSublayer
section
variable {d_model d_ff : ℕ}

/-- Evaluate `FeedForwardSublayer` on `x : Fin d_model → ℝ` with scalar activation `act`. -/
def eval (F : FeedForwardSublayer d_model d_ff) (act : ℝ → ℝ) (x : Fin d_model → ℝ) :
    Fin d_model → ℝ :=
  F.fc2.eval (multidimAct act (F.fc1.eval x))

lemma eval_def (F : FeedForwardSublayer d_model d_ff) (act : ℝ → ℝ) (x : Fin d_model → ℝ) :
    F.eval act x = F.fc2.eval (multidimAct act (F.fc1.eval x)) := rfl

@[simp, grind =]
lemma eval_apply (F : FeedForwardSublayer d_model d_ff) (act : ℝ → ℝ) (x : Fin d_model → ℝ)
    (i : Fin d_model) : F.eval act x i = F.fc2.eval (multidimAct act (F.fc1.eval x)) i := rfl

/-- If `act : ℝ → ℝ` is `ContDiff ℝ r`, then `F.eval act` is `ContDiff ℝ r`. -/
theorem contDiff_eval (F : FeedForwardSublayer d_model d_ff) {act : ℝ → ℝ}
    {r : WithTop ℕ∞} (ha : ContDiff ℝ r act) : ContDiff ℝ r (F.eval act) :=
  F.fc2.contDiff_eval.comp ((contDiff_multidimAct ha).comp F.fc1.contDiff_eval)

/-- Positionwise sequence evaluation applying `F.eval act` to every row of `X`. -/
def evalSeq (F : FeedForwardSublayer d_model d_ff) (act : ℝ → ℝ) {m : ℕ}
    (X : Fin m → Fin d_model → ℝ) : Fin m → Fin d_model → ℝ :=
  fun i ↦ F.eval act (X i)

lemma evalSeq_def (F : FeedForwardSublayer d_model d_ff) (act : ℝ → ℝ) {m : ℕ}
    (X : Fin m → Fin d_model → ℝ) : F.evalSeq act X = fun i ↦ F.eval act (X i) := rfl

@[simp, grind =]
lemma evalSeq_apply (F : FeedForwardSublayer d_model d_ff) (act : ℝ → ℝ) {m : ℕ}
    (X : Fin m → Fin d_model → ℝ) (i : Fin m) : F.evalSeq act X i = F.eval act (X i) := rfl

/-- If `act : ℝ → ℝ` is `ContDiff ℝ r`, then `F.evalSeq act` is `ContDiff ℝ r`. -/
theorem contDiff_evalSeq (F : FeedForwardSublayer d_model d_ff) {m : ℕ}
    {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act) :
    ContDiff ℝ r (F.evalSeq act (m := m)) :=
  contDiff_pi.mpr fun i ↦
    (F.contDiff_eval ha).comp (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i)

end
end FeedForwardSublayer

end Sublayers

/-! ### Encoder and Decoder Layers and Stacks -/

section Layers

/-- Congruence of `AttentionHead.eval` for arbitrary masks `allowed`. -/
theorem AttentionHead.eval_congr {d_model d_k d_v m n : ℕ}
    (H : AttentionHead d_model d_k d_v) {allowed : Fin m → Finset (Fin n)}
    {Xq Xq' : Fin m → Fin d_model → ℝ} {Xkv Xkv' : Fin n → Fin d_model → ℝ}
    {i : Fin m} (hq : Xq i = Xq' i) (hkv : ∀ j ∈ allowed i, Xkv j = Xkv' j) :
    H.eval allowed Xq Xkv i = H.eval allowed Xq' Xkv' i := by
  rw [AttentionHead.eval_def, AttentionHead.eval_def]
  exact scaledDotProductAttention_congr (congrArg H.wq.eval hq)
    (fun j hj ↦ congrArg H.wk.eval (hkv j hj)) (fun j hj ↦ congrArg H.wv.eval (hkv j hj))

/-- Congruence of `MultiHeadAttention.eval` for arbitrary masks `allowed`: row `i` depends only
on query row `Xq i` and key/value rows `Xkv j` with `j ∈ allowed i`. -/
theorem MultiHeadAttention.eval_congr {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) {allowed : Fin m → Finset (Fin n)}
    {Xq Xq' : Fin m → Fin d_model → ℝ} {Xkv Xkv' : Fin n → Fin d_model → ℝ}
    {i : Fin m} (hq : Xq i = Xq' i) (hkv : ∀ j ∈ allowed i, Xkv j = Xkv' j) :
    M.eval allowed Xq Xkv i = M.eval allowed Xq' Xkv' i := by
  rw [MultiHeadAttention.eval_def, MultiHeadAttention.eval_def]
  dsimp only
  congr 1
  ext r
  rw [MultiHeadAttention.concatHeads_apply, MultiHeadAttention.concatHeads_apply]
  exact congrFun ((M.heads (finProdFinEquiv.symm r).1).eval_congr hq hkv) _

/-- Post-LN Transformer encoder layer with multi-head self-attention, feed-forward network, and
two layer-normalization modules. -/
@[ext]
structure TransformerEncoderLayer (h d_model d_k d_v d_ff : ℕ) where
  /-- Multi-head self-attention sublayer. -/
  selfAttn : MultiHeadAttention h d_model d_k d_v
  /-- Positionwise feed-forward sublayer. -/
  ffn : FeedForwardSublayer d_model d_ff
  /-- Layer normalization following self-attention. -/
  norm1 : LayerNormAffine d_model
  /-- Layer normalization following the feed-forward sublayer. -/
  norm2 : LayerNormAffine d_model

namespace TransformerEncoderLayer
section
variable {h d_model d_k d_v d_ff : ℕ}
section
variable (L : TransformerEncoderLayer h d_model d_k d_v d_ff)

/-- Self-attention residual sublayer `norm1 (X + selfAttn (fullMask m m) X X)`. -/
noncomputable def attnSublayer (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  residualSublayerSeq L.norm1 eps X (L.selfAttn.eval (fullMask m m) X X)

lemma attnSublayer_def (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    L.attnSublayer eps X =
      residualSublayerSeq L.norm1 eps X (L.selfAttn.eval (fullMask m m) X X) := rfl

@[simp, grind =]
lemma attnSublayer_apply (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) (i : Fin m) :
    L.attnSublayer eps X i =
      residualSublayer L.norm1 eps (X i) (L.selfAttn.eval (fullMask m m) X X i) := rfl

/-- `L.attnSublayer eps` is `ContDiff ℝ r` whenever `0 < eps` and `0 < m`. -/
theorem contDiff_attnSublayer {m : ℕ} {eps : ℝ} (heps : 0 < eps) (hm : 0 < m)
    {r : WithTop ℕ∞} : ContDiff ℝ r (L.attnSublayer eps (m := m)) :=
  contDiff_residualSublayerSeq_comp L.norm1 heps contDiff_id
    (L.selfAttn.contDiff_eval_self (fun i ↦ fullMask_nonempty hm i))

/-- Evaluate a `TransformerEncoderLayer` on `X : Fin m → Fin d_model → ℝ`. -/
noncomputable def eval (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  let h1 := L.attnSublayer eps X
  residualSublayerSeq L.norm2 eps h1 (L.ffn.evalSeq act h1)

lemma eval_def (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    L.eval act eps X =
      residualSublayerSeq L.norm2 eps (L.attnSublayer eps X)
        (L.ffn.evalSeq act (L.attnSublayer eps X)) := rfl

@[simp, grind =]
lemma eval_apply (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) (i : Fin m) :
    L.eval act eps X i =
      residualSublayer L.norm2 eps (L.attnSublayer eps X i)
        (L.ffn.eval act (L.attnSublayer eps X i)) := rfl

/-- `L.eval act eps` is `ContDiff ℝ r` whenever `act` is `ContDiff ℝ r`, `0 < eps`, and
`0 < m`. -/
theorem contDiff_eval {m : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) : ContDiff ℝ r (L.eval act eps (m := m)) := by
  have hh1 : ContDiff ℝ r (L.attnSublayer eps (m := m)) := L.contDiff_attnSublayer heps hm
  exact contDiff_residualSublayerSeq_comp L.norm2 heps hh1 ((L.ffn.contDiff_evalSeq ha).comp hh1)

end

/-- Sequentially compose a list of `TransformerEncoderLayer` blocks on `X`. -/
noncomputable def evalStack :
    List (TransformerEncoderLayer h d_model d_k d_v d_ff) → (ℝ → ℝ) → ℝ →
      {m : ℕ} → (Fin m → Fin d_model → ℝ) → Fin m → Fin d_model → ℝ
  | [], _, _, _, X => X
  | L :: rest, act, eps, _, X => evalStack rest act eps (L.eval act eps X)

@[simp, grind =]
lemma evalStack_nil (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    evalStack ([] : List (TransformerEncoderLayer h d_model d_k d_v d_ff)) act eps X = X := rfl

@[simp, grind =]
lemma evalStack_cons (L : TransformerEncoderLayer h d_model d_k d_v d_ff)
    (rest : List (TransformerEncoderLayer h d_model d_k d_v d_ff))
    (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    evalStack (L :: rest) act eps X = evalStack rest act eps (L.eval act eps X) := rfl

/-- Evaluating a concatenated encoder stack equals sequential evaluation of its halves. -/
theorem evalStack_append (l₁ l₂ : List (TransformerEncoderLayer h d_model d_k d_v d_ff))
    (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    evalStack (l₁ ++ l₂) act eps X = evalStack l₂ act eps (evalStack l₁ act eps X) := by
  induction l₁ generalizing X with
  | nil => rfl
  | cons L rest ih => exact ih (L.eval act eps X)

/-- `evalStack layers act eps` is `ContDiff ℝ r` whenever `act` is `ContDiff ℝ r`, `0 < eps`,
and `0 < m`. -/
theorem contDiff_evalStack (layers : List (TransformerEncoderLayer h d_model d_k d_v d_ff))
    {m : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hm : 0 < m) :
    ContDiff ℝ r (evalStack layers act eps (m := m)) := by
  induction layers with
  | nil => exact contDiff_id
  | cons L rest ih => exact ih.comp (L.contDiff_eval ha heps hm)

end
end TransformerEncoderLayer

/-- Post-LN Transformer decoder layer with causal self-attention, encoder-decoder cross-attention,
feed-forward sublayer, and three layer-normalization modules. -/
@[ext]
structure TransformerDecoderLayer (h d_model d_k d_v d_ff : ℕ) where
  /-- Causal multi-head self-attention sublayer on target representations. -/
  selfAttn : MultiHeadAttention h d_model d_k d_v
  /-- Unmasked multi-head cross-attention sublayer attending to encoder memory. -/
  crossAttn : MultiHeadAttention h d_model d_k d_v
  /-- Positionwise feed-forward sublayer. -/
  ffn : FeedForwardSublayer d_model d_ff
  /-- Layer normalization following causal self-attention. -/
  norm1 : LayerNormAffine d_model
  /-- Layer normalization following cross-attention. -/
  norm2 : LayerNormAffine d_model
  /-- Layer normalization following the feed-forward sublayer. -/
  norm3 : LayerNormAffine d_model

namespace TransformerDecoderLayer
section
variable {h d_model d_k d_v d_ff : ℕ}
section
variable (L : TransformerDecoderLayer h d_model d_k d_v d_ff)

/-- Causal self-attention residual sublayer `norm1 (Y + selfAttn (causalMask m) Y Y)`. -/
noncomputable def selfAttnSublayer (eps : ℝ) {m : ℕ} (Y : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  residualSublayerSeq L.norm1 eps Y (L.selfAttn.eval (causalMask m) Y Y)

lemma selfAttnSublayer_def (eps : ℝ) {m : ℕ} (Y : Fin m → Fin d_model → ℝ) :
    L.selfAttnSublayer eps Y =
      residualSublayerSeq L.norm1 eps Y (L.selfAttn.eval (causalMask m) Y Y) := rfl

@[simp, grind =]
lemma selfAttnSublayer_apply (eps : ℝ) {m : ℕ} (Y : Fin m → Fin d_model → ℝ) (i : Fin m) :
    L.selfAttnSublayer eps Y i =
      residualSublayer L.norm1 eps (Y i) (L.selfAttn.eval (causalMask m) Y Y i) := rfl

/-- `L.selfAttnSublayer eps` is `ContDiff ℝ r` whenever `0 < eps`. -/
theorem contDiff_selfAttnSublayer {m : ℕ} {eps : ℝ} (heps : 0 < eps) {r : WithTop ℕ∞} :
    ContDiff ℝ r (L.selfAttnSublayer eps (m := m)) :=
  contDiff_residualSublayerSeq_comp L.norm1 heps contDiff_id
    (L.selfAttn.contDiff_eval_self (fun i ↦ causalMask_nonempty i))

/-- Causal invariance of `selfAttnSublayer`: row `i` depends only on `Y j` for `j ≤ i`. -/
theorem selfAttnSublayer_causal_congr (eps : ℝ) {m : ℕ} {Y₁ Y₂ : Fin m → Fin d_model → ℝ}
    {i : Fin m} (hY : ∀ j : Fin m, j.val ≤ i.val → Y₁ j = Y₂ j) :
    L.selfAttnSublayer eps Y₁ i = L.selfAttnSublayer eps Y₂ i := by
  rw [selfAttnSublayer_apply, selfAttnSublayer_apply, hY i le_rfl,
    L.selfAttn.causalMask_congr_self hY]

/-- Cross-attention residual sublayer `norm2 (Z + crossAttn (fullMask m n) Z X_enc)`. -/
noncomputable def crossAttnSublayer (eps : ℝ) {m n : ℕ} (X_enc : Fin n → Fin d_model → ℝ)
    (Z : Fin m → Fin d_model → ℝ) : Fin m → Fin d_model → ℝ :=
  residualSublayerSeq L.norm2 eps Z (L.crossAttn.eval (fullMask m n) Z X_enc)

lemma crossAttnSublayer_def (eps : ℝ) {m n : ℕ} (X_enc : Fin n → Fin d_model → ℝ)
    (Z : Fin m → Fin d_model → ℝ) :
    L.crossAttnSublayer eps X_enc Z =
      residualSublayerSeq L.norm2 eps Z (L.crossAttn.eval (fullMask m n) Z X_enc) := rfl

@[simp, grind =]
lemma crossAttnSublayer_apply (eps : ℝ) {m n : ℕ} (X_enc : Fin n → Fin d_model → ℝ)
    (Z : Fin m → Fin d_model → ℝ) (i : Fin m) :
    L.crossAttnSublayer eps X_enc Z i =
      residualSublayer L.norm2 eps (Z i) (L.crossAttn.eval (fullMask m n) Z X_enc i) := rfl

/-- `L.crossAttnSublayer eps` is `ContDiff ℝ r` jointly in `(X_enc, Z)` whenever `0 < eps` and
`0 < n`. -/
theorem contDiff_crossAttnSublayer {m n : ℕ} {eps : ℝ} (heps : 0 < eps) (hn : 0 < n)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin n → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      L.crossAttnSublayer eps p.1 p.2) := by
  have hswap : ContDiff ℝ r
      (fun p : (Fin n → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦ (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hcross : ContDiff ℝ r
      (fun p : (Fin n → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
        L.crossAttn.eval (fullMask m n) p.2 p.1) :=
    (L.crossAttn.contDiff_eval (fun i ↦ fullMask_nonempty hn i)).comp
      (f := fun p : (Fin n → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦ (p.2, p.1)) hswap
  exact contDiff_residualSublayerSeq_comp L.norm2 heps contDiff_snd hcross

/-- Row-locality of `crossAttnSublayer`: row `i` depends on `Z` only through `Z i`. -/
theorem crossAttnSublayer_row_congr (eps : ℝ) {m n : ℕ} (X_enc : Fin n → Fin d_model → ℝ)
    {Z₁ Z₂ : Fin m → Fin d_model → ℝ} {i : Fin m} (hZ : Z₁ i = Z₂ i) :
    L.crossAttnSublayer eps X_enc Z₁ i = L.crossAttnSublayer eps X_enc Z₂ i := by
  rw [crossAttnSublayer_apply, crossAttnSublayer_apply, hZ,
    L.crossAttn.eval_congr hZ (fun _ _ ↦ rfl)]

/-- Evaluate a `TransformerDecoderLayer` on encoder memory `X_enc` and target sequence `Y`. -/
noncomputable def eval (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (X_enc : Fin n → Fin d_model → ℝ) (Y : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  let h1 := L.selfAttnSublayer eps Y
  let h2 := L.crossAttnSublayer eps X_enc h1
  residualSublayerSeq L.norm3 eps h2 (L.ffn.evalSeq act h2)

lemma eval_def (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ} (X_enc : Fin n → Fin d_model → ℝ)
    (Y : Fin m → Fin d_model → ℝ) :
    L.eval act eps X_enc Y =
      residualSublayerSeq L.norm3 eps (L.crossAttnSublayer eps X_enc (L.selfAttnSublayer eps Y))
        (L.ffn.evalSeq act (L.crossAttnSublayer eps X_enc (L.selfAttnSublayer eps Y))) := rfl

@[simp, grind =]
lemma eval_apply (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ} (X_enc : Fin n → Fin d_model → ℝ)
    (Y : Fin m → Fin d_model → ℝ) (i : Fin m) :
    L.eval act eps X_enc Y i =
      residualSublayer L.norm3 eps
        (L.crossAttnSublayer eps X_enc (L.selfAttnSublayer eps Y) i)
        (L.ffn.eval act (L.crossAttnSublayer eps X_enc (L.selfAttnSublayer eps Y) i)) := rfl

/-- `L.eval act eps` is `ContDiff ℝ r` jointly in `(X_enc, Y)` whenever `act` is `ContDiff ℝ r`,
`0 < eps`, and `0 < n`. -/
theorem contDiff_eval {m n : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn : 0 < n) :
    ContDiff ℝ r (fun p : (Fin n → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      L.eval act eps p.1 p.2) := by
  have hh1 : ContDiff ℝ r
      (fun p : (Fin n → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
        L.selfAttnSublayer eps p.2) :=
    (L.contDiff_selfAttnSublayer heps).comp contDiff_snd
  have hh2 : ContDiff ℝ r
      (fun p : (Fin n → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
        L.crossAttnSublayer eps p.1 (L.selfAttnSublayer eps p.2)) :=
    (L.contDiff_crossAttnSublayer heps hn).comp (contDiff_fst.prodMk hh1)
  exact contDiff_residualSublayerSeq_comp L.norm3 heps hh2 ((L.ffn.contDiff_evalSeq ha).comp hh2)

/-- Exact causal invariance of a `TransformerDecoderLayer`: row `i` depends only on target tokens
`Y j` for `j.val ≤ i.val`. -/
theorem eval_causal_congr (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (X_enc : Fin n → Fin d_model → ℝ) {Y₁ Y₂ : Fin m → Fin d_model → ℝ} {i : Fin m}
    (hY : ∀ j : Fin m, j.val ≤ i.val → Y₁ j = Y₂ j) :
    L.eval act eps X_enc Y₁ i = L.eval act eps X_enc Y₂ i := by
  have hs : L.selfAttnSublayer eps Y₁ i = L.selfAttnSublayer eps Y₂ i :=
    L.selfAttnSublayer_causal_congr eps hY
  have hc : L.crossAttnSublayer eps X_enc (L.selfAttnSublayer eps Y₁) i =
      L.crossAttnSublayer eps X_enc (L.selfAttnSublayer eps Y₂) i :=
    L.crossAttnSublayer_row_congr eps X_enc hs
  rw [eval_apply, eval_apply, hc]

end

/-- Sequentially compose a list of `TransformerDecoderLayer` blocks conditioned on `X_enc`. -/
noncomputable def evalStack :
    List (TransformerDecoderLayer h d_model d_k d_v d_ff) → (ℝ → ℝ) → ℝ →
      {m n : ℕ} → (Fin n → Fin d_model → ℝ) → (Fin m → Fin d_model → ℝ) →
      Fin m → Fin d_model → ℝ
  | [], _, _, _, _, _, Y => Y
  | L :: rest, act, eps, _, _, X_enc, Y => evalStack rest act eps X_enc (L.eval act eps X_enc Y)

@[simp, grind =]
lemma evalStack_nil (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (X_enc : Fin n → Fin d_model → ℝ) (Y : Fin m → Fin d_model → ℝ) :
    evalStack ([] : List (TransformerDecoderLayer h d_model d_k d_v d_ff)) act eps X_enc Y = Y :=
  rfl

@[simp, grind =]
lemma evalStack_cons (L : TransformerDecoderLayer h d_model d_k d_v d_ff)
    (rest : List (TransformerDecoderLayer h d_model d_k d_v d_ff)) (act : ℝ → ℝ) (eps : ℝ)
    {m n : ℕ} (X_enc : Fin n → Fin d_model → ℝ) (Y : Fin m → Fin d_model → ℝ) :
    evalStack (L :: rest) act eps X_enc Y =
      evalStack rest act eps X_enc (L.eval act eps X_enc Y) := rfl

/-- Evaluating a concatenated decoder stack equals sequential evaluation of its halves. -/
theorem evalStack_append (l₁ l₂ : List (TransformerDecoderLayer h d_model d_k d_v d_ff))
    (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ}
    (X_enc : Fin n → Fin d_model → ℝ) (Y : Fin m → Fin d_model → ℝ) :
    evalStack (l₁ ++ l₂) act eps X_enc Y =
      evalStack l₂ act eps X_enc (evalStack l₁ act eps X_enc Y) := by
  induction l₁ generalizing Y with
  | nil => rfl
  | cons L rest ih => exact ih (L.eval act eps X_enc Y)

/-- `evalStack layers act eps` is `ContDiff ℝ r` jointly in `(X_enc, Y)` whenever `act` is
`ContDiff ℝ r`, `0 < eps`, and `0 < n`. -/
theorem contDiff_evalStack (layers : List (TransformerDecoderLayer h d_model d_k d_v d_ff))
    {m n : ℕ} {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn : 0 < n) :
    ContDiff ℝ r (fun p : (Fin n → Fin d_model → ℝ) × (Fin m → Fin d_model → ℝ) ↦
      evalStack layers act eps p.1 p.2) := by
  induction layers with
  | nil => exact contDiff_snd
  | cons L rest ih => exact ih.comp (contDiff_fst.prodMk (L.contDiff_eval ha heps hn))

/-- Exact causal invariance for an arbitrary decoder layer stack: row `i` depends only on target
tokens `Y j` for `j.val ≤ i.val`. -/
theorem evalStack_causal_congr (layers : List (TransformerDecoderLayer h d_model d_k d_v d_ff))
    (act : ℝ → ℝ) (eps : ℝ) {m n : ℕ} (X_enc : Fin n → Fin d_model → ℝ)
    {Y₁ Y₂ : Fin m → Fin d_model → ℝ} {i : Fin m}
    (hY : ∀ j : Fin m, j.val ≤ i.val → Y₁ j = Y₂ j) :
    evalStack layers act eps X_enc Y₁ i = evalStack layers act eps X_enc Y₂ i := by
  induction layers generalizing Y₁ Y₂ with
  | nil => exact hY i le_rfl
  | cons L rest ih =>
    refine ih fun k hk ↦ L.eval_causal_congr act eps X_enc fun j hj ↦ ?_
    exact hY j (hj.trans hk)

end
end TransformerDecoderLayer

end Layers

/-! ### Full Sequence-to-Sequence Encoder-Decoder Transformer -/

section SequenceTransformer

/-- Full encoder-decoder Transformer mapping source `X : Fin n → Fin d_in → ℝ` and target
`Y : Fin m → Fin d_out → ℝ` to predicted sequences `Fin m → Fin d_out → ℝ`. -/
@[ext]
structure SequenceTransformer (d_in d_out d_model h d_k d_v d_ff n m : ℕ) where
  /-- Affine input embedding from `ℝ^{d_in}` to `ℝ^{d_model}`. -/
  inEmbed : AffineLayer d_in d_model
  /-- Affine target embedding from `ℝ^{d_out}` to `ℝ^{d_model}`. -/
  outEmbed : AffineLayer d_out d_model
  /-- Source positional encoding added to embedded input tokens. -/
  posEncIn : Fin n → Fin d_model → ℝ
  /-- Target positional encoding added to embedded target tokens. -/
  posEncOut : Fin m → Fin d_model → ℝ
  /-- Stack of encoder layers processing embedded source tokens. -/
  encoder : List (TransformerEncoderLayer h d_model d_k d_v d_ff)
  /-- Stack of causal decoder layers conditioned on encoded source memory. -/
  decoder : List (TransformerDecoderLayer h d_model d_k d_v d_ff)
  /-- Final affine output projection from `ℝ^{d_model}` to `ℝ^{d_out}`. -/
  outProj : AffineLayer d_model d_out

namespace SequenceTransformer
section
variable {d_in d_out d_model h d_k d_v d_ff n m : ℕ}
  (T : SequenceTransformer d_in d_out d_model h d_k d_v d_ff n m)

/-- Embed source sequence `X` into `Fin n → Fin d_model → ℝ` and add `posEncIn`. -/
def embedIn (X : Fin n → Fin d_in → ℝ) : Fin n → Fin d_model → ℝ :=
  fun i ↦ T.inEmbed.eval (X i) + T.posEncIn i

lemma embedIn_def (X : Fin n → Fin d_in → ℝ) :
    T.embedIn X = fun i ↦ T.inEmbed.eval (X i) + T.posEncIn i := rfl

@[simp, grind =]
lemma embedIn_apply (X : Fin n → Fin d_in → ℝ) (i : Fin n) :
    T.embedIn X i = T.inEmbed.eval (X i) + T.posEncIn i := rfl

/-- `T.embedIn` is `ContDiff ℝ r` on `Fin n → Fin d_in → ℝ` for every regularity order `r`. -/
theorem contDiff_embedIn {r : WithTop ℕ∞} : ContDiff ℝ r T.embedIn :=
  contDiff_pi.mpr fun i ↦
    (T.inEmbed.contDiff_eval.comp (contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_in → ℝ) i)).add
      contDiff_const

/-- Embed target sequence `Y` into `Fin m → Fin d_model → ℝ` and add `posEncOut`. -/
def embedOut (Y : Fin m → Fin d_out → ℝ) : Fin m → Fin d_model → ℝ :=
  fun i ↦ T.outEmbed.eval (Y i) + T.posEncOut i

lemma embedOut_def (Y : Fin m → Fin d_out → ℝ) :
    T.embedOut Y = fun i ↦ T.outEmbed.eval (Y i) + T.posEncOut i := rfl

@[simp, grind =]
lemma embedOut_apply (Y : Fin m → Fin d_out → ℝ) (i : Fin m) :
    T.embedOut Y i = T.outEmbed.eval (Y i) + T.posEncOut i := rfl

/-- `T.embedOut` is `ContDiff ℝ r` on `Fin m → Fin d_out → ℝ` for every regularity order `r`. -/
theorem contDiff_embedOut {r : WithTop ℕ∞} : ContDiff ℝ r T.embedOut :=
  contDiff_pi.mpr fun i ↦
    (T.outEmbed.contDiff_eval.comp (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_out → ℝ) i)).add
      contDiff_const

/-- Encode source sequence `X` via input embedding, positional encoding, and encoder stack. -/
noncomputable def encode (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ) :
    Fin n → Fin d_model → ℝ :=
  TransformerEncoderLayer.evalStack T.encoder act eps (T.embedIn X)

lemma encode_def (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ) :
    T.encode act eps X = TransformerEncoderLayer.evalStack T.encoder act eps (T.embedIn X) := rfl

/-- `T.encode act eps` is `ContDiff ℝ r` whenever `act` is `ContDiff ℝ r`, `0 < eps`, and
`0 < n`. -/
theorem contDiff_encode {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn : 0 < n) : ContDiff ℝ r (T.encode act eps) :=
  (TransformerEncoderLayer.contDiff_evalStack T.encoder ha heps hn).comp T.contDiff_embedIn

/-- Decode target sequence `Y` conditioned on encoded memory `X_enc`. -/
noncomputable def decode (act : ℝ → ℝ) (eps : ℝ) (X_enc : Fin n → Fin d_model → ℝ)
    (Y : Fin m → Fin d_out → ℝ) : Fin m → Fin d_model → ℝ :=
  TransformerDecoderLayer.evalStack T.decoder act eps X_enc (T.embedOut Y)

lemma decode_def (act : ℝ → ℝ) (eps : ℝ) (X_enc : Fin n → Fin d_model → ℝ)
    (Y : Fin m → Fin d_out → ℝ) :
    T.decode act eps X_enc Y =
      TransformerDecoderLayer.evalStack T.decoder act eps X_enc (T.embedOut Y) := rfl

/-- `T.decode act eps` is `ContDiff ℝ r` jointly in `(X_enc, Y)` whenever `act` is
`ContDiff ℝ r`, `0 < eps`, and `0 < n`. -/
theorem contDiff_decode {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn : 0 < n) :
    ContDiff ℝ r (fun p : (Fin n → Fin d_model → ℝ) × (Fin m → Fin d_out → ℝ) ↦
      T.decode act eps p.1 p.2) :=
  (TransformerDecoderLayer.contDiff_evalStack T.decoder ha heps hn).comp
    (contDiff_fst.prodMk (T.contDiff_embedOut.comp contDiff_snd))

/-- Causal invariance of `T.decode`: row `i` depends only on `Y j` for `j.val ≤ i.val`. -/
theorem decode_causal_congr (act : ℝ → ℝ) (eps : ℝ) (X_enc : Fin n → Fin d_model → ℝ)
    {Y₁ Y₂ : Fin m → Fin d_out → ℝ} {i : Fin m}
    (hY : ∀ j : Fin m, j.val ≤ i.val → Y₁ j = Y₂ j) :
    T.decode act eps X_enc Y₁ i = T.decode act eps X_enc Y₂ i := by
  refine TransformerDecoderLayer.evalStack_causal_congr T.decoder act eps X_enc fun j hj ↦ ?_
  rw [embedOut_apply, embedOut_apply, hY j hj]

/-- Raw linear-head forward pass of `SequenceTransformer`. -/
noncomputable def eval (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    (Y : Fin m → Fin d_out → ℝ) : Fin m → Fin d_out → ℝ :=
  fun i ↦ T.outProj.eval (T.decode act eps (T.encode act eps X) Y i)

lemma eval_def (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ) (Y : Fin m → Fin d_out → ℝ) :
    T.eval act eps X Y = fun i ↦ T.outProj.eval (T.decode act eps (T.encode act eps X) Y i) :=
  rfl

@[simp, grind =]
lemma eval_apply (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ) (Y : Fin m → Fin d_out → ℝ)
    (i : Fin m) :
    T.eval act eps X Y i = T.outProj.eval (T.decode act eps (T.encode act eps X) Y i) := rfl

/-- `T.eval act eps` is `ContDiff ℝ r` jointly in `(X, Y)` whenever `act` is `ContDiff ℝ r`,
`0 < eps`, and `0 < n`. -/
theorem contDiff_eval {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn : 0 < n) :
    ContDiff ℝ r (fun p : (Fin n → Fin d_in → ℝ) × (Fin m → Fin d_out → ℝ) ↦
      T.eval act eps p.1 p.2) := by
  have hdec : ContDiff ℝ r
      (fun p : (Fin n → Fin d_in → ℝ) × (Fin m → Fin d_out → ℝ) ↦
        T.decode act eps (T.encode act eps p.1) p.2) :=
    (T.contDiff_decode ha heps hn).comp
      (((T.contDiff_encode ha heps hn).comp contDiff_fst).prodMk contDiff_snd)
  exact contDiff_pi.mpr fun i ↦
    T.outProj.contDiff_eval.comp ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp hdec)

/-- Exact causal invariance of `T.eval`: perturbing future target tokens `Y j` with `j > i` leaves
row `i` identically unchanged. -/
theorem eval_causal_congr (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    {Y₁ Y₂ : Fin m → Fin d_out → ℝ} {i : Fin m}
    (hY : ∀ j : Fin m, j.val ≤ i.val → Y₁ j = Y₂ j) :
    T.eval act eps X Y₁ i = T.eval act eps X Y₂ i := by
  rw [eval_apply, eval_apply, T.decode_causal_congr act eps (T.encode act eps X) hY]

/-- Sigmoid-normalized forward pass applying `multidimAct Real.sigmoid` row-wise to `T.eval`. -/
noncomputable def evalSigmoid (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    (Y : Fin m → Fin d_out → ℝ) : Fin m → Fin d_out → ℝ :=
  fun i ↦ multidimAct Real.sigmoid (T.eval act eps X Y i)

lemma evalSigmoid_def (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    (Y : Fin m → Fin d_out → ℝ) :
    T.evalSigmoid act eps X Y = fun i ↦ multidimAct Real.sigmoid (T.eval act eps X Y i) := rfl

@[simp, grind =]
lemma evalSigmoid_apply (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    (Y : Fin m → Fin d_out → ℝ) (i : Fin m) (a : Fin d_out) :
    T.evalSigmoid act eps X Y i a = Real.sigmoid (T.eval act eps X Y i a) := rfl

/-- Every coordinate of `T.evalSigmoid` is strictly positive. -/
theorem evalSigmoid_pos (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    (Y : Fin m → Fin d_out → ℝ) (i : Fin m) (a : Fin d_out) :
    0 < T.evalSigmoid act eps X Y i a := Real.sigmoid_pos _

/-- Every coordinate of `T.evalSigmoid` is strictly less than `1`. -/
theorem evalSigmoid_lt_one (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    (Y : Fin m → Fin d_out → ℝ) (i : Fin m) (a : Fin d_out) :
    T.evalSigmoid act eps X Y i a < 1 := Real.sigmoid_lt_one _

/-- Every coordinate of `T.evalSigmoid` lies in the open unit interval `(0, 1)`. -/
theorem evalSigmoid_mem_Ioo (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    (Y : Fin m → Fin d_out → ℝ) (i : Fin m) (a : Fin d_out) :
    T.evalSigmoid act eps X Y i a ∈ Set.Ioo 0 1 :=
  ⟨T.evalSigmoid_pos act eps X Y i a, T.evalSigmoid_lt_one act eps X Y i a⟩

/-- Every coordinate of `T.evalSigmoid` lies in the closed unit interval `[0, 1]`. -/
theorem evalSigmoid_mem_Icc (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    (Y : Fin m → Fin d_out → ℝ) (i : Fin m) (a : Fin d_out) :
    T.evalSigmoid act eps X Y i a ∈ Set.Icc 0 1 :=
  ⟨(T.evalSigmoid_pos act eps X Y i a).le, (T.evalSigmoid_lt_one act eps X Y i a).le⟩

/-- `T.evalSigmoid act eps` is `ContDiff ℝ r` jointly in `(X, Y)` whenever `act` is
`ContDiff ℝ r`, `0 < eps`, and `0 < n`. -/
theorem contDiff_evalSigmoid {act : ℝ → ℝ} {r : WithTop ℕ∞} (ha : ContDiff ℝ r act)
    {eps : ℝ} (heps : 0 < eps) (hn : 0 < n) :
    ContDiff ℝ r (fun p : (Fin n → Fin d_in → ℝ) × (Fin m → Fin d_out → ℝ) ↦
      T.evalSigmoid act eps p.1 p.2) :=
  contDiff_pi.mpr fun i ↦
    (contDiff_multidimAct (contDiff_sigmoid.of_le le_top)).comp
      ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_out → ℝ) i).comp (T.contDiff_eval ha heps hn))

/-- Smooth (`ContDiff ℝ ⊤`) specialization of `contDiff_evalSigmoid` for `Real.tanh`. -/
theorem contDiff_evalSigmoid_tanh {eps : ℝ} (heps : 0 < eps) (hn : 0 < n) :
    ContDiff ℝ ⊤ (fun p : (Fin n → Fin d_in → ℝ) × (Fin m → Fin d_out → ℝ) ↦
      T.evalSigmoid Real.tanh eps p.1 p.2) :=
  T.contDiff_evalSigmoid (contDiff_tanh (k := ⊤)) heps hn

/-- Exact causal invariance of `T.evalSigmoid`: modifying future target tokens `Y j` with `j > i`
leaves row `i` identically unchanged. -/
theorem evalSigmoid_causal_congr (act : ℝ → ℝ) (eps : ℝ) (X : Fin n → Fin d_in → ℝ)
    {Y₁ Y₂ : Fin m → Fin d_out → ℝ} {i : Fin m}
    (hY : ∀ j : Fin m, j.val ≤ i.val → Y₁ j = Y₂ j) :
    T.evalSigmoid act eps X Y₁ i = T.evalSigmoid act eps X Y₂ i := by
  ext a; rw [evalSigmoid_apply, evalSigmoid_apply, T.eval_causal_congr act eps X hY]

end
end SequenceTransformer
end SequenceTransformer

/-! ### Non-Vacuity and Causal Invariance Witness -/

section Witnesses

private def witnessIdLayer : AffineLayer 2 2 := ⟨1, 0⟩

private def witnessShiftLayer : AffineLayer 2 2 :=
  ⟨(2 : ℝ) • 1, fun i ↦ if i = 0 then 1 else -1⟩

private def witnessHead : AttentionHead 2 2 2 :=
  ⟨witnessIdLayer, witnessShiftLayer, witnessIdLayer⟩

private def witnessMHA : MultiHeadAttention 1 2 2 2 := ⟨fun _ ↦ witnessHead, witnessIdLayer⟩

private def witnessFFN : FeedForwardSublayer 2 2 := ⟨witnessShiftLayer, witnessIdLayer⟩

private def witnessNorm : LayerNormAffine 2 := ⟨fun _ ↦ 1, 0⟩

private def witnessEncoderLayer : TransformerEncoderLayer 1 2 2 2 2 :=
  ⟨witnessMHA, witnessFFN, witnessNorm, witnessNorm⟩

private def witnessDecoderLayer : TransformerDecoderLayer 1 2 2 2 2 :=
  ⟨witnessMHA, witnessMHA, witnessFFN, witnessNorm, witnessNorm, witnessNorm⟩

private def witnessTransformer : SequenceTransformer 2 2 2 1 2 2 2 2 2 :=
  ⟨witnessIdLayer, witnessIdLayer, fun i a ↦ if i = a then 1 else 0,
    fun i a ↦ if i = 0 then (if a = 0 then 1 else 0) else 1,
    [witnessEncoderLayer], [witnessDecoderLayer], witnessShiftLayer⟩

private def witnessSrc : Fin 2 → Fin 2 → ℝ := fun i a ↦ if i = a then 1 else 0

private def witnessTgtA : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0

private def witnessTgtB : Fin 2 → Fin 2 → ℝ :=
  fun j a ↦ if j = 0 then (if a = 0 then 1 else 0) else (if a = 1 then 1 else 0)

/-- Nontrivial witness (`d_in = d_out = d_model = d_k = d_v = d_ff = 2`, `h = 1`, `n = m = 2`,
`Real.tanh`, `eps = 1`): `evalSigmoid` lies in `(0, 1)` and row `0` is invariant under changing
target token `1`. -/
theorem exists_sequenceTransformer_evalSigmoid_causal_invariant :
    ∃ (T : SequenceTransformer 2 2 2 1 2 2 2 2 2) (X Y₁ Y₂ : Fin 2 → Fin 2 → ℝ),
      T.encoder.length = 1 ∧ T.decoder.length = 1 ∧ Y₁ 0 = Y₂ 0 ∧ Y₁ 1 ≠ Y₂ 1 ∧
      (∀ i a, T.evalSigmoid Real.tanh 1 X Y₁ i a ∈ Set.Ioo 0 1) ∧
      T.evalSigmoid Real.tanh 1 X Y₁ 0 = T.evalSigmoid Real.tanh 1 X Y₂ 0 := by
  refine ⟨witnessTransformer, witnessSrc, witnessTgtA, witnessTgtB, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · ext a; simp [witnessTgtA, witnessTgtB]
  · intro h; have h0 := congrFun h 0; simp [witnessTgtA, witnessTgtB] at h0
  · exact fun i a ↦ witnessTransformer.evalSigmoid_mem_Ioo Real.tanh 1 witnessSrc witnessTgtA i a
  · refine witnessTransformer.evalSigmoid_causal_congr Real.tanh 1 witnessSrc fun j hj ↦ ?_
    have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hj0
    ext a; simp [witnessTgtA, witnessTgtB]

end Witnesses

end NeuralNetwork
