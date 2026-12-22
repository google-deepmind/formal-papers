/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# One- and Two-Dimensional Zero-Padding and Convolutional Neural Network Layers

This module develops foundational infrastructure for one- and two-dimensional convolutional
neural networks (CNNs) over sequence maps `Fin len → Fin inCh → ℝ` and multichannel spatial
feature maps `Fin H → Fin W → Fin C → ℝ`:

1. **Output dimensions and padding offsets**: `PaperLib.NeuralNetwork.validOutDim`, its 1D alias
   `PaperLib.NeuralNetwork.validOutLen`, `PaperLib.NeuralNetwork.samePadBefore`, and
   `PaperLib.NeuralNetwork.samePadTotal`, together with zero-output, positivity, unit-kernel,
   causal-padding, and same-padding dimension identities.
2. **One- and two-dimensional zero-padding and channel summation**:
   `PaperLib.NeuralNetwork.leftZeroPad`, `PaperLib.NeuralNetwork.leftZeroPadScalar`,
   `PaperLib.NeuralNetwork.zeroPad2D`, and `PaperLib.NeuralNetwork.sumChannels2D`, with
   prefix/suffix and interior recovery, boundary vanishing, `ℝ`-linearity, continuity, `ContDiff`
   smoothness, and the single-row identification
   `PaperLib.NeuralNetwork.zeroPad2D_one_row_eq_leftZeroPad`.
3. **One- and two-dimensional convolutional layers and unification**:
   `PaperLib.NeuralNetwork.Conv1DLayer` and `PaperLib.NeuralNetwork.Conv2DLayer` bundle filter
   kernels and channel biases with exact parameter counts (`paramCount`), valid cross-correlation
   (`validEval`), padded and same-padding evaluations (`paddedEval`, `sameEval`), and activated
   evaluations (`evalAct`, `sameEvalAct`), together with zero-bias linearity, receptive-field
   locality, spatial shift equivariance, output-channel decoupling, width-`1` / `1 × 1`
   correspondence with `NeuralNetwork.AffineLayer`, the 1D-to-2D embedding
   `Conv1DLayer.toConv2DLayer` and its inverse `Conv1DLayer.ofConv2DLayer`, `ContDiff ℝ n`
   smoothness, and explicit `kSize = 5` and `3 × 3` edge-detector witnesses.

## Main definitions

- Output dimensions and padding: `PaperLib.NeuralNetwork.validOutDim`,
  `PaperLib.NeuralNetwork.validOutLen`, `PaperLib.NeuralNetwork.samePadBefore`,
  `PaperLib.NeuralNetwork.samePadTotal`, `PaperLib.NeuralNetwork.leftZeroPad`,
  `PaperLib.NeuralNetwork.leftZeroPadScalar`, `PaperLib.NeuralNetwork.zeroPad2D`,
  `PaperLib.NeuralNetwork.sumChannels2D`.
- Convolutional layers: `PaperLib.NeuralNetwork.Conv2DLayer`,
  `PaperLib.NeuralNetwork.Conv2DLayer.paramCount`, `PaperLib.NeuralNetwork.Conv2DLayer.validEval`,
  `PaperLib.NeuralNetwork.Conv2DLayer.paddedEval`, `PaperLib.NeuralNetwork.Conv2DLayer.sameEval`,
  `PaperLib.NeuralNetwork.Conv2DLayer.evalAct`, `PaperLib.NeuralNetwork.Conv2DLayer.sameEvalAct`,
  `PaperLib.NeuralNetwork.Conv2DLayer.toAffineLayer2D`,
  `PaperLib.NeuralNetwork.Conv2DLayer.ofAffineLayer2D`,
  `PaperLib.NeuralNetwork.Conv1DLayer`, `PaperLib.NeuralNetwork.Conv1DLayer.paramCount`,
  `PaperLib.NeuralNetwork.Conv1DLayer.validEval`, `PaperLib.NeuralNetwork.Conv1DLayer.paddedEval`,
  `PaperLib.NeuralNetwork.Conv1DLayer.evalAct`, `PaperLib.NeuralNetwork.Conv1DLayer.toAffineLayer`,
  `PaperLib.NeuralNetwork.Conv1DLayer.ofAffineLayer`,
  `PaperLib.NeuralNetwork.Conv1DLayer.toConv2DLayer`,
  `PaperLib.NeuralNetwork.Conv1DLayer.ofConv2DLayer`.

## Main results

- Padding and dimension properties: `PaperLib.NeuralNetwork.validOutDim_samePad`,
  `PaperLib.NeuralNetwork.validOutDim_causalPad`, `PaperLib.NeuralNetwork.validOutLen_causalPad`,
  `PaperLib.NeuralNetwork.leftZeroPad_self`, `PaperLib.NeuralNetwork.leftZeroPad_prefix_zero`,
  `PaperLib.NeuralNetwork.leftZeroPad_suffix`, `PaperLib.NeuralNetwork.contDiff_leftZeroPad`,
  `PaperLib.NeuralNetwork.contDiff_leftZeroPadScalar`, `PaperLib.NeuralNetwork.zeroPad2D_interior`,
  `PaperLib.NeuralNetwork.zeroPad2D_self`, `PaperLib.NeuralNetwork.contDiff_zeroPad2D`,
  `PaperLib.NeuralNetwork.zeroPad2D_one_row_eq_leftZeroPad`,
  `PaperLib.NeuralNetwork.contDiff_sumChannels2D`.
- Convolutional layer properties and 1D–2D bridge:
  `PaperLib.NeuralNetwork.Conv2DLayer.validEval_add`,
  `PaperLib.NeuralNetwork.Conv2DLayer.sameEval_add`,
  `PaperLib.NeuralNetwork.Conv2DLayer.validEval_shift`,
  `PaperLib.NeuralNetwork.Conv2DLayer.validEval_one_one_eq_affineLayer`,
  `PaperLib.NeuralNetwork.Conv2DLayer.contDiff_sameEvalAct`,
  `PaperLib.NeuralNetwork.Conv1DLayer.validEval_add`,
  `PaperLib.NeuralNetwork.Conv1DLayer.validEval_shift`,
  `PaperLib.NeuralNetwork.Conv1DLayer.validEval_kSize_one_eq_affineLayer`,
  `PaperLib.NeuralNetwork.Conv1DLayer.ofConv2DLayer_toConv2DLayer`,
  `PaperLib.NeuralNetwork.Conv1DLayer.toConv2DLayer_ofConv2DLayer`,
  `PaperLib.NeuralNetwork.Conv1DLayer.paramCount_toConv2DLayer`,
  `PaperLib.NeuralNetwork.Conv1DLayer.toConv2DLayer_validEval`,
  `PaperLib.NeuralNetwork.Conv1DLayer.toConv2DLayer_toAffineLayer2D`,
  `PaperLib.NeuralNetwork.Conv1DLayer.contDiff_paddedEval`.

## References

- S. G. Mallat, *A Wavelet Tour of Signal Processing*, Academic Press, San Diego, CA, 1999,
  `doi:10.1016/b978-0-12-466606-1.x5000-4`.
- D.-X. Zhou, *Universality of deep convolutional neural networks*, Appl. Comput. Harmon. Anal.
  **48** (2019), 787–794, `doi:10.1016/j.acha.2019.06.004`.
- C. F. Higham and D. J. Higham, *Deep Learning: An Introduction for Applied Mathematicians*,
  SIAM Review (2019), `doi:10.1137/18m1165748`.
- B. D. Ripley, *Pattern Recognition and Neural Networks*, Cambridge University Press, 1996,
  `doi:10.1017/cbo9780511812651`.
- T. Hastie, R. Tibshirani, and J. Friedman, *The Elements of Statistical Learning*, Springer
  Series in Statistics, Springer, 2009, `doi:10.1007/978-0-387-84858-7`.
- J. Schmidhuber, *Deep learning in neural networks: An overview*, Neural Networks **61** (2014),
  85–117, `doi:10.1016/j.neunet.2014.09.003`.
- J. Berner, P. Grohs, G. Kutyniok, and P. Petersen, *The Modern Mathematics of Deep Learning*,
  in *Mathematical Aspects of Deep Learning*, Cambridge University Press, 2022, pp. 1–111,
  `doi:10.1017/9781009025096.002`.

## Tags

neural network, convolutional neural network, zero-padding, shift equivariance, smoothness
-/

public section

section
open NeuralNetwork

namespace PaperLib.NeuralNetwork

/-! ### Output Dimensions and Padding Offsets -/

section OutputDims

/-- Output spatial dimension `inDim + 1 - kDim` for valid-mode convolution of an input axis
of size `inDim` with kernel extent `kDim` (equal to `0` when `inDim < kDim`). -/
@[expose] def validOutDim (inDim kDim : ℕ) : ℕ := inDim + 1 - kDim

lemma validOutDim_def (inDim kDim : ℕ) : validOutDim inDim kDim = inDim + 1 - kDim := rfl

lemma validOutDim_eq_zero_of_lt {inDim kDim : ℕ} (h : inDim < kDim) :
    validOutDim inDim kDim = 0 := by
  simp only [validOutDim_def]
  omega

lemma validOutDim_pos_iff {inDim kDim : ℕ} :
    0 < validOutDim inDim kDim ↔ kDim ≤ inDim := by
  simp only [validOutDim_def]
  omega

@[simp, grind =]
lemma validOutDim_one (inDim : ℕ) : validOutDim inDim 1 = inDim := by
  simp only [validOutDim_def]
  omega

/-- Causal left-padding by `kDim - 1` zeros preserves dimension whenever `1 ≤ kDim`. -/
lemma validOutDim_causalPad {inDim kDim : ℕ} (hk : 1 ≤ kDim) :
    validOutDim ((kDim - 1) + inDim) kDim = inDim := by
  simp only [validOutDim_def]
  omega

/-- Output sequence length `seqLen + 1 - kSize` for valid-mode 1D convolution of a sequence
of length `seqLen` with kernel width `kSize` (equal to `0` when `seqLen < kSize`). -/
abbrev validOutLen (seqLen kSize : ℕ) : ℕ := validOutDim seqLen kSize

lemma validOutLen_def (seqLen kSize : ℕ) : validOutLen seqLen kSize = seqLen + 1 - kSize :=
  validOutDim_def seqLen kSize

lemma validOutLen_eq_zero_of_lt {seqLen kSize : ℕ} (h : seqLen < kSize) :
    validOutLen seqLen kSize = 0 :=
  validOutDim_eq_zero_of_lt h

lemma validOutLen_pos_iff {seqLen kSize : ℕ} :
    0 < validOutLen seqLen kSize ↔ kSize ≤ seqLen :=
  validOutDim_pos_iff

@[grind =]
lemma validOutLen_one (seqLen : ℕ) : validOutLen seqLen 1 = seqLen :=
  validOutDim_one seqLen

/-- Causal left-padding by `kSize - 1` zeros preserves sequence length whenever `1 ≤ kSize`. -/
lemma validOutLen_causalPad {seqLen kSize : ℕ} (hk : 1 ≤ kSize) :
    validOutLen ((kSize - 1) + seqLen) kSize = seqLen :=
  validOutDim_causalPad hk

/-- Leading zero-padding `(kDim - 1) / 2` before the input along a spatial axis for
same-dimension convolution with kernel extent `kDim`. -/
@[expose] def samePadBefore (kDim : ℕ) : ℕ := (kDim - 1) / 2

lemma samePadBefore_def (kDim : ℕ) : samePadBefore kDim = (kDim - 1) / 2 := rfl

@[simp, grind =]
lemma samePadBefore_zero : samePadBefore 0 = 0 := rfl

@[simp, grind =]
lemma samePadBefore_one : samePadBefore 1 = 0 := rfl

lemma samePadBefore_two_mul_add_one (r : ℕ) : samePadBefore (2 * r + 1) = r := by
  simp only [samePadBefore_def]
  omega

/-- Total zero-padding `kDim - 1` added along a spatial axis for same-dimension convolution with
kernel extent `kDim`. -/
@[expose] def samePadTotal (kDim : ℕ) : ℕ := kDim - 1

lemma samePadTotal_def (kDim : ℕ) : samePadTotal kDim = kDim - 1 := rfl

@[simp, grind =]
lemma samePadTotal_zero : samePadTotal 0 = 0 := rfl

@[simp, grind =]
lemma samePadTotal_one : samePadTotal 1 = 0 := rfl

lemma samePadBefore_le_samePadTotal (kDim : ℕ) : samePadBefore kDim ≤ samePadTotal kDim := by
  simp only [samePadBefore_def, samePadTotal_def]
  exact Nat.div_le_self _ _

/-- Adding `samePadTotal kDim` padding preserves the spatial dimension whenever `1 ≤ kDim`. -/
@[simp, grind =]
theorem validOutDim_samePad {inDim kDim : ℕ} (hk : 1 ≤ kDim) :
    validOutDim (inDim + samePadTotal kDim) kDim = inDim := by
  simp only [validOutDim_def, samePadTotal_def]
  omega

end OutputDims

/-! ### Left Zero-Padding for Sequences -/

section LeftZeroPad

/-- Left zero-padding (or trailing-suffix truncation when `targetLen < len`) of a multichannel
sequence `x : Fin len → Fin inCh → ℝ` to length `targetLen`. -/
@[expose] def leftZeroPad {inCh : ℕ} (targetLen : ℕ) {len : ℕ} (x : Fin len → Fin inCh → ℝ) :
    Fin targetLen → Fin inCh → ℝ :=
  fun t c ↦ if h : t.val + len < targetLen then 0 else x ⟨t.val + len - targetLen, by omega⟩ c

lemma leftZeroPad_def {inCh : ℕ} (targetLen : ℕ) {len : ℕ} (x : Fin len → Fin inCh → ℝ) :
    leftZeroPad targetLen x =
      fun t c ↦ if h : t.val + len < targetLen then 0 else x ⟨t.val +
        len - targetLen, by omega⟩ c :=
  rfl

@[grind =]
lemma leftZeroPad_apply {inCh targetLen len : ℕ} (x : Fin len → Fin inCh → ℝ)
    (t : Fin targetLen) (c : Fin inCh) :
    leftZeroPad targetLen x t c =
      if h : t.val + len < targetLen then 0 else x ⟨t.val + len - targetLen, by omega⟩ c :=
  rfl

lemma leftZeroPad_of_lt {inCh targetLen len : ℕ} (x : Fin len → Fin inCh → ℝ)
    {t : Fin targetLen} (ht : t.val + len < targetLen) (c : Fin inCh) :
    leftZeroPad targetLen x t c = 0 := by
  simp [leftZeroPad_apply, ht]

lemma leftZeroPad_of_le {inCh targetLen len : ℕ} (x : Fin len → Fin inCh → ℝ)
    {t : Fin targetLen} (ht : targetLen ≤ t.val + len) (c : Fin inCh) :
    leftZeroPad targetLen x t c = x ⟨t.val + len - targetLen, by omega⟩ c := by
  simp [leftZeroPad_apply, Nat.not_lt.mpr ht]

/-- Left zero-padding to the original length `len` returns `x` unchanged. -/
@[simp, grind =]
theorem leftZeroPad_self {inCh len : ℕ} (x : Fin len → Fin inCh → ℝ) :
    leftZeroPad len x = x := by
  ext t c
  rw [leftZeroPad_of_le x (by omega)]
  exact congrArg (fun idx ↦ x idx c) (Fin.ext (by dsimp; omega))

/-- When `len ≤ targetLen`, every index `t < targetLen - len` lies in the zero prefix. -/
theorem leftZeroPad_prefix_zero {inCh targetLen len : ℕ} (hle : len ≤ targetLen)
    (x : Fin len → Fin inCh → ℝ) {t : Fin targetLen} (ht : t.val < targetLen - len)
    (c : Fin inCh) :
    leftZeroPad targetLen x t c = 0 :=
  leftZeroPad_of_lt x (by omega) c

/-- When `len ≤ targetLen`, shifting index `j : Fin len` by `targetLen - len` recovers `x j`. -/
theorem leftZeroPad_suffix {inCh targetLen len : ℕ} (hle : len ≤ targetLen)
    (x : Fin len → Fin inCh → ℝ) (j : Fin len) (c : Fin inCh) :
    leftZeroPad targetLen x ⟨targetLen - len + j.val, by omega⟩ c = x j c := by
  rw [leftZeroPad_of_le x (by dsimp; omega)]
  exact congrArg (fun idx ↦ x idx c) (Fin.ext (by dsimp; omega))

/-- Left zero-padding maps the zero sequence to zero. -/
@[simp, grind =]
theorem leftZeroPad_zero {inCh targetLen len : ℕ} :
    leftZeroPad targetLen (0 : Fin len → Fin inCh → ℝ) = 0 := by
  ext t c
  simp only [leftZeroPad_apply]
  split_ifs <;> simp

/-- Left zero-padding preserves sequence addition. -/
@[simp, grind =]
theorem leftZeroPad_add {inCh targetLen len : ℕ} (x y : Fin len → Fin inCh → ℝ) :
    leftZeroPad targetLen (x + y) = leftZeroPad targetLen x + leftZeroPad targetLen y := by
  ext t c
  simp only [leftZeroPad_apply, Pi.add_apply]
  split_ifs <;> simp

/-- Left zero-padding commutes with scalar multiplication. -/
@[simp, grind =]
theorem leftZeroPad_smul {inCh targetLen len : ℕ} (r : ℝ) (x : Fin len → Fin inCh → ℝ) :
    leftZeroPad targetLen (r • x) = r • leftZeroPad targetLen x := by
  ext t c
  simp only [leftZeroPad_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- Left zero-padding `leftZeroPad targetLen` is `ContDiff ℝ k` for every regularity `k`. -/
theorem contDiff_leftZeroPad {inCh targetLen len : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (leftZeroPad (inCh := inCh) (len := len) targetLen) := by
  refine contDiff_pi.mpr fun t ↦ contDiff_pi.mpr fun c ↦ ?_
  by_cases h : t.val + len < targetLen
  · have hfun : (fun x : Fin len → Fin inCh → ℝ ↦ leftZeroPad targetLen x t c) = fun _ ↦ 0 :=
      funext fun x ↦ leftZeroPad_of_lt x h c
    rw [hfun]
    exact contDiff_const
  · have hle : targetLen ≤ t.val + len := Nat.le_of_not_lt h
    have hfun : (fun x : Fin len → Fin inCh → ℝ ↦ leftZeroPad targetLen x t c) =
        fun x ↦ x ⟨t.val + len - targetLen, by omega⟩ c :=
      funext fun x ↦ leftZeroPad_of_le x hle c
    rw [hfun]
    exact (contDiff_apply ℝ (fun _ : Fin inCh ↦ ℝ) c).comp
      (contDiff_apply ℝ (fun _ : Fin len ↦ Fin inCh → ℝ) ⟨t.val + len - targetLen, by omega⟩)

/-- Left zero-padding `leftZeroPad targetLen` is continuous on `Fin len → Fin inCh → ℝ`. -/
theorem continuous_leftZeroPad {inCh targetLen len : ℕ} :
    Continuous (leftZeroPad (inCh := inCh) (len := len) targetLen) :=
  (contDiff_leftZeroPad (k := 0)).continuous

/-- Left zero-padding of a single-channel scalar sequence `Fin len → ℝ` to length `targetLen`. -/
@[expose] def leftZeroPadScalar (targetLen : ℕ) {len : ℕ} (x : Fin len → ℝ) :
    Fin targetLen → ℝ :=
  fun t ↦ leftZeroPad targetLen (fun s (_ : Fin 1) ↦ x s) t 0

lemma leftZeroPadScalar_def (targetLen : ℕ) {len : ℕ} (x : Fin len → ℝ) :
    leftZeroPadScalar targetLen x =
      fun t ↦ leftZeroPad targetLen (fun s (_ : Fin 1) ↦ x s) t 0 :=
  rfl

@[grind =]
lemma leftZeroPadScalar_apply {targetLen len : ℕ} (x : Fin len → ℝ) (t : Fin targetLen) :
    leftZeroPadScalar targetLen x t =
      if h : t.val + len < targetLen then 0 else x ⟨t.val + len - targetLen, by omega⟩ :=
  rfl

/-- Left zero-padding a scalar sequence to its own length returns the original sequence. -/
@[simp, grind =]
theorem leftZeroPadScalar_self {len : ℕ} (x : Fin len → ℝ) :
    leftZeroPadScalar len x = x := by
  ext t
  simp [leftZeroPadScalar_apply]

/-- When `len ≤ targetLen`, every index `t < targetLen - len` of `leftZeroPadScalar` is zero. -/
theorem leftZeroPadScalar_prefix_zero {targetLen len : ℕ} (hle : len ≤ targetLen)
    (x : Fin len → ℝ) {t : Fin targetLen} (ht : t.val < targetLen - len) :
    leftZeroPadScalar targetLen x t = 0 :=
  leftZeroPad_prefix_zero hle (fun s (_ : Fin 1) ↦ x s) ht 0

/-- When `len ≤ targetLen`, shifting `j : Fin len` by `targetLen - len` recovers `x j`. -/
theorem leftZeroPadScalar_suffix {targetLen len : ℕ} (hle : len ≤ targetLen)
    (x : Fin len → ℝ) (j : Fin len) :
    leftZeroPadScalar targetLen x ⟨targetLen - len + j.val, by omega⟩ = x j :=
  leftZeroPad_suffix hle (fun s (_ : Fin 1) ↦ x s) j 0

/-- Scalar left zero-padding maps the zero sequence to zero. -/
@[simp, grind =]
theorem leftZeroPadScalar_zero {targetLen len : ℕ} :
    leftZeroPadScalar targetLen (0 : Fin len → ℝ) = 0 := by
  ext t
  simp only [leftZeroPadScalar_apply]
  split_ifs <;> simp

/-- Scalar left zero-padding preserves sequence addition. -/
@[simp, grind =]
theorem leftZeroPadScalar_add {targetLen len : ℕ} (x y : Fin len → ℝ) :
    leftZeroPadScalar targetLen (x + y) =
      leftZeroPadScalar targetLen x + leftZeroPadScalar targetLen y := by
  ext t
  simp only [leftZeroPadScalar_apply, Pi.add_apply]
  split_ifs <;> simp

/-- Scalar left zero-padding commutes with scalar multiplication. -/
@[simp, grind =]
theorem leftZeroPadScalar_smul {targetLen len : ℕ} (r : ℝ) (x : Fin len → ℝ) :
    leftZeroPadScalar targetLen (r • x) = r • leftZeroPadScalar targetLen x := by
  ext t
  simp only [leftZeroPadScalar_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- Scalar left zero-padding `leftZeroPadScalar targetLen` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_leftZeroPadScalar {targetLen len : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (leftZeroPadScalar (len := len) targetLen) := by
  refine contDiff_pi.mpr fun t ↦ ?_
  have hlift : ContDiff ℝ k (fun (x : Fin len → ℝ) (s : Fin len) (_ : Fin 1) ↦ x s) :=
    contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ (fun _ : Fin len ↦ ℝ) s
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((contDiff_apply ℝ (fun _ : Fin targetLen ↦ Fin 1 → ℝ) t).comp
      (contDiff_leftZeroPad.comp hlift))

/-- Scalar left zero-padding `leftZeroPadScalar targetLen` is continuous on `Fin len → ℝ`. -/
theorem continuous_leftZeroPadScalar {targetLen len : ℕ} :
    Continuous (leftZeroPadScalar (len := len) targetLen) :=
  (contDiff_leftZeroPadScalar (k := 0)).continuous

end LeftZeroPad

/-! ### Two-Dimensional Zero-Padding -/

section ZeroPad2D

/-- Two-dimensional spatial zero-padding embedding `x : Fin inH → Fin inW → Fin ch → ℝ` into a
buffer of spatial dimensions `outH × outW` starting at top-left offset `(padTop, padLeft)`. -/
@[expose] def zeroPad2D (padTop padLeft outH outW : ℕ) {inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) : Fin outH → Fin outW → Fin ch → ℝ :=
  fun r s c ↦
    if h : padTop ≤ r.val ∧ r.val < padTop + inH ∧ padLeft ≤ s.val ∧ s.val < padLeft + inW then
      x ⟨r.val - padTop, by omega⟩ ⟨s.val - padLeft, by omega⟩ c
    else 0

lemma zeroPad2D_def (padTop padLeft outH outW : ℕ) {inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) :
    zeroPad2D padTop padLeft outH outW x =
      fun r s c ↦
        if h : padTop ≤ r.val ∧ r.val < padTop + inH ∧ padLeft ≤ s.val ∧ s.val < padLeft + inW then
          x ⟨r.val - padTop, by omega⟩ ⟨s.val - padLeft, by omega⟩ c
        else 0 :=
  rfl

@[grind =]
lemma zeroPad2D_apply (padTop padLeft outH outW : ℕ) {inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) (r : Fin outH) (s : Fin outW) (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW x r s c =
      if h : padTop ≤ r.val ∧ r.val < padTop + inH ∧ padLeft ≤ s.val ∧ s.val < padLeft + inW then
        x ⟨r.val - padTop, by omega⟩ ⟨s.val - padLeft, by omega⟩ c
      else 0 :=
  rfl

lemma zeroPad2D_of_mem {padTop padLeft outH outW inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) {r : Fin outH} {s : Fin outW}
    (hr₁ : padTop ≤ r.val) (hr₂ : r.val < padTop + inH)
    (hs₁ : padLeft ≤ s.val) (hs₂ : s.val < padLeft + inW) (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW x r s c =
      x ⟨r.val - padTop, by omega⟩ ⟨s.val - padLeft, by omega⟩ c := by
  have h : padTop ≤ r.val ∧ r.val < padTop + inH ∧ padLeft ≤ s.val ∧ s.val < padLeft + inW :=
    ⟨hr₁, hr₂, hs₁, hs₂⟩
  simp [zeroPad2D_apply, h]

lemma zeroPad2D_of_not_mem {padTop padLeft outH outW inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) {r : Fin outH} {s : Fin outW}
    (h : ¬ (padTop ≤ r.val ∧ r.val < padTop + inH ∧ padLeft ≤ s.val ∧ s.val < padLeft + inW))
    (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW x r s c = 0 := by
  simp [zeroPad2D_apply, h]

/-- When `padTop + inH ≤ outH` and `padLeft + inW ≤ outW`, evaluating `zeroPad2D` at shifted
coordinates `(padTop + i, padLeft + j)` recovers `x i j` identically across all channels. -/
@[simp, grind =]
theorem zeroPad2D_interior {padTop padLeft outH outW inH inW ch : ℕ}
    (hH : padTop + inH ≤ outH) (hW : padLeft + inW ≤ outW)
    (x : Fin inH → Fin inW → Fin ch → ℝ) (i : Fin inH) (j : Fin inW) :
    zeroPad2D padTop padLeft outH outW x
      ⟨padTop + i.val, by omega⟩ ⟨padLeft + j.val, by omega⟩ = x i j := by
  ext c
  have hi := i.isLt
  have hj := j.isLt
  rw [zeroPad2D_of_mem x (Nat.le_add_right _ _) (by dsimp; omega)
    (Nat.le_add_right _ _) (by dsimp; omega) c]
  congr 1 <;> ext <;> simp

/-- Zero-padding with zero offsets to the original spatial dimensions returns `x` unchanged. -/
@[simp, grind =]
theorem zeroPad2D_self {inH inW ch : ℕ} (x : Fin inH → Fin inW → Fin ch → ℝ) :
    zeroPad2D 0 0 inH inW x = x := by
  ext r s c
  rw [zeroPad2D_of_mem x (by omega) (by omega) (by omega) (by omega) c]
  congr 1

lemma zeroPad2D_top_zero {padTop padLeft outH outW inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) {r : Fin outH} (hr : r.val < padTop)
    (s : Fin outW) (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW x r s c = 0 :=
  zeroPad2D_of_not_mem x (by omega) c

lemma zeroPad2D_bottom_zero {padTop padLeft outH outW inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) {r : Fin outH} (hr : padTop + inH ≤ r.val)
    (s : Fin outW) (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW x r s c = 0 :=
  zeroPad2D_of_not_mem x (by omega) c

lemma zeroPad2D_left_zero {padTop padLeft outH outW inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) (r : Fin outH)
    {s : Fin outW} (hs : s.val < padLeft) (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW x r s c = 0 :=
  zeroPad2D_of_not_mem x (by omega) c

lemma zeroPad2D_right_zero {padTop padLeft outH outW inH inW ch : ℕ}
    (x : Fin inH → Fin inW → Fin ch → ℝ) (r : Fin outH)
    {s : Fin outW} (hs : padLeft + inW ≤ s.val) (c : Fin ch) :
    zeroPad2D padTop padLeft outH outW x r s c = 0 :=
  zeroPad2D_of_not_mem x (by omega) c

/-- Two-dimensional zero-padding maps the zero feature map to zero. -/
@[simp, grind =]
theorem zeroPad2D_zero {padTop padLeft outH outW inH inW ch : ℕ} :
    zeroPad2D padTop padLeft outH outW (0 : Fin inH → Fin inW → Fin ch → ℝ) = 0 := by
  ext r s c
  simp only [zeroPad2D_apply]
  split_ifs <;> simp

/-- Two-dimensional zero-padding preserves feature-map addition. -/
@[simp, grind =]
theorem zeroPad2D_add {padTop padLeft outH outW inH inW ch : ℕ}
    (x y : Fin inH → Fin inW → Fin ch → ℝ) :
    zeroPad2D padTop padLeft outH outW (x + y) =
      zeroPad2D padTop padLeft outH outW x + zeroPad2D padTop padLeft outH outW y := by
  ext r s c
  simp only [zeroPad2D_apply, Pi.add_apply]
  split_ifs <;> simp

/-- Two-dimensional zero-padding commutes with scalar multiplication. -/
@[simp, grind =]
theorem zeroPad2D_smul {padTop padLeft outH outW inH inW ch : ℕ}
    (a : ℝ) (x : Fin inH → Fin inW → Fin ch → ℝ) :
    zeroPad2D padTop padLeft outH outW (a • x) =
      a • zeroPad2D padTop padLeft outH outW x := by
  ext r s c
  simp only [zeroPad2D_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- Two-dimensional zero-padding `zeroPad2D` is `ContDiff ℝ k` for every regularity `k`. -/
theorem contDiff_zeroPad2D {padTop padLeft outH outW inH inW ch : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (zeroPad2D (inH := inH) (inW := inW) (ch := ch) padTop padLeft outH outW) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  by_cases h : padTop ≤ r.val ∧ r.val < padTop + inH ∧ padLeft ≤ s.val ∧ s.val < padLeft + inW
  · have hfun :
        (fun x : Fin inH → Fin inW → Fin ch → ℝ ↦
          zeroPad2D padTop padLeft outH outW x r s c) =
        fun x ↦ x ⟨r.val - padTop, by omega⟩ ⟨s.val - padLeft, by omega⟩ c :=
      funext fun x ↦ zeroPad2D_of_mem x h.1 h.2.1 h.2.2.1 h.2.2.2 c
    rw [hfun]
    exact (contDiff_apply ℝ (fun _ : Fin ch ↦ ℝ) c).comp
      ((contDiff_apply ℝ (fun _ : Fin inW ↦ Fin ch → ℝ) ⟨s.val - padLeft, by omega⟩).comp
        (contDiff_apply ℝ (fun _ : Fin inH ↦ Fin inW → Fin ch → ℝ)
          ⟨r.val - padTop, by omega⟩))
  · have hfun :
        (fun x : Fin inH → Fin inW → Fin ch → ℝ ↦
          zeroPad2D padTop padLeft outH outW x r s c) = fun _ ↦ 0 :=
      funext fun x ↦ zeroPad2D_of_not_mem x h c
    rw [hfun]
    exact contDiff_const

/-- Two-dimensional zero-padding `zeroPad2D` is continuous on feature-map space. -/
theorem continuous_zeroPad2D {padTop padLeft outH outW inH inW ch : ℕ} :
    Continuous (zeroPad2D (inH := inH) (inW := inW) (ch := ch) padTop padLeft outH outW) :=
  (contDiff_zeroPad2D (k := 0)).continuous

/-- Embedding a 1D sequence `x : Fin len → Fin inCh → ℝ` as a single-row 2D feature map and
padding on the left by `targetLen - len` matches `leftZeroPad targetLen x` when
`len ≤ targetLen`. -/
theorem zeroPad2D_one_row_eq_leftZeroPad {inCh targetLen len : ℕ} (hle : len ≤ targetLen)
    (x : Fin len → Fin inCh → ℝ) (t : Fin targetLen) (c : Fin inCh) :
    zeroPad2D 0 (targetLen - len) 1 targetLen (fun _ : Fin 1 ↦ x) 0 t c =
      leftZeroPad targetLen x t c := by
  simp only [zeroPad2D_apply, leftZeroPad_apply, Fin.val_zero, zero_le, Nat.zero_add,
    Nat.zero_lt_one, true_and]
  split_ifs with h1 h2 h2
  · omega
  · exact congrArg (fun idx ↦ x idx c) (Fin.ext (by dsimp; omega))
  · rfl
  · omega

end ZeroPad2D

/-! ### Channel Summation for 2D Feature Maps -/

section SumChannels2D

/-- Sum all `C` channels at each spatial pixel `(r, s)` of a 2D feature map, producing a
single-channel `H × W × 1` feature map. -/
@[expose] def sumChannels2D {H W C : ℕ} (x : Fin H → Fin W → Fin C → ℝ) :
    Fin H → Fin W → Fin 1 → ℝ :=
  fun r s _ ↦ ∑ c : Fin C, x r s c

lemma sumChannels2D_def {H W C : ℕ} (x : Fin H → Fin W → Fin C → ℝ) :
    sumChannels2D x = fun r s _ ↦ ∑ c : Fin C, x r s c := rfl

@[grind =]
lemma sumChannels2D_apply {H W C : ℕ} (x : Fin H → Fin W → Fin C → ℝ)
    (r : Fin H) (s : Fin W) (k : Fin 1) :
    sumChannels2D x r s k = ∑ c : Fin C, x r s c := rfl

/-- Channel summation maps the zero feature map to zero. -/
@[simp, grind =]
theorem sumChannels2D_zero {H W C : ℕ} :
    sumChannels2D (0 : Fin H → Fin W → Fin C → ℝ) = 0 := by
  ext r s k
  simp [sumChannels2D_apply]

/-- Channel summation preserves feature-map addition. -/
@[simp, grind =]
theorem sumChannels2D_add {H W C : ℕ} (x y : Fin H → Fin W → Fin C → ℝ) :
    sumChannels2D (x + y) = sumChannels2D x + sumChannels2D y := by
  ext r s k
  simp [sumChannels2D_apply, Finset.sum_add_distrib]

/-- Channel summation commutes with scalar multiplication. -/
@[simp, grind =]
theorem sumChannels2D_smul {H W C : ℕ} (a : ℝ) (x : Fin H → Fin W → Fin C → ℝ) :
    sumChannels2D (a • x) = a • sumChannels2D x := by
  ext r s k
  simp [sumChannels2D_apply, Finset.mul_sum]

/-- Channel summation `sumChannels2D` is `ContDiff ℝ n` for every regularity order `n`. -/
theorem contDiff_sumChannels2D {H W C : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (sumChannels2D (H := H) (W := W) (C := C)) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun _ ↦ ?_
  change ContDiff ℝ n fun x : Fin H → Fin W → Fin C → ℝ ↦ ∑ c : Fin C, x r s c
  refine ContDiff.sum fun c _ ↦ ?_
  exact (contDiff_apply ℝ (fun _ : Fin C ↦ ℝ) c).comp
    ((contDiff_apply ℝ (fun _ : Fin W ↦ Fin C → ℝ) s).comp
      (contDiff_apply ℝ (fun _ : Fin H ↦ Fin W → Fin C → ℝ) r))

/-- Channel summation `sumChannels2D` is continuous on feature-map space. -/
theorem continuous_sumChannels2D {H W C : ℕ} :
    Continuous (sumChannels2D (H := H) (W := W) (C := C)) :=
  (contDiff_sumChannels2D (n := 0)).continuous

end SumChannels2D

/-! ### Two-Dimensional Convolutional Layers -/

section Conv2DLayer

/-- A 2D convolutional layer with `inCh` input channels, `outCh` output channels, kernel height
`kH`, and kernel width `kW`, storing convolution weights `kernel` and channel bias `bias`. -/
@[ext]
structure Conv2DLayer (inCh outCh kH kW : ℕ) where
  /-- Four-dimensional filter kernel tensor `W ∈ ℝ^{outCh × kH × kW × inCh}`. -/
  kernel : Fin outCh → Fin kH → Fin kW → Fin inCh → ℝ
  /-- Per-output-channel bias vector `b ∈ ℝ^{outCh}`. -/
  bias : Fin outCh → ℝ

namespace Conv2DLayer

/-- Number of scalar parameters `outCh * (kH * kW * inCh + 1)` in a `Conv2DLayer`. -/
@[expose] def paramCount {inCh outCh kH kW : ℕ} : Conv2DLayer inCh outCh kH kW → ℕ
  | _ => outCh * (kH * kW * inCh + 1)

@[simp, grind =]
lemma paramCount_eq {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) :
    L.paramCount = outCh * (kH * kW * inCh + 1) := rfl

/-- Valid-mode 2D cross-correlation evaluation mapping an input feature map
`x : Fin inH → Fin inW → Fin inCh → ℝ` to
`Fin (validOutDim inH kH) → Fin (validOutDim inW kW) → Fin outCh → ℝ`. -/
@[expose] def validEval {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) {inH inW : ℕ}
    (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    Fin (validOutDim inH kH) → Fin (validOutDim inW kW) → Fin outCh → ℝ :=
  fun r s c ↦
    (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
      L.kernel c kh kw i *
        x ⟨r.val + kh.val, by
            have hkh := kh.isLt; have hr := r.isLt; simp only [validOutDim] at hr; omega⟩
          ⟨s.val + kw.val, by
            have hkw := kw.isLt; have hs := s.isLt; simp only [validOutDim] at hs; omega⟩
          i) + L.bias c

lemma validEval_def {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) {inH inW : ℕ}
    (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.validEval x = fun r s c ↦
      (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
        L.kernel c kh kw i *
          x ⟨r.val + kh.val, by
              have hkh := kh.isLt; have hr := r.isLt; simp only [validOutDim] at hr; omega⟩
            ⟨s.val + kw.val, by
              have hkw := kw.isLt; have hs := s.isLt; simp only [validOutDim] at hs; omega⟩
            i) + L.bias c :=
  rfl

@[grind =]
lemma validEval_apply {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) {inH inW : ℕ}
    (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim inH kH)) (s : Fin (validOutDim inW kW)) (c : Fin outCh) :
    L.validEval x r s c =
      (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
        L.kernel c kh kw i *
          x ⟨r.val + kh.val, by
              have hkh := kh.isLt; have hr := r.isLt; simp only [validOutDim] at hr; omega⟩
            ⟨s.val + kw.val, by
              have hkw := kw.isLt; have hs := s.isLt; simp only [validOutDim] at hs; omega⟩
            i) + L.bias c :=
  rfl

/-- Symmetrically zero-padded 2D convolution: pads `x` by `padH` rows on top/bottom and `padW`
columns on left/right via `zeroPad2D`, then evaluates `L.validEval`. -/
@[expose] def paddedEval {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    (padH padW : ℕ) {inH inW : ℕ} (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    Fin (validOutDim (inH + 2 * padH) kH) →
      Fin (validOutDim (inW + 2 * padW) kW) → Fin outCh → ℝ :=
  L.validEval (zeroPad2D padH padW (inH + 2 * padH) (inW + 2 * padW) x)

lemma paddedEval_def {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    (padH padW : ℕ) {inH inW : ℕ} (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.paddedEval padH padW x =
      L.validEval (zeroPad2D padH padW (inH + 2 * padH) (inW + 2 * padW) x) :=
  rfl

@[grind =]
lemma paddedEval_apply {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW)
    (padH padW : ℕ) {inH inW : ℕ} (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim (inH + 2 * padH) kH))
    (s : Fin (validOutDim (inW + 2 * padW) kW)) (c : Fin outCh) :
    L.paddedEval padH padW x r s c =
      L.validEval (zeroPad2D padH padW (inH + 2 * padH) (inW + 2 * padW) x) r s c :=
  rfl

/-- Same-padding 2D convolution: pads `x` with leading offsets
`(samePadBefore kH, samePadBefore kW)` and total padding `(samePadTotal kH, samePadTotal kW)`
before evaluating `L.validEval`. -/
@[expose] def sameEval {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) {inH inW : ℕ}
    (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    Fin (validOutDim (inH + samePadTotal kH) kH) →
      Fin (validOutDim (inW + samePadTotal kW) kW) → Fin outCh → ℝ :=
  L.validEval
    (zeroPad2D (samePadBefore kH) (samePadBefore kW)
      (inH + samePadTotal kH) (inW + samePadTotal kW) x)

lemma sameEval_def {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) {inH inW : ℕ}
    (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.sameEval x =
      L.validEval
        (zeroPad2D (samePadBefore kH) (samePadBefore kW)
          (inH + samePadTotal kH) (inW + samePadTotal kW) x) :=
  rfl

@[grind =]
lemma sameEval_apply {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) {inH inW : ℕ}
    (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim (inH + samePadTotal kH) kH))
    (s : Fin (validOutDim (inW + samePadTotal kW) kW)) (c : Fin outCh) :
    L.sameEval x r s c =
      L.validEval
        (zeroPad2D (samePadBefore kH) (samePadBefore kW)
          (inH + samePadTotal kH) (inW + samePadTotal kW) x) r s c :=
  rfl

/-- Activated valid-mode 2D convolution applying scalar activation `a : ℝ → ℝ` entrywise after
`L.validEval`. -/
@[expose] def evalAct {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) (a : ℝ → ℝ)
    {inH inW : ℕ} (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    Fin (validOutDim inH kH) → Fin (validOutDim inW kW) → Fin outCh → ℝ :=
  fun r s c ↦ a (L.validEval x r s c)

lemma evalAct_def {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) (a : ℝ → ℝ)
    {inH inW : ℕ} (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.evalAct a x = fun r s c ↦ a (L.validEval x r s c) := rfl

@[grind =]
lemma evalAct_apply {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) (a : ℝ → ℝ)
    {inH inW : ℕ} (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim inH kH)) (s : Fin (validOutDim inW kW)) (c : Fin outCh) :
    L.evalAct a x r s c = a (L.validEval x r s c) := rfl

/-- Activated same-padding 2D convolution applying scalar activation `a : ℝ → ℝ` entrywise after
`L.sameEval`. -/
@[expose] def sameEvalAct {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) (a : ℝ → ℝ)
    {inH inW : ℕ} (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    Fin (validOutDim (inH + samePadTotal kH) kH) →
      Fin (validOutDim (inW + samePadTotal kW) kW) → Fin outCh → ℝ :=
  fun r s c ↦ a (L.sameEval x r s c)

lemma sameEvalAct_def {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) (a : ℝ → ℝ)
    {inH inW : ℕ} (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.sameEvalAct a x = fun r s c ↦ a (L.sameEval x r s c) := rfl

@[grind =]
lemma sameEvalAct_apply {inCh outCh kH kW : ℕ} (L : Conv2DLayer inCh outCh kH kW) (a : ℝ → ℝ)
    {inH inW : ℕ} (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim (inH + samePadTotal kH) kH))
    (s : Fin (validOutDim (inW + samePadTotal kW) kW)) (c : Fin outCh) :
    L.sameEvalAct a x r s c = a (L.sameEval x r s c) := rfl

/-! #### Zero-Bias Linearity, Locality, Shift Equivariance, and Channel Decoupling -/

/-- A zero-bias 2D convolutional layer maps the zero feature map to zero. -/
theorem validEval_zero {inCh outCh kH kW inH inW : ℕ} {L : Conv2DLayer inCh outCh kH kW}
    (hb : L.bias = 0) :
    L.validEval (0 : Fin inH → Fin inW → Fin inCh → ℝ) = 0 := by
  ext r s c
  simp [validEval_apply, hb]

/-- A zero-bias 2D convolutional layer preserves feature-map addition. -/
theorem validEval_add {inCh outCh kH kW inH inW : ℕ} {L : Conv2DLayer inCh outCh kH kW}
    (hb : L.bias = 0) (x y : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.validEval (x + y) = L.validEval x + L.validEval y := by
  ext r s c
  simp only [validEval_apply, hb, Pi.zero_apply, add_zero, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- A zero-bias 2D convolutional layer is homogeneous under scalar multiplication. -/
theorem validEval_smul {inCh outCh kH kW inH inW : ℕ} {L : Conv2DLayer inCh outCh kH kW}
    (hb : L.bias = 0) (a : ℝ) (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.validEval (a • x) = a • L.validEval x := by
  ext r s c
  simp only [validEval_apply, hb, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun kh _ ↦ Finset.sum_congr rfl fun kw _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A zero-bias symmetrically padded 2D convolutional layer preserves zero. -/
theorem paddedEval_zero {inCh outCh kH kW padH padW inH inW : ℕ}
    {L : Conv2DLayer inCh outCh kH kW} (hb : L.bias = 0) :
    L.paddedEval padH padW (0 : Fin inH → Fin inW → Fin inCh → ℝ) = 0 := by
  rw [paddedEval_def, zeroPad2D_zero, validEval_zero hb]

/-- A zero-bias symmetrically padded 2D convolutional layer preserves addition. -/
theorem paddedEval_add {inCh outCh kH kW padH padW inH inW : ℕ}
    {L : Conv2DLayer inCh outCh kH kW} (hb : L.bias = 0)
    (x y : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.paddedEval padH padW (x + y) =
      L.paddedEval padH padW x + L.paddedEval padH padW y := by
  rw [paddedEval_def, zeroPad2D_add, validEval_add hb, ← paddedEval_def, ← paddedEval_def]

/-- A zero-bias symmetrically padded 2D convolutional layer is homogeneous under scaling. -/
theorem paddedEval_smul {inCh outCh kH kW padH padW inH inW : ℕ}
    {L : Conv2DLayer inCh outCh kH kW} (hb : L.bias = 0)
    (a : ℝ) (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.paddedEval padH padW (a • x) = a • L.paddedEval padH padW x := by
  rw [paddedEval_def, zeroPad2D_smul, validEval_smul hb, ← paddedEval_def]

/-- A zero-bias same-padding 2D convolutional layer maps the zero feature map to zero. -/
theorem sameEval_zero {inCh outCh kH kW inH inW : ℕ} {L : Conv2DLayer inCh outCh kH kW}
    (hb : L.bias = 0) :
    L.sameEval (0 : Fin inH → Fin inW → Fin inCh → ℝ) = 0 := by
  rw [sameEval_def, zeroPad2D_zero, validEval_zero hb]

/-- A zero-bias same-padding 2D convolutional layer preserves feature-map addition. -/
theorem sameEval_add {inCh outCh kH kW inH inW : ℕ} {L : Conv2DLayer inCh outCh kH kW}
    (hb : L.bias = 0) (x y : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.sameEval (x + y) = L.sameEval x + L.sameEval y := by
  rw [sameEval_def, zeroPad2D_add, validEval_add hb, ← sameEval_def, ← sameEval_def]

/-- A zero-bias same-padding 2D convolutional layer is homogeneous under scalar multiplication. -/
theorem sameEval_smul {inCh outCh kH kW inH inW : ℕ} {L : Conv2DLayer inCh outCh kH kW}
    (hb : L.bias = 0) (a : ℝ) (x : Fin inH → Fin inW → Fin inCh → ℝ) :
    L.sameEval (a • x) = a • L.sameEval x := by
  rw [sameEval_def, zeroPad2D_smul, validEval_smul hb, ← sameEval_def]

/-- Receptive-field locality: `L.validEval` at `(r₁, s₁)` of `x` equals `L.validEval` at
`(r₂, s₂)` of `y` whenever their `kH × kW` spatial receptive-field windows coincide across all
input channels. -/
theorem validEval_eq_of_window_eq {inCh outCh kH kW inH₁ inW₁ inH₂ inW₂ : ℕ}
    (L : Conv2DLayer inCh outCh kH kW)
    {x : Fin inH₁ → Fin inW₁ → Fin inCh → ℝ}
    {y : Fin inH₂ → Fin inW₂ → Fin inCh → ℝ}
    {r₁ : Fin (validOutDim inH₁ kH)} {s₁ : Fin (validOutDim inW₁ kW)}
    {r₂ : Fin (validOutDim inH₂ kH)} {s₂ : Fin (validOutDim inW₂ kW)}
    (hwin : ∀ (kh : Fin kH) (kw : Fin kW),
      x ⟨r₁.val + kh.val, by
          have hkh := kh.isLt; have hr := r₁.isLt; simp only [validOutDim] at hr; omega⟩
        ⟨s₁.val + kw.val, by
          have hkw := kw.isLt; have hs := s₁.isLt; simp only [validOutDim] at hs; omega⟩ =
      y ⟨r₂.val + kh.val, by
          have hkh := kh.isLt; have hr := r₂.isLt; simp only [validOutDim] at hr; omega⟩
        ⟨s₂.val + kw.val, by
          have hkw := kw.isLt; have hs := s₂.isLt; simp only [validOutDim] at hs; omega⟩) :
    L.validEval x r₁ s₁ = L.validEval y r₂ s₂ := by
  ext c
  simp only [validEval_apply]
  congr 1
  refine Finset.sum_congr rfl fun kh _ ↦ Finset.sum_congr rfl fun kw _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hwin kh kw]

/-- Two-dimensional spatial translation equivariance: if `y` embeds `x` at spatial offset
`(δH, δW)`, then `L.validEval y (δH + r) (δW + s) = L.validEval x r s` for every valid output
pixel `(r, s)`. -/
theorem validEval_shift {inCh outCh kH kW inH inW outH outW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) (δH δW : ℕ)
    (hH : δH + inH ≤ outH) (hW : δW + inW ≤ outW)
    {x : Fin inH → Fin inW → Fin inCh → ℝ}
    {y : Fin outH → Fin outW → Fin inCh → ℝ}
    (hshift : ∀ (i : Fin inH) (j : Fin inW),
      y ⟨δH + i.val, by omega⟩ ⟨δW + j.val, by omega⟩ = x i j)
    (r : Fin (validOutDim inH kH)) (s : Fin (validOutDim inW kW)) :
    L.validEval y
      ⟨δH + r.val, by have hr := r.isLt; simp only [validOutDim] at hr ⊢; omega⟩
      ⟨δW + s.val, by have hs := s.isLt; simp only [validOutDim] at hs ⊢; omega⟩ =
      L.validEval x r s := by
  refine L.validEval_eq_of_window_eq (fun kh kw ↦ ?_)
  have hkh := kh.isLt; have hkw := kw.isLt; have hr := r.isLt; have hs := s.isLt
  simp only [validOutDim] at hr hs
  have hij := hshift ⟨r.val + kh.val, by omega⟩ ⟨s.val + kw.val, by omega⟩
  have heqH : (⟨δH + r.val + kh.val, by omega⟩ : Fin outH) = ⟨δH + (r.val + kh.val), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have heqW : (⟨δW + s.val + kw.val, by omega⟩ : Fin outW) = ⟨δW + (s.val + kw.val), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heqH, heqW, hij]

/-- Output-channel decoupling: output channel `c` of `L.validEval x r s` depends solely on
`L.kernel c` and `L.bias c`. -/
theorem validEval_eq_of_kernel_bias_eq {inCh outCh kH kW inH inW : ℕ}
    {L₁ L₂ : Conv2DLayer inCh outCh kH kW} {c : Fin outCh}
    (hk : L₁.kernel c = L₂.kernel c) (hb : L₁.bias c = L₂.bias c)
    (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim inH kH)) (s : Fin (validOutDim inW kW)) :
    L₁.validEval x r s c = L₂.validEval x r s c := by
  simp only [validEval_apply, hk, hb]

/-! #### `1 × 1` Kernel Correspondence with Pointwise `AffineLayer` -/

/-- Convert a `1 × 1` convolutional layer `Conv2DLayer inCh outCh 1 1` into its equivalent
pointwise `AffineLayer inCh outCh`. -/
@[expose] def toAffineLayer2D {inCh outCh : ℕ} (L : Conv2DLayer inCh outCh 1 1) :
    AffineLayer inCh outCh where
  weight := Matrix.of fun c i ↦ L.kernel c 0 0 i
  bias := L.bias

/-- Embed an `AffineLayer inCh outCh` as a `1 × 1` convolutional layer
`Conv2DLayer inCh outCh 1 1`. -/
@[expose] def ofAffineLayer2D {inCh outCh : ℕ} (A : AffineLayer inCh outCh) :
    Conv2DLayer inCh outCh 1 1 where
  kernel := fun c _ _ i ↦ A.weight c i
  bias := A.bias

@[simp, grind =]
lemma toAffineLayer2D_ofAffineLayer2D {inCh outCh : ℕ} (A : AffineLayer inCh outCh) :
    (ofAffineLayer2D A).toAffineLayer2D = A := by
  ext c i <;> rfl

@[simp, grind =]
lemma ofAffineLayer2D_toAffineLayer2D {inCh outCh : ℕ} (L : Conv2DLayer inCh outCh 1 1) :
    ofAffineLayer2D L.toAffineLayer2D = L := by
  ext c kh kw i
  · rw [Fin.eq_zero kh, Fin.eq_zero kw]; rfl
  · rfl

/-- Evaluating a `1 × 1` `Conv2DLayer` on a 2D feature map agrees at every pixel `(r, s)` with
pointwise evaluation of `L.toAffineLayer2D`. -/
theorem validEval_one_one_eq_affineLayer {inCh outCh inH inW : ℕ}
    (L : Conv2DLayer inCh outCh 1 1) (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim inH 1)) (s : Fin (validOutDim inW 1)) :
    L.validEval x r s =
      L.toAffineLayer2D.eval
        (x ⟨r.val, by have hr := r.isLt; simp at hr; omega⟩
           ⟨s.val, by have hs := s.isLt; simp at hs; omega⟩) := by
  ext c
  simp only [validEval_apply, Fin.sum_univ_one, AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct, toAffineLayer2D, Matrix.of_apply]
  rfl

/-- Evaluating `ofAffineLayer2D A` on a 2D feature map agrees at every pixel `(r, s)` with
`A.eval`. -/
theorem validEval_ofAffineLayer2D {inCh outCh inH inW : ℕ}
    (A : AffineLayer inCh outCh) (x : Fin inH → Fin inW → Fin inCh → ℝ)
    (r : Fin (validOutDim inH 1)) (s : Fin (validOutDim inW 1)) :
    (ofAffineLayer2D A).validEval x r s =
      A.eval
        (x ⟨r.val, by have hr := r.isLt; simp at hr; omega⟩
           ⟨s.val, by have hs := s.isLt; simp at hs; omega⟩) := by
  rw [validEval_one_one_eq_affineLayer, toAffineLayer2D_ofAffineLayer2D]

/-! #### Continuity and Smoothness (`ContDiff`) -/

/-- Valid-mode 2D convolution `L.validEval` is `ContDiff ℝ n` for every regularity order `n`. -/
theorem contDiff_validEval {inCh outCh kH kW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) {n : WithTop ℕ∞} :
    ContDiff ℝ n (L.validEval (inH := inH) (inW := inW)) := by
  refine contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦ ?_
  change ContDiff ℝ n fun x : Fin inH → Fin inW → Fin inCh → ℝ ↦
    (∑ kh : Fin kH, ∑ kw : Fin kW, ∑ i : Fin inCh,
      L.kernel c kh kw i * x ⟨r.val + kh.val, _⟩ ⟨s.val + kw.val, _⟩ i) + L.bias c
  refine (ContDiff.sum fun kh _ ↦ ContDiff.sum fun kw _ ↦ ContDiff.sum fun i _ ↦ ?_).add
    contDiff_const
  exact contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin inCh ↦ ℝ) i).comp
      ((contDiff_apply ℝ (fun _ : Fin inW ↦ Fin inCh → ℝ) _).comp
        (contDiff_apply ℝ (fun _ : Fin inH ↦ Fin inW → Fin inCh → ℝ) _)))

/-- Valid-mode 2D convolution `L.validEval` is continuous on feature-map space. -/
theorem continuous_validEval {inCh outCh kH kW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) :
    Continuous (L.validEval (inH := inH) (inW := inW)) :=
  (L.contDiff_validEval (n := 0)).continuous

/-- Symmetrically padded 2D convolution `L.paddedEval padH padW` is `ContDiff ℝ n`. -/
theorem contDiff_paddedEval {inCh outCh kH kW padH padW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) {n : WithTop ℕ∞} :
    ContDiff ℝ n (L.paddedEval padH padW (inH := inH) (inW := inW)) :=
  L.contDiff_validEval.comp contDiff_zeroPad2D

/-- Symmetrically padded 2D convolution `L.paddedEval padH padW` is continuous. -/
theorem continuous_paddedEval {inCh outCh kH kW padH padW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) :
    Continuous (L.paddedEval padH padW (inH := inH) (inW := inW)) :=
  L.continuous_validEval.comp continuous_zeroPad2D

/-- Same-padding 2D convolution `L.sameEval` is `ContDiff ℝ n` for every order `n`. -/
theorem contDiff_sameEval {inCh outCh kH kW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) {n : WithTop ℕ∞} :
    ContDiff ℝ n (L.sameEval (inH := inH) (inW := inW)) :=
  L.contDiff_validEval.comp contDiff_zeroPad2D

/-- Same-padding 2D convolution `L.sameEval` is continuous on feature-map space. -/
theorem continuous_sameEval {inCh outCh kH kW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) :
    Continuous (L.sameEval (inH := inH) (inW := inW)) :=
  L.continuous_validEval.comp continuous_zeroPad2D

/-- If `a : ℝ → ℝ` is continuous, then `L.evalAct a` is continuous on feature-map space. -/
theorem continuous_evalAct {inCh outCh kH kW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (L.evalAct a (inH := inH) (inW := inW)) :=
  continuous_pi fun r ↦ continuous_pi fun s ↦ continuous_pi fun c ↦
    ha.comp ((continuous_apply c).comp
      ((continuous_apply s).comp ((continuous_apply r).comp L.continuous_validEval)))

/-- If `a : ℝ → ℝ` is `ContDiff ℝ n`, then `L.evalAct a` is `ContDiff ℝ n`. -/
theorem contDiff_evalAct {inCh outCh kH kW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) {n : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (L.evalAct a (inH := inH) (inW := inW)) :=
  contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun s ↦ contDiff_pi.mpr fun c ↦
    ha.comp ((contDiff_apply ℝ _ c).comp
      ((contDiff_apply ℝ _ s).comp ((contDiff_apply ℝ _ r).comp L.contDiff_validEval)))

/-- If `a : ℝ → ℝ` is continuous, then `L.sameEvalAct a` is continuous on feature-map space. -/
theorem continuous_sameEvalAct {inCh outCh kH kW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (L.sameEvalAct a (inH := inH) (inW := inW)) :=
  (L.continuous_evalAct ha).comp continuous_zeroPad2D

/-- If `a : ℝ → ℝ` is `ContDiff ℝ n`, then `L.sameEvalAct a` is `ContDiff ℝ n`. -/
theorem contDiff_sameEvalAct {inCh outCh kH kW inH inW : ℕ}
    (L : Conv2DLayer inCh outCh kH kW) {n : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (L.sameEvalAct a (inH := inH) (inW := inW)) :=
  (L.contDiff_evalAct ha).comp contDiff_zeroPad2D

end Conv2DLayer

/-! #### Nontrivial `3 × 3` 2D Edge-Detector Witness -/

private def edgeKernel3x3 : Fin 1 → Fin 3 → Fin 3 → Fin 1 → ℝ :=
  fun _ _ kw _ ↦ if kw.val = 0 then -1 else if kw.val = 2 then 1 else 0

private def constImg5x5 : Fin 5 → Fin 5 → Fin 1 → ℝ := fun _ _ _ ↦ 2

private def stepImg5x5 : Fin 5 → Fin 5 → Fin 1 → ℝ :=
  fun _ s _ ↦ if s.val < 2 then 0 else 1

/-- Non-vacuity positive and negative witness for `Conv2DLayer` with `3 × 3` spatial kernel:
an explicit `3 × 3` horizontal-difference (Prewitt) vertical-edge filter with `10` scalar
parameters annihilates a constant `5 × 5` image, responds positively (`3`) across the vertical
step edge (`s = 0, 1`) while vanishing on the flat right half (`s = 2`), matches its shifted
response under `sameEval` at `(1, 1)`, and yields an empty output domain (`validOutDim 2 3 = 0`)
when the spatial extent is smaller than the `3 × 3` kernel. -/
private theorem exists_conv2d_edge_detector_witness :
    ∃ (L : Conv2DLayer 1 1 3 3) (x_const x_step : Fin 5 → Fin 5 → Fin 1 → ℝ),
      L.paramCount = 10 ∧
      (∀ (r : Fin (validOutDim 5 3)) (s : Fin (validOutDim 5 3)),
        L.validEval x_const r s 0 = 0) ∧
      L.validEval x_step ⟨0, by decide⟩ ⟨0, by decide⟩ 0 = 3 ∧
      L.validEval x_step ⟨0, by decide⟩ ⟨1, by decide⟩ 0 = 3 ∧
      L.validEval x_step ⟨0, by decide⟩ ⟨2, by decide⟩ 0 = 0 ∧
      L.sameEval x_step ⟨1, by decide⟩ ⟨1, by decide⟩ 0 =
        L.validEval x_step ⟨0, by decide⟩ ⟨0, by decide⟩ 0 ∧
      validOutDim 2 3 = 0 := by
  refine ⟨⟨edgeKernel3x3, 0⟩, constImg5x5, stepImg5x5, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro r s
    simp only [Conv2DLayer.validEval_apply, Fin.sum_univ_one, Fin.sum_univ_three, edgeKernel3x3,
      constImg5x5, Pi.zero_apply]
    norm_num
  · simp only [Conv2DLayer.validEval_apply, Fin.sum_univ_one, Fin.sum_univ_three, edgeKernel3x3,
      stepImg5x5, Pi.zero_apply]
    norm_num
  · simp only [Conv2DLayer.validEval_apply, Fin.sum_univ_one, Fin.sum_univ_three, edgeKernel3x3,
      stepImg5x5, Pi.zero_apply]
    norm_num
  · simp only [Conv2DLayer.validEval_apply, Fin.sum_univ_one, Fin.sum_univ_three, edgeKernel3x3,
      stepImg5x5, Pi.zero_apply]
    norm_num
  · have hshift := Conv2DLayer.validEval_shift ⟨edgeKernel3x3, 0⟩ 1 1
      (outH := 5 + samePadTotal 3) (outW := 5 + samePadTotal 3) (by decide) (by decide)
      (zeroPad2D_interior (by decide) (by decide) stepImg5x5)
      ⟨0, by decide⟩ ⟨0, by decide⟩
    rw [Conv2DLayer.sameEval_apply]
    exact congrFun hshift 0

end Conv2DLayer

/-! ### One-Dimensional Convolutional Layers and 1D–2D Unification -/

section Conv1DLayer

/-- A 1D convolutional layer with `inCh` input channels, `outCh` output channels, and kernel
width `kSize`, storing convolution weights `kernel` and output-channel bias `bias`. -/
@[ext]
structure Conv1DLayer (inCh outCh kSize : ℕ) where
  /-- Filter kernel tensor `W ∈ ℝ^{outCh × kSize × inCh}`. -/
  kernel : Fin outCh → Fin kSize → Fin inCh → ℝ
  /-- Per-output-channel bias vector `b ∈ ℝ^{outCh}`. -/
  bias : Fin outCh → ℝ

namespace Conv1DLayer

/-- Number of scalar parameters `outCh * (kSize * inCh + 1)` in a `Conv1DLayer`. -/
@[expose] def paramCount {inCh outCh kSize : ℕ} : Conv1DLayer inCh outCh kSize → ℕ
  | _ => outCh * (kSize * inCh + 1)

@[simp, grind =]
lemma paramCount_eq {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) :
    L.paramCount = outCh * (kSize * inCh + 1) := rfl

/-- Valid-mode 1D cross-correlation evaluation mapping an input sequence
`x : Fin seqLen → Fin inCh → ℝ` to `Fin (validOutLen seqLen kSize) → Fin outCh → ℝ`. -/
@[expose] def validEval {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) {seqLen : ℕ}
    (x : Fin seqLen → Fin inCh → ℝ) : Fin (validOutLen seqLen kSize) → Fin outCh → ℝ :=
  fun t c ↦ (∑ k : Fin kSize, ∑ i : Fin inCh, L.kernel c k i * x ⟨t.val + k.val, by
    have hk : k.val < kSize := k.isLt; have ht : t.val < seqLen + 1 - kSize := t.isLt; omega⟩ i) +
    L.bias c

lemma validEval_def {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) {seqLen : ℕ}
    (x : Fin seqLen → Fin inCh → ℝ) :
    L.validEval x = fun t c ↦ (∑ k : Fin kSize, ∑ i : Fin inCh, L.kernel c k i *
      x ⟨t.val + k.val, by
        have hk : k.val < kSize := k.isLt; have ht : t.val < seqLen + 1 - kSize :=
          t.isLt; omega⟩ i) +
      L.bias c :=
  rfl

@[grind =]
lemma validEval_apply {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) {seqLen : ℕ}
    (x : Fin seqLen → Fin inCh → ℝ) (t : Fin (validOutLen seqLen kSize)) (c : Fin outCh) :
    L.validEval x t c = (∑ k : Fin kSize, ∑ i : Fin inCh, L.kernel c k i *
      x ⟨t.val + k.val, by
        have hk : k.val < kSize := k.isLt; have ht : t.val < seqLen + 1 - kSize :=
          t.isLt; omega⟩ i) +
      L.bias c :=
  rfl

/-- Left zero-padded 1D convolution: prepends `padLen` zero steps to `x` via `leftZeroPad` and
evaluates `L.validEval`. -/
@[expose] def paddedEval {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize)
    (padLen : ℕ) {seqLen : ℕ} (x : Fin seqLen → Fin inCh → ℝ) :
    Fin (validOutLen (padLen + seqLen) kSize) → Fin outCh → ℝ :=
  L.validEval (leftZeroPad (padLen + seqLen) x)

lemma paddedEval_def {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) (padLen : ℕ)
    {seqLen : ℕ} (x : Fin seqLen → Fin inCh → ℝ) :
    L.paddedEval padLen x = L.validEval (leftZeroPad (padLen + seqLen) x) := rfl

@[grind =]
lemma paddedEval_apply {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) (padLen : ℕ)
    {seqLen : ℕ} (x : Fin seqLen → Fin inCh → ℝ)
    (t : Fin (validOutLen (padLen + seqLen) kSize)) (c : Fin outCh) :
    L.paddedEval padLen x t c = L.validEval (leftZeroPad (padLen + seqLen) x) t c :=
  rfl

/-- Activated valid-mode 1D convolution applying scalar activation `a : ℝ → ℝ` entrywise after
`L.validEval`. -/
@[expose] def evalAct {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) (a : ℝ → ℝ)
    {seqLen : ℕ} (x : Fin seqLen → Fin inCh → ℝ) :
    Fin (validOutLen seqLen kSize) → Fin outCh → ℝ :=
  fun t c ↦ a (L.validEval x t c)

lemma evalAct_def {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) (a : ℝ → ℝ)
    {seqLen : ℕ} (x : Fin seqLen → Fin inCh → ℝ) :
    L.evalAct a x = fun t c ↦ a (L.validEval x t c) := rfl

@[grind =]
lemma evalAct_apply {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) (a : ℝ → ℝ)
    {seqLen : ℕ} (x : Fin seqLen → Fin inCh → ℝ) (t : Fin (validOutLen seqLen kSize))
    (c : Fin outCh) :
    L.evalAct a x t c = a (L.validEval x t c) := rfl

/-! #### Zero-Bias Linearity, Locality, Shift Equivariance, and Channel Decoupling -/

/-- A zero-bias 1D convolutional layer maps the zero sequence to the zero sequence. -/
theorem validEval_zero {inCh outCh kSize seqLen : ℕ} {L : Conv1DLayer inCh outCh kSize}
    (hb : L.bias = 0) :
    L.validEval (0 : Fin seqLen → Fin inCh → ℝ) = 0 := by
  ext t c
  simp [validEval_apply, hb]

/-- A zero-bias 1D convolutional layer preserves sequence addition. -/
theorem validEval_add {inCh outCh kSize seqLen : ℕ} {L : Conv1DLayer inCh outCh kSize}
    (hb : L.bias = 0) (x y : Fin seqLen → Fin inCh → ℝ) :
    L.validEval (x + y) = L.validEval x + L.validEval y := by
  ext t c
  simp only [validEval_apply, hb, Pi.zero_apply, add_zero, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

/-- A zero-bias 1D convolutional layer is homogeneous under scalar multiplication. -/
theorem validEval_smul {inCh outCh kSize seqLen : ℕ} {L : Conv1DLayer inCh outCh kSize}
    (hb : L.bias = 0) (r : ℝ) (x : Fin seqLen → Fin inCh → ℝ) :
    L.validEval (r • x) = r • L.validEval x := by
  ext t c
  simp only [validEval_apply, hb, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A zero-bias padded 1D convolutional layer preserves the zero sequence. -/
theorem paddedEval_zero {inCh outCh kSize padLen seqLen : ℕ} {L : Conv1DLayer inCh outCh kSize}
    (hb : L.bias = 0) :
    L.paddedEval padLen (0 : Fin seqLen → Fin inCh → ℝ) = 0 := by
  rw [paddedEval_def, leftZeroPad_zero, validEval_zero hb]

/-- A zero-bias padded 1D convolutional layer preserves sequence addition. -/
theorem paddedEval_add {inCh outCh kSize padLen seqLen : ℕ} {L : Conv1DLayer inCh outCh kSize}
    (hb : L.bias = 0) (x y : Fin seqLen → Fin inCh → ℝ) :
    L.paddedEval padLen (x + y) = L.paddedEval padLen x + L.paddedEval padLen y := by
  rw [paddedEval_def, leftZeroPad_add, validEval_add hb, ← paddedEval_def, ← paddedEval_def]

/-- A zero-bias padded 1D convolutional layer is homogeneous under scalar multiplication. -/
theorem paddedEval_smul {inCh outCh kSize padLen seqLen : ℕ} {L : Conv1DLayer inCh outCh kSize}
    (hb : L.bias = 0) (r : ℝ) (x : Fin seqLen → Fin inCh → ℝ) :
    L.paddedEval padLen (r • x) = r • L.paddedEval padLen x := by
  rw [paddedEval_def, leftZeroPad_smul, validEval_smul hb, ← paddedEval_def]

/-- Receptive-field locality across arbitrary sequence lengths: `L.validEval` at output index
`t₁` of `x` equals `L.validEval` at output index `t₂` of `y` whenever the length-`kSize` input
windows `[t₁, t₁ + kSize)` and `[t₂, t₂ + kSize)` agree identically. -/
theorem validEval_eq_of_window_eq {inCh outCh kSize len₁ len₂ : ℕ}
    (L : Conv1DLayer inCh outCh kSize)
    {x : Fin len₁ → Fin inCh → ℝ} {y : Fin len₂ → Fin inCh → ℝ}
    {t₁ : Fin (validOutLen len₁ kSize)} {t₂ : Fin (validOutLen len₂ kSize)}
    (hwin : ∀ k : Fin kSize,
      x ⟨t₁.val + k.val, by
          have hk := k.isLt; have ht := t₁.isLt; simp only [validOutDim] at ht; omega⟩ =
      y ⟨t₂.val + k.val, by
          have hk := k.isLt; have ht := t₂.isLt; simp only [validOutDim] at ht; omega⟩) :
    L.validEval x t₁ = L.validEval y t₂ := by
  ext c
  simp only [validEval_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hwin k]

/-- Translation (shift) equivariance of valid 1D convolution: if `y` extends `x` at offset `δ`,
i.e. `y (δ + s) = x s` for all `s : Fin seqLen`, then `L.validEval y (δ + t) = L.validEval x t`
for every valid output index `t : Fin (validOutLen seqLen kSize)`. -/
theorem validEval_shift {inCh outCh kSize seqLen : ℕ} (L : Conv1DLayer inCh outCh kSize)
    (δ : ℕ) {x : Fin seqLen → Fin inCh → ℝ} {y : Fin (δ + seqLen) → Fin inCh → ℝ}
    (hshift : ∀ s : Fin seqLen, y ⟨δ + s.val, by omega⟩ = x s)
    (t : Fin (validOutLen seqLen kSize)) :
    L.validEval y ⟨δ + t.val, by have ht := t.isLt; simp only [validOutDim] at ht ⊢; omega⟩ =
      L.validEval x t := by
  refine L.validEval_eq_of_window_eq (fun k ↦ ?_)
  have hk := k.isLt; have ht := t.isLt
  simp only [validOutDim] at ht
  have hs := hshift ⟨t.val + k.val, by omega⟩
  have heq :
      (⟨δ + t.val + k.val, by omega⟩ : Fin (δ + seqLen)) = ⟨δ + (t.val + k.val), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [heq, hs]

/-- Output-channel decoupling: output channel `c` of `L.validEval x t` depends solely on
`L.kernel c` and `L.bias c`. -/
theorem validEval_eq_of_kernel_bias_eq {inCh outCh kSize seqLen : ℕ}
    {L₁ L₂ : Conv1DLayer inCh outCh kSize} {c : Fin outCh}
    (hk : L₁.kernel c = L₂.kernel c) (hb : L₁.bias c = L₂.bias c)
    (x : Fin seqLen → Fin inCh → ℝ) (t : Fin (validOutLen seqLen kSize)) :
    L₁.validEval x t c = L₂.validEval x t c := by
  simp only [validEval_apply, hk, hb]

/-! #### Kernel-Width-1 Correspondence with Pointwise `AffineLayer` -/

/-- Convert a width-1 convolutional layer `Conv1DLayer inCh outCh 1` into its equivalent
pointwise `AffineLayer inCh outCh`. -/
@[expose] def toAffineLayer {inCh outCh : ℕ} (L : Conv1DLayer inCh outCh 1) :
    AffineLayer inCh outCh where
  weight := Matrix.of fun c i ↦ L.kernel c 0 i
  bias := L.bias

/-- Embed an `AffineLayer inCh outCh` as a width-1 `Conv1DLayer inCh outCh 1`. -/
@[expose] def ofAffineLayer {inCh outCh : ℕ} (A : AffineLayer inCh outCh) :
    Conv1DLayer inCh outCh 1 where
  kernel := fun c _ i ↦ A.weight c i
  bias := A.bias

@[simp, grind =]
lemma toAffineLayer_ofAffineLayer {inCh outCh : ℕ} (A : AffineLayer inCh outCh) :
    (ofAffineLayer A).toAffineLayer = A := by
  ext c i <;> rfl

@[simp, grind =]
lemma ofAffineLayer_toAffineLayer {inCh outCh : ℕ} (L : Conv1DLayer inCh outCh 1) :
    ofAffineLayer L.toAffineLayer = L := by
  ext c k i
  · rw [Fin.eq_zero k]; rfl
  · rfl

/-- Evaluating a kernel-width-1 `Conv1DLayer` on a sequence agrees at every time step `t` with
pointwise evaluation of `L.toAffineLayer`. -/
theorem validEval_kSize_one_eq_affineLayer {inCh outCh seqLen : ℕ}
    (L : Conv1DLayer inCh outCh 1) (x : Fin seqLen → Fin inCh → ℝ)
    (t : Fin (validOutLen seqLen 1)) :
    L.validEval x t = L.toAffineLayer.eval (x ⟨t.val, by
      have ht := t.isLt; simp at ht; omega⟩) := by
  ext c
  simp only [validEval_apply, Fin.sum_univ_one, AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct, toAffineLayer, Matrix.of_apply]
  rfl

/-- Evaluating `ofAffineLayer A` on a sequence agrees at every time step `t` with `A.eval`. -/
theorem validEval_ofAffineLayer {inCh outCh seqLen : ℕ}
    (A : AffineLayer inCh outCh) (x : Fin seqLen → Fin inCh → ℝ)
    (t : Fin (validOutLen seqLen 1)) :
    (ofAffineLayer A).validEval x t =
      A.eval (x ⟨t.val, by have ht := t.isLt; simp at ht; omega⟩) := by
  rw [validEval_kSize_one_eq_affineLayer, toAffineLayer_ofAffineLayer]

/-! #### 1D-to-2D Convolutional Layer Embedding -/

/-- Embed a 1D convolutional layer `Conv1DLayer inCh outCh kSize` as a single-row 2D
convolutional layer `Conv2DLayer inCh outCh 1 kSize`. -/
@[expose] def toConv2DLayer {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) :
    Conv2DLayer inCh outCh 1 kSize where
  kernel := fun c _ k i ↦ L.kernel c k i
  bias := L.bias

/-- Restrict a single-row 2D convolutional layer `Conv2DLayer inCh outCh 1 kSize` to a 1D
convolutional layer `Conv1DLayer inCh outCh kSize`. -/
@[expose] def ofConv2DLayer {inCh outCh kSize : ℕ} (L : Conv2DLayer inCh outCh 1 kSize) :
    Conv1DLayer inCh outCh kSize where
  kernel := fun c k i ↦ L.kernel c 0 k i
  bias := L.bias

@[simp, grind =]
lemma ofConv2DLayer_toConv2DLayer {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) :
    ofConv2DLayer L.toConv2DLayer = L := by
  ext c k i <;> rfl

@[simp, grind =]
lemma toConv2DLayer_ofConv2DLayer {inCh outCh kSize : ℕ} (L : Conv2DLayer inCh outCh 1 kSize) :
    (ofConv2DLayer L).toConv2DLayer = L := by
  ext c kh kw i
  · rw [Fin.eq_zero kh]; rfl
  · rfl

/-- Embedding a 1D convolutional layer as a `1 × kSize` 2D layer preserves parameter count. -/
theorem paramCount_toConv2DLayer {inCh outCh kSize : ℕ} (L : Conv1DLayer inCh outCh kSize) :
    L.toConv2DLayer.paramCount = L.paramCount := by
  simp

/-- Evaluating the single-row 2D embedding `L.toConv2DLayer` on a replicated-row sequence agrees
with `L.validEval`. -/
theorem toConv2DLayer_validEval {inCh outCh kSize seqLen : ℕ}
    (L : Conv1DLayer inCh outCh kSize) (x : Fin seqLen → Fin inCh → ℝ)
    (t : Fin (validOutLen seqLen kSize)) (c : Fin outCh) :
    L.toConv2DLayer.validEval (fun _ : Fin 1 ↦ x) ⟨0, by simp⟩ t c = L.validEval x t c := by
  simp only [Conv2DLayer.validEval_apply, validEval_apply, Fin.sum_univ_one, toConv2DLayer]

/-- For width-`1` layers, embedding into `Conv2DLayer` commutes with conversion to
`AffineLayer`. -/
theorem toConv2DLayer_toAffineLayer2D {inCh outCh : ℕ} (L : Conv1DLayer inCh outCh 1) :
    L.toConv2DLayer.toAffineLayer2D = L.toAffineLayer := by
  ext c i <;> rfl

/-! #### Continuity and Smoothness (`ContDiff`) -/

/-- Valid-mode 1D convolution `L.validEval` is `ContDiff ℝ n` for every regularity order `n`. -/
theorem contDiff_validEval {inCh outCh kSize seqLen : ℕ} (L : Conv1DLayer inCh outCh kSize)
    {n : WithTop ℕ∞} : ContDiff ℝ n (L.validEval (seqLen := seqLen)) := by
  refine contDiff_pi.mpr fun t ↦ contDiff_pi.mpr fun c ↦ ?_
  change ContDiff ℝ n fun x : Fin seqLen → Fin inCh → ℝ ↦
    (∑ k : Fin kSize, ∑ i : Fin inCh, L.kernel c k i * x ⟨t.val + k.val, _⟩ i) + L.bias c
  refine (ContDiff.sum fun k _ ↦ ContDiff.sum fun i _ ↦ ?_).add contDiff_const
  exact contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin inCh ↦ ℝ) i).comp
      (contDiff_apply ℝ (fun _ : Fin seqLen ↦ Fin inCh → ℝ) _))

/-- Valid-mode 1D convolution `L.validEval` is continuous on sequence space. -/
theorem continuous_validEval {inCh outCh kSize seqLen : ℕ} (L : Conv1DLayer inCh outCh kSize) :
    Continuous (L.validEval (seqLen := seqLen)) :=
  (L.contDiff_validEval (n := 0)).continuous

/-- Left-padded 1D convolution `L.paddedEval padLen` is continuous on sequence space. -/
theorem continuous_paddedEval {inCh outCh kSize padLen seqLen : ℕ}
    (L : Conv1DLayer inCh outCh kSize) :
    Continuous (L.paddedEval padLen (seqLen := seqLen)) :=
  L.continuous_validEval.comp continuous_leftZeroPad

/-- Left-padded 1D convolution `L.paddedEval padLen` is `ContDiff ℝ n` for every order `n`. -/
theorem contDiff_paddedEval {inCh outCh kSize padLen seqLen : ℕ}
    (L : Conv1DLayer inCh outCh kSize) {n : WithTop ℕ∞} :
    ContDiff ℝ n (L.paddedEval padLen (seqLen := seqLen)) :=
  L.contDiff_validEval.comp contDiff_leftZeroPad

/-- If `a : ℝ → ℝ` is continuous, then `L.evalAct a` is continuous on sequence space. -/
theorem continuous_evalAct {inCh outCh kSize seqLen : ℕ} (L : Conv1DLayer inCh outCh kSize)
    {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (L.evalAct a (seqLen := seqLen)) :=
  continuous_pi fun t ↦ continuous_pi fun c ↦
    ha.comp ((continuous_apply c).comp ((continuous_apply t).comp L.continuous_validEval))

/-- If `a : ℝ → ℝ` is `ContDiff ℝ n`, then `L.evalAct a` is `ContDiff ℝ n` on sequence space. -/
theorem contDiff_evalAct {inCh outCh kSize seqLen : ℕ} (L : Conv1DLayer inCh outCh kSize)
    {n : WithTop ℕ∞} {a : ℝ → ℝ} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n (L.evalAct a (seqLen := seqLen)) :=
  contDiff_pi.mpr fun t ↦ contDiff_pi.mpr fun c ↦
    ha.comp ((contDiff_apply ℝ _ c).comp ((contDiff_apply ℝ _ t).comp L.contDiff_validEval))

end Conv1DLayer

/-! #### Nontrivial `kSize = 5` Positive and Negative Witnesses -/

private def edgeKernel5 : Fin 1 → Fin 5 → Fin 1 → ℝ :=
  fun _ k _ ↦ if k.val = 0 then -1 else if k.val = 4 then 1 else 0

private def constSeq7 : Fin 7 → Fin 1 → ℝ := fun _ _ ↦ 3

private def stepSeq7 : Fin 7 → Fin 1 → ℝ := fun s _ ↦ if s.val < 2 then 0 else 1

/-- Non-vacuity positive and negative witness for `Conv1DLayer` with kernel width `kSize = 5`:
an explicit edge-difference filter (`kernel = [-1, 0, 0, 0, 1]`, `bias = 0`) annihilates a constant
length-7 sequence, responds positively (`1`) on edge windows of a step sequence while vanishing on
its flat suffix (`t = 2`), matches its shifted response under `leftZeroPad 8`, and produces an
empty output space (`validOutLen 4 5 = 0`) when the input length is shorter than the kernel
width. -/
private theorem exists_conv1d_edge_detector_witness :
    ∃ (L : Conv1DLayer 1 1 5) (x_const x_step : Fin 7 → Fin 1 → ℝ),
      L.paramCount = 6 ∧
      (∀ t : Fin (validOutLen 7 5), L.validEval x_const t 0 = 0) ∧
      L.validEval x_step ⟨0, by decide⟩ 0 = 1 ∧
      L.validEval x_step ⟨1, by decide⟩ 0 = 1 ∧
      L.validEval x_step ⟨2, by decide⟩ 0 = 0 ∧
      L.paddedEval 1 x_step ⟨1, by decide⟩ 0 = L.validEval x_step ⟨0, by decide⟩ 0 ∧
      validOutLen 4 5 = 0 := by
  refine ⟨⟨edgeKernel5, 0⟩, constSeq7, stepSeq7, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro t
    simp only [Conv1DLayer.validEval_apply, Fin.sum_univ_one, Fin.sum_univ_five, edgeKernel5,
      constSeq7, Pi.zero_apply]
    norm_num
  · simp only [Conv1DLayer.validEval_apply, Fin.sum_univ_one, Fin.sum_univ_five, edgeKernel5,
      stepSeq7, Pi.zero_apply]
    norm_num
  · simp only [Conv1DLayer.validEval_apply, Fin.sum_univ_one, Fin.sum_univ_five, edgeKernel5,
      stepSeq7, Pi.zero_apply]
    norm_num
  · simp only [Conv1DLayer.validEval_apply, Fin.sum_univ_one, Fin.sum_univ_five, edgeKernel5,
      stepSeq7, Pi.zero_apply]
    norm_num
  · have h1 := Conv1DLayer.validEval_shift ⟨edgeKernel5, 0⟩ 1
      (x := stepSeq7) (y := leftZeroPad 8 stepSeq7) (fun s ↦ by
        ext c
        rw [Fin.eq_zero c]
        exact leftZeroPad_suffix (by decide) stepSeq7 s 0)
      ⟨0, by decide⟩
    rw [Conv1DLayer.paddedEval_apply]
    exact congrFun h1 0

end Conv1DLayer

end PaperLib.NeuralNetwork

end
