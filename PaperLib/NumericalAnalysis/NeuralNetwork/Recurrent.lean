module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# LSTM Cells, Bidirectional Sequence Unrolling, and Inverted Dropout

This module develops foundational recurrent neural network and regularization
infrastructure in the `NeuralNetwork` namespace:

1. **LSTM gates and cells**: `NeuralNetwork.LstmGate` (parameterized by input weight, recurrent
   weight, and bias with `LstmGate.paramCount`, `LstmGate.preact`, and `LstmGate.eval`) and
   `NeuralNetwork.LstmCell` (bundling input, forget, candidate-cell, and output gates with
   `LstmCell.paramCount`, `LstmCell.stepCell`, `LstmCell.stepHidden`, and `LstmCell.step`),
   together with strict hidden-state boundedness (`|h_j| < 1`), continuity, and `ContDiff`
   smoothness.
2. **Sequence unrolling and bidirectional LSTM layers**: `NeuralNetwork.LstmCell.evalForwardPairs`,
   `NeuralNetwork.LstmCell.evalForwardSeq`, `NeuralNetwork.LstmCell.evalForwardFinal`, time-axis
   reversal `NeuralNetwork.reverseSeq`, backward unrolling `NeuralNetwork.LstmCell.evalBackwardSeq`
   and `NeuralNetwork.LstmCell.evalBackwardFinal`, and `NeuralNetwork.BidirectionalLstmLayer`
   with `BidirectionalLstmLayer.paramCount`, `BidirectionalLstmLayer.evalSeq`,
   `BidirectionalLstmLayer.evalFinal`, strict `(-1, 1)` bounds, `ContDiff` regularity, and
   nontrivial positive/asymmetry witnesses.
3. **Inverted dropout**: `NeuralNetwork.dropoutMaskEval` and `NeuralNetwork.seqDropoutEval` with
   zero-rate/all-true/all-false algebraic identities, single-coordinate and full-product
   Bernoulli expectation unbiasedness (`NeuralNetwork.dropout_unbiased_single`,
   `NeuralNetwork.dropoutMaskEval_expectation`, `NeuralNetwork.seqDropoutEval_expectation`) for
   `p ≠ 1`, explicit failure of unbiasedness at `p = 1`, and continuity/`ContDiff` smoothness.

## Main declarations

- LSTM gates and cells: `NeuralNetwork.LstmGate`, `NeuralNetwork.LstmGate.paramCount`,
  `NeuralNetwork.LstmGate.preact`, `NeuralNetwork.LstmGate.eval`,
  `NeuralNetwork.LstmGate.continuous_preact_uncurry`,
  `NeuralNetwork.LstmGate.contDiff_preact_uncurry`,
  `NeuralNetwork.LstmGate.continuous_eval_uncurry`, `NeuralNetwork.LstmGate.contDiff_eval_uncurry`,
  `NeuralNetwork.LstmCell`, `NeuralNetwork.LstmCell.paramCount`,
  `NeuralNetwork.LstmCell.paramCount_eq_sum_gates`, `NeuralNetwork.LstmCell.stepCell`,
  `NeuralNetwork.LstmCell.stepHidden`, `NeuralNetwork.LstmCell.step`,
  `NeuralNetwork.LstmCell.abs_stepHidden_lt_one`, `NeuralNetwork.LstmCell.abs_step_fst_lt_one`,
  `NeuralNetwork.LstmCell.step_fst_mem_Ioo`, `NeuralNetwork.LstmCell.continuous_step_uncurry`,
  `NeuralNetwork.LstmCell.contDiff_step_uncurry`, `NeuralNetwork.LstmCell.continuous_step`,
  `NeuralNetwork.LstmCell.contDiff_step`.
- Sequence unrolling and BiLSTM: `NeuralNetwork.LstmCell.evalForwardPairs`,
  `NeuralNetwork.LstmCell.evalForwardSeq`, `NeuralNetwork.LstmCell.evalForwardFinal`,
  `NeuralNetwork.reverseSeq`, `NeuralNetwork.LstmCell.evalBackwardSeq`,
  `NeuralNetwork.LstmCell.evalBackwardFinal`, `NeuralNetwork.LstmCell.abs_evalForwardSeq_lt_one`,
  `NeuralNetwork.LstmCell.abs_evalForwardFinal_lt_one`,
  `NeuralNetwork.LstmCell.abs_evalBackwardSeq_lt_one`,
  `NeuralNetwork.LstmCell.abs_evalBackwardFinal_lt_one`,
  `NeuralNetwork.LstmCell.continuous_evalForwardSeq`,
  `NeuralNetwork.LstmCell.contDiff_evalForwardSeq`,
  `NeuralNetwork.LstmCell.continuous_evalForwardFinal`,
  `NeuralNetwork.LstmCell.contDiff_evalForwardFinal`,
  `NeuralNetwork.LstmCell.continuous_evalBackwardSeq`,
  `NeuralNetwork.LstmCell.contDiff_evalBackwardSeq`,
  `NeuralNetwork.LstmCell.continuous_evalBackwardFinal`,
  `NeuralNetwork.LstmCell.contDiff_evalBackwardFinal`,
  `NeuralNetwork.BidirectionalLstmLayer`, `NeuralNetwork.BidirectionalLstmLayer.paramCount`,
  `NeuralNetwork.BidirectionalLstmLayer.evalSeq`,
  `NeuralNetwork.BidirectionalLstmLayer.evalFinal`,
  `NeuralNetwork.BidirectionalLstmLayer.abs_evalSeq_lt_one`,
  `NeuralNetwork.BidirectionalLstmLayer.abs_evalFinal_lt_one`,
  `NeuralNetwork.BidirectionalLstmLayer.continuous_evalSeq`,
  `NeuralNetwork.BidirectionalLstmLayer.contDiff_evalSeq`,
  `NeuralNetwork.BidirectionalLstmLayer.continuous_evalFinal`,
  `NeuralNetwork.BidirectionalLstmLayer.contDiff_evalFinal`,
  `NeuralNetwork.exists_lstm_and_bilstm_witnesses`.
- Inverted dropout: `NeuralNetwork.dropoutMaskEval`, `NeuralNetwork.seqDropoutEval`,
  `NeuralNetwork.dropoutMaskEval_zero_rate`, `NeuralNetwork.dropoutMaskEval_all_true`,
  `NeuralNetwork.dropoutMaskEval_all_false`, `NeuralNetwork.dropout_unbiased_single`,
  `NeuralNetwork.dropoutMaskEval_expectation`, `NeuralNetwork.seqDropoutEval_expectation`,
  `NeuralNetwork.exists_dropout_biased_at_one`, `NeuralNetwork.continuous_dropoutMaskEval`,
  `NeuralNetwork.contDiff_dropoutMaskEval`, `NeuralNetwork.continuous_seqDropoutEval`,
  `NeuralNetwork.contDiff_seqDropoutEval`.

## References

* J. Alberto Conejero, Òscar Garibo-i-Orts, Carlos Lizama, *Recovering discrete delayed
  fractional equations from trajectories*, arXiv:2309.03830 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace NeuralNetwork

private lemma contDiff_tanh_local {k : WithTop ℕ∞} : ContDiff ℝ k Real.tanh := by
  have hfun : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma contDiff_sigmoid_local {k : WithTop ℕ∞} : ContDiff ℝ k Real.sigmoid :=
  contDiff_sigmoid.of_le le_top

/-! ### LSTM Gates -/

section LstmGate

/-- A single LSTM gate parameterized by an input weight matrix `inWeight ∈ ℝ^{hidDim × inDim}`,
a recurrent weight matrix `recWeight ∈ ℝ^{hidDim × hidDim}`, and a bias `bias ∈ ℝ^{hidDim}`. -/
@[ext]
structure LstmGate (inDim hidDim : ℕ) where
  /-- Input-to-hidden weight matrix `W ∈ ℝ^{hidDim × inDim}`. -/
  inWeight : Matrix (Fin hidDim) (Fin inDim) ℝ
  /-- Hidden-to-hidden recurrent weight matrix `U ∈ ℝ^{hidDim × hidDim}`. -/
  recWeight : Matrix (Fin hidDim) (Fin hidDim) ℝ
  /-- Bias vector `b ∈ ℝ^{hidDim}`. -/
  bias : Fin hidDim → ℝ

namespace LstmGate

/-- Number of scalar parameters `hidDim * (inDim + hidDim + 1)` in an `LstmGate`. -/
def paramCount {inDim hidDim : ℕ} : LstmGate inDim hidDim → ℕ
  | _ => hidDim * (inDim + hidDim + 1)

@[simp, grind =]
lemma paramCount_eq {inDim hidDim : ℕ} (g : LstmGate inDim hidDim) :
    g.paramCount = hidDim * (inDim + hidDim + 1) := rfl

/-- Pre-activation affine form `W x + U h + b` of an LSTM gate. -/
def preact {inDim hidDim : ℕ} (g : LstmGate inDim hidDim)
    (x : Fin inDim → ℝ) (h : Fin hidDim → ℝ) : Fin hidDim → ℝ :=
  g.inWeight.mulVec x + g.recWeight.mulVec h + g.bias

lemma preact_def {inDim hidDim : ℕ} (g : LstmGate inDim hidDim)
    (x : Fin inDim → ℝ) (h : Fin hidDim → ℝ) :
    g.preact x h = g.inWeight.mulVec x + g.recWeight.mulVec h + g.bias := rfl

@[simp, grind =]
lemma preact_apply {inDim hidDim : ℕ} (g : LstmGate inDim hidDim)
    (x : Fin inDim → ℝ) (h : Fin hidDim → ℝ) (j : Fin hidDim) :
    g.preact x h j = (g.inWeight.mulVec x) j + (g.recWeight.mulVec h) j + g.bias j := rfl

/-- Activated gate output `act (W x + U h + b)` applied coordinatewise via `multidimAct`. -/
def eval {inDim hidDim : ℕ} (g : LstmGate inDim hidDim) (act : ℝ → ℝ)
    (x : Fin inDim → ℝ) (h : Fin hidDim → ℝ) : Fin hidDim → ℝ :=
  multidimAct act (g.preact x h)

lemma eval_def {inDim hidDim : ℕ} (g : LstmGate inDim hidDim) (act : ℝ → ℝ)
    (x : Fin inDim → ℝ) (h : Fin hidDim → ℝ) :
    g.eval act x h = multidimAct act (g.preact x h) := rfl

@[simp, grind =]
lemma eval_apply {inDim hidDim : ℕ} (g : LstmGate inDim hidDim) (act : ℝ → ℝ)
    (x : Fin inDim → ℝ) (h : Fin hidDim → ℝ) (j : Fin hidDim) :
    g.eval act x h j = act (g.preact x h j) := rfl

/-- Joint pre-activation `(x, h) ↦ g.preact x h` is `ContDiff ℝ k` for every regularity `k`. -/
theorem contDiff_preact_uncurry {inDim hidDim : ℕ} (g : LstmGate inDim hidDim)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin inDim → ℝ) × (Fin hidDim → ℝ) ↦ g.preact p.1 p.2) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  change ContDiff ℝ k fun p : (Fin inDim → ℝ) × (Fin hidDim → ℝ) ↦
    (∑ i : Fin inDim, g.inWeight j i * p.1 i) +
      (∑ i : Fin hidDim, g.recWeight j i * p.2 i) + g.bias j
  have h1 : ContDiff ℝ k fun p : (Fin inDim → ℝ) × (Fin hidDim → ℝ) ↦
      ∑ i : Fin inDim, g.inWeight j i * p.1 i :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_apply ℝ _ i).comp contDiff_fst)
  have h2 : ContDiff ℝ k fun p : (Fin inDim → ℝ) × (Fin hidDim → ℝ) ↦
      ∑ i : Fin hidDim, g.recWeight j i * p.2 i :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_apply ℝ _ i).comp contDiff_snd)
  exact (h1.add h2).add contDiff_const

/-- Joint pre-activation `(x, h) ↦ g.preact x h` is continuous. -/
theorem continuous_preact_uncurry {inDim hidDim : ℕ} (g : LstmGate inDim hidDim) :
    Continuous (fun p : (Fin inDim → ℝ) × (Fin hidDim → ℝ) ↦ g.preact p.1 p.2) :=
  (g.contDiff_preact_uncurry (k := 0)).continuous

/-- If `act : ℝ → ℝ` is `ContDiff ℝ k`, then `(x, h) ↦ g.eval act x h` is `ContDiff ℝ k`. -/
theorem contDiff_eval_uncurry {inDim hidDim : ℕ} (g : LstmGate inDim hidDim)
    {k : WithTop ℕ∞} {act : ℝ → ℝ} (ha : ContDiff ℝ k act) :
    ContDiff ℝ k (fun p : (Fin inDim → ℝ) × (Fin hidDim → ℝ) ↦ g.eval act p.1 p.2) :=
  contDiff_pi.mpr fun j ↦ ha.comp ((contDiff_apply ℝ _ j).comp g.contDiff_preact_uncurry)

/-- If `act : ℝ → ℝ` is continuous, then `(x, h) ↦ g.eval act x h` is continuous. -/
theorem continuous_eval_uncurry {inDim hidDim : ℕ} (g : LstmGate inDim hidDim)
    {act : ℝ → ℝ} (ha : Continuous act) :
    Continuous (fun p : (Fin inDim → ℝ) × (Fin hidDim → ℝ) ↦ g.eval act p.1 p.2) :=
  continuous_pi fun j ↦ ha.comp ((continuous_apply j).comp g.continuous_preact_uncurry)

end LstmGate

end LstmGate

/-! ### LSTM Cell and Single-Step Dynamics -/

section LstmCell

/-- A Long Short-Term Memory (LSTM) cell mapping input `x_t ∈ ℝ^{inDim}` and prior state
`(h_{t-1}, c_{t-1}) ∈ ℝ^{hidDim} × ℝ^{hidDim}` to `(h_t, c_t)` via input, forget, candidate-cell,
and output gates. -/
@[ext]
structure LstmCell (inDim hidDim : ℕ) where
  /-- Input gate `(W_i, U_i, b_i)`. -/
  inputGate : LstmGate inDim hidDim
  /-- Forget gate `(W_f, U_f, b_f)`. -/
  forgetGate : LstmGate inDim hidDim
  /-- Candidate cell gate `(W_c, U_c, b_c)`. -/
  cellGate : LstmGate inDim hidDim
  /-- Output gate `(W_o, U_o, b_o)`. -/
  outputGate : LstmGate inDim hidDim

namespace LstmCell

/-- Total number of scalar parameters `4 * hidDim * (inDim + hidDim + 1)` in an `LstmCell`. -/
def paramCount {inDim hidDim : ℕ} : LstmCell inDim hidDim → ℕ
  | _ => 4 * hidDim * (inDim + hidDim + 1)

@[simp, grind =]
lemma paramCount_eq {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim) :
    cell.paramCount = 4 * hidDim * (inDim + hidDim + 1) := rfl

/-- The parameter count of an `LstmCell` equals the sum of its four gate parameter counts. -/
theorem paramCount_eq_sum_gates {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim) :
    cell.paramCount =
      cell.inputGate.paramCount + cell.forgetGate.paramCount +
        cell.cellGate.paramCount + cell.outputGate.paramCount := by
  simp only [paramCount_eq, LstmGate.paramCount_eq]
  ring

/-- Next cell state `c_t = f_t ⊙ c_{t-1} + i_t ⊙ c̃_t` produced by one LSTM step. -/
noncomputable def stepCell {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (h c : Fin hidDim → ℝ) : Fin hidDim → ℝ :=
  fun j ↦ cell.forgetGate.eval Real.sigmoid x h j * c j +
    cell.inputGate.eval Real.sigmoid x h j * cell.cellGate.eval Real.tanh x h j

lemma stepCell_def {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (h c : Fin hidDim → ℝ) :
    cell.stepCell x h c = fun j ↦
      cell.forgetGate.eval Real.sigmoid x h j * c j +
        cell.inputGate.eval Real.sigmoid x h j * cell.cellGate.eval Real.tanh x h j :=
  rfl

@[simp, grind =]
lemma stepCell_apply {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (h c : Fin hidDim → ℝ) (j : Fin hidDim) :
    cell.stepCell x h c j =
      cell.forgetGate.eval Real.sigmoid x h j * c j +
        cell.inputGate.eval Real.sigmoid x h j * cell.cellGate.eval Real.tanh x h j :=
  rfl

/-- Next hidden state `h_t = o_t ⊙ tanh(c_t)` produced by one LSTM step. -/
noncomputable def stepHidden {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (h c : Fin hidDim → ℝ) : Fin hidDim → ℝ :=
  fun j ↦ cell.outputGate.eval Real.sigmoid x h j * Real.tanh (cell.stepCell x h c j)

lemma stepHidden_def {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (h c : Fin hidDim → ℝ) :
    cell.stepHidden x h c = fun j ↦
      cell.outputGate.eval Real.sigmoid x h j * Real.tanh (cell.stepCell x h c j) :=
  rfl

@[simp, grind =]
lemma stepHidden_apply {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (h c : Fin hidDim → ℝ) (j : Fin hidDim) :
    cell.stepHidden x h c j =
      cell.outputGate.eval Real.sigmoid x h j * Real.tanh (cell.stepCell x h c j) :=
  rfl

/-- Combined single-step LSTM state update `(h, c) ↦ (h', c')` on input `x`. -/
noncomputable def step {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (hc : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) :
    (Fin hidDim → ℝ) × (Fin hidDim → ℝ) :=
  (cell.stepHidden x hc.1 hc.2, cell.stepCell x hc.1 hc.2)

lemma step_def {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (hc : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) :
    cell.step x hc = (cell.stepHidden x hc.1 hc.2, cell.stepCell x hc.1 hc.2) := rfl

@[simp, grind =]
lemma step_fst {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (hc : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) :
    (cell.step x hc).1 = cell.stepHidden x hc.1 hc.2 := rfl

@[simp, grind =]
lemma step_snd {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (hc : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) :
    (cell.step x hc).2 = cell.stepCell x hc.1 hc.2 := rfl

/-- Every coordinate of the next LSTM hidden state `cell.stepHidden x h c j` lies strictly in
`(-1, 1)` regardless of weights, input, or previous states. -/
theorem abs_stepHidden_lt_one {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (h c : Fin hidDim → ℝ) (j : Fin hidDim) :
    |cell.stepHidden x h c j| < 1 := by
  rw [stepHidden_apply, LstmGate.eval_apply, abs_mul]
  have hs0 : 0 < Real.sigmoid (cell.outputGate.preact x h j) := Real.sigmoid_pos _
  have hs1 : Real.sigmoid (cell.outputGate.preact x h j) < 1 := Real.sigmoid_lt_one _
  have ht : |Real.tanh (cell.stepCell x h c j)| < 1 := Real.abs_tanh_lt_one _
  rw [abs_of_pos hs0]
  calc Real.sigmoid (cell.outputGate.preact x h j) * |Real.tanh (cell.stepCell x h c j)|
      ≤ 1 * |Real.tanh (cell.stepCell x h c j)| :=
        mul_le_mul_of_nonneg_right hs1.le (abs_nonneg _)
    _ = |Real.tanh (cell.stepCell x h c j)| := one_mul _
    _ < 1 := ht

/-- Every coordinate of `(cell.step x hc).1` satisfies `|(cell.step x hc).1 j| < 1`. -/
theorem abs_step_fst_lt_one {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (hc : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) (j : Fin hidDim) :
    |(cell.step x hc).1 j| < 1 :=
  cell.abs_stepHidden_lt_one x hc.1 hc.2 j

/-- Every coordinate of `(cell.step x hc).1` lies in `Set.Ioo (-1) 1`. -/
theorem step_fst_mem_Ioo {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin inDim → ℝ) (hc : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) (j : Fin hidDim) :
    (cell.step x hc).1 j ∈ Set.Ioo (-1) 1 :=
  abs_lt.mp (cell.abs_step_fst_lt_one x hc j)

private lemma contDiff_stepCell_uncurry {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin inDim → ℝ) × ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) ↦
      cell.stepCell p.1 p.2.1 p.2.2) := by
  have hp1 : ContDiff ℝ k (fun p : (Fin inDim → ℝ) × ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) ↦
      p.1) :=
    contDiff_fst
  have hp21 : ContDiff ℝ k (fun p : (Fin inDim → ℝ) × ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) ↦
      p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hp22 : ContDiff ℝ k (fun p : (Fin inDim → ℝ) × ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) ↦
      p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hf := (cell.forgetGate.contDiff_eval_uncurry contDiff_sigmoid_local).comp₂ hp1 hp21
  have hi := (cell.inputGate.contDiff_eval_uncurry contDiff_sigmoid_local).comp₂ hp1 hp21
  have hc := (cell.cellGate.contDiff_eval_uncurry contDiff_tanh_local).comp₂ hp1 hp21
  refine contDiff_pi.mpr fun j ↦ ?_
  simp only [stepCell_apply]
  exact ((contDiff_pi.mp hf j).mul (contDiff_pi.mp hp22 j)).add
    ((contDiff_pi.mp hi j).mul (contDiff_pi.mp hc j))

/-- The joint LSTM step `(x, (h, c)) ↦ cell.step x (h, c)` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_step_uncurry {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin inDim → ℝ) × ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) ↦
      cell.step p.1 p.2) := by
  have hp1 : ContDiff ℝ k (fun p : (Fin inDim → ℝ) × ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) ↦
      p.1) :=
    contDiff_fst
  have hp21 : ContDiff ℝ k (fun p : (Fin inDim → ℝ) × ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) ↦
      p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have ho := (cell.outputGate.contDiff_eval_uncurry contDiff_sigmoid_local).comp₂ hp1 hp21
  have hsc := cell.contDiff_stepCell_uncurry (k := k)
  have hsh : ContDiff ℝ k (fun p : (Fin inDim → ℝ) × ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) ↦
      cell.stepHidden p.1 p.2.1 p.2.2) := by
    refine contDiff_pi.mpr fun j ↦ ?_
    simp only [stepHidden_apply]
    exact (contDiff_pi.mp ho j).mul (contDiff_tanh_local.comp (contDiff_pi.mp hsc j))
  exact hsh.prodMk hsc

/-- The joint LSTM step `(x, (h, c)) ↦ cell.step x (h, c)` is continuous. -/
theorem continuous_step_uncurry {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim) :
    Continuous (fun p : (Fin inDim → ℝ) × ((Fin hidDim → ℝ) × (Fin hidDim → ℝ)) ↦
      cell.step p.1 p.2) :=
  (cell.contDiff_step_uncurry (k := 0)).continuous

/-- For each fixed input `x`, the LSTM transition `cell.step x` is `ContDiff ℝ k` in `(h, c)`. -/
theorem contDiff_step {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim) (x : Fin inDim → ℝ)
    {k : WithTop ℕ∞} : ContDiff ℝ k (cell.step x) :=
  cell.contDiff_step_uncurry.comp₂ contDiff_const contDiff_id

/-- For each fixed input `x`, the LSTM transition `cell.step x` is continuous in `(h, c)`. -/
theorem continuous_step {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim) (x : Fin inDim → ℝ) :
    Continuous (cell.step x) :=
  (cell.contDiff_step x (k := 0)).continuous

/-! ### Sequence Unrolling (Forward and Backward) -/

/-- Unroll an `LstmCell` forward over an input sequence `x : Fin seqLen → Fin inDim → ℝ`
starting from initial state `init = (h₀, c₀)`, returning all `seqLen + 1` state pairs
`((h₀, c₀), (h₁, c₁), ..., (h_T, c_T))`. -/
noncomputable def evalForwardPairs {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    {seqLen : ℕ} (init : (Fin hidDim → ℝ) × (Fin hidDim → ℝ))
    (x : Fin seqLen → Fin inDim → ℝ) :
    Fin (seqLen + 1) → (Fin hidDim → ℝ) × (Fin hidDim → ℝ) :=
  Fin.induction init (fun t s ↦ cell.step (x t) s)

@[simp, grind =]
lemma evalForwardPairs_zero {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (init : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) (x : Fin seqLen → Fin inDim → ℝ) :
    cell.evalForwardPairs init x 0 = init := by
  simp [evalForwardPairs]

@[simp, grind =]
lemma evalForwardPairs_succ {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (init : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) (x : Fin seqLen → Fin inDim → ℝ)
    (t : Fin seqLen) :
    cell.evalForwardPairs init x t.succ =
      cell.step (x t) (cell.evalForwardPairs init x t.castSucc) := by
  simp [evalForwardPairs]

/-- Zero-initialized forward hidden-state sequence `(h₁, ..., h_T)` produced by `cell` on `x`. -/
noncomputable def evalForwardSeq {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    {seqLen : ℕ} (x : Fin seqLen → Fin inDim → ℝ) :
    Fin seqLen → Fin hidDim → ℝ :=
  fun t ↦ (cell.evalForwardPairs (0, 0) x t.succ).1

lemma evalForwardSeq_def {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) :
    cell.evalForwardSeq x = fun t ↦ (cell.evalForwardPairs (0, 0) x t.succ).1 := rfl

@[simp, grind =]
lemma evalForwardSeq_apply {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) (t : Fin seqLen) :
    cell.evalForwardSeq x t = (cell.evalForwardPairs (0, 0) x t.succ).1 := rfl

/-- Zero-initialized final forward hidden state `h_T` produced by `cell` on `x`. -/
noncomputable def evalForwardFinal {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    {seqLen : ℕ} (x : Fin seqLen → Fin inDim → ℝ) : Fin hidDim → ℝ :=
  (cell.evalForwardPairs (0, 0) x (Fin.last seqLen)).1

lemma evalForwardFinal_def {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) :
    cell.evalForwardFinal x = (cell.evalForwardPairs (0, 0) x (Fin.last seqLen)).1 := rfl

@[simp, grind =]
lemma evalForwardFinal_zero {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin 0 → Fin inDim → ℝ) :
    cell.evalForwardFinal x = 0 := by
  rw [evalForwardFinal_def, Fin.last_zero, evalForwardPairs_zero]

/-- For positive sequence length `0 < seqLen`, `cell.evalForwardFinal x` equals the last entry of
`cell.evalForwardSeq x`. -/
theorem evalForwardFinal_eq_last {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (hpos : 0 < seqLen) (x : Fin seqLen → Fin inDim → ℝ) :
    cell.evalForwardFinal x = cell.evalForwardSeq x ⟨seqLen - 1, by omega⟩ := by
  rw [evalForwardFinal_def, evalForwardSeq_apply]
  have hlast : Fin.last seqLen = (⟨seqLen - 1, by omega⟩ : Fin seqLen).succ := by
    ext; simp; omega
  rw [hlast]

end LstmCell

/-- Reverse a finite sequence `x : Fin seqLen → Fin inDim → ℝ` along the time axis. -/
def reverseSeq {seqLen inDim : ℕ} (x : Fin seqLen → Fin inDim → ℝ) :
    Fin seqLen → Fin inDim → ℝ :=
  fun t ↦ x t.rev

lemma reverseSeq_def {seqLen inDim : ℕ} (x : Fin seqLen → Fin inDim → ℝ) :
    reverseSeq x = fun t ↦ x t.rev := rfl

@[simp, grind =]
lemma reverseSeq_apply {seqLen inDim : ℕ} (x : Fin seqLen → Fin inDim → ℝ) (t : Fin seqLen) :
    reverseSeq x t = x t.rev := rfl

@[simp, grind =]
theorem reverseSeq_reverseSeq {seqLen inDim : ℕ} (x : Fin seqLen → Fin inDim → ℝ) :
    reverseSeq (reverseSeq x) = x := by
  ext t j
  simp

@[simp, grind =]
theorem reverseSeq_zero {seqLen inDim : ℕ} :
    reverseSeq (0 : Fin seqLen → Fin inDim → ℝ) = 0 := rfl

@[simp, grind =]
theorem reverseSeq_add {seqLen inDim : ℕ} (x y : Fin seqLen → Fin inDim → ℝ) :
    reverseSeq (x + y) = reverseSeq x + reverseSeq y := rfl

@[simp, grind =]
theorem reverseSeq_smul {seqLen inDim : ℕ} (r : ℝ) (x : Fin seqLen → Fin inDim → ℝ) :
    reverseSeq (r • x) = r • reverseSeq x := rfl

/-- Time-axis reversal `reverseSeq` is `ContDiff ℝ k` for every regularity order `k`. -/
theorem contDiff_reverseSeq {seqLen inDim : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (reverseSeq (seqLen := seqLen) (inDim := inDim)) :=
  contDiff_pi.mpr fun t ↦ contDiff_apply ℝ (fun _ : Fin seqLen ↦ Fin inDim → ℝ) t.rev

/-- Time-axis reversal `reverseSeq` is continuous. -/
theorem continuous_reverseSeq {seqLen inDim : ℕ} :
    Continuous (reverseSeq (seqLen := seqLen) (inDim := inDim)) :=
  (contDiff_reverseSeq (k := 0)).continuous

namespace LstmCell

/-- Zero-initialized backward hidden-state sequence produced by running `cell` on `reverseSeq x`
and restoring the original time orientation (`t ↦ (evalForwardSeq cell (reverseSeq x)) t.rev`). -/
noncomputable def evalBackwardSeq {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    {seqLen : ℕ} (x : Fin seqLen → Fin inDim → ℝ) :
    Fin seqLen → Fin hidDim → ℝ :=
  fun t ↦ cell.evalForwardSeq (reverseSeq x) t.rev

lemma evalBackwardSeq_def {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) :
    cell.evalBackwardSeq x = fun t ↦ cell.evalForwardSeq (reverseSeq x) t.rev := rfl

@[simp, grind =]
lemma evalBackwardSeq_apply {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) (t : Fin seqLen) :
    cell.evalBackwardSeq x t = cell.evalForwardSeq (reverseSeq x) t.rev := rfl

/-- Zero-initialized final backward hidden state (after processing `x` from `T - 1` down to `0`). -/
noncomputable def evalBackwardFinal {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    {seqLen : ℕ} (x : Fin seqLen → Fin inDim → ℝ) : Fin hidDim → ℝ :=
  cell.evalForwardFinal (reverseSeq x)

lemma evalBackwardFinal_def {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) :
    cell.evalBackwardFinal x = cell.evalForwardFinal (reverseSeq x) := rfl

@[simp, grind =]
lemma evalBackwardFinal_zero {inDim hidDim : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin 0 → Fin inDim → ℝ) :
    cell.evalBackwardFinal x = 0 :=
  cell.evalForwardFinal_zero (reverseSeq x)

/-- For `0 < seqLen`, `cell.evalBackwardFinal x` equals the time-0 entry of
`cell.evalBackwardSeq x`. -/
theorem evalBackwardFinal_eq_zero_step {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (hpos : 0 < seqLen) (x : Fin seqLen → Fin inDim → ℝ) :
    cell.evalBackwardFinal x = cell.evalBackwardSeq x ⟨0, hpos⟩ := by
  rw [evalBackwardFinal_def, evalBackwardSeq_apply, cell.evalForwardFinal_eq_last hpos]
  congr 1

/-- Every coordinate of `cell.evalForwardSeq x t` lies strictly in `(-1, 1)`. -/
theorem abs_evalForwardSeq_lt_one {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) (t : Fin seqLen) (j : Fin hidDim) :
    |cell.evalForwardSeq x t j| < 1 := by
  rw [evalForwardSeq_apply, evalForwardPairs_succ]
  exact cell.abs_step_fst_lt_one (x t) _ j

/-- Every coordinate of `cell.evalForwardFinal x` lies strictly in `(-1, 1)`. -/
theorem abs_evalForwardFinal_lt_one {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) (j : Fin hidDim) :
    |cell.evalForwardFinal x j| < 1 := by
  cases seqLen with
  | zero => simp
  | succ n =>
    rw [cell.evalForwardFinal_eq_last (Nat.succ_pos n)]
    exact cell.abs_evalForwardSeq_lt_one x _ j

/-- Every coordinate of `cell.evalBackwardSeq x t` lies strictly in `(-1, 1)`. -/
theorem abs_evalBackwardSeq_lt_one {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) (t : Fin seqLen) (j : Fin hidDim) :
    |cell.evalBackwardSeq x t j| < 1 :=
  cell.abs_evalForwardSeq_lt_one (reverseSeq x) t.rev j

/-- Every coordinate of `cell.evalBackwardFinal x` lies strictly in `(-1, 1)`. -/
theorem abs_evalBackwardFinal_lt_one {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) (j : Fin hidDim) :
    |cell.evalBackwardFinal x j| < 1 :=
  cell.abs_evalForwardFinal_lt_one (reverseSeq x) j

/-- Unrolling all state pairs `x ↦ cell.evalForwardPairs init x` is `ContDiff ℝ k`. -/
theorem contDiff_evalForwardPairs {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    (init : (Fin hidDim → ℝ) × (Fin hidDim → ℝ)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (cell.evalForwardPairs (seqLen := seqLen) init) := by
  refine contDiff_pi.mpr fun t ↦ ?_
  refine Fin.induction (motive := fun s ↦ ContDiff ℝ k fun x ↦ cell.evalForwardPairs init x s)
    ?_ (fun s ih ↦ ?_) t
  · simpa only [evalForwardPairs_zero] using contDiff_const
  · simp_rw [evalForwardPairs_succ]
    exact cell.contDiff_step_uncurry.comp₂
      (contDiff_apply ℝ (fun _ : Fin seqLen ↦ Fin inDim → ℝ) s) ih

/-- Forward LSTM sequence evaluation `cell.evalForwardSeq` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_evalForwardSeq {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (cell.evalForwardSeq (seqLen := seqLen)) := by
  refine contDiff_pi.mpr fun t ↦ ?_
  exact contDiff_fst.comp ((contDiff_apply ℝ _ t.succ).comp (cell.contDiff_evalForwardPairs (0, 0)))

/-- Forward LSTM sequence evaluation `cell.evalForwardSeq` is continuous. -/
theorem continuous_evalForwardSeq {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim) :
    Continuous (cell.evalForwardSeq (seqLen := seqLen)) :=
  (cell.contDiff_evalForwardSeq (k := 0)).continuous

/-- Final forward LSTM hidden state `cell.evalForwardFinal` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_evalForwardFinal {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (cell.evalForwardFinal (seqLen := seqLen)) :=
  contDiff_fst.comp
    ((contDiff_apply ℝ _ (Fin.last seqLen)).comp (cell.contDiff_evalForwardPairs (0, 0)))

/-- Final forward LSTM hidden state `cell.evalForwardFinal` is continuous. -/
theorem continuous_evalForwardFinal {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim) :
    Continuous (cell.evalForwardFinal (seqLen := seqLen)) :=
  (cell.contDiff_evalForwardFinal (k := 0)).continuous

/-- Backward LSTM sequence evaluation `cell.evalBackwardSeq` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_evalBackwardSeq {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (cell.evalBackwardSeq (seqLen := seqLen)) :=
  contDiff_pi.mpr fun t ↦
    (contDiff_apply ℝ _ t.rev).comp (cell.contDiff_evalForwardSeq.comp contDiff_reverseSeq)

/-- Backward LSTM sequence evaluation `cell.evalBackwardSeq` is continuous. -/
theorem continuous_evalBackwardSeq {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim) :
    Continuous (cell.evalBackwardSeq (seqLen := seqLen)) :=
  (cell.contDiff_evalBackwardSeq (k := 0)).continuous

/-- Final backward LSTM hidden state `cell.evalBackwardFinal` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_evalBackwardFinal {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (cell.evalBackwardFinal (seqLen := seqLen)) :=
  cell.contDiff_evalForwardFinal.comp contDiff_reverseSeq

/-- Final backward LSTM hidden state `cell.evalBackwardFinal` is continuous. -/
theorem continuous_evalBackwardFinal {inDim hidDim seqLen : ℕ} (cell : LstmCell inDim hidDim) :
    Continuous (cell.evalBackwardFinal (seqLen := seqLen)) :=
  (cell.contDiff_evalBackwardFinal (k := 0)).continuous

end LstmCell

end LstmCell

/-! ### Bidirectional LSTM Layers -/

section BidirectionalLstm

private lemma contDiff_finAppend_uncurry {m n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  refine Fin.addCases (motive := fun j ↦
      ContDiff ℝ k fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2 j)
    (fun i ↦ ?_) (fun i ↦ ?_) j
  · have h : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2 (Fin.castAdd n i)) =
        fun p ↦ p.1 i :=
      funext fun p ↦ Fin.append_left p.1 p.2 i
    rw [h]
    exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp
      (contDiff_fst (𝕜 := ℝ) (E := Fin m → ℝ) (F := Fin n → ℝ))
  · have h : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ Fin.append p.1 p.2 (Fin.natAdd m i)) =
        fun p ↦ p.2 i :=
      funext fun p ↦ Fin.append_right p.1 p.2 i
    rw [h]
    exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp
      (contDiff_snd (𝕜 := ℝ) (E := Fin m → ℝ) (F := Fin n → ℝ))

/-- A bidirectional LSTM layer pairing an independent forward `LstmCell` and backward `LstmCell`
of matching input dimension `inDim` and per-direction hidden dimension `hidDim`. -/
@[ext]
structure BidirectionalLstmLayer (inDim hidDim : ℕ) where
  /-- Forward-time LSTM cell. -/
  forwardCell : LstmCell inDim hidDim
  /-- Backward-time LSTM cell. -/
  backwardCell : LstmCell inDim hidDim

namespace BidirectionalLstmLayer

/-- Total scalar parameter count `8 * hidDim * (inDim + hidDim + 1)` of a
`BidirectionalLstmLayer`. -/
def paramCount {inDim hidDim : ℕ} : BidirectionalLstmLayer inDim hidDim → ℕ
  | _ => 8 * hidDim * (inDim + hidDim + 1)

@[simp, grind =]
lemma paramCount_eq {inDim hidDim : ℕ} (layer : BidirectionalLstmLayer inDim hidDim) :
    layer.paramCount = 8 * hidDim * (inDim + hidDim + 1) := rfl

/-- The parameter count of a `BidirectionalLstmLayer` equals the sum of its forward and backward
cell parameter counts. -/
theorem paramCount_eq_forward_add_backward {inDim hidDim : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) :
    layer.paramCount = layer.forwardCell.paramCount + layer.backwardCell.paramCount := by
  simp only [paramCount_eq, LstmCell.paramCount_eq]
  ring

/-- Sequence-to-sequence evaluation of a bidirectional LSTM layer, concatenating the forward
and backward hidden vectors at each time step `t`. -/
noncomputable def evalSeq {inDim hidDim : ℕ} (layer : BidirectionalLstmLayer inDim hidDim)
    {seqLen : ℕ} (x : Fin seqLen → Fin inDim → ℝ) :
    Fin seqLen → Fin (hidDim + hidDim) → ℝ :=
  fun t ↦ Fin.append (layer.forwardCell.evalForwardSeq x t) (layer.backwardCell.evalBackwardSeq x t)

lemma evalSeq_def {inDim hidDim seqLen : ℕ} (layer : BidirectionalLstmLayer inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) :
    layer.evalSeq x = fun t ↦
      Fin.append (layer.forwardCell.evalForwardSeq x t) (layer.backwardCell.evalBackwardSeq x t) :=
  rfl

@[simp, grind =]
lemma evalSeq_apply_castAdd {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) (x : Fin seqLen → Fin inDim → ℝ)
    (t : Fin seqLen) (j : Fin hidDim) :
    layer.evalSeq x t (Fin.castAdd hidDim j) = layer.forwardCell.evalForwardSeq x t j := by
  dsimp only [evalSeq_def]
  rw [Fin.append_left]

lemma evalSeq_apply_natAdd {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) (x : Fin seqLen → Fin inDim → ℝ)
    (t : Fin seqLen) (j : Fin hidDim) :
    layer.evalSeq x t (Fin.natAdd hidDim j) = layer.backwardCell.evalBackwardSeq x t j := by
  dsimp only [evalSeq_def]
  rw [Fin.append_right]

@[simp, grind =]
lemma evalSeq_apply_addNat {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) (x : Fin seqLen → Fin inDim → ℝ)
    (t : Fin seqLen) (j : Fin hidDim) :
    layer.evalSeq x t (j.addNat hidDim) = layer.backwardCell.evalBackwardSeq x t j := by
  rw [← Fin.natAdd_eq_addNat]
  exact layer.evalSeq_apply_natAdd x t j

/-- Sequence-to-vector evaluation of a bidirectional LSTM layer, concatenating the final forward
hidden state and the final (time-0) backward hidden state. -/
noncomputable def evalFinal {inDim hidDim : ℕ} (layer : BidirectionalLstmLayer inDim hidDim)
    {seqLen : ℕ} (x : Fin seqLen → Fin inDim → ℝ) : Fin (hidDim + hidDim) → ℝ :=
  Fin.append (layer.forwardCell.evalForwardFinal x) (layer.backwardCell.evalBackwardFinal x)

lemma evalFinal_def {inDim hidDim seqLen : ℕ} (layer : BidirectionalLstmLayer inDim hidDim)
    (x : Fin seqLen → Fin inDim → ℝ) :
    layer.evalFinal x =
      Fin.append (layer.forwardCell.evalForwardFinal x)
        (layer.backwardCell.evalBackwardFinal x) :=
  rfl

@[simp, grind =]
lemma evalFinal_apply_castAdd {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) (x : Fin seqLen → Fin inDim → ℝ)
    (j : Fin hidDim) :
    layer.evalFinal x (Fin.castAdd hidDim j) = layer.forwardCell.evalForwardFinal x j := by
  rw [evalFinal_def, Fin.append_left]

lemma evalFinal_apply_natAdd {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) (x : Fin seqLen → Fin inDim → ℝ)
    (j : Fin hidDim) :
    layer.evalFinal x (Fin.natAdd hidDim j) = layer.backwardCell.evalBackwardFinal x j := by
  rw [evalFinal_def, Fin.append_right]

@[simp, grind =]
lemma evalFinal_apply_addNat {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) (x : Fin seqLen → Fin inDim → ℝ)
    (j : Fin hidDim) :
    layer.evalFinal x (j.addNat hidDim) = layer.backwardCell.evalBackwardFinal x j := by
  rw [← Fin.natAdd_eq_addNat]
  exact layer.evalFinal_apply_natAdd x j

@[simp, grind =]
lemma evalFinal_zero {inDim hidDim : ℕ} (layer : BidirectionalLstmLayer inDim hidDim)
    (x : Fin 0 → Fin inDim → ℝ) :
    layer.evalFinal x = 0 := by
  ext j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [evalFinal_apply_castAdd, LstmCell.evalForwardFinal_zero]; rfl
  · rw [evalFinal_apply_natAdd, LstmCell.evalBackwardFinal_zero]; rfl

/-- Every coordinate of `layer.evalSeq x t` lies strictly in `(-1, 1)`. -/
theorem abs_evalSeq_lt_one {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) (x : Fin seqLen → Fin inDim → ℝ)
    (t : Fin seqLen) (j : Fin (hidDim + hidDim)) :
    |layer.evalSeq x t j| < 1 := by
  refine Fin.addCases (motive := fun j ↦ |layer.evalSeq x t j| < 1)
    (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [evalSeq_apply_castAdd]; exact layer.forwardCell.abs_evalForwardSeq_lt_one x t i
  · rw [evalSeq_apply_natAdd]; exact layer.backwardCell.abs_evalBackwardSeq_lt_one x t i

/-- Every coordinate of `layer.evalFinal x` lies strictly in `(-1, 1)`. -/
theorem abs_evalFinal_lt_one {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) (x : Fin seqLen → Fin inDim → ℝ)
    (j : Fin (hidDim + hidDim)) :
    |layer.evalFinal x j| < 1 := by
  refine Fin.addCases (motive := fun j ↦ |layer.evalFinal x j| < 1)
    (fun i ↦ ?_) (fun i ↦ ?_) j
  · rw [evalFinal_apply_castAdd]; exact layer.forwardCell.abs_evalForwardFinal_lt_one x i
  · rw [evalFinal_apply_natAdd]; exact layer.backwardCell.abs_evalBackwardFinal_lt_one x i

/-- Sequence-to-sequence BiLSTM evaluation `layer.evalSeq` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_evalSeq {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) {k : WithTop ℕ∞} :
    ContDiff ℝ k (layer.evalSeq (seqLen := seqLen)) := by
  refine contDiff_pi.mpr fun t ↦ ?_
  have hf : ContDiff ℝ k (fun x : Fin seqLen → Fin inDim → ℝ ↦
      layer.forwardCell.evalForwardSeq x t) :=
    (contDiff_apply ℝ (fun _ : Fin seqLen ↦ Fin hidDim → ℝ) t).comp
      layer.forwardCell.contDiff_evalForwardSeq
  have hb : ContDiff ℝ k (fun x : Fin seqLen → Fin inDim → ℝ ↦
      layer.backwardCell.evalBackwardSeq x t) :=
    (contDiff_apply ℝ (fun _ : Fin seqLen ↦ Fin hidDim → ℝ) t).comp
      layer.backwardCell.contDiff_evalBackwardSeq
  exact contDiff_finAppend_uncurry.comp (hf.prodMk hb)

/-- Sequence-to-sequence BiLSTM evaluation `layer.evalSeq` is continuous. -/
theorem continuous_evalSeq {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) :
    Continuous (layer.evalSeq (seqLen := seqLen)) :=
  (layer.contDiff_evalSeq (k := 0)).continuous

/-- Sequence-to-vector BiLSTM evaluation `layer.evalFinal` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_evalFinal {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) {k : WithTop ℕ∞} :
    ContDiff ℝ k (layer.evalFinal (seqLen := seqLen)) :=
  contDiff_finAppend_uncurry.comp
    (layer.forwardCell.contDiff_evalForwardFinal.prodMk
      layer.backwardCell.contDiff_evalBackwardFinal)

/-- Sequence-to-vector BiLSTM evaluation `layer.evalFinal` is continuous. -/
theorem continuous_evalFinal {inDim hidDim seqLen : ℕ}
    (layer : BidirectionalLstmLayer inDim hidDim) :
    Continuous (layer.evalFinal (seqLen := seqLen)) :=
  (layer.contDiff_evalFinal (k := 0)).continuous

end BidirectionalLstmLayer

/-! #### Non-Vacuity and Directional Asymmetry Witnesses -/

private def unitGate11 : LstmGate 1 1 where
  inWeight := Matrix.of fun _ _ ↦ 1
  recWeight := 0
  bias := 0

private def unitCell11 : LstmCell 1 1 where
  inputGate := unitGate11
  forgetGate := unitGate11
  cellGate := unitGate11
  outputGate := unitGate11

private def asymSeq2 : Fin 2 → Fin 1 → ℝ := fun t _ ↦ if t.val = 0 then 1 else -1

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.tanh x < 0 := by
  have h := tanh_pos_of_pos (neg_pos.mpr hx)
  rw [Real.tanh_neg] at h
  linarith

private lemma unitGate11_preact (x h : Fin 1 → ℝ) :
    unitGate11.preact x h 0 = x 0 := by
  simp [LstmGate.preact_apply, unitGate11, Matrix.mulVec, dotProduct]

private lemma asymSeq2_forward_lt_zero :
    unitCell11.evalForwardFinal asymSeq2 0 < 0 := by
  have hlast2 : Fin.last 2 = (1 : Fin 2).succ := rfl
  have hcs1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
  have hcs0 : (0 : Fin 2).castSucc = 0 := rfl
  have hf_val : unitCell11.evalForwardFinal asymSeq2 0 =
      Real.sigmoid (-1) * Real.tanh
        (Real.sigmoid (-1) * (Real.sigmoid 1 * Real.tanh 1 + Real.tanh (-1))) := by
    rw [LstmCell.evalForwardFinal_def, hlast2, LstmCell.evalForwardPairs_succ, hcs1,
      LstmCell.evalForwardPairs_succ, hcs0, LstmCell.evalForwardPairs_zero]
    simp only [Fin.isValue, LstmCell.step_fst, LstmCell.step_snd, LstmCell.stepHidden_apply,
      LstmCell.stepCell_apply, LstmGate.eval_apply, unitCell11, unitGate11_preact, Pi.zero_apply,
      mul_zero, zero_add, asymSeq2, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
      Real.tanh_neg]
    congr 2
    ring
  rw [hf_val, Real.tanh_neg]
  have hsig1_lt : Real.sigmoid 1 < 1 := Real.sigmoid_lt_one 1
  have hsig_neg_pos : 0 < Real.sigmoid (-1) := Real.sigmoid_pos (-1)
  have ht1_pos : 0 < Real.tanh 1 := tanh_pos_of_pos zero_lt_one
  have hinner : Real.sigmoid 1 * Real.tanh 1 + -Real.tanh 1 < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg hsig_neg_pos
    (tanh_neg_of_neg (mul_neg_of_pos_of_neg hsig_neg_pos hinner))

private lemma asymSeq2_backward_pos :
    0 < unitCell11.evalBackwardFinal asymSeq2 0 := by
  have hlast2 : Fin.last 2 = (1 : Fin 2).succ := rfl
  have hcs1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
  have hcs0 : (0 : Fin 2).castSucc = 0 := rfl
  have hb_val : unitCell11.evalBackwardFinal asymSeq2 0 =
      Real.sigmoid 1 * Real.tanh
        (Real.sigmoid 1 * (Real.sigmoid (-1) * Real.tanh (-1) + Real.tanh 1)) := by
    rw [LstmCell.evalBackwardFinal_def, LstmCell.evalForwardFinal_def, hlast2,
      LstmCell.evalForwardPairs_succ, hcs1, LstmCell.evalForwardPairs_succ, hcs0,
      LstmCell.evalForwardPairs_zero]
    simp only [Fin.isValue, LstmCell.step_fst, LstmCell.step_snd, LstmCell.stepHidden_apply,
      LstmCell.stepCell_apply, LstmGate.eval_apply, unitCell11, unitGate11_preact, Pi.zero_apply,
      mul_zero, zero_add, asymSeq2, reverseSeq_apply, Fin.reduceRev, Fin.rev_zero, Fin.reduceLast,
      Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte, Real.tanh_neg]
    congr 2
    ring
  rw [hb_val, Real.tanh_neg]
  have hsig_neg_lt : Real.sigmoid (-1) < 1 := Real.sigmoid_lt_one (-1)
  have hsig1_pos : 0 < Real.sigmoid 1 := Real.sigmoid_pos 1
  have ht1_pos : 0 < Real.tanh 1 := tanh_pos_of_pos zero_lt_one
  have hinner : 0 < Real.sigmoid (-1) * -Real.tanh 1 + Real.tanh 1 := by nlinarith
  exact mul_pos hsig1_pos (tanh_pos_of_pos (mul_pos hsig1_pos hinner))

/-- Non-vacuity and directional asymmetry witness for `LstmCell` and `BidirectionalLstmLayer`:
on the zero-length sequence `evalForwardFinal` and `evalFinal` vanish identically, whereas on the
asymmetric length-2 sequence `[1, -1]` a shared-cell `BidirectionalLstmLayer 1 1` produces
`evalFinal x 0 < 0 < evalFinal x 1`, witnessing both nontrivial `(-1, 1)`-bounded responses and
strict directional asymmetry (`evalForwardFinal ≠ evalBackwardFinal`). -/
theorem exists_lstm_and_bilstm_witnesses :
    ∃ (layer : BidirectionalLstmLayer 1 1) (x₀ : Fin 0 → Fin 1 → ℝ) (x : Fin 2 → Fin 1 → ℝ),
      layer.paramCount = 24 ∧
      layer.evalFinal x₀ = 0 ∧
      layer.evalFinal x 0 < 0 ∧
      0 < layer.evalFinal x 1 ∧
      layer.forwardCell.evalForwardFinal x ≠ layer.backwardCell.evalBackwardFinal x ∧
      (∀ j : Fin 2, |layer.evalFinal x j| < 1) := by
  let layer : BidirectionalLstmLayer 1 1 := ⟨unitCell11, unitCell11⟩
  refine ⟨layer, (fun t ↦ Fin.elim0 t), asymSeq2, rfl, layer.evalFinal_zero _, ?_, ?_, ?_, ?_⟩
  · change layer.evalFinal asymSeq2 (Fin.castAdd 1 0) < 0
    rw [BidirectionalLstmLayer.evalFinal_apply_castAdd]
    exact asymSeq2_forward_lt_zero
  · change 0 < layer.evalFinal asymSeq2 (Fin.natAdd 1 0)
    rw [BidirectionalLstmLayer.evalFinal_apply_natAdd]
    exact asymSeq2_backward_pos
  · intro heq
    have h0 := congrFun heq 0
    have hl : layer.forwardCell.evalForwardFinal asymSeq2 0 < 0 := asymSeq2_forward_lt_zero
    have hr : 0 < layer.backwardCell.evalBackwardFinal asymSeq2 0 := asymSeq2_backward_pos
    linarith
  · intro j
    exact layer.abs_evalFinal_lt_one asymSeq2 j

end BidirectionalLstm

/-! ### Inverted Dropout -/

section InvertedDropout

/-- Inverted dropout evaluation with drop probability `p` and Boolean keep mask `mask`:
retains coordinate `i` scaled by `(1 - p)⁻¹` when `mask i = true` and zeros it otherwise. -/
noncomputable def dropoutMaskEval {d : ℕ} (p : ℝ) (mask : Fin d → Bool) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i ↦ if mask i then (1 - p)⁻¹ * x i else 0

lemma dropoutMaskEval_def {d : ℕ} (p : ℝ) (mask : Fin d → Bool) (x : Fin d → ℝ) :
    dropoutMaskEval p mask x = fun i ↦ if mask i then (1 - p)⁻¹ * x i else 0 := rfl

@[simp, grind =]
lemma dropoutMaskEval_apply {d : ℕ} (p : ℝ) (mask : Fin d → Bool) (x : Fin d → ℝ) (i : Fin d) :
    dropoutMaskEval p mask x i = if mask i then (1 - p)⁻¹ * x i else 0 := rfl

/-- Sequence-level inverted dropout applying `dropoutMaskEval` at each time step `t`. -/
noncomputable def seqDropoutEval {seqLen d : ℕ} (p : ℝ) (mask : Fin seqLen → Fin d → Bool)
    (x : Fin seqLen → Fin d → ℝ) : Fin seqLen → Fin d → ℝ :=
  fun t ↦ dropoutMaskEval p (mask t) (x t)

lemma seqDropoutEval_def {seqLen d : ℕ} (p : ℝ) (mask : Fin seqLen → Fin d → Bool)
    (x : Fin seqLen → Fin d → ℝ) :
    seqDropoutEval p mask x = fun t ↦ dropoutMaskEval p (mask t) (x t) := rfl

@[simp, grind =]
lemma seqDropoutEval_apply {seqLen d : ℕ} (p : ℝ) (mask : Fin seqLen → Fin d → Bool)
    (x : Fin seqLen → Fin d → ℝ) (t : Fin seqLen) (i : Fin d) :
    seqDropoutEval p mask x t i = dropoutMaskEval p (mask t) (x t) i := rfl

/-- At drop rate `p = 0` with an all-`true` keep mask, inverted dropout is the identity. -/
@[simp, grind =]
theorem dropoutMaskEval_zero_rate {d : ℕ} (x : Fin d → ℝ) :
    dropoutMaskEval 0 (fun _ ↦ true) x = x := by
  ext i
  simp

/-- With an all-`true` keep mask, inverted dropout scales `x` by `(1 - p)⁻¹`. -/
theorem dropoutMaskEval_all_true {d : ℕ} (p : ℝ) (x : Fin d → ℝ) :
    dropoutMaskEval p (fun _ ↦ true) x = (1 - p)⁻¹ • x := by
  ext i
  simp

/-- With an all-`false` keep mask, inverted dropout maps every vector to `0`. -/
@[simp, grind =]
theorem dropoutMaskEval_all_false {d : ℕ} (p : ℝ) (x : Fin d → ℝ) :
    dropoutMaskEval p (fun _ ↦ false) x = 0 := by
  ext i
  simp

@[simp, grind =]
theorem dropoutMaskEval_zero {d : ℕ} (p : ℝ) (mask : Fin d → Bool) :
    dropoutMaskEval p mask (0 : Fin d → ℝ) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem dropoutMaskEval_add {d : ℕ} (p : ℝ) (mask : Fin d → Bool) (x y : Fin d → ℝ) :
    dropoutMaskEval p mask (x + y) = dropoutMaskEval p mask x + dropoutMaskEval p mask y := by
  ext i
  by_cases h : mask i <;> simp [h, mul_add]

@[simp, grind =]
theorem dropoutMaskEval_smul {d : ℕ} (p : ℝ) (mask : Fin d → Bool) (c : ℝ) (x : Fin d → ℝ) :
    dropoutMaskEval p mask (c • x) = c • dropoutMaskEval p mask x := by
  ext i
  by_cases h : mask i <;> simp [h]; ring

/-- Single-coordinate unbiasedness of inverted dropout: for any `p ≠ 1`, the Bernoulli weighted
expectation `(1 - p) * ((1 - p)⁻¹ * v) + p * 0` equals `v`. -/
theorem dropout_unbiased_single {p : ℝ} (hp : p ≠ 1) (v : ℝ) :
    (1 - p) * ((1 - p)⁻¹ * v) + p * 0 = v := by
  have h1 : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  simp [mul_inv_cancel_left₀ h1]

/-- Full `d`-coordinate unbiasedness of inverted dropout under independent `Bernoulli(1 - p)`
keep masks: whenever `p ≠ 1`, summing `(∏ i, weight_i) * dropoutMaskEval p mask x j` over all
`2^d` masks equals `x j`. -/
theorem dropoutMaskEval_expectation {d : ℕ} {p : ℝ} (hp : p ≠ 1) (x : Fin d → ℝ) (j : Fin d) :
    (∑ mask : Fin d → Bool,
      (∏ i : Fin d, if mask i then 1 - p else p) * dropoutMaskEval p mask x j) = x j := by
  let g : Fin d → Bool → ℝ := fun i b ↦
    if i = j then (if b then (1 - p) * ((1 - p)⁻¹ * x j) else p * 0) else (if b then 1 - p else p)
  have hterm : ∀ mask : Fin d → Bool,
      (∏ i : Fin d, if mask i then 1 - p else p) * dropoutMaskEval p mask x j =
        ∏ i : Fin d, g i (mask i) := by
    intro mask
    have hL := Finset.mul_prod_erase Finset.univ
      (fun i : Fin d ↦ if mask i then 1 - p else p) (Finset.mem_univ j)
    have hR := Finset.mul_prod_erase Finset.univ
      (fun i : Fin d ↦ g i (mask i)) (Finset.mem_univ j)
    have hprod : ∏ i ∈ Finset.univ.erase j, g i (mask i) =
        ∏ i ∈ Finset.univ.erase j, (if mask i then 1 - p else p) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      simp [g, hne]
    rw [← hL, ← hR, hprod]
    cases hm : mask j
    · simp [g, hm]
    · simp only [g, ↓reduceIte, hm, dropoutMaskEval_apply]
      ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  have hsum_ne : ∀ i : Fin d, i ≠ j → ∑ b : Bool, g i b = 1 := by
    intro i hi
    simp [g, hi]
  have hsum_eq : ∑ b : Bool, g j b = x j := by
    simp only [g, ↓reduceIte, Fintype.sum_bool]
    exact dropout_unbiased_single hp (x j)
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin d ↦ ∑ b : Bool, g i b) (Finset.mem_univ j),
    hsum_eq]
  have hrest : ∏ i ∈ Finset.univ.erase j, ∑ b : Bool, g i b = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ hsum_ne i (Finset.ne_of_mem_erase hi)
  rw [hrest, mul_one]

/-- Sequence-level unbiasedness of inverted dropout over all `2^(seqLen * d)` Boolean masks:
whenever `p ≠ 1`, the Bernoulli product expectation of `seqDropoutEval p mask x t j` equals
`x t j`. -/
theorem seqDropoutEval_expectation {seqLen d : ℕ} {p : ℝ} (hp : p ≠ 1)
    (x : Fin seqLen → Fin d → ℝ) (t : Fin seqLen) (j : Fin d) :
    (∑ mask : Fin seqLen → Fin d → Bool,
      (∏ s : Fin seqLen, ∏ i : Fin d, if mask s i then 1 - p else p) *
        seqDropoutEval p mask x t j) = x t j := by
  let w : (Fin d → Bool) → ℝ := fun m ↦ ∏ i : Fin d, if m i then 1 - p else p
  have hw_sum : ∑ m : Fin d → Bool, w m = 1 := by
    dsimp [w]
    rw [← Fintype.prod_sum (fun (_ : Fin d) (b : Bool) ↦ if b then 1 - p else p)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    simp
  let G : Fin seqLen → (Fin d → Bool) → ℝ := fun s m ↦
    if s = t then w m * dropoutMaskEval p m (x t) j else w m
  have hterm : ∀ mask : Fin seqLen → Fin d → Bool,
      (∏ s : Fin seqLen, ∏ i : Fin d, if mask s i then 1 - p else p) *
        seqDropoutEval p mask x t j = ∏ s : Fin seqLen, G s (mask s) := by
    intro mask
    have hL := Finset.mul_prod_erase Finset.univ (fun s : Fin seqLen ↦ w (mask s))
      (Finset.mem_univ t)
    have hR := Finset.mul_prod_erase Finset.univ (fun s : Fin seqLen ↦ G s (mask s))
      (Finset.mem_univ t)
    have hprod : ∏ s ∈ Finset.univ.erase t, G s (mask s) =
        ∏ s ∈ Finset.univ.erase t, w (mask s) := by
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      simp [G, Finset.ne_of_mem_erase hs]
    change (∏ s : Fin seqLen, w (mask s)) * dropoutMaskEval p (mask t) (x t) j = _
    rw [← hL, ← hR, hprod]
    simp only [G, ↓reduceIte]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum G]
  rw [← Finset.mul_prod_erase Finset.univ (fun s : Fin seqLen ↦ ∑ m : Fin d → Bool, G s m)
    (Finset.mem_univ t)]
  have hGt : ∑ m : Fin d → Bool, G t m = x t j := by
    simp only [G, ↓reduceIte]
    exact dropoutMaskEval_expectation hp (x t) j
  have hGne : ∏ s ∈ Finset.univ.erase t, ∑ m : Fin d → Bool, G s m = 1 := by
    refine Finset.prod_eq_one fun s hs ↦ ?_
    have hne : s ≠ t := Finset.ne_of_mem_erase hs
    simp only [G, hne, ↓reduceIte]
    exact hw_sum
  rw [hGt, hGne, mul_one]

/-- Boundary degeneration at `p = 1`: `(1 - 1)⁻¹ = 0` collapses `dropoutMaskEval 1 mask x` to `0`,
witnessing necessity of `p ≠ 1` in `dropoutMaskEval_expectation`. -/
theorem exists_dropout_biased_at_one :
    ∃ x : Fin 1 → ℝ,
      (∑ mask : Fin 1 → Bool,
        (∏ i : Fin 1, if mask i then (1 - (1 : ℝ)) else 1) *
          dropoutMaskEval 1 mask x 0) ≠ x 0 := by
  refine ⟨fun _ ↦ 1, ?_⟩
  simp [dropoutMaskEval]

/-- For fixed `(p, mask)`, `dropoutMaskEval p mask` is `ContDiff ℝ k` in `x`. -/
theorem contDiff_dropoutMaskEval {d : ℕ} (p : ℝ) (mask : Fin d → Bool) {k : WithTop ℕ∞} :
    ContDiff ℝ k (dropoutMaskEval p mask) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  by_cases h : mask i
  · simp only [dropoutMaskEval_apply, h, ↓reduceIte]
    exact contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
  · simp only [dropoutMaskEval_apply, h]
    exact contDiff_const

/-- For fixed `(p, mask)`, `dropoutMaskEval p mask` is continuous in `x`. -/
theorem continuous_dropoutMaskEval {d : ℕ} (p : ℝ) (mask : Fin d → Bool) :
    Continuous (dropoutMaskEval p mask) :=
  (contDiff_dropoutMaskEval p mask (k := 0)).continuous

/-- For fixed `(p, mask)`, `seqDropoutEval p mask` is `ContDiff ℝ k` in `x`. -/
theorem contDiff_seqDropoutEval {seqLen d : ℕ} (p : ℝ) (mask : Fin seqLen → Fin d → Bool)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (seqDropoutEval p mask) :=
  contDiff_pi.mpr fun t ↦
    (contDiff_dropoutMaskEval p (mask t)).comp
      (contDiff_apply ℝ (fun _ : Fin seqLen ↦ Fin d → ℝ) t)

/-- For fixed `(p, mask)`, `seqDropoutEval p mask` is continuous in `x`. -/
theorem continuous_seqDropoutEval {seqLen d : ℕ} (p : ℝ) (mask : Fin seqLen → Fin d → Bool) :
    Continuous (seqDropoutEval p mask) :=
  (contDiff_seqDropoutEval p mask (k := 0)).continuous

end InvertedDropout

end NeuralNetwork
