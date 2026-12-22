module

public import PaperLib.Analysis.Approximation.PermutationEquivariant
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.TableLookup
import PaperLib.NumericalAnalysis.Transformer.ContextualMapping
import PaperLib.NumericalAnalysis.Transformer.GridQuantization
import PaperLib.NumericalAnalysis.Transformer.PiecewiseLinearBlocks
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Universal Approximation of Sequence-to-Sequence Functions by Transformers

This module formalizes layer-norm-free residual Transformer blocks and finite stacks on real token
sequences `Fin m → Fin d → ℝ`, entrywise sequence `ℓ^p` norms and Lebesgue `L^p` approximation
distances, permutation equivariance and global continuity of Transformer stacks, exact base cases,
a quantitative non-equivariant `L^p` approximation lower bound, and the unconditional constructive
universal approximation theorem of Yun, Bhojanapalli, Rawat, Reddi, and Kumar (*ICLR*, 2020):

1. **Layer-norm-free residual Transformer blocks and stacks (`TransformerBlock`)**: multi-head
   scaled dot-product self-attention residual sublayer `attnSublayer` with unit head scaling,
   positionwise `relu` feed-forward residual block `eval`, and left-to-right finite stack
   composition `evalStack`.
2. **Entrywise sequence `ℓ^p` norm and `L^p` distance (`seqLpNorm`, `seqLpIntegrand`,
   `seqLpDist`)**: entrywise `ℓ^p` norm on `Fin m → Fin d → ℝ`, pointwise `ℓ^p` discrepancy
   `seqLpIntegrand`, Lebesgue `L^p` sequence-map distance `seqLpDist`, and Lebesgue integrability
   `integrable_seqLpIntegrand_of_hasCompactSupport` for continuous compactly supported maps when
   `1 ≤ p`.
3. **Symmetry, continuity, base cases, and sharpness under standard Lean axioms**: permutation
   equivariance (`isPermEquivariant_attnSublayer`, `isPermEquivariant_eval`,
   `isPermEquivariant_evalStack`), continuity (`continuous_attnSublayer`, `continuous_eval`,
   `continuous_evalStack`), degenerate dimension/length base cases
   (`exists_transformerStack_seqLpDist_lt_of_m_zero`,
   `exists_transformerStack_seqLpDist_lt_of_d_zero`), and the explicit continuous compactly
   supported non-equivariant sequence map `nonEquivariantTent` satisfying the uniform `L^p` lower
   bound `1 / 64 ≤ seqLpDist p (TransformerBlock.evalStack layers (m := 2)) nonEquivariantTent`
   for every `1 ≤ p` and every finite Transformer stack `layers`.
4. **Constructive universal approximation (`yun_transformer_universal_approx_lp`) and
   unrestricted corollary (`exists_transformerStack_seqLpDist_lt`)**: proved unconditionally under
   standard Lean axioms for `0 < d`, `0 < m`, `1 ≤ p`, `0 < ε` on continuous,
   permutation-equivariant, compactly supported maps into stacks of `TransformerBlock d 2 1 4`,
   together with its unrestricted extension to arbitrary `d, m : ℕ`.

## Main declarations

- `NeuralNetwork.TransformerBlock`, `NeuralNetwork.TransformerBlock.attnSublayer`,
  `NeuralNetwork.TransformerBlock.eval`, `NeuralNetwork.TransformerBlock.evalStack`,
  `NeuralNetwork.TransformerBlock.evalStack_append`.
- `NeuralNetwork.seqLpNorm`, `NeuralNetwork.seqLpNorm_nonneg`, `NeuralNetwork.seqLpNorm_zero`,
  `NeuralNetwork.seqLpIntegrand`, `NeuralNetwork.seqLpIntegrand_nonneg`,
  `NeuralNetwork.seqLpDist`, `NeuralNetwork.seqLpDist_nonneg`, `NeuralNetwork.seqLpDist_self`,
  `NeuralNetwork.integrable_seqLpIntegrand_of_hasCompactSupport`.
- `NeuralNetwork.TransformerBlock.isPermEquivariant_attnSublayer`,
  `NeuralNetwork.TransformerBlock.isPermEquivariant_eval`,
  `NeuralNetwork.TransformerBlock.isPermEquivariant_evalStack`,
  `NeuralNetwork.TransformerBlock.continuous_attnSublayer`,
  `NeuralNetwork.TransformerBlock.continuous_eval`,
  `NeuralNetwork.TransformerBlock.continuous_evalStack`.
- `NeuralNetwork.exists_transformerStack_seqLpDist_lt_of_m_zero`,
  `NeuralNetwork.exists_transformerStack_seqLpDist_lt_of_d_zero`.
- `NeuralNetwork.nonEquivariantTent`, `NeuralNetwork.continuous_nonEquivariantTent`,
  `NeuralNetwork.hasCompactSupport_nonEquivariantTent`,
  `NeuralNetwork.not_isPermEquivariant_nonEquivariantTent`,
  `NeuralNetwork.seqLpDist_nonEquivariantTent_ge_of_isPermEquivariant`,
  `NeuralNetwork.seqLpDist_evalStack_nonEquivariantTent_ge`,
  `NeuralNetwork.not_exists_transformerStack_seqLpDist_lt_nonEquivariantTent`.
- `NeuralNetwork.yun_transformer_universal_approx_lp`,
  `NeuralNetwork.exists_transformerStack_seqLpDist_lt`.

## References

* Tran Anh Tuan, Nguyen Viet Dung, Tran Ngoc Thang, *A Hyper-Transformer model for Controllable
  Pareto Front Learning with Split Feasibility Constraints*, arXiv:2402.05955 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

/-! ### 1. Layer-Norm-Free Residual Transformer Block and Stack -/

/-- Layer-norm-free residual Transformer block with embedding dimension `d`, `e` attention heads,
per-head key/value dimension `k`, and positionwise `relu` feed-forward hidden width `l`. -/
@[ext]
structure TransformerBlock (d e k l : ℕ) where
  /-- Per-head query projection tensors `Fin e → Fin d → Fin k → ℝ`. -/
  WQ : Fin e → Fin d → Fin k → ℝ
  /-- Per-head key projection tensors `Fin e → Fin d → Fin k → ℝ`. -/
  WK : Fin e → Fin d → Fin k → ℝ
  /-- Per-head value projection tensors `Fin e → Fin d → Fin k → ℝ`. -/
  WV : Fin e → Fin d → Fin k → ℝ
  /-- Per-head output projection tensors `Fin e → Fin k → Fin d → ℝ`. -/
  WO : Fin e → Fin k → Fin d → ℝ
  /-- Positionwise two-layer feed-forward sublayer mapping `ℝ^d` to `ℝ^d` via hidden width `l`. -/
  ffn : FeedForwardSublayer d l

namespace TransformerBlock

section BlockEval

variable {d e k l : ℕ}

/-- Residual multi-head self-attention sublayer `X + multiHeadAttention WQ WK WV WO 1 X` on token
sequences `X : Fin m → Fin d → ℝ`. -/
noncomputable def attnSublayer (B : TransformerBlock d e k l) {m : ℕ}
    (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  X + Function.multiHeadAttention B.WQ B.WK B.WV B.WO (fun _ ↦ 1) X

lemma attnSublayer_def (B : TransformerBlock d e k l) {m : ℕ} (X : Fin m → Fin d → ℝ) :
    B.attnSublayer X = X + Function.multiHeadAttention B.WQ B.WK B.WV B.WO (fun _ ↦ 1) X := by
  rfl

@[simp, grind =]
lemma attnSublayer_apply (B : TransformerBlock d e k l) {m : ℕ} (X : Fin m → Fin d → ℝ)
    (i : Fin m) (r : Fin d) :
    B.attnSublayer X i r =
      X i r + Function.multiHeadAttention B.WQ B.WK B.WV B.WO (fun _ ↦ 1) X i r := by
  rfl

/-- Evaluate a single layer-norm-free residual `TransformerBlock` on `X : Fin m → Fin d → ℝ` by
composing `B.attnSublayer` with the residual `relu` feed-forward map `Y ↦ Y + B.ffn.evalSeq relu Y`.
-/
noncomputable def eval (B : TransformerBlock d e k l) {m : ℕ}
    (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  let Y := B.attnSublayer X
  Y + B.ffn.evalSeq relu Y

lemma eval_def (B : TransformerBlock d e k l) {m : ℕ} (X : Fin m → Fin d → ℝ) :
    B.eval X = B.attnSublayer X + B.ffn.evalSeq relu (B.attnSublayer X) := by
  rfl

@[simp, grind =]
lemma eval_apply (B : TransformerBlock d e k l) {m : ℕ} (X : Fin m → Fin d → ℝ)
    (i : Fin m) (r : Fin d) :
    B.eval X i r = B.attnSublayer X i r + B.ffn.eval relu (B.attnSublayer X i) r := by
  rfl

/-- Sequentially evaluate a finite list of `TransformerBlock` layers from left to right on a token
sequence `X : Fin m → Fin d → ℝ`. -/
noncomputable def evalStack (layers : List (TransformerBlock d e k l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  layers.foldl (fun Z B ↦ B.eval Z) X

lemma evalStack_def (layers : List (TransformerBlock d e k l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) :
    evalStack layers X = layers.foldl (fun Z B ↦ B.eval Z) X := by
  rfl

@[simp, grind =]
lemma evalStack_nil {m : ℕ} (X : Fin m → Fin d → ℝ) :
    evalStack ([] : List (TransformerBlock d e k l)) X = X := by
  rfl

@[simp, grind =]
lemma evalStack_cons (B : TransformerBlock d e k l) (layers : List (TransformerBlock d e k l))
    {m : ℕ} (X : Fin m → Fin d → ℝ) :
    evalStack (B :: layers) X = evalStack layers (B.eval X) := by
  rfl

/-- Evaluating a concatenated stack of `TransformerBlock` layers agrees with evaluating the prefix
stack followed by the suffix stack. -/
theorem evalStack_append (l₁ l₂ : List (TransformerBlock d e k l)) {m : ℕ}
    (X : Fin m → Fin d → ℝ) :
    evalStack (l₁ ++ l₂) X = evalStack l₂ (evalStack l₁ X) := by
  simp [evalStack_def]

end BlockEval

/-! ### 2. Permutation Equivariance and Continuity of Transformer Stacks -/

section EquivarianceAndContinuity

variable {d e k l m : ℕ}

/-- The residual multi-head self-attention sublayer `B.attnSublayer` is permutation-equivariant
along the token index `Fin m`. -/
theorem isPermEquivariant_attnSublayer (B : TransformerBlock d e k l) :
    Function.IsPermEquivariant (B.attnSublayer (m := m)) :=
  (Function.isPermEquivariant_multiHeadAttention B.WQ B.WK B.WV B.WO (fun _ ↦ 1)).residual

/-- Every layer-norm-free residual `TransformerBlock` defines a permutation-equivariant sequence
map on `Fin m → Fin d → ℝ`. -/
theorem isPermEquivariant_eval (B : TransformerBlock d e k l) :
    Function.IsPermEquivariant (B.eval (m := m)) := by
  have hffn : Function.IsPermEquivariant (B.ffn.evalSeq relu (m := m)) := by
    have heq : B.ffn.evalSeq relu (m := m) = Function.tokenwiseMap (B.ffn.eval relu) := by
      ext X i r
      simp [FeedForwardSublayer.evalSeq_apply]
    rw [heq]
    exact Function.isPermEquivariant_tokenwiseMap (B.ffn.eval relu)
  exact B.isPermEquivariant_attnSublayer.add (hffn.comp B.isPermEquivariant_attnSublayer)

/-- Every finite stack of `TransformerBlock` layers defines a permutation-equivariant sequence map
on `Fin m → Fin d → ℝ`. -/
theorem isPermEquivariant_evalStack (layers : List (TransformerBlock d e k l)) :
    Function.IsPermEquivariant (evalStack layers (m := m)) := by
  induction layers with
  | nil => exact Function.isPermEquivariant_id
  | cons B rest ih => exact ih.comp B.isPermEquivariant_eval

private lemma continuous_feedForward_evalSeq (F : FeedForwardSublayer d l) :
    Continuous (F.evalSeq relu (m := m)) := by
  have heval : Continuous (F.eval relu) := by
    have hdef : F.eval relu = fun x ↦ F.fc2.eval (multidimAct relu (F.fc1.eval x)) :=
      funext fun x ↦ F.eval_def relu x
    rw [hdef]
    exact F.fc2.continuous_eval.comp ((continuous_multidimAct continuous_relu).comp
      F.fc1.continuous_eval)
  refine continuous_pi fun i ↦ ?_
  have hrow : (fun X : Fin m → Fin d → ℝ ↦ F.evalSeq relu X i) =
      fun X ↦ F.eval relu (X i) := funext fun X ↦ F.evalSeq_apply relu X i
  rw [hrow]
  exact heval.comp (continuous_apply i)

/-- The residual multi-head self-attention sublayer `B.attnSublayer` is globally continuous on
`Fin m → Fin d → ℝ` for every sequence length `m`. -/
theorem continuous_attnSublayer (B : TransformerBlock d e k l) :
    Continuous (B.attnSublayer (m := m)) := by
  cases m with
  | zero => exact continuous_pi fun i ↦ i.elim0
  | succ n =>
    have hdef : B.attnSublayer (m := n + 1) =
        fun X ↦ X + Function.multiHeadAttention B.WQ B.WK B.WV B.WO (fun _ ↦ 1) X :=
      funext fun X ↦ B.attnSublayer_def X
    rw [hdef]
    exact continuous_id.add
      (Function.contDiff_multiHeadAttention B.WQ B.WK B.WV B.WO (fun _ ↦ 1)).continuous

/-- Every `TransformerBlock` defines a globally continuous map on `Fin m → Fin d → ℝ`. -/
theorem continuous_eval (B : TransformerBlock d e k l) :
    Continuous (B.eval (m := m)) := by
  have hdef : B.eval (m := m) =
      fun X ↦ B.attnSublayer X + B.ffn.evalSeq relu (B.attnSublayer X) :=
    funext fun X ↦ B.eval_def X
  rw [hdef]
  exact B.continuous_attnSublayer.add
    ((continuous_feedForward_evalSeq B.ffn).comp B.continuous_attnSublayer)

/-- Every finite stack of `TransformerBlock` layers defines a globally continuous map on
`Fin m → Fin d → ℝ`. -/
theorem continuous_evalStack (layers : List (TransformerBlock d e k l)) :
    Continuous (evalStack layers (m := m)) := by
  induction layers with
  | nil => exact continuous_id
  | cons B rest ih => exact ih.comp B.continuous_eval

end EquivarianceAndContinuity

end TransformerBlock

/-! ### 3. Entrywise Sequence `ℓ^p` Norm and Lebesgue `L^p` Approximation Distance -/

section SeqLpDistance

/-- Entrywise `ℓ^p` norm `(∑ i, ∑ r, |X i r| ^ p) ^ (1 / p)` of a real token sequence
`X : Fin m → Fin d → ℝ`. -/
noncomputable def seqLpNorm (p : ℝ) {m d : ℕ} (X : Fin m → Fin d → ℝ) : ℝ :=
  (∑ i : Fin m, ∑ r : Fin d, |X i r| ^ p) ^ (1 / p)

lemma seqLpNorm_def (p : ℝ) {m d : ℕ} (X : Fin m → Fin d → ℝ) :
    seqLpNorm p X = (∑ i : Fin m, ∑ r : Fin d, |X i r| ^ p) ^ (1 / p) := by
  rfl

/-- The entrywise sequence quantity `seqLpNorm p X` is nonnegative for all `p : ℝ` and `X`. -/
theorem seqLpNorm_nonneg (p : ℝ) {m d : ℕ} (X : Fin m → Fin d → ℝ) :
    0 ≤ seqLpNorm p X := by
  rw [seqLpNorm_def]
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

/-- For `0 < p`, the entrywise `ℓ^p` norm of the zero token sequence vanishes. -/
@[simp, grind =]
theorem seqLpNorm_zero {p : ℝ} (hp : 0 < p) {m d : ℕ} :
    seqLpNorm p (0 : Fin m → Fin d → ℝ) = 0 := by
  have hp0 : p ≠ 0 := hp.ne'
  have hinv : p⁻¹ ≠ 0 := inv_ne_zero hp0
  simp [seqLpNorm_def, Real.zero_rpow hp0, Real.zero_rpow hinv]

/-- Pointwise entrywise `ℓ^p` discrepancy `∑ i, ∑ r, |h X i r - f X i r| ^ p` between two
sequence-to-sequence maps `h, f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)`. -/
noncomputable def seqLpIntegrand (p : ℝ) {m d : ℕ}
    (h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (X : Fin m → Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ r : Fin d, |h X i r - f X i r| ^ p

lemma seqLpIntegrand_def (p : ℝ) {m d : ℕ}
    (h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) :
    seqLpIntegrand p h f = fun X ↦ ∑ i : Fin m, ∑ r : Fin d, |h X i r - f X i r| ^ p := by
  rfl

@[simp, grind =]
lemma seqLpIntegrand_apply (p : ℝ) {m d : ℕ}
    (h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (X : Fin m → Fin d → ℝ) :
    seqLpIntegrand p h f X = ∑ i : Fin m, ∑ r : Fin d, |h X i r - f X i r| ^ p := by
  rfl

/-- Pointwise nonnegativity of `seqLpIntegrand p h f`. -/
theorem seqLpIntegrand_nonneg (p : ℝ) {m d : ℕ}
    (h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (X : Fin m → Fin d → ℝ) :
    0 ≤ seqLpIntegrand p h f X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- Symmetry of `seqLpIntegrand p h f` in `h` and `f`. -/
theorem seqLpIntegrand_comm (p : ℝ) {m d : ℕ}
    (h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (X : Fin m → Fin d → ℝ) :
    seqLpIntegrand p h f X = seqLpIntegrand p f h X := by
  simp only [seqLpIntegrand_apply, abs_sub_comm]

lemma seqLpIntegrand_self {p : ℝ} (hp : 0 < p) {m d : ℕ}
    (f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (X : Fin m → Fin d → ℝ) :
    seqLpIntegrand p f f X = 0 := by
  simp [seqLpIntegrand_apply, Real.zero_rpow hp.ne']

/-- Sequence-to-sequence `L^p` approximation distance
`(∫ X, ∑ i, ∑ r, |h X i r - f X i r| ^ p) ^ (1 / p)` with respect to Lebesgue `volume` on
`Fin m → Fin d → ℝ`. -/
noncomputable def seqLpDist (p : ℝ) {m d : ℕ}
    (h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) : ℝ :=
  (∫ X : Fin m → Fin d → ℝ, seqLpIntegrand p h f X) ^ (1 / p)

lemma seqLpDist_def (p : ℝ) {m d : ℕ}
    (h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) :
    seqLpDist p h f = (∫ X : Fin m → Fin d → ℝ, seqLpIntegrand p h f X) ^ (1 / p) := by
  rfl

/-- Nonnegativity of the Lebesgue sequence-to-sequence `L^p` distance `seqLpDist p h f`. -/
theorem seqLpDist_nonneg (p : ℝ) {m d : ℕ}
    (h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) :
    0 ≤ seqLpDist p h f := by
  rw [seqLpDist_def]
  exact Real.rpow_nonneg (MeasureTheory.integral_nonneg (seqLpIntegrand_nonneg p h f)) _

/-- Symmetry of `seqLpDist p h f` in `h` and `f`. -/
theorem seqLpDist_comm (p : ℝ) {m d : ℕ}
    (h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) :
    seqLpDist p h f = seqLpDist p f h := by
  simp only [seqLpDist_def, seqLpIntegrand_comm]

/-- For `0 < p`, the `L^p` distance from any sequence map `f` to itself is `0`. -/
@[simp, grind =]
theorem seqLpDist_self {p : ℝ} (hp : 0 < p) {m d : ℕ}
    (f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) :
    seqLpDist p f f = 0 := by
  rw [seqLpDist_def]
  have hzero : (fun X : Fin m → Fin d → ℝ ↦ seqLpIntegrand p f f X) = 0 :=
    funext fun X ↦ seqLpIntegrand_self hp f X
  rw [hzero, Pi.zero_def, MeasureTheory.integral_zero, one_div,
    Real.zero_rpow (inv_ne_zero hp.ne')]

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] (s : Finset β)
    {g : β → α → ℝ} (hg : ∀ b ∈ s, Continuous (g b)) :
    Continuous (fun x ↦ ∑ b ∈ s, g b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hb ih =>
    have h_eq : (fun x ↦ ∑ c ∈ insert b s, g c x) = fun x ↦ g b x + ∑ c ∈ s, g c x := by
      ext x
      exact Finset.sum_insert hb
    rw [h_eq]
    exact (hg b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc))

/-- For `1 ≤ p`, if `h` and `f` are continuous and compactly supported on `Fin m → Fin d → ℝ`,
then `seqLpIntegrand p h f` is integrable with respect to Lebesgue `volume`. -/
theorem integrable_seqLpIntegrand_of_hasCompactSupport {m d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {h f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)}
    (hh : Continuous h) (hhs : HasCompactSupport h)
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    MeasureTheory.Integrable (seqLpIntegrand p h f) MeasureTheory.volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcont : Continuous (seqLpIntegrand p h f) := by
    rw [seqLpIntegrand_def]
    refine continuous_sum_finset Finset.univ fun i _ ↦
      continuous_sum_finset Finset.univ fun r _ ↦ ?_
    have hhi : Continuous fun X : Fin m → Fin d → ℝ ↦ h X i r :=
      (continuous_apply r).comp ((continuous_apply i).comp hh)
    have hfi : Continuous fun X : Fin m → Fin d → ℝ ↦ f X i r :=
      (continuous_apply r).comp ((continuous_apply i).comp hf)
    exact (hhi.sub hfi).abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hsupp : HasCompactSupport (seqLpIntegrand p h f) := by
    have hsub : Function.support (seqLpIntegrand p h f) ⊆ tsupport h ∪ tsupport f := by
      intro X hX
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hh0 : h X = 0 := image_eq_zero_of_notMem_tsupport hnot.1
      have hf0 : f X = 0 := image_eq_zero_of_notMem_tsupport hnot.2
      apply hX
      simp [seqLpIntegrand_apply, hh0, hf0, Real.zero_rpow hp0.ne']
    have hcomp : IsCompact (tsupport h ∪ tsupport f) := hhs.union hfs
    exact IsCompact.of_isClosed_subset hcomp (isClosed_tsupport _)
      (closure_minimal hsub hcomp.isClosed)
  exact hcont.integrable_of_hasCompactSupport hsupp

end SeqLpDistance

/-! ### 4. Unmarked Base Cases and Non-Equivariant Lower-Bound Witness -/

section BaseCasesAndSharpness

/-- Degenerate sequence-length base case (`m = 0`): for `1 ≤ p` and `0 < ε`, the empty stack of
`TransformerBlock d 2 1 4` layers has compact support and approximates every map on
`Fin 0 → Fin d → ℝ` within `seqLpDist < ε` (in fact at distance `0`). -/
theorem exists_transformerStack_seqLpDist_lt_of_m_zero {d : ℕ} {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (f : (Fin 0 → Fin d → ℝ) → (Fin 0 → Fin d → ℝ)) :
    ∃ layers : List (TransformerBlock d 2 1 4),
      HasCompactSupport (TransformerBlock.evalStack layers (m := 0)) ∧
        seqLpDist p (TransformerBlock.evalStack layers (m := 0)) f < ε := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinv : p⁻¹ ≠ 0 := inv_ne_zero hp0.ne'
  refine ⟨[], HasCompactSupport.of_compactSpace _, ?_⟩
  have hzero : seqLpDist p (TransformerBlock.evalStack ([] : List (TransformerBlock d 2 1 4))
      (m := 0)) f = 0 := by
    rw [seqLpDist_def]
    have hint0 : (fun X : Fin 0 → Fin d → ℝ ↦
        seqLpIntegrand p (TransformerBlock.evalStack ([] : List (TransformerBlock d 2 1 4)))
          f X) = 0 := by
      ext X
      simp [seqLpIntegrand_apply]
    rw [hint0, Pi.zero_def, MeasureTheory.integral_zero, one_div, Real.zero_rpow hinv]
  rwa [hzero]

/-- Degenerate feature-dimension base case (`d = 0`): for `1 ≤ p` and `0 < ε`, the empty stack of
`TransformerBlock 0 2 1 4` layers has compact support and approximates every map on
`Fin m → Fin 0 → ℝ` within `seqLpDist < ε` (in fact at distance `0`). -/
theorem exists_transformerStack_seqLpDist_lt_of_d_zero {m : ℕ} {p ε : ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (f : (Fin m → Fin 0 → ℝ) → (Fin m → Fin 0 → ℝ)) :
    ∃ layers : List (TransformerBlock 0 2 1 4),
      HasCompactSupport (TransformerBlock.evalStack layers (m := m)) ∧
        seqLpDist p (TransformerBlock.evalStack layers (m := m)) f < ε := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hinv : p⁻¹ ≠ 0 := inv_ne_zero hp0.ne'
  refine ⟨[], HasCompactSupport.of_compactSpace _, ?_⟩
  have hzero : seqLpDist p (TransformerBlock.evalStack ([] : List (TransformerBlock 0 2 1 4))
      (m := m)) f = 0 := by
    rw [seqLpDist_def]
    have hint0 : (fun X : Fin m → Fin 0 → ℝ ↦
        seqLpIntegrand p (TransformerBlock.evalStack ([] : List (TransformerBlock 0 2 1 4)))
          f X) = 0 := by
      ext X
      simp [seqLpIntegrand_apply]
    rw [hint0, Pi.zero_def, MeasureTheory.integral_zero, one_div, Real.zero_rpow hinv]
  rwa [hzero]

private def unitTent (t : ℝ) : ℝ := max 0 (1 - |2 * t - 1|)

private lemma continuous_unitTent : Continuous unitTent := by
  unfold unitTent
  fun_prop

private lemma unitTent_nonneg (t : ℝ) : 0 ≤ unitTent t := le_max_left 0 _

private lemma unitTent_eq_zero_of_notMem_Icc {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) :
    unitTent t = 0 := by
  unfold unitTent
  rw [max_eq_left_iff]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlt | hgt
  · have h1 : 2 * t - 1 < -1 := by linarith
    have h2 : 1 < |2 * t - 1| := by
      rw [abs_of_neg (by linarith)]
      linarith
    linarith
  · have h1 : 1 < 2 * t - 1 := by linarith
    have h2 : 1 < |2 * t - 1| := by
      rw [abs_of_pos (by linarith)]
      linarith
    linarith

private lemma half_le_unitTent_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (1 / 2 : ℝ) ≤ unitTent t := by
  rcases ht with ⟨h1, h2⟩
  unfold unitTent
  refine le_trans ?_ (le_max_right 0 (1 - |2 * t - 1|))
  have habs : |2 * t - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Explicit continuous, compactly supported two-token sequence map
`Fin 2 → Fin 1 → ℝ → Fin 2 → Fin 1 → ℝ` that writes a product tent bump on `[0, 1]^2` into token
slot `0` and `0` into token slot `1`, violating token-permutation equivariance. -/
def nonEquivariantTent (X : Fin 2 → Fin 1 → ℝ) : Fin 2 → Fin 1 → ℝ :=
  fun i _ ↦ if i = 0 then max 0 (1 - |2 * X 0 0 - 1|) * max 0 (1 - |2 * X 1 0 - 1|) else 0

lemma nonEquivariantTent_def (X : Fin 2 → Fin 1 → ℝ) :
    nonEquivariantTent X =
      fun i _ ↦ if i = 0 then max 0 (1 - |2 * X 0 0 - 1|) * max 0 (1 - |2 * X 1 0 - 1|) else 0 :=
  by rfl

@[simp, grind =]
lemma nonEquivariantTent_apply (X : Fin 2 → Fin 1 → ℝ) (i : Fin 2) (r : Fin 1) :
    nonEquivariantTent X i r =
      if i = 0 then max 0 (1 - |2 * X 0 0 - 1|) * max 0 (1 - |2 * X 1 0 - 1|) else 0 := by
  rfl

/-- `nonEquivariantTent` is continuous on `Fin 2 → Fin 1 → ℝ`. -/
theorem continuous_nonEquivariantTent : Continuous nonEquivariantTent := by
  refine continuous_pi fun i ↦ continuous_pi fun _ ↦ ?_
  by_cases hi : i = 0
  · subst hi
    simp only [nonEquivariantTent_apply, ↓reduceIte]
    have hc0 : Continuous fun X : Fin 2 → Fin 1 → ℝ ↦ X 0 0 :=
      (continuous_apply 0).comp (continuous_apply 0)
    have hc1 : Continuous fun X : Fin 2 → Fin 1 → ℝ ↦ X 1 0 :=
      (continuous_apply 0).comp (continuous_apply 1)
    exact (continuous_unitTent.comp hc0).mul (continuous_unitTent.comp hc1)
  · simp only [nonEquivariantTent_apply, hi, ↓reduceIte]
    exact continuous_const

/-- `nonEquivariantTent` has compact support (contained in `[0, 1]^2`). -/
theorem hasCompactSupport_nonEquivariantTent : HasCompactSupport nonEquivariantTent := by
  let K : Set (Fin 2 → Fin 1 → ℝ) :=
    Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Function.support nonEquivariantTent ⊆ K := by
    intro X hX i _ j _
    by_contra hnot
    apply hX
    ext a b
    fin_cases b
    by_cases ha : a = 0
    · subst ha
      simp only [nonEquivariantTent_apply, ↓reduceIte, Pi.zero_apply]
      fin_cases i <;> fin_cases j
      · have h0 : unitTent (X 0 0) = 0 :=
          unitTent_eq_zero_of_notMem_Icc (by simpa using hnot)
        unfold unitTent at h0
        rw [h0, zero_mul]
      · have h1 : unitTent (X 1 0) = 0 :=
          unitTent_eq_zero_of_notMem_Icc (by simpa using hnot)
        unfold unitTent at h1
        rw [h1, mul_zero]
    · simp [nonEquivariantTent_apply, ha]
  exact IsCompact.of_isClosed_subset hK (isClosed_tsupport _) (closure_minimal hsub hK.isClosed)

/-- `nonEquivariantTent` is not permutation-equivariant along the two-token index `Fin 2`. -/
theorem not_isPermEquivariant_nonEquivariantTent :
    ¬ Function.IsPermEquivariant nonEquivariantTent := by
  intro hpe
  have heq := congr_fun (hpe.const_of_const (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0 1) 0
  simp only [nonEquivariantTent_apply] at heq
  norm_num at heq

private lemma half_rpow_le_abs_sub_rpow_add_abs_rpow {a c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) :
    (c / 2) ^ p ≤ |a - c| ^ p + |a| ^ p := by
  have htri : c ≤ |a - c| + |a| := by
    have h1 : |c| ≤ |c - a| + |a| := by
      simpa using abs_add_le (c - a) a
    rwa [abs_of_nonneg hc, abs_sub_comm] at h1
  have hmax : c / 2 ≤ |a - c| ∨ c / 2 ≤ |a| := by
    by_contra! hlt
    linarith
  have hc2 : 0 ≤ c / 2 := div_nonneg hc zero_le_two
  rcases hmax with h1 | h2
  · exact le_trans (Real.rpow_le_rpow hc2 h1 hp)
      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg a) p))
  · exact le_trans (Real.rpow_le_rpow hc2 h2 hp)
      (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg (a - c)) p))

private lemma volume_quarter_cube_fin2_fin1 :
    MeasureTheory.volume
      (Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (1 / 4 : ℝ) (3 / 4)) =
      ENNReal.ofReal (1 / 4) := by
  have h1 : MeasureTheory.volume (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (1 / 4 : ℝ) (3 / 4)) =
      ENNReal.ofReal (1 / 2) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_one, Real.volume_Icc]
    congr 1
    norm_num
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_two, h1,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  norm_num

/-- Quantitative symmetry obstruction: for every `1 ≤ p` and every permutation-equivariant map
`h : (Fin 2 → Fin 1 → ℝ) → (Fin 2 → Fin 1 → ℝ)` such that
`seqLpIntegrand p h nonEquivariantTent` is Lebesgue-integrable, the `L^p` approximation distance
satisfies `1 / 64 ≤ seqLpDist p h nonEquivariantTent`. -/
theorem seqLpDist_nonEquivariantTent_ge_of_isPermEquivariant {p : ℝ} (hp : 1 ≤ p)
    {h : (Fin 2 → Fin 1 → ℝ) → (Fin 2 → Fin 1 → ℝ)} (hh : Function.IsPermEquivariant h)
    (hint : MeasureTheory.Integrable (seqLpIntegrand p h nonEquivariantTent)
      MeasureTheory.volume) :
    (1 / 64 : ℝ) ≤ seqLpDist p h nonEquivariantTent := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let Φ : (Fin 2 → Fin 1 → ℝ) ≃ᵐ (Fin 2 → Fin 1 → ℝ) :=
    MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl (Fin 1 → ℝ))
  have hΦ_apply : ∀ X : Fin 2 → Fin 1 → ℝ, Φ X = X ∘ σ := by
    intro X
    ext i r
    change X (σ.symm i) r = X (σ i) r
    simp [σ]
  have hmp : MeasureTheory.MeasurePreserving Φ MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_preserving_arrowCongr' σ (MeasurableEquiv.refl (Fin 1 → ℝ))
      (MeasureTheory.MeasurePreserving.id MeasureTheory.volume)
  let G : (Fin 2 → Fin 1 → ℝ) → ℝ := seqLpIntegrand p h nonEquivariantTent
  have hintΦ : MeasureTheory.Integrable (fun X ↦ G (Φ X)) MeasureTheory.volume :=
    (hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hint
  have hint_eq : (∫ X, G (Φ X)) = ∫ X, G X := hmp.integral_comp' G
  let Q : Set (Fin 2 → Fin 1 → ℝ) :=
    Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (1 / 4 : ℝ) (3 / 4)
  have hQ_meas : MeasurableSet Q :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ_vol : MeasureTheory.volume Q = ENNReal.ofReal (1 / 4) := volume_quarter_cube_fin2_fin1
  have hQ_lt_top : MeasureTheory.volume Q < ⊤ := by
    rw [hQ_vol]
    exact ENNReal.ofReal_lt_top
  have hpt : ∀ X : Fin 2 → Fin 1 → ℝ,
      Q.indicator (fun _ ↦ (1 / 8 : ℝ) ^ p) X ≤ G X + G (Φ X) := by
    intro X
    by_cases hX : X ∈ Q
    · rw [Set.indicator_of_mem hX]
      have hX0 : X 0 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := hX 0 trivial 0 trivial
      have hX1 : X 1 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := hX 1 trivial 0 trivial
      have hc_ge : (1 / 4 : ℝ) ≤ nonEquivariantTent X 0 0 := by
        have ht0 := half_le_unitTent_of_mem_Icc hX0
        have ht1 := half_le_unitTent_of_mem_Icc hX1
        simp only [nonEquivariantTent_apply, ↓reduceIte]
        unfold unitTent at ht0 ht1
        nlinarith
      have hc2 : (1 / 8 : ℝ) ≤ nonEquivariantTent X 0 0 / 2 := by linarith
      have hrpow1 : (1 / 8 : ℝ) ^ p ≤ (nonEquivariantTent X 0 0 / 2) ^ p :=
        Real.rpow_le_rpow (by norm_num) hc2 hp0.le
      have hrpow2 : (nonEquivariantTent X 0 0 / 2) ^ p ≤
          |h X 0 0 - nonEquivariantTent X 0 0| ^ p + |h X 0 0| ^ p :=
        half_rpow_le_abs_sub_rpow_add_abs_rpow (by linarith) hp0.le
      have hG0 : |h X 0 0 - nonEquivariantTent X 0 0| ^ p ≤ G X := by
        dsimp [G]
        rw [seqLpIntegrand_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) p)
      have hG1 : |h X 0 0| ^ p ≤ G (Φ X) := by
        have hhσ : h (Φ X) 1 0 = h X 0 0 := by
          rw [hΦ_apply, hh σ X]
          simp [σ]
        have hfσ : nonEquivariantTent (Φ X) 1 0 = 0 := by
          simp [nonEquivariantTent_apply]
        dsimp [G]
        rw [seqLpIntegrand_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, hhσ, hfσ,
          sub_zero]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)
      linarith
    · rw [Set.indicator_of_notMem hX]
      exact add_nonneg (seqLpIntegrand_nonneg p h nonEquivariantTent X)
        (seqLpIntegrand_nonneg p h nonEquivariantTent (Φ X))
  have hint_ind : MeasureTheory.Integrable (Q.indicator fun _ ↦ (1 / 8 : ℝ) ^ p)
      MeasureTheory.volume :=
    (MeasureTheory.integrableOn_const hQ_lt_top.ne).integrable_indicator hQ_meas
  have hint_mono := MeasureTheory.integral_mono hint_ind (hint.add hintΦ) hpt
  have hsum_eq : (∫ X, (G + fun X ↦ G (Φ X)) X) = (∫ X, G X) + ∫ X, G (Φ X) := by
    simpa only [Pi.add_apply] using MeasureTheory.integral_add hint hintΦ
  rw [MeasureTheory.integral_indicator_const _ hQ_meas, hsum_eq,
    hint_eq, MeasureTheory.measureReal_def, hQ_vol, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul] at hint_mono
  have hint_lb : (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ p ≤ ∫ X, G X := by linarith
  have hexp_le : (1 / 8 : ℝ) ^ p ≤ (1 / 8 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (x := (1 / 8 : ℝ)) (by norm_num) (by norm_num) hp
  have h64_le : (1 / 64 : ℝ) ^ p ≤ ∫ X, G X := by
    have hmul : (1 / 64 : ℝ) ^ p = (1 / 8 : ℝ) ^ p * (1 / 8 : ℝ) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [hmul]
    exact le_trans (mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg (by norm_num) p)) hint_lb
  have h64_rpow : ((1 / 64 : ℝ) ^ p) ^ (1 / p) = (1 / 64 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [seqLpDist_def, ← h64_rpow]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) p) h64_le (one_div_nonneg.mpr hp0.le)

/-- Hypothesis-sharpness lower bound for Transformer stacks: for every `1 ≤ p`, every head/key/FFN
configuration `(e, k, l)`, and every stack `layers : List (TransformerBlock 1 e k l)` whose `L^p`
discrepancy against `nonEquivariantTent` is integrable, the `L^p` error is at least `1 / 64`. -/
theorem seqLpDist_evalStack_nonEquivariantTent_ge {p : ℝ} (hp : 1 ≤ p) {e k l : ℕ}
    (layers : List (TransformerBlock 1 e k l))
    (hint : MeasureTheory.Integrable
      (seqLpIntegrand p (TransformerBlock.evalStack layers (m := 2)) nonEquivariantTent)
      MeasureTheory.volume) :
    (1 / 64 : ℝ) ≤ seqLpDist p (TransformerBlock.evalStack layers (m := 2)) nonEquivariantTent :=
  seqLpDist_nonEquivariantTent_ge_of_isPermEquivariant hp
    (TransformerBlock.isPermEquivariant_evalStack layers) hint

/-- Dropping `Function.IsPermEquivariant` refutes universal approximation by compactly supported
Transformer stacks: for every `1 ≤ p` and every `(e, k, l)`, no finite stack of
`TransformerBlock 1 e k l` layers with compact support achieves `L^p` distance `< 1 / 64` to the
continuous, compactly supported map `nonEquivariantTent`. -/
theorem not_exists_transformerStack_seqLpDist_lt_nonEquivariantTent {p : ℝ} (hp : 1 ≤ p)
    (e k l : ℕ) :
    ¬ ∃ layers : List (TransformerBlock 1 e k l),
      HasCompactSupport (TransformerBlock.evalStack layers (m := 2)) ∧
        seqLpDist p (TransformerBlock.evalStack layers (m := 2)) nonEquivariantTent < 1 / 64 := by
  rintro ⟨layers, hsupp, hlt⟩
  have hint := integrable_seqLpIntegrand_of_hasCompactSupport hp
    (TransformerBlock.continuous_evalStack layers) hsupp
    continuous_nonEquivariantTent hasCompactSupport_nonEquivariantTent
  exact not_lt_of_ge (seqLpDist_evalStack_nonEquivariantTent_ge hp layers hint) hlt

end BaseCasesAndSharpness

/-! ### 5. Constructive Sequence-to-Sequence Transformer Universal Approximation -/

section ConstructiveApprox

private def ffnBlock {d : ℕ} (F : FeedForwardSublayer d 4) : TransformerBlock d 2 1 4 where
  WQ := 0
  WK := 0
  WV := 0
  WO := 0
  ffn := F

private lemma attnSublayer_ffnBlock {d m : ℕ} (F : FeedForwardSublayer d 4)
    (X : Fin m → Fin d → ℝ) :
    (ffnBlock F).attnSublayer X = X := by
  ext i r
  rw [TransformerBlock.attnSublayer_apply, Function.multiHeadAttention_apply]
  simp [ffnBlock]

private lemma evalStack_map_ffnBlock {d m : ℕ} (fs : List (FeedForwardSublayer d 4))
    (X : Fin m → Fin d → ℝ) :
    TransformerBlock.evalStack (fs.map ffnBlock) X = evalFFNResidualStack fs X := by
  induction fs generalizing X with
  | nil => rw [List.map_nil, TransformerBlock.evalStack_nil, evalFFNResidualStack_nil]
  | cons F rest ih =>
    rw [List.map_cons, TransformerBlock.evalStack_cons, evalFFNResidualStack_cons]
    have hstep : (ffnBlock F).eval X = residualFFNStep F X := by
      ext i r
      rw [TransformerBlock.eval_apply, residualFFNStep_apply, attnSublayer_ffnBlock]
      rfl
    rw [hstep, ih]

private def zeroFFN (d : ℕ) : FeedForwardSublayer d 4 where
  fc1 := { weight := 0, bias := 0 }
  fc2 := { weight := 0, bias := 0 }

private lemma zeroFFN_eval (d : ℕ) (x : Fin d → ℝ) : (zeroFFN d).eval relu x = 0 := by
  ext r
  rw [FeedForwardSublayer.eval_apply, AffineLayer.eval_apply]
  simp [zeroFFN]

private noncomputable def oobBroadcastBlock {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    TransformerBlock d 2 1 4 where
  WQ := oobBroadcastWQ hd m n
  WK := coordZeroProj hd
  WV := coordZeroProj hd
  WO := coordZeroOut hd (1 / (4 * (n : ℝ)))
  ffn := zeroFFN d

private lemma eval_oobBroadcastBlock {d : ℕ} (hd : 0 < d) (m n : ℕ) {m' : ℕ}
    (X : Fin m' → Fin d → ℝ) :
    (oobBroadcastBlock hd m n).eval X = oobBroadcastAttn hd m n X := by
  rw [TransformerBlock.eval_def]
  have hattn : (oobBroadcastBlock hd m n).attnSublayer X = oobBroadcastAttn hd m n X := by
    rw [TransformerBlock.attnSublayer_def, oobBroadcastAttn_def]
    rfl
  rw [hattn]
  ext i r
  simp only [Pi.add_apply, FeedForwardSublayer.evalSeq_apply]
  dsimp only [oobBroadcastBlock]
  rw [zeroFFN_eval, Pi.zero_apply, add_zero]

private noncomputable def uniformAvgBlock {d : ℕ} (hd : 0 < d) (n : ℕ) :
    TransformerBlock d 2 1 4 where
  WQ := 0
  WK := 0
  WV := coordZeroProj hd
  WO := coordZeroOut hd (1 / (4 * (n : ℝ)))
  ffn := zeroFFN d

private lemma eval_uniformAvgBlock {d : ℕ} (hd : 0 < d) (n : ℕ) {m' : ℕ}
    (X : Fin m' → Fin d → ℝ) :
    (uniformAvgBlock hd n).eval X = uniformAvgCoordAttn hd n X := by
  rw [TransformerBlock.eval_def]
  have hattn : (uniformAvgBlock hd n).attnSublayer X = uniformAvgCoordAttn hd n X := by
    rw [TransformerBlock.attnSublayer_def, uniformAvgCoordAttn_def]
    rfl
  rw [hattn]
  ext i r
  simp only [Pi.add_apply, FeedForwardSublayer.evalSeq_apply]
  dsimp only [uniformAvgBlock]
  rw [zeroFFN_eval, Pi.zero_apply, add_zero]

private noncomputable def approxTransformerStack {d : ℕ} (hd : 0 < d) (m K : ℕ)
    (B η ρ M_f : ℝ) (vals : Finset ℝ) (val : ℝ → Fin d → ℝ) :
    List (TransformerBlock d 2 1 4) :=
  (allCoordsQuantizeFFNs d K B η).map ffnBlock ++
    (tokenPackOOBFFNs hd K).map ffnBlock ++
    [oobBroadcastBlock hd m (K ^ d)] ++
    (oobCleanupFFNs hd (K ^ d)).map ffnBlock ++
    (contextualSpikeFFNs hd m (K ^ d)).map ffnBlock ++
    [uniformAvgBlock hd (K ^ d)] ++
    (valueLookupFFNs hd vals ρ M_f (contextualOOBVal (K ^ d)) val).map ffnBlock

private lemma evalStack_approxTransformerStack {d : ℕ} (hd : 0 < d) (m K : ℕ)
    (B η ρ M_f : ℝ) (vals : Finset ℝ) (val : ℝ → Fin d → ℝ) (X : Fin m → Fin d → ℝ) :
    let X₁ := evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X
    let X₂ := evalFFNResidualStack (tokenPackOOBFFNs hd K) X₁
    let X₃ := globalOOBBroadcastStep hd m (K ^ d) X₂
    let X₄ := contextualMapStep hd m (K ^ d) X₃
    TransformerBlock.evalStack (approxTransformerStack hd m K B η ρ M_f vals val) X =
      evalFFNResidualStack
        (valueLookupFFNs hd vals ρ M_f (contextualOOBVal (K ^ d)) val) X₄ := by
  dsimp only
  simp only [approxTransformerStack, TransformerBlock.evalStack_append, evalStack_map_ffnBlock,
    TransformerBlock.evalStack_cons, TransformerBlock.evalStack_nil,
    eval_oobBroadcastBlock, eval_uniformAvgBlock, ← globalOOBBroadcastStep_def,
    ← contextualMapStep_def]

private def seqBoxCube (m d : ℕ) (R : ℝ) : Set (Fin m → Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R

private lemma isCompact_seqBoxCube (m d : ℕ) (R : ℝ) : IsCompact (seqBoxCube m d R) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma measurableSet_seqBoxCube (m d : ℕ) (R : ℝ) : MeasurableSet (seqBoxCube m d R) :=
  MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma volume_rowCube {d : ℕ} (R : ℝ) :
    MeasureTheory.volume (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R) =
      (ENNReal.ofReal (2 * R)) ^ d := by
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Finset.prod_const, Finset.card_fin]
  congr 1
  rw [Real.volume_Icc]
  congr 1
  ring

private lemma volume_seqBoxCube {m d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume (seqBoxCube m d R) = ENNReal.ofReal ((2 * R) ^ (m * d)) := by
  rw [seqBoxCube, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp_rw [volume_rowCube R]
  rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm d m,
    ENNReal.ofReal_pow (by linarith)]

private noncomputable def badSeqSlice {m d : ℕ} (B : ℝ) (K : ℕ) (η : ℝ)
    (i₀ : Fin m) (r₀ : Fin d) : Set (Fin m → Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.univ.pi fun r ↦
    if i = i₀ ∧ r = r₀ then badCoordStrip B K η else Set.Icc (-(B + 1)) (B + 1)

private noncomputable def badSeqBox (m d : ℕ) (B : ℝ) (K : ℕ) (η : ℝ) :
    Set (Fin m → Fin d → ℝ) :=
  ⋃ i₀ : Fin m, ⋃ r₀ : Fin d, badSeqSlice B K η i₀ r₀

private lemma measurableSet_badSeqBox (m d : ℕ) (B : ℝ) (K : ℕ) (η : ℝ) :
    MeasurableSet (badSeqBox m d B K η) := by
  refine MeasurableSet.iUnion fun i₀ ↦ MeasurableSet.iUnion fun r₀ ↦
    MeasurableSet.univ_pi fun i ↦ MeasurableSet.univ_pi fun r ↦ ?_
  split_ifs
  · exact measurableSet_badCoordStrip B K η
  · exact measurableSet_Icc

private lemma volume_badSeqBox_le {m d : ℕ} (hm : 0 < m) {B : ℝ} (hB : 1 ≤ B)
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 ≤ η) :
    MeasureTheory.volume (badSeqBox m d B K η) ≤
      ENNReal.ofReal ((m * d : ℕ) * (((K + 1 : ℕ) : ℝ) * η * (2 * (B + 1)) ^ (m * d))) := by
  have hBp1 : (1 : ℝ) ≤ 2 * (B + 1) := by linarith
  have hE1 : (1 : ENNReal) ≤ ENNReal.ofReal (2 * (B + 1)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hBp1
  have hIcc_vol : MeasureTheory.volume (Set.Icc (-(B + 1)) (B + 1)) =
      ENNReal.ofReal (2 * (B + 1)) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hslice : ∀ (i₀ : Fin m) (r₀ : Fin d),
      MeasureTheory.volume (badSeqSlice B K η i₀ r₀) ≤
        ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * η * (2 * (B + 1)) ^ (m * d)) := by
    intro i₀ r₀
    rw [badSeqSlice, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    have hrow_eq : ∀ i ≠ i₀,
        MeasureTheory.volume (Set.univ.pi fun r : Fin d ↦
          if i = i₀ ∧ r = r₀ then badCoordStrip B K η else Set.Icc (-(B + 1)) (B + 1)) =
          (ENNReal.ofReal (2 * (B + 1))) ^ d := fun i hi ↦ by
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
      simp_rw [show ∀ r, (if i = i₀ ∧ r = r₀ then badCoordStrip B K η else
          Set.Icc (-(B + 1)) (B + 1)) = Set.Icc (-(B + 1)) (B + 1) from
        fun r ↦ by simp [hi]]
      rw [Finset.prod_const, Finset.card_fin, hIcc_vol]
    have hrow0 :
        MeasureTheory.volume (Set.univ.pi fun r : Fin d ↦
          if i₀ = i₀ ∧ r = r₀ then badCoordStrip B K η else Set.Icc (-(B + 1)) (B + 1)) ≤
          ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * η) * (ENNReal.ofReal (2 * (B + 1))) ^ d := by
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hfst : MeasureTheory.volume (if i₀ = i₀ ∧ r₀ = r₀ then badCoordStrip B K η else
          Set.Icc (-(B + 1)) (B + 1)) ≤ ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * η) := by
        simpa using volume_badCoordStrip_le B hK hη
      have hsnd : ∏ r ∈ Finset.univ.erase r₀, MeasureTheory.volume
          (if i₀ = i₀ ∧ r = r₀ then badCoordStrip B K η else Set.Icc (-(B + 1)) (B + 1)) ≤
          (ENNReal.ofReal (2 * (B + 1))) ^ d := by
        have hprod : ∏ r ∈ Finset.univ.erase r₀, MeasureTheory.volume
            (if i₀ = i₀ ∧ r = r₀ then badCoordStrip B K η else Set.Icc (-(B + 1)) (B + 1)) =
            (ENNReal.ofReal (2 * (B + 1))) ^ (d - 1) := by
          have hcongr : ∀ r ∈ Finset.univ.erase r₀, MeasureTheory.volume
              (if i₀ = i₀ ∧ r = r₀ then badCoordStrip B K η else Set.Icc (-(B + 1)) (B + 1)) =
              ENNReal.ofReal (2 * (B + 1)) := fun r hr ↦ by
            have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
            simp only [hne, and_false, ↓reduceIte]
            exact hIcc_vol
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin]
        rw [hprod]
        exact pow_le_pow_right₀ hE1 (Nat.sub_le d 1)
      exact mul_le_mul' hfst hsnd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest : ∏ i ∈ Finset.univ.erase i₀,
        MeasureTheory.volume (Set.univ.pi fun r : Fin d ↦
          if i = i₀ ∧ r = r₀ then badCoordStrip B K η else Set.Icc (-(B + 1)) (B + 1)) =
        (ENNReal.ofReal (2 * (B + 1))) ^ ((m - 1) * d) := by
      rw [Finset.prod_congr rfl (fun i hi ↦ hrow_eq i (Finset.mem_erase.mp hi).1),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
        ← pow_mul, mul_comm d (m - 1)]
    have hmul := mul_le_mul' hrow0 hrest.le
    have hpow_sum : d + (m - 1) * d = m * d := by
      have : 1 + (m - 1) = m := Nat.add_sub_of_le hm
      calc d + (m - 1) * d = (1 + (m - 1)) * d := by ring
        _ = m * d := by rw [this]
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← pow_add, hpow_sum, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hη)]
  have hm_nonneg : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * η * (2 * (B + 1)) ^ (m * d) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hη) (pow_nonneg (by linarith) _)
  rw [badSeqBox]
  calc MeasureTheory.volume (⋃ i₀ : Fin m, ⋃ r₀ : Fin d, badSeqSlice B K η i₀ r₀)
      ≤ ∑ i₀ : Fin m, MeasureTheory.volume (⋃ r₀ : Fin d, badSeqSlice B K η i₀ r₀) :=
          MeasureTheory.measure_iUnion_fintype_le MeasureTheory.volume _
    _ ≤ ∑ i₀ : Fin m, ∑ r₀ : Fin d, MeasureTheory.volume (badSeqSlice B K η i₀ r₀) :=
          Finset.sum_le_sum fun i₀ _ ↦
            MeasureTheory.measure_iUnion_fintype_le MeasureTheory.volume _
    _ ≤ ∑ _i₀ : Fin m, ∑ _r₀ : Fin d,
          ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * η * (2 * (B + 1)) ^ (m * d)) :=
          Finset.sum_le_sum fun i₀ _ ↦ Finset.sum_le_sum fun r₀ _ ↦ hslice i₀ r₀
    _ = ENNReal.ofReal ((m * d : ℕ) * (((K + 1 : ℕ) : ℝ) * η * (2 * (B + 1)) ^ (m * d))) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, ← Nat.cast_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]

private def toLabel {m K d : ℕ} (L_raw : Fin m → Fin (K ^ d)) (j : Fin m) : ℕ :=
  (L_raw j).val + 1

private noncomputable def hashVals (m K d : ℕ) (hm : 0 < m) : Finset ℝ :=
  (Finset.univ : Finset (Fin m → Fin (K ^ d))).image
    (fun L_raw ↦ contextualHash m (K ^ d) (toLabel L_raw) ⟨0, hm⟩)

private noncomputable def decodeGridSeq {m d : ℕ} (B : ℝ) (K : ℕ) (L : Fin m → ℕ)
    (j : Fin m) (r : Fin d) : ℝ :=
  -B + (decodeGridIndex d K (L j - 1) r : ℝ) * ((2 * B) / K)

private noncomputable def lookupVal {m d : ℕ} (hm : 0 < m) (B : ℝ) (K : ℕ)
    (f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)) (v : ℝ) : Fin d → ℝ :=
  if hv : v ∈ hashVals m K d hm then
    let L_raw := Classical.choose (Finset.mem_image.mp hv)
    f (decodeGridSeq B K (toLabel L_raw)) ⟨0, hm⟩
  else 0

private lemma contextualHash_mem_hashVals {m K d : ℕ} (hm : 0 < m)
    {L : Fin m → ℕ} (hL : ∀ j, L j ∈ Finset.Icc 1 (K ^ d)) (i : Fin m) :
    contextualHash m (K ^ d) L i ∈ hashVals m K d hm := by
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ i
  let L_raw : Fin m → Fin (K ^ d) := fun j ↦
    ⟨L (σ j) - 1, by
      have hj := Finset.mem_Icc.mp (hL (σ j))
      omega⟩
  have hto : toLabel L_raw = L ∘ σ := by
    ext j
    have hj := Finset.mem_Icc.mp (hL (σ j))
    dsimp [toLabel, L_raw]
    omega
  refine Finset.mem_image.mpr ⟨L_raw, Finset.mem_univ _, ?_⟩
  rw [hto, contextualHash_perm, Equiv.swap_apply_left]

private lemma hashVals_bounds {m K d : ℕ} (hm : 0 < m) (hKd : 1 ≤ K ^ d)
    {v : ℝ} (hv : v ∈ hashVals m K d hm) :
    1 ≤ v ∧ v + 1 ≤ contextualOOBVal (K ^ d) := by
  rcases Finset.mem_image.mp hv with ⟨L_raw, _, rfl⟩
  have hL : ∀ j, toLabel L_raw j ∈ Finset.Icc 1 (K ^ d) := fun j ↦
    Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (L_raw j).isLt⟩
  have h1 : (1 : ℝ) ≤ (toLabel L_raw ⟨0, hm⟩ : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp (hL ⟨0, hm⟩)).1
  exact ⟨h1.trans (contextualHash_mem_Ioo hm hKd hL ⟨0, hm⟩).1.le,
    (contextualHash_lt_oob hm hKd hL ⟨0, hm⟩).le⟩

private lemma lookupVal_spec {m K d : ℕ} (hm : 0 < m) (hKd : 1 ≤ K ^ d) (B : ℝ)
    {f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)} (hpe : Function.IsPermEquivariant f)
    {L : Fin m → ℕ} (hL : ∀ j, L j ∈ Finset.Icc 1 (K ^ d)) (i : Fin m) :
    lookupVal hm B K f (contextualHash m (K ^ d) L i) = f (decodeGridSeq B K L) i := by
  have hv : contextualHash m (K ^ d) L i ∈ hashVals m K d hm :=
    contextualHash_mem_hashVals hm hL i
  rw [lookupVal]
  simp only [hv, ↓reduceDIte]
  set L_raw := Classical.choose (Finset.mem_image.mp hv)
  have hchoose := (Classical.choose_spec (Finset.mem_image.mp hv)).2
  have hLraw : ∀ j, toLabel L_raw j ∈ Finset.Icc 1 (K ^ d) := fun j ↦
    Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (L_raw j).isLt⟩
  obtain ⟨σ, hσ1, hσ2⟩ := contextualHash_inj_perm hm hKd hLraw hL hchoose
  have hgrid : decodeGridSeq (d := d) B K L =
      (decodeGridSeq (d := d) B K (toLabel L_raw)) ∘ σ := by
    ext j r
    rw [Function.comp_apply, decodeGridSeq, decodeGridSeq, hσ1, Function.comp_apply]
  rw [hgrid, hpe σ (decodeGridSeq B K (toLabel L_raw)), Function.comp_apply, hσ2]

private lemma approxTransformerStack_regimes {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {B η M_f : ℝ} (hB : 0 ≤ B) (hη : 0 < η) {K : ℕ} (hK : 2 ≤ K) (hηK : η ≤ (2 * B) / K)
    (hMf : 0 ≤ M_f) {f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)}
    (hpe : Function.IsPermEquivariant f) (hfB : ∀ X i r, |f X i r| ≤ M_f) :
    let vals := hashVals m K d hm
    let ρ := min (1 / 4 : ℝ) (finsetMinGap vals / 3)
    let val := lookupVal hm B K f
    let layers := approxTransformerStack hd m K B η ρ M_f vals val
    (∀ (X : Fin m → Fin d → ℝ) i r, |TransformerBlock.evalStack layers (m := m) X i r| ≤ M_f) ∧
    (∀ X : Fin m → Fin d → ℝ, (∃ i₀ r₀, B + η ≤ |X i₀ r₀|) →
      TransformerBlock.evalStack layers (m := m) X = 0) ∧
    (∀ (X : Fin m → Fin d → ℝ) (k : Fin m → Fin d → ℕ),
      (∀ i r, k i r < K ∧ X i r ∈ goodBin B K η (k i r)) →
      TransformerBlock.evalStack layers (m := m) X =
        f (fun i r ↦ -B + (k i r : ℝ) * ((2 * B) / K))) := by
  intro vals ρ val layers
  let n := K ^ d
  have hKd : 1 ≤ n := Nat.one_le_pow d K (by omega)
  have hQ : 1 ≤ contextualOOBVal n := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hKd
    rw [contextualOOBVal_def]
    linarith
  have hρ0 : 0 < ρ := lt_min (by norm_num) (div_pos (finsetMinGap_pos vals) (by norm_num))
  have hρ1 : ρ ≤ 1 / 4 := min_le_left _ _
  have hsep : ∀ u ∈ vals, ∀ v ∈ vals, u ≠ v → 3 * ρ ≤ |u - v| := fun u hu v hv huv ↦ by
    have h3 : 3 * ρ ≤ finsetMinGap vals := by
      linarith [min_le_right (1 / 4 : ℝ) (finsetMinGap vals / 3)]
    exact h3.trans (finsetMinGap_le hu hv huv)
  have hvals : ∀ v ∈ vals, 1 ≤ v ∧ v + 1 ≤ contextualOOBVal n :=
    fun v hv ↦ hashVals_bounds hm hKd hv
  have hvalB : ∀ v ∈ vals, ∀ r, |val v r| ≤ M_f := fun v hv r ↦ by
    have hv' : v ∈ hashVals m K d hm := hv
    dsimp [val, lookupVal]
    simp only [hv', ↓reduceDIte]
    exact hfB _ _ _
  have hinv : ∀ X : Fin m → Fin d → ℝ,
      let X₁ := evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X
      let X₂ := evalFFNResidualStack (tokenPackOOBFFNs hd K) X₁
      let X₃ := globalOOBBroadcastStep hd m n X₂
      let X₄ := contextualMapStep hd m n X₃
      (∀ i r, 0 ≤ X₁ i r) ∧
      (∀ i, X₂ i ⟨0, hd⟩ ∈ Set.Icc 1 (10000 * (n : ℝ) ^ 2)) ∧
      (∀ i, ∀ r ≠ ⟨0, hd⟩, 0 ≤ X₂ i r) ∧
      (∀ i, X₃ i ⟨0, hd⟩ ∈ Set.Icc 1 (125 * (n : ℝ))) ∧
      (∀ i, ∀ r ≠ ⟨0, hd⟩, 0 ≤ X₃ i r) ∧
      (∀ i, X₄ i ⟨0, hd⟩ ∈ Set.Icc 1 (contextualOOBVal n)) ∧
      (∀ i, ∀ r ≠ ⟨0, hd⟩, 0 ≤ X₄ i r) := by
    intro X
    dsimp only
    have h1 : ∀ i r, 0 ≤ evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X i r :=
      fun i r ↦ by
        rw [evalFFNResidualStack_apply]
        exact (evalFFNResidualVec_allCoordsQuantizeFFNs_mem_Icc hB hη hK hηK (X i) r).1
    have h2_0 : ∀ i, evalFFNResidualStack (tokenPackOOBFFNs hd K)
        (evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X) i ⟨0, hd⟩ ∈
        Set.Icc 1 (10000 * (n : ℝ) ^ 2) := fun i ↦ by
      rw [evalFFNResidualStack_apply]
      exact evalFFNResidualVec_tokenPackOOBFFNs_mem_Icc hd (by omega) (h1 i)
    have h2_ne : ∀ i, ∀ r ≠ ⟨0, hd⟩, 0 ≤ evalFFNResidualStack (tokenPackOOBFFNs hd K)
        (evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X) i r := fun i r hr ↦ by
      rw [evalFFNResidualStack_apply, evalFFNResidualVec_tokenPackOOBFFNs_ne hd K hr]
      exact h1 i r
    have h3_0 : ∀ i, globalOOBBroadcastStep hd m n _ i ⟨0, hd⟩ ∈ Set.Icc 1 (125 * (n : ℝ)) :=
      fun i ↦ globalOOBBroadcastStep_mem_Icc hd hKd h2_0 i
    have h3_ne : ∀ i, ∀ r ≠ ⟨0, hd⟩, 0 ≤ globalOOBBroadcastStep hd m n _ i r :=
      fun i r hr ↦ by
        rw [globalOOBBroadcastStep_apply_ne hd m n _ i hr]
        exact h2_ne i r hr
    have h4_0 : ∀ i, contextualMapStep hd m n _ i ⟨0, hd⟩ ∈ Set.Icc 1 (contextualOOBVal n) :=
      fun i ↦ contextualMapStep_mem_Icc hd hm hKd h3_0 i
    have h4_ne : ∀ i, ∀ r ≠ ⟨0, hd⟩, 0 ≤ contextualMapStep hd m n _ i r :=
      fun i r hr ↦ by
        rw [contextualMapStep_apply_ne hd m n _ i hr]
        exact h3_ne i r hr
    exact ⟨h1, h2_0, h2_ne, h3_0, h3_ne, h4_0, h4_ne⟩
  refine ⟨?_, ?_, ?_⟩
  · intro X i r
    rw [evalStack_approxTransformerStack]
    obtain ⟨_, _, _, _, _, h4_0, h4_ne⟩ := hinv X
    exact evalFFNResidualStack_valueLookupFFNs_bound hd vals val hsep hρ0 hρ1 hvals hQ hMf hvalB
      (fun j ↦ ⟨by linarith [(h4_0 j).1], (h4_0 j).2⟩) h4_ne i r
  · intro X ⟨i₀, r₀, hoob⟩
    rw [evalStack_approxTransformerStack]
    obtain ⟨h1, h2_0, _, _, _, _, h4_ne⟩ := hinv X
    have h1_oob : (K : ℝ) ≤ evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X i₀ r₀ := by
      rw [evalFFNResidualStack_apply,
        evalFFNResidualVec_allCoordsQuantizeFFNs_oob hB hη hK hηK hoob]
      exact (lt_quantizeOOBVal hB K).le
    have h2_oob : evalFFNResidualStack (tokenPackOOBFFNs hd K)
        (evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X) i₀ ⟨0, hd⟩ =
        10000 * (n : ℝ) ^ 2 := by
      rw [evalFFNResidualStack_apply]
      exact evalFFNResidualVec_tokenPackOOBFFNs_oob hd hK (h1 i₀) h1_oob
    have h3_oob : ∀ i, globalOOBBroadcastStep hd m n
        (evalFFNResidualStack (tokenPackOOBFFNs hd K)
          (evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X)) i ⟨0, hd⟩ =
        125 * (n : ℝ) :=
      fun i ↦ globalOOBBroadcastStep_oob hd hm hKd h2_0 ⟨i₀, h2_oob⟩ i
    have h4_oob : ∀ i, contextualMapStep hd m n _ i ⟨0, hd⟩ = contextualOOBVal n :=
      fun i ↦ contextualMapStep_oob hd hm hKd h3_oob i
    funext i
    exact evalFFNResidualStack_valueLookupFFNs_oob hd vals (M_f := M_f) val hρ0 hρ1 hvals hQ
      h4_oob h4_ne i
  · intro X k hk
    rw [evalStack_approxTransformerStack]
    obtain ⟨_, _, _, _, _, _, h4_ne⟩ := hinv X
    let L : Fin m → ℕ := fun j ↦ 1 + flatGridIndex K (k j)
    have hL : ∀ j, L j ∈ Finset.Icc 1 n := fun j ↦ by
      have hlt : flatGridIndex K (k j) < n := flatGridIndex_lt (fun r ↦ (hk j r).1)
      dsimp [L]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1_good : ∀ j r, evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X j r =
        (k j r : ℝ) := fun j r ↦ by
      rw [evalFFNResidualStack_apply]
      exact evalFFNResidualVec_allCoordsQuantizeFFNs_good hB hη hK hηK
        (fun r' ↦ (hk j r').1) (fun r' ↦ (hk j r').2) r
    have h2_good : ∀ j, evalFFNResidualStack (tokenPackOOBFFNs hd K)
        (evalFFNResidualStack (allCoordsQuantizeFFNs d K B η) X) j ⟨0, hd⟩ = (L j : ℝ) :=
      fun j ↦ by
        rw [evalFFNResidualStack_apply,
          evalFFNResidualVec_tokenPackOOBFFNs_good hd hK (fun r ↦ (hk j r).1) (h1_good j)]
        dsimp [L]
        push_cast
        ring
    have h3_good : ∀ j, globalOOBBroadcastStep hd m n _ j ⟨0, hd⟩ = (L j : ℝ) :=
      fun j ↦ globalOOBBroadcastStep_good hd hm hKd h2_good hL j
    have h4_good : ∀ j, contextualMapStep hd m n _ j ⟨0, hd⟩ = contextualHash m n L j :=
      fun j ↦ contextualMapStep_good hd hm h3_good hL j
    have hgrid : decodeGridSeq B K L = fun i r ↦ -B + (k i r : ℝ) * ((2 * B) / K) := by
      ext i r
      dsimp [decodeGridSeq, L]
      rw [Nat.add_sub_cancel_left, decodeGridIndex_flatGridIndex (fun r' ↦ (hk i r').1) r]
    funext i
    rw [evalFFNResidualStack_valueLookupFFNs_good hd vals (M_f := M_f) val hsep hρ0 hρ1 hvals
      hvalB (fun j ↦ contextualHash_mem_hashVals hm hL j) h4_good h4_ne i]
    exact (lookupVal_spec hm hKd B hpe hL i).trans (congrArg (fun Z ↦ f Z i) hgrid)

private lemma exists_box_bound {m d : ℕ} {f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)}
    (hcont : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ B M_f : ℝ, 1 ≤ B ∧ 1 ≤ M_f ∧
      (∀ X, (∃ i r, B ≤ |X i r|) → f X = 0) ∧
      (∀ X i r, |f X i r| ≤ M_f) := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall 0
  let B : ℝ := max 1 (R + 1)
  have hB : 1 ≤ B := le_max_left _ _
  have hRB : R < B := lt_of_lt_of_le (lt_add_one R) (le_max_right _ _)
  have hf0 : ∀ X, (∃ i r, B ≤ |X i r|) → f X = 0 := fun X ⟨i, r, hX⟩ ↦ by
    have hnorm : R < dist X 0 := by
      rw [dist_zero_right]
      have h1 : |X i r| ≤ ‖X i‖ := norm_le_pi_norm (X i) r
      have h2 : ‖X i‖ ≤ ‖X‖ := norm_le_pi_norm X i
      linarith
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ not_lt_of_ge (mem_closedBall_zero_iff.mp
      (hR hmem)) (by simpa [dist_zero_right] using hnorm)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Fin m → Fin d → ℝ) B).image hcont
    |>.isBounded.subset_closedBall 0
  let M_f : ℝ := max 1 M₀
  refine ⟨B, M_f, hB, le_max_left _ _, hf0, fun X i r ↦ ?_⟩
  by_cases hX : X ∈ Metric.closedBall 0 B
  · have hfn : ‖f X‖ ≤ M₀ := by
      have hm := hM₀ (Set.mem_image_of_mem f hX)
      rwa [Metric.mem_closedBall, dist_zero_right] at hm
    have h1 : |f X i r| ≤ ‖f X i‖ := norm_le_pi_norm (f X i) r
    have h2 : ‖f X i‖ ≤ ‖f X‖ := norm_le_pi_norm (f X) i
    exact (h1.trans (h2.trans hfn)).trans (le_max_right _ _)
  · have hnorm : B < ‖X‖ := by
      rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hX
    have hex : ∃ i₀ r₀, B ≤ |X i₀ r₀| := by
      by_contra hno
      push Not at hno
      have hle : ‖X‖ ≤ B := (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i₀ ↦
        (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun r₀ ↦ (hno i₀ r₀).le
      linarith
    rw [hf0 X hex, Pi.zero_apply, Pi.zero_apply, abs_zero]
    linarith [le_max_left 1 M₀]

/-- **Sequence-to-sequence Transformer universal approximation theorem** (C. Yun, S. Bhojanapalli,
A. S. Rawat, S. J. Reddi, and S. Kumar, *Are Transformers universal approximators of
sequence-to-sequence functions?*, in *Proceedings of the Eighth International Conference on
Learning Representations (ICLR)*, 2020): for any positive feature dimension `0 < d`, positive
sequence length `0 < m`, exponent `1 ≤ p`, tolerance `0 < ε`, and continuous,
permutation-equivariant, compactly supported map `f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)`,
there exists a finite stack of layer-norm-free residual `TransformerBlock d 2 1 4` layers (`2`
attention heads of head dimension `1` and `relu` feed-forward hidden width `4`) whose evaluation
map has compact support and approximates `f` within Lebesgue `L^p` distance `seqLpDist p _ f < ε`.
-/
theorem yun_transformer_universal_approx_lp {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    {f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)}
    (hcont : Continuous f) (hpe : Function.IsPermEquivariant f)
    (hsupp : HasCompactSupport f) :
    ∃ layers : List (TransformerBlock d 2 1 4),
      HasCompactSupport (TransformerBlock.evalStack layers (m := m)) ∧
        seqLpDist p (TransformerBlock.evalStack layers (m := m)) f < ε := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨B, M_f, hB1, hMf1, hf0, hfB⟩ := exists_box_bound hcont hsupp
  have hB0 : 0 < B := by linarith
  let md : ℝ := ((m * d : ℕ) : ℝ)
  have hmd_pos : 0 < md := Nat.cast_pos.mpr (Nat.mul_pos hm hd)
  let V_B : ℝ := (2 * B) ^ (m * d)
  have hVB_pos : 0 < V_B := pow_pos (by linarith) _
  let t_grid : ℝ := (ε ^ p / 2) / (2 * V_B * md)
  have ht_pos : 0 < t_grid := by positivity
  let ε_grid : ℝ := t_grid ^ (1 / p)
  have hε_grid_pos : 0 < ε_grid := Real.rpow_pos_of_pos ht_pos _
  have hε_grid_rpow : ε_grid ^ p = t_grid := by
    dsimp [ε_grid]
    rw [← Real.rpow_mul ht_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hgrid_int_lt : V_B * (md * ε_grid ^ p) < ε ^ p / 2 := by
    rw [hε_grid_rpow]
    dsimp [t_grid]
    have heq : V_B * (md * ((ε ^ p / 2) / (2 * V_B * md))) = ε ^ p / 4 := by
      field_simp
      ring
    rw [heq]
    have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
    linarith
  have huc : UniformContinuousOn f (seqBoxCube m d B) :=
    (isCompact_seqBoxCube m d B).uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε_grid hε_grid_pos
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((2 * B) / δ)
  let K : ℕ := max 2 K₀
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_lt : (2 * B) / (K : ℝ) < δ := by
    have hK₀K : (K₀ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    rw [div_lt_iff₀ hK_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hK₀
    rw [mul_comm (K₀ : ℝ) δ] at h1
    calc 2 * B < δ * (K₀ : ℝ) := h1
      _ ≤ δ * (K : ℝ) := mul_le_mul_of_nonneg_left hK₀K hδ_pos.le
  let C_bad : ℝ := md * (((K + 1 : ℕ) : ℝ) * (2 * (B + 1)) ^ (m * d)) * (md * (2 * M_f) ^ p)
  have hC_bad_pos : 0 < C_bad := by positivity
  let η : ℝ := min (min (1 / 2 : ℝ) ((2 * B) / (K : ℝ))) ((ε ^ p / 4) / C_bad)
  have hη_pos : 0 < η := lt_min (lt_min (by norm_num) (div_pos (by linarith) hK_pos))
    (div_pos (div_pos (Real.rpow_pos_of_pos hε p) (by norm_num)) hC_bad_pos)
  have hη1 : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηK : η ≤ (2 * B) / (K : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hbad_int_lt :
      (md * (((K + 1 : ℕ) : ℝ) * η * (2 * (B + 1)) ^ (m * d))) * (md * (2 * M_f) ^ p) <
        ε ^ p / 2 := by
    have hηC : η ≤ (ε ^ p / 4) / C_bad := min_le_right _ _
    have hmul := (mul_le_mul_of_nonneg_right hηC hC_bad_pos.le).trans_eq
      (div_mul_cancel₀ _ hC_bad_pos.ne')
    have heq :
        (md * (((K + 1 : ℕ) : ℝ) * η * (2 * (B + 1)) ^ (m * d))) * (md * (2 * M_f) ^ p) =
          η * C_bad := by
      dsimp [C_bad]
      ring
    rw [heq]
    have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
    linarith [hmul]
  let vals := hashVals m K d hm
  let ρ := min (1 / 4 : ℝ) (finsetMinGap vals / 3)
  let val := lookupVal hm B K f
  let layers := approxTransformerStack hd m K B η ρ M_f vals val
  obtain ⟨hbound, hoob, hgood⟩ := approxTransformerStack_regimes hd hm (by linarith) hη_pos hK2 hηK
    (by linarith) hpe hfB
  have hsupp_layers : HasCompactSupport (TransformerBlock.evalStack layers (m := m)) := by
    have hsub : Function.support (TransformerBlock.evalStack layers (m := m)) ⊆
        seqBoxCube m d (B + η) := by
      intro X hX i _ r _
      by_contra hnot
      apply hX
      refine hoob X ⟨i, r, ?_⟩
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    exact IsCompact.of_isClosed_subset (isCompact_seqBoxCube m d (B + η))
      (isClosed_tsupport _) (closure_minimal hsub (isCompact_seqBoxCube m d (B + η)).isClosed)
  refine ⟨layers, hsupp_layers, ?_⟩
  · have hint : MeasureTheory.Integrable
        (seqLpIntegrand p (TransformerBlock.evalStack layers (m := m)) f) MeasureTheory.volume :=
      integrable_seqLpIntegrand_of_hasCompactSupport hp
        (TransformerBlock.continuous_evalStack layers) hsupp_layers hcont hsupp
    let g₁ : (Fin m → Fin d → ℝ) → ℝ :=
      (seqBoxCube m d B).indicator fun _ ↦ md * ε_grid ^ p
    let g₂ : (Fin m → Fin d → ℝ) → ℝ :=
      (badSeqBox m d B K η).indicator fun _ ↦ md * (2 * M_f) ^ p
    have hcube_vol : MeasureTheory.volume (seqBoxCube m d B) = ENNReal.ofReal V_B :=
      volume_seqBoxCube hB0.le
    have hcube_lt_top : MeasureTheory.volume (seqBoxCube m d B) < ⊤ := by
      rw [hcube_vol]; exact ENNReal.ofReal_lt_top
    have hbad_vol := volume_badSeqBox_le (d := d) hm hB1 (by omega : 1 ≤ K) hη_pos.le
    have hbad_lt_top : MeasureTheory.volume (badSeqBox m d B K η) < ⊤ :=
      lt_of_le_of_lt hbad_vol ENNReal.ofReal_lt_top
    have hg₁_int : MeasureTheory.Integrable g₁ MeasureTheory.volume :=
      (MeasureTheory.integrableOn_const hcube_lt_top.ne).integrable_indicator
        (measurableSet_seqBoxCube m d B)
    have hg₂_int : MeasureTheory.Integrable g₂ MeasureTheory.volume :=
      (MeasureTheory.integrableOn_const hbad_lt_top.ne).integrable_indicator
        (measurableSet_badSeqBox m d B K η)
    have hpt : ∀ X : Fin m → Fin d → ℝ,
        seqLpIntegrand p (TransformerBlock.evalStack layers (m := m)) f X ≤ g₁ X + g₂ X := by
      intro X
      have hg₁_nn : 0 ≤ g₁ X := Set.indicator_nonneg (fun _ _ ↦ by positivity) X
      have hg₂_nn : 0 ≤ g₂ X := Set.indicator_nonneg (fun _ _ ↦ by positivity) X
      by_cases hex_oob : ∃ i₀ r₀, B + η ≤ |X i₀ r₀|
      · rcases hex_oob with ⟨i₀, r₀, hoobX⟩
        have hlay0 : TransformerBlock.evalStack layers (m := m) X = 0 := hoob X ⟨i₀, r₀, hoobX⟩
        have hf0X : f X = 0 := hf0 X ⟨i₀, r₀, by linarith⟩
        rw [seqLpIntegrand_apply, hlay0, hf0X]
        simp only [Pi.zero_apply, sub_self, abs_zero, Real.zero_rpow hp0.ne',
          Finset.sum_const_zero]
        exact add_nonneg hg₁_nn hg₂_nn
      · push Not at hex_oob
        by_cases hgoodX : ∀ i r, ∃ k < K, X i r ∈ goodBin B K η k
        · let k : Fin m → Fin d → ℕ := fun i r ↦ Classical.choose (hgoodX i r)
          have hk : ∀ i r, k i r < K ∧ X i r ∈ goodBin B K η (k i r) :=
            fun i r ↦ Classical.choose_spec (hgoodX i r)
          let G : Fin m → Fin d → ℝ := fun i r ↦ -B + (k i r : ℝ) * ((2 * B) / K)
          have hXG : TransformerBlock.evalStack layers (m := m) X = f G := hgood X k hk
          have hX_box : X ∈ seqBoxCube m d B := fun i _ r _ ↦
            goodBin_subset_Icc hB0.le (by omega) hη_pos.le (hk i r).1 (hk i r).2
          have hG_box : G ∈ seqBoxCube m d B := fun i _ r _ ↦ by
            have hk_lt : (k i r : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (hk i r).1.le
            have hΔ : 0 ≤ (2 * B) / (K : ℝ) := div_nonneg (by linarith) hK_pos.le
            have hmul0 : 0 ≤ (k i r : ℝ) * ((2 * B) / (K : ℝ)) :=
              mul_nonneg (Nat.cast_nonneg _) hΔ
            have hmul1 : (k i r : ℝ) * ((2 * B) / (K : ℝ)) ≤ 2 * B :=
              (mul_le_mul_of_nonneg_right hk_lt hΔ).trans_eq (mul_div_cancel₀ _ hK_pos.ne')
            exact ⟨by linarith, by linarith⟩
          have hdist : dist G X < δ := by
            refine lt_of_le_of_lt ?_ hK_lt
            rw [dist_eq_norm]
            refine (pi_norm_le_iff_of_nonneg (div_nonneg (by linarith) hK_pos.le)).mpr fun i ↦
              (pi_norm_le_iff_of_nonneg (div_nonneg (by linarith) hK_pos.le)).mpr fun r ↦ ?_
            rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
            exact abs_sub_gridPoint_le_of_mem_goodBin B (by omega) (hk i r).1 hη_pos.le (hk i r).2
          have hf_dist : dist (f G) (f X) < ε_grid := hδ G hG_box X hX_box hdist
          have hsum_le : seqLpIntegrand p (TransformerBlock.evalStack layers (m := m)) f X ≤
              md * ε_grid ^ p := by
            rw [seqLpIntegrand_apply, hXG]
            calc ∑ i : Fin m, ∑ r : Fin d, |f G i r - f X i r| ^ p
                ≤ ∑ _i : Fin m, ∑ _r : Fin d, ε_grid ^ p := by
                  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
                  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
                  have h1 : |f G i r - f X i r| ≤ ‖(f G - f X) i‖ :=
                    norm_le_pi_norm ((f G - f X) i) r
                  have h2 : ‖(f G - f X) i‖ ≤ ‖f G - f X‖ := norm_le_pi_norm (f G - f X) i
                  rw [← dist_eq_norm] at h2
                  exact (h1.trans h2).trans hf_dist.le
              _ = md * ε_grid ^ p := by
                  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, md]
                  rw [← mul_assoc, Nat.cast_mul]
          calc seqLpIntegrand p (TransformerBlock.evalStack layers (m := m)) f X
              ≤ md * ε_grid ^ p := hsum_le
            _ = g₁ X := (Set.indicator_of_mem hX_box fun _ ↦ md * ε_grid ^ p).symm
            _ ≤ g₁ X + g₂ X := le_add_of_nonneg_right hg₂_nn
        · push Not at hgoodX
          rcases hgoodX with ⟨i₀, r₀, hi₀r₀⟩
          have hstrip : X i₀ r₀ ∈ badCoordStrip B K η := by
            by_contra hnot
            rcases mem_goodBin_or_abs_ge_of_notMem_badCoordStrip hB0 hK2 η hnot with h1 | h2
            · rcases h1 with ⟨k, hk, hmem⟩
              exact hi₀r₀ k hk hmem
            · exact not_lt_of_ge h2 (hex_oob i₀ r₀)
          have hX_bad : X ∈ badSeqBox m d B K η := by
            refine Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨r₀, fun i _ r _ ↦ ?_⟩⟩
            dsimp only
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩; exact hstrip
            · exact abs_le.mp (le_trans (hex_oob i r).le (by linarith [hη1]))
          have hsum_le : seqLpIntegrand p (TransformerBlock.evalStack layers (m := m)) f X ≤
              md * (2 * M_f) ^ p := by
            rw [seqLpIntegrand_apply]
            calc ∑ i : Fin m, ∑ r : Fin d,
                  |TransformerBlock.evalStack layers (m := m) X i r - f X i r| ^ p
                ≤ ∑ _i : Fin m, ∑ _r : Fin d, (2 * M_f) ^ p := by
                  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
                  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
                  calc |TransformerBlock.evalStack layers (m := m) X i r - f X i r|
                      ≤ |TransformerBlock.evalStack layers (m := m) X i r| + |f X i r| :=
                          abs_sub _ _
                    _ ≤ M_f + M_f := add_le_add (hbound X i r) (hfB X i r)
                    _ = 2 * M_f := by ring
              _ = md * (2 * M_f) ^ p := by
                  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, md]
                  rw [← mul_assoc, Nat.cast_mul]
          calc seqLpIntegrand p (TransformerBlock.evalStack layers (m := m)) f X
              ≤ md * (2 * M_f) ^ p := hsum_le
            _ = g₂ X := (Set.indicator_of_mem hX_bad fun _ ↦ md * (2 * M_f) ^ p).symm
            _ ≤ g₁ X + g₂ X := le_add_of_nonneg_left hg₁_nn
    have hint_mono := MeasureTheory.integral_mono hint (hg₁_int.add hg₂_int) hpt
    have hsum_int : (∫ X, (g₁ + g₂) X) = (∫ X, g₁ X) + ∫ X, g₂ X :=
      MeasureTheory.integral_add hg₁_int hg₂_int
    have hg₁_eq : (∫ X, g₁ X) = V_B * (md * ε_grid ^ p) := by
      dsimp [g₁]
      rw [MeasureTheory.integral_indicator_const _ (measurableSet_seqBoxCube m d B),
        MeasureTheory.measureReal_def, hcube_vol, ENNReal.toReal_ofReal hVB_pos.le, smul_eq_mul]
    have hg₂_le : (∫ X, g₂ X) ≤
        (md * (((K + 1 : ℕ) : ℝ) * η * (2 * (B + 1)) ^ (m * d))) * (md * (2 * M_f) ^ p) := by
      dsimp [g₂]
      rw [MeasureTheory.integral_indicator_const _ (measurableSet_badSeqBox m d B K η),
        MeasureTheory.measureReal_def, smul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hbad_vol).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hint_lt_eps : ∫ X : Fin m → Fin d → ℝ,
        seqLpIntegrand p (TransformerBlock.evalStack layers (m := m)) f X < ε ^ p := by
      have h1 : (∫ X : Fin m → Fin d → ℝ,
          seqLpIntegrand p (TransformerBlock.evalStack layers (m := m)) f X) ≤
          (∫ X, g₁ X) + ∫ X, g₂ X := by
        simpa only [← hsum_int] using hint_mono
      linarith [h1, hg₁_eq, hg₂_le, hgrid_int_lt, hbad_int_lt]
    have hint_nn : 0 ≤ ∫ X : Fin m → Fin d → ℝ,
        seqLpIntegrand p (TransformerBlock.evalStack layers (m := m)) f X :=
      MeasureTheory.integral_nonneg
        (seqLpIntegrand_nonneg p (TransformerBlock.evalStack layers (m := m)) f)
    have hrpow : (ε ^ p) ^ (1 / p) = ε := by
      rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [seqLpDist_def, ← hrpow]
    exact Real.rpow_lt_rpow hint_nn hint_lt_eps (one_div_pos.mpr hp0)

end ConstructiveApprox

/-- Unrestricted sequence-to-sequence Transformer universal approximation theorem valid for all
`d, m : ℕ` (combining the `d = 0` and `m = 0` degenerate base cases with
`yun_transformer_universal_approx_lp`). -/
theorem exists_transformerStack_seqLpDist_lt {d m : ℕ} {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    {f : (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)}
    (hcont : Continuous f) (hpe : Function.IsPermEquivariant f)
    (hsupp : HasCompactSupport f) :
    ∃ layers : List (TransformerBlock d 2 1 4),
      HasCompactSupport (TransformerBlock.evalStack layers (m := m)) ∧
        seqLpDist p (TransformerBlock.evalStack layers (m := m)) f < ε := by
  by_cases hd : d = 0
  · subst hd
    exact exists_transformerStack_seqLpDist_lt_of_d_zero hp hε f
  · by_cases hm : m = 0
    · subst hm
      exact exists_transformerStack_seqLpDist_lt_of_m_zero hp hε f
    · exact yun_transformer_universal_approx_lp (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hm)
        hp hε hcont hpe hsupp

end NeuralNetwork
