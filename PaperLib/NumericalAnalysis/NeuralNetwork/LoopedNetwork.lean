module
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Looped ReLU Neural Networks, Entrywise $L_p$ Collapse, and Positive-Homogeneity Rescaling

Recurrent looped ReLU neural networks (`NeuralNetwork.LoopedNet`) with streaming ternary-channel
readout (`halt`, `emit`, `bit`), entrywise parameter sparsity (`nnz`), entrywise $L_p$ norms
(`lpNormPow`, `lpNorm`), and uniform integer-grid quantization (`InPrecision`):
1. **Sparsity, $L_p$ norms, and grid quantization (`AffineLayer`, `ANNChain`)**: `AffineLayer.nnz`,
   `AffineLayer.lpNormPow`, `AffineLayer.InPrecision`, `AffineLayer.ZeroBias`, `ANNChain.nnz`,
   `ANNChain.lpNormPow`, `ANNChain.InPrecision`, `ANNChain.ZeroBias`,
   `ANNChain.realize_relu_smul_of_zeroBias`, and `lpNormPow_collapse`.
2. **Looped ReLU networks and streaming execution (`LoopedNet`)**: `LoopedNet` (`stateDim ≥ 3`),
   channels `haltIdx`/`emitIdx`/`bitIdx`, `step`, `stateAt`, `tracePrefix`, `Outputs`,
   `OutputsWithin`, `Outputs.unique`, `one_le_nnz_of_outputs`, and `LoopedNet.lpNormPow_collapse`.
3. **Positive-homogeneity $\delta^{L t}$ rescaling and non-vacuity**: `rescaledLoopedNet` of depth
   `max c.length 2` and precision `(δ, M)` from zero-bias ternary `c : ANNChain n n` (`3 ≤ n`)
   and `initBias : Fin n → ℤ` (`|initBias i| ≤ 1`), scaling states by `δ ^ (L * (t + 1))`
   (`rescaledLoopedNet_stateAt_eq`) while preserving `Outputs` (`rescaledLoopedNet_outputs_iff`),
   plus `oneParamHaltNet`.

## Main declarations

- `AffineLayer.{nnz, lpNormPow, InPrecision, ZeroBias, lpNormPow_collapse}` and
  `ANNChain.{nnz, lpNormPow, InPrecision, ZeroBias, realize_relu_smul_of_zeroBias,
  lpNormPow_collapse}` in `NeuralNetwork`.
- `NeuralNetwork.LoopedNet` and `LoopedNet.{haltIdx, emitIdx, bitIdx, step, stateAt, tracePrefix,
  Outputs, OutputsWithin, nnz, lpNormPow, lpNorm, InPrecision, Outputs.unique,
  one_le_nnz_of_outputs, lpNormPow_collapse}`.
- `NeuralNetwork.{initNnz, ternaryRefState, rescaledGateNnz, rescaledLoopedNet, ternaryLoopedNet,
  rescaledLoopedNet_stateDim, rescaledLoopedNet_length, rescaledLoopedNet_inPrecision,
  ternaryLoopedNet_inPrecision, rescaledLoopedNet_nnz_le, rescaledLoopedNet_nnz_le_of_two_le,
  rescaledLoopedNet_stateAt_eq, rescaledLoopedNet_stateAt_eq_ternary,
  rescaledLoopedNet_tracePrefix_eq, rescaledLoopedNet_outputs_iff,
  rescaledLoopedNet_outputsWithin_iff, oneParamHaltNet, oneParamHaltNet_stateDim,
  oneParamHaltNet_nnz, oneParamHaltNet_inPrecision, oneParamHaltNet_outputs,
  oneParamHaltNet_outputsWithin}`.

## References

* Tiberiu Musat, *Minimum Neural Weight Norm = Kolmogorov Complexity*, arXiv:2605.10878 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork
private noncomputable def nzInd (x : ℝ) : ℕ := @ite ℕ (x ≠ 0) (Classical.propDecidable _) 1 0

@[simp] private lemma nzInd_zero : nzInd 0 = 0 := by simp [nzInd]

@[simp] private lemma nzInd_neg (x : ℝ) : nzInd (-x) = nzInd x := by simp [nzInd]

private lemma nzInd_le_one (x : ℝ) : nzInd x ≤ 1 := by unfold nzInd; split_ifs <;> omega

private lemma nzInd_mul_le (δ x : ℝ) : nzInd (δ * x) ≤ nzInd x := by
  by_cases hx : x = 0
  · simp [nzInd, hx]
  · have h1 : nzInd x = 1 := by simp [nzInd, hx]
    rw [h1]; exact nzInd_le_one _

/-! ### 1. Sparsity, Entrywise $L_p$ Norm, and Quantization on `AffineLayer` -/

namespace AffineLayer
/-- Number of nonzero scalar parameters (weights and biases) in an `AffineLayer`. -/
noncomputable def nnz {m n : ℕ} (L : AffineLayer m n) : ℕ :=
  @Finset.card (Fin n × Fin m) (@Finset.filter (Fin n × Fin m)
      (fun p ↦ L.weight p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ) + @Finset.card (Fin n)
      (@Finset.filter (Fin n) (fun i ↦ L.bias i ≠ 0) (Classical.decPred _) Finset.univ)

lemma nnz_def {m n : ℕ} (L : AffineLayer m n) : L.nnz =
    @Finset.card (Fin n × Fin m) (@Finset.filter (Fin n × Fin m)
        (fun p ↦ L.weight p.1 p.2 ≠ 0) (Classical.decPred _) Finset.univ) + @Finset.card (Fin n)
        (@Finset.filter (Fin n) (fun i ↦ L.bias i ≠ 0) (Classical.decPred _) Finset.univ) := rfl

private lemma nnz_eq_sum {m n : ℕ} (L : AffineLayer m n) :
    L.nnz = (∑ i : Fin n, ∑ j : Fin m, nzInd (L.weight i j)) + ∑ i : Fin n, nzInd (L.bias i) := by
  rw [nnz_def]; simp only [Finset.card_filter, Fintype.sum_prod_type]; rfl

/-- Sum of `p`-th powers of absolute values of all weights and biases in an `AffineLayer`. -/
noncomputable def lpNormPow {m n : ℕ} (L : AffineLayer m n) (p : ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin m, |L.weight i j| ^ p) + ∑ i : Fin n, |L.bias i| ^ p

lemma lpNormPow_def {m n : ℕ} (L : AffineLayer m n) (p : ℝ) :
    L.lpNormPow p = (∑ i : Fin n, ∑ j : Fin m, |L.weight i j| ^ p) + ∑ i : Fin n, |L.bias i| ^ p :=
  rfl

/-- Predicate asserting that every weight and bias of `L` lies in
`{ w : ℝ | ∃ k : ℤ, w = (k : ℝ) * δ ∧ |w| ≤ M }`. -/
def InPrecision {m n : ℕ} (L : AffineLayer m n) (δ M : ℝ) : Prop :=
  (∀ i j, L.weight i j ∈ { w : ℝ | ∃ k : ℤ, w = (k : ℝ) * δ ∧ |w| ≤ M }) ∧
    (∀ i, L.bias i ∈ { w : ℝ | ∃ k : ℤ, w = (k : ℝ) * δ ∧ |w| ≤ M })

lemma inPrecision_iff {m n : ℕ} (L : AffineLayer m n) (δ M : ℝ) : L.InPrecision δ M ↔
    (∀ i j, ∃ k : ℤ, L.weight i j = (k : ℝ) * δ ∧ |L.weight i j| ≤ M) ∧
      (∀ i, ∃ k : ℤ, L.bias i = (k : ℝ) * δ ∧ |L.bias i| ≤ M) := Iff.rfl

/-- Predicate asserting that every bias coordinate of `L` vanishes. -/
def ZeroBias {m n : ℕ} (L : AffineLayer m n) : Prop := ∀ i : Fin n, L.bias i = 0

lemma zeroBias_iff {m n : ℕ} (L : AffineLayer m n) : L.ZeroBias ↔ ∀ i : Fin n, L.bias i = 0 :=
  Iff.rfl

lemma eval_smul_of_zeroBias {m n : ℕ} {L : AffineLayer m n} (hL : L.ZeroBias)
    (r : ℝ) (x : Fin m → ℝ) : L.eval (r • x) = r • L.eval x := by
  ext i; simp [eval_apply, Matrix.mulVec_smul, hL i]

lemma eval_eq_zero_of_nnz_eq_zero {m n : ℕ} {L : AffineLayer m n} (h0 : L.nnz = 0)
    (x : Fin m → ℝ) : L.eval x = 0 := by
  rw [nnz_eq_sum, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff] at h0
  have hw : ∀ i j, L.weight i j = 0 := fun i j ↦ by
    have hi := (Finset.sum_eq_zero_iff.mp (h0.1 i (Finset.mem_univ i))) j (Finset.mem_univ j)
    by_contra hne; simp [nzInd, hne] at hi
  have hb : ∀ i, L.bias i = 0 := fun i ↦ by
    have hi := h0.2 i (Finset.mem_univ i); by_contra hne; simp [nzInd, hne] at hi
  ext i; simp [eval_apply, Matrix.mulVec, dotProduct, hw, hb]

private lemma scalar_rpow_collapse {w δ M p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p)
    (hw : ∃ k : ℤ, w = (k : ℝ) * δ ∧ |w| ≤ M) :
    δ ^ p * (nzInd w : ℝ) ≤ |w| ^ p ∧ |w| ^ p ≤ M ^ p * (nzInd w : ℝ) := by
  rcases hw with ⟨k, rfl, hM⟩; have hp0 : 0 ≤ p := by linarith
  by_cases hk : k = 0
  · subst hk; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hnz : (nzInd ((k : ℝ) * δ) : ℝ) = 1 := by
      simp [nzInd, mul_ne_zero (Int.cast_ne_zero.mpr hk) hδ.ne']
    have hδw : δ ≤ |(k : ℝ) * δ| := by
      rw [abs_mul, abs_of_pos hδ]
      exact le_mul_of_one_le_left hδ.le (by exact_mod_cast Int.one_le_abs hk)
    rw [hnz, mul_one, mul_one]
    exact ⟨Real.rpow_le_rpow hδ.le hδw hp0, Real.rpow_le_rpow (abs_nonneg _) hM hp0⟩

/-- Entrywise $L_p$ collapse for a quantized `AffineLayer`:
`δ ^ p * L.nnz ≤ L.lpNormPow p ≤ M ^ p * L.nnz`. -/
theorem lpNormPow_collapse {m n : ℕ} (L : AffineLayer m n) {δ M p : ℝ}
    (hδ : 0 < δ) (hp : 1 ≤ p) (hprec : L.InPrecision δ M) :
    δ ^ p * (L.nnz : ℝ) ≤ L.lpNormPow p ∧ L.lpNormPow p ≤ M ^ p * (L.nnz : ℝ) := by
  rcases (inPrecision_iff L δ M).mp hprec with ⟨hw, hb⟩
  have hnnz : (L.nnz : ℝ) = (∑ i : Fin n, ∑ j : Fin m, (nzInd (L.weight i j) : ℝ)) +
      ∑ i : Fin n, (nzInd (L.bias i) : ℝ) := by rw [nnz_eq_sum]; push_cast; rfl
  rw [hnnz, lpNormPow_def, mul_add, mul_add]; simp_rw [Finset.mul_sum]
  exact ⟨add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (scalar_rpow_collapse hδ hp (hw i j)).1)
    (Finset.sum_le_sum fun i _ ↦ (scalar_rpow_collapse hδ hp (hb i)).1),
    add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (scalar_rpow_collapse hδ hp (hw i j)).2)
    (Finset.sum_le_sum fun i _ ↦ (scalar_rpow_collapse hδ hp (hb i)).2)⟩

end AffineLayer

/-! ### 2. Sparsity, Entrywise $L_p$ Norm, and Quantization on `ANNChain` -/

namespace ANNChain
/-- Total number of nonzero scalar parameters across all layers of an `ANNChain`. -/
noncomputable def nnz : {m n : ℕ} → ANNChain m n → ℕ
  | _, _, single L => L.nnz
  | _, _, cons head tail => head.nnz + tail.nnz

@[simp, grind =] lemma nnz_single {m n : ℕ} (L : AffineLayer m n) : (single L).nnz = L.nnz := rfl

@[simp, grind =] lemma nnz_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).nnz = head.nnz + tail.nnz := rfl

/-- Total `p`-th power of the entrywise $L_p$ norm across all layers of an `ANNChain`. -/
noncomputable def lpNormPow : {m n : ℕ} → ANNChain m n → ℝ → ℝ
  | _, _, single L, p => L.lpNormPow p
  | _, _, cons head tail, p => head.lpNormPow p + tail.lpNormPow p

@[simp, grind =] lemma lpNormPow_single {m n : ℕ} (L : AffineLayer m n) (p : ℝ) :
    (single L).lpNormPow p = L.lpNormPow p := rfl

@[simp, grind =] lemma lpNormPow_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (p : ℝ) : (cons head tail).lpNormPow p = head.lpNormPow p + tail.lpNormPow p := rfl

/-- Predicate asserting that every layer of `c` satisfies `AffineLayer.InPrecision δ M`. -/
def InPrecision : {m n : ℕ} → ANNChain m n → ℝ → ℝ → Prop
  | _, _, single L, δ, M => L.InPrecision δ M
  | _, _, cons head tail, δ, M => head.InPrecision δ M ∧ tail.InPrecision δ M

@[simp, grind =] lemma inPrecision_single {m n : ℕ} (L : AffineLayer m n) (δ M : ℝ) :
    (single L).InPrecision δ M ↔ L.InPrecision δ M := Iff.rfl

@[simp, grind =] lemma inPrecision_cons {m k n : ℕ} (head : AffineLayer m k)
    (tail : ANNChain k n) (δ M : ℝ) :
    (cons head tail).InPrecision δ M ↔ head.InPrecision δ M ∧ tail.InPrecision δ M := Iff.rfl

/-- Predicate asserting that every layer of `c` has zero bias. -/
def ZeroBias : {m n : ℕ} → ANNChain m n → Prop
  | _, _, single L => L.ZeroBias
  | _, _, cons head tail => head.ZeroBias ∧ tail.ZeroBias

@[simp, grind =] lemma zeroBias_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).ZeroBias ↔ L.ZeroBias := Iff.rfl

@[simp, grind =] lemma zeroBias_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).ZeroBias ↔ head.ZeroBias ∧ tail.ZeroBias := Iff.rfl

lemma realize_relu_eq_zero_of_nnz_eq_zero {m n : ℕ} {c : ANNChain m n} (h0 : c.nnz = 0)
    (x : Fin m → ℝ) : c.realize relu x = 0 := by
  induction c with
  | single L => exact L.eval_eq_zero_of_nnz_eq_zero h0 x
  | cons head tail ih =>
    rw [nnz_cons, Nat.add_eq_zero_iff] at h0
    have hact : multidimAct relu (head.eval x) = 0 := by
      ext i; simp [head.eval_eq_zero_of_nnz_eq_zero h0.1 x]
    rw [realize_cons, hact]; exact ih h0.2 0

/-- Positive homogeneity of ReLU realization for zero-bias chains under nonnegative scaling. -/
theorem realize_relu_smul_of_zeroBias {m n : ℕ} (c : ANNChain m n)
    (hc : c.ZeroBias) {r : ℝ} (hr : 0 ≤ r) (x : Fin m → ℝ) :
    c.realize relu (r • x) = r • c.realize relu x := by
  induction c with
  | single L => exact L.eval_smul_of_zeroBias hc r x
  | cons head tail ih =>
    rw [zeroBias_cons] at hc; simp only [realize_cons, head.eval_smul_of_zeroBias hc.1 r x]
    have hact : multidimAct relu (r • head.eval x) = r • multidimAct relu (head.eval x) := by
      ext i; simp [relu_mul_of_nonneg hr]
    rw [hact, ih hc.2]

/-- Entrywise $L_p$ collapse for quantized `ANNChain`s:
`δ ^ p * c.nnz ≤ c.lpNormPow p ≤ M ^ p * c.nnz`. -/
theorem lpNormPow_collapse {m n : ℕ} (c : ANNChain m n) {δ M p : ℝ}
    (hδ : 0 < δ) (hp : 1 ≤ p) (hc : c.InPrecision δ M) :
    δ ^ p * (c.nnz : ℝ) ≤ c.lpNormPow p ∧ c.lpNormPow p ≤ M ^ p * (c.nnz : ℝ) := by
  induction c with
  | single L => exact L.lpNormPow_collapse hδ hp hc
  | cons head tail ih =>
    rw [inPrecision_cons] at hc
    obtain ⟨h1, h2⟩ := head.lpNormPow_collapse hδ hp hc.1; obtain ⟨t1, t2⟩ := ih hc.2
    simp only [lpNormPow_cons, nnz_cons, Nat.cast_add, mul_add]
    exact ⟨add_le_add h1 t1, add_le_add h2 t2⟩

end ANNChain

/-! ### 3. Looped ReLU Neural Networks and Streaming Execution -/
/-- Recurrent looped ReLU neural network with state dimension `stateDim ≥ 3` and transition
chain `chain : ANNChain stateDim stateDim`. -/
@[ext]
structure LoopedNet where
  /-- Dimension of the recurrent state vector (`stateDim ≥ 3`). -/
  stateDim : ℕ
  /-- Lower bound reserving channels `0`, `1`, `2` for halt, emit, and bit readout. -/
  three_le_stateDim : 3 ≤ stateDim
  /-- Feedforward ReLU network evaluated at each recurrent step. -/
  chain : ANNChain stateDim stateDim

namespace LoopedNet
/-- Channel index `0` signaling termination when strictly positive. -/
def haltIdx (net : LoopedNet) : Fin net.stateDim := ⟨0, by have := net.three_le_stateDim; omega⟩

/-- Channel index `1` signaling output emission when strictly positive and not halting. -/
def emitIdx (net : LoopedNet) : Fin net.stateDim := ⟨1, by have := net.three_le_stateDim; omega⟩

/-- Channel index `2` encoding the emitted Boolean bit (`> 0` for `true`, `≤ 0` for `false`). -/
def bitIdx (net : LoopedNet) : Fin net.stateDim := ⟨2, by have := net.three_le_stateDim; omega⟩

@[simp, grind =] lemma haltIdx_val (net : LoopedNet) : net.haltIdx.val = 0 := rfl

@[simp, grind =] lemma emitIdx_val (net : LoopedNet) : net.emitIdx.val = 1 := rfl

@[simp, grind =] lemma bitIdx_val (net : LoopedNet) : net.bitIdx.val = 2 := rfl

/-- Single recurrent transition step `x ↦ net.chain.realize relu x`. -/
def step (net : LoopedNet) (x : Fin net.stateDim → ℝ) : Fin net.stateDim → ℝ :=
  net.chain.realize relu x

lemma step_def (net : LoopedNet) (x : Fin net.stateDim → ℝ) :
    net.step x = net.chain.realize relu x := rfl

/-- Recurrent state trajectory starting from `0` at `t = 0`. -/
def stateAt (net : LoopedNet) : ℕ → Fin net.stateDim → ℝ
  | 0 => 0
  | t + 1 => net.step (net.stateAt t)

@[simp, grind =] lemma stateAt_zero (net : LoopedNet) : net.stateAt 0 = 0 := rfl

@[simp, grind =] lemma stateAt_succ (net : LoopedNet) (t : ℕ) :
    net.stateAt (t + 1) = net.step (net.stateAt t) := rfl

/-- Streaming execution prefix `(bits, halted)` after `t` recurrent steps. -/
noncomputable def tracePrefix (net : LoopedNet) : ℕ → List Bool × Bool
  | 0 => ([], false)
  | t + 1 =>
    let _ := Classical.propDecidable
    let (bits, halted) := tracePrefix net t
    if halted then (bits, true) else if net.stateAt (t + 1) net.haltIdx > 0 then (bits, true)
    else if net.stateAt (t + 1) net.emitIdx > 0 then
      (bits ++ [decide (net.stateAt (t + 1) net.bitIdx > 0)], false) else (bits, false)

@[simp, grind =] lemma tracePrefix_zero (net : LoopedNet) : net.tracePrefix 0 = ([], false) := rfl

lemma tracePrefix_succ (net : LoopedNet) (t : ℕ) : net.tracePrefix (t + 1) =
      let _ := Classical.propDecidable
      let (bits, halted) := net.tracePrefix t
      if halted then (bits, true) else if net.stateAt (t + 1) net.haltIdx > 0 then (bits, true)
      else if net.stateAt (t + 1) net.emitIdx > 0 then
        (bits ++ [decide (net.stateAt (t + 1) net.bitIdx > 0)], false) else (bits, false) := rfl

lemma tracePrefix_of_halted {net : LoopedNet} {t : ℕ} (ht : (net.tracePrefix t).2 = true) :
    ∀ k : ℕ, net.tracePrefix (t + k) = net.tracePrefix t
  | 0 => rfl
  | k + 1 => by
    have ih := tracePrefix_of_halted ht k; rw [← add_assoc, tracePrefix_succ]
    rcases htp : net.tracePrefix (t + k) with ⟨bits, halted⟩
    have h2 : halted = true := (congrArg Prod.snd htp).symm.trans (by rw [ih, ht])
    subst h2; simp [← htp, ih]

/-- Predicate asserting that `net` halts at some finite step after emitting `s`. -/
def Outputs (net : LoopedNet) (s : List Bool) : Prop :=
  ∃ t : ℕ, (net.tracePrefix t).2 = true ∧ (net.tracePrefix t).1 = s

lemma outputs_def (net : LoopedNet) (s : List Bool) :
    net.Outputs s ↔ ∃ t : ℕ, (net.tracePrefix t).2 = true ∧ (net.tracePrefix t).1 = s := Iff.rfl

/-- Predicate asserting that `net` halts within `T` steps after emitting `s`. -/
def OutputsWithin (net : LoopedNet) (T : ℕ) (s : List Bool) : Prop :=
  ∃ t ≤ T, (net.tracePrefix t).2 = true ∧ (net.tracePrefix t).1 = s

lemma outputsWithin_def (net : LoopedNet) (T : ℕ) (s : List Bool) :
    net.OutputsWithin T s ↔ ∃ t ≤ T, (net.tracePrefix t).2 = true ∧ (net.tracePrefix t).1 = s :=
  Iff.rfl

lemma outputs_of_outputsWithin {net : LoopedNet} {T : ℕ} {s : List Bool}
    (h : net.OutputsWithin T s) : net.Outputs s := let ⟨t, _, ht, hs⟩ := h; ⟨t, ht, hs⟩

/-- Uniqueness of the output bitstring produced by a halting `LoopedNet`. -/
theorem Outputs.unique {net : LoopedNet} {s₁ s₂ : List Bool}
    (h₁ : net.Outputs s₁) (h₂ : net.Outputs s₂) : s₁ = s₂ := by
  rcases h₁ with ⟨t₁, ht₁, rfl⟩; rcases h₂ with ⟨t₂, ht₂, rfl⟩
  rcases le_total t₁ t₂ with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [tracePrefix_of_halted ht₁ k]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [tracePrefix_of_halted ht₂ k]

/-- Total number of nonzero scalar parameters in `net.chain`. -/
noncomputable def nnz (net : LoopedNet) : ℕ := net.chain.nnz

lemma nnz_def (net : LoopedNet) : net.nnz = net.chain.nnz := rfl

/-- Total `p`-th power of the entrywise $L_p$ norm of `net.chain`. -/
noncomputable def lpNormPow (net : LoopedNet) (p : ℝ) : ℝ := net.chain.lpNormPow p

lemma lpNormPow_def (net : LoopedNet) (p : ℝ) : net.lpNormPow p = net.chain.lpNormPow p := rfl

/-- Entrywise $L_p$ norm `(net.lpNormPow p) ^ (1 / p)` of `net.chain`. -/
noncomputable def lpNorm (net : LoopedNet) (p : ℝ) : ℝ := (net.lpNormPow p) ^ (1 / p)

lemma lpNorm_def (net : LoopedNet) (p : ℝ) : net.lpNorm p = (net.lpNormPow p) ^ (1 / p) := rfl

/-- Precision predicate asserting that every parameter of `net.chain` is an integer multiple
of `δ` with magnitude at most `M`. -/
def InPrecision (net : LoopedNet) (δ M : ℝ) : Prop := net.chain.InPrecision δ M

lemma inPrecision_def (net : LoopedNet) (δ M : ℝ) :
    net.InPrecision δ M ↔ net.chain.InPrecision δ M := Iff.rfl

/-- Every halting `LoopedNet` has at least one nonzero parameter (`1 ≤ net.nnz`). -/
theorem one_le_nnz_of_outputs {net : LoopedNet} {s : List Bool} (h : net.Outputs s) :
    1 ≤ net.nnz := by
  by_contra hlt; have h0 : net.chain.nnz = 0 := by rw [← nnz_def]; omega
  have hstate : ∀ t : ℕ, net.stateAt t = 0 := fun t ↦ by
    cases t
    · rfl
    · exact ANNChain.realize_relu_eq_zero_of_nnz_eq_zero h0 _
  have hnot : ∀ t : ℕ, (net.tracePrefix t).2 = false := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [tracePrefix_succ]; rcases htp : net.tracePrefix t with ⟨bits, halted⟩
      have h2 : halted = false := (congrArg Prod.snd htp).symm.trans ih
      simp only [h2, Bool.false_eq_true, ↓reduceIte, hstate (t + 1),
        Pi.zero_apply, lt_self_iff_false]
  rcases h with ⟨t, ht, _⟩; exact Bool.false_ne_true ((hnot t).symm.trans ht)

/-- Entrywise $L_p$ collapse for a quantized `LoopedNet`. -/
theorem lpNormPow_collapse (net : LoopedNet) {δ M p : ℝ}
    (hδ : 0 < δ) (hp : 1 ≤ p) (hprec : net.InPrecision δ M) :
    δ ^ p * (net.nnz : ℝ) ≤ net.lpNormPow p ∧ net.lpNormPow p ≤ M ^ p * (net.nnz : ℝ) :=
  net.chain.lpNormPow_collapse hδ hp hprec

end LoopedNet

/-! ### 4. Positive-Homogeneity $\delta^{L t}$ Rescaling and Non-Vacuity Witness -/
/-- Number of nonzero entries in an integer initial-bias vector `initBias : Fin n → ℤ`. -/
def initNnz {n : ℕ} (initBias : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ initBias i ≠ 0).card

lemma initNnz_def {n : ℕ} (initBias : Fin n → ℤ) :
    initNnz initBias = (Finset.univ.filter fun i : Fin n ↦ initBias i ≠ 0).card := rfl

/-- Reference recurrent trajectory of a zero-bias chain `c` initialized at `t = 1` by
`initBias`. -/
def ternaryRefState {n : ℕ} (c : ANNChain n n) (initBias : Fin n → ℤ) : ℕ → Fin n → ℝ
  | 0 => 0
  | 1 => fun i ↦ (initBias i : ℝ)
  | t + 2 => c.realize relu (ternaryRefState c initBias (t + 1))

@[simp, grind =] lemma ternaryRefState_zero {n : ℕ} (c : ANNChain n n) (initBias : Fin n → ℤ) :
    ternaryRefState c initBias 0 = 0 := rfl

@[simp, grind =] lemma ternaryRefState_one {n : ℕ} (c : ANNChain n n) (initBias : Fin n → ℤ) :
    ternaryRefState c initBias 1 = fun i ↦ (initBias i : ℝ) := rfl

@[simp, grind =] lemma ternaryRefState_succ_succ {n : ℕ} (c : ANNChain n n)
    (initBias : Fin n → ℤ) (t : ℕ) :
    ternaryRefState c initBias (t + 2) = c.realize relu (ternaryRefState c initBias (t + 1)) := rfl

/-- Parameter overhead of the clock-and-initialization gate at precision `δ` and depth `L`. -/
noncomputable def rescaledGateNnz (δ : ℝ) (L : ℕ) : ℕ := 6 * max (Nat.ceil (1 / δ ^ L)) 1 + 4 * L

lemma rescaledGateNnz_def (δ : ℝ) (L : ℕ) :
    rescaledGateNnz δ L = 6 * max (Nat.ceil (1 / δ ^ L)) 1 + 4 * L := rfl

private lemma addCases_natAdd {m n : ℕ} {α : Type*} (f : Fin m → α) (g : Fin n → α) (j : Fin n) :
    Fin.addCases f g (Fin.natAdd m j) = g j := Fin.addCases_right j

private def InPrecScalar (δ M w : ℝ) : Prop := ∃ k : ℤ, w = (k : ℝ) * δ ∧ |w| ≤ M

private lemma inPrecScalar_zero (δ : ℝ) {M : ℝ} (hM : 0 ≤ M) : InPrecScalar δ M 0 :=
  ⟨0, by simp, by simpa using hM⟩

private lemma inPrecScalar_int_mul {δ M : ℝ} (hδ : 0 < δ) (hM : δ ≤ M) {k : ℤ} (hk : |k| ≤ 1) :
    InPrecScalar δ M ((k : ℝ) * δ) := by
  refine ⟨k, rfl, ?_⟩; rw [abs_mul, abs_of_pos hδ]
  exact (mul_le_of_le_one_left hδ.le (by exact_mod_cast hk)).trans hM

private lemma inPrecScalar_self {δ M : ℝ} (hδ : 0 < δ) (hM : δ ≤ M) : InPrecScalar δ M δ := by
  simpa using inPrecScalar_int_mul hδ hM (k := 1) (by decide)

private lemma inPrecScalar_neg {δ M w : ℝ} (hw : InPrecScalar δ M w) : InPrecScalar δ M (-w) := by
  rcases hw with ⟨k, rfl, h⟩; exact ⟨-k, by push_cast; ring, by simpa using h⟩

private lemma inPrecScalar_ite_self {δ M : ℝ} (hδ : 0 < δ) (hM : δ ≤ M) (P : Prop) [Decidable P] :
    InPrecScalar δ M (if P then δ else 0) := by
  split_ifs
  · exact inPrecScalar_self hδ hM
  · exact inPrecScalar_zero δ (hδ.le.trans hM)

private lemma scaleMat_inPrec {m n : ℕ} {L : AffineLayer m n} {δ M : ℝ} (hδ : 0 < δ) (hM : δ ≤ M)
    (hL : L.InPrecision 1 1) (i : Fin n) (j : Fin m) : InPrecScalar δ M ((δ • L.weight) i j) := by
  rcases ((AffineLayer.inPrecision_iff L 1 1).mp hL).1 i j with ⟨k, hk, h1⟩
  rw [mul_one] at hk; have hk1 : |k| ≤ 1 := by exact_mod_cast (hk ▸ h1)
  simp only [Matrix.smul_apply, smul_eq_mul, hk, mul_comm δ]; exact inPrecScalar_int_mul hδ hM hk1

private noncomputable def matNnz {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin m, nzInd (W i j)

private lemma matNnz_zero {m n : ℕ} : matNnz (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by simp [matNnz]

private lemma matNnz_le_mul {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : matNnz W ≤ n * m :=
  (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ nzInd_le_one _).trans_eq (by simp)

private lemma matNnz_smul_le_of_zeroBias {m n : ℕ} {L : AffineLayer m n} (hL : L.ZeroBias)
    (δ : ℝ) : matNnz (δ • L.weight) ≤ L.nnz := by
  rw [AffineLayer.nnz_eq_sum]
  have hb : (∑ i : Fin n, nzInd (L.bias i)) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hL i]
  rw [hb, add_zero, matNnz]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ nzInd_mul_le δ (L.weight i j)

/-- Block-partitioned `AffineLayer` from four weight blocks and two bias blocks. -/
def blockLayer {m₁ m₂ n₁ n₂ : ℕ}
    (W₁₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (W₁₂ : Matrix (Fin n₁) (Fin m₂) ℝ)
    (W₂₁ : Matrix (Fin n₂) (Fin m₁) ℝ) (W₂₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (b₁ : Fin n₁ → ℝ) (b₂ : Fin n₂ → ℝ) : AffineLayer (m₁ + m₂) (n₁ + n₂) where
  weight := Matrix.of (Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ W₁₁ i j) (fun j ↦ W₁₂ i j))
    (fun i ↦ Fin.addCases (fun j ↦ W₂₁ i j) (fun j ↦ W₂₂ i j)))
  bias := Fin.addCases b₁ b₂

private lemma blockLayer_eval_castAdd {m₁ m₂ n₁ n₂ : ℕ} (W₁₁ : Matrix (Fin n₁) (Fin m₁) ℝ)
    (W₁₂ : Matrix (Fin n₁) (Fin m₂) ℝ) (W₂₁ : Matrix (Fin n₂) (Fin m₁) ℝ)
    (W₂₂ : Matrix (Fin n₂) (Fin m₂) ℝ) (b₁ : Fin n₁ → ℝ) (b₂ : Fin n₂ → ℝ) (x₁ : Fin m₁ → ℝ)
    (x₂ : Fin m₂ → ℝ) (i : Fin n₁) :
    (blockLayer W₁₁ W₁₂ W₂₁ W₂₂ b₁ b₂).eval (Fin.addCases x₁ x₂) (Fin.castAdd n₂ i) =
      (W₁₁.mulVec x₁ i + W₁₂.mulVec x₂ i) + b₁ i := by
  rw [AffineLayer.eval_apply]; simp only [blockLayer, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, addCases_natAdd]

private lemma blockLayer_eval_natAdd {m₁ m₂ n₁ n₂ : ℕ} (W₁₁ : Matrix (Fin n₁) (Fin m₁) ℝ)
    (W₁₂ : Matrix (Fin n₁) (Fin m₂) ℝ) (W₂₁ : Matrix (Fin n₂) (Fin m₁) ℝ)
    (W₂₂ : Matrix (Fin n₂) (Fin m₂) ℝ) (b₁ : Fin n₁ → ℝ) (b₂ : Fin n₂ → ℝ) (x₁ : Fin m₁ → ℝ)
    (x₂ : Fin m₂ → ℝ) (i : Fin n₂) :
    (blockLayer W₁₁ W₁₂ W₂₁ W₂₂ b₁ b₂).eval (Fin.addCases x₁ x₂) (Fin.natAdd n₁ i) =
      (W₂₁.mulVec x₁ i + W₂₂.mulVec x₂ i) + b₂ i := by
  rw [AffineLayer.eval_apply]; simp only [blockLayer, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, addCases_natAdd]

private lemma blockLayer_nnz_eq {m₁ m₂ n₁ n₂ : ℕ} (W₁₁ : Matrix (Fin n₁) (Fin m₁) ℝ)
    (W₁₂ : Matrix (Fin n₁) (Fin m₂) ℝ) (W₂₂ : Matrix (Fin n₂) (Fin m₂) ℝ) (b₂ : Fin n₂ → ℝ) :
    (blockLayer W₁₁ W₁₂ 0 W₂₂ 0 b₂).nnz =
      matNnz W₁₁ + matNnz W₁₂ + matNnz W₂₂ + ∑ i : Fin n₂, nzInd (b₂ i) := by
  rw [AffineLayer.nnz_eq_sum]
  simp only [blockLayer, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left, addCases_natAdd,
    Matrix.zero_apply, Pi.zero_apply, nzInd_zero, Finset.sum_const_zero, zero_add]
  simp only [matNnz, Finset.sum_add_distrib]

private lemma blockLayer_inPrecision {m₁ m₂ n₁ n₂ : ℕ} {δ M : ℝ}
    {W₁₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {W₁₂ : Matrix (Fin n₁) (Fin m₂) ℝ}
    {W₂₁ : Matrix (Fin n₂) (Fin m₁) ℝ} {W₂₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    {b₁ : Fin n₁ → ℝ} {b₂ : Fin n₂ → ℝ} (h11 : ∀ i j, InPrecScalar δ M (W₁₁ i j))
    (h12 : ∀ i j, InPrecScalar δ M (W₁₂ i j)) (h21 : ∀ i j, InPrecScalar δ M (W₂₁ i j))
    (h22 : ∀ i j, InPrecScalar δ M (W₂₂ i j)) (hb1 : ∀ i, InPrecScalar δ M (b₁ i))
    (hb2 : ∀ i, InPrecScalar δ M (b₂ i)) :
    (blockLayer W₁₁ W₁₂ W₂₁ W₂₂ b₁ b₂).InPrecision δ M := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [blockLayer, Matrix.of_apply, Fin.addCases_left, addCases_natAdd]
    · exact h11 _ _
    · exact h12 _ _
    · exact h21 _ _
    · exact h22 _ _
  · induction i using Fin.addCases <;>
      simp only [blockLayer, Fin.addCases_left, addCases_natAdd] <;>
        first | exact hb1 _ | exact hb2 _

/-- Column-activity indicator for padding a single-layer chain to depth `2`. -/
noncomputable def activeColInd {n : ℕ} (L : AffineLayer n n) (j : Fin n) : ℝ :=
  @ite ℝ (∃ r : Fin n, L.weight r j ≠ 0) (Classical.propDecidable _) 1 0

/-- First layer of the depth-2 padding of a single-layer chain. -/
noncomputable def padSingleLayer₁ {n : ℕ} (L : AffineLayer n n) : AffineLayer n (n + n) where
  weight := Matrix.of (Fin.addCases (fun i j ↦ if i = j then activeColInd L j else 0)
    (fun i j ↦ if i = j then -activeColInd L j else 0))
  bias := 0

/-- Second layer of the depth-2 padding of a single-layer chain. -/
def padSingleLayer₂ {n : ℕ} (L : AffineLayer n n) : AffineLayer (n + n) n where
  weight := Matrix.of fun i ↦ Fin.addCases (fun j ↦ L.weight i j) (fun j ↦ -L.weight i j)
  bias := 0

/-- Depth-2 zero-bias ternary chain realizing `L.eval` with `nnz ≤ 4 * L.nnz`. -/
noncomputable def padSingle {n : ℕ} (L : AffineLayer n n) : ANNChain n n :=
  ANNChain.cons (padSingleLayer₁ L) (ANNChain.single (padSingleLayer₂ L))

private lemma padSingle_inPrecision {n : ℕ} (L : AffineLayer n n) (hL : L.InPrecision 1 1) :
    (padSingle L).InPrecision 1 1 := by
  rcases (AffineLayer.inPrecision_iff L 1 1).mp hL with ⟨hw, _⟩
  have hact : ∀ j, InPrecScalar 1 1 (activeColInd L j) := fun j ↦ by
    unfold activeColInd; split_ifs
    · exact inPrecScalar_self zero_lt_one le_rfl
    · exact inPrecScalar_zero 1 zero_le_one
  refine ⟨⟨fun i j ↦ ?_, fun _ ↦ inPrecScalar_zero 1 zero_le_one⟩,
    ⟨fun i j ↦ ?_, fun _ ↦ inPrecScalar_zero 1 zero_le_one⟩⟩
  · induction i using Fin.addCases <;> simp only [padSingleLayer₁, Matrix.of_apply,
      Fin.addCases_left, addCases_natAdd] <;> split_ifs <;>
      first | exact hact j | exact inPrecScalar_neg (hact j) | exact inPrecScalar_zero 1 zero_le_one
  · induction j using Fin.addCases <;> simp only [padSingleLayer₂, Matrix.of_apply,
      Fin.addCases_left, addCases_natAdd] <;> first | exact hw i _ | exact inPrecScalar_neg (hw i _)

private lemma padSingle_nnz_le {n : ℕ} (L : AffineLayer n n) : (padSingle L).nnz ≤ 4 * L.nnz := by
  rw [padSingle, ANNChain.nnz_cons, ANNChain.nnz_single]
  have hw : (∑ i : Fin n, ∑ j : Fin n, nzInd (L.weight i j)) ≤ L.nnz := by
    rw [AffineLayer.nnz_eq_sum]; exact Nat.le_add_right _ _
  have hact : (∑ j : Fin n, nzInd (activeColInd L j)) ≤ L.nnz := by
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_comm.trans_le hw)
    by_cases hj : ∃ r : Fin n, L.weight r j ≠ 0
    · rcases hj with ⟨r, hr⟩
      have hact1 : activeColInd L j = 1 := by unfold activeColInd; exact ite_eq_left ⟨r, hr⟩
      have h1 : nzInd (L.weight r j) = 1 := by simp [nzInd, hr]
      have hle := Finset.single_le_sum (f := fun x : Fin n ↦ nzInd (L.weight x j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      have hnz1 : nzInd 1 = 1 := by simp [nzInd]
      rw [h1] at hle; rw [hact1, hnz1]; exact hle
    · have hact0 : activeColInd L j = 0 := by unfold activeColInd; exact ite_eq_right hj
      simp [hact0]
  have hcol : ∀ f : Fin n → ℝ,
      (∑ i : Fin n, ∑ j : Fin n, nzInd (if i = j then f j else 0)) ≤ ∑ j : Fin n, nzInd (f j) :=
    fun f ↦ by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun j _ ↦ (Finset.sum_eq_single j
      (fun i _ hi ↦ by simp [hi]) (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans_le (by simp)
  have h1 : (padSingleLayer₁ L).nnz ≤ 2 * L.nnz := by
    rw [AffineLayer.nnz_eq_sum]; simp only [padSingleLayer₁, Pi.zero_apply, nzInd_zero,
      Finset.sum_const_zero, add_zero, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left,
      addCases_natAdd]
    have ha := hcol (activeColInd L)
    have hb : (∑ i : Fin n, ∑ j : Fin n, nzInd (if i = j then -activeColInd L j else 0)) ≤
        ∑ j : Fin n, nzInd (activeColInd L j) := (hcol _).trans_eq (by simp)
    omega
  have h2 : (padSingleLayer₂ L).nnz ≤ 2 * L.nnz := by
    rw [AffineLayer.nnz_eq_sum]; simp only [padSingleLayer₂, Pi.zero_apply, nzInd_zero,
      Finset.sum_const_zero, add_zero, Matrix.of_apply, Fin.sum_univ_add, Finset.sum_add_distrib,
      Fin.addCases_left, addCases_natAdd, nzInd_neg]; omega
  omega

private lemma padSingle_realize_relu {n : ℕ} {L : AffineLayer n n} (hL : L.ZeroBias)
    (x : Fin n → ℝ) : (padSingle L).realize relu x = L.eval x := by
  ext i; rw [padSingle, ANNChain.realize_cons, ANNChain.realize_single]
  simp only [padSingleLayer₁, padSingleLayer₂, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Pi.zero_apply, add_zero, hL i, Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left,
    addCases_natAdd, multidimAct_apply]
  have hrow1 : ∀ j : Fin n, (∑ k : Fin n, (if j = k then activeColInd L k else 0) * x k) =
      activeColInd L j * x j := fun j ↦ (Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans (by simp)
  have hrow2 : ∀ j : Fin n, (∑ k : Fin n, (if j = k then -activeColInd L k else 0) * x k) =
      -activeColInd L j * x j := fun j ↦ (Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm])
      (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans (by simp)
  simp_rw [hrow1, hrow2, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : L.weight i j = 0
  · simp [hij]
  · have hact : activeColInd L j = 1 := by unfold activeColInd; exact ite_eq_left ⟨i, hij⟩
    rw [hact, one_mul, neg_mul, ← sub_eq_add_neg, ← mul_sub, neg_one_mul, relu_sub_relu_neg]

/-- Pad any `ANNChain n n` to depth `max c.length 2` while preserving ReLU realization. -/
noncomputable def padToTwo {n : ℕ} : ANNChain n n → ANNChain n n
  | ANNChain.single L => padSingle L
  | ANNChain.cons head tail => ANNChain.cons head tail

private lemma padToTwo_length {n : ℕ} (c : ANNChain n n) :
    (padToTwo c).length = max c.length 2 := by
  cases c with
  | single _ => simp [padToTwo, padSingle]
  | cons head tail =>
    have h1 := tail.one_le_length; simp only [padToTwo, ANNChain.length_cons]; omega

private lemma padToTwo_zeroBias {n : ℕ} {c : ANNChain n n} (hc : c.ZeroBias) :
    (padToTwo c).ZeroBias := by
  cases c with | single _ => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ | cons _ _ => exact hc

private lemma padToTwo_inPrecision {n : ℕ} {c : ANNChain n n} (hc : c.InPrecision 1 1) :
    (padToTwo c).InPrecision 1 1 := by
  cases c with | single L => exact padSingle_inPrecision L hc | cons _ _ => exact hc

private lemma padToTwo_nnz_le {n : ℕ} (c : ANNChain n n) :
    (padToTwo c).nnz ≤ if c.length = 1 then 4 * c.nnz else c.nnz := by
  cases c with
  | single L => simpa [padToTwo] using padSingle_nnz_le L
  | cons head tail =>
    have h1 := tail.one_le_length; have hne : (ANNChain.cons head tail).length ≠ 1 := by simp; omega
    have hlhs : (padToTwo (ANNChain.cons head tail)).nnz = (ANNChain.cons head tail).nnz := rfl
    rw [hlhs, ite_eq_right hne]

private lemma padToTwo_realize_relu {n : ℕ} {c : ANNChain n n} (hc : c.ZeroBias)
    (x : Fin n → ℝ) : (padToTwo c).realize relu x = c.realize relu x := by
  cases c with | single _ => exact padSingle_realize_relu hc x | cons _ _ => rfl

/-- First augmented layer mapping `(x, z) ∈ ℝ^{n+1}` to scaled hidden activations plus `K`
pairs of clock neurons `relu(δ - δ * z)` and `relu(δ * z)`. -/
noncomputable def firstLayer {n m : ℕ} (L : AffineLayer n m) (δ : ℝ) (K : ℕ) :
    AffineLayer (n + 1) (m + (K + K)) :=
  blockLayer (δ • L.weight) 0 0 (Matrix.of (Fin.addCases (fun _ _ ↦ -δ) (fun _ _ ↦ δ)))
    0 (Fin.addCases (fun _ ↦ δ) (fun _ ↦ 0))

/-- Hidden augmented layer fanning the two clock channels out into `K` copies each. -/
noncomputable def penultLayer {m m' : ℕ} (L : AffineLayer m m') (δ : ℝ) (K : ℕ) :
    AffineLayer (m + 2) (m' + (K + K)) := blockLayer (δ • L.weight) 0 0
    (Matrix.of (Fin.addCases (fun (_ : Fin K) (j : Fin 2) ↦ if j.val = 0 then δ else 0)
      (fun (_ : Fin K) (j : Fin 2) ↦ if j.val = 1 then δ else 0))) 0 0

/-- Output augmented layer injecting `initBias` at `t = 1` and summing all `2 * K` clock copies. -/
noncomputable def lastLayer {m n : ℕ} (L : AffineLayer m n)
    (initBias : Fin n → ℤ) (δ : ℝ) (K : ℕ) : AffineLayer (m + (K + K)) (n + 1) :=
  blockLayer (δ • L.weight) (Matrix.of fun i ↦ Fin.addCases
      (fun r : Fin K ↦ if r.val = 0 then (initBias i : ℝ) * δ else 0) (fun _ : Fin K ↦ 0))
    0 (Matrix.of fun _ _ ↦ δ) 0 0

/-- Recursive augmentation of layers `2 .. L` for chains of length `≥ 2`. -/
noncomputable def augmentTailMid {n : ℕ} (initBias : Fin n → ℤ) (δ : ℝ) (K : ℕ) :
    {m : ℕ} → ANNChain m n → ANNChain (m + 2) (n + 1)
  | _, ANNChain.single L => ANNChain.single (blockLayer (δ • L.weight) 0 0 0 0 0)
  | _, ANNChain.cons head (ANNChain.single L_last) =>
    ANNChain.cons (penultLayer head δ K) (ANNChain.single (lastLayer L_last initBias δ K))
  | _, ANNChain.cons head (ANNChain.cons head' tail') =>
    ANNChain.cons (penultLayer head δ 1) (augmentTailMid initBias δ K (ANNChain.cons head' tail'))

/-- Full clock-and-initialization augmentation of a chain `c : ANNChain n n` of length `≥ 2`. -/
noncomputable def augChain {n : ℕ} (initBias : Fin n → ℤ) (δ : ℝ) (K : ℕ) :
    ANNChain n n → ANNChain (n + 1) (n + 1)
  | ANNChain.single L => ANNChain.single (blockLayer (δ • L.weight) 0 0 0 0 0)
  | ANNChain.cons head (ANNChain.single L_last) =>
    ANNChain.cons (firstLayer head δ K) (ANNChain.single (lastLayer L_last initBias δ K))
  | ANNChain.cons head (ANNChain.cons head' tail') =>
    ANNChain.cons (firstLayer head δ 1) (augmentTailMid initBias δ K (ANNChain.cons head' tail'))

private lemma augmentTailMid_length {n : ℕ} (initBias : Fin n → ℤ) (δ : ℝ) (K : ℕ) :
    ∀ {m : ℕ} (t : ANNChain m n), 2 ≤ t.length → (augmentTailMid initBias δ K t).length = t.length
  | _, ANNChain.single _, ht => by simp at ht
  | _, ANNChain.cons _ (ANNChain.single _), _ => rfl
  | _, ANNChain.cons _ (ANNChain.cons head' tail'), _ => by
    have h1 := tail'.one_le_length
    have ih := augmentTailMid_length initBias δ K (ANNChain.cons head' tail') (by simp; omega)
    simp [augmentTailMid, ih]

private lemma augChain_length {n : ℕ} (initBias : Fin n → ℤ) (δ : ℝ) (K : ℕ)
    (c : ANNChain n n) (hc : 2 ≤ c.length) : (augChain initBias δ K c).length = c.length := by
  cases c with
  | single _ => simp at hc
  | cons _ tail =>
    cases tail with
    | single _ => rfl
    | cons head' tail' =>
      have h1 := tail'.one_le_length
      have ih := augmentTailMid_length initBias δ K (ANNChain.cons head' tail') (by simp; omega)
      simp [augChain, ih]

private lemma firstLayer_inPrecision {n m : ℕ} {L : AffineLayer n m} {δ M : ℝ} (K : ℕ)
    (hδ : 0 < δ) (hM : δ ≤ M) (hL : L.InPrecision 1 1) : (firstLayer L δ K).InPrecision δ M :=
  have hM0 : 0 ≤ M := hδ.le.trans hM
  blockLayer_inPrecision (scaleMat_inPrec hδ hM hL) (fun _ _ ↦ inPrecScalar_zero δ hM0)
    (fun _ _ ↦ inPrecScalar_zero δ hM0)
    (fun i _ ↦ by induction i using Fin.addCases <;> simp only [Matrix.of_apply,
      Fin.addCases_left, addCases_natAdd] <;>
      first | exact inPrecScalar_neg (inPrecScalar_self hδ hM) | exact inPrecScalar_self hδ hM)
    (fun _ ↦ inPrecScalar_zero δ hM0)
    (fun i ↦ by induction i using Fin.addCases <;> simp only [Fin.addCases_left,
      addCases_natAdd] <;> first | exact inPrecScalar_self hδ hM | exact inPrecScalar_zero δ hM0)

private lemma penultLayer_inPrecision {m m' : ℕ} {L : AffineLayer m m'} {δ M : ℝ} (K : ℕ)
    (hδ : 0 < δ) (hM : δ ≤ M) (hL : L.InPrecision 1 1) : (penultLayer L δ K).InPrecision δ M :=
  have hM0 : 0 ≤ M := hδ.le.trans hM
  blockLayer_inPrecision (scaleMat_inPrec hδ hM hL) (fun _ _ ↦ inPrecScalar_zero δ hM0)
    (fun _ _ ↦ inPrecScalar_zero δ hM0)
    (fun i j ↦ by induction i using Fin.addCases <;> simp only [Matrix.of_apply,
      Fin.addCases_left, addCases_natAdd] <;> exact inPrecScalar_ite_self hδ hM _)
    (fun _ ↦ inPrecScalar_zero δ hM0) (fun _ ↦ inPrecScalar_zero δ hM0)

private lemma lastLayer_inPrecision {m n : ℕ} {L : AffineLayer m n} {initBias : Fin n → ℤ}
    {δ M : ℝ} (K : ℕ) (hδ : 0 < δ) (hM : δ ≤ M) (hL : L.InPrecision 1 1)
    (hb : ∀ i, |initBias i| ≤ 1) : (lastLayer L initBias δ K).InPrecision δ M := by
  have hM0 : 0 ≤ M := hδ.le.trans hM
  refine blockLayer_inPrecision (scaleMat_inPrec hδ hM hL) (fun i j ↦ ?_)
    (fun _ _ ↦ inPrecScalar_zero δ hM0) (fun _ _ ↦ inPrecScalar_self hδ hM)
    (fun _ ↦ inPrecScalar_zero δ hM0) (fun _ ↦ inPrecScalar_zero δ hM0)
  induction j using Fin.addCases <;> simp only [Matrix.of_apply, Fin.addCases_left, addCases_natAdd]
  · split_ifs
    · exact inPrecScalar_int_mul hδ hM (hb i)
    · exact inPrecScalar_zero δ hM0
  · exact inPrecScalar_zero δ hM0

private lemma augmentTailMid_inPrecision {n : ℕ} (initBias : Fin n → ℤ) {δ M : ℝ} (K : ℕ)
    (hδ : 0 < δ) (hM : δ ≤ M) (hb : ∀ i, |initBias i| ≤ 1) :
    ∀ {m : ℕ} (t : ANNChain m n), 2 ≤ t.length → t.InPrecision 1 1 →
      (augmentTailMid initBias δ K t).InPrecision δ M
  | _, ANNChain.single _, ht, _ => by simp at ht
  | _, ANNChain.cons _ (ANNChain.single _), _, hc =>
    ⟨penultLayer_inPrecision K hδ hM hc.1, lastLayer_inPrecision K hδ hM hc.2 hb⟩
  | _, ANNChain.cons _ (ANNChain.cons head' tail'), _, hc =>
    have h1 := tail'.one_le_length
    ⟨penultLayer_inPrecision 1 hδ hM hc.1, augmentTailMid_inPrecision initBias K hδ hM hb
      (ANNChain.cons head' tail') (by simp; omega) hc.2⟩

private lemma augChain_inPrecision {n : ℕ} (initBias : Fin n → ℤ) {δ M : ℝ} (K : ℕ)
    (hδ : 0 < δ) (hM : δ ≤ M) (hb : ∀ i, |initBias i| ≤ 1)
    (c : ANNChain n n) (hlen : 2 ≤ c.length) (hc : c.InPrecision 1 1) :
    (augChain initBias δ K c).InPrecision δ M := by
  cases c with
  | single _ => simp at hlen
  | cons _ tail =>
    cases tail with
    | single _ => exact ⟨firstLayer_inPrecision K hδ hM hc.1, lastLayer_inPrecision K hδ hM hc.2 hb⟩
    | cons head' tail' =>
      have h1 := tail'.one_le_length
      exact ⟨firstLayer_inPrecision 1 hδ hM hc.1, augmentTailMid_inPrecision initBias K hδ hM hb
        (ANNChain.cons head' tail') (by simp; omega) hc.2⟩

private lemma firstLayer_nnz_le {n m : ℕ} {L : AffineLayer n m} (hL : L.ZeroBias)
    (δ : ℝ) (K : ℕ) : (firstLayer L δ K).nnz ≤ L.nnz + 4 * K := by
  rw [firstLayer, blockLayer_nnz_eq, matNnz_zero, add_zero]
  have h11 := matNnz_smul_le_of_zeroBias hL δ
  have h22 : matNnz (Matrix.of (Fin.addCases (fun (_ : Fin K) (_ : Fin 1) ↦ -δ)
      (fun (_ : Fin K) (_ : Fin 1) ↦ δ))) ≤ 2 * K := (matNnz_le_mul _).trans_eq (by omega)
  have hb2 : (∑ i : Fin (K + K), nzInd (Fin.addCases (fun _ : Fin K ↦ δ)
      (fun _ : Fin K ↦ (0 : ℝ)) i)) ≤ 2 * K :=
    (Finset.sum_le_sum fun _ _ ↦ nzInd_le_one _).trans_eq (by simp; omega)
  omega

private lemma penultLayer_nnz_le {m m' : ℕ} {L : AffineLayer m m'} (hL : L.ZeroBias)
    (δ : ℝ) (K : ℕ) : (penultLayer L δ K).nnz ≤ L.nnz + 4 * K := by
  rw [penultLayer, blockLayer_nnz_eq]
  simp only [Pi.zero_apply, nzInd_zero, Finset.sum_const_zero, add_zero, matNnz_zero]
  have h11 := matNnz_smul_le_of_zeroBias hL δ
  have h22 : matNnz (Matrix.of (Fin.addCases
      (fun (_ : Fin K) (j : Fin 2) ↦ if j.val = 0 then δ else 0)
      (fun (_ : Fin K) (j : Fin 2) ↦ if j.val = 1 then δ else 0))) ≤ 4 * K :=
    (matNnz_le_mul _).trans_eq (by omega)
  omega

private lemma lastLayer_nnz_le {m n : ℕ} {L : AffineLayer m n} (hL : L.ZeroBias)
    (initBias : Fin n → ℤ) (δ : ℝ) (K : ℕ) :
    (lastLayer L initBias δ K).nnz ≤ L.nnz + initNnz initBias + 2 * K := by
  rw [lastLayer, blockLayer_nnz_eq]
  simp only [Pi.zero_apply, nzInd_zero, Finset.sum_const_zero, add_zero]
  have h11 := matNnz_smul_le_of_zeroBias hL δ
  have h12 : matNnz (Matrix.of fun i ↦ Fin.addCases
      (fun r : Fin K ↦ if r.val = 0 then (initBias i : ℝ) * δ else 0)
      (fun _ : Fin K ↦ 0)) ≤ initNnz initBias := by
    rw [matNnz, initNnz_def, Finset.card_filter]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Matrix.of_apply, Fin.sum_univ_add, Fin.addCases_left, addCases_natAdd,
      nzInd_zero, Finset.sum_const_zero, add_zero]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · have hsum : (∑ r : Fin K, nzInd (if r.val = 0 then (initBias i : ℝ) * δ else 0)) =
          nzInd ((initBias i : ℝ) * δ) := (Finset.sum_eq_single (⟨0, hK⟩ : Fin K) (fun r _ hr ↦ by
          have hr0 : r.val ≠ 0 := fun h0 ↦ hr (Fin.ext h0); simp [hr0])
          (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans (by simp)
      rw [hsum]
      by_cases hbi : initBias i = 0
      · simp [hbi]
      · have hle := nzInd_le_one ((initBias i : ℝ) * δ); simpa [hbi] using hle
  have h22 : matNnz (Matrix.of fun (_ : Fin 1) (_ : Fin (K + K)) ↦ δ) ≤ 2 * K :=
    (matNnz_le_mul _).trans_eq (by omega)
  omega

private lemma augmentTailMid_nnz_le {n : ℕ} (initBias : Fin n → ℤ) (δ : ℝ) (K : ℕ) :
    ∀ {m : ℕ} (t : ANNChain m n), 2 ≤ t.length → t.ZeroBias →
      (augmentTailMid initBias δ K t).nnz ≤ t.nnz + initNnz initBias + 6 * K + 4 * (t.length - 2)
  | _, ANNChain.single _, ht, _ => by simp at ht
  | _, ANNChain.cons head (ANNChain.single L_last), _, hc => by
    rw [augmentTailMid, ANNChain.nnz_cons, ANNChain.nnz_single, ANNChain.nnz_cons,
      ANNChain.nnz_single]
    have hp := penultLayer_nnz_le hc.1 δ K; have hlast := lastLayer_nnz_le hc.2 initBias δ K
    have hsub : (ANNChain.cons head (ANNChain.single L_last)).length - 2 = 0 := rfl
    rw [hsub]; omega
  | _, ANNChain.cons head (ANNChain.cons head' tail'), _, hc => by
    have h1 := tail'.one_le_length
    have ih := augmentTailMid_nnz_le initBias δ K (ANNChain.cons head' tail') (by simp; omega) hc.2
    rw [augmentTailMid, ANNChain.nnz_cons, ANNChain.nnz_cons]
    have hm := penultLayer_nnz_le hc.1 δ 1
    have hsub : (ANNChain.cons head (ANNChain.cons head' tail')).length - 2 =
        (ANNChain.cons head' tail').length - 2 + 1 := by simp; omega
    rw [hsub]; omega

private lemma augChain_nnz_le {n : ℕ} (initBias : Fin n → ℤ) (δ : ℝ) (K : ℕ)
    (c : ANNChain n n) (hlen : 2 ≤ c.length) (hc : c.ZeroBias) :
    (augChain initBias δ K c).nnz ≤ c.nnz + initNnz initBias + 6 * K + 4 * c.length := by
  cases c with
  | single _ => simp at hlen
  | cons head tail =>
    cases tail with
    | single L_last =>
      rw [augChain, ANNChain.nnz_cons, ANNChain.nnz_single, ANNChain.nnz_cons, ANNChain.nnz_single]
      have hf := firstLayer_nnz_le hc.1 δ K; have hl := lastLayer_nnz_le hc.2 initBias δ K
      simp only [ANNChain.length_cons, ANNChain.length_single]; omega
    | cons head' tail' =>
      have h1 := tail'.one_le_length
      have ih := augmentTailMid_nnz_le initBias δ K (ANNChain.cons head' tail')
        (by simp; omega) hc.2
      rw [augChain, ANNChain.nnz_cons, ANNChain.nnz_cons]; have hf := firstLayer_nnz_le hc.1 δ 1
      simp only [ANNChain.length_cons] at ih ⊢; omega

private def repClockVec (K : ℕ) (h g : ℝ) : Fin (K + K) → ℝ :=
  Fin.addCases (fun _ : Fin K ↦ h) (fun _ : Fin K ↦ g)

private def stateClockVec {n : ℕ} (x : Fin n → ℝ) (z : ℝ) : Fin (n + 1) → ℝ :=
  Fin.addCases x (fun _ : Fin 1 ↦ z)

private lemma stateClockVec_eq_self {n : ℕ} (v : Fin (n + 1) → ℝ) :
    v = stateClockVec (fun i : Fin n ↦ v (Fin.castAdd 1 i)) (v (Fin.natAdd n ⟨0, by decide⟩)) := by
  ext k; induction k using Fin.addCases with
  | left i => simp only [stateClockVec, Fin.addCases_left]
  | right j => fin_cases j; simp only [stateClockVec, addCases_natAdd]

private lemma smul_mulVec_smul {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (δ r : ℝ) (x : Fin m → ℝ) (i : Fin n) : (δ • W).mulVec (r • x) i = (δ * r) * W.mulVec x i := by
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul]; simp [mul_assoc]

private lemma multidimAct_smul_mulVec {m n : ℕ} {L : AffineLayer m n} (hL : L.ZeroBias)
    {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r) (x : Fin m → ℝ) :
    multidimAct relu (fun i ↦ (δ • L.weight).mulVec (r • x) i) =
      (δ * r) • multidimAct relu (L.eval x) := by
  ext i
  simp [AffineLayer.eval_apply, smul_mulVec_smul, hL i, relu_mul_of_nonneg (mul_nonneg hδ hr)]

private lemma depth2_scale_eval {m k n : ℕ} {L₁ : AffineLayer m k} {L₂ : AffineLayer k n}
    (h₁ : L₁.ZeroBias) (h₂ : L₂.ZeroBias) {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (x : Fin m → ℝ) (i : Fin n) :
    δ * L₂.eval (multidimAct relu (fun j ↦ (δ • L₁.weight).mulVec (r • x) j)) i =
      δ ^ 2 * r * (ANNChain.cons L₁ (ANNChain.single L₂)).realize relu x i := by
  rw [multidimAct_smul_mulVec h₁ hδ hr, L₂.eval_smul_of_zeroBias h₂]
  simp [ANNChain.realize_cons, ANNChain.realize_single]; ring

private lemma firstLayer_eval_mid {n m : ℕ} (L : AffineLayer n m) (δ : ℝ) (K : ℕ)
    (u : Fin n → ℝ) (z : ℝ) :
    multidimAct relu ((firstLayer L δ K).eval (stateClockVec u z)) = Fin.addCases
      (multidimAct relu (fun i ↦ (δ • L.weight).mulVec u i))
      (repClockVec K (relu (δ - δ * z)) (relu (δ * z))) := by
  ext idx; rw [multidimAct_apply, firstLayer]; unfold stateClockVec
  induction idx using Fin.addCases with
  | left i => rw [blockLayer_eval_castAdd]; simp
  | right q =>
    rw [blockLayer_eval_natAdd]; induction q using Fin.addCases with
    | left _ =>
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.mulVec,
        dotProduct, Matrix.of_apply, Fin.addCases_left, addCases_natAdd, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      unfold repClockVec; rw [Fin.addCases_left, sub_eq_add_neg, neg_mul, add_comm]
    | right _ =>
      simp only [repClockVec, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        Matrix.mulVec, dotProduct, Matrix.of_apply, addCases_natAdd, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, add_zero]

private lemma penultLayer_eval_mid {m m' : ℕ} (L : AffineLayer m m') (K : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (u : Fin m → ℝ) (h g : ℝ) (hh : 0 ≤ h) (hg : 0 ≤ g) :
    multidimAct relu ((penultLayer L δ K).eval (Fin.addCases u (repClockVec 1 h g))) =
      Fin.addCases (multidimAct relu (fun i ↦ (δ • L.weight).mulVec u i))
        (repClockVec K (δ * h) (δ * g)) := by
  have h01 : ∀ q' : Fin 2, repClockVec 1 h g q' = if q'.val = 0 then h else g :=
    fun q' ↦ by fin_cases q' <;> rfl
  ext idx; rw [multidimAct_apply, penultLayer]; induction idx using Fin.addCases with
  | left i => rw [blockLayer_eval_castAdd]; simp
  | right q =>
    rw [blockLayer_eval_natAdd]; simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, add_zero]
    induction q using Fin.addCases with
    | left _ =>
      simp only [Fin.addCases_left, addCases_natAdd]; rw [Fin.sum_univ_two, h01 0, h01 1]
      have h00 : ((0 : Fin 2) : ℕ) = 0 := rfl
      have h10 : ((1 : Fin 2) : ℕ) ≠ 0 := by decide
      rw [h00, ite_eq_left rfl, ite_eq_right h10, zero_mul, add_zero]
      unfold repClockVec; rw [Fin.addCases_left]; exact relu_eq_self_of_nonneg (mul_nonneg hδ hh)
    | right _ =>
      simp only [addCases_natAdd]; rw [Fin.sum_univ_two, h01 0, h01 1]
      have h01' : ((0 : Fin 2) : ℕ) ≠ 1 := by decide
      have h11 : ((1 : Fin 2) : ℕ) = 1 := rfl
      rw [ite_eq_right h01', h11, ite_eq_left rfl, zero_mul, zero_add]
      unfold repClockVec; rw [addCases_natAdd]; exact relu_eq_self_of_nonneg (mul_nonneg hδ hg)

private lemma lastLayer_eval_stateClock {m n : ℕ} {L : AffineLayer m n} (hL : L.ZeroBias)
    (initBias : Fin n → ℤ) {δ : ℝ} {K : ℕ} (hK : 0 < K) (u : Fin m → ℝ) (h g : ℝ) :
    (lastLayer L initBias δ K).eval (Fin.addCases u (repClockVec K h g)) = stateClockVec
      (fun i : Fin n ↦ δ * L.eval u i + (initBias i : ℝ) * δ * h) ((K : ℝ) * δ * (h + g)) := by
  ext idx; induction idx using Fin.addCases with
  | left i =>
    rw [lastLayer, blockLayer_eval_castAdd]; unfold stateClockVec
    rw [Fin.addCases_left]; simp only [Pi.zero_apply, add_zero]
    have htop : (δ • L.weight).mulVec u i = δ * L.eval u i := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, AffineLayer.eval_apply, hL i, add_zero]
    have hcol : (Matrix.of fun r_i ↦ Fin.addCases
        (fun r : Fin K ↦ if r.val = 0 then (initBias r_i : ℝ) * δ else 0)
        (fun _ : Fin K ↦ 0)).mulVec (repClockVec K h g) i = (initBias i : ℝ) * δ * h := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, repClockVec, Fin.sum_univ_add,
        Fin.addCases_left, addCases_natAdd, zero_mul, Finset.sum_const_zero, add_zero]
      exact (Finset.sum_eq_single (⟨0, hK⟩ : Fin K) (fun r _ hr ↦ by
        have hr0 : r.val ≠ 0 := fun h0 ↦ hr (Fin.ext h0); simp [hr0])
        (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans (by simp)
    rw [htop, hcol]
  | right j =>
    fin_cases j; rw [lastLayer, blockLayer_eval_natAdd]
    simp only [stateClockVec, addCases_natAdd, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
      Matrix.of_apply, repClockVec, Fin.sum_univ_add, Fin.addCases_left, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private lemma augmentTailMid_realize_relu {n : ℕ} (initBias : Fin n → ℤ) {δ : ℝ} {K : ℕ}
    (hδ : 0 ≤ δ) (hK : 0 < K) : ∀ {m : ℕ} (t : ANNChain m n), 2 ≤ t.length → t.ZeroBias →
      ∀ (r : ℝ), 0 ≤ r → ∀ (u : Fin m → ℝ) (h g : ℝ), 0 ≤ h → 0 ≤ g →
        (augmentTailMid initBias δ K t).realize relu (Fin.addCases (r • u) (repClockVec 1 h g)) =
          stateClockVec (fun i : Fin n ↦
              δ ^ t.length * r * t.realize relu u i + (initBias i : ℝ) * δ ^ t.length * h)
            ((K : ℝ) * δ ^ t.length * (h + g))
  | _, ANNChain.single _, ht, _ => by simp at ht
  | _, ANNChain.cons head (ANNChain.single L_last), _, hc => by
    intro r hr u h g hh hg; rcases hc with ⟨hhead, hlast⟩
    rw [augmentTailMid, ANNChain.realize_cons, ANNChain.realize_single,
      penultLayer_eval_mid head K hδ (r • u) h g hh hg, lastLayer_eval_stateClock hlast initBias hK]
    simp only [depth2_scale_eval hhead hlast hδ hr, ANNChain.length_cons, ANNChain.length_single]
    congr 1
    · ext i; ring
    · ring
  | _, ANNChain.cons head (ANNChain.cons head' tail'), _, hc => by
    intro r hr u h g hh hg; rcases hc with ⟨hhead, htail⟩; have h1 := tail'.one_le_length
    rw [augmentTailMid, ANNChain.realize_cons, penultLayer_eval_mid head 1 hδ (r • u) h g hh hg,
      multidimAct_smul_mulVec hhead hδ hr, augmentTailMid_realize_relu initBias hδ hK
        (ANNChain.cons head' tail') (by simp; omega) htail (δ * r) (mul_nonneg hδ hr)
        (multidimAct relu (head.eval u)) (δ * h) (δ * g) (mul_nonneg hδ hh) (mul_nonneg hδ hg)]
    simp only [ANNChain.length_cons, ANNChain.realize_cons]; congr 1
    · ext i; ring
    · ring

private lemma augChain_realize_relu {n : ℕ} (initBias : Fin n → ℤ) {δ : ℝ} {K : ℕ}
    (hδ : 0 ≤ δ) (hK : 0 < K) (c : ANNChain n n) (hlen : 2 ≤ c.length) (hc : c.ZeroBias)
    {r : ℝ} (hr : 0 ≤ r) (x : Fin n → ℝ) (z : ℝ) :
    (augChain initBias δ K c).realize relu (stateClockVec (r • x) z) = stateClockVec
      (fun i : Fin n ↦ δ ^ c.length * r * c.realize relu x i +
        (initBias i : ℝ) * δ ^ (c.length - 1) * relu (δ - δ * z))
      ((K : ℝ) * δ ^ (c.length - 1) * (relu (δ - δ * z) + relu (δ * z))) := by
  cases c with
  | single _ => simp at hlen
  | cons head tail =>
    rcases hc with ⟨hhead, htail⟩
    cases tail with
    | single L_last =>
      rw [augChain, ANNChain.realize_cons, ANNChain.realize_single, firstLayer_eval_mid,
        lastLayer_eval_stateClock htail initBias hK]
      simp only [depth2_scale_eval hhead htail hδ hr, ANNChain.length_cons, ANNChain.length_single,
        Nat.add_sub_cancel, pow_one]
    | cons head' tail' =>
      have h1 := tail'.one_le_length
      rw [augChain, ANNChain.realize_cons, firstLayer_eval_mid,
        multidimAct_smul_mulVec hhead hδ hr, augmentTailMid_realize_relu initBias hδ hK
          (ANNChain.cons head' tail') (by simp; omega) htail (δ * r) (mul_nonneg hδ hr)
          (multidimAct relu (head.eval x)) (relu (δ - δ * z)) (relu (δ * z))
          (relu_nonneg _) (relu_nonneg _)]
      simp only [ANNChain.length_cons, Nat.add_sub_cancel, ANNChain.realize_cons]
      congr 1; ext i; ring

/-- Explicit rescaled `LoopedNet` of depth `max c.length 2` and precision `(δ, M)` simulating
a zero-bias ternary chain `c` initialized at `t = 1` by `initBias`, scaling all state
coordinates at step `t + 1` by `δ ^ (max c.length 2 * (t + 1))`. -/
noncomputable def rescaledLoopedNet {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) (δ : ℝ) : LoopedNet where
  stateDim := n + 1
  three_le_stateDim := by omega
  chain := augChain initBias δ (max (Nat.ceil (1 / δ ^ max c.length 2)) 1) (padToTwo c)

/-- Canonical ternary (`δ = 1`, `M = 1`) `LoopedNet` implementing a zero-bias ternary chain `c`
initialized at `t = 1` by `initBias`. -/
noncomputable def ternaryLoopedNet {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) : LoopedNet := rescaledLoopedNet c hn initBias 1

@[simp, grind =] lemma rescaledLoopedNet_stateDim {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) (δ : ℝ) : (rescaledLoopedNet c hn initBias δ).stateDim = n + 1 := rfl

@[simp, grind =] theorem rescaledLoopedNet_length {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) (δ : ℝ) :
    (rescaledLoopedNet c hn initBias δ).chain.length = max c.length 2 := by
  have hlen : 2 ≤ (padToTwo c).length := by rw [padToTwo_length]; exact le_max_right _ 2
  exact (augChain_length initBias δ _ (padToTwo c) hlen).trans (padToTwo_length c)

/-- Precision guarantee `(δ, M)` for `rescaledLoopedNet` whenever `0 < δ ≤ M`, `c.InPrecision 1 1`,
and `∀ i, |initBias i| ≤ 1`. -/
theorem rescaledLoopedNet_inPrecision {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) {δ M : ℝ} (hδ : 0 < δ) (hM : δ ≤ M)
    (hc : c.InPrecision 1 1) (hb : ∀ i, |initBias i| ≤ 1) :
    (rescaledLoopedNet c hn initBias δ).InPrecision δ M := by
  have hlen : 2 ≤ (padToTwo c).length := by rw [padToTwo_length]; exact le_max_right _ 2
  exact augChain_inPrecision initBias _ hδ hM hb (padToTwo c) hlen (padToTwo_inPrecision hc)

/-- Ternary precision guarantee `(1, 1)` for `ternaryLoopedNet`. -/
theorem ternaryLoopedNet_inPrecision {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) (hc : c.InPrecision 1 1) (hb : ∀ i, |initBias i| ≤ 1) :
    (ternaryLoopedNet c hn initBias).InPrecision 1 1 :=
  rescaledLoopedNet_inPrecision c hn initBias zero_lt_one le_rfl hc hb

/-- Nonzero parameter upper bound for `rescaledLoopedNet` across all chain depths `c.length ≥ 1`. -/
theorem rescaledLoopedNet_nnz_le {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) (δ : ℝ) (hc : c.ZeroBias) : (rescaledLoopedNet c hn initBias δ).nnz ≤
      (if c.length = 1 then 4 * c.nnz else c.nnz) + initNnz initBias +
        rescaledGateNnz δ (max c.length 2) := by
  have hlen2 : 2 ≤ (padToTwo c).length := by rw [padToTwo_length]; exact le_max_right _ 2
  have haug := augChain_nnz_le initBias δ
    (max (Nat.ceil (1 / δ ^ max c.length 2)) 1) (padToTwo c) hlen2 (padToTwo_zeroBias hc)
  have hpad := padToTwo_nnz_le c; rw [padToTwo_length] at haug
  rw [LoopedNet.nnz_def, rescaledGateNnz_def]; dsimp only [rescaledLoopedNet]; omega

/-- Nonzero parameter upper bound `c.nnz + initNnz initBias + rescaledGateNnz δ c.length` for
chains of depth `2 ≤ c.length`. -/
theorem rescaledLoopedNet_nnz_le_of_two_le {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) (δ : ℝ) (hlen : 2 ≤ c.length) (hc : c.ZeroBias) :
    (rescaledLoopedNet c hn initBias δ).nnz ≤
      c.nnz + initNnz initBias + rescaledGateNnz δ c.length := by
  have h1 : c.length ≠ 1 := by omega
  have hmax : max c.length 2 = c.length := max_eq_left hlen
  simpa [h1, hmax] using rescaledLoopedNet_nnz_le c hn initBias δ hc

private lemma rescaledLoopedNet_trajectory_aux {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) {δ : ℝ} (hδ : 0 < δ) (hc : c.ZeroBias) : ∀ t : ℕ,
      (∀ i : Fin n, (rescaledLoopedNet c hn initBias δ).stateAt (t + 1) (Fin.castAdd 1 i) =
          δ ^ (max c.length 2 * (t + 1)) * ternaryRefState c initBias (t + 1) i) ∧
      1 ≤ (rescaledLoopedNet c hn initBias δ).stateAt (t + 1) (Fin.natAdd n ⟨0, by decide⟩) := by
  set L := max c.length 2; set K := max (Nat.ceil (1 / δ ^ L)) 1
  have hlen2 : 2 ≤ (padToTwo c).length := by rw [padToTwo_length]; exact le_max_right _ 2
  have hKpos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1)
  have hK_mul : 1 ≤ (K : ℝ) * δ ^ L :=
    (div_le_iff₀ (pow_pos hδ L)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ 1)))
  intro t; induction t with
  | zero =>
    rw [LoopedNet.stateAt_succ, LoopedNet.stateAt_zero, LoopedNet.step_def]
    have h0 : (0 : Fin (n + 1) → ℝ) = stateClockVec ((0 : ℝ) • (0 : Fin n → ℝ)) 0 := by
      ext idx; induction idx using Fin.addCases with
      | left _ => simp only [stateClockVec, Fin.addCases_left, Pi.zero_apply, smul_zero]
      | right j => fin_cases j; simp only [stateClockVec, addCases_natAdd, Pi.zero_apply]
    have hsub : relu (δ - δ * 0) = δ := by rw [mul_zero, sub_zero, relu_eq_self_of_nonneg hδ.le]
    have hz0 : relu (δ * 0) = 0 := by rw [mul_zero, relu_zero]
    have hpow : δ ^ ((padToTwo c).length - 1) * δ = δ ^ L := by
      rw [padToTwo_length c, ← pow_succ, Nat.sub_add_cancel (by omega)]
    dsimp only [rescaledLoopedNet]
    change (∀ i : Fin n, (augChain initBias δ K (padToTwo c)).realize relu
        (0 : Fin (n + 1) → ℝ) (Fin.castAdd 1 i) =
        δ ^ (L * (0 + 1)) * ternaryRefState c initBias (0 + 1) i) ∧
      1 ≤ (augChain initBias δ K (padToTwo c)).realize relu
        (0 : Fin (n + 1) → ℝ) (Fin.natAdd n ⟨0, by decide⟩)
    rw [h0, augChain_realize_relu initBias hδ.le hKpos (padToTwo c) hlen2
      (padToTwo_zeroBias hc) le_rfl, hsub, hz0]; constructor
    · intro i; simp only [stateClockVec, Fin.addCases_left, mul_zero, zero_mul, zero_add,
        ternaryRefState_one, mul_one]; rw [mul_assoc, hpow, mul_comm]
    · simp only [stateClockVec, addCases_natAdd, add_zero]; rw [mul_assoc, hpow]; exact hK_mul
  | succ t ih =>
    rcases ih with ⟨ih_state, ih_clock⟩; rw [LoopedNet.stateAt_succ, LoopedNet.step_def]
    set sPrev := (rescaledLoopedNet c hn initBias δ).stateAt (t + 1)
    set zPrev := sPrev (Fin.natAdd n ⟨0, by decide⟩)
    have hsPrev : sPrev = stateClockVec
        (δ ^ (L * (t + 1)) • ternaryRefState c initBias (t + 1)) zPrev := by
      rw [stateClockVec_eq_self sPrev]; congr 1; ext i; exact ih_state i
    have hsub : relu (δ - δ * zPrev) = 0 := relu_eq_zero_of_nonpos (by nlinarith)
    have hzself : relu (δ * zPrev) = δ * zPrev :=
      relu_eq_self_of_nonneg (mul_nonneg hδ.le (by linarith))
    have hpow : δ ^ ((padToTwo c).length - 1) * (δ * zPrev) = δ ^ L * zPrev := by
      rw [← mul_assoc, padToTwo_length c, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hmul : δ ^ L * δ ^ (L * (t + 1)) = δ ^ (L * (t + 1 + 1)) := by
      rw [← pow_add]; congr 1; ring
    dsimp only [rescaledLoopedNet]; rw [hsPrev, augChain_realize_relu initBias hδ.le hKpos
      (padToTwo c) hlen2 (padToTwo_zeroBias hc) (pow_nonneg hδ.le _), hsub, hzself]; constructor
    · intro i; simp only [stateClockVec, Fin.addCases_left, mul_zero, add_zero]
      rw [padToTwo_length c, padToTwo_realize_relu hc, hmul,
        show t + 1 + 1 = t + 2 by omega]; rfl
    · simp only [stateClockVec, addCases_natAdd, zero_add]
      rw [mul_assoc, hpow, ← mul_assoc]; exact one_le_mul_of_one_le_of_one_le hK_mul ih_clock

/-- Positive-homogeneity $\delta^{L (t + 1)}$ state-trajectory theorem: at every step `t + 1`,
every coordinate `i : Fin n` of `rescaledLoopedNet` equals `δ ^ (L * (t + 1))` times
`ternaryRefState c initBias (t + 1) i` where `L = max c.length 2`. -/
theorem rescaledLoopedNet_stateAt_eq {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) {δ : ℝ} (hδ : 0 < δ) (hc : c.ZeroBias) (t : ℕ) (i : Fin n) :
    (rescaledLoopedNet c hn initBias δ).stateAt (t + 1) (Fin.castAdd 1 i) =
      δ ^ (max c.length 2 * (t + 1)) * ternaryRefState c initBias (t + 1) i :=
  (rescaledLoopedNet_trajectory_aux c hn initBias hδ hc t).1 i

/-- Positive-homogeneity $\delta^{L (t + 1)}$ state-trajectory theorem comparing
`rescaledLoopedNet` directly against `ternaryLoopedNet`. -/
theorem rescaledLoopedNet_stateAt_eq_ternary {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) {δ : ℝ} (hδ : 0 < δ) (hc : c.ZeroBias) (t : ℕ) (i : Fin n) :
    (rescaledLoopedNet c hn initBias δ).stateAt (t + 1) (Fin.castAdd 1 i) =
      δ ^ (max c.length 2 * (t + 1)) *
        (ternaryLoopedNet c hn initBias).stateAt (t + 1) (Fin.castAdd 1 i) := by
  have h1 := rescaledLoopedNet_stateAt_eq c hn initBias hδ hc t i
  have h2 := rescaledLoopedNet_stateAt_eq c hn initBias zero_lt_one hc t i
  dsimp only [ternaryLoopedNet]; rw [h2, one_pow, one_mul]; exact h1

/-- Exact trace-prefix equivalence between `rescaledLoopedNet` and `ternaryLoopedNet`. -/
theorem rescaledLoopedNet_tracePrefix_eq {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) {δ : ℝ} (hδ : 0 < δ) (hc : c.ZeroBias) :
    ∀ t : ℕ, (rescaledLoopedNet c hn initBias δ).tracePrefix t =
      (ternaryLoopedNet c hn initBias).tracePrefix t
  | 0 => rfl
  | t + 1 => by
    classical
    have ih := rescaledLoopedNet_tracePrefix_eq c hn initBias hδ hc t
    rw [LoopedNet.tracePrefix_succ, LoopedNet.tracePrefix_succ, ih]
    rcases htp : (ternaryLoopedNet c hn initBias).tracePrefix t with ⟨bits, halted⟩
    cases halted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : ∀ k : ℕ, (hk : k < n) →
          ((rescaledLoopedNet c hn initBias δ).stateAt (t + 1) (Fin.castAdd 1 ⟨k, hk⟩) > 0 ↔
            (ternaryLoopedNet c hn initBias).stateAt (t + 1) (Fin.castAdd 1 ⟨k, hk⟩) > 0) :=
        fun k hk ↦ (rescaledLoopedNet_stateAt_eq_ternary c hn initBias hδ hc t ⟨k, hk⟩) ▸
          mul_pos_iff_of_pos_left (pow_pos hδ _)
      change (if (rescaledLoopedNet c hn initBias δ).stateAt (t + 1)
          (Fin.castAdd 1 ⟨0, by omega⟩) > 0 then (bits, true) else if (rescaledLoopedNet c hn
          initBias δ).stateAt (t + 1) (Fin.castAdd 1 ⟨1, by omega⟩) > 0 then (bits ++ [decide
          ((rescaledLoopedNet c hn initBias δ).stateAt (t + 1) (Fin.castAdd 1 ⟨2, by omega⟩) > 0)],
          false) else (bits, false)) = _
      simp only [hpos 0 (by omega), hpos 1 (by omega), hpos 2 (by omega)]; rfl
    · simp

/-- Exact streaming-output equivalence between `rescaledLoopedNet` and `ternaryLoopedNet`. -/
theorem rescaledLoopedNet_outputs_iff {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) {δ : ℝ} (hδ : 0 < δ) (hc : c.ZeroBias) (s : List Bool) :
    (rescaledLoopedNet c hn initBias δ).Outputs s ↔
      (ternaryLoopedNet c hn initBias).Outputs s := by
  simp only [LoopedNet.outputs_def, rescaledLoopedNet_tracePrefix_eq c hn initBias hδ hc]

/-- Exact bounded-horizon streaming-output equivalence between `rescaledLoopedNet` and
`ternaryLoopedNet`. -/
theorem rescaledLoopedNet_outputsWithin_iff {n : ℕ} (c : ANNChain n n) (hn : 3 ≤ n)
    (initBias : Fin n → ℤ) {δ : ℝ} (hδ : 0 < δ) (hc : c.ZeroBias) (T : ℕ) (s : List Bool) :
    (rescaledLoopedNet c hn initBias δ).OutputsWithin T s ↔
      (ternaryLoopedNet c hn initBias).OutputsWithin T s := by
  simp only [LoopedNet.outputsWithin_def, rescaledLoopedNet_tracePrefix_eq c hn initBias hδ hc]

/-- Concrete 1-parameter non-vacuity witness with `stateDim = 3`, `nnz = 1`, `InPrecision δ δ`,
and `Outputs []` halting at `t = 1` for every `δ > 0`. -/
def oneParamHaltNet (δ : ℝ) : LoopedNet where
  stateDim := 3
  three_le_stateDim := le_rfl
  chain := ANNChain.single ⟨0, fun i ↦ if i = (0 : Fin 3) then δ else 0⟩

@[simp, grind =]
lemma oneParamHaltNet_stateDim (δ : ℝ) : (oneParamHaltNet δ).stateDim = 3 := rfl

theorem oneParamHaltNet_nnz {δ : ℝ} (hδ : 0 < δ) : (oneParamHaltNet δ).nnz = 1 := by
  rw [LoopedNet.nnz_def, oneParamHaltNet, ANNChain.nnz_single, AffineLayer.nnz_eq_sum]
  simp only [Matrix.zero_apply, nzInd_zero, Finset.sum_const_zero, zero_add]
  exact (Finset.sum_eq_single (0 : Fin 3) (fun i _ hi ↦ by simp [hi])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))).trans (by simp [nzInd, hδ.ne'])

theorem oneParamHaltNet_inPrecision {δ : ℝ} (hδ : 0 < δ) :
    (oneParamHaltNet δ).InPrecision δ δ := by
  rw [LoopedNet.inPrecision_def, oneParamHaltNet, ANNChain.inPrecision_single,
    AffineLayer.inPrecision_iff]
  refine ⟨fun _ _ ↦ ⟨0, by simp, by simp [hδ.le]⟩, fun i ↦ ?_⟩
  change ∃ k : ℤ, (if i = (0 : Fin 3) then δ else 0) = (k : ℝ) * δ ∧
    |if i = (0 : Fin 3) then δ else 0| ≤ δ
  split_ifs
  · exact ⟨1, by simp, by rw [abs_of_pos hδ]⟩
  · exact ⟨0, by simp, by simp [hδ.le]⟩

theorem oneParamHaltNet_outputsWithin {δ : ℝ} (hδ : 0 < δ) :
    (oneParamHaltNet δ).OutputsWithin 1 [] := by
  refine ⟨1, le_rfl, ?_⟩; rw [LoopedNet.tracePrefix_succ, LoopedNet.tracePrefix_zero]
  have hhalt : (oneParamHaltNet δ).stateAt 1 (oneParamHaltNet δ).haltIdx = δ := by
    simp [oneParamHaltNet, LoopedNet.step_def, AffineLayer.eval_apply, LoopedNet.haltIdx]
  simp [hhalt, hδ]

theorem oneParamHaltNet_outputs {δ : ℝ} (hδ : 0 < δ) : (oneParamHaltNet δ).Outputs [] :=
  LoopedNet.outputs_of_outputsWithin (oneParamHaltNet_outputsWithin hδ)

end NeuralNetwork
