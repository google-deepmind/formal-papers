/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.QueryComplexity.CellProbe
public import PaperLib.Computability.CommunicationComplexity.AsymmetricDisjointness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Batch Simulation of Adaptive Cell-Probe Queries

This module constructs Pătrașcu's $T$-round parallel batch simulation of $Q = |J|$ adaptive
cell-probe queries by an asymmetric two-player deterministic communication protocol
(`PaperLib.Communication.Protocol`) strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CellProbe.batchAliceBitBudget`: single-round Alice subset-encoding bit budget
  $\ell_{\mathrm{A}}(S, Q) = \lceil \log_2 |\mathcal{P}_{\le Q}([S])| \rceil$.
* `PaperLib.CellProbe.StaticScheme.batchAliceProtocol`: $T$-round Alice-output batch simulation
  protocol over any finite query-batch index type `J`.
* `PaperLib.CellProbe.StaticScheme.batchBoolProtocol`: $T$-round Boolean aggregation batch
  simulation protocol.

## Main results

* `PaperLib.CellProbe.batchAliceBitBudget_eq_clog_sum_choose`,
  `PaperLib.CellProbe.batchAliceBitBudget_eq_self_of_le`,
  `PaperLib.CellProbe.batchAliceBitBudget_le`: binomial sum representation, exact small-space
  identity, and `Q * (2 + log₂ (1 + S / Q)) + 1` upper bound.
* `PaperLib.CellProbe.StaticScheme.exists_batchAliceProtocol_of_withinProbes`,
  `PaperLib.CellProbe.StaticScheme.exists_batchBoolProtocol_of_withinProbes`,
  `PaperLib.CellProbe.exists_protocol_of_solves_withinProbes`: batch communication simulation
  under `WithinProbes T` with Alice cost at most `T * batchAliceBitBudget S |J| + 1` and Bob cost
  at most `T * |J| * w`.

## References

* M. Pătrașcu, *(Data) structures* (2008), Proceedings of the 49th Annual IEEE Symposium on
  Foundations of Computer Science (FOCS), 434–443, doi:10.1109/FOCS.2008.83.
* M. Pătrașcu, *Unifying the landscape of cell-probe lower bounds* (2011), SIAM Journal on
  Computing 40(3), 827–847, doi:10.1137/09075336X.

## Tags

cell-probe model, batch simulation, asymmetric communication complexity, data structure lower bound
-/

public section

open scoped BigOperators

namespace PaperLib.CellProbe

open PaperLib.CommunicationComplexity PaperLib.Communication

/-! ### 1. Single-Round Subset-Encoding Alice Bit Budget -/

section BatchBitBudget

/-- Single-round Alice bit budget `⌈log₂ |{C : Finset (Fin S) // C.card ≤ Q}|⌉` required to
specify an unordered subset of at most `Q` cell addresses in `Fin S`. -/
def batchAliceBitBudget (S Q : ℕ) : ℕ :=
  Nat.clog 2 (Fintype.card {C : Finset (Fin S) // C.card ≤ Q})

/-- Binomial sum formula for `batchAliceBitBudget`:
`batchAliceBitBudget S Q = Nat.clog 2 (∑ j ∈ Finset.range (min Q S + 1), S.choose j)`. -/
theorem batchAliceBitBudget_eq_clog_sum_choose (S Q : ℕ) :
    batchAliceBitBudget S Q =
      Nat.clog 2 (∑ j ∈ Finset.range (min Q S + 1), Nat.choose S j) := by
  rw [batchAliceBitBudget, card_finset_card_le_eq_sum_choose]

@[simp, grind =]
theorem batchAliceBitBudget_zero_right (S : ℕ) : batchAliceBitBudget S 0 = 0 := by
  rw [batchAliceBitBudget_eq_clog_sum_choose]; simp

@[simp, grind =]
theorem batchAliceBitBudget_zero_left (Q : ℕ) : batchAliceBitBudget 0 Q = 0 := by
  rw [batchAliceBitBudget_eq_clog_sum_choose]; simp

/-- Whenever `S ≤ Q`, `batchAliceBitBudget S Q = S`. -/
theorem batchAliceBitBudget_eq_self_of_le {S Q : ℕ} (hSQ : S ≤ Q) :
    batchAliceBitBudget S Q = S := by
  have hequiv : {C : Finset (Fin S) // C.card ≤ Q} ≃ Finset (Fin S) :=
    { toFun := Subtype.val
      invFun := fun C ↦ ⟨C, (Finset.card_le_univ C).trans (by simpa using hSQ)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [batchAliceBitBudget, Fintype.card_congr hequiv, Fintype.card_finset, Fintype.card_fin,
    Nat.clog_pow 2 S (by norm_num)]

@[simp, grind =]
theorem batchAliceBitBudget_self (S : ℕ) : batchAliceBitBudget S S = S :=
  batchAliceBitBudget_eq_self_of_le le_rfl

/-- **Subset-Encoding Bit-Budget Inequality**: for all `S, Q : ℕ` with `1 ≤ Q`,
`batchAliceBitBudget S Q ≤ Q * (2 + log₂ (1 + S / Q)) + 1`. -/
theorem batchAliceBitBudget_le (S : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) :
    (batchAliceBitBudget S Q : ℝ) ≤
      (Q : ℝ) * (2 + Real.logb 2 (1 + (S : ℝ) / Q)) + 1 :=
  clog_card_finset_card_le S hQ

end BatchBitBudget

/-! ### 2. Parallel $T$-Round Batch Simulation Protocols -/

section BatchSimulation

private def activeProbeCell {S : ℕ} {A O : Type*} :
    DTree (Fin S) A O → Option (Fin S)
  | .leaf _ => none
  | .node c _ => some c

private def activeProbeSet {X O : Type*} {J : Type*} [Fintype J] {S w : ℕ}
    (U : X → J → DTree (Fin S) (Word w) O) (x : X) :
    {C : Finset (Fin S) // C.card ≤ Fintype.card J} :=
  ⟨Finset.univ.biUnion fun j : J ↦ (activeProbeCell (U x j)).toFinset, by
    refine Finset.card_biUnion_le.trans ?_
    calc
      (∑ j : J, (activeProbeCell (U x j)).toFinset.card)
        ≤ ∑ _ : J, 1 := Finset.sum_le_sum fun j _ ↦ by
          cases U x j <;> simp [activeProbeCell]
      _ = Fintype.card J := by simp⟩

private lemma mem_activeProbeSet_of_node {X O : Type*} {J : Type*} [Fintype J] {S w : ℕ}
    {U : X → J → DTree (Fin S) (Word w) O} {x : X} {j : J} {c : Fin S}
    {k : Word w → DTree (Fin S) (Word w) O} (h : U x j = .node c k) :
    c ∈ (activeProbeSet U x).val := by
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
  simp [activeProbeCell, h]

private def readSortedWords {S Q w : ℕ} (M : Memory S w) (l : List (Fin S)) :
    Fin Q → Word w :=
  fun r ↦ if hr : r.val < l.length then M l[r.val] else fun _ ↦ false

private def packBatchWords {Q w : ℕ} (W_vec : Fin Q → Word w) : FixedBitString (Q * w) :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    W_vec p.1 p.2

private def unpackBatchWords {Q w : ℕ} (bits : FixedBitString (Q * w)) : Fin Q → Word w :=
  fun r i ↦ bits (finProdFinEquiv (r, i))

private lemma unpackBatchWords_packBatchWords {Q w : ℕ} (W_vec : Fin Q → Word w) :
    unpackBatchWords (packBatchWords W_vec) = W_vec := by
  funext r i
  simp [unpackBatchWords, packBatchWords]

private lemma protocol_run_swap {X Y Z : Type*} (P : Protocol X Y Z) (y : Y) (x : X) :
    P.swap.run y x = P.run x y := by
  induction P with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.swap, Protocol.run_bob, Protocol.run_alice]
    cases send x <;> simp [ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.swap, Protocol.run_alice, Protocol.run_bob]
    cases send y <;> simp [ih₀, ih₁]

private lemma protocol_run_bobSend {X Y Z : Type*} (n : ℕ) (msg : Y → Fin n → Bool)
    (cont : (Fin n → Bool) → Protocol X Y Z) (x : X) (y : Y) :
    (Protocol.bobSend n msg cont).run x y = (cont (msg y)).run x y := by
  rw [Protocol.bobSend, protocol_run_swap, Protocol.run_aliceSend, protocol_run_swap]

private lemma protocol_run_comap {X X' Y Y' Z : Type*} (fX : X' → X) (fY : Y' → Y)
    (P : Protocol X Y Z) (x : X') (y : Y') :
    (P.comap fX fY).run x y = P.run (fX x) (fY y) := by
  induction P with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.run_alice, Function.comp_apply, ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.comap, Protocol.run_bob, Function.comp_apply, ih₀, ih₁]

private lemma protocol_run_map {X Y Z Z' : Type*} (h : Z → Z')
    (P : Protocol X Y Z) (x : X) (y : Y) :
    (P.map h).run x y = h (P.run x y) := by
  induction P with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.map, Protocol.run_alice]
    cases send x <;> simp [ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.map, Protocol.run_bob]
    cases send y <;> simp [ih₀, ih₁]

private def stepBatchTree {S Q w : ℕ} {O : Type*}
    (C₀ : {C : Finset (Fin S) // C.card ≤ Q}) (W_vec : Fin Q → Word w) :
    DTree (Fin S) (Word w) O → DTree (Fin S) (Word w) O
  | .leaf o => .leaf o
  | .node c k =>
      if hc : c ∈ C₀.val then
        let l₀ := C₀.val.sort (· ≤ ·)
        have hmem : c ∈ l₀ := (Finset.mem_sort (· ≤ ·)).mpr hc
        have hlt : l₀.idxOf c < Q :=
          (List.idxOf_lt_length_of_mem hmem).trans_le ((Finset.length_sort (· ≤
            ·)).trans_le C₀.property)
        k (W_vec ⟨l₀.idxOf c, hlt⟩)
      else
        k fun _ ↦ false

-- Non-vanishing cardinality instance for `{C : Finset (Fin S) // C.card ≤ Q}`.
local instance instNeZeroCardSmallProbeSet (S Q : ℕ) :
    NeZero (Fintype.card {C : Finset (Fin S) // C.card ≤ Q}) :=
  ⟨by
    have : Nonempty {C : Finset (Fin S) // C.card ≤ Q} := ⟨⟨∅, Nat.zero_le Q⟩⟩
    exact Fintype.card_ne_zero⟩

private noncomputable def batchSimAux {X Input Output : Type*} {J : Type*} [Fintype J] {S w : ℕ}
    (preprocess : Input → Memory S w) :
    ℕ → (X → J → DTree (Fin S) (Word w) Output) →
      Protocol X Input (X → J → Output)
  | 0, U => .output fun x j ↦ (U x j).eval fun _ _ ↦ false
  | T + 1, U =>
      let Q := Fintype.card J
      let enc := Fintype.equivFin {C : Finset (Fin S) // C.card ≤ Q}
      aliceSendFin (fun x ↦ enc (activeProbeSet U x)) fun u ↦
        let C₀ := enc.symm u
        let l₀ := C₀.val.sort (· ≤ ·)
        Protocol.bobSend (Q * w)
          (fun y ↦ packBatchWords (readSortedWords (preprocess y) l₀))
          fun bits ↦
            let W_vec := unpackBatchWords bits
            batchSimAux preprocess T fun x j ↦ stepBatchTree C₀ W_vec (U x j)

private lemma aliceCost_batchSimAux_le {X Input Output : Type*} {J : Type*} [Fintype J] {S w : ℕ}
    (preprocess : Input → Memory S w) (T : ℕ)
    (U : X → J → DTree (Fin S) (Word w) Output) :
    aliceCost (batchSimAux preprocess T U) ≤ T * batchAliceBitBudget S (Fintype.card J) := by
  induction T generalizing U with
  | zero => simp [batchSimAux, aliceCost_output]
  | succ T ih =>
    dsimp only [batchSimAux]
    refine (aliceCost_aliceSendFin_le fun u ↦ aliceCost_bobSend_le fun bits ↦ ih _).trans_eq ?_
    rw [← batchAliceBitBudget, Nat.succ_mul, Nat.add_comm]

private lemma bobCost_batchSimAux_le {X Input Output : Type*} {J : Type*} [Fintype J] {S w : ℕ}
    (preprocess : Input → Memory S w) (T : ℕ)
    (U : X → J → DTree (Fin S) (Word w) Output) :
    bobCost (batchSimAux preprocess T U) ≤ T * Fintype.card J * w := by
  induction T generalizing U with
  | zero => simp [batchSimAux, bobCost_output]
  | succ T ih =>
    dsimp only [batchSimAux]
    refine (bobCost_aliceSendFin_le fun u ↦ bobCost_bobSend_le fun bits ↦ ih _).trans_eq ?_
    ring

private lemma run_batchSimAux_of_depth_le {X Input Output : Type*} {J : Type*} [Fintype J]
    {S w : ℕ} (preprocess : Input → Memory S w) (T : ℕ)
    (U : X → J → DTree (Fin S) (Word w) Output) (x : X) (y : Input)
    (hdepth : ∀ j : J, (U x j).depth ≤ T) :
    (batchSimAux preprocess T U).run x y x = fun j ↦ (U x j).eval (preprocess y) := by
  induction T generalizing U with
  | zero =>
    dsimp only [batchSimAux]
    rw [Protocol.run_output]
    funext j
    have hj := hdepth j
    cases hU : U x j with
    | leaf o => simp
    | node c k =>
      have : Nonempty (Word w) := ⟨fun _ ↦ false⟩
      rw [hU, DTree.depth_node] at hj
      omega
  | succ T ih =>
    dsimp only [batchSimAux]
    rw [run_aliceSendFin, protocol_run_bobSend]
    simp only [Equiv.symm_apply_apply, unpackBatchWords_packBatchWords]
    let C₀ := activeProbeSet U x
    let l₀ := C₀.val.sort (· ≤ ·)
    let W_vec : Fin (Fintype.card J) → Word w := readSortedWords (preprocess y) l₀
    have hstep : ∀ j : J,
        (stepBatchTree C₀ W_vec (U x j)).depth ≤ T ∧
          (stepBatchTree C₀ W_vec (U x j)).eval (preprocess y) = (U x j).eval (preprocess y) := by
      intro j
      have hj := hdepth j
      cases hU : U x j with
      | leaf o => simp [stepBatchTree]
      | node c k =>
        rw [hU] at hj
        have hc : c ∈ C₀.val := mem_activeProbeSet_of_node hU
        have hmem : c ∈ l₀ := (Finset.mem_sort (· ≤ ·)).mpr hc
        have hlt_len : l₀.idxOf c < l₀.length := List.idxOf_lt_length_of_mem hmem
        have hlt_Q : l₀.idxOf c < Fintype.card J :=
          hlt_len.trans_le ((Finset.length_sort (· ≤ ·)).trans_le C₀.property)
        have hword : W_vec ⟨l₀.idxOf c, hlt_Q⟩ = preprocess y c := by
          simp only [W_vec, readSortedWords, hlt_len, ↓reduceDIte, List.getElem_idxOf]
        simp only [stepBatchTree, hc, ↓reduceDIte]
        change (k (W_vec ⟨l₀.idxOf c, hlt_Q⟩)).depth ≤ T ∧
          (k (W_vec ⟨l₀.idxOf c, hlt_Q⟩)).eval (preprocess y) =
            (DTree.node c k).eval (preprocess y)
        rw [hword, DTree.eval_node]
        exact ⟨DTree.depth_subtree_le_of_depth_node_le hj (preprocess y c), rfl⟩
    rw [ih (fun x' j ↦ stepBatchTree C₀ W_vec (U x' j)) fun j ↦ (hstep j).1]
    funext j; exact (hstep j).2

variable {Input Query Output : Type*} {S w : ℕ}

/-- $T$-round parallel Alice-output batch simulation protocol for an adaptive `(S, w)`-scheme `D`
over a finite query-batch index type `J`. -/
noncomputable def StaticScheme.batchAliceProtocol
    (D : StaticScheme Input Query Output S w) (J : Type*) [Fintype J] (T : ℕ) :
    Protocol (J → Query) Input ((J → Query) → J → Output) :=
  batchSimAux D.preprocess T fun qBatch j ↦ D.queryTree (qBatch j)

/-- Worst-case Alice bit cost of `D.batchAliceProtocol J T`. -/
theorem StaticScheme.aliceCost_batchAliceProtocol_le
    (D : StaticScheme Input Query Output S w) (J : Type*) [Fintype J] (T : ℕ) :
    aliceCost (D.batchAliceProtocol J T) ≤ T * batchAliceBitBudget S (Fintype.card J) :=
  aliceCost_batchSimAux_le D.preprocess T _

/-- Worst-case Bob bit cost of `D.batchAliceProtocol J T`. -/
theorem StaticScheme.bobCost_batchAliceProtocol_le
    (D : StaticScheme Input Query Output S w) (J : Type*) [Fintype J] (T : ℕ) :
    bobCost (D.batchAliceProtocol J T) ≤ T * Fintype.card J * w :=
  bobCost_batchSimAux_le D.preprocess T _

/-- Pointwise evaluation of `D.batchAliceProtocol J T` when each batch query has depth `≤ T`. -/
theorem StaticScheme.run_batchAliceProtocol_of_depth_le
    (D : StaticScheme Input Query Output S w) (J : Type*) [Fintype J] {T : ℕ}
    {qBatch : J → Query} (hq : ∀ j : J, (D.queryTree (qBatch j)).depth ≤ T) (x : Input) :
    (D.batchAliceProtocol J T).run qBatch x qBatch = fun j ↦ D.ans x (qBatch j) := by
  rw [StaticScheme.batchAliceProtocol, run_batchSimAux_of_depth_le D.preprocess T _ _ x hq]
  funext j; rw [StaticScheme.ans_apply]

/-- When `D.HasTreeDepthLE T`, `D.batchAliceProtocol J T` outputs `j ↦ D.ans x (qBatch j)`. -/
@[grind =]
theorem StaticScheme.run_batchAliceProtocol
    {D : StaticScheme Input Query Output S w} {T : ℕ} (hD : D.HasTreeDepthLE T)
    (J : Type*) [Fintype J] (qBatch : J → Query) (x : Input) :
    (D.batchAliceProtocol J T).run qBatch x qBatch = fun j ↦ D.ans x (qBatch j) :=
  D.run_batchAliceProtocol_of_depth_le J
    (fun j ↦ StaticScheme.hasTreeDepthLE_iff.mp hD (qBatch j)) x

/-- $T$-round Boolean aggregation protocol simulating a batch of `J`-indexed queries of `D` in
parallel and finishing with `ψ : (J → Query) → (J → Output) → Bool`. -/
noncomputable def StaticScheme.batchBoolProtocol
    (D : StaticScheme Input Query Output S w) (J : Type*) [Fintype J] (T : ℕ)
    (ψ : (J → Query) → (J → Output) → Bool) :
    Protocol (J → Query) Input Bool :=
  aliceFinish ψ (D.batchAliceProtocol J T)

/-- Worst-case Alice bit cost of `D.batchBoolProtocol J T ψ`. -/
theorem StaticScheme.aliceCost_batchBoolProtocol_le
    (D : StaticScheme Input Query Output S w) (J : Type*) [Fintype J] (T : ℕ)
    (ψ : (J → Query) → (J → Output) → Bool) :
    aliceCost (D.batchBoolProtocol J T ψ) ≤
      T * batchAliceBitBudget S (Fintype.card J) + 1 := by
  rw [StaticScheme.batchBoolProtocol, aliceCost_aliceFinish]
  exact Nat.add_le_add_right (D.aliceCost_batchAliceProtocol_le J T) 1

/-- Worst-case Bob bit cost of `D.batchBoolProtocol J T ψ`. -/
theorem StaticScheme.bobCost_batchBoolProtocol_le
    (D : StaticScheme Input Query Output S w) (J : Type*) [Fintype J] (T : ℕ)
    (ψ : (J → Query) → (J → Output) → Bool) :
    bobCost (D.batchBoolProtocol J T ψ) ≤ T * Fintype.card J * w := by
  rw [StaticScheme.batchBoolProtocol, bobCost_aliceFinish]
  exact D.bobCost_batchAliceProtocol_le J T

/-- Under `D.HasTreeDepthLE T`, `(D.batchBoolProtocol J T ψ).run` evaluates `ψ` on the batch
answers. -/
theorem StaticScheme.run_batchBoolProtocol
    {D : StaticScheme Input Query Output S w} {T : ℕ} (hD : D.HasTreeDepthLE T)
    (J : Type*) [Fintype J] (ψ : (J → Query) → (J → Output) → Bool) :
    (D.batchBoolProtocol J T ψ).run =
      fun qBatch x ↦ ψ qBatch (fun j ↦ D.ans x (qBatch j)) := by
  funext qBatch x
  rw [StaticScheme.batchBoolProtocol, run_aliceFinish, D.run_batchAliceProtocol hD]

/-- **Alice-Output Batch Simulation under `WithinProbes`**: when `Output` is nonempty and `D`
operates within `T` probes, depth-`T` truncation yields an Alice-output protocol evaluating
`j ↦ D.ans x (qBatch j)` with bit budgets `(T * batchAliceBitBudget S |J|, T * |J| * w)`. -/
theorem StaticScheme.exists_batchAliceProtocol_of_withinProbes [Nonempty Output]
    {D : StaticScheme Input Query Output S w} {T : ℕ} (hProbes : D.WithinProbes T)
    (J : Type*) [Fintype J] :
    ∃ P : Protocol (J → Query) Input ((J → Query) → J → Output),
      (∀ (qBatch : J → Query) (x : Input),
        P.run qBatch x qBatch = fun j ↦ D.ans x (qBatch j)) ∧
      aliceCost P ≤ T * batchAliceBitBudget S (Fintype.card J) ∧
      bobCost P ≤ T * Fintype.card J * w := by
  let o₀ : Output := Classical.arbitrary Output
  let D' := D.truncate T o₀
  refine ⟨D'.batchAliceProtocol J T, fun qBatch x ↦ ?_,
    D'.aliceCost_batchAliceProtocol_le J T, D'.bobCost_batchAliceProtocol_le J T⟩
  rw [D'.run_batchAliceProtocol (D.hasTreeDepthLE_truncate T o₀)]
  funext j
  exact D.truncate_ans_of_probes_le o₀ (StaticScheme.withinProbes_iff.mp hProbes x (qBatch j))

/-- **Boolean Aggregation Batch Simulation under `WithinProbes`**: when `Output` is nonempty and
`D` operates within `T` probes, there exists a Boolean protocol computing
`(qBatch, x) ↦ ψ qBatch (fun j ↦ D.ans x (qBatch j))` with bit budgets
`(T * batchAliceBitBudget S |J| + 1, T * |J| * w)`. -/
theorem StaticScheme.exists_batchBoolProtocol_of_withinProbes [Nonempty Output]
    {D : StaticScheme Input Query Output S w} {T : ℕ} (hProbes : D.WithinProbes T)
    (J : Type*) [Fintype J] (ψ : (J → Query) → (J → Output) → Bool) :
    ∃ P : Protocol (J → Query) Input Bool,
      P.run = (fun qBatch x ↦ ψ qBatch (fun j ↦ D.ans x (qBatch j))) ∧
      aliceCost P ≤ T * batchAliceBitBudget S (Fintype.card J) + 1 ∧
      bobCost P ≤ T * Fintype.card J * w := by
  let o₀ : Output := Classical.arbitrary Output
  let D' := D.truncate T o₀
  refine ⟨D'.batchBoolProtocol J T ψ, ?_,
    D'.aliceCost_batchBoolProtocol_le J T ψ, D'.bobCost_batchBoolProtocol_le J T ψ⟩
  rw [D'.run_batchBoolProtocol (D.hasTreeDepthLE_truncate T o₀)]
  funext qBatch x
  congr 1; funext j
  exact D.truncate_ans_of_probes_le o₀ (StaticScheme.withinProbes_iff.mp hProbes x (qBatch j))

/-- **One-Step Batch Communication Reduction Wrapper**: if `D` solves `prob` within `T` probes
(`Output` nonempty), then for any input maps `fX : X → J → Query` and `fY : Y → Input` and any
Boolean predicate `ψ : X → (J → Output) → Bool`, there exists a deterministic protocol on
`(X, Y, Bool)` computing `fun x y ↦ ψ x (fun j ↦ prob (fY y) (fX x j))` with Alice cost at most
`T * batchAliceBitBudget S (Fintype.card J) + 1` and Bob cost at most `T * Fintype.card J * w`. -/
theorem exists_protocol_of_solves_withinProbes
    {X Y : Type*} [Nonempty Output] {J : Type*} [Fintype J] {T : ℕ}
    {prob : Input → Query → Output}
    {D : StaticScheme Input Query Output S w}
    (hSolves : D.Solves prob) (hProbes : D.WithinProbes T)
    (fX : X → J → Query) (fY : Y → Input) (ψ : X → (J → Output) → Bool) :
    ∃ P : Protocol X Y Bool,
      P.run = (fun x y ↦ ψ x (fun j ↦ prob (fY y) (fX x j))) ∧
      aliceCost P ≤ T * batchAliceBitBudget S (Fintype.card J) + 1 ∧
      bobCost P ≤ T * Fintype.card J * w := by
  obtain ⟨P₀, hEval₀, ha₀, hb₀⟩ := D.exists_batchAliceProtocol_of_withinProbes hProbes J
  let P₁ : Protocol X Y (X → J → Output) :=
    (P₀.comap fX fY).map fun g x ↦ g (fX x)
  refine ⟨aliceFinish ψ P₁, ?_, ?_, ?_⟩
  · funext x y
    simp only [P₁, run_aliceFinish, protocol_run_map, protocol_run_comap, hEval₀]
    congr 1; funext j; exact StaticScheme.solves_iff.mp hSolves (fY y) (fX x j)
  · simp only [P₁, aliceCost_aliceFinish, aliceCost_map, aliceCost_comap]
    exact Nat.add_le_add_right ha₀ 1
  · simp only [P₁, bobCost_aliceFinish, bobCost_map, bobCost_comap]
    exact hb₀

end BatchSimulation

/-! ### 3. Private Batch Static Index Witnesses -/

section BatchWitnesses

private theorem exists_protocol_batch_index (n Q : ℕ)
    (ψ : (Fin Q → Fin n) → (Fin Q → Bool) → Bool) :
    ∃ P : Protocol (Fin Q → Fin n) (Fin n → Bool) Bool,
      P.run = (fun q x ↦ ψ q (fun j ↦ x (q j))) ∧
      aliceCost P ≤ batchAliceBitBudget n Q + 1 ∧
      bobCost P ≤ Q := by
  let D : NonAdaptiveScheme (Fin n → Bool) (Fin n) Bool n 1 1 :=
    { preprocess := fun x i _ ↦ x i
      probeCells := fun i ↦ {i}
      card_probeCells_le := fun _ ↦ by simp
      decode := fun i ρ ↦ ρ ⟨i, Finset.mem_singleton_self i⟩ 0 }
  have hSolves : D.toStaticScheme.Solves (fun x i ↦ x i) :=
    D.solves_toStaticScheme_iff.mpr
      (NonAdaptiveScheme.solves_iff.mpr fun _ _ ↦ by dsimp only [D]; rw [NonAdaptiveScheme.ans_mk])
  obtain ⟨P, hRun, ha, hb⟩ :=
    exists_protocol_of_solves_withinProbes hSolves D.withinProbes_toStaticScheme id id ψ
  exact ⟨P, hRun, by simpa using ha, by simpa using hb⟩

end BatchWitnesses

end PaperLib.CellProbe
