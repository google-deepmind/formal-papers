/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yao's Static Cell-Probe Model: Adaptive and Non-Adaptive Data Structures

This module develops Yao's deterministic static cell-probe data structure model strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including universe-polymorphic
query decision trees, adaptive (`PaperLib.CellProbe.StaticScheme`) and non-adaptive
(`PaperLib.CellProbe.NonAdaptiveScheme`) static cell-probe data structures, explicit equivalence
and simulation bridges to `CellMem` and `ProbeTree`, parameter
monotonicity and reduction pullbacks, global and local cell-restriction answer-profile counting
bounds, and subset-encoding binomial sum estimates.

## Main definitions

* `PaperLib.CellProbe.DTree`: deterministic query decision tree over arbitrary query-index,
  answer-alphabet, and output types, with `eval`, `cost`, `depth`, `truncate`, `relabel`, and
  `ofList`.
* `PaperLib.CellProbe.Word`, `PaperLib.CellProbe.Memory`: `w`-bit word space `Fin w → Bool` and
  `(S, w)`-memory table space `Fin S → Word w`, together with `wordEquivFinTwoPow` and
  `memoryEquivMem` bridging to `CellMem S w`.
* `PaperLib.CellProbe.StaticScheme`: adaptive deterministic static `(S, w)`-cell-probe data
  structure, with `ans`, `probes`, `Solves`, `WithinProbes`, `HasTreeDepthLE`, `truncate`,
  `monoSpace`, `monoWord`, `pullback`, `readAll`, and `ofProbeTrees` (simulating stateful
  `ProbeTree` queries without extra probes).
* `PaperLib.CellProbe.NonAdaptiveScheme`: non-adaptive deterministic static `(S, w, T)`-cell-probe
  data structure, with `ofTuple`, `toStaticScheme`, `monoSpace`, `monoWord`, `monoProbes`, and
  `pullback`.

## Main results

* `PaperLib.CellProbe.StaticScheme.solves_truncate`,
  `PaperLib.CellProbe.StaticScheme.ans_ofProbeTrees`,
  `PaperLib.CellProbe.StaticScheme.probes_ofProbeTrees_le`,
  `PaperLib.CellProbe.NonAdaptiveScheme.solves_toStaticScheme_iff`: reachable-table depth
  truncation, stateful `ProbeTree` reduction, and non-adaptive embedding.
* `PaperLib.CellProbe.StaticScheme.card_answerProfiles_le`,
  `PaperLib.CellProbe.StaticScheme.card_answerFunctions_le`,
  `PaperLib.CellProbe.NonAdaptiveScheme.card_restrictedProfiles_le`: global `2 ^ (S * w)` and
  local cell-restriction `2 ^ (|C₀| * w)` answer-profile counting bounds.
* `PaperLib.CellProbe.card_finset_card_le_eq_sum_choose`,
  `PaperLib.CellProbe.sum_choose_le_exp_mul_pow`,
  `PaperLib.CellProbe.clog_card_finset_card_le`: subset-encoding binomial sum and ceiling-log
  bounds.

## References

* A. C.-C. Yao, *Should tables be sorted?* (1981), Journal of the ACM 28(3), 615–628,
  doi:10.1145/322261.322274.
* P. B. Miltersen, *Cell probe complexity — a survey* (1999), Advances in Data Structures
  Workshop, FSTTCS.

## Tags

cell-probe model, static data structure, decision tree, non-adaptive query, counting bound
-/

public section

open scoped BigOperators

namespace PaperLib.CellProbe

/-! ### 1. Universe-Polymorphic Query Decision Trees -/

section DecisionTrees

/-- Deterministic adaptive query decision tree probing indices in `I`, branching on answers in `A`,
and returning outputs in `O`. -/
inductive DTree (I A O : Type*) where
  /-- Leaf node returning output value `out`. -/
  | leaf (out : O)
  /-- Internal node querying index `idx : I` and continuing in `branch (x idx)`. -/
  | node (idx : I) (branch : A → DTree I A O)

variable {I I' A A' O O' : Type*}

/-- Evaluate `DTree` against an oracle `x : I → A`. -/
def DTree.eval : DTree I A O → (I → A) → O
  | .leaf o, _ => o
  | .node i k, x => (k (x i)).eval x

@[simp, grind =]
theorem DTree.eval_leaf (o : O) (x : I → A) : (DTree.leaf o : DTree I A O).eval x = o := by rfl

@[simp, grind =]
theorem DTree.eval_node (i : I) (k : A → DTree I A O) (x : I → A) :
    (DTree.node i k).eval x = (k (x i)).eval x := by rfl

/-- Number of oracle queries made along the execution path on `x : I → A`. -/
def DTree.cost : DTree I A O → (I → A) → ℕ
  | .leaf _, _ => 0
  | .node i k, x => 1 + (k (x i)).cost x

@[simp, grind =]
theorem DTree.cost_leaf (o : O) (x : I → A) : (DTree.leaf o : DTree I A O).cost x = 0 := by rfl

@[simp, grind =]
theorem DTree.cost_node (i : I) (k : A → DTree I A O) (x : I → A) :
    (DTree.cost (.node i k) x) = 1 + (k (x i)).cost x := by rfl

/-- Worst-case tree depth over a finite answer alphabet `A`. -/
def DTree.depth [Fintype A] : DTree I A O → ℕ
  | .leaf _ => 0
  | .node _ k => 1 + Finset.univ.sup fun a ↦ (k a).depth

@[simp, grind =]
theorem DTree.depth_leaf [Fintype A] (o : O) : (DTree.leaf o : DTree I A O).depth = 0 := by rfl

@[simp, grind =]
theorem DTree.depth_node [Fintype A] (i : I) (k : A → DTree I A O) :
    (DTree.node i k).depth = 1 + Finset.univ.sup fun a ↦ (k a).depth := by rfl

/-- Path query cost on any oracle `x : I → A` is bounded by worst-case tree depth. -/
theorem DTree.cost_le_depth [Fintype A] (tree : DTree I A O) (x : I → A) :
    tree.cost x ≤ tree.depth := by
  induction tree with
  | leaf o => rw [DTree.cost_leaf, DTree.depth_leaf]
  | node i k ih =>
    rw [DTree.cost_node, DTree.depth_node]
    exact Nat.add_le_add_left
      ((ih (x i)).trans (Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ (x i)))) 1

/-- If `(DTree.node i k).depth ≤ T + 1`, every branch subtree `k a` has depth at most `T`. -/
theorem DTree.depth_subtree_le_of_depth_node_le [Fintype A] {i : I} {k : A → DTree I A O} {T : ℕ}
    (h : (DTree.node i k).depth ≤ T + 1) (a : A) :
    (k a).depth ≤ T := by
  rw [DTree.depth_node, Nat.add_comm 1, Nat.add_le_add_iff_right] at h
  exact (Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ a)).trans h

/-- Truncate a decision tree at depth budget `T`, replacing remaining internal nodes at budget `0`
by `.leaf defaultOut`. -/
def DTree.truncate : ℕ → O → DTree I A O → DTree I A O
  | _, _, .leaf o => .leaf o
  | 0, defaultOut, .node _ _ => .leaf defaultOut
  | T + 1, defaultOut, .node i k => .node i fun a ↦ (k a).truncate T defaultOut

@[simp, grind =]
theorem DTree.truncate_leaf (T : ℕ) (defaultOut o : O) :
    (DTree.leaf o : DTree I A O).truncate T defaultOut = .leaf o := by
  cases T <;> rfl

@[simp, grind =]
theorem DTree.truncate_zero_node (defaultOut : O) (i : I) (k : A → DTree I A O) :
    (DTree.node i k).truncate 0 defaultOut = .leaf defaultOut := by rfl

@[simp, grind =]
theorem DTree.truncate_succ_node (T : ℕ) (defaultOut : O) (i : I) (k : A → DTree I A O) :
    (DTree.node i k).truncate (T + 1) defaultOut = .node i fun a ↦ (k a).truncate T defaultOut :=
  by rfl

/-- Over a finite answer alphabet `A`, `tree.truncate T defaultOut` has depth at most `T`. -/
theorem DTree.depth_truncate_le [Fintype A] (T : ℕ) (defaultOut : O) (tree : DTree I A O) :
    (tree.truncate T defaultOut).depth ≤ T := by
  induction T generalizing tree with
  | zero => cases tree <;> simp
  | succ T ih =>
    cases tree with
    | leaf o => simp
    | node i k =>
      rw [DTree.truncate_succ_node, DTree.depth_node, Nat.add_comm 1, Nat.add_le_add_iff_right]
      exact Finset.sup_le fun a _ ↦ ih (k a)

/-- Path cost of `tree.truncate T defaultOut` is at most `min (tree.cost x) T`. -/
theorem DTree.cost_truncate_le (T : ℕ) (defaultOut : O) (tree : DTree I A O) (x : I → A) :
    (tree.truncate T defaultOut).cost x ≤ min (tree.cost x) T := by
  induction T generalizing tree with
  | zero => cases tree <;> simp
  | succ T ih =>
    cases tree with
    | leaf o => simp
    | node i k =>
      rw [DTree.truncate_succ_node, DTree.cost_node, DTree.cost_node]
      have hsub := ih (k (x i))
      omega

/-- Whenever `tree.cost x ≤ T`, `tree.truncate T defaultOut` evaluates identically to `tree` on
`x`. -/
theorem DTree.eval_truncate_eq_of_cost_le {T : ℕ} {defaultOut : O} {tree : DTree I A O}
    {x : I → A} (h : tree.cost x ≤ T) :
    (tree.truncate T defaultOut).eval x = tree.eval x := by
  induction T generalizing tree with
  | zero =>
    cases tree with
    | leaf o => simp
    | node i k => rw [DTree.cost_node] at h; omega
  | succ T ih =>
    cases tree with
    | leaf o => simp
    | node i k =>
      rw [DTree.cost_node] at h
      rw [DTree.truncate_succ_node, DTree.eval_node, DTree.eval_node]
      exact ih (by omega)

/-- Relabel a decision tree along an index map `fI : I → I'`, a contravariant answer map
`fA : A' → A`, and an output map `fO : O → O'`. -/
def DTree.relabel (fI : I → I') (fA : A' → A) (fO : O → O') : DTree I A O → DTree I' A' O'
  | .leaf o => .leaf (fO o)
  | .node i k => .node (fI i) fun a' ↦ (k (fA a')).relabel fI fA fO

@[simp, grind =]
theorem DTree.relabel_leaf (fI : I → I') (fA : A' → A) (fO : O → O') (o : O) :
    (DTree.leaf o : DTree I A O).relabel fI fA fO = .leaf (fO o) := by rfl

@[simp, grind =]
theorem DTree.relabel_node (fI : I → I') (fA : A' → A) (fO : O → O') (i : I)
    (k : A → DTree I A O) :
    (DTree.node i k).relabel fI fA fO = .node (fI i) fun a' ↦ (k (fA a')).relabel fI fA fO := by rfl

/-- Evaluation formula for `DTree.relabel`. -/
@[simp, grind =]
theorem DTree.eval_relabel (fI : I → I') (fA : A' → A) (fO : O → O') (tree : DTree I A O)
    (x' : I' → A') :
    (tree.relabel fI fA fO).eval x' = fO (tree.eval fun i ↦ fA (x' (fI i))) := by
  induction tree with
  | leaf o => simp
  | node i k ih => simp [ih]

/-- Path-cost formula for `DTree.relabel`. -/
@[simp, grind =]
theorem DTree.cost_relabel (fI : I → I') (fA : A' → A) (fO : O → O') (tree : DTree I A O)
    (x' : I' → A') :
    (tree.relabel fI fA fO).cost x' = tree.cost fun i ↦ fA (x' (fI i)) := by
  induction tree with
  | leaf o => simp
  | node i k ih => simp [ih]

/-- Worst-case depth monotonicity for `DTree.relabel`. -/
theorem DTree.depth_relabel_le [Fintype A] [Fintype A'] (fI : I → I') (fA : A' → A) (fO : O → O')
    (tree : DTree I A O) :
    (tree.relabel fI fA fO).depth ≤ tree.depth := by
  induction tree with
  | leaf o => simp
  | node i k ih =>
    rw [DTree.relabel_node, DTree.depth_node, DTree.depth_node]
    refine Nat.add_le_add_left (Finset.sup_le fun a' _ ↦ ?_) 1
    exact (ih (fA a')).trans (Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ (fA a')))

/-- When `fA` is surjective, `DTree.relabel` preserves worst-case depth. -/
theorem DTree.depth_relabel_of_surjective [Fintype A] [Fintype A'] (fI : I → I') {fA : A' → A}
    (hfA : Function.Surjective fA) (fO : O → O') (tree : DTree I A O) :
    (tree.relabel fI fA fO).depth = tree.depth := by
  refine le_antisymm (tree.depth_relabel_le fI fA fO) ?_
  induction tree with
  | leaf o => simp
  | node i k ih =>
    rw [DTree.relabel_node, DTree.depth_node, DTree.depth_node]
    refine Nat.add_le_add_left (Finset.sup_le fun a _ ↦ ?_) 1
    obtain ⟨a', rfl⟩ := hfA a
    exact (ih (fA a')).trans
      (Finset.le_sup (f := fun b' ↦ ((k (fA b')).relabel fI fA fO).depth) (Finset.mem_univ a'))

/-- Sequential decision tree probing the indices in `l : List I` in order and applying `dec` to the
accumulated answers on `{i : I // i ∈ l}`. -/
def DTree.ofList [DecidableEq I] :
    (l : List I) → (({i : I // i ∈ l} → A) → O) → DTree I A O
  | [], dec => .leaf (dec fun ⟨_, h⟩ ↦ nomatch h)
  | c :: cs, dec =>
      .node c fun a ↦
        DTree.ofList cs fun ρ ↦
          dec fun ⟨i, hi⟩ ↦ if h : i = c then a else ρ ⟨i, List.mem_of_ne_of_mem h hi⟩

@[simp, grind =]
theorem DTree.ofList_nil [DecidableEq I] (dec : ({i : I // i ∈ ([] : List I)} → A) → O) :
    DTree.ofList [] dec = .leaf (dec fun ⟨_, h⟩ ↦ nomatch h) := by rfl

@[simp, grind =]
theorem DTree.ofList_cons [DecidableEq I] (c : I) (cs : List I)
    (dec : ({i : I // i ∈ c :: cs} → A) → O) :
    DTree.ofList (c :: cs) dec =
      .node c fun a ↦
        DTree.ofList cs fun ρ ↦
          dec fun ⟨i, hi⟩ ↦ if h : i = c then a else ρ ⟨i, List.mem_of_ne_of_mem h hi⟩ := by rfl

/-- Evaluating `DTree.ofList l dec` applies `dec` to `i ↦ x i.1`. -/
@[simp, grind =]
theorem DTree.eval_ofList [DecidableEq I] (l : List I) (dec : ({i : I // i ∈ l} → A) → O)
    (x : I → A) :
    (DTree.ofList l dec).eval x = dec (fun i ↦ x i.val) := by
  induction l with
  | nil =>
    rw [DTree.ofList_nil, DTree.eval_leaf]
    congr 1; funext ⟨_, h⟩; nomatch h
  | cons c cs ih =>
    rw [DTree.ofList_cons, DTree.eval_node, ih]
    congr 1; funext ⟨i, hi⟩
    by_cases h : i = c
    · subst h; simp
    · simp [h]

/-- Path cost of `DTree.ofList l dec` equals `l.length` on every oracle `x`. -/
@[simp, grind =]
theorem DTree.cost_ofList [DecidableEq I] (l : List I) (dec : ({i : I // i ∈ l} → A) → O)
    (x : I → A) :
    (DTree.ofList l dec).cost x = l.length := by
  induction l with
  | nil => simp
  | cons c cs ih => rw [DTree.ofList_cons, DTree.cost_node, ih, List.length_cons, Nat.add_comm]

/-- Over any finite answer alphabet `A`, `DTree.ofList l dec` has depth at most `l.length`. -/
theorem DTree.depth_ofList_le [DecidableEq I] [Fintype A] (l : List I)
    (dec : ({i : I // i ∈ l} → A) → O) :
    (DTree.ofList l dec).depth ≤ l.length := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [DTree.ofList_cons, DTree.depth_node, List.length_cons, Nat.add_comm 1]
    exact Nat.add_le_add_right (Finset.sup_le fun a _ ↦ ih _) 1

/-- Over a nonempty finite answer alphabet `A`, `DTree.ofList l dec` has depth `l.length`. -/
@[simp, grind =]
theorem DTree.depth_ofList [DecidableEq I] [Fintype A] [Nonempty A] (l : List I)
    (dec : ({i : I // i ∈ l} → A) → O) :
    (DTree.ofList l dec).depth = l.length := by
  refine le_antisymm (DTree.depth_ofList_le l dec) ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hcost := DTree.cost_le_depth (DTree.ofList l dec) (fun _ ↦ a₀)
  rwa [DTree.cost_ofList] at hcost

end DecisionTrees

/-! ### 2. Word Space, Memory Tables, and Equivalence with `CellMem` -/

section WordsAndMemory

/-- Space of `w`-bit machine words `Fin w → Bool`. -/
abbrev Word (w : ℕ) : Type := Fin w → Bool

/-- Cardinality of the `w`-bit word space: `Fintype.card (Word w) = 2 ^ w`. -/
theorem card_word (w : ℕ) : Fintype.card (Word w) = 2 ^ w := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Canonical equivalence between `1`-bit words `Word 1` and `Bool`. -/
def wordOneEquivBool : Word 1 ≃ Bool where
  toFun u := u 0
  invFun b _ := b
  left_inv u := funext fun j ↦ by fin_cases j; rfl
  right_inv _ := rfl

@[simp, grind =]
theorem wordOneEquivBool_apply (u : Word 1) : wordOneEquivBool u = u 0 := by rfl

@[simp, grind =]
theorem wordOneEquivBool_symm_apply (b : Bool) (i : Fin 1) :
    wordOneEquivBool.symm b i = b := by rfl

/-- Space of `(S, w)`-memory tables `Fin S → Word w`. -/
abbrev Memory (S w : ℕ) : Type := Fin S → Word w

/-- Cardinality of `(S, w)`-memory tables: `Fintype.card (Memory S w) = 2 ^ (S * w)`. -/
theorem card_memory (S w : ℕ) : Fintype.card (Memory S w) = 2 ^ (S * w) := by
  rw [Fintype.card_fun, card_word, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Canonical little-endian bijection between `Word w` and `Fin (2 ^ w)`. -/
def wordEquivFinTwoPow : (w : ℕ) → Word w ≃ Fin (2 ^ w)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      invFun := fun _ i ↦ i.elim0
      left_inv := fun u ↦ funext fun i ↦ i.elim0
      right_inv := fun v ↦ Fin.ext (by omega) }
  | w + 1 =>
    let ih := wordEquivFinTwoPow w
    { toFun := fun u ↦
        ⟨(if u 0 then 1 else 0) + 2 * (ih (Fin.tail u)).val, by
          have hlt := (ih (Fin.tail u)).isLt
          rw [Nat.pow_succ]
          cases u 0 <;> simp <;> omega⟩
      invFun := fun v ↦
        Fin.cons (decide (v.val % 2 = 1))
          (ih.symm ⟨v.val / 2, by
            have hv : v.val < 2 ^ w * 2 := by rw [← Nat.pow_succ]; exact v.isLt
            omega⟩)
      left_inv := fun u ↦ by
        have hdiv : ((if u 0 then 1 else 0) + 2 * (ih (Fin.tail u)).val) / 2 =
            (ih (Fin.tail u)).val := by
          cases u 0 <;> simp; omega
        ext i
        refine Fin.cases ?_ ?_ i
        · cases h : u 0 <;> simp [h]
        · intro j
          have harg : (⟨((if u 0 then 1 else 0) + 2 * (ih (Fin.tail u)).val) / 2,
              by rw [hdiv]; exact (ih (Fin.tail u)).isLt⟩ :
              Fin (2 ^ w)) = ih (Fin.tail u) := Fin.ext hdiv
          simp [Fin.cons_succ, harg, Fin.tail]
      right_inv := fun v ↦ Fin.ext <| by
        simp only [Fin.cons_zero, Fin.tail_cons, Equiv.apply_symm_apply]
        by_cases hp : v.val % 2 = 1
        · simp only [decide_eq_true hp, ↓reduceIte]; omega
        · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]; omega }

/-- Memory table of `S` cells storing `w`-bit words as `Fin (2 ^ w)`. -/
abbrev CellMem (S w : ℕ) : Type := Fin S → Fin (2 ^ w)

/-- Cell-probe operation: reading a cell or overwriting a cell with a word. -/
inductive ProbeOp (S w : ℕ) : Type where
  /-- Read the contents of cell `i`. -/
  | read (i : Fin S)
  /-- Overwrite cell `i` with word `v`. -/
  | write (i : Fin S) (v : Fin (2 ^ w))

/-- Response type of a cell-probe operation. -/
abbrev ProbeOp.Resp {S w : ℕ} : ProbeOp S w → Type
  | .read _ => Fin (2 ^ w)
  | .write _ _ => PUnit

/-- Stateful cell-probe query tree with mid-query reads and writes. -/
inductive ProbeTree (S w : ℕ) (α : Type) : Type where
  /-- Pure return of answer `a`. -/
  | pure (a : α)
  /-- Issue probe operation `op` and branch on its response. -/
  | liftBind (op : ProbeOp S w) (k : op.Resp → ProbeTree S w α)

/-- Stateful evaluation of a `ProbeTree` on an initial memory table `M`. -/
@[expose] def ProbeTree.eval {S w : ℕ} {α : Type} :
    ProbeTree S w α → CellMem S w → α
  | .pure a, _ => a
  | .liftBind (.read i) k, M => (k (M i)).eval M
  | .liftBind (.write i v) k, M => (k PUnit.unit).eval (Function.update M i v)

/-- Number of cell probes (reads and writes) executed by a `ProbeTree` on memory `M`. -/
@[expose] def ProbeTree.probes {S w : ℕ} {α : Type} :
    ProbeTree S w α → CellMem S w → ℕ
  | .pure _, _ => 0
  | .liftBind (.read i) k, M => 1 + (k (M i)).probes M
  | .liftBind (.write i v) k, M => 1 + (k PUnit.unit).probes (Function.update M i v)

/-- Cellwise equivalence between `Memory S w` and `CellMem S w`. -/
def memoryEquivMem (S w : ℕ) : Memory S w ≃ CellMem S w :=
  Equiv.arrowCongr (Equiv.refl (Fin S)) (wordEquivFinTwoPow w)

/-- Zero-pad a `w`-bit word to `w'` bits (`w ≤ w'`). -/
def padWord {w w' : ℕ} (_hw : w ≤ w') (u : Word w) : Word w' :=
  fun j ↦ if hj : j.val < w then u ⟨j.val, hj⟩ else false

@[simp, grind =]
theorem padWord_castLE {w w' : ℕ} (hw : w ≤ w') (u : Word w) (j : Fin w) :
    padWord hw u (Fin.castLE hw j) = u j := by
  simp [padWord, j.isLt]

/-- Project a `w'`-bit word onto its `w`-bit prefix (`w ≤ w'`). -/
def projWord {w w' : ℕ} (hw : w ≤ w') (v : Word w') : Word w :=
  fun j ↦ v (Fin.castLE hw j)

@[simp, grind =]
theorem projWord_padWord {w w' : ℕ} (hw : w ≤ w') (u : Word w) :
    projWord hw (padWord hw u) = u := by
  funext j
  simp [projWord]

theorem surjective_projWord {w w' : ℕ} (hw : w ≤ w') :
    Function.Surjective (projWord hw) :=
  fun u ↦ ⟨padWord hw u, projWord_padWord hw u⟩

/-- Zero-pad an `(S, w)`-memory table to `S'` cells (`S ≤ S'`). -/
def padMemory {S S' w : ℕ} (_hS : S ≤ S') (M : Memory S w) : Memory S' w :=
  fun i ↦ if hi : i.val < S then M ⟨i.val, hi⟩ else fun _ ↦ false

@[simp, grind =]
theorem padMemory_castLE {S S' w : ℕ} (hS : S ≤ S') (M : Memory S w) (i : Fin S) :
    padMemory hS M (Fin.castLE hS i) = M i := by
  simp [padMemory, i.isLt]

end WordsAndMemory

/-! ### 3. Adaptive Static Cell-Probe Data Structures and `ProbeTree` Bridge -/

section AdaptiveModel

/-- Adaptive deterministic static `(S, w)`-cell-probe data structure with input domain `Input`,
query domain `Query`, and output domain `Output`. -/
@[ext]
structure StaticScheme (Input : Type*) (Query : Type*) (Output : Type*) (S w : ℕ) where
  /-- Deterministic preprocessing map constructing an `S`-cell table of `w`-bit words. -/
  preprocess : Input → Memory S w
  /-- Adaptive deterministic query decision tree executed on query `q`. -/
  queryTree : Query → DTree (Fin S) (Word w) Output

variable {Input Query Output : Type*} {S w : ℕ}

/-- Output answer produced by `D` on input `x` and query `q`. -/
def StaticScheme.ans (D : StaticScheme Input Query Output S w) (x : Input) (q : Query) : Output :=
  (D.queryTree q).eval (D.preprocess x)

theorem StaticScheme.ans_apply (D : StaticScheme Input Query Output S w) (x : Input) (q : Query) :
    D.ans x q = (D.queryTree q).eval (D.preprocess x) := by rfl

@[simp, grind =]
theorem StaticScheme.ans_mk (preprocess : Input → Memory S w)
    (queryTree : Query → DTree (Fin S) (Word w) Output) (x : Input) (q : Query) :
    (StaticScheme.mk preprocess queryTree).ans x q = (queryTree q).eval (preprocess x) := by rfl

/-- Number of cell probes made along the execution path of `D` on input `x` and query `q`. -/
def StaticScheme.probes (D : StaticScheme Input Query Output S w) (x : Input) (q : Query) : ℕ :=
  (D.queryTree q).cost (D.preprocess x)

theorem StaticScheme.probes_apply (D : StaticScheme Input Query Output S w)
    (x : Input) (q : Query) :
    D.probes x q = (D.queryTree q).cost (D.preprocess x) := by rfl

@[simp, grind =]
theorem StaticScheme.probes_mk (preprocess : Input → Memory S w)
    (queryTree : Query → DTree (Fin S) (Word w) Output) (x : Input) (q : Query) :
    (StaticScheme.mk preprocess queryTree).probes x q = (queryTree q).cost (preprocess x) := by rfl

/-- `D` solves `prob : Input → Query → Output` if `D.ans x q = prob x q` for all `x` and `q`. -/
def StaticScheme.Solves (D : StaticScheme Input Query Output S w)
    (prob : Input → Query → Output) : Prop :=
  ∀ x q, D.ans x q = prob x q

theorem StaticScheme.solves_iff {D : StaticScheme Input Query Output S w}
    {prob : Input → Query → Output} :
    D.Solves prob ↔ ∀ x q, D.ans x q = prob x q := by rfl

/-- `D` operates within `T` probes if `D.probes x q ≤ T` on every input `x` and query `q`. -/
def StaticScheme.WithinProbes (D : StaticScheme Input Query Output S w) (T : ℕ) : Prop :=
  ∀ x q, D.probes x q ≤ T

theorem StaticScheme.withinProbes_iff {D : StaticScheme Input Query Output S w} {T : ℕ} :
    D.WithinProbes T ↔ ∀ x q, D.probes x q ≤ T := by rfl

theorem StaticScheme.WithinProbes.mono {D : StaticScheme Input Query Output S w} {T T' : ℕ}
    (hD : D.WithinProbes T) (hT : T ≤ T') : D.WithinProbes T' :=
  fun x q ↦ (hD x q).trans hT

/-- `D` has worst-case decision-tree depth at most `T` if `(D.queryTree q).depth ≤ T` for all
`q`. -/
def StaticScheme.HasTreeDepthLE (D : StaticScheme Input Query Output S w) (T : ℕ) : Prop :=
  ∀ q, (D.queryTree q).depth ≤ T

theorem StaticScheme.hasTreeDepthLE_iff {D : StaticScheme Input Query Output S w} {T : ℕ} :
    D.HasTreeDepthLE T ↔ ∀ q, (D.queryTree q).depth ≤ T := by rfl

theorem StaticScheme.HasTreeDepthLE.mono {D : StaticScheme Input Query Output S w} {T T' : ℕ}
    (hD : D.HasTreeDepthLE T) (hT : T ≤ T') : D.HasTreeDepthLE T' :=
  fun q ↦ (hD q).trans hT

/-- Any static scheme of worst-case tree depth at most `T` operates within `T` probes. -/
theorem StaticScheme.HasTreeDepthLE.withinProbes {D : StaticScheme Input Query Output S w} {T : ℕ}
    (hD : D.HasTreeDepthLE T) : D.WithinProbes T :=
  fun x q ↦ ((D.queryTree q).cost_le_depth (D.preprocess x)).trans (hD q)

/-- Depth-`T` truncation of a static cell-probe scheme. -/
def StaticScheme.truncate (D : StaticScheme Input Query Output S w) (T : ℕ)
    (defaultOut : Output) : StaticScheme Input Query Output S w where
  preprocess := D.preprocess
  queryTree q := (D.queryTree q).truncate T defaultOut

@[simp, grind =]
theorem StaticScheme.truncate_preprocess (D : StaticScheme Input Query Output S w) (T : ℕ)
    (defaultOut : Output) :
    (D.truncate T defaultOut).preprocess = D.preprocess := by rfl

@[simp, grind =]
theorem StaticScheme.truncate_queryTree (D : StaticScheme Input Query Output S w) (T : ℕ)
    (defaultOut : Output) (q : Query) :
    (D.truncate T defaultOut).queryTree q = (D.queryTree q).truncate T defaultOut := by rfl

/-- `D.truncate T defaultOut` has worst-case tree depth at most `T`. -/
theorem StaticScheme.hasTreeDepthLE_truncate (D : StaticScheme Input Query Output S w) (T : ℕ)
    (defaultOut : Output) :
    (D.truncate T defaultOut).HasTreeDepthLE T :=
  fun q ↦ (D.queryTree q).depth_truncate_le T defaultOut

/-- `D.truncate T defaultOut` operates within `T` probes. -/
theorem StaticScheme.withinProbes_truncate (D : StaticScheme Input Query Output S w) (T : ℕ)
    (defaultOut : Output) :
    (D.truncate T defaultOut).WithinProbes T :=
  (D.hasTreeDepthLE_truncate T defaultOut).withinProbes

/-- Whenever `D.probes x q ≤ T`, `D.truncate T defaultOut` returns the exact same answer. -/
theorem StaticScheme.truncate_ans_of_probes_le {D : StaticScheme Input Query Output S w} {T : ℕ}
    (defaultOut : Output) {x : Input} {q : Query} (h : D.probes x q ≤ T) :
    (D.truncate T defaultOut).ans x q = D.ans x q :=
  DTree.eval_truncate_eq_of_cost_le h

/-- If `D` solves `prob` within `T` probes, `D.truncate T defaultOut` solves `prob`. -/
theorem StaticScheme.solves_truncate {D : StaticScheme Input Query Output S w}
    {prob : Input → Query → Output} {T : ℕ} (defaultOut : Output)
    (hSolves : D.Solves prob) (hProbes : D.WithinProbes T) :
    (D.truncate T defaultOut).Solves prob :=
  fun x q ↦ (D.truncate_ans_of_probes_le defaultOut (hProbes x q)).trans (hSolves x q)

/-- Simulate a stateful `ProbeTree` (which may perform mid-query cell writes) by a
pure read-only `DTree` tracking local cell overwrites in an accumulator `ov : Fin S → Option _`. -/
private def probeTreeToDTreeAux {α : Type} :
    ProbeTree S w α → (Fin S → Option (Fin (2 ^ w))) → DTree (Fin S) (Word w) α
  | .pure a, _ => .leaf a
  | .liftBind (.read i) k, ov =>
      match ov i with
      | some v => probeTreeToDTreeAux (k v) ov
      | none => .node i fun u ↦ probeTreeToDTreeAux (k (wordEquivFinTwoPow w u)) ov
  | .liftBind (.write i v) k, ov =>
      probeTreeToDTreeAux (k PUnit.unit) (Function.update ov i (some v))

private lemma eval_probeTreeToDTreeAux {α : Type} (t : ProbeTree S w α)
    (ov : Fin S → Option (Fin (2 ^ w))) (M : Memory S w) :
    (probeTreeToDTreeAux t ov).eval M =
      ProbeTree.eval t (fun i ↦ (ov i).getD (memoryEquivMem S w M i)) := by
  induction t generalizing ov with
  | pure a => rw [probeTreeToDTreeAux, DTree.eval_leaf]; rfl
  | liftBind q cont ih =>
    cases q with
    | read i =>
      rw [probeTreeToDTreeAux]
      change (match ov i with
          | some v => probeTreeToDTreeAux (cont v) ov
          | none => .node i fun u ↦ probeTreeToDTreeAux (cont (wordEquivFinTwoPow w u)) ov).eval M =
        ProbeTree.eval (cont ((ov i).getD (memoryEquivMem S w M i)))
          (fun j ↦ (ov j).getD (memoryEquivMem S w M j))
      cases hov : ov i with
      | none =>
        dsimp only
        rw [DTree.eval_node, ih]
        rfl
      | some v =>
        dsimp only
        rw [ih]
        rfl
    | write i v =>
      rw [probeTreeToDTreeAux, ih]
      change ProbeTree.eval (cont PUnit.unit) _ =
        ProbeTree.eval (cont PUnit.unit)
          (Function.update (fun j ↦ (ov j).getD (memoryEquivMem S w M j)) i v)
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]

private lemma cost_probeTreeToDTreeAux_le {α : Type} (t : ProbeTree S w α)
    (ov : Fin S → Option (Fin (2 ^ w))) (M : Memory S w) :
    (probeTreeToDTreeAux t ov).cost M ≤
      ProbeTree.probes t (fun i ↦ (ov i).getD (memoryEquivMem S w M i)) := by
  induction t generalizing ov with
  | pure a => simp [probeTreeToDTreeAux]
  | liftBind q cont ih =>
    cases q with
    | read i =>
      rw [probeTreeToDTreeAux]
      change (match ov i with
          | some v => probeTreeToDTreeAux (cont v) ov
          | none => .node i fun u ↦ probeTreeToDTreeAux (cont (wordEquivFinTwoPow w u)) ov).cost M ≤
        1 + ProbeTree.probes (cont ((ov i).getD (memoryEquivMem S w M i)))
          (fun j ↦ (ov j).getD (memoryEquivMem S w M j))
      cases hov : ov i with
      | none =>
        dsimp only
        rw [DTree.cost_node]
        exact Nat.add_le_add_left (ih (wordEquivFinTwoPow w (M i)) ov) 1
      | some v =>
        dsimp only [Option.getD_some]
        have hstep := ih v ov
        omega
    | write i v =>
      rw [probeTreeToDTreeAux]
      change (probeTreeToDTreeAux (cont PUnit.unit) (Function.update ov i (some v))).cost M ≤
        1 + ProbeTree.probes (cont PUnit.unit)
          (Function.update (fun j ↦ (ov j).getD (memoryEquivMem S w M j)) i v)
      have hstep := ih PUnit.unit (Function.update ov i (some v))
      have hmem : (fun j ↦ (Function.update ov i (some v) j).getD (memoryEquivMem S w M j)) =
          Function.update (fun j ↦ (ov j).getD (memoryEquivMem S w M j)) i v := by
        funext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
      rw [hmem] at hstep
      omega

/-- Convert any stateful `ProbeTree S w α` into a pure read-only `DTree` with
identical output and no greater probe cost. -/
def DTree.ofProbeTree {α : Type} (t : ProbeTree S w α) :
    DTree (Fin S) (Word w) α :=
  probeTreeToDTreeAux t (fun _ ↦ none)

/-- Convert a `ProbeTree`-based static data structure `(preprocess, queryTree)` into a
`StaticScheme`. -/
def StaticScheme.ofProbeTrees {In Q Out : Type}
    (preprocess : In → CellMem S w)
    (queryTree : Q → ProbeTree S w Out) :
    StaticScheme In Q Out S w where
  preprocess x := (memoryEquivMem S w).symm (preprocess x)
  queryTree q := DTree.ofProbeTree (queryTree q)

/-- `StaticScheme.ofProbeTrees` evaluates identically to `(queryTree q).eval (preprocess x)`. -/
@[simp, grind =]
theorem StaticScheme.ans_ofProbeTrees {In Q Out : Type}
    (preprocess : In → CellMem S w)
    (queryTree : Q → ProbeTree S w Out) (x : In) (q : Q) :
    (StaticScheme.ofProbeTrees preprocess queryTree).ans x q =
      (queryTree q).eval (preprocess x) := by
  rw [StaticScheme.ans_apply]
  dsimp only [StaticScheme.ofProbeTrees, DTree.ofProbeTree]
  rw [eval_probeTreeToDTreeAux]
  simp

/-- `StaticScheme.ofProbeTrees` never uses more probes than `(queryTree q).probes (preprocess x)`.
-/
theorem StaticScheme.probes_ofProbeTrees_le {In Q Out : Type}
    (preprocess : In → CellMem S w)
    (queryTree : Q → ProbeTree S w Out) (x : In) (q : Q) :
    (StaticScheme.ofProbeTrees preprocess queryTree).probes x q ≤
      (queryTree q).probes (preprocess x) := by
  rw [StaticScheme.probes_apply]
  dsimp only [StaticScheme.ofProbeTrees, DTree.ofProbeTree]
  simpa using cost_probeTreeToDTreeAux_le (queryTree q) (fun _ ↦ none)
    ((memoryEquivMem S w).symm (preprocess x))

end AdaptiveModel

/-! ### 4. Non-Adaptive Static Cell-Probe Data Structures and Adaptive Embedding -/

section NonAdaptiveModel

/-- Non-adaptive deterministic static `(S, w, T)`-cell-probe data structure in which each query `q`
deterministically specifies a finite set `probeCells q` of at most `T` memory addresses and decodes
the answer from the words stored in those addresses. -/
@[ext]
structure NonAdaptiveScheme (Input : Type*) (Query : Type*) (Output : Type*)
    (S w T : ℕ) where
  /-- Deterministic preprocessing map constructing an `S`-cell table of `w`-bit words. -/
  preprocess : Input → Memory S w
  /-- Fixed finite subset of memory cell addresses probed on query `q`. -/
  probeCells : Query → Finset (Fin S)
  /-- Every query probes at most `T` distinct memory cells. -/
  card_probeCells_le : ∀ q, (probeCells q).card ≤ T
  /-- Local decoding map computing the output from the words stored at `probeCells q`. -/
  decode : (q : Query) → (↥(probeCells q : Set (Fin S)) → Word w) → Output

variable {Input Query Output : Type*} {S w T : ℕ}

/-- Output answer produced by a non-adaptive scheme `D` on input `x` and query `q`. -/
def NonAdaptiveScheme.ans (D : NonAdaptiveScheme Input Query Output S w T)
    (x : Input) (q : Query) : Output :=
  D.decode q fun c ↦ D.preprocess x c.val

theorem NonAdaptiveScheme.ans_apply (D : NonAdaptiveScheme Input Query Output S w T)
    (x : Input) (q : Query) :
    D.ans x q = D.decode q fun c ↦ D.preprocess x c.val := by rfl

@[simp, grind =]
theorem NonAdaptiveScheme.ans_mk (preprocess : Input → Memory S w)
    (probeCells : Query → Finset (Fin S)) (hcard : ∀ q, (probeCells q).card ≤ T)
    (decode : (q : Query) → (↥(probeCells q : Set (Fin S)) → Word w) → Output)
    (x : Input) (q : Query) :
    (NonAdaptiveScheme.mk preprocess probeCells hcard decode).ans x q =
      decode q fun c ↦ preprocess x c.val := by rfl

/-- `D` solves `prob : Input → Query → Output` if `D.ans x q = prob x q` for all `x` and `q`. -/
def NonAdaptiveScheme.Solves (D : NonAdaptiveScheme Input Query Output S w T)
    (prob : Input → Query → Output) : Prop :=
  ∀ x q, D.ans x q = prob x q

theorem NonAdaptiveScheme.solves_iff {D : NonAdaptiveScheme Input Query Output S w T}
    {prob : Input → Query → Output} :
    D.Solves prob ↔ ∀ x q, D.ans x q = prob x q := by rfl

/-- Construct a non-adaptive `(S, w, T)`-scheme from an ordered `T`-tuple probe schedule
`probeTuple : Query → Fin T → Fin S` and tuple decoder `decodeTuple`. -/
def NonAdaptiveScheme.ofTuple
    (preprocess : Input → Memory S w)
    (probeTuple : Query → Fin T → Fin S)
    (decodeTuple : Query → (Fin T → Word w) → Output) :
    NonAdaptiveScheme Input Query Output S w T where
  preprocess := preprocess
  probeCells q := Finset.univ.image (probeTuple q)
  card_probeCells_le _ := Finset.card_image_le.trans (by simp)
  decode q ρ := decodeTuple q fun j ↦
    ρ ⟨probeTuple q j, Finset.mem_image_of_mem (probeTuple q) (Finset.mem_univ j)⟩

@[simp, grind =]
theorem NonAdaptiveScheme.ofTuple_preprocess
    (preprocess : Input → Memory S w)
    (probeTuple : Query → Fin T → Fin S)
    (decodeTuple : Query → (Fin T → Word w) → Output) :
    (NonAdaptiveScheme.ofTuple preprocess probeTuple decodeTuple).preprocess = preprocess := by rfl

@[simp, grind =]
theorem NonAdaptiveScheme.ofTuple_probeCells
    (preprocess : Input → Memory S w)
    (probeTuple : Query → Fin T → Fin S)
    (decodeTuple : Query → (Fin T → Word w) → Output) (q : Query) :
    (NonAdaptiveScheme.ofTuple preprocess probeTuple decodeTuple).probeCells q =
      Finset.univ.image (probeTuple q) := by rfl

@[simp, grind =]
theorem NonAdaptiveScheme.ofTuple_ans
    (preprocess : Input → Memory S w)
    (probeTuple : Query → Fin T → Fin S)
    (decodeTuple : Query → (Fin T → Word w) → Output) (x : Input) (q : Query) :
    (NonAdaptiveScheme.ofTuple preprocess probeTuple decodeTuple).ans x q =
      decodeTuple q fun j ↦ preprocess x (probeTuple q j) := by rfl

/-- Canonical embedding of a non-adaptive `(S, w, T)`-scheme into an adaptive `StaticScheme` that
probes `D.probeCells q` in increasing address order. -/
def NonAdaptiveScheme.toStaticScheme
    (D : NonAdaptiveScheme Input Query Output S w T) :
    StaticScheme Input Query Output S w where
  preprocess := D.preprocess
  queryTree q :=
    DTree.ofList ((D.probeCells q).sort (· ≤ ·)) fun ρ ↦
      D.decode q fun ⟨i, hi⟩ ↦ ρ ⟨i, (Finset.mem_sort (· ≤ ·)).mpr hi⟩

@[simp, grind =]
theorem NonAdaptiveScheme.toStaticScheme_preprocess
    (D : NonAdaptiveScheme Input Query Output S w T) :
    D.toStaticScheme.preprocess = D.preprocess := by rfl

/-- `D.toStaticScheme` computes the exact same answer as `D` on every input and query. -/
@[simp, grind =]
theorem NonAdaptiveScheme.toStaticScheme_ans
    (D : NonAdaptiveScheme Input Query Output S w T) (x : Input) (q : Query) :
    D.toStaticScheme.ans x q = D.ans x q := by
  simp [NonAdaptiveScheme.toStaticScheme, NonAdaptiveScheme.ans_apply]

/-- `D.toStaticScheme` makes `(D.probeCells q).card` probes on `(x, q)`. -/
@[simp, grind =]
theorem NonAdaptiveScheme.toStaticScheme_probes
    (D : NonAdaptiveScheme Input Query Output S w T) (x : Input) (q : Query) :
    D.toStaticScheme.probes x q = (D.probeCells q).card := by
  simp [NonAdaptiveScheme.toStaticScheme]

/-- The decision tree of `D.toStaticScheme` on `q` has worst-case depth `(D.probeCells q).card`. -/
@[simp, grind =]
theorem NonAdaptiveScheme.depth_toStaticScheme_queryTree
    (D : NonAdaptiveScheme Input Query Output S w T) (q : Query) :
    (D.toStaticScheme.queryTree q).depth = (D.probeCells q).card := by
  have : Nonempty (Word w) := ⟨fun _ ↦ false⟩
  simp [NonAdaptiveScheme.toStaticScheme]

/-- `D.toStaticScheme` has worst-case tree depth at most `T`. -/
theorem NonAdaptiveScheme.hasTreeDepthLE_toStaticScheme
    (D : NonAdaptiveScheme Input Query Output S w T) :
    D.toStaticScheme.HasTreeDepthLE T := by
  intro q
  rw [D.depth_toStaticScheme_queryTree]
  exact D.card_probeCells_le q

/-- `D.toStaticScheme` operates within `T` probes. -/
theorem NonAdaptiveScheme.withinProbes_toStaticScheme
    (D : NonAdaptiveScheme Input Query Output S w T) :
    D.toStaticScheme.WithinProbes T :=
  D.hasTreeDepthLE_toStaticScheme.withinProbes

/-- `D.toStaticScheme` solves `prob` iff `D` solves `prob`. -/
theorem NonAdaptiveScheme.solves_toStaticScheme_iff
    {D : NonAdaptiveScheme Input Query Output S w T}
    {prob : Input → Query → Output} :
    D.toStaticScheme.Solves prob ↔ D.Solves prob := by
  simp [StaticScheme.Solves, NonAdaptiveScheme.Solves]

end NonAdaptiveModel

/-! ### 5. Parameter Monotonicity, Reduction Pullbacks, and Sequential Full-Table Reader -/

section MonotonicityAndPullback

variable {Input Query Output In₁ In₂ Q₁ Q₂ Out₁ Out₂ : Type*} {S S' w w' T T' : ℕ}

/-- Lift an adaptive `(S, w)`-scheme to a larger cell count `S' ≥ S` via zero-padded memory. -/
def StaticScheme.monoSpace (hS : S ≤ S') (D : StaticScheme Input Query Output S w) :
    StaticScheme Input Query Output S' w where
  preprocess x := padMemory hS (D.preprocess x)
  queryTree q := (D.queryTree q).relabel (Fin.castLE hS) id id

@[simp, grind =]
theorem StaticScheme.monoSpace_ans (hS : S ≤ S') (D : StaticScheme Input Query Output S w)
    (x : Input) (q : Query) :
    (D.monoSpace hS).ans x q = D.ans x q := by
  simp [StaticScheme.monoSpace, StaticScheme.ans_apply]

@[simp, grind =]
theorem StaticScheme.monoSpace_probes (hS : S ≤ S') (D : StaticScheme Input Query Output S w)
    (x : Input) (q : Query) :
    (D.monoSpace hS).probes x q = D.probes x q := by
  simp [StaticScheme.monoSpace, StaticScheme.probes_apply]

@[simp, grind =]
theorem StaticScheme.depth_monoSpace_queryTree (hS : S ≤ S')
    (D : StaticScheme Input Query Output S w) (q : Query) :
    ((D.monoSpace hS).queryTree q).depth = (D.queryTree q).depth :=
  (D.queryTree q).depth_relabel_of_surjective (Fin.castLE hS) Function.surjective_id id

theorem StaticScheme.solves_monoSpace_iff (hS : S ≤ S')
    {D : StaticScheme Input Query Output S w} {prob : Input → Query → Output} :
    (D.monoSpace hS).Solves prob ↔ D.Solves prob := by
  simp [StaticScheme.Solves]

theorem StaticScheme.withinProbes_monoSpace_iff (hS : S ≤ S')
    {D : StaticScheme Input Query Output S w} {T : ℕ} :
    (D.monoSpace hS).WithinProbes T ↔ D.WithinProbes T := by
  simp [StaticScheme.WithinProbes]

/-- Lift an adaptive `(S, w)`-scheme to a larger word width `w' ≥ w`. -/
def StaticScheme.monoWord (hw : w ≤ w') (D : StaticScheme Input Query Output S w) :
    StaticScheme Input Query Output S w' where
  preprocess x i := padWord hw (D.preprocess x i)
  queryTree q := (D.queryTree q).relabel id (projWord hw) id

@[simp, grind =]
theorem StaticScheme.monoWord_ans (hw : w ≤ w') (D : StaticScheme Input Query Output S w)
    (x : Input) (q : Query) :
    (D.monoWord hw).ans x q = D.ans x q := by
  simp [StaticScheme.monoWord, StaticScheme.ans_apply]

@[simp, grind =]
theorem StaticScheme.monoWord_probes (hw : w ≤ w') (D : StaticScheme Input Query Output S w)
    (x : Input) (q : Query) :
    (D.monoWord hw).probes x q = D.probes x q := by
  simp [StaticScheme.monoWord, StaticScheme.probes_apply]

@[simp, grind =]
theorem StaticScheme.depth_monoWord_queryTree (hw : w ≤ w')
    (D : StaticScheme Input Query Output S w) (q : Query) :
    ((D.monoWord hw).queryTree q).depth = (D.queryTree q).depth :=
  (D.queryTree q).depth_relabel_of_surjective id (surjective_projWord hw) id

theorem StaticScheme.solves_monoWord_iff (hw : w ≤ w')
    {D : StaticScheme Input Query Output S w} {prob : Input → Query → Output} :
    (D.monoWord hw).Solves prob ↔ D.Solves prob := by
  simp [StaticScheme.Solves]

theorem StaticScheme.withinProbes_monoWord_iff (hw : w ≤ w')
    {D : StaticScheme Input Query Output S w} {T : ℕ} :
    (D.monoWord hw).WithinProbes T ↔ D.WithinProbes T := by
  simp [StaticScheme.WithinProbes]

/-- Lift a non-adaptive `(S, w, T)`-scheme to a larger cell count `S' ≥ S`. -/
def NonAdaptiveScheme.monoSpace (hS : S ≤ S')
    (D : NonAdaptiveScheme Input Query Output S w T) :
    NonAdaptiveScheme Input Query Output S' w T where
  preprocess x := padMemory hS (D.preprocess x)
  probeCells q := (D.probeCells q).map ⟨Fin.castLE hS, Fin.castLE_injective hS⟩
  card_probeCells_le q := by rw [Finset.card_map]; exact D.card_probeCells_le q
  decode q ρ := D.decode q fun ⟨i, hi⟩ ↦
    ρ ⟨Fin.castLE hS i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩

@[simp, grind =]
theorem NonAdaptiveScheme.monoSpace_ans (hS : S ≤ S')
    (D : NonAdaptiveScheme Input Query Output S w T) (x : Input) (q : Query) :
    (D.monoSpace hS).ans x q = D.ans x q := by
  dsimp [NonAdaptiveScheme.monoSpace, NonAdaptiveScheme.ans]
  congr 1; funext ⟨i, _⟩
  exact padMemory_castLE hS (D.preprocess x) i

/-- Lift a non-adaptive `(S, w, T)`-scheme to a larger word width `w' ≥ w`. -/
def NonAdaptiveScheme.monoWord (hw : w ≤ w')
    (D : NonAdaptiveScheme Input Query Output S w T) :
    NonAdaptiveScheme Input Query Output S w' T where
  preprocess x i := padWord hw (D.preprocess x i)
  probeCells := D.probeCells
  card_probeCells_le := D.card_probeCells_le
  decode q ρ := D.decode q fun c ↦ projWord hw (ρ c)

@[simp, grind =]
theorem NonAdaptiveScheme.monoWord_ans (hw : w ≤ w')
    (D : NonAdaptiveScheme Input Query Output S w T) (x : Input) (q : Query) :
    (D.monoWord hw).ans x q = D.ans x q := by
  simp [NonAdaptiveScheme.monoWord, NonAdaptiveScheme.ans]

/-- Lift a non-adaptive `(S, w, T)`-scheme to a larger probe budget `T' ≥ T`. -/
def NonAdaptiveScheme.monoProbes (hT : T ≤ T')
    (D : NonAdaptiveScheme Input Query Output S w T) :
    NonAdaptiveScheme Input Query Output S w T' where
  preprocess := D.preprocess
  probeCells := D.probeCells
  card_probeCells_le q := (D.card_probeCells_le q).trans hT
  decode := D.decode

@[simp, grind =]
theorem NonAdaptiveScheme.monoProbes_ans (hT : T ≤ T')
    (D : NonAdaptiveScheme Input Query Output S w T) (x : Input) (q : Query) :
    (D.monoProbes hT).ans x q = D.ans x q := by rfl

/-- Pull back an adaptive `(S, w)`-scheme along a single-query reduction `(fIn, fQ, fOut)`. -/
def StaticScheme.pullback (fIn : In₁ → In₂) (fQ : Q₁ → Q₂) (fOut : Q₁ → Out₂ → Out₁)
    (D : StaticScheme In₂ Q₂ Out₂ S w) :
    StaticScheme In₁ Q₁ Out₁ S w where
  preprocess x := D.preprocess (fIn x)
  queryTree q := (D.queryTree (fQ q)).relabel id id (fOut q)

@[simp, grind =]
theorem StaticScheme.pullback_ans (fIn : In₁ → In₂) (fQ : Q₁ → Q₂) (fOut : Q₁ → Out₂ → Out₁)
    (D : StaticScheme In₂ Q₂ Out₂ S w) (x : In₁) (q : Q₁) :
    (D.pullback fIn fQ fOut).ans x q = fOut q (D.ans (fIn x) (fQ q)) := by
  simp [StaticScheme.pullback, StaticScheme.ans_apply]

@[simp, grind =]
theorem StaticScheme.pullback_probes (fIn : In₁ → In₂) (fQ : Q₁ → Q₂) (fOut : Q₁ → Out₂ → Out₁)
    (D : StaticScheme In₂ Q₂ Out₂ S w) (x : In₁) (q : Q₁) :
    (D.pullback fIn fQ fOut).probes x q = D.probes (fIn x) (fQ q) := by
  simp [StaticScheme.pullback, StaticScheme.probes_apply]

@[simp, grind =]
theorem StaticScheme.depth_pullback_queryTree (fIn : In₁ → In₂) (fQ : Q₁ → Q₂)
    (fOut : Q₁ → Out₂ → Out₁) (D : StaticScheme In₂ Q₂ Out₂ S w) (q : Q₁) :
    ((D.pullback fIn fQ fOut).queryTree q).depth = (D.queryTree (fQ q)).depth :=
  (D.queryTree (fQ q)).depth_relabel_of_surjective id Function.surjective_id (fOut q)

theorem StaticScheme.hasTreeDepthLE_pullback (fIn : In₁ → In₂) (fQ : Q₁ → Q₂)
    (fOut : Q₁ → Out₂ → Out₁) {D : StaticScheme In₂ Q₂ Out₂ S w} {T : ℕ}
    (hD : D.HasTreeDepthLE T) :
    (D.pullback fIn fQ fOut).HasTreeDepthLE T := by
  intro q; rw [D.depth_pullback_queryTree]; exact hD (fQ q)

theorem StaticScheme.withinProbes_pullback (fIn : In₁ → In₂) (fQ : Q₁ → Q₂)
    (fOut : Q₁ → Out₂ → Out₁) {D : StaticScheme In₂ Q₂ Out₂ S w} {T : ℕ}
    (hD : D.WithinProbes T) :
    (D.pullback fIn fQ fOut).WithinProbes T :=
  fun x q ↦ (D.pullback_probes fIn fQ fOut x q).trans_le (hD (fIn x) (fQ q))

/-- If `(fIn, fQ, fOut)` reduces `prob₁` to `prob₂` and `D` solves `prob₂`, then
`D.pullback fIn fQ fOut` solves `prob₁`. -/
theorem StaticScheme.solves_pullback {fIn : In₁ → In₂} {fQ : Q₁ → Q₂} {fOut : Q₁ → Out₂ → Out₁}
    {prob₁ : In₁ → Q₁ → Out₁} {prob₂ : In₂ → Q₂ → Out₂}
    (hRed : ∀ x q, fOut q (prob₂ (fIn x) (fQ q)) = prob₁ x q)
    {D : StaticScheme In₂ Q₂ Out₂ S w} (hD : D.Solves prob₂) :
    (D.pullback fIn fQ fOut).Solves prob₁ := by
  intro x q; rw [D.pullback_ans, hD (fIn x) (fQ q), hRed x q]

/-- Pull back a non-adaptive `(S, w, T)`-scheme along a single-query reduction `(fIn, fQ, fOut)`. -/
def NonAdaptiveScheme.pullback (fIn : In₁ → In₂) (fQ : Q₁ → Q₂) (fOut : Q₁ → Out₂ → Out₁)
    (D : NonAdaptiveScheme In₂ Q₂ Out₂ S w T) :
    NonAdaptiveScheme In₁ Q₁ Out₁ S w T where
  preprocess x := D.preprocess (fIn x)
  probeCells q := D.probeCells (fQ q)
  card_probeCells_le q := D.card_probeCells_le (fQ q)
  decode q ρ := fOut q (D.decode (fQ q) ρ)

@[simp, grind =]
theorem NonAdaptiveScheme.pullback_ans (fIn : In₁ → In₂) (fQ : Q₁ → Q₂)
    (fOut : Q₁ → Out₂ → Out₁) (D : NonAdaptiveScheme In₂ Q₂ Out₂ S w T)
    (x : In₁) (q : Q₁) :
    (D.pullback fIn fQ fOut).ans x q = fOut q (D.ans (fIn x) (fQ q)) := by rfl

theorem NonAdaptiveScheme.solves_pullback {fIn : In₁ → In₂} {fQ : Q₁ → Q₂}
    {fOut : Q₁ → Out₂ → Out₁} {prob₁ : In₁ → Q₁ → Out₁} {prob₂ : In₂ → Q₂ → Out₂}
    (hRed : ∀ x q, fOut q (prob₂ (fIn x) (fQ q)) = prob₁ x q)
    {D : NonAdaptiveScheme In₂ Q₂ Out₂ S w T} (hD : D.Solves prob₂) :
    (D.pullback fIn fQ fOut).Solves prob₁ := by
  intro x q; rw [D.pullback_ans, hD (fIn x) (fQ q), hRed x q]

/-- Replace every query tree of `D` by a sequential depth-`S` tree reading all `S` cells in order
and evaluating `D`'s original query tree on the reconstructed memory table. -/
def StaticScheme.readAll (D : StaticScheme Input Query Output S w) :
    StaticScheme Input Query Output S w where
  preprocess := D.preprocess
  queryTree q :=
    DTree.ofList (List.finRange S) fun ρ ↦
      (D.queryTree q).eval fun i ↦ ρ ⟨i, List.mem_finRange i⟩

@[simp, grind =]
theorem StaticScheme.readAll_ans (D : StaticScheme Input Query Output S w) (x : Input) (q : Query) :
    D.readAll.ans x q = D.ans x q := by
  simp [StaticScheme.readAll, StaticScheme.ans_apply]

@[simp, grind =]
theorem StaticScheme.readAll_probes (D : StaticScheme Input Query Output S w)
    (x : Input) (q : Query) :
    D.readAll.probes x q = S := by
  simp [StaticScheme.readAll]

theorem StaticScheme.hasTreeDepthLE_readAll (D : StaticScheme Input Query Output S w) :
    D.readAll.HasTreeDepthLE S := by
  intro q
  exact (DTree.depth_ofList_le _ _).trans_eq List.length_finRange

theorem StaticScheme.withinProbes_readAll (D : StaticScheme Input Query Output S w) :
    D.readAll.WithinProbes S :=
  D.hasTreeDepthLE_readAll.withinProbes

/-- Any adaptive `(S, w)`-scheme solving `prob` within `T` probes can be converted into an
`(S, w)`-scheme solving `prob` within `min T S` probes. -/
theorem StaticScheme.exists_withinProbes_min
    {prob : Input → Query → Output} {D : StaticScheme Input Query Output S w}
    (hSolves : D.Solves prob) (hProbes : D.WithinProbes T) :
    ∃ D' : StaticScheme Input Query Output S w, D'.Solves prob ∧ D'.WithinProbes (min T S) := by
  by_cases hTS : T ≤ S
  · exact ⟨D, hSolves, by simpa [Nat.min_eq_left hTS] using hProbes⟩
  · exact ⟨D.readAll, fun x q ↦ (D.readAll_ans x q).trans (hSolves x q),
      by simpa [Nat.min_eq_right (Nat.le_of_not_ge hTS)] using D.withinProbes_readAll⟩

/-- If `prob` takes two distinct values on query `q`, any adaptive scheme solving `prob` within `T`
probes satisfies `1 ≤ T`. -/
theorem StaticScheme.one_le_probes_of_ne
    {D : StaticScheme Input Query Output S w} {prob : Input → Query → Output}
    (hSolves : D.Solves prob) (hProbes : D.WithinProbes T)
    {x₁ x₂ : Input} {q : Query} (hne : prob x₁ q ≠ prob x₂ q) :
    1 ≤ T := by
  have hp := hProbes x₁ q
  rw [StaticScheme.probes_apply] at hp
  have ha₁ := hSolves x₁ q
  have ha₂ := hSolves x₂ q
  rw [StaticScheme.ans_apply] at ha₁ ha₂
  cases htree : D.queryTree q with
  | leaf o =>
    rw [htree, DTree.eval_leaf] at ha₁ ha₂
    exact False.elim (hne (ha₁.symm.trans ha₂))
  | node i k =>
    rw [htree, DTree.cost_node] at hp
    omega

end MonotonicityAndPullback

/-! ### 6. Answer-Profile Counting Bounds and Subset-Encoding Binomial Inequalities -/

section CountingAndBinomialBounds

/-- **Global Memory-Table Counting Bound**: if an adaptive `(S, w)`-scheme `D` solves `prob`, then
across any finite input subset `s` and finite query subset `Q₀`, at most `2 ^ (S * w)` distinct
restricted answer profiles occur. -/
theorem StaticScheme.card_answerProfiles_le {Input Query Output : Type*} [DecidableEq Output]
    {S w : ℕ} {D : StaticScheme Input Query Output S w} {prob : Input → Query → Output}
    (hD : D.Solves prob) (s : Finset Input) (Q₀ : Finset Query) :
    (s.image (fun x : Input ↦ fun q : Q₀ ↦ prob x q.val)).card ≤ 2 ^ (S * w) := by
  let evalMem : Memory S w → (Q₀ → Output) := fun M q ↦ (D.queryTree q.val).eval M
  have himg : s.image (fun x : Input ↦ fun q : Q₀ ↦ prob x q.val) =
      (s.image D.preprocess).image evalMem := by
    rw [Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    funext q; exact (hD x q.val).symm
  rw [himg]
  exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (card_memory S w))

/-- **Global Answer-Function Counting Bound**: over finite `Input` and `Query` types, if an
adaptive `(S, w)`-scheme solves `prob`, at most `2 ^ (S * w)` distinct answer functions arise. -/
theorem StaticScheme.card_answerFunctions_le {Input Query Output : Type*}
    [Fintype Input] [Fintype Query] [DecidableEq Output] {S w : ℕ}
    {D : StaticScheme Input Query Output S w} {prob : Input → Query → Output}
    (hD : D.Solves prob) :
    (Finset.univ.image (fun x : Input ↦ prob x)).card ≤ 2 ^ (S * w) := by
  let evalAll : Memory S w → (Query → Output) := fun M q ↦ (D.queryTree q).eval M
  have himg : Finset.univ.image (fun x : Input ↦ prob x) =
      (Finset.univ.image D.preprocess).image evalAll := by
    rw [Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    funext q; exact (hD x q).symm
  rw [himg]
  exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (card_memory S w))

/-- **Local Cell-Set Restriction Counting Bound**: if a non-adaptive `(S, w, T)`-scheme `D` solves
`prob` and every query `q ∈ Q₀` probes only cells inside `C₀ ⊆ Fin S`, then across any finite
input subset `s`, at most `2 ^ (C₀.card * w)` distinct answer profiles on `Q₀` can occur. -/
theorem NonAdaptiveScheme.card_restrictedProfiles_le {Input Query Output : Type*}
    [DecidableEq Output] {S w T : ℕ} {D : NonAdaptiveScheme Input Query Output S w T}
    {prob : Input → Query → Output} (hD : D.Solves prob) (s : Finset Input) (Q₀ : Finset Query)
    (C₀ : Finset (Fin S)) (hC₀ : ∀ q ∈ Q₀, D.probeCells q ⊆ C₀) :
    (s.image (fun x : Input ↦ fun q : Q₀ ↦ prob x q.val)).card ≤ 2 ^ (C₀.card * w) := by
  let restrictMem : Input → (C₀ → Word w) := fun x c ↦ D.preprocess x c.val
  let localEval : (C₀ → Word w) → (Q₀ → Output) := fun μ q ↦
    D.decode q.val fun c ↦ μ ⟨c.val, hC₀ q.val q.property c.property⟩
  have himg : s.image (fun x : Input ↦ fun q : Q₀ ↦ prob x q.val) =
      (s.image restrictMem).image localEval := by
    rw [Finset.image_image]
    refine Finset.image_congr fun x _ ↦ ?_
    funext q; exact (hD x q.val).symm
  have hcardLocal : Fintype.card (C₀ → Word w) = 2 ^ (C₀.card * w) := by
    rw [Fintype.card_fun, card_word, Fintype.card_coe, ← pow_mul, mul_comm]
  rw [himg]
  exact Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq hcardLocal)

/-- The number of subsets `C ⊆ Fin S` of cardinality at most `Q` equals
`∑ j ∈ Finset.range (min Q S + 1), S.choose j`. -/
theorem card_finset_card_le_eq_sum_choose (S Q : ℕ) :
    Fintype.card {C : Finset (Fin S) // C.card ≤ Q} =
      ∑ j ∈ Finset.range (min Q S + 1), Nat.choose S j := by
  let smallSets : Finset (Finset (Fin S)) :=
    (Finset.univ : Finset (Fin S)).powerset.filter fun C ↦ C.card ≤ Q
  have hcoe : Fintype.card {C : Finset (Fin S) // C.card ≤ Q} = smallSets.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x ↦ ⟨x.val, ?_⟩, fun x ↦ ⟨x.val, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · simp [smallSets, x.property]
    · exact (Finset.mem_filter.mp x.property).2
  have hpart : smallSets =
      (Finset.range (min Q S + 1)).biUnion fun j ↦
        (Finset.univ : Finset (Fin S)).powersetCard j := by
    ext C
    simp only [smallSets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    refine ⟨fun hC ↦ ⟨C.card, ?_, rfl⟩, ?_⟩
    · have hCS : C.card ≤ S := (Finset.card_le_univ C).trans_eq (Fintype.card_fin S); omega
    · rintro ⟨_, hj, rfl⟩; omega
  have hdisj : (Finset.range (min Q S + 1) : Set ℕ).PairwiseDisjoint
      (fun j ↦ (Finset.univ : Finset (Fin S)).powersetCard j) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun C hCi hCj ↦ hij ?_
    rw [← (Finset.mem_powersetCard.mp hCi).2, ← (Finset.mem_powersetCard.mp hCj).2]
  rw [hcoe, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Subset-Encoding Binomial Sum Inequality**: for all `S, Q : ℕ` with `1 ≤ Q`,
`∑ j ∈ Finset.range (min Q S + 1), S.choose j ≤ (e * (1 + S / Q)) ^ Q`. -/
theorem sum_choose_le_exp_mul_pow (S : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ j ∈ Finset.range (min Q S + 1), Nat.choose S j : ℝ) ≤
      (Real.exp 1 * (1 + (S : ℝ) / Q)) ^ Q := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  have hQSpos : (0 : ℝ) < (Q : ℝ) + S := by positivity
  let r : ℝ := (Q : ℝ) / ((Q : ℝ) + S)
  have hrpos : 0 < r := div_pos hQpos hQSpos
  have hrle : r ≤ 1 := (div_le_one hQSpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) S])
  have hrQ_pos : 0 < r ^ Q := pow_pos hrpos Q
  have hterm : ∀ j ∈ Finset.range (min Q S + 1),
      (Nat.choose S j : ℝ) * r ^ Q ≤ (Nat.choose S j : ℝ) * r ^ j := by
    intro j hj
    have hjQ : j ≤ Q := by rw [Finset.mem_range] at hj; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hrpos.le hrle hjQ) (Nat.cast_nonneg _)
  have hsub : Finset.range (min Q S + 1) ⊆ Finset.range (S + 1) :=
    Finset.range_mono (Nat.add_le_add_right (min_le_right Q S) 1)
  have hbinom : (∑ j ∈ Finset.range (S + 1), (Nat.choose S j : ℝ) * r ^ j) = (r + 1) ^ S := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrS_le : (r + 1) ^ S ≤ Real.exp 1 ^ Q := by
    have h1 : (r + 1) ^ S ≤ (Real.exp r) ^ S :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) S
    have h2 : (Real.exp r) ^ S = Real.exp (r * S) := by rw [← Real.exp_natCast_mul]; ring_nf
    have h3 : r * S ≤ Q := by
      dsimp [r]; rw [div_mul_eq_mul_div, div_le_iff₀ hQSpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) S, hQpos]
    have h4 : Real.exp (r * S) ≤ Real.exp 1 ^ Q := by
      rw [← Real.exp_natCast_mul, mul_one]; exact Real.exp_le_exp.mpr h3
    exact (h1.trans_eq h2).trans h4
  have hmul : (∑ j ∈ Finset.range (min Q S + 1), (Nat.choose S j : ℝ)) * r ^ Q ≤
      Real.exp 1 ^ Q := by
    calc
      (∑ j ∈ Finset.range (min Q S + 1), (Nat.choose S j : ℝ)) * r ^ Q
        = ∑ j ∈ Finset.range (min Q S + 1), (Nat.choose S j : ℝ) * r ^ Q := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range (min Q S + 1), (Nat.choose S j : ℝ) * r ^ j := Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.range (S + 1), (Nat.choose S j : ℝ) * r ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (r + 1) ^ S := hbinom
      _ ≤ Real.exp 1 ^ Q := hrS_le
  have hrinv : 1 / r = 1 + (S : ℝ) / Q := by dsimp [r]; field_simp
  calc
    (∑ j ∈ Finset.range (min Q S + 1), Nat.choose S j : ℝ)
      = ((∑ j ∈ Finset.range (min Q S + 1), (Nat.choose S j : ℝ)) * r ^ Q) / r ^ Q := by
          rw [mul_div_cancel_right₀ _ hrQ_pos.ne']
    _ ≤ Real.exp 1 ^ Q / r ^ Q := div_le_div_of_nonneg_right hmul hrQ_pos.le
    _ = (Real.exp 1 * (1 / r)) ^ Q := by rw [← div_pow, div_eq_mul_one_div]
    _ = (Real.exp 1 * (1 + (S : ℝ) / Q)) ^ Q := by rw [hrinv]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
  have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hsq : (1 / 2 : ℝ) * (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
      mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add] at hsq; norm_num at hsq; exact hsq
  rw [Real.exp_neg] at hquarter
  have hmul := mul_le_mul_of_nonneg_right hquarter (show 0 ≤ 4 * Real.exp 1 by positivity)
  have hcancel : (Real.exp 1)⁻¹ * (4 * Real.exp 1) = 4 := by field_simp
  linarith

/-- **Ceiling-Logarithm Bound for Bounded-Cardinality Subset Encoding**: for all `S, Q : ℕ` with
`1 ≤ Q`, encoding a subset `C ⊆ Fin S` of size `|C| ≤ Q` requires at most
`Q * (2 + log₂ (1 + S / Q)) + 1` bits. -/
theorem clog_card_finset_card_le (S : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) :
    (Nat.clog 2 (Fintype.card {C : Finset (Fin S) // C.card ≤ Q}) : ℝ) ≤
      (Q : ℝ) * (2 + Real.logb 2 (1 + (S : ℝ) / Q)) + 1 := by
  let N₀ : ℕ := Fintype.card {C : Finset (Fin S) // C.card ≤ Q}
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  have h1S : 1 ≤ 1 + (S : ℝ) / Q := by
    have hdiv : 0 ≤ (S : ℝ) / Q := by positivity
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 + (S : ℝ) / Q) :=
    Real.logb_nonneg (by norm_num) h1S
  rcases Nat.eq_zero_or_pos (Nat.clog 2 N₀) with hc0 | hcpos
  · change ((Nat.clog 2 N₀ : ℕ) : ℝ) ≤ _
    rw [hc0, Nat.cast_zero]; nlinarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcpos.ne'
    have hnotle : ¬ N₀ ≤ 2 ^ m := by
      rw [← Nat.clog_le_iff_le_pow (by norm_num)]; omega
    have hpow_lt : (2 : ℝ) ^ m < N₀ := by exact_mod_cast Nat.lt_of_not_ge hnotle
    have hN₀_le : (N₀ : ℝ) ≤ (4 * (1 + (S : ℝ) / Q)) ^ Q := by
      have hsum : (N₀ : ℝ) = ∑ j ∈ Finset.range (min Q S + 1), (Nat.choose S j : ℝ) := by
        exact_mod_cast card_finset_card_le_eq_sum_choose S Q
      rw [hsum]
      refine (sum_choose_le_exp_mul_pow S hQ).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ Q
      exact mul_le_mul_of_nonneg_right exp_one_le_four (by positivity)
    have hpow_le : (2 : ℝ) ^ m ≤ (4 * (1 + (S : ℝ) / Q)) ^ Q := hpow_lt.le.trans hN₀_le
    have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_le
    have hlog_lhs : Real.logb 2 ((2 : ℝ) ^ m) = m := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hlog4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hlog_rhs : Real.logb 2 ((4 * (1 + (S : ℝ) / Q)) ^ Q) =
        (Q : ℝ) * (2 + Real.logb 2 (1 + (S : ℝ) / Q)) := by
      rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity), hlog4]
    rw [hlog_lhs, hlog_rhs] at hlog_le
    change ((Nat.clog 2 N₀ : ℕ) : ℝ) ≤ _
    rw [hm, Nat.cast_succ]; linarith

end CountingAndBinomialBounds

/-! ### 7. Private Static Index Benchmark Witnesses -/

section StaticIndexBenchmark

private def staticIndex (n : ℕ) (x : Fin n → Bool) (i : Fin n) : Bool := x i

private def staticIndexNonAdaptive (n : ℕ) :
    NonAdaptiveScheme (Fin n → Bool) (Fin n) Bool n 1 1 where
  preprocess x i _ := x i
  probeCells i := {i}
  card_probeCells_le _ := by simp
  decode i ρ := ρ ⟨i, Finset.mem_singleton_self i⟩ 0

private theorem solves_staticIndexNonAdaptive (n : ℕ) :
    (staticIndexNonAdaptive n).Solves (staticIndex n) := fun _ _ ↦ rfl

private theorem not_solves_staticIndex_of_lt {S n : ℕ} (hS : S < n)
    (D : StaticScheme (Fin n → Bool) (Fin n) Bool S 1) :
    ¬ D.Solves (staticIndex n) := by
  intro hD
  have hle := D.card_answerFunctions_le hD
  rw [Nat.mul_one] at hle
  have hinj : Function.Injective (staticIndex n) := fun _ _ hxy ↦ funext fun i ↦ congrFun hxy i
  have hcard : (Finset.univ.image (staticIndex n)).card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  rw [hcard] at hle
  have hlt : 2 ^ S < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hS
  omega

end StaticIndexBenchmark

/-- The unique zero-bit word has numeric value zero. -/
theorem wordEquivFinTwoPow_val_zero (u : Word 0) :
    (wordEquivFinTwoPow 0 u).val = 0 := by rfl

/-- The little-endian value is the low bit plus twice the value of the remaining word. -/
theorem wordEquivFinTwoPow_val_succ {w : ℕ} (u : Word (w + 1)) :
    (wordEquivFinTwoPow (w + 1) u).val =
      (if u 0 then 1 else 0) + 2 * (wordEquivFinTwoPow w (Fin.tail u)).val := by rfl

/-- Converting a memory table to numeric words converts each cell independently. -/
theorem memoryEquivMem_apply {S w : ℕ} (M : Memory S w) (i : Fin S) :
    memoryEquivMem S w M i = wordEquivFinTwoPow w (M i) := by rfl

/-- Converting a numeric memory table back to words inverts the conversion cellwise. -/
theorem memoryEquivMem_symm_apply {S w : ℕ} (M : CellMem S w) (i : Fin S) :
    (memoryEquivMem S w).symm M i = (wordEquivFinTwoPow w).symm (M i) := by rfl

/-- A directly converted stateful probe tree computes the same answer on the corresponding
numeric memory table. -/
theorem DTree.eval_ofProbeTree {S w : ℕ} {α : Type} (t : ProbeTree S w α) (M : Memory S w) :
    (DTree.ofProbeTree t).eval M = t.eval (memoryEquivMem S w M) := by
  dsimp only [DTree.ofProbeTree]
  simpa only [Option.getD_none] using
    eval_probeTreeToDTreeAux t (fun _ ↦ none) M

/-- The direct read-only tree simulation uses no more cell probes than the stateful original. -/
theorem DTree.cost_ofProbeTree_le {S w : ℕ} {α : Type} (t : ProbeTree S w α) (M : Memory S w) :
    (DTree.ofProbeTree t).cost M ≤ t.probes (memoryEquivMem S w M) := by
  dsimp only [DTree.ofProbeTree]
  simpa only [Option.getD_none] using
    cost_probeTreeToDTreeAux_le t (fun _ ↦ none) M

end PaperLib.CellProbe
