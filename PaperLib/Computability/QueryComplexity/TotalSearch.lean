module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card

/-!
# Black-Box Total Search Complexity Classes $\mathsf{TFNP}^{\mathrm{dt}}$ and
$\mathsf{FP}^{\mathrm{dt}}$

This module develops batch tuple-query combinators, polylogarithmic depth-combination bounds, and
the black-box decision-tree total search complexity classes $\mathsf{TFNP}^{\mathrm{dt}}$ and
$\mathsf{FP}^{\mathrm{dt}}$ over `DecisionTree` under standard Lean axioms.

Given an instance index type `ι`, an indexed black-box Boolean search problem
`SearchProblem ι` specifies for each `i : ι` an input bitstring length `inputLen i : ℕ`, a
candidate output type `Output i`, and a solution relation
`Rel i : (Fin (inputLen i) → Bool) → Output i → Prop`. A search problem belongs to
$\mathsf{TFNP}^{\mathrm{dt}}$ when it is total and every candidate output admits a Boolean verifier
decision tree of depth polylogarithmic in `inputLen i`; it belongs to $\mathsf{FP}^{\mathrm{dt}}$
when, in addition, every instance admits a deterministic solver decision tree of depth
polylogarithmic in `inputLen i`.

## Main definitions

* `PaperLib.QueryComplexity.queryVec`: non-adaptive batch decision tree reading `m` specified
  coordinates from a Boolean oracle `ι → Bool` via `DecisionTree.seqFin`.
* `PaperLib.QueryComplexity.SearchProblem`: indexed black-box Boolean search problem family.
* `PaperLib.QueryComplexity.SearchProblem.IsTotal`,
  `PaperLib.QueryComplexity.SearchProblem.InTFNPdt`,
  `PaperLib.QueryComplexity.SearchProblem.InFPdt`: totality and membership predicates for
  $\mathsf{TFNP}^{\mathrm{dt}}$ and $\mathsf{FP}^{\mathrm{dt}}$.
* `PaperLib.QueryComplexity.TFNPdt`, `PaperLib.QueryComplexity.FPdt`: the decision-tree total
  search complexity classes as sets of indexed search problems.

## Main results

* `PaperLib.QueryComplexity.eval_queryVec`, `PaperLib.QueryComplexity.cost_queryVec`,
  `PaperLib.QueryComplexity.depth_queryVec`, `PaperLib.QueryComplexity.depth_queryVec_le`: exact
  evaluation, path query cost, and depth laws for `queryVec`.
* `PaperLib.QueryComplexity.le_mul_log_add_one_pow`,
  `PaperLib.QueryComplexity.mul_log_add_one_pow_le_of_le`,
  `PaperLib.QueryComplexity.polylog_add_le`, `PaperLib.QueryComplexity.polylog_mul_le`,
  `PaperLib.QueryComplexity.depth_bind_polylog_le`,
  `PaperLib.QueryComplexity.depth_substitute_polylog_le`: closure and monotonicity of
  polylogarithmic bounds under decision-tree continuation and query substitution.
* `PaperLib.QueryComplexity.fpdt_subset_tfnpdt`,
  `PaperLib.QueryComplexity.SearchProblem.inFPdt_of_verifier_of_solver`: class inclusion
  $\mathsf{FP}^{\mathrm{dt}} \subseteq \mathsf{TFNP}^{\mathrm{dt}}$ and direct membership criterion.
* `PaperLib.QueryComplexity.fpdt_nonempty`, `PaperLib.QueryComplexity.tfnpdt_nonempty`,
  `PaperLib.QueryComplexity.exists_not_isTotal`,
  `PaperLib.QueryComplexity.exists_isTotal_not_inTFNPdt`: non-emptiness and unconditional class
  separation results on `ℕ`.

## References

* Paul Beame, Stephen Cook, Jeff Edmonds, Russell Impagliazzo, and Toniann Pitassi (1998),
  *The relative complexity of NP search problems*, Journal of Computer and System Sciences
  **57**(1), 3–19, `doi:10.1006/jcss.1998.1575`.
* Mika Göös, Alexandros Hollender, Siddhartha Jain, Gilbert Maystre, William Pires, Robert Robere,
  and Ran Tao (2024), *Separations in proof complexity and TFNP*, Journal of the ACM **71**(4),
  Article 26, 1–45, `doi:10.1145/3663758`.
* Stasys Jukna (2012), *Boolean Function Complexity: Advances and Frontiers*, Algorithms and
  Combinatorics **27**, Springer, `ISBN 978-3-642-24507-7`, Chapter 14.
-/

public section

namespace PaperLib.QueryComplexity

/-- Deterministic Boolean-oracle decision tree querying indices `ι` and returning outputs in `β`. -/
inductive DecisionTree (ι β : Type*) where
  /-- Leaf returning a constant output value `o`. -/
  | leaf (o : β) : DecisionTree ι β
  /-- Internal node querying index `i`, branching to `lo` on `false` and `hi` on `true`. -/
  | node (i : ι) (lo hi : DecisionTree ι β) : DecisionTree ι β

namespace DecisionTree

/-- Evaluate a decision tree on a Boolean oracle `x : ι → Bool`. -/
@[expose] def eval {ι β : Type*} : DecisionTree ι β → (ι → Bool) → β
  | .leaf o, _ => o
  | .node i lo hi, x => if x i then hi.eval x else lo.eval x

@[simp] theorem eval_leaf {ι β : Type*} (o : β) (x : ι → Bool) :
    (DecisionTree.leaf o : DecisionTree ι β).eval x = o := rfl

@[simp] theorem eval_node {ι β : Type*} (i : ι) (lo hi : DecisionTree ι β) (x : ι → Bool) :
    (DecisionTree.node i lo hi).eval x = if x i then hi.eval x else lo.eval x := rfl

/-- Worst-case depth (query count) of a decision tree. -/
@[expose] def depth {ι β : Type*} : DecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ lo hi => max lo.depth hi.depth + 1

@[simp] theorem depth_leaf {ι β : Type*} (o : β) :
    (DecisionTree.leaf o : DecisionTree ι β).depth = 0 := rfl

@[simp] theorem depth_node {ι β : Type*} (i : ι) (lo hi : DecisionTree ι β) :
    (DecisionTree.node i lo hi).depth = max lo.depth hi.depth + 1 := rfl

/-- Weighted query cost along the execution path on oracle `x`. -/
@[expose] def weightedCost {ι β : Type*} : DecisionTree ι β → (ι → ℕ) → (ι → Bool) → ℕ
  | .leaf _, _, _ => 0
  | .node i lo hi, w, x => w i + if x i then hi.weightedCost w x else lo.weightedCost w x

@[simp] theorem weightedCost_leaf {ι β : Type*} (o : β) (w : ι → ℕ) (x : ι → Bool) :
    (DecisionTree.leaf o : DecisionTree ι β).weightedCost w x = 0 := rfl

@[simp] theorem weightedCost_node {ι β : Type*} (i : ι) (lo hi : DecisionTree ι β)
    (w : ι → ℕ) (x : ι → Bool) :
    (DecisionTree.node i lo hi).weightedCost w x =
      w i + if x i then hi.weightedCost w x else lo.weightedCost w x := rfl

/-- Unweighted executed path query cost on oracle `x`. -/
@[expose] def cost {ι β : Type*} (t : DecisionTree ι β) (x : ι → Bool) : ℕ :=
  t.weightedCost (fun _ ↦ 1) x

theorem cost_le_depth {ι β : Type*} (t : DecisionTree ι β) (x : ι → Bool) :
    t.cost x ≤ t.depth := by
  induction t with
  | leaf _ => exact Nat.zero_le _
  | node i lo hi ihlo ihhi =>
    simp only [cost, weightedCost_node, depth_node] at ihlo ihhi ⊢
    split_ifs <;> omega

/-- Worst-case weighted depth of a decision tree. -/
@[expose] def weightedDepth {ι β : Type*} : DecisionTree ι β → (ι → ℕ) → ℕ
  | .leaf _, _ => 0
  | .node i lo hi, w => w i + max (lo.weightedDepth w) (hi.weightedDepth w)

theorem weightedDepth_le_depth_mul {ι β : Type*} (t : DecisionTree ι β) {w : ι → ℕ} {d : ℕ}
    (hw : ∀ i, w i ≤ d) : t.weightedDepth w ≤ t.depth * d := by
  induction t with
  | leaf _ => simp [weightedDepth]
  | node i lo hi ihlo ihhi =>
    simp only [weightedDepth, depth_node, Nat.add_mul, Nat.one_mul]
    have h1 := hw i
    have h2 : max (lo.weightedDepth w) (hi.weightedDepth w) ≤ max lo.depth hi.depth * d :=
      max_le (ihlo.trans (Nat.mul_le_mul_right d (le_max_left _ _)))
        (ihhi.trans (Nat.mul_le_mul_right d (le_max_right _ _)))
    omega

/-- Finite set of coordinates queried on oracle `x`. -/
@[expose] def queries {ι β : Type*} [DecidableEq ι] : DecisionTree ι β → (ι → Bool) → Finset ι
  | .leaf _, _ => ∅
  | .node i lo hi, x => insert i (if x i then hi.queries x else lo.queries x)

theorem card_queries_le_depth {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β) (x : ι → Bool) :
    (t.queries x).card ≤ t.depth := by
  induction t with
  | leaf _ => rw [queries]; exact Nat.zero_le _
  | node i lo hi ihlo ihhi =>
    rw [queries, depth_node]
    have hcard := Finset.card_insert_le i (if x i then hi.queries x else lo.queries x)
    split_ifs at hcard ⊢ <;> omega

theorem eval_eq_of_forall_mem_queries {ι β : Type*} [DecidableEq ι] (t : DecisionTree ι β)
    {x y : ι → Bool} (h : ∀ i ∈ t.queries x, y i = x i) : t.eval y = t.eval x := by
  induction t with
  | leaf _ => rfl
  | node i lo hi ihlo ihhi =>
    have hi_eq : y i = x i := h i (by simp [queries])
    simp only [eval_node, hi_eq]
    split_ifs with hx
    · exact ihhi fun j hj ↦ h j (by simp [queries, hx, hj])
    · exact ihlo fun j hj ↦ h j (by simp [queries, hx, hj])

/-- Monadic continuation (sequential composition) of decision trees. -/
@[expose] def bind {ι β γ : Type*} : DecisionTree ι β → (β → DecisionTree ι γ) → DecisionTree ι γ
  | .leaf o, f => f o
  | .node i lo hi, f => .node i (lo.bind f) (hi.bind f)

@[simp] theorem eval_bind {ι β γ : Type*} (t : DecisionTree ι β) (f : β → DecisionTree ι γ)
    (x : ι → Bool) : (t.bind f).eval x = (f (t.eval x)).eval x := by
  induction t with
  | leaf _ => rfl
  | node i lo hi ihlo ihhi =>
    simp only [bind, eval_node]
    split_ifs <;> assumption

theorem weightedCost_bind {ι β γ : Type*} (t : DecisionTree ι β) (f : β → DecisionTree ι γ)
    (w : ι → ℕ) (x : ι → Bool) :
    (t.bind f).weightedCost w x = t.weightedCost w x + (f (t.eval x)).weightedCost w x := by
  induction t with
  | leaf _ => simp [bind]
  | node i lo hi ihlo ihhi =>
    simp only [bind, weightedCost_node, eval_node]
    split_ifs
    · rw [ihhi, Nat.add_assoc]
    · rw [ihlo, Nat.add_assoc]

theorem depth_bind_le {ι β γ : Type*} (t : DecisionTree ι β) (f : β → DecisionTree ι γ) {d : ℕ}
    (hf : ∀ o, (f o).depth ≤ d) : (t.bind f).depth ≤ t.depth + d := by
  induction t with
  | leaf o => simpa [bind] using hf o
  | node i lo hi ihlo ihhi =>
    simp only [bind, depth_node]
    omega

/-- Substitute each Boolean query `i : ι` by a Boolean subroutine decision tree `sub i`. -/
@[expose] def substitute {ι κ β : Type*} :
    DecisionTree ι β → (ι → DecisionTree κ Bool) → DecisionTree κ β
  | .leaf o, _ => .leaf o
  | .node i lo hi, sub => (sub i).bind fun b ↦ if b then hi.substitute sub else lo.substitute sub

theorem depth_substitute_le {ι κ β : Type*} (t : DecisionTree ι β)
    (sub : ι → DecisionTree κ Bool) :
    (t.substitute sub).depth ≤ t.weightedDepth (fun i ↦ (sub i).depth) := by
  induction t with
  | leaf _ => simp [substitute, weightedDepth]
  | node i lo hi ihlo ihhi =>
    simp only [substitute, weightedDepth]
    refine (sub i).depth_bind_le _ fun b ↦ ?_
    cases b
    · exact ihlo.trans (le_max_left _ _)
    · exact ihhi.trans (le_max_right _ _)

/-- Sequentially execute `m` decision trees and collect their outputs into a `Fin m` tuple. -/
@[expose] def seqFin {ι β : Type*} : {m : ℕ} → (Fin m → DecisionTree ι β) → DecisionTree ι (Fin m →
  β)
  | 0, _ => .leaf Fin.elim0
  | _ + 1, ts => (ts 0).bind fun b ↦
      (seqFin fun j ↦ ts j.succ).bind fun rest ↦ .leaf (Fin.cons b rest)

theorem eval_seqFin {ι β : Type*} :
    ∀ {m : ℕ} (ts : Fin m → DecisionTree ι β) (x : ι → Bool),
      (seqFin ts).eval x = fun k ↦ (ts k).eval x
  | 0, _, _ => funext fun k ↦ k.elim0
  | _ + 1, ts, x => by
    have ih := eval_seqFin (fun j ↦ ts j.succ) x
    simp only [seqFin, eval_bind, eval_leaf, ih]
    funext k
    refine Fin.cases rfl (fun _ ↦ rfl) k

theorem depth_seqFin_le {ι β : Type*} :
    ∀ {m : ℕ} (ts : Fin m → DecisionTree ι β) {d : ℕ},
      (∀ k, (ts k).depth ≤ d) → (seqFin ts).depth ≤ m * d
  | 0, _, _, _ => by simp [seqFin]
  | m + 1, ts, d, hts => by
    have htail : (seqFin fun j : Fin m ↦ ts j.succ).depth ≤ m * d :=
      depth_seqFin_le (fun j ↦ ts j.succ) fun j ↦ hts j.succ
    have h2 : (seqFin ts).depth ≤ (ts 0).depth + m * d := by
      refine (ts 0).depth_bind_le _ fun b ↦ ?_
      have hb : ((seqFin fun j : Fin m ↦ ts j.succ).bind fun rest ↦
          DecisionTree.leaf (Fin.cons (α := fun _ ↦ β) b rest)).depth ≤
          (seqFin fun j : Fin m ↦ ts j.succ).depth + 0 :=
        (seqFin fun j : Fin m ↦ ts j.succ).depth_bind_le _ (fun _ ↦ le_rfl)
      omega
    have h0 := hts 0
    rw [Nat.succ_mul]
    omega

end DecisionTree

section BatchQuery

variable {ι : Type*}

/-- Non-adaptive tuple batch query decision tree reading `idx 0, ..., idx (m - 1)` in sequence
from a Boolean oracle `x : ι → Bool` and returning `fun k ↦ x (idx k)`. -/
def queryVec (m : ℕ) (idx : Fin m → ι) : DecisionTree ι (Fin m → Bool) :=
  DecisionTree.seqFin fun k ↦ .node (idx k) (.leaf false) (.leaf true)

/-- Evaluating `queryVec m idx` on oracle `x` returns the tuple `fun k ↦ x (idx k)`. -/
@[simp]
theorem eval_queryVec (m : ℕ) (idx : Fin m → ι) (x : ι → Bool) :
    (queryVec m idx).eval x = fun k ↦ x (idx k) := by
  rw [queryVec, DecisionTree.eval_seqFin]
  funext k
  cases hx : x (idx k) <;> simp [hx]

/-- The executed path query cost of `queryVec m idx` on every Boolean oracle `x` is `m`. -/
@[simp]
theorem cost_queryVec (m : ℕ) (idx : Fin m → ι) (x : ι → Bool) :
    (queryVec m idx).cost x = m := by
  rw [queryVec]
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [DecisionTree.seqFin, DecisionTree.cost,
      DecisionTree.weightedCost_bind, DecisionTree.weightedCost_leaf, Nat.add_zero]
    have hhead : (DecisionTree.node (idx 0) (.leaf false) (.leaf true)).weightedCost
        (fun _ ↦ 1) x = 1 := by
      cases hx : x (idx 0) <;> simp [hx]
    have htail : (DecisionTree.seqFin fun j : Fin m ↦
        DecisionTree.node (idx j.succ) (.leaf false) (.leaf true)).weightedCost
          (fun _ ↦ 1) x = m :=
      ih (fun j ↦ idx j.succ)
    rw [hhead, htail, Nat.add_comm]

/-- The worst-case depth of `queryVec m idx` is at most `m`. -/
theorem depth_queryVec_le (m : ℕ) (idx : Fin m → ι) :
    (queryVec m idx).depth ≤ m := by
  simpa only [queryVec, Nat.mul_one] using
    DecisionTree.depth_seqFin_le
      (fun k ↦ DecisionTree.node (idx k) (.leaf false) (.leaf true))
      (d := 1) (fun _ ↦ le_rfl)

/-- The worst-case depth of `queryVec m idx` is exactly `m`. -/
@[simp]
theorem depth_queryVec (m : ℕ) (idx : Fin m → ι) :
    (queryVec m idx).depth = m :=
  le_antisymm (depth_queryVec_le m idx)
    (by simpa only [cost_queryVec] using (queryVec m idx).cost_le_depth (fun _ ↦ false))

end BatchQuery

section PolylogBounds

/-- Multiplying `C` by `(Nat.log 2 N + 1) ^ k ≥ 1` never decreases `C`. -/
theorem le_mul_log_add_one_pow (C N k : ℕ) :
    C ≤ C * (Nat.log 2 N + 1) ^ k :=
  Nat.le_mul_of_pos_right C (Nat.pow_pos (Nat.succ_pos _))

/-- Adding a constant overhead `c` to a polylogarithmic bound `C * (Nat.log 2 N + 1) ^ k` is
absorbed by shifting the leading constant to `c + C`. -/
theorem add_mul_log_add_one_pow_le (c C N k : ℕ) :
    c + C * (Nat.log 2 N + 1) ^ k ≤ (c + C) * (Nat.log 2 N + 1) ^ k := by
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (le_mul_log_add_one_pow c N k) _

/-- The sum of two polylogarithmic bounds at length `N` is bounded by
`(C₁ + C₂) * (Nat.log 2 N + 1) ^ max k₁ k₂`. -/
theorem mul_log_add_one_pow_add_le (C₁ k₁ C₂ k₂ N : ℕ) :
    C₁ * (Nat.log 2 N + 1) ^ k₁ + C₂ * (Nat.log 2 N + 1) ^ k₂ ≤
      (C₁ + C₂) * (Nat.log 2 N + 1) ^ max k₁ k₂ := by
  rw [Nat.add_mul]
  have hpos : 0 < Nat.log 2 N + 1 := Nat.succ_pos _
  exact Nat.add_le_add
    (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right hpos (le_max_left k₁ k₂)))
    (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right hpos (le_max_right k₁ k₂)))

/-- The product of two polylogarithmic bounds at length `N` multiplies constants and adds
exponents. -/
theorem mul_log_add_one_pow_mul (C₁ k₁ C₂ k₂ N : ℕ) :
    (C₁ * (Nat.log 2 N + 1) ^ k₁) * (C₂ * (Nat.log 2 N + 1) ^ k₂) =
      (C₁ * C₂) * (Nat.log 2 N + 1) ^ (k₁ + k₂) := by
  rw [Nat.pow_add]
  ac_rfl

/-- Monotonicity of polylogarithmic bounds in the input bitstring length `N`. -/
theorem mul_log_add_one_pow_le_of_le (C k : ℕ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    C * (Nat.log 2 N₁ + 1) ^ k ≤ C * (Nat.log 2 N₂ + 1) ^ k :=
  Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) k)

/-- Addition rule for polylogarithmically bounded quantities at length `N`. -/
theorem polylog_add_le {d₁ d₂ C₁ k₁ C₂ k₂ N : ℕ}
    (h₁ : d₁ ≤ C₁ * (Nat.log 2 N + 1) ^ k₁)
    (h₂ : d₂ ≤ C₂ * (Nat.log 2 N + 1) ^ k₂) :
    d₁ + d₂ ≤ (C₁ + C₂) * (Nat.log 2 N + 1) ^ max k₁ k₂ :=
  (Nat.add_le_add h₁ h₂).trans (mul_log_add_one_pow_add_le C₁ k₁ C₂ k₂ N)

/-- Multiplication rule for polylogarithmically bounded quantities at length `N`. -/
theorem polylog_mul_le {d₁ d₂ C₁ k₁ C₂ k₂ N : ℕ}
    (h₁ : d₁ ≤ C₁ * (Nat.log 2 N + 1) ^ k₁)
    (h₂ : d₂ ≤ C₂ * (Nat.log 2 N + 1) ^ k₂) :
    d₁ * d₂ ≤ (C₁ * C₂) * (Nat.log 2 N + 1) ^ (k₁ + k₂) :=
  (Nat.mul_le_mul h₁ h₂).trans_eq (mul_log_add_one_pow_mul C₁ k₁ C₂ k₂ N)

/-- Subadditivity of `Nat.log 2 · + 1` under multiplication. -/
theorem log_mul_add_one_le (a b : ℕ) :
    Nat.log 2 (a * b) + 1 ≤ (Nat.log 2 a + 1) + (Nat.log 2 b + 1) := by
  have ha : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
  have hb : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
  have hab : a * b < 2 ^ ((Nat.log 2 a + 1) + (Nat.log 2 b + 1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul'' ha hb
  exact Nat.log_lt_of_lt_pow' (by omega) hab

/-- Polylogarithmic depth bound for `DecisionTree.bind`. -/
theorem depth_bind_polylog_le {ι β γ : Type*}
    (tree : DecisionTree ι β) (f : β → DecisionTree ι γ) {C₁ k₁ C₂ k₂ N : ℕ}
    (htree : tree.depth ≤ C₁ * (Nat.log 2 N + 1) ^ k₁)
    (hf : ∀ o, (f o).depth ≤ C₂ * (Nat.log 2 N + 1) ^ k₂) :
    (tree.bind f).depth ≤ (C₁ + C₂) * (Nat.log 2 N + 1) ^ max k₁ k₂ :=
  (tree.depth_bind_le f hf).trans (polylog_add_le htree le_rfl)

/-- Polylogarithmic depth bound for Boolean subroutine substitution
`DecisionTree.substitute`. -/
theorem depth_substitute_polylog_le {ι κ β : Type*}
    (outer : DecisionTree ι β) (sub : ι → DecisionTree κ Bool)
    {C₁ k₁ C₂ k₂ N : ℕ}
    (houter : outer.depth ≤ C₁ * (Nat.log 2 N + 1) ^ k₁)
    (hsub : ∀ j, (sub j).depth ≤ C₂ * (Nat.log 2 N + 1) ^ k₂) :
    (outer.substitute sub).depth ≤ (C₁ * C₂) * (Nat.log 2 N + 1) ^ (k₁ + k₂) :=
  ((outer.depth_substitute_le sub).trans (outer.weightedDepth_le_depth_mul hsub)).trans
    (polylog_mul_le houter le_rfl)

end PolylogBounds

section TotalSearchClasses

/-- Indexed black-box Boolean search problem $\mathcal{P} = (N_i, \mathcal{O}_i, R_i)_{i \in \iota}$
assigning to each instance parameter `i : ι` an input bitstring length `inputLen i : ℕ`, a
candidate solution type `Output i`, and a solution set
`solutions i : Set ((Fin (inputLen i) → Bool) × Output i)`. -/
structure SearchProblem (ι : Type*) where
  /-- Input bitstring length $N_i \in \mathbb{N}$ for instance parameter `i : ι`. -/
  inputLen : ι → ℕ
  /-- Candidate solution type $\mathcal{O}_i$ for instance parameter `i : ι`. -/
  Output : ι → Type*
  /-- Solution set $\{(w, o) \mid R_i(w, o)\}$ of valid input-output pairs for parameter `i : ι`. -/
  solutions : (i : ι) → Set ((Fin (inputLen i) → Bool) × Output i)

variable {ι : Type*}

/-- Solution relation $R_i(w, o)$ between input bitstrings `w : Fin (P.inputLen i) → Bool` and
candidate outputs `o : P.Output i`. -/
@[expose] def SearchProblem.Rel (P : SearchProblem ι) (i : ι)
    (w : Fin (P.inputLen i) → Bool) (o : P.Output i) : Prop :=
  (w, o) ∈ P.solutions i

/-- Characterization of `SearchProblem.Rel`. -/
@[simp]
theorem SearchProblem.rel_iff {P : SearchProblem ι} {i : ι}
    {w : Fin (P.inputLen i) → Bool} {o : P.Output i} :
    P.Rel i w o ↔ (w, o) ∈ P.solutions i :=
  Iff.rfl

/-- A black-box search problem `P` is total if every instance `i : ι` and every input bitstring
`w : Fin (P.inputLen i) → Bool` admits at least one valid solution `o : P.Output i`. -/
def SearchProblem.IsTotal (P : SearchProblem ι) : Prop :=
  ∀ (i : ι) (w : Fin (P.inputLen i) → Bool), ∃ o : P.Output i, P.Rel i w o

/-- Characterization of `SearchProblem.IsTotal`. -/
theorem SearchProblem.isTotal_iff {P : SearchProblem ι} :
    P.IsTotal ↔ ∀ (i : ι) (w : Fin (P.inputLen i) → Bool), ∃ o : P.Output i, P.Rel i w o :=
  Iff.rfl

/-- Membership in $\mathsf{TFNP}^{\mathrm{dt}}$: `P` is total and there exist uniform constants
`C, k : ℕ` such that every candidate output `o : P.Output i` has a Boolean verifier decision tree
of depth at most `C * (Nat.log 2 (P.inputLen i) + 1) ^ k` deciding `P.Rel i w o`. -/
def SearchProblem.InTFNPdt (P : SearchProblem ι) : Prop :=
  P.IsTotal ∧
    ∃ C k : ℕ, ∀ (i : ι) (o : P.Output i),
      ∃ V : DecisionTree (Fin (P.inputLen i)) Bool,
        V.depth ≤ C * (Nat.log 2 (P.inputLen i) + 1) ^ k ∧
        ∀ w : Fin (P.inputLen i) → Bool, V.eval w = true ↔ P.Rel i w o

/-- Characterization of `SearchProblem.InTFNPdt`. -/
theorem SearchProblem.inTFNPdt_iff {P : SearchProblem ι} :
    P.InTFNPdt ↔
      P.IsTotal ∧
        ∃ C k : ℕ, ∀ (i : ι) (o : P.Output i),
          ∃ V : DecisionTree (Fin (P.inputLen i)) Bool,
            V.depth ≤ C * (Nat.log 2 (P.inputLen i) + 1) ^ k ∧
            ∀ w : Fin (P.inputLen i) → Bool, V.eval w = true ↔ P.Rel i w o :=
  Iff.rfl

/-- Every search problem in $\mathsf{TFNP}^{\mathrm{dt}}$ is total. -/
theorem SearchProblem.InTFNPdt.isTotal {P : SearchProblem ι} (h : P.InTFNPdt) : P.IsTotal :=
  h.1

/-- Membership in $\mathsf{FP}^{\mathrm{dt}}$: `P` belongs to $\mathsf{TFNP}^{\mathrm{dt}}$ and
there exist uniform constants `C, k : ℕ` such that every instance `i : ι` admits a deterministic
solver decision tree of depth at most `C * (Nat.log 2 (P.inputLen i) + 1) ^ k` finding a valid
solution `T.eval w`. -/
def SearchProblem.InFPdt (P : SearchProblem ι) : Prop :=
  P.InTFNPdt ∧
    ∃ C k : ℕ, ∀ i : ι,
      ∃ T : DecisionTree (Fin (P.inputLen i)) (P.Output i),
        T.depth ≤ C * (Nat.log 2 (P.inputLen i) + 1) ^ k ∧
        ∀ w : Fin (P.inputLen i) → Bool, P.Rel i w (T.eval w)

/-- Characterization of `SearchProblem.InFPdt`. -/
theorem SearchProblem.inFPdt_iff {P : SearchProblem ι} :
    P.InFPdt ↔
      P.InTFNPdt ∧
        ∃ C k : ℕ, ∀ i : ι,
          ∃ T : DecisionTree (Fin (P.inputLen i)) (P.Output i),
            T.depth ≤ C * (Nat.log 2 (P.inputLen i) + 1) ^ k ∧
            ∀ w : Fin (P.inputLen i) → Bool, P.Rel i w (T.eval w) :=
  Iff.rfl

/-- Every search problem in $\mathsf{FP}^{\mathrm{dt}}$ belongs to
$\mathsf{TFNP}^{\mathrm{dt}}$. -/
theorem SearchProblem.InFPdt.inTFNPdt {P : SearchProblem ι} (h : P.InFPdt) : P.InTFNPdt :=
  h.1

/-- Every search problem in $\mathsf{FP}^{\mathrm{dt}}$ is total. -/
theorem SearchProblem.InFPdt.isTotal {P : SearchProblem ι} (h : P.InFPdt) : P.IsTotal :=
  h.inTFNPdt.isTotal

/-- The black-box total search complexity class $\mathsf{TFNP}^{\mathrm{dt}}$ as a set of indexed
search problems over `ι`. -/
def TFNPdt (ι : Type*) : Set (SearchProblem ι) :=
  {P | P.InTFNPdt}

/-- Membership in `TFNPdt ι` is equivalent to `P.InTFNPdt`. -/
@[simp]
theorem mem_tfnpdt_iff {P : SearchProblem ι} : P ∈ TFNPdt ι ↔ P.InTFNPdt :=
  Iff.rfl

/-- The deterministic black-box total search complexity class $\mathsf{FP}^{\mathrm{dt}}$ as a set
of indexed search problems over `ι`. -/
def FPdt (ι : Type*) : Set (SearchProblem ι) :=
  {P | P.InFPdt}

/-- Membership in `FPdt ι` is equivalent to `P.InFPdt`. -/
@[simp]
theorem mem_fpdt_iff {P : SearchProblem ι} : P ∈ FPdt ι ↔ P.InFPdt :=
  Iff.rfl

/-- Class inclusion $\mathsf{FP}^{\mathrm{dt}} \subseteq \mathsf{TFNP}^{\mathrm{dt}}$ over any
instance index type `ι`. -/
theorem fpdt_subset_tfnpdt (ι : Type*) : FPdt ι ⊆ TFNPdt ι :=
  fun _ h ↦ h.inTFNPdt

/-- Direct $\mathsf{FP}^{\mathrm{dt}}$ membership criterion: polylogarithmic-depth verifiers
together with polylogarithmic-depth deterministic solvers automatically establish totality and
yield `P.InFPdt`. -/
theorem SearchProblem.inFPdt_of_verifier_of_solver {P : SearchProblem ι}
    (hV : ∃ C₁ k₁ : ℕ, ∀ (i : ι) (o : P.Output i),
      ∃ V : DecisionTree (Fin (P.inputLen i)) Bool,
        V.depth ≤ C₁ * (Nat.log 2 (P.inputLen i) + 1) ^ k₁ ∧
        ∀ w : Fin (P.inputLen i) → Bool, V.eval w = true ↔ P.Rel i w o)
    (hT : ∃ C₂ k₂ : ℕ, ∀ i : ι,
      ∃ T : DecisionTree (Fin (P.inputLen i)) (P.Output i),
        T.depth ≤ C₂ * (Nat.log 2 (P.inputLen i) + 1) ^ k₂ ∧
        ∀ w : Fin (P.inputLen i) → Bool, P.Rel i w (T.eval w)) :
    P.InFPdt := by
  obtain ⟨C₂, k₂, hT⟩ := hT
  have htot : P.IsTotal := fun i w ↦ by
    obtain ⟨T, _, hrel⟩ := hT i
    exact ⟨T.eval w, hrel w⟩
  exact ⟨⟨htot, hV⟩, C₂, k₂, hT⟩

end TotalSearchClasses

section Separations

universe v

private def firstBitSearch : SearchProblem.{0, v} ℕ where
  inputLen n := n + 1
  Output _ := ULift.{v} Bool
  solutions _ := {p | p.1 0 = p.2.down}

private lemma firstBitSearch_inFPdt : firstBitSearch.{v}.InFPdt := by
  refine SearchProblem.inFPdt_of_verifier_of_solver ?_ ?_
  · refine ⟨1, 0, fun n o ↦ ?_⟩
    dsimp only [firstBitSearch] at o ⊢
    refine ⟨.node 0 (.leaf (false == o.down)) (.leaf (true == o.down)), by simp, fun w ↦ ?_⟩
    cases hw : w 0 <;> simp [SearchProblem.Rel, hw]
  · refine ⟨1, 0, fun n ↦ ?_⟩
    dsimp only [firstBitSearch]
    refine ⟨.node 0 (.leaf (ULift.up false)) (.leaf (ULift.up true)), by simp, fun w ↦ ?_⟩
    cases hw : w 0 <;> simp [SearchProblem.Rel, hw]

/-- The complexity class $\mathsf{FP}^{\mathrm{dt}}$ over `ℕ` is nonempty. -/
theorem fpdt_nonempty : (FPdt.{0, v} ℕ).Nonempty :=
  ⟨firstBitSearch.{v}, firstBitSearch_inFPdt.{v}⟩

/-- The complexity class $\mathsf{TFNP}^{\mathrm{dt}}$ over `ℕ` is nonempty. -/
theorem tfnpdt_nonempty : (TFNPdt.{0, v} ℕ).Nonempty :=
  fpdt_nonempty.{v}.mono (fpdt_subset_tfnpdt ℕ)

private def emptyRelSearch : SearchProblem.{0, v} ℕ where
  inputLen n := n + 1
  Output _ := ULift.{v} Bool
  solutions _ := ∅

/-- Not every indexed search problem on `ℕ` is total. -/
theorem exists_not_isTotal : ∃ P : SearchProblem.{0, v} ℕ, ¬ P.IsTotal :=
  ⟨emptyRelSearch.{v}, fun h ↦ by
    obtain ⟨_, hrel⟩ := h 0 (fun _ ↦ false)
    exact hrel⟩

private def allOnesPredSearch : SearchProblem.{0, v} ℕ where
  inputLen n := n + 1
  Output _ := ULift.{v} Bool
  solutions n := {p | p.2.down = true ↔ ∀ j : Fin (n + 1), p.1 j = true}

private lemma allOnesPredSearch_isTotal : allOnesPredSearch.{v}.IsTotal := fun n w ↦ by
  classical
  dsimp only [allOnesPredSearch] at w ⊢
  exact ⟨ULift.up (decide (∀ j : Fin (n + 1), w j = true)), by simp [SearchProblem.Rel]⟩

private lemma linear_mul_succ_lt_two_pow_two_mul (a : ℕ) :
    a * (2 * (a + 1) + 1) + 2 < 2 ^ (2 * (a + 1)) := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hpow : 2 ^ (2 * (a + 1 + 1)) = 4 * 2 ^ (2 * (a + 1)) := by
      rw [show 2 * (a + 1 + 1) = 2 * (a + 1) + 2 by omega, Nat.pow_add,
        show (2 ^ 2 : ℕ) = 4 by decide, Nat.mul_comm]
    have hstep : (a + 1) * (2 * (a + 1 + 1) + 1) + 2 = a * (2 * (a + 1) + 1) + 4 * a + 7 := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have hge : 3 * a ≤ a * (2 * (a + 1) + 1) :=
      (Nat.mul_comm 3 a).trans_le (Nat.mul_le_mul_left a (by omega))
    omega

private lemma exists_polylog_lt_two_pow (C k : ℕ) :
    ∃ m : ℕ, C * (2 ^ m + 1) ^ k < 2 ^ (2 ^ m) := by
  refine ⟨2 * (C + k + 1), ?_⟩
  set s := 2 * (C + k + 1)
  have hs : (C + k) * (s + 1) < 2 ^ s :=
    lt_of_le_of_lt (Nat.le_add_right _ 2) (linear_mul_succ_lt_two_pow_two_mul (C + k))
  have hC : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have hstep : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
    rw [Nat.pow_succ']
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  have hpowk : (2 ^ s + 1) ^ k ≤ 2 ^ ((s + 1) * k) :=
    (Nat.pow_le_pow_left hstep k).trans_eq (Nat.pow_mul 2 (s + 1) k).symm
  have hexp : C + (s + 1) * k < 2 ^ s := by
    have hC_mul : C ≤ C * (s + 1) := Nat.le_mul_of_pos_right C (Nat.succ_pos s)
    have hmul : C + (s + 1) * k ≤ (C + k) * (s + 1) := by
      rw [Nat.mul_comm (s + 1) k, Nat.add_mul]
      omega
    exact lt_of_le_of_lt hmul hs
  calc C * (2 ^ s + 1) ^ k ≤ 2 ^ C * 2 ^ ((s + 1) * k) := Nat.mul_le_mul hC hpowk
    _ = 2 ^ (C + (s + 1) * k) := (Nat.pow_add 2 C ((s + 1) * k)).symm
    _ < 2 ^ (2 ^ s) := Nat.pow_lt_pow_right (by decide) hexp

private lemma not_allOnesPredSearch_inTFNPdt : ¬ allOnesPredSearch.{v}.InTFNPdt := by
  classical
  rintro ⟨_, C, k, hV⟩
  obtain ⟨m, hm⟩ := exists_polylog_lt_two_pow C k
  have hpos : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_two_pow
  set n := 2 ^ (2 ^ m) - 1
  have hn : n + 1 = 2 ^ (2 ^ m) := Nat.sub_add_cancel hpos
  obtain ⟨V, hdepth, hspec⟩ := hV n (ULift.up true)
  have hlog : Nat.log 2 (allOnesPredSearch.{v}.inputLen n) = 2 ^ m := by
    change Nat.log 2 (n + 1) = 2 ^ m
    rw [hn]
    exact Nat.log_pow (by decide) (2 ^ m)
  rw [hlog] at hdepth
  let allOnes : Fin (allOnesPredSearch.{v}.inputLen n) → Bool := fun _ ↦ true
  have hcard_lt : (V.queries allOnes).card < allOnesPredSearch.{v}.inputLen n :=
    (V.card_queries_le_depth allOnes).trans_lt
      (hdepth.trans_lt (by simpa [allOnesPredSearch, hn] using hm))
  have hex : ∃ j : Fin (allOnesPredSearch.{v}.inputLen n), j ∉ V.queries allOnes := by
    by_contra hnone
    push Not at hnone
    have hsub : Finset.univ ⊆ V.queries allOnes := fun j _ ↦ hnone j
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  let flipJ : Fin (allOnesPredSearch.{v}.inputLen n) → Bool :=
    fun j ↦ if j = j₀ then false else true
  have heq : ∀ j ∈ V.queries allOnes, flipJ j = allOnes j := fun j hj ↦ by
    have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
    simp [flipJ, allOnes, hne]
  have heval : V.eval flipJ = V.eval allOnes := V.eval_eq_of_forall_mem_queries heq
  have htrue : V.eval allOnes = true :=
    (hspec allOnes).mpr ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have hflip : allOnesPredSearch.{v}.Rel n flipJ (ULift.up true) :=
    (hspec flipJ).mp (heval.trans htrue)
  have hbad : flipJ j₀ = true := hflip.mp rfl j₀
  simp [flipJ] at hbad

/-- Totality strictly exceeds $\mathsf{TFNP}^{\mathrm{dt}}$: there exists a total search problem on
`ℕ` that does not belong to $\mathsf{TFNP}^{\mathrm{dt}}$. -/
theorem exists_isTotal_not_inTFNPdt :
    ∃ P : SearchProblem.{0, v} ℕ, P.IsTotal ∧ P ∉ TFNPdt.{0, v} ℕ :=
  ⟨allOnesPredSearch.{v}, allOnesPredSearch_isTotal.{v}, not_allOnesPredSearch_inTFNPdt.{v}⟩

end Separations

end PaperLib.QueryComplexity
