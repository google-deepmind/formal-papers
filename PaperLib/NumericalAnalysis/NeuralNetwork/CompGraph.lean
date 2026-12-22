module

public import Mathlib.Analysis.Normed.Group.Real

/-!
# Typed Acyclic Computational Graphs and Hybrid Execution Semantics

This module formalizes typed acyclic computational graphs indexed in topological order by `Fin n`
together with their nominal, perturbed, prefix-hybrid, and cut-injected downstream execution
semantics:

1. **Typed computational graphs (`NumericalAnalysis.CompGraph`)**: a directed acyclic graph on
   `Fin n` associating to each vertex `v` a normed additive commutative group output space
   `Space v`, a parameter or local state space `State v`, a predecessor set
   `preds v : Finset {u : Fin n // u < v}` of strictly earlier vertices, a realized state
   `theta v`, and a local operator `op v`, equipped with the predecessor-locality predicate
   `CompGraph.RespectsPreds`.
2. **Execution operators and hybrid trajectories (`evalWith`, `eval`, `perturbedEval`,
   `hybridEval`, `downstreamEval`, `stepJump`)**: well-founded topological evaluation under an
   arbitrary operator family, operator replacement on a vertex subset `P : Finset (Fin n)`,
   step-indexed hybrid trajectories interpolating from nominal execution (`k = 0`) to full
   perturbed execution (`n ≤ k`), downstream continuations from a cut vertex `p` injected with a
   prescribed state `z : G.Space p`, and local operator replacement jumps.
3. **Hybrid boundary and downstream decomposition identities (`hybridEval_zero`,
   `hybridEval_of_ge`, `hybridEval_succ_of_not_mem`, `hybridEval_eq_downstreamEval`,
   `hybridEval_succ_eq_downstreamEval`, `hybridEval_succ_apply_self_sub`)**: structural identities
   expressing each single-vertex transition along the topological hybrid trajectory as the image of
   a local `stepJump` under `downstreamEval`.

## Main declarations

- `NumericalAnalysis.CompGraph`, `NumericalAnalysis.CompGraph.instNormedAddCommGroupSpace`,
  `NumericalAnalysis.CompGraph.RespectsPreds`, `NumericalAnalysis.CompGraph.respectsPreds_def`,
  `NumericalAnalysis.CompGraph.respectsPreds_iff`,
  `NumericalAnalysis.CompGraph.RespectsPreds.op_eq`,
  `NumericalAnalysis.CompGraph.RespectsPreds.eval_eq`.
- `NumericalAnalysis.CompGraph.evalWith`, `NumericalAnalysis.CompGraph.evalWith_eq`,
  `NumericalAnalysis.CompGraph.evalWith_eq_of_le`, `NumericalAnalysis.CompGraph.evalWith_congr`,
  `NumericalAnalysis.CompGraph.eval`, `NumericalAnalysis.CompGraph.eval_def`,
  `NumericalAnalysis.CompGraph.eval_eq`, `NumericalAnalysis.CompGraph.perturbedEval`,
  `NumericalAnalysis.CompGraph.perturbedEval_def`, `NumericalAnalysis.CompGraph.perturbedEval_eq`,
  `NumericalAnalysis.CompGraph.perturbedEval_of_mem`,
  `NumericalAnalysis.CompGraph.perturbedEval_of_not_mem`,
  `NumericalAnalysis.CompGraph.perturbedEval_empty`,
  `NumericalAnalysis.CompGraph.perturbedEval_congr_on`,
  `NumericalAnalysis.CompGraph.perturbedEval_eq_eval_of_eq_on`.
- `NumericalAnalysis.CompGraph.hybridEval`, `NumericalAnalysis.CompGraph.hybridEval_def`,
  `NumericalAnalysis.CompGraph.hybridEval_eq`,
  `NumericalAnalysis.CompGraph.hybridEval_eq_perturbedEval_filter`,
  `NumericalAnalysis.CompGraph.downstreamEval`, `NumericalAnalysis.CompGraph.downstreamEval_def`,
  `NumericalAnalysis.CompGraph.downstreamEval_of_lt`,
  `NumericalAnalysis.CompGraph.downstreamEval_self`,
  `NumericalAnalysis.CompGraph.downstreamEval_of_gt`,
  `NumericalAnalysis.CompGraph.stepJump`, `NumericalAnalysis.CompGraph.stepJump_def`,
  `NumericalAnalysis.CompGraph.stepJump_eq_perturbedEval`.
- `NumericalAnalysis.CompGraph.hybridEval_zero`, `NumericalAnalysis.CompGraph.hybridEval_of_ge`,
  `NumericalAnalysis.CompGraph.hybridEval_of_lt`, `NumericalAnalysis.CompGraph.hybridEval_self`,
  `NumericalAnalysis.CompGraph.hybridEval_succ_self_of_mem`,
  `NumericalAnalysis.CompGraph.hybridEval_succ_of_not_mem`,
  `NumericalAnalysis.CompGraph.hybridEval_eq_downstreamEval`,
  `NumericalAnalysis.CompGraph.hybridEval_succ_eq_downstreamEval`,
  `NumericalAnalysis.CompGraph.hybridEval_succ_apply_self_sub`.

## References

* Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning Operators*,
  arXiv:2607.25494 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### Core Graph Structure -/

section Core

/-- A typed acyclic computational graph on `n` vertices ordered topologically by `Fin n`.
Each vertex `v` carries a normed output space `Space v`, a parameter or local state space
`State v`, a predecessor subset `preds v` of strictly earlier vertices, a realized state `theta v`,
and a local operator `op v`. -/
structure CompGraph (n : ℕ) where
  /-- Ambient output space at each vertex `v : Fin n`. -/
  Space : Fin n → Type*
  /-- Normed additive commutative group structure on each vertex space `Space v`. -/
  instNorm : ∀ v, NormedAddCommGroup (Space v)
  /-- Parameter or local state type at each vertex `v : Fin n`. -/
  State : Fin n → Type*
  /-- Predecessor vertices strictly preceding `v` in topological order. -/
  preds : (v : Fin n) → Finset {u : Fin n // u < v}
  /-- Realized parameter or state at each vertex `v : Fin n`. -/
  theta : (v : Fin n) → State v
  /-- Local operator at vertex `v` mapping predecessor outputs and vertex state to `Space v`. -/
  op : (v : Fin n) → ((u : {u : Fin n // u < v}) → Space u.val) → State v → Space v

namespace CompGraph

variable {n : ℕ}

/-- Normed additive commutative group instance on the output space `G.Space v`. -/
instance instNormedAddCommGroupSpace (G : CompGraph n) (v : Fin n) :
    NormedAddCommGroup (G.Space v) :=
  G.instNorm v

/-- Predecessor-locality condition: `G.op v x θ` depends on its upstream input `x` only through
vertices in `G.preds v`. -/
def RespectsPreds (G : CompGraph n) : Prop :=
  ∀ v θ x y, (∀ u ∈ G.preds v, x u = y u) → G.op v x θ = G.op v y θ

/-- Definitional expansion of `CompGraph.RespectsPreds`. -/
theorem respectsPreds_def (G : CompGraph n) :
    G.RespectsPreds =
      (∀ v θ x y, (∀ u ∈ G.preds v, x u = y u) → G.op v x θ = G.op v y θ) := by
  rfl

/-- Characterization of `CompGraph.RespectsPreds`. -/
theorem respectsPreds_iff (G : CompGraph n) :
    G.RespectsPreds ↔
      ∀ v θ x y, (∀ u ∈ G.preds v, x u = y u) → G.op v x θ = G.op v y θ := by
  rfl

/-- Operator congruence under `CompGraph.RespectsPreds` when upstream assignments agree on
`G.preds v`. -/
theorem RespectsPreds.op_eq {G : CompGraph n} (hG : G.RespectsPreds) (v : Fin n)
    (θ : G.State v) {x y : (u : {u : Fin n // u < v}) → G.Space u.val}
    (hxy : ∀ u ∈ G.preds v, x u = y u) :
    G.op v x θ = G.op v y θ := by
  exact hG v θ x y hxy

end CompGraph

end Core

/-! ### Execution Operators and Downstream Continuations -/

namespace CompGraph

section Execution

variable {n : ℕ}

/-- Evaluate a computational graph `G` in topological order under an operator family `execOp`. -/
def evalWith (G : CompGraph n)
    (execOp : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (v : Fin n) : G.Space v :=
  execOp v (fun u ↦ G.evalWith execOp u.val) (G.theta v)
termination_by v.val
decreasing_by exact u.property

/-- One-step unfolding equation for `CompGraph.evalWith`. -/
theorem evalWith_eq (G : CompGraph n)
    (execOp : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (v : Fin n) :
    G.evalWith execOp v = execOp v (fun u ↦ G.evalWith execOp u.val) (G.theta v) := by
  rw [evalWith]

/-- Prefix congruence for `CompGraph.evalWith`: if `execOp₁` and `execOp₂` agree on all vertices
`w ≤ v`, then `G.evalWith execOp₁ v = G.evalWith execOp₂ v`. -/
theorem evalWith_eq_of_le (G : CompGraph n)
    (execOp₁ execOp₂ :
      (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    {v : Fin n} (h : ∀ w ≤ v, ∀ x θ, execOp₁ w x θ = execOp₂ w x θ) :
    G.evalWith execOp₁ v = G.evalWith execOp₂ v := by
  have hmain : ∀ k (w : Fin n), w.val = k →
      (∀ u ≤ w, ∀ x θ, execOp₁ u x θ = execOp₂ u x θ) →
      G.evalWith execOp₁ w = G.evalWith execOp₂ w := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hw hle
      rw [evalWith_eq, evalWith_eq, hle w le_rfl]
      congr 1
      funext u
      have hu_lt : u.val.val < k := hw ▸ u.property
      exact ih u.val.val hu_lt u.val rfl fun z hz x θ ↦ hle z (hz.trans u.property.le) x θ
  exact hmain v.val v rfl h

/-- Global congruence for `CompGraph.evalWith`. -/
theorem evalWith_congr (G : CompGraph n)
    {execOp₁ execOp₂ :
      (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v}
    (h : ∀ v x θ, execOp₁ v x θ = execOp₂ v x θ) :
    G.evalWith execOp₁ = G.evalWith execOp₂ :=
  funext fun _ ↦ G.evalWith_eq_of_le execOp₁ execOp₂ fun w _ x θ ↦ h w x θ

/-- Exact evaluation of `G` using its nominal operators `G.op`. -/
def eval (G : CompGraph n) : (v : Fin n) → G.Space v :=
  G.evalWith G.op

/-- Definitional expansion of `CompGraph.eval`. -/
theorem eval_def (G : CompGraph n) : G.eval = G.evalWith G.op := by rfl

/-- One-step unfolding equation for `CompGraph.eval`. -/
theorem eval_eq (G : CompGraph n) (v : Fin n) :
    G.eval v = G.op v (fun u ↦ G.eval u.val) (G.theta v) := by
  exact G.evalWith_eq G.op v

/-- Under `CompGraph.RespectsPreds`, `G.eval v` depends only on input coordinates in `G.preds v`. -/
theorem RespectsPreds.eval_eq {G : CompGraph n} (hG : G.RespectsPreds) (v : Fin n)
    {x : (u : {u : Fin n // u < v}) → G.Space u.val} (hx : ∀ u ∈ G.preds v, x u = G.eval u.val) :
    G.eval v = G.op v x (G.theta v) := by
  rw [CompGraph.eval_eq]
  exact hG.op_eq v (G.theta v) fun u hu ↦ (hx u hu).symm

/-- Perturbed evaluation of `G`, substituting `opTilde w` for `G.op w` at every vertex `w ∈ P`. -/
def perturbedEval (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) : (v : Fin n) → G.Space v :=
  G.evalWith fun w x θ ↦ if w ∈ P then opTilde w x θ else G.op w x θ

/-- Definitional expansion of `CompGraph.perturbedEval`. -/
theorem perturbedEval_def (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) :
    G.perturbedEval opTilde P =
      G.evalWith fun w x θ ↦ if w ∈ P then opTilde w x θ else G.op w x θ := by
  rfl

/-- One-step unfolding equation for `CompGraph.perturbedEval` at vertex `v`. -/
theorem perturbedEval_eq (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (v : Fin n) :
    G.perturbedEval opTilde P v =
      if v ∈ P then
        opTilde v (fun u ↦ G.perturbedEval opTilde P u.val) (G.theta v)
      else
        G.op v (fun u ↦ G.perturbedEval opTilde P u.val) (G.theta v) := by
  rw [perturbedEval_def, evalWith_eq]

/-- One-step unfolding of `CompGraph.perturbedEval` at a perturbed vertex `v ∈ P`. -/
theorem perturbedEval_of_mem (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    {P : Finset (Fin n)} {v : Fin n} (hv : v ∈ P) :
    G.perturbedEval opTilde P v =
      opTilde v (fun u ↦ G.perturbedEval opTilde P u.val) (G.theta v) := by
  rw [perturbedEval_eq, ite_eq_left_iff.mpr fun h ↦ (h hv).elim]

/-- One-step unfolding of `CompGraph.perturbedEval` at an unperturbed vertex `v ∉ P`. -/
theorem perturbedEval_of_not_mem (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    {P : Finset (Fin n)} {v : Fin n} (hv : v ∉ P) :
    G.perturbedEval opTilde P v =
      G.op v (fun u ↦ G.perturbedEval opTilde P u.val) (G.theta v) := by
  rw [perturbedEval_eq, ite_eq_right_iff.mpr fun h ↦ (hv h).elim]

/-- Perturbing the empty set of vertices leaves evaluation unchanged. -/
@[simp, grind =]
theorem perturbedEval_empty (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v) :
    G.perturbedEval opTilde ∅ = G.eval := by
  rw [perturbedEval_def, eval_def]
  exact G.evalWith_congr fun _ _ _ ↦ by simp

/-- Subset congruence for `CompGraph.perturbedEval`: only operators at vertices in `P` affect the
perturbed trajectory. -/
theorem perturbedEval_congr_on (G : CompGraph n)
    {opTilde₁ opTilde₂ :
      (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v}
    {P : Finset (Fin n)} (h : ∀ w ∈ P, ∀ x θ, opTilde₁ w x θ = opTilde₂ w x θ) :
    G.perturbedEval opTilde₁ P = G.perturbedEval opTilde₂ P := by
  rw [perturbedEval_def, perturbedEval_def]
  refine G.evalWith_congr fun w x θ ↦ ?_
  by_cases hw : w ∈ P
  · simp [hw, h w hw x θ]
  · simp [hw]

/-- If `opTilde` agrees with `G.op` at every vertex in `P`, then `perturbedEval` equals `eval`. -/
theorem perturbedEval_eq_eval_of_eq_on (G : CompGraph n)
    {opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v}
    {P : Finset (Fin n)} (h : ∀ w ∈ P, ∀ x θ, opTilde w x θ = G.op w x θ) :
    G.perturbedEval opTilde P = G.eval := by
  rw [perturbedEval_def, eval_def]
  refine G.evalWith_congr fun w x θ ↦ ?_
  by_cases hw : w ∈ P
  · simp [hw, h w hw x θ]
  · simp [hw]

/-- Hybrid trajectory at step `k : ℕ`, replacing `G.op w` by `opTilde w` at vertices `w ∈ P`
with `w.1 < k`. -/
def hybridEval (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (k : ℕ) : (v : Fin n) → G.Space v :=
  G.evalWith fun w x θ ↦ if w ∈ P ∧ w.val < k then opTilde w x θ else G.op w x θ

/-- Definitional expansion of `CompGraph.hybridEval`. -/
theorem hybridEval_def (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (k : ℕ) :
    G.hybridEval opTilde P k =
      G.evalWith fun w x θ ↦ if w ∈ P ∧ w.val < k then opTilde w x θ else G.op w x θ := by
  rfl

/-- One-step unfolding equation for `CompGraph.hybridEval` at vertex `v`. -/
theorem hybridEval_eq (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (k : ℕ) (v : Fin n) :
    G.hybridEval opTilde P k v =
      if v ∈ P ∧ v.val < k then
        opTilde v (fun u ↦ G.hybridEval opTilde P k u.val) (G.theta v)
      else
        G.op v (fun u ↦ G.hybridEval opTilde P k u.val) (G.theta v) := by
  rw [hybridEval_def, evalWith_eq]

/-- The `k`-th hybrid trajectory coincides with `perturbedEval` on the filtered prefix subset
`{w ∈ P | w.1 < k}`. -/
theorem hybridEval_eq_perturbedEval_filter (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (k : ℕ) :
    G.hybridEval opTilde P k = G.perturbedEval opTilde (P.filter fun w ↦ w.val < k) := by
  rw [hybridEval_def, perturbedEval_def]
  exact G.evalWith_congr fun w _ _ ↦ by simp

/-- Downstream continuation from cut vertex `p` injected with `z : G.Space p`: vertices `w < p`
use perturbed evaluation on `P`, vertex `p` is fixed to `z`, and vertices `p < w` use `G.op`. -/
def downstreamEval (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) (z : G.Space p) : (v : Fin n) → G.Space v :=
  G.evalWith fun w x θ ↦
    if w < p then
      if w ∈ P then opTilde w x θ else G.op w x θ
    else if h : w = p then
      h ▸ z
    else
      G.op w x θ

/-- Definitional expansion of `CompGraph.downstreamEval`. -/
theorem downstreamEval_def (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) (z : G.Space p) :
    G.downstreamEval opTilde P p z =
      G.evalWith fun w x θ ↦
        if w < p then
          if w ∈ P then opTilde w x θ else G.op w x θ
        else if h : w = p then
          h ▸ z
        else
          G.op w x θ := by
  rfl

/-- Upstream of cut vertex `p`, `downstreamEval` agrees with `perturbedEval`. -/
@[simp, grind =]
theorem downstreamEval_of_lt (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) (z : G.Space p) {v : Fin n} (hv : v < p) :
    G.downstreamEval opTilde P p z v = G.perturbedEval opTilde P v := by
  rw [downstreamEval_def, perturbedEval_def]
  exact G.evalWith_eq_of_le _ _ fun w hw _ _ ↦ by simp [lt_of_le_of_lt hw hv]

/-- At cut vertex `p`, `downstreamEval` returns the injected value `z`. -/
@[simp, grind =]
theorem downstreamEval_self (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) (z : G.Space p) :
    G.downstreamEval opTilde P p z p = z := by
  rw [downstreamEval_def, evalWith_eq]
  simp

/-- Strictly downstream of cut vertex `p`, `downstreamEval` evaluates the nominal operator `G.op`
on the downstream trajectory. -/
theorem downstreamEval_of_gt (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) (z : G.Space p) {v : Fin n} (hv : p < v) :
    G.downstreamEval opTilde P p z v =
      G.op v (fun u ↦ G.downstreamEval opTilde P p z u.val) (G.theta v) := by
  rw [downstreamEval_def, evalWith_eq]
  simp [not_lt_of_gt hv, ne_of_gt hv]

/-- Local perturbation jump at vertex `p`, defined as `opTilde p - G.op p` evaluated on the hybrid
trajectory at step `p.1`. -/
def stepJump (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) : G.Space p :=
  opTilde p (fun u ↦ G.hybridEval opTilde P p.val u.val) (G.theta p) -
    G.op p (fun u ↦ G.hybridEval opTilde P p.val u.val) (G.theta p)

/-- Definitional expansion of `CompGraph.stepJump`. -/
theorem stepJump_def (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) :
    G.stepJump opTilde P p =
      opTilde p (fun u ↦ G.hybridEval opTilde P p.val u.val) (G.theta p) -
        G.op p (fun u ↦ G.hybridEval opTilde P p.val u.val) (G.theta p) := by
  rfl

end Execution

/-! ### Hybrid Boundary and Downstream Decomposition Identities -/

section HybridIdentities

variable {n : ℕ}

/-- At step `0`, the hybrid trajectory coincides with nominal evaluation `G.eval`. -/
@[simp, grind =]
theorem hybridEval_zero (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) :
    G.hybridEval opTilde P 0 = G.eval := by
  rw [hybridEval_def, eval_def]
  exact G.evalWith_congr fun _ _ _ ↦ by simp

/-- For `n ≤ k`, the hybrid trajectory coincides with full perturbed evaluation
`G.perturbedEval opTilde P`. -/
theorem hybridEval_of_ge (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) {k : ℕ} (hk : n ≤ k) :
    G.hybridEval opTilde P k = G.perturbedEval opTilde P := by
  rw [hybridEval_def, perturbedEval_def]
  refine G.evalWith_congr fun w _ _ ↦ ?_
  have hwk : w.val < k := lt_of_lt_of_le w.isLt hk
  by_cases hwP : w ∈ P
  · simp [hwP, hwk]
  · simp [hwP]

/-- Strict prefix equivalence: for `v.1 < k`, `hybridEval opTilde P k v` equals
`perturbedEval opTilde P v`. -/
theorem hybridEval_of_lt (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) {k : ℕ} {v : Fin n} (hv : v.val < k) :
    G.hybridEval opTilde P k v = G.perturbedEval opTilde P v := by
  rw [hybridEval_def, perturbedEval_def]
  refine G.evalWith_eq_of_le _ _ fun w hw _ _ ↦ ?_
  have hwk : w.val < k := lt_of_le_of_lt hw hv
  by_cases hwP : w ∈ P
  · simp [hwP, hwk]
  · simp [hwP]

/-- At step `p.1`, vertex `p` evaluates the nominal operator `G.op p` on the upstream perturbed
trajectory. -/
theorem hybridEval_self (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) :
    G.hybridEval opTilde P p.val p =
      G.op p (fun u ↦ G.perturbedEval opTilde P u.val) (G.theta p) := by
  rw [hybridEval_eq, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl p.val h.2).elim]
  congr 1
  funext u
  exact G.hybridEval_of_lt opTilde P u.property

/-- For `p ∈ P`, at step `p.1 + 1`, vertex `p` evaluates `opTilde p` on the upstream perturbed
trajectory. -/
theorem hybridEval_succ_self_of_mem (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    {P : Finset (Fin n)} {p : Fin n} (hp : p ∈ P) :
    G.hybridEval opTilde P (p.val + 1) p =
      opTilde p (fun u ↦ G.perturbedEval opTilde P u.val) (G.theta p) := by
  rw [G.hybridEval_of_lt opTilde P (Nat.lt_succ_self p.val), G.perturbedEval_of_mem opTilde hp]

/-- Since `hybridEval` at step `p.1` agrees upstream of `p` with `perturbedEval`, `stepJump` at `p`
equals `opTilde p - G.op p` evaluated on `perturbedEval`. -/
theorem stepJump_eq_perturbedEval (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) :
    G.stepJump opTilde P p =
      opTilde p (fun u ↦ G.perturbedEval opTilde P u.val) (G.theta p) -
        G.op p (fun u ↦ G.perturbedEval opTilde P u.val) (G.theta p) := by
  rw [stepJump_def]
  have hup :
      (fun u : {u : Fin n // u < p} ↦ G.hybridEval opTilde P p.val u.val) =
        (fun u : {u : Fin n // u < p} ↦ G.perturbedEval opTilde P u.val) := by
    funext u
    exact G.hybridEval_of_lt opTilde P u.property
  rw [hup]

/-- If vertex `⟨k, hk⟩` is not in `P`, advancing from step `k` to `k + 1` leaves the hybrid
trajectory unchanged. -/
theorem hybridEval_succ_of_not_mem (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) {k : ℕ} (hk : k < n) (hnmem : (⟨k, hk⟩ : Fin n) ∉ P) :
    G.hybridEval opTilde P (k + 1) = G.hybridEval opTilde P k := by
  rw [hybridEval_def, hybridEval_def]
  refine G.evalWith_congr fun w _ _ ↦ ?_
  rcases lt_trichotomy w.val k with hlt | heq | hgt
  · have hlt1 : w.val < k + 1 := Nat.lt_succ_of_lt hlt
    simp [hlt, hlt1]
  · have hweq : w = ⟨k, hk⟩ := Fin.ext heq
    subst hweq
    simp [hnmem]
  · have hnot1 : ¬ w.val < k + 1 := by omega
    have hnot0 : ¬ w.val < k := by omega
    simp [hnot1, hnot0]

private lemma hybridEval_eq_downstreamEval_of_bounds (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) {k : ℕ} (hk₀ : p.val ≤ k) (hk₁ : k ≤ p.val + 1) :
    G.hybridEval opTilde P k = G.downstreamEval opTilde P p (G.hybridEval opTilde P k p) := by
  funext v
  have hmain : ∀ m (w : Fin n), w.val = m →
      G.hybridEval opTilde P k w =
        G.downstreamEval opTilde P p (G.hybridEval opTilde P k p) w := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hw
      rcases lt_trichotomy w p with hlt | rfl | hgt
      · have hwk : w.val < k := lt_of_lt_of_le hlt hk₀
        rw [G.hybridEval_of_lt opTilde P hwk, G.downstreamEval_of_lt opTilde P p _ hlt]
      · rw [G.downstreamEval_self]
      · have hw_not_lt : ¬ w.val < k := by
          have hp_lt : p.val < w.val := hgt
          omega
        rw [hybridEval_eq, ite_eq_right_iff.mpr fun h ↦ (hw_not_lt h.2).elim]
        rw [G.downstreamEval_of_gt opTilde P p _ hgt]
        congr 1
        funext u
        have hu_lt : u.val.val < m := hw ▸ u.property
        exact ih u.val.val hu_lt u.val rfl
  exact hmain v.val v rfl

/-- At step `p.1`, the hybrid trajectory agrees everywhere with `downstreamEval` rooted at `p`
injected with `G.hybridEval opTilde P p.1 p`. -/
theorem hybridEval_eq_downstreamEval (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) :
    G.hybridEval opTilde P p.val =
      G.downstreamEval opTilde P p (G.hybridEval opTilde P p.val p) := by
  exact G.hybridEval_eq_downstreamEval_of_bounds opTilde P p le_rfl (Nat.le_succ p.val)

/-- At step `p.1 + 1`, the hybrid trajectory agrees everywhere with `downstreamEval` rooted at `p`
injected with `G.hybridEval opTilde P (p.1 + 1) p` (unconditionally for every `p : Fin n`). -/
theorem hybridEval_succ_eq_downstreamEval (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (p : Fin n) :
    G.hybridEval opTilde P (p.val + 1) =
      G.downstreamEval opTilde P p (G.hybridEval opTilde P (p.val + 1) p) := by
  exact G.hybridEval_eq_downstreamEval_of_bounds opTilde P p (Nat.le_succ p.val) le_rfl

/-- For `p ∈ P`, advancing the hybrid trajectory across vertex `p` changes the value at `p` by
exactly `G.stepJump opTilde P p`. -/
theorem hybridEval_succ_apply_self_sub (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) {p : Fin n} (hp : p ∈ P) :
    G.hybridEval opTilde P (p.val + 1) p - G.hybridEval opTilde P p.val p =
      G.stepJump opTilde P p := by
  rw [G.hybridEval_succ_self_of_mem opTilde hp, G.hybridEval_self opTilde P p,
    G.stepJump_eq_perturbedEval opTilde P p]

end HybridIdentities

end CompGraph

end NumericalAnalysis
