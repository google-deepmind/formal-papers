module

public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Threshold Boolean Networks, Interaction Graphs, and Signed Cycles

This module develops the algebraic and graph-theoretic foundations of Boolean networks on arbitrary
and finite node types `V`:

1. **Heaviside step function and threshold Boolean networks**: `PaperLib.Dynamics.heaviside`,
   `PaperLib.Dynamics.ThresholdNetwork`, and the induced threshold transition map
   `PaperLib.Dynamics.ThresholdNetwork.eval`, together with characterization lemmas
   (`heaviside_eq_true_iff`, `heaviside_eq_false_iff`, `heaviside_monotone`,
   `ThresholdNetwork.eval_apply_eq_true_iff`, `ThresholdNetwork.eval_apply_eq_false_iff`).
2. **Block and atomic updates**: `PaperLib.Dynamics.updateBlock` and
   `PaperLib.Dynamics.updateNode`, with membership/non-membership evaluation rules, empty/universal
   block identities, and fixed-point preservation (`updateBlock_empty`, `updateBlock_univ`,
   `updateBlock_eq_self_of_fixed`).
3. **Essential dependency and interaction digraphs**: `PaperLib.Dynamics.DependsOn`,
   `PaperLib.Dynamics.dependencyDigraph`, and
   `PaperLib.Dynamics.ThresholdNetwork.interactionDigraph`.
4. **Interaction signs and signed digraphs**: `PaperLib.Dynamics.InteractionSign` (as a two-element
   commutative group), `PaperLib.Dynamics.SignedDigraph` with subgraph ordering, underlying
   unsigned projection `SignedDigraph.toDigraph`, simple signed cycles
   `SignedDigraph.IsSimpleCycle`, and `SignedDigraph.HasPositiveCycle` /
   `SignedDigraph.HasNegativeCycle`.
5. **Signed interaction graphs and basic structural results**:
   `PaperLib.Dynamics.signedInteractionGraph`,
   `PaperLib.Dynamics.ThresholdNetwork.signedInteractionGraph`, dependency locality
   (`PaperLib.Dynamics.eval_eq_of_not_dependsOn`), threshold graph inclusions and unsigned
   projections, finite-orbit preperiodicity via `Dynamics.singlePreperiodicSet`, and signed 3-cycle
   witnesses on `Fin 3`.

## Main declarations

- `PaperLib.Dynamics.heaviside`, `PaperLib.Dynamics.ThresholdNetwork`,
  `PaperLib.Dynamics.ThresholdNetwork.eval`
- `PaperLib.Dynamics.updateBlock`, `PaperLib.Dynamics.updateNode`,
  `PaperLib.Dynamics.updateBlock_empty`, `PaperLib.Dynamics.updateBlock_univ`,
  `PaperLib.Dynamics.updateBlock_eq_self_of_fixed`
- `PaperLib.Dynamics.DependsOn`, `PaperLib.Dynamics.dependencyDigraph`,
  `PaperLib.Dynamics.ThresholdNetwork.interactionDigraph`
- `PaperLib.Dynamics.InteractionSign`, `PaperLib.Dynamics.SignedDigraph`,
  `PaperLib.Dynamics.SignedDigraph.toDigraph`, `PaperLib.Dynamics.SignedDigraph.IsSimpleCycle`,
  `PaperLib.Dynamics.SignedDigraph.HasPositiveCycle`,
  `PaperLib.Dynamics.SignedDigraph.HasNegativeCycle`
- `PaperLib.Dynamics.signedInteractionGraph`,
  `PaperLib.Dynamics.ThresholdNetwork.signedInteractionGraph`
- `PaperLib.Dynamics.eval_eq_of_not_dependsOn`,
  `PaperLib.Dynamics.ThresholdNetwork.dependencyDigraph_le`,
  `PaperLib.Dynamics.ThresholdNetwork.signedInteractionGraph_le`,
  `PaperLib.Dynamics.signedInteractionGraph_toDigraph`,
  `PaperLib.Dynamics.ThresholdNetwork.signedInteractionGraph_toDigraph`,
  `PaperLib.Dynamics.finite_mem_singlePreperiodicSet`,
  `PaperLib.Dynamics.exists_iterate_isPeriodicPt`,
  `PaperLib.Dynamics.exists_fin_three_threshold_pos_cycle_no_neg`,
  `PaperLib.Dynamics.exists_fin_three_threshold_neg_cycle_no_pos`

## References

- F. Robert, *Discrete Iterations*, Springer Berlin Heidelberg, 1986.
  DOI: `10.1007/978-3-642-61607-5`.
- R. Thomas, *Logical analysis of systems comprising feedback loops*,
  Journal of Theoretical Biology 73 (1978), no. 4, 631–656.
  DOI: `10.1016/0022-5193(78)90127-3`.
- J. Aracena, *Maximum Number of Fixed Points in Regulatory Boolean Networks*,
  Bulletin of Mathematical Biology 70 (2008), no. 5, 1398–1409.
  DOI: `10.1007/s11538-008-9304-7`.
* Jacques Demongeot, Sylvain Sené, *About block-parallel Boolean networks: a position paper*,
  arXiv:2204.10712 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

/-! ### Heaviside Step Function -/

section Heaviside

/-- The Heaviside step function on `ℝ`, returning `true` when `0 ≤ t` and `false` when `t < 0`. -/
@[expose]
noncomputable def heaviside (t : ℝ) : Bool := by
  classical exact decide (0 ≤ t)

/-- `heaviside t` evaluates to `true` if and only if `0 ≤ t`. -/
@[simp, grind =]
theorem heaviside_eq_true_iff (t : ℝ) : heaviside t = true ↔ 0 ≤ t := by
  classical simp [heaviside]

/-- `heaviside t` evaluates to `false` if and only if `t < 0`. -/
@[simp, grind =]
theorem heaviside_eq_false_iff (t : ℝ) : heaviside t = false ↔ t < 0 := by
  classical simp [heaviside, not_le]

/-- At `0`, the Heaviside step function takes value `true`. -/
@[simp]
theorem heaviside_zero : heaviside 0 = true :=
  (heaviside_eq_true_iff 0).mpr le_rfl

/-- For nonnegative `t`, `heaviside t = true`. -/
theorem heaviside_of_nonneg {t : ℝ} (ht : 0 ≤ t) : heaviside t = true :=
  (heaviside_eq_true_iff t).mpr ht

/-- For strictly negative `t`, `heaviside t = false`. -/
theorem heaviside_of_neg {t : ℝ} (ht : t < 0) : heaviside t = false :=
  (heaviside_eq_false_iff t).mpr ht

/-- The Heaviside step function is monotone from `ℝ` to `Bool`. -/
theorem heaviside_monotone : Monotone heaviside := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · rw [heaviside_of_nonneg ha, heaviside_of_nonneg (ha.trans hab)]
  · rw [heaviside_of_neg (lt_of_not_ge ha)]
    exact Bool.false_le _

end Heaviside

/-! ### Threshold Boolean Networks -/

section ThresholdNetwork

/-- A threshold Boolean network on a node type `V`, consisting of an interaction weight matrix
`weight` (where `weight i j` is the weight of the influence exerted by node `j` on node `i`) and
an activation threshold vector `threshold`. -/
@[ext]
structure ThresholdNetwork (V : Type*) where
  /-- `weight i j` is the real weight of the influence exerted by node `j` on node `i`. -/
  weight : V → V → ℝ
  /-- `threshold i` is the real activation threshold of node `i`. -/
  threshold : V → ℝ

namespace ThresholdNetwork

variable {V : Type*}

/-- The local transition map of a threshold Boolean network `N` on a finite node type `V`. -/
@[expose]
noncomputable def eval [Fintype V] (N : ThresholdNetwork V) (x : V → Bool) (i : V) : Bool :=
  heaviside ((∑ j : V, if x j then N.weight i j else 0) - N.threshold i)

/-- Pointwise evaluation formula for `PaperLib.Dynamics.ThresholdNetwork.eval` in terms of
`heaviside`. -/
theorem eval_eq_heaviside_sum [Fintype V] (N : ThresholdNetwork V) (x : V → Bool) (i : V) :
    N.eval x i = heaviside ((∑ j : V, if x j then N.weight i j else 0) - N.threshold i) :=
  rfl

/-- `N.eval x i = true` if and only if the weighted input sum at `i` is at least `N.threshold i`. -/
@[simp, grind =]
theorem eval_apply_eq_true_iff [Fintype V] (N : ThresholdNetwork V) (x : V → Bool) (i : V) :
    N.eval x i = true ↔ N.threshold i ≤ ∑ j : V, if x j then N.weight i j else 0 := by
  rw [eval_eq_heaviside_sum, heaviside_eq_true_iff, sub_nonneg]

/-- `N.eval x i = false` if and only if the weighted input sum at `i` is strictly below
`N.threshold i`. -/
@[simp, grind =]
theorem eval_apply_eq_false_iff [Fintype V] (N : ThresholdNetwork V) (x : V → Bool) (i : V) :
    N.eval x i = false ↔ (∑ j : V, if x j then N.weight i j else 0) < N.threshold i := by
  rw [eval_eq_heaviside_sum, heaviside_eq_false_iff, sub_lt_zero]

end ThresholdNetwork

end ThresholdNetwork

/-! ### Block and Atomic Updates -/

section BlockUpdate

/-- The `B`-block update operator associated to `f : (V → Bool) → (V → Bool)` and a finite block
`B : Finset V`, updating coordinates in `B` according to `f` and leaving coordinates outside `B`
unchanged. -/
@[expose]
noncomputable def updateBlock {V : Type*} (f : (V → Bool) → (V → Bool)) (B : Finset V)
    (x : V → Bool) (i : V) : Bool := by
  classical exact if i ∈ B then f x i else x i

/-- The atomic single-node update operator `updateBlock f {j}` updating only node `j`. -/
noncomputable abbrev updateNode {V : Type*} (f : (V → Bool) → (V → Bool)) (j : V) :
    (V → Bool) → (V → Bool) :=
  updateBlock f {j}

/-- On coordinates `i ∈ B`, `updateBlock f B x i` equals `f x i`. -/
@[simp, grind =]
theorem updateBlock_of_mem {V : Type*} {f : (V → Bool) → (V → Bool)} {B : Finset V}
    {x : V → Bool} {i : V} (hi : i ∈ B) : updateBlock f B x i = f x i := by
  classical
  change (if i ∈ B then f x i else x i) = f x i
  simp [hi]

/-- On coordinates `i ∉ B`, `updateBlock f B x i` leaves `x i` unchanged. -/
@[simp, grind =]
theorem updateBlock_of_notMem {V : Type*} {f : (V → Bool) → (V → Bool)} {B : Finset V}
    {x : V → Bool} {i : V} (hi : i ∉ B) : updateBlock f B x i = x i := by
  classical
  change (if i ∈ B then f x i else x i) = x i
  simp [hi]

/-- Updating the empty block yields the identity map on configurations. -/
@[simp]
theorem updateBlock_empty {V : Type*} (f : (V → Bool) → (V → Bool)) :
    updateBlock f ∅ = id := by
  funext x i
  exact updateBlock_of_notMem (Finset.notMem_empty i)

/-- Updating the full vertex block `Finset.univ` recovers `f`. -/
theorem updateBlock_univ {V : Type*} [Fintype V] (f : (V → Bool) → (V → Bool)) :
    updateBlock f Finset.univ = f := by
  funext x i
  exact updateBlock_of_mem (Finset.mem_univ i)

/-- Every fixed point of `f` is fixed by `updateBlock f B` for every block `B`. -/
theorem updateBlock_eq_self_of_fixed {V : Type*} {f : (V → Bool) → (V → Bool)} (B : Finset V)
    {x : V → Bool} (hx : f x = x) : updateBlock f B x = x := by
  classical
  funext i
  by_cases hi : i ∈ B
  · rw [updateBlock_of_mem hi, hx]
  · exact updateBlock_of_notMem hi

/-- Atomic update at `j` evaluates to `f x j` at node `j`. -/
theorem updateNode_apply_self {V : Type*} (f : (V → Bool) → (V → Bool)) (j : V) (x : V → Bool) :
    updateNode f j x j = f x j :=
  updateBlock_of_mem (Finset.mem_singleton_self j)

/-- Atomic update at `j` leaves all nodes `i ≠ j` unchanged. -/
theorem updateNode_apply_ne {V : Type*} {f : (V → Bool) → (V → Bool)} {j i : V} {x : V → Bool}
    (hij : i ≠ j) : updateNode f j x i = x i :=
  updateBlock_of_notMem (Finset.notMem_singleton.mpr hij)

end BlockUpdate

/-! ### Essential Dependency and Threshold Interaction Digraphs -/

section DependencyAndInteractionGraph

/-- Node `i` essentially influences node `j` in `f` if toggling coordinate `i` can change the
output `f _ j`. -/
@[expose]
def DependsOn {V : Type*} (f : (V → Bool) → (V → Bool)) (i j : V) : Prop := by
  classical exact ∃ x : V → Bool, f (Function.update x i false) j ≠ f (Function.update x i true) j

/-- Characterization of `DependsOn f i j` with an explicit `[DecidableEq V]` instance. -/
theorem dependsOn_iff {V : Type*} [DecidableEq V] (f : (V → Bool) → (V → Bool)) (i j : V) :
    DependsOn f i j ↔
      ∃ x : V → Bool, f (Function.update x i false) j ≠ f (Function.update x i true) j := by
  classical
  have hdec : (inferInstance : DecidableEq V) = Classical.decEq V := Subsingleton.elim _ _
  rw [DependsOn]
  congr!

/-- The essential dependency digraph `D_dep(f)` on `V`, with arc `i → j` iff `DependsOn f i j`. -/
@[expose]
def dependencyDigraph {V : Type*} (f : (V → Bool) → (V → Bool)) : Digraph V where
  Adj := DependsOn f

/-- Adjacency characterization for `PaperLib.Dynamics.dependencyDigraph`. -/
@[simp, grind =]
theorem dependencyDigraph_adj {V : Type*} (f : (V → Bool) → (V → Bool)) (i j : V) :
    (dependencyDigraph f).Adj i j ↔ DependsOn f i j :=
  Iff.rfl

/-- The interaction digraph `D(W)` of a threshold Boolean network `N`, with arc `i → j` iff
`N.weight j i ≠ 0`. -/
@[expose]
def ThresholdNetwork.interactionDigraph {V : Type*} (N : ThresholdNetwork V) : Digraph V where
  Adj i j := N.weight j i ≠ 0

/-- Adjacency characterization for `PaperLib.Dynamics.ThresholdNetwork.interactionDigraph`. -/
@[simp, grind =]
theorem ThresholdNetwork.interactionDigraph_adj {V : Type*} (N : ThresholdNetwork V) (i j : V) :
    N.interactionDigraph.Adj i j ↔ N.weight j i ≠ 0 :=
  Iff.rfl

end DependencyAndInteractionGraph

/-! ### Interaction Signs and Signed Digraphs -/

section InteractionSign

/-- The two-element sign group `{+1, -1}` labeling activating (`.pos`) and inhibiting (`.neg`)
interactions in a signed digraph. -/
inductive InteractionSign : Type
  | pos
  | neg
  deriving DecidableEq, Repr

namespace InteractionSign

/-- Default activating sign `.pos`. -/
instance : Inhabited InteractionSign := ⟨.pos⟩

/-- Commutative group structure on `{.pos, .neg}` with identity `.pos` and self-inverse `.neg`. -/
instance : CommGroup InteractionSign where
  mul
    | .pos, s => s
    | s, .pos => s
    | .neg, .neg => .pos
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := .pos
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv := id
  inv_mul_cancel a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

/-- Finite type instance enumerating `.pos` and `.neg`. -/
instance : Fintype InteractionSign where
  elems := {.pos, .neg}
  complete s := by cases s <;> simp

/-- `InteractionSign` is nontrivial since `.pos ≠ .neg`. -/
@[expose]
instance : Nontrivial InteractionSign :=
  ⟨⟨.pos, .neg, InteractionSign.noConfusion⟩⟩

/-- The identity sign `1` in `InteractionSign` is `.pos`. -/
@[simp]
theorem one_eq_pos : (1 : InteractionSign) = .pos := rfl

/-- Left multiplication by `.pos` is the identity on `InteractionSign`. -/
@[simp]
theorem pos_mul (s : InteractionSign) : InteractionSign.pos * s = s := rfl

/-- Right multiplication by `.pos` is the identity on `InteractionSign`. -/
@[simp]
theorem mul_pos (s : InteractionSign) : s * InteractionSign.pos = s := by
  cases s <;> rfl

/-- Product of two negative signs is `.pos`. -/
@[simp]
theorem neg_mul_neg : InteractionSign.neg * InteractionSign.neg = .pos := rfl

/-- Every sign squares to `.pos`. -/
@[simp]
theorem mul_self_eq_pos (s : InteractionSign) : s * s = .pos := by
  cases s <;> rfl

/-- `InteractionSign` has cardinality `2`. -/
@[simp]
theorem card_eq_two : Fintype.card InteractionSign = 2 := rfl

end InteractionSign

end InteractionSign

section SignedDigraph

/-- A signed digraph on vertex type `V`, recording directed arcs `(i, s, j)` of sign
`s : InteractionSign` via separate positive (`pos`) and negative (`neg`) unsigned digraphs. -/
structure SignedDigraph (V : Type*) where
  /-- Positive-sign directed arcs. -/
  pos : Digraph V
  /-- Negative-sign directed arcs. -/
  neg : Digraph V

namespace SignedDigraph

variable {V : Type*}

/-- `G.Adj i s j` asserts a directed arc from `i` to `j` with sign `s`. -/
@[expose]
def Adj (G : SignedDigraph V) (i : V) (s : InteractionSign) (j : V) : Prop :=
  match s with
  | .pos => G.pos.Adj i j
  | .neg => G.neg.Adj i j

/-- Positive-arc adjacency in `SignedDigraph` reduces to `G.pos.Adj`. -/
theorem adj_pos (G : SignedDigraph V) (i j : V) : G.Adj i .pos j ↔ G.pos.Adj i j :=
  Iff.rfl

/-- Negative-arc adjacency in `SignedDigraph` reduces to `G.neg.Adj`. -/
theorem adj_neg (G : SignedDigraph V) (i j : V) : G.Adj i .neg j ↔ G.neg.Adj i j :=
  Iff.rfl

/-- Two signed digraphs are equal iff they have the same signed arcs. -/
@[ext]
theorem ext {G₁ G₂ : SignedDigraph V} (h : ∀ i s j, G₁.Adj i s j ↔ G₂.Adj i s j) :
    G₁ = G₂ := by
  cases G₁; cases G₂
  congr 1
  · ext i j; exact h i .pos j
  · ext i j; exact h i .neg j

/-- Spanning subdigraph partial order on `SignedDigraph V` (`G₁ ≤ G₂` iff every signed arc of
`G₁` is in `G₂`). -/
instance : PartialOrder (SignedDigraph V) where
  le G₁ G₂ := ∀ ⦃i s j⦄, G₁.Adj i s j → G₂.Adj i s j
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm G₁ G₂ h₁₂ h₂₁ := by
    ext i s j
    exact ⟨@h₁₂ i s j, @h₂₁ i s j⟩

/-- Characterization of the spanning subdigraph order on `SignedDigraph V`. -/
theorem le_iff {G₁ G₂ : SignedDigraph V} :
    G₁ ≤ G₂ ↔ ∀ ⦃i s j⦄, G₁.Adj i s j → G₂.Adj i s j :=
  Iff.rfl

/-- The underlying unsigned digraph of a signed digraph `G`, forgetting arc signs. -/
@[expose]
def toDigraph (G : SignedDigraph V) : Digraph V where
  Adj i j := ∃ s : InteractionSign, G.Adj i s j

/-- Adjacency characterization for `PaperLib.Dynamics.SignedDigraph.toDigraph`. -/
@[grind =]
theorem toDigraph_adj (G : SignedDigraph V) (i j : V) :
    G.toDigraph.Adj i j ↔ ∃ s : InteractionSign, G.Adj i s j :=
  Iff.rfl

/-- Taking the underlying unsigned digraph is monotone. -/
theorem toDigraph_mono : Monotone (toDigraph (V := V)) :=
  fun _ _ hle _ _ ⟨s, hs⟩ ↦ ⟨s, hle hs⟩

/-- A pair `(vs, ss)` forms a simple signed cycle in `G` if `vs` is nonempty and duplicate-free,
`ss` has the same length as `vs`, and `(vs[k], ss[k], vs[(k + 1) % vs.length])` is a signed arc
of `G` for every `0 ≤ k < vs.length`. -/
@[expose]
def IsSimpleCycle (G : SignedDigraph V) (vs : List V) (ss : List InteractionSign) : Prop :=
  vs ≠ [] ∧ vs.Nodup ∧ vs.length = ss.length ∧
    ∀ k (hk : k < vs.length) (hks : k < ss.length),
      G.Adj vs[k] ss[k] (vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega)))

/-- Indexed arc access along a simple signed cycle. -/
theorem IsSimpleCycle.adj {G : SignedDigraph V} {vs : List V} {ss : List InteractionSign}
    (h : G.IsSimpleCycle vs ss) {k : ℕ} (hk : k < vs.length) :
    G.Adj vs[k] (ss[k]'(h.2.2.1 ▸ hk))
      (vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega))) :=
  h.2.2.2 k hk (h.2.2.1 ▸ hk)

/-- Simple signed cycles are preserved under spanning signed-digraph inclusions. -/
theorem IsSimpleCycle.mono {G₁ G₂ : SignedDigraph V} (hle : G₁ ≤ G₂) {vs : List V}
    {ss : List InteractionSign} (h : G₁.IsSimpleCycle vs ss) : G₂.IsSimpleCycle vs ss :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk hks ↦ hle (h.2.2.2 k hk hks)⟩

/-- `G` has a positive simple cycle if it admits a simple signed cycle `(vs, ss)` whose sign
product `ss.prod` equals `.pos`. -/
@[expose]
def HasPositiveCycle (G : SignedDigraph V) : Prop :=
  ∃ (vs : List V) (ss : List InteractionSign), G.IsSimpleCycle vs ss ∧ ss.prod = .pos

/-- `G` has a negative simple cycle if it admits a simple signed cycle `(vs, ss)` whose sign
product `ss.prod` equals `.neg`. -/
@[expose]
def HasNegativeCycle (G : SignedDigraph V) : Prop :=
  ∃ (vs : List V) (ss : List InteractionSign), G.IsSimpleCycle vs ss ∧ ss.prod = .neg

/-- Positive simple cycles are preserved under spanning signed-digraph inclusions. -/
theorem HasPositiveCycle.mono {G₁ G₂ : SignedDigraph V} (hle : G₁ ≤ G₂)
    (h : G₁.HasPositiveCycle) : G₂.HasPositiveCycle :=
  let ⟨vs, ss, hcyc, hprod⟩ := h
  ⟨vs, ss, hcyc.mono hle, hprod⟩

/-- Negative simple cycles are preserved under spanning signed-digraph inclusions. -/
theorem HasNegativeCycle.mono {G₁ G₂ : SignedDigraph V} (hle : G₁ ≤ G₂)
    (h : G₁.HasNegativeCycle) : G₂.HasNegativeCycle :=
  let ⟨vs, ss, hcyc, hprod⟩ := h
  ⟨vs, ss, hcyc.mono hle, hprod⟩

end SignedDigraph

end SignedDigraph

/-! ### Signed Interaction Graphs -/

section SignedInteractionGraph

/-- The signed interaction graph `G_±(f)` of a general Boolean network
`f : (V → Bool) → (V → Bool)`, having positive arc `(i, .pos, j)` when toggling `i` from `false` to
`true` can flip `f _ j` from `false` to `true`, and negative arc `(i, .neg, j)` when it can flip
`f _ j` from `true` to `false`. -/
@[expose]
def signedInteractionGraph {V : Type*} (f : (V → Bool) → (V → Bool)) : SignedDigraph V where
  pos := ⟨fun i j ↦ by
    classical
    exact ∃ x : V → Bool, f (Function.update x i false) j = false ∧
      f (Function.update x i true) j = true⟩
  neg := ⟨fun i j ↦ by
    classical
    exact ∃ x : V → Bool, f (Function.update x i false) j = true ∧
      f (Function.update x i true) j = false⟩

/-- Positive-arc characterization for `PaperLib.Dynamics.signedInteractionGraph`. -/
@[grind =]
theorem signedInteractionGraph_adj_pos {V : Type*} [DecidableEq V]
    (f : (V → Bool) → (V → Bool)) (i j : V) :
    (signedInteractionGraph f).Adj i .pos j ↔
      ∃ x : V → Bool, f (Function.update x i false) j = false ∧
        f (Function.update x i true) j = true := by
  classical
  have hdec : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
  change (∃ x : V → Bool,
      f (@Function.update V (fun _ ↦ Bool) (Classical.decEq V) x i false) j = false ∧
        f (@Function.update V (fun _ ↦ Bool) (Classical.decEq V) x i true) j = true) ↔ _
  rw [hdec]

/-- Negative-arc characterization for `PaperLib.Dynamics.signedInteractionGraph`. -/
@[grind =]
theorem signedInteractionGraph_adj_neg {V : Type*} [DecidableEq V]
    (f : (V → Bool) → (V → Bool)) (i j : V) :
    (signedInteractionGraph f).Adj i .neg j ↔
      ∃ x : V → Bool, f (Function.update x i false) j = true ∧
        f (Function.update x i true) j = false := by
  classical
  have hdec : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
  change (∃ x : V → Bool,
      f (@Function.update V (fun _ ↦ Bool) (Classical.decEq V) x i false) j = true ∧
        f (@Function.update V (fun _ ↦ Bool) (Classical.decEq V) x i true) j = false) ↔ _
  rw [hdec]

/-- The threshold signed interaction graph `G_±(W)` of a threshold Boolean network `N`, having
positive arc `(i, .pos, j)` when `0 < N.weight j i` and negative arc `(i, .neg, j)` when
`N.weight j i < 0`. -/
@[expose]
def ThresholdNetwork.signedInteractionGraph {V : Type*} (N : ThresholdNetwork V) :
    SignedDigraph V where
  pos := ⟨fun i j ↦ 0 < N.weight j i⟩
  neg := ⟨fun i j ↦ N.weight j i < 0⟩

/-- Positive-arc field characterization for
`PaperLib.Dynamics.ThresholdNetwork.signedInteractionGraph`. -/
@[simp, grind =]
theorem ThresholdNetwork.signedInteractionGraph_pos_adj {V : Type*} (N : ThresholdNetwork V)
    (i j : V) : N.signedInteractionGraph.pos.Adj i j ↔ 0 < N.weight j i :=
  Iff.rfl

/-- Negative-arc field characterization for
`PaperLib.Dynamics.ThresholdNetwork.signedInteractionGraph`. -/
@[simp, grind =]
theorem ThresholdNetwork.signedInteractionGraph_neg_adj {V : Type*} (N : ThresholdNetwork V)
    (i j : V) : N.signedInteractionGraph.neg.Adj i j ↔ N.weight j i < 0 :=
  Iff.rfl

/-- Positive-arc characterization for
`PaperLib.Dynamics.ThresholdNetwork.signedInteractionGraph`. -/
@[simp, grind =]
theorem ThresholdNetwork.signedInteractionGraph_adj_pos {V : Type*} (N : ThresholdNetwork V)
    (i j : V) : N.signedInteractionGraph.Adj i .pos j ↔ 0 < N.weight j i :=
  Iff.rfl

/-- Negative-arc characterization for
`PaperLib.Dynamics.ThresholdNetwork.signedInteractionGraph`. -/
@[simp, grind =]
theorem ThresholdNetwork.signedInteractionGraph_adj_neg {V : Type*} (N : ThresholdNetwork V)
    (i j : V) : N.signedInteractionGraph.Adj i .neg j ↔ N.weight j i < 0 :=
  Iff.rfl

end SignedInteractionGraph

/-! ### Graph Inclusions, Locality, Preperiodicity, and Cycle Witnesses -/

section Basics

/-- Dependency locality: if `x` and `y` agree on every essential predecessor `i` of `j` in `f`,
then `f x j = f y j`. -/
theorem eval_eq_of_not_dependsOn {V : Type*} [Finite V] {f : (V → Bool) → (V → Bool)}
    {j : V} {x y : V → Bool} (h : ∀ i, DependsOn f i j → x i = y i) : f x j = f y j := by
  classical
  have haux : ∀ (S : Finset V) (z : V → Bool),
      (∀ i, z i ≠ y i → i ∈ S) → (∀ i, DependsOn f i j → z i = y i) → f z j = f y j := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro z hsub _
      have hzy : z = y := by
        funext i
        by_contra hne
        exact Finset.notMem_empty i (hsub i hne)
      rw [hzy]
    | @insert a S ha ih =>
      intro z hsub hdep
      let z' := Function.update z a (y a)
      have hstep : f z j = f z' j := by
        by_cases hza : z a = y a
        · have hzz' : z' = z := by
            funext k
            by_cases hk : k = a
            · subst hk; simp [z', hza]
            · simp [z', hk]
          rw [hzz']
        · have hnot : ¬ DependsOn f a j := fun had ↦ hza (hdep a had)
          rw [dependsOn_iff] at hnot
          push Not at hnot
          have heq := hnot z
          have hzf : z = Function.update z a (z a) := (Function.update_eq_self a z).symm
          rw [hzf]
          cases hza_val : z a <;> cases hya_val : y a
          · exact absurd (hza_val.trans hya_val.symm) hza
          · simpa [z', hya_val] using heq
          · simpa [z', hya_val] using heq.symm
          · exact absurd (hza_val.trans hya_val.symm) hza
      refine hstep.trans (ih z' (fun i hi ↦ ?_) (fun i hi ↦ ?_))
      · have hia : i ≠ a := by
          intro hEq
          subst hEq
          exact hi (Function.update_self i (y i) z)
        have hzi : z i ≠ y i := by simpa [z', hia] using hi
        exact Finset.mem_of_mem_insert_of_ne (hsub i hzi) hia
      · by_cases hia : i = a
        · subst hia; exact Function.update_self i (y i) z
        · dsimp only [z']
          rw [Function.update_of_ne hia]
          exact hdep i hi
  exact haux (Set.toFinite {i : V | x i ≠ y i}).toFinset x
    (fun i hi ↦ (Set.Finite.mem_toFinset _).mpr hi) h

private lemma sum_if_update {V : Type*} [Fintype V] [DecidableEq V] (N : ThresholdNetwork V)
    (x : V → Bool) (i j : V) (b : Bool) :
    (∑ k : V, if Function.update x i b k then N.weight j k else 0) =
      (if b then N.weight j i else 0) +
        ∑ k ∈ Finset.univ.erase i, if x k then N.weight j k else 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Every essential dependency of `N.eval` is an arc of `N.interactionDigraph`. -/
theorem ThresholdNetwork.dependencyDigraph_le {V : Type*} [Fintype V] (N : ThresholdNetwork V) :
    dependencyDigraph N.eval ≤ N.interactionDigraph := by
  classical
  intro i j hij
  rw [dependencyDigraph_adj, dependsOn_iff] at hij
  rw [ThresholdNetwork.interactionDigraph_adj]
  obtain ⟨x, hx⟩ := hij
  intro hzero
  apply hx
  have hsum :
      (∑ k : V, if Function.update x i false k then N.weight j k else 0) =
        (∑ k : V, if Function.update x i true k then N.weight j k else 0) := by
    rw [sum_if_update, sum_if_update, hzero]
    simp
  rw [N.eval_eq_heaviside_sum, N.eval_eq_heaviside_sum, hsum]

/-- Every signed arc of `signedInteractionGraph N.eval` belongs to `N.signedInteractionGraph`. -/
theorem ThresholdNetwork.signedInteractionGraph_le {V : Type*} [Fintype V]
    (N : ThresholdNetwork V) :
    PaperLib.Dynamics.signedInteractionGraph N.eval ≤ N.signedInteractionGraph := by
  classical
  intro i s j hs
  cases s with
  | pos =>
    rw [PaperLib.Dynamics.signedInteractionGraph_adj_pos] at hs
    rw [ThresholdNetwork.signedInteractionGraph_adj_pos]
    obtain ⟨x, h0, h1⟩ := hs
    rw [N.eval_apply_eq_false_iff, sum_if_update] at h0
    rw [N.eval_apply_eq_true_iff, sum_if_update] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h0
    simp only [↓reduceIte] at h1
    linarith
  | neg =>
    rw [PaperLib.Dynamics.signedInteractionGraph_adj_neg] at hs
    rw [ThresholdNetwork.signedInteractionGraph_adj_neg]
    obtain ⟨x, h0, h1⟩ := hs
    rw [N.eval_apply_eq_true_iff, sum_if_update] at h0
    rw [N.eval_apply_eq_false_iff, sum_if_update] at h1
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h0
    simp only [↓reduceIte] at h1
    linarith

/-- The underlying unsigned digraph of `signedInteractionGraph f` coincides with
`dependencyDigraph f`. -/
theorem signedInteractionGraph_toDigraph {V : Type*} (f : (V → Bool) → (V → Bool)) :
    (signedInteractionGraph f).toDigraph = dependencyDigraph f := by
  classical
  ext i j
  simp only [SignedDigraph.toDigraph_adj, dependencyDigraph_adj, dependsOn_iff]
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | pos =>
      rw [signedInteractionGraph_adj_pos] at hs
      obtain ⟨x, h0, h1⟩ := hs
      exact ⟨x, by rw [h0, h1]; decide⟩
    | neg =>
      rw [signedInteractionGraph_adj_neg] at hs
      obtain ⟨x, h0, h1⟩ := hs
      exact ⟨x, by rw [h0, h1]; decide⟩
  · rintro ⟨x, hne⟩
    cases h0 : f (Function.update x i false) j <;>
        cases h1 : f (Function.update x i true) j
    · exact absurd (h0.trans h1.symm) hne
    · exact ⟨.pos, (signedInteractionGraph_adj_pos f i j).mpr ⟨x, h0, h1⟩⟩
    · exact ⟨.neg, (signedInteractionGraph_adj_neg f i j).mpr ⟨x, h0, h1⟩⟩
    · exact absurd (h0.trans h1.symm) hne

/-- The underlying unsigned digraph of `N.signedInteractionGraph` coincides with
`N.interactionDigraph`. -/
theorem ThresholdNetwork.signedInteractionGraph_toDigraph {V : Type*} (N : ThresholdNetwork V) :
    N.signedInteractionGraph.toDigraph = N.interactionDigraph := by
  ext i j
  simp only [SignedDigraph.toDigraph_adj, ThresholdNetwork.interactionDigraph_adj]
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | pos => exact ne_of_gt hs
    | neg => exact ne_of_lt hs
  · intro hne
    rcases lt_trichotomy (N.weight j i) 0 with hneg | hzero | hpos
    · exact ⟨.neg, hneg⟩
    · exact absurd hzero hne
    · exact ⟨.pos, hpos⟩

/-- Every configuration on a finite node type belongs to `Dynamics.singlePreperiodicSet T` for
any transition map `T : (V → Bool) → (V → Bool)`. -/
theorem finite_mem_singlePreperiodicSet {V : Type*} [Finite V]
    (T : (V → Bool) → (V → Bool)) (x : V → Bool) :
    x ∈ _root_.Dynamics.singlePreperiodicSet T := by
  rw [_root_.Dynamics.singlePreperiodicSet_eq_univ_of_finite T]
  exact Set.mem_univ x

/-- Every trajectory `(T^[t]) x` on a finite node type eventually enters a periodic cycle. -/
theorem exists_iterate_isPeriodicPt {V : Type*} [Finite V]
    (T : (V → Bool) → (V → Bool)) (x : V → Bool) :
    ∃ m p : ℕ, 0 < p ∧ Function.IsPeriodicPt T p ((T^[m]) x) := by
  obtain ⟨m, p, hp, hper⟩ :=
    (_root_.Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts T x).mp
      (finite_mem_singlePreperiodicSet T x)
  exact ⟨m, p, hp, hper⟩

private lemma list_prod_eq_pos_of_forall_pos {ss : List InteractionSign}
    (h : ∀ s ∈ ss, s = .pos) : ss.prod = .pos := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have hs : s = .pos := h s (by simp)
    have hss : ss.prod = .pos := ih fun t ht ↦ h t (by simp [ht])
    simp [hs, hss]

/-- There exists a threshold Boolean network on `Fin 3` admitting a simple positive `3`-cycle and
no negative cycles (both in its threshold signed interaction graph and in the signed interaction
graph of its local transition map). -/
theorem exists_fin_three_threshold_pos_cycle_no_neg :
    ∃ N : ThresholdNetwork (Fin 3),
      N.signedInteractionGraph.HasPositiveCycle ∧
        ¬ N.signedInteractionGraph.HasNegativeCycle ∧
        (signedInteractionGraph N.eval).HasPositiveCycle ∧
        ¬ (signedInteractionGraph N.eval).HasNegativeCycle ∧
        (signedInteractionGraph N.eval).IsSimpleCycle [0, 1, 2] [.pos, .pos, .pos] := by
  let N : ThresholdNetwork (Fin 3) :=
    { weight := fun i j ↦
        if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then 1 else 0
      threshold := fun _ ↦ 1 / 2 }
  have hcyc : (signedInteractionGraph N.eval).IsSimpleCycle [0, 1, 2] [.pos, .pos, .pos] := by
    refine ⟨by decide, by decide, rfl, fun k hk hks ↦ ?_⟩
    have h01 : (signedInteractionGraph N.eval).Adj 0 .pos 1 := by
      rw [signedInteractionGraph_adj_pos]
      refine ⟨fun _ ↦ false, ?_, ?_⟩
      · rw [ThresholdNetwork.eval_apply_eq_false_iff]
        norm_num [N, Fin.sum_univ_three]
      · rw [ThresholdNetwork.eval_apply_eq_true_iff]
        norm_num [N, Fin.sum_univ_three]
    have h12 : (signedInteractionGraph N.eval).Adj 1 .pos 2 := by
      rw [signedInteractionGraph_adj_pos]
      refine ⟨fun _ ↦ false, ?_, ?_⟩
      · rw [ThresholdNetwork.eval_apply_eq_false_iff]
        norm_num [N, Fin.sum_univ_three]
      · rw [ThresholdNetwork.eval_apply_eq_true_iff]
        norm_num [N, Fin.sum_univ_three]
    have h20 : (signedInteractionGraph N.eval).Adj 2 .pos 0 := by
      rw [signedInteractionGraph_adj_pos]
      refine ⟨fun _ ↦ false, ?_, ?_⟩
      · rw [ThresholdNetwork.eval_apply_eq_false_iff]
        norm_num [N, Fin.sum_univ_three]
      · rw [ThresholdNetwork.eval_apply_eq_true_iff]
        norm_num [N, Fin.sum_univ_three]
    match k with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h20
    | k + 3 => simp at hk
  have hpos_eval : (signedInteractionGraph N.eval).HasPositiveCycle :=
    ⟨[0, 1, 2], [.pos, .pos, .pos], hcyc, by simp⟩
  have hpos_N : N.signedInteractionGraph.HasPositiveCycle :=
    hpos_eval.mono N.signedInteractionGraph_le
  have hno_neg_N : ¬ N.signedInteractionGraph.HasNegativeCycle := by
    rintro ⟨vs, ss, hsc, hprod⟩
    have hmem : ∀ s ∈ ss, s = .pos := by
      intro s hs
      obtain ⟨k, hk, hsk⟩ := List.mem_iff_getElem.mp hs
      have hkv : k < vs.length := hsc.2.2.1 ▸ hk
      have hadj := hsc.adj hkv
      rw [hsk] at hadj
      cases hs_eq : s with
      | pos => rfl
      | neg =>
        rw [hs_eq, ThresholdNetwork.signedInteractionGraph_adj_neg] at hadj
        have hnonneg : ∀ a b : Fin 3, 0 ≤ N.weight a b := by
          intro a b
          dsimp [N]
          split_ifs <;> norm_num
        linarith [hnonneg (vs[(k + 1) % vs.length]'(Nat.mod_lt _ (by omega))) (vs[k]'hkv)]
    have hpos_prod := list_prod_eq_pos_of_forall_pos hmem
    rw [hpos_prod] at hprod
    exact InteractionSign.noConfusion hprod
  have hno_neg_eval : ¬ (signedInteractionGraph N.eval).HasNegativeCycle :=
    fun hneg ↦ hno_neg_N (hneg.mono N.signedInteractionGraph_le)
  exact ⟨N, hpos_N, hno_neg_N, hpos_eval, hno_neg_eval, hcyc⟩

/-- There exists a threshold Boolean network on `Fin 3` admitting a simple negative `3`-cycle and
no positive cycles (both in its threshold signed interaction graph and in the signed interaction
graph of its local transition map). -/
theorem exists_fin_three_threshold_neg_cycle_no_pos :
    ∃ N : ThresholdNetwork (Fin 3),
      N.signedInteractionGraph.HasNegativeCycle ∧
        ¬ N.signedInteractionGraph.HasPositiveCycle ∧
        (signedInteractionGraph N.eval).HasNegativeCycle ∧
        ¬ (signedInteractionGraph N.eval).HasPositiveCycle ∧
        (signedInteractionGraph N.eval).IsSimpleCycle [0, 1, 2] [.pos, .pos, .neg] := by
  let N : ThresholdNetwork (Fin 3) :=
    { weight := fun i j ↦
        if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1
        else if i = 0 ∧ j = 2 then -1 else 0
      threshold := fun i ↦ if i = 0 then -(1 / 2) else 1 / 2 }
  have hcyc : (signedInteractionGraph N.eval).IsSimpleCycle [0, 1, 2] [.pos, .pos, .neg] := by
    refine ⟨by decide, by decide, rfl, fun k hk hks ↦ ?_⟩
    have h01 : (signedInteractionGraph N.eval).Adj 0 .pos 1 := by
      rw [signedInteractionGraph_adj_pos]
      refine ⟨fun _ ↦ false, ?_, ?_⟩
      · rw [ThresholdNetwork.eval_apply_eq_false_iff]
        norm_num [N, Fin.sum_univ_three]
      · rw [ThresholdNetwork.eval_apply_eq_true_iff]
        norm_num [N, Fin.sum_univ_three]
    have h12 : (signedInteractionGraph N.eval).Adj 1 .pos 2 := by
      rw [signedInteractionGraph_adj_pos]
      refine ⟨fun _ ↦ false, ?_, ?_⟩
      · rw [ThresholdNetwork.eval_apply_eq_false_iff]
        norm_num [N, Fin.sum_univ_three]
      · rw [ThresholdNetwork.eval_apply_eq_true_iff]
        norm_num [N, Fin.sum_univ_three]
    have h20 : (signedInteractionGraph N.eval).Adj 2 .neg 0 := by
      rw [signedInteractionGraph_adj_neg]
      refine ⟨fun _ ↦ false, ?_, ?_⟩
      · rw [ThresholdNetwork.eval_apply_eq_true_iff]
        norm_num [N, Fin.sum_univ_three]
      · rw [ThresholdNetwork.eval_apply_eq_false_iff]
        norm_num [N, Fin.sum_univ_three]
    match k with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h20
    | k + 3 => simp at hk
  have hneg_eval : (signedInteractionGraph N.eval).HasNegativeCycle :=
    ⟨[0, 1, 2], [.pos, .pos, .neg], hcyc, by simp⟩
  have hneg_N : N.signedInteractionGraph.HasNegativeCycle :=
    hneg_eval.mono N.signedInteractionGraph_le
  have hno_pos_N : ¬ N.signedInteractionGraph.HasPositiveCycle := by
    rintro ⟨vs, ss, hsc, hprod⟩
    have hadj_spec : ∀ {u v : Fin 3} {s : InteractionSign},
        N.signedInteractionGraph.Adj u s v →
          v = u + 1 ∧ s = if u = 2 then .neg else .pos := by
      intro u v s huv
      fin_cases u <;> fin_cases v <;> cases s <;>
        simp_all [SignedDigraph.Adj, ThresholdNetwork.signedInteractionGraph, N] <;> norm_num at huv
    have hlen_le : vs.length ≤ 3 := by
      simpa using hsc.2.1.length_le_card
    have hlen_pos : 0 < vs.length := List.length_pos_iff_ne_nil.mpr hsc.1
    have hlen_eq_three : vs.length = 3 := by
      by_cases h1 : vs.length = 1
      · have hadj0 := hsc.adj (by omega : 0 < vs.length)
        have hstep := (hadj_spec hadj0).1
        have hmod : (0 + 1) % vs.length = 0 := by rw [h1]
        simp only [hmod] at hstep
        have hne : ∀ a : Fin 3, a ≠ a + 1 := by decide
        exact (hne _ hstep).elim
      · by_cases h2 : vs.length = 2
        · have hadj0 := hsc.adj (by omega : 0 < vs.length)
          have hadj1 := hsc.adj (by omega : 1 < vs.length)
          have hstep0 := (hadj_spec hadj0).1
          have hstep1 := (hadj_spec hadj1).1
          have hmod0 : (0 + 1) % vs.length = 1 := by rw [h2]
          have hmod1 : (1 + 1) % vs.length = 0 := by rw [h2]
          simp only [hmod0] at hstep0
          simp only [hmod1] at hstep1
          rw [hstep0] at hstep1
          have hne : ∀ a : Fin 3, a ≠ (a + 1) + 1 := by decide
          exact (hne _ hstep1).elim
        · omega
    have hss_len : ss.length = 3 := hsc.2.2.1.symm.trans hlen_eq_three
    have hadj0 := hadj_spec (hsc.adj (by omega : 0 < vs.length))
    have hadj1 := hadj_spec (hsc.adj (by omega : 1 < vs.length))
    have hadj2 := hadj_spec (hsc.adj (by omega : 2 < vs.length))
    have hmod0 : (0 + 1) % vs.length = 1 := by rw [hlen_eq_three]
    have hmod1 : (1 + 1) % vs.length = 2 := by rw [hlen_eq_three]
    have hmod2 : (2 + 1) % vs.length = 0 := by rw [hlen_eq_three]
    simp only [hmod0] at hadj0
    simp only [hmod1] at hadj1
    have h1eq : vs[1] = vs[0] + 1 := hadj0.1
    have h2eq : vs[2] = vs[0] + 1 + 1 := by rw [hadj1.1, h1eq]
    have hs0 : ss[0] = if vs[0] = 2 then .neg else .pos := hadj0.2
    have hs1 : ss[1] = if vs[0] + 1 = 2 then .neg else .pos := by
      simpa [h1eq] using hadj1.2
    have hs2 : ss[2] = if vs[0] + 1 + 1 = 2 then .neg else .pos := by
      simpa [h2eq] using hadj2.2
    have hss_eq : ss = [ss[0], ss[1], ss[2]] := by
      refine List.ext_getElem (by simpa using hss_len) fun k hk1 hk2 ↦ ?_
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | k + 3 => omega
    rw [hss_eq, hs0, hs1, hs2] at hprod
    generalize vs[0] = v0 at hprod
    fin_cases v0 <;> simp at hprod
  have hno_pos_eval : ¬ (signedInteractionGraph N.eval).HasPositiveCycle :=
    fun hpos ↦ hno_pos_N (hpos.mono N.signedInteractionGraph_le)
  exact ⟨N, hneg_N, hno_pos_N, hneg_eval, hno_pos_eval, hcyc⟩

end Basics

end PaperLib.Dynamics
