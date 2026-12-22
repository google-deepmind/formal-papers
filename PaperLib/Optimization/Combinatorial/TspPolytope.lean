module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Travelling Salesman Polytope, Subtour Elimination, Comb Inequalities, and Bipartite Cut Weights

Foundational polyhedral and graph-theoretic infrastructure for the symmetric Travelling Salesman
Problem (TSP) polytope on finite simple graphs `G : SimpleGraph V` with real edge-weight vectors
`x : Sym2 V → ℝ`:

1. **Induced edge sets, weighted edge sums, and weighted degrees**:
   `Optimization.TspPolytope.inducedEdges`, `Optimization.TspPolytope.edgeWeightSum`, and
   `Optimization.TspPolytope.weightedDeg`, together with membership, subset, empty, singleton,
   unordered-pair cardinality/weight bounds, and neighborhood-sum equivalences.
2. **Monotone Dantzig--Fulkerson--Johnson (DFJ) TSP LP relaxation**:
   `Optimization.TspPolytope.IsDegreeConstrained` (degree upper bounds `x(δ(v)) ≤ 2`),
   `Optimization.TspPolytope.IsSubtourEliminated`,
   `Optimization.TspPolytope.IsBoxConstrained`, and
   `Optimization.TspPolytope.IsTspLpFeasible`, together with projection lemmas and the extended
   subtour inequality `Optimization.TspPolytope.IsTspLpFeasible.edgeWeightSum_le_card_sub_one`
   covering all nonempty proper vertex subsets `1 ≤ |S| ≤ |V| - 1`.
3. **Chvátal combs and comb inequalities**:
   `Optimization.TspPolytope.Comb`, tooth cardinality bounds
   (`Optimization.TspPolytope.Comb.card_tooth_add_two_le`,
   `Optimization.TspPolytope.Comb.card_tooth_le_card_sub_one`,
   `Optimization.TspPolytope.Comb.card_tooth_sdiff_hand_le_card_sub_one`),
   `Optimization.TspPolytope.combLhs`, `Optimization.TspPolytope.combRhs`, and
   `Optimization.TspPolytope.SatisfiesComb`.
4. **Bipartite cut-edge decomposition API**:
   `Optimization.TspPolytope.bipartiteCutEdges` and
   `Optimization.TspPolytope.bipartiteCutWeight`, symmetry, empty-set vanishing, partition
   additivity under `G.IsBipartiteWith C₁ C₂` (disjoint unions, set differences, indexed disjoint
   unions, singleton expansions, and induced-edge decomposition
   `Optimization.TspPolytope.edgeWeightSum_eq_bipartiteCutWeight`), and singleton-cut degree upper
   bounds.
5. **Canonical six-vertex witnesses**:
   `Optimization.TspPolytope.threeToothCombFinSix`,
   `Optimization.TspPolytope.cycleSixHamiltonian_isTspLpFeasible_and_satisfiesComb`, and
   `Optimization.TspPolytope.exists_isTspLpFeasible_not_satisfiesComb_finSix`.

## Main declarations

- `Optimization.TspPolytope.inducedEdges`, `Optimization.TspPolytope.inducedEdges_def`,
  `Optimization.TspPolytope.mem_inducedEdges`, `Optimization.TspPolytope.inducedEdges_subset`,
  `Optimization.TspPolytope.inducedEdges_empty`, `Optimization.TspPolytope.inducedEdges_singleton`,
  `Optimization.TspPolytope.card_inducedEdges_pair_le`,
  `Optimization.TspPolytope.edgeWeightSum`, `Optimization.TspPolytope.edgeWeightSum_def`,
  `Optimization.TspPolytope.edgeWeightSum_empty`,
  `Optimization.TspPolytope.edgeWeightSum_singleton`,
  `Optimization.TspPolytope.edgeWeightSum_pair_le`, `Optimization.TspPolytope.weightedDeg`,
  `Optimization.TspPolytope.weightedDeg_def`,
  `Optimization.TspPolytope.weightedDeg_eq_sum_neighborFinset`.
- `Optimization.TspPolytope.IsDegreeConstrained`,
  `Optimization.TspPolytope.IsSubtourEliminated`, `Optimization.TspPolytope.IsBoxConstrained`,
  `Optimization.TspPolytope.IsTspLpFeasible`, `Optimization.TspPolytope.IsTspLpFeasible.nonneg`,
  `Optimization.TspPolytope.IsTspLpFeasible.edgeWeightSum_le_card_sub_one`.
- `Optimization.TspPolytope.Comb`, `Optimization.TspPolytope.Comb.tooth_nonempty`,
  `Optimization.TspPolytope.Comb.card_tooth_add_two_le`,
  `Optimization.TspPolytope.Comb.card_tooth_le_card_sub_one`,
  `Optimization.TspPolytope.Comb.card_tooth_sdiff_hand_le_card_sub_one`,
  `Optimization.TspPolytope.combLhs`, `Optimization.TspPolytope.combRhs`,
  `Optimization.TspPolytope.SatisfiesComb`.
- `Optimization.TspPolytope.bipartiteCutEdges`, `Optimization.TspPolytope.bipartiteCutWeight`,
  `Optimization.TspPolytope.bipartiteCutWeight_symm`,
  `Optimization.TspPolytope.bipartiteCutWeight_disjUnion_left`,
  `Optimization.TspPolytope.bipartiteCutWeight_disjUnion_right`,
  `Optimization.TspPolytope.bipartiteCutWeight_sdiff_left`,
  `Optimization.TspPolytope.bipartiteCutWeight_sdiff_right`,
  `Optimization.TspPolytope.bipartiteCutWeight_biUnion_left`,
  `Optimization.TspPolytope.bipartiteCutWeight_biUnion_right`,
  `Optimization.TspPolytope.bipartiteCutWeight_eq_sum_singleton_left`,
  `Optimization.TspPolytope.bipartiteCutWeight_eq_sum_singleton_right`,
  `Optimization.TspPolytope.edgeWeightSum_eq_bipartiteCutWeight`,
  `Optimization.TspPolytope.bipartiteCutWeight_singleton_left_le_weightedDeg`,
  `Optimization.TspPolytope.bipartiteCutWeight_singleton_right_le_weightedDeg`.

## References

* Gergely Kovács, Zsolt Tuza, Béla Vizvári, Hajie K. Jabbari, *A Note on the Polytope of
  Bipartite TSP*, arXiv:1703.10821 (2017) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization.TspPolytope

/-! ### Induced edge sets, weighted edge sums, and weighted degrees -/

section InducedAndDegree

variable {V : Type*}

/-- The finset of edges of `G` having both endpoints in `S`. -/
noncomputable def inducedEdges (G : SimpleGraph V) [Fintype G.edgeSet] (S : Finset V) :
    Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (fun e ↦ ∀ v ∈ e, v ∈ S) (Classical.decPred _) G.edgeFinset

/-- Definitional equality for `inducedEdges`. -/
lemma inducedEdges_def (G : SimpleGraph V) [Fintype G.edgeSet] (S : Finset V) :
    inducedEdges G S =
      @Finset.filter (Sym2 V) (fun e ↦ ∀ v ∈ e, v ∈ S) (Classical.decPred _) G.edgeFinset := by
  rfl

/-- Membership characterization for `inducedEdges`. -/
@[simp, grind =]
lemma mem_inducedEdges {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G S ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S := by
  rw [inducedEdges_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _) G.edgeFinset e

/-- Every edge induced by `S` is an edge of `G`. -/
theorem inducedEdges_subset (G : SimpleGraph V) [Fintype G.edgeSet] (S : Finset V) :
    inducedEdges G S ⊆ G.edgeFinset := fun _ he ↦ (mem_inducedEdges.mp he).1

/-- The empty vertex set induces no edges. -/
@[simp]
theorem inducedEdges_empty (G : SimpleGraph V) [Fintype G.edgeSet] :
    inducedEdges G ∅ = ∅ := by
  ext e
  simp only [mem_inducedEdges, Finset.notMem_empty, imp_false, iff_false, not_and]
  intro _ h
  exact h e.out.1 e.out_fst_mem

/-- A singleton vertex set induces no edges because `G` is loopless. -/
@[simp]
theorem inducedEdges_singleton (G : SimpleGraph V) [Fintype G.edgeSet] (v : V) :
    inducedEdges G {v} = ∅ := by
  ext e
  simp only [mem_inducedEdges, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  intro he h
  induction e using Sym2.ind with | _ a b =>
  have ha : a = v := h a (Sym2.mem_mk_left a b)
  have hb : b = v := h b (Sym2.mem_mk_right a b)
  rw [ha, hb] at he
  exact G.loopless.irrefl v (SimpleGraph.mem_edgeFinset.mp he)

/-- An unordered pair `{u, v}` induces at most one edge in `G`. -/
theorem card_inducedEdges_pair_le [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (u v : V) : (inducedEdges G {u, v}).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  have hpair : ∀ e ∈ inducedEdges G {u, v}, e = s(u, v) := by
    intro e he
    obtain ⟨heG, hsub⟩ := mem_inducedEdges.mp he
    induction e using Sym2.ind with | _ a b =>
    have hne : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heG)
    have ha : a = u ∨ a = v := by simpa using hsub a (Sym2.mem_mk_left a b)
    have hb : b = u ∨ b = v := by simpa using hsub b (Sym2.mem_mk_right a b)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne
  exact (hpair e₁ he₁).trans (hpair e₂ he₂).symm

/-- Total weight `∑ e ∈ E(S), x(e)` of edges of `G` with both endpoints in `S`. -/
noncomputable def edgeWeightSum (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ)
    (S : Finset V) : ℝ :=
  ∑ e ∈ inducedEdges G S, x e

/-- Definitional formula for `edgeWeightSum`. -/
lemma edgeWeightSum_def (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ) (S : Finset V) :
    edgeWeightSum G x S = ∑ e ∈ inducedEdges G S, x e := by rfl

/-- The induced edge weight of the empty vertex set is `0`. -/
@[simp]
theorem edgeWeightSum_empty (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ) :
    edgeWeightSum G x ∅ = 0 := by simp [edgeWeightSum_def]

/-- The induced edge weight of any singleton vertex set is `0`. -/
@[simp]
theorem edgeWeightSum_singleton (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ) (v : V) :
    edgeWeightSum G x {v} = 0 := by simp [edgeWeightSum_def]

/-- If every edge weight of `G` is at most `1`, then `edgeWeightSum G x {u, v} ≤ 1`. -/
theorem edgeWeightSum_pair_le [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) (hx : ∀ e ∈ G.edgeFinset, x e ≤ 1) (u v : V) :
    edgeWeightSum G x {u, v} ≤ 1 := by
  rw [edgeWeightSum_def]
  rcases Finset.eq_empty_or_nonempty (inducedEdges G {u, v}) with hempty | ⟨e₀, he₀⟩
  · rw [hempty, Finset.sum_empty]; norm_num
  · have huniq : inducedEdges G {u, v} = {e₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨he₀, fun e he ↦ Finset.card_le_one.mp (card_inducedEdges_pair_le G u v) e he e₀ he₀⟩
    rw [huniq, Finset.sum_singleton]
    exact hx e₀ (inducedEdges_subset G {u, v} he₀)

/-- Weighted degree `∑ e ∈ δ(v), x(e)` of vertex `v` in `G` under edge weights `x`. -/
def weightedDeg (G : SimpleGraph V) (x : Sym2 V → ℝ) (v : V) [Fintype (G.incidenceSet v)] : ℝ :=
  ∑ e ∈ G.incidenceFinset v, x e

/-- Definitional formula for `weightedDeg`. -/
lemma weightedDeg_def (G : SimpleGraph V) (x : Sym2 V → ℝ) (v : V) [Fintype (G.incidenceSet v)] :
    weightedDeg G x v = ∑ e ∈ G.incidenceFinset v, x e := by rfl

private lemma dite_mem_sym2_other {v : V} {e : Sym2 V} [Decidable (v ∈ e)] (hv : v ∈ e) :
    (if h : v ∈ e then Sym2.Mem.other h else v) = Sym2.Mem.other hv := by
  split_ifs
  rfl

/-- Weighted degree expressed as a sum over `G.neighborFinset v`. -/
theorem weightedDeg_eq_sum_neighborFinset (G : SimpleGraph V) (x : Sym2 V → ℝ) (v : V)
    [Fintype (G.incidenceSet v)] [Fintype (G.neighborSet v)] :
    weightedDeg G x v = ∑ w ∈ G.neighborFinset v, x s(v, w) := by
  classical
  rw [weightedDeg_def]
  refine Finset.sum_nbij' (fun e ↦ if h : v ∈ e then Sym2.Mem.other h else v)
    (fun w ↦ s(v, w)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    rw [dite_mem_sym2_other he.2, SimpleGraph.mem_neighborFinset]
    change s(v, Sym2.Mem.other he.2) ∈ G.edgeSet
    rw [Sym2.other_spec he.2]
    exact he.1
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact SimpleGraph.mem_incidenceFinset.mpr ((G.mem_incidenceSet v w).mpr hw)
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    rw [dite_mem_sym2_other he.2, Sym2.other_spec he.2]
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hv : v ∈ s(v, w) := Sym2.mem_mk_left v w
    rw [dite_mem_sym2_other hv]
    have hspec : s(v, Sym2.Mem.other hv) = s(v, w) := Sym2.other_spec hv
    rw [Sym2.eq_iff] at hspec
    rcases hspec with ⟨_, h⟩ | ⟨hvw, _⟩
    · exact h
    · exact absurd hvw (G.ne_of_adj hw)
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    rw [dite_mem_sym2_other he.2, Sym2.other_spec he.2]

end InducedAndDegree

/-! ### Monotone Dantzig--Fulkerson--Johnson (DFJ) TSP LP relaxation -/

section DfjRelaxation

variable {V : Type*}

/-- Degree upper-bound constraint `x(δ(v)) ≤ 2` for all vertices `v : V` (the monotone relaxation
of the standard DFJ degree equality `x(δ(v)) = 2`). -/
def IsDegreeConstrained (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) : Prop := ∀ v : V, weightedDeg G x v ≤ 2

/-- Definitional equality for `IsDegreeConstrained`. -/
lemma isDegreeConstrained_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) : IsDegreeConstrained G x = (∀ v : V, weightedDeg G x v ≤ 2) := by rfl

/-- Characterization of `IsDegreeConstrained`. -/
lemma isDegreeConstrained_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {x : Sym2 V → ℝ} : IsDegreeConstrained G x ↔ ∀ v : V, weightedDeg G x v ≤ 2 := Iff.rfl

/-- Vertex-wise degree upper bound from `IsDegreeConstrained` for any `Fintype` instance on
`G.incidenceSet v`. -/
theorem IsDegreeConstrained.weightedDeg_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {x : Sym2 V → ℝ} (hx : IsDegreeConstrained G x) (v : V) [Fintype (G.incidenceSet v)] :
    weightedDeg G x v ≤ 2 := by convert hx v

/-- Subtour elimination constraints `x(E(S)) ≤ |S| - 1` for all vertex subsets `S` with
`3 ≤ |S| ≤ |V| - 1`. -/
def IsSubtourEliminated (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) : Prop :=
  ∀ S : Finset V, 3 ≤ S.card → S.card ≤ Fintype.card V - 1 →
    edgeWeightSum G x S ≤ (S.card : ℝ) - 1

/-- Definitional equality for `IsSubtourEliminated`. -/
lemma isSubtourEliminated_def (G : SimpleGraph V) [Fintype V]
    [Fintype G.edgeSet] (x : Sym2 V → ℝ) :
    IsSubtourEliminated G x = (∀ S : Finset V, 3 ≤ S.card → S.card ≤ Fintype.card V - 1 →
      edgeWeightSum G x S ≤ (S.card : ℝ) - 1) := by rfl

/-- Characterization of `IsSubtourEliminated`. -/
lemma isSubtourEliminated_iff {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] {x : Sym2 V → ℝ} :
    IsSubtourEliminated G x ↔ ∀ S : Finset V, 3 ≤ S.card → S.card ≤ Fintype.card V - 1 →
      edgeWeightSum G x S ≤ (S.card : ℝ) - 1 := Iff.rfl

/-- Box constraints `0 ≤ x(e) ≤ 1` for all edges `e ∈ G.edgeFinset`. -/
def IsBoxConstrained (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1

/-- Definitional equality for `IsBoxConstrained`. -/
lemma isBoxConstrained_def (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ) :
    IsBoxConstrained G x = (∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1) := by rfl

/-- Characterization of `IsBoxConstrained`. -/
lemma isBoxConstrained_iff {G : SimpleGraph V} [Fintype G.edgeSet] {x : Sym2 V → ℝ} :
    IsBoxConstrained G x ↔ ∀ e ∈ G.edgeFinset, 0 ≤ x e ∧ x e ≤ 1 := Iff.rfl

/-- Nonnegativity of edge weights from `IsBoxConstrained`. -/
theorem IsBoxConstrained.nonneg {G : SimpleGraph V} [Fintype G.edgeSet] {x : Sym2 V → ℝ}
    (hx : IsBoxConstrained G x) : ∀ e ∈ G.edgeFinset, 0 ≤ x e := fun e he ↦ (hx e he).1

/-- Unit upper bound on edge weights from `IsBoxConstrained`. -/
theorem IsBoxConstrained.le_one {G : SimpleGraph V} [Fintype G.edgeSet] {x : Sym2 V → ℝ}
    (hx : IsBoxConstrained G x) : ∀ e ∈ G.edgeFinset, x e ≤ 1 := fun e he ↦ (hx e he).2

/-- Feasibility in the monotone Dantzig--Fulkerson--Johnson (DFJ) subtour-elimination TSP LP
relaxation: degree upper-bound constraints `x(δ(v)) ≤ 2` (relaxing the standard DFJ equality
`x(δ(v)) = 2`), subtour elimination constraints on `3 ≤ |S| ≤ |V| - 1`, and box constraints
`0 ≤ x(e) ≤ 1`. -/
def IsTspLpFeasible (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) : Prop :=
  IsDegreeConstrained G x ∧ IsSubtourEliminated G x ∧ IsBoxConstrained G x

/-- Definitional equality for `IsTspLpFeasible`. -/
lemma isTspLpFeasible_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) : IsTspLpFeasible G x =
      (IsDegreeConstrained G x ∧ IsSubtourEliminated G x ∧ IsBoxConstrained G x) := by rfl

/-- Characterization of `IsTspLpFeasible`. -/
@[simp, grind =]
lemma isTspLpFeasible_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {x : Sym2 V → ℝ} : IsTspLpFeasible G x ↔
      IsDegreeConstrained G x ∧ IsSubtourEliminated G x ∧ IsBoxConstrained G x := Iff.rfl

/-- Projection from `IsTspLpFeasible` to `IsDegreeConstrained`. -/
theorem IsTspLpFeasible.isDegreeConstrained {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    IsDegreeConstrained G x := hx.1

/-- Projection from `IsTspLpFeasible` to `IsSubtourEliminated`. -/
theorem IsTspLpFeasible.isSubtourEliminated {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    IsSubtourEliminated G x := hx.2.1

/-- Projection from `IsTspLpFeasible` to `IsBoxConstrained`. -/
theorem IsTspLpFeasible.isBoxConstrained {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {x : Sym2 V → ℝ} (hx : IsTspLpFeasible G x) :
    IsBoxConstrained G x := hx.2.2

/-- Edge-weight nonnegativity for any monotone DFJ TSP LP feasible vector `x` and any `Fintype`
instance on `G.edgeSet`. -/
theorem IsTspLpFeasible.nonneg {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [Fintype G.edgeSet] {x : Sym2 V → ℝ}
    (hx : IsTspLpFeasible G x) : ∀ e ∈ G.edgeFinset, 0 ≤ x e := fun e he ↦
  (hx.isBoxConstrained e (by simpa using he)).1

/-- Edge-weight unit upper bound for any monotone DFJ TSP LP feasible vector `x` and any `Fintype`
instance on `G.edgeSet`. -/
theorem IsTspLpFeasible.le_one {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [Fintype G.edgeSet] {x : Sym2 V → ℝ}
    (hx : IsTspLpFeasible G x) : ∀ e ∈ G.edgeFinset, x e ≤ 1 := fun e he ↦
  (hx.isBoxConstrained e (by simpa using he)).2

/-- Extended subtour elimination bound: for any monotone DFJ TSP LP feasible vector `x`, any
`Fintype` instance on `G.edgeSet`, and any nonempty vertex subset `S` with `|S| ≤ |V| - 1`
(covering `|S| = 1`, `|S| = 2`, and `3 ≤ |S|`), `edgeWeightSum G x S ≤ (S.card : ℝ) - 1`. -/
theorem IsTspLpFeasible.edgeWeightSum_le_card_sub_one {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [Fintype G.edgeSet] {x : Sym2 V → ℝ}
    (hx : IsTspLpFeasible G x) {S : Finset V} (hS : S.Nonempty)
    (hcard : S.card ≤ Fintype.card V - 1) : edgeWeightSum G x S ≤ (S.card : ℝ) - 1 := by
  classical
  rcases Nat.lt_trichotomy S.card 2 with hlt | heq | hgt
  · have h1 : S.card = 1 := by have hpos : 0 < S.card := hS.card_pos; omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    simp
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp heq
    have hpair : edgeWeightSum G x {u, v} ≤ 1 := edgeWeightSum_pair_le G x hx.le_one u v
    have hcard2 : (({u, v} : Finset V).card : ℝ) = 2 := by rw [Finset.card_pair huv]; norm_num
    linarith
  · have h3 : 3 ≤ S.card := hgt
    convert hx.isSubtourEliminated S h3 hcard

end DfjRelaxation

/-! ### Chvátal combs and comb inequalities -/

section CombInequality

open Function in
/-- A Chvátal comb on vertex type `V`, consisting of a handle `hand` and an odd number
`numTeeth ≥ 3` of pairwise disjoint teeth `tooth i`, each meeting both `hand` and `handᶜ`
nontrivially. -/
@[ext]
structure Comb (V : Type*) [DecidableEq V] where
  /-- The handle vertex subset $H \subseteq V$. -/
  hand : Finset V
  /-- The number $k$ of teeth of the comb. -/
  numTeeth : ℕ
  /-- The indexed family of teeth $T_0, \dots, T_{k-1} \subseteq V$. -/
  tooth : Fin numTeeth → Finset V
  /-- Each tooth intersects the handle nontrivially: $H \cap T_i \ne \emptyset$. -/
  hand_inter_tooth_nonempty : ∀ i, (hand ∩ tooth i).Nonempty
  /-- Each tooth contains at least one vertex outside the handle:
  $T_i \setminus H \ne \emptyset$. -/
  tooth_sdiff_hand_nonempty : ∀ i, (tooth i \ hand).Nonempty
  /-- Distinct teeth are pairwise disjoint. -/
  tooth_pairwise_disjoint : Pairwise (Disjoint on tooth)
  /-- A comb has at least three teeth. -/
  three_le_numTeeth : 3 ≤ numTeeth
  /-- A comb has an odd number of teeth. -/
  odd_numTeeth : Odd numTeeth

/-- Every tooth of a Chvátal comb is nonempty. -/
theorem Comb.tooth_nonempty {V : Type*} [DecidableEq V] (C : Comb V) (i : Fin C.numTeeth) :
    (C.tooth i).Nonempty := (C.hand_inter_tooth_nonempty i).mono Finset.inter_subset_right

/-- Since a comb has at least three pairwise disjoint nonempty teeth, each tooth leaves at
least two vertices outside itself: `|T_i| + 2 ≤ |V|`. -/
theorem Comb.card_tooth_add_two_le {V : Type*} [Fintype V] [DecidableEq V] (C : Comb V)
    (i : Fin C.numTeeth) : (C.tooth i).card + 2 ≤ Fintype.card V := by
  have herase : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h3 : 3 ≤ C.numTeeth := C.three_le_numTeeth
    omega
  obtain ⟨j, k, hj, hk, hjk⟩ := Finset.one_lt_card_iff.mp herase
  obtain ⟨u, hu⟩ := C.tooth_nonempty j
  obtain ⟨w, hw⟩ := C.tooth_nonempty k
  have hu_not : u ∉ C.tooth i :=
    Finset.disjoint_left.mp (C.tooth_pairwise_disjoint (Finset.ne_of_mem_erase hj)) hu
  have hw_not : w ∉ C.tooth i :=
    Finset.disjoint_left.mp (C.tooth_pairwise_disjoint (Finset.ne_of_mem_erase hk)) hw
  have huw : u ≠ w := fun h ↦
    Finset.disjoint_left.mp (C.tooth_pairwise_disjoint hjk) hu (h ▸ hw)
  have hdisj : Disjoint (C.tooth i) {u, w} := Finset.disjoint_right.mpr fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard_union : (C.tooth i ∪ {u, w}).card = (C.tooth i).card + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair huw]
  calc (C.tooth i).card + 2 = (C.tooth i ∪ {u, w}).card := hcard_union.symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

/-- Every tooth of a Chvátal comb has cardinality at most `|V| - 1`. -/
theorem Comb.card_tooth_le_card_sub_one {V : Type*} [Fintype V] [DecidableEq V] (C : Comb V)
    (i : Fin C.numTeeth) : (C.tooth i).card ≤ Fintype.card V - 1 := by
  have h := C.card_tooth_add_two_le i; omega

/-- For every tooth `T_i` of a Chvátal comb, `|T_i \ H| ≤ |V| - 1`. -/
theorem Comb.card_tooth_sdiff_hand_le_card_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (C : Comb V) (i : Fin C.numTeeth) : (C.tooth i \ C.hand).card ≤ Fintype.card V - 1 :=
  (Finset.card_le_card Finset.sdiff_subset).trans (C.card_tooth_le_card_sub_one i)

/-- Left-hand side `x(E(H)) + ∑ i, x(E(T_i))` of Chvátal's comb inequality. -/
noncomputable def combLhs {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C : Comb V) (x : Sym2 V → ℝ) : ℝ :=
  edgeWeightSum G x C.hand + ∑ i : Fin C.numTeeth, edgeWeightSum G x (C.tooth i)

/-- Definitional formula for `combLhs`. -/
lemma combLhs_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C : Comb V) (x : Sym2 V → ℝ) : combLhs G C x =
      edgeWeightSum G x C.hand + ∑ i : Fin C.numTeeth, edgeWeightSum G x (C.tooth i) := by rfl

/-- Right-hand side `|H| + ∑ i, |T_i| - (3k + 1) / 2` of Chvátal's comb inequality. -/
noncomputable def combRhs {V : Type*} [DecidableEq V] (C : Comb V) : ℝ :=
  (C.hand.card : ℝ) + (∑ i : Fin C.numTeeth, ((C.tooth i).card : ℝ)) -
    ((3 * C.numTeeth + 1 : ℕ) : ℝ) / 2

/-- Definitional formula for `combRhs`. -/
lemma combRhs_def {V : Type*} [DecidableEq V] (C : Comb V) : combRhs C =
    (C.hand.card : ℝ) + (∑ i : Fin C.numTeeth, ((C.tooth i).card : ℝ)) -
      ((3 * C.numTeeth + 1 : ℕ) : ℝ) / 2 := by rfl

/-- Predicate stating that edge-weight vector `x` satisfies Chvátal's comb inequality
`combLhs G C x ≤ combRhs C` for comb `C` on graph `G`. -/
def SatisfiesComb {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C : Comb V) (x : Sym2 V → ℝ) : Prop := combLhs G C x ≤ combRhs C

/-- Definitional equality for `SatisfiesComb`. -/
lemma satisfiesComb_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C : Comb V) (x : Sym2 V → ℝ) :
    SatisfiesComb G C x = (combLhs G C x ≤ combRhs C) := by rfl

/-- Characterization of `SatisfiesComb`. -/
@[simp, grind =]
lemma satisfiesComb_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : Comb V} {x : Sym2 V → ℝ} :
    SatisfiesComb G C x ↔ combLhs G C x ≤ combRhs C := Iff.rfl

end CombInequality

/-! ### Bipartite cut-edge decomposition API -/

section BipartiteCut

variable {V : Type*}

/-- The finset of edges of `G` with one endpoint in `A` and one endpoint in `B`. -/
noncomputable def bipartiteCutEdges (G : SimpleGraph V) [Fintype G.edgeSet] (A B : Finset V) :
    Finset (Sym2 V) :=
  @Finset.filter (Sym2 V) (fun e ↦ (∃ u ∈ A, u ∈ e) ∧ (∃ v ∈ B, v ∈ e))
    (Classical.decPred _) G.edgeFinset

/-- Definitional equality for `bipartiteCutEdges`. -/
lemma bipartiteCutEdges_def (G : SimpleGraph V) [Fintype G.edgeSet] (A B : Finset V) :
    bipartiteCutEdges G A B =
      @Finset.filter (Sym2 V) (fun e ↦ (∃ u ∈ A, u ∈ e) ∧ (∃ v ∈ B, v ∈ e))
        (Classical.decPred _) G.edgeFinset := by rfl

/-- Membership characterization for `bipartiteCutEdges`. -/
@[simp, grind =]
lemma mem_bipartiteCutEdges {G : SimpleGraph V} [Fintype G.edgeSet] {A B : Finset V}
    {e : Sym2 V} : e ∈ bipartiteCutEdges G A B ↔
      e ∈ G.edgeFinset ∧ (∃ u ∈ A, u ∈ e) ∧ (∃ v ∈ B, v ∈ e) := by
  rw [bipartiteCutEdges_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _) G.edgeFinset e

/-- Every bipartite cut edge is an edge of `G`. -/
theorem bipartiteCutEdges_subset (G : SimpleGraph V) [Fintype G.edgeSet] (A B : Finset V) :
    bipartiteCutEdges G A B ⊆ G.edgeFinset := fun _ he ↦ (mem_bipartiteCutEdges.mp he).1

/-- Symmetry of `bipartiteCutEdges` in its two vertex subsets. -/
theorem bipartiteCutEdges_symm (G : SimpleGraph V) [Fintype G.edgeSet] (A B : Finset V) :
    bipartiteCutEdges G A B = bipartiteCutEdges G B A := by
  ext e; simp only [mem_bipartiteCutEdges]; tauto

/-- Bipartite cut edges with an empty left set are empty. -/
@[simp]
theorem bipartiteCutEdges_empty_left (G : SimpleGraph V) [Fintype G.edgeSet] (B : Finset V) :
    bipartiteCutEdges G ∅ B = ∅ := by ext e; simp

/-- Bipartite cut edges with an empty right set are empty. -/
@[simp]
theorem bipartiteCutEdges_empty_right (G : SimpleGraph V) [Fintype G.edgeSet] (A : Finset V) :
    bipartiteCutEdges G A ∅ = ∅ := by ext e; simp

/-- Total weight `∑ e ∈ E(A, B), x(e)` of edges of `G` meeting both `A` and `B`. -/
noncomputable def bipartiteCutWeight (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ)
    (A B : Finset V) : ℝ := ∑ e ∈ bipartiteCutEdges G A B, x e

/-- Definitional formula for `bipartiteCutWeight`. -/
lemma bipartiteCutWeight_def (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ)
    (A B : Finset V) :
    bipartiteCutWeight G x A B = ∑ e ∈ bipartiteCutEdges G A B, x e := by rfl

/-- Symmetry of `bipartiteCutWeight` in its two vertex subsets. -/
theorem bipartiteCutWeight_symm (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ)
    (A B : Finset V) : bipartiteCutWeight G x A B = bipartiteCutWeight G x B A := by
  rw [bipartiteCutWeight_def, bipartiteCutWeight_def, bipartiteCutEdges_symm]

/-- Bipartite cut weight with an empty left set is `0`. -/
@[simp]
theorem bipartiteCutWeight_empty_left (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ)
    (B : Finset V) : bipartiteCutWeight G x ∅ B = 0 := by simp [bipartiteCutWeight_def]

/-- Bipartite cut weight with an empty right set is `0`. -/
@[simp]
theorem bipartiteCutWeight_empty_right (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ)
    (A : Finset V) : bipartiteCutWeight G x A ∅ = 0 := by simp [bipartiteCutWeight_def]

private lemma eq_of_mem_edgeFinset_mem_left {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    {u₁ u₂ : V} (h1C : u₁ ∈ C₁) (h1e : u₁ ∈ e) (h2C : u₂ ∈ C₁) (h2e : u₂ ∈ e) :
    u₁ = u₂ := by
  induction e using Sym2.ind with | _ a b =>
  have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
  simp only [Sym2.mem_iff] at h1e h2e
  rcases hBip.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hb_not : b ∉ C₁ := Set.disjoint_right.mp hBip.disjoint hb
    rcases h1e with rfl | rfl <;> rcases h2e with rfl | rfl <;> simp_all
  · have ha_not : a ∉ C₁ := Set.disjoint_right.mp hBip.disjoint ha
    rcases h1e with rfl | rfl <;> rcases h2e with rfl | rfl <;> simp_all

private lemma disjoint_bipartiteCutEdges_left {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) {A₁ A₂ : Finset V}
    (hA₁ : (A₁ : Set V) ⊆ C₁) (hA₂ : (A₂ : Set V) ⊆ C₁) (hdisj : Disjoint A₁ A₂)
    (B : Finset V) : Disjoint (bipartiteCutEdges G A₁ B) (bipartiteCutEdges G A₂ B) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨heG, ⟨u₁, hu₁A, hu₁e⟩, _⟩ := mem_bipartiteCutEdges.mp he₁
  obtain ⟨_, ⟨u₂, hu₂A, hu₂e⟩, _⟩ := mem_bipartiteCutEdges.mp he₂
  have heq : u₁ = u₂ :=
    eq_of_mem_edgeFinset_mem_left hBip heG (hA₁ hu₁A) hu₁e (hA₂ hu₂A) hu₂e
  exact Finset.disjoint_left.mp hdisj hu₁A (heq ▸ hu₂A)

/-- Left disjoint-union additivity of `bipartiteCutWeight` within bipartition part `C₁`. -/
theorem bipartiteCutWeight_disjUnion_left (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) {A₁ A₂ : Finset V}
    (hA₁ : (A₁ : Set V) ⊆ C₁) (hA₂ : (A₂ : Set V) ⊆ C₁) (hdisj : Disjoint A₁ A₂)
    (B : Finset V) : bipartiteCutWeight G x (A₁.disjUnion A₂ hdisj) B =
      bipartiteCutWeight G x A₁ B + bipartiteCutWeight G x A₂ B := by
  have hEdgeDisj : Disjoint (bipartiteCutEdges G A₁ B) (bipartiteCutEdges G A₂ B) :=
    disjoint_bipartiteCutEdges_left hBip hA₁ hA₂ hdisj B
  have hEq : bipartiteCutEdges G (A₁.disjUnion A₂ hdisj) B =
      (bipartiteCutEdges G A₁ B).disjUnion (bipartiteCutEdges G A₂ B) hEdgeDisj := by
    ext e
    simp only [mem_bipartiteCutEdges, Finset.mem_disjUnion]
    constructor
    · rintro ⟨heG, ⟨u, hu | hu, hue⟩, hv⟩
      · exact Or.inl ⟨heG, ⟨u, hu, hue⟩, hv⟩
      · exact Or.inr ⟨heG, ⟨u, hu, hue⟩, hv⟩
    · rintro (⟨heG, ⟨u, hu, hue⟩, hv⟩ | ⟨heG, ⟨u, hu, hue⟩, hv⟩)
      · exact ⟨heG, ⟨u, Or.inl hu, hue⟩, hv⟩
      · exact ⟨heG, ⟨u, Or.inr hu, hue⟩, hv⟩
  rw [bipartiteCutWeight_def, hEq, Finset.sum_disjUnion, bipartiteCutWeight_def,
    bipartiteCutWeight_def]

/-- Right disjoint-union additivity of `bipartiteCutWeight` within bipartition part `C₂`. -/
theorem bipartiteCutWeight_disjUnion_right (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) (A : Finset V)
    {B₁ B₂ : Finset V} (hB₁ : (B₁ : Set V) ⊆ C₂) (hB₂ : (B₂ : Set V) ⊆ C₂)
    (hdisj : Disjoint B₁ B₂) : bipartiteCutWeight G x A (B₁.disjUnion B₂ hdisj) =
      bipartiteCutWeight G x A B₁ + bipartiteCutWeight G x A B₂ := by
  rw [bipartiteCutWeight_symm G x A,
    bipartiteCutWeight_disjUnion_left G x hBip.symm hB₁ hB₂ hdisj A,
    bipartiteCutWeight_symm G x B₁ A, bipartiteCutWeight_symm G x B₂ A]

/-- Left union additivity of `bipartiteCutWeight` for disjoint subsets of `C₁`. -/
theorem bipartiteCutWeight_union_left [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) {A₁ A₂ : Finset V}
    (hA₁ : (A₁ : Set V) ⊆ C₁) (hA₂ : (A₂ : Set V) ⊆ C₁) (hdisj : Disjoint A₁ A₂)
    (B : Finset V) : bipartiteCutWeight G x (A₁ ∪ A₂) B =
      bipartiteCutWeight G x A₁ B + bipartiteCutWeight G x A₂ B := by
  rw [← Finset.disjUnion_eq_union A₁ A₂ hdisj]
  exact bipartiteCutWeight_disjUnion_left G x hBip hA₁ hA₂ hdisj B

/-- Right union additivity of `bipartiteCutWeight` for disjoint subsets of `C₂`. -/
theorem bipartiteCutWeight_union_right [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) (A : Finset V)
    {B₁ B₂ : Finset V} (hB₁ : (B₁ : Set V) ⊆ C₂) (hB₂ : (B₂ : Set V) ⊆ C₂)
    (hdisj : Disjoint B₁ B₂) : bipartiteCutWeight G x A (B₁ ∪ B₂) =
      bipartiteCutWeight G x A B₁ + bipartiteCutWeight G x A B₂ := by
  rw [← Finset.disjUnion_eq_union B₁ B₂ hdisj]
  exact bipartiteCutWeight_disjUnion_right G x hBip A hB₁ hB₂ hdisj

/-- Left set-difference formula for `bipartiteCutWeight` when `A' ⊆ A ⊆ C₁`. -/
theorem bipartiteCutWeight_sdiff_left [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) {A A' : Finset V}
    (hsub : A' ⊆ A) (hA : (A : Set V) ⊆ C₁) (B : Finset V) :
    bipartiteCutWeight G x (A \ A') B =
      bipartiteCutWeight G x A B - bipartiteCutWeight G x A' B := by
  have h1 : ((A \ A' : Finset V) : Set V) ⊆ C₁ :=
    Set.Subset.trans (Finset.coe_subset.mpr Finset.sdiff_subset) hA
  have h2 : (A' : Set V) ⊆ C₁ := Set.Subset.trans (Finset.coe_subset.mpr hsub) hA
  have hunion := bipartiteCutWeight_union_left G x hBip h1 h2 Finset.sdiff_disjoint B
  rw [Finset.sdiff_union_of_subset hsub] at hunion
  linarith

/-- Right set-difference formula for `bipartiteCutWeight` when `B' ⊆ B ⊆ C₂`. -/
theorem bipartiteCutWeight_sdiff_right [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) (A : Finset V)
    {B B' : Finset V} (hsub : B' ⊆ B) (hB : (B : Set V) ⊆ C₂) :
    bipartiteCutWeight G x A (B \ B') =
      bipartiteCutWeight G x A B - bipartiteCutWeight G x A B' := by
  rw [bipartiteCutWeight_symm G x A,
    bipartiteCutWeight_sdiff_left G x hBip.symm hsub hB A,
    bipartiteCutWeight_symm G x B A, bipartiteCutWeight_symm G x B' A]

/-- Indexed disjoint-union additivity on the left for `bipartiteCutWeight` within `C₁`. -/
theorem bipartiteCutWeight_biUnion_left {ι : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂)
    (s : Finset ι) (f : ι → Finset V) (hf : ∀ i ∈ s, (f i : Set V) ⊆ C₁)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (B : Finset V) :
    bipartiteCutWeight G x (s.biUnion f) B = ∑ i ∈ s, bipartiteCutWeight G x (f i) B := by
  have hEq : bipartiteCutEdges G (s.biUnion f) B =
      s.biUnion fun i ↦ bipartiteCutEdges G (f i) B := by
    ext e
    simp only [mem_bipartiteCutEdges, Finset.mem_biUnion]
    constructor
    · rintro ⟨heG, ⟨u, ⟨i, hi, hu⟩, hue⟩, hv⟩; exact ⟨i, hi, heG, ⟨u, hu, hue⟩, hv⟩
    · rintro ⟨i, hi, heG, ⟨u, hu, hue⟩, hv⟩; exact ⟨heG, ⟨u, ⟨i, hi, hu⟩, hue⟩, hv⟩
  have hEdgeDisj : (s : Set ι).PairwiseDisjoint fun i ↦ bipartiteCutEdges G (f i) B :=
    fun i hi j hj hij ↦
      disjoint_bipartiteCutEdges_left hBip (hf i hi) (hf j hj) (hdisj hi hj hij) B
  rw [bipartiteCutWeight_def, hEq, Finset.sum_biUnion hEdgeDisj]
  rfl

/-- Indexed disjoint-union additivity on the right for `bipartiteCutWeight` within `C₂`. -/
theorem bipartiteCutWeight_biUnion_right {ι : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂)
    (A : Finset V) (s : Finset ι) (g : ι → Finset V) (hg : ∀ i ∈ s, (g i : Set V) ⊆ C₂)
    (hdisj : (s : Set ι).PairwiseDisjoint g) :
    bipartiteCutWeight G x A (s.biUnion g) = ∑ i ∈ s, bipartiteCutWeight G x A (g i) := by
  rw [bipartiteCutWeight_symm G x A,
    bipartiteCutWeight_biUnion_left G x hBip.symm s g hg hdisj A]
  exact Finset.sum_congr rfl fun i _ ↦ bipartiteCutWeight_symm G x (g i) A

/-- Singleton decomposition on the left for `bipartiteCutWeight` when `A ⊆ C₁`. -/
theorem bipartiteCutWeight_eq_sum_singleton_left (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) {A : Finset V}
    (hA : (A : Set V) ⊆ C₁) (B : Finset V) :
    bipartiteCutWeight G x A B = ∑ u ∈ A, bipartiteCutWeight G x {u} B := by
  classical
  conv_lhs => rw [← Finset.biUnion_singleton_eq_self (s := A)]
  refine bipartiteCutWeight_biUnion_left G x hBip A (fun u ↦ {u}) ?_ ?_ B
  · intro u hu; simpa [Set.singleton_subset_iff] using hA hu
  · intro u _ v _ huv; exact Finset.disjoint_singleton.mpr huv

/-- Singleton decomposition on the right for `bipartiteCutWeight` when `B ⊆ C₂`. -/
theorem bipartiteCutWeight_eq_sum_singleton_right (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂) (A : Finset V)
    {B : Finset V} (hB : (B : Set V) ⊆ C₂) :
    bipartiteCutWeight G x A B = ∑ v ∈ B, bipartiteCutWeight G x A {v} := by
  rw [bipartiteCutWeight_symm G x A B,
    bipartiteCutWeight_eq_sum_singleton_left G x hBip.symm hB A]
  exact Finset.sum_congr rfl fun v _ ↦ bipartiteCutWeight_symm G x {v} A

/-- Induced edge weight of `S` in a bipartite graph equals the bipartite cut weight between
`S ∩ C₁` and `S ∩ C₂`. -/
theorem edgeWeightSum_eq_bipartiteCutWeight (G : SimpleGraph V) [Fintype G.edgeSet]
    (x : Sym2 V → ℝ) {C₁ C₂ : Set V} (hBip : G.IsBipartiteWith C₁ C₂)
    [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)] (S : Finset V) :
    edgeWeightSum G x S =
      bipartiteCutWeight G x (S.filter (· ∈ C₁)) (S.filter (· ∈ C₂)) := by
  have hEq : inducedEdges G S =
      bipartiteCutEdges G (S.filter (· ∈ C₁)) (S.filter (· ∈ C₂)) := by
    ext e
    simp only [mem_inducedEdges, mem_bipartiteCutEdges, Finset.mem_filter]
    constructor
    · rintro ⟨heG, hsub⟩
      refine ⟨heG, ?_⟩
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
      have haS : a ∈ S := hsub a (Sym2.mem_mk_left a b)
      have hbS : b ∈ S := hsub b (Sym2.mem_mk_right a b)
      rcases hBip.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨⟨a, ⟨haS, ha⟩, Sym2.mem_mk_left a b⟩, ⟨b, ⟨hbS, hb⟩, Sym2.mem_mk_right a b⟩⟩
      · exact ⟨⟨b, ⟨hbS, hb⟩, Sym2.mem_mk_right a b⟩, ⟨a, ⟨haS, ha⟩, Sym2.mem_mk_left a b⟩⟩
    · rintro ⟨heG, ⟨u, ⟨huS, huC⟩, hue⟩, ⟨v, ⟨hvS, hvC⟩, hve⟩⟩
      refine ⟨heG, fun w hwe ↦ ?_⟩
      have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp hBip.disjoint huC (h ▸ hvC)
      have heuv : e = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hue, hve⟩
      subst heuv
      rw [Sym2.mem_iff] at hwe
      rcases hwe with rfl | rfl <;> assumption
  rw [edgeWeightSum_def, bipartiteCutWeight_def, hEq]

/-- Finset-intersection form of `edgeWeightSum_eq_bipartiteCutWeight` when `V` is finite. -/
theorem edgeWeightSum_eq_bipartiteCutWeight_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (x : Sym2 V → ℝ) {C₁ C₂ : Set V}
    (hBip : G.IsBipartiteWith C₁ C₂) [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)]
    (S : Finset V) :
    edgeWeightSum G x S = bipartiteCutWeight G x (S ∩ C₁.toFinset) (S ∩ C₂.toFinset) := by
  have h1 : S.filter (· ∈ C₁) = S ∩ C₁.toFinset := by ext v; simp
  have h2 : S.filter (· ∈ C₂) = S ∩ C₂.toFinset := by ext v; simp
  rw [← h1, ← h2]
  exact edgeWeightSum_eq_bipartiteCutWeight G x hBip S

/-- Under nonnegative edge weights, the cut weight between `{u}` and any vertex set `B` is at
most the weighted degree of `u`. -/
theorem bipartiteCutWeight_singleton_left_le_weightedDeg (G : SimpleGraph V)
    [Fintype G.edgeSet] (x : Sym2 V → ℝ) (u : V) [Fintype (G.incidenceSet u)]
    (B : Finset V) (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e) :
    bipartiteCutWeight G x {u} B ≤ weightedDeg G x u := by
  rw [bipartiteCutWeight_def, weightedDeg_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro e he
    obtain ⟨heG, ⟨u', hu', hue⟩, _⟩ := mem_bipartiteCutEdges.mp he
    rw [Finset.mem_singleton] at hu'
    subst hu'
    exact SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp heG, hue⟩
  · intro e he _
    exact hx e (G.incidenceFinset_subset u he)

/-- Under nonnegative edge weights, the cut weight between any vertex set `A` and `{v}` is at
most the weighted degree of `v`. -/
theorem bipartiteCutWeight_singleton_right_le_weightedDeg (G : SimpleGraph V)
    [Fintype G.edgeSet] (x : Sym2 V → ℝ) (A : Finset V) (v : V)
    [Fintype (G.incidenceSet v)] (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e) :
    bipartiteCutWeight G x A {v} ≤ weightedDeg G x v := by
  rw [bipartiteCutWeight_symm]
  exact bipartiteCutWeight_singleton_left_le_weightedDeg G x v A hx

end BipartiteCut

/-! ### Canonical six-vertex witnesses -/

section Witnesses

/-- Canonical 3-tooth Chvátal comb on `Fin 6` with handle `{0, 2, 4}` and teeth
`{0, 1}`, `{2, 3}`, `{4, 5}`. -/
def threeToothCombFinSix : Comb (Fin 6) where
  hand := {0, 2, 4}
  numTeeth := 3
  tooth := fun i ↦ match i with | 0 => {0, 1} | 1 => {2, 3} | 2 => {4, 5}
  hand_inter_tooth_nonempty i := by fin_cases i <;> decide
  tooth_sdiff_hand_nonempty i := by fin_cases i <;> decide
  tooth_pairwise_disjoint i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  three_le_numTeeth := by norm_num
  odd_numTeeth := ⟨1, rfl⟩

/-- The comb right-hand side for `threeToothCombFinSix` equals `4`. -/
theorem combRhs_threeToothCombFinSix : combRhs threeToothCombFinSix = 4 := by
  rw [combRhs_def]
  change (({0, 2, 4} : Finset (Fin 6)).card : ℝ) +
    ∑ i : Fin 3, ((threeToothCombFinSix.tooth i).card : ℝ) - ((3 * 3 + 1 : ℕ) : ℝ) / 2 = 4
  rw [Fin.sum_univ_three]; dsimp [threeToothCombFinSix]; norm_num

/-- The 6-cycle simple graph $C_6$ on `Fin 6` with edges `{i, i + 1 mod 6}`. -/
def cycleSixGraph : SimpleGraph (Fin 6) where
  Adj u v := ((u.val + 1) % 6 == v.val || (v.val + 1) % 6 == u.val) = true
  symm := ⟨fun _ _ h ↦ by simp only [Bool.or_eq_true] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Decidable adjacency relation for `cycleSixGraph`. -/
instance instDecidableRelCycleSixGraphAdj : DecidableRel cycleSixGraph.Adj := fun u v ↦
  inferInstanceAs
    (Decidable (((u.val + 1) % 6 == v.val || (v.val + 1) % 6 == u.val) = true))

/-- The 6-cycle `cycleSixGraph` is bipartite with parts `{0, 2, 4}` and `{1, 3, 5}`. -/
theorem cycleSixGraph_isBipartiteWith :
    cycleSixGraph.IsBipartiteWith ({0, 2, 4} : Set (Fin 6)) ({1, 3, 5} : Set (Fin 6)) where
  disjoint := by rw [Set.disjoint_left]; intro v h1 h2; fin_cases v <;> simp at h1 h2
  mem_of_adj := fun {u v} huv ↦ by
    fin_cases u <;> fin_cases v <;> simp [cycleSixGraph] at huv <;> simp

private def sym2BallMem (S : Finset (Fin 6)) (e : Sym2 (Fin 6)) : Bool :=
  e.lift ⟨fun u v ↦ decide (u ∈ S) && decide (v ∈ S), fun _ _ ↦ Bool.and_comm _ _⟩

private lemma sym2BallMem_eq_true {S : Finset (Fin 6)} {e : Sym2 (Fin 6)} :
    sym2BallMem S e = true ↔ ∀ v ∈ e, v ∈ S := by
  induction e using Sym2.ind with | _ a b => simp [sym2BallMem]

private def sym2TwiceWeight (w : Fin 6 → Fin 6 → ℕ)
    (hw : ∀ u v, w u v = w v u) (S : Finset (Fin 6)) : ℕ :=
  ∑ e ∈ (Finset.univ : Finset (Sym2 (Fin 6))).filter (fun e ↦ !e.IsDiag && sym2BallMem S e),
    Sym2.lift (β := ℕ) ⟨w, hw⟩ e

private lemma edgeWeightSum_halfNat_finSix (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (w : Fin 6 → Fin 6 → ℕ) (hw : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, ¬ G.Adj u v → w u v = 0) (S : Finset (Fin 6)) :
    edgeWeightSum G (fun e ↦ (Sym2.lift (β := ℕ) ⟨w, hw⟩ e : ℝ) * (1 / 2)) S =
      (sym2TwiceWeight w hw S : ℝ) * (1 / 2) := by
  let x : Sym2 (Fin 6) → ℝ := fun e ↦ (Sym2.lift (β := ℕ) ⟨w, hw⟩ e : ℝ) * (1 / 2)
  let F : Finset (Sym2 (Fin 6)) :=
    (Finset.univ : Finset (Sym2 (Fin 6))).filter (fun e ↦ !e.IsDiag && sym2BallMem S e)
  have hsub : inducedEdges G S ⊆ F := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_inducedEdges, SimpleGraph.mem_edgeFinset] at he
    simp only [F, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Sym2.mk_isDiag_iff, sym2BallMem_eq_true, true_and]
    exact ⟨G.ne_of_adj he.1, he.2⟩
  have hzero : ∀ e ∈ F, e ∉ inducedEdges G S → x e = 0 := fun e heF heNot ↦ by
    induction e using Sym2.ind with | _ a b =>
    simp only [F, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Sym2.mk_isDiag_iff, sym2BallMem_eq_true, true_and] at heF
    simp only [mem_inducedEdges, SimpleGraph.mem_edgeFinset, not_and] at heNot
    simp [x, hsupp a b fun hadj ↦ heNot hadj heF.2]
  rw [edgeWeightSum_def, Finset.sum_subset hsub hzero, sym2TwiceWeight, Nat.cast_sum,
    Finset.sum_mul]

private lemma isTspLpFeasible_halfNat_finSix (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (w : Fin 6 → Fin 6 → ℕ) (hw : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, ¬ G.Adj u v → w u v = 0)
    (hdeg : ∀ u : Fin 6, (∑ v ∈ Finset.univ.filter (fun v : Fin 6 ↦ G.Adj u v), w u v) ≤ 4)
    (hsub : ∀ T ∈ (Finset.univ : Finset (Fin 6)).powerset, 3 ≤ T.card → T.card ≤ 5 →
      sym2TwiceWeight w hw T ≤ 2 * (T.card - 1))
    (hbox : ∀ u v : Fin 6, w u v ≤ 2) :
    IsTspLpFeasible G (fun e ↦ (Sym2.lift (β := ℕ) ⟨w, hw⟩ e : ℝ) * (1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [weightedDeg_eq_sum_neighborFinset]
    have hsum : (∑ u ∈ G.neighborFinset v,
        (Sym2.lift (β := ℕ) ⟨w, hw⟩ s(v, u) : ℝ) * (1 / 2)) =
        ((∑ u ∈ Finset.univ.filter (fun u : Fin 6 ↦ G.Adj v u), w v u : ℕ) : ℝ) * (1 / 2) := by
      rw [SimpleGraph.neighborFinset_eq_filter, Nat.cast_sum, Finset.sum_mul]; rfl
    rw [hsum]
    have hle : ((∑ u ∈ Finset.univ.filter (fun u : Fin 6 ↦ G.Adj v u), w v u : ℕ) : ℝ) ≤ 4 :=
      by exact_mod_cast hdeg v
    linarith
  · intro S h3 h5
    rw [edgeWeightSum_halfNat_finSix G w hw hsupp S]
    have hle : (sym2TwiceWeight w hw S : ℝ) ≤ ((2 * (S.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsub S (Finset.mem_powerset.mpr (Finset.subset_univ S)) h3 h5
    have h1 : 1 ≤ S.card := by omega
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_one] at hle
    linarith
  · intro e _
    induction e using Sym2.ind with | _ a b =>
    have hle : (w a b : ℝ) ≤ 2 := by exact_mod_cast hbox a b
    have hpos : (0 : ℝ) ≤ (w a b : ℝ) := Nat.cast_nonneg _
    simp only [Sym2.lift_mk]; constructor <;> linarith

private lemma combLhs_halfNat_finSix (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (w : Fin 6 → Fin 6 → ℕ) (hw : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, ¬ G.Adj u v → w u v = 0) :
    combLhs G threeToothCombFinSix (fun e ↦ (Sym2.lift (β := ℕ) ⟨w, hw⟩ e : ℝ) * (1 / 2)) =
      ((sym2TwiceWeight w hw {0, 2, 4} + sym2TwiceWeight w hw {0, 1} +
        sym2TwiceWeight w hw {2, 3} + sym2TwiceWeight w hw {4, 5} : ℕ) : ℝ) * (1 / 2) := by
  rw [combLhs_def]
  change edgeWeightSum G _ {0, 2, 4} +
    ∑ i : Fin 3, edgeWeightSum G _ (threeToothCombFinSix.tooth i) = _
  rw [Fin.sum_univ_three]; dsimp [threeToothCombFinSix]
  simp_rw [edgeWeightSum_halfNat_finSix G w hw hsupp]; push_cast; ring

private def cycleSixTwiceAdj (u v : Fin 6) : ℕ :=
  if cycleSixGraph.Adj u v then 2 else 0

private lemma cycleSixTwiceAdj_symm (u v : Fin 6) :
    cycleSixTwiceAdj u v = cycleSixTwiceAdj v u := by
  simp only [cycleSixTwiceAdj, cycleSixGraph.adj_comm]

/-- The unit edge vector on `cycleSixGraph` (the Hamiltonian cycle `0-1-2-3-4-5-0`) is DFJ TSP LP
feasible and satisfies the comb inequality for `threeToothCombFinSix` (`3 ≤ 4`). -/
theorem cycleSixHamiltonian_isTspLpFeasible_and_satisfiesComb :
    IsTspLpFeasible cycleSixGraph (fun _ ↦ 1) ∧
      SatisfiesComb cycleSixGraph threeToothCombFinSix (fun _ ↦ 1) := by
  let x : Sym2 (Fin 6) → ℝ := fun e ↦
    (Sym2.lift (β := ℕ) ⟨cycleSixTwiceAdj, cycleSixTwiceAdj_symm⟩ e : ℝ) * (1 / 2)
  have hsupp : ∀ u v, ¬ cycleSixGraph.Adj u v → cycleSixTwiceAdj u v = 0 := fun u v h ↦ by
    dsimp [cycleSixTwiceAdj]; split_ifs; rfl
  have hdeg : ∀ u : Fin 6, (∑ v ∈ Finset.univ.filter (fun v : Fin 6 ↦ cycleSixGraph.Adj u v),
      cycleSixTwiceAdj u v) ≤ 4 := by decide
  have hsub : ∀ T ∈ (Finset.univ : Finset (Fin 6)).powerset, 3 ≤ T.card → T.card ≤ 5 →
      sym2TwiceWeight cycleSixTwiceAdj cycleSixTwiceAdj_symm T ≤ 2 * (T.card - 1) := by decide
  have hbox : ∀ u v : Fin 6, cycleSixTwiceAdj u v ≤ 2 := by decide
  have hx_feas : IsTspLpFeasible cycleSixGraph x :=
    isTspLpFeasible_halfNat_finSix cycleSixGraph cycleSixTwiceAdj cycleSixTwiceAdj_symm
      hsupp hdeg hsub hbox
  have hcongr : ∀ S : Finset (Fin 6),
      edgeWeightSum cycleSixGraph (fun _ ↦ 1) S = edgeWeightSum cycleSixGraph x S := fun S ↦ by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ a b =>
    have hadj : cycleSixGraph.Adj a b := SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges.mp he).1
    simp [x, cycleSixTwiceAdj, hadj]
  refine ⟨⟨fun v ↦ ?_, fun S h3 h5 ↦ ?_, fun e _ ↦ by norm_num⟩, ?_⟩
  · have hdeg1 : weightedDeg cycleSixGraph (fun _ ↦ 1) v = weightedDeg cycleSixGraph x v := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with | _ a b =>
      have hadj : cycleSixGraph.Adj a b :=
        ((cycleSixGraph.mk'_mem_incidenceSet_iff).mp (SimpleGraph.mem_incidenceFinset.mp he)).1
      simp [x, cycleSixTwiceAdj, hadj]
    rw [hdeg1]; exact hx_feas.isDegreeConstrained v
  · rw [hcongr S]; exact hx_feas.isSubtourEliminated S h3 h5
  · rw [satisfiesComb_iff, combLhs_def]; simp_rw [hcongr]
    rw [← combLhs_def, combLhs_halfNat_finSix cycleSixGraph cycleSixTwiceAdj cycleSixTwiceAdj_symm
      hsupp, combRhs_threeToothCombFinSix]
    have hval : sym2TwiceWeight cycleSixTwiceAdj cycleSixTwiceAdj_symm {0, 2, 4} +
        sym2TwiceWeight cycleSixTwiceAdj cycleSixTwiceAdj_symm {0, 1} +
        sym2TwiceWeight cycleSixTwiceAdj cycleSixTwiceAdj_symm {2, 3} +
        sym2TwiceWeight cycleSixTwiceAdj cycleSixTwiceAdj_symm {4, 5} = 6 := by decide
    rw [hval]; norm_num

private def fracCombTwiceWeight (u v : Fin 6) : ℕ :=
  if (u.val % 2 == 0 && (u.val + 1) % 6 == v.val) ||
      (v.val % 2 == 0 && (v.val + 1) % 6 == u.val) then 2
  else if (u.val + 2) % 6 == v.val || (v.val + 2) % 6 == u.val then 1
  else 0

private lemma fracCombTwiceWeight_symm (u v : Fin 6) :
    fracCombTwiceWeight u v = fracCombTwiceWeight v u := by
  fin_cases u <;> fin_cases v <;> decide

/-- On the complete graph $K_6$, there exists a DFJ TSP LP feasible vector that strictly violates
Chvátal's comb inequality for `threeToothCombFinSix` (`9 / 2 > 4`). -/
theorem exists_isTspLpFeasible_not_satisfiesComb_finSix :
    ∃ x : Sym2 (Fin 6) → ℝ,
      IsTspLpFeasible (⊤ : SimpleGraph (Fin 6)) x ∧
        ¬ SatisfiesComb (⊤ : SimpleGraph (Fin 6)) threeToothCombFinSix x := by
  let x : Sym2 (Fin 6) → ℝ := fun e ↦
    (Sym2.lift (β := ℕ) ⟨fracCombTwiceWeight, fracCombTwiceWeight_symm⟩ e : ℝ) * (1 / 2)
  have hsupp : ∀ u v, ¬ (⊤ : SimpleGraph (Fin 6)).Adj u v → fracCombTwiceWeight u v = 0 := by
    decide
  have hdeg : ∀ u : Fin 6,
      (∑ v ∈ Finset.univ.filter (fun v : Fin 6 ↦ (⊤ : SimpleGraph (Fin 6)).Adj u v),
        fracCombTwiceWeight u v) ≤ 4 := by decide
  have hsub : ∀ T ∈ (Finset.univ : Finset (Fin 6)).powerset, 3 ≤ T.card → T.card ≤ 5 →
      sym2TwiceWeight fracCombTwiceWeight fracCombTwiceWeight_symm T ≤ 2 * (T.card - 1) := by
    decide
  have hbox : ∀ u v : Fin 6, fracCombTwiceWeight u v ≤ 2 := by decide
  refine ⟨x, isTspLpFeasible_halfNat_finSix ⊤ fracCombTwiceWeight fracCombTwiceWeight_symm
    hsupp hdeg hsub hbox, ?_⟩
  rw [satisfiesComb_iff, combLhs_halfNat_finSix ⊤ fracCombTwiceWeight fracCombTwiceWeight_symm
    hsupp, combRhs_threeToothCombFinSix]
  have hval : sym2TwiceWeight fracCombTwiceWeight fracCombTwiceWeight_symm {0, 2, 4} +
      sym2TwiceWeight fracCombTwiceWeight fracCombTwiceWeight_symm {0, 1} +
      sym2TwiceWeight fracCombTwiceWeight fracCombTwiceWeight_symm {2, 3} +
      sym2TwiceWeight fracCombTwiceWeight fracCombTwiceWeight_symm {4, 5} = 9 := by decide
  rw [hval]; norm_num

end Witnesses

end Optimization.TspPolytope
