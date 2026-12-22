module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Steiner Trees and Multi-Commodity Flow Formulations in Simple Graphs

Combinatorial optimization theory for the Steiner Tree Problem (STP) on
`SimpleGraph V` and `G.Subgraph`:

1. **Steiner trees on subgraphs**: `SimpleGraph.IsSteinerTree` (`T.coe.IsTree ∧ Q ⊆ T.verts`),
   projection APIs, terminal-anchored vertex-set recovery
   `SimpleGraph.IsSteinerTree.verts_eq_of_mem`, edge-set injectivity
   `SimpleGraph.IsSteinerTree.injOn_edgeSet`, finiteness on finite vertex types, and existence
   (`SimpleGraph.exists_isSteinerTree_le_of_connected`,
   `SimpleGraph.Connected.exists_isSteinerTree`).
2. **Finite edge sets and edge costs**: `SimpleGraph.Subgraph.edgeFinset'`,
   `SimpleGraph.IsSteinerTree.card_edgeFinset'_add_one`, and `SimpleGraph.steinerEdgeCost` with
   definitional, evaluation, and monotonicity lemmas.
3. **Multi-commodity flow characterization**: `SimpleGraph.IsUndirectedSteinerFlow`,
   `SimpleGraph.IsDirectedSteinerFlow`, `SimpleGraph.undirectedOfDirected`,
   `SimpleGraph.IsDirectedSteinerFlow.toUndirected`, soundness
   (`SimpleGraph.IsSteinerTree.exists_isDirectedSteinerFlow`,
   `SimpleGraph.IsSteinerTree.exists_isUndirectedSteinerFlow`), cut-based completeness
   (`SimpleGraph.IsUndirectedSteinerFlow.exists_isSteinerTree_subset`,
   `SimpleGraph.IsDirectedSteinerFlow.exists_isSteinerTree_subset`), and exact STP infimum
   equivalence (`SimpleGraph.sInf_undirectedSteinerFlow_eq_sInf_steinerEdgeCost`,
   `SimpleGraph.sInf_directedSteinerFlow_eq_sInf_steinerEdgeCost`).
4. **Non-vacuity and sharpness witnesses on `Fin 3` ($K_3$)**: Steiner non-terminal advantage
   (`2 < 10`) and negative-cost sharpness counterexamples.

## Main declarations

- `SimpleGraph.IsSteinerTree`, `SimpleGraph.isSteinerTree_def`, `SimpleGraph.isSteinerTree_iff`,
  `SimpleGraph.IsSteinerTree.verts_eq_of_mem`, `SimpleGraph.IsSteinerTree.injOn_edgeSet`,
  `SimpleGraph.IsSteinerTree.finite_setOf`, `SimpleGraph.exists_isSteinerTree_le_of_connected`,
  `SimpleGraph.Connected.exists_isSteinerTree`.
- `SimpleGraph.Subgraph.edgeFinset'`, `SimpleGraph.Subgraph.mem_edgeFinset'`,
  `SimpleGraph.Subgraph.edgeFinset'_subset`,
  `SimpleGraph.IsSteinerTree.card_edgeFinset'_add_one`, `SimpleGraph.steinerEdgeCost`,
  `SimpleGraph.steinerEdgeCost_def`, `SimpleGraph.steinerEdgeCost_apply`,
  `SimpleGraph.steinerEdgeCost_le_of_edgeSet_subset`.
- `SimpleGraph.IsUndirectedSteinerFlow`, `SimpleGraph.IsDirectedSteinerFlow`,
  `SimpleGraph.undirectedOfDirected`, `SimpleGraph.IsDirectedSteinerFlow.toUndirected`,
  `SimpleGraph.IsSteinerTree.exists_isDirectedSteinerFlow`,
  `SimpleGraph.IsSteinerTree.exists_isUndirectedSteinerFlow`,
  `SimpleGraph.IsUndirectedSteinerFlow.exists_isSteinerTree_subset`,
  `SimpleGraph.IsDirectedSteinerFlow.exists_isSteinerTree_subset`,
  `SimpleGraph.sInf_undirectedSteinerFlow_eq_sInf_steinerEdgeCost`,
  `SimpleGraph.sInf_directedSteinerFlow_eq_sInf_steinerEdgeCost`.
- `SimpleGraph.steinerTriangleCost`, `SimpleGraph.directTerminalSubgraph`,
  `SimpleGraph.steinerNodeSubgraph`,
  `SimpleGraph.exists_steiner_node_strictly_beats_direct_fin_three`,
  `SimpleGraph.negCostUndirectedFlow_strictly_lt_sInf_steinerEdgeCost_fin_three`,
  `SimpleGraph.negCostDirectedFlow_strictly_lt_sInf_steinerEdgeCost_fin_three`.

## References

* Iago A. Carvalho, Amadeu A. Coco, Thiago F. Noronha, Christophe Duhamel, *A min-max regret
  approach for the Steiner Tree Problem with Interval Costs*, arXiv:2101.03347 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Steiner trees on subgraphs -/

section SteinerTreeBasic

variable {V : Type*}

/-- A subgraph `T : G.Subgraph` is a Steiner tree for `Q : Set V` if `T.coe.IsTree` and
`Q ⊆ T.verts`. -/
def IsSteinerTree (G : SimpleGraph V) (Q : Set V) (T : G.Subgraph) : Prop :=
  T.coe.IsTree ∧ Q ⊆ T.verts

/-- Definitional equality for `SimpleGraph.IsSteinerTree`. -/
lemma isSteinerTree_def (G : SimpleGraph V) (Q : Set V) (T : G.Subgraph) :
    G.IsSteinerTree Q T = (T.coe.IsTree ∧ Q ⊆ T.verts) := rfl

/-- Characterization of `SimpleGraph.IsSteinerTree`. -/
@[simp, grind =]
lemma isSteinerTree_iff {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph} :
    G.IsSteinerTree Q T ↔ T.coe.IsTree ∧ Q ⊆ T.verts := Iff.rfl

/-- A Steiner tree `T` induces a tree simple graph `T.coe`. -/
theorem IsSteinerTree.isTree {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph}
    (hT : G.IsSteinerTree Q T) : T.coe.IsTree := hT.1

/-- Every Steiner tree is a connected subgraph. -/
theorem IsSteinerTree.connected {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph}
    (hT : G.IsSteinerTree Q T) : T.Connected := ⟨hT.1.connected⟩

/-- Every Steiner tree is acyclic on its vertex set. -/
theorem IsSteinerTree.isAcyclic {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph}
    (hT : G.IsSteinerTree Q T) : T.coe.IsAcyclic := hT.1.isAcyclic

/-- Every Steiner tree for `Q` contains all terminals in `Q`. -/
theorem IsSteinerTree.subset_verts {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph}
    (hT : G.IsSteinerTree Q T) : Q ⊆ T.verts := hT.2

/-- Every edge of a Steiner tree `T` in `G` belongs to `G.edgeSet`. -/
theorem IsSteinerTree.edgeSet_subset {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph} :
    G.IsSteinerTree Q T → T.edgeSet ⊆ G.edgeSet := fun _ ↦ T.edgeSet_subset

/-- Shrinking the terminal set preserves the Steiner tree property. -/
theorem IsSteinerTree.mono_terminals {G : SimpleGraph V} {Q₁ Q₂ : Set V} {T : G.Subgraph}
    (hT : G.IsSteinerTree Q₂ T) (hQ : Q₁ ⊆ Q₂) : G.IsSteinerTree Q₁ T :=
  ⟨hT.1, hQ.trans hT.2⟩

/-- Anchored at any terminal `r ∈ Q`, `T.verts` equals `r` together with endpoints of
`T.edgeSet`. -/
theorem IsSteinerTree.verts_eq_of_mem {G : SimpleGraph V} {Q : Set V} {T : G.Subgraph}
    (hT : G.IsSteinerTree Q T) {r : V} (hr : r ∈ Q) :
    T.verts = insert r {v | ∃ e ∈ T.edgeSet, v ∈ e} := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · intro hv
    by_cases hvr : v = r
    · exact Or.inl hvr
    · right
      obtain ⟨p⟩ := hT.connected ⟨v, hv⟩ ⟨r, hT.subset_verts hr⟩
      have hnp : ¬ p.Nil := fun h ↦ hvr (congrArg Subtype.val h.eq)
      exact ⟨s(v, p.snd.val), p.adj_snd hnp, Sym2.mem_mk_left v _⟩
  · rintro (rfl | ⟨e, he, hve⟩)
    · exact hT.subset_verts hr
    · exact T.mem_verts_of_mem_edge he hve

/-- When `Q` is nonempty, `Subgraph.edgeSet` is injective on Steiner trees for `Q`. -/
theorem IsSteinerTree.injOn_edgeSet {G : SimpleGraph V} {Q : Set V} (hQ : Q.Nonempty) :
    Set.InjOn Subgraph.edgeSet {T : G.Subgraph | G.IsSteinerTree Q T} := by
  obtain ⟨r, hr⟩ := hQ
  intro T₁ hT₁ T₂ hT₂ hedge
  ext v w
  · rw [hT₁.verts_eq_of_mem hr, hT₂.verts_eq_of_mem hr, hedge]
  · rw [← Subgraph.mem_edgeSet (G' := T₁), ← Subgraph.mem_edgeSet (G' := T₂), hedge]

/-- On a finite vertex type, the family of all Steiner trees for `Q` in `G` is finite. -/
theorem IsSteinerTree.finite_setOf [Finite V] (G : SimpleGraph V) (Q : Set V) :
    {T : G.Subgraph | G.IsSteinerTree Q T}.Finite := Set.toFinite _

/-- Any connected subgraph `H` with `Q ⊆ H.verts` contains a Steiner tree `T ≤ H` for `Q`. -/
theorem exists_isSteinerTree_le_of_connected {G : SimpleGraph V} {Q : Set V} {H : G.Subgraph}
    (hH : H.Connected) (hQ : Q ⊆ H.verts) : ∃ T ≤ H, G.IsSteinerTree Q T := by
  obtain ⟨T₀, hle, hT₀⟩ := hH.coe.exists_isTree_le
  let T : G.Subgraph := H.coeSubgraph (SimpleGraph.toSubgraph T₀ hle)
  have hverts : T.verts = H.verts := by ext v; simp [T]
  refine ⟨T, H.coeSubgraph_le _, (Iso.isTree_iff ?_).mpr hT₀, hverts ▸ hQ⟩
  refine
    { toFun := fun v ↦ ⟨v.val, by simpa [T] using v.property⟩
      invFun := fun v ↦ ⟨v.val, Set.mem_image_of_mem Subtype.val (Set.mem_univ v)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := ?_ }
  intro a b
  change T₀.Adj ⟨a.val, _⟩ ⟨b.val, _⟩ ↔ T.Adj a.val b.val
  rw [Subgraph.coeSubgraph_adj]
  exact ⟨fun hab ↦ ⟨by simpa [T] using a.property, by simpa [T] using b.property, hab⟩, fun ⟨_, _,
    h⟩ ↦ h⟩

/-- Every connected graph `G` admits a Steiner tree for any terminal set `Q`. -/
theorem Connected.exists_isSteinerTree {G : SimpleGraph V} (hG : G.Connected) (Q : Set V) :
    ∃ T : G.Subgraph, G.IsSteinerTree Q T := by
  have htop : (⊤ : G.Subgraph).Connected := ⟨Subgraph.topIso.connected_iff.mpr hG⟩
  obtain ⟨T, -, hT⟩ := exists_isSteinerTree_le_of_connected htop (Set.subset_univ Q)
  exact ⟨T, hT⟩

end SteinerTreeBasic

/-! ### Finite edge sets and Steiner edge cost -/

section FiniteEdgeCost

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Finite edge set of a subgraph `T : G.Subgraph` when `V` is finite. -/
noncomputable def Subgraph.edgeFinset' (T : G.Subgraph) : Finset (Sym2 V) :=
  (Set.toFinite T.edgeSet).toFinset

@[simp, grind =]
lemma Subgraph.mem_edgeFinset' {T : G.Subgraph} {e : Sym2 V} :
    e ∈ T.edgeFinset' ↔ e ∈ T.edgeSet := Set.Finite.mem_toFinset _

@[simp, norm_cast]
lemma Subgraph.coe_edgeFinset' (T : G.Subgraph) :
    (T.edgeFinset' : Set (Sym2 V)) = T.edgeSet := Set.Finite.coe_toFinset _

/-- The finite edge set of any subgraph `T` of `G` is a subset of `G.edgeFinset`. -/
theorem Subgraph.edgeFinset'_subset [Fintype G.edgeSet] (T : G.Subgraph) :
    T.edgeFinset' ⊆ G.edgeFinset := fun _ he ↦
  mem_edgeFinset.mpr (T.edgeSet_subset (Subgraph.mem_edgeFinset'.mp he))

/-- `Subgraph.edgeFinset'` is monotone with respect to subgraph inclusion. -/
theorem Subgraph.edgeFinset'_mono {T₁ T₂ : G.Subgraph} (h : T₁ ≤ T₂) :
    T₁.edgeFinset' ⊆ T₂.edgeFinset' := fun _ he ↦
  Subgraph.mem_edgeFinset'.mpr (Subgraph.edgeSet_mono h (Subgraph.mem_edgeFinset'.mp he))

/-- Every Steiner tree `T` on a finite vertex type satisfies `|E(T)| + 1 = |V(T)|`. -/
theorem IsSteinerTree.card_edgeFinset'_add_one {Q : Set V} {T : G.Subgraph}
    (hT : G.IsSteinerTree Q T) : T.edgeFinset'.card + 1 = T.verts.ncard := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : T.verts → V)) := by
    intro e₁ e₂ h
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    simpa [Sym2.eq, Subtype.ext_iff] using h
  have hnc : T.coe.edgeSet.ncard = T.edgeFinset'.card := by
    rw [← Set.ncard_image_of_injective _ hinj, T.image_coe_edgeSet_coe,
      ← T.coe_edgeFinset', Set.ncard_coe_finset]
  rw [← hnc, hT.isTree.ncard_edgeSet_add_one, Nat.card_coe_set_eq]

/-- Total edge cost of a subgraph `T : G.Subgraph` with respect to `c : Sym2 V → ℝ`. -/
noncomputable def steinerEdgeCost (c : Sym2 V → ℝ) (T : G.Subgraph) : ℝ :=
  ∑ e ∈ T.edgeFinset', c e

/-- Definitional formula for `SimpleGraph.steinerEdgeCost`. -/
lemma steinerEdgeCost_def (c : Sym2 V → ℝ) :
    steinerEdgeCost (G := G) c = fun T ↦ ∑ e ∈ T.edgeFinset', c e := rfl

/-- Evaluation formula for `SimpleGraph.steinerEdgeCost`. -/
@[simp, grind =]
lemma steinerEdgeCost_apply (c : Sym2 V → ℝ) (T : G.Subgraph) :
    steinerEdgeCost c T = ∑ e ∈ T.edgeFinset', c e := rfl

/-- Nonnegativity of `SimpleGraph.steinerEdgeCost` under nonnegative edge costs. -/
theorem steinerEdgeCost_nonneg {c : Sym2 V → ℝ} {T : G.Subgraph}
    (hc : ∀ e ∈ T.edgeSet, 0 ≤ c e) : 0 ≤ steinerEdgeCost c T :=
  Finset.sum_nonneg fun e he ↦ hc e (Subgraph.mem_edgeFinset'.mp he)

/-- Pointwise monotonicity of `SimpleGraph.steinerEdgeCost` in the edge-cost function `c`. -/
theorem steinerEdgeCost_mono_cost {c₁ c₂ : Sym2 V → ℝ} {T : G.Subgraph}
    (hc : ∀ e ∈ T.edgeSet, c₁ e ≤ c₂ e) : steinerEdgeCost c₁ T ≤ steinerEdgeCost c₂ T :=
  Finset.sum_le_sum fun e he ↦ hc e (Subgraph.mem_edgeFinset'.mp he)

/-- Edge-subset monotonicity of `SimpleGraph.steinerEdgeCost` under nonnegative costs on `T₂`. -/
theorem steinerEdgeCost_le_of_edgeSet_subset {c : Sym2 V → ℝ} {T₁ T₂ : G.Subgraph}
    (hsub : T₁.edgeSet ⊆ T₂.edgeSet) (hc : ∀ e ∈ T₂.edgeSet, 0 ≤ c e) :
    steinerEdgeCost c T₁ ≤ steinerEdgeCost c T₂ := by
  rw [steinerEdgeCost_apply, steinerEdgeCost_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun e he ↦ Subgraph.mem_edgeFinset'.mpr (hsub (Subgraph.mem_edgeFinset'.mp he)))
    (fun e he _ ↦ hc e (Subgraph.mem_edgeFinset'.mp he))

/-- Subgraph monotonicity of `SimpleGraph.steinerEdgeCost` under nonnegative edge costs on `T₂`. -/
theorem steinerEdgeCost_mono_le {c : Sym2 V → ℝ} {T₁ T₂ : G.Subgraph}
    (hle : T₁ ≤ T₂) (hc : ∀ e ∈ T₂.edgeSet, 0 ≤ c e) :
    steinerEdgeCost c T₁ ≤ steinerEdgeCost c T₂ :=
  steinerEdgeCost_le_of_edgeSet_subset (Subgraph.edgeSet_mono hle) hc

/-- Under nonnegative edge costs on `G`, any subgraph `T` with `T.edgeSet ⊆ {e ∈ G.edgeSet |
x e = 1}` has `steinerEdgeCost c T ≤ ∑ e : Sym2 V, c e * x e`. -/
theorem steinerEdgeCost_le_sum_sym2_mul {c x : Sym2 V → ℝ} {T : G.Subgraph}
    (hsub : T.edgeSet ⊆ {e ∈ G.edgeSet | x e = 1}) (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e)
    (hx_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ x e) (hx0 : ∀ e ∉ G.edgeSet, x e = 0) :
    steinerEdgeCost c T ≤ ∑ e : Sym2 V, c e * x e := by
  classical
  have hterm : ∀ e ∈ T.edgeFinset', c e ≤ c e * x e := fun e he ↦ by
    rw [(hsub (Subgraph.mem_edgeFinset'.mp he)).2, mul_one]
  refine (Finset.sum_le_sum hterm).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ ?_
  by_cases heG : e ∈ G.edgeSet
  · exact mul_nonneg (hc e heG) (hx_nonneg e heG)
  · rw [hx0 e heG, mul_zero]

/-- Existence of a minimum-cost Steiner tree attaining `sInf` when `G.Connected`. -/
theorem exists_isSteinerTree_attains_sInf (hG : G.Connected) (Q : Set V) (c : Sym2 V → ℝ) :
    ∃ T : G.Subgraph, G.IsSteinerTree Q T ∧
      steinerEdgeCost c T =
        sInf {z : ℝ | ∃ T' : G.Subgraph, G.IsSteinerTree Q T' ∧ z = steinerEdgeCost c T'} := by
  classical
  let F : Finset G.Subgraph := (IsSteinerTree.finite_setOf G Q).toFinset
  obtain ⟨T₀, hT₀⟩ := hG.exists_isSteinerTree Q
  obtain ⟨T, hTF, hmin⟩ := F.exists_min_image (steinerEdgeCost c)
    ⟨T₀, (Set.Finite.mem_toFinset _).mpr hT₀⟩
  have hT : G.IsSteinerTree Q T := (Set.Finite.mem_toFinset _).mp hTF
  refine ⟨T, hT, le_antisymm ?_ ?_⟩
  · exact le_csInf ⟨steinerEdgeCost c T, T, hT, rfl⟩ fun z ⟨T', hT', hz⟩ ↦
      hz ▸ hmin T' ((Set.Finite.mem_toFinset _).mpr hT')
  · exact csInf_le ⟨steinerEdgeCost c T, fun z ⟨T', hT', hz⟩ ↦
      hz ▸ hmin T' ((Set.Finite.mem_toFinset _).mpr hT')⟩ ⟨T, hT, rfl⟩

end FiniteEdgeCost

/-! ### Multi-commodity flow characterization of the Steiner Tree Problem -/

section UndirectedProjection

variable {V : Type*}

/-- Canonical projection of a directed arc variable `xDir : V → V → ℝ` onto `Sym2 V → ℝ`,
sending `s(u, v)` to `xDir u v + xDir v u` when `G.Adj u v` and `0` otherwise. -/
noncomputable def undirectedOfDirected (G : SimpleGraph V) (xDir : V → V → ℝ) : Sym2 V → ℝ := by
  classical
  exact Sym2.lift ⟨fun u v ↦ if G.Adj u v then xDir u v + xDir v u else 0,
    fun u v ↦ by simp only [G.adj_comm, add_comm]⟩

/-- Definitional formula for `SimpleGraph.undirectedOfDirected`. -/
lemma undirectedOfDirected_def (G : SimpleGraph V) [DecidableRel G.Adj] (xDir : V → V → ℝ) :
    G.undirectedOfDirected xDir =
      Sym2.lift ⟨fun u v ↦ if G.Adj u v then xDir u v + xDir v u else 0,
        fun u v ↦ by simp only [G.adj_comm, add_comm]⟩ := by
  simp only [undirectedOfDirected]; congr!

/-- Pointwise evaluation of `SimpleGraph.undirectedOfDirected` on `s(u, v)`. -/
@[simp, grind =]
lemma undirectedOfDirected_mk (G : SimpleGraph V) [DecidableRel G.Adj]
    (xDir : V → V → ℝ) (u v : V) :
    G.undirectedOfDirected xDir s(u, v) = if G.Adj u v then xDir u v + xDir v u else 0 := by
  rw [undirectedOfDirected_def, Sym2.lift_mk]

/-- `SimpleGraph.undirectedOfDirected` vanishes outside `G.edgeSet`. -/
theorem undirectedOfDirected_eq_zero_of_notMem_edgeSet (G : SimpleGraph V)
    (xDir : V → V → ℝ) {e : Sym2 V} (he : e ∉ G.edgeSet) :
    G.undirectedOfDirected xDir e = 0 := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have hn : ¬ G.Adj u v := by simpa [mem_edgeSet] using he
  simp [undirectedOfDirected_mk, hn]

/-- Total cost preservation under bidirected-to-undirected projection for arc variables vanishing
off `G.Adj`. -/
theorem sum_sym2_mul_undirectedOfDirected [Fintype V] {G : SimpleGraph V} (c : Sym2 V → ℝ)
    {xDir : V → V → ℝ} (hx0 : ∀ u v, ¬ G.Adj u v → xDir u v = 0) :
    ∑ e : Sym2 V, c e * G.undirectedOfDirected xDir e =
      ∑ u : V, ∑ v : V, c s(u, v) * xDir u v := by
  classical
  have hprod :
      ∑ u : V, ∑ v : V, c s(u, v) * xDir u v =
        ∑ p ∈ (Finset.univ : Finset V).offDiag, c s(p.1, p.2) * xDir p.1 p.2 := by
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (V × V)) (fun p ↦ p.1 ≠ p.2)]
    have h1 : (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2) =
        (Finset.univ : Finset V).offDiag := by ext ⟨u, v⟩; simp [Finset.mem_offDiag]
    have h2 : ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ ¬ p.1 ≠ p.2),
        c s(p.1, p.2) * xDir p.1 p.2 = 0 := Finset.sum_eq_zero fun ⟨u, v⟩ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hp
      subst hp; rw [hx0 u u (G.loopless.irrefl u), mul_zero]
    rw [h1, h2, add_zero]
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset V).offDiag)
    (t := (Finset.univ : Finset (Sym2 V))) (g := fun p ↦ s(p.1, p.2))
    (fun _ _ ↦ Finset.mem_univ _) (f := fun p ↦ c s(p.1, p.2) * xDir p.1 p.2)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  by_cases huv : u = v
  · subst huv
    have hzero : ∑ p ∈ (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = s(u, u)),
        c s(p.1, p.2) * xDir p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Sym2.eq_iff] at hp
      rcases hp with ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact absurd rfl hne
    rw [hzero, undirectedOfDirected_mk]
    split_ifs with h
    · exact absurd h (G.loopless.irrefl u)
    · rw [mul_zero]
  · have hfib : (Finset.univ : Finset V).offDiag.filter (fun p ↦ s(p.1, p.2) = s(u, v)) =
        {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
        fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                   · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
                   · exact ⟨Ne.symm huv, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hne : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.mk.inj h).1
    rw [hfib, Finset.sum_pair hne, undirectedOfDirected_mk, Sym2.eq_swap (a := v) (b := u)]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]; ring
    · simp only [hadj, ↓reduceIte, hx0 u v hadj, hx0 v u (fun h ↦ hadj h.symm)]; ring

end UndirectedProjection

section MultiCommodityFlow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Undirected multi-commodity flow formulation of the Steiner Tree Problem on `G` with terminals
`Q` and root `r`: binary edge variables `x`, binary commodity flows `y k u v`, unit-flow
conservation from `r` to each `k ∈ Q \ {r}`, and capacity coupling
`y k u v + y k v u ≤ x s(u, v)`. -/
def IsUndirectedSteinerFlow (G : SimpleGraph V) (Q : Finset V) (r : V)
    (x : Sym2 V → ℝ) (y : V → V → V → ℝ) : Prop := by
  classical
  exact
    ((∀ e ∈ G.edgeSet, Optimization.IsBinary (x e)) ∧ ∀ e ∉ G.edgeSet, x e = 0) ∧
    (∀ k ∈ Q, k ≠ r → ∀ u v,
      (G.Adj u v → Optimization.IsBinary (y k u v)) ∧ (¬ G.Adj u v → y k u v = 0)) ∧
    (∀ k ∈ Q, k ≠ r → ∀ j : V,
      (∑ i : V, if G.Adj j i then y k j i else 0) -
        (∑ i : V, if G.Adj i j then y k i j else 0) =
        if j = r then 1 else if j = k then -1 else 0) ∧
    (∀ k ∈ Q, k ≠ r → ∀ u v : V, G.Adj u v → y k u v + y k v u ≤ x s(u, v))

/-- Definitional equality for `SimpleGraph.IsUndirectedSteinerFlow`. -/
lemma isUndirectedSteinerFlow_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset V) (r : V) (x : Sym2 V → ℝ) (y : V → V → V → ℝ) :
    G.IsUndirectedSteinerFlow Q r x y =
      (((∀ e ∈ G.edgeSet, Optimization.IsBinary (x e)) ∧ ∀ e ∉ G.edgeSet, x e = 0) ∧
      (∀ k ∈ Q, k ≠ r → ∀ u v,
        (G.Adj u v → Optimization.IsBinary (y k u v)) ∧ (¬ G.Adj u v → y k u v = 0)) ∧
      (∀ k ∈ Q, k ≠ r → ∀ j : V,
        (∑ i : V, if G.Adj j i then y k j i else 0) -
          (∑ i : V, if G.Adj i j then y k i j else 0) =
          if j = r then 1 else if j = k then -1 else 0) ∧
      (∀ k ∈ Q, k ≠ r → ∀ u v : V, G.Adj u v → y k u v + y k v u ≤ x s(u, v))) := by
  simp only [IsUndirectedSteinerFlow]; congr!

/-- Characterization of `SimpleGraph.IsUndirectedSteinerFlow`. -/
@[simp, grind =]
lemma isUndirectedSteinerFlow_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset V} {r : V} {x : Sym2 V → ℝ} {y : V → V → V → ℝ} :
    G.IsUndirectedSteinerFlow Q r x y ↔
      ((∀ e ∈ G.edgeSet, Optimization.IsBinary (x e)) ∧ ∀ e ∉ G.edgeSet, x e = 0) ∧
      (∀ k ∈ Q, k ≠ r → ∀ u v,
        (G.Adj u v → Optimization.IsBinary (y k u v)) ∧ (¬ G.Adj u v → y k u v = 0)) ∧
      (∀ k ∈ Q, k ≠ r → ∀ j : V,
        (∑ i : V, if G.Adj j i then y k j i else 0) -
          (∑ i : V, if G.Adj i j then y k i j else 0) =
          if j = r then 1 else if j = k then -1 else 0) ∧
      (∀ k ∈ Q, k ≠ r → ∀ u v : V, G.Adj u v → y k u v + y k v u ≤ x s(u, v)) := by
  rw [isUndirectedSteinerFlow_def]

section FlowAPI

variable {G : SimpleGraph V} {Q : Finset V} {r : V} {x : Sym2 V → ℝ} {y : V → V → V → ℝ}

lemma IsUndirectedSteinerFlow.x_isBinary (h : G.IsUndirectedSteinerFlow Q r x y)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : Optimization.IsBinary (x e) := h.1.1 e he

lemma IsUndirectedSteinerFlow.x_eq_zero (h : G.IsUndirectedSteinerFlow Q r x y)
    {e : Sym2 V} (he : e ∉ G.edgeSet) : x e = 0 := h.1.2 e he

lemma IsUndirectedSteinerFlow.x_nonneg (h : G.IsUndirectedSteinerFlow Q r x y) (e : Sym2 V) :
    0 ≤ x e := by
  by_cases he : e ∈ G.edgeSet
  · exact (h.x_isBinary he).nonneg
  · rw [h.x_eq_zero he]

lemma IsUndirectedSteinerFlow.x_le_one (h : G.IsUndirectedSteinerFlow Q r x y) (e : Sym2 V) :
    x e ≤ 1 := by
  by_cases he : e ∈ G.edgeSet
  · exact (h.x_isBinary he).le_one
  · rw [h.x_eq_zero he]; norm_num

lemma IsUndirectedSteinerFlow.y_isBinary (h : G.IsUndirectedSteinerFlow Q r x y)
    {k u v : V} (hk : k ∈ Q) (hkr : k ≠ r) (hadj : G.Adj u v) :
    Optimization.IsBinary (y k u v) := (h.2.1 k hk hkr u v).1 hadj

lemma IsUndirectedSteinerFlow.y_eq_zero (h : G.IsUndirectedSteinerFlow Q r x y)
    {k u v : V} (hk : k ∈ Q) (hkr : k ≠ r) (hnadj : ¬ G.Adj u v) :
    y k u v = 0 := (h.2.1 k hk hkr u v).2 hnadj

lemma IsUndirectedSteinerFlow.flow_conservation (h : G.IsUndirectedSteinerFlow Q r x y)
    [DecidableRel G.Adj] {k : V} (hk : k ∈ Q) (hkr : k ≠ r) (j : V) :
    (∑ i : V, if G.Adj j i then y k j i else 0) -
      (∑ i : V, if G.Adj i j then y k i j else 0) =
      if j = r then 1 else if j = k then -1 else 0 :=
  (isUndirectedSteinerFlow_iff.mp h).2.2.1 k hk hkr j

lemma IsUndirectedSteinerFlow.flow_conservation_eq_sum (h : G.IsUndirectedSteinerFlow Q r x y)
    {k : V} (hk : k ∈ Q) (hkr : k ≠ r) (j : V) :
    (∑ i : V, y k j i) - (∑ i : V, y k i j) =
      if j = r then 1 else if j = k then -1 else 0 := by
  classical
  have hfc := h.flow_conservation hk hkr j
  have h1 : (∑ i : V, if G.Adj j i then y k j i else 0) = ∑ i : V, y k j i :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hadj : G.Adj j i <;> simp [hadj, h.y_eq_zero hk hkr]
  have h2 : (∑ i : V, if G.Adj i j then y k i j else 0) = ∑ i : V, y k i j :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hadj : G.Adj i j <;> simp [hadj, h.y_eq_zero hk hkr]
  rwa [h1, h2] at hfc

lemma IsUndirectedSteinerFlow.coupling (h : G.IsUndirectedSteinerFlow Q r x y)
    {k u v : V} (hk : k ∈ Q) (hkr : k ≠ r) (hadj : G.Adj u v) :
    y k u v + y k v u ≤ x s(u, v) := h.2.2.2 k hk hkr u v hadj

end FlowAPI

/-- Bidirected multi-commodity flow formulation of the Steiner Tree Problem on `G` with terminals
`Q` and root `r`: binary arc variables `xDir`, anti-parallel exclusion `xDir u v + xDir v u ≤ 1`,
binary commodity flows `y k u v`, flow conservation, and projection `y k u v ≤ xDir u v`. -/
def IsDirectedSteinerFlow (G : SimpleGraph V) (Q : Finset V) (r : V)
    (xDir : V → V → ℝ) (y : V → V → V → ℝ) : Prop := by
  classical
  exact
    (∀ u v, (G.Adj u v → Optimization.IsBinary (xDir u v)) ∧ (¬ G.Adj u v → xDir u v = 0)) ∧
    (∀ u v, G.Adj u v → xDir u v + xDir v u ≤ 1) ∧
    (∀ k ∈ Q, k ≠ r → ∀ u v,
      (G.Adj u v → Optimization.IsBinary (y k u v)) ∧ (¬ G.Adj u v → y k u v = 0)) ∧
    (∀ k ∈ Q, k ≠ r → ∀ j : V,
      (∑ i : V, if G.Adj j i then y k j i else 0) -
        (∑ i : V, if G.Adj i j then y k i j else 0) =
        if j = r then 1 else if j = k then -1 else 0) ∧
    (∀ k ∈ Q, k ≠ r → ∀ u v, G.Adj u v → y k u v ≤ xDir u v)

/-- Definitional equality for `SimpleGraph.IsDirectedSteinerFlow`. -/
lemma isDirectedSteinerFlow_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Finset V) (r : V) (xDir : V → V → ℝ) (y : V → V → V → ℝ) :
    G.IsDirectedSteinerFlow Q r xDir y =
      ((∀ u v, (G.Adj u v → Optimization.IsBinary (xDir u v)) ∧ (¬ G.Adj u v → xDir u v = 0)) ∧
      (∀ u v, G.Adj u v → xDir u v + xDir v u ≤ 1) ∧
      (∀ k ∈ Q, k ≠ r → ∀ u v,
        (G.Adj u v → Optimization.IsBinary (y k u v)) ∧ (¬ G.Adj u v → y k u v = 0)) ∧
      (∀ k ∈ Q, k ≠ r → ∀ j : V,
        (∑ i : V, if G.Adj j i then y k j i else 0) -
          (∑ i : V, if G.Adj i j then y k i j else 0) =
          if j = r then 1 else if j = k then -1 else 0) ∧
      (∀ k ∈ Q, k ≠ r → ∀ u v, G.Adj u v → y k u v ≤ xDir u v)) := by
  simp only [IsDirectedSteinerFlow]; congr!

/-- Characterization of `SimpleGraph.IsDirectedSteinerFlow`. -/
@[simp, grind =]
lemma isDirectedSteinerFlow_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {Q : Finset V} {r : V} {xDir : V → V → ℝ} {y : V → V → V → ℝ} :
    G.IsDirectedSteinerFlow Q r xDir y ↔
      (∀ u v, (G.Adj u v → Optimization.IsBinary (xDir u v)) ∧ (¬ G.Adj u v → xDir u v = 0)) ∧
      (∀ u v, G.Adj u v → xDir u v + xDir v u ≤ 1) ∧
      (∀ k ∈ Q, k ≠ r → ∀ u v,
        (G.Adj u v → Optimization.IsBinary (y k u v)) ∧ (¬ G.Adj u v → y k u v = 0)) ∧
      (∀ k ∈ Q, k ≠ r → ∀ j : V,
        (∑ i : V, if G.Adj j i then y k j i else 0) -
          (∑ i : V, if G.Adj i j then y k i j else 0) =
          if j = r then 1 else if j = k then -1 else 0) ∧
      (∀ k ∈ Q, k ≠ r → ∀ u v, G.Adj u v → y k u v ≤ xDir u v) := by
  rw [isDirectedSteinerFlow_def]

section DirectedAPI

variable {G : SimpleGraph V} {Q : Finset V} {r : V} {xDir : V → V → ℝ} {y : V → V → V → ℝ}

lemma IsDirectedSteinerFlow.xDir_isBinary (h : G.IsDirectedSteinerFlow Q r xDir y)
    {u v : V} (hadj : G.Adj u v) : Optimization.IsBinary (xDir u v) := (h.1 u v).1 hadj

lemma IsDirectedSteinerFlow.xDir_eq_zero (h : G.IsDirectedSteinerFlow Q r xDir y)
    {u v : V} (hnadj : ¬ G.Adj u v) : xDir u v = 0 := (h.1 u v).2 hnadj

lemma IsDirectedSteinerFlow.xDir_le_one (h : G.IsDirectedSteinerFlow Q r xDir y) (u v : V) :
    xDir u v ≤ 1 := by
  by_cases hadj : G.Adj u v
  · exact (h.xDir_isBinary hadj).le_one
  · rw [h.xDir_eq_zero hadj]; norm_num

lemma IsDirectedSteinerFlow.anti_parallel (h : G.IsDirectedSteinerFlow Q r xDir y)
    {u v : V} (hadj : G.Adj u v) : xDir u v + xDir v u ≤ 1 := h.2.1 u v hadj

lemma IsDirectedSteinerFlow.flow_conservation (h : G.IsDirectedSteinerFlow Q r xDir y)
    [DecidableRel G.Adj] {k : V} (hk : k ∈ Q) (hkr : k ≠ r) (j : V) :
    (∑ i : V, if G.Adj j i then y k j i else 0) -
      (∑ i : V, if G.Adj i j then y k i j else 0) =
      if j = r then 1 else if j = k then -1 else 0 :=
  (isDirectedSteinerFlow_iff.mp h).2.2.2.1 k hk hkr j

lemma IsDirectedSteinerFlow.y_le_xDir (h : G.IsDirectedSteinerFlow Q r xDir y)
    {k u v : V} (hk : k ∈ Q) (hkr : k ≠ r) (hadj : G.Adj u v) :
    y k u v ≤ xDir u v := h.2.2.2.2 k hk hkr u v hadj

end DirectedAPI

/-- Projecting a bidirected Steiner flow `(xDir, y)` to `(G.undirectedOfDirected xDir, y)` yields
a valid undirected Steiner flow. -/
theorem IsDirectedSteinerFlow.toUndirected {G : SimpleGraph V} {Q : Finset V} {r : V}
    {xDir : V → V → ℝ} {y : V → V → V → ℝ} (h : G.IsDirectedSteinerFlow Q r xDir y) :
    G.IsUndirectedSteinerFlow Q r (G.undirectedOfDirected xDir) y := by
  classical
  rw [isUndirectedSteinerFlow_iff]
  refine ⟨⟨fun e he ↦ ?_, fun e he ↦ G.undirectedOfDirected_eq_zero_of_notMem_edgeSet xDir he⟩,
    h.2.2.1, fun k hk hkr j ↦ h.flow_conservation hk hkr j, ?_⟩
  · induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    simp only [undirectedOfDirected_mk, hadj, ↓reduceIte]
    have hsum := h.anti_parallel hadj
    rcases h.xDir_isBinary hadj with h10 | h11 <;> rcases h.xDir_isBinary hadj.symm with h20 | h21
    · rw [h10, h20, add_zero]; exact Optimization.isBinary_zero
    · rw [h10, h21, zero_add]; exact Optimization.isBinary_one
    · rw [h11, h20, add_zero]; exact Optimization.isBinary_one
    · exfalso; linarith
  · intro k hk hkr u v hadj
    simp only [undirectedOfDirected_mk, hadj, ↓reduceIte]
    exact add_le_add (h.y_le_xDir hk hkr hadj) (h.y_le_xDir hk hkr hadj.symm)

end MultiCommodityFlow

section SoundnessHelpers

variable {V : Type*}

private lemma isPath_length_eq_dist_of_isTree {W : Type*} {H : SimpleGraph W} (hH : H.IsTree)
    {r₀ x : W} {q : H.Walk x r₀} (hq : q.IsPath) : q.length = H.dist r₀ x := by
  obtain ⟨p, hp, hplen⟩ := hH.connected.exists_path_of_dist r₀ x
  rw [(hH.existsUnique_path x r₀).unique hq hp.reverse, Walk.length_reverse, hplen]

private lemma isPath_to_root_dist_lt_of_isTree {W : Type*} {H : SimpleGraph W} (hH : H.IsTree)
    {r₀ x : W} {q : H.Walk x r₀} (hq : q.IsPath) :
    ∀ d ∈ q.darts, H.dist r₀ d.snd < H.dist r₀ d.fst := by
  induction q with
  | nil => intro d hd; simp at hd
  | @cons u v w hadj q' ih =>
    intro d hd
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · have h1 := isPath_length_eq_dist_of_isTree hH hq
      have h2 := isPath_length_eq_dist_of_isTree hH hq.of_cons
      rw [Walk.length_cons] at h1
      dsimp only; omega
    · exact ih hq.of_cons d hd'

private lemma isPath_from_root_dist_lt_of_isTree {W : Type*} {H : SimpleGraph W} (hH : H.IsTree)
    {r₀ x : W} {p : H.Walk r₀ x} (hp : p.IsPath) :
    ∀ d ∈ p.darts, H.dist r₀ d.fst < H.dist r₀ d.snd := by
  intro d hd
  have hds : d.symm ∈ p.reverse.darts := by
    rw [Walk.darts_reverse, List.mem_reverse]; exact List.mem_map_of_mem hd
  exact isPath_to_root_dist_lt_of_isTree hH hp.reverse d.symm hds

private lemma mem_darts_map_toProd {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : H₁ →g H₂) {a b : W₁} (p : H₁.Walk a b) {u v : W₂}
    (hmem : (u, v) ∈ (p.map f).darts.map Dart.toProd) :
    ∃ d ∈ p.darts, f d.fst = u ∧ f d.snd = v := by
  induction p with
  | nil => simp at hmem
  | @cons x y z hadj q ih =>
    rw [Walk.map_cons, Walk.darts_cons, List.map_cons, List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · exact ⟨⟨(x, y), hadj⟩, List.mem_cons_self, Prod.mk.inj hhead.symm⟩
    · obtain ⟨d, hd, h1, h2⟩ := ih htail
      exact ⟨d, List.mem_cons_of_mem _ hd, h1, h2⟩

private noncomputable def pathDartInd {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (u v : V) : ℝ := by
  classical
  exact if (u, v) ∈ p.darts.map Dart.toProd then 1 else 0

private lemma pathDartInd_eq_one {G : SimpleGraph V} {a b : V} {p : G.Walk a b} {u v : V}
    (h : (u, v) ∈ p.darts.map Dart.toProd) : pathDartInd p u v = 1 := by
  classical unfold pathDartInd; simp [h]

private lemma pathDartInd_eq_zero {G : SimpleGraph V} {a b : V} {p : G.Walk a b} {u v : V}
    (h : (u, v) ∉ p.darts.map Dart.toProd) : pathDartInd p u v = 0 := by
  classical unfold pathDartInd; simp [h]

private lemma pathDartInd_eq_zero_of_not_adj {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    {u v : V} (h : ¬ G.Adj u v) : pathDartInd p u v = 0 := by
  classical
  change (if _ then _ else _) = _
  split_ifs with hm
  · obtain ⟨d, _, hd⟩ := List.mem_map.mp hm
    have heq := Prod.mk.inj hd
    exact absurd (heq.1 ▸ heq.2 ▸ d.adj) h
  · rfl

private lemma isBinary_pathDartInd {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (u v : V) :
    Optimization.IsBinary (pathDartInd p u v) := by
  classical
  unfold pathDartInd; exact Optimization.isBinary_ite _

private lemma pathDartInd_flow_conservation [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {p : G.Walk a b} (hp : p.IsPath) (j : V) :
    (∑ i : V, pathDartInd p j i) - (∑ i : V, pathDartInd p i j) =
      (if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0) := by
  classical
  induction p with
  | nil => simp [pathDartInd]
  | @cons u v w hadj q ih =>
    obtain ⟨hq, huq⟩ := (Walk.cons_isPath_iff hadj q).mp hp
    have hnot : (u, v) ∉ q.darts.map Dart.toProd := by
      intro hm
      obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
      exact huq ((Prod.mk.inj hde).1 ▸ q.dart_fst_mem_support_of_mem_darts hd)
    have hsplit : ∀ x y : V,
        pathDartInd (Walk.cons hadj q) x y =
          (if x = u ∧ y = v then 1 else 0) + pathDartInd q x y := by
      intro x y
      unfold pathDartInd
      by_cases hxy : x = u ∧ y = v
      · obtain ⟨rfl, rfl⟩ := hxy
        split_ifs with h1 h2 <;> simp_all
      · have hne : (x, y) ≠ (u, v) := fun h ↦ hxy (Prod.mk.inj h)
        split_ifs with h1 h2 <;> simp_all
    have hsum1 :
        (∑ i : V, pathDartInd (Walk.cons hadj q) j i) =
          (if j = u then 1 else 0) + ∑ i : V, pathDartInd q j i := by
      simp_rw [hsplit j, Finset.sum_add_distrib]
      congr 1; by_cases hju : j = u <;> simp [hju]
    have hsum2 :
        (∑ i : V, pathDartInd (Walk.cons hadj q) i j) =
          (if j = v then 1 else 0) + ∑ i : V, pathDartInd q i j := by
      simp_rw [hsplit _ j, Finset.sum_add_distrib]
      congr 1; by_cases hjv : j = v <;> simp [hjv]
    rw [hsum1, hsum2]
    have ihq := ih hq
    linarith

private noncomputable def treeOrientInd {G : SimpleGraph V} {T : G.Subgraph} (r : V)
    (hrT : r ∈ T.verts) (u v : V) : ℝ := by
  classical
  exact if ∃ (hu : u ∈ T.verts) (hv : v ∈ T.verts),
    T.Adj u v ∧ T.coe.dist ⟨r, hrT⟩ ⟨u, hu⟩ < T.coe.dist ⟨r, hrT⟩ ⟨v, hv⟩ then 1 else 0

private lemma treeOrientInd_eq_one {G : SimpleGraph V} {T : G.Subgraph} {r : V}
    {hrT : r ∈ T.verts} {u v : V} (hu : u ∈ T.verts) (hv : v ∈ T.verts)
    (hT : T.Adj u v) (hdist : T.coe.dist ⟨r, hrT⟩ ⟨u, hu⟩ < T.coe.dist ⟨r, hrT⟩ ⟨v, hv⟩) :
    treeOrientInd r hrT u v = 1 := by
  classical
  change (if _ then _ else _) = _
  split_ifs with h
  · rfl
  · exact absurd ⟨hu, hv, hT, hdist⟩ h

private lemma treeOrientInd_eq_zero {G : SimpleGraph V} {T : G.Subgraph} {r : V}
    {hrT : r ∈ T.verts} {u v : V}
    (hn : ¬ ∃ (hu : u ∈ T.verts) (hv : v ∈ T.verts),
      T.Adj u v ∧ T.coe.dist ⟨r, hrT⟩ ⟨u, hu⟩ < T.coe.dist ⟨r, hrT⟩ ⟨v, hv⟩) :
    treeOrientInd r hrT u v = 0 := by
  classical
  unfold treeOrientInd
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hn

private lemma treeOrientInd_anti_parallel {G : SimpleGraph V} {T : G.Subgraph} (r : V)
    (hrT : r ∈ T.verts) (u v : V) :
    treeOrientInd r hrT u v + treeOrientInd r hrT v u ≤ 1 := by
  classical
  unfold treeOrientInd
  split_ifs with h1 h2
  · obtain ⟨_, _, _, h1lt⟩ := h1; obtain ⟨_, _, _, h2lt⟩ := h2
    exact absurd h1lt (lt_asymm h2lt)
  · norm_num
  · norm_num
  · norm_num

end SoundnessHelpers

section FlowEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Soundness for bidirected Steiner flows: given a Steiner tree `T` for `Q` and root `r ∈ Q`,
orienting `T` away from `r` by `T.coe.dist` and routing each `k ∈ Q \ {r}` along the unique
`r`–`k` path in `T.coe` yields a valid `IsDirectedSteinerFlow` whose undirected projection is the
edge indicator of `T` and whose cost equals `steinerEdgeCost c T` for every `c`. -/
theorem IsSteinerTree.exists_isDirectedSteinerFlow {G : SimpleGraph V} {Q : Finset V} {r : V}
    (hr : r ∈ Q) {T : G.Subgraph} (hT : G.IsSteinerTree (Q : Set V) T) :
    ∃ xDir y, G.IsDirectedSteinerFlow Q r xDir y ∧
      (∀ e : Sym2 V, G.undirectedOfDirected xDir e = 1 ↔ e ∈ T.edgeSet) ∧
      ∀ c : Sym2 V → ℝ, ∑ u : V, ∑ v : V, c s(u, v) * xDir u v = steinerEdgeCost c T := by
  classical
  have hrT : r ∈ T.verts := hT.subset_verts hr
  let xDir : V → V → ℝ := treeOrientInd r hrT
  let pathOf : ∀ (k : V) (hk : k ∈ Q), T.coe.Walk ⟨r, hrT⟩ ⟨k, hT.subset_verts hk⟩ :=
    fun k hk ↦ Classical.choose (hT.isTree.existsUnique_path ⟨r, hrT⟩ ⟨k, hT.subset_verts hk⟩)
  have hpathOf : ∀ k (hk : k ∈ Q), (pathOf k hk).IsPath :=
    fun k hk ↦ (Classical.choose_spec
      (hT.isTree.existsUnique_path ⟨r, hrT⟩ ⟨k, hT.subset_verts hk⟩)).1
  let y : V → V → V → ℝ := fun k u v ↦
    if hk : k ∈ Q then if k ≠ r then pathDartInd ((pathOf k hk).map T.hom) u v else 0 else 0
  have hy_val : ∀ {k} (hk : k ∈ Q) (hkr : k ≠ r) (u v : V),
      y k u v = pathDartInd ((pathOf k hk).map T.hom) u v := fun hk hkr u v ↦ by
    dsimp [y]; simp [hk, hkr]
  have hx0 : ∀ u v, ¬ G.Adj u v → xDir u v = 0 := fun u v hnadj ↦
    treeOrientInd_eq_zero fun ⟨_, _, hTadj, _⟩ ↦ hnadj (T.adj_sub hTadj)
  have hxDir_bin : ∀ u v,
      (G.Adj u v → Optimization.IsBinary (xDir u v)) ∧ (¬ G.Adj u v → xDir u v = 0) :=
    fun u v ↦ ⟨fun _ ↦ Optimization.isBinary_ite _, hx0 u v⟩
  have hy_spec : ∀ k ∈ Q, k ≠ r → ∀ u v,
      (G.Adj u v → Optimization.IsBinary (y k u v)) ∧ (¬ G.Adj u v → y k u v = 0) :=
    fun k hk hkr u v ↦ by
      rw [hy_val hk hkr]
      exact ⟨fun _ ↦ isBinary_pathDartInd _ u v, fun hn ↦ pathDartInd_eq_zero_of_not_adj _ hn⟩
  have hfc : ∀ k ∈ Q, k ≠ r → ∀ j : V,
      (∑ i : V, if G.Adj j i then y k j i else 0) -
        (∑ i : V, if G.Adj i j then y k i j else 0) =
        if j = r then 1 else if j = k then -1 else 0 := by
    intro k hk hkr j
    have hy_eq : ∀ u v, (if G.Adj u v then y k u v else 0) =
        pathDartInd ((pathOf k hk).map T.hom) u v := fun u v ↦ by
      rw [hy_val hk hkr]
      split_ifs with hadj
      · rfl
      · exact (pathDartInd_eq_zero_of_not_adj _ hadj).symm
    simp_rw [hy_eq]
    rw [pathDartInd_flow_conservation ((hpathOf k hk).map T.hom_injective) j]
    by_cases hjr : j = r <;> by_cases hjk : j = k
    · exact absurd (hjk.symm.trans hjr) hkr
    · subst hjr; simp [hkr.symm]
    · subst hjk; simp [hkr]
    · simp [hjr, hjk]
  have hy_le : ∀ k ∈ Q, k ≠ r → ∀ u v, G.Adj u v → y k u v ≤ xDir u v := by
    intro k hk hkr u v hadj
    rw [hy_val hk hkr]
    by_cases hm : (u, v) ∈ ((pathOf k hk).map T.hom).darts.map Dart.toProd
    · obtain ⟨d, hd, hfst, hsnd⟩ := mem_darts_map_toProd T.hom (pathOf k hk) hm
      have hu : u ∈ T.verts := hfst ▸ d.fst.property
      have hv : v ∈ T.verts := hsnd ▸ d.snd.property
      have hTadj : T.Adj u v := hfst ▸ hsnd ▸ d.adj
      have hdist := isPath_from_root_dist_lt_of_isTree hT.isTree (hpathOf k hk) d hd
      have hdu : d.fst = ⟨u, hu⟩ := Subtype.ext hfst
      have hdv : d.snd = ⟨v, hv⟩ := Subtype.ext hsnd
      rw [hdu, hdv] at hdist
      exact le_of_eq <| calc pathDartInd ((pathOf k hk).map T.hom) u v
          = 1 := pathDartInd_eq_one hm
        _ = xDir u v := (treeOrientInd_eq_one hu hv hTadj hdist).symm
    · rw [pathDartInd_eq_zero hm]
      exact ((hxDir_bin u v).1 hadj).nonneg
  have hflow : G.IsDirectedSteinerFlow Q r xDir y :=
    isDirectedSteinerFlow_iff.mpr
      ⟨hxDir_bin, fun u v _ ↦ treeOrientInd_anti_parallel r hrT u v, hy_spec, hfc, hy_le⟩
  have hedge : ∀ e : Sym2 V, G.undirectedOfDirected xDir e = 1 ↔ e ∈ T.edgeSet := by
    intro e
    induction e using Sym2.ind with | _ u v =>
    rw [undirectedOfDirected_mk, Subgraph.mem_edgeSet]
    constructor
    · intro hx1
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte] at hx1
        by_contra hnT
        have hxuv : xDir u v = 0 := treeOrientInd_eq_zero fun ⟨_, _, h, _⟩ ↦ hnT h
        have hxvu : xDir v u = 0 := treeOrientInd_eq_zero fun ⟨_, _, h, _⟩ ↦ hnT h.symm
        linarith
      · simp only [hadj, ↓reduceIte] at hx1; norm_num at hx1
    · intro hTuv
      have hu : u ∈ T.verts := T.edge_vert hTuv
      have hv : v ∈ T.verts := T.edge_vert hTuv.symm
      have hne := hT.isTree.dist_ne_of_adj ⟨r, hrT⟩ hTuv.coe
      simp only [T.adj_sub hTuv, ↓reduceIte]
      rcases lt_trichotomy (T.coe.dist ⟨r, hrT⟩ ⟨u, hu⟩) (T.coe.dist ⟨r, hrT⟩ ⟨v, hv⟩) with
        hlt | heq | hgt
      · have hx1 : xDir u v = 1 := treeOrientInd_eq_one hu hv hTuv hlt
        have hx2 : xDir v u = 0 :=
          treeOrientInd_eq_zero fun ⟨_, _, _, h⟩ ↦ lt_asymm hlt h
        rw [hx1, hx2, add_zero]
      · exact absurd heq hne
      · have hx1 : xDir u v = 0 :=
          treeOrientInd_eq_zero fun ⟨_, _, _, h⟩ ↦ lt_asymm hgt h
        have hx2 : xDir v u = 1 := treeOrientInd_eq_one hv hu hTuv.symm hgt
        rw [hx1, hx2, zero_add]
  refine ⟨xDir, y, hflow, hedge, fun c ↦ ?_⟩
  rw [← sum_sym2_mul_undirectedOfDirected c hx0, steinerEdgeCost_apply,
    ← Finset.sum_subset (Finset.subset_univ T.edgeFinset')]
  · exact Finset.sum_congr rfl fun e he ↦ by
      rw [(hedge e).mpr (Subgraph.mem_edgeFinset'.mp he), mul_one]
  · intro e _ heT
    have he' : e ∉ T.edgeSet := fun hm ↦ heT (Subgraph.mem_edgeFinset'.mpr hm)
    have hxbin : Optimization.IsBinary (G.undirectedOfDirected xDir e) := by
      by_cases heG : e ∈ G.edgeSet
      · exact hflow.toUndirected.x_isBinary heG
      · rw [G.undirectedOfDirected_eq_zero_of_notMem_edgeSet xDir heG]
        exact Optimization.isBinary_zero
    rw [hxbin.eq_zero_of_ne_one (mt (hedge e).mp he'), mul_zero]

/-- Soundness for undirected Steiner flows: given a Steiner tree `T` for `Q` and root `r ∈ Q`,
there exists a valid `IsUndirectedSteinerFlow` whose edge vector is the `0`–`1` indicator of
`T.edgeSet` and whose cost equals `steinerEdgeCost c T` for every `c`. -/
theorem IsSteinerTree.exists_isUndirectedSteinerFlow {G : SimpleGraph V} {Q : Finset V} {r : V}
    (hr : r ∈ Q) {T : G.Subgraph} (hT : G.IsSteinerTree (Q : Set V) T) :
    ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧
      (∀ e : Sym2 V, x e = 1 ↔ e ∈ T.edgeSet) ∧
      ∀ c : Sym2 V → ℝ, ∑ e : Sym2 V, c e * x e = steinerEdgeCost c T := by
  obtain ⟨xDir, y, hdir, hedge, hcost⟩ := hT.exists_isDirectedSteinerFlow hr
  refine ⟨G.undirectedOfDirected xDir, y, hdir.toUndirected, hedge, fun c ↦ ?_⟩
  rw [sum_sym2_mul_undirectedOfDirected c (fun u v h ↦ hdir.xDir_eq_zero h), hcost c]

/-- Completeness for undirected Steiner flows: for `r ∈ Q` and any valid `IsUndirectedSteinerFlow`,
every terminal in `Q` is reachable from `r` along `{e ∈ G.edgeSet | x e = 1}`, yielding a Steiner
tree `T` for `Q` with `T.edgeSet ⊆ {e ∈ G.edgeSet | x e = 1}`. -/
theorem IsUndirectedSteinerFlow.exists_isSteinerTree_subset {G : SimpleGraph V} {Q : Finset V}
    {r : V} (hr : r ∈ Q) {x : Sym2 V → ℝ} {y : V → V → V → ℝ}
    (hflow : G.IsUndirectedSteinerFlow Q r x y) :
    ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set V) T ∧
      T.edgeSet ⊆ {e ∈ G.edgeSet | x e = 1} := by
  classical
  let E₁ : Set (Sym2 V) := {e ∈ G.edgeSet | x e = 1}
  let H : SimpleGraph V := fromEdgeSet E₁
  have hH_le : H ≤ G := G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans (fun _ he ↦ he.1))
  have hE₁_eq : H.edgeSet = E₁ := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    exact fun e he ↦ G.not_isDiag_of_mem_edgeSet he.1
  let S : Set V := {v | H.Reachable r v}
  have hQ_sub : (Q : Set V) ⊆ S := by
    intro k hkQ
    by_cases hkr : k = r
    · subst hkr; exact Reachable.rfl
    · by_contra hkS
      let Sfin : Finset V := Finset.univ.filter (· ∈ S)
      have hrS : r ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.rfl⟩
      have hkS' : k ∉ Sfin := fun h ↦ hkS (Finset.mem_filter.mp h).2
      have hcut_zero : ∀ j ∈ Sfin, ∀ i ∉ Sfin, y k j i = 0 ∧ y k i j = 0 := by
        intro j hj i hi
        have hjS : H.Reachable r j := (Finset.mem_filter.mp hj).2
        have hiS : ¬ H.Reachable r i := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        by_cases hadj : G.Adj j i
        · have hxne1 : x s(j, i) ≠ 1 := fun hx1 ↦
            hiS (hjS.trans (Adj.reachable (by rw [← mem_edgeSet, hE₁_eq]; exact ⟨hadj, hx1⟩)))
          have hcou := hflow.coupling hkQ hkr hadj
          rw [(hflow.x_isBinary hadj).eq_zero_of_ne_one hxne1] at hcou
          have hy1 : 0 ≤ y k j i := (hflow.y_isBinary hkQ hkr hadj).nonneg
          have hy2 : 0 ≤ y k i j := (hflow.y_isBinary hkQ hkr hadj.symm).nonneg
          exact ⟨by linarith, by linarith⟩
        · exact ⟨hflow.y_eq_zero hkQ hkr hadj, hflow.y_eq_zero hkQ hkr (fun h ↦ hadj h.symm)⟩
      have hLHS : ∑ j ∈ Sfin, ((∑ i : V, y k j i) - (∑ i : V, y k i j)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hsumA : ∑ j ∈ Sfin, ∑ i : V, y k j i = ∑ j ∈ Sfin, ∑ i ∈ Sfin, y k j i :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [← Finset.sum_add_sum_compl Sfin,
              Finset.sum_eq_zero fun i hi ↦ (hcut_zero j hj i (Finset.mem_compl.mp hi)).1,
              add_zero]
        have hsumB : ∑ j ∈ Sfin, ∑ i : V, y k i j = ∑ j ∈ Sfin, ∑ i ∈ Sfin, y k i j :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [← Finset.sum_add_sum_compl Sfin,
              Finset.sum_eq_zero fun i hi ↦ (hcut_zero j hj i (Finset.mem_compl.mp hi)).2,
              add_zero]
        rw [hsumA, hsumB, Finset.sum_comm (s := Sfin) (t := Sfin) (f := fun j i ↦ y k i j),
          sub_self]
      have hRHS : ∑ j ∈ Sfin, ((∑ i : V, y k j i) - (∑ i : V, y k i j)) = 1 := by
        have heq :
            ∑ j ∈ Sfin, ((∑ i : V, y k j i) - (∑ i : V, y k i j)) =
              ∑ j ∈ Sfin, (if j = r then (1 : ℝ) else if j = k then -1 else 0) :=
          Finset.sum_congr rfl fun j _ ↦ hflow.flow_conservation_eq_sum hkQ hkr j
        rw [heq, Finset.sum_eq_single r]
        · simp
        · intro j hjS hjr
          have hjk : j ≠ k := fun h ↦ hkS' (h ▸ hjS)
          simp [hjr, hjk]
        · intro hrn; exact absurd hrS hrn
      linarith
  let C : G.Subgraph :=
    { verts := S
      Adj := fun u v ↦ u ∈ S ∧ H.Adj u v
      adj_sub := fun h ↦ hH_le h.2
      edge_vert := fun h ↦ h.1
      symm.symm := fun _ _ h ↦ ⟨h.1.trans h.2.reachable, h.2.symm⟩ }
  have hC_conn : C.Connected := by
    rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
    refine ⟨⟨r, Reachable.rfl⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    obtain ⟨p⟩ := hu
    have hwalk : ∀ {a b : V} (ha : a ∈ S) (w : H.Walk a b),
        C.coe.Reachable ⟨a, ha⟩ ⟨b, ha.trans w.reachable⟩ := by
      intro a b ha w
      induction w with
      | nil => exact Reachable.rfl
      | @cons x y z hadj q ih =>
        have hy : y ∈ S := ha.trans hadj.reachable
        exact Reachable.trans (Adj.reachable (⟨ha, hadj⟩ : C.coe.Adj ⟨x, ha⟩ ⟨y, hy⟩)) (ih hy)
    exact hwalk Reachable.rfl p
  obtain ⟨T, hTC, hT⟩ := exists_isSteinerTree_le_of_connected hC_conn hQ_sub
  refine ⟨T, hT, fun e he ↦ ?_⟩
  have heC : e ∈ C.edgeSet := Subgraph.edgeSet_mono hTC he
  induction e using Sym2.ind with | _ u v =>
  rw [Subgraph.mem_edgeSet] at heC
  change s(u, v) ∈ E₁
  rw [← hE₁_eq, mem_edgeSet]
  exact heC.2

/-- Completeness for bidirected Steiner flows: for `r ∈ Q` and any valid `IsDirectedSteinerFlow`,
there exists a Steiner tree `T` for `Q` with edges in
`{e ∈ G.edgeSet | G.undirectedOfDirected xDir e = 1}`. -/
theorem IsDirectedSteinerFlow.exists_isSteinerTree_subset {G : SimpleGraph V} {Q : Finset V}
    {r : V} (hr : r ∈ Q) {xDir : V → V → ℝ} {y : V → V → V → ℝ}
    (hflow : G.IsDirectedSteinerFlow Q r xDir y) :
    ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set V) T ∧
      T.edgeSet ⊆ {e ∈ G.edgeSet | G.undirectedOfDirected xDir e = 1} :=
  hflow.toUndirected.exists_isSteinerTree_subset hr

/-- Exact Steiner Tree Problem equivalence for undirected multi-commodity flows under nonnegative
edge costs. -/
theorem sInf_undirectedSteinerFlow_eq_sInf_steinerEdgeCost {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} (hr : r ∈ Q) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    sInf {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧ z = ∑ e : Sym2 V, c e * x e} =
      sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set V) T ∧
        z = steinerEdgeCost c T} := by
  let S_U : Set ℝ :=
    {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧ z = ∑ e : Sym2 V, c e * x e}
  let S_T : Set ℝ :=
    {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set V) T ∧ z = steinerEdgeCost c T}
  obtain ⟨T₀, hT₀⟩ := hG.exists_isSteinerTree (Q : Set V)
  have hT_ne : S_T.Nonempty := ⟨steinerEdgeCost c T₀, T₀, hT₀, rfl⟩
  have hST_sub : S_T ⊆ S_U := by
    rintro z ⟨T, hT, rfl⟩
    obtain ⟨x, y, hflow, _, hcost⟩ := hT.exists_isUndirectedSteinerFlow hr
    exact ⟨x, y, hflow, (hcost c).symm⟩
  have hU_bdd : BddBelow S_U := ⟨0, fun z ⟨x, y, hflow, hz⟩ ↦ hz ▸ Finset.sum_nonneg fun e _ ↦ by
    by_cases he : e ∈ G.edgeSet
    · exact mul_nonneg (hc e he) (hflow.x_nonneg e)
    · rw [hflow.x_eq_zero he, mul_zero]⟩
  refine le_antisymm (le_csInf hT_ne fun w hw ↦ csInf_le hU_bdd (hST_sub hw))
    (le_csInf (hT_ne.mono hST_sub) fun z ⟨x, y, hflow, hz⟩ ↦ ?_)
  obtain ⟨T, hT, hsub⟩ := hflow.exists_isSteinerTree_subset hr
  exact (csInf_le (hU_bdd.mono hST_sub) ⟨T, hT, rfl⟩).trans
    (hz ▸ steinerEdgeCost_le_sum_sym2_mul hsub hc (fun e _ ↦ hflow.x_nonneg e)
      (fun e he ↦ hflow.x_eq_zero he))

/-- Exact Steiner Tree Problem equivalence for bidirected multi-commodity flows under nonnegative
edge costs. -/
theorem sInf_directedSteinerFlow_eq_sInf_steinerEdgeCost {G : SimpleGraph V} (hG : G.Connected)
    {Q : Finset V} {r : V} (hr : r ∈ Q) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    sInf {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q r xDir y ∧
        z = ∑ u : V, ∑ v : V, c s(u, v) * xDir u v} =
      sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set V) T ∧
        z = steinerEdgeCost c T} := by
  let S_D : Set ℝ :=
    {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q r xDir y ∧
      z = ∑ u : V, ∑ v : V, c s(u, v) * xDir u v}
  let S_U : Set ℝ :=
    {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧ z = ∑ e : Sym2 V, c e * x e}
  let S_T : Set ℝ :=
    {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set V) T ∧ z = steinerEdgeCost c T}
  obtain ⟨T₀, hT₀⟩ := hG.exists_isSteinerTree (Q : Set V)
  have hT_ne : S_T.Nonempty := ⟨steinerEdgeCost c T₀, T₀, hT₀, rfl⟩
  have hTD_sub : S_T ⊆ S_D := by
    rintro z ⟨T, hT, rfl⟩
    obtain ⟨xDir, y, hflow, _, hcost⟩ := hT.exists_isDirectedSteinerFlow hr
    exact ⟨xDir, y, hflow, (hcost c).symm⟩
  have hDU_sub : S_D ⊆ S_U := by
    rintro z ⟨xDir, y, hflow, rfl⟩
    exact ⟨G.undirectedOfDirected xDir, y, hflow.toUndirected,
      (sum_sym2_mul_undirectedOfDirected c (fun u v h ↦ hflow.xDir_eq_zero h)).symm⟩
  have hU_bdd : BddBelow S_U := ⟨0, fun z ⟨x, y, hflow, hz⟩ ↦ hz ▸ Finset.sum_nonneg fun e _ ↦ by
    by_cases he : e ∈ G.edgeSet
    · exact mul_nonneg (hc e he) (hflow.x_nonneg e)
    · rw [hflow.x_eq_zero he, mul_zero]⟩
  have h_le : sInf S_U ≤ sInf S_D := le_csInf (hT_ne.mono hTD_sub) fun z hz ↦
    csInf_le hU_bdd (hDU_sub hz)
  have h_ge : sInf S_D ≤ sInf S_T := le_csInf hT_ne fun z hz ↦
    csInf_le (hU_bdd.mono hDU_sub) (hTD_sub hz)
  exact le_antisymm h_ge
    ((sInf_undirectedSteinerFlow_eq_sInf_steinerEdgeCost hG hr hc).symm ▸ h_le)

/-- Version of `SimpleGraph.sInf_undirectedSteinerFlow_eq_sInf_steinerEdgeCost` summing over
`G.edgeFinset`. -/
theorem sInf_undirectedSteinerFlow_edgeFinset_eq_sInf_steinerEdgeCost {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) {Q : Finset V} {r : V} (hr : r ∈ Q)
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeSet, 0 ≤ c e) :
    sInf {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧
        z = ∑ e ∈ G.edgeFinset, c e * x e} =
      sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set V) T ∧
        z = steinerEdgeCost c T} := by
  have hset :
      {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧ z = ∑ e ∈ G.edgeFinset, c e * x e} =
        {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q r x y ∧ z = ∑ e : Sym2 V, c e * x e} := by
    ext z
    constructor <;> rintro ⟨x, y, hflow, rfl⟩ <;> refine ⟨x, y, hflow, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ G.edgeFinset)]
      intro e _ he; rw [hflow.x_eq_zero (fun hm ↦ he (mem_edgeFinset.mpr hm)), mul_zero]
    · rw [← Finset.sum_subset (Finset.subset_univ G.edgeFinset)]
      intro e _ he; rw [hflow.x_eq_zero (fun hm ↦ he (mem_edgeFinset.mpr hm)), mul_zero]
  rw [hset]
  exact sInf_undirectedSteinerFlow_eq_sInf_steinerEdgeCost hG hr hc

end FlowEquivalence

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` ($K_3$) -/

section Witnesses

/-- Triangle edge costs on `Fin 3` ($K_3$) with `c(0, 1) = 10` and `c(0, 2) = c(1, 2) = 1`. -/
def steinerTriangleCost (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 10 else if e = s(0, 2) ∨ e = s(1, 2) then 1 else 0

lemma steinerTriangleCost_def : steinerTriangleCost = fun e : Sym2 (Fin 3) ↦
    if e = s(0, 1) then 10 else if e = s(0, 2) ∨ e = s(1, 2) then 1 else 0 := rfl

@[grind =]
lemma steinerTriangleCost_apply (e : Sym2 (Fin 3)) : steinerTriangleCost e =
    if e = s(0, 1) then 10 else if e = s(0, 2) ∨ e = s(1, 2) then 1 else 0 := rfl

/-- The direct-connection subgraph of `K_3` spanning `{0, 1}` via edge `s(0, 1)`. -/
def directTerminalSubgraph : (⊤ : SimpleGraph (Fin 3)).Subgraph :=
  (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)

lemma directTerminalSubgraph_def : directTerminalSubgraph =
    (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) := rfl

/-- The Steiner-node subgraph of `K_3` connecting `{0, 1}` via non-terminal `2`. -/
def steinerNodeSubgraph : (⊤ : SimpleGraph (Fin 3)).Subgraph :=
  (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2) ⊔
    (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)

lemma steinerNodeSubgraph_def : steinerNodeSubgraph =
    (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2) ⊔
      (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) := rfl

/-- `SimpleGraph.directTerminalSubgraph` is a Steiner tree for `{0, 1}` in `K_3`. -/
theorem isSteinerTree_directTerminalSubgraph :
    (⊤ : SimpleGraph (Fin 3)).IsSteinerTree (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
      directTerminalSubgraph :=
  ⟨IsTree.coe_subgraphOfAdj _, by simp [directTerminalSubgraph]⟩

/-- `SimpleGraph.steinerNodeSubgraph` is a Steiner tree for `{0, 1}` in `K_3`. -/
theorem isSteinerTree_steinerNodeSubgraph :
    (⊤ : SimpleGraph (Fin 3)).IsSteinerTree (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
      steinerNodeSubgraph := by
  have hverts : steinerNodeSubgraph.verts = Set.univ := by
    ext v
    simp only [steinerNodeSubgraph, Subgraph.verts_sup, subgraphOfAdj_verts,
      Set.mem_union, Set.mem_univ, iff_true]
    fin_cases v <;> simp
  have hconn : steinerNodeSubgraph.Connected :=
    Subgraph.connected_sup (Subgraph.subgraphOfAdj_connected _).preconnected
      (Subgraph.subgraphOfAdj_connected _).preconnected ⟨2, by simp⟩
  have hedges : steinerNodeSubgraph.edgeSet = {s(0, 2), s(1, 2)} := by
    ext e; simp [steinerNodeSubgraph, or_comm]
  have hinj : Function.Injective (Sym2.map (Subtype.val : steinerNodeSubgraph.verts → Fin 3)) := by
    intro e₁ e₂ h
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    simpa [Sym2.eq, Subtype.ext_iff] using h
  have hcardE : Nat.card steinerNodeSubgraph.coe.edgeSet = 2 := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hinj,
      steinerNodeSubgraph.image_coe_edgeSet_coe, hedges, Set.ncard_pair (by decide)]
  have hcardV : Nat.card steinerNodeSubgraph.verts = 3 := by
    rw [hverts, Nat.card_coe_set_eq, Set.ncard_univ]; simp
  exact ⟨isTree_iff_connected_and_card.mpr ⟨hconn.coe, by omega⟩, by simp [hverts]⟩

/-- `⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph` is not a Steiner tree ($K_3$ has a cycle). -/
theorem not_isSteinerTree_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSteinerTree (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
      (⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph) := by
  intro h
  have hcyc : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := fun ha ↦ by
    have hle := ha.ncard_edgeSet_add_one_le_card
    have he : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [← coe_edgeFinset (G := (⊤ : SimpleGraph (Fin 3))), Set.ncard_coe_finset]; decide
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle; omega
  exact hcyc (h.isAcyclic.comap Subgraph.topIso.symm.toHom Subgraph.topIso.symm.injective)

/-- The singleton subgraph at `0` is not a Steiner tree for `{0, 1}`. -/
theorem not_isSteinerTree_singleton_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSteinerTree (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
      ((⊤ : SimpleGraph (Fin 3)).singletonSubgraph 0) := fun h ↦ by
  have h1 : (1 : Fin 3) ∈ ((⊤ : SimpleGraph (Fin 3)).singletonSubgraph 0).verts :=
    h.subset_verts (by simp)
  simp at h1

/-- Exact costs of `directTerminalSubgraph` (`10`) and `steinerNodeSubgraph` (`2`). -/
theorem steinerEdgeCost_fin_three_values :
    steinerEdgeCost steinerTriangleCost directTerminalSubgraph = 10 ∧
      steinerEdgeCost steinerTriangleCost steinerNodeSubgraph = 2 := by
  have h1 : directTerminalSubgraph.edgeFinset' = {s(0, 1)} := by
    ext e; simp [directTerminalSubgraph]
  have h2 : steinerNodeSubgraph.edgeFinset' = {s(0, 2), s(1, 2)} := by
    ext e; simp [steinerNodeSubgraph, or_comm]
  exact ⟨by
      rw [steinerEdgeCost_apply, h1, Finset.sum_singleton, steinerTriangleCost_apply]; norm_num,
    by
      rw [steinerEdgeCost_apply, h2, Finset.sum_pair (by decide), steinerTriangleCost_apply,
        steinerTriangleCost_apply]; norm_num⟩

private lemma two_le_steinerEdgeCost_triangle {T : (⊤ : SimpleGraph (Fin 3)).Subgraph}
    (hT : (⊤ : SimpleGraph (Fin 3)).IsSteinerTree (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) T) :
    2 ≤ steinerEdgeCost steinerTriangleCost T := by
  have h0 : (0 : Fin 3) ∈ T.verts := hT.subset_verts (by simp)
  have h1 : (1 : Fin 3) ∈ T.verts := hT.subset_verts (by simp)
  by_cases h2 : (2 : Fin 3) ∈ T.verts
  · have hv : T.verts = Set.univ := by ext x; fin_cases x <;> simp [h0, h1, h2]
    have hcard := hT.card_edgeFinset'_add_one
    rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    have hge1 : ∀ e ∈ T.edgeFinset', (1 : ℝ) ≤ steinerTriangleCost e := fun e he ↦ by
      have heG := T.edgeSet_subset (Subgraph.mem_edgeFinset'.mp he)
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, top_adj] at heG
      fin_cases a <;> fin_cases b <;> simp_all [steinerTriangleCost_apply]
    have hsum := Finset.sum_le_sum hge1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hc2 : T.edgeFinset'.card = 2 := by omega
    rw [hc2] at hsum; simpa [steinerEdgeCost_apply] using hsum
  · have hv : T.verts = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    have hcard := hT.card_edgeFinset'_add_one
    rw [hv, Set.ncard_pair (by decide)] at hcard
    have hc1 : T.edgeFinset'.card = 1 := by omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc1
    have he_set : e ∈ T.edgeSet := Subgraph.mem_edgeFinset'.mp (he ▸ Finset.mem_singleton_self e)
    have he_eq : e = s(0, 1) := by
      induction e using Sym2.ind with | _ a b =>
      have ha : a ∈ T.verts := T.edge_vert he_set
      have hb : b ∈ T.verts := T.edge_vert he_set.symm
      rw [hv] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl (T.adj_sub he_set).ne
      · rfl
      · rw [Sym2.eq_swap]
      · exact absurd rfl (T.adj_sub he_set).ne
    rw [steinerEdgeCost_apply, he, he_eq, Finset.sum_singleton, steinerTriangleCost_apply]
    norm_num

/-- **Positive Witness on `Fin 3` ($K_3$)**: introducing the non-terminal Steiner vertex `2`
strictly beats direct connection between terminals `Q = {0, 1}` (`2 < 10`), and the infimum of
Steiner tree costs, undirected Steiner flow costs, and directed Steiner flow costs all equal `2`. -/
theorem exists_steiner_node_strictly_beats_direct_fin_three :
    let G := (⊤ : SimpleGraph (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    G.IsSteinerTree (Q : Set (Fin 3)) directTerminalSubgraph ∧
    G.IsSteinerTree (Q : Set (Fin 3)) steinerNodeSubgraph ∧
    steinerEdgeCost steinerTriangleCost steinerNodeSubgraph = 2 ∧
    steinerEdgeCost steinerTriangleCost directTerminalSubgraph = 10 ∧
    steinerEdgeCost steinerTriangleCost steinerNodeSubgraph <
      steinerEdgeCost steinerTriangleCost directTerminalSubgraph ∧
    (∃ x y, G.IsUndirectedSteinerFlow Q 0 x y ∧
      ∑ e : Sym2 (Fin 3), steinerTriangleCost e * x e = 2) ∧
    (∃ xDir y, G.IsDirectedSteinerFlow Q 0 xDir y ∧
      ∑ u : Fin 3, ∑ v : Fin 3, steinerTriangleCost s(u, v) * xDir u v = 2) ∧
    sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set (Fin 3)) T ∧
      z = steinerEdgeCost steinerTriangleCost T} = 2 ∧
    sInf {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q 0 x y ∧
      z = ∑ e : Sym2 (Fin 3), steinerTriangleCost e * x e} = 2 ∧
    sInf {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q 0 xDir y ∧
      z = ∑ u : Fin 3, ∑ v : Fin 3, steinerTriangleCost s(u, v) * xDir u v} = 2 := by
  intro G Q
  have hQ_coe : (Q : Set (Fin 3)) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by simp [Q]
  have hD : G.IsSteinerTree (Q : Set (Fin 3)) directTerminalSubgraph :=
    hQ_coe ▸ isSteinerTree_directTerminalSubgraph
  have hS : G.IsSteinerTree (Q : Set (Fin 3)) steinerNodeSubgraph :=
    hQ_coe ▸ isSteinerTree_steinerNodeSubgraph
  obtain ⟨hDcost, hScost⟩ := steinerEdgeCost_fin_three_values
  have hr0 : (0 : Fin 3) ∈ Q := by simp [Q]
  obtain ⟨xDir, yDir, hflowD, _, hcostD⟩ := hS.exists_isDirectedSteinerFlow hr0
  obtain ⟨xUnd, yUnd, hflowU, _, hcostU⟩ := hS.exists_isUndirectedSteinerFlow hr0
  have hc_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ steinerTriangleCost e := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, top_adj] at he
    fin_cases a <;> fin_cases b <;> simp_all [steinerTriangleCost_apply]
  have hsInf_T :
      sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set (Fin 3)) T ∧
        z = steinerEdgeCost steinerTriangleCost T} = 2 := by
    refine le_antisymm
      (csInf_le ⟨2, fun _ ⟨T, hT, hz⟩ ↦ hz ▸ two_le_steinerEdgeCost_triangle (hQ_coe ▸ hT)⟩
        ⟨steinerNodeSubgraph, hS, hScost.symm⟩)
      (le_csInf ⟨2, steinerNodeSubgraph, hS, hScost.symm⟩ fun _ ⟨T, hT, hz⟩ ↦
        hz ▸ two_le_steinerEdgeCost_triangle (hQ_coe ▸ hT))
  refine ⟨hD, hS, hScost, hDcost, by linarith, ⟨xUnd, yUnd, hflowU, by rw [hcostU, hScost]⟩,
    ⟨xDir, yDir, hflowD, by rw [hcostD, hScost]⟩, hsInf_T, ?_, ?_⟩
  · rw [sInf_undirectedSteinerFlow_eq_sInf_steinerEdgeCost connected_top hr0 hc_nonneg, hsInf_T]
  · rw [sInf_directedSteinerFlow_eq_sInf_steinerEdgeCost connected_top hr0 hc_nonneg, hsInf_T]

private lemma neg_two_le_steinerEdgeCost_neg_one {T : (⊤ : SimpleGraph (Fin 3)).Subgraph}
    (hT : (⊤ : SimpleGraph (Fin 3)).IsSteinerTree (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) T) :
    (-2 : ℝ) ≤ steinerEdgeCost (fun _ ↦ (-1 : ℝ)) T := by
  have hcard := hT.card_edgeFinset'_add_one
  have hvle : T.verts.ncard ≤ 3 := by
    have hnc := Set.ncard_le_ncard (Set.subset_univ T.verts) (Set.toFinite _)
    simpa using hnc
  have hEle : T.edgeFinset'.card ≤ 2 := by omega
  rw [steinerEdgeCost_apply]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
  have hcast : (T.edgeFinset'.card : ℝ) ≤ 2 := by exact_mod_cast hEle
  linarith

private lemma directedNegCostWitness_valid :
    let G := (⊤ : SimpleGraph (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    let xDir : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u < v then 1 else 0
    let y : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k u v ↦
      if k = 1 ∧ u = 0 ∧ v = 1 then 1 else 0
    G.IsDirectedSteinerFlow Q 0 xDir y ∧
      ∑ u : Fin 3, ∑ v : Fin 3, (-1 : ℝ) * xDir u v = -3 := by
  intro G Q xDir y
  refine ⟨isDirectedSteinerFlow_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v
    refine ⟨fun _ ↦ Optimization.isBinary_ite _, fun h ↦ ?_⟩
    have huv : u = v := by simpa [G, top_adj] using h
    subst huv; simp [xDir]
  · intro u v hadj
    dsimp [xDir]
    rcases lt_trichotomy u v with hlt | heq | hgt
    · simp [hlt, lt_asymm hlt]
    · exact absurd heq (G.ne_of_adj hadj)
    · simp [gt_iff_lt.mp hgt, lt_asymm hgt]
  · intro k hk hkr u v
    refine ⟨fun _ ↦ Optimization.isBinary_ite _, fun h ↦ ?_⟩
    have huv : u = v := by simpa [G, top_adj] using h
    subst huv
    dsimp [y]
    split_ifs with h1
    · exact absurd (h1.2.1.symm.trans h1.2.2) (by decide)
    · rfl
  · intro k hk hkr j
    have hk1 : k = 1 := by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hk
      exact hk.resolve_left hkr
    subst hk1; fin_cases j <;> simp [G, y, Fin.sum_univ_three]
  · intro k hk hkr u v _
    dsimp [xDir, y]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; obtain ⟨_, rfl, rfl⟩ := h1; exact h2 (by decide)
    · norm_num
    · exact le_rfl
  · simp [xDir, Fin.sum_univ_three]; norm_num

/-- **Sharpness Counterexample for Cost Nonnegativity (Undirected)**: on `K_3` (`Fin 3`,
connected) with `Q = {0, 1}`, `r = 0`, and `c ≡ -1`, every Steiner tree has cost `≥ -2`, whereas an
undirected Steiner flow setting `x = 1` on all three edges achieves cost `-3 < -2`. -/
theorem negCostUndirectedFlow_strictly_lt_sInf_steinerEdgeCost_fin_three :
    let G := (⊤ : SimpleGraph (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    let c : Sym2 (Fin 3) → ℝ := fun _ ↦ -1
    sInf {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q 0 x y ∧
        z = ∑ e : Sym2 (Fin 3), c e * x e} ≤ -3 ∧
    (-2 : ℝ) ≤ sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set (Fin 3)) T ∧
      z = steinerEdgeCost c T} ∧
    sInf {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q 0 x y ∧
        z = ∑ e : Sym2 (Fin 3), c e * x e} <
      sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set (Fin 3)) T ∧
        z = steinerEdgeCost c T} := by
  intro G Q c
  obtain ⟨hdir, hcostD⟩ := directedNegCostWitness_valid
  set xDir : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u < v then 1 else 0
  set y : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k u v ↦ if k = 1 ∧ u = 0 ∧ v = 1 then 1 else 0
  have hU : G.IsUndirectedSteinerFlow Q 0 (G.undirectedOfDirected xDir) y := hdir.toUndirected
  have hcostU : ∑ e : Sym2 (Fin 3), c e * G.undirectedOfDirected xDir e = -3 := by
    rw [sum_sym2_mul_undirectedOfDirected c (fun u v h ↦ hdir.xDir_eq_zero h)]; exact hcostD
  have hBddU : BddBelow
      {z : ℝ | ∃ x y, G.IsUndirectedSteinerFlow Q 0 x y ∧
        z = ∑ e : Sym2 (Fin 3), c e * x e} := by
    refine ⟨-(Fintype.card (Sym2 (Fin 3)) : ℝ), fun z ⟨x, y', hf, hz⟩ ↦ ?_⟩
    have hle : ∑ _e : Sym2 (Fin 3), (-1 : ℝ) ≤ ∑ e : Sym2 (Fin 3), c e * x e :=
      Finset.sum_le_sum fun e _ ↦ by have hx1 : x e ≤ 1 := hf.x_le_one e; dsimp [c]; linarith
    rw [hz]; simpa [c] using hle
  have hsInf_U := csInf_le hBddU ⟨G.undirectedOfDirected xDir, y, hU, hcostU.symm⟩
  have hQ_coe : (Q : Set (Fin 3)) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by simp [Q]
  obtain ⟨T₀, hT₀⟩ := connected_top.exists_isSteinerTree (Q : Set (Fin 3))
  have hsInf_T : (-2 : ℝ) ≤ sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set (Fin 3)) T ∧
      z = steinerEdgeCost c T} :=
    le_csInf ⟨steinerEdgeCost c T₀, T₀, hT₀, rfl⟩ fun _ ⟨T, hT, hz⟩ ↦
      hz ▸ neg_two_le_steinerEdgeCost_neg_one (hQ_coe ▸ hT)
  exact ⟨hsInf_U, hsInf_T, by linarith⟩

/-- **Sharpness Counterexample for Cost Nonnegativity (Bidirected)**: on `K_3` (`Fin 3`,
connected) with `Q = {0, 1}`, `r = 0`, and `c ≡ -1`, a bidirected Steiner flow achieves cost
`-3 < -2 ≤ sInf (Steiner tree costs)`. -/
theorem negCostDirectedFlow_strictly_lt_sInf_steinerEdgeCost_fin_three :
    let G := (⊤ : SimpleGraph (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    let c : Sym2 (Fin 3) → ℝ := fun _ ↦ -1
    sInf {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q 0 xDir y ∧
        z = ∑ u : Fin 3, ∑ v : Fin 3, c s(u, v) * xDir u v} ≤ -3 ∧
    (-2 : ℝ) ≤ sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set (Fin 3)) T ∧
      z = steinerEdgeCost c T} ∧
    sInf {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q 0 xDir y ∧
        z = ∑ u : Fin 3, ∑ v : Fin 3, c s(u, v) * xDir u v} <
      sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set (Fin 3)) T ∧
        z = steinerEdgeCost c T} := by
  intro G Q c
  obtain ⟨hdir, hcostD⟩ := directedNegCostWitness_valid
  set xDir : Fin 3 → Fin 3 → ℝ := fun u v ↦ if u < v then 1 else 0
  set y : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k u v ↦ if k = 1 ∧ u = 0 ∧ v = 1 then 1 else 0
  have hBddD : BddBelow
      {z : ℝ | ∃ xDir y, G.IsDirectedSteinerFlow Q 0 xDir y ∧
        z = ∑ u : Fin 3, ∑ v : Fin 3, c s(u, v) * xDir u v} := by
    refine ⟨-9, fun z ⟨xD, y', hf, hz⟩ ↦ ?_⟩
    have hle : ∑ _u : Fin 3, ∑ _v : Fin 3, (-1 : ℝ) ≤
        ∑ u : Fin 3, ∑ v : Fin 3, c s(u, v) * xD u v :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
        have hx1 : xD u v ≤ 1 := hf.xDir_le_one u v; dsimp [c]; linarith
    have h9 : ∑ _u : Fin 3, ∑ _v : Fin 3, (-1 : ℝ) = -9 := by norm_num
    linarith
  have hsInf_D := csInf_le hBddD ⟨xDir, y, hdir, hcostD.symm⟩
  have hQ_coe : (Q : Set (Fin 3)) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by simp [Q]
  obtain ⟨T₀, hT₀⟩ := connected_top.exists_isSteinerTree (Q : Set (Fin 3))
  have hsInf_T : (-2 : ℝ) ≤ sInf {z : ℝ | ∃ T : G.Subgraph, G.IsSteinerTree (Q : Set (Fin 3)) T ∧
      z = steinerEdgeCost c T} :=
    le_csInf ⟨steinerEdgeCost c T₀, T₀, hT₀, rfl⟩ fun _ ⟨T, hT, hz⟩ ↦
      hz ▸ neg_two_le_steinerEdgeCost_neg_one (hQ_coe ▸ hT)
  exact ⟨hsInf_D, hsInf_T, by linarith⟩

end Witnesses

end SimpleGraph

end
