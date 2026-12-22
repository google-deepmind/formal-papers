module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SimpleGraph.EssentialCycle
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Vertex 4-Splits, 4-Connected Contraction Chains, Cyclic 4-Connectivity, and Double Wheels

This module develops reusable graph-minor and higher-connectivity operations on `SimpleGraph`
under standard Lean axioms:

1. **Minimum-degree bounds from $k$-connectivity**:
   `SimpleGraph.IsVertexConnected.le_ncard_neighborSet` and
   `SimpleGraph.IsVertexConnected.le_degree` (extending
   `SimpleGraph.IsVertexConnected.le_encard_neighborSet`).
2. **Vertex 4-splits (`SimpleGraph.fourSplit`, `SimpleGraph.IsFourSplitAt`,
   `SimpleGraph.IsFourSplit`)**: symmetry, monotonicity, isomorphism functoriality, contraction
   recovery (`SimpleGraph.fourSplitContractIso`, `SimpleGraph.isMinor_fourSplit`), preservation of
   4-vertex-connectivity (`SimpleGraph.IsVertexConnected.fourSplit`), and recovery of $G$ as a
   4-split of $G / e$ (`SimpleGraph.Adj.isFourSplit_contractEdge`).
3. **Repeated 4-splits and 4-connected contraction chains (`SimpleGraph.IsRepeatedFourSplit`,
   `SimpleGraph.IsFourConnectedChain`)**: reflexivity, transitivity, inductive elimination, minor
   containment, and exact reversal duality between repeated 4-splits and 4-connected contraction
   chains.
4. **Cyclic 4-connectivity (`SimpleGraph.IsCyclicallyFourConnected`)**: isomorphism invariance and
   positive/negative benchmarks on $K_4$, $K_{3,3}$, edgeless graphs, and the cubic prism.
5. **Double wheels and $K_{3,3}+v$ (`SimpleGraph.doubleWheel`, `SimpleGraph.k33PlusV`)**:
   `doubleWheel 3 ≃g completeGraph (Fin 5)`, 4-connectivity and degrees of double wheels, and
   minor, non-planarity, $K_4$-freeness, and edge-count properties of $K_{3,3}+v$.

## Main declarations

* `SimpleGraph.IsVertexConnected.le_ncard_neighborSet`, `SimpleGraph.IsVertexConnected.le_degree`.
* `SimpleGraph.fourSplit`, `SimpleGraph.fourSplitSwapIso`, `SimpleGraph.fourSplit_mono`,
  `SimpleGraph.Iso.fourSplitIso`, `SimpleGraph.fourSplitContractIso`,
  `SimpleGraph.isMinor_fourSplit`, `SimpleGraph.IsVertexConnected.fourSplit`,
  `SimpleGraph.IsVertexConnected.fourSplit_of_ncard`, `SimpleGraph.IsFourSplitAt`,
  `SimpleGraph.IsFourSplit`, `SimpleGraph.Adj.isFourSplit_contractEdge`.
* `SimpleGraph.IsRepeatedFourSplit`, `SimpleGraph.IsRepeatedFourSplit.step_induction`,
  `SimpleGraph.IsFourConnectedChain`, `SimpleGraph.IsFourConnectedChain.isRepeatedFourSplit`,
  `SimpleGraph.IsRepeatedFourSplit.isFourConnectedChain`.
* `SimpleGraph.IsCyclicallyFourConnected`, `SimpleGraph.doubleWheel`,
  `SimpleGraph.doubleWheelThreeIso`, `SimpleGraph.isVertexConnected_four_doubleWheel`,
  `SimpleGraph.k33PlusV`, `SimpleGraph.not_isWagnerPlanar_k33PlusV`,
  `SimpleGraph.not_isTopologicallyPlanar_k33PlusV`, `SimpleGraph.cliqueFree_four_k33PlusV`,
  `SimpleGraph.ncard_edgeSet_k33PlusV`.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u

/-! ### 1. Connectivity Degree Lower Bounds -/

section ConnectivityDegree

variable {V : Type*}

/-- Every vertex in a finite `k`-vertex-connected simple graph has `ncard`-degree at least `k`. -/
theorem IsVertexConnected.le_ncard_neighborSet [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.IsVertexConnected k) (v : V) : k ≤ (G.neighborSet v).ncard := by
  have hle := h.le_encard_neighborSet v
  rw [← (Set.toFinite (G.neighborSet v)).cast_ncard_eq] at hle
  exact Nat.cast_le.mp hle

/-- Every vertex in a `Fintype` `k`-vertex-connected simple graph has degree at least `k`. -/
theorem IsVertexConnected.le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : G.IsVertexConnected k) (v : V) : k ≤ G.degree v := by
  have hle := h.le_ncard_neighborSet v
  rwa [← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree] at hle

end ConnectivityDegree

/-! ### 2. Vertex Splitting (`fourSplit`, `IsFourSplitAt`, `IsFourSplit`) -/

section VertexSplit

variable {V W U X : Type*}

/-- The vertex split of `G` at `v` along sets `A, B : Set V`, replacing `v` by two adjacent
vertices `Sum.inr false` (joined to `A \ {v}`) and `Sum.inr true` (joined to `B \ {v}`). -/
def fourSplit (G : SimpleGraph V) (v : V) (A B : Set V) :
    SimpleGraph ({x : V // x ≠ v} ⊕ Bool) where
  Adj
    | .inl x, .inl y => G.Adj x.val y.val
    | .inl x, .inr false | .inr false, .inl x => x.val ∈ A
    | .inl x, .inr true | .inr true, .inl x => x.val ∈ B
    | .inr b₁, .inr b₂ => b₁ ≠ b₂
  symm := ⟨fun u w h ↦ by
    rcases u with x | (_ | _) <;> rcases w with y | (_ | _) <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with x | (_ | _)
    · exact G.loopless.irrefl x.val h
    · exact h rfl
    · exact h rfl⟩

/-- Definitional adjacency characterization of `SimpleGraph.fourSplit`. -/
theorem fourSplit_def (G : SimpleGraph V) (v : V) (A B : Set V) (u w : {x : V // x ≠ v} ⊕ Bool) :
    (G.fourSplit v A B).Adj u w ↔
      match u, w with
      | .inl x, .inl y => G.Adj x.val y.val
      | .inl x, .inr false | .inr false, .inl x => x.val ∈ A
      | .inl x, .inr true | .inr true, .inl x => x.val ∈ B
      | .inr b₁, .inr b₂ => b₁ ≠ b₂ := Iff.rfl

@[simp, grind =] theorem fourSplit_adj_inl_inl {G : SimpleGraph V} {v : V} {A B : Set V}
    {x y : {z : V // z ≠ v}} :
    (G.fourSplit v A B).Adj (.inl x) (.inl y) ↔ G.Adj x.val y.val := Iff.rfl

@[simp, grind =] theorem fourSplit_adj_inl_inr_false {G : SimpleGraph V} {v : V} {A B : Set V}
    {x : {z : V // z ≠ v}} :
    (G.fourSplit v A B).Adj (.inl x) (.inr false) ↔ x.val ∈ A := Iff.rfl

@[simp, grind =] theorem fourSplit_adj_inr_false_inl {G : SimpleGraph V} {v : V} {A B : Set V}
    {x : {z : V // z ≠ v}} :
    (G.fourSplit v A B).Adj (.inr false) (.inl x) ↔ x.val ∈ A := Iff.rfl

@[simp, grind =] theorem fourSplit_adj_inl_inr_true {G : SimpleGraph V} {v : V} {A B : Set V}
    {x : {z : V // z ≠ v}} :
    (G.fourSplit v A B).Adj (.inl x) (.inr true) ↔ x.val ∈ B := Iff.rfl

@[simp, grind =] theorem fourSplit_adj_inr_true_inl {G : SimpleGraph V} {v : V} {A B : Set V}
    {x : {z : V // z ≠ v}} :
    (G.fourSplit v A B).Adj (.inr true) (.inl x) ↔ x.val ∈ B := Iff.rfl

@[simp, grind =] theorem fourSplit_adj_inr_inr {G : SimpleGraph V} {v : V} {A B : Set V}
    {b₁ b₂ : Bool} : (G.fourSplit v A B).Adj (.inr b₁) (.inr b₂) ↔ b₁ ≠ b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

/-- Graph isomorphism swapping the two split vertices and exchanging `A` with `B`. -/
def fourSplitSwapIso (G : SimpleGraph V) (v : V) (A B : Set V) :
    G.fourSplit v A B ≃g G.fourSplit v B A where
  toFun := Sum.map id Bool.not
  invFun := Sum.map id Bool.not
  left_inv u := by rcases u with x | (_ | _) <;> rfl
  right_inv u := by rcases u with x | (_ | _) <;> rfl
  map_rel_iff' {u w} := by rcases u with x | (_ | _) <;> rcases w with y | (_ | _) <;> simp

@[simp] theorem fourSplitSwapIso_apply (G : SimpleGraph V) (v : V) (A B : Set V)
    (u : {x : V // x ≠ v} ⊕ Bool) :
    G.fourSplitSwapIso v A B u = Sum.map id Bool.not u := by cases u <;> rfl

@[simp] theorem fourSplitSwapIso_symm_apply (G : SimpleGraph V) (v : V) (A B : Set V)
    (u : {x : V // x ≠ v} ⊕ Bool) :
    (G.fourSplitSwapIso v A B).symm u = Sum.map id Bool.not u := by cases u <;> rfl

/-- Monotonicity of `SimpleGraph.fourSplit` in the neighbor subsets `A` and `B`. -/
theorem fourSplit_mono {G : SimpleGraph V} {v : V} {A₁ B₁ A₂ B₂ : Set V}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : G.fourSplit v A₁ B₁ ≤ G.fourSplit v A₂ B₂ := by
  intro u w hadj
  rcases u with x | (_ | _) <;> rcases w with y | (_ | _) <;>
    first | exact hA hadj | exact hB hadj | exact hadj

/-- Graph isomorphism on `SimpleGraph.fourSplit` induced by an isomorphism `e : G₁ ≃g G₂`. -/
def Iso.fourSplitIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (v : V)
    (A B : Set V) : G₁.fourSplit v A B ≃g G₂.fourSplit (e v) (e '' A) (e '' B) where
  toFun := Sum.map (fun x ↦ ⟨e x.val, fun h ↦ x.property (e.injective h)⟩) id
  invFun := Sum.map (fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (by simpa using congrArg e h)⟩) id
  left_inv u := by rcases u with x | b <;> simp
  right_inv u := by rcases u with y | b <;> simp
  map_rel_iff' {u w} := by
    rcases u with x | (_ | _) <;> rcases w with y | (_ | _) <;>
      simp [e.injective.mem_set_image, e.map_rel_iff]

@[simp] theorem Iso.fourSplitIso_apply {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    (v : V) (A B : Set V) (u : {x : V // x ≠ v} ⊕ Bool) :
    e.fourSplitIso v A B u =
      Sum.map (fun x ↦ ⟨e x.val, fun h ↦ x.property (e.injective h)⟩) id u := by cases u <;> rfl

@[simp] theorem Iso.fourSplitIso_symm_apply {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (v : V) (A B : Set V) (u : {y : W // y ≠ e v} ⊕ Bool) :
    (e.fourSplitIso v A B).symm u =
      Sum.map (fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (by simpa using congrArg e h)⟩) id u := by
  cases u <;> rfl

private lemma contractProj_split_eq_inl_iff {v : V}
    {u : {x : V // x ≠ v} ⊕ Bool} {x : {z : V // z ≠ v}} :
    contractProj s(Sum.inr false, Sum.inr true) u =
      contractProj s(Sum.inr false, Sum.inr true) (.inl x) ↔ u = .inl x := by
  rw [contractProj_eq_iff]
  refine ⟨fun h ↦ h.elim id fun h2 ↦ ?_, Or.inl⟩
  rcases Sym2.eq_iff.mp h2 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp at h1

private lemma contractProj_split_eq_inr_iff {v : V}
    {u : {x : V // x ≠ v} ⊕ Bool} {b : Bool} :
    contractProj s(Sum.inr false, Sum.inr true) u =
      contractProj s(Sum.inr false, Sum.inr true) (.inr b) ↔
      u = .inr false ∨ u = .inr true := by
  rw [contractProj_eq_iff]; rcases u with x | (_ | _) <;> cases b <;> simp [Sym2.eq_swap]

/-- Contracting the split edge `s(Sum.inr false, Sum.inr true)` in `G.fourSplit v A B` recovers
`G` whenever `A ∪ B = G.neighborSet v`. -/
noncomputable def fourSplitContractIso {G : SimpleGraph V} {v : V} {A B : Set V}
    (hAB : A ∪ B = G.neighborSet v) :
    (G.fourSplit v A B).contractEdge s(.inr false, .inr true) ≃g G := by
  classical
  let e₀ : Sym2 ({x : V // x ≠ v} ⊕ Bool) := s(.inr false, .inr true)
  let col : ({x : V // x ≠ v} ⊕ Bool) → V := fun u ↦ match u with | .inl x => x.val | .inr _ => v
  have hcol : ∀ u w, (edgeSetoid e₀).r u w → col u = col w := fun u w h ↦ by
    rcases h with rfl | h
    · rfl
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  refine
    { toFun := Quotient.lift col hcol
      invFun := fun y ↦ if hy : y = v then contractProj e₀ (.inr false)
        else contractProj e₀ (.inl ⟨y, hy⟩)
      left_inv := Quotient.ind fun u ↦ by
        rcases u with ⟨x, hx⟩ | (_ | _)
        · simp only [Quotient.lift_mk, col, hx, ↓reduceDIte]; rfl
        · simp only [Quotient.lift_mk, col, ↓reduceDIte]; rfl
        · simp only [Quotient.lift_mk, col, ↓reduceDIte]
          exact contractProj_eq_iff.mpr (Or.inr rfl)
      right_inv := fun y ↦ by by_cases hy : y = v <;> simp [col, contractProj_def, hy]
      map_rel_iff' := ?_ }
  intro c₁ c₂; refine Quotient.ind₂ (fun u₁ u₂ ↦ ?_) c₁ c₂
  change G.Adj (col u₁) (col u₂) ↔
    ((G.fourSplit v A B).contractEdge e₀).Adj (contractProj e₀ u₁) (contractProj e₀ u₂)
  have hmemAB : ∀ x : {z : V // z ≠ v}, x.val ∈ A ∨ x.val ∈ B ↔ G.Adj v x.val := fun x ↦ by
    rw [← Set.mem_union, hAB, mem_neighborSet]
  have hinr_eq : ∀ b₁ b₂ : Bool, contractProj e₀ (.inr b₁) = contractProj e₀ (.inr b₂) := by
    intro b₁ b₂; cases b₁ <;> cases b₂ <;> simp [e₀, Sym2.eq_swap]
  have hinl_inr : ∀ (x : {z : V // z ≠ v}) (b : Bool), G.Adj x.val v ↔
      ((G.fourSplit v A B).contractEdge e₀).Adj (contractProj e₀ (.inl x))
        (contractProj e₀ (.inr b)) := fun x b ↦ by
    rw [contractEdge_adj_iff]
    have hne : contractProj e₀ (.inl x) ≠ contractProj e₀ (.inr b) := fun h ↦ by
      rcases contractProj_split_eq_inr_iff.mp h with h | h <;> simp at h
    refine ⟨fun hadj ↦ ?_, fun ⟨_, w₁, w₂, hadj, hw₁, hw₂⟩ ↦ ?_⟩
    · rcases (hmemAB x).mpr hadj.symm with hxA | hxB
      · exact ⟨hne, .inl x, .inr false, hxA, rfl, hinr_eq false b⟩
      · exact ⟨hne, .inl x, .inr true, hxB, rfl, hinr_eq true b⟩
    · rw [contractProj_split_eq_inl_iff.mp hw₁] at hadj
      rcases contractProj_split_eq_inr_iff.mp hw₂ with rfl | rfl <;>
        [exact ((hmemAB x).mp (Or.inl hadj)).symm; exact ((hmemAB x).mp (Or.inr hadj)).symm]
  rcases u₁ with x₁ | b₁ <;> rcases u₂ with x₂ | b₂
  · rw [contractEdge_adj_iff]
    refine ⟨fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (congrArg Subtype.val
      (Sum.inl.inj (contractProj_split_eq_inl_iff.mp h))), .inl x₁, .inl x₂, hadj, rfl, rfl⟩, ?_⟩
    rintro ⟨-, w₁, w₂, hadj, hw₁, hw₂⟩
    rwa [contractProj_split_eq_inl_iff.mp hw₁, contractProj_split_eq_inl_iff.mp hw₂] at hadj
  · exact hinl_inr x₁ b₂
  · rw [adj_comm, (G.fourSplit v A B).contractEdge e₀ |>.adj_comm]; exact hinl_inr x₂ b₁
  · simp only [col, G.loopless.irrefl v, false_iff]; exact fun hadj ↦ hadj.ne (hinr_eq b₁ b₂)

/-- Whenever `A ∪ B = G.neighborSet v`, `G` is a minor of `G.fourSplit v A B`. -/
theorem isMinor_fourSplit {G : SimpleGraph V} {v : V} {A B : Set V}
    (hAB : A ∪ B = G.neighborSet v) : IsMinor G (G.fourSplit v A B) := by
  have hadj : (G.fourSplit v A B).Adj (.inr false) (.inr true) := by simp
  exact (Iso.isMinor_congr_left (fourSplitContractIso hAB)).mp hadj.isMinor_contractEdge

private lemma encard_proj_split_le {v : V} (s : Set ({x : V // x ≠ v} ⊕ Bool)) :
    {x : V | ∃ hx : x ≠ v, Sum.inl ⟨x, hx⟩ ∈ s}.encard +
      {b : Bool | Sum.inr b ∈ s}.encard ≤ s.encard := by
  let S₁ : Set ({x : V // x ≠ v} ⊕ Bool) := Sum.inl '' {x | Sum.inl x ∈ s}
  let S₂ : Set ({x : V // x ≠ v} ⊕ Bool) := Sum.inr '' {b | Sum.inr b ∈ s}
  have hdisj : Disjoint S₁ S₂ :=
    Set.disjoint_left.mpr (by rintro _ ⟨_, -, rfl⟩ ⟨_, -, h⟩; simp at h)
  have hsub : S₁ ∪ S₂ ⊆ s := by rintro _ (⟨_, hx, rfl⟩ | ⟨_, hb, rfl⟩) <;> assumption
  have heq₁ : {x : V | ∃ hx : x ≠ v, Sum.inl ⟨x, hx⟩ ∈ s}.encard = S₁.encard := by
    have himg : {x : V | ∃ hx : x ≠ v, Sum.inl ⟨x, hx⟩ ∈ s} =
        Subtype.val '' {x : {z : V // z ≠ v} | Sum.inl x ∈ s} := by ext z; simp
    rw [himg, Subtype.val_injective.encard_image, Sum.inl_injective.encard_image]
  have heq₂ : {b : Bool | Sum.inr b ∈ s}.encard = S₂.encard :=
    (Sum.inr_injective.encard_image _).symm
  rw [heq₁, heq₂, ← Set.encard_union_eq hdisj]
  exact Set.encard_le_encard hsub

/-- Splitting a vertex `v` of a 4-vertex-connected graph `G` along sets `A, B ⊆ G.neighborSet v`
with `A ∪ B = G.neighborSet v` and `3 ≤ A.encard`, `3 ≤ B.encard` preserves 4-connectivity. -/
theorem IsVertexConnected.fourSplit {G : SimpleGraph V} {v : V} {A B : Set V}
    (hG : G.IsVertexConnected 4) (hA : A ⊆ G.neighborSet v) (hB : B ⊆ G.neighborSet v)
    (hAB : A ∪ B = G.neighborSet v) (hA3 : 3 ≤ A.encard) (hB3 : 3 ≤ B.encard) :
    (G.fourSplit v A B).IsVertexConnected 4 := by
  classical
  let H := G.fourSplit v A B
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_⟩
  · have hinj : Function.Injective (fun y : V ↦
        if hy : y = v then (Sum.inr false : {x : V // x ≠ v} ⊕ Bool) else Sum.inl ⟨y, hy⟩) := by
      intro x y hxy; by_cases hx : x = v <;> by_cases hy : y = v <;> simp_all
    exact le_trans hG.add_one_le_card (ENat.card_le_card_of_injective hinj)
  · let s₀ : Set V := {x : V | ∃ hx : x ≠ v, Sum.inl ⟨x, hx⟩ ∈ s}
    have hmem_s₀ : ∀ x : {z : V // z ≠ v}, x.val ∈ s₀ ↔ Sum.inl x ∈ s := fun ⟨x, hx⟩ ↦ by
      simp [s₀, hx]
    have hbound := encard_proj_split_le s
    by_cases hhub : Sum.inr false ∈ s ∨ Sum.inr true ∈ s
    · have hhub1 : (1 : ℕ∞) ≤ {b : Bool | Sum.inr b ∈ s}.encard := by
        rw [Order.one_le_iff_ne_zero, ne_eq, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
        intro h; exact hhub.elim (h false) (h true)
      have hs₀_fin : s₀.Finite := Set.encard_lt_top_iff.mp
        (lt_of_lt_of_le (lt_of_le_of_lt (le_self_add.trans hbound) hs) le_top)
      have hs₀_lt3 : s₀.encard < 3 := by
        have hlt4 : s₀.encard + 1 < 4 :=
          lt_of_le_of_lt (add_le_add_right hhub1 s₀.encard) (lt_of_le_of_lt hbound hs)
        rw [← hs₀_fin.cast_ncard_eq] at hlt4 ⊢; norm_cast at hlt4 ⊢; omega
      have hins_lt4 : (insert v s₀).encard < 4 := by
        have hle := Set.encard_insert_le s₀ v
        rw [← hs₀_fin.cast_ncard_eq] at hs₀_lt3 hle
        refine lt_of_le_of_lt hle ?_; norm_cast at hs₀_lt3 ⊢; omega
      have hG_pre := (isVertexConnected_iff.mp hG).2 hins_lt4
      have hreach_inl : ∀ (x y : {z : V // z ≠ v}) (hx : Sum.inl x ∉ s) (hy : Sum.inl y ∉ s),
          (H.induce sᶜ).Reachable ⟨.inl x, hx⟩ ⟨.inl y, hy⟩ := fun x y hx hy ↦ by
        let f : G.induce (insert v s₀)ᶜ →g H.induce sᶜ :=
          { toFun := fun z ↦ ⟨.inl ⟨z.val, fun hv ↦ z.property (Or.inl hv)⟩,
              (hmem_s₀ ⟨z.val, _⟩).not.mp fun hz ↦ z.property (Or.inr hz)⟩
            map_rel' := id }
        exact Reachable.map f (hG_pre ⟨x.val, by simp [x.property, (hmem_s₀ x).not.mpr hx]⟩
          ⟨y.val, by simp [y.property, (hmem_s₀ y).not.mpr hy]⟩)
      have hex_inl : ∀ (u : {z : V // z ≠ v} ⊕ Bool) (hu : u ∈ sᶜ),
          ∃ (x : {z : V // z ≠ v}) (hx : Sum.inl x ∈ sᶜ),
            (H.induce sᶜ).Reachable ⟨u, hu⟩ ⟨.inl x, hx⟩ := fun u hu ↦ by
        rcases u with x | (_ | _)
        · exact ⟨x, hu, Reachable.refl _⟩
        · obtain ⟨a, haA, has₀⟩ := Set.not_subset.mp fun hsub ↦
            not_lt_of_ge hA3 (lt_of_le_of_lt (Set.encard_le_encard hsub) hs₀_lt3)
          have hav : a ≠ v := (G.ne_of_adj (hA haA)).symm
          exact ⟨⟨a, hav⟩, (hmem_s₀ ⟨a, hav⟩).not.mp has₀,
            Adj.reachable (show H.Adj (.inr false) (.inl ⟨a, hav⟩) from haA)⟩
        · obtain ⟨b, hbB, hbs₀⟩ := Set.not_subset.mp fun hsub ↦
            not_lt_of_ge hB3 (lt_of_le_of_lt (Set.encard_le_encard hsub) hs₀_lt3)
          have hbv : b ≠ v := (G.ne_of_adj (hB hbB)).symm
          exact ⟨⟨b, hbv⟩, (hmem_s₀ ⟨b, hbv⟩).not.mp hbs₀,
            Adj.reachable (show H.Adj (.inr true) (.inl ⟨b, hbv⟩) from hbB)⟩
      obtain ⟨x₁, hx₁, hr₁⟩ := hex_inl u₁ hu₁
      obtain ⟨x₂, hx₂, hr₂⟩ := hex_inl u₂ hu₂
      exact hr₁.trans ((hreach_inl x₁ x₂ hx₁ hx₂).trans hr₂.symm)
    · push Not at hhub
      obtain ⟨hf_not, ht_not⟩ := hhub
      have hG_pre := (isVertexConnected_iff.mp hG).2
        (lt_of_le_of_lt (le_self_add.trans hbound) hs)
      have hv_not : v ∈ (s₀ᶜ : Set V) := fun ⟨hv, _⟩ ↦ hv rfl
      let liftV : (s₀ᶜ : Set V) → (sᶜ : Set ({x : V // x ≠ v} ⊕ Bool)) := fun z ↦
        if hz : z.val = v then ⟨.inr false, hf_not⟩
        else ⟨.inl ⟨z.val, hz⟩, (hmem_s₀ ⟨z.val, hz⟩).not.mp z.property⟩
      have hlift_v : ∀ z : (s₀ᶜ : Set V), z.val = v → liftV z = ⟨.inr false, hf_not⟩ :=
        fun z hz ↦ by dsimp only [liftV]; split_ifs; rfl
      have hlift_ne : ∀ (z : (s₀ᶜ : Set V)) (hz : z.val ≠ v),
          liftV z = ⟨.inl ⟨z.val, hz⟩, (hmem_s₀ ⟨z.val, hz⟩).not.mp z.property⟩ := fun z hz ↦ by
        dsimp only [liftV]; split_ifs with h <;> [exact (hz h).elim; rfl]
      have hhub_adj : (H.induce sᶜ).Adj ⟨.inr false, hf_not⟩ ⟨.inr true, ht_not⟩ := by
        simp [H]
      have hstep_v : ∀ (y : {z : V // z ≠ v}) (hy : Sum.inl y ∈ sᶜ),
          G.Adj v y.val → (H.induce sᶜ).Reachable ⟨.inr false, hf_not⟩ ⟨.inl y, hy⟩ := by
        intro y hy hadj
        rcases (hAB.symm ▸ hadj : y.val ∈ A ∪ B) with hyA | hyB
        · exact Adj.reachable (show H.Adj (.inr false) (.inl y) from hyA)
        · exact hhub_adj.reachable.trans
            (Adj.reachable (show H.Adj (.inr true) (.inl y) from hyB))
      have hlift_reach : ∀ z₁ z₂ : (s₀ᶜ : Set V), (G.induce s₀ᶜ).Reachable z₁ z₂ →
          (H.induce sᶜ).Reachable (liftV z₁) (liftV z₂) := by
        rintro z₁ z₂ ⟨p⟩; induction p with
        | nil => exact Reachable.refl _
        | @cons w₁ w₂ _ hadj _ ih =>
          refine (?_ : (H.induce sᶜ).Reachable _ _).trans ih
          change G.Adj w₁.val w₂.val at hadj
          by_cases h1 : w₁.val = v <;> by_cases h2 : w₂.val = v
          · rw [h1, h2] at hadj; exact (G.loopless.irrefl v hadj).elim
          · rw [hlift_v w₁ h1, hlift_ne w₂ h2]; rw [h1] at hadj
            exact hstep_v ⟨w₂.val, h2⟩ ((hmem_s₀ ⟨w₂.val, h2⟩).not.mp w₂.property) hadj
          · rw [hlift_ne w₁ h1, hlift_v w₂ h2]; rw [h2] at hadj
            exact (hstep_v ⟨w₁.val, h1⟩ ((hmem_s₀ ⟨w₁.val, h1⟩).not.mp w₁.property) hadj.symm).symm
          · rw [hlift_ne w₁ h1, hlift_ne w₂ h2]
            exact Adj.reachable (show H.Adj (.inl ⟨w₁.val, h1⟩) (.inl ⟨w₂.val, h2⟩) from hadj)
      have hto_lift : ∀ (u : {z : V // z ≠ v} ⊕ Bool) (hu : u ∈ sᶜ),
          ∃ z : (s₀ᶜ : Set V), (H.induce sᶜ).Reachable ⟨u, hu⟩ (liftV z) := fun u hu ↦ by
        rcases u with x | (_ | _)
        · exact ⟨⟨x.val, (hmem_s₀ x).not.mpr hu⟩, by rw [hlift_ne _ x.property]⟩
        · exact ⟨⟨v, hv_not⟩, by rw [hlift_v _ rfl]⟩
        · exact ⟨⟨v, hv_not⟩, by rw [hlift_v _ rfl]; exact hhub_adj.symm.reachable⟩
      obtain ⟨z₁, hz₁⟩ := hto_lift u₁ hu₁
      obtain ⟨z₂, hz₂⟩ := hto_lift u₂ hu₂
      exact hz₁.trans ((hlift_reach z₁ z₂ (hG_pre z₁ z₂)).trans hz₂.symm)

/-- Finite-graph specialization of `SimpleGraph.IsVertexConnected.fourSplit` phrased with
`Set.ncard` lower bounds `3 ≤ A.ncard` and `3 ≤ B.ncard`. -/
theorem IsVertexConnected.fourSplit_of_ncard [Finite V] {G : SimpleGraph V} {v : V} {A B : Set V}
    (hG : G.IsVertexConnected 4) (hA : A ⊆ G.neighborSet v) (hB : B ⊆ G.neighborSet v)
    (hAB : A ∪ B = G.neighborSet v) (hA3 : 3 ≤ A.ncard) (hB3 : 3 ≤ B.ncard) :
    (G.fourSplit v A B).IsVertexConnected 4 :=
  hG.fourSplit hA hB hAB
    ((Set.toFinite A).cast_ncard_eq ▸ Nat.cast_le.mpr hA3)
    ((Set.toFinite B).cast_ncard_eq ▸ Nat.cast_le.mpr hB3)

/-- `G'` is a 4-split of `G` at vertex `v` if `G'` is isomorphic to `G.fourSplit v A B` for sets
`A, B ⊆ G.neighborSet v` covering `G.neighborSet v` with `3 ≤ A.ncard` and `3 ≤ B.ncard`. -/
def IsFourSplitAt (G : SimpleGraph V) (v : V) (G' : SimpleGraph W) : Prop :=
  ∃ A B : Set V, A ⊆ G.neighborSet v ∧ B ⊆ G.neighborSet v ∧ A ∪ B = G.neighborSet v ∧
    3 ≤ A.ncard ∧ 3 ≤ B.ncard ∧ Nonempty (G' ≃g G.fourSplit v A B)

/-- Definitional characterization of `SimpleGraph.IsFourSplitAt`. -/
theorem isFourSplitAt_def (G : SimpleGraph V) (v : V) (G' : SimpleGraph W) :
    G.IsFourSplitAt v G' ↔
      ∃ A B : Set V, A ⊆ G.neighborSet v ∧ B ⊆ G.neighborSet v ∧ A ∪ B = G.neighborSet v ∧
        3 ≤ A.ncard ∧ 3 ≤ B.ncard ∧ Nonempty (G' ≃g G.fourSplit v A B) := Iff.rfl

@[simp, grind =] theorem isFourSplitAt_iff {G : SimpleGraph V} {v : V} {G' : SimpleGraph W} :
    G.IsFourSplitAt v G' ↔
      ∃ A B : Set V, A ⊆ G.neighborSet v ∧ B ⊆ G.neighborSet v ∧ A ∪ B = G.neighborSet v ∧
        3 ≤ A.ncard ∧ 3 ≤ B.ncard ∧ Nonempty (G' ≃g G.fourSplit v A B) := Iff.rfl

/-- `G'` is a 4-split of `G` if it is a 4-split of `G` at some vertex `v : V`. -/
def IsFourSplit (G : SimpleGraph V) (G' : SimpleGraph W) : Prop :=
  ∃ v : V, G.IsFourSplitAt v G'

/-- Definitional characterization of `SimpleGraph.IsFourSplit`. -/
theorem isFourSplit_def (G : SimpleGraph V) (G' : SimpleGraph W) :
    G.IsFourSplit G' ↔ ∃ v : V, G.IsFourSplitAt v G' := Iff.rfl

@[simp, grind =] theorem isFourSplit_iff {G : SimpleGraph V} {G' : SimpleGraph W} :
    G.IsFourSplit G' ↔ ∃ v : V, G.IsFourSplitAt v G' := Iff.rfl

/-- Every 4-split at a specific vertex `v` is a 4-split. -/
theorem IsFourSplitAt.isFourSplit {G : SimpleGraph V} {v : V} {G' : SimpleGraph W}
    (h : G.IsFourSplitAt v G') : G.IsFourSplit G' := ⟨v, h⟩

/-- If `G'` is a 4-split of `G` at `v`, then `G` is a minor of `G'`. -/
theorem IsFourSplitAt.isMinor {G : SimpleGraph V} {v : V} {G' : SimpleGraph W}
    (h : G.IsFourSplitAt v G') : IsMinor G G' :=
  let ⟨_, _, _, _, hAB, _, _, ⟨e⟩⟩ := h
  (Iso.isMinor_congr_right e).mpr (isMinor_fourSplit hAB)

/-- If `G'` is a 4-split of `G`, then `G` is a minor of `G'`. -/
theorem IsFourSplit.isMinor {G : SimpleGraph V} {G' : SimpleGraph W}
    (h : G.IsFourSplit G') : IsMinor G G' := let ⟨_, hv⟩ := h; hv.isMinor

/-- Any 4-split at `v` of a finite 4-vertex-connected graph is 4-vertex-connected. -/
theorem IsFourSplitAt.isVertexConnected_four [Finite V] {G : SimpleGraph V} {v : V}
    {G' : SimpleGraph W} (hG : G.IsVertexConnected 4) (h : G.IsFourSplitAt v G') :
    G'.IsVertexConnected 4 :=
  let ⟨_, _, hA, hB, hAB, hA3, hB3, ⟨e⟩⟩ := h
  e.isVertexConnected_iff.mp (hG.fourSplit_of_ncard hA hB hAB hA3 hB3)

/-- Any 4-split of a finite 4-vertex-connected graph is 4-vertex-connected. -/
theorem IsFourSplit.isVertexConnected_four [Finite V] {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : G.IsVertexConnected 4) (h : G.IsFourSplit G') : G'.IsVertexConnected 4 :=
  let ⟨_, hv⟩ := h; hv.isVertexConnected_four hG

private lemma isFourSplitAt_map_iso {G₁ : SimpleGraph V} {G₂ : SimpleGraph U}
    {G₁' : SimpleGraph W} {G₂' : SimpleGraph X}
    (e : G₁ ≃g G₂) (e' : G₁' ≃g G₂') (v : V) (h : G₁.IsFourSplitAt v G₁') :
    G₂.IsFourSplitAt (e v) G₂' := by
  obtain ⟨A, B, hA, hB, hAB, hA3, hB3, ⟨iso⟩⟩ := h
  have hN : e '' G₁.neighborSet v = G₂.neighborSet (e v) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact e.map_rel_iff.mpr hx
    · intro hy; exact ⟨e.symm y, by simpa using e.symm.map_rel_iff.mpr hy, e.apply_symm_apply y⟩
  refine ⟨e '' A, e '' B, hN ▸ Set.image_mono hA, hN ▸ Set.image_mono hB, ?_, ?_, ?_,
    ⟨e'.symm.trans (iso.trans (e.fourSplitIso v A B))⟩⟩
  · rw [← Set.image_union, hAB, hN]
  · rwa [Set.ncard_image_of_injective A e.injective]
  · rwa [Set.ncard_image_of_injective B e.injective]

/-- Isomorphism invariance of `SimpleGraph.IsFourSplitAt`. -/
theorem Iso.isFourSplitAt_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph U}
    {G₁' : SimpleGraph W} {G₂' : SimpleGraph X}
    (e : G₁ ≃g G₂) (e' : G₁' ≃g G₂') (v : V) :
    G₁.IsFourSplitAt v G₁' ↔ G₂.IsFourSplitAt (e v) G₂' :=
  ⟨isFourSplitAt_map_iso e e' v, fun h ↦ by
    have h' := isFourSplitAt_map_iso e.symm e'.symm (e v) h; rwa [e.symm_apply_apply] at h'⟩

/-- Isomorphism invariance of `SimpleGraph.IsFourSplit`. -/
theorem Iso.isFourSplit_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph U}
    {G₁' : SimpleGraph W} {G₂' : SimpleGraph X} (e : G₁ ≃g G₂) (e' : G₁' ≃g G₂') :
    G₁.IsFourSplit G₁' ↔ G₂.IsFourSplit G₂' :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨e v, (Iso.isFourSplitAt_iff e e' v).mp hv⟩, fun ⟨u, hu⟩ ↦
    ⟨e.symm u, (Iso.isFourSplitAt_iff e e' (e.symm u)).mpr (by rwa [e.apply_symm_apply])⟩⟩

/-- If `a` and `b` are adjacent in a simple graph `G` and both neighbor sets have `Set.ncard` at
least `4`, then `G` is a 4-split of the contracted graph `G.contractEdge s(a, b)`. -/
theorem Adj.isFourSplit_contractEdge {G : SimpleGraph V} {a b : V}
    (hadj : G.Adj a b) (ha : 4 ≤ (G.neighborSet a).ncard) (hb : 4 ≤ (G.neighborSet b).ncard) :
    (G.contractEdge s(a, b)).IsFourSplit G := by
  classical
  let e : Sym2 V := s(a, b)
  let v₀ := contractProj e a
  have hab : a ≠ b := hadj.ne
  have hpb : contractProj e b = v₀ := contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hp_eq_v₀ : ∀ x : V, contractProj e x = v₀ ↔ x = a ∨ x = b := fun x ↦ by
    change contractProj e x = contractProj e a ↔ _; rw [contractProj_eq_iff]
    refine ⟨fun h ↦ h.elim Or.inl fun h2 ↦ ?_, ?_⟩
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr Sym2.eq_swap
  have hp_inj : Set.InjOn (contractProj e) {x : V | x ≠ a ∧ x ≠ b} := fun x hx y _ hxy ↦ by
    rcases contractProj_eq_iff.mp hxy with rfl | h
    · rfl
    · rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        [exact (hx.1 rfl).elim; exact (hx.2 rfl).elim]
  let A₀ : Set V := G.neighborSet a \ {b}
  let B₀ : Set V := G.neighborSet b \ {a}
  have hA₀_sub : A₀ ⊆ {x : V | x ≠ a ∧ x ≠ b} := fun _ ⟨hx, hxb⟩ ↦ ⟨(G.ne_of_adj hx).symm, hxb⟩
  have hB₀_sub : B₀ ⊆ {x : V | x ≠ a ∧ x ≠ b} := fun _ ⟨hx, hxa⟩ ↦ ⟨hxa, (G.ne_of_adj hx).symm⟩
  have hsubA : contractProj e '' A₀ ⊆ (G.contractEdge e).neighborSet v₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact contractEdge_adj_iff.mpr
      ⟨fun h ↦ ((hp_eq_v₀ x).mp h.symm).elim (hA₀_sub hx).1 (hA₀_sub hx).2, a, x, hx.1, rfl, rfl⟩
  have hsubB : contractProj e '' B₀ ⊆ (G.contractEdge e).neighborSet v₀ := by
    rintro _ ⟨x, hx, rfl⟩
    exact contractEdge_adj_iff.mpr
      ⟨fun h ↦ ((hp_eq_v₀ x).mp h.symm).elim (hB₀_sub hx).1 (hB₀_sub hx).2, b, x, hx.1, hpb, rfl⟩
  refine ⟨v₀, contractProj e '' A₀, contractProj e '' B₀, hsubA, hsubB, ?_, ?_, ?_, ⟨?_⟩⟩
  · refine Set.Subset.antisymm (Set.union_subset hsubA hsubB) fun c hc ↦ ?_
    obtain ⟨hne, u, w, huw, hpu, hpw⟩ := contractEdge_adj_iff.mp hc
    have hw_not : w ≠ a ∧ w ≠ b :=
      ⟨fun hwa ↦ hne (hpw ▸ hwa ▸ rfl), fun hwb ↦ hne (hpw ▸ hwb ▸ hpb.symm)⟩
    rcases (hp_eq_v₀ u).mp hpu with rfl | rfl
    · exact Or.inl ⟨w, ⟨huw, hw_not.2⟩, hpw⟩
    · exact Or.inr ⟨w, ⟨huw, hw_not.1⟩, hpw⟩
  · rw [(hp_inj.mono hA₀_sub).ncard_image,
      Set.ncard_sdiff_singleton_of_mem (show b ∈ G.neighborSet a from hadj)]
    omega
  · rw [(hp_inj.mono hB₀_sub).ncard_image,
      Set.ncard_sdiff_singleton_of_mem (show a ∈ G.neighborSet b from hadj.symm)]
    omega
  · let toSplit : V → {c : Quotient (edgeSetoid e) // c ≠ v₀} ⊕ Bool := fun x ↦
      if hxa : x = a then .inr false
      else if hxb : x = b then .inr true
      else .inl ⟨contractProj e x, fun h ↦ ((hp_eq_v₀ x).mp h).elim hxa hxb⟩
    let fromSplit : ({c : Quotient (edgeSetoid e) // c ≠ v₀} ⊕ Bool) → V := fun u ↦
      match u with
      | .inr false => a
      | .inr true => b
      | .inl c => Classical.choose (Quotient.exists_rep c.val)
    have hfrom_inl : ∀ c : {c : Quotient (edgeSetoid e) // c ≠ v₀},
        contractProj e (fromSplit (.inl c)) = c.val :=
      fun c ↦ Classical.choose_spec (Quotient.exists_rep c.val)
    have hmem_img : ∀ {S : Set V} (hS : S ⊆ {z : V | z ≠ a ∧ z ≠ b}) (z : V)
        (_ : z ≠ a ∧ z ≠ b), contractProj e z ∈ contractProj e '' S ↔ z ∈ S :=
      fun hS z hz ↦ ⟨fun ⟨w, hw, hpw⟩ ↦ hp_inj (hS hw) hz hpw ▸ hw, fun hzS ↦ ⟨z, hzS, rfl⟩⟩
    refine
      { toFun := toSplit
        invFun := fromSplit
        left_inv := fun x ↦ by
          dsimp only [toSplit]; split_ifs with hxa hxb
          · exact hxa.symm
          · exact hxb.symm
          · have hx_ne : contractProj e x ≠ v₀ := fun h ↦ ((hp_eq_v₀ x).mp h).elim hxa hxb
            have hrep := hfrom_inl ⟨contractProj e x, hx_ne⟩
            refine hp_inj ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨hxa, hxb⟩ hrep
            · rw [h] at hrep; exact hx_ne hrep.symm
            · rw [h, hpb] at hrep; exact hx_ne hrep.symm
        right_inv := fun u ↦ by
          rcases u with c | (_ | _)
          · have hrep := hfrom_inl c
            have hza : fromSplit (.inl c) ≠ a := fun h ↦ c.property (by rw [← hrep, h])
            have hzb : fromSplit (.inl c) ≠ b := fun h ↦ c.property (by rw [← hrep, h, hpb])
            simp only [toSplit, hza, hzb, ↓reduceDIte]
            exact congrArg Sum.inl (Subtype.ext hrep)
          · simp [toSplit, fromSplit]
          · simp [toSplit, fromSplit, hab.symm]
        map_rel_iff' := fun {x y} ↦ ?_ }
    change ((G.contractEdge e).fourSplit v₀ (contractProj e '' A₀) (contractProj e '' B₀)).Adj
      (toSplit x) (toSplit y) ↔ G.Adj x y
    have hto_a : toSplit a = .inr false := by simp [toSplit]
    have hto_b : toSplit b = .inr true := by simp [toSplit, hab.symm]
    have hto_ne : ∀ (z : V) (hza : z ≠ a) (hzb : z ≠ b),
        toSplit z = .inl ⟨contractProj e z, fun h ↦ ((hp_eq_v₀ z).mp h).elim hza hzb⟩ :=
      fun z hza hzb ↦ by simp [toSplit, hza, hzb]
    by_cases hxa : x = a
    · by_cases hya : y = a
      · rw [hxa, hya, hto_a]; simp
      · by_cases hyb : y = b
        · rw [hxa, hyb, hto_a, hto_b]; simp [hadj]
        · rw [hxa, hto_a, hto_ne y hya hyb, fourSplit_adj_inr_false_inl,
            hmem_img hA₀_sub y ⟨hya, hyb⟩]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hyb⟩⟩
    · by_cases hxb : x = b
      · by_cases hya : y = a
        · rw [hxb, hya, hto_b, hto_a]; simp [hadj.symm]
        · by_cases hyb : y = b
          · rw [hxb, hyb, hto_b]; simp
          · rw [hxb, hto_b, hto_ne y hya hyb, fourSplit_adj_inr_true_inl,
              hmem_img hB₀_sub y ⟨hya, hyb⟩]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hya⟩⟩
      · by_cases hya : y = a
        · rw [hya, hto_ne x hxa hxb, hto_a, fourSplit_adj_inl_inr_false,
            hmem_img hA₀_sub x ⟨hxa, hxb⟩]
          exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, hxb⟩⟩
        · by_cases hyb : y = b
          · rw [hyb, hto_ne x hxa hxb, hto_b, fourSplit_adj_inl_inr_true,
              hmem_img hB₀_sub x ⟨hxa, hxb⟩]
            exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, hxa⟩⟩
          · rw [hto_ne x hxa hxb, hto_ne y hya hyb, fourSplit_adj_inl_inl, contractEdge_adj_iff]
            refine ⟨fun ⟨_, u, w, huw, hpu, hpw⟩ ↦ ?_, fun hxy ↦
              ⟨fun hpxy ↦ G.ne_of_adj hxy (hp_inj ⟨hxa, hxb⟩ ⟨hya, hyb⟩ hpxy),
                x, y, hxy, rfl, rfl⟩⟩
            have hux : u = x := (contractProj_eq_iff.mp hpu).elim id fun h ↦
              (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ (hxb h2).elim)
                (fun ⟨_, h2⟩ ↦ (hxa h2).elim)
            have hwy : w = y := (contractProj_eq_iff.mp hpw).elim id fun h ↦
              (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ (hyb h2).elim)
                (fun ⟨_, h2⟩ ↦ (hya h2).elim)
            exact hux ▸ hwy ▸ huw

end VertexSplit

/-! ### 3. Repeated 4-Splits & 4-Connected Contraction Chains -/

section Chains

/-- `G` is obtained from `H` by a finite sequence of 4-splits
(`SimpleGraph.IsRepeatedFourSplit`). -/
def IsRepeatedFourSplit {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) : Prop :=
  ∃ (t : ℕ) (n : Fin (t + 1) → ℕ) (F : ∀ i : Fin (t + 1), SimpleGraph (Fin (n i))),
    Nonempty (H ≃g F 0) ∧ Nonempty (G ≃g F (Fin.last t)) ∧
    ∀ i : Fin t, (F i.castSucc).IsFourSplit (F i.succ)

/-- Definitional characterization of `SimpleGraph.IsRepeatedFourSplit`. -/
theorem isRepeatedFourSplit_def {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V) :
    H.IsRepeatedFourSplit G ↔
      ∃ (t : ℕ) (n : Fin (t + 1) → ℕ) (F : ∀ i : Fin (t + 1), SimpleGraph (Fin (n i))),
        Nonempty (H ≃g F 0) ∧ Nonempty (G ≃g F (Fin.last t)) ∧
        ∀ i : Fin t, (F i.castSucc).IsFourSplit (F i.succ) := Iff.rfl

@[simp, grind =] theorem isRepeatedFourSplit_iff {U V : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} : H.IsRepeatedFourSplit G ↔
      ∃ (t : ℕ) (n : Fin (t + 1) → ℕ) (F : ∀ i : Fin (t + 1), SimpleGraph (Fin (n i))),
        Nonempty (H ≃g F 0) ∧ Nonempty (G ≃g F (Fin.last t)) ∧
        ∀ i : Fin t, (F i.castSucc).IsFourSplit (F i.succ) := Iff.rfl

private def isoComapEquiv {α β : Type*} (G : SimpleGraph α) (e : α ≃ β) :
    G ≃g G.comap e.symm where
  toEquiv := e
  map_rel_iff' := by simp

private def finEqIso {m : ℕ} {n : Fin m → ℕ} (F : ∀ i : Fin m, SimpleGraph (Fin (n i)))
    {i j : Fin m} (h : i = j) : F i ≃g F j := h ▸ Iso.refl

/-- Every finite simple graph is a 0-step repeated 4-split of itself. -/
theorem IsRepeatedFourSplit.refl {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsRepeatedFourSplit G := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  exact ⟨0, fun _ ↦ m, fun _ ↦ G.comap e.symm, ⟨isoComapEquiv G e⟩, ⟨isoComapEquiv G e⟩,
    fun i ↦ i.elim0⟩

/-- Every single 4-split between finite graphs is a 1-step repeated 4-split. -/
theorem IsRepeatedFourSplit.of_isFourSplit {U V : Type*} [Finite U] [Finite V]
    {H : SimpleGraph U} {G : SimpleGraph V} (h : H.IsFourSplit G) :
    H.IsRepeatedFourSplit G := by
  obtain ⟨m₀, ⟨e₀⟩⟩ := Finite.exists_equiv_fin U
  obtain ⟨m₁, ⟨e₁⟩⟩ := Finite.exists_equiv_fin V
  let n : Fin 2 → ℕ := Fin.cases m₀ (fun _ ↦ m₁)
  let F : ∀ i : Fin 2, SimpleGraph (Fin (n i)) :=
    Fin.cases (H.comap e₀.symm) (fun _ ↦ G.comap e₁.symm)
  refine ⟨1, n, F, ⟨isoComapEquiv H e₀⟩,
    ⟨(isoComapEquiv G e₁).trans (finEqIso F (Fin.succ_last 0))⟩, fun i ↦ ?_⟩
  rcases Subsingleton.elim i 0 with rfl
  exact (Iso.isFourSplit_iff (isoComapEquiv H e₀) (isoComapEquiv G e₁)).mp h

/-- Isomorphism invariance of `SimpleGraph.IsRepeatedFourSplit`. -/
theorem Iso.isRepeatedFourSplit_congr {U V W X : Type*} {H₁ : SimpleGraph U} {H₂ : SimpleGraph V}
    {G₁ : SimpleGraph W} {G₂ : SimpleGraph X} (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) :
    H₁.IsRepeatedFourSplit G₁ ↔ H₂.IsRepeatedFourSplit G₂ :=
  ⟨fun ⟨t, n, F, ⟨iH⟩, ⟨iG⟩, hs⟩ ↦ ⟨t, n, F, ⟨eH.symm.trans iH⟩, ⟨eG.symm.trans iG⟩, hs⟩,
    fun ⟨t, n, F, ⟨iH⟩, ⟨iG⟩, hs⟩ ↦ ⟨t, n, F, ⟨eH.trans iH⟩, ⟨eG.trans iG⟩, hs⟩⟩

private lemma isRepeatedFourSplit_cons {V W : Type*} {m₀ : ℕ} {G₀ : SimpleGraph (Fin m₀)}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h0 : G₀.IsFourSplit G) (h : G.IsRepeatedFourSplit H) : G₀.IsRepeatedFourSplit H := by
  obtain ⟨t, n, F, ⟨eG⟩, ⟨eH⟩, hstep⟩ := h
  let n' : Fin (t + 2) → ℕ := Fin.cases m₀ n
  let F' : ∀ i : Fin (t + 2), SimpleGraph (Fin (n' i)) := Fin.cases G₀ F
  exact ⟨t + 1, n', F', ⟨Iso.refl⟩, ⟨eH.trans (finEqIso F' (Fin.succ_last t))⟩, fun i ↦
    Fin.cases ((Iso.isFourSplit_iff (Iso.refl : G₀ ≃g G₀) eG).mp h0) hstep i⟩

/-- Transitivity of `SimpleGraph.IsRepeatedFourSplit`. -/
theorem IsRepeatedFourSplit.trans {U V W : Type*} {F₁ : SimpleGraph U} {F₂ : SimpleGraph V}
    {F₃ : SimpleGraph W} (h₁ : F₁.IsRepeatedFourSplit F₂) (h₂ : F₂.IsRepeatedFourSplit F₃) :
    F₁.IsRepeatedFourSplit F₃ := by
  obtain ⟨t₁, n₁, G₁, ⟨e₁⟩, ⟨e₂⟩, hstep₁⟩ := h₁
  have hchain : ∀ (t : ℕ) (n : Fin (t + 1) → ℕ) (G : ∀ i : Fin (t + 1), SimpleGraph (Fin (n i))),
      (∀ i : Fin t, (G i.castSucc).IsFourSplit (G i.succ)) →
      (G (Fin.last t)).IsRepeatedFourSplit F₃ → (G 0).IsRepeatedFourSplit F₃ := by
    intro t; induction t with
    | zero => intro _ _ _ hlast; exact hlast
    | succ t ih =>
      intro n G hstep hlast
      exact isRepeatedFourSplit_cons (hstep 0)
        (ih (fun i ↦ n i.succ) (fun i ↦ G i.succ) (fun i ↦ hstep i.succ) hlast)
  exact (Iso.isRepeatedFourSplit_congr e₁ (Iso.refl : F₃ ≃g F₃)).mpr
    (hchain t₁ n₁ G₁ hstep₁
      ((Iso.isRepeatedFourSplit_congr e₂.symm (Iso.refl : F₃ ≃g F₃)).mpr h₂))

/-- Right-step elimination principle for `SimpleGraph.IsRepeatedFourSplit`: to prove `P G` from
`H.IsRepeatedFourSplit G`, it suffices to prove `P` on graphs isomorphic to `H` and show `P` is
preserved across single 4-splits from graphs obtained by repeated 4-splits from `H`. -/
theorem IsRepeatedFourSplit.step_induction {U : Type*} {V : Type u} {H : SimpleGraph U}
    {G : SimpleGraph V} (h : H.IsRepeatedFourSplit G) {P : ∀ ⦃Y : Type u⦄, SimpleGraph Y → Prop}
    (hbase : ∀ ⦃Y : Type u⦄ {F₀ : SimpleGraph Y}, Nonempty (H ≃g F₀) → P F₀)
    (hstep : ∀ ⦃Y₁ Y₂ : Type u⦄ {F₁ : SimpleGraph Y₁} {F₂ : SimpleGraph Y₂},
      H.IsRepeatedFourSplit F₁ → F₁.IsFourSplit F₂ → P F₁ → P F₂) : P G := by
  obtain ⟨t, n, F, ⟨eH⟩, ⟨eG⟩, hF⟩ := h
  let Fu : ∀ i : Fin (t + 1), SimpleGraph (ULift.{u} (Fin (n i))) :=
    fun i ↦ (F i).comap Equiv.ulift
  let isoU : ∀ i : Fin (t + 1), F i ≃g Fu i := fun i ↦ isoComapEquiv (F i) Equiv.ulift.symm
  cases t with
  | zero => exact hbase ⟨eH.trans eG.symm⟩
  | succ s =>
    have hpref : ∀ k : Fin (s + 1),
        H.IsRepeatedFourSplit (Fu k.castSucc) ∧ P (Fu k.castSucc) := by
      intro k; induction k using Fin.induction with
      | zero =>
        exact ⟨⟨0, fun _ ↦ n 0, fun _ ↦ F 0, ⟨eH⟩, ⟨(isoU 0).symm⟩, fun i ↦ i.elim0⟩,
          hbase ⟨eH.trans (isoU 0)⟩⟩
      | succ j ih =>
        have hj_split : (Fu j.castSucc.castSucc).IsFourSplit (Fu j.succ.castSucc) :=
          (Iso.isFourSplit_iff (isoU j.castSucc.castSucc) (isoU j.succ.castSucc)).mp
            (hF j.castSucc)
        exact ⟨ih.1.trans (IsRepeatedFourSplit.of_isFourSplit hj_split), hstep ih.1 hj_split ih.2⟩
    obtain ⟨hrep_last, hP_last⟩ := hpref (Fin.last s)
    exact hstep hrep_last
      ((Iso.isFourSplit_iff (isoU (Fin.last s).castSucc) eG.symm).mp (hF (Fin.last s))) hP_last

/-- Unsnoc decomposition for `SimpleGraph.IsRepeatedFourSplit`: either `H ≃g G` or `G` is a single
4-split of an intermediate finite graph `G₀` obtained from `H` by repeated 4-splits. -/
theorem IsRepeatedFourSplit.eq_or_exists_isFourSplit {U V : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} (h : H.IsRepeatedFourSplit G) :
    Nonempty (H ≃g G) ∨
      ∃ (m : ℕ) (G₀ : SimpleGraph (Fin m)), H.IsRepeatedFourSplit G₀ ∧ G₀.IsFourSplit G := by
  obtain ⟨t, n, F, ⟨eH⟩, ⟨eG⟩, hF⟩ := h
  cases t with
  | zero => exact Or.inl ⟨eH.trans eG.symm⟩
  | succ s =>
    exact Or.inr ⟨n (Fin.last s).castSucc, F (Fin.last s).castSucc,
      ⟨s, fun i ↦ n i.castSucc, fun i ↦ F i.castSucc, ⟨eH⟩, ⟨Iso.refl⟩, fun i ↦ hF i.castSucc⟩,
      (Iso.isFourSplit_iff (Iso.refl : F (Fin.last s).castSucc ≃g _) eG.symm).mp
        (hF (Fin.last s))⟩

/-- If `G` is obtained from `H` by repeated 4-splits, then `H` is a minor of `G`. -/
theorem IsRepeatedFourSplit.isMinor {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (h : H.IsRepeatedFourSplit G) : IsMinor H G :=
  IsRepeatedFourSplit.step_induction h (P := fun _ F ↦ IsMinor H F)
    (fun {_} {_} ⟨e⟩ ↦ (Iso.isMinor_congr_right e).mp (IsMinor.refl H))
    (fun {_} {_} {_} {_} _ hsplit ih ↦ ih.trans hsplit.isMinor)

/-- Repeated 4-splits preserve 4-vertex-connectivity. -/
theorem IsRepeatedFourSplit.isVertexConnected_four {U V : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} (hH : H.IsVertexConnected 4) (h : H.IsRepeatedFourSplit G) :
    G.IsVertexConnected 4 := by
  obtain ⟨t, n, F, ⟨eH⟩, ⟨eG⟩, hF⟩ := h
  have hall : ∀ i : Fin (t + 1), (F i).IsVertexConnected 4 := fun i ↦
    Fin.induction (eH.isVertexConnected_iff.mpr hH)
      (fun j ih ↦ (hF j).isVertexConnected_four ih) i
  exact eG.isVertexConnected_iff.mp (hall (Fin.last t))

/-- A *4-connected contraction chain* from `G` to `H` is a finite sequence of 4-vertex-connected
graphs on `Fin (n i)` starting isomorphic to `G`, ending isomorphic to `H`, where each step
contracts a single edge. -/
def IsFourConnectedChain {V U : Type*} (G : SimpleGraph V) (H : SimpleGraph U) : Prop :=
  ∃ (t : ℕ) (n : Fin (t + 1) → ℕ) (F : ∀ i : Fin (t + 1), SimpleGraph (Fin (n i))),
    (∀ i : Fin (t + 1), (F i).IsVertexConnected 4) ∧
    Nonempty (G ≃g F 0) ∧ Nonempty (H ≃g F (Fin.last t)) ∧
    ∀ i : Fin t, ∃ e ∈ (F i.castSucc).edgeSet,
      Nonempty (F i.succ ≃g (F i.castSucc).contractEdge e)

/-- Definitional characterization of `SimpleGraph.IsFourConnectedChain`. -/
theorem isFourConnectedChain_def {V U : Type*} (G : SimpleGraph V) (H : SimpleGraph U) :
    G.IsFourConnectedChain H ↔
      ∃ (t : ℕ) (n : Fin (t + 1) → ℕ) (F : ∀ i : Fin (t + 1), SimpleGraph (Fin (n i))),
        (∀ i : Fin (t + 1), (F i).IsVertexConnected 4) ∧
        Nonempty (G ≃g F 0) ∧ Nonempty (H ≃g F (Fin.last t)) ∧
        ∀ i : Fin t, ∃ e ∈ (F i.castSucc).edgeSet,
          Nonempty (F i.succ ≃g (F i.castSucc).contractEdge e) := Iff.rfl

@[simp, grind =] theorem isFourConnectedChain_iff {V U : Type*} {G : SimpleGraph V}
    {H : SimpleGraph U} : G.IsFourConnectedChain H ↔
      ∃ (t : ℕ) (n : Fin (t + 1) → ℕ) (F : ∀ i : Fin (t + 1), SimpleGraph (Fin (n i))),
        (∀ i : Fin (t + 1), (F i).IsVertexConnected 4) ∧
        Nonempty (G ≃g F 0) ∧ Nonempty (H ≃g F (Fin.last t)) ∧
        ∀ i : Fin t, ∃ e ∈ (F i.castSucc).edgeSet,
          Nonempty (F i.succ ≃g (F i.castSucc).contractEdge e) := Iff.rfl

/-- Every finite 4-vertex-connected graph has a 0-step 4-connected contraction chain to itself. -/
theorem IsFourConnectedChain.refl {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexConnected 4) : G.IsFourConnectedChain G := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  exact ⟨0, fun _ ↦ m, fun _ ↦ G.comap e.symm,
    fun _ ↦ (isoComapEquiv G e).isVertexConnected_iff.mpr hG,
    ⟨isoComapEquiv G e⟩, ⟨isoComapEquiv G e⟩, fun i ↦ i.elim0⟩

/-- Isomorphism invariance of `SimpleGraph.IsFourConnectedChain`. -/
theorem Iso.isFourConnectedChain_congr {U V W X : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {H₁ : SimpleGraph W} {H₂ : SimpleGraph X} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    G₁.IsFourConnectedChain H₁ ↔ G₂.IsFourConnectedChain H₂ :=
  ⟨fun ⟨t, n, F, hc, ⟨iG⟩, ⟨iH⟩, hs⟩ ↦ ⟨t, n, F, hc, ⟨eG.symm.trans iG⟩, ⟨eH.symm.trans iH⟩, hs⟩,
    fun ⟨t, n, F, hc, ⟨iG⟩, ⟨iH⟩, hs⟩ ↦ ⟨t, n, F, hc, ⟨eG.trans iG⟩, ⟨eH.trans iH⟩, hs⟩⟩

private def isoContractEdge {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (a b : V) : G₁.contractEdge s(a, b) ≃g G₂.contractEdge s(e a, e b) where
  toFun := Quotient.lift (fun x ↦ contractProj s(e a, e b) (e x)) (fun x y h ↦ by
    rw [contractProj_eq_iff]; rcases h with rfl | h
    · exact Or.inl rfl
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact Or.inr rfl; exact Or.inr Sym2.eq_swap])
  invFun := Quotient.lift (fun y ↦ contractProj s(a, b) (e.symm y)) (fun x y h ↦ by
    rw [contractProj_eq_iff]; rcases h with rfl | h
    · exact Or.inl rfl
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap])
  left_inv := Quotient.ind fun x ↦ by simp [contractProj_def]
  right_inv := Quotient.ind fun y ↦ by simp [contractProj_def]
  map_rel_iff' {c₁ c₂} := Quotient.ind₂ (fun x₁ x₂ ↦ by
    change (G₂.contractEdge s(e a, e b)).Adj (contractProj _ (e x₁)) (contractProj _ (e x₂)) ↔
      (G₁.contractEdge s(a, b)).Adj (contractProj _ x₁) (contractProj _ x₂)
    have heq : ∀ u w : V,
        contractProj s(e a, e b) (e u) = contractProj s(e a, e b) (e w) ↔
          contractProj s(a, b) u = contractProj s(a, b) w := fun u w ↦ by
      simp [contractProj_eq_iff, e.injective.eq_iff]
    rw [contractEdge_adj_iff, contractEdge_adj_iff, ne_eq, heq]
    refine ⟨fun ⟨hne, y₁, y₂, hadj, hy₁, hy₂⟩ ↦ ⟨hne, e.symm y₁, e.symm y₂,
      e.symm.map_rel_iff.mpr hadj, (heq _ _).mp (by simpa using hy₁),
      (heq _ _).mp (by simpa using hy₂)⟩,
      fun ⟨hne, z₁, z₂, hadj, hz₁, hz₂⟩ ↦
        ⟨hne, e z₁, e z₂, e.map_rel_iff.mpr hadj, (heq _ _).mpr hz₁, (heq _ _).mpr hz₂⟩⟩) c₁ c₂

/-- Every 4-connected contraction chain from `G` to `H` reverses to a repeated 4-split sequence
from `H` to `G`. -/
theorem IsFourConnectedChain.isRepeatedFourSplit {V U : Type*} {G : SimpleGraph V}
    {H : SimpleGraph U} (h : G.IsFourConnectedChain H) : H.IsRepeatedFourSplit G := by
  obtain ⟨t, n, F, hconn, ⟨eG⟩, ⟨eH⟩, hstep⟩ := h
  let n' : Fin (t + 1) → ℕ := fun i ↦ n i.rev
  let F' : ∀ i : Fin (t + 1), SimpleGraph (Fin (n' i)) := fun i ↦ F i.rev
  refine ⟨t, n', F', ⟨eH.trans (finEqIso F (Fin.rev_zero t).symm)⟩,
    ⟨eG.trans (finEqIso F (Fin.rev_last t).symm)⟩, fun i ↦ ?_⟩
  obtain ⟨e, he, ⟨e_iso⟩⟩ := hstep i.rev
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : (F i.rev.castSucc).Adj a b := (F i.rev.castSucc).mem_edgeSet.mp he
    have hsplit := hadj.isFourSplit_contractEdge
      ((hconn i.rev.castSucc).le_ncard_neighborSet a)
      ((hconn i.rev.castSucc).le_ncard_neighborSet b)
    exact (Iso.isFourSplit_iff
      (e_iso.symm.trans (finEqIso F (Fin.rev_castSucc i).symm))
      (finEqIso F (Fin.rev_succ i).symm)).mp hsplit

/-- Every repeated 4-split sequence from a 4-vertex-connected graph `H` to `G` reverses to a
4-connected contraction chain from `G` to `H`. -/
theorem IsRepeatedFourSplit.isFourConnectedChain {U V : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} (hH : H.IsVertexConnected 4) (h : H.IsRepeatedFourSplit G) :
    G.IsFourConnectedChain H := by
  obtain ⟨t, n, F, ⟨eH⟩, ⟨eG⟩, hstep⟩ := h
  have hconn : ∀ i : Fin (t + 1), (F i).IsVertexConnected 4 := fun i ↦
    Fin.induction (eH.isVertexConnected_iff.mpr hH)
      (fun j ih ↦ (hstep j).isVertexConnected_four ih) i
  let n' : Fin (t + 1) → ℕ := fun i ↦ n i.rev
  let F' : ∀ i : Fin (t + 1), SimpleGraph (Fin (n' i)) := fun i ↦ F i.rev
  refine ⟨t, n', F', fun i ↦ hconn i.rev, ⟨eG.trans (finEqIso F (Fin.rev_zero t).symm)⟩,
    ⟨eH.trans (finEqIso F (Fin.rev_last t).symm)⟩, fun i ↦ ?_⟩
  obtain ⟨v, A, B, -, -, hAB, -, -, ⟨e_iso⟩⟩ := hstep i.rev
  let iso1 : F i.rev.succ ≃g F' i.castSucc := finEqIso F (Fin.rev_castSucc i).symm
  let iso2 : F' i.succ ≃g F i.rev.castSucc := finEqIso F (Fin.rev_succ i)
  let f : (F i.rev.castSucc).fourSplit v A B ≃g F' i.castSucc := e_iso.symm.trans iso1
  have hadj_w : (F' i.castSucc).Adj (f (.inr false)) (f (.inr true)) :=
    f.map_rel_iff.mpr (by simp)
  refine ⟨s(f (.inr false), f (.inr true)), (F' i.castSucc).mem_edgeSet.mpr hadj_w, ?_⟩
  exact ⟨iso2.trans
    ((fourSplitContractIso hAB).symm.trans (isoContractEdge f (.inr false) (.inr true)))⟩

/-- Transitivity of `SimpleGraph.IsFourConnectedChain`. -/
theorem IsFourConnectedChain.trans {U V W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {G₃ : SimpleGraph W} (h₁ : G₁.IsFourConnectedChain G₂) (h₂ : G₂.IsFourConnectedChain G₃) :
    G₁.IsFourConnectedChain G₃ := by
  obtain ⟨t₂, _, F₂, hc₂, -, ⟨e₃⟩, -⟩ := id h₂
  exact (h₂.isRepeatedFourSplit.trans h₁.isRepeatedFourSplit).isFourConnectedChain
    (e₃.isVertexConnected_iff.mp (hc₂ (Fin.last t₂)))

end Chains

/-! ### 4. Cyclic 4-Connectivity (`IsCyclicallyFourConnected`) -/

section CyclicFourConnectivity

variable {V W : Type*}

/-- A simple graph `R` is *cyclically 4-connected* if `R` is connected and deleting any edge set
`F ⊆ R.edgeSet` of cardinality `F.ncard < 4` leaves at most one connected component containing a
cycle. -/
def IsCyclicallyFourConnected (R : SimpleGraph V) : Prop :=
  R.Connected ∧ ∀ F ⊆ R.edgeSet, F.ncard < 4 →
    ∀ C₁ C₂ : (R.deleteEdges F).ConnectedComponent, C₁ ≠ C₂ →
      C₁.toSimpleGraph.IsAcyclic ∨ C₂.toSimpleGraph.IsAcyclic

/-- Definitional characterization of `SimpleGraph.IsCyclicallyFourConnected`. -/
theorem isCyclicallyFourConnected_def (R : SimpleGraph V) :
    R.IsCyclicallyFourConnected ↔
      R.Connected ∧ ∀ F ⊆ R.edgeSet, F.ncard < 4 →
        ∀ C₁ C₂ : (R.deleteEdges F).ConnectedComponent, C₁ ≠ C₂ →
          C₁.toSimpleGraph.IsAcyclic ∨ C₂.toSimpleGraph.IsAcyclic := Iff.rfl

@[simp, grind =] theorem isCyclicallyFourConnected_iff {R : SimpleGraph V} :
    R.IsCyclicallyFourConnected ↔
      R.Connected ∧ ∀ F ⊆ R.edgeSet, F.ncard < 4 →
        ∀ C₁ C₂ : (R.deleteEdges F).ConnectedComponent, C₁ ≠ C₂ →
          C₁.toSimpleGraph.IsAcyclic ∨ C₂.toSimpleGraph.IsAcyclic := Iff.rfl

private def connectedComponentIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (C : G₁.ConnectedComponent) :
    C.toSimpleGraph ≃g (C.map e.toHom).toSimpleGraph where
  toFun := fun ⟨v, hv⟩ ↦ ⟨e v, ((C.map e.toHom).mem_supp_iff _).mpr <| by
    have hmk : G₁.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
    rw [← hmk, ConnectedComponent.map_mk]; rfl⟩
  invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, (C.mem_supp_iff _).mpr <| by
    have hmk : G₂.connectedComponentMk w = C.map e.toHom := ((C.map e.toHom).mem_supp_iff w).mp hw
    induction C using ConnectedComponent.ind with | h v =>
    rw [ConnectedComponent.map_mk, ConnectedComponent.eq] at hmk
    exact ConnectedComponent.eq.mpr (by simpa using Reachable.map e.symm.toHom hmk)⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_rel_iff' {x y} := by
    rw [ConnectedComponent.toSimpleGraph_adj, ConnectedComponent.toSimpleGraph_adj]
    exact e.map_rel_iff

private lemma isCyclicallyFourConnected_map_iso {R₁ : SimpleGraph V} {R₂ : SimpleGraph W}
    (f : R₁ ≃g R₂) (h : R₁.IsCyclicallyFourConnected) : R₂.IsCyclicallyFourConnected := by
  obtain ⟨hconn, hcut⟩ := h
  refine ⟨f.connected_iff.mp hconn, fun F₂ hF₂ hcard₂ C₁ C₂ hne ↦ ?_⟩
  let F₁ : Set (Sym2 V) := Sym2.map f.symm '' F₂
  have hF₁_sub : F₁ ⊆ R₁.edgeSet := by
    rintro _ ⟨e₂, he₂, rfl⟩; induction e₂ using Sym2.ind with
    | _ x y => exact R₁.mem_edgeSet.mpr (f.symm.map_rel_iff.mpr (R₂.mem_edgeSet.mp (hF₂ he₂)))
  have hF₁_card : F₁.ncard < 4 := by
    rwa [Set.ncard_image_of_injective F₂ (Sym2.map.injective f.symm.injective)]
  let f_del : R₂.deleteEdges F₂ ≃g R₁.deleteEdges F₁ :=
    { toEquiv := f.symm.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        change (R₁.deleteEdges F₁).Adj (f.symm x) (f.symm y) ↔ (R₂.deleteEdges F₂).Adj x y
        rw [deleteEdges_adj, deleteEdges_adj, f.symm.map_rel_iff]
        refine and_congr_right fun _ ↦ not_congr ⟨fun ⟨e₂, he₂, hmap⟩ ↦ ?_, fun hxy ↦ ?_⟩
        · have heq : s(x, y) = e₂ := by
            simpa [Sym2.map_map] using (congrArg (Sym2.map f) hmap).symm
          exact heq ▸ he₂
        · exact ⟨s(x, y), hxy, rfl⟩ }
  have hne' : C₁.map f_del.toHom ≠ C₂.map f_del.toHom := fun heq ↦ hne <| by
    induction C₁ using ConnectedComponent.ind with | h u =>
    induction C₂ using ConnectedComponent.ind with | h w =>
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk, ConnectedComponent.eq] at heq
    rw [ConnectedComponent.eq]
    simpa using Reachable.map f_del.symm.toHom heq
  exact (hcut F₁ hF₁_sub hF₁_card _ _ hne').imp
    (connectedComponentIso f_del C₁).isAcyclic_iff.mpr
    (connectedComponentIso f_del C₂).isAcyclic_iff.mpr

/-- Isomorphism invariance of `SimpleGraph.IsCyclicallyFourConnected`. -/
theorem Iso.isCyclicallyFourConnected_iff {R₁ : SimpleGraph V} {R₂ : SimpleGraph W}
    (e : R₁ ≃g R₂) : R₁.IsCyclicallyFourConnected ↔ R₂.IsCyclicallyFourConnected :=
  ⟨isCyclicallyFourConnected_map_iso e, isCyclicallyFourConnected_map_iso e.symm⟩

private lemma isAcyclic_of_natCard_le_two [Finite V] (G : SimpleGraph V) (h : Nat.card V ≤ 2) :
    G.IsAcyclic := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at h
  intro u c hc
  have hlen : 3 ≤ c.support.tail.length := by
    rw [List.length_tail, Walk.length_support]; have h3 := hc.three_le_length; omega
  have hcard : c.support.tail.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hc.support_nodup]; exact Finset.card_le_univ _
  omega

/-- The complete graph `completeGraph (Fin 4)` ($K_4$) is cyclically 4-connected. -/
theorem isCyclicallyFourConnected_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsCyclicallyFourConnected := by
  refine ⟨connected_top, fun F _ _ C₁ C₂ hne ↦ ?_⟩
  have hdisj : Disjoint C₁.supp C₂.supp := pairwise_disjoint_supp_connectedComponent _ hne
  have hle : C₁.supp.ncard + C₂.supp.ncard ≤ 4 := by
    rw [← Set.ncard_union_eq hdisj]
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
  rcases (by omega : C₁.supp.ncard ≤ 2 ∨ C₂.supp.ncard ≤ 2) with h1 | h2
  · exact Or.inl (isAcyclic_of_natCard_le_two _ (Nat.card_coe_set_eq C₁.supp ▸ h1))
  · exact Or.inr (isAcyclic_of_natCard_le_two _ (Nat.card_coe_set_eq C₂.supp ▸ h2))

/-- The complete bipartite graph `completeBipartiteGraph (Fin 3) (Fin 3)` ($K_{3,3}$) is
cyclically 4-connected. -/
theorem isCyclicallyFourConnected_completeBipartiteGraph_fin3 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsCyclicallyFourConnected := by
  have hadj_lr : ∀ (i j : Fin 3),
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl i) (.inr j) :=
    fun _ _ ↦ by simp
  refine ⟨⟨fun u w ↦ ?_⟩, fun F _ _ C₁ C₂ hne ↦ ?_⟩
  · rcases u with i | j <;> rcases w with i' | j'
    · exact (hadj_lr i 0).reachable.trans (hadj_lr i' 0).symm.reachable
    · exact (hadj_lr i j').reachable
    · exact (hadj_lr i' j).symm.reachable
    · exact (hadj_lr 0 j).symm.reachable.trans (hadj_lr 0 j').reachable
  · let L : ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges F).ConnectedComponent →
        Set (Fin 3) := fun C ↦ {i : Fin 3 | Sum.inl i ∈ C.supp}
    have hdisj : Disjoint (L C₁) (L C₂) := Set.disjoint_left.mpr fun _ hi1 hi2 ↦
      Set.disjoint_left.mp (pairwise_disjoint_supp_connectedComponent _ hne) hi1 hi2
    have hsum : (L C₁).ncard + (L C₂).ncard ≤ 3 := by
      rw [← Set.ncard_union_eq hdisj]
      exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
    have hacyc : ∀ C :
        ((completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges F).ConnectedComponent,
        (L C).ncard ≤ 1 → C.toSimpleGraph.IsAcyclic := by
      intro C hLC u c hc
      have hsub : ∀ {x y : C}, C.toSimpleGraph.Adj x y →
          (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x.val y.val := fun hxy ↦
        (deleteEdges_adj.mp ((ConnectedComponent.toSimpleGraph_adj C _ _).mp hxy)).1
      have htwo_left : ∀ {x y z : C}, C.toSimpleGraph.Adj x y → C.toSimpleGraph.Adj y z →
          x ≠ z → (∃ j : Fin 3, y.val = .inr j) → False := by
        rintro x y z hxy hyz hxz ⟨j, hyj⟩
        have hx := hsub hxy; rw [hyj] at hx; have hz := hsub hyz; rw [hyj] at hz
        rcases x with ⟨x1 | x1, hxC⟩ <;> [skip; simp at hx]
        rcases z with ⟨z1 | z1, hzC⟩ <;> [skip; simp at hz]
        have hne_i : x1 ≠ z1 := fun h ↦ hxz (Subtype.ext (congrArg Sum.inl h))
        have h2 : 2 ≤ (L C).ncard := Set.ncard_pair hne_i ▸
          Set.ncard_le_ncard (by rintro k (rfl | rfl) <;> assumption) (Set.toFinite _)
        omega
      have h3 := hc.three_le_length
      rcases c with _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _⟩⟩⟩
      · simp at h3
      · simp at h3
      · simp at h3
      · rename_i v1 v2 v3 _
        have hnodup := hc.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
        have hne02 : u ≠ v2 := fun heq ↦ by subst heq; exact hnodup.1 (Or.inl Sym2.eq_swap)
        have hne13 : v1 ≠ v3 := fun heq ↦ by subst heq; exact hnodup.2.1 (Or.inl Sym2.eq_swap)
        rcases h1 : v1.val with i1 | j1
        · have hb := hsub h12; rw [h1] at hb
          rcases h2 : v2.val with i2 | j2
          · rw [h2] at hb; simp at hb
          · exact htwo_left h12 h23 hne13 ⟨j2, h2⟩
        · exact htwo_left h01 h12 hne02 ⟨j1, h1⟩
    rcases (by omega : (L C₁).ncard ≤ 1 ∨ (L C₂).ncard ≤ 1) with h1 | h2
    · exact Or.inl (hacyc C₁ h1)
    · exact Or.inr (hacyc C₂ h2)

/-- The edgeless graph on `Fin 4` is not cyclically 4-connected. -/
theorem not_isCyclicallyFourConnected_bot_fin4 :
    ¬ (⊥ : SimpleGraph (Fin 4)).IsCyclicallyFourConnected := by
  rintro ⟨hconn, _⟩
  obtain ⟨p⟩ := hconn.preconnected (0 : Fin 4) 1
  cases p with | cons hadj _ => exact hadj

private def prismGraph : SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj u w := match u, w with
    | .inl i, .inl j => i ≠ j
    | .inr i, .inr j => i ≠ j
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
  symm := ⟨fun u w h ↦ by rcases u with i | i <;> rcases w with j | j <;> simp_all [Ne.symm]⟩
  loopless := ⟨fun u h ↦ by rcases u with i | i <;> exact h rfl⟩

private instance instDecidableRelPrismGraphAdj : DecidableRel prismGraph.Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = j))

/-- There exists a connected cubic graph on `Fin 3 ⊕ Fin 3` (the triangular prism) that is not
cyclically 4-connected because its 3-edge matching separates two triangle components. -/
theorem exists_connected_not_isCyclicallyFourConnected_fin6 :
    ∃ G : SimpleGraph (Fin 3 ⊕ Fin 3),
      G.Connected ∧ (∀ v, (G.neighborSet v).ncard = 3) ∧ ¬ G.IsCyclicallyFourConnected := by
  refine ⟨prismGraph, ⟨fun u w ↦ ?_⟩, fun u ↦ ?_, fun ⟨_, hcut⟩ ↦ ?_⟩
  · have hto0 : ∀ z : Fin 3 ⊕ Fin 3, prismGraph.Reachable (.inl 0) z := by
      rintro (i | i)
      · by_cases hi : i = 0
        · subst hi; exact Reachable.refl _
        · exact Adj.reachable (show prismGraph.Adj (.inl 0) (.inl i) from Ne.symm hi)
      · by_cases hi : i = 0
        · subst hi; exact Adj.reachable (show prismGraph.Adj (.inl 0) (.inr 0) from rfl)
        · exact (Adj.reachable (show prismGraph.Adj (.inl 0) (.inl i) from Ne.symm hi)).trans
            (Adj.reachable (show prismGraph.Adj (.inl i) (.inr i) from rfl))
    exact (hto0 u).symm.trans (hto0 w)
  · rw [← prismGraph.coe_neighborFinset u, Set.ncard_coe_finset]
    rcases u with i | i <;> fin_cases i <;> decide
  · let F : Set (Sym2 (Fin 3 ⊕ Fin 3)) :=
      {s(.inl 0, .inr 0), s(.inl 1, .inr 1), s(.inl 2, .inr 2)}
    have hF_sub : F ⊆ prismGraph.edgeSet := by
      rintro e (rfl | rfl | rfl) <;> exact prismGraph.mem_edgeSet.mpr rfl
    have hF_card : F.ncard < 4 := lt_of_le_of_lt (Set.ncard_insert_le _ _)
      (Nat.lt_succ_of_le (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by simp)) 1))
    let H := prismGraph.deleteEdges F
    let C₁ := H.connectedComponentMk (.inl 0)
    let C₂ := H.connectedComponentMk (.inr 0)
    have hne : C₁ ≠ C₂ := by
      rw [ne_eq, ConnectedComponent.eq]; rintro ⟨p⟩
      have heq_left : ∀ {x y} (q : H.Walk x y), Sum.isLeft x = Sum.isLeft y := by
        intro x y q; induction q with
        | nil => rfl
        | @cons a b _ hadj _ ih =>
          refine (?_ : Sum.isLeft a = Sum.isLeft b).trans ih
          rcases a with i | i <;> rcases b with j | j
          · rfl
          · obtain ⟨hij, hnotF⟩ := hadj; change i = j at hij; subst hij
            exfalso; apply hnotF; fin_cases i <;> simp [F]
          · obtain ⟨hij, hnotF⟩ := hadj; change i = j at hij; subst hij
            exfalso; apply hnotF; fin_cases i <;> simp [F, Sym2.eq_swap]
          · rfl
      have hcontra := heq_left p; simp at hcontra
    have htri : ∀ (emb : Fin 3 → Fin 3 ⊕ Fin 3), Function.Injective emb →
        (∀ i j, i ≠ j → H.Adj (emb i) (emb j)) →
        ¬ (H.connectedComponentMk (emb 0)).toSimpleGraph.IsAcyclic := by
      intro emb hemb hadj hacyc
      let C := H.connectedComponentMk (emb 0)
      have hmem : ∀ i : Fin 3, emb i ∈ C := fun i ↦ (C.mem_supp_iff _).mpr <| by
        by_cases hi : i = 0
        · subst hi; rfl
        · exact ConnectedComponent.eq.mpr (hadj i 0 hi).reachable
      let f : cycleGraph 3 →g C.toSimpleGraph :=
        { toFun := fun i ↦ ⟨emb i, hmem i⟩
          map_rel' := fun hij ↦ (C.toSimpleGraph_adj (hmem _) (hmem _)).mpr
            (hadj _ _ hij.ne) }
      exact (hacyc.comap f (fun _ _ h ↦ hemb (congrArg Subtype.val h)))
        (cycleGraph.cycle 0) (cycleGraph.isCycle_cycle (n := 0))
    rcases hcut F hF_sub hF_card C₁ C₂ hne with h1 | h2
    · exact htri Sum.inl Sum.inl_injective (fun i j hij ↦ ⟨hij, by simp [F]⟩) h1
    · exact htri Sum.inr Sum.inr_injective (fun i j hij ↦ ⟨hij, by simp [F]⟩) h2

end CyclicFourConnectivity

/-! ### 5. Double Wheels (`doubleWheel`) & $K_{3,3}+v$ (`k33PlusV`) -/

section DoubleWheelAndK33PlusV

/-- The *double wheel* `doubleWheel n` on `Fin n ⊕ Bool`: an `n`-rim `cycleGraph n` joined
completely to two adjacent hub vertices `Sum.inr false` and `Sum.inr true`. -/
def doubleWheel (n : ℕ) : SimpleGraph (Fin n ⊕ Bool) where
  Adj
    | .inl i, .inl j => (cycleGraph n).Adj i j
    | .inl _, .inr _ | .inr _, .inl _ => True
    | .inr b₁, .inr b₂ => b₁ ≠ b₂
  symm := ⟨fun u w h ↦ by
    rcases u with i | b₁ <;> rcases w with j | b₂ <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | b
    · exact (cycleGraph n).loopless.irrefl i h
    · exact h rfl⟩

/-- Definitional adjacency characterization of `SimpleGraph.doubleWheel`. -/
theorem doubleWheel_def (n : ℕ) (u w : Fin n ⊕ Bool) :
    (doubleWheel n).Adj u w ↔
      match u, w with
      | .inl i, .inl j => (cycleGraph n).Adj i j
      | .inl _, .inr _ | .inr _, .inl _ => True
      | .inr b₁, .inr b₂ => b₁ ≠ b₂ := Iff.rfl

@[simp, grind =] theorem doubleWheel_adj_inl_inl {n : ℕ} {i j : Fin n} :
    (doubleWheel n).Adj (.inl i) (.inl j) ↔ (cycleGraph n).Adj i j := Iff.rfl

@[simp, grind =] theorem doubleWheel_adj_inl_inr {n : ℕ} {i : Fin n} {b : Bool} :
    (doubleWheel n).Adj (.inl i) (.inr b) ↔ True := Iff.rfl

@[simp, grind =] theorem doubleWheel_adj_inr_inl {n : ℕ} {b : Bool} {i : Fin n} :
    (doubleWheel n).Adj (.inr b) (.inl i) ↔ True := Iff.rfl

@[simp, grind =] theorem doubleWheel_adj_inr_inr {n : ℕ} {b₁ b₂ : Bool} :
    (doubleWheel n).Adj (.inr b₁) (.inr b₂) ↔ b₁ ≠ b₂ := Iff.rfl

/-- Decidable adjacency on `SimpleGraph.doubleWheel n`. -/
instance instDecidableRelDoubleWheelAdj (n : ℕ) : DecidableRel (doubleWheel n).Adj
  | .inl _, .inl _ => decidable_of_iff _ doubleWheel_adj_inl_inl.symm
  | .inl _, .inr _ => decidable_of_iff _ doubleWheel_adj_inl_inr.symm
  | .inr _, .inl _ => decidable_of_iff _ doubleWheel_adj_inr_inl.symm
  | .inr _, .inr _ => decidable_of_iff _ doubleWheel_adj_inr_inr.symm

/-- The double wheel `doubleWheel 3` is isomorphic to `completeGraph (Fin 5)` ($K_5$). -/
def doubleWheelThreeIso : doubleWheel 3 ≃g completeGraph (Fin 5) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr false => 3
    | .inr true => 4
  invFun v :=
    if hv : v.val < 3 then .inl ⟨v.val, hv⟩
    else if v.val = 3 then .inr false
    else .inr true
  left_inv u := by rcases u with i | (_ | _) <;> [fin_cases i; skip; skip] <;> rfl
  right_inv v := by fin_cases v <;> rfl
  map_rel_iff' {u w} := by
    (rcases u with i | (_ | _) <;> [fin_cases i; skip; skip]) <;>
      (rcases w with j | (_ | _) <;> [fin_cases j; skip; skip]) <;> decide

private lemma isVertexConnected_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsVertexConnected 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub := (cycleGraph.isCycle_cycle (n := m)).isVertexConnected_two_toSubgraph
  rw [isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_cast
  · let u' : (cycleGraph.cycle m).toSubgraph.verts :=
      ⟨u, ((cycleGraph.cycle m).mem_verts_toSubgraph).mpr (cycleGraph.mem_support_cycle u)⟩
    let v' : (cycleGraph.cycle m).toSubgraph.verts :=
      ⟨v, ((cycleGraph.cycle m).mem_verts_toSubgraph).mpr (cycleGraph.mem_support_cycle v)⟩
    exact (hsub.isVertexReachable u' v').map (Subgraph.hom _) Subtype.val_injective

/-- Every double wheel `doubleWheel n` with `3 ≤ n` is 4-vertex-connected. -/
theorem isVertexConnected_four_doubleWheel {n : ℕ} (hn : 3 ≤ n) :
    (doubleWheel n).IsVertexConnected 4 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    norm_cast; omega
  · by_cases hf : Sum.inr false ∉ s
    · have hto_f : ∀ (u : Fin n ⊕ Bool) (hu : u ∈ sᶜ),
          ((doubleWheel n).induce sᶜ).Reachable ⟨.inr false, hf⟩ ⟨u, hu⟩ := fun u hu ↦ by
        rcases u with i | (_ | _)
        · exact Adj.reachable (by simp)
        · exact Reachable.refl _
        · exact Adj.reachable (by simp)
      exact (hto_f u₁ hu₁).symm.trans (hto_f u₂ hu₂)
    · by_cases ht : Sum.inr true ∉ s
      · have hto_t : ∀ (u : Fin n ⊕ Bool) (hu : u ∈ sᶜ),
            ((doubleWheel n).induce sᶜ).Reachable ⟨.inr true, ht⟩ ⟨u, hu⟩ := fun u hu ↦ by
          rcases u with i | (_ | _)
          · exact Adj.reachable (by simp)
          · exact Adj.reachable (by simp)
          · exact Reachable.refl _
        exact (hto_t u₁ hu₁).symm.trans (hto_t u₂ hu₂)
      · push Not at hf ht
        let s₀ : Set (Fin n) := {i : Fin n | Sum.inl i ∈ s}
        have hs₀_lt : s₀.encard < 2 := by
          have hdisj : Disjoint (Sum.inl '' s₀ : Set (Fin n ⊕ Bool))
              ({.inr false, .inr true} : Set (Fin n ⊕ Bool)) :=
            Set.disjoint_left.mpr (by rintro _ ⟨_, -, rfl⟩ h; simp at h)
          have hsub : (Sum.inl '' s₀) ∪ {.inr false, .inr true} ⊆ s := by
            rintro _ (⟨i, hi, rfl⟩ | rfl | rfl) <;> assumption
          have hle := (Set.encard_le_encard hsub).trans_lt hs
          have hpair : ({.inr false, .inr true} : Set (Fin n ⊕ Bool)).encard = 2 :=
            Set.encard_pair (by simp)
          rw [Set.encard_union_eq hdisj, Sum.inl_injective.encard_image, hpair,
            ← (Set.toFinite s₀).cast_ncard_eq] at hle
          rw [← (Set.toFinite s₀).cast_ncard_eq]; norm_cast at hle ⊢; omega
        have hpre := (isVertexConnected_iff.mp (isVertexConnected_two_cycleGraph hn)).2 hs₀_lt
        rcases u₁ with i₁ | (_ | _) <;> [skip; exact (hu₁ hf).elim; exact (hu₁ ht).elim]
        rcases u₂ with i₂ | (_ | _) <;> [skip; exact (hu₂ hf).elim; exact (hu₂ ht).elim]
        let f : (cycleGraph n).induce s₀ᶜ →g (doubleWheel n).induce sᶜ :=
          { toFun := fun x ↦ ⟨.inl x.val, x.property⟩
            map_rel' := fun hadj ↦ doubleWheel_adj_inl_inl.mpr hadj }
        exact Reachable.map f (hpre ⟨i₁, hu₁⟩ ⟨i₂, hu₂⟩)

/-- Every rim vertex `Sum.inl i` in `doubleWheel n` (`3 ≤ n`) has degree `4`. -/
theorem degree_doubleWheel_inl {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (doubleWheel n).degree (.inl i) = 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← card_neighborFinset_eq_degree]
  have hfin : (doubleWheel (m + 3)).neighborFinset (.inl i) =
      ((cycleGraph (m + 3)).neighborFinset i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        ({.inr false, .inr true} : Finset (Fin (m + 3) ⊕ Bool)) := by
    ext u; rcases u with j | (_ | _) <;> simp
  have hdisj : Disjoint (((cycleGraph (m + 3)).neighborFinset i).map ⟨Sum.inl, Sum.inl_injective⟩)
      ({.inr false, .inr true} : Finset (Fin (m + 3) ⊕ Bool)) := by
    rw [Finset.disjoint_left]; intro u hu
    rcases Finset.mem_map.mp hu with ⟨_, _, rfl⟩; simp
  have hpair : ({.inr false, .inr true} : Finset (Fin (m + 3) ⊕ Bool)).card = 2 :=
    Finset.card_pair (by simp)
  rw [hfin, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    card_neighborFinset_eq_degree, cycleGraph_degree_three_le, hpair]

/-- Every rim vertex `Sum.inl i` in `doubleWheel n` (`3 ≤ n`) has `neighborSet` cardinality
`4`. -/
theorem ncard_neighborSet_doubleWheel_inl {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((doubleWheel n).neighborSet (.inl i)).ncard = 4 := by
  rw [← (doubleWheel n).coe_neighborFinset (.inl i), Set.ncard_coe_finset,
    card_neighborFinset_eq_degree, degree_doubleWheel_inl hn i]

/-- Every hub vertex `Sum.inr b` in `doubleWheel n` has degree `n + 1`. -/
theorem degree_doubleWheel_inr (n : ℕ) (b : Bool) :
    (doubleWheel n).degree (.inr b) = n + 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hfin : (doubleWheel n).neighborFinset (.inr b) =
      (Finset.univ : Finset (Fin n)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {.inr (!b)} := by
    ext u; rcases u with i | b'
    · simp
    · cases b <;> cases b' <;> simp
  have hdisj : Disjoint ((Finset.univ : Finset (Fin n)).map ⟨Sum.inl, Sum.inl_injective⟩)
      ({.inr (!b)} : Finset (Fin n ⊕ Bool)) := by
    rw [Finset.disjoint_left]; intro u hu
    rcases Finset.mem_map.mp hu with ⟨_, _, rfl⟩; simp
  rw [hfin, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_fin,
    Finset.card_singleton]

/-- Every hub vertex `Sum.inr b` in `doubleWheel n` has `neighborSet` cardinality `n + 1`. -/
theorem ncard_neighborSet_doubleWheel_inr (n : ℕ) (b : Bool) :
    ((doubleWheel n).neighborSet (.inr b)).ncard = n + 1 := by
  rw [← (doubleWheel n).coe_neighborFinset (.inr b), Set.ncard_coe_finset,
    card_neighborFinset_eq_degree, degree_doubleWheel_inr n b]

/-- The 7-vertex graph $K_{3,3}+v$ (`SimpleGraph.k33PlusV`) obtained from
`completeBipartiteGraph (Fin 3) (Fin 3)` by adjoining an apex-like vertex `none` adjacent to
two vertices `0, 1` in each shore of the bipartition. -/
def k33PlusV : SimpleGraph (Option (Fin 3 ⊕ Fin 3)) where
  Adj
    | some x, some y => (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y
    | none, some (.inl i) | some (.inl i), none => i.val < 2
    | none, some (.inr j) | some (.inr j), none => j.val < 2
    | none, none => False
  symm := ⟨fun u w h ↦ by
    rcases u with _ | (i | j) <;> rcases w with _ | (i' | j') <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | x
    · exact h
    · exact (completeBipartiteGraph (Fin 3) (Fin 3)).loopless.irrefl x h⟩

/-- Definitional adjacency characterization of `SimpleGraph.k33PlusV`. -/
theorem k33PlusV_def (u w : Option (Fin 3 ⊕ Fin 3)) :
    k33PlusV.Adj u w ↔
      match u, w with
      | some x, some y => (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y
      | none, some (.inl i) | some (.inl i), none => i.val < 2
      | none, some (.inr j) | some (.inr j), none => j.val < 2
      | none, none => False := Iff.rfl

@[simp, grind =] theorem k33PlusV_adj_some_some {x y : Fin 3 ⊕ Fin 3} :
    k33PlusV.Adj (some x) (some y) ↔ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y := Iff.rfl

@[simp, grind =] theorem k33PlusV_adj_none_some_inl {i : Fin 3} :
    k33PlusV.Adj none (some (.inl i)) ↔ i.val < 2 := Iff.rfl

@[simp, grind =] theorem k33PlusV_adj_some_inl_none {i : Fin 3} :
    k33PlusV.Adj (some (.inl i)) none ↔ i.val < 2 := Iff.rfl

@[simp, grind =] theorem k33PlusV_adj_none_some_inr {j : Fin 3} :
    k33PlusV.Adj none (some (.inr j)) ↔ j.val < 2 := Iff.rfl

@[simp, grind =] theorem k33PlusV_adj_some_inr_none {j : Fin 3} :
    k33PlusV.Adj (some (.inr j)) none ↔ j.val < 2 := Iff.rfl

/-- The added vertex `none` is not adjacent to itself in `SimpleGraph.k33PlusV`. -/
theorem k33PlusV_adj_none_none : ¬ k33PlusV.Adj none none := id

/-- Decidable adjacency on `SimpleGraph.k33PlusV`. -/
instance instDecidableRelK33PlusVAdj : DecidableRel k33PlusV.Adj
  | some x, some y => decidable_of_iff
      ((x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)) (by simp)
  | none, some (.inl i) => decidable_of_iff (i.val < 2) k33PlusV_adj_none_some_inl.symm
  | some (.inl i), none => decidable_of_iff (i.val < 2) k33PlusV_adj_some_inl_none.symm
  | none, some (.inr j) => decidable_of_iff (j.val < 2) k33PlusV_adj_none_some_inr.symm
  | some (.inr j), none => decidable_of_iff (j.val < 2) k33PlusV_adj_some_inr_none.symm
  | none, none => isFalse k33PlusV_adj_none_none

/-- `completeBipartiteGraph (Fin 3) (Fin 3)` ($K_{3,3}$) is a minor of `k33PlusV`. -/
theorem isMinor_completeBipartiteGraph_k33PlusV :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) k33PlusV :=
  IsMinor.of_injective_of_adj (Option.some_injective (Fin 3 ⊕ Fin 3))
    fun _ _ hadj ↦ k33PlusV_adj_some_some.mpr hadj

/-- `k33PlusV` is not Wagner-planar because it contains $K_{3,3}$ as a minor. -/
theorem not_isWagnerPlanar_k33PlusV : ¬ k33PlusV.IsWagnerPlanar :=
  fun h ↦ h.not_isMinor_completeBipartiteGraph_fin3 isMinor_completeBipartiteGraph_k33PlusV

/-- `k33PlusV` is not topologically planar because it contains $K_{3,3}$ as a minor. -/
theorem not_isTopologicallyPlanar_k33PlusV : ¬ k33PlusV.IsTopologicallyPlanar :=
  fun h ↦ h.not_isMinor_completeBipartiteGraph_fin3 isMinor_completeBipartiteGraph_k33PlusV

/-- `k33PlusV` is $K_4$-free (`CliqueFree 4`) since it admits a proper 3-coloring. -/
theorem cliqueFree_four_k33PlusV : k33PlusV.CliqueFree 4 := by
  have hcol : k33PlusV.Colorable 3 :=
    ⟨SimpleGraph.Coloring.mk
      (fun u ↦ match u with
        | none => (2 : Fin 3)
        | some (.inl _) => 0
        | some (.inr _) => 1)
      (fun {u w} hadj ↦ by
        rcases u with _ | (i | j) <;> rcases w with _ | (i' | j') <;> simp_all)⟩
  exact hcol.cliqueFree (by decide : 3 < 4)

/-- `k33PlusV` has exactly `13` edges ($9$ in $K_{3,3}$ plus $4$ incident to `none`). -/
theorem ncard_edgeSet_k33PlusV : k33PlusV.edgeSet.ncard = 13 := by
  rw [← k33PlusV.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := k33PlusV.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v, k33PlusV.degree v = 26 := by decide
  omega

end DoubleWheelAndK33PlusV

end SimpleGraph
