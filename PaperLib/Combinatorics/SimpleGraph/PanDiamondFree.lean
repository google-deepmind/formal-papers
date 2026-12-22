module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

import Mathlib.Combinatorics.SimpleGraph.Girth
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Classification of Finite Connected Pan- and Diamond-Free Simple Graphs

Defines the pan (tadpole) graphs `panGraph n` on `Option (Fin n)` (`cycleGraph n` on `some i` plus
a single pendant leaf `none` adjacent solely to `some ⟨0, _⟩`), relates `SimpleGraph.diamondGraph`
(reused from `PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection`) to `⊤ \ edge 0 2` and the
cone over `pathGraph 3`, bridges induced embeddings `H ↪g G` with induced-subgraph isomorphisms,
and proves Lorenzini's sharp classification: a finite connected simple graph avoids induced copies
of `panGraph n` (`n ≥ 3`) and `diamondGraph` iff it is a tree, `cycleGraph n` (`n ≥ 3`),
`⊤ : SimpleGraph (Fin n)` (`n ≥ 4`), or `completeBipartiteGraph (Fin p) (Fin q)` (`p, q ≥ 2`).

## Main declarations

- Pan & diamond graphs: `panGraph`, `instDecidableRelPanGraph`, `panGraph_def`, `panGraph_adj`,
  `panGraph_adj_none_none`, `panGraph_adj_none_some`, `panGraph_adj_some_none`,
  `panGraph_adj_some_some`, `connected_panGraph`, `not_isAcyclic_panGraph`, `panGraph_ne_top`,
  `connected_diamondGraph`, `diamondGraphIsoTopSdiffEdgeZeroTwo`,
  `diamondGraphIsoJoinUnitPathGraphThree`, `diamondGraphIsoConeOfPathThree`
- Induced bridges: `nonempty_embedding_iff_exists_induce_iso`, `exists_proper_induce_iso_iff`,
  `not_surjective_embedding_iff_card_lt`, `exists_proper_induce_iso_iff_card_lt`,
  `isEmpty_embedding_iff_isEmpty_iso_and_proper_induce`
- Predicate & families: `IsPanDiamondFree`, `isPanDiamondFree_def`,
  `IsPanDiamondFree.of_embedding`, `IsPanDiamondFree.induce`, `Iso.isPanDiamondFree_iff`,
  `isPanDiamondFree_iff_isEmpty_iso_and_proper_induce`, `IsAcyclic.isPanDiamondFree`,
  `IsTree.isPanDiamondFree`, `isPanDiamondFree_cycleGraph`, `isPanDiamondFree_top`,
  `isPanDiamondFree_completeBipartiteGraph`
- Classification: `isPanDiamondFree_classification`, `isPanDiamondFree_iff`
- Witnesses: `isPanDiamondFree_completeBipartiteGraph_two_three`,
  `isPanDiamondFree_cycleGraph_five`, `isPanDiamondFree_top_fin_four`,
  `not_isPanDiamondFree_panGraph`,
  `not_isPanDiamondFree_diamondGraph`, `isEmpty_diamondGraph_embedding_panGraph_three`,
  `isEmpty_panGraph_embedding_diamondGraph`, `panGraph_three_not_classified`,
  `diamondGraph_not_classified`, `isPanDiamondFree_cycleGraph_three_sum_bot_unit`,
  `not_connected_cycleGraph_three_sum_bot_unit`, `cycleGraph_three_sum_bot_unit_not_classified`,
  `top_nat_not_classified`

## References

* Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein, et al.,
  *Total Difference Labeling of Regular Infinite Graphs*, arXiv:2107.11706 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Pan graphs and the diamond graph -/

section PanAndDiamond

/-- The *pan graph* (or *tadpole graph*) on `Option (Fin n)`: `cycleGraph n` on `some i`, plus a
pendant leaf `none` adjacent solely to `some i` with `i.val = 0`. -/
def panGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some i => i.val = 0
    | some i, none => i.val = 0
    | some i, some j => (cycleGraph n).Adj i j
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> first | exact h | exact (cycleGraph n).adj_symm h⟩
  loopless := ⟨fun u h ↦ by
    cases u with | none => exact h | some i => exact (cycleGraph n).irrefl h⟩

/-- Decidable adjacency instance for `SimpleGraph.panGraph`. -/
instance instDecidableRelPanGraph (n : ℕ) : DecidableRel (panGraph n).Adj
  | none, none => inferInstanceAs (Decidable False)
  | none, some i => inferInstanceAs (Decidable (i.val = 0))
  | some i, none => inferInstanceAs (Decidable (i.val = 0))
  | some i, some j => inferInstanceAs (Decidable ((cycleGraph n).Adj i j))

/-- Definitional expansion of `SimpleGraph.panGraph`. -/
lemma panGraph_def (n : ℕ) :
    panGraph n =
      { Adj := fun u v ↦ match u, v with
          | none, none => False | none, some i => i.val = 0
          | some i, none => i.val = 0 | some i, some j => (cycleGraph n).Adj i j
        symm := ⟨fun u v h ↦ by
          cases u <;> cases v <;> first | exact h | exact (cycleGraph n).adj_symm h⟩
        loopless := ⟨fun u h ↦ by
          cases u with | none => exact h | some i => exact (cycleGraph n).irrefl h⟩ } := rfl

/-- `none` is not adjacent to itself in `panGraph n`. -/
theorem panGraph_adj_none_none {n : ℕ} : ¬ (panGraph n).Adj none none := id

/-- Adjacency between `none` and `some i` in `panGraph n`. -/
@[simp, grind =] theorem panGraph_adj_none_some {n : ℕ} {i : Fin n} :
    (panGraph n).Adj none (some i) ↔ i.val = 0 := Iff.rfl

/-- Adjacency between `some i` and `none` in `panGraph n`. -/
@[simp, grind =] theorem panGraph_adj_some_none {n : ℕ} {i : Fin n} :
    (panGraph n).Adj (some i) none ↔ i.val = 0 := Iff.rfl

/-- Adjacency between `some i` and `some j` in `panGraph n`. -/
@[simp, grind =] theorem panGraph_adj_some_some {n : ℕ} {i j : Fin n} :
    (panGraph n).Adj (some i) (some j) ↔ (cycleGraph n).Adj i j := Iff.rfl

/-- General adjacency characterization of `SimpleGraph.panGraph`. -/
theorem panGraph_adj {n : ℕ} {u v : Option (Fin n)} :
    (panGraph n).Adj u v ↔
      (∃ i : Fin n, u = none ∧ v = some i ∧ i.val = 0) ∨
      (∃ i : Fin n, u = some i ∧ v = none ∧ i.val = 0) ∨
      (∃ i j : Fin n, u = some i ∧ v = some j ∧ (cycleGraph n).Adj i j) := by
  cases u <;> cases v <;> simp

/-- Every pan graph `panGraph n` is connected. -/
theorem connected_panGraph (n : ℕ) : (panGraph n).Connected where
  preconnected u v := by
    let emb : cycleGraph n ↪g panGraph n :=
      { toFun := some, inj' := Option.some_injective _, map_rel_iff' := Iff.rfl }
    cases n with
    | zero =>
      rcases u with _ | i; swap; · exact i.elim0
      rcases v with _ | j; swap; · exact j.elim0
      exact Reachable.rfl
    | succ k =>
      have h0 : (panGraph (k + 1)).Adj none (some (0 : Fin (k + 1))) := by simp
      have to_none : ∀ x : Option (Fin (k + 1)), (panGraph (k + 1)).Reachable none x
        | none => Reachable.rfl
        | some i => h0.reachable.trans ((preconnected_cycleGraph (0 : Fin (k + 1)) i).map emb.toHom)
      exact (to_none u).symm.trans (to_none v)
  nonempty := ⟨none⟩

/-- For `n ≥ 3`, `panGraph n` contains `cycleGraph n` and is therefore not acyclic. -/
theorem not_isAcyclic_panGraph {n : ℕ} (hn : 3 ≤ n) : ¬ (panGraph n).IsAcyclic := fun hacyc ↦ by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let emb : cycleGraph (k + 3) ↪g panGraph (k + 3) :=
    { toFun := some, inj' := Option.some_injective _, map_rel_iff' := Iff.rfl }
  exact (hacyc.embedding emb) (cycleGraph.cycle k) cycleGraph.isCycle_cycle

/-- For `n ≥ 2`, `panGraph n` is not complete (`none` and `some ⟨1, _⟩` are non-adjacent). -/
theorem panGraph_ne_top {n : ℕ} (hn : 2 ≤ n) : panGraph n ≠ ⊤ :=
  ne_top_iff_exists_not_adj.mpr ⟨none, some ⟨1, by omega⟩, by simp, by simp⟩

/-- `SimpleGraph.diamondGraph` is connected. -/
theorem connected_diamondGraph : diamondGraph.Connected where
  preconnected u v := by
    have hreach (x : Fin 4) : diamondGraph.Reachable 1 x := by
      fin_cases x
      · exact (by decide : diamondGraph.Adj 1 0).reachable
      · exact Reachable.rfl
      · exact (by decide : diamondGraph.Adj 1 2).reachable
      · exact (by decide : diamondGraph.Adj 1 3).reachable
    exact (hreach u).symm.trans (hreach v)
  nonempty := ⟨0⟩

/-- `diamondGraph` (`⊤ \ edge 0 3`) is isomorphic to `⊤ \ edge 0 2` on `Fin 4`. -/
def diamondGraphIsoTopSdiffEdgeZeroTwo :
    diamondGraph ≃g (⊤ \ SimpleGraph.edge (0 : Fin 4) 2) where
  toEquiv := Equiv.swap (2 : Fin 4) 3
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> simp [diamondGraph_adj, edge_adj, Equiv.swap_apply_def]

@[simp] theorem diamondGraphIsoTopSdiffEdgeZeroTwo_apply (u : Fin 4) :
    diamondGraphIsoTopSdiffEdgeZeroTwo u = Equiv.swap (2 : Fin 4) 3 u := rfl

@[simp] theorem diamondGraphIsoTopSdiffEdgeZeroTwo_symm_apply (u : Fin 4) :
    diamondGraphIsoTopSdiffEdgeZeroTwo.symm u = Equiv.swap (2 : Fin 4) 3 u := rfl

/-- `diamondGraph` is isomorphic to the join `((⊥ : SimpleGraph Unit) ⊕g (pathGraph 3)ᶜ)ᶜ`. -/
def diamondGraphIsoJoinUnitPathGraphThree :
    diamondGraph ≃g ((⊥ : SimpleGraph Unit) ⊕g (pathGraph 3)ᶜ)ᶜ where
  toEquiv :=
    { toFun := fun | 0 => .inr 0 | 1 => .inr 1 | 2 => .inl () | 3 => .inr 2
      invFun := fun | .inl () => 2 | .inr 0 => 0 | .inr 1 => 1 | .inr 2 => 3
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by cases x with | inl u => cases u; rfl | inr i => fin_cases i <;> rfl }
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> simp [compl_adj, sum_adj, pathGraph_adj]

@[simp] theorem diamondGraphIsoJoinUnitPathGraphThree_apply (u : Fin 4) :
    diamondGraphIsoJoinUnitPathGraphThree u =
      match u with | 0 => .inr 0 | 1 => .inr 1 | 2 => .inl () | 3 => .inr 2 := rfl

/-- Any cone graph `C` on `Option (Fin 3)` over `pathGraph 3` (apex `none` adjacent to every
`some i`, base matching `pathGraph 3`) is isomorphic to `diamondGraph`. -/
def diamondGraphIsoConeOfPathThree (C : SimpleGraph (Option (Fin 3)))
    (hap : ∀ i : Fin 3, C.Adj none (some i))
    (hbase : ∀ i j : Fin 3, C.Adj (some i) (some j) ↔ (pathGraph 3).Adj i j) :
    diamondGraph ≃g C where
  toEquiv :=
    { toFun := fun | 0 => some 0 | 1 => some 1 | 2 => none | 3 => some 2
      invFun := fun | none => 2 | some 0 => 0 | some 1 => 1 | some 2 => 3
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by cases x with | none => rfl | some i => fin_cases i <;> rfl }
  map_rel_iff' {u v} := by
    have hap' (i : Fin 3) : C.Adj (some i) none := (hap i).symm
    fin_cases u <;> fin_cases v <;> simp [diamondGraph_adj, hap, hap', hbase, pathGraph_adj]

@[simp] theorem diamondGraphIsoConeOfPathThree_apply (C : SimpleGraph (Option (Fin 3)))
    (hap : ∀ i : Fin 3, C.Adj none (some i))
    (hbase : ∀ i j : Fin 3, C.Adj (some i) (some j) ↔ (pathGraph 3).Adj i j) (u : Fin 4) :
    diamondGraphIsoConeOfPathThree C hap hbase u =
      match u with | 0 => some 0 | 1 => some 1 | 2 => none | 3 => some 2 := rfl

end PanAndDiamond

/-! ### Induced-subgraph embedding bridges -/

section InducedBridges

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `H` embeds as an induced subgraph of `G` iff some `S : Set V` satisfies `G.induce S ≃g H`. -/
theorem nonempty_embedding_iff_exists_induce_iso :
    Nonempty (H ↪g G) ↔ ∃ S : Set V, Nonempty (G.induce S ≃g H) :=
  ⟨fun ⟨f⟩ ↦ ⟨Set.range f, ⟨f.isoInduceRange.symm⟩⟩,
   fun ⟨S, ⟨e⟩⟩ ↦ ⟨(Embedding.induce S).comp e.symm.toEmbedding⟩⟩

/-- Some proper `S ≠ Set.univ` satisfies `G.induce S ≃g H` iff some `f : H ↪g G` is not
surjective. -/
theorem exists_proper_induce_iso_iff :
    (∃ S : Set V, S ≠ Set.univ ∧ Nonempty (G.induce S ≃g H)) ↔
      ∃ f : H ↪g G, ¬ Function.Surjective f := by
  refine ⟨fun ⟨S, hS, ⟨e⟩⟩ ↦ ⟨(Embedding.induce S).comp e.symm.toEmbedding, fun hs ↦ hS ?_⟩,
    fun ⟨f, hns⟩ ↦ ⟨Set.range f, fun h ↦ hns (Set.range_eq_univ.mp h), ⟨f.isoInduceRange.symm⟩⟩⟩
  ext v; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩; obtain ⟨w, hw⟩ :=
      hs v; exact hw ▸ (e.symm w).property

/-- Between finite graphs, `f : H ↪g G` is non-surjective iff `Fintype.card W < Fintype.card V`. -/
theorem not_surjective_embedding_iff_card_lt [Fintype V] [Fintype W] (f : H ↪g G) :
    ¬ Function.Surjective f ↔ Fintype.card W < Fintype.card V := by
  have hle : Fintype.card W ≤ Fintype.card V := Fintype.card_le_of_injective f f.injective
  have hiff : Function.Surjective f ↔ Fintype.card W = Fintype.card V :=
    ⟨fun hs ↦ ((Fintype.bijective_iff_injective_and_card f).mp ⟨f.injective, hs⟩).2,
     fun hc ↦ ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hc⟩).2⟩
  rw [hiff]; omega

/-- Between finite graphs, a proper induced subgraph isomorphic to `H` exists iff `H` embeds into
`G` and `Fintype.card W < Fintype.card V`. -/
theorem exists_proper_induce_iso_iff_card_lt [Fintype V] [Fintype W] :
    (∃ S : Set V, S ≠ Set.univ ∧ Nonempty (G.induce S ≃g H)) ↔
      Nonempty (H ↪g G) ∧ Fintype.card W < Fintype.card V := by
  rw [exists_proper_induce_iso_iff]
  exact ⟨fun ⟨f, hns⟩ ↦ ⟨⟨f⟩, (not_surjective_embedding_iff_card_lt f).mp hns⟩,
    fun ⟨⟨f⟩, hlt⟩ ↦ ⟨f, (not_surjective_embedding_iff_card_lt f).mpr hlt⟩⟩

/-- Forbidding `H ↪g G` splits into forbidding `G ≃g H` and every proper induced copy. -/
theorem isEmpty_embedding_iff_isEmpty_iso_and_proper_induce :
    IsEmpty (H ↪g G) ↔
      IsEmpty (G ≃g H) ∧ ∀ S : Set V, S ≠ Set.univ → IsEmpty (G.induce S ≃g H) := by
  rw [← not_nonempty_iff, nonempty_embedding_iff_exists_induce_iso]
  let huniv : G.induce Set.univ ≃g G := { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
  refine ⟨fun h ↦ ⟨⟨fun e ↦ h ⟨Set.univ, ⟨huniv.trans e⟩⟩⟩, fun S _ ↦ ⟨fun e ↦ h ⟨S, ⟨e⟩⟩⟩⟩, ?_⟩
  rintro ⟨hiso, hprop⟩ ⟨S, ⟨e⟩⟩
  by_cases hS : S = Set.univ
  · subst hS; exact hiso.false (huniv.symm.trans e)
  · exact (hprop S hS).false e

end InducedBridges

/-! ### Pan- and diamond-free graphs and unconditional sufficiency -/

section PanDiamondFreePredicate

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is *pan- and diamond-free* if it avoids induced `panGraph n` (`n ≥ 3`) and
`diamondGraph`. -/
def IsPanDiamondFree (G : SimpleGraph V) : Prop :=
  (∀ n : ℕ, 3 ≤ n → IsEmpty (panGraph n ↪g G)) ∧ IsEmpty (diamondGraph ↪g G)

/-- Definitional characterization of `SimpleGraph.IsPanDiamondFree`. -/
theorem isPanDiamondFree_def (G : SimpleGraph V) :
    G.IsPanDiamondFree ↔
      (∀ n : ℕ, 3 ≤ n → IsEmpty (panGraph n ↪g G)) ∧ IsEmpty (diamondGraph ↪g G) := Iff.rfl

/-- Being pan- and diamond-free is hereditary under induced graph embeddings. -/
theorem IsPanDiamondFree.of_embedding (hG : G.IsPanDiamondFree) (f : H ↪g G) :
    H.IsPanDiamondFree :=
  ⟨fun n hn ↦ ⟨fun e ↦ (hG.1 n hn).false (f.comp e)⟩, ⟨fun e ↦ hG.2.false (f.comp e)⟩⟩

/-- Every induced subgraph of a pan- and diamond-free graph is pan- and diamond-free. -/
theorem IsPanDiamondFree.induce (hG : G.IsPanDiamondFree) (S : Set V) :
    (G.induce S).IsPanDiamondFree := hG.of_embedding (Embedding.induce S)

/-- Isomorphic graphs are pan- and diamond-free together. -/
theorem Iso.isPanDiamondFree_iff (e : G ≃g H) : G.IsPanDiamondFree ↔ H.IsPanDiamondFree :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Equivalent formulation forbidding global isomorphisms and proper induced subgraphs. -/
theorem isPanDiamondFree_iff_isEmpty_iso_and_proper_induce :
    G.IsPanDiamondFree ↔
      (∀ n : ℕ, 3 ≤ n → IsEmpty (G ≃g panGraph n) ∧
        ∀ S : Set V, S ≠ Set.univ → IsEmpty (G.induce S ≃g panGraph n)) ∧
      (IsEmpty (G ≃g diamondGraph) ∧
        ∀ S : Set V, S ≠ Set.univ → IsEmpty (G.induce S ≃g diamondGraph)) := by
  simp only [isPanDiamondFree_def, isEmpty_embedding_iff_isEmpty_iso_and_proper_induce]

/-- Every acyclic simple graph (forest) is pan- and diamond-free. -/
theorem IsAcyclic.isPanDiamondFree (hG : G.IsAcyclic) : G.IsPanDiamondFree :=
  ⟨fun _ hn ↦ ⟨fun e ↦ not_isAcyclic_panGraph hn (hG.embedding e)⟩,
   ⟨fun e ↦ not_isAcyclic_diamondGraph (hG.embedding e)⟩⟩

/-- Every tree is pan- and diamond-free. -/
theorem IsTree.isPanDiamondFree (hG : G.IsTree) : G.IsPanDiamondFree :=
  hG.isAcyclic.isPanDiamondFree

private lemma cycleGraph_adj_mk {n : ℕ} (hn : 3 ≤ n) {a b : ℕ}
    (ha : a < n) (hb : b < n) (h : b = (a + 1) % n) : (cycleGraph n).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  have : NeZero n := ⟨by omega⟩
  have heq : (⟨a, ha⟩ : Fin n) + 1 = ⟨b, hb⟩ := by
    ext; dsimp; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]; exact h.symm
  rw [← heq]; exact TauCeti.cycleGraph_adj_add_one hn ⟨a, ha⟩

/-- Every cycle graph `cycleGraph m` (for arbitrary `m : ℕ`) is pan- and diamond-free. -/
theorem isPanDiamondFree_cycleGraph (m : ℕ) : (cycleGraph m).IsPanDiamondFree := by
  refine ⟨fun n hn ↦ ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · have h1 : (panGraph n).Adj (some ⟨0, by omega⟩) (some ⟨1, by omega⟩) :=
      cycleGraph_adj_mk hn (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
    have h2 : (panGraph n).Adj (some ⟨0, by omega⟩) (some ⟨n - 1, by omega⟩) :=
      (cycleGraph_adj_mk hn (by omega) (by omega)
        (by rw [show n - 1 + 1 = n by omega, Nat.mod_self])).symm
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj
      (f.map_rel_iff.mpr (by simp : (panGraph n).Adj (some ⟨0, by omega⟩) none))
      (f.map_rel_iff.mpr h1) (f.map_rel_iff.mpr h2) with h | h | h
    · cases f.injective h
    · have hv := congrArg Fin.val (Option.some.inj (f.injective h)); dsimp only at hv; omega
    · cases f.injective h
  · rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj
      (f.map_rel_iff.mpr (by decide : diamondGraph.Adj 1 0))
      (f.map_rel_iff.mpr (by decide : diamondGraph.Adj 1 2))
      (f.map_rel_iff.mpr (by decide : diamondGraph.Adj 1 3)) with h | h | h <;>
      exact absurd (f.injective h) (by decide)

/-- Every complete graph `⊤ : SimpleGraph V` is pan- and diamond-free. -/
theorem isPanDiamondFree_top (V : Type*) : (⊤ : SimpleGraph V).IsPanDiamondFree :=
  ⟨fun n hn ↦ ⟨fun f ↦ by
    have : (panGraph n).Adj none (some ⟨1, by omega⟩) := f.map_rel_iff.mp (f.injective.ne (by simp))
    simp at this⟩,
   ⟨fun f ↦ not_adj_diamondGraph_zero_three (f.map_rel_iff.mp (f.injective.ne (by decide)))⟩⟩

/-- Every complete bipartite graph `completeBipartiteGraph A B` is pan- and diamond-free. -/
theorem isPanDiamondFree_completeBipartiteGraph (A B : Type*) :
    (completeBipartiteGraph A B).IsPanDiamondFree := by
  have flip {x y : A ⊕ B} : (completeBipartiteGraph A B).Adj x y ↔ x.isLeft ≠ y.isLeft := by
    cases x <;> cases y <;> simp
  refine ⟨fun n hn ↦ ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · have h1 : (panGraph n).Adj (some ⟨0, by omega⟩) (some ⟨1, by omega⟩) :=
      cycleGraph_adj_mk hn (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
    have h2 : (panGraph n).Adj (some ⟨1, by omega⟩) (some ⟨2, by omega⟩) :=
      cycleGraph_adj_mk hn (by omega) (by omega) (by rw [Nat.mod_eq_of_lt (by omega)])
    have e0 := flip.mp (f.map_rel_iff.mpr (by simp : (panGraph n).Adj none (some ⟨0, by omega⟩)))
    have e1 := flip.mp (f.map_rel_iff.mpr h1); have e2 := flip.mp (f.map_rel_iff.mpr h2)
    have e02 : (completeBipartiteGraph A B).Adj (f none) (f (some ⟨2, by omega⟩)) := by
      rw [flip]; grind
    have h20 : (⟨2, by omega⟩ : Fin n).val = 0 := f.map_rel_iff.mp e02
    dsimp only at h20; omega
  · have e01 := flip.mp (f.map_rel_iff.mpr (by decide : diamondGraph.Adj 0 1))
    have e12 := flip.mp (f.map_rel_iff.mpr (by decide : diamondGraph.Adj 1 2))
    have e20 := flip.mp (f.map_rel_iff.mpr (by decide : diamondGraph.Adj 2 0))
    grind

end PanDiamondFreePredicate

/-! ### Shortest-cycle helpers and Lorenzini's structural classification -/

section Classification

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_adj_mem_notMem (hG : G.Connected) {S : Set V}
    (hS : S.Nonempty) (hSn : S ≠ Set.univ) : ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
  classical
  obtain ⟨u₀, hu₀⟩ := hS
  have ⟨v₀, hv₀⟩ : ∃ v, v ∉ S := by
    by_contra h; push Not at h; exact hSn (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨p⟩ := hG.preconnected u₀ v₀
  have aux : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∉ S → ∃ u ∈ S, ∃ w ∉ S, G.Adj u w := by
    intro a b q; induction q with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons x y _ hxy _ ih =>
      intro hx hz; by_cases hy : y ∈ S; · exact ih hy hz
      · exact ⟨x, hx, y, hy, hxy⟩
  exact aux p hu₀ hv₀

private lemma fin_sub_add_sub {m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    (j - i).val + (i - j).val = m := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr hlt.le), Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]
    omega
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt), Fin.sub_val_of_le (Fin.le_def.mpr hgt.le)]
    omega

private lemma fin_add_one_zero {k : ℕ} [NeZero k] (t : Fin k) (hk : 1 < k) (h : t.val + 1 = k) :
    (t + 1).val = 0 := by rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk, h, Nat.mod_self]

private lemma fin_add_one_succ {k : ℕ} [NeZero k] (t : Fin k) (hk : 1 < k) (h : t.val + 1 < k) :
    (t + 1).val = t.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

private lemma fin_add_mk_succ {m : ℕ} [NeZero m] (i : Fin m) {t : ℕ} (ht : t + 1 < m) :
    i + ⟨t + 1, ht⟩ = (i + ⟨t, by omega⟩) + 1 := by
  rw [show (⟨t + 1, ht⟩ : Fin m) = ⟨t, by omega⟩ + 1 from
    Fin.ext (fin_add_one_succ (⟨t, by omega⟩ : Fin m) (by omega) ht).symm, add_assoc]

private lemma girth_le_of_adj_seq {k : ℕ} [NeZero k] (hk : 3 ≤ k) (g : Fin k → V)
    (hinj : Function.Injective g) (hadj : ∀ t : Fin k, G.Adj (g t) (g (t + 1))) :
    G.girth ≤ k := by
  have hcopy : cycleGraph k ⊑ G := ⟨⟨⟨g, fun {a b} hab ↦ by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
    · exact hadj a
    · exact (hadj b).symm⟩, hinj⟩⟩
  obtain ⟨_, p, hp, hlen⟩ := (cycleGraph_isContained_iff (by omega : 2 < k)).mp hcopy
  exact hlen ▸ hp.girth_le_length

private lemma exists_cycleGraph_embedding_of_girth (hna : ¬ G.IsAcyclic) :
    Nonempty (cycleGraph G.girth ↪g G) := by
  obtain ⟨u₀, c, hc, hm_eq⟩ := exists_girth_eq_length.mpr hna
  set m := G.girth
  have hm3 : 3 ≤ m := by rw [hm_eq]; exact hc.three_le_length
  have : NeZero m := ⟨by omega⟩
  let f : Fin m → V := fun i ↦ c.getVert i.val
  have hfinj : Function.Injective f := fun i j hij ↦
    Fin.ext <| hc.getVert_injOn' (by simp; omega) (by simp; omega) hij
  have hfstep : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 = m
    · simpa [f, fin_add_one_zero i (by omega) hlast, show i.val = c.length - 1 by omega] using
        c.adj_penultimate hc.not_nil
    · simpa [f, fin_add_one_succ i (by omega) (by omega)] using
        c.adj_getVert_succ (by omega : i.val < c.length)
  refine ⟨{ toFun := f, inj' := hfinj, map_rel_iff' := fun {i j} ↦ ⟨fun hadj ↦ ?_, fun hcg ↦ ?_⟩ }⟩
  · by_contra hnc
    have hne : i ≠ j := fun h ↦ G.irrefl (h ▸ hadj)
    set d := (j - i).val
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ sub_ne_zero.mpr hne.symm (Fin.ext h)
    have hd_ne1 : d ≠ 1 := fun h ↦ hnc (cycleGraph_adj'.mpr (.inr h))
    have hd_sum := fin_sub_add_sub hne
    have hd_ne_last : (i - j).val ≠ 1 := fun h ↦ hnc (cycleGraph_adj'.mpr (.inl h))
    set k := d + 1; have : NeZero k := ⟨by omega⟩
    let g : Fin k → V := fun t ↦ f (i + ⟨t.val, by omega⟩)
    have hginj : Function.Injective g := fun a b hab ↦
      Fin.ext (congrArg (Fin.val : Fin m → ℕ) (add_left_cancel (hfinj hab)))
    have hgadj : ∀ t : Fin k, G.Adj (g t) (g (t + 1)) := fun t ↦ by
      have hlt : (t + 1).val < k := (t + 1).isLt
      by_cases hlast : t.val + 1 = k
      · have hgt : g t = f j := by simp [g, show (⟨t.val, by omega⟩ : Fin m) = j - i from
          Fin.ext (by dsimp [d]; omega)]
        have hgt1 : g (t + 1) = f i := by simp [g, show (⟨(t + 1).val, by omega⟩ : Fin m) = 0 from
          Fin.ext (fin_add_one_zero t (by omega) hlast)]
        rw [hgt, hgt1]; exact hadj.symm
      · change G.Adj (f (i + ⟨t.val, by omega⟩)) (f (i + ⟨(t + 1).val, by omega⟩))
        rw [show (⟨(t + 1).val, by omega⟩ : Fin m) = ⟨t.val + 1, by omega⟩ from
          Fin.ext (fin_add_one_succ t (by omega) (by omega)), fin_add_mk_succ i (by omega)]
        exact hfstep _
    have hle := girth_le_of_adj_seq (by omega : 3 ≤ k) g hginj hgadj; omega
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcg with rfl | rfl
    · exact hfstep i
    · exact (hfstep j).symm

private def panGraphEmbeddingOfCycle {m : ℕ} (hm3 : 3 ≤ m) (f : cycleGraph m ↪g G) {w : V}
    (hw : w ∉ Set.range f) (i₀ : Fin m) (huniq : ∀ j : Fin m, G.Adj w (f j) ↔ j = i₀) :
    panGraph m ↪g G where
  toFun | none => w | some j => f (j + i₀)
  inj' u v huv := by
    cases u <;> cases v
    · rfl
    · exact (hw ⟨_, huv.symm⟩).elim
    · exact (hw ⟨_, huv⟩).elim
    · exact congrArg some (add_right_cancel (f.injective huv))
  map_rel_iff' {u v} := by
    have : NeZero m := ⟨by omega⟩
    have key (j : Fin m) : j + i₀ = i₀ ↔ j.val = 0 :=
      ⟨fun h ↦ congrArg Fin.val (add_right_cancel (by simpa using h : j + i₀ = 0 + i₀)),
       fun h ↦ by rw [show j = 0 from Fin.ext h]; simp⟩
    cases u with
    | none => cases v with
      | none => simp
      | some j => change G.Adj w (f (j + i₀)) ↔ j.val = 0; rw [huniq, key]
    | some j => cases v with
      | none => change G.Adj (f (j + i₀)) w ↔ j.val = 0; rw [adj_comm, huniq, key]
      | some k =>
        change G.Adj (f (j + i₀)) (f (k + i₀)) ↔ (cycleGraph m).Adj j k
        rw [f.map_rel_iff, cycleGraph_adj', cycleGraph_adj']; simp [add_sub_add_right_eq_sub]

private lemma le_arc_add_two_of_girth {m : ℕ} (hm : G.girth = m) (hm3 : 3 ≤ m)
    (f : cycleGraph m ↪g G) {w : V} (hw : w ∉ Set.range f)
    {i j : Fin m} (hwi : G.Adj w (f i)) (hwj : G.Adj w (f j)) (hne : i ≠ j) :
    m ≤ (j - i).val + 2 := by
  have : NeZero m := ⟨by omega⟩
  set d := (j - i).val
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h ↦ sub_ne_zero.mpr hne.symm (Fin.ext h)
  by_contra! hlt
  set k := d + 2; have : NeZero k := ⟨by omega⟩
  let g : Fin k → V := fun t ↦ if ht : t.val = 0 then w else f (i + ⟨t.val - 1, by omega⟩)
  have hginj : Function.Injective g := fun a b hab ↦ by
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact (hw ⟨_, hab.symm⟩).elim
    · simp only [g, ha, hb, ↓reduceDIte] at hab; exact (hw ⟨_, hab⟩).elim
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have hfin : a.val - 1 = b.val - 1 :=
        congrArg (Fin.val : Fin m → ℕ) (add_left_cancel (f.injective hab))
      exact Fin.ext (by omega)
  have hgadj : ∀ t : Fin k, G.Adj (g t) (g (t + 1)) := fun t ↦ by
    by_cases ht0 : t.val = 0
    · have ht1 : (t + 1).val = 1 := by simpa [ht0] using fin_add_one_succ t (by omega) (by omega)
      simp only [g, ht0, ht1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self]
      have : (⟨0, by omega⟩ : Fin m) = 0 := rfl; simpa [this] using hwi
    · by_cases hlast : t.val + 1 = k
      · simp only [g, ht0, fin_add_one_zero t (by omega) hlast, ↓reduceDIte]
        rw [show (⟨t.val - 1, by omega⟩ : Fin m) = j - i from Fin.ext (by dsimp [d]; omega),
          add_sub_cancel]; exact hwj.symm
      · have ht1 : (t + 1).val = t.val + 1 := fin_add_one_succ t (by omega) (by omega)
        have hg1 : g t = f (i + ⟨t.val - 1, by omega⟩) := by simp only [g, ht0, ↓reduceDIte]
        have hg2 : g (t + 1) = f (i + ⟨(t.val - 1) + 1, by omega⟩) := by
          simp only [g, show (t + 1).val ≠ 0 by omega, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp; omega)
        rw [hg1, hg2, fin_add_mk_succ i (by omega)]
        exact f.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one hm3 _)
  have hle := girth_le_of_adj_seq (by omega : 3 ≤ k) g hginj hgadj; omega

private def panGraphFourEmbedding {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d) (hac_ne : a ≠ c) (hbd_ne : b ≠ d)
    (hea : G.Adj e a) (heb : ¬ G.Adj e b) (hec : ¬ G.Adj e c) (hed : ¬ G.Adj e d) :
    panGraph 4 ↪g G := by
  let fn : Option (Fin 4) → V
    | none => e | some 0 => a | some 1 => b | some 2 => c | some 3 => d
  have hinj : Function.Injective fn := fun u v huv ↦ by
    have hne : e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d :=
      ⟨hea.ne, fun h ↦ hec (h ▸ hbc), fun h ↦ hac (h ▸ hea.symm), fun h ↦ hec (h ▸ hcd.symm)⟩
    rcases u with _ | ⟨_ | _ | _ | _ | _, hi⟩ <;> rcases v with _ | ⟨_ | _ | _ | _ | _, hj⟩ <;>
      first | rfl | omega | (dsimp only [fn] at huv; grind)
  refine ⟨⟨fn, hinj⟩, fun {u v} ↦ ?_⟩
  have h24 : (-2 : Fin 4) ≠ 1 := by decide
  have h34 : (-3 : Fin 4) = 1 := by decide
  have : ¬ G.Adj b e ∧ ¬ G.Adj c e ∧ ¬ G.Adj d e ∧ ¬ G.Adj c a ∧ ¬ G.Adj d b :=
    ⟨fun h ↦ heb h.symm, fun h ↦ hec h.symm, fun h ↦ hed h.symm, fun h ↦ hac h.symm,
     fun h ↦ hbd h.symm⟩
  rcases u with _ | ⟨_ | _ | _ | _ | _, hi⟩ <;> rcases v with _ | ⟨_ | _ | _ | _ | _, hj⟩ <;>
    first | omega | simp [fn, hea, hea.symm, heb, hec, hed, hab, hab.symm, hbc, hbc.symm, hcd,
      hcd.symm, hda, hda.symm, hac, hbd, this.1, this.2.1, this.2.2.1, this.2.2.2.1,
      this.2.2.2.2, cycleGraph_adj, h24, h34]

private def panGraphThreeEmbedding {a b c e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hea : G.Adj e a) (heb : ¬ G.Adj e b) (hec : ¬ G.Adj e c) : panGraph 3 ↪g G := by
  let fn : Option (Fin 3) → V | none => e | some 0 => a | some 1 => b | some 2 => c
  have hinj : Function.Injective fn := fun u v huv ↦ by
    have hne : e ≠ a ∧ e ≠ b ∧ e ≠ c :=
      ⟨hea.ne, fun h ↦ hec (h ▸ hbc), fun h ↦ heb (h ▸ hbc.symm)⟩
    rcases u with _ | ⟨_ | _ | _ | _, hi⟩ <;> rcases v with _ | ⟨_ | _ | _ | _, hj⟩ <;>
      first | rfl | omega | (dsimp only [fn] at huv; grind)
  refine ⟨⟨fn, hinj⟩, fun {u v} ↦ ?_⟩
  have h23 : (-2 : Fin 3) = 1 := by decide
  have : ¬ G.Adj b e ∧ ¬ G.Adj c e := ⟨fun h ↦ heb h.symm, fun h ↦ hec h.symm⟩
  rcases u with _ | ⟨_ | _ | _ | _, hi⟩ <;> rcases v with _ | ⟨_ | _ | _ | _, hj⟩ <;>
    first | omega | simp [fn, hea, hea.symm, heb, hec, this.1, this.2, hab, hab.symm, hbc,
      hbc.symm, hca, hca.symm, cycleGraph_adj, h23]

private def diamondGraphEmbedding {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hbd : G.Adj b d) (hcd : G.Adj c d) (had : ¬ G.Adj a d) (had_ne : a ≠ d) :
    diamondGraph ↪g G := by
  let fn : Fin 4 → V | 0 => a | 1 => b | 2 => c | 3 => d
  have hinj : Function.Injective fn := fun u v huv ↦ by
    rcases u with ⟨_ | _ | _ | _ | _, hi⟩ <;> rcases v with ⟨_ | _ | _ | _ | _, hj⟩ <;>
      first | rfl | omega | (dsimp only [fn] at huv; grind)
  refine ⟨⟨fn, hinj⟩, fun {u v} ↦ ?_⟩
  have had' : ¬ G.Adj d a := fun h ↦ had h.symm
  rcases u with ⟨_ | _ | _ | _ | _, hi⟩ <;> rcases v with ⟨_ | _ | _ | _ | _, hj⟩ <;>
    first | omega | simp [fn, hab, hab.symm, hac, hac.symm, hbc, hbc.symm, hbd, hbd.symm,
      hcd, hcd.symm, had, had']

private lemma case_girth_ge_five (hG : G.Connected) {m : ℕ} (hm : G.girth = m) (hm5 : 5 ≤ m)
    (hpan : IsEmpty (panGraph m ↪g G)) (f : cycleGraph m ↪g G) :
    Nonempty (G ≃g cycleGraph m) := by
  have hrange : Set.range f = Set.univ := by
    by_contra hne_univ
    obtain ⟨u, ⟨i₀, rfl⟩, w, hw, hadj⟩ :=
      exists_adj_mem_notMem hG ⟨f ⟨0, by omega⟩, Set.mem_range_self _⟩ hne_univ
    have huniq : ∀ j : Fin m, G.Adj w (f j) ↔ j = i₀ := fun j ↦
      ⟨fun hwj ↦ by
        by_contra hne_ij
        have h1 := le_arc_add_two_of_girth hm (by omega) f hw hadj.symm hwj (Ne.symm hne_ij)
        have h2 := le_arc_add_two_of_girth hm (by omega) f hw hwj hadj.symm hne_ij
        have hsum := fin_sub_add_sub (Ne.symm hne_ij); omega,
       fun hj ↦ hj ▸ hadj.symm⟩
    exact hpan.false (panGraphEmbeddingOfCycle (by omega) f hw i₀ huniq)
  exact ⟨(RelIso.symm
    { toEquiv := Equiv.ofBijective f ⟨f.injective, Set.range_eq_univ.mp hrange⟩
      map_rel_iff' := f.map_rel_iff' })⟩

private lemma not_triangle_of_girth_four (hm : G.girth = 4) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj c a := fun hca ↦ by
  have hc : (Walk.cons hab (.cons hbc (.cons hca .nil))).IsCycle :=
    (Walk.isCycle_def _).mpr ⟨⟨by simp [hab.ne, hab.ne', hbc.ne, hca.ne, hca.ne']⟩,
      by simp, by simp [hab.ne', hbc.ne, hca.ne]⟩
  have hle := hc.girth_le_length; simp [hm] at hle

private lemma no_edge_of_cross {A B : Finset V} (hB : B.Nonempty)
    (hcross : ∀ u ∈ A, ∀ t ∈ B, G.Adj u t)
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ G.Adj x y := fun hxy ↦ by
  obtain ⟨t, ht⟩ := hB; exact htri (hcross x hx t ht) (hcross y hy t ht).symm hxy.symm

private lemma adj_all_of_bipartite_pair {A B : Finset V}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hcross : ∀ u ∈ A, ∀ t ∈ B, G.Adj u t)
    (htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hpan4 : IsEmpty (panGraph 4 ↪g G))
    {v u₁ : V} (hvB : v ∉ B) (hu₁ : u₁ ∈ A) (hvu₁ : G.Adj v u₁) :
    ∀ u ∈ A, G.Adj v u := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hnoA : ∀ {x y : V}, x ∈ A → y ∈ A → ¬ G.Adj x y := no_edge_of_cross hBne hcross htri
  have hnoB : ∀ {x y : V}, x ∈ B → y ∈ B → ¬ G.Adj x y :=
    no_edge_of_cross hAne (fun t ht u hu ↦ (hcross u hu t ht).symm) htri
  have hnvB : ∀ t ∈ B, ¬ G.Adj v t := fun t ht hvt ↦ htri hvu₁ (hcross u₁ hu₁ t ht) hvt.symm
  have hex_u2 : ∃ u₂ ∈ A, u₂ ≠ u₁ ∧ G.Adj v u₂ := by
    by_contra hall; push Not at hall
    obtain ⟨u₂, hu₂, hu₂_ne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) u₁
    obtain ⟨t₁, ht₁⟩ := hBne
    obtain ⟨t₂, ht₂, ht_ne⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) t₁
    exact hpan4.false <| panGraphFourEmbedding (hcross u₁ hu₁ t₁ ht₁) (hcross u₂ hu₂ t₁ ht₁).symm
      (hcross u₂ hu₂ t₂ ht₂) (hcross u₁ hu₁ t₂ ht₂).symm (hnoA hu₁ hu₂) (hnoB ht₁ ht₂)
      hu₂_ne.symm ht_ne.symm hvu₁ (hnvB t₁ ht₁) (hall u₂ hu₂ hu₂_ne) (hnvB t₂ ht₂)
  obtain ⟨u₂, hu₂, hu₂_ne, hvu₂⟩ := hex_u2
  intro u hu; by_contra hnu; obtain ⟨t₁, ht₁⟩ := hBne
  exact hpan4.false <| panGraphFourEmbedding (hcross u₁ hu₁ t₁ ht₁).symm hvu₁.symm hvu₂
    (hcross u₂ hu₂ t₁ ht₁) (fun h ↦ hnvB t₁ ht₁ h.symm) (hnoA hu₁ hu₂)
    (fun h ↦ hvB (h ▸ ht₁)) hu₂_ne.symm (hcross u hu t₁ ht₁) (hnoA hu hu₁)
    (fun h ↦ hnu h.symm) (hnoA hu hu₂)

private lemma case_girth_eq_four [Finite V] (hG : G.Connected) (hm : G.girth = 4)
    (hpan4 : IsEmpty (panGraph 4 ↪g G)) (f : cycleGraph 4 ↪g G) :
    ∃ p q, 2 ≤ p ∧ 2 ≤ q ∧ Nonempty (G ≃g completeBipartiteGraph (Fin p) (Fin q)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let htri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → ¬ G.Adj c a :=
    fun hab hbc ↦ not_triangle_of_girth_four hm hab hbc
  let valid : Finset (Finset V × Finset V) := Finset.univ.filter fun p ↦
    Disjoint p.1 p.2 ∧ 2 ≤ p.1.card ∧ 2 ≤ p.2.card ∧ ∀ u ∈ p.1, ∀ v ∈ p.2, G.Adj u v
  have hne_valid : valid.Nonempty := by
    refine ⟨({f 0, f 2}, {f 1, f 3}), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      by rw [Finset.card_pair (f.injective.ne (by decide))],
      by rw [Finset.card_pair (f.injective.ne (by decide))], fun u hu v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          exact f.map_rel_iff.mpr (by decide)⟩⟩
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> exact absurd (f.injective h) (by decide)
  obtain ⟨⟨A, B⟩, hmem, hmax⟩ :=
    Finset.exists_max_image valid (fun p ↦ p.1.card + p.2.card) hne_valid
  obtain ⟨hdisj, hA, hB, hcross⟩ : Disjoint A B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧
      ∀ u ∈ A, ∀ v ∈ B, G.Adj u v := (Finset.mem_filter.mp hmem).2
  have hmax_sym {X Y : Finset V} (hd : Disjoint X Y) (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card)
      (hc : ∀ u ∈ X, ∀ w ∈ Y, G.Adj u w) (hcard : A.card + B.card < X.card + Y.card) : False := by
    have := hmax (X, Y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hX, hY, hc⟩)
    dsimp only at this; omega
  have huniv : ((A ∪ B : Finset V) : Set V) = Set.univ := by
    by_contra hne_u
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨x, hx, v, hv, hxv⟩ := exists_adj_mem_notMem hG
      ⟨u₀, Finset.mem_coe.mpr (Finset.mem_union_left B hu₀)⟩ hne_u
    have hvAB : v ∉ A ∧ v ∉ B := by simpa [Finset.mem_coe, Finset.mem_union, not_or] using hv
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxA | hxB
    · have hall := adj_all_of_bipartite_pair hA hB hcross htri hpan4 hvAB.2 hxA hxv.symm
      exact hmax_sym (Finset.disjoint_insert_right.mpr ⟨hvAB.1, hdisj⟩) hA
        (by rw [Finset.card_insert_of_notMem hvAB.2]; omega)
        (fun u hu w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ (hall u hu).symm)
          (hcross u hu w)) (by rw [Finset.card_insert_of_notMem hvAB.2]; omega)
    · have hall := adj_all_of_bipartite_pair hB hA (fun t ht u hu ↦ (hcross u hu t ht).symm)
        htri hpan4 hvAB.1 hxB hxv.symm
      exact hmax_sym (Finset.disjoint_insert_left.mpr ⟨hvAB.2, hdisj⟩)
        (by rw [Finset.card_insert_of_notMem hvAB.1]; omega) hB
        (fun u hu w hw ↦ (Finset.mem_insert.mp hu).elim (fun h ↦ h ▸ hall w hw)
          (fun huA ↦ hcross u huA w hw)) (by rw [Finset.card_insert_of_notMem hvAB.1]; omega)
  have hnoA : ∀ {x y : V}, x ∈ A → y ∈ A → ¬ G.Adj x y :=
    no_edge_of_cross (Finset.card_pos.mp (by omega : 0 < B.card)) hcross htri
  have hnoB : ∀ {x y : V}, x ∈ B → y ∈ B → ¬ G.Adj x y :=
    no_edge_of_cross (Finset.card_pos.mp (by omega : 0 < A.card))
      (fun t ht u hu ↦ (hcross u hu t ht).symm) htri
  have hcov : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦
    Finset.mem_union.mp (Finset.mem_coe.mp (huniv.symm ▸ Set.mem_univ v))
  let eAB : V ≃ A ⊕ B :=
    { toFun := fun v ↦ if hv : v ∈ A then .inl ⟨v, hv⟩ else .inr ⟨v, (hcov v).resolve_left hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨a, ha⟩ | ⟨b, hb⟩); · simp [ha]
        · simp [Finset.disjoint_right.mp hdisj hb] }
  let eFin : V ≃ Fin A.card ⊕ Fin B.card := eAB.trans (Equiv.sumCongr A.equivFin B.equivFin)
  refine ⟨A.card, B.card, hA, hB, ⟨{ toEquiv := eFin, map_rel_iff' := fun {u v} ↦ ?_ }⟩⟩
  change (completeBipartiteGraph (Fin A.card) (Fin B.card)).Adj (eFin u) (eFin v) ↔ G.Adj u v
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp [eFin, eAB, hu, hv, hnoA hu hv]
  · simp [eFin, eAB, hu, hv, hcross u hu v ((hcov v).resolve_left hv)]
  · simp [eFin, eAB, hu, hv, (hcross v hv u ((hcov u).resolve_left hu)).symm]
  · simp [eFin, eAB, hu, hv, hnoB ((hcov u).resolve_left hu) ((hcov v).resolve_left hv)]

private lemma case_girth_eq_three [Finite V] (hG : G.Connected)
    (hpan3 : IsEmpty (panGraph 3 ↪g G)) (hdiam : IsEmpty (diamondGraph ↪g G))
    (f : cycleGraph 3 ↪g G) :
    Nonempty (G ≃g cycleGraph 3) ∨ ∃ n ≥ 4, Nonempty (G ≃g (⊤ : SimpleGraph (Fin n))) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let valid : Finset (Finset V) :=
    Finset.univ.filter fun S ↦ 3 ≤ S.card ∧ G.IsClique (S : Set V)
  have hne_valid : valid.Nonempty := by
    let S₀ : Finset V := {f 0, f 1, f 2}
    have hcard : S₀.card = 3 := by
      simp [S₀, Finset.card_insert_of_notMem, f.injective.ne (by decide : (0 : Fin 3) ≠ 1),
        f.injective.ne (by decide : (0 : Fin 3) ≠ 2), f.injective.ne (by decide : (1 : Fin 3) ≠ 2)]
    refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun x hx y hy hxy ↦ ?_⟩⟩
    simp only [S₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact f.map_rel_iff.mpr (by decide)
  obtain ⟨S, hmem, hmax⟩ := Finset.exists_max_image valid Finset.card hne_valid
  obtain ⟨hS3, hScl⟩ := (Finset.mem_filter.mp hmem).2
  have hSuniv : (S : Set V) = Set.univ := by
    by_contra hne_u
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨u₁, hu₁, v, hv, hu₁v⟩ := exists_adj_mem_notMem hG ⟨u₀, hu₀⟩ hne_u
    have hu₁S : u₁ ∈ S := Finset.mem_coe.mp hu₁
    have hvS : v ∉ S := fun h ↦ hv (Finset.mem_coe.mpr h)
    have hex_u2 : ∃ u₂ ∈ S, u₂ ≠ u₁ ∧ G.Adj v u₂ := by
      by_contra hall; push Not at hall
      have hec : 2 ≤ (S.erase u₁).card := by rw [Finset.card_erase_of_mem hu₁S]; omega
      obtain ⟨u₂, hu₂e⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase u₁).card)
      obtain ⟨u₃, hu₃e, hu₃₂⟩ := Finset.exists_mem_ne (by omega : 1 < (S.erase u₁).card) u₂
      obtain ⟨hu₂₁, hu₂S⟩ := Finset.mem_erase.mp hu₂e
      obtain ⟨hu₃₁, hu₃S⟩ := Finset.mem_erase.mp hu₃e
      exact hpan3.false <| panGraphThreeEmbedding (hScl hu₁S hu₂S hu₂₁.symm)
        (hScl hu₂S hu₃S hu₃₂.symm) (hScl hu₃S hu₁S hu₃₁)
        hu₁v.symm (hall u₂ hu₂S hu₂₁) (hall u₃ hu₃S hu₃₁)
    obtain ⟨u₂, hu₂S, hu₂₁, hvu₂⟩ := hex_u2
    have hall : ∀ u ∈ S, G.Adj v u := fun u₃ hu₃S ↦ by
      by_contra hnu₃
      exact hdiam.false <| diamondGraphEmbedding hu₁v.symm hvu₂ (hScl hu₁S hu₂S hu₂₁.symm)
        (hScl hu₁S hu₃S fun h ↦ hnu₃ (h ▸ hu₁v.symm))
        (hScl hu₂S hu₃S fun h ↦ hnu₃ (h ▸ hvu₂)) hnu₃ (fun h ↦ hvS (h ▸ hu₃S))
    have hle := hmax (insert v S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [Finset.card_insert_of_notMem hvS]; omega,
      by rw [Finset.coe_insert, isClique_insert]; exact ⟨hScl, fun w hw _ ↦ hall w hw⟩⟩)
    rw [Finset.card_insert_of_notMem hvS] at hle; omega
  have htop : G = ⊤ := by
    ext u v; exact ⟨fun h ↦ h.ne, fun huv ↦
      hScl (hSuniv.symm ▸ Set.mem_univ u) (hSuniv.symm ▸ Set.mem_univ v) huv⟩
  have hS_eq : S = Finset.univ := Finset.coe_injective (by simpa using hSuniv)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hiso : G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := e, map_rel_iff' := fun {u v} ↦ by simp [htop, e.injective.eq_iff] }
  have hcard : 3 ≤ Fintype.card V := by simpa [hS_eq] using hS3
  by_cases hc3 : Fintype.card V = 3
  · let h3 : (⊤ : SimpleGraph (Fin (Fintype.card V))) ≃g cycleGraph 3 :=
      { toEquiv := finCongr hc3
        map_rel_iff' := fun {a b} ↦ by rw [cycleGraph_three_eq_top]; simp }
    exact .inl ⟨hiso.trans h3⟩
  · exact .inr ⟨Fintype.card V, by omega, ⟨hiso⟩⟩

/-- **Lorenzini's classification theorem**: a finite connected simple graph avoiding induced
`panGraph n` (`n ≥ 3`) and `diamondGraph` is either a tree, `cycleGraph n` (`n ≥ 3`),
`⊤ : SimpleGraph (Fin n)` (`n ≥ 4`), or `completeBipartiteGraph (Fin p) (Fin q)` (`p, q ≥ 2`). -/
theorem isPanDiamondFree_classification [Finite V] (hG : G.Connected)
    (hpan : ∀ n : ℕ, 3 ≤ n → IsEmpty (panGraph n ↪g G)) (hdiam : IsEmpty (diamondGraph ↪g G)) :
    G.IsTree ∨ (∃ n ≥ 3, Nonempty (G ≃g cycleGraph n)) ∨
      (∃ n ≥ 4, Nonempty (G ≃g (⊤ : SimpleGraph (Fin n)))) ∨
      (∃ p q, 2 ≤ p ∧ 2 ≤ q ∧ Nonempty (G ≃g completeBipartiteGraph (Fin p) (Fin q))) := by
  by_cases hacyc : G.IsAcyclic
  · exact .inl ⟨hG, hacyc⟩
  · obtain ⟨f⟩ := exists_cycleGraph_embedding_of_girth hacyc
    have hm3 : 3 ≤ G.girth := three_le_girth hacyc
    by_cases hm5 : 5 ≤ G.girth
    · exact .inr (.inl ⟨G.girth, by omega,
        case_girth_ge_five hG rfl hm5 (hpan G.girth (by omega)) f⟩)
    · by_cases hm4 : G.girth = 4
      · exact .inr (.inr (.inr (case_girth_eq_four hG hm4 (hpan 4 (by omega)) (hm4 ▸ f))))
      · have hm3_eq : G.girth = 3 := by omega
        rcases case_girth_eq_three hG (hpan 3 le_rfl) hdiam (hm3_eq ▸ f) with hc3 | hkn
        · exact .inr (.inl ⟨3, le_rfl, hc3⟩)
        · exact .inr (.inr (.inl hkn))

/-- Sharp characterization of finite connected pan- and diamond-free simple graphs. -/
theorem isPanDiamondFree_iff [Finite V] (hG : G.Connected) :
    G.IsPanDiamondFree ↔
      G.IsTree ∨ (∃ n ≥ 3, Nonempty (G ≃g cycleGraph n)) ∨
        (∃ n ≥ 4, Nonempty (G ≃g (⊤ : SimpleGraph (Fin n)))) ∨
        (∃ p q, 2 ≤ p ∧ 2 ≤ q ∧ Nonempty (G ≃g completeBipartiteGraph (Fin p) (Fin q))) := by
  refine ⟨fun h ↦ isPanDiamondFree_classification hG h.1 h.2, ?_⟩
  rintro (htree | ⟨n, _, ⟨e⟩⟩ | ⟨n, _, ⟨e⟩⟩ | ⟨p, q, _, _, ⟨e⟩⟩)
  · exact htree.isPanDiamondFree
  · exact e.isPanDiamondFree_iff.mpr (isPanDiamondFree_cycleGraph n)
  · exact e.isPanDiamondFree_iff.mpr (isPanDiamondFree_top (Fin n))
  · exact e.isPanDiamondFree_iff.mpr (isPanDiamondFree_completeBipartiteGraph (Fin p) (Fin q))

end Classification

/-! ### Concrete positive, negative, and sharpness witnesses -/

section Witnesses

/-- Positive witness: `K_{2,3}` is pan- and diamond-free. -/
theorem isPanDiamondFree_completeBipartiteGraph_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsPanDiamondFree :=
  isPanDiamondFree_completeBipartiteGraph (Fin 2) (Fin 3)

/-- Positive witness: `cycleGraph 5` is pan- and diamond-free. -/
theorem isPanDiamondFree_cycleGraph_five : (cycleGraph 5).IsPanDiamondFree :=
  isPanDiamondFree_cycleGraph 5

/-- Positive witness: `K₄` is pan- and diamond-free. -/
theorem isPanDiamondFree_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsPanDiamondFree :=
  isPanDiamondFree_top (Fin 4)

/-- For every `n ≥ 3`, `panGraph n` is not pan- and diamond-free. -/
theorem not_isPanDiamondFree_panGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ (panGraph n).IsPanDiamondFree := fun h ↦ (h.1 n hn).false Embedding.refl

/-- `diamondGraph` is not pan- and diamond-free. -/
theorem not_isPanDiamondFree_diamondGraph : ¬ diamondGraph.IsPanDiamondFree :=
  fun h ↦ h.2.false Embedding.refl

private lemma not_two_nonadj_diamondGraph {x y z : Fin 4}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hn1 : ¬ diamondGraph.Adj x y) (hn2 : ¬ diamondGraph.Adj x z) : False := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

/-- Independence witness: `panGraph 3` is diamond-free (`IsEmpty (diamondGraph ↪g panGraph 3)`). -/
theorem isEmpty_diamondGraph_embedding_panGraph_three :
    IsEmpty (diamondGraph ↪g panGraph 3) := ⟨fun f ↦ by
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by decide⟩
  obtain ⟨x, hx⟩ := hbij.2 none; obtain ⟨y, hy⟩ := hbij.2 (some 1)
  obtain ⟨z, hz⟩ := hbij.2 (some 2)
  exact not_two_nonadj_diamondGraph
    (fun h ↦ by simp [h, hy] at hx) (fun h ↦ by simp [h, hz] at hx) (fun h ↦ by simp [h, hz] at hy)
    (fun h ↦ (by decide : ¬ (panGraph 3).Adj none (some 1)) (hx ▸ hy ▸ f.map_rel_iff.mpr h))
    (fun h ↦ (by decide : ¬ (panGraph 3).Adj none (some 2)) (hx ▸ hz ▸ f.map_rel_iff.mpr h))⟩

/-- Independence witness: `diamondGraph` is pan-free. -/
theorem isEmpty_panGraph_embedding_diamondGraph {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (panGraph n ↪g diamondGraph) := ⟨fun f ↦ by
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_option, Fintype.card_fin] at hcard
  have hn3 : n = 3 := by omega
  subst hn3
  exact not_two_nonadj_diamondGraph
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (fun h ↦ (by decide : ¬ (panGraph 3).Adj none (some 1)) (f.map_rel_iff.mp h))
    (fun h ↦ (by decide : ¬ (panGraph 3).Adj none (some 2)) (f.map_rel_iff.mp h))⟩

/-- Negative witness: `panGraph 3` is connected and diamond-free, yet outside the four families. -/
theorem panGraph_three_not_classified :
    ¬ ((panGraph 3).IsTree ∨ (∃ n ≥ 3, Nonempty (panGraph 3 ≃g cycleGraph n)) ∨
        (∃ n ≥ 4, Nonempty (panGraph 3 ≃g (⊤ : SimpleGraph (Fin n)))) ∨
        (∃ p q, 2 ≤ p ∧ 2 ≤ q ∧
          Nonempty (panGraph 3 ≃g completeBipartiteGraph (Fin p) (Fin q)))) := by
  rw [← isPanDiamondFree_iff (connected_panGraph 3)]; exact not_isPanDiamondFree_panGraph le_rfl

/-- Negative witness: `diamondGraph` is connected and pan-free, yet outside the four families. -/
theorem diamondGraph_not_classified :
    ¬ (diamondGraph.IsTree ∨ (∃ n ≥ 3, Nonempty (diamondGraph ≃g cycleGraph n)) ∨
        (∃ n ≥ 4, Nonempty (diamondGraph ≃g (⊤ : SimpleGraph (Fin n)))) ∨
        (∃ p q, 2 ≤ p ∧ 2 ≤ q ∧
          Nonempty (diamondGraph ≃g completeBipartiteGraph (Fin p) (Fin q)))) := by
  rw [← isPanDiamondFree_iff connected_diamondGraph]; exact not_isPanDiamondFree_diamondGraph

private lemma walk_sum_isLeft_eq {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    {u v : A ⊕ B} (w : (GA ⊕g GB).Walk u v) : u.isLeft = v.isLeft := by
  induction w with
  | nil => rfl
  | @cons x y _ hxy _ ih =>
    have hs : x.isLeft = y.isLeft := by cases x <;> cases y <;> simp_all
    exact hs.trans ih

private lemma card_le_of_connected_sum_embedding {A B W : Type*} [Fintype A] [Fintype B]
    [Fintype W] {GA : SimpleGraph A} {GB : SimpleGraph B} {H : SimpleGraph W}
    (hH : H.Connected) (f : H ↪g GA ⊕g GB) :
    Fintype.card W ≤ Fintype.card A ∨ Fintype.card W ≤ Fintype.card B := by
  obtain ⟨w₀⟩ := hH.nonempty
  have step (w : W) : (f w₀).isLeft = (f w).isLeft := by
    obtain ⟨q⟩ := hH.preconnected w₀ w; exact walk_sum_isLeft_eq (q.map f.toHom)
  rcases h0 : f w₀ with a₀ | b₀
  · left; have hl : ∀ w, ∃ a, f w = .inl a := fun w ↦ by
      have hs := step w; rw [h0] at hs; cases hw : f w <;> simp_all
    refine Fintype.card_le_of_injective (fun w ↦ (hl w).choose) fun u v huv ↦ f.injective ?_
    dsimp only at huv; rw [(hl u).choose_spec, (hl v).choose_spec, huv]
  · right; have hr : ∀ w, ∃ b, f w = .inr b := fun w ↦ by
      have hs := step w; rw [h0] at hs; cases hw : f w <;> simp_all
    refine Fintype.card_le_of_injective (fun w ↦ (hr w).choose) fun u v huv ↦ f.injective ?_
    dsimp only at huv; rw [(hr u).choose_spec, (hr v).choose_spec, huv]

/-- Sharpness witness for connectivity: `cycleGraph 3 ⊕g (⊥ : SimpleGraph Unit)` is finite and
pan- and diamond-free. -/
theorem isPanDiamondFree_cycleGraph_three_sum_bot_unit :
    (cycleGraph 3 ⊕g (⊥ : SimpleGraph Unit)).IsPanDiamondFree := by
  refine ⟨fun n hn ↦ ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · rcases card_le_of_connected_sum_embedding (connected_panGraph n) f with h | h <;>
      · simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_unique] at h; omega
  · rcases card_le_of_connected_sum_embedding connected_diamondGraph f with h | h <;>
      · simp only [Fintype.card_fin, Fintype.card_unique] at h; omega

/-- `cycleGraph 3 ⊕g (⊥ : SimpleGraph Unit)` is disconnected. -/
theorem not_connected_cycleGraph_three_sum_bot_unit :
    ¬ (cycleGraph 3 ⊕g (⊥ : SimpleGraph Unit)).Connected := fun hc ↦ by
  obtain ⟨q⟩ := hc.preconnected (.inl 0) (.inr ())
  exact absurd (walk_sum_isLeft_eq q) (by decide)

private lemma connected_completeBipartiteGraph_fin {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (completeBipartiteGraph (Fin p) (Fin q)).Connected where
  preconnected u v := by
    let a₀ : Fin p := ⟨0, by omega⟩; let b₀ : Fin q := ⟨0, by omega⟩
    have to_a0 : ∀ x : Fin p ⊕ Fin q,
        (completeBipartiteGraph (Fin p) (Fin q)).Reachable (.inl a₀) x
      | .inl a => (by simp : (completeBipartiteGraph _ _).Adj (.inl a₀) (.inr b₀)).reachable.trans
          (by simp : (completeBipartiteGraph _ _).Adj (.inr b₀) (.inl a)).reachable
      | .inr b => (by simp : (completeBipartiteGraph _ _).Adj (.inl a₀) (.inr b)).reachable
    exact (to_a0 u).symm.trans (to_a0 v)
  nonempty := ⟨.inl ⟨0, by omega⟩⟩

/-- Sharpness witness for connectivity: `cycleGraph 3 ⊕g (⊥ : SimpleGraph Unit)` is outside the
four classified families. -/
theorem cycleGraph_three_sum_bot_unit_not_classified :
    ¬ ((cycleGraph 3 ⊕g (⊥ : SimpleGraph Unit)).IsTree ∨
        (∃ n ≥ 3, Nonempty ((cycleGraph 3 ⊕g (⊥ : SimpleGraph Unit)) ≃g cycleGraph n)) ∨
        (∃ n ≥ 4, Nonempty ((cycleGraph 3 ⊕g (⊥ : SimpleGraph Unit)) ≃g
          (⊤ : SimpleGraph (Fin n)))) ∨
        (∃ p q, 2 ≤ p ∧ 2 ≤ q ∧ Nonempty ((cycleGraph 3 ⊕g (⊥ : SimpleGraph Unit)) ≃g
          completeBipartiteGraph (Fin p) (Fin q)))) := by
  rintro (htree | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨p, q, hp, hq, ⟨e⟩⟩)
  · exact not_connected_cycleGraph_three_sum_bot_unit htree.connected
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact not_connected_cycleGraph_three_sum_bot_unit
      (e.connected_iff.mpr connected_cycleGraph_add_one)
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact not_connected_cycleGraph_three_sum_bot_unit (e.connected_iff.mpr connected_top)
  · exact not_connected_cycleGraph_three_sum_bot_unit
      (e.connected_iff.mpr (connected_completeBipartiteGraph_fin (by omega) (by omega)))

/-- Sharpness witness for finiteness: `⊤ : SimpleGraph ℕ` is connected and pan- and diamond-free,
yet outside the four finite classified families. -/
theorem top_nat_not_classified :
    ¬ ((⊤ : SimpleGraph ℕ).IsTree ∨
        (∃ n ≥ 3, Nonempty ((⊤ : SimpleGraph ℕ) ≃g cycleGraph n)) ∨
        (∃ n ≥ 4, Nonempty ((⊤ : SimpleGraph ℕ) ≃g (⊤ : SimpleGraph (Fin n)))) ∨
        (∃ p q, 2 ≤ p ∧ 2 ≤ q ∧
          Nonempty ((⊤ : SimpleGraph ℕ) ≃g completeBipartiteGraph (Fin p) (Fin q)))) := by
  rintro (htree | ⟨n, _, ⟨e⟩⟩ | ⟨n, _, ⟨e⟩⟩ | ⟨p, q, _, _, ⟨e⟩⟩)
  · let c : (⊤ : SimpleGraph ℕ).Walk 0 0 :=
      .cons (by decide : (⊤ : SimpleGraph ℕ).Adj 0 1)
        (.cons (by decide : (⊤ : SimpleGraph ℕ).Adj 1 2)
          (.cons (by decide : (⊤ : SimpleGraph ℕ).Adj 2 0) .nil))
    exact htree.isAcyclic c ((Walk.isCycle_def c).mpr ⟨⟨by decide⟩, by simp [c], by decide⟩)
  · have : Finite ℕ := Finite.of_equiv (Fin n) e.toEquiv.symm; exact not_finite ℕ
  · have : Finite ℕ := Finite.of_equiv (Fin n) e.toEquiv.symm; exact not_finite ℕ
  · have : Finite ℕ := Finite.of_equiv (Fin p ⊕ Fin q) e.toEquiv.symm; exact not_finite ℕ

end Witnesses

end SimpleGraph
