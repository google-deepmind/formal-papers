module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.Finset.Max

/-!
# Tanner Graphs, Stopping Sets, Peeling Decoding, and Greedy Hitting Sets

This module develops the incidence structure, parity-check matrix bridge, stopping-set theory,
iterative erasure peeling decoder, and greedy hitting-set algorithm for finite Tanner graphs:

1. **Tanner graphs and parity-check matrix bridge (`CodingTheory.TannerGraph`)**:
   bipartite incidence structures `TannerGraph V C`, neighborhoods `vnNeighbors`,
   `checkNeighbors`, and `checkNeighborsSet`, degrees `vnDegree` and `checkDegree`, edge finset
   `edgeFinset`, constructors `emptyGraph`, `addEdge`, and `reindex`, and the bidirectional bridge
   `ofMatrix` and `toBinaryMatrix` to `Matrix.checkedBy`.
2. **Stopping sets, extrinsic message degree, and minimum stopping distance**:
   `IsStoppingSet`, `emd`, the equivalence `isStoppingSet_iff_emd_eq_zero`, closure under empty
   sets, unions, and reindexing, the codeword-support stopping-set theorem
   `isStoppingSet_support_of_mulVec_eq_zero`, `HasNonemptyStoppingSet`, and `minStoppingSetSize`.
3. **Iterative erasure peeling decoder (`peelStep`, `peel`)**:
   single-step and complete peeling decoders by well-founded recursion on erasure cardinality,
   proving `peel_subset`, `isStoppingSet_peel`, `subset_peel_of_isStoppingSet`,
   `peel_eq_empty_iff`, and threshold recovery `peel_eq_empty_of_thresholds`.
4. **Greedy hitting set (`greedyHittingSet`)**:
   greedy hitting-set selection over finite set families with subset, hitting-set, and
   cardinality guarantees `greedyHittingSet_empty`, `greedyHittingSet_subset`,
   `isHittingSet_greedyHittingSet`, `card_greedyHittingSet_le`, and
   `card_greedyHittingSet_le_one_of_forall_mem`.

## Main declarations

* `CodingTheory.TannerGraph`, `CodingTheory.TannerGraph.vnNeighbors`,
  `CodingTheory.TannerGraph.checkNeighbors`, `CodingTheory.TannerGraph.checkNeighborsSet`,
  `CodingTheory.TannerGraph.vnDegree`, `CodingTheory.TannerGraph.checkDegree`,
  `CodingTheory.TannerGraph.edgeFinset`, `CodingTheory.TannerGraph.emptyGraph`,
  `CodingTheory.TannerGraph.addEdge`, `CodingTheory.TannerGraph.reindex`,
  `CodingTheory.TannerGraph.ofMatrix`, `CodingTheory.TannerGraph.toBinaryMatrix`,
  `CodingTheory.TannerGraph.ofMatrix_toBinaryMatrix`,
  `CodingTheory.TannerGraph.mem_checkedBy_toBinaryMatrix_iff`.
* `CodingTheory.TannerGraph.IsStoppingSet`, `CodingTheory.TannerGraph.emd`,
  `CodingTheory.TannerGraph.isStoppingSet_iff_emd_eq_zero`,
  `CodingTheory.TannerGraph.isStoppingSet_iff_forall_mem`,
  `CodingTheory.TannerGraph.isStoppingSet_empty`, `CodingTheory.TannerGraph.IsStoppingSet.union`,
  `CodingTheory.TannerGraph.isStoppingSet_reindex_iff`,
  `CodingTheory.TannerGraph.isStoppingSet_support_of_mulVec_eq_zero`,
  `CodingTheory.TannerGraph.HasNonemptyStoppingSet`,
  `CodingTheory.TannerGraph.minStoppingSetSize`.
* `CodingTheory.TannerGraph.peelStep`, `CodingTheory.TannerGraph.peel`,
  `CodingTheory.TannerGraph.peel_subset`, `CodingTheory.TannerGraph.isStoppingSet_peel`,
  `CodingTheory.TannerGraph.subset_peel_of_isStoppingSet`,
  `CodingTheory.TannerGraph.peel_eq_empty_iff`,
  `CodingTheory.TannerGraph.peel_eq_empty_of_thresholds`,
  `CodingTheory.TannerGraph.peel_eq_empty_of_card_lt_minStoppingSetSize`.
* `CodingTheory.greedyHittingSet`, `CodingTheory.greedyHittingSet_def`,
  `CodingTheory.greedyHittingSet_empty`, `CodingTheory.greedyHittingSet_subset`,
  `CodingTheory.isHittingSet_greedyHittingSet`, `CodingTheory.card_greedyHittingSet_le`,
  `CodingTheory.card_greedyHittingSet_le_one_of_forall_mem`.

## References

* Debarnab Mitra, Lev Tauz, Lara Dolecek, *Communication-Efficient LDPC Code Design for Data
  Availability Oracle in Side Blockchains*, arXiv:2105.06004 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset Function Matrix

namespace CodingTheory

/-! ### 1. Tanner Graphs and Parity-Check Matrix Bridge -/

/-- A bipartite *Tanner graph* with finite variable-node type `V` and finite check-node type `C`,
determined by a decidable incidence relation `adj v c`. -/
structure TannerGraph (V C : Type*) [Fintype V] [Fintype C] where
  /-- Incidence relation between variable node `v` and check node `c`. -/
  adj : V → C → Prop
  /-- Decidability instance for the incidence relation. -/
  [decAdj : DecidableRel adj]

attribute [instance] TannerGraph.decAdj

namespace TannerGraph

section Basic

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Extensionality for `TannerGraph V C`: two Tanner graphs with equivalent incidences are equal. -/
@[ext]
theorem ext {G₁ G₂ : TannerGraph V C} (h : ∀ v c, G₁.adj v c ↔ G₂.adj v c) : G₁ = G₂ := by
  have hadj : G₁.adj = G₂.adj := funext fun v ↦ funext fun c ↦ propext (h v c)
  cases G₁
  cases G₂
  simp only at hadj
  subst hadj
  congr 1

/-- Decidable equality on `TannerGraph V C` induced by pointwise equivalence of incidences. -/
instance instDecidableEq : DecidableEq (TannerGraph V C) :=
  fun G₁ G₂ ↦ decidable_of_iff (∀ v c, G₁.adj v c ↔ G₂.adj v c)
    ⟨fun h ↦ ext h, fun h v c ↦ by rw [h]⟩

/-- The finset of variable nodes adjacent to check node `c` in `G`. -/
def vnNeighbors (G : TannerGraph V C) (c : C) : Finset V :=
  Finset.univ.filter fun v ↦ G.adj v c

/-- Definitional unfolding of `TannerGraph.vnNeighbors`. -/
theorem vnNeighbors_def (G : TannerGraph V C) (c : C) :
    G.vnNeighbors c = Finset.univ.filter fun v ↦ G.adj v c := rfl

/-- Membership in `G.vnNeighbors c` is adjacency to `c`. -/
@[simp, grind =]
theorem mem_vnNeighbors (G : TannerGraph V C) (c : C) (v : V) :
    v ∈ G.vnNeighbors c ↔ G.adj v c := by
  simp [vnNeighbors_def]

/-- The finset of check nodes adjacent to variable node `v` in `G`. -/
def checkNeighbors (G : TannerGraph V C) (v : V) : Finset C :=
  Finset.univ.filter fun c ↦ G.adj v c

/-- Definitional unfolding of `TannerGraph.checkNeighbors`. -/
theorem checkNeighbors_def (G : TannerGraph V C) (v : V) :
    G.checkNeighbors v = Finset.univ.filter fun c ↦ G.adj v c := rfl

/-- Membership in `G.checkNeighbors v` is adjacency from `v`. -/
@[simp, grind =]
theorem mem_checkNeighbors (G : TannerGraph V C) (v : V) (c : C) :
    c ∈ G.checkNeighbors v ↔ G.adj v c := by
  simp [checkNeighbors_def]

/-- The finset of check nodes adjacent to at least one variable node in `S`. -/
def checkNeighborsSet (G : TannerGraph V C) (S : Finset V) : Finset C :=
  Finset.univ.filter fun c ↦ ∃ v ∈ S, G.adj v c

/-- Definitional unfolding of `TannerGraph.checkNeighborsSet`. -/
theorem checkNeighborsSet_def (G : TannerGraph V C) (S : Finset V) :
    G.checkNeighborsSet S = Finset.univ.filter fun c ↦ ∃ v ∈ S, G.adj v c := rfl

/-- Membership in `G.checkNeighborsSet S` is having at least one neighbor in `S`. -/
@[simp, grind =]
theorem mem_checkNeighborsSet (G : TannerGraph V C) (S : Finset V) (c : C) :
    c ∈ G.checkNeighborsSet S ↔ ∃ v ∈ S, G.adj v c := by
  simp [checkNeighborsSet_def]

/-- `G.checkNeighborsSet S` equals the union of `G.checkNeighbors v` over `v ∈ S`. -/
theorem checkNeighborsSet_eq_biUnion (G : TannerGraph V C) [DecidableEq C] (S : Finset V) :
    G.checkNeighborsSet S = S.biUnion G.checkNeighbors := by
  ext c
  simp

/-- A check node belongs to `G.checkNeighborsSet S` iff its intersection with `S` is nonempty. -/
theorem mem_checkNeighborsSet_iff_inter_nonempty (G : TannerGraph V C) [DecidableEq V]
    (S : Finset V) (c : C) :
    c ∈ G.checkNeighborsSet S ↔ (G.vnNeighbors c ∩ S).Nonempty := by
  simp [Finset.Nonempty, and_comm]

/-- The check-neighborhood of the empty variable set is empty. -/
@[simp]
theorem checkNeighborsSet_empty (G : TannerGraph V C) :
    G.checkNeighborsSet ∅ = ∅ := by
  ext c
  simp

/-- The degree of variable node `v` in `G`. -/
def vnDegree (G : TannerGraph V C) (v : V) : ℕ :=
  (G.checkNeighbors v).card

/-- Definitional unfolding of `TannerGraph.vnDegree`. -/
theorem vnDegree_def (G : TannerGraph V C) (v : V) :
    G.vnDegree v = (G.checkNeighbors v).card := rfl

/-- Every variable node has degree at most `Fintype.card C`. -/
theorem vnDegree_le_card (G : TannerGraph V C) (v : V) :
    G.vnDegree v ≤ Fintype.card C :=
  Finset.card_le_univ _

/-- The degree of check node `c` in `G`. -/
def checkDegree (G : TannerGraph V C) (c : C) : ℕ :=
  (G.vnNeighbors c).card

/-- Definitional unfolding of `TannerGraph.checkDegree`. -/
theorem checkDegree_def (G : TannerGraph V C) (c : C) :
    G.checkDegree c = (G.vnNeighbors c).card := rfl

/-- Every check node has degree at most `Fintype.card V`. -/
theorem checkDegree_le_card (G : TannerGraph V C) (c : C) :
    G.checkDegree c ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- The finset of edges `(v, c)` in `G`. -/
def edgeFinset (G : TannerGraph V C) : Finset (V × C) :=
  Finset.univ.filter fun e ↦ G.adj e.1 e.2

/-- Definitional unfolding of `TannerGraph.edgeFinset`. -/
theorem edgeFinset_def (G : TannerGraph V C) :
    G.edgeFinset = Finset.univ.filter fun e ↦ G.adj e.1 e.2 := rfl

/-- Membership in `G.edgeFinset` is incidence of its components. -/
@[simp, grind =]
theorem mem_edgeFinset (G : TannerGraph V C) (e : V × C) :
    e ∈ G.edgeFinset ↔ G.adj e.1 e.2 := by
  simp [edgeFinset_def]

/-- Handshaking lemma for variable nodes: the sum of variable degrees equals the edge count. -/
theorem sum_vnDegree_eq_card_edgeFinset (G : TannerGraph V C) :
    ∑ v : V, G.vnDegree v = G.edgeFinset.card := by
  simp only [vnDegree_def, checkNeighbors_def, edgeFinset_def, Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- Handshaking lemma for check nodes: the sum of check degrees equals the edge count. -/
theorem sum_checkDegree_eq_card_edgeFinset (G : TannerGraph V C) :
    ∑ c : C, G.checkDegree c = G.edgeFinset.card := by
  simp only [checkDegree_def, vnNeighbors_def, edgeFinset_def, Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product_right]

end Basic

section EmptyGraph

variable (V C : Type*) [Fintype V] [Fintype C]

/-- The edgeless Tanner graph on `V` and `C`. -/
def emptyGraph : TannerGraph V C where
  adj _v _c := False

/-- Definitional unfolding of `TannerGraph.emptyGraph`. -/
theorem emptyGraph_def :
    (emptyGraph V C).adj = fun _v _c ↦ False := rfl

end EmptyGraph

section Basic

variable {V C : Type*} [Fintype V] [Fintype C]

/-- No variable node is adjacent to any check node in `emptyGraph V C`. -/
@[simp, grind =]
theorem emptyGraph_adj (v : V) (c : C) : (emptyGraph V C).adj v c ↔ False :=
  Iff.rfl

/-- Variable neighborhoods in `emptyGraph V C` are empty. -/
@[simp]
theorem vnNeighbors_emptyGraph (c : C) : (emptyGraph V C).vnNeighbors c = ∅ := by
  ext v; simp

/-- Check neighborhoods in `emptyGraph V C` are empty. -/
@[simp]
theorem checkNeighbors_emptyGraph (v : V) : (emptyGraph V C).checkNeighbors v = ∅ := by
  ext c; simp

/-- Set check neighborhoods in `emptyGraph V C` are empty. -/
@[simp]
theorem checkNeighborsSet_emptyGraph (S : Finset V) :
    (emptyGraph V C).checkNeighborsSet S = ∅ := by
  ext c; simp

/-- Variable degrees in `emptyGraph V C` are `0`. -/
@[simp]
theorem vnDegree_emptyGraph (v : V) : (emptyGraph V C).vnDegree v = 0 := by
  simp [vnDegree_def]

/-- Check degrees in `emptyGraph V C` are `0`. -/
@[simp]
theorem checkDegree_emptyGraph (c : C) : (emptyGraph V C).checkDegree c = 0 := by
  simp [checkDegree_def]

/-- The edge finset of `emptyGraph V C` is empty. -/
@[simp]
theorem edgeFinset_emptyGraph : (emptyGraph V C).edgeFinset = ∅ := by
  ext e; simp

/-- Insert the edge `(v, c)` into the Tanner graph `G`. -/
def addEdge (G : TannerGraph V C) [DecidableEq V] [DecidableEq C] (v : V) (c : C) :
    TannerGraph V C where
  adj v' c' := G.adj v' c' ∨ (v' = v ∧ c' = c)

/-- Definitional unfolding of `TannerGraph.addEdge`. -/
theorem addEdge_def (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    (v : V) (c : C) (v' : V) (c' : C) :
    (G.addEdge v c).adj v' c' ↔ G.adj v' c' ∨ (v' = v ∧ c' = c) := Iff.rfl

/-- Adjacency in `G.addEdge v c` holds iff adjacency holds in `G` or `(v', c') = (v, c)`. -/
@[simp, grind =]
theorem addEdge_adj (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    (v : V) (c : C) (v' : V) (c' : C) :
    (G.addEdge v c).adj v' c' ↔ G.adj v' c' ∨ v' = v ∧ c' = c := Iff.rfl

/-- Adding an edge already present in `G` leaves `G` unchanged. -/
theorem addEdge_eq_self (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    {v : V} {c : C} (h : G.adj v c) : G.addEdge v c = G := by
  ext v' c'
  simp only [addEdge_adj, or_iff_left_iff_imp]
  rintro ⟨rfl, rfl⟩
  exact h

/-- Variable neighborhood of `c` after adding `(v, c)`. -/
@[simp]
theorem vnNeighbors_addEdge_eq (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    (v : V) (c : C) :
    (G.addEdge v c).vnNeighbors c = insert v (G.vnNeighbors c) := by
  ext v'
  simp [or_comm]

/-- Variable neighborhood of `c' ≠ c` is unchanged by `addEdge v c`. -/
@[simp]
theorem vnNeighbors_addEdge_ne (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    (v : V) {c c' : C} (hc : c' ≠ c) :
    (G.addEdge v c).vnNeighbors c' = G.vnNeighbors c' := by
  ext v'
  simp [hc]

/-- Check neighborhood of `v` after adding `(v, c)`. -/
@[simp]
theorem checkNeighbors_addEdge_eq (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    (v : V) (c : C) :
    (G.addEdge v c).checkNeighbors v = insert c (G.checkNeighbors v) := by
  ext c'
  simp [or_comm]

/-- Check neighborhood of `v' ≠ v` is unchanged by `addEdge v c`. -/
@[simp]
theorem checkNeighbors_addEdge_ne (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    {v v' : V} (c : C) (hv : v' ≠ v) :
    (G.addEdge v c).checkNeighbors v' = G.checkNeighbors v' := by
  ext c'
  simp [hv]

/-- Transport a Tanner graph `G` along variable and check equivalences `eV` and `eC`. -/
def reindex (G : TannerGraph V C) {V' C' : Type*} [Fintype V'] [Fintype C']
    (eV : V' ≃ V) (eC : C' ≃ C) : TannerGraph V' C' where
  adj v' c' := G.adj (eV v') (eC c')

/-- Definitional unfolding of `TannerGraph.reindex`. -/
theorem reindex_def (G : TannerGraph V C) {V' C' : Type*} [Fintype V'] [Fintype C']
    (eV : V' ≃ V) (eC : C' ≃ C) (v' : V') (c' : C') :
    (G.reindex eV eC).adj v' c' ↔ G.adj (eV v') (eC c') := Iff.rfl

/-- Adjacency in `G.reindex eV eC` is adjacency in `G` at `(eV v', eC c')`. -/
@[simp, grind =]
theorem reindex_adj (G : TannerGraph V C) {V' C' : Type*} [Fintype V'] [Fintype C']
    (eV : V' ≃ V) (eC : C' ≃ C) (v' : V') (c' : C') :
    (G.reindex eV eC).adj v' c' ↔ G.adj (eV v') (eC c') := Iff.rfl

/-- Reindexing preserves variable-node degrees. -/
@[simp]
theorem vnDegree_reindex (G : TannerGraph V C) {V' C' : Type*} [Fintype V'] [Fintype C']
    (eV : V' ≃ V) (eC : C' ≃ C) (v' : V') :
    (G.reindex eV eC).vnDegree v' = G.vnDegree (eV v') := by
  rw [vnDegree_def, vnDegree_def]
  refine Finset.card_bij (fun c' hc' ↦ eC c')
    (fun c' hc' ↦ by simpa using hc')
    (fun c₁ hc₁ c₂ hc₂ h ↦ eC.injective h)
    (fun c hc ↦ ⟨eC.symm c, by simpa using hc, by simp⟩)

/-- Reindexing preserves check-node degrees. -/
@[simp]
theorem checkDegree_reindex (G : TannerGraph V C) {V' C' : Type*} [Fintype V'] [Fintype C']
    (eV : V' ≃ V) (eC : C' ≃ C) (c' : C') :
    (G.reindex eV eC).checkDegree c' = G.checkDegree (eC c') := by
  rw [checkDegree_def, checkDegree_def]
  refine Finset.card_bij (fun v' hv' ↦ eV v')
    (fun v' hv' ↦ by simpa using hv')
    (fun v₁ hv₁ v₂ hv₂ h ↦ eV.injective h)
    (fun v hv ↦ ⟨eV.symm v, by simpa using hv, by simp⟩)

/-! #### Matrix Bridge -/

/-- The Tanner graph associated to a parity-check matrix `H : Matrix C V F`, with an edge
between variable node `v` and check node `c` iff `H c v ≠ 0`. -/
def ofMatrix {F : Type*} [Field F] [DecidableEq F] (H : Matrix C V F) : TannerGraph V C where
  adj v c := H c v ≠ 0

/-- Definitional unfolding of `TannerGraph.ofMatrix`. -/
theorem ofMatrix_def {F : Type*} [Field F] [DecidableEq F] (H : Matrix C V F) (v : V) (c : C) :
    (ofMatrix H).adj v c ↔ H c v ≠ 0 := Iff.rfl

/-- Variable node `v` and check node `c` are adjacent in `ofMatrix H` iff `H c v ≠ 0`. -/
@[simp, grind =]
theorem ofMatrix_adj {F : Type*} [Field F] [DecidableEq F] (H : Matrix C V F) (v : V) (c : C) :
    (ofMatrix H).adj v c ↔ H c v ≠ 0 := Iff.rfl

/-- The binary parity-check matrix `C × V → ZMod 2` of a Tanner graph `G`. -/
def toBinaryMatrix (G : TannerGraph V C) : Matrix C V (ZMod 2) :=
  fun c v ↦ if G.adj v c then 1 else 0

/-- Definitional unfolding of `TannerGraph.toBinaryMatrix`. -/
theorem toBinaryMatrix_def (G : TannerGraph V C) (c : C) (v : V) :
    G.toBinaryMatrix c v = if G.adj v c then 1 else 0 := rfl

/-- Entry `(c, v)` of `G.toBinaryMatrix` is `1` when `G.adj v c` and `0` otherwise. -/
@[simp, grind =]
theorem toBinaryMatrix_apply (G : TannerGraph V C) (c : C) (v : V) :
    G.toBinaryMatrix c v = if G.adj v c then 1 else 0 := rfl

/-- Extracting the Tanner graph from `G.toBinaryMatrix` recovers `G`. -/
@[simp]
theorem ofMatrix_toBinaryMatrix (G : TannerGraph V C) :
    ofMatrix G.toBinaryMatrix = G := by
  ext v c
  simp only [ofMatrix_adj, toBinaryMatrix_apply]
  split_ifs <;> simp_all

/-- Entry `c` of the syndrome `G.toBinaryMatrix *ᵥ x` is the sum of `x` over `G.vnNeighbors c`. -/
theorem mulVec_toBinaryMatrix_apply (G : TannerGraph V C) (x : V → ZMod 2) (c : C) :
    (G.toBinaryMatrix *ᵥ x) c = ∑ v ∈ G.vnNeighbors c, x v := by
  simp only [Matrix.mulVec, dotProduct, toBinaryMatrix_apply, vnNeighbors_def,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  split_ifs <;> simp

/-- A binary word `x : V → ZMod 2` has zero syndrome under `G.toBinaryMatrix` iff every check
node's neighbor sum vanishes modulo `2`. -/
theorem mulVec_toBinaryMatrix_eq_zero_iff (G : TannerGraph V C) (x : V → ZMod 2) :
    G.toBinaryMatrix *ᵥ x = 0 ↔ ∀ c : C, ∑ v ∈ G.vnNeighbors c, x v = 0 := by
  simp [funext_iff, mulVec_toBinaryMatrix_apply]

/-- Membership in `G.toBinaryMatrix.checkedBy` is vanishing of every check neighbor sum. -/
theorem mem_checkedBy_toBinaryMatrix_iff (G : TannerGraph V C) (x : V → ZMod 2) :
    x ∈ G.toBinaryMatrix.checkedBy ↔ ∀ c : C, ∑ v ∈ G.vnNeighbors c, x v = 0 := by
  rw [Matrix.mem_checkedBy_iff, mulVec_toBinaryMatrix_eq_zero_iff]

end Basic

/-! ### 2. Stopping Sets and Extrinsic Message Degree (EMD) -/

section StoppingSets

variable {V C : Type*} [Fintype V] [Fintype C]

/-- A subset `S` of variable nodes is a *stopping set* of `G` if no check node is adjacent
to a unique variable node in `S`. -/
def IsStoppingSet (G : TannerGraph V C) (S : Finset V) : Prop := by
  classical
  exact ∀ c : C, (G.vnNeighbors c ∩ S).card ≠ 1

/-- Definitional characterization of `TannerGraph.IsStoppingSet` for any `DecidableEq V`. -/
theorem isStoppingSet_def (G : TannerGraph V C) [DecidableEq V] (S : Finset V) :
    G.IsStoppingSet S ↔ ∀ c : C, (G.vnNeighbors c ∩ S).card ≠ 1 := by
  classical
  simp only [IsStoppingSet]
  congr!

/-- Decidability of `G.IsStoppingSet` when `[DecidableEq V]` is available. -/
instance instDecidablePredIsStoppingSet (G : TannerGraph V C) [DecidableEq V] :
    DecidablePred G.IsStoppingSet :=
  fun S ↦ decidable_of_iff (∀ c : C, (G.vnNeighbors c ∩ S).card ≠ 1)
    (G.isStoppingSet_def S).symm

/-- `S` is a stopping set iff every check node adjacent to `S` has at least `2` neighbors
in `S`. -/
theorem isStoppingSet_iff_forall_mem (G : TannerGraph V C) [DecidableEq V] (S : Finset V) :
    G.IsStoppingSet S ↔ ∀ c ∈ G.checkNeighborsSet S, 2 ≤ (G.vnNeighbors c ∩ S).card := by
  rw [isStoppingSet_def]
  refine ⟨fun h c hc ↦ ?_, fun h c hcard ↦ ?_⟩
  · obtain ⟨v, hvS, hvc⟩ := (G.mem_checkNeighborsSet S c).mp hc
    have hpos : 0 < (G.vnNeighbors c ∩ S).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨(G.mem_vnNeighbors c v).mpr hvc, hvS⟩⟩
    have hne : (G.vnNeighbors c ∩ S).card ≠ 1 := h c
    omega
  · have hc : c ∈ G.checkNeighborsSet S :=
      (G.mem_checkNeighborsSet_iff_inter_nonempty S c).mpr
        (Finset.card_pos.mp (by omega))
    have hge : 2 ≤ (G.vnNeighbors c ∩ S).card := h c hc
    omega

/-- The empty set is always a stopping set. -/
@[simp]
theorem isStoppingSet_empty (G : TannerGraph V C) :
    G.IsStoppingSet ∅ := by
  classical
  rw [isStoppingSet_def]
  intro c
  simp

/-- The union of two stopping sets is a stopping set. -/
theorem IsStoppingSet.union {G : TannerGraph V C} [DecidableEq V] {S T : Finset V}
    (hS : G.IsStoppingSet S) (hT : G.IsStoppingSet T) :
    G.IsStoppingSet (S ∪ T) := by
  rw [isStoppingSet_def] at hS hT ⊢
  intro c hcard
  have hUnion : G.vnNeighbors c ∩ (S ∪ T) = (G.vnNeighbors c ∩ S) ∪ (G.vnNeighbors c ∩ T) :=
    Finset.inter_union_distrib_left _ _ _
  rw [hUnion] at hcard
  have hleS : (G.vnNeighbors c ∩ S).card ≤ 1 :=
    hcard ▸ Finset.card_le_card Finset.subset_union_left
  have hleT : (G.vnNeighbors c ∩ T).card ≤ 1 :=
    hcard ▸ Finset.card_le_card Finset.subset_union_right
  have hNeS : (G.vnNeighbors c ∩ S).card ≠ 1 := hS c
  have hNeT : (G.vnNeighbors c ∩ T).card ≠ 1 := hT c
  have h0S : G.vnNeighbors c ∩ S = ∅ := Finset.card_eq_zero.mp (by omega)
  have h0T : G.vnNeighbors c ∩ T = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [h0S, h0T] at hcard

private lemma card_reindex_vnNeighbors_inter (G : TannerGraph V C)
    {V' C' : Type*} [Fintype V'] [Fintype C'] [DecidableEq V'] [DecidableEq V]
    (eV : V' ≃ V) (eC : C' ≃ C) (S' : Finset V') (c' : C') :
    ((G.reindex eV eC).vnNeighbors c' ∩ S').card =
      (G.vnNeighbors (eC c') ∩ S'.map eV.toEmbedding).card := by
  refine Finset.card_bij (fun v' hv' ↦ eV v') ?_ (fun v₁ hv₁ v₂ hv₂ hv ↦ eV.injective hv) ?_
  · intro v' hv'
    simp only [Finset.mem_inter, mem_vnNeighbors, reindex_adj, Finset.mem_map,
      Equiv.coe_toEmbedding] at hv' ⊢
    exact ⟨hv'.1, ⟨v', hv'.2, rfl⟩⟩
  · intro v hv
    simp only [Finset.mem_inter, mem_vnNeighbors, Finset.mem_map, Equiv.coe_toEmbedding] at hv
    obtain ⟨hvc, v', hv'S, rfl⟩ := hv
    exact ⟨v', by simp [hvc, hv'S], rfl⟩

/-- Reindexing along equivalences `eV` and `eC` preserves stopping sets. -/
theorem isStoppingSet_reindex_iff (G : TannerGraph V C) {V' C' : Type*} [Fintype V'] [Fintype C']
    (eV : V' ≃ V) (eC : C' ≃ C) (S' : Finset V') :
    (G.reindex eV eC).IsStoppingSet S' ↔ G.IsStoppingSet (S'.map eV.toEmbedding) := by
  classical
  rw [isStoppingSet_def, isStoppingSet_def]
  refine ⟨fun h c ↦ ?_, fun h c' ↦ ?_⟩
  · have hCard := card_reindex_vnNeighbors_inter G eV eC S' (eC.symm c)
    simp only [Equiv.apply_symm_apply] at hCard
    rw [← hCard]
    exact h (eC.symm c)
  · rw [card_reindex_vnNeighbors_inter G eV eC S' c']
    exact h (eC c')

/-- Reindexing a stopping set along equivalences yields a stopping set in the reindexed graph. -/
theorem IsStoppingSet.reindex {G : TannerGraph V C} {V' C' : Type*} [Fintype V'] [Fintype C']
    {S : Finset V} (hS : G.IsStoppingSet S) (eV : V' ≃ V) (eC : C' ≃ C) :
    (G.reindex eV eC).IsStoppingSet (S.map eV.symm.toEmbedding) := by
  rw [isStoppingSet_reindex_iff]
  have hMap : (S.map eV.symm.toEmbedding).map eV.toEmbedding = S := by
    ext v
    simp
  rwa [hMap]

/-- The *extrinsic message degree* (`emd`) of `S` in `G` is the number of check nodes having a
unique neighbor in `S`. -/
noncomputable def emd (G : TannerGraph V C) (S : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter fun c ↦ (G.vnNeighbors c ∩ S).card = 1).card

/-- Definitional formula for `TannerGraph.emd` for any `DecidableEq V`. -/
theorem emd_def (G : TannerGraph V C) [DecidableEq V] (S : Finset V) :
    G.emd S = (Finset.univ.filter fun c ↦ (G.vnNeighbors c ∩ S).card = 1).card := by
  classical
  simp only [emd]
  congr!

/-- The extrinsic message degree of the empty set is `0`. -/
@[simp]
theorem emd_empty (G : TannerGraph V C) : G.emd ∅ = 0 := by
  classical
  rw [emd_def]
  simp

/-- A variable-node subset `S` is a stopping set iff its extrinsic message degree is `0`. -/
theorem isStoppingSet_iff_emd_eq_zero (G : TannerGraph V C) (S : Finset V) :
    G.IsStoppingSet S ↔ G.emd S = 0 := by
  classical
  rw [isStoppingSet_def, emd_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- The support of any vector in the right kernel of `H : Matrix C V F` is a stopping set
of the Tanner graph `ofMatrix H`. -/
theorem isStoppingSet_support_of_mulVec_eq_zero {F : Type*} [Field F] [DecidableEq F]
    (H : Matrix C V F) (x : V → F) (hx : H *ᵥ x = 0) :
    (ofMatrix H).IsStoppingSet (Finset.univ.filter fun v ↦ x v ≠ 0) := by
  classical
  rw [isStoppingSet_def]
  intro c hcard
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
  have hv₀Mem : v₀ ∈ (ofMatrix H).vnNeighbors c ∩ Finset.univ.filter fun v ↦ x v ≠ 0 := by
    rw [hv₀]
    exact Finset.mem_singleton_self v₀
  simp only [Finset.mem_inter, mem_vnNeighbors, ofMatrix_adj, Finset.mem_filter,
    Finset.mem_univ, true_and] at hv₀Mem
  have hRow : (H *ᵥ x) c = 0 := congr_fun hx c
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v₀] at hRow
  · exact mul_ne_zero hv₀Mem.1 hv₀Mem.2 hRow
  · intro v hv hvv₀
    have hvNotMem : v ∉ (ofMatrix H).vnNeighbors c ∩ Finset.univ.filter fun u ↦ x u ≠ 0 := by
      rw [hv₀, Finset.mem_singleton]
      exact hvv₀
    simp only [Finset.mem_inter, mem_vnNeighbors, ofMatrix_adj, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_not] at hvNotMem
    by_cases hH : H c v = 0
    · simp [hH]
    · simp [hvNotMem hH]
  · intro hv₀Univ
    exact absurd (Finset.mem_univ v₀) hv₀Univ

/-- The support of any codeword in `H.checkedBy` is a stopping set of `ofMatrix H`. -/
theorem isStoppingSet_support_of_mem_checkedBy {F : Type*} [Field F] [DecidableEq F]
    {H : Matrix C V F} {x : V → F} (hx : x ∈ H.checkedBy) :
    (ofMatrix H).IsStoppingSet (Finset.univ.filter fun v ↦ x v ≠ 0) :=
  isStoppingSet_support_of_mulVec_eq_zero H x (Matrix.mem_checkedBy_iff.mp hx)

/-- Predicate asserting that `G` admits at least one nonempty stopping set. -/
def HasNonemptyStoppingSet (G : TannerGraph V C) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ G.IsStoppingSet S

/-- The *minimum stopping set size* (stopping distance) of `G`, returning the minimum
cardinality of a nonempty stopping set in `G`, or `0` when no nonempty stopping set exists. -/
noncomputable def minStoppingSetSize (G : TannerGraph V C) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.Nonempty ∧ G.IsStoppingSet S ∧ S.card = k}

/-- Definitional unfolding of `TannerGraph.minStoppingSetSize`. -/
theorem minStoppingSetSize_def (G : TannerGraph V C) :
    G.minStoppingSetSize =
      sInf {k : ℕ | ∃ S : Finset V, S.Nonempty ∧ G.IsStoppingSet S ∧ S.card = k} := rfl

/-- If `G` has a nonempty stopping set, then `G.minStoppingSetSize` is strictly positive. -/
theorem minStoppingSetSize_pos (G : TannerGraph V C) (h : G.HasNonemptyStoppingSet) :
    0 < G.minStoppingSetSize := by
  obtain ⟨S₀, hne₀, hS₀⟩ := h
  have hNonempty :
      ({k : ℕ | ∃ S : Finset V, S.Nonempty ∧ G.IsStoppingSet S ∧ S.card = k}).Nonempty :=
    ⟨S₀.card, S₀, hne₀, hS₀, rfl⟩
  obtain ⟨S, hne, _, hcard⟩ := Nat.sInf_mem hNonempty
  rw [minStoppingSetSize_def, ← hcard]
  exact hne.card_pos

/-- Every nonempty stopping set `S` in `G` has cardinality at least `G.minStoppingSetSize`. -/
theorem minStoppingSetSize_le_of_isStoppingSet (G : TannerGraph V C) {S : Finset V}
    (hne : S.Nonempty) (hS : G.IsStoppingSet S) :
    G.minStoppingSetSize ≤ S.card :=
  Nat.sInf_le ⟨S, hne, hS, rfl⟩

/-- When `G` has a nonempty stopping set, there exists a nonempty stopping set attaining
`G.minStoppingSetSize`. -/
theorem exists_isStoppingSet_card_eq_minStoppingSetSize (G : TannerGraph V C)
    (h : G.HasNonemptyStoppingSet) :
    ∃ S : Finset V, S.Nonempty ∧ G.IsStoppingSet S ∧ S.card = G.minStoppingSetSize := by
  obtain ⟨S₀, hne₀, hS₀⟩ := h
  have hNonempty :
      ({k : ℕ | ∃ S : Finset V, S.Nonempty ∧ G.IsStoppingSet S ∧ S.card = k}).Nonempty :=
    ⟨S₀.card, S₀, hne₀, hS₀, rfl⟩
  exact Nat.sInf_mem hNonempty

/-- No nonempty subset of cardinality strictly less than `G.minStoppingSetSize` is a stopping
set of `G`. -/
theorem not_isStoppingSet_of_card_lt_minStoppingSetSize (G : TannerGraph V C) {S : Finset V}
    (hne : S.Nonempty) (hlt : S.card < G.minStoppingSetSize) :
    ¬ G.IsStoppingSet S := by
  intro hS
  have hle := G.minStoppingSetSize_le_of_isStoppingSet hne hS
  omega

/-- When `G` has no nonempty stopping set, `G.minStoppingSetSize = 0`. -/
theorem minStoppingSetSize_eq_zero_of_not_hasNonemptyStoppingSet (G : TannerGraph V C)
    (h : ¬ G.HasNonemptyStoppingSet) : G.minStoppingSetSize = 0 := by
  have hEmpty :
      ({k : ℕ | ∃ S : Finset V, S.Nonempty ∧ G.IsStoppingSet S ∧ S.card = k}) = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro S hne hS _
    exact h ⟨S, hne, hS⟩
  rw [minStoppingSetSize_def, hEmpty, Nat.sInf_empty]

end StoppingSets

/-! ### 3. Peeling Decoder -/

section Peeling

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Single step of the erasure peeling decoder: if some check node `c` has a unique neighbor
in `E`, erase that unique variable node from `E`; otherwise leave `E` unchanged. -/
noncomputable def peelStep (G : TannerGraph V C) [DecidableEq V] (E : Finset V) : Finset V := by
  classical
  exact if h : ∃ c : C, (G.vnNeighbors c ∩ E).card = 1 then
    E.erase (Finset.card_eq_one.mp h.choose_spec).choose
  else E

/-- A single peeling step returns a subset of `E`. -/
theorem peelStep_subset (G : TannerGraph V C) [DecidableEq V] (E : Finset V) :
    G.peelStep E ⊆ E := by
  classical
  dsimp only [peelStep]
  split_ifs with h
  · exact Finset.erase_subset _ E
  · exact Finset.Subset.rfl

/-- If `E` is already a stopping set, a peeling step leaves `E` unchanged. -/
theorem peelStep_eq_self_of_isStoppingSet (G : TannerGraph V C) [DecidableEq V] {E : Finset V}
    (hE : G.IsStoppingSet E) : G.peelStep E = E := by
  classical
  rw [isStoppingSet_def] at hE
  dsimp only [peelStep]
  split_ifs with h
  · obtain ⟨c, hc⟩ := h
    exact absurd hc (hE c)
  · rfl

/-- If `E` is not a stopping set, a peeling step strictly decreases `E.card`. -/
theorem card_peelStep_lt_of_not_isStoppingSet (G : TannerGraph V C) [DecidableEq V] {E : Finset V}
    (hE : ¬ G.IsStoppingSet E) : (G.peelStep E).card < E.card := by
  classical
  rw [isStoppingSet_def, not_forall] at hE
  dsimp only [peelStep]
  split_ifs with h
  · have hv := (Finset.card_eq_one.mp h.choose_spec).choose_spec
    have hvE : (Finset.card_eq_one.mp h.choose_spec).choose ∈ E :=
      (Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self _)).2
    exact Finset.card_erase_lt_of_mem hvE
  · obtain ⟨c, hc⟩ := hE
    exact absurd ⟨c, not_ne_iff.mp hc⟩ h

/-- Any stopping set contained in `E` remains contained in `G.peelStep E`. -/
theorem subset_peelStep_of_isStoppingSet (G : TannerGraph V C) [DecidableEq V]
    {S E : Finset V} (hSE : S ⊆ E) (hS : G.IsStoppingSet S) :
    S ⊆ G.peelStep E := by
  classical
  dsimp only [peelStep]
  split_ifs with h
  · set v := (Finset.card_eq_one.mp h.choose_spec).choose
    have hv : G.vnNeighbors h.choose ∩ E = {v} :=
      (Finset.card_eq_one.mp h.choose_spec).choose_spec
    refine Finset.subset_erase.mpr ⟨hSE, fun hvS ↦ ?_⟩
    rw [isStoppingSet_def] at hS
    have hSub : G.vnNeighbors h.choose ∩ S ⊆ {v} :=
      hv ▸ Finset.inter_subset_inter_left hSE
    have hvN : v ∈ G.vnNeighbors h.choose :=
      (Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)).1
    have hEq : G.vnNeighbors h.choose ∩ S = {v} :=
      Finset.Subset.antisymm hSub
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hvN, hvS⟩))
    exact hS h.choose (by rw [hEq, Finset.card_singleton])
  · exact hSE

/-- Complete erasure peeling decoder on `G`: iteratively applies `peelStep` until reaching a
stopping set (the unique maximal stopping set contained in `E`). -/
noncomputable def peel (G : TannerGraph V C) [DecidableEq V] (E : Finset V) : Finset V :=
  if G.IsStoppingSet E then E
  else G.peel (G.peelStep E)
termination_by E.card
decreasing_by
  exact G.card_peelStep_lt_of_not_isStoppingSet ‹_›

/-- The output of the peeling decoder is a subset of the initial erasure set `E`. -/
theorem peel_subset (G : TannerGraph V C) [DecidableEq V] (E : Finset V) :
    G.peel E ⊆ E := by
  induction E using peel.induct G with
  | case1 E h =>
    rw [peel]
    split_ifs
    rfl
  | case2 E h ih =>
    rw [peel]
    split_ifs
    exact ih.trans (G.peelStep_subset E)

/-- The output `G.peel E` of the peeling decoder is always a stopping set of `G`. -/
theorem isStoppingSet_peel (G : TannerGraph V C) [DecidableEq V] (E : Finset V) :
    G.IsStoppingSet (G.peel E) := by
  induction E using peel.induct G with
  | case1 E h =>
    rw [peel]
    split_ifs
    exact h
  | case2 E h ih =>
    rw [peel]
    split_ifs
    exact ih

/-- Every stopping set `S ⊆ E` is contained in `G.peel E`. Thus `G.peel E` is the unique
largest stopping set inside `E`. -/
theorem subset_peel_of_isStoppingSet (G : TannerGraph V C) [DecidableEq V]
    {S E : Finset V} (hSE : S ⊆ E) (hS : G.IsStoppingSet S) :
    S ⊆ G.peel E := by
  induction E using peel.induct G with
  | case1 E h =>
    rw [peel]
    split_ifs
    exact hSE
  | case2 E h ih =>
    rw [peel]
    split_ifs
    exact ih (G.subset_peelStep_of_isStoppingSet hSE hS)

/-- If `E` is already a stopping set, `G.peel E = E`. -/
theorem peel_eq_self_of_isStoppingSet (G : TannerGraph V C) [DecidableEq V]
    {E : Finset V} (hE : G.IsStoppingSet E) : G.peel E = E := by
  rw [peel]
  split_ifs
  rfl

/-- Peeling the empty erasure set returns `∅`. -/
@[simp]
theorem peel_empty (G : TannerGraph V C) [DecidableEq V] : G.peel ∅ = ∅ :=
  G.peel_eq_self_of_isStoppingSet G.isStoppingSet_empty

/-- The peeling decoder completely recovers `E` (`G.peel E = ∅`) iff `E` contains no nonempty
stopping set. -/
theorem peel_eq_empty_iff (G : TannerGraph V C) [DecidableEq V] (E : Finset V) :
    G.peel E = ∅ ↔ ∀ S ⊆ E, S.Nonempty → ¬ G.IsStoppingSet S := by
  refine ⟨fun hEmpty S hSE hSne hS ↦ ?_, fun hNoStop ↦ ?_⟩
  · have hSub := G.subset_peel_of_isStoppingSet hSE hS
    rw [hEmpty] at hSub
    obtain ⟨v, hv⟩ := hSne
    exact Finset.notMem_empty v (hSub hv)
  · by_contra hNe
    have hNonempty : (G.peel E).Nonempty := Finset.ne_empty_iff_nonempty.mp hNe
    exact hNoStop (G.peel E) (G.peel_subset E) hNonempty (G.isStoppingSet_peel E)

/-- Threshold recovery theorem: if `E.card < d` and no nonempty stopping set of size `< d`
is contained in `E`, then `G.peel E = ∅`. -/
theorem peel_eq_empty_of_thresholds (G : TannerGraph V C) [DecidableEq V]
    {E : Finset V} {d : ℕ} (hE : E.card < d)
    (hStop : ∀ S : Finset V, S.Nonempty → G.IsStoppingSet S → S.card < d → ¬ (S ⊆ E)) :
    G.peel E = ∅ := by
  rw [peel_eq_empty_iff]
  intro S hSE hSne hS
  exact hStop S hSne hS (lt_of_le_of_lt (Finset.card_le_card hSE) hE) hSE

/-- Any erasure pattern of size strictly smaller than `G.minStoppingSetSize` (when nonempty
stopping sets exist) is completely recovered by `G.peel`. -/
theorem peel_eq_empty_of_card_lt_minStoppingSetSize (G : TannerGraph V C) [DecidableEq V]
    {E : Finset V} (h : G.HasNonemptyStoppingSet → E.card < G.minStoppingSetSize) :
    G.peel E = ∅ := by
  rw [peel_eq_empty_iff]
  intro S hSE hSne hS
  have hHas : G.HasNonemptyStoppingSet := ⟨S, hSne, hS⟩
  have hMin := G.minStoppingSetSize_le_of_isStoppingSet hSne hS
  have hCard := Finset.card_le_card hSE
  have hLt := h hHas
  omega

end Peeling

end TannerGraph

/-! ### 4. Greedy Hitting Set -/

section GreedyHittingSet

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (x : α) :
    (F.filter fun S ↦ x ∈ S).card + (F.filter fun S ↦ x ∉ S).card = F.card := by
  have hEq : F \ (F.filter fun S ↦ x ∈ S) = F.filter fun S ↦ x ∉ S := by
    ext S
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [← Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun S ↦ x ∈ S) F),
    hEq, add_comm]

private lemma card_filter_notMem_lt {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {x : α}
    (hPos : 0 < (F.filter fun S ↦ x ∈ S).card) :
    (F.filter fun S ↦ x ∉ S).card < F.card := by
  have hSplit := card_filter_add_card_filter_not F x
  omega

/-- Greedy hitting-set algorithm: given a finite family `F` of finite sets and an allowed
candidate set `allowed`, repeatedly selects `x ∈ allowed` hitting the maximum number of
uncovered sets in `F` and removes all sets containing `x`. -/
noncomputable def greedyHittingSet {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (allowed : Finset α) : Finset α :=
  if hAllow : allowed.Nonempty then
    let score : α → ℕ := fun x ↦ (F.filter fun S ↦ x ∈ S).card
    let x := (Finset.exists_max_image allowed score hAllow).choose
    if 0 < score x then
      insert x (greedyHittingSet (F.filter fun S ↦ x ∉ S) allowed)
    else ∅
  else ∅
termination_by F.card
decreasing_by
  exact card_filter_notMem_lt ‹_›

/-- Definitional unfolding of one step of `greedyHittingSet`. -/
theorem greedyHittingSet_def {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (allowed : Finset α) :
    greedyHittingSet F allowed =
      if hAllow : allowed.Nonempty then
        let score : α → ℕ := fun x ↦ (F.filter fun S ↦ x ∈ S).card
        let x := (Finset.exists_max_image allowed score hAllow).choose
        if 0 < score x then
          insert x (greedyHittingSet (F.filter fun S ↦ x ∉ S) allowed)
        else ∅
      else ∅ := by
  rw [greedyHittingSet]

/-- The greedy hitting set of an empty family is empty. -/
@[simp]
theorem greedyHittingSet_empty {α : Type*} [Fintype α] [DecidableEq α] (allowed : Finset α) :
    greedyHittingSet (∅ : Finset (Finset α)) allowed = ∅ := by
  rw [greedyHittingSet_def]
  split_ifs <;> simp_all

/-- Every element returned by `greedyHittingSet F allowed` belongs to `allowed`. -/
theorem greedyHittingSet_subset {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (allowed : Finset α) :
    greedyHittingSet F allowed ⊆ allowed := by
  induction F using greedyHittingSet.induct allowed with
  | case1 F hAllow score x hPos ih =>
    rw [greedyHittingSet_def]
    dsimp only
    split_ifs
    have hxMem : x ∈ allowed :=
      (Finset.exists_max_image allowed score hAllow).choose_spec.1
    exact Finset.insert_subset_iff.mpr ⟨hxMem, ih⟩
  | case2 F hAllow score x hPos =>
    rw [greedyHittingSet_def]
    dsimp only
    split_ifs
    exact Finset.empty_subset _
  | case3 F hAllow =>
    rw [greedyHittingSet_def]
    dsimp only
    split_ifs
    exact Finset.empty_subset _

/-- Whenever every set `S ∈ F` intersects `allowed`, `greedyHittingSet F allowed` hits every
set in `F`. -/
theorem isHittingSet_greedyHittingSet {α : Type*} [Fintype α] [DecidableEq α]
    {F : Finset (Finset α)} {allowed : Finset α}
    (hHit : ∀ S ∈ F, (S ∩ allowed).Nonempty) :
    ∀ S ∈ F, ∃ x ∈ greedyHittingSet F allowed, x ∈ S := by
  induction F using greedyHittingSet.induct allowed with
  | case1 F hAllow score x hPos ih =>
    intro S hSF
    rw [greedyHittingSet_def]
    dsimp only
    split_ifs
    by_cases hxS : x ∈ S
    · exact ⟨x, Finset.mem_insert_self _ _, hxS⟩
    · have hHit' : ∀ T ∈ F.filter (fun U ↦ x ∉ U), (T ∩ allowed).Nonempty :=
        fun T hT ↦ hHit T (Finset.mem_filter.mp hT).1
      obtain ⟨y, hyHit, hyS⟩ := ih hHit' S (Finset.mem_filter.mpr ⟨hSF, hxS⟩)
      exact ⟨y, Finset.mem_insert_of_mem hyHit, hyS⟩
  | case2 F hAllow score x hPos =>
    intro S hSF
    obtain ⟨y, hyInter⟩ := hHit S hSF
    rw [Finset.mem_inter] at hyInter
    have hMax := (Finset.exists_max_image allowed score hAllow).choose_spec.2 y hyInter.2
    have hyPos : 0 < (F.filter fun T ↦ y ∈ T).card :=
      Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, hyInter.1⟩⟩
    exact absurd (lt_of_lt_of_le hyPos hMax) hPos
  | case3 F hAllow =>
    intro S hSF
    obtain ⟨y, hyInter⟩ := hHit S hSF
    exact absurd ⟨y, (Finset.mem_inter.mp hyInter).2⟩ hAllow

/-- The cardinality of `greedyHittingSet F allowed` never exceeds `F.card`. -/
theorem card_greedyHittingSet_le {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (allowed : Finset α) :
    (greedyHittingSet F allowed).card ≤ F.card := by
  induction F using greedyHittingSet.induct allowed with
  | case1 F hAllow score x hPos ih =>
    rw [greedyHittingSet_def]
    dsimp only
    split_ifs
    have hSplit := card_filter_add_card_filter_not F x
    have hxEq : (Finset.exists_max_image allowed
        (fun y ↦ (F.filter fun S ↦ y ∈ S).card) hAllow).choose = x := rfl
    have hPos' : 0 < (F.filter fun S ↦ x ∈ S).card := hPos
    rw [hxEq]
    exact (Finset.card_insert_le _ _).trans (by omega)
  | case2 F hAllow score x hPos =>
    rw [greedyHittingSet_def]
    dsimp only
    split_ifs
    simp
  | case3 F hAllow =>
    rw [greedyHittingSet_def]
    dsimp only
    split_ifs
    simp

/-- If a single allowed element `v ∈ allowed` belongs to every set in `F`, then
`greedyHittingSet F allowed` terminates in at most one step with cardinality at most `1`. -/
theorem card_greedyHittingSet_le_one_of_forall_mem {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (allowed : Finset α) {v : α}
    (hv : v ∈ allowed) (hAll : ∀ S ∈ F, v ∈ S) :
    (greedyHittingSet F allowed).card ≤ 1 := by
  by_cases hEmpty : F = ∅
  · rw [hEmpty, greedyHittingSet_empty]
    simp
  · obtain ⟨S₀, hS₀⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
    have hAllow : allowed.Nonempty := ⟨v, hv⟩
    rw [greedyHittingSet_def]
    dsimp only
    rw [dite_eq_left hAllow]
    set score : α → ℕ := fun x ↦ (F.filter fun S ↦ x ∈ S).card
    set x := (Finset.exists_max_image allowed score hAllow).choose
    have hSpec := (Finset.exists_max_image allowed score hAllow).choose_spec
    have hAllHitByV : (F.filter fun S ↦ v ∈ S) = F := by
      ext S
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hAll S
    have hvScore : score v = F.card := by
      simp [score, hAllHitByV]
    have hxLe : score x ≤ F.card := Finset.card_filter_le _ _
    have hxGe : score v ≤ score x := hSpec.2 v hv
    have hxEq : score x = F.card := le_antisymm hxLe (hvScore ▸ hxGe)
    have hPos : 0 < score x := by
      rw [hxEq]
      exact Finset.card_pos.mpr ⟨S₀, hS₀⟩
    rw [ite_eq_left hPos]
    have hRemZero : (F.filter fun S ↦ x ∉ S).card = 0 := by
      have hSplit := card_filter_add_card_filter_not F x
      have hScoreDef : (F.filter fun S ↦ x ∈ S).card = score x := rfl
      omega
    have hRemEmpty : (F.filter fun S ↦ x ∉ S) = ∅ :=
      Finset.card_eq_zero.mp hRemZero
    simp [hRemEmpty]

end GreedyHittingSet

end CodingTheory
