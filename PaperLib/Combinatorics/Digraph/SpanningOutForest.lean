module

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# Maximal Spanning Out-Forests, Parent-Selection Enumeration, and Rooted Components

This module develops the theory of maximal spanning out-forests of directed graphs on arbitrary
and finite vertex types `V`, building on `PaperLib.Combinatorics.Digraph.OutForest` and
`PaperLib.Combinatorics.Digraph.RootedForest`:

1. **Finite neighborhood and reachability finsets**:
   (`Digraph.outNeighborsFinset`, `Digraph.inNeighborsFinset`, `Digraph.strictSuccessorsFinset`,
   `Digraph.closedSuccessorsFinset`, `Digraph.strictPredecessorsFinset`,
   `Digraph.closedPredecessorsFinset`, `Digraph.sourceFinset`, `Digraph.nonSourceFinset` using
   `Classical.decPred` to avoid decidability diamonds).
2. **Out-forest / rooted-forest and rooted-tree bridges**:
   the unconditional equivalence `Digraph.isOutForest_iff_isRootedForest`, finite characterization
   `Digraph.isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected`, uniqueness of the reaching
   root `Digraph.IsQuasiStronglyConnected.existsUnique_root_of_isAcyclic`, weak-component carrier
   characterization `Digraph.IsOutForest.wcc_carrier_eq_reflTransGen`, component-source equivalence
   `Digraph.IsOutForest.biUnion_closedSuccessorsFinset_inter_wcc`,
   `Digraph.IsOutForest.sum_wcc_finset_eq_sum_sourceFinset`, and arborescence structure on every
   weak component (`Digraph.IsOutForest.isRootedTree_induce_wcc`).
3. **Descendant decomposition and out-forest telescoping**:
   child-partitioning of strict descendants (`Digraph.IsOutForest.existsUnique_adj_reflTransGen`,
   `Digraph.IsOutForest.disjoint_reflTransGen_of_adj_ne`,
   `Digraph.IsOutForest.biUnion_closedSuccessorsFinset_outNeighborsFinset`,
   `Digraph.IsOutForest.toWCC_induce_strictSuccessors_iff`,
   `Digraph.IsOutForest.outNeighborEquivStrictSuccessorsWCC`) and the subtree-marginal telescoping
   identities (`Digraph.IsOutForest.sum_sub_sum_outNeighbor_eq` and
   `Digraph.IsOutForest.sum_sub_sum_outNeighbor_univ_eq`).
4. **Maximal spanning out-forests, arc grafting, and parent-choice bijection**:
   `Digraph.IsMaximalSpanningOutForest`, universal existence
   `Digraph.exists_isMaximalSpanningOutForest`, parent-choice realization `Digraph.ofParentChoice`,
   canonical bijection `Digraph.IsAcyclic.maximalOutForestEquivParentChoice` on arbitrary (possibly
   infinite) acyclic digraphs, locality under agreeing parent choices
   (`Digraph.ofParentChoice_reflTransGen_eq_of_eq_on_transGen`), and single-arc grafting
   (`Digraph.IsOutForest.sup_singleton_isOutForest`) with descendant-partition updates.
5. **Finite enumeration, arc deletion, and quasi-strong connectivity**:
   `Digraph.maximalSpanningOutForestFinset`,
   `Digraph.IsAcyclic.maximalOutForestFinsetEquivPi`, the exact product formula
   `Digraph.IsAcyclic.card_maximalSpanningOutForestFinset`
   ($|\mathcal{F}(D)| = \prod_{v \notin \mathrm{So}(D)} d^-_D(v)$), single-source
   and all-arborescence characterizations of quasi-strong connectivity
   (`Digraph.IsAcyclic.isQuasiStronglyConnected_iff_card_sources_eq_one`,
   `Digraph.IsAcyclic.isQuasiStronglyConnected_iff_forall_isMaximalSpanningOutForest_isRootedTree`,
   `Digraph.IsAcyclic.isQuasiStronglyConnected_iff_exists_isMaximalSpanningOutForest_isRootedTree`),
   and `Fin 3` witnesses (`Digraph.cycleFinThree` showing acyclicity is sharp in the enumeration
   formula and `Digraph.outStarFinThree`).

## Main declarations

- `Digraph.outNeighborsFinset`, `Digraph.inNeighborsFinset`, `Digraph.strictSuccessorsFinset`,
  `Digraph.closedSuccessorsFinset`, `Digraph.strictPredecessorsFinset`,
  `Digraph.closedPredecessorsFinset`, `Digraph.sourceFinset`, `Digraph.nonSourceFinset`
- `Digraph.isOutForest_iff_isRootedForest`,
  `Digraph.isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected`,
  `Digraph.IsOutForest.wccEquivSourceFinset`,
  `Digraph.IsOutForest.biUnion_closedSuccessorsFinset_inter_wcc`,
  `Digraph.IsOutForest.sum_wcc_finset_eq_sum_sourceFinset`,
  `Digraph.IsOutForest.isRootedTree_induce_wcc`
- `Digraph.IsOutForest.existsUnique_adj_reflTransGen`,
  `Digraph.IsOutForest.toWCC_induce_strictSuccessors_iff`,
  `Digraph.IsOutForest.outNeighborEquivStrictSuccessorsWCC`,
  `Digraph.IsOutForest.sum_sub_sum_outNeighbor_eq`,
  `Digraph.IsOutForest.sum_sub_sum_outNeighbor_univ_eq`
- `Digraph.IsMaximalSpanningOutForest`, `Digraph.exists_isMaximalSpanningOutForest`,
  `Digraph.ofParentChoice`, `Digraph.IsAcyclic.isMaximalSpanningOutForest_iff`,
  `Digraph.IsAcyclic.maximalOutForestEquivParentChoice`,
  `Digraph.ofParentChoice_reflTransGen_eq_of_eq_on_transGen`,
  `Digraph.IsOutForest.sup_singleton_isOutForest`
- `Digraph.maximalSpanningOutForestFinset`, `Digraph.parentChoiceEquivPi`,
  `Digraph.IsAcyclic.maximalOutForestFinsetEquivPi`,
  `Digraph.IsAcyclic.sum_maximalSpanningOutForestFinset`,
  `Digraph.IsAcyclic.card_maximalSpanningOutForestFinset`,
  `Digraph.IsAcyclic.isQuasiStronglyConnected_iff_card_sources_eq_one`,
  `Digraph.IsAcyclic.isQuasiStronglyConnected_iff_forall_isMaximalSpanningOutForest_isRootedTree`,
  `Digraph.card_maximalSpanningOutForestFinset_cycleFinThree_ne`

## References

* Ramón Flores, Elisenda Molina, Juan Tejada, *Measuring leadership and productivity in an
  organisational structure*, arXiv:2508.00181 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section NeighborhoodFinsets

variable {V : Type*} [Fintype V]

/-- The finite set of immediate out-neighbors `{w | D.Adj v w}` of `v` in `D`. -/
noncomputable def outNeighborsFinset (D : Digraph V) (v : V) : Finset V :=
  @Finset.filter V (fun w ↦ D.Adj v w) (Classical.decPred _) Finset.univ

lemma outNeighborsFinset_def (D : Digraph V) (v : V) :
    D.outNeighborsFinset v =
      @Finset.filter V (fun w ↦ D.Adj v w) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_outNeighborsFinset {D : Digraph V} {v w : V} :
    w ∈ D.outNeighborsFinset v ↔ D.Adj v w := by
  simp [outNeighborsFinset_def]

@[simp] theorem coe_outNeighborsFinset (D : Digraph V) (v : V) :
    (D.outNeighborsFinset v : Set V) = D.outNeighborSet v := by
  ext w; simp

theorem card_outNeighborsFinset (D : Digraph V) (v : V) :
    (D.outNeighborsFinset v).card = D.outDegree v := by
  rw [outDegree_def, ← Set.ncard_coe_finset, coe_outNeighborsFinset]

@[simp] theorem outNeighborsFinset_bot (v : V) : (⊥ : Digraph V).outNeighborsFinset v = ∅ := by
  ext w; simp

/-- The finite set of immediate in-neighbors `{u | D.Adj u v}` of `v` in `D`. -/
noncomputable def inNeighborsFinset (D : Digraph V) (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ

lemma inNeighborsFinset_def (D : Digraph V) (v : V) :
    D.inNeighborsFinset v =
      @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_inNeighborsFinset {D : Digraph V} {u v : V} :
    u ∈ D.inNeighborsFinset v ↔ D.Adj u v := by
  simp [inNeighborsFinset_def]

@[simp] theorem coe_inNeighborsFinset (D : Digraph V) (v : V) :
    (D.inNeighborsFinset v : Set V) = D.inNeighborSet v := by
  ext u; simp

theorem card_inNeighborsFinset (D : Digraph V) (v : V) :
    (D.inNeighborsFinset v).card = D.inDegree v := by
  rw [inDegree_def, ← Set.ncard_coe_finset, coe_inNeighborsFinset]

@[simp] theorem inNeighborsFinset_bot (v : V) : (⊥ : Digraph V).inNeighborsFinset v = ∅ := by
  ext u; simp

/-- The finite set of strict successors `{w | TransGen D.Adj v w}` of `v` in `D`. -/
noncomputable def strictSuccessorsFinset (D : Digraph V) (v : V) : Finset V :=
  @Finset.filter V (fun w ↦ TransGen D.Adj v w) (Classical.decPred _) Finset.univ

lemma strictSuccessorsFinset_def (D : Digraph V) (v : V) :
    D.strictSuccessorsFinset v =
      @Finset.filter V (fun w ↦ TransGen D.Adj v w) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_strictSuccessorsFinset {D : Digraph V} {v w : V} :
    w ∈ D.strictSuccessorsFinset v ↔ TransGen D.Adj v w := by
  simp [strictSuccessorsFinset_def]

@[simp] theorem strictSuccessorsFinset_bot (v : V) :
    (⊥ : Digraph V).strictSuccessorsFinset v = ∅ := by
  ext w; simp only [mem_strictSuccessorsFinset, Finset.notMem_empty, iff_false]
  intro h; obtain ⟨_, hadj, -⟩ := TransGen.head'_iff.mp h; exact hadj

/-- The finite set of closed successors `{w | ReflTransGen D.Adj v w}` of `v` in `D`. -/
noncomputable def closedSuccessorsFinset (D : Digraph V) (v : V) : Finset V :=
  @Finset.filter V (fun w ↦ ReflTransGen D.Adj v w) (Classical.decPred _) Finset.univ

lemma closedSuccessorsFinset_def (D : Digraph V) (v : V) :
    D.closedSuccessorsFinset v =
      @Finset.filter V (fun w ↦ ReflTransGen D.Adj v w) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_closedSuccessorsFinset {D : Digraph V} {v w : V} :
    w ∈ D.closedSuccessorsFinset v ↔ ReflTransGen D.Adj v w := by
  simp [closedSuccessorsFinset_def]

theorem self_mem_closedSuccessorsFinset (D : Digraph V) (v : V) :
    v ∈ D.closedSuccessorsFinset v :=
  mem_closedSuccessorsFinset.mpr .refl

@[simp] theorem closedSuccessorsFinset_bot (v : V) :
    (⊥ : Digraph V).closedSuccessorsFinset v = {v} := by
  ext w
  simp only [mem_closedSuccessorsFinset, Finset.mem_singleton]
  constructor
  · intro h
    cases h with
    | refl => rfl
    | tail _ hadj => exact hadj.elim
  · rintro rfl; exact .refl

theorem closedSuccessorsFinset_eq_insert_strict [DecidableEq V] (D : Digraph V) (v : V) :
    D.closedSuccessorsFinset v = insert v (D.strictSuccessorsFinset v) := by
  ext w
  simp only [mem_closedSuccessorsFinset, Finset.mem_insert, mem_strictSuccessorsFinset]
  rw [reflTransGen_iff_eq_or_transGen, eq_comm]

theorem IsAcyclic.notMem_strictSuccessorsFinset_self {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    v ∉ D.strictSuccessorsFinset v := fun hv ↦
  hD v (mem_strictSuccessorsFinset.mp hv)

theorem IsAcyclic.strictSuccessorsFinset_eq_erase [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) (v : V) :
    D.strictSuccessorsFinset v = (D.closedSuccessorsFinset v).erase v := by
  ext w
  simp only [mem_strictSuccessorsFinset, Finset.mem_erase, mem_closedSuccessorsFinset]
  refine ⟨fun h ↦ ⟨fun hwe ↦ hD v (hwe ▸ h), h.to_reflTransGen⟩, fun ⟨hne, h⟩ ↦ ?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp h with heq | htr
  · exact absurd heq hne
  · exact htr

/-- The finite set of strict predecessors `{u | TransGen D.Adj u v}` of `v` in `D`. -/
noncomputable def strictPredecessorsFinset (D : Digraph V) (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ TransGen D.Adj u v) (Classical.decPred _) Finset.univ

lemma strictPredecessorsFinset_def (D : Digraph V) (v : V) :
    D.strictPredecessorsFinset v =
      @Finset.filter V (fun u ↦ TransGen D.Adj u v) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_strictPredecessorsFinset {D : Digraph V} {u v : V} :
    u ∈ D.strictPredecessorsFinset v ↔ TransGen D.Adj u v := by
  simp [strictPredecessorsFinset_def]

/-- The finite set of closed predecessors `{u | ReflTransGen D.Adj u v}` of `v` in `D`. -/
noncomputable def closedPredecessorsFinset (D : Digraph V) (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ ReflTransGen D.Adj u v) (Classical.decPred _) Finset.univ

lemma closedPredecessorsFinset_def (D : Digraph V) (v : V) :
    D.closedPredecessorsFinset v =
      @Finset.filter V (fun u ↦ ReflTransGen D.Adj u v) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_closedPredecessorsFinset {D : Digraph V} {u v : V} :
    u ∈ D.closedPredecessorsFinset v ↔ ReflTransGen D.Adj u v := by
  simp [closedPredecessorsFinset_def]

/-- The finite set of sources `{v | D.IsSource v}` of `D`. -/
noncomputable def sourceFinset (D : Digraph V) : Finset V :=
  @Finset.filter V (fun v ↦ D.IsSource v) (Classical.decPred _) Finset.univ

lemma sourceFinset_def (D : Digraph V) :
    D.sourceFinset = @Finset.filter V (fun v ↦ D.IsSource v) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_sourceFinset {D : Digraph V} {v : V} :
    v ∈ D.sourceFinset ↔ D.IsSource v := by
  simp [sourceFinset_def]

@[simp] theorem coe_sourceFinset (D : Digraph V) : (D.sourceFinset : Set V) = D.rootSet := by
  ext v; simp

@[simp] theorem sourceFinset_bot : (⊥ : Digraph V).sourceFinset = Finset.univ := by
  ext v; simp

/-- The finite set of non-source vertices `{v | ¬ D.IsSource v}` of `D`. -/
noncomputable def nonSourceFinset (D : Digraph V) : Finset V :=
  @Finset.filter V (fun v ↦ ¬ D.IsSource v) (Classical.decPred _) Finset.univ

lemma nonSourceFinset_def (D : Digraph V) :
    D.nonSourceFinset =
      @Finset.filter V (fun v ↦ ¬ D.IsSource v) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_nonSourceFinset {D : Digraph V} {v : V} :
    v ∈ D.nonSourceFinset ↔ ¬ D.IsSource v := by
  simp [nonSourceFinset_def]

theorem nonSourceFinset_eq_compl_sourceFinset [DecidableEq V] (D : Digraph V) :
    D.nonSourceFinset = D.sourceFinsetᶜ := by
  ext v; simp

@[simp] theorem nonSourceFinset_bot : (⊥ : Digraph V).nonSourceFinset = ∅ := by
  ext v; simp

end NeighborhoodFinsets

section RootedBridge

variable {V : Type*}

/-- Every out-forest is a rooted forest and conversely, on an arbitrary vertex type `V`. -/
theorem isOutForest_iff_isRootedForest {F : Digraph V} :
    F.IsOutForest ↔ F.IsRootedForest := by
  rw [isOutForest_iff, isRootedForest_iff, isOrientedForest_iff]
  refine ⟨fun ⟨hacyc, huniq⟩ ↦ ?_, fun ⟨⟨_, hsimp⟩, hsub⟩ ↦ ?_⟩
  · refine ⟨⟨hacyc.isOriented, ?_⟩, fun v _ h₁ _ h₂ ↦ huniq _ _ v h₁ h₂⟩
    exact (isOutForest_iff.mpr ⟨hacyc, huniq⟩).isAcyclic_toSimpleGraphInclusive
  · have hrf : F.IsRootedForest := isRootedForest_iff.mpr
      ⟨isOrientedForest_iff.mpr ⟨‹_›, hsimp⟩, hsub⟩
    exact ⟨hrf.isAcyclic, fun _ _ _ h₁ h₂ ↦ hrf.eq_of_adj_right h₁ h₂⟩

/-- Convert `F.IsOutForest` into `F.IsRootedForest`. -/
theorem IsOutForest.isRootedForest {F : Digraph V} (h : F.IsOutForest) : F.IsRootedForest :=
  isOutForest_iff_isRootedForest.mp h

/-- Convert `F.IsRootedForest` into `F.IsOutForest`. -/
theorem IsRootedForest.isOutForest {F : Digraph V} (h : F.IsRootedForest) : F.IsOutForest :=
  isOutForest_iff_isRootedForest.mpr h

/-- In an acyclic digraph, any globally reaching root is unique. -/
theorem IsQuasiStronglyConnected.existsUnique_root_of_isAcyclic {D : Digraph V}
    (hacyc : D.IsAcyclic) (hqsc : D.IsQuasiStronglyConnected) :
    ∃! r : V, ∀ v : V, ReflTransGen D.Adj r v := by
  obtain ⟨r, hr⟩ := isQuasiStronglyConnected_iff.mp hqsc
  exact ⟨r, hr, fun r' hr' ↦ hacyc.eq_of_reflTransGen (hr' r) (hr r')⟩

/-- In an acyclic digraph, any vertex reaching all vertices is the unique source. -/
theorem IsAcyclic.isSource_root_of_forall_reflTransGen {D : Digraph V} (hacyc : D.IsAcyclic)
    {r : V} (hr : ∀ v : V, ReflTransGen D.Adj r v) :
    D.IsSource r ∧ ∀ s : V, D.IsSource s → s = r := by
  refine ⟨fun u hur ↦ hacyc r (TransGen.tail' (hr u) hur), fun s hs ↦ ?_⟩
  exact (hs.eq_of_reflTransGen (hr s)).symm

/-- A finite digraph is a rooted tree (arborescence) if and only if it is both an out-forest and
quasi-strongly connected. -/
theorem isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected [Finite V] {F : Digraph V} :
    F.IsRootedTree ↔ F.IsOutForest ∧ F.IsQuasiStronglyConnected := by
  constructor
  · intro h
    rw [isRootedTree_iff, isOrientedTree_iff] at h
    have _ : Nonempty V := h.1.2.connected.nonempty
    have hrt : F.IsRootedTree := isRootedTree_iff.mpr ⟨isOrientedTree_iff.mpr h.1, h.2⟩
    obtain ⟨r, ⟨-, hr⟩, -⟩ := hrt.existsUnique_root
    exact ⟨hrt.isRootedForest.isOutForest, isQuasiStronglyConnected_iff.mpr ⟨r, hr⟩⟩
  · rintro ⟨hout, hqsc⟩
    obtain ⟨r, _⟩ := isQuasiStronglyConnected_iff.mp hqsc
    have _ : Nonempty V := ⟨r⟩
    have hconn : F.toSimpleGraphInclusive.Connected := ⟨hqsc.preconnected⟩
    exact isRootedTree_iff.mpr
      ⟨isOrientedTree_iff.mpr ⟨hout.isOriented, ⟨hconn, hout.isAcyclic_toSimpleGraphInclusive⟩⟩,
        hout.inNeighborSet_subsingleton⟩

/-- In an out-forest, the carrier of a weak component `W` containing a source `r` equals the
reachable set of `r`. -/
theorem IsOutForest.wcc_carrier_eq_reflTransGen {F : Digraph V} (h : F.IsOutForest)
    {W : F.WCC} {r : V} (hrW : r ∈ W.carrier) (hr : F.IsSource r) :
    W.carrier = {v : V | ReflTransGen F.Adj r v} := by
  ext v
  rw [WCC.mem_carrier, Set.mem_ofPred_eq]
  exact ⟨fun hv ↦ h.reflTransGen_of_isSource_of_mem_carrier hrW hr (WCC.mem_carrier.mpr hv),
    fun hrv ↦ (toWCC_eq_of_reflTransGen hrv).symm.trans (WCC.mem_carrier.mp hrW)⟩

/-- In a finite out-forest, every weak component's finset equals `F.closedSuccessorsFinset r` for
its unique root `r`. -/
theorem IsOutForest.wcc_finset_eq_closedSuccessorsFinset [Fintype V] {F : Digraph V}
    (h : F.IsOutForest) {W : F.WCC} {r : V} (hrW : r ∈ W.finset) (hr : F.IsSource r) :
    W.finset = F.closedSuccessorsFinset r := by
  ext v
  rw [WCC.mem_finset, mem_closedSuccessorsFinset]
  have hset := h.wcc_carrier_eq_reflTransGen (WCC.mem_carrier.mpr (WCC.mem_finset.mp hrW)) hr
  have hv_iff : F.toWCC v = W ↔ v ∈ W.carrier := Iff.rfl
  rw [hv_iff, hset, Set.mem_ofPred_eq]

/-- In a finite out-forest, weakly connected components are canonically equivalent to sources via
choosing the unique component root. -/
noncomputable def IsOutForest.wccEquivSourceFinset [Fintype V] {F : Digraph V}
    (h : F.IsOutForest) : F.WCC ≃ F.sourceFinset where
  toFun W := ⟨(h.existsUnique_root_in_wcc W).choose,
    mem_sourceFinset.mpr (h.existsUnique_root_in_wcc W).choose_spec.1.2⟩
  invFun r := F.toWCC r.val
  left_inv W := WCC.mem_carrier.mp (h.existsUnique_root_in_wcc W).choose_spec.1.1
  right_inv r := by
    ext
    have hr := (h.existsUnique_root_in_wcc (F.toWCC r.val)).choose_spec.1
    exact (h.toWCC_eq_iff_of_mem_rootSet hr.2 (mem_sourceFinset.mp r.property)).mp
      (WCC.mem_carrier.mp hr.1)

@[simp] theorem IsOutForest.wccEquivSourceFinset_symm_apply [Fintype V] {F : Digraph V}
    (h : F.IsOutForest) (r : F.sourceFinset) :
    h.wccEquivSourceFinset.symm r = F.toWCC r.val := rfl

theorem IsOutForest.wcc_finset_symm_wccEquivSourceFinset [Fintype V] {F : Digraph V}
    (h : F.IsOutForest) (r : F.sourceFinset) :
    (h.wccEquivSourceFinset.symm r).finset = F.closedSuccessorsFinset r.val :=
  h.wcc_finset_eq_closedSuccessorsFinset
    (WCC.mem_finset.mpr rfl) (mem_sourceFinset.mp r.property)

/-- Distinct sources in a finite out-forest have disjoint closed successor finsets. -/
theorem IsOutForest.pairwiseDisjoint_closedSuccessorsFinset_sourceFinset [Fintype V]
    {F : Digraph V} (h : F.IsOutForest) :
    (F.sourceFinset : Set V).PairwiseDisjoint F.closedSuccessorsFinset := by
  intro r₁ hr₁ r₂ hr₂ hne
  change Disjoint (F.closedSuccessorsFinset r₁) (F.closedSuccessorsFinset r₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_closedSuccessorsFinset] at hv₁ hv₂
  have h1 : F.toWCC r₁ = F.toWCC r₂ :=
    (toWCC_eq_of_reflTransGen hv₁).trans (toWCC_eq_of_reflTransGen hv₂).symm
  exact hne ((h.toWCC_eq_iff_of_mem_rootSet (mem_sourceFinset.mp hr₁)
    (mem_sourceFinset.mp hr₂)).mp h1)

/-- In a finite out-forest, the disjoint union of `F.closedSuccessorsFinset r` over all sources
`r ∈ F.sourceFinset` covers `Finset.univ`. -/
theorem IsOutForest.biUnion_closedSuccessorsFinset_sourceFinset [Fintype V] [DecidableEq V]
    {F : Digraph V} (h : F.IsOutForest) :
    F.sourceFinset.biUnion F.closedSuccessorsFinset = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, mem_sourceFinset, mem_closedSuccessorsFinset,
    Finset.mem_univ, iff_true]
  obtain ⟨r, ⟨hr, hrv⟩, -⟩ := h.existsUnique_root_reflTransGen v
  exact ⟨r, hr, hrv⟩

/-- In a finite out-forest `F ≤ D`, every weak component `C.finset` of `D` is partitioned by the
closed successor finsets of the sources of `F` lying in `C.finset`. -/
theorem IsOutForest.biUnion_closedSuccessorsFinset_inter_wcc [Fintype V] [DecidableEq V]
    {D F : Digraph V} (hF : F.IsOutForest) (hle : F ≤ D) (C : D.WCC) :
    (F.sourceFinset ∩ C.finset).biUnion F.closedSuccessorsFinset = C.finset := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_inter, mem_sourceFinset, WCC.mem_finset,
    mem_closedSuccessorsFinset]
  constructor
  · rintro ⟨r, ⟨-, hrC⟩, hrv⟩
    exact (toWCC_eq_of_reflTransGen (ReflTransGen.mono hle _ _ hrv)).symm.trans hrC
  · intro hvC
    obtain ⟨r, ⟨hr, hrv⟩, -⟩ := hF.existsUnique_root_reflTransGen v
    exact ⟨r, ⟨hr, (toWCC_eq_of_reflTransGen (ReflTransGen.mono hle _ _ hrv)).trans hvC⟩, hrv⟩

/-- Summing any function `g : Finset V → β` over all weak components of a finite out-forest `F`
equals summing `g (F.closedSuccessorsFinset r)` over all sources `r ∈ F.sourceFinset`. -/
theorem IsOutForest.sum_wcc_finset_eq_sum_sourceFinset [Fintype V] {β : Type*} [AddCommMonoid β]
    {F : Digraph V} (hF : F.IsOutForest) [Fintype F.WCC] (g : Finset V → β) :
    ∑ W : F.WCC, g W.finset = ∑ r ∈ F.sourceFinset, g (F.closedSuccessorsFinset r) := by
  rw [← Finset.sum_coe_sort F.sourceFinset]
  exact Fintype.sum_equiv hF.wccEquivSourceFinset _ _ fun W ↦ by
    congr 1
    exact hF.wcc_finset_eq_closedSuccessorsFinset
      (WCC.mem_finset.mpr (hF.wccEquivSourceFinset.left_inv W))
      (mem_sourceFinset.mp (hF.wccEquivSourceFinset W).property)

/-- Every weak component of a finite out-forest induces a rooted tree (arborescence). -/
theorem IsOutForest.isRootedTree_induce_wcc [Finite V] {F : Digraph V} (h : F.IsOutForest)
    (W : F.WCC) : (F.induce W.carrier).IsRootedTree := by
  obtain ⟨r, ⟨hrW, hr⟩, -⟩ := h.existsUnique_root_in_wcc W
  have hlift : ∀ {z : V}, ReflTransGen F.Adj r z → (hz : z ∈ W.carrier) →
      ReflTransGen (F.induce W.carrier).Adj ⟨r, hrW⟩ ⟨z, hz⟩ := by
    intro z hrz hz
    induction hrz with
    | refl => exact .refl
    | @tail a b _ hbc ih =>
      exact (ih (WCC.mem_carrier_of_adj_right hz hbc)).tail (induce_adj.mpr hbc)
  exact isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected.mpr
    ⟨h.induce W.carrier, isQuasiStronglyConnected_iff.mpr ⟨⟨r, hrW⟩, fun ⟨v, hvW⟩ ↦
      hlift (h.reflTransGen_of_isSource_of_mem_carrier hrW hr hvW) hvW⟩⟩

end RootedBridge

section DescendantDecomposition

variable {V : Type*}

/-- In an out-forest, every strict descendant `x` of `i` (`TransGen F.Adj i x`) descends from a
unique immediate out-neighbor `c` of `i`. -/
theorem IsOutForest.existsUnique_adj_reflTransGen {F : Digraph V} (h : F.IsOutForest) {i x : V}
    (hix : TransGen F.Adj i x) : ∃! c : V, F.Adj i c ∧ ReflTransGen F.Adj c x := by
  obtain ⟨c, hic, hcx⟩ := TransGen.head'_iff.mp hix
  refine ⟨c, ⟨hic, hcx⟩, fun c' ⟨hic', hc'x⟩ ↦ ?_⟩
  rcases h.comparable_of_reflTransGen_right hc'x hcx with hc'c | hcc'
  · cases reflTransGen_iff_eq_or_transGen.mp hc'c with
    | inl heq => exact heq.symm
    | inr htr =>
      obtain ⟨p, hpc', hpc⟩ := TransGen.tail'_iff.mp htr
      have hpi : p = i := h.eq_of_adj_right hpc hic
      exact absurd (TransGen.head' hic' (hpi ▸ hpc')) (h.isAcyclic i)
  · cases reflTransGen_iff_eq_or_transGen.mp hcc' with
    | inl heq => exact heq
    | inr htr =>
      obtain ⟨p, hpc, hpc'⟩ := TransGen.tail'_iff.mp htr
      have hpi : p = i := h.eq_of_adj_right hpc' hic'
      exact absurd (TransGen.head' hic (hpi ▸ hpc)) (h.isAcyclic i)

/-- In an out-forest, distinct children `c₁ ≠ c₂` of a vertex `i` have disjoint descendant sets. -/
theorem IsOutForest.disjoint_reflTransGen_of_adj_ne {F : Digraph V} (h : F.IsOutForest)
    {i c₁ c₂ : V} (hc₁ : F.Adj i c₁) (hc₂ : F.Adj i c₂) (hne : c₁ ≠ c₂) :
    Disjoint {x : V | ReflTransGen F.Adj c₁ x} {x : V | ReflTransGen F.Adj c₂ x} := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  have hc₁_uniq := h.existsUnique_adj_reflTransGen (TransGen.head' hc₁ hx₁)
  exact hc₁_uniq.unique ⟨hc₁, hx₁⟩ ⟨hc₂, hx₂⟩

/-- In a finite out-forest, distinct children of `i` have disjoint `closedSuccessorsFinset`s. -/
theorem IsOutForest.pairwiseDisjoint_closedSuccessorsFinset_outNeighborsFinset [Fintype V]
    {F : Digraph V} (h : F.IsOutForest) (i : V) :
    (F.outNeighborsFinset i : Set V).PairwiseDisjoint F.closedSuccessorsFinset := by
  intro c₁ hc₁ c₂ hc₂ hne
  change Disjoint (F.closedSuccessorsFinset c₁) (F.closedSuccessorsFinset c₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact Set.disjoint_left.mp
    (h.disjoint_reflTransGen_of_adj_ne (mem_outNeighborsFinset.mp hc₁)
      (mem_outNeighborsFinset.mp hc₂) hne)
    (mem_closedSuccessorsFinset.mp hx₁) (mem_closedSuccessorsFinset.mp hx₂)

/-- In a finite out-forest, the strict successors of `i` equal the disjoint union of the closed
successors of its immediate children. -/
theorem IsOutForest.biUnion_closedSuccessorsFinset_outNeighborsFinset [Fintype V] [DecidableEq V]
    {F : Digraph V} (h : F.IsOutForest) (i : V) :
    (F.outNeighborsFinset i).biUnion F.closedSuccessorsFinset = F.strictSuccessorsFinset i := by
  ext x
  simp only [Finset.mem_biUnion, mem_outNeighborsFinset, mem_closedSuccessorsFinset,
    mem_strictSuccessorsFinset]
  exact ⟨fun ⟨c, hic, hcx⟩ ↦ TransGen.head' hic hcx,
    fun hix ↦ (h.existsUnique_adj_reflTransGen hix).exists⟩

private lemma eq_child_of_adj_strictSuccessors {F : Digraph V} (h : F.IsOutForest) {i : V}
    {x y c₁ c₂ : V} (hx : ReflTransGen F.Adj c₁ x) (hy : ReflTransGen F.Adj c₂ y)
    (hc₁ : F.Adj i c₁) (hc₂ : F.Adj i c₂) (hxy : F.Adj x y) : c₁ = c₂ := by
  cases reflTransGen_iff_eq_or_transGen.mp hy with
  | inl hyc₂ =>
    have hxi : x = i := h.eq_of_adj_right hxy (hyc₂ ▸ hc₂)
    rw [hxi] at hx
    exact absurd (TransGen.head' hc₁ hx) (h.isAcyclic i)
  | inr htr =>
    obtain ⟨p, hcp, hpy⟩ := TransGen.tail'_iff.mp htr
    have hxp : x = p := h.eq_of_adj_right hxy hpy
    exact (h.existsUnique_adj_reflTransGen (TransGen.head' hc₁ hx)).unique ⟨hc₁, hx⟩
      ⟨hc₂, hxp ▸ hcp⟩

private lemma toWCC_induce_congr {D : Digraph V} {S T : Set V} (hST : S = T)
    {x y : V} (hxS : x ∈ S) (hyS : y ∈ S) (hxT : x ∈ T) (hyT : y ∈ T) :
    (D.induce S).toWCC ⟨x, hxS⟩ = (D.induce S).toWCC ⟨y, hyS⟩ ↔
      (D.induce T).toWCC ⟨x, hxT⟩ = (D.induce T).toWCC ⟨y, hyT⟩ := by
  subst hST; rfl

/-- In an out-forest `F`, two strict descendants `x, y ∈ {w | TransGen F.Adj i w}` lie in the same
weak component of `F.induce {w | TransGen F.Adj i w}` if and only if they descend from the same
immediate child `c` of `i`. -/
theorem IsOutForest.toWCC_induce_strictSuccessors_iff {F : Digraph V} (h : F.IsOutForest) {i : V}
    {x y : {w : V // TransGen F.Adj i w}} :
    (F.induce {w : V | TransGen F.Adj i w}).toWCC x =
        (F.induce {w : V | TransGen F.Adj i w}).toWCC y ↔
      ∃ c : V, F.Adj i c ∧ ReflTransGen F.Adj c x.val ∧ ReflTransGen F.Adj c y.val := by
  let S : Set V := {w : V | TransGen F.Adj i w}
  constructor
  · intro hwcc
    obtain ⟨p⟩ := toWCC_eq_iff_reachable.mp hwcc
    clear hwcc
    induction p with
    | @nil u =>
      obtain ⟨c, hc, -⟩ := h.existsUnique_adj_reflTransGen u.property
      exact ⟨c, hc.1, hc.2, hc.2⟩
    | @cons u v _ huv _ ih =>
      obtain ⟨c_v, hcv, hcv_reach, hcy⟩ := ih
      obtain ⟨c_u, hcu, -⟩ := h.existsUnique_adj_reflTransGen u.property
      rcases huv.2 with hdir | hrev
      · have hce : c_u = c_v :=
          eq_child_of_adj_strictSuccessors h hcu.2 hcv_reach hcu.1 hcv (induce_adj.mp hdir)
        exact ⟨c_v, hcv, hce ▸ hcu.2, hcy⟩
      · have hce : c_v = c_u :=
          eq_child_of_adj_strictSuccessors h hcv_reach hcu.2 hcv hcu.1 (induce_adj.mp hrev)
        exact ⟨c_v, hcv, hce.symm ▸ hcu.2, hcy⟩
  · rintro ⟨c, hic, hcx, hcy⟩
    have hlift : ∀ {z : V} (hz : ReflTransGen F.Adj c z) (hcS : c ∈ S) (hzS : z ∈ S),
        ReflTransGen (F.induce S).Adj ⟨c, hcS⟩ ⟨z, hzS⟩ := by
      intro z hz hcS hzS
      induction hz with
      | refl => exact .refl
      | @tail a b hca hab ih =>
        exact (ih (TransGen.head' hic hca)).tail (induce_adj.mpr hab)
    have hcS : c ∈ S := .single hic
    exact (toWCC_eq_of_reflTransGen (hlift hcx hcS x.property)).symm.trans
      (toWCC_eq_of_reflTransGen (hlift hcy hcS y.property))

/-- In a finite out-forest `F`, the immediate children `F.outNeighborsFinset i` correspond
bijectively to the weak components of the strict-descendant subdigraph
`F.induce (F.strictSuccessorsFinset i : Set V)`. -/
noncomputable def IsOutForest.outNeighborEquivStrictSuccessorsWCC [Fintype V] {F : Digraph V}
    (h : F.IsOutForest) (i : V) :
    F.outNeighborsFinset i ≃ (F.induce (F.strictSuccessorsFinset i : Set V)).WCC where
  toFun c :=
    (F.induce (F.strictSuccessorsFinset i : Set V)).toWCC
      ⟨c.val, Finset.mem_coe.mpr
        (mem_strictSuccessorsFinset.mpr (.single (mem_outNeighborsFinset.mp c.property)))⟩
  invFun W :=
    ⟨(h.existsUnique_adj_reflTransGen
      (mem_strictSuccessorsFinset.mp
          (Finset.mem_coe.mp W.carrier_nonempty.choose.property))).choose,
      mem_outNeighborsFinset.mpr
        (h.existsUnique_adj_reflTransGen
          (mem_strictSuccessorsFinset.mp
            (Finset.mem_coe.mp W.carrier_nonempty.choose.property))).choose_spec.1.1⟩
  left_inv c := by
    ext
    let S : Set V := (F.strictSuccessorsFinset i : Set V)
    have hS_eq : S = {w : V | TransGen F.Adj i w} := by ext w; simp [S]
    let hc_tr : TransGen F.Adj i c.val := .single (mem_outNeighborsFinset.mp c.property)
    let hcS : c.val ∈ S := Finset.mem_coe.mpr (mem_strictSuccessorsFinset.mpr hc_tr)
    let W := (F.induce S).toWCC ⟨c.val, hcS⟩
    let w := W.carrier_nonempty.choose
    have hw_tr : TransGen F.Adj i w.val :=
        mem_strictSuccessorsFinset.mp (Finset.mem_coe.mp w.property)
    have hw_spec := (h.existsUnique_adj_reflTransGen hw_tr).choose_spec.1
    have hEq : (F.induce S).toWCC ⟨c.val, hcS⟩ = (F.induce S).toWCC w :=
      (WCC.mem_carrier.mp W.carrier_nonempty.choose_spec).symm
    have hEq' := (toWCC_induce_congr hS_eq hcS w.property hc_tr hw_tr).mp hEq
    obtain ⟨c', hc', hc'1, hc'w⟩ := h.toWCC_induce_strictSuccessors_iff.mp hEq'
    have hc'c : c' = c.val := (h.existsUnique_adj_reflTransGen hc_tr).unique
      ⟨hc', hc'1⟩ ⟨mem_outNeighborsFinset.mp c.property, .refl⟩
    exact ((h.existsUnique_adj_reflTransGen hw_tr).unique hw_spec ⟨hc', hc'w⟩).trans hc'c
  right_inv W := by
    let S : Set V := (F.strictSuccessorsFinset i : Set V)
    have hS_eq : S = {w : V | TransGen F.Adj i w} := by ext w; simp [S]
    let w := W.carrier_nonempty.choose
    have hW : (F.induce S).toWCC w = W := WCC.mem_carrier.mp W.carrier_nonempty.choose_spec
    have hw_tr : TransGen F.Adj i w.val :=
        mem_strictSuccessorsFinset.mp (Finset.mem_coe.mp w.property)
    let c := (h.existsUnique_adj_reflTransGen hw_tr).choose
    have hc_spec := (h.existsUnique_adj_reflTransGen hw_tr).choose_spec.1
    have hcS : c ∈ S := Finset.mem_coe.mpr (mem_strictSuccessorsFinset.mpr (.single hc_spec.1))
    have hstep' : (F.induce {w : V | TransGen F.Adj i w}).toWCC ⟨c, .single hc_spec.1⟩ =
        (F.induce {w : V | TransGen F.Adj i w}).toWCC ⟨w.val, hw_tr⟩ :=
      h.toWCC_induce_strictSuccessors_iff.mpr ⟨c, hc_spec.1, .refl, hc_spec.2⟩
    have hstep := (toWCC_induce_congr hS_eq hcS w.property (.single hc_spec.1) hw_tr).mpr hstep'
    exact hstep.trans hW

/-- The vertex finset of the weak component corresponding to child `c` in
`F.induce (F.strictSuccessorsFinset i : Set V)` maps under `Subtype.val` to
`F.closedSuccessorsFinset c`. -/
theorem IsOutForest.map_wcc_finset_outNeighborEquivStrictSuccessorsWCC [Fintype V]
    {F : Digraph V} (h : F.IsOutForest) (i : V) (c : F.outNeighborsFinset i) :
    (h.outNeighborEquivStrictSuccessorsWCC i c).finset.map
        ⟨Subtype.val, Subtype.val_injective⟩ =
      F.closedSuccessorsFinset c.val := by
  let S : Set V := (F.strictSuccessorsFinset i : Set V)
  have hS_eq : S = {w : V | TransGen F.Adj i w} := by ext w; simp [S]
  have hc_tr : TransGen F.Adj i c.val := .single (mem_outNeighborsFinset.mp c.property)
  have hcS : c.val ∈ S := Finset.mem_coe.mpr (mem_strictSuccessorsFinset.mpr hc_tr)
  ext x
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, WCC.mem_finset, Subtype.exists,
    mem_closedSuccessorsFinset]
  constructor
  · rintro ⟨w, hwS, hwW, rfl⟩
    have hw_tr : TransGen F.Adj i w := mem_strictSuccessorsFinset.mp (Finset.mem_coe.mp hwS)
    have hEq' := (toWCC_induce_congr hS_eq hcS hwS hc_tr hw_tr).mp hwW.symm
    obtain ⟨c', hc', hc'c, hc'w⟩ := h.toWCC_induce_strictSuccessors_iff.mp hEq'
    have heq : c' = c.val := (h.existsUnique_adj_reflTransGen hc_tr).unique
      ⟨hc', hc'c⟩ ⟨mem_outNeighborsFinset.mp c.property, .refl⟩
    exact heq ▸ hc'w
  · intro hcx
    have hx_tr : TransGen F.Adj i x := TransGen.head' (mem_outNeighborsFinset.mp c.property) hcx
    have hxS : x ∈ S := Finset.mem_coe.mpr (mem_strictSuccessorsFinset.mpr hx_tr)
    refine ⟨x, hxS, ?_, rfl⟩
    have hEq' := (h.toWCC_induce_strictSuccessors_iff
      (x := ⟨c.val, hc_tr⟩) (y := ⟨x, hx_tr⟩)).mpr
      ⟨c.val, mem_outNeighborsFinset.mp c.property, .refl, hcx⟩
    exact ((toWCC_induce_congr hS_eq hcS hxS hc_tr hx_tr).mpr hEq').symm

/-- **Out-forest subtree telescoping identity**: for any vertex `r` in a finite out-forest `F` and
any additive-group-valued node weight `f : V → β`, summing `f u - ∑ c ∈ F.outNeighborsFinset u, f c`
over `F.closedSuccessorsFinset r` equals `f r`. -/
theorem IsOutForest.sum_sub_sum_outNeighbor_eq [Fintype V] {β : Type*} [AddCommGroup β]
    {F : Digraph V} (h : F.IsOutForest) (f : V → β) (r : V) :
    ∑ u ∈ F.closedSuccessorsFinset r,
        (f u - ∑ c ∈ F.outNeighborsFinset u, f c) = f r := by
  classical
  let S : Finset V := F.closedSuccessorsFinset r
  have hrS : r ∈ S := self_mem_closedSuccessorsFinset F r
  have hchild_mem : ∀ u ∈ S, F.outNeighborsFinset u ⊆ S := by
    intro u hu c hc
    rw [mem_closedSuccessorsFinset] at hu ⊢
    exact hu.tail (mem_outNeighborsFinset.mp hc)
  have hS_split : ∑ u ∈ S, ∑ c ∈ F.outNeighborsFinset u, f c = ∑ c ∈ S.erase r, f c := by
    calc
      ∑ u ∈ S, ∑ c ∈ F.outNeighborsFinset u, f c
          = ∑ u ∈ S, ∑ c ∈ S, if F.Adj u c then f c else 0 := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext c
            simp only [Finset.mem_filter, mem_outNeighborsFinset]
            exact ⟨fun hc ↦ ⟨hchild_mem u hu (mem_outNeighborsFinset.mpr hc), hc⟩, And.right⟩
      _ = ∑ c ∈ S, ∑ u ∈ S, if F.Adj u c then f c else 0 := Finset.sum_comm
      _ = ∑ c ∈ S, if c = r then 0 else f c := by
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            by_cases hcr : c = r
            · subst hcr
              rw [ite_eq_left rfl]
              refine Finset.sum_eq_zero fun u hu ↦ ite_eq_right_iff.mpr fun huc ↦ ?_
              exact absurd (TransGen.tail' (mem_closedSuccessorsFinset.mp hu) huc) (h.isAcyclic c)
            · rw [ite_eq_right hcr]
              have hrc_tr : TransGen F.Adj r c := by
                rcases reflTransGen_iff_eq_or_transGen.mp
                    (mem_closedSuccessorsFinset.mp hc) with hrc | htr
                · exact absurd hrc hcr
                · exact htr
              obtain ⟨p, hpc, hrp⟩ := TransGen.tail'_iff.mp hrc_tr
              have hpS : p ∈ S := mem_closedSuccessorsFinset.mpr hpc
              rw [Finset.sum_eq_single p]
              · exact ite_eq_left hrp
              · intro u _ hup
                exact ite_eq_right_iff.mpr fun huc ↦ absurd (h.eq_of_adj_right huc hrp) hup
              · intro hnp
                exact absurd hpS hnp
      _ = ∑ c ∈ S.erase r, f c := by
            rw [← Finset.add_sum_erase S (fun c ↦ if c = r then 0 else f c) hrS,
              ite_eq_left rfl, zero_add]
            exact Finset.sum_congr rfl fun c hc ↦ ite_eq_right (Finset.ne_of_mem_erase hc)
  rw [Finset.sum_sub_distrib, hS_split, ← Finset.add_sum_erase S f hrS, add_sub_cancel_right]

/-- **Global out-forest telescoping identity**: summing `f u - ∑ c ∈ F.outNeighborsFinset u, f c`
over all vertices `u : V` equals the sum of `f r` over all sources `r ∈ F.sourceFinset`. -/
theorem IsOutForest.sum_sub_sum_outNeighbor_univ_eq [Fintype V] {β : Type*} [AddCommGroup β]
    {F : Digraph V} (h : F.IsOutForest) (f : V → β) :
    ∑ u : V, (f u - ∑ c ∈ F.outNeighborsFinset u, f c) = ∑ r ∈ F.sourceFinset, f r := by
  classical
  calc
    ∑ u : V, (f u - ∑ c ∈ F.outNeighborsFinset u, f c)
        = ∑ u ∈ F.sourceFinset.biUnion F.closedSuccessorsFinset,
            (f u - ∑ c ∈ F.outNeighborsFinset u, f c) := by
          rw [h.biUnion_closedSuccessorsFinset_sourceFinset]
    _ = ∑ r ∈ F.sourceFinset, ∑ u ∈ F.closedSuccessorsFinset r,
            (f u - ∑ c ∈ F.outNeighborsFinset u, f c) :=
          Finset.sum_biUnion h.pairwiseDisjoint_closedSuccessorsFinset_sourceFinset
    _ = ∑ r ∈ F.sourceFinset, f r :=
          Finset.sum_congr rfl fun r _ ↦ h.sum_sub_sum_outNeighbor_eq f r

end DescendantDecomposition

section MaximalSpanningOutForest

variable {V : Type*}

/-- A digraph `F` is a maximal spanning out-forest of `D` if `F` is a spanning subdigraph of `D`
that is an out-forest and adding any arc `(u, v)` of `D` not already in `F` breaks the out-forest
property. -/
def IsMaximalSpanningOutForest (D F : Digraph V) : Prop :=
  F ≤ D ∧ F.IsOutForest ∧
    ∀ ⦃u v : V⦄, D.Adj u v → ¬ F.Adj u v → ¬ (F ⊔ ofArcSet {(u, v)}).IsOutForest

lemma isMaximalSpanningOutForest_def (D F : Digraph V) :
    D.IsMaximalSpanningOutForest F =
      (F ≤ D ∧ F.IsOutForest ∧
        ∀ ⦃u v : V⦄, D.Adj u v → ¬ F.Adj u v → ¬ (F ⊔ ofArcSet {(u, v)}).IsOutForest) :=
  rfl

@[grind =] theorem isMaximalSpanningOutForest_iff {D F : Digraph V} :
    D.IsMaximalSpanningOutForest F ↔
      F ≤ D ∧ F.IsOutForest ∧
        ∀ ⦃u v : V⦄, D.Adj u v → ¬ F.Adj u v → ¬ (F ⊔ ofArcSet {(u, v)}).IsOutForest :=
  .rfl

theorem IsMaximalSpanningOutForest.le {D F : Digraph V} (h : D.IsMaximalSpanningOutForest F) :
    F ≤ D := h.1

theorem IsMaximalSpanningOutForest.isOutForest {D F : Digraph V}
    (h : D.IsMaximalSpanningOutForest F) : F.IsOutForest := h.2.1

theorem IsMaximalSpanningOutForest.isAcyclic {D F : Digraph V}
    (h : D.IsMaximalSpanningOutForest F) : F.IsAcyclic := h.2.1.isAcyclic

/-- Choice of one immediate predecessor in `D` for every non-source vertex `v`. -/
abbrev ParentChoice (D : Digraph V) := ∀ v : V, ¬ D.IsSource v → D.inNeighborSet v

/-- The spanning out-forest of `D` induced by selecting a parent `f v hv` for every non-source
vertex `v`. -/
def ofParentChoice {D : Digraph V} (f : D.ParentChoice) : Digraph V where
  Adj u v := ∃ h : ¬ D.IsSource v, (f v h).val = u

lemma ofParentChoice_def {D : Digraph V} (f : D.ParentChoice) :
    D.ofParentChoice f = ⟨fun u v ↦ ∃ h : ¬ D.IsSource v, (f v h).val = u⟩ := rfl

@[simp, grind =] theorem ofParentChoice_adj {D : Digraph V} (f : D.ParentChoice) (u v : V) :
    (D.ofParentChoice f).Adj u v ↔ ∃ h : ¬ D.IsSource v, (f v h).val = u := .rfl

theorem ofParentChoice_le {D : Digraph V} (f : D.ParentChoice) : D.ofParentChoice f ≤ D := by
  intro u v ⟨h, heq⟩
  exact heq ▸ (f v h).property

/-- Characterization of maximal spanning out-forests of an acyclic digraph `D` as spanning
out-forests retaining at least one incoming arc at every non-source vertex of `D`. -/
theorem IsAcyclic.isMaximalSpanningOutForest_iff {D F : Digraph V} (hD : D.IsAcyclic) :
    D.IsMaximalSpanningOutForest F ↔
      F ≤ D ∧ F.IsOutForest ∧ ∀ v : V, ¬ D.IsSource v → ¬ F.IsSource v := by
  refine ⟨fun ⟨hle, hout, hmax⟩ ↦ ⟨hle, hout, fun v hvD hvF ↦ ?_⟩,
    fun ⟨hle, hout, hns⟩ ↦ ⟨hle, hout, fun u v huv hnuv hadd ↦ ?_⟩⟩
  · have hhex : ∃ u : V, D.Adj u v := by
      by_contra hnone; push Not at hnone; exact hvD hnone
    obtain ⟨u, huv⟩ := hhex
    have hnuv : ¬ F.Adj u v := fun hf ↦ hvF u hf
    refine hmax huv hnuv ⟨hD.anti (sup_le hle fun x y hxy ↦ ?_), fun u₁ u₂ w hw₁ hw₂ ↦ ?_⟩
    · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hxy
      exact hxy.1 ▸ hxy.2 ▸ huv
    · rcases hw₁ with hw₁F | hw₁e <;> rcases hw₂ with hw₂F | hw₂e
      · exact hout.eq_of_adj_right hw₁F hw₂F
      · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hw₂e
        exact absurd (hw₂e.2 ▸ hw₁F) (hvF u₁)
      · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hw₁e
        exact absurd (hw₁e.2 ▸ hw₂F) (hvF u₂)
      · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at hw₁e hw₂e
        exact hw₁e.1.trans hw₂e.1.symm
  · have hvD : ¬ D.IsSource v := fun hs ↦ hs u huv
    have hvF : ¬ F.IsSource v := hns v hvD
    have hhex : ∃ u' : V, F.Adj u' v := by
      by_contra hnone; push Not at hnone; exact hvF hnone
    obtain ⟨u', hu'v⟩ := hhex
    have h1 : (F ⊔ ofArcSet {(u, v)}).Adj u' v := .inl hu'v
    have h2 : (F ⊔ ofArcSet {(u, v)}).Adj u v := .inr (by simp)
    exact hnuv ((hadd.eq_of_adj_right h1 h2) ▸ hu'v)

theorem IsMaximalSpanningOutForest.isSource_iff {D F : Digraph V} (hD : D.IsAcyclic)
    (hF : D.IsMaximalSpanningOutForest F) (v : V) : F.IsSource v ↔ D.IsSource v :=
  ⟨fun h ↦ by_contra fun hnd ↦ ((hD.isMaximalSpanningOutForest_iff.mp hF).2.2 v hnd) h,
    fun h ↦ h.anti hF.le⟩

theorem IsAcyclic.isMaximalSpanningOutForest_ofParentChoice {D : Digraph V} (hD : D.IsAcyclic)
    (f : D.ParentChoice) : D.IsMaximalSpanningOutForest (D.ofParentChoice f) := by
  rw [hD.isMaximalSpanningOutForest_iff]
  have hle : D.ofParentChoice f ≤ D := D.ofParentChoice_le f
  refine ⟨hle, ⟨hD.anti hle, fun u₁ u₂ v ⟨h₁, he₁⟩ ⟨h₂, he₂⟩ ↦ he₁.symm.trans he₂⟩,
    fun v hv hs ↦ ?_⟩
  exact hs (f v hv).val ⟨hv, rfl⟩

/-- Every acyclic digraph on an arbitrary vertex type admits at least one maximal spanning
out-forest. -/
theorem exists_isMaximalSpanningOutForest {D : Digraph V} (hD : D.IsAcyclic) :
    ∃ F : Digraph V, D.IsMaximalSpanningOutForest F := by
  have hex : ∀ v : V, ¬ D.IsSource v → ∃ u : V, u ∈ D.inNeighborSet v := by
    intro v hv
    by_contra hnone; push Not at hnone
    exact hv hnone
  exact ⟨D.ofParentChoice fun v hv ↦ ⟨(hex v hv).choose, (hex v hv).choose_spec⟩,
    hD.isMaximalSpanningOutForest_ofParentChoice _⟩

/-- On any acyclic digraph `D` (on an arbitrary, possibly infinite vertex type `V`), maximal
spanning out-forests are in canonical bijection with parent choices `D.ParentChoice`. -/
noncomputable def IsAcyclic.maximalOutForestEquivParentChoice {D : Digraph V} (hD : D.IsAcyclic) :
    {F : Digraph V // D.IsMaximalSpanningOutForest F} ≃ D.ParentChoice where
  toFun F v hv :=
    let hns : ¬ F.val.IsSource v := (hD.isMaximalSpanningOutForest_iff.mp F.property).2.2 v hv
    let hex : ∃ u : V, F.val.Adj u v := by
      by_contra hnone; push Not at hnone; exact hns hnone
    ⟨hex.choose, F.property.le hex.choose_spec⟩
  invFun f := ⟨D.ofParentChoice f, hD.isMaximalSpanningOutForest_ofParentChoice f⟩
  left_inv F := by
    apply Subtype.ext
    ext u v
    rw [ofParentChoice_adj]
    constructor
    · rintro ⟨hv, heq⟩
      have hns : ¬ F.val.IsSource v := (hD.isMaximalSpanningOutForest_iff.mp F.property).2.2 v hv
      have hex : ∃ w : V, F.val.Adj w v := by
        by_contra hnone; push Not at hnone; exact hns hnone
      exact heq ▸ hex.choose_spec
    · intro huv
      have hv : ¬ D.IsSource v := fun hs ↦ hs u (F.property.le huv)
      have hns : ¬ F.val.IsSource v := (hD.isMaximalSpanningOutForest_iff.mp F.property).2.2 v hv
      have hex : ∃ w : V, F.val.Adj w v := by
        by_contra hnone; push Not at hnone; exact hns hnone
      exact ⟨hv, F.property.isOutForest.eq_of_adj_right hex.choose_spec huv⟩
  right_inv f := by
    funext v hv
    apply Subtype.ext
    have hns : ¬ (D.ofParentChoice f).IsSource v :=
      (hD.isMaximalSpanningOutForest_iff.mp
        (hD.isMaximalSpanningOutForest_ofParentChoice f)).2.2 v hv
    have hex : ∃ w : V, (D.ofParentChoice f).Adj w v := by
      by_contra hnone; push Not at hnone; exact hns hnone
    obtain ⟨_, heq⟩ := hex.choose_spec
    exact heq.symm

/-- **Parent-choice locality**: if two parent choices `f₁, f₂ : D.ParentChoice` agree on all strict
descendants of `k` in `D`, then the sub-arborescences rooted at `k` in `D.ofParentChoice f₁` and
`D.ofParentChoice f₂` have the same vertices and arcs. -/
theorem ofParentChoice_reflTransGen_eq_of_eq_on_transGen {D : Digraph V} {f₁ f₂ : D.ParentChoice}
    {k : V} (heq : ∀ w : V, TransGen D.Adj k w → (hw : ¬ D.IsSource w) →
      (f₁ w hw).val = (f₂ w hw).val) :
    (∀ x : V, ReflTransGen (D.ofParentChoice f₁).Adj k x ↔
        ReflTransGen (D.ofParentChoice f₂).Adj k x) ∧
      ∀ x y : V, ReflTransGen (D.ofParentChoice f₁).Adj k x →
        ((D.ofParentChoice f₁).Adj x y ↔ (D.ofParentChoice f₂).Adj x y) := by
  have hdir : ∀ {g₁ g₂ : D.ParentChoice},
      (∀ w : V, TransGen D.Adj k w → (hw : ¬ D.IsSource w) → (g₁ w hw).val = (g₂ w hw).val) →
      ∀ x : V, ReflTransGen (D.ofParentChoice g₁).Adj k x →
        ReflTransGen (D.ofParentChoice g₂).Adj k x := by
    intro g₁ g₂ hg x hx
    induction hx with
    | refl => exact .refl
    | @tail a b hka hab ih =>
      have hkaD : ReflTransGen D.Adj k a :=
        ReflTransGen.mono (D.ofParentChoice_le g₁) _ _ hka
      have hkbD : TransGen D.Adj k b := TransGen.tail' hkaD (D.ofParentChoice_le g₁ hab)
      obtain ⟨hb, hga⟩ := (ofParentChoice_adj g₁ a b).mp hab
      exact ih.tail ((ofParentChoice_adj g₂ a b).mpr ⟨hb, (hg b hkbD hb).symm.trans hga⟩)
  have heq' : ∀ w : V, TransGen D.Adj k w → (hw : ¬ D.IsSource w) →
      (f₂ w hw).val = (f₁ w hw).val :=
    fun w hwD hw ↦ (heq w hwD hw).symm
  refine ⟨fun x ↦ ⟨hdir heq x, hdir heq' x⟩, fun x y hkx ↦ ?_⟩
  have hkxD : ReflTransGen D.Adj k x := ReflTransGen.mono (D.ofParentChoice_le f₁) _ _ hkx
  constructor
  · intro hxy
    have hkyD : TransGen D.Adj k y := TransGen.tail' hkxD (D.ofParentChoice_le f₁ hxy)
    obtain ⟨hy, hfx⟩ := (ofParentChoice_adj f₁ x y).mp hxy
    exact ⟨hy, (heq y hkyD hy).symm.trans hfx⟩
  · intro hxy
    have hkyD : TransGen D.Adj k y := TransGen.tail' hkxD (D.ofParentChoice_le f₂ hxy)
    obtain ⟨hy, hfx⟩ := (ofParentChoice_adj f₂ x y).mp hxy
    exact ⟨hy, (heq y hkyD hy).trans hfx⟩

/-- Positive-length reachability in an out-forest `F₀` grafted with a single arc `(p, j₀)`
pointing into a source `j₀`. -/
theorem transGen_sup_singleton_iff {F₀ : Digraph V} {p j₀ x y : V} :
    TransGen (F₀ ⊔ ofArcSet {(p, j₀)}).Adj x y ↔
      TransGen F₀.Adj x y ∨ (ReflTransGen F₀.Adj x p ∧ ReflTransGen F₀.Adj j₀ y) := by
  constructor
  · intro h
    induction h with
    | single hxy =>
      rcases hxy with hF₀ | harc
      · exact .inl (.single hF₀)
      · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at harc
        exact .inr ⟨harc.1 ▸ .refl, harc.2 ▸ .refl⟩
    | @tail a b _ hab ih =>
      rcases hab with hF₀ | harc
      · exact ih.elim (fun h ↦ .inl (h.tail hF₀))
          fun ⟨hxp, hj₀a⟩ ↦ .inr ⟨hxp, hj₀a.tail hF₀⟩
      · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at harc
        rcases harc with ⟨rfl, rfl⟩
        exact ih.elim (fun h ↦ .inr ⟨h.to_reflTransGen, .refl⟩)
          fun ⟨hxp, _⟩ ↦ .inr ⟨hxp, .refl⟩
  · rintro (hF₀ | ⟨hxp, hj₀y⟩)
    · exact TransGen.mono le_sup_left _ _ hF₀
    · have hxp' := ReflTransGen.mono (le_sup_left : F₀ ≤ F₀ ⊔ ofArcSet {(p, j₀)}) _ _ hxp
      have hj₀y' := ReflTransGen.mono (le_sup_left : F₀ ≤ F₀ ⊔ ofArcSet {(p, j₀)}) _ _ hj₀y
      have hpj₀ : (F₀ ⊔ ofArcSet {(p, j₀)}).Adj p j₀ := .inr (by simp)
      clear hxp hj₀y
      induction hj₀y' with
      | refl => exact TransGen.tail' hxp' hpj₀
      | tail _ hab ih => exact ih.tail hab

/-- Reflexive-transitive reachability in `F₀ ⊔ ofArcSet {(p, j₀)}`. -/
theorem reflTransGen_sup_singleton_iff {F₀ : Digraph V} {p j₀ x y : V} :
    ReflTransGen (F₀ ⊔ ofArcSet {(p, j₀)}).Adj x y ↔
      ReflTransGen F₀.Adj x y ∨ (ReflTransGen F₀.Adj x p ∧ ReflTransGen F₀.Adj j₀ y) := by
  simp only [reflTransGen_iff_eq_or_transGen, transGen_sup_singleton_iff]
  tauto

/-- **Single-arc grafting into an out-forest**: grafting `(p, j₀)` onto an out-forest `F₀`
preserves `IsOutForest` whenever `j₀` is a source of `F₀` not reaching `p`. -/
theorem IsOutForest.sup_singleton_isOutForest {F₀ : Digraph V} (hF₀ : F₀.IsOutForest) {p j₀ : V}
    (hj₀ : F₀.IsSource j₀) (hnp : ¬ ReflTransGen F₀.Adj j₀ p) :
    (F₀ ⊔ ofArcSet {(p, j₀)}).IsOutForest := by
  refine ⟨fun v hv ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  · rcases transGen_sup_singleton_iff.mp hv with hv₀ | ⟨hvp, hj₀v⟩
    · exact hF₀.isAcyclic v hv₀
    · exact hnp (hj₀v.trans hvp)
  · rcases h₁ with h₁F | h₁e <;> rcases h₂ with h₂F | h₂e
    · exact hF₀.eq_of_adj_right h₁F h₂F
    · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h₂e
      exact absurd (h₂e.2 ▸ h₁F) (hj₀ u₁)
    · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h₁e
      exact absurd (h₁e.2 ▸ h₂F) (hj₀ u₂)
    · simp only [ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq] at h₁e h₂e
      exact h₁e.1.trans h₂e.1.symm

/-- Disjointness of descendant finsets of `k` and `j₀` in `F₀` when `j₀` is a source not
reaching `p` and `p ∈ F₀.closedSuccessorsFinset k`. -/
theorem IsOutForest.disjoint_closedSuccessorsFinset_of_mem {F₀ : Digraph V} [Fintype V]
    (hF₀ : F₀.IsOutForest) {p j₀ k : V} (hj₀ : F₀.IsSource j₀)
    (hnp : ¬ ReflTransGen F₀.Adj j₀ p) (hkp : p ∈ F₀.closedSuccessorsFinset k) :
    Disjoint (F₀.closedSuccessorsFinset k) (F₀.closedSuccessorsFinset j₀) := by
  rw [Finset.disjoint_left]
  intro w hkw hj₀w
  rw [mem_closedSuccessorsFinset] at hkw hj₀w hkp
  rcases hF₀.comparable_of_reflTransGen_right hkw hj₀w with hkj₀ | hj₀k
  · exact hnp ((hj₀.eq_of_reflTransGen hkj₀).symm ▸ hkp)
  · exact hnp (hj₀k.trans hkp)

/-- Descendant finset update under grafting `(p, j₀)` when `p ∈ F₀.closedSuccessorsFinset k`. -/
theorem closedSuccessorsFinset_sup_singleton_of_mem [Fintype V] [DecidableEq V] {F₀ : Digraph V}
    {p j₀ k : V} (hkp : p ∈ F₀.closedSuccessorsFinset k) :
    (F₀ ⊔ ofArcSet {(p, j₀)}).closedSuccessorsFinset k =
      F₀.closedSuccessorsFinset k ∪ F₀.closedSuccessorsFinset j₀ := by
  ext w
  simp only [mem_closedSuccessorsFinset, Finset.mem_union, reflTransGen_sup_singleton_iff]
  rw [mem_closedSuccessorsFinset] at hkp
  tauto

/-- Descendant finset invariance under grafting `(p, j₀)` when `p ∉ F₀.closedSuccessorsFinset k`. -/
theorem closedSuccessorsFinset_sup_singleton_of_notMem [Fintype V] {F₀ : Digraph V} {p j₀ k : V}
    (hkp : p ∉ F₀.closedSuccessorsFinset k) :
    (F₀ ⊔ ofArcSet {(p, j₀)}).closedSuccessorsFinset k = F₀.closedSuccessorsFinset k := by
  ext w
  simp only [mem_closedSuccessorsFinset, reflTransGen_sup_singleton_iff]
  rw [mem_closedSuccessorsFinset] at hkp
  exact ⟨fun h ↦ h.elim id fun ⟨hxp, _⟩ ↦ absurd hxp hkp, .inl⟩

/-- Out-neighborhood finset at `p` under grafting `(p, j₀)`. -/
theorem outNeighborsFinset_sup_singleton_eq [Fintype V] [DecidableEq V] (F₀ : Digraph V)
    (p j₀ : V) :
    (F₀ ⊔ ofArcSet {(p, j₀)}).outNeighborsFinset p = insert j₀ (F₀.outNeighborsFinset p) := by
  ext w
  simp only [mem_outNeighborsFinset, sup_adj, ofArcSet_adj, Set.mem_singleton_iff, Prod.mk.injEq,
    Finset.mem_insert, true_and]
  tauto

/-- Out-neighborhood finset at `k ≠ p` under grafting `(p, j₀)`. -/
theorem outNeighborsFinset_sup_singleton_of_ne [Fintype V] (F₀ : Digraph V) {p j₀ k : V}
    (hkp : k ≠ p) :
    (F₀ ⊔ ofArcSet {(p, j₀)}).outNeighborsFinset k = F₀.outNeighborsFinset k := by
  ext w
  simp [mem_outNeighborsFinset, hkp]

end MaximalSpanningOutForest

section FiniteEnumerationAndQSC

variable {V : Type*}

/-- The finite set of all maximal spanning out-forests of a digraph `D` on a finite vertex type
`V`. -/
noncomputable def maximalSpanningOutForestFinset [Finite V] (D : Digraph V) :
    Finset (Digraph V) :=
  have _ : Finite (Digraph V) :=
    Finite.of_injective (fun F : Digraph V ↦ F.Adj) fun _ _ h ↦ Digraph.ext h
  (Set.toFinite {F : Digraph V | D.IsMaximalSpanningOutForest F}).toFinset

lemma maximalSpanningOutForestFinset_def [Finite V] (D : Digraph V) :
    D.maximalSpanningOutForestFinset =
      have _ : Finite (Digraph V) :=
        Finite.of_injective (fun F : Digraph V ↦ F.Adj) fun _ _ h ↦ Digraph.ext h
      (Set.toFinite {F : Digraph V | D.IsMaximalSpanningOutForest F}).toFinset :=
  rfl

@[simp, grind =] theorem mem_maximalSpanningOutForestFinset [Finite V] {D F : Digraph V} :
    F ∈ D.maximalSpanningOutForestFinset ↔ D.IsMaximalSpanningOutForest F := by
  simp [maximalSpanningOutForestFinset_def]

/-- Every acyclic digraph on a finite vertex type has a nonempty finset of maximal spanning
out-forests. -/
theorem IsAcyclic.nonempty_maximalSpanningOutForestFinset [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) : D.maximalSpanningOutForestFinset.Nonempty := by
  obtain ⟨F, hF⟩ := exists_isMaximalSpanningOutForest hD
  exact ⟨F, mem_maximalSpanningOutForestFinset.mpr hF⟩

/-- Canonical equivalence between abstract parent choices `D.ParentChoice` and dependent choices
over `D.nonSourceFinset` into `D.inNeighborsFinset`. -/
def parentChoiceEquivPi [Fintype V] (D : Digraph V) :
    D.ParentChoice ≃ ∀ v : D.nonSourceFinset, D.inNeighborsFinset v.val where
  toFun f v := ⟨(f v.val (mem_nonSourceFinset.mp v.property)).val, mem_inNeighborsFinset.mpr
      (f v.val _).property⟩
  invFun g v hv :=
      ⟨(g ⟨v, mem_nonSourceFinset.mpr hv⟩).val, mem_inNeighborsFinset.mp (g _).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem parentChoiceEquivPi_symm_apply [Fintype V] (D : Digraph V)
    (g : ∀ v : D.nonSourceFinset, D.inNeighborsFinset v.val) {v : V} (hv : ¬ D.IsSource v) :
    (D.parentChoiceEquivPi.symm g v hv).val = (g ⟨v, mem_nonSourceFinset.mpr hv⟩).val :=
  rfl

/-- Canonical bijection from `D.maximalSpanningOutForestFinset` to dependent parent choices over
`D.nonSourceFinset`. -/
noncomputable def IsAcyclic.maximalOutForestFinsetEquivPi [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) :
    D.maximalSpanningOutForestFinset ≃ ∀ v : D.nonSourceFinset, D.inNeighborsFinset v.val :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_maximalSpanningOutForestFinset).trans
    (hD.maximalOutForestEquivParentChoice.trans D.parentChoiceEquivPi)

@[simp] theorem IsAcyclic.maximalOutForestFinsetEquivPi_symm_val [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) (g : ∀ v : D.nonSourceFinset, D.inNeighborsFinset v.val) :
    (hD.maximalOutForestFinsetEquivPi.symm g).val =
      D.ofParentChoice (D.parentChoiceEquivPi.symm g) :=
  rfl

/-- Rewriting a sum over `D.maximalSpanningOutForestFinset` as a sum over dependent parent choices
on `D.nonSourceFinset`. -/
theorem IsAcyclic.sum_maximalSpanningOutForestFinset [Fintype V] [DecidableEq V] {β : Type*}
    [AddCommMonoid β] {D : Digraph V} (hD : D.IsAcyclic) (f : Digraph V → β) :
    ∑ F ∈ D.maximalSpanningOutForestFinset, f F =
      ∑ g : (∀ v : D.nonSourceFinset, D.inNeighborsFinset v.val),
        f (D.ofParentChoice (D.parentChoiceEquivPi.symm g)) := by
  rw [← Finset.sum_coe_sort D.maximalSpanningOutForestFinset f]
  exact Fintype.sum_equiv hD.maximalOutForestFinsetEquivPi (fun F ↦ f F.val)
    (fun g ↦ f (D.ofParentChoice (D.parentChoiceEquivPi.symm g))) fun F ↦ by
      congr 1
      exact congrArg Subtype.val (hD.maximalOutForestFinsetEquivPi.left_inv F).symm

/-- **Maximal spanning out-forest enumeration**: on a finite acyclic digraph `D`, the number of
maximal spanning out-forests equals the product of the indegrees of all non-source vertices,
$|\mathcal{F}^\Gamma| = \prod_{v \notin \mathrm{So}(\Gamma)} \delta^-_\Gamma(v)$. -/
theorem IsAcyclic.card_maximalSpanningOutForestFinset [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) :
    D.maximalSpanningOutForestFinset.card = ∏ v ∈ D.nonSourceFinset, D.inDegree v := by
  classical
  have hcard : D.maximalSpanningOutForestFinset.card =
      Fintype.card (∀ v : D.nonSourceFinset, D.inNeighborsFinset v.val) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr hD.maximalOutForestFinsetEquivPi
  rw [hcard, Fintype.card_pi]
  simp_rw [Fintype.card_coe, card_inNeighborsFinset]
  exact Finset.prod_coe_sort D.nonSourceFinset D.inDegree

/-- Complement form of `IsAcyclic.card_maximalSpanningOutForestFinset` over `D.sourceFinsetᶜ`. -/
theorem IsAcyclic.card_maximalSpanningOutForestFinset_compl [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) :
    D.maximalSpanningOutForestFinset.card = ∏ v ∈ D.sourceFinsetᶜ, D.inDegree v := by
  rw [hD.card_maximalSpanningOutForestFinset, D.nonSourceFinset_eq_compl_sourceFinset]

/-- Deleting `(i₀, j₀)` leaves the in-neighborhood of every vertex `v ≠ j₀` unchanged. -/
theorem inNeighborsFinset_deleteArc_of_ne [Fintype V] {D : Digraph V} {i₀ j₀ v : V}
    (hv : v ≠ j₀) : (D.deleteArc i₀ j₀).inNeighborsFinset v = D.inNeighborsFinset v := by
  ext u
  simp only [mem_inNeighborsFinset, deleteArc_adj, and_iff_left_iff_imp]
  exact fun _ ⟨_, hve⟩ ↦ hv hve

/-- Deleting `(i₀, j₀)` erases `i₀` from `D.inNeighborsFinset j₀`. -/
theorem inNeighborsFinset_deleteArc_self [Fintype V] [DecidableEq V] {D : Digraph V}
    (i₀ j₀ : V) :
    (D.deleteArc i₀ j₀).inNeighborsFinset j₀ = (D.inNeighborsFinset j₀).erase i₀ := by
  ext u
  simp only [mem_inNeighborsFinset, deleteArc_adj, Finset.mem_erase]
  tauto

/-- Deleting `(i₀, j₀)` preserves `IsSource` at every vertex `v ≠ j₀`. -/
theorem isSource_deleteArc_iff_of_ne {D : Digraph V} {i₀ j₀ v : V} (hv : v ≠ j₀) :
    (D.deleteArc i₀ j₀).IsSource v ↔ D.IsSource v := by
  simp only [isSource_iff, deleteArc_adj]
  exact ⟨fun h u huv ↦ h u ⟨huv, fun ⟨_, heq⟩ ↦ hv heq⟩, fun h u huv ↦ h u huv.1⟩

/-- Vertex `j₀` becomes a source after deleting `(i₀, j₀)` iff `i₀` was its only possible
in-neighbor in `D`. -/
theorem isSource_deleteArc_self_iff {D : Digraph V} (i₀ j₀ : V) :
    (D.deleteArc i₀ j₀).IsSource j₀ ↔ ∀ u : V, D.Adj u j₀ → u = i₀ := by
  simp only [isSource_iff, deleteArc_adj]
  exact ⟨fun h u hu ↦ by_contra fun hne ↦ h u ⟨hu, fun ⟨he, _⟩ ↦ hne he⟩,
    fun h u ⟨hu, hne⟩ ↦ hne ⟨h u hu, trivial⟩⟩

/-- Any finite out-forest `F` is its own unique maximal spanning out-forest. -/
theorem IsOutForest.maximalSpanningOutForestFinset_eq_singleton [Finite V] {F : Digraph V}
    (hF : F.IsOutForest) : F.maximalSpanningOutForestFinset = {F} := by
  ext G
  rw [mem_maximalSpanningOutForestFinset, Finset.mem_singleton]
  constructor
  · intro hG
    ext u v
    constructor
    · exact fun huv ↦ hG.le huv
    · intro huv
      have hv : ¬ F.IsSource v := fun hs ↦ hs u huv
      have hGns : ¬ G.IsSource v := (hF.isAcyclic.isMaximalSpanningOutForest_iff.mp hG).2.2 v hv
      have hex : ∃ u' : V, G.Adj u' v := by
        by_contra hnone; push Not at hnone; exact hGns hnone
      obtain ⟨u', hu'v⟩ := hex
      exact (hF.eq_of_adj_right (hG.le hu'v) huv) ▸ hu'v
  · rintro rfl
    exact hF.isAcyclic.isMaximalSpanningOutForest_iff.mpr ⟨le_rfl, hF, fun _ h ↦ h⟩

/-- **Single-source characterization of QSC**: a finite acyclic digraph `D` is quasi-strongly
connected if and only if it has a unique source (`D.sourceFinset.card = 1`). -/
theorem IsAcyclic.isQuasiStronglyConnected_iff_card_sources_eq_one [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) : D.IsQuasiStronglyConnected ↔ D.sourceFinset.card = 1 := by
  constructor
  · intro hqsc
    obtain ⟨r, hr⟩ := isQuasiStronglyConnected_iff.mp hqsc
    obtain ⟨hr_src, huniq⟩ := hD.isSource_root_of_forall_reflTransGen hr
    have hsing : D.sourceFinset = {r} := by
      ext s
      simp only [mem_sourceFinset, Finset.mem_singleton]
      exact ⟨huniq s, fun hs ↦ hs ▸ hr_src⟩
    rw [hsing, Finset.card_singleton]
  · intro hcard
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
    refine isQuasiStronglyConnected_iff.mpr ⟨r, fun v ↦ ?_⟩
    obtain ⟨s, hs, hsv⟩ := hD.exists_isSource_reflTransGen v
    have hsr : s = r := Finset.mem_singleton.mp (hr ▸ mem_sourceFinset.mpr hs)
    exact hsr ▸ hsv

/-- **All-arborescence characterization of QSC**: a finite acyclic digraph `D` is quasi-strongly
connected if and only if every maximal spanning out-forest of `D` is a rooted tree (arborescence).
-/
theorem IsAcyclic.isQuasiStronglyConnected_iff_forall_isMaximalSpanningOutForest_isRootedTree
    [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.IsQuasiStronglyConnected ↔
      ∀ F : Digraph V, D.IsMaximalSpanningOutForest F → F.IsRootedTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hqsc F hF
    rw [isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected]
    refine ⟨hF.isOutForest, ?_⟩
    have hcard1 : D.sourceFinset.card = 1 :=
      hD.isQuasiStronglyConnected_iff_card_sources_eq_one.mp hqsc
    have hF_src : F.sourceFinset = D.sourceFinset := by
      ext v
      simp only [mem_sourceFinset]
      exact hF.isSource_iff hD v
    exact hF.isAcyclic.isQuasiStronglyConnected_iff_card_sources_eq_one.mpr (hF_src ▸ hcard1)
  · intro hall
    obtain ⟨F, hF⟩ := exists_isMaximalSpanningOutForest hD
    have hrt : F.IsRootedTree := hall F hF
    have hqscF : F.IsQuasiStronglyConnected :=
      (isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected.mp hrt).2
    exact hqscF.mono hF.le

/-- **Existence-of-arborescence characterization of QSC**: a finite acyclic digraph `D` is
quasi-strongly connected if and only if it admits at least one maximal spanning out-forest that is
a rooted tree. -/
theorem IsAcyclic.isQuasiStronglyConnected_iff_exists_isMaximalSpanningOutForest_isRootedTree
    [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.IsQuasiStronglyConnected ↔
      ∃ F : Digraph V, D.IsMaximalSpanningOutForest F ∧ F.IsRootedTree := by
  refine ⟨fun hqsc ↦ ?_, fun ⟨F, hF, hrt⟩ ↦ ?_⟩
  · obtain ⟨F, hF⟩ := exists_isMaximalSpanningOutForest hD
    exact ⟨F, hF,
      hD.isQuasiStronglyConnected_iff_forall_isMaximalSpanningOutForest_isRootedTree.mp hqsc F hF⟩
  · exact ((isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected.mp hrt).2).mono hF.le

end FiniteEnumerationAndQSC

section Witnesses

/-- In `cycleFinThree`, every vertex has indegree `1` (so the product of non-source indegrees is
`1`), whereas `cycleFinThree` has `3` maximal spanning out-forests: acyclicity is sharp in
`IsAcyclic.card_maximalSpanningOutForestFinset`. -/
theorem card_maximalSpanningOutForestFinset_cycleFinThree_ne :
    cycleFinThree.maximalSpanningOutForestFinset.card ≠
      ∏ v ∈ cycleFinThree.nonSourceFinset, cycleFinThree.inDegree v := by
  classical
  have hprod : ∏ v ∈ cycleFinThree.nonSourceFinset, cycleFinThree.inDegree v = 1 := by
    refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [← card_inNeighborsFinset]
    have h1 : cycleFinThree.inNeighborsFinset v = {(v + 2 : Fin 3)} := by
      ext u; fin_cases v <;> fin_cases u <;> simp [mem_inNeighborsFinset]
    rw [h1, Finset.card_singleton]
  let F0 : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2)}
  let F1 : Digraph (Fin 3) := ofArcSet {(1, 2), (2, 0)}
  have hF0_mem : F0 ∈ cycleFinThree.maximalSpanningOutForestFinset := by
    rw [mem_maximalSpanningOutForestFinset, isMaximalSpanningOutForest_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [F0]
    · refine ⟨fun v hv ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
      · have hord : ∀ {a b : Fin 3}, F0.Adj a b → a.val < b.val := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [F0]
        have htr : ∀ {a b : Fin 3}, TransGen F0.Adj a b → a.val < b.val := by
          intro a b hab
          induction hab with
          | single h => exact hord h
          | tail _ h ih => exact lt_trans ih (hord h)
        exact Nat.lt_irrefl _ (htr hv)
      · fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v <;> simp_all [F0]
    · intro u v hcyc hnf hadd
      rw [cycleFinThree_adj] at hcyc
      rcases hcyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnf (by simp [F0])
      · exact hnf (by simp [F0])
      · have h01 : (F0 ⊔ ofArcSet {(2, 0)}).Adj 0 1 := .inl (by simp [F0])
        have h12 : (F0 ⊔ ofArcSet {(2, 0)}).Adj 1 2 := .inl (by simp [F0])
        have h20 : (F0 ⊔ ofArcSet {(2, 0)}).Adj 2 0 := .inr (by simp)
        exact hadd.isAcyclic 0 (((TransGen.single h01).tail h12).tail h20)
  have hF1_mem : F1 ∈ cycleFinThree.maximalSpanningOutForestFinset := by
    rw [mem_maximalSpanningOutForestFinset, isMaximalSpanningOutForest_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv; fin_cases u <;> fin_cases v <;> simp_all [F1]
    · refine ⟨fun v hv ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
      · let ord : Fin 3 → ℕ := ![2, 0, 1]
        have hord : ∀ {a b : Fin 3}, F1.Adj a b → ord a < ord b := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [F1, ord]
        have htr : ∀ {a b : Fin 3}, TransGen F1.Adj a b → ord a < ord b := by
          intro a b hab
          induction hab with
          | single h => exact hord h
          | tail _ h ih => exact lt_trans ih (hord h)
        exact Nat.lt_irrefl _ (htr hv)
      · fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v <;> simp_all [F1]
    · intro u v hcyc hnf hadd
      rw [cycleFinThree_adj] at hcyc
      rcases hcyc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h01 : (F1 ⊔ ofArcSet {(0, 1)}).Adj 0 1 := .inr (by simp)
        have h12 : (F1 ⊔ ofArcSet {(0, 1)}).Adj 1 2 := .inl (by simp [F1])
        have h20 : (F1 ⊔ ofArcSet {(0, 1)}).Adj 2 0 := .inl (by simp [F1])
        exact hadd.isAcyclic 0 (((TransGen.single h01).tail h12).tail h20)
      · exact hnf (by simp [F1])
      · exact hnf (by simp [F1])
  have hne : F0 ≠ F1 := by
    intro heq
    have h01 : F0.Adj 0 1 := by simp [F0]
    rw [heq] at h01
    simp [F1] at h01
  have h2le : 2 ≤ cycleFinThree.maximalSpanningOutForestFinset.card :=
    Finset.one_lt_card.mpr ⟨F0, hF0_mem, F1, hF1_mem, hne⟩
  omega

/-- `outStarFinThree` is its own unique maximal spanning out-forest, which is a rooted tree. -/
theorem maximalSpanningOutForestFinset_outStarFinThree :
    outStarFinThree.maximalSpanningOutForestFinset = {outStarFinThree} ∧
      outStarFinThree.IsRootedTree :=
  ⟨isOutForest_outStarFinThree.maximalSpanningOutForestFinset_eq_singleton,
    isRootedTree_iff_isOutForest_and_isQuasiStronglyConnected.mpr
      ⟨isOutForest_outStarFinThree, isQuasiStronglyConnected_outStarFinThree⟩⟩

end Witnesses

end Digraph
