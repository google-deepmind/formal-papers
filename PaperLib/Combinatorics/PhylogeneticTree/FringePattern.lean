module

public import PaperLib.Combinatorics.PhylogeneticTree.RankedTreeChild
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype

/-!
# Rankability, Ranked Tree-Child Networks, and General Fringe Patterns

Leaf-labeled rankability of rooted binary phylogenetic networks, ranked tree-child networks via
orientation-flip equivalence of forward histories, the Bienvenu–Lambert–Steel equidistribution
theorem (Bienvenu, Lambert, and Steel, *Random Structures & Algorithms* 60(4):653–689, 2022), and
general fringe patterns with graph-theoretic occurrences and the limit law conjecture of Fuchs, Liu,
and Yu (*Random Structures & Algorithms* 64(2):305–325, 2024).

## Main declarations

* `PhylogeneticTree.ForwardHistory.toLabeledNetwork`,
  `PhylogeneticTree.PhylogeneticNetwork.IsRankable`: leaf-labeled realizations and rankability.
* `PhylogeneticTree.ForwardHistory.vertexEventRank`, `PhylogeneticTree.RankedNetworkIso`,
  `PhylogeneticTree.RankedTreeChildNetwork`, `PhylogeneticTree.ForwardHistory.flipHistory`,
  `PhylogeneticTree.flipAction`, `PhylogeneticTree.card_rankedTreeChildNetwork`: ranked tree-child
  networks and flip orbits.
* `PhylogeneticTree.rtcMeasure`, `PhylogeneticTree.RankedTreeChildNetwork.liftFlipInvariant`,
  `PhylogeneticTree.map_rtcMeasure_liftFlipInvariant`: uniform measure and equidistribution.
* `PhylogeneticTree.FringePattern`, `PhylogeneticTree.PhylogeneticNetwork.fringeOccurrenceCount`,
  `PhylogeneticTree.FringePatternLimitConjecture`: fringe patterns and limit law conjecture.

## References

* Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu, *Limit Theorems for Patterns in Ranked Tree-Child
  Networks*, arXiv:2204.07676 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

namespace PhylogeneticTree

/-! ### 1. Leaf-Labeled Realizations, Digraph Isomorphism Invariants, and Rankability -/

/-- Realization of `h : ForwardHistory n` with leaf labels permuted by `π : Equiv.Perm (Fin n)`. -/
@[expose] def ForwardHistory.toLabeledNetwork {n : ℕ} (h : ForwardHistory n)
    (π : Equiv.Perm (Fin n)) : PhylogeneticNetwork (ForwardVertex h) n :=
  { h.toPhylogeneticNetwork with leafEquiv := h.toPhylogeneticNetwork.leafEquiv.trans π }
@[simp] theorem ForwardHistory.toLabeledNetwork_digraph {n : ℕ} (h : ForwardHistory n)
    (π : Equiv.Perm (Fin n)) :
    (h.toLabeledNetwork π).digraph = h.toPhylogeneticNetwork.digraph := rfl
@[simp] theorem ForwardHistory.toLabeledNetwork_root {n : ℕ} (h : ForwardHistory n)
    (π : Equiv.Perm (Fin n)) :
    (h.toLabeledNetwork π).root = ⟨.root, rfl⟩ := by simp [ForwardHistory.toLabeledNetwork]
@[simp] theorem ForwardHistory.toLabeledNetwork_leafEquiv {n : ℕ} (h : ForwardHistory n)
    (π : Equiv.Perm (Fin n)) :
    (h.toLabeledNetwork π).leafEquiv = h.toPhylogeneticNetwork.leafEquiv.trans π := rfl
/-- Every leaf-labeled realization of a forward history satisfies the tree-child condition. -/
theorem ForwardHistory.toLabeledNetwork_isTreeChild {n : ℕ} (h : ForwardHistory n)
    (π : Equiv.Perm (Fin n)) : (h.toLabeledNetwork π).IsTreeChild := by
  rw [PhylogeneticNetwork.isTreeChild_iff]
  simpa [PhylogeneticNetwork.isLeaf_iff, PhylogeneticNetwork.isReticNode_iff] using
    PhylogeneticNetwork.isTreeChild_iff _ |>.mp h.toPhylogeneticNetwork_isTreeChild

namespace PhylogeneticNetwork
section DecidablePredicates
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
/-- Decidability of `PhylogeneticNetwork.IsLeaf`. -/
noncomputable instance instDecidablePredIsLeaf (N : PhylogeneticNetwork V n) :
    DecidablePred N.IsLeaf := fun v ↦ decidable_of_iff _ (N.isLeaf_iff v).symm
/-- Decidability of `PhylogeneticNetwork.IsTreeNode`. -/
noncomputable instance instDecidablePredIsTreeNode (N : PhylogeneticNetwork V n) :
    DecidablePred N.IsTreeNode := fun v ↦ decidable_of_iff _ (N.isTreeNode_iff v).symm
/-- Decidability of `PhylogeneticNetwork.IsReticNode`. -/
noncomputable instance instDecidablePredIsReticNode (N : PhylogeneticNetwork V n) :
    DecidablePred N.IsReticNode := fun v ↦ decidable_of_iff _ (N.isReticNode_iff v).symm
end DecidablePredicates

section IsoInvariants
variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {n₁ n₂ : ℕ}
  {N₁ : PhylogeneticNetwork V₁ n₁} {N₂ : PhylogeneticNetwork V₂ n₂}
/-- Digraph isomorphisms between phylogenetic networks preserve and reflect leaf vertices. -/
theorem isLeaf_map_iso (φ : N₁.digraph.Iso N₂.digraph) (v : V₁) : N₂.IsLeaf (φ v) ↔ N₁.IsLeaf v :=
  by rw [isLeaf_iff, isLeaf_iff, φ.inDegree_eq, φ.outDegree_eq]
/-- Digraph isomorphisms between phylogenetic networks preserve and reflect tree nodes. -/
theorem isTreeNode_map_iso (φ : N₁.digraph.Iso N₂.digraph) (v : V₁) :
    N₂.IsTreeNode (φ v) ↔ N₁.IsTreeNode v := by
  rw [isTreeNode_iff, isTreeNode_iff, φ.inDegree_eq, φ.outDegree_eq]
/-- Digraph isomorphisms between phylogenetic networks preserve and reflect reticulation nodes. -/
theorem isReticNode_map_iso (φ : N₁.digraph.Iso N₂.digraph) (v : V₁) :
    N₂.IsReticNode (φ v) ↔ N₁.IsReticNode v := by
  rw [isReticNode_iff, isReticNode_iff, φ.inDegree_eq, φ.outDegree_eq]
/-- Any digraph isomorphism between phylogenetic networks sends the root to the root. -/
theorem map_iso_root (φ : N₁.digraph.Iso N₂.digraph) : φ N₁.root = N₂.root :=
  N₂.root_unique (φ N₁.root)
    ⟨(φ.inDegree_eq N₁.root).trans N₁.root_deg.1, (φ.outDegree_eq N₁.root).trans N₁.root_deg.2⟩
/-- Transfer of the tree-child condition along a digraph isomorphism. -/
theorem IsTreeChild.of_iso (h₁ : N₁.IsTreeChild) (φ : N₁.digraph.Iso N₂.digraph) :
    N₂.IsTreeChild := by
  rw [isTreeChild_iff] at h₁ ⊢; intro v₂ hv₂; obtain ⟨w₁, hadj, hnr⟩ := h₁ (φ.symm v₂) fun hc ↦
    hv₂ (by simpa using (isLeaf_map_iso φ (φ.symm v₂)).mpr hc)
  exact ⟨φ w₁, by simpa using φ.map_rel_iff.mpr hadj,
    fun hr ↦ hnr ((isReticNode_map_iso φ w₁).mp hr)⟩
/-- Digraph isomorphisms preserve and reflect the tree-child condition. -/
theorem isTreeChild_iff_of_iso (φ : N₁.digraph.Iso N₂.digraph) : N₁.IsTreeChild ↔ N₂.IsTreeChild :=
  ⟨fun h ↦ h.of_iso φ, fun h ↦ h.of_iso φ.symm⟩
end IsoInvariants

/-- A rooted binary phylogenetic network `N` on `n` leaves is rankable if it is digraph-isomorphic,
preserving leaf taxon labels, to `h.toLabeledNetwork π` for some `h` and `π`. -/
@[expose] def IsRankable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (N : PhylogeneticNetwork V n) : Prop :=
  ∃ (h : ForwardHistory n) (π : Equiv.Perm (Fin n))
    (φ : N.digraph.Iso (h.toLabeledNetwork π).digraph),
    ∀ v : {u : V // N.digraph.inDegree u = 1 ∧ N.digraph.outDegree u = 0},
      (h.toLabeledNetwork π).leafEquiv
        ⟨φ v.val, (φ.inDegree_eq v.val).trans v.property.1,
            (φ.outDegree_eq v.val).trans v.property.2⟩ = N.leafEquiv v
/-- Unfolding characterization of `PhylogeneticNetwork.IsRankable`. -/
theorem isRankable_def {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (N : PhylogeneticNetwork V n) : N.IsRankable =
    ∃ (h : ForwardHistory n) (π : Equiv.Perm (Fin n))
      (φ : N.digraph.Iso (h.toLabeledNetwork π).digraph),
      ∀ v : {u : V // N.digraph.inDegree u = 1 ∧ N.digraph.outDegree u = 0},
        (h.toLabeledNetwork π).leafEquiv ⟨φ v.val, (φ.inDegree_eq v.val).trans v.property.1,
          (φ.outDegree_eq v.val).trans v.property.2⟩ = N.leafEquiv v := rfl
/-- Logical equivalence characterization of `PhylogeneticNetwork.IsRankable`. -/
theorem isRankable_iff {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (N : PhylogeneticNetwork V n) : N.IsRankable ↔
    ∃ (h : ForwardHistory n) (π : Equiv.Perm (Fin n))
      (φ : N.digraph.Iso (h.toLabeledNetwork π).digraph),
      ∀ v : {u : V // N.digraph.inDegree u = 1 ∧ N.digraph.outDegree u = 0},
        (h.toLabeledNetwork π).leafEquiv ⟨φ v.val, (φ.inDegree_eq v.val).trans v.property.1,
          (φ.outDegree_eq v.val).trans v.property.2⟩ = N.leafEquiv v := Iff.rfl
/-- Every rankable phylogenetic network satisfies the tree-child condition. -/
theorem IsRankable.isTreeChild {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {N : PhylogeneticNetwork V n} (hN : N.IsRankable) : N.IsTreeChild :=
  let ⟨h, π, φ, _⟩ := hN; (isTreeChild_iff_of_iso φ).mpr (h.toLabeledNetwork_isTreeChild π)
end PhylogeneticNetwork

/-- Every leaf-labeled realization `h.toLabeledNetwork π` is rankable. -/
theorem ForwardHistory.toLabeledNetwork_isRankable {n : ℕ} (h : ForwardHistory n)
    (π : Equiv.Perm (Fin n)) :
    (h.toLabeledNetwork π).IsRankable := ⟨h, π, RelIso.refl _, fun _ ↦ rfl⟩
/-- Every canonical forward-history network `h.toPhylogeneticNetwork` is rankable. -/
theorem ForwardHistory.toPhylogeneticNetwork_isRankable {n : ℕ} (h : ForwardHistory n) :
    h.toPhylogeneticNetwork.IsRankable := ⟨h, Equiv.refl (Fin n), RelIso.refl _, fun _ ↦ rfl⟩

/-! ### 2. Ranked Tree-Child Networks and Orientation-Flip Equivalence -/

private abbrev FH := ForwardHistory
private abbrev RV := ForwardHistory.RawVertex
private abbrev FV {n : ℕ} (h : FH n) := ForwardHistory.ForwardVertex h

private theorem srcRaw_eq (n : ℕ) (l : Lineage) :
    ForwardHistory.srcRaw n l = if hl : l.1 < n - 1 then match l.2 with
      | .b0 | .b1 => some (.branchNode ⟨l.1, hl⟩) | .o0 => some (.reticLeft ⟨l.1, hl⟩)
      | .o1 => some (.reticRight ⟨l.1, hl⟩) | .mid => some (.reticMid ⟨l.1, hl⟩) else none := rfl
@[simp] private theorem valid_branchNode {n : ℕ} (h : FH n) (e : Fin (n - 1)) :
    h.isValidVertex (.branchNode e) = (h.events e).isBranch := rfl
@[simp] private theorem valid_reticLeft {n : ℕ} (h : FH n) (e : Fin (n - 1)) :
    h.isValidVertex (.reticLeft e) = (h.events e).isRetic := rfl
@[simp] private theorem valid_reticRight {n : ℕ} (h : FH n) (e : Fin (n - 1)) :
    h.isValidVertex (.reticRight e) = (h.events e).isRetic := rfl
@[simp] private theorem valid_reticMid {n : ℕ} (h : FH n) (e : Fin (n - 1)) :
    h.isValidVertex (.reticMid e) = (h.events e).isRetic := rfl
private theorem rawEdge_leaf {n : ℕ} (h : FH n) (u : RV n) (i : Fin n) :
    h.rawEdge u (.leaf i) = (ForwardHistory.srcRaw n (h.extLineages i) = some u) := rfl
private theorem rawEdge_branchNode {n : ℕ} (h : FH n) (u : RV n) (e : Fin (n - 1)) :
    h.rawEdge u (.branchNode e) = match h.events e with
      | .initBranch => u = .root | .branch p => ForwardHistory.srcRaw n p = some u
      | .retic _ _ => False := rfl
private theorem rawEdge_reticLeft {n : ℕ} (h : FH n) (u : RV n) (e : Fin (n - 1)) :
    h.rawEdge u (.reticLeft e) = match h.events e with
      | .retic p1 _ => ForwardHistory.srcRaw n p1 = some u | _ => False := rfl
private theorem rawEdge_reticRight {n : ℕ} (h : FH n) (u : RV n) (e : Fin (n - 1)) :
    h.rawEdge u (.reticRight e) = match h.events e with
      | .retic _ p2 => ForwardHistory.srcRaw n p2 = some u | _ => False := rfl
private theorem rawEdge_reticMid {n : ℕ} (h : FH n) (u : RV n) (e : Fin (n - 1)) :
    h.rawEdge u (.reticMid e) =
      ((h.events e).isRetic = true ∧ (u = .reticLeft e ∨ u = .reticRight e)) := rfl

/-- Event rank of a vertex in `ForwardVertex h`: `none` on the root and leaves, and `some e` on
internal vertices introduced at event `e : Fin (n - 1)`. -/
@[expose] def ForwardHistory.vertexEventRank {n : ℕ} {h : ForwardHistory n}
    (v : ForwardVertex h) : Option (Fin (n - 1)) := match v.val with
  | .root | .leaf _ => none | .branchNode e | .reticLeft e | .reticRight e | .reticMid e => some e
@[simp] theorem ForwardHistory.vertexEventRank_root {n : ℕ} {h : ForwardHistory n}
    (hv : h.isValidVertex .root = true) : vertexEventRank ⟨.root, hv⟩ = none := rfl
@[simp] theorem ForwardHistory.vertexEventRank_leaf {n : ℕ} {h : ForwardHistory n} (i : Fin n)
    (hv : h.isValidVertex (.leaf i) = true) : vertexEventRank ⟨.leaf i, hv⟩ = none := rfl
@[simp] theorem ForwardHistory.vertexEventRank_branchNode {n : ℕ} {h : ForwardHistory n}
    (e : Fin (n - 1)) (hv : h.isValidVertex (.branchNode e) = true) :
    vertexEventRank ⟨.branchNode e, hv⟩ = some e := rfl
@[simp] theorem ForwardHistory.vertexEventRank_reticLeft {n : ℕ} {h : ForwardHistory n}
    (e : Fin (n - 1)) (hv : h.isValidVertex (.reticLeft e) = true) :
    vertexEventRank ⟨.reticLeft e, hv⟩ = some e := rfl
@[simp] theorem ForwardHistory.vertexEventRank_reticRight {n : ℕ} {h : ForwardHistory n}
    (e : Fin (n - 1)) (hv : h.isValidVertex (.reticRight e) = true) :
    vertexEventRank ⟨.reticRight e, hv⟩ = some e := rfl
@[simp] theorem ForwardHistory.vertexEventRank_reticMid {n : ℕ} {h : ForwardHistory n}
    (e : Fin (n - 1)) (hv : h.isValidVertex (.reticMid e) = true) :
    vertexEventRank ⟨.reticMid e, hv⟩ = some e := rfl

/-- Ranked leaf-labeled isomorphism between `(h₁, π₁)` and `(h₂, π₂)`: existence of a digraph
isomorphism preserving leaf taxon labels and event ranks. -/
@[expose] def RankedNetworkIso {n : ℕ} (x y : ForwardHistory n × Equiv.Perm (Fin n)) : Prop :=
  ∃ φ : x.1.toPhylogeneticNetwork.digraph.Iso y.1.toPhylogeneticNetwork.digraph,
    (∀ i : Fin n, φ ⟨.leaf (x.2.symm i), rfl⟩ = ⟨.leaf (y.2.symm i), rfl⟩) ∧
      ∀ v : ForwardHistory.ForwardVertex x.1,
        ForwardHistory.vertexEventRank (φ v) = ForwardHistory.vertexEventRank v
/-- Unfolding characterization of `RankedNetworkIso`. -/
theorem rankedNetworkIso_def {n : ℕ} (x y : ForwardHistory n × Equiv.Perm (Fin n)) :
    RankedNetworkIso x y =
      ∃ φ : x.1.toPhylogeneticNetwork.digraph.Iso y.1.toPhylogeneticNetwork.digraph,
        (∀ i : Fin n, φ ⟨.leaf (x.2.symm i), rfl⟩ = ⟨.leaf (y.2.symm i), rfl⟩) ∧
          ∀ v, ForwardHistory.vertexEventRank (φ v) = ForwardHistory.vertexEventRank v := rfl
/-- Logical equivalence characterization of `RankedNetworkIso`. -/
theorem rankedNetworkIso_iff {n : ℕ}
    (x y : ForwardHistory n × Equiv.Perm (Fin n)) : RankedNetworkIso x y ↔
    ∃ φ : x.1.toPhylogeneticNetwork.digraph.Iso y.1.toPhylogeneticNetwork.digraph,
      (∀ i : Fin n, φ ⟨.leaf (x.2.symm i), rfl⟩ = ⟨.leaf (y.2.symm i), rfl⟩) ∧
        ∀ v, ForwardHistory.vertexEventRank (φ v) = ForwardHistory.vertexEventRank v := Iff.rfl
/-- Reflexivity of `RankedNetworkIso`. -/
theorem RankedNetworkIso.refl {n : ℕ} (x : ForwardHistory n × Equiv.Perm (Fin n)) :
    RankedNetworkIso x x := ⟨RelIso.refl _, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Symmetry of `RankedNetworkIso`. -/
theorem RankedNetworkIso.symm {n : ℕ} {x y : ForwardHistory n × Equiv.Perm (Fin n)}
    (hxy : RankedNetworkIso x y) : RankedNetworkIso y x := let ⟨φ, hl, hr⟩ := hxy
  ⟨φ.symm, fun i ↦ by simpa using congrArg φ.symm (hl i).symm,
    fun w ↦ by simpa using (hr (φ.symm w)).symm⟩
/-- Transitivity of `RankedNetworkIso`. -/
theorem RankedNetworkIso.trans {n : ℕ} {x y z : ForwardHistory n × Equiv.Perm (Fin n)}
    (hxy : RankedNetworkIso x y) (hyz : RankedNetworkIso y z) : RankedNetworkIso x z :=
  let ⟨φ₁, hl₁, hr₁⟩ := hxy; let ⟨φ₂, hl₂, hr₂⟩ := hyz
  ⟨φ₁.trans φ₂, fun i ↦ by simp [hl₁ i, hl₂ i], fun v ↦ (hr₂ (φ₁ v)).trans (hr₁ v)⟩
/-- Setoid of ranked leaf-labeled network isomorphism on `ForwardHistory n × Equiv.Perm (Fin n)`. -/
@[expose] def rankedNetworkSetoid (n : ℕ) : Setoid (ForwardHistory n × Equiv.Perm (Fin n)) where
  r := RankedNetworkIso
  iseqv := ⟨RankedNetworkIso.refl, RankedNetworkIso.symm, RankedNetworkIso.trans⟩
/-- Decidability of `RankedNetworkIso`. -/
instance instDecidableRelRankedNetworkIso (n : ℕ) : DecidableRel (@RankedNetworkIso n) :=
  fun x y ↦ decidable_of_iff
    (∃ e : ForwardHistory.ForwardVertex x.1 ≃ ForwardHistory.ForwardVertex y.1,
      (∀ u w, y.1.toPhylogeneticNetwork.digraph.Adj (e u) (e w) ↔
        x.1.toPhylogeneticNetwork.digraph.Adj u w) ∧
      (∀ i : Fin n, e ⟨.leaf (x.2.symm i), rfl⟩ = ⟨.leaf (y.2.symm i), rfl⟩) ∧
      ∀ v, ForwardHistory.vertexEventRank (e v) = ForwardHistory.vertexEventRank v)
    ⟨fun ⟨e, ha, hl, hr⟩ ↦ ⟨⟨e, fun {a b} ↦ ha a b⟩, hl, hr⟩,
      fun ⟨φ, hl, hr⟩ ↦ ⟨φ.toEquiv, fun _ _ ↦ φ.map_rel_iff, hl, hr⟩⟩
/-- Ranked tree-child phylogenetic network on `n` labeled leaves: an isomorphism class of
leaf-labeled forward histories modulo rank- and leaf-preserving digraph isomorphism. -/
@[expose] def RankedTreeChildNetwork (n : ℕ) : Type := Quotient (rankedNetworkSetoid n)
/-- `Fintype` instance on `RankedTreeChildNetwork n`. -/
instance instFintypeRankedTreeChildNetwork (n : ℕ) : Fintype (RankedTreeChildNetwork n) :=
  @Quotient.fintype _ _ (rankedNetworkSetoid n) (instDecidableRelRankedNetworkIso n)
/-- `DecidableEq` instance on `RankedTreeChildNetwork n`. -/
instance instDecidableEqRankedTreeChildNetwork (n : ℕ) : DecidableEq (RankedTreeChildNetwork n) :=
  @Quotient.decidableEq _ (rankedNetworkSetoid n) (instDecidableRelRankedNetworkIso n)
/-- Discrete measurable space on `RankedTreeChildNetwork n`. -/
instance RankedTreeChildNetwork.instMeasurableSpace (n : ℕ) :
    MeasurableSpace (RankedTreeChildNetwork n) := ⊤
/-- Discrete measurable singletons on `RankedTreeChildNetwork n`. -/
instance RankedTreeChildNetwork.instMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (RankedTreeChildNetwork n) := ⟨fun _ ↦ trivial⟩
/-- `RankedTreeChildNetwork n` is nonempty whenever `2 ≤ n`. -/
theorem RankedTreeChildNetwork.nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (RankedTreeChildNetwork n) :=
  let ⟨h⟩ := ForwardHistory.nonempty_of_two_le hn; ⟨Quotient.mk (rankedNetworkSetoid n) (h, 1)⟩

private def extendPerm {k : ℕ} (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases (Fin.last k) fun m ↦ Fin.castSucc (τ m)
  invFun := Fin.lastCases (Fin.last k) fun m ↦ Fin.castSucc (τ.symm m)
  left_inv x := by refine Fin.lastCases ?_ (fun _ ↦ ?_) x <;> simp
  right_inv x := by refine Fin.lastCases ?_ (fun _ ↦ ?_) x <;> simp
@[simp] private theorem extendPerm_last {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    extendPerm τ (Fin.last k) = Fin.last k := by simp [extendPerm]
@[simp] private theorem extendPerm_castSucc {k : ℕ} (τ : Equiv.Perm (Fin k)) (m : Fin k) :
    extendPerm τ (Fin.castSucc m) = Fin.castSucc (τ m) := by simp [extendPerm]
private def restrictPerm {k : ℕ} (π : Equiv.Perm (Fin (k + 1)))
    (hlast : π (Fin.last k) = Fin.last k) : Equiv.Perm (Fin k) where
  toFun m := (π m.castSucc).castPred fun hc ↦
    Fin.castSucc_ne_last m (π.injective (hc.trans hlast.symm))
  invFun m := (π.symm m.castSucc).castPred fun hc ↦
    Fin.castSucc_ne_last m (π.symm.injective (hc.trans (π.symm_apply_eq.mpr hlast.symm).symm))
  left_inv _ := by simp
  right_inv _ := by simp
private theorem extendPerm_restrictPerm {k : ℕ} (π : Equiv.Perm (Fin (k + 1)))
    (hlast : π (Fin.last k) = Fin.last k) : extendPerm (restrictPerm π hlast) = π := by
  ext x; refine Fin.lastCases ?_ (fun _ ↦ ?_) x <;> simp [hlast, restrictPerm]

/-- Orientation-flip operation on `h : ForwardHistory n` driven by `σ : Fin (n - 1) → Bool`,
returning `(h', τ)` where leaf `m` of `h` corresponds to leaf `τ m` of `h'`. -/
def ForwardHistory.flipHistory :
    {n : ℕ} → ForwardHistory n → (Fin (n - 1) → Bool) → ForwardHistory n × Equiv.Perm (Fin n)
  | _, .init, σ => (.init, if σ 0 then Equiv.swap 0 1 else Equiv.refl (Fin 2))
  | _, .step (k := k) h (i, j), σ =>
    have hk := h.two_le; let res := h.flipHistory fun e : Fin (k - 1) ↦ σ ⟨e.val, by omega⟩
    let b := σ ⟨k - 1, by omega⟩
    if i = j then (.step res.1 (res.2 i, res.2 i),
      if b then (extendPerm res.2).trans (Equiv.swap (Fin.castSucc (res.2 i)) (Fin.last k))
      else extendPerm res.2)
    else (if b then .step res.1 (res.2 j, res.2 i) else .step res.1 (res.2 i, res.2 j),
      extendPerm res.2)

/-- Orientation-flip action of `(Fin (n - 1) → Bool)` on `ForwardHistory n × Equiv.Perm (Fin n)`. -/
def flipAction {n : ℕ} (σ : Fin (n - 1) → Bool)
    (x : ForwardHistory n × Equiv.Perm (Fin n)) : ForwardHistory n × Equiv.Perm (Fin n) :=
  let res := x.1.flipHistory σ; (res.1, res.2.symm.trans x.2)

section FlipTheory
open ForwardHistory (srcRaw rawVertexRank vertexEventRank flipHistory step
  extLineages_step_castSucc events_step_lt events_step_last extLineages_fst_lt event_parent_lt)

private def flipSlot (b : Bool) : LineageSlot → LineageSlot
  | .b0 => if b then .b1 else .b0 | .b1 => if b then .b0 else .b1
  | .o0 => if b then .o1 else .o0 | .o1 => if b then .o0 else .o1 | .mid => .mid
private def flipLineage {n : ℕ} (σ : Fin (n - 1) → Bool) (l : Lineage) : Lineage :=
  if hl : l.1 < n - 1 then (l.1, flipSlot (σ ⟨l.1, hl⟩) l.2) else l
private def flipRV {n : ℕ} (σ : Fin (n - 1) → Bool) (τ : Equiv.Perm (Fin n)) : RV n → RV n
  | .root => .root | .leaf m => .leaf (τ m) | .branchNode e => .branchNode e
  | .reticLeft e => if σ e then .reticRight e else .reticLeft e
  | .reticRight e => if σ e then .reticLeft e else .reticRight e | .reticMid e => .reticMid e
private theorem flipRV_left_inv {n : ℕ} (σ : Fin (n - 1) → Bool) (τ : Equiv.Perm (Fin n))
    (u : RV n) : flipRV σ τ.symm (flipRV σ τ u) = u := by
  cases u with
  | root | branchNode _ | reticMid _ => rfl
  | leaf _ => simp [flipRV]
  | reticLeft e | reticRight e => cases hσ : σ e <;> simp [flipRV, hσ]
private theorem flipRV_inj {n : ℕ} (σ : Fin (n - 1) → Bool) (τ : Equiv.Perm (Fin n)) :
    Function.Injective (flipRV σ τ) := Function.LeftInverse.injective (flipRV_left_inv σ τ)
private theorem srcRaw_flipLineage {n : ℕ} (σ : Fin (n - 1) → Bool) (τ : Equiv.Perm (Fin n))
    (l : Lineage) : srcRaw n (flipLineage σ l) = (srcRaw n l).map (flipRV σ τ) := by
  rcases l with ⟨r, s⟩; unfold flipLineage; rw [srcRaw_eq, srcRaw_eq]; by_cases hr : r < n - 1
  · simp only [hr, ↓reduceDIte]
    cases s <;> (by_cases hσ : σ ⟨r, hr⟩ = true <;> simp [flipSlot, flipRV, hσ])
  · simp [hr]

private theorem flipHistory_extLineages {n : ℕ} (h : FH n) (σ : Fin (n - 1) → Bool) (m : Fin n) :
    (h.flipHistory σ).1.extLineages ((h.flipHistory σ).2 m) = flipLineage σ (h.extLineages m) := by
  induction h with
  | init => rcases (by omega : m.val = 0 ∨ m.val = 1) with hm | hm <;>
      [rw [show m = 0 from Fin.ext hm]; rw [show m = 1 from Fin.ext hm]] <;>
      cases hσ : σ 0 <;> simp [flipHistory, flipLineage, flipSlot, hσ]
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le; have hlt : k - 1 < k := by omega
    let σ' : Fin (k - 1) → Bool := fun e ↦ σ ⟨e.val, by omega⟩
    have hτ : ∀ {a b}, (h.flipHistory σ').2 a = (h.flipHistory σ').2 b ↔ a = b :=
      fun {_ _} ↦ (h.flipHistory σ').2.injective.eq_iff
    have h_old : ∀ x : Fin k, flipLineage σ' (h.extLineages x) = flipLineage σ (h.extLineages x) :=
      fun x ↦ by simp [flipLineage, σ', h.extLineages_fst_lt x,
        show (h.extLineages x).1 < k by have := h.extLineages_fst_lt x; omega]
    by_cases hij : i = j
    · subst hij; refine Fin.lastCases (by cases hb : σ ⟨k - 1, by omega⟩ <;>
          simp [flipHistory, flipLineage, flipSlot, hb, hlt]) (fun x ↦ ?_) m
      by_cases hxi : x = i; · subst hxi; cases hb : σ ⟨k - 1, by omega⟩ <;>
          simp [flipHistory, flipLineage, flipSlot, hb, hlt]
      cases hb : σ ⟨k - 1, by omega⟩
      · simp [flipHistory, σ', hb, hxi, hτ, ih σ' x, h_old x]
      · have hsw := Equiv.swap_apply_of_ne_of_ne (fun hc ↦ hxi
          ((h.flipHistory σ').2.injective (Fin.castSucc_inj.mp hc))) (Fin.castSucc_ne_last _)
        simp [flipHistory, σ', hb, hxi, hτ, hsw, ih σ' x, h_old x]
    · refine Fin.lastCases (by cases hb : σ ⟨k - 1, by omega⟩ <;> simp [flipHistory, σ', hij,
          Ne.symm hij, hτ, flipLineage, flipSlot, hb, hlt]) (fun x ↦ ?_) m
      by_cases hxi : x = i; · subst hxi; cases hb : σ ⟨k - 1, by omega⟩ <;>
          simp [flipHistory, σ', hij, Ne.symm hij, hτ, flipLineage, flipSlot, hb, hlt]
      by_cases hxj : x = j; · subst hxj; cases hb : σ ⟨k - 1, by omega⟩ <;>
          simp [flipHistory, σ', hij, hxi, hτ, flipLineage, flipSlot, hb, hlt]
      cases hb : σ ⟨k - 1, by omega⟩ <;>
        simp [flipHistory, σ', hij, Ne.symm hij, hτ, hxi, hxj, hb, ih σ' x, h_old x]

private theorem flipHistory_events {n : ℕ} (h : FH n) (σ : Fin (n - 1) → Bool) (e : Fin (n - 1)) :
    (h.flipHistory σ).1.events e = match h.events e with
      | .initBranch => .initBranch | .branch p => .branch (flipLineage σ p)
      | .retic p1 p2 => if σ e then .retic (flipLineage σ p2) (flipLineage σ p1)
        else .retic (flipLineage σ p1) (flipLineage σ p2) := by
  induction h with
  | init => rfl
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le
    let σ' : Fin (k - 1) → Bool := fun x ↦ σ ⟨x.val, by omega⟩
    have h_lin : ∀ l : Lineage, l.1 < k - 1 → flipLineage σ' l = flipLineage σ l :=
      fun l hl ↦ by simp [flipLineage, σ', hl, show l.1 < k by omega]
    by_cases he : e.val < k - 1
    · have hstep : (h.flipHistory σ').1.events ⟨e.val, he⟩ =
          (flipHistory (step h (i, j)) σ).1.events e := by
        by_cases hij : i = j <;>
          [simp [flipHistory, σ', hij, he];
            cases hb : σ ⟨k - 1, by omega⟩ <;> simp [flipHistory, σ', hij, hb, he]]
      rw [← hstep, events_step_lt h i j e he, ih σ' ⟨e.val, he⟩]
      cases hev : h.events ⟨e.val, he⟩ with
      | initBranch => rfl
      | branch p =>
        have hp : p ∈ (h.events ⟨e.val, he⟩).parents := hev.symm ▸ List.mem_singleton_self p
        simp [h_lin p (Nat.lt_trans (h.event_parent_lt ⟨e.val, he⟩ hp) he)]
      | retic p1 p2 =>
        have hp1 : p1 ∈ (h.events ⟨e.val, he⟩).parents := hev.symm ▸ List.mem_cons_self
        have hp2 : p2 ∈ (h.events ⟨e.val, he⟩).parents :=
          hev.symm ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _)
        simp [h_lin p1 (Nat.lt_trans (h.event_parent_lt ⟨e.val, he⟩ hp1) he),
          h_lin p2 (Nat.lt_trans (h.event_parent_lt ⟨e.val, he⟩ hp2) he),
          show σ' ⟨e.val, he⟩ = σ e from rfl]
    · rw [show e = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp only; omega), events_step_last]
      by_cases hij : i = j
      · subst hij; simp [flipHistory, σ', flipHistory_extLineages h σ' i,
          h_lin _ (h.extLineages_fst_lt i)]
      · have hτ : (h.flipHistory σ').2 i ≠ (h.flipHistory σ').2 j :=
          fun hc ↦ hij ((h.flipHistory σ').2.injective hc)
        cases hb : σ ⟨k - 1, by omega⟩ <;> simp [flipHistory, σ', hij, hτ, Ne.symm hτ, hb,
          flipHistory_extLineages h σ' i, flipHistory_extLineages h σ' j,
          h_lin _ (h.extLineages_fst_lt i), h_lin _ (h.extLineages_fst_lt j)]

private theorem flipHistory_isValidVertex {n : ℕ} (h : FH n) (σ : Fin (n - 1) → Bool) (u : RV n) :
    (h.flipHistory σ).1.isValidVertex (flipRV σ (h.flipHistory σ).2 u) = h.isValidVertex u := by
  cases u with
  | root | leaf _ => rfl
  | branchNode e | reticMid e =>
    dsimp only [flipRV]; simp only [valid_branchNode, valid_reticMid, flipHistory_events]
    cases h.events e <;> cases σ e <;> simp
  | reticLeft e | reticRight e =>
    cases hσ : σ e <;> dsimp only [flipRV] <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte,
      valid_reticLeft, valid_reticRight, flipHistory_events] <;> cases h.events e <;> simp

private theorem flipHistory_rawEdge {n : ℕ} (h : FH n) (σ : Fin (n - 1) → Bool) (u v : RV n) :
    (h.flipHistory σ).1.rawEdge (flipRV σ (h.flipHistory σ).2 u)
      (flipRV σ (h.flipHistory σ).2 v) ↔ h.rawEdge u v := by
  have hinj : ∀ a b, flipRV σ (h.flipHistory σ).2 a = flipRV σ (h.flipHistory σ).2 b ↔ a = b :=
    fun _ _ ↦ (flipRV_inj σ (h.flipHistory σ).2).eq_iff
  have hopt : ∀ l : Lineage, srcRaw n (flipLineage σ l) =
      some (flipRV σ (h.flipHistory σ).2 u) ↔ srcRaw n l = some u := fun l ↦ by
    rw [srcRaw_flipLineage σ (h.flipHistory σ).2 l]; cases srcRaw n l <;> simp [hinj]
  cases v with
  | root => rfl
  | leaf m => rw [show flipRV σ (h.flipHistory σ).2 (.leaf m) = .leaf ((h.flipHistory σ).2 m)
      from rfl, rawEdge_leaf, rawEdge_leaf, flipHistory_extLineages h σ m]; exact hopt _
  | branchNode e =>
    rw [show flipRV σ (h.flipHistory σ).2 (.branchNode e) = .branchNode e from rfl,
      rawEdge_branchNode, rawEdge_branchNode, flipHistory_events h σ e]
    cases h.events e with
    | initBranch => exact hinj u .root | branch p => exact hopt p | retic _ _ => cases σ e <;> rfl
  | reticLeft e =>
    change (h.flipHistory σ).1.rawEdge _ (if σ e then .reticRight e else .reticLeft e) ↔ _
    cases hσ : σ e
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte, rawEdge_reticLeft, flipHistory_events h σ e]
      cases h.events e <;> simp [hopt]
    · simp only [hσ, ↓reduceIte, rawEdge_reticRight, rawEdge_reticLeft, flipHistory_events h σ e]
      cases h.events e <;> simp [hopt]
  | reticRight e =>
    change (h.flipHistory σ).1.rawEdge _ (if σ e then .reticLeft e else .reticRight e) ↔ _
    cases hσ : σ e
    · simp only [hσ, Bool.false_eq_true, ↓reduceIte, rawEdge_reticRight, flipHistory_events h σ e]
      cases h.events e <;> simp [hopt]
    · simp only [hσ, ↓reduceIte, rawEdge_reticLeft, rawEdge_reticRight, flipHistory_events h σ e]
      cases h.events e <;> simp [hopt]
  | reticMid e =>
    rw [show flipRV σ (h.flipHistory σ).2 (.reticMid e) = .reticMid e from rfl,
      rawEdge_reticMid, rawEdge_reticMid, flipHistory_events h σ e]
    cases h.events e with
    | initBranch | branch _ => cases σ e <;> simp
    | retic _ _ => cases u with
      | root | leaf _ | branchNode _ | reticMid _ => cases σ e <;> simp [flipRV]
      | reticLeft e' | reticRight e' =>
        by_cases he : e' = e
        · subst he; cases hσ : σ e' <;> simp [flipRV, hσ]
        · cases hσ' : σ e' <;> cases hσ : σ e <;> simp [flipRV, he, hσ']

/-- Every orientation flip `flipAction σ x` is ranked-network isomorphic to `x`. -/
theorem rankedNetworkIso_flipAction {n : ℕ} (σ : Fin (n - 1) → Bool)
    (x : ForwardHistory n × Equiv.Perm (Fin n)) : RankedNetworkIso x (flipAction σ x) := by
  have hinv : ∀ w : FV (x.1.flipHistory σ).1,
      x.1.isValidVertex (flipRV σ (x.1.flipHistory σ).2.symm w.val) = true := fun w ↦ by
    rw [← flipHistory_isValidVertex x.1 σ (flipRV σ (x.1.flipHistory σ).2.symm w.val),
      show flipRV σ (x.1.flipHistory σ).2 (flipRV σ (x.1.flipHistory σ).2.symm w.val) = w.val by
        simpa using flipRV_left_inv σ (x.1.flipHistory σ).2.symm w.val]; exact w.property
  let ev : FV x.1 ≃ FV (x.1.flipHistory σ).1 :=
    ⟨fun v ↦ ⟨flipRV σ (x.1.flipHistory σ).2 v.val,
        (flipHistory_isValidVertex x.1 σ v.val).trans v.property⟩,
      fun w ↦ ⟨flipRV σ (x.1.flipHistory σ).2.symm w.val, hinv w⟩,
      fun v ↦ Subtype.ext (flipRV_left_inv σ (x.1.flipHistory σ).2 v.val),
      fun w ↦ Subtype.ext (by simpa using flipRV_left_inv σ (x.1.flipHistory σ).2.symm w.val)⟩
  refine ⟨⟨ev, fun {u w} ↦ ?_⟩, fun _ ↦ Subtype.ext rfl, fun ⟨vr, hvr⟩ ↦ ?_⟩
  · simp only [ForwardHistory.toPhylogeneticNetwork_adj]; exact flipHistory_rawEdge x.1 σ u.val
      w.val
  · change vertexEventRank ⟨flipRV σ (x.1.flipHistory σ).2 vr, _⟩ = vertexEventRank ⟨vr, hvr⟩
    cases vr with
    | root | leaf _ | branchNode _ | reticMid _ => rfl
    | reticLeft e | reticRight e => cases hσ : σ e <;> dsimp only [flipRV] <;> simp [hσ]

private theorem flipHistory_injective {n : ℕ} (h : FH n) : Function.Injective (flipHistory h) := by
  induction h with
  | init =>
    intro σ₁ σ₂ hEq; funext e; rw [show e = 0 from Fin.ext (by omega)]
    have h0 := congrArg (fun π : Equiv.Perm (Fin 2) ↦ π 0) (congrArg Prod.snd hEq)
    cases h₁ : σ₁ 0 <;> cases h₂ : σ₂ 0 <;> simp [flipHistory, h₁, h₂] at h0 ⊢
  | @step k h p ih =>
    rcases p with ⟨i, j⟩; have hk := h.two_le; intro σ₁ σ₂ hEq
    let σ₁' : Fin (k - 1) → Bool := fun e ↦ σ₁ ⟨e.val, by omega⟩
    let σ₂' : Fin (k - 1) → Bool := fun e ↦ σ₂ ⟨e.val, by omega⟩
    have h_comb : σ₁' = σ₂' → σ₁ ⟨k - 1, by omega⟩ = σ₂ ⟨k - 1, by omega⟩ → σ₁ = σ₂ :=
      fun hs hb ↦ funext fun e ↦ if he : e.val < k - 1 then congrFun hs ⟨e.val, he⟩
        else by rw [show e = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hb
    by_cases hij : i = j
    · subst hij; simp only [flipHistory, ↓reduceIte, Prod.mk.injEq, step.injEq] at hEq
      rcases hEq with ⟨⟨hh', hτi, _⟩, hτ_next⟩
      have hb : σ₁ ⟨k - 1, by omega⟩ = σ₂ ⟨k - 1, by omega⟩ := by
        have hlast := congrArg (fun π : Equiv.Perm (Fin (k + 1)) ↦ π (Fin.last k)) hτ_next
        cases hb₁ : σ₁ ⟨k - 1, by omega⟩ <;> cases hb₂ : σ₂ ⟨k - 1, by omega⟩ <;>
          simp [hb₁, hb₂, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm] at hlast ⊢
      have h_ext : extendPerm (h.flipHistory σ₁').2 = extendPerm (h.flipHistory σ₂').2 := by
        cases hb₁ : σ₁ ⟨k - 1, by omega⟩
        · simpa [hb₁, hb.symm.trans hb₁] using hτ_next
        · simp only [hb₁, hb.symm.trans hb₁, ↓reduceIte, hτi] at hτ_next
          exact Equiv.ext fun x ↦ by
            simpa using congrArg (Equiv.swap (Fin.castSucc ((h.flipHistory σ₂').2 i)) (Fin.last k))
              (Equiv.congr_fun hτ_next x)
      exact h_comb (ih (Prod.ext hh' (Equiv.ext fun m ↦
        Fin.castSucc_inj.mp (by simpa using Equiv.congr_fun h_ext m.castSucc)))) hb
    · simp only [flipHistory, hij, ↓reduceIte, Prod.mk.injEq] at hEq
      rcases hEq with ⟨hh_next, h_ext⟩
      have hτ : (h.flipHistory σ₁').2 = (h.flipHistory σ₂').2 :=
        Equiv.ext fun m ↦ Fin.castSucc_inj.mp (by simpa using Equiv.congr_fun h_ext m.castSucc)
      have hh' : (h.flipHistory σ₁').1 = (h.flipHistory σ₂').1 := by
        cases hb₁ : σ₁ ⟨k - 1, by omega⟩ <;> cases hb₂ : σ₂ ⟨k - 1, by omega⟩ <;>
          simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, step.injEq] at hh_next <;>
          exact hh_next.1
      refine h_comb (ih (Prod.ext hh' hτ)) ?_
      have hτij : (h.flipHistory σ₂').2 i ≠ (h.flipHistory σ₂').2 j :=
        fun hc ↦ hij ((h.flipHistory σ₂').2.injective hc)
      cases hb₁ : σ₁ ⟨k - 1, by omega⟩ <;> cases hb₂ : σ₂ ⟨k - 1, by omega⟩ <;> try rfl
      all_goals simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, step.injEq] at hh_next
                have heq := congrArg Prod.fst hh_next.2; rw [hτ] at heq
                first | exact absurd heq hτij | exact absurd heq.symm hτij

/-- The orientation-flip action on any leaf-labeled forward history `x` is injective. -/
theorem flipAction_injective {n : ℕ} (x : ForwardHistory n × Equiv.Perm (Fin n)) :
    Function.Injective fun σ : Fin (n - 1) → Bool ↦ flipAction σ x := by
  intro σ₁ σ₂ hEq; simp only [flipAction, Prod.mk.injEq] at hEq
  exact flipHistory_injective x.1 (Prod.ext hEq.1 (Equiv.symm_bijective.injective
    (Equiv.ext fun m ↦ x.2.injective (Equiv.congr_fun hEq.2 m))))

private def embedStepRaw {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) : RV k → RV (k + 1)
  | .root => .root
  | .leaf m => if i = j then if m = i then .branchNode ⟨k - 1, by omega⟩ else .leaf m.castSucc
    else if m = i then .reticLeft ⟨k - 1, by omega⟩
    else if m = j then .reticRight ⟨k - 1, by omega⟩ else .leaf m.castSucc
  | .branchNode e => .branchNode ⟨e.val, by omega⟩ | .reticLeft e => .reticLeft ⟨e.val, by omega⟩
  | .reticRight e => .reticRight ⟨e.val, by omega⟩ | .reticMid e => .reticMid ⟨e.val, by omega⟩
private theorem embedStepRaw_leaf_cases {k : ℕ} (hk : 2 ≤ k) (i j m : Fin k) :
    (i = j ∧ m = i ∧ embedStepRaw hk i j (.leaf m) = .branchNode ⟨k - 1, by omega⟩) ∨
    (i ≠ j ∧ m = i ∧ embedStepRaw hk i j (.leaf m) = .reticLeft ⟨k - 1, by omega⟩) ∨
    (i ≠ j ∧ m ≠ i ∧ m = j ∧ embedStepRaw hk i j (.leaf m) = .reticRight ⟨k - 1, by omega⟩) ∨
    ((i = j → m ≠ i) ∧ (i ≠ j → m ≠ i ∧ m ≠ j) ∧
      embedStepRaw hk i j (.leaf m) = .leaf (Fin.castSucc m)) := by
  by_cases hij : i = j
  · rcases hij with rfl; by_cases hmi : m = i <;> simp [embedStepRaw, hmi]
  · by_cases hmi : m = i; · simp [embedStepRaw, hij, hmi]
    · by_cases hmj : m = j <;> simp [embedStepRaw, hij, Ne.symm hij, hmi, hmj]
private theorem embedStepRaw_valid {k : ℕ} (h : FH k) (i j : Fin k) (v : FV h) :
    (step h (i, j)).isValidVertex (embedStepRaw h.two_le i j v.val) = true := by
  rcases v with ⟨vr, hv⟩; cases vr with
  | root => rfl
  | leaf m =>
    dsimp only; rcases embedStepRaw_leaf_cases h.two_le i j m with
      ⟨rfl, rfl, hE⟩ | ⟨hij, rfl, hE⟩ | ⟨hij, _, rfl, hE⟩ | ⟨_, _, hE⟩
    · rw [hE]; simp
    · rw [hE]; simp [hij]
    · rw [hE]; simp [hij]
    · rw [hE]; rfl
  | branchNode e | reticLeft e | reticRight e | reticMid e =>
    dsimp only [embedStepRaw]; simp only [valid_branchNode, valid_reticLeft, valid_reticRight,
      valid_reticMid] at hv ⊢; rwa [events_step_lt h i j _ e.isLt]
private def embedStep {k : ℕ} (h : FH k) (i j : Fin k) (v : FV h) : FV (step h (i, j)) :=
  ⟨embedStepRaw h.two_le i j v.val, embedStepRaw_valid h i j v⟩
private theorem embedStepRaw_leaf_ne_old {k : ℕ} (hk : 2 ≤ k) (i j m : Fin k) {vr : RV k}
    (hvr : ∀ m', vr ≠ .leaf m') : embedStepRaw hk i j (.leaf m) ≠ embedStepRaw hk i j vr := by
  rcases embedStepRaw_leaf_cases hk i j m with
    ⟨_, _, hE⟩ | ⟨_, _, hE⟩ | ⟨_, _, _, hE⟩ | ⟨_, _, hE⟩ <;> rw [hE]
  all_goals cases vr with
    | leaf m' => exact absurd rfl (hvr m') | root => simp [embedStepRaw]
    | branchNode e | reticLeft e | reticRight e | reticMid e =>
      simp [embedStepRaw, Fin.ext_iff, show k - 1 ≠ e.val by omega]
private theorem embedStepRaw_injective {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) :
    Function.Injective (embedStepRaw hk i j) := by
  intro ur vr hval; cases ur with
  | leaf m₁ => cases vr with
    | leaf m₂ =>
      apply congrArg ForwardHistory.RawVertex.leaf
      rcases embedStepRaw_leaf_cases hk i j m₁ with
        ⟨_, hm₁, hE₁⟩ | ⟨_, hm₁, hE₁⟩ | ⟨_, _, hm₁, hE₁⟩ | ⟨_, _, hE₁⟩ <;>
      rcases embedStepRaw_leaf_cases hk i j m₂ with
        ⟨_, hm₂, hE₂⟩ | ⟨_, hm₂, hE₂⟩ | ⟨_, _, hm₂, hE₂⟩ | ⟨_, _, hE₂⟩ <;>
      rw [hE₁, hE₂] at hval <;> first
        | exact hm₁.trans hm₂.symm
        | exact Fin.castSucc_inj.mp (ForwardHistory.RawVertex.leaf.inj hval) | cases hval
    | root | branchNode _ | reticLeft _ | reticRight _ | reticMid _ =>
      exact absurd hval (embedStepRaw_leaf_ne_old hk i j m₁ fun _ hc ↦ by cases hc)
  | root => cases vr with
    | root => rfl
    | leaf m₂ => exact absurd hval.symm (embedStepRaw_leaf_ne_old hk i j m₂ fun _ hc ↦ by cases hc)
    | branchNode _ | reticLeft _ | reticRight _ | reticMid _ => simp [embedStepRaw] at hval
  | branchNode _ | reticLeft _ | reticRight _ | reticMid _ => cases vr with
    | leaf m₂ => exact absurd hval.symm (embedStepRaw_leaf_ne_old hk i j m₂ fun _ hc ↦ by cases hc)
    | root => simp only [embedStepRaw] at hval; cases hval
    | branchNode _ | reticLeft _ | reticRight _ | reticMid _ =>
      simp only [embedStepRaw, ForwardHistory.RawVertex.branchNode.injEq,
        ForwardHistory.RawVertex.reticLeft.injEq, ForwardHistory.RawVertex.reticRight.injEq,
        ForwardHistory.RawVertex.reticMid.injEq, Fin.ext_iff] at hval
      first | exact congrArg _ (Fin.ext hval) | cases hval
private theorem embedStep_injective {k : ℕ} (h : FH k) (i j : Fin k) :
    Function.Injective (embedStep h i j) :=
  fun _ _ hEq ↦ Subtype.ext (embedStepRaw_injective h.two_le i j (congrArg Subtype.val hEq))
private theorem srcRaw_embedStep_iff {k : ℕ} (h : FH k) (i j : Fin k) {l : Lineage}
    (hl : l.1 < k - 1) (u : FV h) :
    srcRaw (k + 1) l = some (embedStep h i j u).val ↔ srcRaw k l = some u.val := by
  have hk := h.two_le; rcases l with ⟨r, s⟩; dsimp only at hl
  have ⟨hl1, hne⟩ : r < (k + 1) - 1 ∧ r ≠ k - 1 := by omega
  rw [srcRaw_eq, srcRaw_eq]; simp only [hl1, hl, ↓reduceDIte]; rcases u with ⟨ur, _⟩; cases ur with
  | root => cases s <;> simp [embedStep, embedStepRaw]
  | leaf m => change _ = some (embedStepRaw hk i j (.leaf m)) ↔ _
              rcases embedStepRaw_leaf_cases hk i j m with
                ⟨_, _, hE⟩ | ⟨_, _, hE⟩ | ⟨_, _, _, hE⟩ | ⟨_, _, hE⟩ <;>
                rw [hE] <;> cases s <;> simp [Fin.ext_iff, hne]
  | branchNode _ | reticLeft _ | reticRight _ | reticMid _ =>
    cases s <;> simp [embedStep, embedStepRaw, Fin.ext_iff]
private theorem embedStep_rawEdge {k : ℕ} (h : FH k) (i j : Fin k) (u v : FV h) :
    (step h (i, j)).rawEdge (embedStep h i j u).val (embedStep h i j v).val ↔
        h.rawEdge u.val v.val := by
  have hk := h.two_le; rcases v with ⟨vr, hvr⟩
  have hp : ∀ (e : Fin (k - 1)) {l : Lineage}, l ∈ (h.events e).parents →
      (srcRaw (k + 1) l = some (embedStep h i j u).val ↔ srcRaw k l = some u.val) :=
    fun e {l} hl ↦ srcRaw_embedStep_iff h i j (Nat.lt_trans (h.event_parent_lt e hl) e.isLt) u
  cases vr with
  | root => rfl
  | leaf m =>
    have h_step : (step h (i, j)).rawEdge (embedStep h i j u).val (embedStepRaw hk i j (.leaf m)) ↔
        srcRaw (k + 1) (h.extLineages m) = some (embedStep h i j u).val := by
      rcases embedStepRaw_leaf_cases hk i j m with
        ⟨rfl, rfl, hE⟩ | ⟨hij, rfl, hE⟩ | ⟨hij, _, rfl, hE⟩ | ⟨h1, h2, hE⟩ <;> rw [hE]
      · simp [rawEdge_branchNode]
      · simp [rawEdge_reticLeft, hij]
      · simp [rawEdge_reticRight, hij]
      · rw [rawEdge_leaf]; by_cases hij : i = j
        · rcases hij with rfl; simp [h1 rfl]
        · simp [hij, (h2 hij).1, (h2 hij).2]
    exact h_step.trans ((srcRaw_embedStep_iff h i j (h.extLineages_fst_lt m) u).trans
      (rawEdge_leaf h u.val m).symm.to_iff)
  | branchNode e =>
    dsimp only [embedStep, embedStepRaw]
    rw [rawEdge_branchNode, rawEdge_branchNode, events_step_lt h i j _ e.isLt]
    cases hev : h.events e with
    | initBranch => rcases u with ⟨ur, _⟩; cases ur with
      | leaf m => change (embedStepRaw hk i j (.leaf m) = .root ↔ _)
                  rcases embedStepRaw_leaf_cases hk i j m with
                    ⟨_, _, hE⟩ | ⟨_, _, hE⟩ | ⟨_, _, _, hE⟩ | ⟨_, _, hE⟩ <;> rw [hE] <;> simp
      | root | branchNode _ | reticLeft _ | reticRight _ | reticMid _ => simp
    | branch p => exact hp e (hev ▸ List.mem_singleton_self p) | retic _ _ => rfl
  | reticLeft e =>
    dsimp only [embedStep, embedStepRaw]
    rw [rawEdge_reticLeft, rawEdge_reticLeft, events_step_lt h i j _ e.isLt]
    cases hev : h.events e with
    | initBranch | branch _ => rfl | retic p1 p2 => exact hp e (hev ▸ List.mem_cons_self)
  | reticRight e =>
    dsimp only [embedStep, embedStepRaw]
    rw [rawEdge_reticRight, rawEdge_reticRight, events_step_lt h i j _ e.isLt]
    cases hev : h.events e with
    | initBranch | branch _ => rfl
    | retic p1 p2 => exact hp e (hev ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _))
  | reticMid e =>
    change (step h (i, j)).rawEdge (embedStepRaw hk i j u.val) (.reticMid ⟨e.val, _⟩) ↔
      h.rawEdge u.val (.reticMid e)
    rw [rawEdge_reticMid, rawEdge_reticMid, events_step_lt h i j _ e.isLt]
    suffices hlr : (embedStepRaw hk i j u.val = .reticLeft ⟨e.val, by omega⟩ ∨
        embedStepRaw hk i j u.val = .reticRight ⟨e.val, by omega⟩) ↔
        (u.val = .reticLeft e ∨ u.val = .reticRight e) by rw [hlr]
    rcases u with ⟨ur, _⟩; dsimp only; cases ur with
    | root | branchNode _ | reticMid _ => simp [embedStepRaw]
    | reticLeft _ | reticRight _ => simp [embedStepRaw, Fin.ext_iff]
    | leaf m => have hne : k - 1 ≠ e.val := by omega
                rcases embedStepRaw_leaf_cases hk i j m with
                  ⟨_, _, hE⟩ | ⟨_, _, hE⟩ | ⟨_, _, _, hE⟩ | ⟨_, _, hE⟩ <;>
                  rw [hE] <;> simp [Fin.ext_iff, hne]
private theorem exists_embedStep_of_rank_lt {k : ℕ} (h : FH k) (i j : Fin k) (e : Fin (k - 1))
    (z : FV (step h (i, j))) (hz : vertexEventRank z = some ⟨e.val, by have := h.two_le; omega⟩) :
    ∃ u : FV h, vertexEventRank u = some e ∧ embedStep h i j u = z := by
  rcases z with ⟨zr, hzr⟩
  have hv : ∀ e' : Fin k, e'.val = e.val → (step h (i, j)).events e' = h.events e := fun e' hq ↦ by
    rw [events_step_lt h i j e' (hq ▸ e.isLt),
      show (⟨e'.val, hq ▸ e.isLt⟩ : Fin (k - 1)) = e from Fin.ext hq]
  cases zr with
  | root | leaf _ => simp [ForwardHistory.vertexEventRank] at hz
  | branchNode e' =>
    have hq := congrArg Fin.val (Option.some.inj hz)
    exact ⟨⟨.branchNode e, by simpa [valid_branchNode, ← hv e' hq] using hzr⟩, rfl,
      Subtype.ext (by simp [embedStep, embedStepRaw, Fin.ext_iff, hq])⟩
  | reticLeft e' =>
    have hq := congrArg Fin.val (Option.some.inj hz)
    exact ⟨⟨.reticLeft e, by simpa [valid_reticLeft, ← hv e' hq] using hzr⟩, rfl,
      Subtype.ext (by simp [embedStep, embedStepRaw, Fin.ext_iff, hq])⟩
  | reticRight e' =>
    have hq := congrArg Fin.val (Option.some.inj hz)
    exact ⟨⟨.reticRight e, by simpa [valid_reticRight, ← hv e' hq] using hzr⟩, rfl,
      Subtype.ext (by simp [embedStep, embedStepRaw, Fin.ext_iff, hq])⟩
  | reticMid e' =>
    have hq := congrArg Fin.val (Option.some.inj hz)
    exact ⟨⟨.reticMid e, by simpa [valid_reticMid, ← hv e' hq] using hzr⟩, rfl,
      Subtype.ext (by simp [embedStep, embedStepRaw, Fin.ext_iff, hq])⟩
private theorem srcRaw_old_extLineage_ne_top {k : ℕ} (h : FH k) (m : Fin k) {u : RV (k + 1)}
    (hu : rawVertexRank (k + 1) u ≥ 3 * (k - 1) + 1) :
    srcRaw (k + 1) (h.extLineages m) ≠ some u := by
  have hk := h.two_le; have hlt := h.extLineages_fst_lt m; intro hc; rw [srcRaw_eq] at hc
  split_ifs at hc with hr; cases hs : (h.extLineages m).2 <;>
    simp only [hs, Option.some.injEq] at hc <;> rw [← hc] at hu <;>
    simp only [rawVertexRank] at hu <;> omega
private theorem step_branch_leaf_iff {k : ℕ} (h : FH k) (i : Fin k) (x : Fin (k + 1)) :
    (step h (i, i)).rawEdge (.branchNode ⟨k - 1, by have := h.two_le; omega⟩) (.leaf x) ↔
      x = Fin.castSucc i ∨ x = Fin.last k := by
  have hk := h.two_le; rw [rawEdge_leaf]; refine Fin.lastCases
    (by simp [srcRaw_eq, show k - 1 < k by omega, (Fin.castSucc_ne_last i).symm]) (fun m ↦ ?_) x
  by_cases hmi : m = i
  · subst hmi; simp [srcRaw_eq, show k - 1 < k by omega]
  · simp only [extLineages_step_castSucc, ↓reduceIte, hmi, Fin.castSucc_inj,
      Fin.castSucc_ne_last, or_false, iff_false]
    exact srcRaw_old_extLineage_ne_top h m (by simp [rawVertexRank])
private theorem step_reticMid_leaf_iff {k : ℕ} (h : FH k) {i j : Fin k} (hij : i ≠ j)
    (z : FV (step h (i, j))) :
    (step h (i, j)).rawEdge (.reticMid ⟨k - 1, by have := h.two_le; omega⟩) z.val ↔
      z = ⟨.leaf (Fin.last k), rfl⟩ := by
  have hk := h.two_le; refine ⟨fun hadj ↦ ?_, fun hEq ↦ by
    rw [hEq, rawEdge_leaf]; simp [srcRaw_eq, hij, show k - 1 < k by omega]⟩
  have hrk := (step h (i, j)).rawEdge_rank_lt hadj; rcases z with ⟨zr, _⟩; cases zr with
  | root => simp [rawVertexRank] at hrk
  | branchNode _ | reticLeft _ | reticRight _ | reticMid _ => simp [rawVertexRank] at hrk; omega
  | leaf x =>
    apply Subtype.ext; apply congrArg ForwardHistory.RawVertex.leaf; rw [rawEdge_leaf] at hadj
    refine Fin.lastCases (fun _ ↦ rfl) (fun m hm ↦ ?_) x hadj
    simp only [extLineages_step_castSucc, hij, ↓reduceIte] at hm
    by_cases hmi : m = i; · rw [hmi] at hm; simp [srcRaw_eq, show k - 1 < k by omega] at hm
    by_cases hmj : m = j
    · rw [hmj] at hm; simp [srcRaw_eq, Ne.symm hij, show k - 1 < k by omega] at hm
    simp only [hmi, hmj, ↓reduceIte] at hm
    exact absurd hm (srcRaw_old_extLineage_ne_top h m (by simp [rawVertexRank]))
private theorem step_retic_leaf_iff {k : ℕ} (h : FH k) {i j : Fin k} (hij : i ≠ j) (b : Bool)
    (x : Fin (k + 1)) : (step h (i, j)).rawEdge (if b then
      .reticRight ⟨k - 1, by have := h.two_le; omega⟩
      else .reticLeft ⟨k - 1, by have := h.two_le; omega⟩) (.leaf x) ↔
      x = Fin.castSucc (if b then j else i) := by
  have hk := h.two_le; rw [rawEdge_leaf]; refine Fin.lastCases (by cases b <;>
    simp [srcRaw_eq, hij, show k - 1 < k by omega, (Fin.castSucc_ne_last _).symm]) (fun m ↦ ?_) x
  by_cases hmi : m = i
  · subst hmi; cases b <;> simp [srcRaw_eq, hij, show k - 1 < k by omega, Fin.castSucc_inj]
  · by_cases hmj : m = j
    · subst hmj; cases b <;>
        simp [srcRaw_eq, hij, Ne.symm hij, show k - 1 < k by omega, Fin.castSucc_inj]
    · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, extLineages_step_castSucc,
        hij, hmi, hmj, Fin.castSucc_inj, iff_false] <;>
        exact srcRaw_old_extLineage_ne_top h m (by simp [rawVertexRank])
private theorem step_reticLeft_leaf_iff {k : ℕ} (h : FH k) {i j : Fin k} (hij : i ≠ j)
    (x : Fin (k + 1)) : (step h (i, j)).rawEdge (.reticLeft ⟨k - 1, by have := h.two_le; omega⟩)
      (.leaf x) ↔ x = Fin.castSucc i := step_retic_leaf_iff h hij false x
private theorem step_reticRight_leaf_iff {k : ℕ} (h : FH k) {i j : Fin k} (hij : i ≠ j)
    (x : Fin (k + 1)) : (step h (i, j)).rawEdge (.reticRight ⟨k - 1, by have := h.two_le; omega⟩)
      (.leaf x) ↔ x = Fin.castSucc j := step_retic_leaf_iff h hij true x
private theorem iso_rawEdge_iff {n : ℕ} {h₁ h₂ : FH n}
    (φ : h₁.toPhylogeneticNetwork.digraph.Iso h₂.toPhylogeneticNetwork.digraph) (u v : FV h₁) :
    h₂.rawEdge (φ u).val (φ v).val ↔ h₁.rawEdge u.val v.val := by
  simpa using φ.map_rel_iff (a := u) (b := v)

private theorem pullBackStepIso {k : ℕ} (h₁ h₂ : FH k) (i₁ j₁ i₂ j₂ : Fin k)
    (τ' : Equiv.Perm (Fin k))
    (φ : (step h₁ (i₁, j₁)).toPhylogeneticNetwork.digraph.Iso
      (step h₂ (i₂, j₂)).toPhylogeneticNetwork.digraph)
    (hrank : ∀ v, vertexEventRank (φ v) = vertexEventRank v)
    (hleaf_emb : ∀ m : Fin k,
      φ (embedStep h₁ i₁ j₁ ⟨.leaf m, rfl⟩) = embedStep h₂ i₂ j₂ ⟨.leaf (τ' m), rfl⟩) :
    ∃ φ' : h₁.toPhylogeneticNetwork.digraph.Iso h₂.toPhylogeneticNetwork.digraph,
      (∀ m : Fin k, φ' ⟨.leaf m, rfl⟩ = ⟨.leaf (τ' m), rfl⟩) ∧
        ∀ v, vertexEventRank (φ' v) = vertexEventRank v := by
  classical
  have hk := h₁.two_le; have hroot : φ ⟨.root, rfl⟩ = ⟨.root, rfl⟩ := by
    simpa using PhylogeneticNetwork.map_iso_root φ
  have h_fwd : ∀ u : FV h₁, ∃ w : FV h₂, φ (embedStep h₁ i₁ j₁ u) = embedStep h₂ i₂ j₂ w ∧
      vertexEventRank w = vertexEventRank u := fun ⟨ur, hur⟩ ↦ by cases ur with
    | root => exact ⟨⟨.root, rfl⟩, by simpa [embedStep, embedStepRaw] using hroot, rfl⟩
    | leaf m => exact ⟨⟨.leaf (τ' m), rfl⟩, hleaf_emb m, rfl⟩
    | branchNode e | reticLeft e | reticRight e | reticMid e =>
      have hev : vertexEventRank (φ (embedStep h₁ i₁ j₁ ⟨_, hur⟩)) = some ⟨e.val, by omega⟩ := by
        rw [hrank]; rfl
      obtain ⟨w, hwr, hwe⟩ := exists_embedStep_of_rank_lt h₂ i₂ j₂ e _ hev; exact ⟨w, hwe.symm, hwr⟩
  have h_bwd : ∀ w : FV h₂, ∃ u : FV h₁, φ (embedStep h₁ i₁ j₁ u) = embedStep h₂ i₂ j₂ w :=
    fun ⟨wr, hwr⟩ ↦ by cases wr with
    | root => exact ⟨⟨.root, rfl⟩, by simpa [embedStep, embedStepRaw] using hroot⟩
    | leaf m₂ => exact ⟨⟨.leaf (τ'.symm m₂), rfl⟩, by simpa using hleaf_emb (τ'.symm m₂)⟩
    | branchNode e | reticLeft e | reticRight e | reticMid e =>
      let z := φ.symm (embedStep h₂ i₂ j₂ ⟨_, hwr⟩)
      have hz : vertexEventRank z = some ⟨e.val, by omega⟩ := by
        have h' := (hrank z).symm; rw [show φ z = _ from φ.apply_symm_apply _] at h'; rw [h']; rfl
      obtain ⟨u, _, hue⟩ := exists_embedStep_of_rank_lt h₁ i₁ j₁ e z hz
      exact ⟨u, by rw [hue]; simp [z]⟩
  let toF : FV h₁ → FV h₂ := fun u ↦ (h_fwd u).choose
  have htoF : ∀ u, embedStep h₂ i₂ j₂ (toF u) = φ (embedStep h₁ i₁ j₁ u) :=
    fun u ↦ (h_fwd u).choose_spec.1.symm
  let eIso := Equiv.ofBijective toF ⟨fun u₁ u₂ hEq ↦ embedStep_injective h₁ i₁ j₁ (φ.injective
    ((htoF u₁).symm.trans (congrArg (embedStep h₂ i₂ j₂) hEq |>.trans (htoF u₂)))),
    fun w ↦ let ⟨u, hu⟩ := h_bwd w; ⟨u, embedStep_injective h₂ i₂ j₂ ((htoF u).trans hu)⟩⟩
  refine ⟨⟨eIso, fun {u v} ↦ ?_⟩, fun m ↦ ?_, fun u ↦ (h_fwd u).choose_spec.2⟩
  · simp only [ForwardHistory.toPhylogeneticNetwork_adj]
    rw [← embedStep_rawEdge h₂ i₂ j₂ (eIso u) (eIso v), ← embedStep_rawEdge h₁ i₁ j₁ u v]
    change (step h₂ (i₂, j₂)).rawEdge (embedStep h₂ i₂ j₂ (toF u)).val
        (embedStep h₂ i₂ j₂ (toF v)).val ↔ _; rw [htoF u, htoF v]
    exact iso_rawEdge_iff φ (embedStep h₁ i₁ j₁ u) (embedStep h₁ i₁ j₁ v)
  · apply embedStep_injective h₂ i₂ j₂; change embedStep h₂ i₂ j₂ (toF ⟨.leaf m, rfl⟩) = _
    rw [htoF, hleaf_emb]

private theorem exists_flipHistory_of_iso {n : ℕ} (h₁ h₂ : FH n) (τ : Equiv.Perm (Fin n))
    (φ : h₁.toPhylogeneticNetwork.digraph.Iso h₂.toPhylogeneticNetwork.digraph)
    (hleaf : ∀ m : Fin n, φ ⟨.leaf m, rfl⟩ = ⟨.leaf (τ m), rfl⟩)
    (hrank : ∀ v : FV h₁, vertexEventRank (φ v) = vertexEventRank v) :
    ∃ σ : Fin (n - 1) → Bool, h₁.flipHistory σ = (h₂, τ) := by
  induction h₁ with
  | init => cases h₂ with
    | step h' _ => exact absurd h'.two_le (by omega)
    | init =>
      refine ⟨fun _ ↦ decide (τ 0 ≠ 0), Prod.ext rfl (Equiv.ext fun x ↦ Fin.ext ?_)⟩
      have h01 : (τ 0).val ≠ (τ 1).val := fun h ↦ by cases τ.injective (Fin.ext h)
      have _ := (τ 0).isLt; have _ := (τ 1).isLt; have _ := x.isLt
      by_cases hτ0 : τ 0 = 0 <;>
        [have _ := congrArg Fin.val hτ0; have _ : (τ 0).val ≠ 0 := fun hc ↦ hτ0 (Fin.ext hc)] <;>
        (rcases (by omega : x.val = 0 ∨ x.val = 1) with hx | hx <;>
          [rw [show x = 0 from Fin.ext hx]; rw [show x = 1 from Fin.ext hx]] <;>
          simp [flipHistory, hτ0] <;> omega)
  | @step k h₁ p₁ ih =>
    rcases p₁ with ⟨i₁, j₁⟩; have hk := h₁.two_le; cases h₂ with
    | init => omega
    | step h₂ p₂ =>
      rcases p₂ with ⟨i₂, j₂⟩; let etop : Fin k := ⟨k - 1, by omega⟩
      have h_br : ∀ (h : FH k) (i : Fin k) (v : FV (step h (i, i))),
          vertexEventRank v = some etop → v = ⟨.branchNode etop, by simp [etop]⟩ :=
        fun h i ⟨vr, hvr⟩ hrv ↦ by cases vr with
          | root | leaf _ => simp [vertexEventRank] at hrv
          | branchNode _ => obtain rfl := Option.some.inj (by simpa using hrv); rfl
          | reticLeft _ | reticRight _ | reticMid _ =>
            obtain rfl := Option.some.inj (by simpa using hrv); simp [etop] at hvr
      have hij_iff : i₁ = j₁ ↔ i₂ = j₂ := by
        constructor <;> rintro rfl <;> by_contra hn
        · have hL := h_br h₁ i₁ (φ.symm ⟨.reticLeft etop, by simp [etop, hn]⟩)
            (by simpa [vertexEventRank] using (hrank (φ.symm _)).symm)
          have hR := h_br h₁ i₁ (φ.symm ⟨.reticRight etop, by simp [etop, hn]⟩)
            (by simpa [vertexEventRank] using (hrank (φ.symm _)).symm)
          cases congrArg Subtype.val (φ.symm.injective (hL.trans hR.symm))
        · have hL := h_br h₂ i₂ (φ ⟨.reticLeft etop, by simp [etop, hn]⟩) (hrank _)
          have hR := h_br h₂ i₂ (φ ⟨.reticRight etop, by simp [etop, hn]⟩) (hrank _)
          cases congrArg Subtype.val (φ.injective (hL.trans hR.symm))
      by_cases hij₁ : i₁ = j₁
      · have hij₂ : i₂ = j₂ := hij_iff.mp hij₁; subst hij₁; subst hij₂
        let vBr₁ : FV (step h₁ (i₁, i₁)) := ⟨.branchNode etop, by simp [etop]⟩
        have hφ_br : φ vBr₁ = ⟨.branchNode etop, by simp [etop]⟩ := h_br h₂ i₂ (φ vBr₁) (hrank vBr₁)
        have hchild_iff : ∀ x : Fin (k + 1), (x = Fin.castSucc i₁ ∨ x = Fin.last k) ↔
            (τ x = Fin.castSucc i₂ ∨ τ x = Fin.last k) := fun x ↦ by
          rw [← step_branch_leaf_iff h₁ i₁ x, ← step_branch_leaf_iff h₂ i₂ (τ x)]
          have hadj := (iso_rawEdge_iff φ vBr₁ ⟨.leaf x, rfl⟩).symm; rwa [hφ_br, hleaf x] at hadj
        have hlast := (hchild_iff (Fin.last k)).mp (Or.inr rfl)
        have hi₁ := (hchild_iff (Fin.castSucc i₁)).mp (Or.inl rfl)
        let b : Bool := decide (τ (Fin.last k) = Fin.castSucc i₂)
        let π : Equiv.Perm (Fin (k + 1)) :=
          if b then τ.trans (Equiv.swap (Fin.castSucc i₂) (Fin.last k)) else τ
        have hπ_last : π (Fin.last k) = Fin.last k := by
          rcases hlast with hl | hl <;> simp [π, b, hl, (Fin.castSucc_ne_last i₂).symm]
        have hπ_i₁ : π (Fin.castSucc i₁) = Fin.castSucc i₂ := by
          rcases hlast with hl | hl
          · simp [π, b, hl, hi₁.resolve_left fun hc ↦
              Fin.castSucc_ne_last i₁ (τ.injective (hc.trans hl.symm))]
          · simp [π, b, hl, (Fin.castSucc_ne_last i₂).symm, hi₁.resolve_right fun hc ↦
              Fin.castSucc_ne_last i₁ (τ.injective (hc.trans hl.symm))]
        let τ' : Equiv.Perm (Fin k) := restrictPerm π hπ_last
        have hext : extendPerm τ' = π := extendPerm_restrictPerm π hπ_last
        have hτ'i : τ' i₁ = i₂ := Fin.castSucc_inj.mp
          (by simpa using congrArg (fun p ↦ p (Fin.castSucc i₁)) hext |>.trans hπ_i₁)
        have hleaf_emb : ∀ m : Fin k,
            φ (embedStep h₁ i₁ i₁ ⟨.leaf m, rfl⟩) = embedStep h₂ i₂ i₂ ⟨.leaf (τ' m), rfl⟩ := by
          intro m; by_cases hmi : m = i₁
          · subst hmi; rw [hτ'i]; simpa [embedStep, embedStepRaw, vBr₁, etop] using hφ_br
          · have hτm_not : ¬ (τ m.castSucc = Fin.castSucc i₂ ∨ τ m.castSucc = Fin.last k) := by
              rw [← hchild_iff]; exact fun h ↦ h.elim (fun hc ↦ hmi (Fin.castSucc_inj.mp hc))
                (Fin.castSucc_ne_last m)
            have hπm : π m.castSucc = τ m.castSucc := by
              by_cases hb : b = true
              · simp only [π, hb, ↓reduceIte, Equiv.trans_apply]; exact Equiv.swap_apply_of_ne_of_ne
                  (fun hc ↦ hτm_not (Or.inl hc)) (fun hc ↦ hτm_not (Or.inr hc))
              · simp [π, hb]
            have hcs : Fin.castSucc (τ' m) = τ m.castSucc := by
              simpa [hπm] using congrArg (fun p ↦ p m.castSucc) hext
            have hτ'm_ne : τ' m ≠ i₂ := fun hc ↦ hmi (τ'.injective (hc.trans hτ'i.symm))
            simp [embedStep, embedStepRaw, hmi, hτ'm_ne, hleaf m.castSucc, hcs]
        obtain ⟨φ', hleaf', hrank'⟩ := pullBackStepIso h₁ h₂ i₁ i₁ i₂ i₂ τ' φ hrank hleaf_emb
        obtain ⟨σ', hσ'⟩ := ih h₂ τ' φ' hleaf' hrank'
        refine ⟨fun e ↦ if he : e.val < k - 1 then σ' ⟨e.val, he⟩ else b,
          Prod.ext (by simp [flipHistory, hσ', hτ'i]) ?_⟩
        simpa [flipHistory, hσ', hext, hτ'i] using by ext x; by_cases hb : b = true <;> simp [π, hb]
      · have hij₂ : i₂ ≠ j₂ := fun hc ↦ hij₁ (hij_iff.mpr hc)
        let vL₁ : FV (step h₁ (i₁, j₁)) := ⟨.reticLeft etop, by simp [etop, hij₁]⟩
        let vR₁ : FV (step h₁ (i₁, j₁)) := ⟨.reticRight etop, by simp [etop, hij₁]⟩
        let vM₁ : FV (step h₁ (i₁, j₁)) := ⟨.reticMid etop, by simp [etop, hij₁]⟩
        let vL₂ : FV (step h₂ (i₂, j₂)) := ⟨.reticLeft etop, by simp [etop, hij₂]⟩
        let vR₂ : FV (step h₂ (i₂, j₂)) := ⟨.reticRight etop, by simp [etop, hij₂]⟩
        let vM₂ : FV (step h₂ (i₂, j₂)) := ⟨.reticMid etop, by simp [etop, hij₂]⟩
        have h_top₂ : ∀ w : FV (step h₂ (i₂, j₂)),
            vertexEventRank w = some etop → w = vL₂ ∨ w = vR₂ ∨ w = vM₂ := fun ⟨wr, hwr⟩ hrw ↦ by
          have hq : ∀ {e}, some e = some etop → e = etop := Option.some.inj
          cases wr with
          | root | leaf _ => simp [vertexEventRank] at hrw
          | branchNode _ => obtain rfl := hq (by simpa using hrw); simp [etop, hij₂] at hwr
          | reticLeft _ => obtain rfl := hq (by simpa using hrw); exact Or.inl rfl
          | reticRight _ => obtain rfl := hq (by simpa using hrw); exact Or.inr (.inl rfl)
          | reticMid _ => obtain rfl := hq (by simpa using hrw); exact Or.inr (.inr rfl)
        have hφM : φ vM₁ = vM₂ := by
          have hrk := (step h₂ (i₂, j₂)).rawEdge_rank_lt
            ((iso_rawEdge_iff φ vL₁ vM₁).mpr (by rw [rawEdge_reticMid]; simp [vL₁, etop, hij₁]))
          rcases h_top₂ (φ vL₁) (hrank vL₁) with hL | hL | hL <;>
            rcases h_top₂ (φ vM₁) (hrank vM₁) with hM | hM | hM <;> first
            | exact hM | (rw [hL, hM] at hrk; simp [vL₂, vR₂, vM₂, etop, rawVertexRank] at hrk)
        have hτ_last : τ (Fin.last k) = Fin.last k := by
          have hadj₂ := (iso_rawEdge_iff φ vM₁ ⟨.leaf (Fin.last k), rfl⟩).mpr
            ((step_reticMid_leaf_iff h₁ hij₁ ⟨.leaf (Fin.last k), rfl⟩).mpr rfl)
          rw [hφM, hleaf (Fin.last k)] at hadj₂; exact ForwardHistory.RawVertex.leaf.inj
            (congrArg Subtype.val ((step_reticMid_leaf_iff h₂ hij₂ _).mp hadj₂))
        let τ' : Equiv.Perm (Fin k) := restrictPerm τ hτ_last
        have hext : extendPerm τ' = τ := extendPerm_restrictPerm τ hτ_last
        have hτ_cs : ∀ m : Fin k, τ m.castSucc = Fin.castSucc (τ' m) := fun m ↦ by
          simpa using (congrArg (fun p ↦ p m.castSucc) hext).symm
        have hφ_neM : ∀ v : FV (step h₁ (i₁, j₁)), v ≠ vM₁ → vertexEventRank (φ v) = some etop →
            φ v = vL₂ ∨ φ v = vR₂ := fun v hne hrv ↦ (h_top₂ (φ v) hrv).imp_right fun h ↦
          h.resolve_right fun hM ↦ hne (φ.injective (hM.trans hφM.symm))
        have hφL_cases := hφ_neM vL₁ (by simp [vL₁, vM₁, Subtype.ext_iff]) (hrank vL₁)
        have hφR_cases := hφ_neM vR₁ (by simp [vR₁, vM₁, Subtype.ext_iff]) (hrank vR₁)
        have h_retic : ∀ (b : Bool) (i' j' : Fin k), (if b then j₂ else i₂) = i' →
            (if b then i₂ else j₂) = j' →
            φ vL₁ = (if b then vR₂ else vL₂) → φ vR₁ = (if b then vL₂ else vR₂) →
            ∃ σ : Fin k → Bool, flipHistory (step h₁ (i₁, j₁)) σ = (step h₂ (i₂, j₂), τ) :=
          fun b i' j' hi' hj' hφL hφR ↦ by
          have hτ'i : τ' i₁ = i' := Fin.castSucc_inj.mp (by
            have hadj := (iso_rawEdge_iff φ vL₁ ⟨.leaf i₁.castSucc, rfl⟩).mpr
              ((step_reticLeft_leaf_iff h₁ hij₁ _).mpr rfl)
            rw [hφL, hleaf, hτ_cs] at hadj; cases b <;> subst hi' <;>
              [exact (step_reticLeft_leaf_iff h₂ hij₂ _).mp hadj;
                exact (step_reticRight_leaf_iff h₂ hij₂ _).mp hadj])
          have hτ'j : τ' j₁ = j' := Fin.castSucc_inj.mp (by
            have hadj := (iso_rawEdge_iff φ vR₁ ⟨.leaf j₁.castSucc, rfl⟩).mpr
              ((step_reticRight_leaf_iff h₁ hij₁ _).mpr rfl)
            rw [hφR, hleaf, hτ_cs] at hadj; cases b <;> subst hj' <;>
              [exact (step_reticRight_leaf_iff h₂ hij₂ _).mp hadj;
                exact (step_reticLeft_leaf_iff h₂ hij₂ _).mp hadj])
          have hleaf_emb : ∀ m : Fin k,
              φ (embedStep h₁ i₁ j₁ ⟨.leaf m, rfl⟩) = embedStep h₂ i₂ j₂ ⟨.leaf (τ' m), rfl⟩ := by
            intro m; by_cases hmi : m = i₁
            · subst hmi; rw [hτ'i]; cases b <;> subst hi' <;> simpa [embedStep, embedStepRaw,
                hij₁, hij₂, Ne.symm hij₂, vL₁, vL₂, vR₂, etop] using hφL
            · by_cases hmj : m = j₁
              · subst hmj; rw [hτ'j]; cases b <;> subst hj' <;> simpa [embedStep, embedStepRaw,
                  hij₁, hij₂, Ne.symm hij₂, hmi, vR₁, vL₂, vR₂, etop] using hφR
              · have hτ'mi : τ' m ≠ i' := fun hc ↦ hmi (τ'.injective (hc.trans hτ'i.symm))
                have hτ'mj : τ' m ≠ j' := fun hc ↦ hmj (τ'.injective (hc.trans hτ'j.symm))
                have hτ'm2 : τ' m ≠ i₂ ∧ τ' m ≠ j₂ := by cases b <;> subst hi' <;> subst hj' <;>
                    [exact ⟨hτ'mi, hτ'mj⟩; exact ⟨hτ'mj, hτ'mi⟩]
                simp [embedStep, embedStepRaw, hij₁, hij₂, hmi, hmj, hτ'm2.1, hτ'm2.2, hleaf, hτ_cs]
          obtain ⟨φ', hleaf', hrank'⟩ := pullBackStepIso h₁ h₂ i₁ j₁ i₂ j₂ τ' φ hrank hleaf_emb
          obtain ⟨σ', hσ'⟩ := ih h₂ τ' φ' hleaf' hrank'
          refine ⟨fun e ↦ if he : e.val < k - 1 then σ' ⟨e.val, he⟩ else b, ?_⟩
          cases b <;> subst hi' <;> subst hj' <;> simp [flipHistory, hij₁, hσ', hτ'i, hτ'j, hext]
        have hLR₁_ne : vL₁ ≠ vR₁ := by simp [vL₁, vR₁, Subtype.ext_iff]
        rcases hφL_cases with hφL | hφL
        · exact h_retic false i₂ j₂ rfl rfl hφL
            (hφR_cases.resolve_left fun hc ↦ hLR₁_ne (φ.injective (hφL.trans hc.symm)))
        · exact h_retic true j₂ i₂ rfl rfl hφL
            (hφR_cases.resolve_right fun hc ↦ hLR₁_ne (φ.injective (hφL.trans hc.symm)))
end FlipTheory

/-- Two leaf-labeled forward histories represent the same ranked tree-child network if and only if
they lie in the same `(Fin (n - 1) → Bool)` orientation-flip orbit. -/
theorem rankedNetworkIso_iff_exists_flipAction {n : ℕ}
    (x y : ForwardHistory n × Equiv.Perm (Fin n)) :
    RankedNetworkIso x y ↔ ∃ σ : Fin (n - 1) → Bool, flipAction σ x = y := by
  refine ⟨fun ⟨φ, hleaf, hrank⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ rankedNetworkIso_flipAction σ x⟩
  let τ : Equiv.Perm (Fin n) := x.2.trans y.2.symm; obtain ⟨σ, hσ⟩ :=
    exists_flipHistory_of_iso x.1 y.1 τ φ (fun m ↦ by simpa [τ] using hleaf (x.2 m)) hrank
  rcases y with ⟨hy, πy⟩
  exact ⟨σ, by simp only [flipAction, hσ, Prod.mk.injEq, true_and]; ext c; simp [τ]⟩

private abbrev toRTC {n : ℕ} (x : FH n × Equiv.Perm (Fin n)) : RankedTreeChildNetwork n :=
  Quotient.mk (rankedNetworkSetoid n) x

private theorem card_fiber_rankedTreeChildNetwork {n : ℕ} (p : (FH n × Equiv.Perm (Fin n)) → Prop)
    [DecidablePred p] (R : RankedTreeChildNetwork n) (hp : ∀ y, p y ↔ toRTC y = R) :
    (Finset.univ.filter p).card = 2 ^ (n - 1) := by
  let x := Quotient.out R; have hx : toRTC x = R := Quotient.out_eq R
  have hfilter : Finset.univ.filter p =
      Finset.univ.image (fun σ : Fin (n - 1) → Bool ↦ flipAction σ x) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hp, ← hx]
    change Quotient.mk (rankedNetworkSetoid n) y = Quotient.mk (rankedNetworkSetoid n) x ↔ _
    rw [Quotient.eq (r := rankedNetworkSetoid n)]
    exact ⟨fun hyx ↦ (rankedNetworkIso_iff_exists_flipAction x y).mp hyx.symm,
      fun ⟨σ, hσ⟩ ↦ (hσ ▸ rankedNetworkIso_flipAction σ x).symm⟩
  rw [hfilter, Finset.card_image_of_injective _ (flipAction_injective x), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact cardinality relation for ranked tree-child phylogenetic networks on `n ≥ 2` labeled
leaves (Bienvenu, Lambert, and Steel, *Random Structures & Algorithms* 60(4):653–689, 2022):
`|RTCN_n| · 2 ^ (n - 1) = n! · ((n - 1)!)^2`. -/
theorem card_rankedTreeChildNetwork (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (RankedTreeChildNetwork n) * 2 ^ (n - 1) =
      n.factorial * (n - 1).factorial ^ 2 := by
  classical
  have hfib : Fintype.card (FH n × Equiv.Perm (Fin n)) =
      Fintype.card (RankedTreeChildNetwork n) * 2 ^ (n - 1) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (FH n × Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (RankedTreeChildNetwork n))) (f := toRTC)
      (fun _ _ ↦ Finset.mem_univ _), Finset.sum_congr rfl fun R _ ↦
        card_fiber_rankedTreeChildNetwork _ R fun _ ↦ Iff.rfl, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [← hfib, Fintype.card_prod, ForwardHistory.card_forwardHistory n hn,
    Fintype.card_perm, Fintype.card_fin, mul_comm]

/-- Uniform probability measure on `RankedTreeChildNetwork n.1` for `n : {m : ℕ // 2 ≤ m}`. -/
@[expose] noncomputable def rtcMeasure (n : {m : ℕ // 2 ≤ m}) :
    Measure (RankedTreeChildNetwork n.val) := Measure.uniformOfFinset Finset.univ
/-- Unfolding characterization of `rtcMeasure`. -/
theorem rtcMeasure_def (n : {m : ℕ // 2 ≤ m}) :
    rtcMeasure n = Measure.uniformOfFinset (Finset.univ : Finset (RankedTreeChildNetwork n.val)) :=
  rfl
/-- `rtcMeasure n` is a probability measure for every `n : {m : ℕ // 2 ≤ m}`. -/
instance instIsProbabilityMeasureRtcMeasure (n : {m : ℕ // 2 ≤ m}) :
    IsProbabilityMeasure (rtcMeasure n) where
  measure_univ := by
    have _ := RankedTreeChildNetwork.nonempty_of_two_le n.property
    rw [rtcMeasure_def, Measure.uniformOfFinset_apply]; simp only [Set.mem_univ, Finset.filter_true,
      Finset.card_univ]; exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
/-- Expectation under `rtcMeasure n` as the uniform finite average over `RankedTreeChildNetwork`. -/
theorem integral_rtcMeasure_eq_sum (n : {m : ℕ // 2 ≤ m}) (f : RankedTreeChildNetwork n.val → ℝ) :
    ∫ R, f R ∂(rtcMeasure n) = (∑ R : RankedTreeChildNetwork n.val, f R) /
      (Fintype.card (RankedTreeChildNetwork n.val) : ℝ) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, rtcMeasure_def, Finset.card_univ, ENNReal.toReal_inv,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), ENNReal.toReal_natCast,
    smul_eq_mul, ← div_eq_inv_mul]; exact (Finset.sum_div _ _ _).symm

/-- Lift an orientation-flip-invariant observable `f : ForwardHistory n → α` to
`RankedTreeChildNetwork n`. -/
@[expose] def RankedTreeChildNetwork.liftFlipInvariant {n : ℕ} {α : Type*}
    (f : ForwardHistory n → α)
    (hf : ∀ (h : ForwardHistory n) (σ : Fin (n - 1) → Bool), f (h.flipHistory σ).1 = f h) :
    RankedTreeChildNetwork n → α :=
  Quotient.lift (fun x : ForwardHistory n × Equiv.Perm (Fin n) ↦ f x.1) fun x y hxy ↦ by
    obtain ⟨σ, rfl⟩ := (rankedNetworkIso_iff_exists_flipAction x y).mp hxy; exact (hf x.1 σ).symm
@[simp] theorem RankedTreeChildNetwork.liftFlipInvariant_mk {n : ℕ} {α : Type*}
    (f : ForwardHistory n → α)
    (hf : ∀ (h : ForwardHistory n) (σ : Fin (n - 1) → Bool), f (h.flipHistory σ).1 = f h)
    (x : ForwardHistory n × Equiv.Perm (Fin n)) :
    liftFlipInvariant f hf (Quotient.mk (rankedNetworkSetoid n) x) = f x.1 := rfl

private theorem nsmul_sum_liftFlipInvariant {n : ℕ} {M : Type*} [AddCommMonoid M] (f : FH n → M)
    (hf : ∀ (h : FH n) (σ : Fin (n - 1) → Bool), f (h.flipHistory σ).1 = f h) :
    (2 ^ (n - 1)) • ∑ R : RankedTreeChildNetwork n,
        RankedTreeChildNetwork.liftFlipInvariant f hf R = n.factorial • ∑ h : FH n, f h := by
  classical
  have h_quot : ∑ x : FH n × Equiv.Perm (Fin n), f x.1 = (2 ^ (n - 1)) •
      ∑ R : RankedTreeChildNetwork n, RankedTreeChildNetwork.liftFlipInvariant f hf R := by
    have h_eq : ∀ x : FH n × Equiv.Perm (Fin n),
        f x.1 = RankedTreeChildNetwork.liftFlipInvariant f hf (toRTC x) := fun _ ↦ rfl
    simp_rw [h_eq]; rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun x : FH n × Equiv.Perm (Fin n) ↦ toRTC x) (fun _ _ ↦ Finset.mem_univ _),
      Finset.smul_sum]; refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [Finset.sum_congr rfl fun x hx ↦ by simp only [Finset.mem_filter] at hx; rw [hx.2],
      Finset.sum_const, card_fiber_rankedTreeChildNetwork _ R fun _ ↦ Iff.rfl]
  have h_prod : ∑ x : FH n × Equiv.Perm (Fin n), f x.1 = n.factorial • ∑ h : FH n, f h := by
    rw [Fintype.sum_prod_type, Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only; rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact h_quot.symm.trans h_prod

/-- Bienvenu–Lambert–Steel equidistribution theorem (Bienvenu, Lambert, and Steel, *Random
Structures & Algorithms* 60(4):653–689, 2022): for any orientation-flip-invariant observable `f`,
its pushforward law under `rtcMeasure n` equals that of `f` under `forwardMeasure n`. -/
theorem map_rtcMeasure_liftFlipInvariant {α : Type*} [MeasurableSpace α]
    (n : {m : ℕ // 2 ≤ m}) (f : ForwardHistory n.val → α)
    (hf : ∀ (h : ForwardHistory n.val) (σ : Fin (n.val - 1) → Bool), f (h.flipHistory σ).1 = f h) :
    (rtcMeasure n).map (RankedTreeChildNetwork.liftFlipInvariant f hf) =
      (forwardMeasure n).map f := by
  classical
  ext S hS
  have hm₁ : Measurable (RankedTreeChildNetwork.liftFlipInvariant f hf) := fun _ _ ↦ trivial
  have hm₂ : Measurable f := fun _ _ ↦ trivial
  rw [Measure.map_apply hm₁ hS, Measure.map_apply hm₂ hS, rtcMeasure_def, forwardMeasure_def,
    Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]; simp only [Finset.card_univ]
  have hnat := nsmul_sum_liftFlipInvariant (fun h ↦ if f h ∈ S then (1 : ℕ) else 0)
    fun h σ ↦ by rw [hf h σ]
  have hcnt₁ : (∑ R : RankedTreeChildNetwork n.val, RankedTreeChildNetwork.liftFlipInvariant
        (fun h ↦ if f h ∈ S then (1 : ℕ) else 0) (fun h σ ↦ by rw [hf h σ]) R) =
      (Finset.univ.filter
        fun R ↦ R ∈ RankedTreeChildNetwork.liftFlipInvariant f hf ⁻¹' S).card := by
    rw [Finset.card_filter]; exact Finset.sum_congr rfl fun R _ ↦ Quotient.inductionOn R fun _ ↦ rfl
  have hcnt₂ : (∑ h : FH n.val, if f h ∈ S then (1 : ℕ) else 0) =
      (Finset.univ.filter fun h ↦ h ∈ f ⁻¹' S).card := by rw [Finset.card_filter]; rfl
  rw [hcnt₁, hcnt₂, smul_eq_mul, smul_eq_mul] at hnat
  have _ := RankedTreeChildNetwork.nonempty_of_two_le n.property
  have _ := ForwardHistory.nonempty_of_two_le n.property
  have hcard : Fintype.card (RankedTreeChildNetwork n.val) * 2 ^ (n.val - 1) =
      n.val.factorial * Fintype.card (FH n.val) := by
    rw [ForwardHistory.card_forwardHistory n.val n.property]; exact card_rankedTreeChildNetwork
        n.val n.property
  rw [ENNReal.div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
    (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  exact_mod_cast Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (n.val - 1)) (by
    calc Fintype.card (FH n.val) * (Finset.univ.filter fun R ↦
            R ∈ RankedTreeChildNetwork.liftFlipInvariant f hf ⁻¹' S).card * 2 ^ (n.val - 1)
        = Fintype.card (FH n.val) * (2 ^ (n.val - 1) * (Finset.univ.filter fun R ↦
            R ∈ RankedTreeChildNetwork.liftFlipInvariant f hf ⁻¹' S).card) := by ring
      _ = (n.val.factorial * Fintype.card (FH n.val)) *
            (Finset.univ.filter fun h ↦ h ∈ f ⁻¹' S).card := by rw [hnat]; ring
      _ = Fintype.card (RankedTreeChildNetwork n.val) *
            (Finset.univ.filter fun h ↦ h ∈ f ⁻¹' S).card * 2 ^ (n.val - 1) := by
                rw [← hcard]; ring)

/-- Post-composed Bienvenu–Lambert–Steel equidistribution identity for
`g ∘ liftFlipInvariant f hf`. -/
theorem map_rtcMeasure_comp_liftFlipInvariant {α β : Type*} [MeasurableSpace β]
    (n : {m : ℕ // 2 ≤ m}) (f : ForwardHistory n.val → α)
    (hf : ∀ (h : ForwardHistory n.val) (σ : Fin (n.val - 1) → Bool), f (h.flipHistory σ).1 = f h)
    (g : α → β) : (rtcMeasure n).map (g ∘ RankedTreeChildNetwork.liftFlipInvariant f hf) =
      (forwardMeasure n).map (g ∘ f) := by
  have hcomp : g ∘ RankedTreeChildNetwork.liftFlipInvariant f hf =
      RankedTreeChildNetwork.liftFlipInvariant (g ∘ f) (fun h σ ↦ congrArg g (hf h σ)) :=
    funext fun R ↦ Quotient.inductionOn R fun _ ↦ rfl
  rw [hcomp]; exact map_rtcMeasure_liftFlipInvariant n (g ∘ f) (fun h σ ↦ congrArg g (hf h σ))

/-- Bienvenu–Lambert–Steel expectation identity for `g ∘ liftFlipInvariant f hf`. -/
theorem integral_rtcMeasure_liftFlipInvariant {α : Type*} (n : {m : ℕ // 2 ≤ m})
    (f : ForwardHistory n.val → α)
    (hf : ∀ (h : ForwardHistory n.val) (σ : Fin (n.val - 1) → Bool), f (h.flipHistory σ).1 = f h)
    (g : α → ℝ) : ∫ R, g (RankedTreeChildNetwork.liftFlipInvariant f hf R) ∂(rtcMeasure n) =
      ∫ h, g (f h) ∂(forwardMeasure n) := by
  have hm₁ : Measurable (g ∘ RankedTreeChildNetwork.liftFlipInvariant f hf) := fun _ _ ↦ trivial
  have hm₂ : Measurable (g ∘ f) := fun _ _ ↦ trivial
  have h₁ : ∫ R, g (RankedTreeChildNetwork.liftFlipInvariant f hf R) ∂(rtcMeasure n) =
      ∫ x, x ∂((rtcMeasure n).map (g ∘ RankedTreeChildNetwork.liftFlipInvariant f hf)) :=
    (integral_map hm₁.aemeasurable aestronglyMeasurable_id).symm
  have h₂ : ∫ h, g (f h) ∂(forwardMeasure n) = ∫ x, x ∂((forwardMeasure n).map (g ∘ f)) :=
    (integral_map hm₂.aemeasurable aestronglyMeasurable_id).symm
  rw [h₁, h₂, map_rtcMeasure_comp_liftFlipInvariant n f hf g]

/-! ### 3. General Fringe Patterns, Digraph Occurrences, and Asymptotic Limit Conjecture -/
/-- Asymptotic limit-law regime for general fringe pattern counts in uniform ranked tree-child
networks (Fuchs, Liu, and Yu, *Random Structures & Algorithms* 64(2):305–325, 2024). -/
inductive FringeLimitRegime : Type | degenerate | poisson | normal deriving DecidableEq, Repr
/-- `Fintype` instance on `FringeLimitRegime`. -/
instance instFintypeFringeLimitRegime : Fintype FringeLimitRegime where
  elems := {.degenerate, .poisson, .normal}; complete x := by cases x <;> simp

/-- Recursive family of general fringe patterns indexed by their number `k` of open external
lineages, generated from a single lineage by branching, connected reticulation, and disjoint
reticulation steps (Fuchs, Liu, and Yu, *Random Structures & Algorithms* 64(2):305–325, 2024). -/
inductive FringePattern : ℕ → Type
  | singleLineage : FringePattern 1
  | branch {k : ℕ} (P : FringePattern k) (slot : Fin k) : FringePattern (k + 1)
  | reticConn {k : ℕ} (P : FringePattern k) (slot1 slot2 : Fin k) (hne : slot1 ≠ slot2) :
      FringePattern (k + 1)
  | reticDisj {k1 k2 : ℕ} (P1 : FringePattern k1) (P2 : FringePattern k2)
      (slot1 : Fin k1) (slot2 : Fin k2) : FringePattern (k1 + k2 + 1)

/-- Event height (total number of branching and reticulation steps) of a fringe pattern. -/
@[expose] def FringePattern.height : {k : ℕ} → FringePattern k → ℕ
  | _, .singleLineage => 0 | _, .branch P _ | _, .reticConn P _ _ _ => P.height + 1
  | _, .reticDisj P1 P2 _ _ => P1.height + P2.height + 1
@[simp] theorem FringePattern.height_singleLineage : FringePattern.singleLineage.height = 0 := rfl
@[simp] theorem FringePattern.height_branch {k : ℕ} (P : FringePattern k) (s : Fin k) :
    (P.branch s).height = P.height + 1 := rfl
@[simp] theorem FringePattern.height_reticConn {k : ℕ} (P : FringePattern k) (s1 s2 : Fin k)
    (hne : s1 ≠ s2) : (P.reticConn s1 s2 hne).height = P.height + 1 := rfl
@[simp] theorem FringePattern.height_reticDisj {k1 k2 : ℕ} (P1 : FringePattern k1)
    (P2 : FringePattern k2) (s1 : Fin k1) (s2 : Fin k2) :
    (P1.reticDisj P2 s1 s2).height = P1.height + P2.height + 1 := rfl

/-- Predicted asymptotic limit-law regime of `F : FringePattern k` in uniform ranked tree-child
networks (Fuchs, Liu, and Yu, *Random Structures & Algorithms* 64(2):305–325, 2024, Conjecture 1).
-/
@[expose] def FringePattern.predictedRegime : {k : ℕ} → FringePattern k → FringeLimitRegime
  | _, .singleLineage => .normal
  | _, .branch P _ | _, .reticConn P _ _ _ =>
    match P.predictedRegime with | .normal => .poisson | _ => .degenerate
  | _, .reticDisj P1 P2 _ _ => match P1.predictedRegime, P2.predictedRegime with
    | .normal, .normal => .normal | .normal, .poisson | .poisson, .normal => .poisson
    | _, _ => .degenerate
@[simp] theorem FringePattern.predictedRegime_singleLineage :
    FringePattern.singleLineage.predictedRegime = .normal := rfl
@[simp] theorem FringePattern.predictedRegime_branch {k : ℕ} (P : FringePattern k) (s : Fin k) :
    (P.branch s).predictedRegime =
      match P.predictedRegime with | .normal => .poisson | _ => .degenerate := rfl
@[simp] theorem FringePattern.predictedRegime_reticConn {k : ℕ} (P : FringePattern k)
    (s1 s2 : Fin k) (hne : s1 ≠ s2) : (P.reticConn s1 s2 hne).predictedRegime =
      match P.predictedRegime with | .normal => .poisson | _ => .degenerate := rfl
@[simp] theorem FringePattern.predictedRegime_reticDisj {k1 k2 : ℕ} (P1 : FringePattern k1)
    (P2 : FringePattern k2) (s1 : Fin k1) (s2 : Fin k2) : (P1.reticDisj P2 s1 s2).predictedRegime =
      match P1.predictedRegime, P2.predictedRegime with
      | .normal, .normal => .normal | .normal, .poisson | .poisson, .normal => .poisson
      | _, _ => .degenerate := rfl

/-- The three internal vertices introduced by a reticulation step in a fringe pattern: the two
parent tree vertices `left` and `right`, and the hybrid reticulation vertex `mid`. -/
inductive ReticTriple : Type | left | right | mid deriving DecidableEq, Repr
/-- `Fintype` instance on `ReticTriple`. -/
instance instFintypeReticTriple : Fintype ReticTriple where
  elems := {.left, .right, .mid}; complete x := by cases x <;> simp

/-- Type of internal vertices of a general fringe pattern `F : FringePattern k`. -/
@[expose] def FringePattern.InternalVertex : {k : ℕ} → FringePattern k → Type
  | _, .singleLineage => Empty | _, .branch P _ => P.InternalVertex ⊕ Unit
  | _, .reticConn P _ _ _ => P.InternalVertex ⊕ ReticTriple
  | _, .reticDisj P1 P2 _ _ => (P1.InternalVertex ⊕ P2.InternalVertex) ⊕ ReticTriple
/-- `Fintype` instance on `F.InternalVertex`. -/
instance FringePattern.instFintypeInternalVertex :
    {k : ℕ} → (F : FringePattern k) → Fintype F.InternalVertex
  | _, .singleLineage => inferInstanceAs (Fintype Empty)
  | _, .branch P _ => let _ := P.instFintypeInternalVertex; inferInstanceAs (Fintype (_ ⊕ Unit))
  | _, .reticConn P _ _ _ =>
    let _ := P.instFintypeInternalVertex; inferInstanceAs (Fintype (_ ⊕ ReticTriple))
  | _, .reticDisj P1 P2 _ _ => let _ := P1.instFintypeInternalVertex
    let _ := P2.instFintypeInternalVertex; inferInstanceAs (Fintype ((_ ⊕ _) ⊕ ReticTriple))
/-- `DecidableEq` instance on `F.InternalVertex`. -/
instance FringePattern.instDecidableEqInternalVertex :
    {k : ℕ} → (F : FringePattern k) → DecidableEq F.InternalVertex
  | _, .singleLineage => inferInstanceAs (DecidableEq Empty)
  | _, .branch P _ =>
    let _ := P.instDecidableEqInternalVertex; inferInstanceAs (DecidableEq (_ ⊕ Unit))
  | _, .reticConn P _ _ _ =>
    let _ := P.instDecidableEqInternalVertex; inferInstanceAs (DecidableEq (_ ⊕ ReticTriple))
  | _, .reticDisj P1 P2 _ _ => let _ := P1.instDecidableEqInternalVertex
    let _ := P2.instDecidableEqInternalVertex; inferInstanceAs (DecidableEq ((_ ⊕ _) ⊕ ReticTriple))
/-- Boolean flag distinguishing reticulation (`true`) from tree (`false`) internal vertices. -/
@[expose] def FringePattern.isReticInternal :
    {k : ℕ} → (F : FringePattern k) → F.InternalVertex → Bool
  | _, .singleLineage => fun u ↦ nomatch u
  | _, .branch P _ => fun | .inl u => P.isReticInternal u | .inr () => false
  | _, .reticConn P _ _ _ =>
    fun | .inl u => P.isReticInternal u | .inr .mid => true | .inr _ => false
  | _, .reticDisj P1 P2 _ _ => fun
    | .inl (.inl u) => P1.isReticInternal u | .inl (.inr u) => P2.isReticInternal u
    | .inr .mid => true | .inr _ => false
/-- Optional internal parent vertex of the `i`-th open external lineage of `F : FringePattern k`. -/
@[expose] def FringePattern.lineageSource :
    {k : ℕ} → (F : FringePattern k) → Fin k → Option F.InternalVertex
  | _, .singleLineage => fun _ ↦ none
  | _, .branch P s => Fin.lastCases (some (.inr ())) fun m ↦
      if m = s then some (.inr ()) else (P.lineageSource m).map .inl
  | _, .reticConn P s1 s2 _ => Fin.lastCases (some (.inr .mid)) fun m ↦ if m = s1 then
      some (.inr .left) else if m = s2 then some (.inr .right) else (P.lineageSource m).map .inl
  | _, .reticDisj P1 P2 s1 s2 => Fin.lastCases (some (.inr .mid)) fun m ↦
      match finSumFinEquiv.symm m with
      | .inl m1 => if m1 = s1 then some (.inr .left) else (P1.lineageSource m1).map (.inl ∘ .inl)
      | .inr m2 => if m2 = s2 then some (.inr .right) else (P2.lineageSource m2).map (.inl ∘ .inr)
/-- Directed adjacency relation between internal vertices of `F : FringePattern k`. -/
@[expose] def FringePattern.internalAdj :
    {k : ℕ} → (F : FringePattern k) → F.InternalVertex → F.InternalVertex → Prop
  | _, .singleLineage => fun u _ ↦ nomatch u
  | _, .branch P s => fun x y ↦ match x, y with
    | .inl u, .inl w => P.internalAdj u w | .inl u, .inr () => P.lineageSource s = some u
    | .inr (), _ => False
  | _, .reticConn P s1 s2 _ => fun x y ↦ match x, y with
    | .inl u, .inl w => P.internalAdj u w | .inl u, .inr .left => P.lineageSource s1 = some u
    | .inl u, .inr .right => P.lineageSource s2 = some u
    | .inr .left, .inr .mid | .inr .right, .inr .mid => True | _, _ => False
  | _, .reticDisj P1 P2 s1 s2 => fun x y ↦ match x, y with
    | .inl (.inl u), .inl (.inl w) => P1.internalAdj u w
    | .inl (.inl u), .inr .left => P1.lineageSource s1 = some u
    | .inl (.inr u), .inl (.inr w) => P2.internalAdj u w
    | .inl (.inr u), .inr .right => P2.lineageSource s2 = some u
    | .inr .left, .inr .mid | .inr .right, .inr .mid => True | _, _ => False
/-- Decidability of `FringePattern.internalAdj`. -/
instance FringePattern.instDecidableRelInternalAdj :
    {k : ℕ} → (F : FringePattern k) → DecidableRel F.internalAdj
  | _, .singleLineage => fun u _ ↦ nomatch u
  | _, .branch P s => fun x y ↦ match x, y with
    | .inl u, .inl w => P.instDecidableRelInternalAdj u w
    | .inl u, .inr () => let _ := P.instDecidableEqInternalVertex
      inferInstanceAs (Decidable (P.lineageSource s = some u))
    | .inr (), _ => isFalse not_false
  | _, .reticConn P s1 s2 _ => fun x y ↦ let _ := P.instDecidableEqInternalVertex; match x, y with
    | .inl u, .inl w => P.instDecidableRelInternalAdj u w
    | .inl u, .inr .left => inferInstanceAs (Decidable (P.lineageSource s1 = some u))
    | .inl u, .inr .right => inferInstanceAs (Decidable (P.lineageSource s2 = some u))
    | .inr .left, .inr .mid | .inr .right, .inr .mid => isTrue trivial
    | .inl _, .inr .mid | .inr .left, .inl _ | .inr .left, .inr .left | .inr .left, .inr .right
    | .inr .right, .inl _ | .inr .right, .inr .left | .inr .right, .inr .right | .inr .mid, _ =>
      isFalse not_false
  | _, .reticDisj P1 P2 s1 s2 => fun x y ↦
    let _ := P1.instDecidableEqInternalVertex; let _ := P2.instDecidableEqInternalVertex
    match x, y with
    | .inl (.inl u), .inl (.inl w) => P1.instDecidableRelInternalAdj u w
    | .inl (.inl u), .inr .left => inferInstanceAs (Decidable (P1.lineageSource s1 = some u))
    | .inl (.inr u), .inl (.inr w) => P2.instDecidableRelInternalAdj u w
    | .inl (.inr u), .inr .right => inferInstanceAs (Decidable (P2.lineageSource s2 = some u))
    | .inr .left, .inr .mid | .inr .right, .inr .mid => isTrue trivial
    | .inl (.inl _), .inl (.inr _) | .inl (.inr _), .inl (.inl _) | .inl (.inl _), .inr .right
    | .inl (.inr _), .inr .left | .inl (.inl _), .inr .mid | .inl (.inr _), .inr .mid
    | .inr .left, .inl _ | .inr .left, .inr .left | .inr .left, .inr .right | .inr .right, .inl _
    | .inr .right, .inr .left | .inr .right, .inr .right | .inr .mid, _ => isFalse not_false
/-- Total vertex type of `F : FringePattern k`: internal vertices plus open lineages `Fin k`. -/
abbrev FringePattern.Vertex {k : ℕ} (F : FringePattern k) : Type := F.InternalVertex ⊕ Fin k
/-- Directed graph realization of a fringe pattern `F : FringePattern k` on `F.Vertex`. -/
@[expose] def FringePattern.digraph {k : ℕ} (F : FringePattern k) : Digraph F.Vertex where
  Adj x y := match x, y with
    | .inl u, .inl w => F.internalAdj u w | .inl u, .inr i => F.lineageSource i = some u
    | .inr _, _ => False
/-- Decidability of directed adjacency in `F.digraph`. -/
instance FringePattern.instDecidableRelDigraphAdj {k : ℕ} (F : FringePattern k) :
    DecidableRel F.digraph.Adj
  | .inl u, .inl w => F.instDecidableRelInternalAdj u w
  | .inl u, .inr i => inferInstanceAs (Decidable (F.lineageSource i = some u))
  | .inr _, _ => isFalse not_false

/-- Every fringe pattern `F : FringePattern k` has at least one open external lineage (`1 ≤ k`). -/
theorem FringePattern.one_le_numLineages {k : ℕ} (F : FringePattern k) : 1 ≤ k := by
  cases F <;> omega
private theorem pos_height_of_ne {k : ℕ} (P : FringePattern k) {a b : Fin k} (hab : a ≠ b) :
    1 ≤ P.height := by
  cases P with | singleLineage => exact absurd (Subsingleton.elim a b) hab | _ => simp
/-- Every open external lineage `i : Fin k` of a fringe pattern `F` of positive height
(`1 ≤ F.height`) has an internal parent source vertex (`(F.lineageSource i).isSome = true`). -/
theorem FringePattern.lineageSource_isSome_of_pos_height {k : ℕ} (F : FringePattern k)
    (hF : 1 ≤ F.height) (i : Fin k) : (F.lineageSource i).isSome = true := by
  induction F with
  | singleLineage => simp at hF
  | branch P _ ih =>
    refine Fin.lastCases (by simp [lineageSource]; rfl) (fun m ↦ ?_) i
    simp only [lineageSource, Fin.lastCases_castSucc]
    split_ifs with hm <;> [rfl; exact Option.isSome_map.trans (ih (pos_height_of_ne P hm) m)]
  | reticConn P _ _ hne ih =>
    refine Fin.lastCases (by simp [lineageSource]; rfl) (fun m ↦ ?_) i
    simp only [lineageSource, Fin.lastCases_castSucc]
    split_ifs <;> [rfl; rfl; exact Option.isSome_map.trans (ih (pos_height_of_ne P hne) m)]
  | reticDisj P1 P2 _ _ ih1 ih2 =>
    refine Fin.lastCases (by simp [lineageSource]; rfl) (fun m ↦ ?_) i
    simp only [lineageSource, Fin.lastCases_castSucc]; cases finSumFinEquiv.symm m with
    | inl m1 => dsimp only; split_ifs with h1 <;>
        [rfl; exact Option.isSome_map.trans (ih1 (pos_height_of_ne P1 h1) m1)]
    | inr m2 => dsimp only; split_ifs with h2 <;>
        [rfl; exact Option.isSome_map.trans (ih2 (pos_height_of_ne P2 h2) m2)]

namespace PhylogeneticNetwork

/-- A vertex subset `S : Finset V` of `N` is an occurrence of `F` if an injection `φ : F.Vertex → V`
with image `S` preserves internal vertex types, leaves, and directed arcs. -/
@[expose] def IsFringeOccurrence {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (N : PhylogeneticNetwork V n) (F : FringePattern k) (S : Finset V) : Prop :=
  ∃ φ : F.Vertex → V, Function.Injective φ ∧ Finset.univ.image φ = S ∧
    (∀ u : F.InternalVertex,
      if F.isReticInternal u then N.IsReticNode (φ (.inl u)) else N.IsTreeNode (φ (.inl u))) ∧
    (∀ i : Fin k, N.IsLeaf (φ (.inr i))) ∧
    ∀ u w : F.Vertex, F.digraph.Adj u w → N.digraph.Adj (φ u) (φ w)
/-- Unfolding characterization of `PhylogeneticNetwork.IsFringeOccurrence`. -/
theorem isFringeOccurrence_def {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (N : PhylogeneticNetwork V n) (F : FringePattern k) (S : Finset V) :
    N.IsFringeOccurrence F S = (∃ φ : F.Vertex → V, Function.Injective φ ∧
      Finset.univ.image φ = S ∧ (∀ u : F.InternalVertex, if F.isReticInternal u then
        N.IsReticNode (φ (.inl u)) else N.IsTreeNode (φ (.inl u))) ∧
      (∀ i : Fin k, N.IsLeaf (φ (.inr i))) ∧
      ∀ u w, F.digraph.Adj u w → N.digraph.Adj (φ u) (φ w)) := rfl
@[simp, grind =] theorem isFringeOccurrence_iff {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (N : PhylogeneticNetwork V n) (F : FringePattern k) (S : Finset V) :
    N.IsFringeOccurrence F S ↔ ∃ φ : F.Vertex → V, Function.Injective φ ∧
      Finset.univ.image φ = S ∧ (∀ u : F.InternalVertex, if F.isReticInternal u then
        N.IsReticNode (φ (.inl u)) else N.IsTreeNode (φ (.inl u))) ∧
      (∀ i : Fin k, N.IsLeaf (φ (.inr i))) ∧
      ∀ u w, F.digraph.Adj u w → N.digraph.Adj (φ u) (φ w) := Iff.rfl
/-- Decidability of `PhylogeneticNetwork.IsFringeOccurrence`. -/
noncomputable instance instDecidablePredIsFringeOccurrence {V : Type*} [Fintype V] [DecidableEq V]
    {n k : ℕ} (N : PhylogeneticNetwork V n) (F : FringePattern k) :
    DecidablePred (N.IsFringeOccurrence F) := fun S ↦ by rw [isFringeOccurrence_iff]; infer_instance
/-- Total number of vertex-subset occurrences of `F : FringePattern k` in `N`. -/
@[expose] noncomputable def fringeOccurrenceCount {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (N : PhylogeneticNetwork V n) (F : FringePattern k) : ℕ :=
  (Finset.univ.filter (N.IsFringeOccurrence F)).card
/-- Unfolding characterization of `PhylogeneticNetwork.fringeOccurrenceCount`. -/
theorem fringeOccurrenceCount_def {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    (N : PhylogeneticNetwork V n) (F : FringePattern k) :
    N.fringeOccurrenceCount F = (Finset.univ.filter (N.IsFringeOccurrence F)).card := rfl
private theorem isFringeOccurrence_map_of_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {n₁ n₂ k : ℕ} {N₁ : PhylogeneticNetwork V₁ n₁}
    {N₂ : PhylogeneticNetwork V₂ n₂} (F : FringePattern k) (ψ : N₁.digraph.Iso N₂.digraph)
    {S : Finset V₁} (hS : N₁.IsFringeOccurrence F S) :
    N₂.IsFringeOccurrence F (S.map ψ.toEquiv.toEmbedding) := by
  obtain ⟨φ, hinj, himg, hint, hleaf, hadj⟩ := hS
  refine ⟨ψ ∘ φ, ψ.injective.comp hinj, by
      rw [← himg, Finset.map_eq_image, Finset.image_image]; rfl, fun u ↦ ?_,
    fun i ↦ (isLeaf_map_iso ψ (φ (.inr i))).mpr (hleaf i),
    fun u w huw ↦ ψ.map_rel_iff.mpr (hadj u w huw)⟩
  cases hr : F.isReticInternal u
  · simpa [hr] using (isTreeNode_map_iso ψ (φ (.inl u))).mpr (by simpa [hr] using hint u)
  · simpa [hr] using (isReticNode_map_iso ψ (φ (.inl u))).mpr (by simpa [hr] using hint u)
/-- Digraph-isomorphic phylogenetic networks have identical fringe pattern occurrence counts. -/
theorem fringeOccurrenceCount_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {n₁ n₂ k : ℕ} {N₁ : PhylogeneticNetwork V₁ n₁}
    {N₂ : PhylogeneticNetwork V₂ n₂} (F : FringePattern k) (ψ : N₁.digraph.Iso N₂.digraph) :
    N₁.fringeOccurrenceCount F = N₂.fringeOccurrenceCount F := by
  refine Finset.card_bij (fun S _ ↦ S.map ψ.toEquiv.toEmbedding)
    (fun S hS ↦ by simpa using isFringeOccurrence_map_of_iso F ψ (by simpa using hS))
    (fun _ _ _ _ hEq ↦ Finset.map_injective ψ.toEquiv.toEmbedding hEq) (fun T hT ↦ ?_)
  exact ⟨T.map ψ.symm.toEquiv.toEmbedding,
    by simpa using isFringeOccurrence_map_of_iso F ψ.symm (by simpa using hT),
    by ext x; simp only [Finset.mem_map_equiv]; change ψ (ψ.symm x) ∈ T ↔ x ∈ T; simp⟩
end PhylogeneticNetwork

/-- Occurrence count of `F : FringePattern k` in `R : RankedTreeChildNetwork n`. -/
@[expose] noncomputable def RankedTreeChildNetwork.fringeOccurrenceCount {n k : ℕ}
    (F : FringePattern k) : RankedTreeChildNetwork n → ℕ :=
  RankedTreeChildNetwork.liftFlipInvariant
    (fun h : ForwardHistory n ↦ h.toPhylogeneticNetwork.fringeOccurrenceCount F) fun h σ ↦ by
      obtain ⟨φ, _, _⟩ := rankedNetworkIso_flipAction σ (h, Equiv.refl (Fin n))
      exact (PhylogeneticNetwork.fringeOccurrenceCount_congr_iso F φ).symm
@[simp] theorem RankedTreeChildNetwork.fringeOccurrenceCount_mk {n k : ℕ} (F : FringePattern k)
    (x : ForwardHistory n × Equiv.Perm (Fin n)) :
    RankedTreeChildNetwork.fringeOccurrenceCount F (Quotient.mk (rankedNetworkSetoid n) x) =
      x.1.toPhylogeneticNetwork.fringeOccurrenceCount F := by simp [fringeOccurrenceCount]
/-- Expectation identity for any real function of `fringeOccurrenceCount F`. -/
theorem integral_rtcMeasure_fringeOccurrenceCount (n : {m : ℕ // 2 ≤ m}) {k : ℕ}
    (F : FringePattern k) (g : ℕ → ℝ) : ∫ R, g (R.fringeOccurrenceCount F) ∂(rtcMeasure n) =
      ∫ h, g (h.toPhylogeneticNetwork.fringeOccurrenceCount F) ∂(forwardMeasure n) :=
  integral_rtcMeasure_liftFlipInvariant n _ _ g
/-- Law identity for `fringeOccurrenceCount F` between `rtcMeasure n` and `forwardMeasure n`. -/
theorem map_rtcMeasure_fringeOccurrenceCount (n : {m : ℕ // 2 ≤ m}) {k : ℕ} (F : FringePattern k) :
    (rtcMeasure n).map (RankedTreeChildNetwork.fringeOccurrenceCount F) =
      (forwardMeasure n).map (fun h ↦ h.toPhylogeneticNetwork.fringeOccurrenceCount F) :=
  map_rtcMeasure_liftFlipInvariant n _ _
/-- Post-composed law identity for `g ∘ fringeOccurrenceCount F`. -/
theorem map_rtcMeasure_comp_fringeOccurrenceCount {β : Type*} [MeasurableSpace β]
    (n : {m : ℕ // 2 ≤ m}) {k : ℕ} (F : FringePattern k) (g : ℕ → β) :
    (rtcMeasure n).map (g ∘ RankedTreeChildNetwork.fringeOccurrenceCount F) =
      (forwardMeasure n).map (fun h ↦ g (h.toPhylogeneticNetwork.fringeOccurrenceCount F)) :=
  map_rtcMeasure_comp_liftFlipInvariant n _ _ g

/-- Asymptotic limit-law trichotomy conjecture for general fringe pattern occurrence counts in
uniform ranked tree-child phylogenetic networks (Fuchs, Liu, and Yu, *Random Structures &
Algorithms* 64(2):305–325, 2024, Conjecture 1). -/
@[expose] def FringePatternLimitConjecture : Prop :=
  ∀ {k : ℕ} (F : FringePattern k), 1 ≤ F.height →
    let X : (n : {m : ℕ // 2 ≤ m}) → RankedTreeChildNetwork n.val → ℝ :=
      fun _ R ↦ (R.fringeOccurrenceCount F : ℝ)
    match F.predictedRegime with
    | .degenerate => Tendsto (fun n ↦ ∫ R, |X n R| ∂(rtcMeasure n)) atTop (𝓝 0)
    | .poisson => ∃ lam : ℝ≥0, 0 < lam ∧ TendstoInDistribution
        (fun n : {m : ℕ // 2 ≤ m} ↦ RankedTreeChildNetwork.fringeOccurrenceCount (n := n.val) F)
        atTop id rtcMeasure (ProbabilityTheory.poissonMeasure lam)
    | .normal => ∃ μ σ : ℝ, 0 < μ ∧ 0 < σ ∧ TendstoInDistribution
        (fun n ↦ fun R ↦ (X n R - μ * (n.val : ℝ)) / (σ * Real.sqrt (n.val : ℝ)))
        atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1)
/-- Unfolding characterization of `FringePatternLimitConjecture`. -/
theorem fringePatternLimitConjecture_def : FringePatternLimitConjecture =
    (∀ {k : ℕ} (F : FringePattern k), 1 ≤ F.height →
      let X : (n : {m : ℕ // 2 ≤ m}) → RankedTreeChildNetwork n.val → ℝ :=
        fun _ R ↦ (R.fringeOccurrenceCount F : ℝ)
      match F.predictedRegime with
      | .degenerate => Tendsto (fun n ↦ ∫ R, |X n R| ∂(rtcMeasure n)) atTop (𝓝 0)
      | .poisson => ∃ lam : ℝ≥0, 0 < lam ∧ TendstoInDistribution
          (fun n : {m : ℕ // 2 ≤ m} ↦
            RankedTreeChildNetwork.fringeOccurrenceCount (n := n.val) F)
          atTop id rtcMeasure (ProbabilityTheory.poissonMeasure lam)
      | .normal => ∃ μ σ : ℝ, 0 < μ ∧ 0 < σ ∧ TendstoInDistribution
          (fun n ↦ fun R ↦ (X n R - μ * (n.val : ℝ)) / (σ * Real.sqrt (n.val : ℝ)))
          atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1)) := rfl
@[simp, grind =] theorem fringePatternLimitConjecture_iff : FringePatternLimitConjecture ↔
    ∀ {k : ℕ} (F : FringePattern k), 1 ≤ F.height →
      let X : (n : {m : ℕ // 2 ≤ m}) → RankedTreeChildNetwork n.val → ℝ :=
        fun _ R ↦ (R.fringeOccurrenceCount F : ℝ)
      match F.predictedRegime with
      | .degenerate => Tendsto (fun n ↦ ∫ R, |X n R| ∂(rtcMeasure n)) atTop (𝓝 0)
      | .poisson => ∃ lam : ℝ≥0, 0 < lam ∧ TendstoInDistribution
          (fun n : {m : ℕ // 2 ≤ m} ↦
            RankedTreeChildNetwork.fringeOccurrenceCount (n := n.val) F)
          atTop id rtcMeasure (ProbabilityTheory.poissonMeasure lam)
      | .normal => ∃ μ σ : ℝ, 0 < μ ∧ 0 < σ ∧ TendstoInDistribution
          (fun n ↦ fun R ↦ (X n R - μ * (n.val : ℝ)) / (σ * Real.sqrt (n.val : ℝ)))
          atTop id rtcMeasure (ProbabilityTheory.gaussianReal 0 1) := Iff.rfl

end PhylogeneticTree
