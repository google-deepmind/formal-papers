module

public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.TreeTensorNetwork.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tree Tensor Network Unified Node Cores, Balanced Norm Scaling, and Partition Sums

Unified vertex-indexed core API, positivity and scalar rescaling, balanced unit-norm scaling,
partition-sum contraction, and parameter storage bounds on the canonical
`TreeTensorNetwork.TreeTensor` carrier over a finite simple tree `T : SimpleGraph V` with external
vertices `ext : Finset V`, physical mode sizes `n : ext → ℕ`, and edge bond ranks
`rank : T.edgeSet → ℕ`.

## Main declarations

- **Incidence-neighbor bridges (`TreeTensorNetwork`)**: `TreeTensorNetwork.incidentEdge`,
  `TreeTensorNetwork.otherVertex`, `TreeTensorNetwork.incidenceEquivNeighbor`,
  `TreeTensorNetwork.incidentEdge_otherVertex`, `TreeTensorNetwork.otherVertex_incidentEdge`.
- **Unified node physical spaces & core views (`TreeTensorNetwork`)**:
  `TreeTensorNetwork.NodePhys`, `TreeTensorNetwork.nodePhysEquivOfMem`,
  `TreeTensorNetwork.nodePhysEquivOfNotMem`, `TreeTensorNetwork.restrictNodePhys`,
  `TreeTensorNetwork.extPiEquivNodePhysPi`, `TreeTensorNetwork.TreeTensor.core`,
  `TreeTensorNetwork.TreeTensor.ofCore`, `TreeTensorNetwork.TreeTensor.core_ext`,
  `TreeTensorNetwork.TreeTensor.ofExtInt`, `TreeTensorNetwork.TreeTensor.extSlice`,
  `TreeTensorNetwork.TreeTensor.intSlice`, `TreeTensorNetwork.TreeTensor.nodeCoreEval`,
  `TreeTensorNetwork.TreeTensor.nodeFactor`,
  `TreeTensorNetwork.TreeTensor.eval_eq_sum_prod_nodeFactor`,
  `TreeTensorNetwork.TreeTensor.eval_eq_sum_prod_ext_int`.
- **Positivity, node/global scaling & balanced unit-norm scaling (`TreeTensorNetwork`)**:
  `TreeTensorNetwork.TreeTensor.eval_nonneg`, `TreeTensorNetwork.TreeTensor.eval_pos`,
  `TreeTensorNetwork.TreeTensor.smulNode`, `TreeTensorNetwork.TreeTensor.eval_smulNode`,
  `TreeTensorNetwork.TreeTensor.smulAll`, `TreeTensorNetwork.TreeTensor.eval_smulAll`,
  `TreeTensorNetwork.NodeAxis`, `TreeTensorNetwork.TreeTensor.coreTensor`,
  `TreeTensorNetwork.TreeTensor.exists_balanced_unit_norm_scaling`.
- **Partition sums & storage bounds (`TreeTensorNetwork`)**:
  `TreeTensorNetwork.TreeTensor.summedBondCore`, `TreeTensorNetwork.bondContract`,
  `TreeTensorNetwork.TreeTensor.sum_eval_eq_bondContract`,
  `TreeTensorNetwork.bondContract_eq_eval_empty`, `TreeTensorNetwork.storageCount`,
  `TreeTensorNetwork.storageCount_le_split`, `TreeTensorNetwork.storageCount_le`.

## References

* Xun Tang, Haoxuan Chen, Lexing Ying, *Variational inference and density estimation with
  non-negative tensor of hierarchical tucker format*, arXiv:2606.23949 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace TreeTensorNetwork

/-! ### 1. Incidence-to-Neighbor Bridges -/

section IncidenceBridges
variable {V : Type*} {T : SimpleGraph V}

/-- Edge in `T.edgeSet` determined by a vertex `q` and a neighbor `v : T.neighborSet q`. -/
def incidentEdge (q : V) (v : T.neighborSet q) : T.edgeSet := ⟨s(q, v.val), v.property⟩

theorem incidentEdge_def (q : V) (v : T.neighborSet q) :
    incidentEdge q v = ⟨s(q, v.val), v.property⟩ := rfl

@[simp, grind =] theorem incidentEdge_val (q : V) (v : T.neighborSet q) :
    (incidentEdge q v).val = s(q, v.val) := rfl

/-- Neighbor endpoint opposite `q` on an incident edge `e : T.incidenceSet q`. -/
def otherVertex [DecidableEq V] (q : V) (e : T.incidenceSet q) : T.neighborSet q :=
  T.incidenceSetEquivNeighborSet q e

theorem otherVertex_def [DecidableEq V] (q : V) (e : T.incidenceSet q) :
    otherVertex q e = T.incidenceSetEquivNeighborSet q e := rfl

/-- Canonical equivalence between edges incident to `q` and neighbors of `q`. -/
def incidenceEquivNeighbor [DecidableEq V] (q : V) : T.incidenceSet q ≃ T.neighborSet q :=
  T.incidenceSetEquivNeighborSet q

@[simp, grind =] theorem incidenceEquivNeighbor_apply [DecidableEq V] (q : V)
    (e : T.incidenceSet q) : incidenceEquivNeighbor q e = otherVertex q e := rfl

@[simp, grind =] theorem incidenceEquivNeighbor_symm_apply_val [DecidableEq V] (q : V)
    (v : T.neighborSet q) : ((incidenceEquivNeighbor q).symm v).val = s(q, v.val) := rfl

/-- `incidentEdge q (otherVertex q e)` recovers the underlying edge `e.1`. -/
@[grind =] theorem incidentEdge_otherVertex [DecidableEq V] (q : V) (e : T.incidenceSet q) :
    (incidentEdge q (otherVertex q e)).val = e.val := Sym2.other_spec' e.property.2

/-- `otherVertex q` inverts `incidentEdge q`. -/
@[grind =] theorem otherVertex_incidentEdge [DecidableEq V] (q : V) (v : T.neighborSet q) :
    otherVertex q ⟨(incidentEdge q v).val, T.mem_incidence_iff_neighbor.mpr v.property⟩ = v :=
  Subtype.ext (T.incidence_other_neighbor_edge v.property)

end IncidenceBridges

/-! ### 2. Node Physical Indices -/

section NodePhys
variable {V : Type*} [DecidableEq V]

/-- Physical index type at vertex `q`: `Fin (n ⟨q, hq⟩)` if `hq : q ∈ ext`, and `PUnit` otherwise.
-/
def NodePhys (ext : Finset V) (n : ext → ℕ) (q : V) : Type :=
  if hq : q ∈ ext then Fin (n ⟨q, hq⟩) else PUnit

theorem nodePhys_def (ext : Finset V) (n : ext → ℕ) (q : V) :
    NodePhys ext n q = if hq : q ∈ ext then Fin (n ⟨q, hq⟩) else PUnit := rfl

/-- Finite-type instance on `NodePhys ext n q`. -/
instance instFintypeNodePhys (ext : Finset V) (n : ext → ℕ) (q : V) :
    Fintype (NodePhys ext n q) := by dsimp only [NodePhys]; split_ifs <;> infer_instance

/-- Decidable equality on `NodePhys ext n q`. -/
instance instDecidableEqNodePhys (ext : Finset V) (n : ext → ℕ) (q : V) :
    DecidableEq (NodePhys ext n q) := by dsimp only [NodePhys]; split_ifs <;> infer_instance

/-- Canonical equivalence `NodePhys ext n q ≃ Fin (n ⟨q, hq⟩)` when `hq : q ∈ ext`. -/
def nodePhysEquivOfMem {ext : Finset V} {n : ext → ℕ} {q : V} (hq : q ∈ ext) :
    NodePhys ext n q ≃ Fin (n ⟨q, hq⟩) := Equiv.cast (dite_eq_left hq)

/-- Canonical equivalence `NodePhys ext n q ≃ PUnit` when `hq : q ∉ ext`. -/
def nodePhysEquivOfNotMem {ext : Finset V} {n : ext → ℕ} {q : V} (hq : q ∉ ext) :
    NodePhys ext n q ≃ PUnit := Equiv.cast (dite_eq_right hq)

@[simp, grind =] theorem nodePhysEquivOfNotMem_apply {ext : Finset V} {n : ext → ℕ} {q : V}
    (hq : q ∉ ext) (p : NodePhys ext n q) : nodePhysEquivOfNotMem hq p = PUnit.unit := rfl

/-- At an internal vertex `q ∉ ext`, `NodePhys ext n q` is a subsingleton. -/
theorem nodePhys_subsingleton_of_notMem {ext : Finset V} {n : ext → ℕ} {q : V} (hq : q ∉ ext) :
    Subsingleton (NodePhys ext n q) := (nodePhysEquivOfNotMem hq).subsingleton

@[simp] theorem card_nodePhys (ext : Finset V) (n : ext → ℕ) (q : V) :
    Fintype.card (NodePhys ext n q) = if hq : q ∈ ext then n ⟨q, hq⟩ else 1 := by
  split_ifs with hq
  · exact (Fintype.card_congr (nodePhysEquivOfMem hq)).trans (Fintype.card_fin _)
  · exact (Fintype.card_congr (nodePhysEquivOfNotMem hq)).trans Fintype.card_punit

/-- Restrict a global physical multi-index `i : (v : ext) → Fin (n v)` to vertex `q`. -/
def restrictNodePhys (ext : Finset V) (n : ext → ℕ) (q : V)
    (i : (v : ext) → Fin (n v)) : NodePhys ext n q :=
  if hq : q ∈ ext then (nodePhysEquivOfMem hq).symm (i ⟨q, hq⟩)
  else (nodePhysEquivOfNotMem hq).symm PUnit.unit

theorem restrictNodePhys_def (ext : Finset V) (n : ext → ℕ) (q : V)
    (i : (v : ext) → Fin (n v)) : restrictNodePhys ext n q i =
      if hq : q ∈ ext then (nodePhysEquivOfMem hq).symm (i ⟨q, hq⟩)
      else (nodePhysEquivOfNotMem hq).symm PUnit.unit := rfl

@[simp, grind =] theorem restrictNodePhys_of_mem {ext : Finset V} {n : ext → ℕ} {q : V}
    (hq : q ∈ ext) (i : (v : ext) → Fin (n v)) : restrictNodePhys ext n q i =
      (nodePhysEquivOfMem hq).symm (i ⟨q, hq⟩) := dite_eq_left hq

@[simp, grind =] theorem restrictNodePhys_of_notMem {ext : Finset V} {n : ext → ℕ} {q : V}
    (hq : q ∉ ext) (i : (v : ext) → Fin (n v)) : restrictNodePhys ext n q i =
      (nodePhysEquivOfNotMem hq).symm PUnit.unit := dite_eq_right hq

/-- Equivalence between global physical multi-indices and dependent tuples on `NodePhys`. -/
def extPiEquivNodePhysPi (ext : Finset V) (n : ext → ℕ) :
    ((q : ext) → Fin (n q)) ≃ ((q : V) → NodePhys ext n q) where
  toFun i q := restrictNodePhys ext n q i
  invFun p q := nodePhysEquivOfMem q.property (p q.val)
  left_inv _ := funext fun _ ↦ by simp
  right_inv p := funext fun q ↦ by
    by_cases hq : q ∈ ext
    · simp [hq]
    · simp only [restrictNodePhys_of_notMem hq]
      exact (nodePhys_subsingleton_of_notMem hq).elim _ _

@[simp, grind =] theorem extPiEquivNodePhysPi_apply (ext : Finset V) (n : ext → ℕ)
    (i : (q : ext) → Fin (n q)) (q : V) :
    extPiEquivNodePhysPi ext n i q = restrictNodePhys ext n q i := rfl

@[simp, grind =] theorem extPiEquivNodePhysPi_symm_apply (ext : Finset V) (n : ext → ℕ)
    (p : (q : V) → NodePhys ext n q) (q : ext) :
    (extPiEquivNodePhysPi ext n).symm p q = nodePhysEquivOfMem q.property (p q.val) := rfl

end NodePhys

/-! ### 3. Unified Node Cores, Slices, and Global Evaluation on `TreeTensor` -/

section UnifiedCores
variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} {ext : Finset V} {n : ext → ℕ}
  {rank : T.edgeSet → ℕ} {R : Type*}

/-- Unified incidence-indexed local tensor core at vertex `q : V` of
`N : TreeTensor T ext n rank R`. -/
def TreeTensor.core (N : TreeTensor T ext n rank R) (q : V) (p : NodePhys ext n q)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) : R :=
  if hq : q ∈ ext then
    N.extCore ⟨q, hq⟩ (nodePhysEquivOfMem hq p)
      (fun v ↦ β ((incidenceEquivNeighbor q).symm v))
  else
    N.intCore ⟨q, hq⟩ (fun v ↦ β ((incidenceEquivNeighbor q).symm v))

theorem TreeTensor.core_def (N : TreeTensor T ext n rank R) (q : V) (p : NodePhys ext n q)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    N.core q p β =
      if hq : q ∈ ext then
        N.extCore ⟨q, hq⟩ (nodePhysEquivOfMem hq p)
          (fun v ↦ β ((incidenceEquivNeighbor q).symm v))
      else
        N.intCore ⟨q, hq⟩ (fun v ↦ β ((incidenceEquivNeighbor q).symm v)) := rfl

/-- Construct a `TreeTensor` from a unified vertex-indexed family of incidence cores `c`. -/
def TreeTensor.ofCore
    (c : (q : V) → NodePhys ext n q → ((e : T.incidenceSet q) →
        Fin (rank ⟨e.val, e.property.1⟩)) → R) :
    TreeTensor T ext n rank R where
  extCore q p α := c q.val ((nodePhysEquivOfMem q.property).symm p) (fun e ↦
    Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q.val e)))
      (α (otherVertex q.val e)))
  intCore q α := c q.val ((nodePhysEquivOfNotMem q.property).symm PUnit.unit) (fun e ↦
    Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q.val e)))
      (α (otherVertex q.val e)))

theorem TreeTensor.ofCore_def
    (c : (q : V) → NodePhys ext n q → ((e : T.incidenceSet q) →
        Fin (rank ⟨e.val, e.property.1⟩)) → R) :
    TreeTensor.ofCore (T := T) c =
      { extCore := fun q p α ↦ c q.val ((nodePhysEquivOfMem q.property).symm p) (fun e ↦
          Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q.val e)))
            (α (otherVertex q.val e)))
        intCore := fun q α ↦ c q.val ((nodePhysEquivOfNotMem q.property).symm PUnit.unit) (fun e ↦
          Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q.val e)))
            (α (otherVertex q.val e))) } := rfl

private lemma cast_otherVertex_symm_eq (q : V)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (fun e : T.incidenceSet q ↦
      Fin.cast (congrArg rank (Subtype.ext (incidentEdge_otherVertex q e)))
        (β ((incidenceEquivNeighbor q).symm (otherVertex q e)))) = β := by
  funext e
  have he : (incidenceEquivNeighbor q).symm (otherVertex q e) = e :=
    (incidenceEquivNeighbor q).symm_apply_apply e
  exact Fin.ext (by rw [Fin.val_cast]; exact congrArg (fun x ↦ (β x).val) he)

private lemma symm_otherVertex_cast_eq (q : V)
    (α : (v : T.neighborSet q) → Fin (rank ⟨s(q, v.val), v.property⟩)) :
    (fun v : T.neighborSet q ↦
      Fin.cast (congrArg rank (Subtype.ext
        (incidentEdge_otherVertex q ((incidenceEquivNeighbor q).symm v))))
        (α (otherVertex q ((incidenceEquivNeighbor q).symm v)))) = α := by
  funext v
  have hv : otherVertex q ((incidenceEquivNeighbor q).symm v) = v :=
    (incidenceEquivNeighbor q).apply_symm_apply v
  exact Fin.ext (by rw [Fin.val_cast]; exact congrArg (fun x ↦ (α x).val) hv)

@[simp, grind =] theorem TreeTensor.core_ofCore
    (c : (q : V) → NodePhys ext n q → ((e : T.incidenceSet q) →
        Fin (rank ⟨e.val, e.property.1⟩)) → R)
    (q : V) (p : NodePhys ext n q) (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (TreeTensor.ofCore (T := T) c).core q p β = c q p β := by
  by_cases hq : q ∈ ext
  · simp only [TreeTensor.core_def, hq, ↓reduceDIte, TreeTensor.ofCore, Equiv.symm_apply_apply]
    exact congrArg (c q p) (cast_otherVertex_symm_eq q β)
  · simp only [TreeTensor.core_def, hq, ↓reduceDIte, TreeTensor.ofCore]
    have hp : (nodePhysEquivOfNotMem hq).symm PUnit.unit = p :=
      (nodePhys_subsingleton_of_notMem hq).elim _ _
    rw [hp]; exact congrArg (c q p) (cast_otherVertex_symm_eq q β)

@[simp, grind =] theorem TreeTensor.ofCore_core (N : TreeTensor T ext n rank R) :
    TreeTensor.ofCore N.core = N := by
  ext q p α
  · simp only [TreeTensor.ofCore, TreeTensor.core_def, q.property, ↓reduceDIte,
      Equiv.apply_symm_apply]
    exact congrArg (N.extCore q p) (symm_otherVertex_cast_eq q.val α)
  · simp only [TreeTensor.ofCore, TreeTensor.core_def, q.property, ↓reduceDIte]
    exact congrArg (N.intCore q) (symm_otherVertex_cast_eq q.val p)

/-- Extensionality of `TreeTensor` via unified incidence-indexed `core`s. -/
theorem TreeTensor.core_ext {N₁ N₂ : TreeTensor T ext n rank R}
    (h : ∀ q p β, N₁.core q p β = N₂.core q p β) : N₁ = N₂ := by
  rw [← N₁.ofCore_core, ← N₂.ofCore_core]; congr 1; funext q p β; exact h q p β

/-- Construct a `TreeTensor` from separate incidence-indexed external and internal cores. -/
def TreeTensor.ofExtInt
    (extC : (q : ext) → Fin (n q) → ((e : T.incidenceSet q.val) →
        Fin (rank ⟨e.val, e.property.1⟩)) → R)
    (intC : (q : {v : V // v ∉ ext}) → ((e : T.incidenceSet q.val) →
        Fin (rank ⟨e.val, e.property.1⟩)) → R) :
    TreeTensor T ext n rank R :=
  TreeTensor.ofCore fun q p β ↦
    if hq : q ∈ ext then extC ⟨q, hq⟩ (nodePhysEquivOfMem hq p) β else intC ⟨q, hq⟩ β

section OfExtIntLemmas
variable
  (extC : (q : ext) → Fin (n q) → ((e : T.incidenceSet q.val) →
      Fin (rank ⟨e.val, e.property.1⟩)) → R)
  (intC : (q : {v : V // v ∉ ext}) → ((e : T.incidenceSet q.val) →
      Fin (rank ⟨e.val, e.property.1⟩)) → R)

theorem TreeTensor.core_ofExtInt_def (q : V) (p : NodePhys ext n q)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (TreeTensor.ofExtInt (T := T) extC intC).core q p β =
      if hq : q ∈ ext then extC ⟨q, hq⟩ (nodePhysEquivOfMem hq p) β else intC ⟨q, hq⟩ β := by
  simp [TreeTensor.ofExtInt]

@[simp, grind =] theorem TreeTensor.core_ofExtInt_of_mem {q : V} (hq : q ∈ ext)
    (p : NodePhys ext n q) (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (TreeTensor.ofExtInt (T := T) extC intC).core q p β =
      extC ⟨q, hq⟩ (nodePhysEquivOfMem hq p) β := by
  simp [TreeTensor.core_ofExtInt_def, hq]

@[simp, grind =] theorem TreeTensor.core_ofExtInt_of_notMem {q : V} (hq : q ∉ ext)
    (p : NodePhys ext n q) (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (TreeTensor.ofExtInt (T := T) extC intC).core q p β = intC ⟨q, hq⟩ β := by
  simp [TreeTensor.core_ofExtInt_def, hq]

end OfExtIntLemmas

section NodeOps
variable (N : TreeTensor T ext n rank R)

/-- Bond-indexed slice of `N` at external vertex `q` (`hq : q ∈ ext`) and physical index `p`. -/
def TreeTensor.extSlice (q : V) (hq : q ∈ ext) (p : Fin (n ⟨q, hq⟩))
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) : R :=
  N.core q ((nodePhysEquivOfMem hq).symm p) β

theorem TreeTensor.extSlice_def (q : V) (hq : q ∈ ext) (p : Fin (n ⟨q, hq⟩))
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    N.extSlice q hq p β = N.core q ((nodePhysEquivOfMem hq).symm p) β := rfl

@[simp, grind =] theorem TreeTensor.extSlice_apply (q : V) (hq : q ∈ ext) (p : Fin (n ⟨q, hq⟩))
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    N.extSlice q hq p β = N.core q ((nodePhysEquivOfMem hq).symm p) β := rfl

/-- Bond-indexed core slice of `N` at internal vertex `q` (`hq : q ∉ ext`). -/
def TreeTensor.intSlice (q : V) (hq : q ∉ ext)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) : R :=
  N.core q ((nodePhysEquivOfNotMem hq).symm PUnit.unit) β

theorem TreeTensor.intSlice_def (q : V) (hq : q ∉ ext)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    N.intSlice q hq β = N.core q ((nodePhysEquivOfNotMem hq).symm PUnit.unit) β := rfl

@[simp, grind =] theorem TreeTensor.intSlice_apply (q : V) (hq : q ∉ ext)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    N.intSlice q hq β = N.core q ((nodePhysEquivOfNotMem hq).symm PUnit.unit) β := rfl

/-- Evaluating node `q` at a global physical multi-index `i` and local bond assignment `β`. -/
def TreeTensor.nodeCoreEval (q : V) (i : (v : ext) → Fin (n v))
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) : R :=
  N.core q (restrictNodePhys ext n q i) β

theorem TreeTensor.nodeCoreEval_def (q : V) (i : (v : ext) → Fin (n v))
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    N.nodeCoreEval q i β = N.core q (restrictNodePhys ext n q i) β := rfl

@[simp, grind =] theorem TreeTensor.nodeCoreEval_apply (q : V) (i : (v : ext) → Fin (n v))
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    N.nodeCoreEval q i β = N.core q (restrictNodePhys ext n q i) β := rfl

/-- Local factor contributed by vertex `q` for global `i` and global bond assignment `α`. -/
def TreeTensor.nodeFactor (q : V) (i : (v : ext) → Fin (n v))
    (α : (e : T.edgeSet) → Fin (rank e)) : R := N.nodeCoreEval q i (fun e ↦ α ⟨e.val, e.property.1⟩)

theorem TreeTensor.nodeFactor_def (q : V) (i : (v : ext) → Fin (n v))
    (α : (e : T.edgeSet) → Fin (rank e)) :
    N.nodeFactor q i α = N.nodeCoreEval q i (fun e ↦ α ⟨e.val, e.property.1⟩) := rfl

@[simp, grind =] theorem TreeTensor.nodeFactor_apply (q : V) (i : (v : ext) → Fin (n v))
    (α : (e : T.edgeSet) → Fin (rank e)) :
    N.nodeFactor q i α =
        N.core q (restrictNodePhys ext n q i) (fun e ↦ α ⟨e.val, e.property.1⟩) := rfl

/-- Unified vertex-product representation of `TreeTensor.eval`:
`N.eval i = ∑ α, ∏ q : V, N.nodeFactor q i α`. -/
theorem TreeTensor.eval_eq_sum_prod_nodeFactor [Fintype V] [DecidableRel T.Adj] [CommSemiring R]
    (i : (q : ext) → Fin (n q)) :
    N.eval i = ∑ α : (e : T.edgeSet) → Fin (rank e), ∏ q : V, N.nodeFactor q i α := by
  rw [TreeTensor.eval_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let eV : V ≃ ext ⊕ {w : V // w ∉ ext} :=
    { toFun := fun q ↦ if hq : q ∈ ext then Sum.inl ⟨q, hq⟩ else Sum.inr ⟨q, hq⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun q ↦ by by_cases hq : q ∈ ext <;> simp [hq]
      right_inv := by rintro (⟨q, hq⟩ | ⟨q, hq⟩) <;> simp [hq] }
  symm
  rw [← eV.symm.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp only [eV, Equiv.coe_fn_symm_mk, Sum.elim_inl, TreeTensor.nodeFactor_apply,
      restrictNodePhys_of_mem q.property, TreeTensor.core_def, q.property, ↓reduceDIte,
          Equiv.apply_symm_apply]
    rfl
  · refine Finset.prod_congr rfl fun q _ ↦ ?_
    simp only [eV, Equiv.coe_fn_symm_mk, Sum.elim_inr, TreeTensor.nodeFactor_apply,
      restrictNodePhys_of_notMem q.property, TreeTensor.core_def, q.property, ↓reduceDIte]
    rfl

/-- Splitting `TreeTensor.eval` into `ext` and `Finset.univ \ ext` `nodeFactor` products. -/
theorem TreeTensor.eval_eq_sum_prod_ext_int [Fintype V] [DecidableRel T.Adj] [CommSemiring R]
    (i : (q : ext) → Fin (n q)) : N.eval i = ∑ α : (e : T.edgeSet) → Fin (rank e),
      (∏ q ∈ ext, N.nodeFactor q i α) * ∏ q ∈ Finset.univ \ ext, N.nodeFactor q i α := by
  rw [N.eval_eq_sum_prod_nodeFactor]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [← Finset.prod_sdiff (Finset.subset_univ ext), mul_comm]

end NodeOps
end UnifiedCores

/-! ### 4. Nonnegativity, Positivity, Scaling, and Balanced Unit-Norm Scaling -/

section PositivityAndScaling
variable {V : Type*} [DecidableEq V] {T : SimpleGraph V} {ext : Finset V} {n : ext → ℕ}
  {rank : T.edgeSet → ℕ} {R : Type*}

/-- Nonnegativity of `N.eval` when every core entry is nonnegative. -/
theorem TreeTensor.eval_nonneg [Fintype V] [DecidableRel T.Adj] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {N : TreeTensor T ext n rank R}
    (hN : ∀ q p β, 0 ≤ N.core q p β) (i : (q : ext) → Fin (n q)) : 0 ≤ N.eval i := by
  rw [N.eval_eq_sum_prod_nodeFactor]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun q _ ↦ by
    rw [TreeTensor.nodeFactor_apply]; exact hN q _ _

/-- Strict positivity of `N.eval` when every core entry and edge bond rank are positive. -/
theorem TreeTensor.eval_pos [Fintype V] [DecidableRel T.Adj] [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {N : TreeTensor T ext n rank R}
    (hN : ∀ q p β, 0 < N.core q p β) (hr : ∀ e, 0 < rank e)
    (i : (q : ext) → Fin (n q)) : 0 < N.eval i := by
  rw [N.eval_eq_sum_prod_nodeFactor]
  exact Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun q _ ↦ by
      rw [TreeTensor.nodeFactor_apply]; exact hN q _ _)
    ⟨fun e ↦ ⟨0, hr e⟩, Finset.mem_univ _⟩

/-- Scale the single core at vertex `q₀` of `N` by scalar `c`. -/
def TreeTensor.smulNode [Mul R] (N : TreeTensor T ext n rank R) (q₀ : V) (c : R) :
    TreeTensor T ext n rank R :=
  TreeTensor.ofCore fun q p β ↦ if q = q₀ then c * N.core q p β else N.core q p β

theorem TreeTensor.smulNode_def [Mul R] (N : TreeTensor T ext n rank R) (q₀ : V) (c : R) (q : V)
    (p : NodePhys ext n q) (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (N.smulNode q₀ c).core q p β = if q = q₀ then c * N.core q p β else N.core q p β := by
  simp [TreeTensor.smulNode]

@[simp, grind =] theorem TreeTensor.smulNode_core_same [Mul R] (N : TreeTensor T ext n rank R)
    (q₀ : V) (c : R) (p : NodePhys ext n q₀)
    (β : (e : T.incidenceSet q₀) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (N.smulNode q₀ c).core q₀ p β = c * N.core q₀ p β := by simp [TreeTensor.smulNode]

@[simp, grind =] theorem TreeTensor.smulNode_core_ne [Mul R] (N : TreeTensor T ext n rank R)
    {q₀ q : V} (hq : q ≠ q₀) (c : R) (p : NodePhys ext n q)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (N.smulNode q₀ c).core q p β = N.core q p β := by simp [TreeTensor.smulNode, hq]

/-- Scaling a single node `q₀` by `c` scales `N.eval i` by `c`. -/
theorem TreeTensor.eval_smulNode [Fintype V] [DecidableRel T.Adj] [CommSemiring R]
    (N : TreeTensor T ext n rank R) (q₀ : V) (c : R)
    (i : (q : ext) → Fin (n q)) : (N.smulNode q₀ c).eval i = c * N.eval i := by
  rw [(N.smulNode q₀ c).eval_eq_sum_prod_nodeFactor, N.eval_eq_sum_prod_nodeFactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀)]
  simp only [TreeTensor.nodeFactor_apply, TreeTensor.smulNode_core_same, mul_assoc]; congr 2
  exact Finset.prod_congr rfl fun q hq ↦ by simp [Finset.ne_of_mem_erase hq]

/-- Scale every node `q : V` of `N` simultaneously by `c q`. -/
def TreeTensor.smulAll [Mul R] (N : TreeTensor T ext n rank R) (c : V → R) :
    TreeTensor T ext n rank R :=
  TreeTensor.ofCore fun q p β ↦ c q * N.core q p β

theorem TreeTensor.smulAll_def [Mul R] (N : TreeTensor T ext n rank R) (c : V → R) (q : V)
    (p : NodePhys ext n q) (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (N.smulAll c).core q p β = c q * N.core q p β := by simp [TreeTensor.smulAll]

@[simp, grind =] theorem TreeTensor.smulAll_core [Mul R] (N : TreeTensor T ext n rank R)
    (c : V → R) (q : V) (p : NodePhys ext n q)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    (N.smulAll c).core q p β = c q * N.core q p β := by simp [TreeTensor.smulAll]

/-- Scaling every node `q` by `c q` scales `N.eval i` by `∏ q : V, c q`. -/
theorem TreeTensor.eval_smulAll [Fintype V] [DecidableRel T.Adj] [CommSemiring R]
    (N : TreeTensor T ext n rank R) (c : V → R)
    (i : (q : ext) → Fin (n q)) : (N.smulAll c).eval i = (∏ q : V, c q) * N.eval i := by
  rw [(N.smulAll c).eval_eq_sum_prod_nodeFactor, N.eval_eq_sum_prod_nodeFactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [TreeTensor.nodeFactor_apply, TreeTensor.smulAll_core]; exact Finset.prod_mul_distrib

/-- Axis-indexed type family for a node core at `q`: physical axis `none` and bond axes `some e`. -/
def NodeAxis (T : SimpleGraph V) (ext : Finset V) (n : ext → ℕ) (rank : T.edgeSet → ℕ)
    (q : V) : Option (T.incidenceSet q) → Type
  | none => NodePhys ext n q
  | some e => Fin (rank ⟨e.val, e.property.1⟩)

/-- Finite-type instance on `NodeAxis T ext n rank q k`. -/
instance instFintypeNodeAxis (T : SimpleGraph V) (ext : Finset V) (n : ext → ℕ)
    (rank : T.edgeSet → ℕ) (q : V) (k : Option (T.incidenceSet q)) :
    Fintype (NodeAxis T ext n rank q k) := by
  cases k <;> dsimp only [NodeAxis] <;> infer_instance

/-- Uncurried multi-mode tensor view of node `q`'s core for `Matrix.frobeniusNorm`. -/
def TreeTensor.coreTensor (N : TreeTensor T ext n rank R) (q : V) :
    ((k : Option (T.incidenceSet q)) → NodeAxis T ext n rank q k) → R :=
  fun idx ↦ N.core q (idx none) (fun e ↦ idx (some e))

theorem TreeTensor.coreTensor_def (N : TreeTensor T ext n rank R) (q : V) :
    N.coreTensor q = fun idx ↦ N.core q (idx none) (fun e ↦ idx (some e)) := rfl

@[simp, grind =] theorem TreeTensor.coreTensor_apply (N : TreeTensor T ext n rank R) (q : V)
    (idx : (k : Option (T.incidenceSet q)) → NodeAxis T ext n rank q k) :
    N.coreTensor q idx = N.core q (idx none) (fun e ↦ idx (some e)) := rfl

private def nodeCoreAxisEquiv (T : SimpleGraph V) (ext : Finset V) (n : ext → ℕ)
    (rank : T.edgeSet → ℕ) (q : V) :
    ((k : Option (T.incidenceSet q)) → NodeAxis T ext n rank q k) ≃
      NodePhys ext n q × ((e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) where
  toFun idx := (idx none, fun e ↦ idx (some e))
  invFun p k := match k with | none => p.1 | some e => p.2 e
  left_inv idx := funext fun k ↦ by cases k <;> rfl
  right_inv _ := rfl

/-- **Balanced Unit-Norm Scaling**: for any `N : TreeTensor T ext n rank ℝ` on a finite tree `T`
with `N.eval ≠ 0` (for arbitrary `ext`, including `ext = ∅`), there exist positive scalars
`c : V → ℝ` such that every scaled node core has the same nonzero Frobenius norm and
`Matrix.frobeniusNorm (N.smulAll c).eval = 1`. -/
theorem TreeTensor.exists_balanced_unit_norm_scaling [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {N : TreeTensor T ext n rank ℝ} (hN : N.eval ≠ 0) :
    ∃ c : V → ℝ, (∀ q, 0 < c q) ∧
      (∃ κ > 0, ∀ q, Matrix.frobeniusNorm ((N.smulAll c).coreTensor q) = κ) ∧
      Matrix.frobeniusNorm (N.smulAll c).eval = 1 := by
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hT.connected.nonempty).ne'
  let a : V → ℝ := fun q ↦ Matrix.frobeniusNorm (N.coreTensor q)
  have ha_pos : ∀ q, 0 < a q := fun q ↦ by
    have hne : N.coreTensor q ≠ 0 := fun hzero ↦ hN (funext fun i ↦ by
      rw [Pi.zero_apply, N.eval_eq_sum_prod_nodeFactor]
      refine Finset.sum_eq_zero fun α _ ↦ Finset.prod_eq_zero (Finset.mem_univ q) ?_
      have hz := congr_fun hzero ((nodeCoreAxisEquiv T ext n rank q).symm
        (restrictNodePhys ext n q i, fun e ↦ α ⟨e.val, e.property.1⟩))
      simpa [nodeCoreAxisEquiv] using hz)
    exact lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg _)
      (Ne.symm (mt (Matrix.frobeniusNorm_eq_zero (N.coreTensor q)).mp hne))
  let A : ℝ := Matrix.frobeniusNorm N.eval
  have hA_pos : 0 < A := lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg _)
    (Ne.symm (mt (Matrix.frobeniusNorm_eq_zero N.eval).mp hN))
  let P : ℝ := (∏ q : V, a q) / A
  have hprod_pos : 0 < ∏ q : V, a q := Finset.prod_pos fun q _ ↦ ha_pos q
  have hP_pos : 0 < P := div_pos hprod_pos hA_pos
  let κ : ℝ := P ^ ((1 : ℝ) / (Fintype.card V : ℝ))
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hP_pos _
  let c : V → ℝ := fun q ↦ κ / a q
  have hc_pos : ∀ q, 0 < c q := fun q ↦ div_pos hκ_pos (ha_pos q)
  refine ⟨c, hc_pos, ⟨κ, hκ_pos, fun q ↦ ?_⟩, ?_⟩
  · have hsmul : (N.smulAll c).coreTensor q = c q • N.coreTensor q := by
      ext idx; simp only [TreeTensor.coreTensor_apply, Pi.smul_apply, smul_eq_mul]
      exact N.smulAll_core c q (idx none) (fun e ↦ idx (some e))
    rw [hsmul, Matrix.frobeniusNorm_smul, abs_of_pos (hc_pos q)]
    exact div_mul_cancel₀ κ (ha_pos q).ne'
  · have heval : (N.smulAll c).eval = (∏ q : V, c q) • N.eval :=
      funext fun i ↦ N.eval_smulAll c i
    have hpow : κ ^ Fintype.card V = P := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, one_div_mul_cancel hcard_ne,
        Real.rpow_one]
    have hprod_c : ∏ q : V, c q = P / ∏ q : V, a q := by
      rw [Finset.prod_div_distrib (f := fun _ ↦ κ) (g := a), Finset.prod_const, Finset.card_univ,
        hpow]
    rw [heval, Matrix.frobeniusNorm_smul, abs_of_pos (Finset.prod_pos fun q _ ↦ hc_pos q), hprod_c]
    change (P / ∏ q : V, a q) * A = 1; dsimp only [P]; field_simp [hA_pos.ne', hprod_pos.ne']

end PositivityAndScaling

/-! ### 5. Partition-Sum Contraction and Storage Complexity -/

section PartitionSumAndStorage
variable {V : Type*} [DecidableEq V]

section BondSums
variable {T : SimpleGraph V} {ext : Finset V} {n : ext → ℕ} {rank : T.edgeSet → ℕ} {R : Type*}

/-- Physical-summed bond core at vertex `q`, summing `N.core q p β` over `p : NodePhys`. -/
def TreeTensor.summedBondCore [AddCommMonoid R] (N : TreeTensor T ext n rank R) (q : V)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) : R :=
  ∑ p : NodePhys ext n q, N.core q p β

theorem TreeTensor.summedBondCore_def [AddCommMonoid R] (N : TreeTensor T ext n rank R) (q : V)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    N.summedBondCore q β = ∑ p : NodePhys ext n q, N.core q p β := rfl

@[simp, grind =] theorem TreeTensor.summedBondCore_apply [AddCommMonoid R]
    (N : TreeTensor T ext n rank R) (q : V)
    (β : (e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) :
    N.summedBondCore q β = ∑ p : NodePhys ext n q, N.core q p β := rfl

/-- Pure bond contraction of a family of bond cores `C` across all edges of `T`. -/
def bondContract [Fintype V] [DecidableRel T.Adj] [CommSemiring R]
    (C : (q : V) → ((e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) → R) : R :=
  ∑ α : (e : T.edgeSet) → Fin (rank e), ∏ q : V, C q (fun e ↦ α ⟨e.val, e.property.1⟩)

theorem bondContract_def [Fintype V] [DecidableRel T.Adj] [CommSemiring R]
    (C : (q : V) → ((e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) → R) :
    bondContract (T := T) (rank := rank) C =
      ∑ α : (e : T.edgeSet) → Fin (rank e), ∏ q : V, C q (fun e ↦ α ⟨e.val, e.property.1⟩) := rfl

/-- **Partition-Sum Contraction Identity**: `∑ i, N.eval i = bondContract N.summedBondCore`. -/
theorem TreeTensor.sum_eval_eq_bondContract [Fintype V] [DecidableRel T.Adj] [CommSemiring R]
    (N : TreeTensor T ext n rank R) :
    (∑ i : (q : ext) → Fin (n q), N.eval i) = bondContract N.summedBondCore := by
  simp_rw [N.eval_eq_sum_prod_nodeFactor]
  rw [bondContract_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← (extPiEquivNodePhysPi ext n).symm.sum_comp]
  have hprod : (∑ p : (q : V) → NodePhys ext n q,
        ∏ q : V, N.nodeFactor q ((extPiEquivNodePhysPi ext n).symm p) α) =
      ∑ p : (q : V) → NodePhys ext n q, ∏ q : V, N.core q (p q) (fun e ↦ α ⟨e.val, e.property.1⟩) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun q _ ↦ by
      rw [TreeTensor.nodeFactor_apply]
      exact congrArg (fun x ↦ N.core q x (fun e ↦ α ⟨e.val, e.property.1⟩))
        (congr_fun ((extPiEquivNodePhysPi ext n).apply_symm_apply p) q)
  rw [hprod, ← Fintype.prod_sum (fun q p ↦ N.core q p (fun e ↦ α ⟨e.val, e.property.1⟩))]; rfl

/-- `bondContract C` equals evaluating the `ext = ∅` `TreeTensor` with cores `C` at the unique
empty multi-index. -/
theorem bondContract_eq_eval_empty [Fintype V] [DecidableRel T.Adj] [CommSemiring R]
    {n₀ : (∅ : Finset V) → ℕ}
    (C : (q : V) → ((e : T.incidenceSet q) → Fin (rank ⟨e.val, e.property.1⟩)) → R)
    (i₀ : (q : (∅ : Finset V)) → Fin (n₀ q)) :
    bondContract C =
      (TreeTensor.ofExtInt (T := T) (ext := ∅) (n := n₀) (rank := rank)
        (fun q ↦ (Finset.notMem_empty q.val q.property).elim) (fun q β ↦ C q.val β)).eval i₀ := by
  rw [bondContract_def, TreeTensor.eval_eq_sum_prod_nodeFactor]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.prod_congr rfl fun q _ ↦ by simp

end BondSums

/-- Total scalar parameter count of `(T, ext, n, rank)`. -/
def storageCount (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (ext : Finset V)
    (n : ext → ℕ) (rank : T.edgeSet → ℕ) : ℕ :=
  ∑ q : V, (if hq : q ∈ ext then n ⟨q, hq⟩ else 1) * ∏ e : T.incidenceSet q, rank ⟨e.val,
      e.property.1⟩

theorem storageCount_def (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (ext : Finset V)
    (n : ext → ℕ) (rank : T.edgeSet → ℕ) : storageCount T ext n rank =
      ∑ q : V, (if hq : q ∈ ext then n ⟨q, hq⟩ else 1) *
        ∏ e : T.incidenceSet q, rank ⟨e.val, e.property.1⟩ := rfl

/-- Split storage upper bound separating external and internal vertices (`1 ≤ r`). -/
theorem storageCount_le_split (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj]
    (ext : Finset V) (n : ext → ℕ) (rank : T.edgeSet → ℕ) {m r D : ℕ} (hr1 : 1 ≤ r)
    (hn : ∀ q : ext, n q ≤ m) (hr : ∀ e, rank e ≤ r) (hD : ∀ q, T.degree q ≤ D) :
    storageCount T ext n rank ≤ ext.card * m * r ^ D + (Fintype.card V - ext.card) * r ^ D := by
  rw [storageCount_def, ← Finset.sum_sdiff (Finset.subset_univ ext), add_comm]
  have hprod_le : ∀ q : V, (∏ e : T.incidenceSet q, rank ⟨e.val, e.property.1⟩) ≤ r ^ D :=
      fun q ↦ by
    calc ∏ e : T.incidenceSet q, rank ⟨e.val, e.property.1⟩
        ≤ ∏ _e : T.incidenceSet q, r := by gcongr with e; exact hr _
      _ = r ^ T.degree q := by simp [T.card_incidenceSet_eq_degree]
      _ ≤ r ^ D := Nat.pow_le_pow_right hr1 (hD q)
  refine Nat.add_le_add ?_ ?_
  · calc ∑ q ∈ ext, (if hq : q ∈ ext then n ⟨q, hq⟩ else 1) *
            ∏ e : T.incidenceSet q, rank ⟨e.val, e.property.1⟩
        ≤ ∑ _q ∈ ext, m * r ^ D := Finset.sum_le_sum fun q hq ↦ by
          simp only [hq, ↓reduceDIte]; exact Nat.mul_le_mul (hn ⟨q, hq⟩) (hprod_le q)
      _ = ext.card * m * r ^ D := by simp [mul_assoc]
  · calc ∑ q ∈ Finset.univ \ ext,
          (if hq : q ∈ ext then n ⟨q, hq⟩ else 1) * ∏ e : T.incidenceSet q, rank ⟨e.val,
              e.property.1⟩
        ≤ ∑ _q ∈ Finset.univ \ ext, r ^ D := Finset.sum_le_sum fun q hq ↦ by
          simp only [(Finset.mem_sdiff.mp hq).2, ↓reduceDIte, one_mul]; exact hprod_le q
      _ = (Fintype.card V - ext.card) * r ^ D := by
          rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ ext),
            Finset.card_univ, smul_eq_mul]

/-- Uniform storage upper bound `storageCount T ext n rank ≤ Fintype.card V * m * r ^ D` when
`1 ≤ m`, `1 ≤ r`, `n ≤ m`, `rank ≤ r`, and `T.degree ≤ D`. -/
theorem storageCount_le (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] (ext : Finset V)
    (n : ext → ℕ) (rank : T.edgeSet → ℕ) {m r D : ℕ} (hm1 : 1 ≤ m) (hr1 : 1 ≤ r)
    (hn : ∀ q : ext, n q ≤ m) (hr : ∀ e, rank e ≤ r) (hD : ∀ q, T.degree q ≤ D) :
    storageCount T ext n rank ≤ Fintype.card V * m * r ^ D := by
  have hle : (Fintype.card V - ext.card) * r ^ D ≤ (Fintype.card V - ext.card) * (m * r ^ D) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hm1)
  have hcard_le : ext.card ≤ Fintype.card V := (Finset.card_le_univ ext).trans_eq Finset.card_univ
  calc storageCount T ext n rank
      ≤ ext.card * m * r ^ D + (Fintype.card V - ext.card) * r ^ D :=
          storageCount_le_split T ext n rank hr1 hn hr hD
    _ ≤ ext.card * (m * r ^ D) + (Fintype.card V - ext.card) * (m * r ^ D) := by
          simpa [mul_assoc] using Nat.add_le_add_left hle (ext.card * m * r ^ D)
    _ = Fintype.card V * m * r ^ D := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hcard_le, mul_assoc]

end PartitionSumAndStorage

end TreeTensorNetwork
