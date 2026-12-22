module

public import PaperLib.Computability.Complexity.EdmondsMatching.Defs
public import PaperLib.Optimization.Combinatorial.RobustNetworkDesign
public import PaperLib.Optimization.Combinatorial.RobustNetworkDuality

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-Encoded Computational Instances for Robust Network Design

This module defines binary-encoded computational instances (via `enc_structure`) for dynamic
multicommodity and two-path-restricted robust network design under polyhedral demand uncertainty
given by extended formulations `A d + B ψ ≤ b`, together with well-formedness predicates,
polyhedrality of the encoded feasible capacity sets, and approximate-oracle contracts.

## Main definitions

* `PaperLib.RobustNetwork.EncodedPolytope`, `PaperLib.RobustNetwork.encEncodedPolytope`:
  binary-encoded extended formulation of a demand polytope `𝒟 ⊆ ℝ₊^H`.
* `PaperLib.RobustNetwork.EncodedNetwork`, `PaperLib.RobustNetwork.encEncodedNetwork`:
  binary-encoded undirected multicommodity network.
* `PaperLib.RobustNetwork.EncodedCongestionInstance`,
  `PaperLib.RobustNetwork.EncodedLinearCostInstance`: encoded dynamic-routing congestion and
  linear-cost instances.
* `PaperLib.RobustNetwork.EncodedTwoPathCongestionInstance`,
  `PaperLib.RobustNetwork.EncodedTwoPathLinearCostInstance`: encoded two-path-restricted
  congestion and linear-cost instances.
* `PaperLib.RobustNetwork.IsCongestionApprox`,
  `PaperLib.RobustNetwork.IsLinearCostVectorApprox`,
  `PaperLib.RobustNetwork.IsTwoPathCongestionApprox`,
  `PaperLib.RobustNetwork.IsTwoPathLinearCostVectorApprox`: approximation algorithm contracts.

## Main results

* `PaperLib.RobustNetwork.EncodedPolytope.exists_finite_convexHull_demandSet`: any bounded
  encoded demand polytope is the convex hull of a finite set of points.
* `PaperLib.RobustNetwork.EncodedCongestionInstance.isMatrixPolyhedron_capSet`: the dynamic
  feasible capacity set of any well-formed encoded congestion instance is a matrix polyhedron.
* `PaperLib.RobustNetwork.EncodedTwoPathCongestionInstance.isMatrixPolyhedron_capSet`: the
  restricted-path feasible capacity set of any well-formed encoded two-path instance is a matrix
  polyhedron.

## References

* C. Chekuri, *Routing and network design with robustness to changing or uncertain traffic
  demands*, ACM SIGACT News 38(3) (2007), 106–129.
* W. Ben-Ameur and H. Kerivin, *Routing of uncertain traffic demands*, Optimization and
  Engineering 6(3) (2005), 283–313.
-/

public section

namespace PaperLib

namespace RobustNetwork

open Finset Matrix PaperLib.Complexity.Edmonds

/-! ### 1. Encoded demand polytopes and networks -/

/-- Binary encoding of rational numbers via reduced numerator and denominator. -/
@[expose] def encRat : ℚ ↪ List Bool :=
  let e := encPair encIntBin encNat
  ⟨fun q => e (q.num, q.den), fun q₁ q₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact Rat.ext h'.1 h'.2⟩

theorem encRat_apply (q : ℚ) :
    encRat q = encPair encIntBin encNat (q.num, q.den) := rfl

/-- An integer linear inequality `∑_j coeffs[j] * x_j ≤ bound`. -/
@[ext]
structure LinearInequality where
  /-- Integer variable coefficients. -/
  coeffs : List ℤ
  /-- Integer right-hand side bound. -/
  bound : ℤ
  deriving DecidableEq, Repr

/-- Binary encoding of a `LinearInequality`. -/
@[expose] def encLinearInequality : LinearInequality ↪ List Bool :=
  let e := encPair (encList encIntBin) encIntBin
  ⟨fun c => e (c.coeffs, c.bound), fun c₁ c₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact LinearInequality.ext h'.1 h'.2⟩

theorem encLinearInequality_apply (c : LinearInequality) :
    encLinearInequality c = encPair (encList encIntBin) encIntBin (c.coeffs, c.bound) := rfl

/-- A binary-encoded extended formulation of a nonnegative demand polytope
`{ d ∈ ℝ₊^{numDemands} | ∃ ψ ∈ ℝ^{numAux}, A d + B ψ ≤ b }`. Each row `c ∈ constraints`
encodes `∑_{h < numDemands} c_h d_h + ∑_{k < numAux} c_{numDemands + k} ψ_k ≤ c.bound`. -/
@[ext]
structure EncodedPolytope where
  /-- Number of demand coordinates `|ℋ|`. -/
  numDemands : ℕ
  /-- Number of auxiliary variables `ψ`. -/
  numAux : ℕ
  /-- Integer linear inequalities `A d + B ψ ≤ b`. -/
  constraints : List LinearInequality
  deriving DecidableEq

/-- Binary Turing-machine encoding of `EncodedPolytope`. -/
@[expose] def encEncodedPolytope : EncodedPolytope ↪ List Bool :=
  let e := encPair encNat (encPair encNat (encList encLinearInequality))
  ⟨fun P => e (P.numDemands, P.numAux, P.constraints), fun P₁ P₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact EncodedPolytope.ext h'.1 h'.2.1 h'.2.2⟩

theorem encEncodedPolytope_apply (P : EncodedPolytope) :
    encEncodedPolytope P =
      encPair encNat (encPair encNat (encList encLinearInequality))
        (P.numDemands, P.numAux, P.constraints) := rfl

namespace EncodedPolytope

/-- The nonnegative demand set defined by `P` on `numComm` coordinates. -/
def demandSetAt (P : EncodedPolytope) (numComm : ℕ) : Set (Fin numComm → ℝ) :=
  {d | (∀ h, 0 ≤ d h) ∧ ∃ ψ : Fin P.numAux → ℝ,
    ∀ c ∈ P.constraints,
      (∑ h : Fin numComm, (c.coeffs.getD h.val 0 : ℝ) * d h) +
      (∑ k : Fin P.numAux, (c.coeffs.getD (numComm + k.val) 0 : ℝ) * ψ k) ≤ (c.bound : ℝ)}

theorem mem_demandSetAt_iff (P : EncodedPolytope) (numComm : ℕ) (d : Fin numComm → ℝ) :
    d ∈ P.demandSetAt numComm ↔
      (∀ h, 0 ≤ d h) ∧ ∃ ψ : Fin P.numAux → ℝ,
        ∀ c ∈ P.constraints,
          (∑ h : Fin numComm, (c.coeffs.getD h.val 0 : ℝ) * d h) +
          (∑ k : Fin P.numAux, (c.coeffs.getD (numComm + k.val) 0 : ℝ) * ψ k) ≤ (c.bound : ℝ) :=
  Iff.rfl

/-- The nonnegative demand set `𝒟` of `P`. -/
abbrev demandSet (P : EncodedPolytope) : Set (Fin P.numDemands → ℝ) :=
  P.demandSetAt P.numDemands

/-- `P.demandSetAt numComm` is a bounded-projection matrix polyhedron. -/
theorem exists_finite_convexHull_demandSetAt (P : EncodedPolytope) (numComm : ℕ)
    (hbdd : Bornology.IsBounded (P.demandSetAt numComm)) :
    ∃ S : Set (Fin numComm → ℝ), S.Finite ∧ P.demandSetAt numComm = convexHull ℝ S := by
  let ι := Fin P.constraints.length ⊕ Fin numComm
  let A : Matrix ι (Fin numComm) ℝ := Matrix.of fun i h =>
    match i with
    | .inl r => (P.constraints[r.val].coeffs.getD h.val 0 : ℝ)
    | .inr h' => if h' = h then -1 else 0
  let B : Matrix ι (Fin P.numAux) ℝ := Matrix.of fun i k =>
    match i with
    | .inl r => (P.constraints[r.val].coeffs.getD (numComm + k.val) 0 : ℝ)
    | .inr _ => 0
  let b : ι → ℝ := fun i =>
    match i with
    | .inl r => (P.constraints[r.val].bound : ℝ)
    | .inr _ => 0
  have heq : P.demandSetAt numComm =
      {d : Fin numComm → ℝ | ∃ ψ : Fin P.numAux → ℝ, A *ᵥ d + B *ᵥ ψ ≤ b} := by
    ext d
    simp only [demandSetAt, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd0, ψ, hψ⟩
      refine ⟨ψ, fun i => ?_⟩
      rcases i with r | h'
      · simpa [A, B, b, mulVec, dotProduct] using hψ _ (List.getElem_mem r.isLt)
      · simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, add_zero]
        have h1 : (∑ h : Fin numComm, (if h' = h then (-1 : ℝ) else 0) * d h) = -d h' := by
          simp
        rw [h1]
        linarith [hd0 h']
    · rintro ⟨ψ, hψ⟩
      refine ⟨fun h' => ?_, ψ, fun c hc => ?_⟩
      · have h0 := hψ (.inr h')
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, add_zero] at h0
        have h1 : (∑ h : Fin numComm, (if h' = h then (-1 : ℝ) else 0) * d h) = -d h' := by
          simp
        rw [h1] at h0
        linarith
      · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
        simpa [A, B, b, mulVec, dotProduct] using hψ (.inl ⟨r, hr⟩)
  rw [heq] at hbdd ⊢
  exact exists_finite_convexHull_of_bounded_projection A B b hbdd

theorem exists_finite_convexHull_demandSet (P : EncodedPolytope)
    (hbdd : Bornology.IsBounded P.demandSet) :
    ∃ S : Set (Fin P.numDemands → ℝ), S.Finite ∧ P.demandSet = convexHull ℝ S :=
  P.exists_finite_convexHull_demandSetAt P.numDemands hbdd

end EncodedPolytope

/-- A binary-encoded undirected multicommodity network with `numVertices` vertices (`0` through
`numVertices - 1`), undirected `edges`, and source-sink `commodities`. -/
@[ext]
structure EncodedNetwork where
  /-- Number of vertices `|V|`. -/
  numVertices : ℕ
  /-- Undirected edges `(u, v)`. -/
  edges : List (ℕ × ℕ)
  /-- Source-sink pairs `(s, t)` for each commodity. -/
  commodities : List (ℕ × ℕ)
  deriving DecidableEq

/-- Binary Turing-machine encoding of `EncodedNetwork`. -/
@[expose] def encEncodedNetwork : EncodedNetwork ↪ List Bool :=
  let e := encPair encNat
    (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))
  ⟨fun N => e (N.numVertices, N.edges, N.commodities), fun N₁ N₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact EncodedNetwork.ext h'.1 h'.2.1 h'.2.2⟩

theorem encEncodedNetwork_apply (N : EncodedNetwork) :
    encEncodedNetwork N =
      encPair encNat
        (encPair (encList (encPair encNat encNat)) (encList (encPair encNat encNat)))
        (N.numVertices, N.edges, N.commodities) := rfl

namespace EncodedNetwork

/-- Every edge and commodity endpoint is a valid vertex index `< numVertices`. -/
def ValidEndpoints (N : EncodedNetwork) : Prop :=
  (∀ e ∈ N.edges, e.1 < N.numVertices ∧ e.2 < N.numVertices) ∧
  (∀ h ∈ N.commodities, h.1 < N.numVertices ∧ h.2 < N.numVertices)

theorem validEndpoints_iff (N : EncodedNetwork) :
    N.ValidEndpoints ↔
      (∀ e ∈ N.edges, e.1 < N.numVertices ∧ e.2 < N.numVertices) ∧
      (∀ h ∈ N.commodities, h.1 < N.numVertices ∧ h.2 < N.numVertices) :=
  Iff.rfl

/-- The `ℕ`-vertex `Network` underlying `N` (proof-free, equivalent to the `Fin numVertices`
network whenever `N.ValidEndpoints`). -/
def toNatNetwork (N : EncodedNetwork) :
    Network ℕ (Fin N.edges.length) (Fin N.commodities.length) where
  edgeSrc e := N.edges[e.val].1
  edgeDst e := N.edges[e.val].2
  commSrc h := N.commodities[h.val].1
  commDst h := N.commodities[h.val].2

@[simp]
theorem toNatNetwork_edgeSrc (N : EncodedNetwork) (e : Fin N.edges.length) :
    N.toNatNetwork.edgeSrc e = N.edges[e.val].1 := by rfl

@[simp]
theorem toNatNetwork_edgeDst (N : EncodedNetwork) (e : Fin N.edges.length) :
    N.toNatNetwork.edgeDst e = N.edges[e.val].2 := by rfl

@[simp]
theorem toNatNetwork_commSrc (N : EncodedNetwork) (h : Fin N.commodities.length) :
    N.toNatNetwork.commSrc h = N.commodities[h.val].1 := by rfl

@[simp]
theorem toNatNetwork_commDst (N : EncodedNetwork) (h : Fin N.commodities.length) :
    N.toNatNetwork.commDst h = N.commodities[h.val].2 := by rfl

/-- The finite-vertex `Network` underlying `N` when `N.ValidEndpoints` holds. -/
def toFinNetwork (N : EncodedNetwork) (hv : N.ValidEndpoints) :
    Network (Fin N.numVertices) (Fin N.edges.length) (Fin N.commodities.length) where
  edgeSrc e := ⟨N.edges[e.val].1, (hv.1 _ (List.getElem_mem e.isLt)).1⟩
  edgeDst e := ⟨N.edges[e.val].2, (hv.1 _ (List.getElem_mem e.isLt)).2⟩
  commSrc h := ⟨N.commodities[h.val].1, (hv.2 _ (List.getElem_mem h.isLt)).1⟩
  commDst h := ⟨N.commodities[h.val].2, (hv.2 _ (List.getElem_mem h.isLt)).2⟩

/-- Dynamic routability on `toNatNetwork` agrees with `toFinNetwork` under `ValidEndpoints`. -/
theorem isDynRoutable_toNatNetwork_iff (N : EncodedNetwork) (hv : N.ValidEndpoints)
    (u : Fin N.edges.length → ℝ) (d : Fin N.commodities.length → ℝ) :
    IsDynRoutable N.toNatNetwork u d ↔ IsDynRoutable (N.toFinNetwork hv) u d := by
  rw [isDynRoutable_iff, isDynRoutable_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨{
      fwd := f.fwd
      bwd := f.bwd
      fwd_nonneg := f.fwd_nonneg
      bwd_nonneg := f.bwd_nonneg
      conserve := fun h v => by
        have hc := f.conserve h v.val
        simp only [toNatNetwork, toFinNetwork, Fin.ext_iff] at hc ⊢
        exact hc
    }, fun e => by
      rw [RoutingFlow.edgeLoad_eq_sum]
      simpa only [RoutingFlow.edgeLoad_eq_sum] using hf e⟩
  · rintro ⟨f, hf⟩
    refine ⟨{
      fwd := f.fwd
      bwd := f.bwd
      fwd_nonneg := f.fwd_nonneg
      bwd_nonneg := f.bwd_nonneg
      conserve := fun h v => by
        by_cases hlt : v < N.numVertices
        · have hc := f.conserve h ⟨v, hlt⟩
          simp only [toNatNetwork, toFinNetwork, Fin.ext_iff] at hc ⊢
          exact hc
        · have hes : ∀ e : Fin N.edges.length, N.edges[e.val].1 ≠ v :=
            fun e he => hlt (he ▸ (hv.1 _ (List.getElem_mem e.isLt)).1)
          have hed : ∀ e : Fin N.edges.length, N.edges[e.val].2 ≠ v :=
            fun e he => hlt (he ▸ (hv.1 _ (List.getElem_mem e.isLt)).2)
          have hcs : N.commodities[h.val].1 ≠ v :=
            fun hc => hlt (hc ▸ (hv.2 _ (List.getElem_mem h.isLt)).1)
          have hcd : N.commodities[h.val].2 ≠ v :=
            fun hc => hlt (hc ▸ (hv.2 _ (List.getElem_mem h.isLt)).2)
          simp [toNatNetwork, hes, hed, hcs, hcd]
    }, fun e => by
      rw [RoutingFlow.edgeLoad_eq_sum]
      simpa only [RoutingFlow.edgeLoad_eq_sum] using hf e⟩

theorem dynCapSet_toNatNetwork_eq (N : EncodedNetwork) (hv : N.ValidEndpoints)
    (D : Set (Fin N.commodities.length → ℝ)) :
    dynCapSet N.toNatNetwork D = dynCapSet (N.toFinNetwork hv) D := by
  ext u
  rw [mem_dynCapSet_iff, mem_dynCapSet_iff]
  simp only [isDynRoutable_toNatNetwork_iff N hv]

end EncodedNetwork

/-! ### 2. Encoded dynamic congestion and linear-cost instances -/

/-- A binary-encoded dynamic-routing minimum-congestion instance. -/
@[ext]
structure EncodedCongestionInstance where
  /-- The underlying network. -/
  network : EncodedNetwork
  /-- Positive rational capacities `c_e` for each edge `e`. -/
  capacities : List ℚ
  /-- Extended formulation of the demand polytope `𝒟`. -/
  polytope : EncodedPolytope
  deriving DecidableEq

/-- Binary Turing-machine encoding of `EncodedCongestionInstance`. -/
@[expose] def encEncodedCongestionInstance : EncodedCongestionInstance ↪ List Bool :=
  let e := encPair encEncodedNetwork (encPair (encList encRat) encEncodedPolytope)
  ⟨fun inst => e (inst.network, inst.capacities, inst.polytope), fun i₁ i₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact EncodedCongestionInstance.ext h'.1 h'.2.1 h'.2.2⟩

theorem encEncodedCongestionInstance_apply (inst : EncodedCongestionInstance) :
    encEncodedCongestionInstance inst =
      encPair encEncodedNetwork (encPair (encList encRat) encEncodedPolytope)
        (inst.network, inst.capacities, inst.polytope) := rfl

/-- A binary-encoded dynamic-routing linear-reservation-cost instance. -/
@[ext]
structure EncodedLinearCostInstance where
  /-- The underlying network. -/
  network : EncodedNetwork
  /-- Nonnegative rational reservation costs `λ_e` for each edge `e`. -/
  costs : List ℚ
  /-- Extended formulation of the demand polytope `𝒟`. -/
  polytope : EncodedPolytope
  deriving DecidableEq

/-- Binary Turing-machine encoding of `EncodedLinearCostInstance`. -/
@[expose] def encEncodedLinearCostInstance : EncodedLinearCostInstance ↪ List Bool :=
  let e := encPair encEncodedNetwork (encPair (encList encRat) encEncodedPolytope)
  ⟨fun inst => e (inst.network, inst.costs, inst.polytope), fun i₁ i₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact EncodedLinearCostInstance.ext h'.1 h'.2.1 h'.2.2⟩

theorem encEncodedLinearCostInstance_apply (inst : EncodedLinearCostInstance) :
    encEncodedLinearCostInstance inst =
      encPair encEncodedNetwork (encPair (encList encRat) encEncodedPolytope)
        (inst.network, inst.costs, inst.polytope) := rfl

namespace EncodedCongestionInstance

/-- Edge capacity vector `c : Fin |E| → ℝ`. -/
def capacityVec (inst : EncodedCongestionInstance) (e : Fin inst.network.edges.length) : ℝ :=
  (inst.capacities.getD e.val 0 : ℝ)

theorem capacityVec_eq_getD (inst : EncodedCongestionInstance)
    (e : Fin inst.network.edges.length) :
    inst.capacityVec e = (inst.capacities.getD e.val 0 : ℝ) := by rfl

/-- Demand set on the instance's commodity index type. -/
def demandSet (inst : EncodedCongestionInstance) :
    Set (Fin inst.network.commodities.length → ℝ) :=
  inst.polytope.demandSetAt inst.network.commodities.length

theorem demandSet_eq (inst : EncodedCongestionInstance) :
    inst.demandSet = inst.polytope.demandSetAt inst.network.commodities.length := by rfl

/-- Feasible dynamic capacity reservation set `𝒰(𝒟)`. -/
def capSet (inst : EncodedCongestionInstance) : Set (Fin inst.network.edges.length → ℝ) :=
  dynCapSet inst.network.toNatNetwork inst.demandSet

theorem capSet_eq (inst : EncodedCongestionInstance) :
    inst.capSet = dynCapSet inst.network.toNatNetwork inst.demandSet := by rfl

/-- Optimal dynamic congestion `β*`. -/
noncomputable def optCongestion (inst : EncodedCongestionInstance) : ℝ :=
  minCongestion inst.capacityVec inst.capSet

theorem optCongestion_eq (inst : EncodedCongestionInstance) :
    inst.optCongestion = minCongestion inst.capacityVec inst.capSet := by rfl

/-- Pair `inst` with a rational edge-cost vector `costs` to form a linear-cost instance. -/
@[expose] def withCosts (inst : EncodedCongestionInstance) (costs : List ℚ) :
    EncodedLinearCostInstance :=
  ⟨inst.network, costs, inst.polytope⟩

@[simp]
theorem withCosts_network (inst : EncodedCongestionInstance) (costs : List ℚ) :
    (inst.withCosts costs).network = inst.network := by rfl

@[simp]
theorem withCosts_costs (inst : EncodedCongestionInstance) (costs : List ℚ) :
    (inst.withCosts costs).costs = costs := by rfl

@[simp]
theorem withCosts_polytope (inst : EncodedCongestionInstance) (costs : List ℚ) :
    (inst.withCosts costs).polytope = inst.polytope := by rfl

/-- Well-formedness of an encoded congestion instance: valid vertex indices, at least one edge,
matching positive capacities, matching commodity count, and a nonempty bounded demand polytope
whose feasible reservation set is nonempty. -/
def WellFormed (inst : EncodedCongestionInstance) : Prop :=
  inst.network.ValidEndpoints ∧
  0 < inst.network.edges.length ∧
  inst.capacities.length = inst.network.edges.length ∧
  (∀ q ∈ inst.capacities, 0 < q) ∧
  inst.polytope.numDemands = inst.network.commodities.length ∧
  inst.demandSet.Nonempty ∧
  Bornology.IsBounded inst.demandSet ∧
  inst.capSet.Nonempty

theorem wellFormed_iff (inst : EncodedCongestionInstance) :
    inst.WellFormed ↔
      inst.network.ValidEndpoints ∧
      0 < inst.network.edges.length ∧
      inst.capacities.length = inst.network.edges.length ∧
      (∀ q ∈ inst.capacities, 0 < q) ∧
      inst.polytope.numDemands = inst.network.commodities.length ∧
      inst.demandSet.Nonempty ∧
      Bornology.IsBounded inst.demandSet ∧
      inst.capSet.Nonempty :=
  Iff.rfl

theorem capacityVec_pos {inst : EncodedCongestionInstance} (hwf : inst.WellFormed)
    (e : Fin inst.network.edges.length) : 0 < inst.capacityVec e := by
  have hlt : e.val < inst.capacities.length := hwf.2.2.1.symm ▸ e.isLt
  have hmem : inst.capacities.getD e.val 0 ∈ inst.capacities := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rw [capacityVec_eq_getD]
  exact_mod_cast hwf.2.2.2.1 _ hmem

theorem isMatrixPolyhedron_capSet {inst : EncodedCongestionInstance} (hwf : inst.WellFormed) :
    IsMatrixPolyhedron inst.capSet := by
  have hv := hwf.1
  obtain ⟨S, hS, hEq⟩ :=
    inst.polytope.exists_finite_convexHull_demandSetAt
      inst.network.commodities.length hwf.2.2.2.2.2.2.1
  rw [capSet_eq, inst.network.dynCapSet_toNatNetwork_eq hv, demandSet_eq, hEq]
  exact isMatrixPolyhedron_dynCapSet_of_convexHull (inst.network.toFinNetwork hv) hS

end EncodedCongestionInstance

namespace EncodedLinearCostInstance

/-- Edge reservation cost vector `λ : Fin |E| → ℝ`. -/
def costVec (inst : EncodedLinearCostInstance) (e : Fin inst.network.edges.length) : ℝ :=
  (inst.costs.getD e.val 0 : ℝ)

theorem costVec_eq_getD (inst : EncodedLinearCostInstance)
    (e : Fin inst.network.edges.length) :
    inst.costVec e = (inst.costs.getD e.val 0 : ℝ) := by rfl

/-- Demand set on the instance's commodity index type. -/
def demandSet (inst : EncodedLinearCostInstance) :
    Set (Fin inst.network.commodities.length → ℝ) :=
  inst.polytope.demandSetAt inst.network.commodities.length

theorem demandSet_eq (inst : EncodedLinearCostInstance) :
    inst.demandSet = inst.polytope.demandSetAt inst.network.commodities.length := by rfl

/-- Feasible dynamic capacity reservation set `𝒰(𝒟)`. -/
def capSet (inst : EncodedLinearCostInstance) : Set (Fin inst.network.edges.length → ℝ) :=
  dynCapSet inst.network.toNatNetwork inst.demandSet

theorem capSet_eq (inst : EncodedLinearCostInstance) :
    inst.capSet = dynCapSet inst.network.toNatNetwork inst.demandSet := by rfl

/-- Optimal dynamic linear reservation cost. -/
noncomputable def optCost (inst : EncodedLinearCostInstance) : ℝ :=
  minLinearCost inst.costVec inst.capSet

theorem optCost_eq (inst : EncodedLinearCostInstance) :
    inst.optCost = minLinearCost inst.costVec inst.capSet := by rfl

/-- Well-formedness of an encoded linear-cost instance. -/
def WellFormed (inst : EncodedLinearCostInstance) : Prop :=
  inst.network.ValidEndpoints ∧
  0 < inst.network.edges.length ∧
  inst.costs.length = inst.network.edges.length ∧
  (∀ q ∈ inst.costs, 0 ≤ q) ∧
  inst.polytope.numDemands = inst.network.commodities.length ∧
  inst.demandSet.Nonempty ∧
  Bornology.IsBounded inst.demandSet ∧
  inst.capSet.Nonempty

theorem wellFormed_iff (inst : EncodedLinearCostInstance) :
    inst.WellFormed ↔
      inst.network.ValidEndpoints ∧
      0 < inst.network.edges.length ∧
      inst.costs.length = inst.network.edges.length ∧
      (∀ q ∈ inst.costs, 0 ≤ q) ∧
      inst.polytope.numDemands = inst.network.commodities.length ∧
      inst.demandSet.Nonempty ∧
      Bornology.IsBounded inst.demandSet ∧
      inst.capSet.Nonempty := Iff.rfl

theorem costVec_nonneg {inst : EncodedLinearCostInstance} (hwf : inst.WellFormed)
    (e : Fin inst.network.edges.length) : 0 ≤ inst.costVec e := by
  have hlt : e.val < inst.costs.length := hwf.2.2.1.symm ▸ e.isLt
  have hmem : inst.costs.getD e.val 0 ∈ inst.costs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rw [costVec_eq_getD]
  exact_mod_cast hwf.2.2.2.1 _ hmem

theorem isMatrixPolyhedron_capSet {inst : EncodedLinearCostInstance} (hwf : inst.WellFormed) :
    IsMatrixPolyhedron inst.capSet := by
  have hv := hwf.1
  obtain ⟨S, hS, hEq⟩ :=
    inst.polytope.exists_finite_convexHull_demandSetAt
      inst.network.commodities.length hwf.2.2.2.2.2.2.1
  rw [capSet_eq, inst.network.dynCapSet_toNatNetwork_eq hv, demandSet_eq, hEq]
  exact isMatrixPolyhedron_dynCapSet_of_convexHull (inst.network.toFinNetwork hv) hS

end EncodedLinearCostInstance

theorem EncodedCongestionInstance.withCosts_capSet (inst : EncodedCongestionInstance)
    (costs : List ℚ) : (inst.withCosts costs).capSet = inst.capSet := by
  rfl

theorem EncodedCongestionInstance.wellFormed_withCosts {inst : EncodedCongestionInstance}
    (hwf : inst.WellFormed) {costs : List ℚ} (hlen : costs.length = inst.network.edges.length)
    (hnn : ∀ q ∈ costs, 0 ≤ q) : (inst.withCosts costs).WellFormed :=
  ⟨hwf.1, hwf.2.1, hlen, hnn, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2⟩

/-! ### 3. Encoded two-path-restricted instances -/

/-- Decode a list of `(edgeIndex, reversed)` steps into oriented edges of `Fin m`, dropping
out-of-range indices (which are ruled out by `ValidEncodedPaths`). -/
def decodeOrientedPath (m : ℕ) (P : List (ℕ × Bool)) : List (Fin m × Bool) :=
  P.filterMap fun eb => if h : eb.1 < m then some (⟨eb.1, h⟩, eb.2) else none

@[simp]
theorem decodeOrientedPath_nil (m : ℕ) : decodeOrientedPath m [] = [] := by rfl

@[simp]
theorem decodeOrientedPath_cons (m : ℕ) (eb : ℕ × Bool) (rest : List (ℕ × Bool)) :
    decodeOrientedPath m (eb :: rest) =
      if h : eb.1 < m then (⟨eb.1, h⟩, eb.2) :: decodeOrientedPath m rest
      else decodeOrientedPath m rest := by
  unfold decodeOrientedPath
  split_ifs with h <;> simp [h]

theorem decodeOrientedPath_length_le (m : ℕ) (P : List (ℕ × Bool)) :
    (decodeOrientedPath m P).length ≤ P.length :=
  List.length_filterMap_le _ _

/-- Decode a per-commodity list of paths into a path system on `N`. -/
def decodePathSystem (N : EncodedNetwork) (paths : List (List (List (ℕ × Bool))))
    (h : Fin N.commodities.length) : List (List (Fin N.edges.length × Bool)) :=
  (paths.getD h.val []).map (decodeOrientedPath N.edges.length)

theorem decodePathSystem_eq_map (N : EncodedNetwork) (paths : List (List (List (ℕ × Bool))))
    (h : Fin N.commodities.length) :
    decodePathSystem N paths h =
      (paths.getD h.val []).map (decodeOrientedPath N.edges.length) := by rfl

/-- Validity of an encoded path list with respect to `N`: length matches `commodities`, every
commodity has at most `maxPaths` allowed paths, every step references a valid edge index, and
every decoded path connects `commSrc h` to `commDst h`. -/
def ValidEncodedPaths (N : EncodedNetwork) (paths : List (List (List (ℕ × Bool))))
    (maxPaths : ℕ) : Prop :=
  paths.length = N.commodities.length ∧
  (∀ ps ∈ paths, ps.length ≤ maxPaths) ∧
  (∀ ps ∈ paths, ∀ P ∈ ps, ∀ eb ∈ P, eb.1 < N.edges.length) ∧
  ValidPathSystem N.toNatNetwork (decodePathSystem N paths)

theorem validEncodedPaths_iff (N : EncodedNetwork) (paths : List (List (List (ℕ × Bool))))
    (maxPaths : ℕ) :
    ValidEncodedPaths N paths maxPaths ↔
      paths.length = N.commodities.length ∧
      (∀ ps ∈ paths, ps.length ≤ maxPaths) ∧
      (∀ ps ∈ paths, ∀ P ∈ ps, ∀ eb ∈ P, eb.1 < N.edges.length) ∧
      ValidPathSystem N.toNatNetwork (decodePathSystem N paths) :=
  Iff.rfl

/-- A binary-encoded two-path-restricted minimum-congestion instance. -/
@[ext]
structure EncodedTwoPathCongestionInstance where
  /-- The underlying network. -/
  network : EncodedNetwork
  /-- Positive rational capacities `c_e`. -/
  capacities : List ℚ
  /-- At most 2 allowed paths per commodity. -/
  paths : List (List (List (ℕ × Bool)))
  /-- Extended formulation of the demand polytope `𝒟`. -/
  polytope : EncodedPolytope
  deriving DecidableEq

/-- Binary Turing-machine encoding of `EncodedTwoPathCongestionInstance`. -/
@[expose] def encEncodedTwoPathCongestionInstance : EncodedTwoPathCongestionInstance ↪ List Bool :=
  let e := encPair encEncodedNetwork
    (encPair (encList encRat)
      (encPair (encList (encList (encList (encPair encNat encBool)))) encEncodedPolytope))
  ⟨fun inst => e (inst.network, inst.capacities, inst.paths, inst.polytope), fun i₁ i₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact EncodedTwoPathCongestionInstance.ext h'.1 h'.2.1 h'.2.2.1 h'.2.2.2⟩

theorem encEncodedTwoPathCongestionInstance_apply (inst : EncodedTwoPathCongestionInstance) :
    encEncodedTwoPathCongestionInstance inst =
      encPair encEncodedNetwork
        (encPair (encList encRat)
          (encPair (encList (encList (encList (encPair encNat encBool)))) encEncodedPolytope))
        (inst.network, inst.capacities, inst.paths, inst.polytope) := rfl

/-- A binary-encoded two-path-restricted linear-reservation-cost instance. -/
@[ext]
structure EncodedTwoPathLinearCostInstance where
  /-- The underlying network. -/
  network : EncodedNetwork
  /-- Nonnegative rational reservation costs `λ_e`. -/
  costs : List ℚ
  /-- At most 2 allowed paths per commodity. -/
  paths : List (List (List (ℕ × Bool)))
  /-- Extended formulation of the demand polytope `𝒟`. -/
  polytope : EncodedPolytope
  deriving DecidableEq

/-- Binary Turing-machine encoding of `EncodedTwoPathLinearCostInstance`. -/
@[expose] def encEncodedTwoPathLinearCostInstance : EncodedTwoPathLinearCostInstance ↪ List Bool :=
  let e := encPair encEncodedNetwork
    (encPair (encList encRat)
      (encPair (encList (encList (encList (encPair encNat encBool)))) encEncodedPolytope))
  ⟨fun inst => e (inst.network, inst.costs, inst.paths, inst.polytope), fun i₁ i₂ h => by
    have h' := e.injective h
    simp only [Prod.mk.injEq] at h'
    exact EncodedTwoPathLinearCostInstance.ext h'.1 h'.2.1 h'.2.2.1 h'.2.2.2⟩

theorem encEncodedTwoPathLinearCostInstance_apply (inst : EncodedTwoPathLinearCostInstance) :
    encEncodedTwoPathLinearCostInstance inst =
      encPair encEncodedNetwork
        (encPair (encList encRat)
          (encPair (encList (encList (encList (encPair encNat encBool)))) encEncodedPolytope))
        (inst.network, inst.costs, inst.paths, inst.polytope) := rfl

namespace EncodedTwoPathCongestionInstance

/-- Edge capacity vector `c : Fin |E| → ℝ`. -/
def capacityVec (inst : EncodedTwoPathCongestionInstance)
    (e : Fin inst.network.edges.length) : ℝ :=
  (inst.capacities.getD e.val 0 : ℝ)

theorem capacityVec_eq_getD (inst : EncodedTwoPathCongestionInstance)
    (e : Fin inst.network.edges.length) :
    inst.capacityVec e = (inst.capacities.getD e.val 0 : ℝ) := by rfl

/-- Demand set `𝒟` of the encoded two-path congestion instance. -/
def demandSet (inst : EncodedTwoPathCongestionInstance) :
    Set (Fin inst.network.commodities.length → ℝ) :=
  inst.polytope.demandSetAt inst.network.commodities.length

theorem demandSet_eq (inst : EncodedTwoPathCongestionInstance) :
    inst.demandSet = inst.polytope.demandSetAt inst.network.commodities.length := by rfl

/-- Feasible two-path-restricted capacity set `𝒰_P(𝒟)`. -/
def capSet (inst : EncodedTwoPathCongestionInstance) :
    Set (Fin inst.network.edges.length → ℝ) :=
  pathCapSet inst.network.toNatNetwork (decodePathSystem inst.network inst.paths) inst.demandSet

theorem capSet_eq (inst : EncodedTwoPathCongestionInstance) :
    inst.capSet =
      pathCapSet inst.network.toNatNetwork (decodePathSystem inst.network inst.paths)
        inst.demandSet := by rfl

/-- Optimal two-path-restricted minimum congestion `β*`. -/
noncomputable def optCongestion (inst : EncodedTwoPathCongestionInstance) : ℝ :=
  minCongestion inst.capacityVec inst.capSet

theorem optCongestion_eq (inst : EncodedTwoPathCongestionInstance) :
    inst.optCongestion = minCongestion inst.capacityVec inst.capSet := by rfl

/-- Replace edge capacities with reservation `costs` to form a two-path linear-cost instance. -/
@[expose] def withCosts (inst : EncodedTwoPathCongestionInstance) (costs : List ℚ) :
    EncodedTwoPathLinearCostInstance :=
  ⟨inst.network, costs, inst.paths, inst.polytope⟩

@[simp]
theorem withCosts_network (inst : EncodedTwoPathCongestionInstance) (costs : List ℚ) :
    (inst.withCosts costs).network = inst.network := by rfl

@[simp]
theorem withCosts_costs (inst : EncodedTwoPathCongestionInstance) (costs : List ℚ) :
    (inst.withCosts costs).costs = costs := by rfl

@[simp]
theorem withCosts_paths (inst : EncodedTwoPathCongestionInstance) (costs : List ℚ) :
    (inst.withCosts costs).paths = inst.paths := by rfl

@[simp]
theorem withCosts_polytope (inst : EncodedTwoPathCongestionInstance) (costs : List ℚ) :
    (inst.withCosts costs).polytope = inst.polytope := by rfl

/-- Well-formedness predicate for a two-path-restricted congestion instance. -/
def WellFormed (inst : EncodedTwoPathCongestionInstance) : Prop :=
  inst.network.ValidEndpoints ∧
  0 < inst.network.edges.length ∧
  inst.capacities.length = inst.network.edges.length ∧
  (∀ q ∈ inst.capacities, 0 < q) ∧
  ValidEncodedPaths inst.network inst.paths 2 ∧
  inst.polytope.numDemands = inst.network.commodities.length ∧
  inst.demandSet.Nonempty ∧
  Bornology.IsBounded inst.demandSet ∧
  inst.capSet.Nonempty

theorem wellFormed_iff (inst : EncodedTwoPathCongestionInstance) :
    inst.WellFormed ↔
      inst.network.ValidEndpoints ∧
      0 < inst.network.edges.length ∧
      inst.capacities.length = inst.network.edges.length ∧
      (∀ q ∈ inst.capacities, 0 < q) ∧
      ValidEncodedPaths inst.network inst.paths 2 ∧
      inst.polytope.numDemands = inst.network.commodities.length ∧
      inst.demandSet.Nonempty ∧
      Bornology.IsBounded inst.demandSet ∧
      inst.capSet.Nonempty :=
  Iff.rfl

theorem capacityVec_pos {inst : EncodedTwoPathCongestionInstance} (hwf : inst.WellFormed)
    (e : Fin inst.network.edges.length) : 0 < inst.capacityVec e := by
  have hlt : e.val < inst.capacities.length := hwf.2.2.1.symm ▸ e.isLt
  have hmem : inst.capacities.getD e.val 0 ∈ inst.capacities := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rw [capacityVec_eq_getD]
  exact_mod_cast hwf.2.2.2.1 _ hmem

theorem isMatrixPolyhedron_capSet {inst : EncodedTwoPathCongestionInstance}
    (hwf : inst.WellFormed) : IsMatrixPolyhedron inst.capSet := by
  obtain ⟨S, hS, hEq⟩ :=
    inst.polytope.exists_finite_convexHull_demandSetAt inst.network.commodities.length
      hwf.2.2.2.2.2.2.2.1
  rw [capSet, demandSet, hEq]
  exact isMatrixPolyhedron_pathCapSet_of_convexHull inst.network.toNatNetwork
    (decodePathSystem inst.network inst.paths) hS

end EncodedTwoPathCongestionInstance

namespace EncodedTwoPathLinearCostInstance

/-- Edge reservation cost vector `λ : Fin |E| → ℝ`. -/
def costVec (inst : EncodedTwoPathLinearCostInstance)
    (e : Fin inst.network.edges.length) : ℝ :=
  (inst.costs.getD e.val 0 : ℝ)

theorem costVec_eq_getD (inst : EncodedTwoPathLinearCostInstance)
    (e : Fin inst.network.edges.length) :
    inst.costVec e = (inst.costs.getD e.val 0 : ℝ) := by rfl

/-- Demand set `𝒟` of the encoded two-path linear-cost instance. -/
def demandSet (inst : EncodedTwoPathLinearCostInstance) :
    Set (Fin inst.network.commodities.length → ℝ) :=
  inst.polytope.demandSetAt inst.network.commodities.length

theorem demandSet_eq (inst : EncodedTwoPathLinearCostInstance) :
    inst.demandSet = inst.polytope.demandSetAt inst.network.commodities.length := by rfl

/-- Feasible two-path-restricted capacity set `𝒰_P(𝒟)`. -/
def capSet (inst : EncodedTwoPathLinearCostInstance) :
    Set (Fin inst.network.edges.length → ℝ) :=
  pathCapSet inst.network.toNatNetwork (decodePathSystem inst.network inst.paths) inst.demandSet

theorem capSet_eq (inst : EncodedTwoPathLinearCostInstance) :
    inst.capSet =
      pathCapSet inst.network.toNatNetwork (decodePathSystem inst.network inst.paths)
        inst.demandSet := by rfl

/-- Optimal two-path-restricted minimum linear reservation cost `c*`. -/
noncomputable def optCost (inst : EncodedTwoPathLinearCostInstance) : ℝ :=
  minLinearCost inst.costVec inst.capSet

theorem optCost_eq (inst : EncodedTwoPathLinearCostInstance) :
    inst.optCost = minLinearCost inst.costVec inst.capSet := by rfl

/-- Well-formedness predicate for a two-path-restricted linear-cost instance. -/
def WellFormed (inst : EncodedTwoPathLinearCostInstance) : Prop :=
  inst.network.ValidEndpoints ∧
  0 < inst.network.edges.length ∧
  inst.costs.length = inst.network.edges.length ∧
  (∀ q ∈ inst.costs, 0 ≤ q) ∧
  ValidEncodedPaths inst.network inst.paths 2 ∧
  inst.polytope.numDemands = inst.network.commodities.length ∧
  inst.demandSet.Nonempty ∧
  Bornology.IsBounded inst.demandSet ∧
  inst.capSet.Nonempty

theorem wellFormed_iff (inst : EncodedTwoPathLinearCostInstance) :
    inst.WellFormed ↔
      inst.network.ValidEndpoints ∧
      0 < inst.network.edges.length ∧
      inst.costs.length = inst.network.edges.length ∧
      (∀ q ∈ inst.costs, 0 ≤ q) ∧
      ValidEncodedPaths inst.network inst.paths 2 ∧
      inst.polytope.numDemands = inst.network.commodities.length ∧
      inst.demandSet.Nonempty ∧
      Bornology.IsBounded inst.demandSet ∧
      inst.capSet.Nonempty :=
  Iff.rfl

theorem costVec_nonneg {inst : EncodedTwoPathLinearCostInstance} (hwf : inst.WellFormed)
    (e : Fin inst.network.edges.length) : 0 ≤ inst.costVec e := by
  have hlt : e.val < inst.costs.length := hwf.2.2.1.symm ▸ e.isLt
  have hmem : inst.costs.getD e.val 0 ∈ inst.costs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  rw [costVec_eq_getD]
  exact_mod_cast hwf.2.2.2.1 _ hmem

theorem isMatrixPolyhedron_capSet {inst : EncodedTwoPathLinearCostInstance}
    (hwf : inst.WellFormed) : IsMatrixPolyhedron inst.capSet := by
  obtain ⟨S, hS, hEq⟩ :=
    inst.polytope.exists_finite_convexHull_demandSetAt inst.network.commodities.length
      hwf.2.2.2.2.2.2.2.1
  rw [capSet, demandSet, hEq]
  exact isMatrixPolyhedron_pathCapSet_of_convexHull inst.network.toNatNetwork
    (decodePathSystem inst.network inst.paths) hS

end EncodedTwoPathLinearCostInstance

theorem EncodedTwoPathCongestionInstance.withCosts_capSet
    (inst : EncodedTwoPathCongestionInstance) (costs : List ℚ) :
    (inst.withCosts costs).capSet = inst.capSet := by
  rfl

theorem EncodedTwoPathCongestionInstance.wellFormed_withCosts
    {inst : EncodedTwoPathCongestionInstance} (hwf : inst.WellFormed) {costs : List ℚ}
    (hlen : costs.length = inst.network.edges.length) (hnn : ∀ q ∈ costs, 0 ≤ q) :
    (inst.withCosts costs).WellFormed :=
  ⟨hwf.1, hwf.2.1, hlen, hnn, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
    hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2⟩

/-! ### 4. Approximation-algorithm contracts -/

/-- `alg` is an `α`-approximation algorithm for dynamic minimum-congestion robust network design. -/
def IsCongestionApprox (alg : EncodedCongestionInstance → ℚ)
    (α : EncodedCongestionInstance → ℝ) : Prop :=
  ∀ inst : EncodedCongestionInstance, inst.WellFormed →
    inst.optCongestion ≤ (alg inst : ℝ) ∧ (alg inst : ℝ) ≤ α inst * inst.optCongestion

theorem isCongestionApprox_iff {alg : EncodedCongestionInstance → ℚ}
    {α : EncodedCongestionInstance → ℝ} :
    IsCongestionApprox alg α ↔
      ∀ inst : EncodedCongestionInstance, inst.WellFormed →
        inst.optCongestion ≤ (alg inst : ℝ) ∧ (alg inst : ℝ) ≤ α inst * inst.optCongestion :=
  Iff.rfl

/-- `alg` is an `α`-approximation algorithm for dynamic linear-cost robust network design,
returning a feasible capacity reservation vector `u ∈ 𝒰(𝒟)`. -/
def IsLinearCostVectorApprox (alg : EncodedLinearCostInstance → List ℚ)
    (α : EncodedLinearCostInstance → ℝ) : Prop :=
  ∀ inst : EncodedLinearCostInstance, inst.WellFormed →
    (alg inst).length = inst.network.edges.length ∧
    (fun e : Fin inst.network.edges.length => ((alg inst).getD e.val 0 : ℝ)) ∈ inst.capSet ∧
    (∑ e : Fin inst.network.edges.length,
      inst.costVec e * ((alg inst).getD e.val 0 : ℝ)) ≤ α inst * inst.optCost

theorem isLinearCostVectorApprox_iff {alg : EncodedLinearCostInstance → List ℚ}
    {α : EncodedLinearCostInstance → ℝ} :
    IsLinearCostVectorApprox alg α ↔
      ∀ inst : EncodedLinearCostInstance, inst.WellFormed →
        (alg inst).length = inst.network.edges.length ∧
        (fun e : Fin inst.network.edges.length => ((alg inst).getD e.val 0 : ℝ)) ∈ inst.capSet ∧
        (∑ e : Fin inst.network.edges.length,
          inst.costVec e * ((alg inst).getD e.val 0 : ℝ)) ≤ α inst * inst.optCost :=
  Iff.rfl

/-- `alg` is an `α`-approximation algorithm for two-path-restricted minimum congestion. -/
def IsTwoPathCongestionApprox (alg : EncodedTwoPathCongestionInstance → ℚ)
    (α : EncodedTwoPathCongestionInstance → ℝ) : Prop :=
  ∀ inst : EncodedTwoPathCongestionInstance, inst.WellFormed →
    inst.optCongestion ≤ (alg inst : ℝ) ∧ (alg inst : ℝ) ≤ α inst * inst.optCongestion

theorem isTwoPathCongestionApprox_iff {alg : EncodedTwoPathCongestionInstance → ℚ}
    {α : EncodedTwoPathCongestionInstance → ℝ} :
    IsTwoPathCongestionApprox alg α ↔
      ∀ inst : EncodedTwoPathCongestionInstance, inst.WellFormed →
        inst.optCongestion ≤ (alg inst : ℝ) ∧ (alg inst : ℝ) ≤ α inst * inst.optCongestion :=
  Iff.rfl

/-- `alg` is an `α`-approximation algorithm for two-path-restricted linear reservation cost. -/
def IsTwoPathLinearCostVectorApprox (alg : EncodedTwoPathLinearCostInstance → List ℚ)
    (α : EncodedTwoPathLinearCostInstance → ℝ) : Prop :=
  ∀ inst : EncodedTwoPathLinearCostInstance, inst.WellFormed →
    (alg inst).length = inst.network.edges.length ∧
    (fun e : Fin inst.network.edges.length => ((alg inst).getD e.val 0 : ℝ)) ∈ inst.capSet ∧
    (∑ e : Fin inst.network.edges.length,
      inst.costVec e * ((alg inst).getD e.val 0 : ℝ)) ≤ α inst * inst.optCost

theorem isTwoPathLinearCostVectorApprox_iff {alg : EncodedTwoPathLinearCostInstance → List ℚ}
    {α : EncodedTwoPathLinearCostInstance → ℝ} :
    IsTwoPathLinearCostVectorApprox alg α ↔
      ∀ inst : EncodedTwoPathLinearCostInstance, inst.WellFormed →
        (alg inst).length = inst.network.edges.length ∧
        (fun e : Fin inst.network.edges.length => ((alg inst).getD e.val 0 : ℝ)) ∈ inst.capSet ∧
        (∑ e : Fin inst.network.edges.length,
          inst.costVec e * ((alg inst).getD e.val 0 : ℝ)) ≤ α inst * inst.optCost :=
  Iff.rfl

/-! ### 5. Private non-vacuity and sharpness witnesses -/

private example : ∃ inst : EncodedCongestionInstance,
    inst.WellFormed ∧ inst.optCongestion = 1 := by
  let N : EncodedNetwork := ⟨2, [(0, 1)], [(0, 1)]⟩
  let P : EncodedPolytope := ⟨1, 0, [⟨[1], 1⟩, ⟨[-1], -1⟩]⟩
  let inst : EncodedCongestionInstance := ⟨N, [1], P⟩
  have hdemand : inst.demandSet = {fun _ => (1 : ℝ)} := by
    ext d
    rw [EncodedCongestionInstance.demandSet_eq, EncodedPolytope.mem_demandSetAt_iff]
    dsimp only [inst, N, P]
    simp only [Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hd0, w, h⟩
      have h1 := h ⟨[1], 1⟩ (Or.inl rfl)
      have h2 := h ⟨[-1], -1⟩ (Or.inr rfl)
      simp only [List.length_cons, List.length_nil, zero_add, Fin.sum_univ_zero, add_zero] at h1 h2
      have h1' : (1 : ℝ) * d ⟨0, by simp [inst, N]⟩ ≤ 1 := by
        simpa [Fin.sum_univ_one] using h1
      have h2' : (-1 : ℝ) * d ⟨0, by simp [inst, N]⟩ ≤ -1 := by
        simpa [Fin.sum_univ_one] using h2
      ext i
      fin_cases i
      linarith
    · rintro rfl
      refine ⟨fun _ => zero_le_one, Fin.elim0, ?_⟩
      rintro c (rfl | rfl) <;> simp
  have hu1 : (fun _ : Fin inst.network.edges.length => (1 : ℝ)) ∈ inst.capSet := by
    rw [EncodedCongestionInstance.capSet_eq, mem_dynCapSet_iff]
    refine ⟨fun _ => zero_le_one, fun d hd => ?_⟩
    rw [hdemand] at hd; rcases hd with rfl
    rw [isDynRoutable_iff]
    refine ⟨{
      fwd := fun _ _ => 1
      bwd := fun _ _ => 0
      fwd_nonneg := fun _ _ => zero_le_one
      bwd_nonneg := fun _ _ => le_rfl
      conserve := fun h v => by
        dsimp only [inst, N] at h ⊢
        fin_cases h; simp [EncodedNetwork.toNatNetwork, N]
    }, fun e => by
      dsimp only [inst, N] at e ⊢
      fin_cases e; rw [RoutingFlow.edgeLoad_eq_sum]; simp⟩
  have hwf : inst.WellFormed := by
    refine ⟨⟨?_, ?_⟩, by decide, by decide, ?_, rfl, ?_, ?_, ⟨_, hu1⟩⟩
    · intro e he
      simp only [inst, N, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl; dsimp only [inst, N]; omega
    · intro h hh
      simp only [inst, N, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl; dsimp only [inst, N]; omega
    · intro q hq
      simp only [inst, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl; norm_num
    · rw [hdemand]; exact Set.singleton_nonempty _
    · rw [hdemand]; exact Bornology.isBounded_singleton
  refine ⟨inst, hwf, le_antisymm ?_ ?_⟩
  · rw [EncodedCongestionInstance.optCongestion_eq]
    refine minCongestion_le zero_le_one hu1 fun e => ?_
    dsimp only [inst, N] at e ⊢
    fin_cases e; simp [EncodedCongestionInstance.capacityVec_eq_getD]
  · rw [EncodedCongestionInstance.optCongestion_eq, minCongestion_eq_sInf]
    refine le_csInf (primalCongestionSet_nonempty
      (EncodedCongestionInstance.capacityVec_pos hwf) hwf.2.2.2.2.2.2.2) ?_
    rintro β ⟨_, u, hu, hle⟩
    have hrout : IsDynRoutable N.toNatNetwork u (fun _ => 1) := by
      have hd : (fun _ : Fin 1 => (1 : ℝ)) ∈ inst.demandSet := by rw [hdemand]; rfl
      exact (mem_dynCapSet_iff.mp hu).2 _ hd
    have hcut := hrout.cut_lower_bound {0}
    simp [EncodedNetwork.toNatNetwork, N] at hcut
    have hle0 := hle 0
    simp [EncodedCongestionInstance.capacityVec_eq_getD, inst] at hle0
    linarith

private example : ∃ inst : EncodedCongestionInstance, ¬inst.WellFormed :=
  ⟨⟨⟨0, [], []⟩, [], ⟨0, 0, []⟩⟩, fun h => by simp [EncodedCongestionInstance.WellFormed] at h⟩

end RobustNetwork

end PaperLib
