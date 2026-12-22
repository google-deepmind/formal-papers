module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Infinitesimal Homeostasis in Single-Input Single-Output Networks

This module establishes the foundational graph-theoretic and analytic machinery for infinitesimal
homeostasis in single-input single-output (SISO) coupled ODE networks on finite vertex types:

1. **Directed network structure and SISO node classification**:
   downstream reachability `Dynamics.IsDownstream`, upstream reachability `Dynamics.IsUpstream`,
   the SISO core predicate `Dynamics.IsCoreSISO`, core vertex set `Dynamics.coreVertexSet`,
   induced core subnetwork `Dynamics.coreSubnetworkSISO`, regulatory subnetwork
   `Dynamics.regulatorySubnetwork`, simple paths `Dynamics.IsSimplePath`, input-output paths
   `Dynamics.IsIOPath`, and the partition of nodes into simple (`Dynamics.IsSimpleNode`),
   appendage (`Dynamics.IsAppendageNode`), and super-simple (`Dynamics.IsSuperSimpleNode`) nodes,
   including IO-path extraction from downstream reachability, core closure of the core subnetwork,
   cut-vertex separation criteria for appendage nodes, and degeneracy when input equals output.
2. **Admissible SISO ODE systems, homeostasis matrix, and Cramer's rule**:
   spatial Jacobian `Dynamics.spatialJacobian`, input sensitivity `Dynamics.inputSensitivity`,
   digraph-matrix compatibility `Dynamics.IsMatrixCompatible`, admissible SISO vector fields
   `Dynamics.IsAdmissibleSISO`, linear stability `Dynamics.IsLinearlyStableMatrix` and
   nonsingularity, the rectangular and square SISO homeostasis matrices
   `Dynamics.sisoHomeostasisRect` and `Dynamics.sisoHomeostasisMatrix`, algebraic Cramer's rule
   (`Dynamics.cramer_updateCol_eq_sign_mul_sisoHomeostasisMatrix`), implicit-function equilibrium
   continuation (`Dynamics.exists_implicitEq_and_cramer_siso`), and the infinitesimal homeostasis
   determinant criterion `Dynamics.deriv_output_eq_zero_iff_det_sisoHomeostasisMatrix`.

## Main declarations

- `Dynamics.IsDownstream`, `Dynamics.IsUpstream`, `Dynamics.IsCoreSISO`,
  `Dynamics.coreVertexSet`, `Dynamics.coreSubnetworkSISO`, `Dynamics.regulatorySubnetwork`,
  `Dynamics.IsSimplePath`, `Dynamics.IsIOPath`, `Dynamics.IsSimpleNode`,
  `Dynamics.IsAppendageNode`, `Dynamics.IsSuperSimpleNode`
- `Dynamics.exists_isIOPath_of_isDownstream`, `Dynamics.isCoreSISO_coreSubnetworkSISO`,
  `Dynamics.isSuperSimpleNode_input`, `Dynamics.isSuperSimpleNode_output`,
  `Dynamics.isAppendageNode_of_cut_separates`, `Dynamics.isAppendageNode_self`
- `Dynamics.spatialJacobian`, `Dynamics.inputSensitivity`, `Dynamics.IsMatrixCompatible`,
  `Dynamics.IsAdmissibleSISO`, `Dynamics.IsLinearlyStableMatrix`,
  `Dynamics.det_ne_zero_of_isLinearlyStableMatrix`, `Dynamics.sisoColEquiv`,
  `Dynamics.sisoHomeostasisRect`, `Dynamics.sisoHomeostasisMatrix`,
  `Dynamics.det_sisoHomeostasisRect_eq_sign_mul`,
  `Dynamics.cramer_updateCol_eq_sign_mul_sisoHomeostasisMatrix`,
  `Dynamics.exists_implicitEq_and_cramer_siso`,
  `Dynamics.deriv_output_eq_zero_iff_det_sisoHomeostasisMatrix`

## References

* Xinni Lin, Fernando Antoneli, Yangyang Wang, *Automated Classification of Homeostasis
  Structure in Input-Output Networks*, arXiv:2603.08882 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset Function Matrix Relation
open scoped Topology

namespace Dynamics


section NetworkStructure
variable {V : Type*}

/-- Vertex `v` is downstream from `u` in `G` if there is a directed walk of zero or more steps
from `u` to `v` in `G`. -/
@[expose]
def IsDownstream (G : Digraph V) (u v : V) : Prop :=
  ReflTransGen G.Adj u v

/-- Definitional unfolding of `Dynamics.IsDownstream`. -/
lemma isDownstream_def (G : Digraph V) (u v : V) :
    IsDownstream G u v = ReflTransGen G.Adj u v := rfl

/-- Characterization of `Dynamics.IsDownstream`. -/
@[simp, grind =] theorem isDownstream_iff {G : Digraph V} {u v : V} :
    IsDownstream G u v ↔ ReflTransGen G.Adj u v := .rfl

/-- Every vertex is downstream from itself. -/
theorem isDownstream_refl (G : Digraph V) (v : V) : IsDownstream G v v :=
  ReflTransGen.refl

/-- Downstream reachability is transitive. -/
theorem IsDownstream.trans {G : Digraph V} {u v w : V}
    (huv : IsDownstream G u v) (hvw : IsDownstream G v w) : IsDownstream G u w :=
  ReflTransGen.trans huv hvw

/-- Every arc `(u, v)` makes `v` downstream from `u`. -/
theorem isDownstream_of_adj {G : Digraph V} {u v : V} (h : G.Adj u v) :
    IsDownstream G u v :=
  ReflTransGen.single h

/-- Vertex `v` is upstream from `u` in `G` (meaning `u` is downstream from `v`, i.e., `v` can
reach `u` in `G`). -/
@[expose]
def IsUpstream (G : Digraph V) (u v : V) : Prop :=
  IsDownstream G v u

/-- Definitional unfolding of `Dynamics.IsUpstream`. -/
lemma isUpstream_def (G : Digraph V) (u v : V) :
    IsUpstream G u v = IsDownstream G v u := rfl

/-- Characterization of `Dynamics.IsUpstream`. -/
@[simp, grind =] theorem isUpstream_iff {G : Digraph V} {u v : V} :
    IsUpstream G u v ↔ IsDownstream G v u := .rfl

/-- Every vertex is upstream from itself. -/
theorem isUpstream_refl (G : Digraph V) (v : V) : IsUpstream G v v :=
  ReflTransGen.refl

/-- Upstream reachability is transitive. -/
theorem IsUpstream.trans {G : Digraph V} {u v w : V}
    (huv : IsUpstream G u v) (hvw : IsUpstream G v w) : IsUpstream G u w :=
  ReflTransGen.trans hvw huv

/-- Every arc `(v, u)` makes `v` upstream from `u`. -/
theorem isUpstream_of_adj {G : Digraph V} {u v : V} (h : G.Adj v u) :
    IsUpstream G u v :=
  ReflTransGen.single h

/-- A digraph `G` with input `ι` and output `o` is a SISO core network if every vertex is both
downstream from `ι` and upstream from `o`. -/
@[expose]
def IsCoreSISO (G : Digraph V) (ι o : V) : Prop :=
  ∀ v : V, IsDownstream G ι v ∧ IsUpstream G o v

/-- Definitional unfolding of `Dynamics.IsCoreSISO`. -/
lemma isCoreSISO_def (G : Digraph V) (ι o : V) :
    IsCoreSISO G ι o = ∀ v : V, IsDownstream G ι v ∧ IsUpstream G o v := rfl

/-- Characterization of `Dynamics.IsCoreSISO`. -/
theorem isCoreSISO_iff {G : Digraph V} {ι o : V} :
    IsCoreSISO G ι o ↔ ∀ v : V, IsDownstream G ι v ∧ IsUpstream G o v := .rfl

/-- The core vertex set of a SISO network `(G, ι, o)`, consisting of all vertices both downstream
from `ι` and upstream from `o`. -/
@[expose]
def coreVertexSet (G : Digraph V) (ι o : V) : Set V :=
  {v : V | IsDownstream G ι v ∧ IsUpstream G o v}

/-- Definitional unfolding of `Dynamics.coreVertexSet`. -/
lemma coreVertexSet_def (G : Digraph V) (ι o : V) :
    coreVertexSet G ι o = {v : V | IsDownstream G ι v ∧ IsUpstream G o v} := rfl

/-- Membership characterization for `Dynamics.coreVertexSet`. -/
@[simp, grind =] theorem mem_coreVertexSet {G : Digraph V} {ι o v : V} :
    v ∈ coreVertexSet G ι o ↔ IsDownstream G ι v ∧ IsUpstream G o v := .rfl

/-- The core subnetwork of `(G, ι, o)`, induced on `coreVertexSet G ι o`. -/
@[expose]
def coreSubnetworkSISO (G : Digraph V) (ι o : V) : Digraph (coreVertexSet G ι o) :=
  G.induce (coreVertexSet G ι o)

/-- Definitional unfolding of `Dynamics.coreSubnetworkSISO`. -/
lemma coreSubnetworkSISO_def (G : Digraph V) (ι o : V) :
    coreSubnetworkSISO G ι o = G.induce (coreVertexSet G ι o) := rfl

/-- Adjacency characterization for `Dynamics.coreSubnetworkSISO`. -/
@[simp, grind =] theorem coreSubnetworkSISO_adj {G : Digraph V} {ι o : V}
    {u v : coreVertexSet G ι o} :
    (coreSubnetworkSISO G ι o).Adj u v ↔ G.Adj u.val v.val := Digraph.induce_adj

/-- The regulatory subnetwork of `(G, ι)`, induced on all vertices other than the input `ι`. -/
@[expose]
def regulatorySubnetwork (G : Digraph V) (ι : V) : Digraph {v : V // v ≠ ι} :=
  G.induce {v : V | v ≠ ι}

/-- Definitional unfolding of `Dynamics.regulatorySubnetwork`. -/
lemma regulatorySubnetwork_def (G : Digraph V) (ι : V) :
    regulatorySubnetwork G ι = G.induce {v : V | v ≠ ι} := rfl

/-- Adjacency characterization for `Dynamics.regulatorySubnetwork`. -/
@[simp, grind =] theorem regulatorySubnetwork_adj {G : Digraph V} {ι : V}
    {u v : {v : V // v ≠ ι}} :
    (regulatorySubnetwork G ι).Adj u v ↔ G.Adj u.val v.val := Digraph.induce_adj

/-- A simple directed path in `G` is a nonempty duplicate-free vertex list chained by `G.Adj`. -/
@[expose]
def IsSimplePath (G : Digraph V) (P : List V) : Prop :=
  G.IsDirectedPath P

/-- Definitional unfolding of `Dynamics.IsSimplePath`. -/
lemma isSimplePath_def (G : Digraph V) (P : List V) :
    IsSimplePath G P = G.IsDirectedPath P := rfl

/-- Characterization of `Dynamics.IsSimplePath`. -/
@[simp, grind =] theorem isSimplePath_iff {G : Digraph V} {P : List V} :
    IsSimplePath G P ↔ G.IsDirectedPath P := .rfl

/-- An `ιo`-simple path in `G` is a simple directed path from `ι` to `o` of length at least `2`
(so `ι ≠ o`). -/
@[expose]
def IsIOPath (G : Digraph V) (ι o : V) (P : List V) : Prop :=
  G.IsDirectedPathFromTo P ι o ∧ 2 ≤ P.length

/-- Definitional unfolding of `Dynamics.IsIOPath`. -/
lemma isIOPath_def (G : Digraph V) (ι o : V) (P : List V) :
    IsIOPath G ι o P = (G.IsDirectedPathFromTo P ι o ∧ 2 ≤ P.length) := rfl

/-- Characterization of `Dynamics.IsIOPath`. -/
@[simp, grind =] theorem isIOPath_iff {G : Digraph V} {ι o : V} {P : List V} :
    IsIOPath G ι o P ↔ G.IsDirectedPathFromTo P ι o ∧ 2 ≤ P.length := .rfl

/-- A vertex `v` is a simple node of `(G, ι, o)` if it lies on at least one `ιo`-simple path. -/
@[expose]
def IsSimpleNode (G : Digraph V) (ι o v : V) : Prop :=
  ∃ P, IsIOPath G ι o P ∧ v ∈ P

/-- Definitional unfolding of `Dynamics.IsSimpleNode`. -/
lemma isSimpleNode_def (G : Digraph V) (ι o v : V) :
    IsSimpleNode G ι o v = ∃ P, IsIOPath G ι o P ∧ v ∈ P := rfl

/-- Characterization of `Dynamics.IsSimpleNode`. -/
theorem isSimpleNode_iff {G : Digraph V} {ι o v : V} :
    IsSimpleNode G ι o v ↔ ∃ P, IsIOPath G ι o P ∧ v ∈ P := .rfl

/-- A vertex `v` is an appendage node of `(G, ι, o)` if it is not a simple node. -/
@[expose]
def IsAppendageNode (G : Digraph V) (ι o v : V) : Prop :=
  ¬ IsSimpleNode G ι o v

/-- Definitional unfolding of `Dynamics.IsAppendageNode`. -/
lemma isAppendageNode_def (G : Digraph V) (ι o v : V) :
    IsAppendageNode G ι o v = ¬ IsSimpleNode G ι o v := rfl

/-- Characterization of `Dynamics.IsAppendageNode`. -/
@[simp, grind =] theorem isAppendageNode_iff {G : Digraph V} {ι o v : V} :
    IsAppendageNode G ι o v ↔ ¬ IsSimpleNode G ι o v := .rfl

/-- A vertex `v` is a super-simple node of `(G, ι, o)` if it is a simple node and lies on every
`ιo`-simple path. -/
@[expose]
def IsSuperSimpleNode (G : Digraph V) (ι o v : V) : Prop :=
  IsSimpleNode G ι o v ∧ ∀ P, IsIOPath G ι o P → v ∈ P

/-- Definitional unfolding of `Dynamics.IsSuperSimpleNode`. -/
lemma isSuperSimpleNode_def (G : Digraph V) (ι o v : V) :
    IsSuperSimpleNode G ι o v = (IsSimpleNode G ι o v ∧ ∀ P, IsIOPath G ι o P → v ∈ P) := rfl

/-- Characterization of `Dynamics.IsSuperSimpleNode`. -/
theorem isSuperSimpleNode_iff {G : Digraph V} {ι o v : V} :
    IsSuperSimpleNode G ι o v ↔ IsSimpleNode G ι o v ∧ ∀ P, IsIOPath G ι o P → v ∈ P := .rfl

private lemma exists_directedPathFromTo_of_reflTransGen {G : Digraph V} {u v : V}
    (h : ReflTransGen G.Adj u v) : ∃ P : List V, G.IsDirectedPathFromTo P u v := by
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr h
  obtain ⟨q, hq, -⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p
  exact ⟨q.vertices, ⟨@Quiver.Path.vertices_ne_nil V ⟨G.AdjHom⟩ u v q,
    (TauCeti.ArrowWalk.isPath_def q).mp hq, Digraph.isChain_vertices q⟩,
    @Quiver.Path.vertices_head? V ⟨G.AdjHom⟩ u v q, q.vertices_getLast?⟩

/-- If `ι ≠ o` and `o` is downstream from `ι` in `G`, then there exists an `ιo`-simple path in
`G`. -/
theorem exists_isIOPath_of_isDownstream {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (h : IsDownstream G ι o) : ∃ P, IsIOPath G ι o P := by
  obtain ⟨P, hP⟩ := exists_directedPathFromTo_of_reflTransGen h
  refine ⟨P, hP, ?_⟩
  cases P with
  | nil => exact absurd rfl hP.1.ne_nil
  | cons x t =>
    cases t with
    | nil =>
      have hx : x = ι := Option.some.inj hP.2.1
      have ho : x = o := Option.some.inj hP.2.2
      exact (hne (hx.symm.trans ho)).elim
    | cons y rest => simp

private lemma reflTransGen_induce_core {G : Digraph V} {ι o u w : V}
    (hu : u ∈ coreVertexSet G ι o) (hw : w ∈ coreVertexSet G ι o)
    (huw : ReflTransGen G.Adj u w) :
    ReflTransGen (coreSubnetworkSISO G ι o).Adj ⟨u, hu⟩ ⟨w, hw⟩ := by
  induction huw with
  | refl => exact .refl
  | @tail x y hux hxy ih =>
    have hx : x ∈ coreVertexSet G ι o :=
      ⟨hu.1.trans hux, (ReflTransGen.single hxy).trans hw.2⟩
    exact (ih hx).tail (Digraph.induce_adj.mpr hxy)

/-- Whenever `o` is downstream from `ι`, the induced core subnetwork `coreSubnetworkSISO G ι o` is
itself a SISO core network with input `ι` and output `o`. -/
theorem isCoreSISO_coreSubnetworkSISO {G : Digraph V} {ι o : V} (h : IsDownstream G ι o) :
    IsCoreSISO (coreSubnetworkSISO G ι o)
      ⟨ι, ReflTransGen.refl, h⟩ ⟨o, h, ReflTransGen.refl⟩ := by
  intro v
  exact ⟨reflTransGen_induce_core ⟨ReflTransGen.refl, h⟩ v.property v.property.1,
    reflTransGen_induce_core v.property ⟨h, ReflTransGen.refl⟩ v.property.2⟩

/-- When `ι ≠ o` and `o` is downstream from `ι`, the input node `ι` is super-simple. -/
theorem isSuperSimpleNode_input {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (h : IsDownstream G ι o) : IsSuperSimpleNode G ι o ι := by
  obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream hne h
  exact ⟨⟨P₀, hP₀, List.mem_of_head? hP₀.1.2.1⟩,
    fun P hP ↦ List.mem_of_head? hP.1.2.1⟩

/-- When `ι ≠ o` and `o` is downstream from `ι`, the output node `o` is super-simple. -/
theorem isSuperSimpleNode_output {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (h : IsDownstream G ι o) : IsSuperSimpleNode G ι o o := by
  obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream hne h
  exact ⟨⟨P₀, hP₀, List.mem_of_getLast? hP₀.1.2.2⟩,
    fun P hP ↦ List.mem_of_getLast? hP.1.2.2⟩

private lemma reflTransGen_of_isChain_head_last {G : Digraph V} {L : List V}
    (hc : L.IsChain G.Adj) {a b : V} (ha : L.head? = some a) (hb : L.getLast? = some b) :
    ReflTransGen G.Adj a b := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x t ih =>
    have hx : x = a := Option.some.inj ha
    subst hx
    cases t with
    | nil =>
      have hb' : x = b := Option.some.inj hb
      rw [hb']
    | cons y rest =>
      rw [List.isChain_cons_cons] at hc
      exact ReflTransGen.head hc.1 (ih hc.2 rfl hb)

private lemma isDownstream_of_isIOPath_mem {G : Digraph V} {ι o v : V} {P : List V}
    (hP : IsIOPath G ι o P) (hv : v ∈ P) : IsDownstream G ι v ∧ IsUpstream G o v := by
  obtain ⟨L, R, rfl⟩ := List.mem_iff_append.mp hv
  have hchain := hP.1.1.isChain
  have h1 : (L ++ [v]).IsChain G.Adj := by
    have hpref : L ++ [v] <+: L ++ v :: R := ⟨R, by simp⟩
    exact hchain.prefix hpref
  have h2 : (v :: R).IsChain G.Adj := by
    rw [← List.singleton_append]
    exact hchain.suffix (List.suffix_append L (v :: R))
  have hhead : (L ++ [v]).head? = some ι := by
    cases L with
    | nil => simpa using hP.1.2.1
    | cons l ls => simpa using hP.1.2.1
  have hlast : (v :: R).getLast? = some o := by
    have hne : (v :: R) ≠ [] := List.cons_ne_nil v R
    simpa [List.getLast?_append_of_ne_nil L hne] using hP.1.2.2
  exact ⟨reflTransGen_of_isChain_head_last h1 hhead List.getLast?_concat,
    reflTransGen_of_isChain_head_last h2 rfl hlast⟩

/-- Any vertex that fails to be downstream from `ι` or fails to be upstream from `o` is an
appendage node. -/
theorem isAppendageNode_of_not_isDownstream_or_not_isUpstream {G : Digraph V} {ι o v : V}
    (h : ¬ IsDownstream G ι v ∨ ¬ IsUpstream G o v) : IsAppendageNode G ι o v := by
  rintro ⟨P, hP, hv⟩
  obtain ⟨hdown, hup⟩ := isDownstream_of_isIOPath_mem hP hv
  exact h.elim (fun h1 ↦ h1 hdown) (fun h2 ↦ h2 hup)

private lemma reflTransGen_induce_ne_of_isChain {G : Digraph V} {c : V} {L : List V}
    (hc : L.IsChain G.Adj) (hne : ∀ x ∈ L, x ≠ c) {a b : V}
    (ha : L.head? = some a) (hb : L.getLast? = some b) :
    ReflTransGen (G.induce {x | x ≠ c}).Adj
      ⟨a, hne a (List.mem_of_head? ha)⟩ ⟨b, hne b (List.mem_of_getLast? hb)⟩ := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x t ih =>
    have hx : x = a := Option.some.inj ha
    subst hx
    cases t with
    | nil =>
      have hb' : x = b := Option.some.inj hb
      subst hb'
      exact .refl
    | cons y rest =>
      rw [List.isChain_cons_cons] at hc
      have hy : y ≠ c := hne y (by simp)
      have hrest := ih hc.2 (fun z hz ↦ hne z (List.mem_cons_of_mem x hz)) rfl hb
      exact ReflTransGen.head (Digraph.induce_adj.mpr hc.1) hrest

/-- Cut-vertex separation criterion: if `v ≠ c` and in `G.induce {x | x ≠ c}` neither is `v`
downstream from `ι` nor is `v` upstream from `o`, then `v` is an appendage node of `(G, ι, o)`. -/
theorem isAppendageNode_of_cut_separates {G : Digraph V} {ι o v c : V} (hv : v ≠ c)
    (hιv : ∀ hι : ι ≠ c, ¬ IsDownstream (G.induce {x | x ≠ c}) ⟨ι, hι⟩ ⟨v, hv⟩)
    (hvo : ∀ ho : o ≠ c, ¬ IsUpstream (G.induce {x | x ≠ c}) ⟨o, ho⟩ ⟨v, hv⟩) :
    IsAppendageNode G ι o v := by
  rintro ⟨P, hP, hvP⟩
  obtain ⟨L, R, rfl⟩ := List.mem_iff_append.mp hvP
  have hnd : (L ++ v :: R).Nodup := hP.1.1.nodup
  have hchain := hP.1.1.isChain
  by_cases hcL : c ∈ L
  · have hcR : c ∉ R := fun hcR' ↦ by
      have hdisj := (List.nodup_append.mp hnd).2.2
      exact hdisj c hcL c (List.mem_cons_of_mem v hcR') rfl
    have hneR : ∀ x ∈ v :: R, x ≠ c := fun x hx hxc ↦ by
      subst hxc
      exact (List.mem_cons.mp hx).elim (fun h ↦ hv h.symm) hcR
    have h2 : (v :: R).IsChain G.Adj := by
      rw [← List.singleton_append]
      exact hchain.suffix (List.suffix_append L (v :: R))
    have hlast : (v :: R).getLast? = some o := by
      have hne : (v :: R) ≠ [] := List.cons_ne_nil v R
      simpa [List.getLast?_append_of_ne_nil L hne] using hP.1.2.2
    have ho : o ≠ c := hneR o (List.mem_of_getLast? hlast)
    exact hvo ho (reflTransGen_induce_ne_of_isChain h2 hneR rfl hlast)
  · have hneL : ∀ x ∈ L ++ [v], x ≠ c := fun x hx hxc ↦ by
      subst hxc
      rw [List.mem_append, List.mem_singleton] at hx
      exact hx.elim hcL hv.symm
    have h1 : (L ++ [v]).IsChain G.Adj := hchain.prefix ⟨R, by simp⟩
    have hhead : (L ++ [v]).head? = some ι := by
      cases L with
      | nil => simpa using hP.1.2.1
      | cons l ls => simpa using hP.1.2.1
    have hι : ι ≠ c := hneL ι (List.mem_of_head? hhead)
    exact hιv hι (reflTransGen_induce_ne_of_isChain h1 hneL hhead List.getLast?_concat)

/-- When `ι = o`, there are no `ιo`-simple paths. -/
theorem not_isIOPath_self {G : Digraph V} {ι : V} {P : List V} : ¬ IsIOPath G ι ι P := by
  rintro ⟨hP, hlen⟩
  cases P with
  | nil => simp at hlen
  | cons x t =>
    cases t with
    | nil => simp at hlen
    | cons y rest =>
      have hx : x = ι := Option.some.inj hP.2.1
      have hmem : ι ∈ y :: rest :=
        List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hP.2.2)
      exact (List.nodup_cons.mp hP.1.nodup).1 (hx ▸ hmem)

/-- When `ι = o`, no vertex is a simple node. -/
theorem not_isSimpleNode_self {G : Digraph V} {ι v : V} : ¬ IsSimpleNode G ι ι v :=
  fun ⟨_, hP, _⟩ ↦ not_isIOPath_self hP

/-- When `ι = o`, no vertex is a super-simple node. -/
theorem not_isSuperSimpleNode_self {G : Digraph V} {ι v : V} : ¬ IsSuperSimpleNode G ι ι v :=
  fun ⟨h, _⟩ ↦ not_isSimpleNode_self h

/-- When `ι = o`, every vertex is an appendage node. -/
theorem isAppendageNode_self {G : Digraph V} (ι v : V) : IsAppendageNode G ι ι v :=
  not_isSimpleNode_self

end NetworkStructure

/-! ### Section 2: Admissible SISO ODE Systems, Homeostasis Matrix, and Cramer's Rule -/

section CramerAndImplicit
variable {V : Type*}

/-- The spatial Jacobian matrix `J i j = ∂F_i / ∂x_j (X₀, I₀)` of a parameterized vector field
`F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V` at `(X₀, I₀)`. -/
@[expose]
noncomputable def spatialJacobian [Fintype V]
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    (fderiv ℝ (fun x ↦ F (x, I₀) i) X₀) (EuclideanSpace.basisFun V ℝ j)

/-- Definitional unfolding of `Dynamics.spatialJacobian`. -/
lemma spatialJacobian_def [Fintype V]
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) :
    spatialJacobian F X₀ I₀ =
      Matrix.of fun i j ↦
        (fderiv ℝ (fun x ↦ F (x, I₀) i) X₀) (EuclideanSpace.basisFun V ℝ j) := rfl

/-- Entry formula for `Dynamics.spatialJacobian`. -/
@[simp, grind =] theorem spatialJacobian_apply [Fintype V]
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) (i j : V) :
    spatialJacobian F X₀ I₀ i j =
      (fderiv ℝ (fun x ↦ F (x, I₀) i) X₀) (EuclideanSpace.basisFun V ℝ j) := rfl

/-- The input sensitivity vector `i ↦ ∂F_i / ∂I (X₀, I₀)` at `(X₀, I₀)`. -/
@[expose]
noncomputable def inputSensitivity
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) : V → ℝ :=
  fun i ↦ deriv (fun I ↦ F (X₀, I) i) I₀

/-- Definitional unfolding of `Dynamics.inputSensitivity`. -/
lemma inputSensitivity_def
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) :
    inputSensitivity F X₀ I₀ = fun i ↦ deriv (fun I ↦ F (X₀, I) i) I₀ := rfl

/-- Coordinate formula for `Dynamics.inputSensitivity`. -/
@[simp, grind =] theorem inputSensitivity_apply
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) (i : V) :
    inputSensitivity F X₀ I₀ i = deriv (fun I ↦ F (X₀, I) i) I₀ := rfl

/-- A matrix `J` is compatible with a digraph `G` if `J i j = 0` whenever `j ≠ i` and there is
no directed arc from `j` to `i` in `G`. -/
@[expose]
def IsMatrixCompatible {R : Type*} [Zero R] (G : Digraph V) (J : Matrix V V R) : Prop :=
  ∀ i j : V, j ≠ i → ¬ G.Adj j i → J i j = 0

/-- Definitional unfolding of `Dynamics.IsMatrixCompatible`. -/
lemma isMatrixCompatible_def {R : Type*} [Zero R] (G : Digraph V) (J : Matrix V V R) :
    IsMatrixCompatible G J = ∀ i j : V, j ≠ i → ¬ G.Adj j i → J i j = 0 := rfl

/-- Characterization of `Dynamics.IsMatrixCompatible`. -/
theorem isMatrixCompatible_iff {R : Type*} [Zero R]
    (G : Digraph V) (J : Matrix V V R) :
    IsMatrixCompatible G J ↔ ∀ i j : V, j ≠ i → ¬ G.Adj j i → J i j = 0 := .rfl

/-- A vector field `F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V` is SISO-admissible at an
equilibrium `(X₀, I₀)` for `(G, ι)` if `F (X₀, I₀) = 0`, `F` is strictly Fréchet differentiable
at `(X₀, I₀)`, its spatial Jacobian is compatible with `G`, and all components other than `ι`
have zero input derivative at `(X₀, I₀)`. -/
@[expose]
def IsAdmissibleSISO [Fintype V] (G : Digraph V) (ι : V)
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) : Prop :=
  F (X₀, I₀) = 0 ∧
    (∃ F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V, HasStrictFDerivAt F F' (X₀, I₀)) ∧
    IsMatrixCompatible G (spatialJacobian F X₀ I₀) ∧
    (∀ j : V, j ≠ ι → inputSensitivity F X₀ I₀ j = 0)

/-- Definitional unfolding of `Dynamics.IsAdmissibleSISO`. -/
lemma isAdmissibleSISO_def [Fintype V] (G : Digraph V) (ι : V)
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) :
    IsAdmissibleSISO G ι F X₀ I₀ =
      (F (X₀, I₀) = 0 ∧
        (∃ F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V,
          HasStrictFDerivAt F F' (X₀, I₀)) ∧
        IsMatrixCompatible G (spatialJacobian F X₀ I₀) ∧
        (∀ j : V, j ≠ ι → inputSensitivity F X₀ I₀ j = 0)) := rfl

/-- Characterization of `Dynamics.IsAdmissibleSISO`. -/
theorem isAdmissibleSISO_iff [Fintype V] (G : Digraph V) (ι : V)
    (F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V)
    (X₀ : EuclideanSpace ℝ V) (I₀ : ℝ) :
    IsAdmissibleSISO G ι F X₀ I₀ ↔
      F (X₀, I₀) = 0 ∧
        (∃ F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V,
          HasStrictFDerivAt F F' (X₀, I₀)) ∧
        IsMatrixCompatible G (spatialJacobian F X₀ I₀) ∧
        (∀ j : V, j ≠ ι → inputSensitivity F X₀ I₀ j = 0) := .rfl

/-- A real square matrix `J` is linearly stable (Hurwitz) if every complex eigenvalue `μ` of `J`
satisfies `μ.re < 0`. -/
@[expose]
def IsLinearlyStableMatrix [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (J.map (algebraMap ℝ ℂ)).toLin' μ → μ.re < 0

/-- Definitional unfolding of `Dynamics.IsLinearlyStableMatrix`. -/
lemma isLinearlyStableMatrix_def [Fintype V] [DecidableEq V] (J : Matrix V V ℝ) :
    IsLinearlyStableMatrix J =
      ∀ μ : ℂ, Module.End.HasEigenvalue (J.map (algebraMap ℝ ℂ)).toLin' μ → μ.re < 0 := rfl

/-- Characterization of `Dynamics.IsLinearlyStableMatrix`. -/
theorem isLinearlyStableMatrix_iff [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) :
    IsLinearlyStableMatrix J ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (J.map (algebraMap ℝ ℂ)).toLin' μ → μ.re < 0 := .rfl

/-- Every linearly stable real matrix has nonzero determinant. -/
theorem det_ne_zero_of_isLinearlyStableMatrix [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (h : IsLinearlyStableMatrix J) : J.det ≠ 0 := by
  intro hdet
  let Jc : Matrix V V ℂ := J.map (algebraMap ℝ ℂ)
  have hdetc : Jc.det = 0 := by
    have h1 : ((algebraMap ℝ ℂ).mapMatrix J).det = 0 := by
      rw [← RingHom.map_det, hdet, map_zero]
    change (J.map (algebraMap ℝ ℂ)).det = 0
    rw [← RingHom.mapMatrix_apply]
    exact h1
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Jc)).mpr hdetc
  have heig : Module.End.HasEigenvalue Jc.toLin' 0 := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hmem : v ∈ Module.End.eigenspace Jc.toLin' 0 :=
      (Module.End.mem_eigenspace_iff).mpr (by simpa [Matrix.mulVecLin_apply] using hv)
    rw [hbot] at hmem
    exact hv0 hmem
  have hlt := h 0 heig
  simp at hlt

/-- Canonical bijection `{v : V // v ≠ o} ≃ {v : V // v ≠ ι}` induced by `Equiv.swap ι o`. -/
@[expose]
def sisoColEquiv [DecidableEq V] (ι o : V) : {v : V // v ≠ o} ≃ {v : V // v ≠ ι} where
  toFun v :=
    ⟨Equiv.swap ι o v.val, fun h ↦ v.property (by simpa using congrArg (Equiv.swap ι o) h)⟩
  invFun v :=
    ⟨Equiv.swap ι o v.val, fun h ↦ v.property (by simpa using congrArg (Equiv.swap ι o) h)⟩
  left_inv v := Subtype.ext (by simp)
  right_inv v := Subtype.ext (by simp)

/-- Definitional unfolding of `Dynamics.sisoColEquiv`. -/
lemma sisoColEquiv_def [DecidableEq V] (ι o : V) :
    sisoColEquiv ι o =
      { toFun := fun v ↦
          ⟨Equiv.swap ι o v.val, fun h ↦ v.property (by simpa using congrArg (Equiv.swap ι o) h)⟩
        invFun := fun v ↦
          ⟨Equiv.swap ι o v.val, fun h ↦ v.property (by simpa using congrArg (Equiv.swap ι o) h)⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun v ↦ Subtype.ext (by simp) } := rfl

/-- Evaluation of `Dynamics.sisoColEquiv`. -/
@[simp, grind =] theorem sisoColEquiv_apply [DecidableEq V] (ι o : V)
    (v : {v : V // v ≠ o}) :
    (sisoColEquiv ι o v : V) = Equiv.swap ι o v.val := rfl

/-- Evaluation of `(Dynamics.sisoColEquiv ι o).symm`. -/
@[simp, grind =] theorem sisoColEquiv_symm_apply [DecidableEq V] (ι o : V)
    (v : {v : V // v ≠ ι}) :
    ((sisoColEquiv ι o).symm v : V) = Equiv.swap ι o v.val := rfl

/-- The rectangular SISO homeostasis submatrix obtained by deleting row `ι` and column `o` from
`J`. -/
@[expose]
def sisoHomeostasisRect {R : Type*} (J : Matrix V V R) (ι o : V) :
    Matrix {v : V // v ≠ ι} {v : V // v ≠ o} R :=
  J.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `Dynamics.sisoHomeostasisRect`. -/
lemma sisoHomeostasisRect_def {R : Type*} (J : Matrix V V R) (ι o : V) :
    sisoHomeostasisRect J ι o = J.submatrix Subtype.val Subtype.val := rfl

/-- Entry formula for `Dynamics.sisoHomeostasisRect`. -/
@[simp, grind =] theorem sisoHomeostasisRect_apply {R : Type*} (J : Matrix V V R) (ι o : V)
    (r : {v : V // v ≠ ι}) (c : {v : V // v ≠ o}) :
    sisoHomeostasisRect J ι o r c = J r.val c.val := rfl

/-- The square SISO homeostasis matrix `H` obtained by deleting row `ι` and column `o` from `J`
and reindexing columns via `(sisoColEquiv ι o).symm`. -/
@[expose]
def sisoHomeostasisMatrix {R : Type*} [DecidableEq V] (J : Matrix V V R) (ι o : V) :
    Matrix {v : V // v ≠ ι} {v : V // v ≠ ι} R :=
  (sisoHomeostasisRect J ι o).submatrix id (sisoColEquiv ι o).symm

/-- Definitional unfolding of `Dynamics.sisoHomeostasisMatrix`. -/
lemma sisoHomeostasisMatrix_def {R : Type*} [DecidableEq V] (J : Matrix V V R) (ι o : V) :
    sisoHomeostasisMatrix J ι o =
      (sisoHomeostasisRect J ι o).submatrix id (sisoColEquiv ι o).symm := rfl

/-- Entry formula for `Dynamics.sisoHomeostasisMatrix`. -/
@[simp, grind =] theorem sisoHomeostasisMatrix_apply {R : Type*} [DecidableEq V]
    (J : Matrix V V R) (ι o : V) (r c : {v : V // v ≠ ι}) :
    sisoHomeostasisMatrix J ι o r c = J r.val (Equiv.swap ι o c.val) := rfl

/-- Reindexing the columns of `sisoHomeostasisRect J ι o` by any bijection
`e : {v : V // v ≠ ι} ≃ {v : V // v ≠ o}` yields the determinant of `sisoHomeostasisMatrix J ι o`
up to the permutation sign of `e.trans (sisoColEquiv ι o)`. -/
theorem det_sisoHomeostasisRect_eq_sign_mul {R : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] (J : Matrix V V R) (ι o : V)
    (e : {v : V // v ≠ ι} ≃ {v : V // v ≠ o}) :
    ((sisoHomeostasisRect J ι o).submatrix id e).det =
      Equiv.Perm.sign (e.trans (sisoColEquiv ι o)) * (sisoHomeostasisMatrix J ι o).det := by
  let σ : Equiv.Perm {v : V // v ≠ ι} := e.trans (sisoColEquiv ι o)
  have hmat : (sisoHomeostasisRect J ι o).submatrix id e =
      (sisoHomeostasisMatrix J ι o).submatrix id σ := by
    ext r c
    simp [σ]
  rw [hmat, Matrix.det_permute' σ (sisoHomeostasisMatrix J ι o)]

/-- Sign-unit variant of `Dynamics.det_sisoHomeostasisRect_eq_sign_mul`. -/
theorem det_sisoHomeostasisRect_eq_pm_mul {R : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] (J : Matrix V V R) (ι o : V)
    (e : {v : V // v ≠ ι} ≃ {v : V // v ≠ o}) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((sisoHomeostasisRect J ι o).submatrix id e).det =
        ε * (sisoHomeostasisMatrix J ι o).det := by
  let u := Equiv.Perm.sign (e.trans (sisoColEquiv ι o))
  refine ⟨(u : ℤ), (Int.units_eq_one_or u).imp (congrArg Units.val) (congrArg Units.val), ?_⟩
  exact det_sisoHomeostasisRect_eq_sign_mul J ι o e

/-- **Algebraic SISO Cramer's rule**: replacing column `o` of `J` by a vector `b` supported on
`{ι}` gives `(J.updateCol o b).det = Equiv.Perm.sign (Equiv.swap ι o) * b ι * det H`. -/
theorem cramer_updateCol_eq_sign_mul_sisoHomeostasisMatrix {R : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] (J : Matrix V V R) (ι o : V) (b : V → R)
    (hb : ∀ j ≠ ι, b j = 0) :
    (J.updateCol o b).det =
      Equiv.Perm.sign (Equiv.swap ι o) * b ι * (sisoHomeostasisMatrix J ι o).det := by
  let M := J.updateCol o b
  rw [Matrix.det_apply']
  have hfilter :
      (∑ σ : Equiv.Perm V, (Equiv.Perm.sign σ : R) * ∏ j : V, M (σ j) j) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ o = ι),
          (Equiv.Perm.sign σ : R) * ∏ j : V, M (σ j) j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm V ↦ σ o = ι)]
    suffices h0 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ ¬ σ o = ι),
        (Equiv.Perm.sign σ : R) * ∏ j : V, M (σ j) j = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hne : σ o ≠ ι := (Finset.mem_filter.mp hσ).2
    have hprod : (∏ j : V, M (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ o) (by simp [M, hb (σ o) hne])
    rw [hprod, mul_zero]
  rw [hfilter]
  let toPerm : Equiv.Perm {v : V // v ≠ ι} → Equiv.Perm V :=
    fun τ ↦ (Equiv.swap ι o).trans (Equiv.Perm.ofSubtype τ)
  have htoPerm_o : ∀ τ, toPerm τ o = ι := fun τ ↦ by
    simp [toPerm, Equiv.Perm.ofSubtype_apply_of_not_mem]
  have htoPerm_inj : Function.Injective toPerm := fun τ₁ τ₂ h ↦ by
    ext v
    have hv := congrArg (fun π : Equiv.Perm V ↦ π (Equiv.swap ι o v.val)) h
    dsimp [toPerm] at hv
    have hsw : Equiv.swap ι o (Equiv.swap ι o v.val) = v.val := by simp
    rw [hsw] at hv
    have h1 : (Equiv.Perm.ofSubtype τ₁ v.val : V) = τ₁ v :=
      Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ ι)) τ₁ v.property
    have h2 : (Equiv.Perm.ofSubtype τ₂ v.val : V) = τ₂ v :=
      Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ ι)) τ₂ v.property
    exact h1.symm.trans (hv.trans h2)
  have himg : Finset.univ.image toPerm =
      Finset.univ.filter (fun σ : Equiv.Perm V ↦ σ o = ι) := by
    ext σ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, fun hσ ↦ ?_⟩
    · rintro ⟨τ, rfl⟩; exact htoPerm_o τ
    · let π : Equiv.Perm V := (Equiv.swap ι o).trans σ
      have hπι : π ι = ι := by simp [π, hσ]
      have hπ : ∀ v : V, v ≠ ι ↔ π v ≠ ι := fun v ↦
        not_congr ⟨fun h ↦ h ▸ hπι, fun h ↦ π.injective (h.trans hπι.symm)⟩
      let τ : Equiv.Perm {v : V // v ≠ ι} := Equiv.Perm.subtypePerm π (fun v ↦ (hπ v).symm)
      have happly : ∀ y (hy : y ≠ ι), Equiv.Perm.ofSubtype τ y = π y :=
        fun y hy ↦ Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ ι)) τ hy
      have happly_not : Equiv.Perm.ofSubtype τ ι = ι :=
        Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ≠ ι)) τ (not_not.mpr rfl)
      refine ⟨τ, ?_⟩
      ext x
      dsimp [toPerm]
      by_cases hx : Equiv.swap ι o x = ι
      · have hxo : x = o := (Equiv.swap ι o).injective (hx.trans (Equiv.swap_apply_right ι o).symm)
        rw [hxo, Equiv.swap_apply_right, happly_not]
        exact hσ.symm
      · exact (happly _ hx).trans (by simp [π])
  rw [← himg, Finset.sum_image (fun τ₁ _ τ₂ _ h ↦ htoPerm_inj h)]
  rw [Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsign : (Equiv.Perm.sign (toPerm τ) : R) =
      (Equiv.Perm.sign (Equiv.swap ι o) : R) * (Equiv.Perm.sign τ : R) := by
    dsimp [toPerm]
    rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_ofSubtype, mul_comm]
    by_cases h : ι = o <;> simp [h]
  have hprod : (∏ j : V, M (toPerm τ j) j) =
      b ι * ∏ k : {v : V // v ≠ ι}, sisoHomeostasisMatrix J ι o (τ k) k := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j : V ↦ M (toPerm τ j) j) (Finset.mem_univ o)]
    have ho_entry : M (toPerm τ o) o = b ι := by
      simp [M, htoPerm_o τ]
    rw [ho_entry]
    congr 1
    let e : {v : V // v ≠ ι} ≃ {j : V // j ≠ o} := (sisoColEquiv ι o).symm
    have hmem : ∀ j : V, j ∈ Finset.univ.erase o ↔ j ≠ o := fun j ↦ by simp
    have herase : (∏ j ∈ Finset.univ.erase o, M (toPerm τ j) j) =
        ∏ j : {j : V // j ≠ o}, M (toPerm τ j.val) j.val :=
      Finset.prod_subtype (Finset.univ.erase o) hmem (fun j ↦ M (toPerm τ j) j)
    rw [herase, ← Fintype.prod_equiv e _ _ fun k ↦ ?_]
    have hk_ne : (e k : V) ≠ o := (e k).property
    have hsw : Equiv.swap ι o (e k : V) = k.val := by
      simp [e]
    dsimp [M, toPerm]
    simp only [Matrix.updateCol_ne hk_ne, hsw]
    rw [Equiv.Perm.ofSubtype_apply_of_mem (p := (· ≠ ι)) τ k.property]
    rfl
  rw [hsign, hprod]
  ring

/-- Sign-unit variant of `Dynamics.cramer_updateCol_eq_sign_mul_sisoHomeostasisMatrix`. -/
theorem cramer_updateCol_eq_pm_mul_sisoHomeostasisMatrix {R : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] (J : Matrix V V R) (ι o : V) (b : V → R)
    (hb : ∀ j ≠ ι, b j = 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (J.updateCol o b).det = ε * b ι * (sisoHomeostasisMatrix J ι o).det := by
  let u := Equiv.Perm.sign (Equiv.swap ι o)
  refine ⟨(u : ℤ), (Int.units_eq_one_or u).imp (congrArg Units.val) (congrArg Units.val), ?_⟩
  exact cramer_updateCol_eq_sign_mul_sisoHomeostasisMatrix J ι o b hb

private lemma spatialJacobian_toLin_eq [Fintype V] [DecidableEq V]
    {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
    {F' : EuclideanSpace ℝ V × ℝ →L[ℝ] EuclideanSpace ℝ V}
    (hF' : HasStrictFDerivAt F F' (X₀, I₀)) :
    (F' ∘L ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ V) ℝ).toLinearMap =
      Matrix.toLin (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis (spatialJacobian F X₀ I₀) := by
  let b := (EuclideanSpace.basisFun V ℝ).toBasis
  apply b.ext
  intro j
  apply PiLp.ext
  intro i
  have hinl : HasStrictFDerivAt (fun x : EuclideanSpace ℝ V ↦ (x, I₀))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)).prod
        (0 : EuclideanSpace ℝ V →L[ℝ] ℝ)) X₀ :=
    (hasStrictFDerivAt_id X₀).prodMk (hasStrictFDerivAt_const I₀ X₀)
  have hcomp : HasStrictFDerivAt
      (fun x ↦ (PiLp.proj 2 (fun _ : V ↦ ℝ) i) (F (x, I₀)))
      ((PiLp.proj 2 (fun _ : V ↦ ℝ) i) ∘L
        (F' ∘L ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)).prod
          (0 : EuclideanSpace ℝ V →L[ℝ] ℝ)))) X₀ :=
    (PiLp.proj 2 (fun _ : V ↦ ℝ) i).hasStrictFDerivAt.comp X₀ (hF'.comp X₀ hinl)
  have hfderiv : fderiv ℝ (fun x ↦ F (x, I₀) i) X₀ =
      (PiLp.proj 2 (fun _ : V ↦ ℝ) i) ∘L
        (F' ∘L ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)).prod
          (0 : EuclideanSpace ℝ V →L[ℝ] ℝ))) :=
    hcomp.hasFDerivAt.fderiv
  have hL : (F' (b j, 0)).ofLp i = spatialJacobian F X₀ I₀ i j := by
    rw [spatialJacobian_apply, hfderiv]
    rfl
  have hR : ((Matrix.toLin b b (spatialJacobian F X₀ I₀)) (b j)).ofLp i =
      spatialJacobian F X₀ I₀ i j := by
    rw [Matrix.toLin_self]
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp [Pi.single_apply]
  exact hL.trans hR.symm

private lemma deriv_output_eq_cramer_of_eventually_eq [Fintype V] [DecidableEq V]
    {G : Digraph V} {ι o : V}
    {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ} {X : ℝ → EuclideanSpace ℝ V}
    (hAdm : IsAdmissibleSISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (spatialJacobian F X₀ I₀))
    (hX₀ : X I₀ = X₀) (hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0)
    (hDiff : DifferentiableAt ℝ X I₀) :
    deriv (fun I ↦ X I o) I₀ =
      ((spatialJacobian F X₀ I₀).updateCol o (-inputSensitivity F X₀ I₀)).det /
        (spatialJacobian F X₀ I₀).det ∧
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      deriv (fun I ↦ X I o) I₀ =
        ε * (inputSensitivity F X₀ I₀ ι / (spatialJacobian F X₀ I₀).det) *
          (sisoHomeostasisMatrix (spatialJacobian F X₀ I₀) ι o).det := by
  obtain ⟨_, ⟨F', hF'⟩, _, hInput⟩ := hAdm
  let J := spatialJacobian F X₀ I₀
  have hJdet : J.det ≠ 0 := det_ne_zero_of_isLinearlyStableMatrix hStab
  have hpair : HasFDerivAt (fun I : ℝ ↦ (X I, I))
      ((fderiv ℝ X I₀).prod (ContinuousLinearMap.id ℝ ℝ)) I₀ :=
    hDiff.hasFDerivAt.prodMk (hasFDerivAt_id I₀)
  have hcomp : HasFDerivAt (fun I : ℝ ↦ F (X I, I))
      (F'.comp ((fderiv ℝ X I₀).prod (ContinuousLinearMap.id ℝ ℝ))) I₀ := by
    have hF'pt : HasFDerivAt F F' (X I₀, I₀) := hX₀ ▸ hF'.hasFDerivAt
    exact HasFDerivAt.comp (𝕜 := ℝ) (f := fun I : ℝ ↦ (X I, I)) I₀ hF'pt hpair
  have hzero : HasFDerivAt (fun I : ℝ ↦ F (X I, I))
      (0 : ℝ →L[ℝ] EuclideanSpace ℝ V) I₀ :=
    (hasFDerivAt_const (0 : EuclideanSpace ℝ V) I₀).congr_of_eventuallyEq
      (hFX.mono fun I hI ↦ hI)
  have hfderiv0 : F'.comp ((fderiv ℝ X I₀).prod (ContinuousLinearMap.id ℝ ℝ)) = 0 :=
    hcomp.unique hzero
  let v : EuclideanSpace ℝ V := fderiv ℝ X I₀ 1
  have hFv : F' (v, 1) = 0 := by
    have := DFunLike.congr_fun hfderiv0 1
    simpa [v] using this
  have hv_split : (v, (1 : ℝ)) = (v, (0 : ℝ)) + ((0 : EuclideanSpace ℝ V), (1 : ℝ)) :=
    Prod.ext (add_zero v).symm (zero_add (1 : ℝ)).symm
  have hDxv : F' (v, 0) = - F' (0, 1) := by
    rw [hv_split, map_add, add_eq_zero_iff_eq_neg] at hFv
    exact hFv
  have hInput_deriv : ∀ i : V, inputSensitivity F X₀ I₀ i = (F' (0, 1)).ofLp i := fun i ↦ by
    have hinr : HasStrictFDerivAt (fun I : ℝ ↦ (X₀, I))
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ V).prod (ContinuousLinearMap.id ℝ ℝ)) I₀ :=
      (hasStrictFDerivAt_const X₀ I₀).prodMk (hasStrictFDerivAt_id I₀)
    have hcompI : HasStrictFDerivAt
        (fun I ↦ (PiLp.proj 2 (fun _ : V ↦ ℝ) i) (F (X₀, I)))
        ((PiLp.proj 2 (fun _ : V ↦ ℝ) i) ∘L
          (F' ∘L ((0 : ℝ →L[ℝ] EuclideanSpace ℝ V).prod (ContinuousLinearMap.id ℝ ℝ)))) I₀ :=
      (PiLp.proj 2 (fun _ : V ↦ ℝ) i).hasStrictFDerivAt.comp I₀ (hF'.comp I₀ hinr)
    rw [inputSensitivity_apply]
    exact hcompI.hasFDerivAt.hasDerivAt.deriv
  have hmulVec : J *ᵥ (fun j ↦ v.ofLp j) = - inputSensitivity F X₀ I₀ := by
    ext i
    have hlin := DFunLike.congr_fun (spatialJacobian_toLin_eq hF') v
    have hi : (F' (v, 0)).ofLp i = (J *ᵥ (fun j ↦ v.ofLp j)) i := by
      have h1 : (F' (v, 0)).ofLp i =
          (Matrix.toLin (EuclideanSpace.basisFun V ℝ).toBasis
            (EuclideanSpace.basisFun V ℝ).toBasis J v).ofLp i :=
        congrArg (fun z ↦ z.ofLp i) hlin
      rw [h1, Matrix.toLin_apply]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hi, congrArg (fun z ↦ z.ofLp i) hDxv, PiLp.neg_apply, Pi.neg_apply, hInput_deriv i]
  have hcramer_vec : J.det • (fun j ↦ v.ofLp j) = J.cramer (- inputSensitivity F X₀ I₀) := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hmulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hvo_det : J.det * v.ofLp o = (J.updateCol o (- inputSensitivity F X₀ I₀)).det := by
    have := congrFun hcramer_vec o
    simpa [Matrix.cramer_apply] using this
  have hderiv_o : deriv (fun I ↦ (X I).ofLp o) I₀ = v.ofLp o := by
    have ho : HasFDerivAt (fun I : ℝ ↦ (PiLp.proj 2 (fun _ : V ↦ ℝ) o) (X I))
        ((PiLp.proj 2 (fun _ : V ↦ ℝ) o).comp (fderiv ℝ X I₀)) I₀ :=
      (PiLp.proj 2 (fun _ : V ↦ ℝ) o).hasFDerivAt.comp I₀ hDiff.hasFDerivAt
    exact ho.hasDerivAt.deriv
  have hq1 : deriv (fun I ↦ (X I).ofLp o) I₀ =
      (J.updateCol o (- inputSensitivity F X₀ I₀)).det / J.det := by
    rw [hderiv_o, eq_div_iff hJdet, mul_comm, hvo_det]
  refine ⟨hq1, ?_⟩
  have hneg_b : ∀ j ≠ ι, (- inputSensitivity F X₀ I₀) j = 0 := fun j hj ↦ by
    rw [Pi.neg_apply, hInput j hj, neg_zero]
  have hcramer_siso := cramer_updateCol_eq_sign_mul_sisoHomeostasisMatrix
    J ι o (- inputSensitivity F X₀ I₀) hneg_b
  let u := Equiv.Perm.sign (Equiv.swap ι o)
  refine ⟨- (u : ℤ), ?_, ?_⟩
  · rcases Int.units_eq_one_or u with h1 | h1 <;> simp [h1]
  · rw [hq1, hcramer_siso]
    simp only [u, Pi.neg_apply, Int.cast_neg]
    ring

/-- **Analytic SISO Implicit Function Theorem and Cramer's Rule**: at a linearly stable
equilibrium `(X₀, I₀)` of a SISO-admissible vector field `F`, there exists a local equilibrium
curve `X : ℝ → EuclideanSpace ℝ V`, strictly differentiable at `I₀`, with `X I₀ = X₀` and
`F (X I, I) = 0` near `I₀`, whose output sensitivity `deriv (fun I ↦ X I o) I₀` equals
`± (inputSensitivity F X₀ I₀ ι / (spatialJacobian F X₀ I₀).det) *
det (sisoHomeostasisMatrix (spatialJacobian F X₀ I₀) ι o)`. -/
theorem exists_implicitEq_and_cramer_siso [Fintype V] [DecidableEq V]
    {G : Digraph V} {ι o : V}
    {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ}
    (hAdm : IsAdmissibleSISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (spatialJacobian F X₀ I₀)) :
    ∃ X : ℝ → EuclideanSpace ℝ V,
      X I₀ = X₀ ∧
      (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) ∧
      (∃ X' : ℝ →L[ℝ] EuclideanSpace ℝ V, HasStrictFDerivAt X X' I₀) ∧
      deriv (fun I ↦ X I o) I₀ =
        ((spatialJacobian F X₀ I₀).updateCol o (-inputSensitivity F X₀ I₀)).det /
          (spatialJacobian F X₀ I₀).det ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        deriv (fun I ↦ X I o) I₀ =
          ε * (inputSensitivity F X₀ I₀ ι / (spatialJacobian F X₀ I₀).det) *
            (sisoHomeostasisMatrix (spatialJacobian F X₀ I₀) ι o).det := by
  have ⟨hEq, ⟨F', hF'⟩, _, _⟩ := hAdm
  let J := spatialJacobian F X₀ I₀
  have hJdet : J.det ≠ 0 := det_ne_zero_of_isLinearlyStableMatrix hStab
  let b := (EuclideanSpace.basisFun V ℝ).toBasis
  let Dx : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
    F' ∘L ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ V) ℝ
  have hDx_eq : Dx.toLinearMap = Matrix.toLin b b J := spatialJacobian_toLin_eq hF'
  let invLin : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toLin b b J⁻¹
  have hleft : ∀ x, invLin (Dx x) = x := fun x ↦ by
    have h1 : invLin (Dx x) = (invLin.comp Dx.toLinearMap) x := rfl
    rw [h1, hDx_eq, ← Matrix.toLin_mul b b b J⁻¹ J,
      Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJdet),
      Matrix.toLin_one, LinearMap.id_apply]
  have hright : ∀ y, Dx (invLin y) = y := fun y ↦ by
    have h1 : Dx (invLin y) = (Dx.toLinearMap.comp invLin) y := rfl
    rw [h1, hDx_eq, ← Matrix.toLin_mul b b b J J⁻¹,
      Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJdet),
      Matrix.toLin_one, LinearMap.id_apply]
  let eₗ : EuclideanSpace ℝ V ≃ₗ[ℝ] EuclideanSpace ℝ V :=
    { toFun := Dx
      invFun := invLin
      left_inv := hleft
      right_inv := hright
      map_add' := Dx.map_add
      map_smul' := Dx.map_smul }
  let e : EuclideanSpace ℝ V ≃L[ℝ] EuclideanSpace ℝ V := eₗ.toContinuousLinearEquiv
  let swapCLE : (ℝ × EuclideanSpace ℝ V) ≃L[ℝ] (EuclideanSpace ℝ V × ℝ) :=
    { toLinearEquiv := LinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ V)
      continuous_toFun := continuous_snd.prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk continuous_fst }
  let g : ℝ × EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun p ↦ F (p.2, p.1)
  have hg : HasStrictFDerivAt g (F' ∘L swapCLE.toContinuousLinearMap) (I₀, X₀) :=
    hF'.comp (I₀, X₀) swapCLE.toContinuousLinearMap.hasStrictFDerivAt
  have hinv : ((F' ∘L swapCLE.toContinuousLinearMap) ∘L
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ V)).IsInvertible := by
    refine ⟨e, ?_⟩
    ext x
    rfl
  let X := hg.implicitFunctionOfProdDomain hinv
  have hX₀ : X I₀ = X₀ := by
    change hg.implicitFunctionOfProdDomain hinv (I₀, X₀).1 = (I₀, X₀).2
    exact (hg.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0 := by
    filter_upwards [hg.eventually_apply_implicitFunctionOfProdDomain hinv] with I hI
    simpa [g, hEq] using hI
  have hStrict : HasStrictFDerivAt X _ I₀ :=
    hg.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  obtain ⟨hc1, hc2⟩ :=
    deriv_output_eq_cramer_of_eventually_eq hAdm hStab hX₀ hFX hStrict.differentiableAt
  exact ⟨X, hX₀, hFX, ⟨_, hStrict⟩, hc1, hc2⟩

/-- **Infinitesimal homeostasis determinant criterion**: when `inputSensitivity F X₀ I₀ ι ≠ 0`,
infinitesimal homeostasis `deriv (fun I ↦ X I o) I₀ = 0` holds if and only if
`(sisoHomeostasisMatrix (spatialJacobian F X₀ I₀) ι o).det = 0`. -/
theorem deriv_output_eq_zero_iff_det_sisoHomeostasisMatrix [Fintype V] [DecidableEq V]
    {G : Digraph V} {ι o : V}
    {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
    {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ} {X : ℝ → EuclideanSpace ℝ V}
    (hAdm : IsAdmissibleSISO G ι F X₀ I₀)
    (hStab : IsLinearlyStableMatrix (spatialJacobian F X₀ I₀))
    (hX₀ : X I₀ = X₀) (hFX : ∀ᶠ I in 𝓝 I₀, F (X I, I) = 0)
    (hDiff : DifferentiableAt ℝ X I₀)
    (hι : inputSensitivity F X₀ I₀ ι ≠ 0) :
    deriv (fun I ↦ X I o) I₀ = 0 ↔
      (sisoHomeostasisMatrix (spatialJacobian F X₀ I₀) ι o).det = 0 := by
  obtain ⟨_, ε, hε, hCramer⟩ :=
    deriv_output_eq_cramer_of_eventually_eq hAdm hStab hX₀ hFX hDiff
  have hJdet : (spatialJacobian F X₀ I₀).det ≠ 0 :=
    det_ne_zero_of_isLinearlyStableMatrix hStab
  have hε0 : (ε : ℝ) ≠ 0 := by
    rcases hε with rfl | rfl <;> norm_num
  rw [hCramer]
  simp only [mul_eq_zero, div_eq_zero_iff, hε0, hι, hJdet, false_or, or_false]

end CramerAndImplicit

end Dynamics
