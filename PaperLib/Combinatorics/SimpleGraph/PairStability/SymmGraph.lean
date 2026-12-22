/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GraphCore
public import PaperLib.Combinatorics.SimpleGraph.TensorPower
public import TauCeti.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Symmetric Graphs, Direct-Product Coprimality, and Signature Sets

This module develops the category `PaperLib.SimpleGraph.SymmGraph` of undirected symmetric graphs
possibly with self-loops ($\Gamma_0$), its direct-product algebra (`unitLoop`, `loopDiag`,
`tensorProd`, `comapEquiv`), canonical simple-graph embeddings (`ofSimpleGraph`,
`isoOfSimpleGraphIso`, `sumSelfIsoTensorProdLoopDiag`), Hammack–Imrich–Klavžar direct-product
coprimality (`AreCoprime`), the Galois-closure theory of common-neighborhood signature sets and
signature numbers (`symmSigSet`, `SymmSignatureSets`, `symmSignatureNumber`, `sigSet`,
`SignatureSets`, `signatureNumber`), and homomorphism-core (`IsGraphCore`) and ramified-graph
bounds (`IsRamified`).

## Main definitions

* `PaperLib.SimpleGraph.SymmGraph`, `PaperLib.SimpleGraph.SymmGraph.Adj`,
  `PaperLib.SimpleGraph.SymmGraph.mkOfAdj`, `PaperLib.SimpleGraph.SymmGraph.Iso`,
  `PaperLib.SimpleGraph.SymmGraph.unitLoop`, `PaperLib.SimpleGraph.SymmGraph.loopDiag`,
  `PaperLib.SimpleGraph.SymmGraph.tensorProd`, `PaperLib.SimpleGraph.SymmGraph.tensorProdComm`,
  `PaperLib.SimpleGraph.SymmGraph.tensorProdAssoc`,
  `PaperLib.SimpleGraph.SymmGraph.tensorProdCongr`,
  `PaperLib.SimpleGraph.SymmGraph.unitLoopTensorProdIso`,
  `PaperLib.SimpleGraph.SymmGraph.tensorProdUnitLoopIso`,
  `PaperLib.SimpleGraph.SymmGraph.comapEquiv`, `PaperLib.SimpleGraph.SymmGraph.comapEquivIso`:
  symmetric graphs (loops permitted), isomorphisms, and direct-product algebra.
* `PaperLib.SimpleGraph.ofSimpleGraph`, `PaperLib.SimpleGraph.isoOfSimpleGraphIso`,
  `PaperLib.SimpleGraph.sumSelfIsoTensorProdLoopDiag`: canonical embedding of `SimpleGraph` into
  `SymmGraph` and decomposition of `G ⊕g G`.
* `PaperLib.SimpleGraph.AreCoprime`: direct-product coprimality in symmetric graphs possibly with
  self-loops.
* `PaperLib.SimpleGraph.symmNeighborSet`, `PaperLib.SimpleGraph.symmSigSet`,
  `PaperLib.SimpleGraph.SymmSignatureSets`, `PaperLib.SimpleGraph.symmSignatureNumber`,
  `PaperLib.SimpleGraph.symmMaxWitness`, `PaperLib.SimpleGraph.SymmMaxWitnesses`,
  `PaperLib.SimpleGraph.sigSet`, `PaperLib.SimpleGraph.SignatureSets`,
  `PaperLib.SimpleGraph.signatureNumber`, `PaperLib.SimpleGraph.maxWitness`,
  `PaperLib.SimpleGraph.MaxWitnesses`: common-neighborhood operators and maximal witnesses.
* `PaperLib.SimpleGraph.IsRamified`: ramified simple graphs.

## Main results

* `PaperLib.SimpleGraph.not_areCoprime_of_factor`,
  `PaperLib.SimpleGraph.areCoprime_of_coprime_card`,
  `PaperLib.SimpleGraph.areCoprime_of_not_isBipartite_completeGraph_fin_two`,
  `PaperLib.SimpleGraph.areCoprime_of_isRegularOfDegree_coprime`, and witnesses
  `PaperLib.SimpleGraph.areCoprime_completeGraph_fin_three_fin_four`,
  `PaperLib.SimpleGraph.exists_disconnected_regular_coprime_degree_not_isBipartite_not_areCoprime`:
  coprimality criteria, refutations, and the disconnected regular sharpness witness.
* `PaperLib.SimpleGraph.symmSigSet_symmSigSet_eq`, `PaperLib.SimpleGraph.sigSet_sigSet_eq`,
  `PaperLib.SimpleGraph.symmSignatureSets_eq_symmMaxWitnesses`,
  `PaperLib.SimpleGraph.signatureSets_eq_maxWitnesses`: Galois involution $S(S(A)) = A$ and
  signature-set / maximal-witness duality $\mathcal{S}(H) = \mathcal{M}(H)$.
* `PaperLib.SimpleGraph.symmSignatureNumber_tensorProd`,
  `PaperLib.SimpleGraph.signatureNumber_tensorProd`: multiplicativity
  $s(H_1 \times H_2) = s(H_1) \cdot s(H_2)$ under direct products.
* `PaperLib.SimpleGraph.signatureNumber_le_two_pow_sub_two`,
  `PaperLib.SimpleGraph.signatureNumber_eq_two_pow_sub_two_iff_eq_top`,
  `PaperLib.SimpleGraph.card_le_signatureNumber_of_isGraphCore`,
  `PaperLib.SimpleGraph.signatureNumber_le_of_embedding`: extremal bounds
  $|V(H)| \le s(H) \le 2^{|V(H)|} - 2$ and induced-subgraph monotonicity.

## References

* G. Sabidussi, *Graph multiplication*, Mathematische Zeitschrift 72 (1959), 446–457,
  doi:10.1007/bf01162967.
* P. M. Weichsel, *The Kronecker Product of Graphs*, Proceedings of the American Mathematical
  Society 13 (1962), 47–52, doi:10.1090/s0002-9939-1962-0133816-6.
* P. Hell, J. Nešetřil, *Graphs and Homomorphisms*, Oxford Lecture Series in Mathematics and Its
  Applications, vol. 28, Oxford University Press, 2004, ISBN 978-0-19-852817-3.
* R. Hammack, W. Imrich, S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  ISBN 978-1-4398-1304-1.
* K. Okrasa, P. Rzążewski, *Fine-grained complexity of the graph homomorphism problem for
  bounded-treewidth graphs*, SIAM Journal on Discrete Mathematics 35(2) (2021), 1215–1242,
  doi:10.1137/20M1353708.
* Yan-Li Qin, Binzhou Xia, Sanming Zhou, *Stability of graph pairs involving vertex-transitive
  graphs*, arXiv:2210.06777 (2022) (source licensed under CC BY 4.0).

## Tags

symmetric graph, direct product, tensor product, coprimality, signature set, Galois connection,
homomorphism core
-/

public section

open Function Set

namespace PaperLib.SimpleGraph

universe u v w u₁ v₁

/-! ### 1. Symmetric Graphs (Loops Allowed) and Direct-Product Algebra -/

section SymmGraphCarrier

/-- Undirected graph possibly with loops on vertex type `V`, serving as the ambient category `Γ₀`
for direct-product prime factorization, coprimality, and signature-set theory. -/
structure SymmGraph (V : Type*) where
  /-- Symmetric adjacency relation encoded as a set of ordered pairs (loops `(v, v)` permitted). -/
  edgeRel : Set (V × V)
  /-- Symmetry of adjacency. -/
  edgeRel_symm : ∀ ⦃u v : V⦄, (u, v) ∈ edgeRel → (v, u) ∈ edgeRel

namespace SymmGraph

variable {U V W V' W' : Type*}

/-- Adjacency predicate on `SymmGraph`. -/
@[expose]
def Adj (G : SymmGraph V) (u v : V) : Prop :=
  (u, v) ∈ G.edgeRel

@[ext]
theorem ext {G H : SymmGraph V} (h : ∀ u v : V, G.Adj u v ↔ H.Adj u v) : G = H := by
  cases G; cases H
  simp only [mk.injEq]
  ext ⟨u, v⟩
  exact h u v

/-- Construct a `SymmGraph` from a symmetric binary relation. -/
@[expose]
def mkOfAdj (adj : V → V → Prop) (hsymm : ∀ ⦃u v : V⦄, adj u v → adj v u) : SymmGraph V where
  edgeRel := {p : V × V | adj p.1 p.2}
  edgeRel_symm _ _ h := hsymm h

@[simp]
theorem mkOfAdj_adj (adj : V → V → Prop) (hsymm : ∀ ⦃u v : V⦄, adj u v → adj v u)
    (u v : V) : (mkOfAdj adj hsymm).Adj u v ↔ adj u v :=
  Iff.rfl

/-- Adjacency in a symmetric graph is symmetric. -/
@[symm]
theorem symm (G : SymmGraph V) {u v : V} (h : G.Adj u v) : G.Adj v u :=
  G.edgeRel_symm h

/-- Graph isomorphism between symmetric graphs (preserving and reflecting adjacency). -/
abbrev Iso (G : SymmGraph V) (H : SymmGraph W) : Type _ :=
  RelIso G.Adj H.Adj

@[inherit_doc]
scoped[PaperLib.SimpleGraph.SymmGraph] infixr:25 " ≃sg " => PaperLib.SimpleGraph.SymmGraph.Iso

open scoped PaperLib.SimpleGraph.SymmGraph

/-- Single-vertex looped symmetric graph $K_1^*$, the multiplicative unit for direct products. -/
@[expose]
def unitLoop : SymmGraph Unit :=
  mkOfAdj (fun _ _ ↦ True) (fun _ _ _ ↦ trivial)

/-- Adjacency in `SymmGraph.unitLoop` holds unconditionally. -/
@[simp, grind =]
theorem unitLoop_adj (u v : Unit) : unitLoop.Adj u v ↔ True := Iff.rfl

/-- Discrete looped symmetric graph on `α`: each vertex carries a self-loop and no edges join
distinct vertices. Tensoring with `loopDiag Bool` duplicates a graph into two disjoint copies. -/
@[expose]
def loopDiag (α : Type*) : SymmGraph α :=
  mkOfAdj (fun x y ↦ x = y) (fun _ _ h ↦ h.symm)

/-- Adjacency in `SymmGraph.loopDiag` is vertex equality. -/
@[simp, grind =]
theorem loopDiag_adj (α : Type*) (x y : α) : (loopDiag α).Adj x y ↔ x = y := Iff.rfl

/-- Direct (tensor) product $G \times H$ of two symmetric graphs. -/
@[expose]
def tensorProd (G : SymmGraph V) (H : SymmGraph W) : SymmGraph (V × W) :=
  mkOfAdj (fun x y ↦ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2) (fun _ _ h ↦ ⟨G.symm h.1, H.symm h.2⟩)

/-- Adjacency in `SymmGraph.tensorProd` factors coordinatewise. -/
@[simp, grind =]
theorem tensorProd_adj (G : SymmGraph V) (H : SymmGraph W) (x y : V × W) :
    (G.tensorProd H).Adj x y ↔ G.Adj x.1 y.1 ∧ H.Adj x.2 y.2 := Iff.rfl

/-- Commutativity isomorphism for `SymmGraph.tensorProd`. -/
@[expose]
def tensorProdComm (G : SymmGraph V) (H : SymmGraph W) : G.tensorProd H ≃sg H.tensorProd G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := and_comm

theorem tensorProdComm_apply (G : SymmGraph V) (H : SymmGraph W) (x : V × W) :
    G.tensorProdComm H x = (x.2, x.1) := rfl

theorem tensorProdComm_symm_apply (G : SymmGraph V) (H : SymmGraph W) (y : W × V) :
    (G.tensorProdComm H).symm y = (y.2, y.1) := rfl

/-- Associativity isomorphism for `SymmGraph.tensorProd`. -/
@[expose]
def tensorProdAssoc (G : SymmGraph V) (H : SymmGraph W) (I : SymmGraph U) :
    (G.tensorProd H).tensorProd I ≃sg G.tensorProd (H.tensorProd I) where
  toEquiv := Equiv.prodAssoc V W U
  map_rel_iff' := and_assoc.symm

theorem tensorProdAssoc_apply (G : SymmGraph V) (H : SymmGraph W) (I : SymmGraph U)
    (x : (V × W) × U) : G.tensorProdAssoc H I x = (x.1.1, x.1.2, x.2) := rfl

theorem tensorProdAssoc_symm_apply (G : SymmGraph V) (H : SymmGraph W) (I : SymmGraph U)
    (y : V × W × U) : (G.tensorProdAssoc H I).symm y = ((y.1, y.2.1), y.2.2) := rfl

/-- Congruence isomorphism for `SymmGraph.tensorProd`. -/
@[expose]
def tensorProdCongr {G : SymmGraph V} {G' : SymmGraph V'} {H : SymmGraph W} {H' : SymmGraph W'}
    (eG : G ≃sg G') (eH : H ≃sg H') : G.tensorProd H ≃sg G'.tensorProd H' where
  toEquiv := eG.toEquiv.prodCongr eH.toEquiv
  map_rel_iff' := by simp [eG.map_rel_iff, eH.map_rel_iff]

theorem tensorProdCongr_apply {G : SymmGraph V} {G' : SymmGraph V'} {H : SymmGraph W}
    {H' : SymmGraph W'} (eG : G ≃sg G') (eH : H ≃sg H') (x : V × W) :
    SymmGraph.tensorProdCongr eG eH x = (eG x.1, eH x.2) := rfl

theorem tensorProdCongr_symm_apply {G : SymmGraph V} {G' : SymmGraph V'} {H : SymmGraph W}
    {H' : SymmGraph W'} (eG : G ≃sg G') (eH : H ≃sg H') (y : V' × W') :
    (SymmGraph.tensorProdCongr eG eH).symm y = (eG.symm y.1, eH.symm y.2) := rfl

/-- Left unit isomorphism `unitLoop.tensorProd G ≃sg G`. -/
@[expose]
def unitLoopTensorProdIso (G : SymmGraph V) : unitLoop.tensorProd G ≃sg G where
  toEquiv := Equiv.punitProd V
  map_rel_iff' := by simp

theorem unitLoopTensorProdIso_apply (G : SymmGraph V) (x : Unit × V) :
    G.unitLoopTensorProdIso x = x.2 := rfl

theorem unitLoopTensorProdIso_symm_apply (G : SymmGraph V) (v : V) :
    G.unitLoopTensorProdIso.symm v = ((), v) := rfl

/-- Right unit isomorphism `G.tensorProd unitLoop ≃sg G`. -/
@[expose]
def tensorProdUnitLoopIso (G : SymmGraph V) : G.tensorProd unitLoop ≃sg G where
  toEquiv := Equiv.prodPUnit V
  map_rel_iff' := by simp

theorem tensorProdUnitLoopIso_apply (G : SymmGraph V) (x : V × Unit) :
    G.tensorProdUnitLoopIso x = x.1 := rfl

theorem tensorProdUnitLoopIso_symm_apply (G : SymmGraph V) (v : V) :
    G.tensorProdUnitLoopIso.symm v = (v, ()) := rfl

/-- Pullback of a symmetric graph along any bijection `e : V' ≃ V`. -/
@[expose]
def comapEquiv (G : SymmGraph V) (e : V' ≃ V) : SymmGraph V' :=
  mkOfAdj (fun u v ↦ G.Adj (e u) (e v)) (fun _ _ h ↦ G.symm h)

/-- Adjacency in `SymmGraph.comapEquiv`. -/
@[simp, grind =]
theorem comapEquiv_adj (G : SymmGraph V) (e : V' ≃ V) (u v : V') :
    (G.comapEquiv e).Adj u v ↔ G.Adj (e u) (e v) := Iff.rfl

/-- Canonical isomorphism `G.comapEquiv e ≃sg G`. -/
@[expose]
def comapEquivIso (G : SymmGraph V) (e : V' ≃ V) : G.comapEquiv e ≃sg G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

theorem comapEquivIso_apply (G : SymmGraph V) (e : V' ≃ V) (v : V') :
    G.comapEquivIso e v = e v := rfl

theorem comapEquivIso_symm_apply (G : SymmGraph V) (e : V' ≃ V) (v : V) :
    (G.comapEquivIso e).symm v = e.symm v := rfl

end SymmGraph

open scoped PaperLib.SimpleGraph.SymmGraph

/-- Canonical embedding of a loopless `_root_.SimpleGraph V` into `SymmGraph V`. -/
@[expose]
def ofSimpleGraph {V : Type*} (G : _root_.SimpleGraph V) : SymmGraph V :=
  SymmGraph.mkOfAdj G.Adj (fun _ _ h ↦ h.symm)

@[simp, grind =]
theorem ofSimpleGraph_adj {V : Type*} (G : _root_.SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v := Iff.rfl

/-- Compatibility of `ofSimpleGraph` with `_root_.SimpleGraph.tensorProd`. -/
@[simp]
theorem ofSimpleGraph_tensorProd {V W : Type*} (G : _root_.SimpleGraph V)
    (H : _root_.SimpleGraph W) :
    ofSimpleGraph (_root_.SimpleGraph.tensorProd G H) =
      (ofSimpleGraph G).tensorProd (ofSimpleGraph H) := by
  ext u v; rfl

/-- Lift a simple-graph isomorphism `G ≃g H` to a `SymmGraph.Iso`. -/
@[expose]
def isoOfSimpleGraphIso {V W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (e : G ≃g H) : ofSimpleGraph G ≃sg ofSimpleGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_rel_iff

theorem isoOfSimpleGraphIso_apply {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (e : G ≃g H) (v : V) :
    isoOfSimpleGraphIso e v = e v := rfl

/-- Disjoint sum `G ⊕g G` is isomorphic in `SymmGraph` to
`(ofSimpleGraph G).tensorProd (SymmGraph.loopDiag Bool)`. -/
@[expose]
def sumSelfIsoTensorProdLoopDiag {V : Type*} (G : _root_.SimpleGraph V) :
    ofSimpleGraph (G ⊕g G) ≃sg (ofSimpleGraph G).tensorProd (SymmGraph.loopDiag Bool) where
  toEquiv :=
    { toFun := fun | .inl v => (v, false) | .inr v => (v, true)
      invFun := fun (v, b) ↦ if b then .inr v else .inl v
      left_inv := by rintro (v | v) <;> rfl
      right_inv := by rintro ⟨v, false | true⟩ <;> rfl }
  map_rel_iff' := by rintro (u | u) (v | v) <;> simp

@[simp, grind =]
theorem sumSelfIsoTensorProdLoopDiag_inl {V : Type*} (G : _root_.SimpleGraph V) (v : V) :
    sumSelfIsoTensorProdLoopDiag G (.inl v) = (v, false) := rfl

@[simp, grind =]
theorem sumSelfIsoTensorProdLoopDiag_inr {V : Type*} (G : _root_.SimpleGraph V) (v : V) :
    sumSelfIsoTensorProdLoopDiag G (.inr v) = (v, true) := rfl

@[simp, grind =]
theorem sumSelfIsoTensorProdLoopDiag_symm_apply {V : Type*} (G : _root_.SimpleGraph V)
    (x : V × Bool) :
    (sumSelfIsoTensorProdLoopDiag G).symm x = if x.2 then .inr x.1 else .inl x.1 := rfl

end SymmGraphCarrier

open scoped PaperLib.SimpleGraph.SymmGraph

/-! ### 2. Direct-Product Coprimality and Sufficient Criteria -/

section Coprimality

/-- Direct-product coprimality of simple graphs `G` and `H` in the Hammack–Imrich–Klavžar category
of symmetric graphs possibly with loops: there exists no nontrivial symmetric graph `Δ` (with
`Nontrivial D`) dividing both `G` and `H` under `SymmGraph.tensorProd`. -/
@[expose]
def AreCoprime {V : Type u} {W : Type v} (G : _root_.SimpleGraph V)
    (H : _root_.SimpleGraph W) : Prop :=
  ¬ ∃ (D : Type (max u v)) (V₁ : Type u) (W₁ : Type v)
      (_ : Nontrivial D) (Δ : SymmGraph D) (G₁ : SymmGraph V₁) (H₁ : SymmGraph W₁),
      Nonempty (ofSimpleGraph G ≃sg G₁.tensorProd Δ) ∧
      Nonempty (ofSimpleGraph H ≃sg H₁.tensorProd Δ)

/-- Logical characterization of `PaperLib.SimpleGraph.AreCoprime`. -/
@[grind =]
theorem areCoprime_iff {V : Type u} {W : Type v} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} :
    AreCoprime G H ↔
      ¬ ∃ (D : Type (max u v)) (V₁ : Type u) (W₁ : Type v)
          (_ : Nontrivial D) (Δ : SymmGraph D) (G₁ : SymmGraph V₁) (H₁ : SymmGraph W₁),
          Nonempty (ofSimpleGraph G ≃sg G₁.tensorProd Δ) ∧
          Nonempty (ofSimpleGraph H ≃sg H₁.tensorProd Δ) := Iff.rfl

private noncomputable def equivRangeOfInjective {α β : Type*} (f : α → β)
    (hf : Injective f) : Set.range f ≃ α :=
  (Equiv.ofInjective f hf).symm

private lemma nontrivial_ulift {α : Type*} [h : Nontrivial α] : Nontrivial (ULift α) := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨⟨⟨a⟩, ⟨b⟩, fun heq ↦ hab (congrArg ULift.down heq)⟩⟩

private lemma nontrivial_congr {α β : Type*} [h : Nontrivial α] (e : α ≃ β) : Nontrivial β := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨⟨e a, e b, fun heq ↦ hab (e.injective heq)⟩⟩

private lemma transport_prod_empty_left {V : Type u} {V₁' : Type*} {D' : Type*} {D : Type (max u v)}
    {G : SymmGraph V} {G₁' : SymmGraph V₁'} {Δ' : SymmGraph D'} {Δ : SymmGraph D}
    (hV : IsEmpty V) [Nonempty D'] (eG : G ≃sg G₁'.tensorProd Δ') :
    ∃ G₁ : SymmGraph (PEmpty : Type u), Nonempty (G ≃sg G₁.tensorProd Δ) := by
  classical
  let d₀ : D' := Classical.arbitrary D'
  have _ : IsEmpty V₁' := ⟨fun v₁ ↦ hV.false (eG.symm (v₁, d₀))⟩
  let G₁ : SymmGraph (PEmpty : Type u) :=
    SymmGraph.mkOfAdj (fun a _ ↦ PEmpty.elim a) (fun a _ _ ↦ PEmpty.elim a)
  refine ⟨G₁, ⟨⟨⟨fun v ↦ hV.elim v, fun p ↦ PEmpty.elim p.1,
    fun v ↦ hV.elim v, fun p ↦ PEmpty.elim p.1⟩, fun {x _} ↦ hV.elim x⟩⟩⟩

private lemma transport_prod_nonempty {V : Type u} {V₁' : Type*} {D' : Type*} {D : Type (max u v)}
    {G : SymmGraph V} {G₁' : SymmGraph V₁'} {Δ' : SymmGraph D'} {Δ : SymmGraph D}
    [Nonempty V] (eD : D ≃ D') (hΔ : Δ = Δ'.comapEquiv eD)
    (eG : G ≃sg G₁'.tensorProd Δ') :
    ∃ (V₁ : Type u) (G₁ : SymmGraph V₁), Nonempty (G ≃sg G₁.tensorProd Δ) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let d₀ : D' := (eG v₀).2
  let f : V₁' → V := fun v₁ ↦ eG.symm (v₁, d₀)
  have hf : Injective f := fun a b hab ↦ by
    have h := congrArg (fun x ↦ (eG x).1) hab
    simpa [f] using h
  let eV₁ : Set.range f ≃ V₁' := equivRangeOfInjective f hf
  let G₁ : SymmGraph (Set.range f) := G₁'.comapEquiv eV₁
  have hiso₁ : G₁ ≃sg G₁' := G₁'.comapEquivIso eV₁
  have hisoD : Δ ≃sg Δ' := by rw [hΔ]; exact Δ'.comapEquivIso eD
  exact ⟨Set.range f, G₁, ⟨eG.trans (SymmGraph.tensorProdCongr hiso₁ hisoD).symm⟩⟩

/-- Universe-polymorphic refutation of `AreCoprime`: any nontrivial common `SymmGraph` factor
in arbitrary universes refutes `AreCoprime G H`. -/
theorem not_areCoprime_of_factor {V : Type u} {W : Type v} {D' : Type w} {V₁' : Type u₁}
    {W₁' : Type v₁} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} [hD : Nontrivial D']
    {Δ : SymmGraph D'} {G₁ : SymmGraph V₁'} {H₁ : SymmGraph W₁'}
    (eG : ofSimpleGraph G ≃sg G₁.tensorProd Δ) (eH : ofSimpleGraph H ≃sg H₁.tensorProd Δ) :
    ¬ AreCoprime G H := by
  classical
  rw [areCoprime_iff]; push Not
  rcases isEmpty_or_nonempty V with hVe | hVne
  · rcases isEmpty_or_nonempty W with hWe | hWne
    · let D : Type (max u v) := ULift Bool
      have hDn : Nontrivial D := nontrivial_ulift
      let Δ₀ : SymmGraph D := SymmGraph.mkOfAdj (fun _ _ ↦ False) (fun _ _ h ↦ h)
      let G₁₀ : SymmGraph (PEmpty : Type u) :=
        SymmGraph.mkOfAdj (fun a _ ↦ PEmpty.elim a) (fun a _ _ ↦ PEmpty.elim a)
      let H₁₀ : SymmGraph (PEmpty : Type v) :=
        SymmGraph.mkOfAdj (fun a _ ↦ PEmpty.elim a) (fun a _ _ ↦ PEmpty.elim a)
      refine ⟨D, PEmpty, PEmpty, hDn, Δ₀, G₁₀, H₁₀, ?_, ?_⟩
      · exact ⟨⟨⟨fun v ↦ hVe.elim v, fun p ↦ PEmpty.elim p.1,
          fun v ↦ hVe.elim v, fun p ↦ PEmpty.elim p.1⟩, fun {x _} ↦ hVe.elim x⟩⟩
      · exact ⟨⟨⟨fun w ↦ hWe.elim w, fun p ↦ PEmpty.elim p.1,
          fun w ↦ hWe.elim w, fun p ↦ PEmpty.elim p.1⟩, fun {x _} ↦ hWe.elim x⟩⟩
    · obtain ⟨w₀⟩ := hWne
      let w₁ : W₁' := (eH w₀).1
      let emb : D' → W := fun d ↦ eH.symm (w₁, d)
      have hemb : Injective emb := fun a b hab ↦ by
        simpa [emb] using congrArg (fun x ↦ (eH x).2) hab
      let eD : ULift.{u} (Set.range emb) ≃ D' :=
        Equiv.ulift.trans (equivRangeOfInjective emb hemb)
      have hDn : Nontrivial (ULift.{u} (Set.range emb)) := nontrivial_congr eD.symm
      let Δ₀ : SymmGraph (ULift.{u} (Set.range emb)) := Δ.comapEquiv eD
      obtain ⟨G₁₀, hG₀⟩ := transport_prod_empty_left (V₁' := V₁') (Δ := Δ₀) hVe eG
      have : Nonempty W := ⟨w₀⟩
      obtain ⟨W₁, H₁₀, hH₀⟩ := transport_prod_nonempty eD rfl eH
      exact ⟨ULift.{u} (Set.range emb), PEmpty, W₁, hDn, Δ₀, G₁₀, H₁₀, hG₀, hH₀⟩
  · obtain ⟨v₀⟩ := hVne
    let v₁ : V₁' := (eG v₀).1
    let emb : D' → V := fun d ↦ eG.symm (v₁, d)
    have hemb : Injective emb := fun a b hab ↦ by
      simpa [emb] using congrArg (fun x ↦ (eG x).2) hab
    let eD : ULift.{v} (Set.range emb) ≃ D' := Equiv.ulift.trans (equivRangeOfInjective emb hemb)
    have hDn : Nontrivial (ULift.{v} (Set.range emb)) := nontrivial_congr eD.symm
    let Δ₀ : SymmGraph (ULift.{v} (Set.range emb)) := Δ.comapEquiv eD
    have : Nonempty V := ⟨v₀⟩
    obtain ⟨V₁, G₁₀, hG₀⟩ := transport_prod_nonempty eD rfl eG
    rcases isEmpty_or_nonempty W with hWe | hWne
    · obtain ⟨H₁₀, hH₀⟩ := transport_prod_empty_left (V₁' := W₁') (Δ := Δ₀) hWe eH
      exact ⟨ULift.{v} (Set.range emb), V₁, PEmpty, hDn, Δ₀, G₁₀, H₁₀, hG₀, hH₀⟩
    · have : Nonempty W := hWne
      obtain ⟨W₁, H₁₀, hH₀⟩ := transport_prod_nonempty eD rfl eH
      exact ⟨ULift.{v} (Set.range emb), V₁, W₁, hDn, Δ₀, G₁₀, H₁₀, hG₀, hH₀⟩

/-- Simple-graph specialization of `not_areCoprime_of_factor`: a common nontrivial simple-graph
tensor factor refutes `AreCoprime G H`. -/
theorem not_areCoprime_of_simpleGraph_factor {V : Type u} {W : Type v} {D' : Type w} {V₁' : Type u₁}
    {W₁' : Type v₁} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} [Nontrivial D']
    {Δ : _root_.SimpleGraph D'} {G₁ : _root_.SimpleGraph V₁'} {H₁ : _root_.SimpleGraph W₁'}
    (eG : G ≃g _root_.SimpleGraph.tensorProd G₁ Δ)
    (eH : H ≃g _root_.SimpleGraph.tensorProd H₁ Δ) : ¬ AreCoprime G H :=
  not_areCoprime_of_factor
    ({ toEquiv := eG.toEquiv, map_rel_iff' := eG.map_rel_iff } :
      ofSimpleGraph G ≃sg (ofSimpleGraph G₁).tensorProd (ofSimpleGraph Δ))
    ({ toEquiv := eH.toEquiv, map_rel_iff' := eH.map_rel_iff } :
      ofSimpleGraph H ≃sg (ofSimpleGraph H₁).tensorProd (ofSimpleGraph Δ))

/-- No graph on a nontrivial vertex type is coprime to itself. -/
theorem not_areCoprime_self_of_nontrivial {V : Type*} [Nontrivial V] (G : _root_.SimpleGraph V) :
    ¬ AreCoprime G G :=
  not_areCoprime_of_factor
    (SymmGraph.unitLoopTensorProdIso (ofSimpleGraph G)).symm
    (SymmGraph.unitLoopTensorProdIso (ofSimpleGraph G)).symm

/-- Duplicate disjoint sums `G ⊕g G` and `H ⊕g H` share `SymmGraph.loopDiag Bool` and hence are
never coprime. -/
theorem not_areCoprime_sum_self {V W : Type*} (G : _root_.SimpleGraph V)
    (H : _root_.SimpleGraph W) :
    ¬ AreCoprime (G ⊕g G) (H ⊕g H) :=
  not_areCoprime_of_factor (sumSelfIsoTensorProdLoopDiag G) (sumSelfIsoTensorProdLoopDiag H)

/-- Coprimality is symmetric in the two graph arguments. -/
theorem AreCoprime.symm {V : Type u} {W : Type v} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (h : AreCoprime G H) : AreCoprime H G := by
  intro ⟨D, W₁, V₁, hD, Δ, H₁, G₁, ⟨eH⟩, ⟨eG⟩⟩
  exact not_areCoprime_of_factor eG eH h

/-- Graph isomorphisms preserve and reflect `AreCoprime`. -/
theorem Iso.areCoprime_iff {V V' W W' : Type*} {G : _root_.SimpleGraph V}
    {G' : _root_.SimpleGraph V'} {H : _root_.SimpleGraph W} {H' : _root_.SimpleGraph W'}
    (eG : G ≃g G') (eH : H ≃g H') :
    AreCoprime G H ↔ AreCoprime G' H' := by
  constructor <;> intro h hbad <;> obtain ⟨D, V₁, W₁, hD, Δ, G₁, H₁, ⟨e1⟩, ⟨e2⟩⟩ := hbad
  · exact not_areCoprime_of_factor
      ((isoOfSimpleGraphIso eG).trans e1) ((isoOfSimpleGraphIso eH).trans e2) h
  · exact not_areCoprime_of_factor
      ((isoOfSimpleGraphIso eG.symm).trans e1) ((isoOfSimpleGraphIso eH.symm).trans e2) h

/-- Two finite graphs of coprime vertex orders are coprime. -/
theorem areCoprime_of_coprime_card {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (hcop : Nat.Coprime (Nat.card V) (Nat.card W)) :
    AreCoprime G H := by
  rintro ⟨D, V₁, W₁, hD, Δ, G₁, H₁, ⟨eG⟩, ⟨eH⟩⟩
  have hfinD : Finite D := by
    obtain ⟨d₀, _, _⟩ := hD
    rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
    · have : IsEmpty V := ⟨fun v ↦ hV₁.false (eG v).1⟩
      rcases isEmpty_or_nonempty W₁ with hW₁ | hW₁
      · have : IsEmpty W := ⟨fun w ↦ hW₁.false (eH w).1⟩
        simp at hcop
      · obtain ⟨w₁⟩ := hW₁
        exact Finite.of_injective (fun d ↦ eH.symm (w₁, d)) fun a b hab ↦ by
          simpa using congrArg (fun x ↦ (eH x).2) hab
    · obtain ⟨v₁⟩ := hV₁
      exact Finite.of_injective (fun d ↦ eG.symm (v₁, d)) fun a b hab ↦ by
        simpa using congrArg (fun x ↦ (eG x).2) hab
  have hVcard : Nat.card V = Nat.card V₁ * Nat.card D := by
    rw [Nat.card_congr eG.toEquiv, Nat.card_prod]
  have hWcard : Nat.card W = Nat.card W₁ * Nat.card D := by
    rw [Nat.card_congr eH.toEquiv, Nat.card_prod]
  have hdvd : Nat.card D ∣ Nat.gcd (Nat.card V) (Nat.card W) :=
    Nat.dvd_gcd ⟨Nat.card V₁, by rw [hVcard, mul_comm]⟩ ⟨Nat.card W₁, by rw [hWcard, mul_comm]⟩
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
  have h2 : 2 ≤ Nat.card D := Finite.one_lt_card
  omega

private lemma isBipartite_of_symmGraph_color {V V₁ D : Type*} {G : _root_.SimpleGraph V}
    {G₁ : SymmGraph V₁} {Δ : SymmGraph D} (eG : ofSimpleGraph G ≃sg G₁.tensorProd Δ)
    (c : D → Bool) (hc : ∀ x y : D, Δ.Adj x y → c x ≠ c y) : G.IsBipartite := by
  refine ⟨G.recolorOfEquiv finTwoEquiv.symm
    (_root_.SimpleGraph.Coloring.mk (fun v ↦ c (eG v).2) fun {u v} hadj ↦ ?_)⟩
  have hprod :=
    (eG.map_rel_iff (a := u) (b := v) |>.mpr (show (ofSimpleGraph G).Adj u v from hadj)).2
  exact hc _ _ hprod

private lemma mem_two_elem_of_card_two {D : Type*} [Finite D] (hcard : Nat.card D = 2)
    {d₀ d₁ : D} (hne : d₀ ≠ d₁) (x : D) : x = d₀ ∨ x = d₁ := by
  by_contra hnot; push Not at hnot
  have hinj : Injective (fun i : Fin 3 ↦ ![d₀, d₁, x] i) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hnot.1, hnot.2, hnot.1.symm, hnot.2.symm]
  have : Fintype D := Fintype.ofFinite D
  have h3 : 3 ≤ Fintype.card D := by simpa using Fintype.card_le_of_injective _ hinj
  rw [Nat.card_eq_fintype_card] at hcard; omega

/-- Any non-bipartite graph is coprime to `K_2` (`completeGraph (Fin 2)`). -/
theorem areCoprime_of_not_isBipartite_completeGraph_fin_two {V : Type*}
    {G : _root_.SimpleGraph V} (hnb : ¬ G.IsBipartite) :
    AreCoprime G (_root_.SimpleGraph.completeGraph (Fin 2)) := by
  classical
  rintro ⟨D, V₁, W₁, hD, Δ, G₁, H₁, ⟨eG⟩, ⟨eH⟩⟩
  have hfinD : Finite D := by
    rcases isEmpty_or_nonempty W₁ with hW₁ | hW₁
    · exact hW₁.elim (eH (0 : Fin 2)).1
    · obtain ⟨w₁⟩ := hW₁
      exact Finite.of_injective (fun d ↦ eH.symm (w₁, d)) fun a b hab ↦ by
        simpa using congrArg (fun x ↦ (eH x).2) hab
  have hD2 : 2 ≤ Nat.card D := Finite.one_lt_card
  have hWcard : 2 = Nat.card W₁ * Nat.card D := by
    simpa [Nat.card_prod] using Nat.card_congr eH.toEquiv
  have hW₁_ge : 1 ≤ Nat.card W₁ := Nat.pos_of_ne_zero fun hz ↦ by
    rw [hz, zero_mul] at hWcard; exact absurd hWcard (by decide)
  have hW₁_eq : Nat.card W₁ = 1 := by nlinarith
  have hD_eq : Nat.card D = 2 := by rw [hW₁_eq, one_mul] at hWcard; exact hWcard.symm
  obtain ⟨d₀, d₁, hne⟩ := hD
  have hfinW₁ : Finite W₁ := Finite.of_injective (fun w ↦ eH.symm (w, d₀)) fun a b hab ↦ by
    simpa using congrArg (fun x ↦ (eH x).1) hab
  have : Subsingleton W₁ := Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hloopless : ∀ d : D, ¬ Δ.Adj d d := fun d hdd ↦ by
    have h01 : (ofSimpleGraph (_root_.SimpleGraph.completeGraph (Fin 2))).Adj 0 1 := Fin.zero_ne_one
    have h01' := (eH.map_rel_iff (a := (0 : Fin 2)) (b := (1 : Fin 2))).mpr h01
    have hloop : H₁.Adj (eH (0 : Fin 2)).1 (eH (0 : Fin 2)).1 := by
      simpa [Subsingleton.elim (eH (1 : Fin 2)).1 (eH (0 : Fin 2)).1] using h01'.1
    have hbad : (H₁.tensorProd Δ).Adj ((eH 0).1, d) ((eH 0).1, d) := ⟨hloop, hdd⟩
    exact (_root_.SimpleGraph.completeGraph (Fin 2)).loopless.irrefl _
      ((eH.symm.map_rel_iff (a := ((eH (0 : Fin 2)).1, d))
        (b := ((eH (0 : Fin 2)).1, d))).mpr hbad)
  let c : D → Bool := fun d ↦ decide (d = d₀)
  refine hnb (isBipartite_of_symmGraph_color eG c fun x y hxy ↦ ?_)
  have hxy_ne : x ≠ y := fun heq ↦ hloopless y (heq ▸ hxy)
  rcases mem_two_elem_of_card_two hD_eq hne x with rfl | rfl <;>
    rcases mem_two_elem_of_card_two hD_eq hne y with rfl | rfl
  · exact absurd rfl hxy_ne
  · simp [c, hne.symm]
  · simp [c, hne.symm]
  · exact absurd rfl hxy_ne

private noncomputable def symmDeg {X : Type*} (S : SymmGraph X) (x : X) : ℕ :=
  {y : X | S.Adj x y}.ncard

private lemma symmDeg_ofSimpleGraph {V : Type*} (G : _root_.SimpleGraph V) [G.LocallyFinite]
    (v : V) : symmDeg (ofSimpleGraph G) v = G.degree v := by
  change (G.neighborSet v).ncard = G.degree v
  rw [← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]

private lemma symmDeg_tensorProd {A B : Type*} (S₁ : SymmGraph A) (S₂ : SymmGraph B) (a : A)
    (b : B) : symmDeg (S₁.tensorProd S₂) (a, b) = symmDeg S₁ a * symmDeg S₂ b := by
  have hset : {z : A × B | (S₁.tensorProd S₂).Adj (a, b) z} =
      {x : A | S₁.Adj a x} ×ˢ {y : B | S₂.Adj b y} := by ext ⟨x, y⟩; simp
  change {z : A × B | (S₁.tensorProd S₂).Adj (a, b) z}.ncard = symmDeg S₁ a * symmDeg S₂ b
  rw [hset, Set.ncard_prod]; rfl

private lemma symmDeg_congr {A B : Type*} {S₁ : SymmGraph A} {S₂ : SymmGraph B}
    (e : S₁ ≃sg S₂) (a : A) : symmDeg S₁ a = symmDeg S₂ (e a) := by
  have himg : e '' {x : A | S₁.Adj a x} = {y : B | S₂.Adj (e a) y} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_rel_iff.mpr hx,
      fun hy ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa using hy), e.apply_symm_apply y⟩⟩
  change {x : A | S₁.Adj a x}.ncard = {y : B | S₂.Adj (e a) y}.ncard
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma pos_degree_of_connected_nontrivial {V : Type*} [Nontrivial V]
    {G : _root_.SimpleGraph V} [G.LocallyFinite] (hGc : G.Connected) (v : V) :
    0 < G.degree v := by
  classical
  obtain ⟨u, v', huv⟩ := exists_pair_ne V
  have hne : ∃ w : V, w ≠ v :=
    if hv : v = u then ⟨v', hv ▸ huv.symm⟩ else ⟨u, Ne.symm hv⟩
  obtain ⟨w, hw⟩ := hne
  obtain ⟨p⟩ := hGc.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ x _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨x, (G.mem_neighborFinset _ _).mpr hadj⟩

/-- Two finite connected regular graphs of coprime valencies, at least one of which is
non-bipartite, are coprime. -/
theorem areCoprime_of_isRegularOfDegree_coprime {V W : Type*} [Finite V]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    {k l : ℕ} (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l)
    (hcop : Nat.Coprime k l) (hGc : G.Connected) (hHc : H.Connected)
    (hnb : ¬ G.IsBipartite ∨ ¬ H.IsBipartite) : AreCoprime G H := by
  classical
  rintro ⟨D, V₁, W₁, hD, Δ, G₁, H₁, ⟨eG⟩, ⟨eH⟩⟩
  obtain ⟨v₀⟩ := hGc.nonempty
  obtain ⟨w₀⟩ := hHc.nonempty
  let u₁ : V₁ := (eG v₀).1
  let u₂ : W₁ := (eH w₀).1
  have : Nonempty V₁ := ⟨u₁⟩
  have : Nonempty W₁ := ⟨u₂⟩
  have hfinD : Finite D := Finite.of_injective (fun d ↦ eG.symm (u₁, d)) fun a b hab ↦ by
    simpa using congrArg (fun x ↦ (eG x).2) hab
  have hdegG : ∀ d : D, k = symmDeg G₁ u₁ * symmDeg Δ d := fun d ↦ by
    have hk1 : k = symmDeg (ofSimpleGraph G) (eG.symm (u₁, d)) := by
      rw [symmDeg_ofSimpleGraph, hGk]
    rw [hk1, symmDeg_congr eG, eG.apply_symm_apply, symmDeg_tensorProd]
  have hdegH : ∀ d : D, l = symmDeg H₁ u₂ * symmDeg Δ d := fun d ↦ by
    have hl1 : l = symmDeg (ofSimpleGraph H) (eH.symm (u₂, d)) := by
      rw [symmDeg_ofSimpleGraph, hHl]
    rw [hl1, symmDeg_congr eH, eH.apply_symm_apply, symmDeg_tensorProd]
  have hΔ_one : ∀ d : D, symmDeg Δ d = 1 := fun d ↦
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨symmDeg G₁ u₁, by rw [hdegG d, mul_comm]⟩
      ⟨symmDeg H₁ u₂, by rw [hdegH d, mul_comm]⟩)
  have hloopless : ∀ d : D, ¬ Δ.Adj d d := fun d hdd ↦ by
    have hunique : ∀ d' : D, Δ.Adj d d' → d' = d := fun d' hdd' ↦ by
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hΔ_one d)
      have : d ∈ ({a} : Set D) := ha ▸ hdd
      have hda : d = a := this
      have hset : ({y : D | Δ.Adj d y} : Set D) = {d} := by rwa [← hda] at ha
      exact show d' ∈ ({d} : Set D) from hset ▸ hdd'
    obtain ⟨d₁, d₂, hne⟩ := hD
    obtain ⟨d', hd'⟩ : ∃ d' : D, d' ≠ d :=
      if h1 : d₁ = d then ⟨d₂, h1 ▸ hne.symm⟩ else ⟨d₁, h1⟩
    obtain ⟨p⟩ := hGc.preconnected (eG.symm (u₁, d)) (eG.symm (u₁, d'))
    have hconst : ∀ {a b : V}, G.Walk a b → (eG a).2 = d → (eG b).2 = d := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y _ hxy _ ih =>
        intro hx
        have hstep : Δ.Adj (eG x).2 (eG y).2 :=
          ((eG.map_rel_iff (a := x) (b := y)).mpr (show (ofSimpleGraph G).Adj x y from hxy)).2
        rw [hx] at hstep; exact ih (hunique _ hstep)
    have hbad : (eG (eG.symm (u₁, d'))).2 = d := hconst p (by simp)
    rw [eG.apply_symm_apply] at hbad; exact hd' hbad
  have hΔ_adj_inv : ∀ x y : D, Δ.Adj x y → ∃! y' : D, Δ.Adj x y' := fun x y hxy ↦ by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hΔ_one x)
    have hya : y = a := show y ∈ ({a} : Set D) from ha ▸ hxy
    refine ⟨y, hxy, fun z hz ↦ (show z ∈ ({a} : Set D) from ha ▸ hz).trans hya.symm⟩
  have hΔ_nbr : ∀ x : D, ∃ y : D, Δ.Adj x y := fun x ↦ by
    have hpos : ({y : D | Δ.Adj x y} : Set D).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by change 0 < symmDeg Δ x; rw [hΔ_one x]; omega)
    exact hpos
  let f : D → D := fun x ↦ Classical.choose (hΔ_nbr x)
  have hf_adj : ∀ x : D, Δ.Adj x (f x) := fun x ↦ Classical.choose_spec (hΔ_nbr x)
  have hf_unique : ∀ x y : D, Δ.Adj x y → y = f x := fun x y hxy ↦
    (hΔ_adj_inv x y hxy).unique hxy (hf_adj x)
  have hf_invol : ∀ x : D, f (f x) = x := fun x ↦ (hf_unique (f x) x (Δ.symm (hf_adj x))).symm
  obtain ⟨mD, ⟨eD⟩⟩ := Finite.exists_equiv_fin D
  let c : D → Bool := fun d ↦ decide ((eD d).val < (eD (f d)).val)
  have hc : ∀ x y : D, Δ.Adj x y → c x ≠ c y := fun x y hxy ↦ by
    obtain rfl : y = f x := hf_unique x y hxy
    have hne : x ≠ f x := fun heq ↦ hloopless x (by have h := hf_adj x; rwa [← heq] at h)
    have hval_ne : (eD x).val ≠ (eD (f x)).val := fun h ↦ hne (eD.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hnot : ¬ ((eD (f x)).val < (eD (f (f x))).val) := by rw [hf_invol]; omega
      simp only [c, ne_eq, decide_eq_decide]; exact fun h ↦ hnot (h.mp hlt)
    · have hlt2 : (eD (f x)).val < (eD (f (f x))).val := by rw [hf_invol]; exact hgt
      have hnot : ¬ ((eD x).val < (eD (f x)).val) := by omega
      simp only [c, ne_eq, decide_eq_decide]; exact fun h ↦ hnot (h.mpr hlt2)
  rcases hnb with hGnb | hHnb
  · exact hGnb (isBipartite_of_symmGraph_color eG c hc)
  · exact hHnb (isBipartite_of_symmGraph_color eH c hc)

/-- A disjoint sum of two `k`-regular locally finite graphs is `k`-regular. -/
theorem IsRegularOfDegree.sum {V W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] [(G ⊕g H).LocallyFinite] {k : ℕ}
    (hG : G.IsRegularOfDegree k) (hH : H.IsRegularOfDegree k) :
    (G ⊕g H).IsRegularOfDegree k := by
  intro x; rw [← (G ⊕g H).card_neighborFinset_eq_degree]
  rcases x with v | w
  · have himg : (G ⊕g H).neighborFinset (.inl v) =
        (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (u | u) <;> simp [_root_.SimpleGraph.mem_neighborFinset]
    rw [himg, Finset.card_map, G.card_neighborFinset_eq_degree, hG v]
  · have himg : (G ⊕g H).neighborFinset (.inr w) =
        (H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (u | u) <;> simp [_root_.SimpleGraph.mem_neighborFinset]
    rw [himg, Finset.card_map, H.card_neighborFinset_eq_degree, hH w]

end Coprimality

/-! ### 3. Concrete Coprimality and Sharpness Witnesses -/

section CoprimalityWitnesses

/-- Positive witness: `K_3` and `K_4` have coprime vertex orders `3` and `4` and are coprime. -/
theorem areCoprime_completeGraph_fin_three_fin_four :
    AreCoprime (_root_.SimpleGraph.completeGraph (Fin 3))
      (_root_.SimpleGraph.completeGraph (Fin 4)) :=
  areCoprime_of_coprime_card
    (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
        decide)

/-- Sharpness witness for `areCoprime_of_isRegularOfDegree_coprime`: without connectedness, two
regular graphs of coprime valencies `2` and `3`, both non-bipartite, need not be coprime
(`K_3 ⊕g K_3` and `K_4 ⊕g K_4` share `SymmGraph.loopDiag Bool`). -/
theorem exists_disconnected_regular_coprime_degree_not_isBipartite_not_areCoprime :
    ∃ (G : _root_.SimpleGraph (Fin 3 ⊕ Fin 3)) (H : _root_.SimpleGraph (Fin 4 ⊕ Fin 4))
      (_ : G.LocallyFinite) (_ : H.LocallyFinite),
      G.IsRegularOfDegree 2 ∧ H.IsRegularOfDegree 3 ∧ Nat.Coprime 2 3 ∧
      ¬ G.IsBipartite ∧ ¬ H.IsBipartite ∧ ¬ AreCoprime G H := by
  classical
  let G : _root_.SimpleGraph (Fin 3 ⊕ Fin 3) :=
    _root_.SimpleGraph.completeGraph (Fin 3) ⊕g _root_.SimpleGraph.completeGraph (Fin 3)
  let H : _root_.SimpleGraph (Fin 4 ⊕ Fin 4) :=
    _root_.SimpleGraph.completeGraph (Fin 4) ⊕g _root_.SimpleGraph.completeGraph (Fin 4)
  refine ⟨G, H, inferInstance, inferInstance, ?_, ?_, by decide, ?_, ?_, ?_⟩
  · exact IsRegularOfDegree.sum
      (_root_.SimpleGraph.IsRegularOfDegree.top :
        (_root_.SimpleGraph.completeGraph (Fin 3)).IsRegularOfDegree 2)
      (_root_.SimpleGraph.IsRegularOfDegree.top :
        (_root_.SimpleGraph.completeGraph (Fin 3)).IsRegularOfDegree 2)
  · exact IsRegularOfDegree.sum
      (_root_.SimpleGraph.IsRegularOfDegree.top :
        (_root_.SimpleGraph.completeGraph (Fin 4)).IsRegularOfDegree 3)
      (_root_.SimpleGraph.IsRegularOfDegree.top :
        (_root_.SimpleGraph.completeGraph (Fin 4)).IsRegularOfDegree 3)
  · rintro ⟨c⟩
    have h01 := Fin.val_ne_of_ne (c.valid (_root_.SimpleGraph.sum_adj_inl.mpr
      (show (_root_.SimpleGraph.completeGraph (Fin 3)).Adj 0 1 from by decide)))
    have h02 := Fin.val_ne_of_ne (c.valid (_root_.SimpleGraph.sum_adj_inl.mpr
      (show (_root_.SimpleGraph.completeGraph (Fin 3)).Adj 0 2 from by decide)))
    have h12 := Fin.val_ne_of_ne (c.valid (_root_.SimpleGraph.sum_adj_inl.mpr
      (show (_root_.SimpleGraph.completeGraph (Fin 3)).Adj 1 2 from by decide)))
    have ha := (c (.inl 0)).isLt; have hb := (c (.inl 1)).isLt; have hc := (c (.inl 2)).isLt
    omega
  · rintro ⟨c⟩
    have h01 := Fin.val_ne_of_ne (c.valid (_root_.SimpleGraph.sum_adj_inl.mpr
      (show (_root_.SimpleGraph.completeGraph (Fin 4)).Adj 0 1 from by decide)))
    have h02 := Fin.val_ne_of_ne (c.valid (_root_.SimpleGraph.sum_adj_inl.mpr
      (show (_root_.SimpleGraph.completeGraph (Fin 4)).Adj 0 2 from by decide)))
    have h12 := Fin.val_ne_of_ne (c.valid (_root_.SimpleGraph.sum_adj_inl.mpr
      (show (_root_.SimpleGraph.completeGraph (Fin 4)).Adj 1 2 from by decide)))
    have ha := (c (.inl 0)).isLt; have hb := (c (.inl 1)).isLt; have hc := (c (.inl 2)).isLt
    omega
  · exact not_areCoprime_sum_self
      (_root_.SimpleGraph.completeGraph (Fin 3)) (_root_.SimpleGraph.completeGraph (Fin 4))

end CoprimalityWitnesses

/-! ### 4. Signature Sets on Symmetric Graphs Possibly with Loops -/

section SymmGraphSignatures

variable {V W : Type*}

/-- Open neighborhood of a vertex `v` in a symmetric graph `G : SymmGraph V`. -/
@[expose]
def symmNeighborSet (G : SymmGraph V) (v : V) : Set V :=
  {w : V | G.Adj v w}

@[simp]
theorem mem_symmNeighborSet {G : SymmGraph V} {v w : V} :
    w ∈ symmNeighborSet G v ↔ G.Adj v w :=
  Iff.rfl

/-- Common-neighborhood signature operator `S_G(T) = ⋂ t ∈ T, N_G(t)` on a symmetric graph `G`. -/
@[expose]
def symmSigSet (G : SymmGraph V) (T : Set V) : Set V :=
  ⋂ t ∈ T, symmNeighborSet G t

@[simp]
theorem mem_symmSigSet {G : SymmGraph V} {T : Set V} {v : V} :
    v ∈ symmSigSet G T ↔ ∀ t ∈ T, G.Adj t v := by
  simp [symmSigSet]

/-- Every vertex in `T` is adjacent in `G` to every vertex in `symmSigSet G T`. -/
theorem adj_of_mem_symmSigSet {G : SymmGraph V} {T : Set V} {a b : V}
    (ha : a ∈ T) (hb : b ∈ symmSigSet G T) : G.Adj a b :=
  mem_symmSigSet.mp hb a ha

/-- `symmSigSet` sends unions of vertex sets to intersections of signature sets. -/
theorem symmSigSet_union (G : SymmGraph V) (A B : Set V) :
    symmSigSet G (A ∪ B) = symmSigSet G A ∩ symmSigSet G B := by
  ext v; simp only [mem_symmSigSet, mem_union, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun t ht ↦ h t (Or.inl ht), fun t ht ↦ h t (Or.inr ht)⟩,
    fun ⟨hA, hB⟩ t ht ↦ ht.elim (hA t) (hB t)⟩

/-- `symmSigSet` is antitone with respect to set inclusion. -/
theorem symmSigSet_anti {G : SymmGraph V} {A B : Set V} (h : A ⊆ B) :
    symmSigSet G B ⊆ symmSigSet G A :=
  fun _ hv ↦ mem_symmSigSet.mpr fun t ht ↦ mem_symmSigSet.mp hv t (h ht)

/-- Galois inflation `A ⊆ S_G(S_G(A))` for any vertex subset `A`. -/
theorem subset_symmSigSet_symmSigSet (G : SymmGraph V) (A : Set V) :
    A ⊆ symmSigSet G (symmSigSet G A) :=
  fun a ha ↦ mem_symmSigSet.mpr fun _ hb ↦ G.symm (mem_symmSigSet.mp hb a ha)

/-- Triple application of `symmSigSet` collapses to a single application. -/
@[simp]
theorem symmSigSet_triple (G : SymmGraph V) (T : Set V) :
    symmSigSet G (symmSigSet G (symmSigSet G T)) = symmSigSet G T :=
  Subset.antisymm (symmSigSet_anti (subset_symmSigSet_symmSigSet G T))
    (subset_symmSigSet_symmSigSet G (symmSigSet G T))

/-- Family `𝒮(G)` of nonempty signature sets `S_G(T)` generated by nonempty subsets `T ⊆ V`. -/
@[expose]
def SymmSignatureSets (G : SymmGraph V) : Set (Set V) :=
  {S : Set V | S.Nonempty ∧ ∃ T : Set V, T.Nonempty ∧ symmSigSet G T = S}

/-- Cardinality `s(G) = |𝒮(G)|` of the family of signature sets of a symmetric graph `G`. -/
@[expose]
noncomputable def symmSignatureNumber (G : SymmGraph V) : ℕ :=
  Nat.card (SymmSignatureSets G)

/-- The empty set never belongs to `SymmSignatureSets G`. -/
@[simp]
theorem empty_notMem_symmSignatureSets (G : SymmGraph V) :
    ∅ ∉ SymmSignatureSets G :=
  fun h ↦ not_nonempty_empty h.1

/-- Double-signature involution `S_G(S_G(A)) = A` on `SymmSignatureSets G`. -/
theorem symmSigSet_symmSigSet_eq {G : SymmGraph V} {A : Set V}
    (hA : A ∈ SymmSignatureSets G) : symmSigSet G (symmSigSet G A) = A := by
  obtain ⟨_, T, _, rfl⟩ := hA; exact symmSigSet_triple G T

/-- Maximal witness `M_G(S) = {v | S ⊆ N_G(v)}` of a vertex subset `S`. -/
@[expose]
def symmMaxWitness (G : SymmGraph V) (S : Set V) : Set V :=
  {v : V | S ⊆ symmNeighborSet G v}

/-- By symmetry of adjacency, `symmMaxWitness G S` coincides with `symmSigSet G S`. -/
theorem symmMaxWitness_eq_symmSigSet (G : SymmGraph V) (S : Set V) :
    symmMaxWitness G S = symmSigSet G S := by
  ext v; simp only [symmMaxWitness, mem_ofPred, subset_def, mem_symmNeighborSet, mem_symmSigSet]
  exact ⟨fun h t ht ↦ G.symm (h t ht), fun h t ht ↦ G.symm (h t ht)⟩

/-- `symmMaxWitness G S` contains every witness `T` satisfying `symmSigSet G T = S`. -/
theorem subset_symmMaxWitness_of_symmSigSet_eq {G : SymmGraph V} {T S : Set V}
    (hTS : symmSigSet G T = S) : T ⊆ symmMaxWitness G S := by
  rw [← hTS, symmMaxWitness_eq_symmSigSet]; exact subset_symmSigSet_symmSigSet G T

/-- Family `ℳ(G) = {M_G(S) | S ∈ 𝒮(G)}` of maximal witnesses of signature sets of `G`. -/
@[expose]
def SymmMaxWitnesses (G : SymmGraph V) : Set (Set V) :=
  symmMaxWitness G '' SymmSignatureSets G

/-- Coincidence `𝒮(G) = ℳ(G)` of signature sets and maximal witnesses on any symmetric graph. -/
theorem symmSignatureSets_eq_symmMaxWitnesses (G : SymmGraph V) :
    SymmSignatureSets G = SymmMaxWitnesses G := by
  ext A; constructor
  · rintro ⟨hAne, T, ⟨t₀, ht₀⟩, hTA⟩
    have hMA_ne : (symmMaxWitness G A).Nonempty :=
      ⟨t₀, subset_symmMaxWitness_of_symmSigSet_eq hTA ht₀⟩
    have hMA_mem : symmMaxWitness G A ∈ SymmSignatureSets G := by
      rw [symmMaxWitness_eq_symmSigSet] at hMA_ne ⊢; exact ⟨hMA_ne, A, hAne, rfl⟩
    refine ⟨symmMaxWitness G A, hMA_mem, ?_⟩
    rw [symmMaxWitness_eq_symmSigSet, symmMaxWitness_eq_symmSigSet, ← hTA, symmSigSet_triple]
  · rintro ⟨S, ⟨hSne, T, ⟨t₀, ht₀⟩, hTS⟩, rfl⟩
    have hMS_ne : (symmMaxWitness G S).Nonempty :=
      ⟨t₀, subset_symmMaxWitness_of_symmSigSet_eq hTS ht₀⟩
    rw [symmMaxWitness_eq_symmSigSet] at hMS_ne ⊢; exact ⟨hMS_ne, S, hSne, rfl⟩

/-- Equivariance of `symmSigSet` along an isomorphism `e : G ≃sg H`. -/
theorem symmSigSet_image_iso {G : SymmGraph V} {H : SymmGraph W} (e : G ≃sg H)
    (T : Set V) : symmSigSet H (e '' T) = e '' symmSigSet G T := by
  ext w
  simp only [mem_symmSigSet, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro hw
    refine ⟨e.symm w, fun t ht ↦ ?_, e.apply_symm_apply w⟩
    exact e.map_rel_iff.mp (by simpa only [e.apply_symm_apply] using hw t ht)
  · rintro ⟨v, hv, rfl⟩ t ht; exact e.map_rel_iff.mpr (hv t ht)

/-- Bijection between signature families induced by an isomorphism `e : G ≃sg H`. -/
@[expose]
def symmSignatureSetsEquivOfIso {G : SymmGraph V} {H : SymmGraph W} (e : G ≃sg H) :
    SymmSignatureSets G ≃ SymmSignatureSets H where
  toFun S := ⟨e '' S.val, by
    obtain ⟨hSne, T, hTne, hTS⟩ := S.property
    exact ⟨hSne.image e, e '' T, hTne.image e, by rw [symmSigSet_image_iso e T, hTS]⟩⟩
  invFun S := ⟨e.symm '' S.val, by
    obtain ⟨hSne, T, hTne, hTS⟩ := S.property
    exact ⟨hSne.image e.symm, e.symm '' T, hTne.image e.symm,
      by rw [symmSigSet_image_iso e.symm T, hTS]⟩⟩
  left_inv _ := Subtype.ext (by simp [Set.image_image])
  right_inv _ := Subtype.ext (by simp [Set.image_image])

/-- Isomorphic symmetric graphs have equal signature numbers. -/
theorem symmSignatureNumber_eq_of_iso {G : SymmGraph V} {H : SymmGraph W}
    (e : G ≃sg H) : symmSignatureNumber G = symmSignatureNumber H :=
  Nat.card_congr (symmSignatureSetsEquivOfIso e)

/-- The single-vertex looped graph `unitLoop` (`K_1^*`) has unique signature set `univ` and
signature number `1`. -/
@[simp]
theorem symmSignatureNumber_unitLoop :
    symmSignatureNumber SymmGraph.unitLoop = 1 := by
  have heq : SymmSignatureSets SymmGraph.unitLoop = {Set.univ} := by
    ext S; simp only [SymmSignatureSets, mem_ofPred, mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨⟩, _⟩, T, _, rfl⟩; ext ⟨⟩; simp
    · rintro rfl; refine ⟨⟨(), trivial⟩, {()}, singleton_nonempty (), ?_⟩; ext ⟨⟩; simp
  rw [symmSignatureNumber, heq, Nat.card_unique]

/-- Product identity `S_{G × H}(T_1 × T_2) = S_G(T_1) × S_H(T_2)` for nonempty `T_1` and `T_2`. -/
theorem symmSigSet_prod {G : SymmGraph V} {H : SymmGraph W} {T₁ : Set V} {T₂ : Set W}
    (hT₁ : T₁.Nonempty) (hT₂ : T₂.Nonempty) :
    symmSigSet (G.tensorProd H) (T₁ ×ˢ T₂) = symmSigSet G T₁ ×ˢ symmSigSet H T₂ := by
  obtain ⟨t₁₀, ht₁₀⟩ := hT₁; obtain ⟨t₂₀, ht₂₀⟩ := hT₂
  ext ⟨v, w⟩; simp only [mem_symmSigSet, Prod.forall, mem_prod, SymmGraph.tensorProd_adj]
  exact ⟨fun h ↦ ⟨fun t₁ ht₁ ↦ (h t₁ t₂₀ ⟨ht₁, ht₂₀⟩).1, fun t₂ ht₂ ↦ (h t₁₀ t₂ ⟨ht₁₀, ht₂⟩).2⟩,
    fun ⟨h₁, h₂⟩ t₁ t₂ ⟨ht₁, ht₂⟩ ↦ ⟨h₁ t₁ ht₁, h₂ t₂ ht₂⟩⟩

/-- Direct-product decomposition `𝒮(G × H) = {S_1 × S_2 | S_1 ∈ 𝒮(G), S_2 ∈ 𝒮(H)}`. -/
theorem symmSignatureSets_tensorProd_eq (G : SymmGraph V) (H : SymmGraph W) :
    SymmSignatureSets (G.tensorProd H) =
      Set.image2 (· ×ˢ ·) (SymmSignatureSets G) (SymmSignatureSets H) := by
  ext S; simp only [Set.mem_image2]; constructor
  · rintro ⟨⟨⟨v₀, w₀⟩, hvw₀⟩, T, ⟨⟨t₁₀, t₂₀⟩, ht₀⟩, rfl⟩
    let T₁ : Set V := Prod.fst '' T; let T₂ : Set W := Prod.snd '' T
    have hT₁ne : T₁.Nonempty := ⟨t₁₀, mem_image_of_mem Prod.fst ht₀⟩
    have hT₂ne : T₂.Nonempty := ⟨t₂₀, mem_image_of_mem Prod.snd ht₀⟩
    have hsub : T ⊆ T₁ ×ˢ T₂ := fun x hx ↦ ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
    have hprod_eq : symmSigSet (G.tensorProd H) T = symmSigSet G T₁ ×ˢ symmSigSet H T₂ := by
      refine Subset.antisymm ?_
        ((symmSigSet_prod hT₁ne hT₂ne).symm.trans_subset (symmSigSet_anti hsub))
      rintro ⟨v, w⟩ hvw; rw [mem_symmSigSet] at hvw
      refine ⟨mem_symmSigSet.mpr ?_, mem_symmSigSet.mpr ?_⟩
      · rintro t₁ ⟨⟨t₁', t₂'⟩, ht, rfl⟩; exact (hvw (t₁', t₂') ht).1
      · rintro t₂ ⟨⟨t₁', t₂'⟩, ht, rfl⟩; exact (hvw (t₁', t₂') ht).2
    exact ⟨symmSigSet G T₁, ⟨⟨v₀, (hprod_eq ▸ hvw₀).1⟩, T₁, hT₁ne, rfl⟩,
      symmSigSet H T₂, ⟨⟨w₀, (hprod_eq ▸ hvw₀).2⟩, T₂, hT₂ne, rfl⟩, hprod_eq.symm⟩
  · rintro ⟨S₁, ⟨hS₁ne, T₁, hT₁ne, rfl⟩, S₂, ⟨hS₂ne, T₂, hT₂ne, rfl⟩, rfl⟩
    exact ⟨hS₁ne.prod hS₂ne, T₁ ×ˢ T₂, hT₁ne.prod hT₂ne, symmSigSet_prod hT₁ne hT₂ne⟩

/-- Canonical equivalence `𝒮(G × H) ≃ 𝒮(G) × 𝒮(H)` for symmetric graphs. -/
@[expose]
noncomputable def symmSignatureSetsTensorProdEquiv (G : SymmGraph V) (H : SymmGraph W) :
    SymmSignatureSets (G.tensorProd H) ≃ SymmSignatureSets G × SymmSignatureSets H := by
  refine (Equiv.ofBijective
    (fun p : SymmSignatureSets G × SymmSignatureSets H ↦
      ⟨p.1.val ×ˢ p.2.val, symmSignatureSets_tensorProd_eq G H ▸ Set.mem_image2_of_mem
          p.1.property p.2.property⟩)
    ?_).symm
  constructor
  · rintro ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩⟩ ⟨⟨S₁', hS₁'⟩, ⟨S₂', hS₂'⟩⟩ heq
    have hset : S₁ ×ˢ S₂ = S₁' ×ˢ S₂' := Subtype.ext_iff.mp heq
    obtain ⟨a₁, ha₁⟩ := hS₁.1; obtain ⟨a₂, ha₂⟩ := hS₂.1
    have h₁ : S₁ = S₁' := by
      have ha₂' : a₂ ∈ S₂' := ((Set.ext_iff.mp hset (a₁, a₂)).mp ⟨ha₁, ha₂⟩).2
      ext x; exact ⟨fun hx ↦ ((Set.ext_iff.mp hset (x, a₂)).mp ⟨hx, ha₂⟩).1,
        fun hx ↦ ((Set.ext_iff.mp hset (x, a₂)).mpr ⟨hx, ha₂'⟩).1⟩
    have h₂ : S₂ = S₂' := by
      have ha₁' : a₁ ∈ S₁' := h₁ ▸ ha₁
      ext y; exact ⟨fun hy ↦ ((Set.ext_iff.mp hset (a₁, y)).mp ⟨ha₁, hy⟩).2,
        fun hy ↦ ((Set.ext_iff.mp hset (a₁, y)).mpr ⟨ha₁', hy⟩).2⟩
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  · rintro ⟨S, hS⟩; rw [symmSignatureSets_tensorProd_eq] at hS
    obtain ⟨S₁, hS₁, S₂, hS₂, rfl⟩ := hS; exact ⟨(⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩), rfl⟩

/-- Mapping `symmSignatureSetsTensorProdEquiv.symm` sends `(S₁, S₂)` to `S₁ ×ˢ S₂`. -/
theorem symmSignatureSetsTensorProdEquiv_symm_apply (G : SymmGraph V) (H : SymmGraph W)
    (p : SymmSignatureSets G × SymmSignatureSets H) :
    ((symmSignatureSetsTensorProdEquiv G H).symm p : Set (V × W)) = p.1.val ×ˢ p.2.val :=
  rfl

/-- Multiplicativity `s(G × H) = s(G) * s(H)` of the signature number under direct products. -/
theorem symmSignatureNumber_tensorProd (G : SymmGraph V) (H : SymmGraph W) :
    symmSignatureNumber (G.tensorProd H) = symmSignatureNumber G * symmSignatureNumber H := by
  rw [symmSignatureNumber, symmSignatureNumber, symmSignatureNumber,
    Nat.card_congr (symmSignatureSetsTensorProdEquiv G H), Nat.card_prod]

end SymmGraphSignatures

/-! ### 5. Signature Sets and Signature Numbers on Simple Graphs -/

section SimpleGraphSignatures

variable {V W : Type*}

/-- Common-neighborhood signature set `S_G(T) = ⋂ t ∈ T, N_G(t)` of `T` in a simple graph `G`. -/
@[expose]
def sigSet (G : _root_.SimpleGraph V) (T : Set V) : Set V :=
  ⋂ t ∈ T, G.neighborSet t

@[simp]
theorem mem_sigSet {G : _root_.SimpleGraph V} {T : Set V} {v : V} :
    v ∈ sigSet G T ↔ ∀ t ∈ T, G.Adj t v := by
  simp [sigSet]

/-- Compatibility of `symmSigSet` with `ofSimpleGraph`. -/
@[simp]
theorem symmSigSet_ofSimpleGraph (G : _root_.SimpleGraph V) (T : Set V) :
    symmSigSet (ofSimpleGraph G) T = sigSet G T := by
  ext v; simp

/-- Family `𝒮(G)` of nonempty signature sets `S_G(T)` of nonempty vertex subsets `T ⊆ V`. -/
@[expose]
def SignatureSets (G : _root_.SimpleGraph V) : Set (Set V) :=
  {S : Set V | S.Nonempty ∧ ∃ T : Set V, T.Nonempty ∧ sigSet G T = S}

/-- Compatibility of `SymmSignatureSets` with `ofSimpleGraph`. -/
@[simp]
theorem symmSignatureSets_ofSimpleGraph (G : _root_.SimpleGraph V) :
    SymmSignatureSets (ofSimpleGraph G) = SignatureSets G := by
  ext S; simp [SymmSignatureSets, SignatureSets]

/-- Signature number `s(G) = |𝒮(G)|` of a simple graph `G`. -/
@[expose]
noncomputable def signatureNumber (G : _root_.SimpleGraph V) : ℕ :=
  Nat.card (SignatureSets G)

/-- Cardinality characterization of `signatureNumber G`. -/
theorem signatureNumber_eq_card (G : _root_.SimpleGraph V) :
    signatureNumber G = Nat.card (SignatureSets G) := rfl

/-- Compatibility of `symmSignatureNumber` with `ofSimpleGraph`. -/
@[simp]
theorem symmSignatureNumber_ofSimpleGraph (G : _root_.SimpleGraph V) :
    symmSignatureNumber (ofSimpleGraph G) = signatureNumber G := by
  rw [symmSignatureNumber, symmSignatureSets_ofSimpleGraph, signatureNumber]

/-- Maximal witness `M_G(S) = {v : V | S ⊆ N_G(v)}` of a vertex subset `S` in `G`. -/
@[expose]
def maxWitness (G : _root_.SimpleGraph V) (S : Set V) : Set V :=
  {v : V | S ⊆ G.neighborSet v}

/-- Compatibility of `symmMaxWitness` with `ofSimpleGraph`. -/
@[simp]
theorem symmMaxWitness_ofSimpleGraph (G : _root_.SimpleGraph V) (S : Set V) :
    symmMaxWitness (ofSimpleGraph G) S = maxWitness G S := by
  ext v; simp [symmMaxWitness, maxWitness, subset_def]

/-- `maxWitness G S` coincides with `sigSet G S`. -/
theorem maxWitness_eq_sigSet (G : _root_.SimpleGraph V) (S : Set V) :
    maxWitness G S = sigSet G S := by
  rw [← symmMaxWitness_ofSimpleGraph, symmMaxWitness_eq_symmSigSet, symmSigSet_ofSimpleGraph]

/-- Family `ℳ(G) = {M_G(S) | S ∈ 𝒮(G)}` of maximal witnesses of signature sets of `G`. -/
@[expose]
def MaxWitnesses (G : _root_.SimpleGraph V) : Set (Set V) :=
  maxWitness G '' SignatureSets G

/-- Every vertex in `T` is adjacent in `G` to every vertex in `sigSet G T`. -/
theorem adj_of_mem_sigSet {G : _root_.SimpleGraph V} {T : Set V} {a b : V}
    (ha : a ∈ T) (hb : b ∈ sigSet G T) : G.Adj a b :=
  mem_sigSet.mp hb a ha

/-- `sigSet` sends unions of vertex sets to intersections of signature sets. -/
theorem sigSet_union (G : _root_.SimpleGraph V) (A B : Set V) :
    sigSet G (A ∪ B) = sigSet G A ∩ sigSet G B := by
  simpa only [symmSigSet_ofSimpleGraph] using symmSigSet_union (ofSimpleGraph G) A B

/-- `sigSet` is antitone with respect to set inclusion. -/
theorem sigSet_anti {G : _root_.SimpleGraph V} {A B : Set V} (h : A ⊆ B) :
    sigSet G B ⊆ sigSet G A := by
  simpa only [symmSigSet_ofSimpleGraph] using symmSigSet_anti (G := ofSimpleGraph G) h

/-- Galois inflation `A ⊆ S_G(S_G(A))` for any vertex subset `A`. -/
theorem subset_sigSet_sigSet (G : _root_.SimpleGraph V) (A : Set V) :
    A ⊆ sigSet G (sigSet G A) := by
  simpa only [symmSigSet_ofSimpleGraph] using subset_symmSigSet_symmSigSet (ofSimpleGraph G) A

/-- Double-signature involution `S_G(S_G(A)) = A` for every `A ∈ SignatureSets G`. -/
theorem sigSet_sigSet_eq {G : _root_.SimpleGraph V} {A : Set V} (hA : A ∈ SignatureSets G) :
    sigSet G (sigSet G A) = A := by
  rw [← symmSigSet_ofSimpleGraph, ← symmSigSet_ofSimpleGraph]
  exact symmSigSet_symmSigSet_eq ((symmSignatureSets_ofSimpleGraph G).symm ▸ hA)

/-- Coincidence `𝒮(G) = ℳ(G)` of signature sets and maximal witnesses on any simple graph. -/
theorem signatureSets_eq_maxWitnesses (G : _root_.SimpleGraph V) :
    SignatureSets G = MaxWitnesses G := by
  have h := symmSignatureSets_eq_symmMaxWitnesses (ofSimpleGraph G)
  have hfun : symmMaxWitness (ofSimpleGraph G) = maxWitness G :=
    funext (symmMaxWitness_ofSimpleGraph G)
  rwa [symmSignatureSets_ofSimpleGraph, SymmMaxWitnesses, symmSignatureSets_ofSimpleGraph,
    hfun] at h

/-- On a loopless graph `G`, every vertex subset `T` is disjoint from its signature set `S_G(T)`. -/
theorem disjoint_sigSet_self (G : _root_.SimpleGraph V) (T : Set V) :
    Disjoint T (sigSet G T) :=
  Set.disjoint_left.mpr fun t ht hsig ↦ G.loopless.irrefl t (mem_sigSet.mp hsig t ht)

/-- The empty set never belongs to `SignatureSets G`. -/
@[simp]
theorem empty_notMem_signatureSets (G : _root_.SimpleGraph V) : ∅ ∉ SignatureSets G :=
  fun h ↦ not_nonempty_empty h.1

/-- On a loopless graph `G`, `Set.univ` never belongs to `SignatureSets G`. -/
@[simp]
theorem univ_notMem_signatureSets (G : _root_.SimpleGraph V) : Set.univ ∉ SignatureSets G := by
  rintro ⟨_, T, ⟨t, ht⟩, hT⟩
  exact G.loopless.irrefl t (mem_sigSet.mp (hT ▸ mem_univ t) t ht)

/-- Every signature set of a simple graph is nonempty and proper (`S ≠ ∅` and `S ≠ univ`). -/
theorem nonempty_and_ne_univ_of_mem_signatureSets {G : _root_.SimpleGraph V} {S : Set V}
    (hS : S ∈ SignatureSets G) : S.Nonempty ∧ S ≠ Set.univ :=
  ⟨hS.1, fun h ↦ univ_notMem_signatureSets G (h ▸ hS)⟩

/-- Isomorphic simple graphs have equal signature numbers. -/
theorem signatureNumber_eq_of_iso {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (e : G ≃g H) : signatureNumber G = signatureNumber H := by
  rw [← symmSignatureNumber_ofSimpleGraph, ← symmSignatureNumber_ofSimpleGraph]
  exact symmSignatureNumber_eq_of_iso (isoOfSimpleGraphIso e)

/-- The edgeless graph `⊥` has zero signature sets (`s(⊥) = 0`). -/
@[simp]
theorem signatureNumber_bot : signatureNumber (⊥ : _root_.SimpleGraph V) = 0 := by
  have : IsEmpty (SignatureSets (⊥ : _root_.SimpleGraph V)) :=
    ⟨fun ⟨_, ⟨s, hs⟩, _, ⟨t, ht⟩, hTS⟩ ↦ mem_sigSet.mp (hTS ▸ hs) t ht⟩
  simp [signatureNumber]

/-- Canonical equivalence `𝒮(G × H) ≃ 𝒮(G) × 𝒮(H)` for simple graphs. -/
@[expose]
noncomputable def signatureSetsTensorProdEquiv (G : _root_.SimpleGraph V)
    (H : _root_.SimpleGraph W) :
    SignatureSets (_root_.SimpleGraph.tensorProd G H) ≃ SignatureSets G × SignatureSets H :=
  have heq : SignatureSets (_root_.SimpleGraph.tensorProd G H) =
      SymmSignatureSets ((ofSimpleGraph G).tensorProd (ofSimpleGraph H)) := by
    rw [← symmSignatureSets_ofSimpleGraph, ofSimpleGraph_tensorProd]
  let eL : SignatureSets (_root_.SimpleGraph.tensorProd G H) ≃
      SymmSignatureSets ((ofSimpleGraph G).tensorProd (ofSimpleGraph H)) :=
    { toFun := fun S ↦ ⟨S.val, heq ▸ S.property⟩
      invFun := fun S ↦ ⟨S.val, heq.symm ▸ S.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eR : SymmSignatureSets (ofSimpleGraph G) × SymmSignatureSets (ofSimpleGraph H) ≃
      SignatureSets G × SignatureSets H :=
    { toFun := fun p ↦ (⟨p.1.val, symmSignatureSets_ofSimpleGraph G ▸ p.1.property⟩,
        ⟨p.2.val, symmSignatureSets_ofSimpleGraph H ▸ p.2.property⟩)
      invFun := fun p ↦ (⟨p.1.val, (symmSignatureSets_ofSimpleGraph G).symm ▸ p.1.property⟩,
        ⟨p.2.val, (symmSignatureSets_ofSimpleGraph H).symm ▸ p.2.property⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  eL.trans ((symmSignatureSetsTensorProdEquiv (ofSimpleGraph G) (ofSimpleGraph H)).trans eR)

theorem signatureSetsTensorProdEquiv_symm_apply (G : _root_.SimpleGraph V)
    (H : _root_.SimpleGraph W) (p : SignatureSets G × SignatureSets H) :
    ((signatureSetsTensorProdEquiv G H).symm p : Set (V × W)) = p.1.val ×ˢ p.2.val :=
  rfl

/-- Multiplicativity `s(G × H) = s(G) * s(H)` of the signature number on simple graphs. -/
theorem signatureNumber_tensorProd (G : _root_.SimpleGraph V) (H : _root_.SimpleGraph W) :
    signatureNumber (_root_.SimpleGraph.tensorProd G H) =
      signatureNumber G * signatureNumber H := by
  rw [← symmSignatureNumber_ofSimpleGraph, ofSimpleGraph_tensorProd,
    symmSignatureNumber_tensorProd, symmSignatureNumber_ofSimpleGraph,
    symmSignatureNumber_ofSimpleGraph]

/-- On a complete graph `⊤`, every proper nonempty subset `S ⊆ V` is the signature set of its
complement `Sᶜ`. -/
theorem signatureSets_top :
    SignatureSets (⊤ : _root_.SimpleGraph V) = {S : Set V | S.Nonempty ∧ S ≠ Set.univ} := by
  ext S; constructor
  · exact nonempty_and_ne_univ_of_mem_signatureSets
  · rintro ⟨hSne, hSuniv⟩
    refine ⟨hSne, Sᶜ, nonempty_compl.mpr hSuniv, ?_⟩
    ext v; simp only [mem_sigSet, mem_compl_iff, _root_.SimpleGraph.top_adj, ne_eq]
    exact ⟨fun hv ↦ by_contra fun hnv ↦ hv v hnv rfl, fun hv t hnt heq ↦ hnt (heq ▸ hv)⟩

private lemma card_properNonempty [Fintype V] [Nonempty V] [DecidableEq V] :
    (((Finset.univ : Finset V).powerset.erase ∅).erase Finset.univ).card =
      2 ^ Fintype.card V - 2 := by
  have hmem_empty : (∅ : Finset V) ∈ (Finset.univ : Finset V).powerset :=
    Finset.empty_mem_powerset _
  have hmem_univ : (Finset.univ : Finset V) ∈ (Finset.univ : Finset V).powerset.erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.univ_nonempty.ne_empty, Finset.mem_powerset_self _⟩
  rw [Finset.card_erase_of_mem hmem_univ, Finset.card_erase_of_mem hmem_empty,
    Finset.card_powerset, Finset.card_univ]
  omega

/-- Sharp upper bound `s(H) ≤ 2 ^ |V(H)| - 2` on any finite nonempty loopless graph `H`. -/
theorem signatureNumber_le_two_pow_sub_two [Finite V] [Nonempty V] (H : _root_.SimpleGraph V) :
    signatureNumber H ≤ 2 ^ Nat.card V - 2 := by
  classical
  cases nonempty_fintype V
  let properNonempty : Finset (Finset V) := (Finset.univ.powerset.erase ∅).erase Finset.univ
  let toProper : SignatureSets H → properNonempty := fun S ↦
    ⟨S.val.toFinset, by
      obtain ⟨hSne, hSuniv⟩ := nonempty_and_ne_univ_of_mem_signatureSets S.property
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr
        (Finset.subset_univ _)⟩⟩
      · intro heq; apply hSuniv; ext x; simpa using Finset.ext_iff.mp heq x
      · exact (Set.toFinset_nonempty.mpr hSne).ne_empty⟩
  have hinj : Injective toProper := by
    rintro ⟨S₁, h₁⟩ ⟨S₂, h₂⟩ heq
    have hfin : S₁.toFinset = S₂.toFinset := congrArg Subtype.val heq
    apply Subtype.ext
    simpa only [Set.coe_toFinset] using congrArg (↑· : Finset V → Set V) hfin
  rw [signatureNumber, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← card_properNonempty]
  exact (Fintype.card_le_of_injective toProper hinj).trans_eq (Fintype.card_coe properNonempty)

/-- On a finite nonempty vertex type `V`, the complete graph has signature number `2 ^ |V| - 2`. -/
@[simp]
theorem signatureNumber_top [Finite V] [Nonempty V] :
    signatureNumber (⊤ : _root_.SimpleGraph V) = 2 ^ Nat.card V - 2 := by
  classical
  cases nonempty_fintype V
  let properNonempty : Finset (Finset V) := (Finset.univ.powerset.erase ∅).erase Finset.univ
  have hequiv : SignatureSets (⊤ : _root_.SimpleGraph V) ≃ properNonempty :=
    { toFun := fun S ↦
        ⟨S.val.toFinset, by
          have hSt : S.val.Nonempty ∧ S.val ≠ Set.univ := by
              simpa [signatureSets_top] using S.property
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
            Finset.mem_powerset.mpr (Finset.subset_univ _)⟩⟩
          · intro heq; apply hSt.2; ext x; simpa using Finset.ext_iff.mp heq x
          · exact (Set.toFinset_nonempty.mpr hSt.1).ne_empty⟩
      invFun := fun F ↦
        ⟨(F.val : Set V), by
          rw [signatureSets_top]
          have h₁ : F.val ≠ Finset.univ := (Finset.mem_erase.mp F.property).1
          have h₂ : F.val ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp F.property).2).1
          refine ⟨Finset.coe_nonempty.mpr (Finset.ne_empty_iff_nonempty.mp h₂), fun hu ↦ h₁ ?_⟩
          ext x; simpa using Set.ext_iff.mp hu x⟩
      left_inv := fun S ↦ Subtype.ext (by dsimp; exact Set.coe_toFinset S.val)
      right_inv := fun F ↦ Subtype.ext (by ext x; simp) }
  rw [signatureNumber, Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_properNonempty, Nat.card_eq_fintype_card]

/-- Equality `s(H) = 2 ^ |V(H)| - 2` holds if and only if `H` is the complete graph `⊤`. -/
theorem signatureNumber_eq_two_pow_sub_two_iff_eq_top [Finite V] [Nonempty V]
    {H : _root_.SimpleGraph V} :
    signatureNumber H = 2 ^ Nat.card V - 2 ↔ H = ⊤ := by
  classical
  cases nonempty_fintype V
  refine ⟨fun heq ↦ ?_, fun htop ↦ htop ▸ signatureNumber_top⟩
  have hsub : SignatureSets H ⊆ SignatureSets (⊤ : _root_.SimpleGraph V) := by
    rw [signatureSets_top]; exact fun _ hS ↦ nonempty_and_ne_univ_of_mem_signatureSets hS
  have hfin_eq : (SignatureSets H).toFinset =
      (SignatureSets (⊤ : _root_.SimpleGraph V)).toFinset := by
    apply Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hsub)
    rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, ← signatureNumber, ← signatureNumber, heq, signatureNumber_top]
  have hset_eq : SignatureSets H = SignatureSets (⊤ : _root_.SimpleGraph V) := by
    ext S; simpa using Finset.ext_iff.mp hfin_eq S
  ext u v; simp only [_root_.SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  have hmem_top : ({v}ᶜ : Set V) ∈ SignatureSets (⊤ : _root_.SimpleGraph V) := by
    rw [signatureSets_top]
    exact ⟨⟨u, mem_compl_singleton_iff.mpr hne⟩,
      fun hu ↦ (Set.ext_iff.mp hu v).mpr trivial (by simp)⟩
  rw [← hset_eq] at hmem_top
  obtain ⟨_, T, ⟨t, ht⟩, hT⟩ := hmem_top
  have htv : t = v := by
    by_contra hne_tv
    exact H.loopless.irrefl t (mem_sigSet.mp (hT ▸ hne_tv) t ht)
  subst htv
  exact (mem_sigSet.mp (hT ▸ mem_compl_singleton_iff.mpr hne) t ht).symm

/-! ### 6. Homomorphism Cores, Ramified Graphs, and Induced Subgraphs -/

/-- A simple graph `G` is **ramified** if `N_G(u) ⊈ N_G(v)` for every pair of distinct vertices
`u ≠ v`. -/
@[expose]
def IsRamified (G : _root_.SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.neighborSet u ⊆ G.neighborSet v

/-- Every finite homomorphism core is ramified. -/
theorem IsGraphCore.isRamified [Finite V] {G : _root_.SimpleGraph V} (hG : IsGraphCore G) :
    IsRamified G := by
  classical
  intro u v huv hsub
  let f : G →g G :=
    { toFun := fun x ↦ if x = u then v else x
      map_rel' := by
        intro x y hxy
        by_cases hxu : x = u
        · have hyu : y ≠ u := fun hy ↦ hxy.ne (hxu.trans hy.symm)
          simp only [hxu, hyu, ↓reduceIte]
          exact (G.mem_neighborSet _ _).mp (hsub ((G.mem_neighborSet _ _).mpr (hxu ▸ hxy)))
        · by_cases hyu : y = u
          · simp only [hxu, hyu, ↓reduceIte]
            exact ((G.mem_neighborSet _ _).mp
              (hsub ((G.mem_neighborSet _ _).mpr (hyu ▸ hxy.symm)))).symm
          · simp only [hxu, hyu, ↓reduceIte]; exact hxy }
  exact huv ((isGraphCore_iff_forall_injective.mp hG) f (by simp [f, huv.symm]))

/-- Every finite core graph on at least two vertices has no isolated vertices. -/
theorem IsGraphCore.neighborSet_nonempty [Finite V] [Nontrivial V] {G : _root_.SimpleGraph V}
    (hG : IsGraphCore G) (v : V) : (G.neighborSet v).Nonempty := by
  classical
  by_contra h_iso; rw [Set.not_nonempty_iff_eq_empty] at h_iso
  obtain ⟨w, hwv⟩ := exists_ne v
  let f : G →g G :=
    { toFun := fun x ↦ if x = v then w else x
      map_rel' := by
        intro x y hxy
        have hxv : x ≠ v := fun h ↦
          Set.notMem_empty y (h_iso ▸ (G.mem_neighborSet _ _).mpr (h ▸ hxy))
        have hyv : y ≠ v := fun h ↦
          Set.notMem_empty x (h_iso ▸ (G.mem_neighborSet _ _).mpr (h ▸ hxy.symm))
        simp only [hxv, hyv, ↓reduceIte]; exact hxy }
  exact hwv.symm ((isGraphCore_iff_forall_injective.mp hG) f (by simp [f, hwv]))

/-- Every finite core graph `H` on at least two vertices satisfies `s(H) ≥ |V(H)|`. -/
theorem card_le_signatureNumber_of_isGraphCore [Finite V] [Nontrivial V]
    {H : _root_.SimpleGraph V} (hH : IsGraphCore H) : Nat.card V ≤ signatureNumber H := by
  classical
  cases nonempty_fintype V
  have hram : IsRamified H := IsGraphCore.isRamified hH
  let nbhd : V → SignatureSets H := fun v ↦
    ⟨H.neighborSet v, IsGraphCore.neighborSet_nonempty hH v, {v}, singleton_nonempty v,
      by ext w; simp⟩
  have hinj : Injective nbhd := fun u v huv ↦ by_contra fun hne ↦
    hram hne (Subtype.ext_iff.mp huv).subset
  rw [signatureNumber, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective nbhd hinj

/-- Canonical injection `𝒮(H) ↪ 𝒮(H')` induced by a graph embedding `f : H ↪g H'` (identifying `H`
with an induced subgraph of `H'`). -/
@[expose]
def signatureSetsInjectionOfEmbedding {H : _root_.SimpleGraph V} {H' : _root_.SimpleGraph W}
    (f : H ↪g H') : SignatureSets H ↪ SignatureSets H' where
  toFun A :=
    ⟨sigSet H' (f '' sigSet H A.val), by
      obtain ⟨⟨a₀, ha₀⟩, T, ⟨t₀, ht₀⟩, hTA⟩ := A.property
      have hSA_ne : (sigSet H A.val).Nonempty := ⟨t₀, hTA ▸ subset_sigSet_sigSet H T ht₀⟩
      refine ⟨⟨f a₀, mem_sigSet.mpr ?_⟩, f '' sigSet H A.val, hSA_ne.image f, rfl⟩
      rintro _ ⟨b, hb, rfl⟩
      exact f.map_rel_iff.mpr (mem_sigSet.mp hb a₀ ha₀).symm⟩
  inj' := by
    rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ heq
    have hset : sigSet H' (f '' sigSet H A₁) = sigSet H' (f '' sigSet H A₂) :=
      Subtype.ext_iff.mp heq
    have hpre : ∀ A ∈ SignatureSets H, f ⁻¹' sigSet H' (f '' sigSet H A) = A := fun A hA ↦ by
      refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [← sigSet_sigSet_eq hA, mem_sigSet]
        exact fun b hb ↦ f.map_rel_iff.mp (mem_sigSet.mp hx (f b) (mem_image_of_mem f hb))
      · rw [mem_preimage, mem_sigSet]; rintro _ ⟨b, hb, rfl⟩
        exact f.map_rel_iff.mpr (mem_sigSet.mp hb x hx).symm
    exact Subtype.ext ((hpre A₁ hA₁).symm.trans (by rw [hset, hpre A₂ hA₂]))

/-- Induced-subgraph monotonicity: if `H` embeds as an induced subgraph of a finite graph `H'`,
then `s(H) ≤ s(H')`. -/
theorem signatureNumber_le_of_embedding [Finite W] {H : _root_.SimpleGraph V}
    {H' : _root_.SimpleGraph W} (f : H ↪g H') : signatureNumber H ≤ signatureNumber H' := by
  classical
  cases nonempty_fintype W
  have : Finite V := Finite.of_injective f f.injective
  cases nonempty_fintype V
  rw [signatureNumber, signatureNumber, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_embedding (signatureSetsInjectionOfEmbedding f)

end SimpleGraphSignatures

-- Private non-vacuity and sharpness checks
example : signatureNumber (⊤ : _root_.SimpleGraph (Fin 3)) = 6 := by simp

example : Nat.card (Fin 3) ≤ signatureNumber (⊤ : _root_.SimpleGraph (Fin 3)) :=
  card_le_signatureNumber_of_isGraphCore isGraphCore_top

end PaperLib.SimpleGraph
