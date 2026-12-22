module

public import PaperLib.Combinatorics.Graph.CartesianProduct.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Prime.Basic

/-!
# Indexed Cartesian Box Products, Prime Multigraphs, and Box-Product Lists

This module develops the dependent indexed Cartesian (box) product `Graph.piBoxProd` of a family
of multigraphs `G : ∀ i, Graph (α i) (β i)`, together with prime multigraphs (`Graph.IsPrime`) and
iterated finite box-product lists (`Graph.boxProdList`):

1. **Indexed Cartesian box product (`Graph.piBoxProd`)**:
   - Vertex set $\{x \in \prod_i \alpha_i : \forall i,\, x_i \in V(G_i)\}$ and edge set
     $\bigsqcup_{i \in \iota} E(G_i) \times \prod_{j \ne i} V(G_j)$, with unfolding
     `Graph.piBoxProd_def` and `@[simp]` lemmas `Graph.piBoxProd_vertexSet`,
     `Graph.piBoxProd_edgeSet`, `Graph.piBoxProd_isLink`, and `Graph.piBoxProd_adj_iff`.
   - Preservation of looplessness (`Graph.instLooplessPiBoxProd`), finiteness over finite index
     types (`Graph.instFiniteVertexSetPiBoxProd`, `Graph.instFiniteEdgeSetPiBoxProd`), and
     connectedness (`Graph.connected_piBoxProd_iff`), together with simple-graph comparison
     `Graph.toSimpleGraphPiBoxProdIso` and finite-sum distance formulas
     (`Graph.edist_toSimpleGraph_piBoxProd`, `Graph.dist_toSimpleGraph_piBoxProd`).
   - Reindexing equivalence (`Graph.piBoxProdEquivCongr`) and finite tuple recursion isomorphisms
     `Graph.piBoxProdFinZeroIso`, `Graph.piBoxProdFinOneIso`, and `Graph.piBoxProdFinSuccIso`.
2. **Prime multigraphs and iterated box-product lists**:
   - Definition of `Graph.IsPrime`, universe transfer (`Graph.isPrime_iff_forall_univ`,
     `Graph.IsPrime.eq_one_or_eq_one_of_iso`), isomorphism invariance
     (`Graph.Iso.isPrime_iff_of_same_univ`, `Graph.Iso.isPrime_iff`), and prime-order criterion
     (`Graph.isPrime_of_prime_card`).
   - Iterated box product `Graph.boxProdList`, associativity splitting (`Graph.boxProdListAppend`),
     and preservation of connectedness (`Graph.connected_boxProdList`), looplessness
     (`Graph.loopless_boxProdList`), and finiteness (`Graph.finite_boxProdList`).

## Main declarations

* `Graph.piBoxProd`, `Graph.piBoxProd_def`, `Graph.piBoxProd_vertexSet`,
  `Graph.piBoxProd_edgeSet`, `Graph.piBoxProd_isLink`, `Graph.piBoxProd_adj_iff`,
  `Graph.instLooplessPiBoxProd`, `Graph.instFiniteVertexSetPiBoxProd`,
  `Graph.instFiniteEdgeSetPiBoxProd`, `Graph.connected_piBoxProd_iff`,
  `Graph.edist_toSimpleGraph_piBoxProd`, `Graph.dist_toSimpleGraph_piBoxProd`,
  `Graph.piBoxProdEquivCongr`, `Graph.piBoxProdFinZeroIso`, `Graph.piBoxProdFinOneIso`,
  `Graph.piBoxProdFinSuccIso`.
* `Graph.IsPrime`, `Graph.isPrime_def`, `Graph.natCard_vertexSet_eq_one_iff_iso_unit`,
  `Graph.transferEquiv`, `Graph.transferEquivIso`, `Graph.isPrime_iff_forall_univ`,
  `Graph.IsPrime.eq_one_or_eq_one_of_iso`, `Graph.Iso.isPrime_iff`, `Graph.isPrime_of_prime_card`,
  `Graph.boxProdList`, `Graph.boxProdList_nil`, `Graph.boxProdList_cons`,
  `Graph.boxProdListNilIso`, `Graph.boxProdListSingleton`, `Graph.boxProdListAppend`,
  `Graph.connected_boxProdList`, `Graph.loopless_boxProdList`, `Graph.finite_boxProdList`.

## References

* A. D. Mednykh, I. A. Mednykh, G. K. Sokolova, *One can hear a discrete rectangular torus*,
  arXiv:2411.18120 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

namespace Graph

section PiBoxProd

/-- The indexed Cartesian (box) product `piBoxProd G` of a family of multigraphs
`G : ∀ i, Graph (α i) (β i)` over an index type `ι`. -/
@[expose]
def piBoxProd {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i)) :
    Graph (∀ i, α i) (Σ i : ι, β i × (∀ j : {j : ι // j ≠ i}, α j)) where
  vertexSet := {x | ∀ i, x i ∈ V(G i)}
  edgeSet := {e | e.2.1 ∈ E(G e.1) ∧ ∀ j : {j : ι // j ≠ e.1}, e.2.2 j ∈ V(G j.val)}
  IsLink e x y :=
    (G e.1).IsLink e.2.1 (x e.1) (y e.1) ∧
    ∀ j (hj : j ≠ e.1), x j = e.2.2 ⟨j, hj⟩ ∧ y j = e.2.2 ⟨j, hj⟩ ∧ e.2.2 ⟨j, hj⟩ ∈ V(G j)
  isLink_symm := by
    rintro ⟨i, eᵢ, rest⟩ _
    exact ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun j hj ↦ ⟨(h2 j hj).2.1, (h2 j hj).1, (h2 j hj).2.2⟩⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro ⟨i, eᵢ, rest⟩ x y v w ⟨hx1, hx2⟩ ⟨hv1, hv2⟩
    rcases hx1.left_eq_or_eq hv1 with h | h
    · refine Or.inl (funext fun k ↦ ?_)
      by_cases hk : k = i
      · subst hk; exact h
      · exact (hx2 k hk).1.trans (hv2 k hk).1.symm
    · refine Or.inr (funext fun k ↦ ?_)
      by_cases hk : k = i
      · subst hk; exact h
      · exact (hx2 k hk).1.trans (hv2 k hk).2.1.symm
  edge_mem_iff_exists_isLink := by
    classical
    rintro ⟨i, eᵢ, rest⟩
    rw [mem_ofPred_eq]
    refine ⟨fun ⟨heᵢ, hrest⟩ ↦ ?_,
      fun ⟨x, y, h1, h2⟩ ↦ ⟨h1.edge_mem, fun j ↦ (h2 j.val j.property).2.2⟩⟩
    obtain ⟨a, b, hab⟩ := (G i).exists_isLink_of_mem_edgeSet heᵢ
    refine ⟨fun k ↦ if hk : k = i then hk ▸ a else rest ⟨k, hk⟩,
      fun k ↦ if hk : k = i then hk ▸ b else rest ⟨k, hk⟩, ?_, fun j hj ↦ ?_⟩
    · simpa using hab
    · simp [hj, hrest ⟨j, hj⟩]
  left_mem_of_isLink := by
    rintro ⟨i, eᵢ, rest⟩ x y ⟨h1, h2⟩ k
    by_cases hk : k = i
    · subst hk; exact h1.left_mem
    · exact (h2 k hk).1 ▸ (h2 k hk).2.2

/-- Definitional unfolding of `Graph.piBoxProd`. -/
theorem piBoxProd_def {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i)) :
    piBoxProd G =
      { vertexSet := {x | ∀ i, x i ∈ V(G i)}
        edgeSet := {e | e.2.1 ∈ E(G e.1) ∧ ∀ j : {j : ι // j ≠ e.1}, e.2.2 j ∈ V(G j.val)}
        IsLink := fun e x y ↦
          (G e.1).IsLink e.2.1 (x e.1) (y e.1) ∧
          ∀ j (hj : j ≠ e.1),
            x j = e.2.2 ⟨j, hj⟩ ∧ y j = e.2.2 ⟨j, hj⟩ ∧ e.2.2 ⟨j, hj⟩ ∈ V(G j)
        isLink_symm := (piBoxProd G).isLink_symm
        eq_or_eq_of_isLink_of_isLink := (piBoxProd G).eq_or_eq_of_isLink_of_isLink
        edge_mem_iff_exists_isLink := (piBoxProd G).edge_mem_iff_exists_isLink
        left_mem_of_isLink := (piBoxProd G).left_mem_of_isLink } := rfl

/-- The vertex set of `piBoxProd G`. -/
theorem piBoxProd_vertexSet {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i)) :
    V(piBoxProd G) = {x | ∀ i, x i ∈ V(G i)} := rfl

/-- The edge set of `piBoxProd G`. -/
@[simp] theorem piBoxProd_edgeSet {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i)) :
    E(piBoxProd G) = {e | e.2.1 ∈ E(G e.1) ∧ ∀ j : {j : ι // j ≠ e.1}, e.2.2 j ∈ V(G j.val)} := rfl

/-- Link characterization for `Graph.piBoxProd`. -/
@[simp] theorem piBoxProd_isLink {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i))
    (i : ι) (eᵢ : β i) (rest : ∀ j : {j : ι // j ≠ i}, α j) (x y : ∀ k, α k) :
    (piBoxProd G).IsLink ⟨i, eᵢ, rest⟩ x y ↔
      (G i).IsLink eᵢ (x i) (y i) ∧
      ∀ j (hj : j ≠ i), x j = rest ⟨j, hj⟩ ∧ y j = rest ⟨j, hj⟩ ∧ rest ⟨j, hj⟩ ∈ V(G j) :=
  Iff.rfl

/-- Characterization of vertex adjacency in `Graph.piBoxProd`. -/
@[simp] theorem piBoxProd_adj_iff {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i))
    (x y : ∀ k, α k) :
    (piBoxProd G).Adj x y ↔
      (∀ k, x k ∈ V(G k)) ∧ (∀ k, y k ∈ V(G k)) ∧
      ∃ i, (G i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j := by
  constructor
  · rintro ⟨⟨i, eᵢ, rest⟩, h1, h2⟩
    have hlink : (piBoxProd G).IsLink ⟨i, eᵢ, rest⟩ x y := ⟨h1, h2⟩
    exact ⟨hlink.left_mem, hlink.right_mem, i, ⟨eᵢ, h1⟩,
      fun j hj ↦ (h2 j hj).1.trans (h2 j hj).2.1.symm⟩
  · rintro ⟨hx, hy, i, ⟨eᵢ, heᵢ⟩, heq⟩
    exact ⟨⟨i, eᵢ, fun j ↦ x j.val⟩, heᵢ, fun j hj ↦ ⟨rfl, (heq j hj).symm, hx j⟩⟩

/-- An indexed Cartesian box product of loopless multigraphs is loopless. -/
instance instLooplessPiBoxProd {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i))
    [∀ i, (G i).Loopless] : (piBoxProd G).Loopless := by
  rw [loopless_iff_forall_ne_of_adj]; simp only [piBoxProd_adj_iff]
  rintro x y ⟨_, _, i, hi, _⟩ hxy
  exact hi.ne (congrFun hxy i)

/-- Canonical equivalence `V(piBoxProd G) ≃ ∀ i, V(G i)`. -/
@[expose]
def piBoxProdVertexEquiv {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i)) :
    V(piBoxProd G) ≃ ∀ i, V(G i) where
  toFun x i := ⟨x.val i, x.property i⟩
  invFun f := ⟨fun i ↦ (f i).val, fun i ↦ (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem piBoxProdVertexEquiv_apply {ι : Type*} {α β : ι → Type*}
    (G : ∀ i, Graph (α i) (β i)) (x : V(piBoxProd G)) (i : ι) :
    piBoxProdVertexEquiv G x i = ⟨x.val i, x.property i⟩ := rfl

@[simp] theorem piBoxProdVertexEquiv_symm_apply {ι : Type*} {α β : ι → Type*}
    (G : ∀ i, Graph (α i) (β i)) (f : ∀ i, V(G i)) (i : ι) :
    ((piBoxProdVertexEquiv G).symm f : ∀ k, α k) i = (f i).val := rfl

/-- Canonical equivalence
`E(piBoxProd G) ≃ Σ i : ι, E(G i) × (∀ j : {j : ι // j ≠ i}, V(G j.1))`. -/
@[expose]
def piBoxProdEdgeEquiv {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i)) :
    E(piBoxProd G) ≃ Σ i : ι, E(G i) × (∀ j : {j : ι // j ≠ i}, V(G j.val)) where
  toFun e := ⟨e.val.1, ⟨e.val.2.1, e.property.1⟩, fun j ↦ ⟨e.val.2.2 j, e.property.2 j⟩⟩
  invFun e := ⟨⟨e.1, e.2.1.val, fun j ↦ (e.2.2 j).val⟩, e.2.1.property, fun j ↦ (e.2.2 j).property⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl

/-- Finiteness of vertex sets is preserved by `Graph.piBoxProd` over finite index types. -/
instance instFiniteVertexSetPiBoxProd {ι : Type*} [Finite ι] {α β : ι → Type*}
    (G : ∀ i, Graph (α i) (β i)) [∀ i, Finite V(G i)] : Finite V(piBoxProd G) :=
  (piBoxProdVertexEquiv G).symm.finite_iff.mp inferInstance

/-- Finiteness of edge sets is preserved by `Graph.piBoxProd` over finite index types. -/
instance instFiniteEdgeSetPiBoxProd {ι : Type*} [Finite ι] {α β : ι → Type*}
    (G : ∀ i, Graph (α i) (β i)) [∀ i, Finite V(G i)] [∀ i, Finite E(G i)] :
    Finite E(piBoxProd G) :=
  (piBoxProdEdgeEquiv G).symm.finite_iff.mp inferInstance

/-- Canonical simple-graph isomorphism
`(piBoxProd G).toSimpleGraph ≃g SimpleGraph.piBoxProd (fun i ↦ (G i).toSimpleGraph)`. -/
def toSimpleGraphPiBoxProdIso {ι : Type*} {α β : ι → Type*} (G : ∀ i, Graph (α i) (β i)) :
    (piBoxProd G).toSimpleGraph ≃g SimpleGraph.piBoxProd (fun i ↦ (G i).toSimpleGraph) where
  toEquiv := piBoxProdVertexEquiv G
  map_rel_iff' {x y} := by
    simp only [toSimpleGraph_adj, piBoxProd_adj_iff, SimpleGraph.piBoxProd_adj,
      piBoxProdVertexEquiv_apply, ne_eq, Subtype.ext_iff]
    constructor
    · rintro ⟨i, ⟨hne, hi⟩, heq⟩
      exact ⟨fun h ↦ hne (congrFun h i), x.property, y.property, i, hi, heq⟩
    · rintro ⟨hne, _, _, i, hi, heq⟩
      refine ⟨i, ⟨fun h ↦ hne (funext fun k ↦ ?_), hi⟩, heq⟩
      by_cases hk : k = i
      · subst hk; exact h
      · exact heq k hk

/-- Over a finite index type `ι`, `piBoxProd G` is connected if and only if each factor `G i`
is connected. -/
theorem connected_piBoxProd_iff {ι : Type*} [Finite ι] {α β : ι → Type*}
    (G : ∀ i, Graph (α i) (β i)) :
    (piBoxProd G).Connected ↔ ∀ i, (G i).Connected := by
  classical
  rw [connected_iff_toSimpleGraph_connected, (toSimpleGraphPiBoxProdIso G).connected_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ SimpleGraph.Connected.piBoxProd fun i ↦
    connected_iff_toSimpleGraph_connected.mp (h i)⟩
  rw [connected_iff_toSimpleGraph_connected]
  obtain ⟨x₀⟩ := h.nonempty
  refine (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨x₀ i⟩⟩
  simpa using SimpleGraph.reachable_piBoxProd_iff.mp
    (h (Function.update x₀ i u) (Function.update x₀ i v)) i

/-- Extended distance on the underlying simple graph of `piBoxProd G` equals the finite sum of
coordinate extended distances. -/
theorem edist_toSimpleGraph_piBoxProd {ι : Type*} [Fintype ι] {α β : ι → Type*}
    (G : ∀ i, Graph (α i) (β i)) (x y : V(piBoxProd G)) :
    (piBoxProd G).toSimpleGraph.edist x y =
      ∑ i, (G i).toSimpleGraph.edist ⟨x.val i, x.property i⟩ ⟨y.val i, y.property i⟩ := by
  rw [← (toSimpleGraphPiBoxProdIso G).edist_eq, SimpleGraph.edist_piBoxProd]; rfl

/-- Natural-number distance on the underlying simple graph of `piBoxProd G` for connected factors
equals the finite sum of coordinate distances. -/
theorem dist_toSimpleGraph_piBoxProd {ι : Type*} [Fintype ι] {α β : ι → Type*}
    (G : ∀ i, Graph (α i) (β i)) (hG : ∀ i, (G i).Connected) (x y : V(piBoxProd G)) :
    (piBoxProd G).toSimpleGraph.dist x y =
      ∑ i, (G i).toSimpleGraph.dist ⟨x.val i, x.property i⟩ ⟨y.val i, y.property i⟩ := by
  rw [← (toSimpleGraphPiBoxProdIso G).dist_eq,
    SimpleGraph.dist_piBoxProd fun i ↦ connected_iff_toSimpleGraph_connected.mp (hG i)]; rfl

private def piBoxProdSubNeEquiv {ι ι' : Type*} (σ : ι' ≃ ι) (i' : ι') :
    {j' : ι' // j' ≠ i'} ≃ {j : ι // j ≠ σ i'} where
  toFun j' := ⟨σ j'.val, σ.injective.ne j'.property⟩
  invFun j := ⟨σ.symm j.val, fun h ↦ j.property (σ.symm_apply_eq.mp h)⟩
  left_inv j' := Subtype.ext (σ.symm_apply_apply j'.val)
  right_inv j := Subtype.ext (σ.apply_symm_apply j.val)

private def piBoxProdReindexEdge {ι ι' : Type*} (σ : ι' ≃ ι) {α β : ι → Type*} :
    (Σ i' : ι', β (σ i') × (∀ j' : {j' : ι' // j' ≠ i'}, α (σ j'.val))) ≃
      (Σ i : ι, β i × (∀ j : {j : ι // j ≠ i}, α j.val)) :=
  (Equiv.sigmaCongrRight fun i' ↦ Equiv.prodCongr (Equiv.refl (β (σ i')))
    (Equiv.piCongrLeft (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
      (piBoxProdSubNeEquiv σ i'))).trans
    (Equiv.sigmaCongrLeft (β := fun i : ι ↦ β i × (∀ j : {j : ι // j ≠ i}, α j.val)) σ)

@[simp]
private lemma piBoxProdReindexEdge_apply {ι ι' : Type*} (σ : ι' ≃ ι) {α β : ι → Type*}
    (i' : ι') (eᵢ' : β (σ i')) (rest' : ∀ j' : {j' : ι' // j' ≠ i'}, α (σ j'.val)) :
    piBoxProdReindexEdge σ ⟨i', eᵢ', rest'⟩ =
      ⟨σ i', eᵢ', Equiv.piCongrLeft (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
        (piBoxProdSubNeEquiv σ i') rest'⟩ :=
  Equiv.sigmaCongrLeft_apply (β := fun i : ι ↦ β i × (∀ j : {j : ι // j ≠ i}, α j.val)) σ
    ⟨i', (eᵢ', Equiv.piCongrLeft (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
      (piBoxProdSubNeEquiv σ i') rest')⟩

private lemma piBoxProdReindexEdge_symm_apply {ι ι' : Type*} (σ : ι' ≃ ι) {α β : ι → Type*}
    (i' : ι') (eᵢ' : β (σ i')) (rest : ∀ j : {j : ι // j ≠ σ i'}, α j.val) :
    (piBoxProdReindexEdge σ).symm ⟨σ i', eᵢ', rest⟩ =
      ⟨i', eᵢ', fun j' ↦ rest (piBoxProdSubNeEquiv σ i' j')⟩ := by
  refine (piBoxProdReindexEdge σ).symm_apply_eq.mpr ?_
  rw [piBoxProdReindexEdge_apply σ i' eᵢ' (fun j' ↦ rest (piBoxProdSubNeEquiv σ i' j'))]
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun j ↦ ?_)))
  obtain ⟨j', rfl⟩ := (piBoxProdSubNeEquiv σ i').surjective j
  exact (Equiv.piCongrLeft_apply_apply (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
    (piBoxProdSubNeEquiv σ i') (fun j' ↦ rest (piBoxProdSubNeEquiv σ i' j')) j').symm

/-- Reindexing isomorphism for `Graph.piBoxProd` along an index equivalence `σ : ι' ≃ ι`. -/
def piBoxProdEquivCongr {ι ι' : Type*} (σ : ι' ≃ ι) {α β : ι → Type*}
    (G : ∀ i, Graph (α i) (β i)) :
    piBoxProd (fun i' ↦ G (σ i')) ≃g piBoxProd G where
  vertexEquiv :=
    let eV := Equiv.piCongrLeft α σ
    { toFun := fun x ↦ ⟨eV x.val, fun i ↦ by
        obtain ⟨i', rfl⟩ := σ.surjective i
        simpa [eV, Equiv.piCongrLeft_apply_apply] using x.property i'⟩
      invFun := fun y ↦ ⟨eV.symm y.val, fun i' ↦ y.property (σ i')⟩
      left_inv := fun x ↦ Subtype.ext (eV.left_inv x.val)
      right_inv := fun y ↦ Subtype.ext (eV.right_inv y.val) }
  edgeEquiv :=
    { toFun := fun ⟨⟨i', eᵢ', rest'⟩, he⟩ ↦ ⟨piBoxProdReindexEdge σ ⟨i', eᵢ', rest'⟩, by
        rw [piBoxProdReindexEdge_apply σ i' eᵢ' rest']
        refine ⟨he.1, fun j ↦ ?_⟩
        obtain ⟨j', rfl⟩ := (piBoxProdSubNeEquiv σ i').surjective j
        have hmem := Equiv.piCongrLeft_apply_apply (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
          (piBoxProdSubNeEquiv σ i') rest' j'
        change (Equiv.piCongrLeft (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
          (piBoxProdSubNeEquiv σ i') rest') (piBoxProdSubNeEquiv σ i' j') ∈ V(G (σ j'.val))
        rw [hmem]
        exact he.2 j'⟩
      invFun := fun ⟨⟨i, eᵢ, rest⟩, he⟩ ↦ ⟨(piBoxProdReindexEdge σ).symm ⟨i, eᵢ, rest⟩, by
        obtain ⟨i', hi'⟩ := σ.surjective i
        subst hi'
        rw [piBoxProdReindexEdge_symm_apply]
        exact ⟨he.1, fun j' ↦ he.2 (piBoxProdSubNeEquiv σ i' j')⟩⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext ((piBoxProdReindexEdge σ).left_inv e)
      right_inv := fun ⟨e, _⟩ ↦ Subtype.ext ((piBoxProdReindexEdge σ).right_inv e) }
  map_isLink_iff := by
    rintro ⟨⟨i', eᵢ', rest'⟩, _⟩ ⟨x, _⟩ ⟨y, _⟩
    change (piBoxProd G).IsLink (piBoxProdReindexEdge σ ⟨i', eᵢ', rest'⟩)
      (Equiv.piCongrLeft α σ x) (Equiv.piCongrLeft α σ y) ↔
      (piBoxProd (fun i' ↦ G (σ i'))).IsLink ⟨i', eᵢ', rest'⟩ x y
    have hre := piBoxProdReindexEdge_apply σ i' eᵢ' rest'
    rw [hre]
    simp only [piBoxProd_isLink, Equiv.piCongrLeft_apply_apply]
    refine and_congr_right fun _ ↦ ?_
    have hrest : ∀ j' : {j' : ι' // j' ≠ i'},
        Equiv.piCongrLeft (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
          (piBoxProdSubNeEquiv σ i') rest' (piBoxProdSubNeEquiv σ i' j') = rest' j' :=
      Equiv.piCongrLeft_apply_apply (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
        (piBoxProdSubNeEquiv σ i') rest'
    constructor
    · intro h j' hj'
      have h2j := h (σ j') (σ.injective.ne hj')
      rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply] at h2j
      change x j' = (Equiv.piCongrLeft (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
          (piBoxProdSubNeEquiv σ i') rest') (piBoxProdSubNeEquiv σ i' ⟨j', hj'⟩) ∧
        y j' = (Equiv.piCongrLeft (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
          (piBoxProdSubNeEquiv σ i') rest') (piBoxProdSubNeEquiv σ i' ⟨j', hj'⟩) ∧
        (Equiv.piCongrLeft (fun j : {j : ι // j ≠ σ i'} ↦ α j.val)
          (piBoxProdSubNeEquiv σ i') rest')
          (piBoxProdSubNeEquiv σ i' ⟨j', hj'⟩) ∈ V(G (σ j')) at h2j
      rw [hrest ⟨j', hj'⟩] at h2j
      exact h2j
    · intro h j hj
      obtain ⟨j', hj'⟩ := (piBoxProdSubNeEquiv σ i').surjective ⟨j, hj⟩
      have hj1 : j = σ j'.val := congrArg Subtype.val hj'.symm
      subst hj1
      have h2j := h j'.val j'.property
      rw [← Equiv.piCongrLeft_apply_apply α σ x j'.val,
        ← Equiv.piCongrLeft_apply_apply α σ y j'.val, ← hrest j'] at h2j
      exact h2j

/-- Empty-index isomorphism `piBoxProd G ≃g Graph.noEdge {()} Empty` for `Fin 0`. -/
def piBoxProdFinZeroIso {α β : Fin 0 → Type*} (G : ∀ i, Graph (α i) (β i)) :
    piBoxProd G ≃g Graph.noEdge ({()} : Set Unit) Empty where
  vertexEquiv :=
    { toFun := fun _ ↦ ⟨(), Set.mem_singleton ()⟩
      invFun := fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)
      right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
  edgeEquiv :=
    { toFun := fun e ↦ Fin.elim0 e.val.1
      invFun := fun e ↦ Empty.elim e.val
      left_inv := fun e ↦ Fin.elim0 e.val.1
      right_inv := fun e ↦ Empty.elim e.val }
  map_isLink_iff := fun e _ _ ↦ Fin.elim0 e.val.1

/-- Singleton-index isomorphism `piBoxProd G ≃g G 0` for `Fin 1`. -/
def piBoxProdFinOneIso {α β : Fin 1 → Type*} (G : ∀ i, Graph (α i) (β i)) :
    piBoxProd G ≃g G 0 where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨x.val 0, x.property 0⟩
      invFun := fun v ↦ ⟨fun i ↦ Fin.eq_zero i ▸ v.val, fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i; exact v.property⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl)
      right_inv := fun _ ↦ rfl }
  edgeEquiv :=
    { toFun := fun ⟨⟨i, eᵢ, _⟩, he, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact ⟨eᵢ, he⟩
      invFun := fun e₀ ↦
        ⟨⟨0, e₀.val, fun j ↦ False.elim (j.property (Fin.eq_zero j.val))⟩,
          e₀.property, fun j ↦ False.elim (j.property (Fin.eq_zero j.val))⟩
      left_inv := by
        rintro ⟨⟨i, eᵢ, rest⟩, he⟩
        obtain rfl : i = 0 := Fin.eq_zero i
        refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun ⟨j, hj⟩ ↦ ?_))))
        exact False.elim (hj (Fin.eq_zero j))
      right_inv := fun _ ↦ rfl }
  map_isLink_iff := by
    rintro ⟨⟨i, eᵢ, rest⟩, _⟩ ⟨x, _⟩ ⟨y, _⟩
    obtain rfl : i = 0 := Fin.eq_zero i
    change (G 0).IsLink eᵢ (x 0) (y 0) ↔ (piBoxProd G).IsLink ⟨0, eᵢ, rest⟩ x y
    exact ⟨fun h ↦ ⟨h, fun j hj ↦ False.elim (hj (Fin.eq_zero j))⟩, fun h ↦ h.1⟩

private def piBoxProdFinSuccEdgeEquiv {p : ℕ} {α β : Fin (p + 1) → Type*} :
    (Σ i : Fin (p + 1), β i × (∀ j : {j : Fin (p + 1) // j ≠ i}, α j)) ≃
      ((Σ k : Fin p, β k.castSucc × (∀ j : {j : Fin p // j ≠ k}, α j.val.castSucc)) ×
        α (Fin.last p)) ⊕
      ((∀ k : Fin p, α k.castSucc) × β (Fin.last p)) where
  toFun := fun ⟨i, eᵢ, rest⟩ ↦
    Fin.lastCases
      (motive := fun m ↦ β m × (∀ j : {j : Fin (p + 1) // j ≠ m}, α j) → _)
      (fun ⟨e_last, rest_last⟩ ↦
        .inr (fun k : Fin p ↦ rest_last ⟨k.castSucc, Fin.ne_of_lt k.is_lt⟩, e_last))
      (fun k ⟨eₖ, restₖ⟩ ↦
        .inl (⟨k, eₖ, fun j ↦ restₖ ⟨j.val.castSucc, Fin.castSucc_inj.ne.mpr j.property⟩⟩,
          restₖ ⟨Fin.last p, (Fin.ne_of_lt k.is_lt).symm⟩))
      i (eᵢ, rest)
  invFun
    | .inl (⟨k, eₖ, restₖ⟩, x_last) =>
      ⟨k.castSucc, eₖ, fun j ↦
        Fin.lastCases (motive := fun m ↦ m ≠ k.castSucc → α m)
          (fun _ ↦ x_last)
          (fun l hl ↦ restₖ ⟨l, fun h ↦ hl (congrArg Fin.castSucc h)⟩)
          j.val j.property⟩
    | .inr (xs, e_last) =>
      ⟨Fin.last p, e_last, fun j ↦
        xs ⟨j.val.val,
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.val.is_lt) (fun h ↦ j.property (Fin.ext h))⟩⟩
  left_inv := by
    rintro ⟨i, eᵢ, rest⟩
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun ⟨j, hj⟩ ↦ ?_)))
      induction j using Fin.lastCases with
      | last => exact False.elim (hj rfl)
      | cast _ => rfl
    | cast k =>
      simp only [Fin.lastCases_castSucc]
      refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun ⟨j, hj⟩ ↦ ?_)))
      induction j using Fin.lastCases <;> simp
  right_inv := by
    rintro (⟨⟨k, eₖ, restₖ⟩, x_last⟩ | ⟨xs, e_last⟩) <;> simp

@[simp]
private lemma piBoxProdFinSuccEdgeEquiv_last {p : ℕ} {α β : Fin (p + 1) → Type*}
    (e_last : β (Fin.last p)) (rest_last : ∀ j : {j : Fin (p + 1) // j ≠ Fin.last p}, α j) :
    piBoxProdFinSuccEdgeEquiv ⟨Fin.last p, e_last, rest_last⟩ =
      .inr (fun k : Fin p ↦ rest_last ⟨k.castSucc, Fin.ne_of_lt k.is_lt⟩, e_last) := by
  simp [piBoxProdFinSuccEdgeEquiv]

@[simp]
private lemma piBoxProdFinSuccEdgeEquiv_castSucc {p : ℕ} {α β : Fin (p + 1) → Type*}
    (k : Fin p) (eₖ : β k.castSucc) (restₖ : ∀ j : {j : Fin (p + 1) // j ≠ k.castSucc}, α j) :
    piBoxProdFinSuccEdgeEquiv ⟨k.castSucc, eₖ, restₖ⟩ =
      .inl (⟨k, eₖ, fun j ↦ restₖ ⟨j.val.castSucc, Fin.castSucc_inj.ne.mpr j.property⟩⟩,
        restₖ ⟨Fin.last p, (Fin.ne_of_lt k.is_lt).symm⟩) := by
  simp [piBoxProdFinSuccEdgeEquiv]

/-- Successor-index isomorphism
`piBoxProd G ≃g piBoxProd (Fin.init G) □ G (Fin.last p)` for `Fin (p + 1)`. -/
def piBoxProdFinSuccIso {p : ℕ} {α β : Fin (p + 1) → Type*}
    (G : ∀ i, Graph (α i) (β i)) :
    piBoxProd G ≃g piBoxProd (Fin.init G) □ G (Fin.last p) where
  vertexEquiv :=
    { toFun := fun x ↦
        ⟨(Fin.init x.val, x.val (Fin.last p)),
          ⟨fun i ↦ x.property i.castSucc, x.property (Fin.last p)⟩⟩
      invFun := fun y ↦ ⟨Fin.snoc y.val.1 y.val.2, fun i ↦ by
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact y.property.2
        | cast k => rw [Fin.snoc_castSucc]; exact y.property.1 k⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun i ↦ by
        induction i using Fin.lastCases <;> simp ; rfl)
      right_inv := by
        rintro ⟨⟨xs, xlast⟩, _⟩
        exact Subtype.ext (Prod.ext (funext fun k ↦ Fin.snoc_castSucc xlast xs k)
          (Fin.snoc_last xlast xs)) }
  edgeEquiv :=
    { toFun := fun ⟨⟨i, eᵢ, rest⟩, he⟩ ↦
        ⟨piBoxProdFinSuccEdgeEquiv ⟨i, eᵢ, rest⟩, by
          revert eᵢ rest he
          induction i using Fin.lastCases with
          | last =>
            intro eᵢ rest he
            rw [piBoxProdFinSuccEdgeEquiv_last, edgeSet_boxProd]
            exact Or.inr ⟨(fun k : Fin p ↦ rest ⟨k.castSucc, Fin.ne_of_lt k.is_lt⟩, eᵢ),
              ⟨fun k ↦ he.2 ⟨k.castSucc, Fin.ne_of_lt k.is_lt⟩, he.1⟩, rfl⟩
          | cast k =>
            intro eᵢ rest he
            rw [piBoxProdFinSuccEdgeEquiv_castSucc, edgeSet_boxProd]
            exact Or.inl ⟨(⟨k, eᵢ,
                  fun j ↦ rest ⟨j.val.castSucc, Fin.castSucc_inj.ne.mpr j.property⟩⟩,
                rest ⟨Fin.last p, (Fin.ne_of_lt k.is_lt).symm⟩),
              ⟨⟨he.1, fun j ↦ he.2 ⟨j.val.castSucc, Fin.castSucc_inj.ne.mpr j.property⟩⟩,
                he.2 ⟨Fin.last p, (Fin.ne_of_lt k.is_lt).symm⟩⟩, rfl⟩⟩
      invFun := fun ⟨e', he'⟩ ↦
        ⟨piBoxProdFinSuccEdgeEquiv.symm e', by
          rcases e' with ⟨⟨k, eₖ, restₖ⟩, x_last⟩ | ⟨xs, e_last⟩
          · obtain ⟨h1, h2⟩ := (mem_edgeSet_boxProd_inl _ _ _ _).mp he'
            refine ⟨h1.1, fun ⟨j, hj⟩ ↦ ?_⟩
            revert hj
            induction j using Fin.lastCases with
            | last => intro hj; simp [piBoxProdFinSuccEdgeEquiv, h2]
            | cast l =>
              intro hj
              have hl : l ≠ k := fun h ↦ hj (congrArg Fin.castSucc h)
              change (Fin.lastCases (motive := fun m ↦ m ≠ k.castSucc → α m)
                (fun _ ↦ x_last) (fun l hl ↦ restₖ ⟨l, fun h ↦ hl (congrArg Fin.castSucc h)⟩)
                l.castSucc hj) ∈ V(G l.castSucc)
              rw [Fin.lastCases_castSucc]
              exact h1.2 ⟨l, hl⟩
          · exact ⟨((mem_edgeSet_boxProd_inr _ _ _ _).mp he').2,
              fun ⟨j, hj⟩ ↦ ((mem_edgeSet_boxProd_inr _ _ _ _).mp he').1
                ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.is_lt)
                  (fun h ↦ hj (Fin.ext h))⟩⟩⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (piBoxProdFinSuccEdgeEquiv.left_inv e)
      right_inv := fun ⟨e', _⟩ ↦ Subtype.ext (piBoxProdFinSuccEdgeEquiv.right_inv e') }
  map_isLink_iff := by
    rintro ⟨⟨i, eᵢ, rest⟩, he⟩ ⟨x, hx⟩ ⟨y, hy⟩
    revert eᵢ rest he
    induction i using Fin.lastCases with
    | last =>
      intro eᵢ rest he
      change (piBoxProd (Fin.init G) □ G (Fin.last p)).IsLink
        (piBoxProdFinSuccEdgeEquiv ⟨Fin.last p, eᵢ, rest⟩)
        (Fin.init x, x (Fin.last p)) (Fin.init y, y (Fin.last p)) ↔
        (piBoxProd G).IsLink ⟨Fin.last p, eᵢ, rest⟩ x y
      rw [piBoxProdFinSuccEdgeEquiv_last]
      simp only [boxProd_isLink_inr, piBoxProd_isLink, funext_iff, Fin.init_def]
      refine ⟨fun ⟨h1, h2, _, hlast⟩ ↦ ⟨hlast, fun j hj ↦ ?_⟩,
        fun ⟨hlast, h⟩ ↦ ⟨fun l ↦ (h l.castSucc (Fin.ne_of_lt l.is_lt)).1,
          fun l ↦ (h l.castSucc (Fin.ne_of_lt l.is_lt)).2.1,
          fun l ↦ he.2 ⟨l.castSucc, Fin.ne_of_lt l.is_lt⟩, hlast⟩⟩
      revert hj
      induction j using Fin.lastCases with
      | last => exact fun hj ↦ False.elim (hj rfl)
      | cast l => exact fun _ ↦ ⟨h1 l, h2 l, he.2 ⟨l.castSucc, Fin.ne_of_lt l.is_lt⟩⟩
    | cast k =>
      intro eᵢ rest he
      change (piBoxProd (Fin.init G) □ G (Fin.last p)).IsLink
        (piBoxProdFinSuccEdgeEquiv ⟨k.castSucc, eᵢ, rest⟩)
        (Fin.init x, x (Fin.last p)) (Fin.init y, y (Fin.last p)) ↔
        (piBoxProd G).IsLink ⟨k.castSucc, eᵢ, rest⟩ x y
      rw [piBoxProdFinSuccEdgeEquiv_castSucc]
      simp only [boxProd_isLink_inl, piBoxProd_isLink, Fin.init_def]
      refine ⟨fun ⟨hxlast, hylast, hVlast, ⟨hk, hrest⟩⟩ ↦ ⟨hk, fun j hj ↦ ?_⟩,
        fun ⟨hk, h⟩ ↦ ⟨(h (Fin.last p) (Fin.ne_of_lt k.is_lt).symm).1,
          (h (Fin.last p) (Fin.ne_of_lt k.is_lt).symm).2.1,
          (h (Fin.last p) (Fin.ne_of_lt k.is_lt).symm).2.2,
          ⟨hk, fun l hl ↦ h l.castSucc (Fin.castSucc_inj.ne.mpr hl)⟩⟩⟩
      revert hj
      induction j using Fin.lastCases with
      | last => exact fun _ ↦ ⟨hxlast, hylast, hVlast⟩
      | cast l => exact fun hj ↦ hrest l (fun heq ↦ hj (congrArg Fin.castSucc heq))

end PiBoxProd

section PrimeAndList

universe u v u₁ v₁ u₂ v₂

/-- A multigraph `G` is *prime* (with respect to `Graph.boxProd`) if `2 ≤ Nat.card V(G)` (which
requires `V(G)` to be finite and nontrivial) and whenever `G ≃g G₁ □ G₂`, one of the factors has a
single vertex (`Nat.card V(G₁) = 1` or `Nat.card V(G₂) = 1`; on loopless finite multigraphs this is
equivalent to isomorphism with the one-vertex edgeless unit `K₁`, see
`Graph.natCard_vertexSet_eq_one_iff_iso_unit`). -/
@[expose]
def IsPrime {α : Type u} {β : Type v} (G : Graph α β) : Prop :=
  2 ≤ Nat.card V(G) ∧
    ∀ {α₁ : Type u} {β₁ : Type v} {α₂ : Type u} {β₂ : Type v}
      (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂),
      Nonempty (G ≃g G₁ □ G₂) → Nat.card V(G₁) = 1 ∨ Nat.card V(G₂) = 1

/-- Definitional unfolding of `Graph.IsPrime`. -/
theorem isPrime_def {α : Type u} {β : Type v} (G : Graph α β) :
    G.IsPrime ↔
      2 ≤ Nat.card V(G) ∧
      ∀ {α₁ : Type u} {β₁ : Type v} {α₂ : Type u} {β₂ : Type v}
        (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂),
        Nonempty (G ≃g G₁ □ G₂) → Nat.card V(G₁) = 1 ∨ Nat.card V(G₂) = 1 :=
  Iff.rfl

/-- A loopless multigraph has `Nat.card V(G) = 1` if and only if it is isomorphic to the edgeless
one-vertex unit graph `K₁` (`Graph.noEdge {()} Empty`). -/
theorem natCard_vertexSet_eq_one_iff_iso_unit {α : Type u} {β : Type v} (G : Graph α β)
    [G.Loopless] :
    Nat.card V(G) = 1 ↔ Nonempty (G ≃g Graph.noEdge ({()} : Set Unit) Empty) := by
  constructor
  · intro hcard
    have hpos : 0 < Nat.card V(G) := by omega
    obtain ⟨⟨v₀, hv₀⟩⟩ := Nat.card_pos_iff.mp hpos
    have hsub : V(G).Subsingleton :=
      Set.ncard_le_one_iff_subsingleton.mp (Nat.card_coe_set_eq V(G) ▸ hcard.le)
    have hE : E(G) = ∅ := by
      ext e; simp only [mem_empty_iff_false, iff_false]; intro he
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
      rw [hsub hxy.left_mem hv₀, hsub hxy.right_mem hv₀] at hxy
      exact G.not_isLoopAt e v₀ hxy
    exact ⟨{
      vertexEquiv :=
        { toFun := fun _ ↦ ⟨(), Set.mem_singleton ()⟩
          invFun := fun _ ↦ ⟨v₀, hv₀⟩
          left_inv := fun x ↦ Subtype.ext (hsub hv₀ x.property)
          right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
      edgeEquiv :=
        { toFun := fun e ↦ False.elim (by rw [hE] at e; exact e.property)
          invFun := fun e ↦ Empty.elim e.val
          left_inv := fun e ↦ False.elim (by rw [hE] at e; exact e.property)
          right_inv := fun e ↦ Empty.elim e.val }
      map_isLink_iff := fun e _ _ ↦ False.elim (by rw [hE] at e; exact e.property) }⟩
  · rintro ⟨Φ⟩
    rw [Φ.card_vertexSet_eq, vertexSet_noEdge, Nat.card_coe_set_eq, Set.ncard_singleton]

/-- Canonical transfer of a multigraph `G` along equivalences `eV : V(G) ≃ α'` and
`eE : E(G) ≃ β'`. -/
@[expose]
def transferEquiv {α β α' β' : Type*} (G : Graph α β) (eV : V(G) ≃ α') (eE : E(G) ≃ β') :
    Graph α' β' where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e' x' y' :=
    G.IsLink (eE.symm e').val (eV.symm x').val (eV.symm y').val
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1.left_eq_or_eq h2 with h | h
    · exact Or.inl (eV.symm.injective (Subtype.ext h))
    · exact Or.inr (eV.symm.injective (Subtype.ext h))
  edge_mem_iff_exists_isLink e' := by
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (eE.symm e').property
    exact ⟨fun _ ↦ ⟨eV ⟨x, hxy.left_mem⟩, eV ⟨y, hxy.right_mem⟩, by simpa using hxy⟩,
      fun _ ↦ mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

/-- Isomorphism between `G` and `transferEquiv G eV eE`. -/
def transferEquivIso {α β α' β' : Type*} (G : Graph α β) (eV : V(G) ≃ α') (eE : E(G) ≃ β') :
    G ≃g transferEquiv G eV eE where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨eV x, mem_univ _⟩
      invFun := fun y ↦ eV.symm y.val
      left_inv := fun x ↦ eV.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (eV.apply_symm_apply y.val) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨eE e, mem_univ _⟩
      invFun := fun e' ↦ eE.symm e'.val
      left_inv := fun e ↦ eE.symm_apply_apply e
      right_inv := fun e' ↦ Subtype.ext (eE.apply_symm_apply e'.val) }
  map_isLink_iff := fun e x y ↦ by
    change G.IsLink (eE.symm (eE e)).val (eV.symm (eV x)).val (eV.symm (eV y)).val ↔
      G.IsLink e.val x.val y.val
    simp

/-- For finite multigraphs, primeness in the native universe implies primeness across arbitrary
target universes `u₁, v₁, u₂, v₂`. -/
theorem isPrime_iff_forall_univ {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] :
    G.IsPrime ↔
      2 ≤ Nat.card V(G) ∧
      ∀ {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
        (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂),
        Nonempty (G ≃g G₁ □ G₂) → Nat.card V(G₁) = 1 ∨ Nat.card V(G₂) = 1 := by
  classical
  constructor
  · rintro ⟨h2, hp⟩
    refine ⟨h2, fun {α₁ β₁ α₂ β₂} G₁ G₂ ⟨Φ⟩ ↦ ?_⟩
    have hpos : 0 < Nat.card V(G) := by omega
    obtain ⟨_, _, _, _⟩ := finite_factors_of_iso_boxProd hpos Φ
    obtain ⟨n₁, ⟨eV₁⟩⟩ := Finite.exists_equiv_fin V(G₁)
    obtain ⟨m₁, ⟨eE₁⟩⟩ := Finite.exists_equiv_fin E(G₁)
    obtain ⟨n₂, ⟨eV₂⟩⟩ := Finite.exists_equiv_fin V(G₂)
    obtain ⟨m₂, ⟨eE₂⟩⟩ := Finite.exists_equiv_fin E(G₂)
    let H₁ : Graph (Fin n₁) (Fin m₁) := transferEquiv G₁ eV₁ eE₁
    let H₂ : Graph (Fin n₂) (Fin m₂) := transferEquiv G₂ eV₂ eE₂
    let Ψ₁ : G₁ ≃g H₁ := transferEquivIso G₁ eV₁ eE₁
    let Ψ₂ : G₂ ≃g H₂ := transferEquivIso G₂ eV₂ eE₂
    let H₁' : Graph (ULift.{u} (Fin n₁)) (ULift.{v} (Fin m₁)) :=
      transferEquiv H₁ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
        ((Equiv.Set.univ _).trans Equiv.ulift.symm)
    let H₂' : Graph (ULift.{u} (Fin n₂)) (ULift.{v} (Fin m₂)) :=
      transferEquiv H₂ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
        ((Equiv.Set.univ _).trans Equiv.ulift.symm)
    let Φ' : G ≃g H₁' □ H₂' :=
      Φ.trans ((Ψ₁.boxProd Ψ₂).trans
        ((transferEquivIso H₁ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
            ((Equiv.Set.univ _).trans Equiv.ulift.symm)).boxProd
          (transferEquivIso H₂ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
            ((Equiv.Set.univ _).trans Equiv.ulift.symm))))
    rcases hp H₁' H₂' ⟨Φ'⟩ with h | h
    · exact Or.inl (Ψ₁.card_vertexSet_eq.trans
        ((transferEquivIso H₁ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
          ((Equiv.Set.univ _).trans Equiv.ulift.symm)).card_vertexSet_eq.trans h))
    · exact Or.inr (Ψ₂.card_vertexSet_eq.trans
        ((transferEquivIso H₂ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
          ((Equiv.Set.univ _).trans Equiv.ulift.symm)).card_vertexSet_eq.trans h))
  · rintro ⟨h2, hp⟩
    refine ⟨h2, fun {α₁ β₁ α₂ β₂} G₁ G₂ ⟨Φ⟩ ↦ ?_⟩
    have hpos : 0 < Nat.card V(G) := by omega
    obtain ⟨_, _, _, _⟩ := finite_factors_of_iso_boxProd hpos Φ
    obtain ⟨n₁, ⟨eV₁⟩⟩ := Finite.exists_equiv_fin V(G₁)
    obtain ⟨m₁, ⟨eE₁⟩⟩ := Finite.exists_equiv_fin E(G₁)
    obtain ⟨n₂, ⟨eV₂⟩⟩ := Finite.exists_equiv_fin V(G₂)
    obtain ⟨m₂, ⟨eE₂⟩⟩ := Finite.exists_equiv_fin E(G₂)
    let H₁ := transferEquiv G₁ eV₁ eE₁
    let H₂ := transferEquiv G₂ eV₂ eE₂
    let H₁' : Graph (ULift.{u₁} (Fin n₁)) (ULift.{v₁} (Fin m₁)) :=
      transferEquiv H₁ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
        ((Equiv.Set.univ _).trans Equiv.ulift.symm)
    let H₂' : Graph (ULift.{u₂} (Fin n₂)) (ULift.{v₂} (Fin m₂)) :=
      transferEquiv H₂ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
        ((Equiv.Set.univ _).trans Equiv.ulift.symm)
    let Ψ₁ := (transferEquivIso G₁ eV₁ eE₁).trans
      (transferEquivIso H₁ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
        ((Equiv.Set.univ _).trans Equiv.ulift.symm))
    let Ψ₂ := (transferEquivIso G₂ eV₂ eE₂).trans
      (transferEquivIso H₂ ((Equiv.Set.univ _).trans Equiv.ulift.symm)
        ((Equiv.Set.univ _).trans Equiv.ulift.symm))
    rcases hp H₁' H₂' ⟨Φ.trans (Ψ₁.boxProd Ψ₂)⟩ with h | h
    · exact Or.inl (Ψ₁.card_vertexSet_eq.trans h)
    · exact Or.inr (Ψ₂.card_vertexSet_eq.trans h)

/-- Cross-universe factorization corollary of `Graph.IsPrime` for finite multigraphs. -/
theorem IsPrime.eq_one_or_eq_one_of_iso {α : Type u} {β : Type v}
    {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    {G : Graph α β} [Finite V(G)] [Finite E(G)] (hG : G.IsPrime)
    {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} (hiso : Nonempty (G ≃g G₁ □ G₂)) :
    Nat.card V(G₁) = 1 ∨ Nat.card V(G₂) = 1 :=
  ((isPrime_iff_forall_univ.{u, v, u₁, v₁, u₂, v₂} G).mp hG).2 G₁ G₂ hiso

/-- Same-universe isomorphism invariance of `Graph.IsPrime`. -/
theorem Iso.isPrime_iff_of_same_univ {α : Type u} {β : Type v} {α' : Type u} {β' : Type v}
    {G : Graph α β} {H : Graph α' β'} (Φ : G ≃g H) :
    G.IsPrime ↔ H.IsPrime :=
  ⟨fun ⟨h2, hp⟩ ↦ ⟨Φ.card_vertexSet_eq ▸ h2, fun G₁ G₂ ⟨Ψ⟩ ↦ hp G₁ G₂ ⟨Φ.trans Ψ⟩⟩,
    fun ⟨h2, hp⟩ ↦ ⟨Φ.card_vertexSet_eq.symm ▸ h2, fun G₁ G₂ ⟨Ψ⟩ ↦ hp G₁ G₂ ⟨Φ.symm.trans Ψ⟩⟩⟩

/-- Isomorphism invariance of `Graph.IsPrime` for finite multigraphs across arbitrary universes. -/
theorem Iso.isPrime_iff {α : Type u} {β : Type v} {α' : Type u₁} {β' : Type v₁}
    {G : Graph α β} {H : Graph α' β'} [Finite V(G)] [Finite E(G)] (Φ : G ≃g H) :
    G.IsPrime ↔ H.IsPrime := by
  have _ : Finite V(H) := Φ.vertexEquiv.finite_iff.mp inferInstance
  have _ : Finite E(H) := Φ.edgeEquiv.finite_iff.mp inferInstance
  rw [isPrime_iff_forall_univ.{u, v, u, v, u, v} G,
    isPrime_iff_forall_univ.{u₁, v₁, u, v, u, v} H]
  refine and_congr (by rw [Φ.card_vertexSet_eq]) ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · intro _ _ _ _ G₁ G₂ ⟨Ψ⟩; exact h G₁ G₂ ⟨Φ.trans Ψ⟩
  · intro _ _ _ _ G₁ G₂ ⟨Ψ⟩; exact h G₁ G₂ ⟨Φ.symm.trans Ψ⟩

/-- Every multigraph whose vertex set has prime cardinality is prime. -/
theorem isPrime_of_prime_card {α β : Type*} (G : Graph α β)
    (hp : (Nat.card V(G)).Prime) : G.IsPrime := by
  refine ⟨hp.two_le, fun G₁ G₂ ⟨Φ⟩ ↦ ?_⟩
  have hmul : Nat.card V(G₁) * Nat.card V(G₂) = Nat.card V(G) := by
    rw [← Nat.card_prod, ← Nat.card_congr (boxProdVertexEquiv G₁ G₂), ← Φ.card_vertexSet_eq]
  rcases hp.eq_one_or_self_of_dvd (Nat.card V(G₁)) ⟨Nat.card V(G₂), hmul.symm⟩ with h1 | hself
  · exact Or.inl h1
  · rw [hself] at hmul
    exact Or.inr (Nat.mul_left_cancel hp.pos (hmul.trans (mul_one _).symm))

/-- Iterated Cartesian box product of a list of packaged multigraphs. -/
@[expose]
def boxProdList :
    List (Σ (V E : Type u), Graph V E) → Σ (V E : Type u), Graph V E
  | [] =>
    ⟨PUnit.{u + 1}, PEmpty.{u + 1},
      Graph.noEdge ({PUnit.unit} : Set PUnit.{u + 1}) PEmpty.{u + 1}⟩
  | P :: Ps => ⟨_, _, P.2.2 □ (boxProdList Ps).2.2⟩

@[simp] theorem boxProdList_nil :
    boxProdList ([] : List (Σ (V E : Type u), Graph V E)) =
      ⟨PUnit.{u + 1}, PEmpty.{u + 1},
        Graph.noEdge ({PUnit.unit} : Set PUnit.{u + 1}) PEmpty.{u + 1}⟩ := rfl

@[simp] theorem boxProdList_cons (P : Σ (V E : Type u), Graph V E)
    (Ps : List (Σ (V E : Type u), Graph V E)) :
    boxProdList (P :: Ps) = ⟨_, _, P.2.2 □ (boxProdList Ps).2.2⟩ := rfl

/-- Canonical isomorphism between the empty box product and `Graph.noEdge {()} Empty`. -/
def boxProdListNilIso :
    (boxProdList ([] : List (Σ (V E : Type u), Graph V E))).2.2 ≃g
      Graph.noEdge ({()} : Set Unit) Empty where
  vertexEquiv :=
    { toFun := fun _ ↦ ⟨(), Set.mem_singleton ()⟩
      invFun := fun _ ↦ ⟨PUnit.unit, Set.mem_singleton PUnit.unit⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm
      right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hy).symm }
  edgeEquiv :=
    { toFun := fun e ↦ PEmpty.elim e.val
      invFun := fun e ↦ Empty.elim e.val
      left_inv := fun e ↦ PEmpty.elim e.val
      right_inv := fun e ↦ Empty.elim e.val }
  map_isLink_iff := fun e _ _ ↦ PEmpty.elim e.val

/-- Canonical isomorphism `(boxProdList [P]).2.2 ≃g P.2.2`. -/
def boxProdListSingleton (P : Σ (V E : Type u), Graph V E) :
    (boxProdList [P]).2.2 ≃g P.2.2 :=
  (Iso.boxProd (Iso.refl P.2.2) boxProdListNilIso).trans (boxProdUnitRight P.2.2)

/-- Canonical isomorphism
`(boxProdList (L₁ ++ L₂)).2.2 ≃g (boxProdList L₁).2.2 □ (boxProdList L₂).2.2`. -/
def boxProdListAppend :
    ∀ (L₁ L₂ : List (Σ (V E : Type u), Graph V E)),
      (boxProdList (L₁ ++ L₂)).2.2 ≃g (boxProdList L₁).2.2 □ (boxProdList L₂).2.2
  | [], L₂ =>
    (boxProdUnitLeft (boxProdList L₂).2.2).symm.trans
      (Iso.boxProd boxProdListNilIso.symm (Iso.refl (boxProdList L₂).2.2))
  | P :: Ps, L₂ =>
    (Iso.boxProd (Iso.refl P.2.2) (boxProdListAppend Ps L₂)).trans
      (boxProdAssoc P.2.2 (boxProdList Ps).2.2 (boxProdList L₂).2.2).symm

/-- The box product of a list of connected multigraphs is connected. -/
theorem connected_boxProdList (L : List (Σ (V E : Type u), Graph V E))
    (hL : ∀ P ∈ L, P.2.2.Connected) : (boxProdList L).2.2.Connected := by
  induction L with
  | nil =>
    rw [boxProdList_nil, connected_iff_toSimpleGraph_connected]
    have _ : Nonempty V(Graph.noEdge ({PUnit.unit} : Set PUnit.{u + 1}) PEmpty.{u + 1}) :=
      ⟨⟨PUnit.unit, Set.mem_singleton PUnit.unit⟩⟩
    exact SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      obtain rfl : x = y := hx.trans hy.symm
      exact SimpleGraph.Reachable.refl _
  | cons P Ps ih =>
    rw [boxProdList_cons, connected_boxProd_iff]
    exact ⟨hL P List.mem_cons_self, ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem P hQ)⟩

/-- The box product of a list of loopless multigraphs is loopless. -/
theorem loopless_boxProdList (L : List (Σ (V E : Type u), Graph V E))
    (hL : ∀ P ∈ L, P.2.2.Loopless) : (boxProdList L).2.2.Loopless := by
  induction L with
  | nil => rw [boxProdList_nil]; infer_instance
  | cons P Ps ih =>
    rw [boxProdList_cons]
    have _ : P.2.2.Loopless := hL P List.mem_cons_self
    have _ : (boxProdList Ps).2.2.Loopless := ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem P hQ)
    infer_instance

/-- The box product of a list of finite multigraphs is finite. -/
theorem finite_boxProdList (L : List (Σ (V E : Type u), Graph V E))
    (hL : ∀ P ∈ L, Finite V(P.2.2) ∧ Finite E(P.2.2)) :
    Finite V((boxProdList L).2.2) ∧ Finite E((boxProdList L).2.2) := by
  induction L with
  | nil =>
    rw [boxProdList_nil, vertexSet_noEdge, edgeSet_noEdge]
    exact ⟨(Set.finite_singleton PUnit.unit).to_subtype, Set.finite_empty.to_subtype⟩
  | cons P Ps ih =>
    rw [boxProdList_cons]
    obtain ⟨_, _⟩ := hL P List.mem_cons_self
    obtain ⟨_, _⟩ := ih fun Q hQ ↦ hL Q (List.mem_cons_of_mem P hQ)
    exact ⟨inferInstance, inferInstance⟩

end PrimeAndList

end Graph
