module

public import PaperLib.Combinatorics.Digraph.Subgraph
public import PaperLib.Combinatorics.Digraph.Components

/-!
# Complete Lattice Structure and Isomorphism Transport for Subdigraphs

Complete lattice structure on vertex-and-arc subdigraphs `D.Subgraph` of a directed graph
`D : Digraph V` extending the existing partial order and bounded order, copy inclusions across
subdigraph order and top element, induced subdigraph functoriality, covariant transport along
digraph isomorphisms, and strongly connected component equivalences:

1. **Complete lattice on `D.Subgraph`**: binary and arbitrary suprema and infima (`Max`, `Min`,
   `SupSet`, `InfSet`, and `CompleteLattice (D.Subgraph)`) reusing
   `Subgraph.instPartialOrderSubgraph` and `Subgraph.instBoundedOrderSubgraph` definitionally,
   together with `@[simp]` vertex and adjacency characterizations.
2. **Copy embeddings across subdigraph order and `⊤`**: `Subgraph.copyOfLE`,
   `Subgraph.topInvCopy`, and functoriality with `Subgraph.toCopy`.
3. **Induced subdigraph monotonicity and composition**: `Digraph.induceSubgraph_mono`,
   `Digraph.induceSubgraph_univ`, `Subgraph.le_induceSubgraph_verts`, and
   `Digraph.induce_induceSubgraph`.
4. **Isomorphism transport on subdigraphs and SCCs**: covariant image `Subgraph.mapIso`,
   preservation of `⊤`, induced subdigraphs, and suprema, intrinsic isomorphism
   `Subgraph.coeIsoMapIso`, component bijection `Iso.sccEquiv`, carrier bijection
   `Iso.sccCarrierEquiv`, and component cardinality invariance `Iso.card_scc_finset_eq`.
5. **Concrete witness on `Fin 3`**: `Digraph.exists_fin_three_subgraph_lattice_witnesses` on
   `directedCycle 3`.

## References

* Pedro Conceição, Dejan Govc, Jānis Lazovskis, Ran Levi, Henri Riihimäki, et al., *An
  application of neighbourhoods in digraphs to the classification of binary dynamics*,
  arXiv:2104.06519 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Complete Lattice Structure on `D.Subgraph` -/

namespace Subgraph

section CompleteLattice
variable {ι : Sort*} {V : Type*} {D : Digraph V}

/-- Binary supremum (union) of two subdigraphs of `D`. -/
instance instMaxSubgraph : Max (D.Subgraph) where
  max H₁ H₂ :=
    { verts := H₁.verts ∪ H₂.verts
      arcs := {p | H₁.Adj p.1 p.2 ∨ H₂.Adj p.1 p.2}
      adj_sub := fun h ↦ h.elim H₁.adj_sub H₂.adj_sub
      head_vert := fun h ↦
        h.elim (fun ha ↦ .inl (H₁.head_vert ha)) (fun ha ↦ .inr (H₂.head_vert ha))
      tail_vert := fun h ↦
        h.elim (fun ha ↦ .inl (H₁.tail_vert ha)) (fun ha ↦ .inr (H₂.tail_vert ha)) }

/-- Binary infimum (intersection) of two subdigraphs of `D`. -/
instance instMinSubgraph : Min (D.Subgraph) where
  min H₁ H₂ :=
    { verts := H₁.verts ∩ H₂.verts
      arcs := {p | H₁.Adj p.1 p.2 ∧ H₂.Adj p.1 p.2}
      adj_sub := fun h ↦ H₁.adj_sub h.1
      head_vert := fun h ↦ ⟨H₁.head_vert h.1, H₂.head_vert h.2⟩
      tail_vert := fun h ↦ ⟨H₁.tail_vert h.1, H₂.tail_vert h.2⟩ }

/-- Arbitrary supremum (union) of a set of subdigraphs of `D`. -/
instance instSupSetSubgraph : SupSet (D.Subgraph) where
  sSup s :=
    { verts := ⋃ H ∈ s, H.verts
      arcs := {p | ∃ H ∈ s, H.Adj p.1 p.2}
      adj_sub := by rintro _ _ ⟨H, -, h⟩; exact H.adj_sub h
      head_vert := by rintro _ _ ⟨H, hH, h⟩; exact Set.mem_biUnion hH (H.head_vert h)
      tail_vert := by rintro _ _ ⟨H, hH, h⟩; exact Set.mem_biUnion hH (H.tail_vert h) }

/-- Arbitrary infimum (intersection) of a set of subdigraphs of `D`, intersected with `D.Adj` so
that `sInf ∅ = ⊤`. -/
instance instInfSetSubgraph : InfSet (D.Subgraph) where
  sInf s :=
    { verts := ⋂ H ∈ s, H.verts
      arcs := {p | (∀ H ∈ s, H.Adj p.1 p.2) ∧ D.Adj p.1 p.2}
      adj_sub := And.right
      head_vert := fun h ↦ Set.mem_biInter fun H hH ↦ H.head_vert (h.1 H hH)
      tail_vert := fun h ↦ Set.mem_biInter fun H hH ↦ H.tail_vert (h.1 H hH) }

/-- Complete lattice structure on `D.Subgraph` reusing the existing partial and bounded order
instances definitionally. -/
instance instCompleteLatticeSubgraph : CompleteLattice (D.Subgraph) where
  toPartialOrder := inferInstance
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  toSupSet := inferInstance
  toInfSet := inferInstance
  toTop := inferInstance
  toBot := inferInstance
  le_sup_left _ _ := ⟨Set.subset_union_left, fun _ _ ↦ Or.inl⟩
  le_sup_right _ _ := ⟨Set.subset_union_right, fun _ _ ↦ Or.inr⟩
  sup_le _ _ _ h₁ h₂ :=
    ⟨Set.union_subset h₁.1 h₂.1, fun _ _ hab ↦ hab.elim (fun h ↦ h₁.2 h) (fun h ↦ h₂.2 h)⟩
  inf_le_left _ _ := ⟨Set.inter_subset_left, fun _ _ ↦ And.left⟩
  inf_le_right _ _ := ⟨Set.inter_subset_right, fun _ _ ↦ And.right⟩
  le_inf _ _ _ h₁ h₂ := ⟨Set.subset_inter h₁.1 h₂.1, fun _ _ hab ↦ ⟨h₁.2 hab, h₂.2 hab⟩⟩
  le_top _ := le_top
  bot_le _ := bot_le
  isLUB_sSup _ :=
    ⟨fun _ hH ↦ ⟨Set.subset_biUnion_of_mem hH, fun _ _ hab ↦ ⟨_, hH, hab⟩⟩,
      fun _ hB ↦ ⟨Set.iUnion₂_subset fun _ hH ↦ (hB hH).1,
        fun _ _ ⟨_, hH, hab⟩ ↦ (hB hH).2 hab⟩⟩
  isGLB_sInf _ :=
    ⟨fun _ hH ↦ ⟨Set.iInter₂_subset _ hH, fun _ _ hab ↦ hab.1 _ hH⟩,
      fun H hB ↦ ⟨Set.subset_iInter₂ fun _ hH ↦ (hB hH).1,
        fun _ _ hab ↦ ⟨fun _ hH ↦ (hB hH).2 hab, H.adj_sub hab⟩⟩⟩

/-- Componentwise characterization of subdigraph inclusion `H₁ ≤ H₂`. -/
theorem le_def {H₁ H₂ : D.Subgraph} :
    H₁ ≤ H₂ ↔ H₁.verts ⊆ H₂.verts ∧ ∀ ⦃v w : V⦄, H₁.Adj v w → H₂.Adj v w := .rfl

/-- The vertex set of `H₁ ⊔ H₂` is `H₁.verts ∪ H₂.verts`. -/
@[simp] theorem verts_sup (H₁ H₂ : D.Subgraph) :
    (H₁ ⊔ H₂).verts = H₁.verts ∪ H₂.verts := rfl

/-- Adjacency in `H₁ ⊔ H₂` is disjunction of adjacency in `H₁` and `H₂`. -/
@[simp] theorem adj_sup (H₁ H₂ : D.Subgraph) (v w : V) :
    (H₁ ⊔ H₂).Adj v w ↔ H₁.Adj v w ∨ H₂.Adj v w := .rfl

/-- The vertex set of `H₁ ⊓ H₂` is `H₁.verts ∩ H₂.verts`. -/
@[simp] theorem verts_inf (H₁ H₂ : D.Subgraph) :
    (H₁ ⊓ H₂).verts = H₁.verts ∩ H₂.verts := rfl

/-- Adjacency in `H₁ ⊓ H₂` is conjunction of adjacency in `H₁` and `H₂`. -/
@[simp] theorem adj_inf (H₁ H₂ : D.Subgraph) (v w : V) :
    (H₁ ⊓ H₂).Adj v w ↔ H₁.Adj v w ∧ H₂.Adj v w := .rfl

/-- The vertex set of `sSup s` is `⋃ H ∈ s, H.verts`. -/
@[simp] theorem verts_sSup (s : Set D.Subgraph) :
    (sSup s).verts = ⋃ H ∈ s, H.verts := rfl

/-- Adjacency in `sSup s` holds iff `(v, w)` is an arc of some `H ∈ s`. -/
@[simp] theorem adj_sSup (s : Set D.Subgraph) (v w : V) :
    (sSup s).Adj v w ↔ ∃ H ∈ s, H.Adj v w := .rfl

/-- The vertex set of `⨆ i, f i` is `⋃ i, (f i).verts`. -/
@[simp] theorem verts_iSup (f : ι → D.Subgraph) :
    (⨆ i, f i).verts = ⋃ i, (f i).verts := by simp [iSup]

/-- Adjacency in `⨆ i, f i` holds iff `(v, w)` is an arc of `f i` for some `i`. -/
@[simp] theorem adj_iSup (f : ι → D.Subgraph) (v w : V) :
    (⨆ i, f i).Adj v w ↔ ∃ i, (f i).Adj v w := by simp [iSup]

/-- The vertex set of `sInf s` is `⋂ H ∈ s, H.verts`. -/
@[simp] theorem verts_sInf (s : Set D.Subgraph) :
    (sInf s).verts = ⋂ H ∈ s, H.verts := rfl

/-- Adjacency in `sInf s` holds iff `(v, w)` is an arc of every `H ∈ s` and of `D`. -/
@[simp] theorem adj_sInf (s : Set D.Subgraph) (v w : V) :
    (sInf s).Adj v w ↔ (∀ H ∈ s, H.Adj v w) ∧ D.Adj v w := .rfl

/-- The vertex set of `⨅ i, f i` is `⋂ i, (f i).verts`. -/
@[simp] theorem verts_iInf (f : ι → D.Subgraph) :
    (⨅ i, f i).verts = ⋂ i, (f i).verts := by simp [iInf]

/-- Adjacency in `⨅ i, f i` holds iff `(v, w)` is an arc of every `f i` and of `D`. -/
@[simp] theorem adj_iInf (f : ι → D.Subgraph) (v w : V) :
    (⨅ i, f i).Adj v w ↔ (∀ i, (f i).Adj v w) ∧ D.Adj v w := by simp [iInf]

/-- For a nonempty set `s : Set D.Subgraph`, adjacency in `sInf s` simplifies to universal
adjacency across `s`. -/
theorem adj_sInf_of_nonempty {s : Set D.Subgraph} (hs : s.Nonempty) (v w : V) :
    (sInf s).Adj v w ↔ ∀ H ∈ s, H.Adj v w :=
  (adj_sInf s v w).trans <| and_iff_left_of_imp fun h ↦
    let ⟨H, hH⟩ := hs; H.adj_sub (h H hH)

/-- For a nonempty index type `ι`, adjacency in `⨅ i, f i` simplifies to universal adjacency
across `ι`. -/
theorem adj_iInf_of_nonempty [Nonempty ι] (f : ι → D.Subgraph) (v w : V) :
    (⨅ i, f i).Adj v w ↔ ∀ i, (f i).Adj v w := by
  rw [iInf, adj_sInf_of_nonempty (Set.range_nonempty f)]
  simp

end CompleteLattice

/-! ### Section 2: Copy Bridges Across Subdigraph Order and `⊤` -/

section CopyBridges
variable {V : Type*} {D : Digraph V}

/-- Canonical copy `H₁.coe.Copy H₂.coe` induced by a subdigraph inclusion `H₁ ≤ H₂`. -/
@[expose]
def copyOfLE {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) : H₁.coe.Copy H₂.coe where
  toHom := ⟨fun v ↦ ⟨v.val, h.1 v.property⟩, fun huv ↦ h.2 huv⟩
  injective' _ _ heq := Subtype.ext (congrArg (Subtype.val : H₂.verts → V) heq)

/-- Evaluation of `Subgraph.copyOfLE` on a vertex of `H₁.verts`. -/
@[simp] theorem copyOfLE_apply {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) (v : H₁.verts) :
    copyOfLE h v = ⟨v.val, h.1 v.property⟩ := rfl

/-- Composing `H₂.toCopy` with `copyOfLE h` recovers `H₁.toCopy`. -/
@[simp] theorem toCopy_comp_copyOfLE {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) :
    H₂.toCopy.comp (copyOfLE h) = H₁.toCopy := by
  ext v; rfl

/-- Canonical copy of `D` into `(⊤ : D.Subgraph).coe`. -/
@[expose]
def topInvCopy (D : Digraph V) : D.Copy (⊤ : D.Subgraph).coe where
  toHom := ⟨fun v ↦ ⟨v, Set.mem_univ v⟩, fun huv ↦ huv⟩
  injective' _ _ heq := Subtype.mk.inj heq

/-- Evaluation of `Subgraph.topInvCopy` on a vertex `v : V`. -/
theorem topInvCopy_apply (D : Digraph V) (v : V) :
    topInvCopy D v = ⟨v, Set.mem_univ v⟩ := rfl

/-- Composing `(⊤ : D.Subgraph).toCopy` with `topInvCopy D` gives `Copy.id D`. -/
@[simp] theorem toCopy_comp_topInvCopy (D : Digraph V) :
    (⊤ : D.Subgraph).toCopy.comp (topInvCopy D) = Copy.id D := by
  ext v; rfl

/-- Composing `topInvCopy D` with `(⊤ : D.Subgraph).toCopy` gives `Copy.id (⊤ : D.Subgraph).coe`.
-/
@[simp] theorem topInvCopy_comp_toCopy (D : Digraph V) :
    (topInvCopy D).comp (⊤ : D.Subgraph).toCopy = Copy.id (⊤ : D.Subgraph).coe := by
  ext v; rfl

end CopyBridges

end Subgraph

/-! ### Section 3: Induced Subdigraph Monotonicity and Composition -/

section InducedSubgraphs
variable {V : Type*}

/-- Ambient induced subdigraphs are monotone with respect to vertex-subset inclusion. -/
@[gcongr, mono] theorem induceSubgraph_mono (D : Digraph V) {S T : Set V} (h : S ⊆ T) :
    D.induceSubgraph S ≤ D.induceSubgraph T :=
  ⟨h, fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨h hu, h hv, hadj⟩⟩

/-- Inducing `D` on `Set.univ` as a subdigraph yields `⊤ : D.Subgraph`. -/
@[simp] theorem induceSubgraph_univ (D : Digraph V) : D.induceSubgraph Set.univ = ⊤ := by
  ext <;> simp

/-- Inducing `D` on `∅` as a subdigraph yields `⊥ : D.Subgraph`. -/
@[simp] theorem induceSubgraph_empty (D : Digraph V) : D.induceSubgraph ∅ = ⊥ := by
  ext <;> simp

/-- Every subdigraph `H` of `D` is contained in the ambient induced subdigraph on `H.verts`. -/
theorem Subgraph.le_induceSubgraph_verts {D : Digraph V} (H : D.Subgraph) :
    H ≤ D.induceSubgraph H.verts :=
  ⟨Set.Subset.rfl, fun _ _ hadj ↦ ⟨H.head_vert hadj, H.tail_vert hadj, H.adj_sub hadj⟩⟩

/-- Restricting an ambient induced subdigraph `D.induceSubgraph T` to `S` yields
`D.induceSubgraph (T ∩ S)`. -/
@[simp] theorem induce_induceSubgraph (D : Digraph V) (T S : Set V) :
    (D.induceSubgraph T).induce S = D.induceSubgraph (T ∩ S) := by
  refine Subgraph.ext rfl ?_
  ext u v
  simp only [Subgraph.induce_adj, induceSubgraph_adj, Set.mem_inter_iff]
  tauto

end InducedSubgraphs

/-! ### Section 4: Isomorphism Transport on Subdigraphs and Strongly Connected Components -/

namespace Subgraph

section MapIso
variable {ι : Sort*} {U V : Type*} {D : Digraph U} {E : Digraph V}

/-- Covariant transport of a subdigraph `H : D.Subgraph` along a digraph isomorphism
`φ : D.Iso E`. -/
@[expose]
def mapIso (φ : D.Iso E) (H : D.Subgraph) : E.Subgraph where
  verts := φ '' H.verts
  arcs := {p | H.Adj (φ.symm p.1) (φ.symm p.2)}
  adj_sub h := φ.symm.map_rel_iff.mp (H.adj_sub h)
  head_vert {v _} h := ⟨φ.symm v, H.head_vert h, φ.apply_symm_apply v⟩
  tail_vert {_ w} h := ⟨φ.symm w, H.tail_vert h, φ.apply_symm_apply w⟩

/-- The vertex set of `Subgraph.mapIso φ H` is `φ '' H.verts`. -/
@[simp] theorem verts_mapIso (φ : D.Iso E) (H : D.Subgraph) :
    (mapIso φ H).verts = φ '' H.verts := rfl

/-- Adjacency in `Subgraph.mapIso φ H` between `v` and `w` is adjacency of `φ.symm v` and
`φ.symm w` in `H`. -/
@[simp] theorem adj_mapIso (φ : D.Iso E) (H : D.Subgraph) (v w : V) :
    (mapIso φ H).Adj v w ↔ H.Adj (φ.symm v) (φ.symm w) := .rfl

/-- Applying `mapIso φ.symm` to `mapIso φ H` recovers `H`. -/
@[simp] theorem mapIso_symm_mapIso (φ : D.Iso E) (H : D.Subgraph) :
    mapIso φ.symm (mapIso φ H) = H := by
  ext x y
  · simp [Set.mem_image]
  · simp

/-- Applying `mapIso φ` to `mapIso φ.symm H` recovers `H`. -/
@[simp] theorem mapIso_mapIso_symm (φ : D.Iso E) (H : E.Subgraph) :
    mapIso φ (mapIso φ.symm H) = H := by
  ext x y
  · simp [Set.mem_image]
  · simp

/-- Transport along `φ : D.Iso E` preserves `⊤`. -/
@[simp] theorem mapIso_top (φ : D.Iso E) : mapIso φ (⊤ : D.Subgraph) = ⊤ := by
  ext v w
  · simp [Set.range_eq_univ.mpr φ.surjective]
  · simp [φ.symm.map_rel_iff]

/-- Transport along `φ : D.Iso E` preserves `⊥`. -/
@[simp] theorem mapIso_bot (φ : D.Iso E) : mapIso φ (⊥ : D.Subgraph) = ⊥ := by
  ext <;> simp

/-- `mapIso φ H = ⊤` if and only if `H = ⊤`. -/
@[simp] theorem mapIso_eq_top_iff (φ : D.Iso E) (H : D.Subgraph) :
    mapIso φ H = ⊤ ↔ H = ⊤ :=
  ⟨fun h ↦ by simpa using congrArg (mapIso φ.symm) h, fun h ↦ h ▸ mapIso_top φ⟩

/-- Transport along `φ : D.Iso E` commutes with `induceSubgraph` via vertex-set image. -/
@[simp] theorem mapIso_induceSubgraph (φ : D.Iso E) (S : Set U) :
    mapIso φ (D.induceSubgraph S) = E.induceSubgraph (φ '' S) := by
  refine Subgraph.ext rfl ?_
  ext v w
  simp only [adj_mapIso, induceSubgraph_adj, φ.symm.map_rel_iff]
  constructor
  · rintro ⟨hv, hw, hadj⟩
    exact ⟨⟨φ.symm v, hv, φ.apply_symm_apply v⟩,
      ⟨φ.symm w, hw, φ.apply_symm_apply w⟩, hadj⟩
  · rintro ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, rfl⟩, hadj⟩
    simpa using ⟨hu₁, hu₂, hadj⟩

/-- Transport along `φ : D.Iso E` distributes over arbitrary indexed suprema `⨆ i, f i`. -/
theorem mapIso_iSup (φ : D.Iso E) (f : ι → D.Subgraph) :
    mapIso φ (⨆ i, f i) = ⨆ i, mapIso φ (f i) := by
  ext <;> simp [Set.image_iUnion]

/-- Transport along `φ : D.Iso E` distributes over binary suprema. -/
@[simp] theorem mapIso_sup (φ : D.Iso E) (H₁ H₂ : D.Subgraph) :
    mapIso φ (H₁ ⊔ H₂) = mapIso φ H₁ ⊔ mapIso φ H₂ := by
  ext <;> simp [Set.image_union]

/-- Transport along `φ : D.Iso E` distributes over binary infima. -/
@[simp] theorem mapIso_inf (φ : D.Iso E) (H₁ H₂ : D.Subgraph) :
    mapIso φ (H₁ ⊓ H₂) = mapIso φ H₁ ⊓ mapIso φ H₂ := by
  ext <;> simp [Set.image_inter φ.injective]

/-- Transport along `φ : D.Iso E` is monotone. -/
@[gcongr, mono] theorem mapIso_mono (φ : D.Iso E) {H₁ H₂ : D.Subgraph} (h : H₁ ≤ H₂) :
    mapIso φ H₁ ≤ mapIso φ H₂ :=
  ⟨Set.image_mono h.1, fun _ _ hadj ↦ h.2 hadj⟩

/-- Canonical digraph isomorphism between `H.coe` and `(mapIso φ H).coe`. -/
@[expose]
def coeIsoMapIso (φ : D.Iso E) (H : D.Subgraph) : H.coe.Iso (mapIso φ H).coe where
  toFun v := ⟨φ v.val, ⟨v.val, v.property, rfl⟩⟩
  invFun w := ⟨φ.symm w.val, by obtain ⟨u, hu, hwu⟩ := w.property; simpa [← hwu] using hu⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.val)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.val)
  map_rel_iff' := by
    intro a b
    change H.Adj (φ.symm (φ a.val)) (φ.symm (φ b.val)) ↔ H.Adj a.val b.val
    simp

/-- Underlying vertex value of `Subgraph.coeIsoMapIso φ H v`. -/
theorem coeIsoMapIso_apply_coe (φ : D.Iso E) (H : D.Subgraph) (v : H.verts) :
    ((coeIsoMapIso φ H v : (mapIso φ H).verts) : V) = φ v.val := rfl

end MapIso

end Subgraph

section ComponentTransport
variable {U V : Type*}

private theorem Iso.reflTransGen_map {D : Digraph U} {E : Digraph V} (φ : D.Iso E)
    {u₁ u₂ : U} (h : ReflTransGen D.Adj u₁ u₂) : ReflTransGen E.Adj (φ u₁) (φ u₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail (φ.map_rel_iff.mpr hxy)

private theorem Iso.reflTransGen_iff {D : Digraph U} {E : Digraph V} (φ : D.Iso E)
    {u₁ u₂ : U} : ReflTransGen E.Adj (φ u₁) (φ u₂) ↔ ReflTransGen D.Adj u₁ u₂ :=
  ⟨fun h ↦ by simpa using Iso.reflTransGen_map φ.symm h, Iso.reflTransGen_map φ⟩

/-- Canonical bijection between strongly connected components `D.SCC ≃ E.SCC` induced by a
digraph isomorphism `φ : D.Iso E`. -/
@[expose]
def Iso.sccEquiv {D : Digraph U} {E : Digraph V} (φ : D.Iso E) : D.SCC ≃ E.SCC where
  toFun C := Quotient.liftOn C (fun u ↦ E.toSCC (φ u)) fun _ _ h ↦
    Digraph.toSCC_eq_iff.mpr
      ⟨(nonempty_arrowWalk_iff_reflTransGen.mp h.1).lift φ fun _ _ hxy ↦ φ.map_rel_iff.mpr hxy,
       (nonempty_arrowWalk_iff_reflTransGen.mp h.2).lift φ fun _ _ hxy ↦ φ.map_rel_iff.mpr hxy⟩
  invFun C := Quotient.liftOn C (fun v ↦ D.toSCC (φ.symm v)) fun _ _ h ↦
    Digraph.toSCC_eq_iff.mpr
      ⟨(nonempty_arrowWalk_iff_reflTransGen.mp h.1).lift φ.symm
         fun _ _ hxy ↦ φ.symm.map_rel_iff.mpr hxy,
       (nonempty_arrowWalk_iff_reflTransGen.mp h.2).lift φ.symm
         fun _ _ hxy ↦ φ.symm.map_rel_iff.mpr hxy⟩
  left_inv C := by
    obtain ⟨u, rfl⟩ := D.toSCC_surjective C
    exact congrArg D.toSCC (φ.symm_apply_apply u)
  right_inv C := by
    obtain ⟨v, rfl⟩ := E.toSCC_surjective C
    exact congrArg E.toSCC (φ.apply_symm_apply v)

/-- Action of `Iso.sccEquiv` on canonical quotient representatives `D.toSCC u`. -/
@[simp] theorem Iso.sccEquiv_toSCC {D : Digraph U} {E : Digraph V} (φ : D.Iso E) (u : U) :
    φ.sccEquiv (D.toSCC u) = E.toSCC (φ u) := rfl

/-- Action of `(Iso.sccEquiv φ).symm` on canonical quotient representatives `E.toSCC v`. -/
@[simp] theorem Iso.sccEquiv_symm_toSCC {D : Digraph U} {E : Digraph V} (φ : D.Iso E) (v : V) :
    φ.sccEquiv.symm (E.toSCC v) = D.toSCC (φ.symm v) := rfl

/-- `Iso.sccEquiv` is an order isomorphism for the reachability partial order on SCCs. -/
theorem Iso.sccEquiv_le_iff {D : Digraph U} {E : Digraph V} (φ : D.Iso E)
    {C₁ C₂ : D.SCC} : φ.sccEquiv C₁ ≤ φ.sccEquiv C₂ ↔ C₁ ≤ C₂ := by
  obtain ⟨u₁, rfl⟩ := D.toSCC_surjective C₁
  obtain ⟨u₂, rfl⟩ := D.toSCC_surjective C₂
  simp only [Iso.sccEquiv_toSCC, Digraph.toSCC_le_iff, Iso.reflTransGen_iff φ]

/-- Canonical carrier bijection `C.carrier ≃ (φ.sccEquiv C).carrier` induced by a digraph
isomorphism `φ : D.Iso E`. -/
@[expose]
def Iso.sccCarrierEquiv {D : Digraph U} {E : Digraph V} (φ : D.Iso E) (C : D.SCC) :
    C.carrier ≃ (φ.sccEquiv C).carrier where
  toFun u := ⟨φ u.val, by
    rw [SCC.mem_carrier, ← φ.sccEquiv_toSCC]
    exact congrArg φ.sccEquiv u.property⟩
  invFun v := ⟨φ.symm v.val, by
    rw [SCC.mem_carrier, ← φ.sccEquiv_symm_toSCC]
    exact (congrArg φ.sccEquiv.symm v.property).trans (φ.sccEquiv.symm_apply_apply C)⟩
  left_inv u := Subtype.ext (φ.symm_apply_apply u.val)
  right_inv v := Subtype.ext (φ.apply_symm_apply v.val)

/-- Underlying vertex value of `Iso.sccCarrierEquiv φ C u`. -/
@[simp] theorem Iso.sccCarrierEquiv_apply_coe {D : Digraph U} {E : Digraph V}
    (φ : D.Iso E) (C : D.SCC) (u : C.carrier) :
    ((φ.sccCarrierEquiv C u : (φ.sccEquiv C).carrier) : V) = φ u.val := rfl

/-- Digraph isomorphisms preserve the finite vertex cardinality of each strongly connected
component. -/
theorem Iso.card_scc_finset_eq [Fintype U] [Fintype V] {D : Digraph U} {E : Digraph V}
    (φ : D.Iso E) (C : D.SCC) : (φ.sccEquiv C).finset.card = C.finset.card := by
  rw [SCC.card_finset_eq_ncard, SCC.card_finset_eq_ncard]
  exact (Nat.card_congr (φ.sccCarrierEquiv C)).symm

end ComponentTransport

/-! ### Section 5: Concrete Lattice and Transport Witnesses on `Fin 3` -/

section Witnesses

/-- Concrete witness on `directedCycle 3` (`Fin 3`) exhibiting nontrivial suprema, infima,
induced restrictions, and isomorphism transport. -/
theorem exists_fin_three_subgraph_lattice_witnesses :
    ∃ (H₁ H₂ : (directedCycle 3).Subgraph)
      (φ : (directedCycle 3).Iso (directedCycle 3)),
      H₁ ≠ H₂ ∧
      (H₁ ⊔ H₂).IsSpanning ∧
      ¬ (H₁ ⊔ H₂).IsInduced ∧
      H₁ ⊔ H₂ < ⊤ ∧
      (H₁ ⊓ H₂).verts = {1} ∧
      ⊥ < H₁ ⊓ H₂ ∧
      (H₁ ⊔ H₂).induce ({0, 1} : Set (Fin 3)) = H₁ ∧
      H₁.mapIso φ = H₂ ∧
      (φ.sccEquiv ((directedCycle 3).toSCC 0)).finset.card = 3 := by
  let H₁ : (directedCycle 3).Subgraph := (directedCycle 3).induceSubgraph ({0, 1} : Set (Fin 3))
  let H₂ : (directedCycle 3).Subgraph := (directedCycle 3).induceSubgraph ({1, 2} : Set (Fin 3))
  let φ : (directedCycle 3).Iso (directedCycle 3) :=
    { toEquiv := Equiv.addRight (1 : Fin 3)
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> simp [directedCycle_adj] }
  have hne : H₁ ≠ H₂ := by
    intro heq
    have h0 : (0 : Fin 3) ∈ H₁.verts := by simp [H₁]
    rw [heq] at h0
    simp [H₂] at h0
  have hspan : (H₁ ⊔ H₂).IsSpanning := by
    intro v
    fin_cases v <;> simp [H₁, H₂]
  have hnind : ¬ (H₁ ⊔ H₂).IsInduced := by
    intro hind
    have hadj : (H₁ ⊔ H₂).Adj 2 0 :=
      hind (hspan 2) (hspan 0) (by simp [directedCycle_adj])
    simp [H₁, H₂] at hadj
  have hlt_top : H₁ ⊔ H₂ < ⊤ :=
    lt_of_le_of_ne le_top fun htop ↦ hnind (htop ▸ Subgraph.isInduced_top)
  have hinf_verts : (H₁ ⊓ H₂).verts = {1} := by
    ext v
    fin_cases v <;> simp [H₁, H₂]
  have hbot_lt : ⊥ < H₁ ⊓ H₂ := by
    refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have h1 : (1 : Fin 3) ∈ (H₁ ⊓ H₂).verts := by simp [hinf_verts]
    rw [← hbot] at h1
    simp at h1
  have hind_res : (H₁ ⊔ H₂).induce ({0, 1} : Set (Fin 3)) = H₁ := by
    refine Subgraph.ext ?_ ?_
    · ext x; fin_cases x <;> simp [H₁, H₂]
    · ext u v; fin_cases u <;> fin_cases v <;> simp [H₁, H₂, directedCycle_adj]
  have hmap : H₁.mapIso φ = H₂ := by
    rw [Subgraph.mapIso_induceSubgraph]
    congr 1
    ext x
    fin_cases x <;> simp [φ]
  have hcard3 : (φ.sccEquiv ((directedCycle 3).toSCC 0)).finset.card = 3 := by
    rw [φ.card_scc_finset_eq]
    have hfin : ((directedCycle 3).toSCC 0).finset = Finset.univ := by
      ext x
      rw [SCC.mem_finset, Digraph.toSCC_eq_iff]
      simp only [Finset.mem_univ, iff_true]
      have h01 : (directedCycle 3).Adj 0 1 := by simp [directedCycle_adj]
      have h12 : (directedCycle 3).Adj 1 2 := by simp [directedCycle_adj]
      have h20 : (directedCycle 3).Adj 2 0 := by simp [directedCycle_adj]
      fin_cases x
      · exact ⟨.refl, .refl⟩
      · exact ⟨.tail (.single h12) h20, .single h01⟩
      · exact ⟨.single h20, .tail (.single h01) h12⟩
    rw [hfin]
    decide
  exact ⟨H₁, H₂, φ, hne, hspan, hnind, hlt_top, hinf_verts, hbot_lt, hind_res, hmap, hcard3⟩

end Witnesses

end Digraph
