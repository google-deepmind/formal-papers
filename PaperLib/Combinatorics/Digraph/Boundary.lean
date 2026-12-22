module

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Reflexive Closure, Local Finiteness, Vertex-Transitivity, and Exterior Boundaries of Digraphs

This module develops structural, symmetry, and exterior-boundary theory for directed graphs
(`Digraph V`, permitting self-loops) on arbitrary universe-polymorphic vertex types, building on
`PaperLib.Combinatorics.Digraph.Basic` and `TauCeti.Combinatorics.Digraph.Basic`:

1. **Reflexivity and reflexive closure**:
   `Digraph.IsReflexive` and the reflexive closure `Digraph.reflClosure` (`D ⊔ diagDigraph V`),
   with order, converse, induced-subdigraph, isomorphism, and neighborhood APIs plus nontrivial
   witnesses on `Fin 2`.
2. **Local finiteness**:
   out-local finiteness `Digraph.IsOutLocallyFinite` and two-sided local finiteness
   `Digraph.IsLocallyFinite`, with closure under finite vertex types, converse, induced subdigraphs,
   reflexive closure, and isomorphisms, plus nontrivial witnesses on `ℕ`.
3. **Isomorphism transport and vertex-transitivity**:
   neighborhood transport and induced/converse/loopless isomorphisms (`Digraph.Iso.induce`,
   `Digraph.Iso.reverse`, `Digraph.Iso.loopless`); vertex-transitivity
   `Digraph.IsVertexTransitive`; Hamidoune's neighborhood-preserving characterization of digraph
   isomorphisms (`Digraph.exists_iso_toEquiv_eq_iff`); regularity of out- and in-neighborhood
   cardinalities, single-vertex local finiteness propagation, and finite degree balance
   (`Digraph.IsVertexTransitive.outDegree_eq_inDegree`), plus nontrivial witnesses on `Fin 2`.
4. **Set-level images, iterated neighborhoods, exterior boundary, duality, and submodularity**:
   `Digraph.outImage`, `Digraph.inImage`, `Digraph.iterOutImage`, `Digraph.iterOutNeighborhood`,
   the exterior boundary `Digraph.extBoundary` (`D.outImage X \ X`), and the exterior complement
   `Digraph.extCompl` (`(D.outImage X)ᶜ`), culminating in the exterior-complement partition,
   reflexivity characterization (`Digraph.forall_disjoint_extCompl_iff_isReflexive`), converse
   boundary duality (`Digraph.extBoundary_reverse_extCompl_subset`), and unconditional `ℕ∞` and
   finite `ℕ` submodularity (`Digraph.encard_extBoundary_union_add_inter_le`,
   `Digraph.ncard_extBoundary_union_add_inter_le`,
   `Digraph.IsOutLocallyFinite.ncard_outImage_union_add_inter_le`,
   `Digraph.IsOutLocallyFinite.ncard_outImage_eq_add_ncard_extBoundary`).

## Main declarations

- `Digraph.IsReflexive`, `Digraph.reflClosure`, `Digraph.Iso.reflClosure`
- `Digraph.IsOutLocallyFinite`, `Digraph.IsLocallyFinite`
- `Digraph.Iso.induce`, `Digraph.Iso.reverse`, `Digraph.Iso.loopless`,
  `Digraph.IsVertexTransitive`, `Digraph.exists_iso_toEquiv_eq_iff`,
  `Digraph.IsVertexTransitive.outDegree_eq_inDegree`
- `Digraph.outImage`, `Digraph.inImage`, `Digraph.iterOutImage`, `Digraph.iterOutNeighborhood`,
  `Digraph.extBoundary`, `Digraph.extCompl`
- `Digraph.union_extCompl_union_extBoundary`, `Digraph.forall_disjoint_extCompl_iff_isReflexive`,
  `Digraph.extBoundary_reverse_extCompl_subset`, `Digraph.encard_extBoundary_union_add_inter_le`,
  `Digraph.ncard_extBoundary_union_add_inter_le`,
  `Digraph.IsOutLocallyFinite.ncard_outImage_union_add_inter_le`,
  `Digraph.IsOutLocallyFinite.ncard_outImage_eq_add_ncard_extBoundary`
-/

@[expose] public section

open Finset Function

namespace Digraph

section Reflexivity
variable {V W : Type*}

/-- A digraph is reflexive if every vertex has a self-loop. -/
def IsReflexive (D : Digraph V) : Prop := ∀ v : V, D.Adj v v

/-- Definitional unfolding of `Digraph.IsReflexive`. -/
lemma isReflexive_def (D : Digraph V) : D.IsReflexive = ∀ v : V, D.Adj v v := rfl

/-- A digraph is reflexive if and only if every vertex is adjacent to itself. -/
@[grind =] theorem isReflexive_iff {D : Digraph V} : D.IsReflexive ↔ ∀ v : V, D.Adj v v := .rfl

/-- Every vertex in a reflexive digraph has a self-loop. -/
theorem IsReflexive.adj_self {D : Digraph V} (h : D.IsReflexive) (v : V) : D.Adj v v := h v

/-- Every vertex in a reflexive digraph belongs to its own out-neighborhood. -/
theorem IsReflexive.mem_outNeighborSet_self {D : Digraph V} (h : D.IsReflexive) (v : V) :
    v ∈ D.outNeighborSet v := h v

/-- Every vertex in a reflexive digraph belongs to its own in-neighborhood. -/
theorem IsReflexive.mem_inNeighborSet_self {D : Digraph V} (h : D.IsReflexive) (v : V) :
    v ∈ D.inNeighborSet v := h v

/-- The complete digraph `⊤` is reflexive. -/
@[simp] theorem isReflexive_top : (⊤ : Digraph V).IsReflexive := fun _ ↦ trivial

/-- The diagonal digraph `diagDigraph V` is reflexive. -/
@[simp] theorem isReflexive_diagDigraph : (diagDigraph V).IsReflexive := fun _ ↦ rfl

/-- Arc reversal preserves and reflects reflexivity. -/
@[simp] theorem isReflexive_reverse_iff {D : Digraph V} : D.reverse.IsReflexive ↔ D.IsReflexive :=
  .rfl

/-- The converse of a reflexive digraph is reflexive. -/
theorem IsReflexive.reverse {D : Digraph V} (h : D.IsReflexive) : D.reverse.IsReflexive := h

/-- Induced subdigraphs of a reflexive digraph are reflexive. -/
theorem IsReflexive.induce {D : Digraph V} (h : D.IsReflexive) (S : Set V) :
    (D.induce S).IsReflexive := fun v ↦ induce_adj.mpr (h v.val)

/-- Digraph isomorphisms preserve and reflect reflexivity. -/
theorem Iso.isReflexive_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsReflexive ↔ E.IsReflexive := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ φ.map_rel_iff.mp (h (φ v))⟩
  obtain ⟨v, rfl⟩ := φ.surjective w
  exact φ.map_rel_iff.mpr (h v)

/-- Reflexivity is upward closed under spanning subdigraph inclusion. -/
theorem IsReflexive.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₁.IsReflexive) :
    D₂.IsReflexive := fun v ↦ hle (h v)

/-- A digraph is reflexive if and only if it contains `diagDigraph V`. -/
theorem isReflexive_iff_diagDigraph_le {D : Digraph V} : D.IsReflexive ↔ diagDigraph V ≤ D :=
  ⟨fun h _ _ huv ↦ huv ▸ h _, fun h _ ↦ h (diagDigraph_adj.mpr rfl)⟩

/-- The reflexive closure of a digraph `D`, obtained by adjoining all self-loops. -/
def reflClosure (D : Digraph V) : Digraph V := D ⊔ diagDigraph V

/-- Definitional unfolding of `Digraph.reflClosure`. -/
lemma reflClosure_def (D : Digraph V) : D.reflClosure = D ⊔ diagDigraph V := rfl

/-- Adjacency in `D.reflClosure` is adjacency in `D` or equality of vertices. -/
@[simp, grind =] theorem reflClosure_adj (D : Digraph V) (u v : V) :
    D.reflClosure.Adj u v ↔ D.Adj u v ∨ u = v := .rfl

/-- Every digraph is a spanning subdigraph of its reflexive closure. -/
theorem le_reflClosure (D : Digraph V) : D ≤ D.reflClosure := le_sup_left

/-- The reflexive closure of any digraph is reflexive. -/
@[simp] theorem isReflexive_reflClosure (D : Digraph V) : D.reflClosure.IsReflexive :=
  fun _ ↦ .inr rfl

/-- A digraph is reflexive if and only if it equals its reflexive closure. -/
theorem isReflexive_iff_reflClosure_eq {D : Digraph V} : D.IsReflexive ↔ D.reflClosure = D := by
  rw [isReflexive_iff_diagDigraph_le, reflClosure_def, sup_eq_left]

/-- Taking reflexive closure is idempotent. -/
@[simp] theorem reflClosure_idem (D : Digraph V) : D.reflClosure.reflClosure = D.reflClosure :=
  isReflexive_iff_reflClosure_eq.mp (isReflexive_reflClosure D)

/-- Arc reversal commutes with reflexive closure. -/
@[simp] theorem reverse_reflClosure (D : Digraph V) :
    D.reflClosure.reverse = D.reverse.reflClosure := by
  rw [reflClosure_def, reverse_sup, reverse_diagDigraph, reflClosure_def]

/-- The out-neighborhood of `v` in `D.reflClosure` adjoins `v` to `D.outNeighborSet v`. -/
@[simp] theorem outNeighborSet_reflClosure (D : Digraph V) (v : V) :
    D.reflClosure.outNeighborSet v = insert v (D.outNeighborSet v) := by
  ext w
  simp only [mem_outNeighborSet_iff, reflClosure_adj, Set.mem_insert_iff]
  exact ⟨fun h ↦ h.elim .inr (fun heq ↦ .inl heq.symm),
    fun h ↦ h.elim (fun heq ↦ .inr heq.symm) .inl⟩

/-- The in-neighborhood of `v` in `D.reflClosure` adjoins `v` to `D.inNeighborSet v`. -/
@[simp] theorem inNeighborSet_reflClosure (D : Digraph V) (v : V) :
    D.reflClosure.inNeighborSet v = insert v (D.inNeighborSet v) := by
  ext w
  simp only [mem_inNeighborSet_iff, reflClosure_adj, Set.mem_insert_iff]
  exact ⟨fun h ↦ h.elim .inr .inl, fun h ↦ h.elim .inr .inl⟩

/-- Transport a digraph isomorphism `φ : D.Iso E` to an isomorphism between reflexive closures. -/
def Iso.reflClosure {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.reflClosure.Iso E.reflClosure where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [reflClosure_adj, RelIso.coe_fn_toEquiv, φ.map_rel_iff, φ.injective.eq_iff]

/-- Evaluation of `φ.reflClosure` agrees with `φ`. -/
@[simp] theorem Iso.reflClosure_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    φ.reflClosure v = φ v := rfl

/-- Evaluation of `φ.reflClosure.symm` agrees with `φ.symm`. -/
@[simp] theorem Iso.reflClosure_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (w : W) :
    φ.reflClosure.symm w = φ.symm w := rfl

/-- Nontrivial positive and negative witnesses for `Digraph.IsReflexive` on `Fin 2`. -/
theorem exists_fin_two_isReflexive_and_not_isReflexive :
    (∃ D : Digraph (Fin 2), D.IsReflexive) ∧ ∃ E : Digraph (Fin 2), ¬ E.IsReflexive :=
  ⟨⟨⊤, isReflexive_top⟩, ⟨⊥, fun h ↦ h 0⟩⟩

end Reflexivity

section IsoTransport
variable {V W : Type*}

/-- A digraph isomorphism maps out-neighborhoods to out-neighborhoods. -/
theorem Iso.outNeighborSet_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    E.outNeighborSet (φ v) = φ '' D.outNeighborSet v := by
  ext w
  refine ⟨fun hw ↦ ?_, fun ⟨u, hu, hfu⟩ ↦ hfu ▸ φ.map_rel_iff.mpr hu⟩
  obtain ⟨u, rfl⟩ := φ.surjective w
  exact ⟨u, φ.map_rel_iff.mp hw, rfl⟩

/-- A digraph isomorphism maps in-neighborhoods to in-neighborhoods. -/
theorem Iso.inNeighborSet_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    E.inNeighborSet (φ v) = φ '' D.inNeighborSet v := by
  ext w
  refine ⟨fun hw ↦ ?_, fun ⟨u, hu, hfu⟩ ↦ hfu ▸ φ.map_rel_iff.mpr hu⟩
  obtain ⟨u, rfl⟩ := φ.surjective w
  exact ⟨u, φ.map_rel_iff.mp hw, rfl⟩

/-- Transport a digraph isomorphism `φ : D.Iso E` to an isomorphism between converses. -/
def Iso.reverse {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : D.reverse.Iso E.reverse where
  toEquiv := φ.toEquiv
  map_rel_iff' := φ.map_rel_iff

/-- Evaluation of `φ.reverse` agrees with `φ`. -/
@[simp] theorem Iso.reverse_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    φ.reverse v = φ v := rfl

/-- Evaluation of `φ.reverse.symm` agrees with `φ.symm`. -/
@[simp] theorem Iso.reverse_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (w : W) :
    φ.reverse.symm w = φ.symm w := rfl

/-- Transport a digraph isomorphism `φ : D.Iso E` to an isomorphism between loopless truncations.
-/
def Iso.loopless {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : D.loopless.Iso E.loopless where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [loopless_adj, RelIso.coe_fn_toEquiv, φ.map_rel_iff, ne_eq, φ.injective.eq_iff]

/-- Evaluation of `φ.loopless` agrees with `φ`. -/
@[simp] theorem Iso.loopless_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    φ.loopless v = φ v := rfl

/-- Evaluation of `φ.loopless.symm` agrees with `φ.symm`. -/
@[simp] theorem Iso.loopless_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (w : W) :
    φ.loopless.symm w = φ.symm w := rfl

/-- Restrict a digraph isomorphism `φ : D.Iso E` along `φ '' S = T` to an isomorphism between the
induced subdigraphs `D.induce S` and `E.induce T`. -/
def Iso.induce {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} {T : Set W}
    (hST : φ '' S = T) : (D.induce S).Iso (E.induce T) where
  toFun x := ⟨φ x.val, hST ▸ Set.mem_image_of_mem φ x.property⟩
  invFun y := ⟨φ.symm y.val, by
    have hy : y.val ∈ φ '' S := hST.symm ▸ y.property
    rcases hy with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.val)
  map_rel_iff' := by
    intro a b
    simp only [induce_adj]
    exact φ.map_rel_iff

/-- The underlying value of `φ.induce hST x` is `φ x`. -/
@[simp] theorem Iso.induce_apply_coe {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} {T : Set W} (hST : φ '' S = T) (x : S) :
    ((φ.induce hST x : T) : W) = φ x.val := rfl

/-- The underlying value of `(φ.induce hST).symm y` is `φ.symm y`. -/
@[simp] theorem Iso.induce_symm_apply_coe {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} {T : Set W} (hST : φ '' S = T) (y : T) :
    (((φ.induce hST).symm y : S) : V) = φ.symm y.val := rfl

end IsoTransport

section LocalFiniteness
variable {V W : Type*}

/-- A digraph is out-locally finite if every vertex has a finite out-neighborhood. -/
def IsOutLocallyFinite (D : Digraph V) : Prop := ∀ v : V, (D.outNeighborSet v).Finite

/-- Definitional unfolding of `Digraph.IsOutLocallyFinite`. -/
lemma isOutLocallyFinite_def (D : Digraph V) :
    D.IsOutLocallyFinite = ∀ v : V, (D.outNeighborSet v).Finite := rfl

/-- A digraph is out-locally finite if and only if all out-neighborhoods are finite. -/
@[grind =] theorem isOutLocallyFinite_iff {D : Digraph V} :
    D.IsOutLocallyFinite ↔ ∀ v : V, (D.outNeighborSet v).Finite := .rfl

/-- Every vertex in an out-locally finite digraph has a finite out-neighborhood. -/
theorem IsOutLocallyFinite.outNeighborSet_finite {D : Digraph V} (h : D.IsOutLocallyFinite)
    (v : V) : (D.outNeighborSet v).Finite := h v

/-- Every digraph on a finite vertex type is out-locally finite. -/
theorem IsOutLocallyFinite.of_finite [Finite V] (D : Digraph V) : D.IsOutLocallyFinite :=
  fun _ ↦ Set.toFinite _

/-- Induced subdigraphs of an out-locally finite digraph are out-locally finite. -/
theorem IsOutLocallyFinite.induce {D : Digraph V} (h : D.IsOutLocallyFinite) (S : Set V) :
    (D.induce S).IsOutLocallyFinite := fun v ↦
  ((h v.val).subset (by rintro _ ⟨u, hu, rfl⟩; exact induce_adj.mp hu)).of_finite_image
    Subtype.val_injective.injOn

/-- Reflexive closure preserves out-local finiteness. -/
theorem IsOutLocallyFinite.reflClosure {D : Digraph V} (h : D.IsOutLocallyFinite) :
    D.reflClosure.IsOutLocallyFinite := fun v ↦ by
  rw [outNeighborSet_reflClosure]; exact (h v).insert v

/-- Digraph isomorphisms preserve and reflect out-local finiteness. -/
theorem Iso.isOutLocallyFinite_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsOutLocallyFinite ↔ E.IsOutLocallyFinite := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    rw [φ.outNeighborSet_apply]
    exact (h v).image φ
  · have hfin : (φ '' D.outNeighborSet v).Finite := by
      rw [← φ.outNeighborSet_apply]; exact h (φ v)
    exact hfin.of_finite_image φ.injective.injOn

/-- The empty digraph `⊥` is out-locally finite. -/
@[simp] theorem isOutLocallyFinite_bot : (⊥ : Digraph V).IsOutLocallyFinite :=
  fun _ ↦ Set.finite_empty

/-- A digraph is locally finite if every vertex has finite out-neighborhood and in-neighborhood. -/
def IsLocallyFinite (D : Digraph V) : Prop :=
  ∀ v : V, (D.outNeighborSet v).Finite ∧ (D.inNeighborSet v).Finite

/-- Definitional unfolding of `Digraph.IsLocallyFinite`. -/
lemma isLocallyFinite_def (D : Digraph V) :
    D.IsLocallyFinite = ∀ v : V, (D.outNeighborSet v).Finite ∧ (D.inNeighborSet v).Finite := rfl

/-- A digraph is locally finite if and only if every vertex has finite out- and in-neighborhoods.
-/
@[grind =] theorem isLocallyFinite_iff {D : Digraph V} :
    D.IsLocallyFinite ↔ ∀ v : V, (D.outNeighborSet v).Finite ∧ (D.inNeighborSet v).Finite := .rfl

/-- Every locally finite digraph is out-locally finite. -/
theorem IsLocallyFinite.isOutLocallyFinite {D : Digraph V} (h : D.IsLocallyFinite) :
    D.IsOutLocallyFinite := fun v ↦ (h v).1

/-- Every vertex in a locally finite digraph has a finite out-neighborhood. -/
theorem IsLocallyFinite.outNeighborSet_finite {D : Digraph V} (h : D.IsLocallyFinite) (v : V) :
    (D.outNeighborSet v).Finite := (h v).1

/-- Every vertex in a locally finite digraph has a finite in-neighborhood. -/
theorem IsLocallyFinite.inNeighborSet_finite {D : Digraph V} (h : D.IsLocallyFinite) (v : V) :
    (D.inNeighborSet v).Finite := (h v).2

/-- Every digraph on a finite vertex type is locally finite. -/
theorem IsLocallyFinite.of_finite [Finite V] (D : Digraph V) : D.IsLocallyFinite :=
  fun _ ↦ ⟨Set.toFinite _, Set.toFinite _⟩

/-- Arc reversal preserves and reflects local finiteness. -/
@[simp] theorem isLocallyFinite_reverse_iff {D : Digraph V} :
    D.reverse.IsLocallyFinite ↔ D.IsLocallyFinite := by
  simp only [isLocallyFinite_iff, outNeighborSet_reverse, inNeighborSet_reverse, and_comm]

/-- The converse of a locally finite digraph is locally finite. -/
theorem IsLocallyFinite.reverse {D : Digraph V} (h : D.IsLocallyFinite) :
    D.reverse.IsLocallyFinite := isLocallyFinite_reverse_iff.mpr h

/-- Induced subdigraphs of a locally finite digraph are locally finite. -/
theorem IsLocallyFinite.induce {D : Digraph V} (h : D.IsLocallyFinite) (S : Set V) :
    (D.induce S).IsLocallyFinite := fun v ↦
  ⟨h.isOutLocallyFinite.induce S v, by
    simpa [← reverse_induce] using h.reverse.isOutLocallyFinite.induce S v⟩

/-- Reflexive closure preserves local finiteness. -/
theorem IsLocallyFinite.reflClosure {D : Digraph V} (h : D.IsLocallyFinite) :
    D.reflClosure.IsLocallyFinite := fun v ↦ by
  rw [outNeighborSet_reflClosure, inNeighborSet_reflClosure]
  exact ⟨(h v).1.insert v, (h v).2.insert v⟩

/-- Digraph isomorphisms preserve and reflect local finiteness. -/
theorem Iso.isLocallyFinite_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsLocallyFinite ↔ E.IsLocallyFinite := by
  have h1 := φ.isOutLocallyFinite_iff
  have h2 := φ.reverse.isOutLocallyFinite_iff
  exact ⟨fun h w ↦ ⟨h1.mp h.isOutLocallyFinite w, h2.mp h.reverse.isOutLocallyFinite w⟩,
    fun h v ↦ ⟨h1.mpr h.isOutLocallyFinite v, h2.mpr h.reverse.isOutLocallyFinite v⟩⟩

/-- The empty digraph `⊥` is locally finite. -/
@[simp] theorem isLocallyFinite_bot : (⊥ : Digraph V).IsLocallyFinite :=
  fun _ ↦ ⟨Set.finite_empty, Set.finite_empty⟩

/-- Nontrivial positive and negative witnesses for `IsLocallyFinite` and `IsOutLocallyFinite` on
`ℕ`. -/
theorem exists_nat_isLocallyFinite_and_not_isOutLocallyFinite :
    (∃ D : Digraph ℕ, D.IsLocallyFinite ∧ D.IsOutLocallyFinite) ∧
      ∃ E : Digraph ℕ, ¬ E.IsOutLocallyFinite ∧ ¬ E.IsLocallyFinite := by
  have htop : (⊤ : Digraph ℕ).outNeighborSet 0 = Set.univ := by ext; simp
  refine ⟨⟨⊥, isLocallyFinite_bot, isOutLocallyFinite_bot⟩, ⟨⊤, ?_, ?_⟩⟩
  · intro h; exact Set.infinite_univ (htop ▸ h 0)
  · intro h; exact Set.infinite_univ (htop ▸ (h 0).1)

end LocalFiniteness

section VertexTransitivity
variable {V W : Type*}

/-- A digraph is vertex-transitive (point-transitive) if its automorphism group acts transitively
on vertices. -/
def IsVertexTransitive (D : Digraph V) : Prop := ∀ u v : V, ∃ φ : D.Iso D, φ u = v

/-- Definitional unfolding of `Digraph.IsVertexTransitive`. -/
lemma isVertexTransitive_def (D : Digraph V) :
    D.IsVertexTransitive = ∀ u v : V, ∃ φ : D.Iso D, φ u = v := rfl

/-- A digraph is vertex-transitive if and only if every pair of vertices is carried to each other
by some automorphism. -/
@[grind =] theorem isVertexTransitive_iff {D : Digraph V} :
    D.IsVertexTransitive ↔ ∀ u v : V, ∃ φ : D.Iso D, φ u = v := .rfl

/-- Hamidoune's neighborhood-preserving characterization of digraph isomorphisms: a bijection
`e : V ≃ W` underlies an isomorphism `D.Iso E` if and only if it maps every out-neighborhood of `D`
onto the corresponding out-neighborhood of `E`. -/
theorem exists_iso_toEquiv_eq_iff (D : Digraph V) (E : Digraph W) (e : V ≃ W) :
    (∃ φ : D.Iso E, φ.toEquiv = e) ↔
      ∀ x : V, E.outNeighborSet (e x) = e '' D.outNeighborSet x := by
  constructor
  · rintro ⟨φ, rfl⟩ x; exact φ.outNeighborSet_apply x
  · intro h
    refine ⟨⟨e, ?_⟩, rfl⟩
    intro a b
    have hmem : e b ∈ E.outNeighborSet (e a) ↔ e b ∈ e '' D.outNeighborSet a := by rw [h a]
    simpa [e.injective.mem_set_image] using hmem

/-- The converse of a vertex-transitive digraph is vertex-transitive. -/
theorem IsVertexTransitive.reverse {D : Digraph V} (h : D.IsVertexTransitive) :
    D.reverse.IsVertexTransitive := fun u v ↦
  let ⟨φ, hφ⟩ := h u v; ⟨φ.reverse, hφ⟩

/-- Arc reversal preserves and reflects vertex-transitivity. -/
@[simp] theorem isVertexTransitive_reverse_iff {D : Digraph V} :
    D.reverse.IsVertexTransitive ↔ D.IsVertexTransitive :=
  ⟨fun h ↦ h.reverse, fun h ↦ h.reverse⟩

/-- Reflexive closure preserves vertex-transitivity. -/
theorem IsVertexTransitive.reflClosure {D : Digraph V} (h : D.IsVertexTransitive) :
    D.reflClosure.IsVertexTransitive := fun u v ↦
  let ⟨φ, hφ⟩ := h u v; ⟨φ.reflClosure, hφ⟩

/-- Loopless truncation preserves vertex-transitivity. -/
theorem IsVertexTransitive.loopless {D : Digraph V} (h : D.IsVertexTransitive) :
    D.loopless.IsVertexTransitive := fun u v ↦
  let ⟨φ, hφ⟩ := h u v; ⟨φ.loopless, hφ⟩

/-- Digraph isomorphisms preserve and reflect vertex-transitivity. -/
theorem Iso.isVertexTransitive_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsVertexTransitive ↔ E.IsVertexTransitive := by
  constructor
  · intro h x y
    obtain ⟨ψ, hψ⟩ := h (φ.symm x) (φ.symm y)
    exact ⟨φ.symm.trans (ψ.trans φ), by simp [hψ]⟩
  · intro h u v
    obtain ⟨ψ, hψ⟩ := h (φ u) (φ v)
    exact ⟨φ.trans (ψ.trans φ.symm), by simp [hψ]⟩

/-- The empty digraph `⊥` is vertex-transitive. -/
@[simp] theorem isVertexTransitive_bot : (⊥ : Digraph V).IsVertexTransitive := by
  classical
  intro u v
  exact ⟨⟨Equiv.swap u v, by simp⟩, Equiv.swap_apply_left u v⟩

/-- The complete digraph `⊤` is vertex-transitive. -/
@[simp] theorem isVertexTransitive_top : (⊤ : Digraph V).IsVertexTransitive := by
  classical
  intro u v
  exact ⟨⟨Equiv.swap u v, by simp⟩, Equiv.swap_apply_left u v⟩

/-- In a vertex-transitive digraph, all vertices have out-neighborhoods of equal `encard`. -/
theorem IsVertexTransitive.encard_outNeighborSet_eq {D : Digraph V} (h : D.IsVertexTransitive)
    (u v : V) : (D.outNeighborSet u).encard = (D.outNeighborSet v).encard := by
  obtain ⟨φ, rfl⟩ := h u v
  rw [φ.outNeighborSet_apply, φ.injective.encard_image]

/-- In a vertex-transitive digraph, all vertices have in-neighborhoods of equal `encard`. -/
theorem IsVertexTransitive.encard_inNeighborSet_eq {D : Digraph V} (h : D.IsVertexTransitive)
    (u v : V) : (D.inNeighborSet u).encard = (D.inNeighborSet v).encard :=
  h.reverse.encard_outNeighborSet_eq u v

/-- In a vertex-transitive digraph, all vertices have out-neighborhoods of equal `ncard`. -/
theorem IsVertexTransitive.ncard_outNeighborSet_eq {D : Digraph V} (h : D.IsVertexTransitive)
    (u v : V) : (D.outNeighborSet u).ncard = (D.outNeighborSet v).ncard := by
  obtain ⟨φ, rfl⟩ := h u v
  rw [φ.outNeighborSet_apply, Set.ncard_image_of_injective _ φ.injective]

/-- In a vertex-transitive digraph, all vertices have in-neighborhoods of equal `ncard`. -/
theorem IsVertexTransitive.ncard_inNeighborSet_eq {D : Digraph V} (h : D.IsVertexTransitive)
    (u v : V) : (D.inNeighborSet u).ncard = (D.inNeighborSet v).ncard :=
  h.reverse.ncard_outNeighborSet_eq u v

/-- A vertex-transitive digraph is out-locally finite as soon as one vertex has finite
out-neighborhood. -/
theorem IsVertexTransitive.isOutLocallyFinite_of_finite {D : Digraph V} (h : D.IsVertexTransitive)
    {v : V} (hv : (D.outNeighborSet v).Finite) : D.IsOutLocallyFinite := fun w ↦ by
  obtain ⟨φ, rfl⟩ := h v w
  rw [φ.outNeighborSet_apply]
  exact hv.image φ

/-- A vertex-transitive digraph is locally finite as soon as one vertex has finite out- and
in-neighborhoods. -/
theorem IsVertexTransitive.isLocallyFinite_of_finite {D : Digraph V} (h : D.IsVertexTransitive)
    {v : V} (hout : (D.outNeighborSet v).Finite) (hin : (D.inNeighborSet v).Finite) :
    D.IsLocallyFinite := fun w ↦
  ⟨h.isOutLocallyFinite_of_finite hout w, h.reverse.isOutLocallyFinite_of_finite hin w⟩

/-- In a finite vertex-transitive digraph, every vertex has equal outdegree and indegree. -/
theorem IsVertexTransitive.outDegree_eq_inDegree [Fintype V] {D : Digraph V}
    (h : D.IsVertexTransitive) (v : V) : D.outDegree v = D.inDegree v := by
  have hsum : ∑ w : V, D.outDegree w = ∑ w : V, D.inDegree w := D.sum_outDegree_eq_sum_inDegree
  have hout : ∑ w : V, D.outDegree w = Fintype.card V * D.outDegree v := by
    calc
      ∑ w : V, D.outDegree w = ∑ _w : V, D.outDegree v := Finset.sum_congr rfl fun w _ ↦ by
        simp only [outDegree_def, h.ncard_outNeighborSet_eq w v]
      _ = Fintype.card V * D.outDegree v := by simp
  have hin : ∑ w : V, D.inDegree w = Fintype.card V * D.inDegree v := by
    calc
      ∑ w : V, D.inDegree w = ∑ _w : V, D.inDegree v := Finset.sum_congr rfl fun w _ ↦ by
        simp only [inDegree_def, h.ncard_inNeighborSet_eq w v]
      _ = Fintype.card V * D.inDegree v := by simp
  rw [hout, hin] at hsum
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨v⟩) hsum

/-- In a vertex-transitive digraph on a finite vertex type, every vertex has out-neighborhood and
in-neighborhood of equal `ncard`. -/
theorem IsVertexTransitive.ncard_outNeighborSet_eq_inNeighborSet [Finite V] {D : Digraph V}
    (h : D.IsVertexTransitive) (v : V) :
    (D.outNeighborSet v).ncard = (D.inNeighborSet v).ncard := by
  cases nonempty_fintype V
  simpa only [outDegree_def, inDegree_def] using h.outDegree_eq_inDegree v

/-- Nontrivial positive and negative witnesses for `Digraph.IsVertexTransitive` on `Fin 2`. -/
theorem exists_fin_two_isVertexTransitive_and_not_isVertexTransitive :
    (∃ D : Digraph (Fin 2), D.IsVertexTransitive) ∧
      ∃ E : Digraph (Fin 2), ¬ E.IsVertexTransitive := by
  refine ⟨⟨⊤, isVertexTransitive_top⟩, ⟨⟨fun u v ↦ u = 0 ∧ v = 1⟩, fun h ↦ ?_⟩⟩
  obtain ⟨φ, hφ⟩ := h 0 1
  have hadj : (⟨fun u v ↦ u = 0 ∧ v = 1⟩ : Digraph (Fin 2)).Adj (φ 0) (φ 1) :=
    φ.map_rel_iff.mpr ⟨rfl, rfl⟩
  rw [hφ] at hadj
  exact Fin.zero_ne_one hadj.1.symm

end VertexTransitivity

section ExteriorBoundary
variable {V W : Type*}

/-- The set-level out-image `{y | ∃ x ∈ X, D.Adj x y}` of a vertex subset `X` in a digraph `D`. -/
def outImage (D : Digraph V) (X : Set V) : Set V := {y | ∃ x ∈ X, D.Adj x y}

/-- Definitional unfolding of `Digraph.outImage`. -/
lemma outImage_def (D : Digraph V) (X : Set V) : D.outImage X = {y | ∃ x ∈ X, D.Adj x y} := rfl

/-- Membership characterization for `Digraph.outImage`. -/
@[simp, grind =] theorem mem_outImage_iff {D : Digraph V} {X : Set V} {y : V} :
    y ∈ D.outImage X ↔ ∃ x ∈ X, D.Adj x y := .rfl

/-- The out-image of the empty set is empty. -/
@[simp] theorem outImage_empty (D : Digraph V) : D.outImage ∅ = ∅ := by ext; simp

/-- The out-image of a singleton `{v}` is the out-neighborhood `D.outNeighborSet v`. -/
@[simp] theorem outImage_singleton (D : Digraph V) (v : V) :
    D.outImage {v} = D.outNeighborSet v := by ext; simp

/-- `Digraph.outImage` distributes over binary unions. -/
@[simp] theorem outImage_union (D : Digraph V) (X Y : Set V) :
    D.outImage (X ∪ Y) = D.outImage X ∪ D.outImage Y := by
  ext y
  simp only [mem_outImage_iff, Set.mem_union]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hx.elim (fun h ↦ .inl ⟨x, h, hxy⟩) (fun h ↦ .inr ⟨x, h, hxy⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hxy⟩ ↦ ⟨x, .inl hx, hxy⟩) (fun ⟨x, hx, hxy⟩ ↦ ⟨x, .inr hx, hxy⟩)⟩

/-- `Digraph.outImage` maps an intersection into the intersection of out-images. -/
theorem outImage_inter_subset (D : Digraph V) (X Y : Set V) :
    D.outImage (X ∩ Y) ⊆ D.outImage X ∩ D.outImage Y :=
  fun _ ⟨x, ⟨hxX, hxY⟩, hxy⟩ ↦ ⟨⟨x, hxX, hxy⟩, ⟨x, hxY, hxy⟩⟩

/-- `Digraph.outImage` is monotone with respect to subset inclusion. -/
@[gcongr, mono] theorem outImage_mono (D : Digraph V) : Monotone D.outImage :=
  fun _ _ hXY _ ⟨x, hx, hxy⟩ ↦ ⟨x, hXY hx, hxy⟩

/-- In a reflexive digraph, every vertex subset is contained in its out-image. -/
theorem IsReflexive.subset_outImage {D : Digraph V} (h : D.IsReflexive) (X : Set V) :
    X ⊆ D.outImage X := fun x hx ↦ ⟨x, hx, h x⟩

/-- The out-image of `X` in `D.reflClosure` is `X ∪ D.outImage X`. -/
@[simp] theorem outImage_reflClosure (D : Digraph V) (X : Set V) :
    D.reflClosure.outImage X = X ∪ D.outImage X := by
  ext y
  simp only [mem_outImage_iff, reflClosure_adj, Set.mem_union]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h.elim (fun hxy ↦ .inr ⟨x, hx, hxy⟩) (fun heq ↦ .inl (heq ▸ hx)),
    fun h ↦ h.elim (fun hy ↦ ⟨y, hy, .inr rfl⟩) (fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, .inl hxy⟩)⟩

/-- Digraph isomorphisms intertwine `Digraph.outImage` with set image. -/
theorem Iso.outImage_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (X : Set V) :
    E.outImage (φ '' X) = φ '' D.outImage X := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hxw⟩
    obtain ⟨y, rfl⟩ := φ.surjective w
    exact ⟨y, ⟨x, hx, φ.map_rel_iff.mp hxw⟩, rfl⟩
  · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
    exact ⟨φ x, ⟨x, hx, rfl⟩, φ.map_rel_iff.mpr hxy⟩

/-- In an out-locally finite digraph, the out-image of any finite set is finite. -/
theorem IsOutLocallyFinite.outImage_finite {D : Digraph V} (h : D.IsOutLocallyFinite)
    {X : Set V} (hX : X.Finite) : (D.outImage X).Finite := by
  have heq : D.outImage X = ⋃ x ∈ X, D.outNeighborSet x := by ext; simp
  rw [heq]; exact hX.biUnion fun x _ ↦ h x

/-- The image in `V` of the out-neighborhood of `v` in `D.induce S` is `D.outNeighborSet v ∩ S`. -/
theorem image_outNeighborSet_induce (D : Digraph V) (S : Set V) (v : S) :
    Subtype.val '' (D.induce S).outNeighborSet v = D.outNeighborSet v.val ∩ S := by
  ext w
  refine ⟨?_, fun ⟨hadj, hw⟩ ↦ ⟨⟨w, hw⟩, induce_adj.mpr hadj, rfl⟩⟩
  rintro ⟨u, hu, rfl⟩
  exact ⟨induce_adj.mp hu, u.property⟩

/-- The set-level in-image `{x | ∃ y ∈ X, D.Adj x y}` of a vertex subset `X` in a digraph `D`. -/
def inImage (D : Digraph V) (X : Set V) : Set V := D.reverse.outImage X

/-- Definitional unfolding of `Digraph.inImage`. -/
lemma inImage_def (D : Digraph V) (X : Set V) : D.inImage X = D.reverse.outImage X := rfl

/-- Membership characterization for `Digraph.inImage`. -/
@[simp, grind =] theorem mem_inImage_iff {D : Digraph V} {X : Set V} {x : V} :
    x ∈ D.inImage X ↔ ∃ y ∈ X, D.Adj x y := .rfl

/-- The out-image in `D.reverse` equals the in-image in `D`. -/
@[simp] theorem outImage_reverse (D : Digraph V) (X : Set V) :
    D.reverse.outImage X = D.inImage X := rfl

/-- The in-image in `D.reverse` equals the out-image in `D`. -/
@[simp] theorem inImage_reverse (D : Digraph V) (X : Set V) :
    D.reverse.inImage X = D.outImage X := rfl

/-- The in-image of the empty set is empty. -/
@[simp] theorem inImage_empty (D : Digraph V) : D.inImage ∅ = ∅ := D.reverse.outImage_empty

/-- The in-image of a singleton `{v}` is the in-neighborhood `D.inNeighborSet v`. -/
@[simp] theorem inImage_singleton (D : Digraph V) (v : V) :
    D.inImage {v} = D.inNeighborSet v := D.reverse.outImage_singleton v

/-- `Digraph.inImage` distributes over binary unions. -/
@[simp] theorem inImage_union (D : Digraph V) (X Y : Set V) :
    D.inImage (X ∪ Y) = D.inImage X ∪ D.inImage Y := D.reverse.outImage_union X Y

/-- `Digraph.inImage` maps an intersection into the intersection of in-images. -/
theorem inImage_inter_subset (D : Digraph V) (X Y : Set V) :
    D.inImage (X ∩ Y) ⊆ D.inImage X ∩ D.inImage Y := D.reverse.outImage_inter_subset X Y

/-- Digraph isomorphisms intertwine `Digraph.inImage` with set image. -/
theorem Iso.inImage_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (X : Set V) :
    E.inImage (φ '' X) = φ '' D.inImage X := φ.reverse.outImage_image X

/-- The `n`-fold iterated out-image of a vertex subset `X` in a digraph `D`. -/
def iterOutImage (D : Digraph V) : ℕ → Set V → Set V
  | 0, X => X
  | n + 1, X => D.outImage (D.iterOutImage n X)

/-- `D.iterOutImage n X` equals the `n`-th iterate of `D.outImage` applied to `X`. -/
lemma iterOutImage_def (D : Digraph V) (n : ℕ) (X : Set V) :
    D.iterOutImage n X = D.outImage^[n] X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterOutImage, ih, Function.iterate_succ_apply']

/-- The `0`-step iterated out-image of `X` is `X`. -/
@[simp] theorem iterOutImage_zero (D : Digraph V) (X : Set V) : D.iterOutImage 0 X = X := rfl

/-- The `1`-step iterated out-image of `X` is `D.outImage X`. -/
@[simp] theorem iterOutImage_one (D : Digraph V) (X : Set V) :
    D.iterOutImage 1 X = D.outImage X := rfl

/-- Step recurrence for `Digraph.iterOutImage`. -/
@[simp] theorem iterOutImage_succ (D : Digraph V) (n : ℕ) (X : Set V) :
    D.iterOutImage (n + 1) X = D.outImage (D.iterOutImage n X) := rfl

/-- Digraph isomorphisms intertwine `Digraph.iterOutImage` with set image. -/
theorem Iso.iterOutImage_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (n : ℕ)
    (X : Set V) : E.iterOutImage n (φ '' X) = φ '' D.iterOutImage n X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterOutImage_succ, ih, φ.outImage_image, iterOutImage_succ]

/-- In an out-locally finite digraph, every iterated out-image of a finite set is finite. -/
theorem IsOutLocallyFinite.iterOutImage_finite {D : Digraph V} (h : D.IsOutLocallyFinite)
    (n : ℕ) {X : Set V} (hX : X.Finite) : (D.iterOutImage n X).Finite := by
  induction n with
  | zero => exact hX
  | succ n ih => exact h.outImage_finite ih

/-- The `n`-step iterated out-neighborhood of a vertex `v` in a digraph `D`. -/
def iterOutNeighborhood (D : Digraph V) (n : ℕ) (v : V) : Set V := D.iterOutImage n {v}

/-- Definitional unfolding of `Digraph.iterOutNeighborhood`. -/
lemma iterOutNeighborhood_def (D : Digraph V) (n : ℕ) (v : V) :
    D.iterOutNeighborhood n v = D.iterOutImage n {v} := rfl

/-- The `0`-step iterated out-neighborhood of `v` is `{v}`. -/
@[simp] theorem iterOutNeighborhood_zero (D : Digraph V) (v : V) :
    D.iterOutNeighborhood 0 v = {v} := rfl

/-- The `1`-step iterated out-neighborhood of `v` is `D.outNeighborSet v`. -/
theorem iterOutNeighborhood_one (D : Digraph V) (v : V) :
    D.iterOutNeighborhood 1 v = D.outNeighborSet v := by
  rw [iterOutNeighborhood_def, iterOutImage_one, outImage_singleton]

/-- Step recurrence for `Digraph.iterOutNeighborhood`. -/
@[simp] theorem iterOutNeighborhood_succ (D : Digraph V) (n : ℕ) (v : V) :
    D.iterOutNeighborhood (n + 1) v = D.outImage (D.iterOutNeighborhood n v) := rfl

/-- In an out-locally finite digraph, every iterated out-neighborhood of a vertex is finite. -/
theorem IsOutLocallyFinite.iterOutNeighborhood_finite {D : Digraph V} (h : D.IsOutLocallyFinite)
    (n : ℕ) (v : V) : (D.iterOutNeighborhood n v).Finite :=
  h.iterOutImage_finite n (Set.finite_singleton v)

/-- A digraph isomorphism maps `n`-step iterated out-neighborhoods to `n`-step iterated
out-neighborhoods. -/
theorem Iso.iterOutNeighborhood_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (n : ℕ)
    (v : V) : E.iterOutNeighborhood n (φ v) = φ '' D.iterOutNeighborhood n v := by
  rw [iterOutNeighborhood_def, iterOutNeighborhood_def, ← Set.image_singleton,
    φ.iterOutImage_image]

/-- The exterior boundary `D.outImage X \ X` of a vertex subset `X` in a digraph `D`. -/
def extBoundary (D : Digraph V) (X : Set V) : Set V := D.outImage X \ X

/-- Definitional unfolding of `Digraph.extBoundary`. -/
lemma extBoundary_def (D : Digraph V) (X : Set V) : D.extBoundary X = D.outImage X \ X := rfl

/-- Membership characterization for `Digraph.extBoundary`. -/
@[simp, grind =] theorem mem_extBoundary_iff {D : Digraph V} {X : Set V} {y : V} :
    y ∈ D.extBoundary X ↔ y ∈ D.outImage X ∧ y ∉ X := .rfl

/-- The exterior boundary of `X` is contained in its out-image. -/
theorem extBoundary_subset_outImage (D : Digraph V) (X : Set V) :
    D.extBoundary X ⊆ D.outImage X := Set.sdiff_subset

/-- Every vertex subset is disjoint from its exterior boundary. -/
theorem disjoint_self_extBoundary (D : Digraph V) (X : Set V) : Disjoint X (D.extBoundary X) :=
  disjoint_sdiff_self_right

/-- The exterior boundary of the empty set is empty. -/
@[simp] theorem extBoundary_empty (D : Digraph V) : D.extBoundary ∅ = ∅ := by
  simp [extBoundary_def]

/-- The exterior boundary of the full vertex set is empty. -/
@[simp] theorem extBoundary_univ (D : Digraph V) : D.extBoundary Set.univ = ∅ := by
  simp [extBoundary_def]

/-- Adjoining self-loops leaves every exterior boundary unchanged. -/
@[simp] theorem extBoundary_reflClosure (D : Digraph V) (X : Set V) :
    D.reflClosure.extBoundary X = D.extBoundary X := by
  rw [extBoundary_def, outImage_reflClosure, Set.union_sdiff_left, extBoundary_def]

/-- In a reflexive digraph, `X ∪ D.extBoundary X` recovers `D.outImage X`. -/
theorem IsReflexive.self_union_extBoundary {D : Digraph V} (h : D.IsReflexive) (X : Set V) :
    X ∪ D.extBoundary X = D.outImage X := by
  rw [extBoundary_def, Set.union_sdiff_cancel (h.subset_outImage X)]

/-- Digraph isomorphisms intertwine `Digraph.extBoundary` with set image. -/
theorem Iso.extBoundary_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (X : Set V) :
    E.extBoundary (φ '' X) = φ '' D.extBoundary X := by
  rw [extBoundary_def, φ.outImage_image, ← Set.image_sdiff φ.injective, extBoundary_def]

/-- In an out-locally finite digraph, every finite set has a finite exterior boundary. -/
theorem IsOutLocallyFinite.extBoundary_finite_of_finite {D : Digraph V} (h : D.IsOutLocallyFinite)
    {X : Set V} (hX : X.Finite) : (D.extBoundary X).Finite :=
  (h.outImage_finite hX).subset (D.extBoundary_subset_outImage X)

/-- Any set with finite complement has a finite exterior boundary. -/
theorem extBoundary_finite_of_compl_finite (D : Digraph V) {X : Set V} (hXc : Xᶜ.Finite) :
    (D.extBoundary X).Finite := hXc.subset fun _ hy ↦ hy.2

/-- The exterior complement `(D.outImage X)ᶜ` of a vertex subset `X` in a digraph `D`. -/
def extCompl (D : Digraph V) (X : Set V) : Set V := (D.outImage X)ᶜ

/-- Definitional unfolding of `Digraph.extCompl`. -/
lemma extCompl_def (D : Digraph V) (X : Set V) : D.extCompl X = (D.outImage X)ᶜ := rfl

/-- Membership characterization for `Digraph.extCompl`. -/
@[simp, grind =] theorem mem_extCompl_iff {D : Digraph V} {X : Set V} {y : V} :
    y ∈ D.extCompl X ↔ y ∉ D.outImage X := .rfl

/-- The out-image and exterior complement of `X` are disjoint. -/
theorem disjoint_outImage_extCompl (D : Digraph V) (X : Set V) :
    Disjoint (D.outImage X) (D.extCompl X) := disjoint_compl_right

/-- The exterior complement and exterior boundary of `X` are disjoint. -/
theorem disjoint_extCompl_extBoundary (D : Digraph V) (X : Set V) :
    Disjoint (D.extCompl X) (D.extBoundary X) :=
  (D.disjoint_outImage_extCompl X).symm.mono_right (D.extBoundary_subset_outImage X)

/-- No vertex of `X` has an outgoing arc into `D.extCompl X`, i.e., `D.inImage (D.extCompl X)` is
disjoint from `X`. -/
theorem disjoint_inImage_extCompl (D : Digraph V) (X : Set V) :
    Disjoint (D.inImage (D.extCompl X)) X :=
  Set.disjoint_left.mpr fun x ⟨_, hy, hxy⟩ hx ↦ hy ⟨x, hx, hxy⟩

/-- In a reflexive digraph, the exterior complement of `X` is contained in `Xᶜ`. -/
theorem IsReflexive.extCompl_subset_compl {D : Digraph V} (h : D.IsReflexive) (X : Set V) :
    D.extCompl X ⊆ Xᶜ := Set.compl_subset_compl.mpr (h.subset_outImage X)

/-- In a reflexive digraph, every vertex subset is disjoint from its exterior complement. -/
theorem IsReflexive.disjoint_extCompl {D : Digraph V} (h : D.IsReflexive) (X : Set V) :
    Disjoint X (D.extCompl X) := disjoint_compl_right.mono_right (h.extCompl_subset_compl X)

/-- Digraph isomorphisms intertwine `Digraph.extCompl` with set image. -/
theorem Iso.extCompl_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (X : Set V) :
    E.extCompl (φ '' X) = φ '' D.extCompl X := by
  rw [extCompl_def, φ.outImage_image, ← Set.image_compl_eq φ.bijective, extCompl_def]

/-- For every subset `F`, the vertex set is covered by `F`, `D.extCompl F`, and `D.extBoundary F`.
-/
theorem union_extCompl_union_extBoundary (D : Digraph V) (F : Set V) :
    F ∪ D.extCompl F ∪ D.extBoundary F = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_extCompl_iff, mem_extBoundary_iff, Set.mem_univ, iff_true]
  tauto

/-- A subset `F` is disjoint from its exterior complement if and only if `F ⊆ D.outImage F`. -/
theorem disjoint_extCompl_iff (D : Digraph V) (F : Set V) :
    Disjoint F (D.extCompl F) ↔ F ⊆ D.outImage F := by
  rw [extCompl_def, Set.disjoint_compl_right_iff_subset]

/-- Every vertex subset is disjoint from its exterior complement if and only if `D` is reflexive.
-/
theorem forall_disjoint_extCompl_iff_isReflexive (D : Digraph V) :
    (∀ F : Set V, Disjoint F (D.extCompl F)) ↔ D.IsReflexive := by
  refine ⟨fun h v ↦ ?_, fun h F ↦ h.disjoint_extCompl F⟩
  have hsub : ({v} : Set V) ⊆ D.outImage {v} := (D.disjoint_extCompl_iff {v}).mp (h {v})
  simpa using hsub (Set.mem_singleton v)

/-- The exterior boundary of `D.extCompl F` in the converse digraph `D.reverse` is disjoint from
`F`. -/
theorem disjoint_extBoundary_reverse_extCompl (D : Digraph V) (F : Set V) :
    Disjoint (D.reverse.extBoundary (D.extCompl F)) F :=
  (D.disjoint_inImage_extCompl F).mono_left
    (D.reverse.extBoundary_subset_outImage (D.extCompl F))

/-- Converse boundary duality: the exterior boundary of `D.extCompl F` in `D.reverse` is contained
in `D.extBoundary F`. -/
theorem extBoundary_reverse_extCompl_subset (D : Digraph V) (F : Set V) :
    D.reverse.extBoundary (D.extCompl F) ⊆ D.extBoundary F := by
  intro x hx
  have hxF : x ∉ F := Set.disjoint_left.mp (D.disjoint_extBoundary_reverse_extCompl F) hx
  have hxOut : x ∈ D.outImage F := by
    by_contra hnot
    exact hx.2 hnot
  exact ⟨hxOut, hxF⟩

/-- The exterior boundary of a union is contained in the union of exterior boundaries. -/
theorem extBoundary_union_subset (D : Digraph V) (X Y : Set V) :
    D.extBoundary (X ∪ Y) ⊆ D.extBoundary X ∪ D.extBoundary Y := by
  rintro z ⟨hzOut, hzNot⟩
  rw [outImage_union] at hzOut
  rcases hzOut with hzX | hzY
  · exact .inl ⟨hzX, fun h ↦ hzNot (.inl h)⟩
  · exact .inr ⟨hzY, fun h ↦ hzNot (.inr h)⟩

/-- The exterior boundary of an intersection is contained in the union of exterior boundaries. -/
theorem extBoundary_inter_subset (D : Digraph V) (X Y : Set V) :
    D.extBoundary (X ∩ Y) ⊆ D.extBoundary X ∪ D.extBoundary Y := by
  rintro z ⟨hzOut, hzNot⟩
  have ⟨hzX, hzY⟩ := D.outImage_inter_subset X Y hzOut
  by_cases hX : z ∈ X
  · exact .inr ⟨hzY, fun hY ↦ hzNot ⟨hX, hY⟩⟩
  · exact .inl ⟨hzX, hX⟩

/-- Vertices in both `D.extBoundary (X ∪ Y)` and `D.extBoundary (X ∩ Y)` lie in both
`D.extBoundary X` and `D.extBoundary Y`. -/
theorem extBoundary_union_inter_inter_subset (D : Digraph V) (X Y : Set V) :
    D.extBoundary (X ∪ Y) ∩ D.extBoundary (X ∩ Y) ⊆ D.extBoundary X ∩ D.extBoundary Y := by
  rintro z ⟨⟨_, hzNotUnion⟩, ⟨hzOutInter, _⟩⟩
  have ⟨hzX, hzY⟩ := D.outImage_inter_subset X Y hzOutInter
  exact ⟨⟨hzX, fun h ↦ hzNotUnion (.inl h)⟩, ⟨hzY, fun h ↦ hzNotUnion (.inr h)⟩⟩

/-- Submodularity of the exterior boundary for sets with finite exterior boundaries. -/
theorem ncard_extBoundary_union_add_inter_le (D : Digraph V) {X Y : Set V}
    (hX : (D.extBoundary X).Finite) (hY : (D.extBoundary Y).Finite) :
    (D.extBoundary (X ∪ Y)).ncard + (D.extBoundary (X ∩ Y)).ncard ≤
      (D.extBoundary X).ncard + (D.extBoundary Y).ncard := by
  have hU : (D.extBoundary (X ∪ Y)).Finite :=
    (hX.union hY).subset (D.extBoundary_union_subset X Y)
  have hI : (D.extBoundary (X ∩ Y)).Finite :=
    (hX.union hY).subset (D.extBoundary_inter_subset X Y)
  rw [← Set.ncard_union_add_ncard_inter _ _ hU hI,
    ← Set.ncard_union_add_ncard_inter _ _ hX hY]
  exact Nat.add_le_add
    (Set.ncard_le_ncard
      (Set.union_subset (D.extBoundary_union_subset X Y) (D.extBoundary_inter_subset X Y))
      (hX.union hY))
    (Set.ncard_le_ncard (D.extBoundary_union_inter_inter_subset X Y) (hX.inter_of_left _))

/-- Unconditional submodularity of the exterior boundary in `ℕ∞`. -/
theorem encard_extBoundary_union_add_inter_le (D : Digraph V) (X Y : Set V) :
    (D.extBoundary (X ∪ Y)).encard + (D.extBoundary (X ∩ Y)).encard ≤
      (D.extBoundary X).encard + (D.extBoundary Y).encard := by
  rw [← Set.encard_union_add_encard_inter (D.extBoundary (X ∪ Y)),
    ← Set.encard_union_add_encard_inter (D.extBoundary X)]
  exact add_le_add
    (Set.encard_le_encard
      (Set.union_subset (D.extBoundary_union_subset X Y) (D.extBoundary_inter_subset X Y)))
    (Set.encard_le_encard (D.extBoundary_union_inter_inter_subset X Y))

/-- Submodularity of the out-image cardinality for finite sets in an out-locally finite digraph. -/
theorem IsOutLocallyFinite.ncard_outImage_union_add_inter_le {D : Digraph V}
    (h : D.IsOutLocallyFinite) {X Y : Set V} (hX : X.Finite) (hY : Y.Finite) :
    (D.outImage (X ∪ Y)).ncard + (D.outImage (X ∩ Y)).ncard ≤
      (D.outImage X).ncard + (D.outImage Y).ncard := by
  have hOX : (D.outImage X).Finite := h.outImage_finite hX
  have hOY : (D.outImage Y).Finite := h.outImage_finite hY
  rw [outImage_union, ← Set.ncard_union_add_ncard_inter _ _ hOX hOY]
  exact Nat.add_le_add_left
    (Set.ncard_le_ncard (D.outImage_inter_subset X Y) (hOX.inter_of_left _)) _

/-- In an out-locally finite reflexive digraph, the out-image cardinality of a finite set splits as
its size plus the size of its exterior boundary. -/
theorem IsOutLocallyFinite.ncard_outImage_eq_add_ncard_extBoundary {D : Digraph V}
    (hOut : D.IsOutLocallyFinite) (hRefl : D.IsReflexive) {X : Set V} (hX : X.Finite) :
    (D.outImage X).ncard = X.ncard + (D.extBoundary X).ncard := by
  rw [← hRefl.self_union_extBoundary X,
    Set.ncard_union_eq (D.disjoint_self_extBoundary X) hX (hOut.extBoundary_finite_of_finite hX)]

/-- Submodularity of the exterior boundary for finite sets in an out-locally finite digraph. -/
theorem IsOutLocallyFinite.ncard_extBoundary_union_add_inter_le {D : Digraph V}
    (h : D.IsOutLocallyFinite) {X Y : Set V} (hX : X.Finite) (hY : Y.Finite) :
    (D.extBoundary (X ∪ Y)).ncard + (D.extBoundary (X ∩ Y)).ncard ≤
      (D.extBoundary X).ncard + (D.extBoundary Y).ncard :=
  D.ncard_extBoundary_union_add_inter_le
    (h.extBoundary_finite_of_finite hX) (h.extBoundary_finite_of_finite hY)

end ExteriorBoundary

end Digraph
