module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Digraph Copies, Disjoint Constructions, Local Arc Edits, and Deletion-Homogeneity

Subgraph-copy containment, disjoint constructions, single-arc edits, isolated/compatible-arc
predicates, and deletion-homogeneity under lexicographic products for directed graphs (`Digraph V`)
on arbitrary and finite vertex types, building on `PaperLib.Combinatorics.Digraph.{Basic,
Acyclic, Tournament, Boundary, RobustExpander}` and `Mathlib.Combinatorics.SimpleGraph.Copy`.

## Main declarations

- `Digraph.Copy`, `Digraph.ContainsCopy`, `Digraph.IsFree`,
  `Digraph.containsCopy_of_isAcyclic_ofLinearOrder`,
  `Digraph.containsCopy_of_isAcyclic_of_isTournament_of_isTrans`,
  `Digraph.Copy.map_adj_iff_of_isTournament`, `Digraph.Copy.isoInduceRangeOfIsTournament`
- `Digraph.sum`, `Digraph.disjointCopies`, `Digraph.singleArc`, `Digraph.addIsoVertex`,
  `Digraph.containsCopy_addIsoVertex_iff`, `Digraph.addIsoEdge`, `Digraph.insertArc`,
  `Digraph.eraseArc`
- `Digraph.IsIsolatedVertex`, `Digraph.nonIsolatedSet`, `Digraph.nonIsolatedCount`,
  `Digraph.nonIsolatedCount_le_two_mul_arcCount`, `Digraph.IsIsolatedArc`,
  `Digraph.HasIsolatedArc`, `Digraph.IsOriented.iso_addIsoEdge_of_isIsolatedArc`,
  `Digraph.HasCompatibleNeighborhood`, `Digraph.IsOriented.not_hasCompatibleNeighborhood_iff`
- `Digraph.IsDeletionHomogeneous`, `Digraph.IsVertexTransitive.isDeletionHomogeneous`,
  `Digraph.isDeletionHomogeneous_ofLinearOrder`, `Digraph.lexProd`,
  `Digraph.IsVertexTransitive.isDeletionHomogeneous_lexProd`

## References

* Diego Bravo, Florencia Cubría, Marcelo Fiori, Vilmar Trevisan, *Characterization of digraphs
  with three complementarity eigenvalues*, arXiv:2112.04097 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section Copy
variable {U V W : Type*}

/-- A copy of a digraph `G` inside a digraph `H` is an injective digraph homomorphism `G.Hom H`. -/
structure Copy (G : Digraph U) (H : Digraph V) where
  /-- The underlying digraph homomorphism of a copy. -/
  toHom : G.Hom H
  /-- Injectivity of the underlying vertex map. -/
  injective' : Injective toHom

namespace Copy

/-- Coercion of a digraph copy to a function on vertices via `FunLike`. -/
@[macro_inline]
instance instFunLikeCopy {G : Digraph U} {H : Digraph V} : FunLike (Copy G H) U V where
  coe f := DFunLike.coe f.toHom
  coe_injective f g h := by obtain ⟨⟨_, _⟩, _⟩ := f; obtain ⟨⟨_, _⟩, _⟩ := g; congr!

/-- A digraph copy is injective on vertices. -/
theorem injective {G : Digraph U} {H : Digraph V} (f : G.Copy H) : Injective f := f.injective'

/-- Two digraph copies are equal if and only if they agree on every vertex. -/
@[ext] theorem ext {G : Digraph U} {H : Digraph V} {f g : G.Copy H} (h : ∀ u, f u = g u) :
    f = g := DFunLike.ext _ _ h

@[simp] theorem coe_toHom {G : Digraph U} {H : Digraph V} (f : G.Copy H) : ⇑f.toHom = f := rfl

@[simp] theorem coe_mk {G : Digraph U} {H : Digraph V} (f : G.Hom H) (hf : Injective f) :
    ⇑(Copy.mk f hf) = f := rfl

/-- A digraph copy preserves directed adjacency. -/
theorem map_adj {G : Digraph U} {H : Digraph V} (f : G.Copy H) {u v : U} (h : G.Adj u v) :
    H.Adj (f u) (f v) := f.toHom.map_rel h

/-- The identity copy of a digraph into itself. -/
def id (G : Digraph U) : G.Copy G where
  toHom := RelHom.id G.Adj; injective' := Function.injective_id

@[simp] theorem id_apply (G : Digraph U) (u : U) : id G u = u := rfl

/-- Composition of digraph copies. -/
def comp {G : Digraph U} {H : Digraph V} {K : Digraph W} (g : H.Copy K) (f : G.Copy H) :
    G.Copy K where
  toHom := g.toHom.comp f.toHom; injective' := g.injective.comp f.injective

@[simp] theorem comp_apply {G : Digraph U} {H : Digraph V} {K : Digraph W}
    (g : H.Copy K) (f : G.Copy H) (u : U) : g.comp f u = g (f u) := rfl

/-- A spanning subdigraph inclusion `G₁ ≤ G₂` induces a canonical copy. -/
def ofLE {G₁ G₂ : Digraph U} (h : G₁ ≤ G₂) : G₁.Copy G₂ where
  toHom := ⟨_root_.id, fun huv ↦ h huv⟩; injective' := Function.injective_id

@[simp] theorem ofLE_apply {G₁ G₂ : Digraph U} (h : G₁ ≤ G₂) (u : U) : ofLE h u = u := rfl

/-- Every digraph embedding `G.Embedding H` restricts to a digraph copy `G.Copy H`. -/
def ofEmbedding {G : Digraph U} {H : Digraph V} (e : G.Embedding H) : G.Copy H where
  toHom := e.toRelHom; injective' := e.injective

@[simp] theorem ofEmbedding_apply {G : Digraph U} {H : Digraph V} (e : G.Embedding H) (u : U) :
    ofEmbedding e u = e u := rfl

/-- Every digraph isomorphism `G.Iso H` restricts to a digraph copy `G.Copy H`. -/
def ofIso {G : Digraph U} {H : Digraph V} (e : G.Iso H) : G.Copy H := ofEmbedding e.toRelEmbedding

@[simp] theorem ofIso_apply {G : Digraph U} {H : Digraph V} (e : G.Iso H) (u : U) :
    ofIso e u = e u := rfl

/-- Reversing all arcs turns a copy `G.Copy H` into a copy `G.reverse.Copy H.reverse`. -/
def reverse {G : Digraph U} {H : Digraph V} (f : G.Copy H) : G.reverse.Copy H.reverse where
  toHom := ⟨f, fun huv ↦ f.map_adj huv⟩; injective' := f.injective

@[simp] theorem reverse_apply {G : Digraph U} {H : Digraph V} (f : G.Copy H) (u : U) :
    f.reverse u = f u := rfl

/-- Forgetting arc directions maps a digraph copy `G.Copy H` to a simple-graph copy
`G.toSimpleGraphInclusive.Copy H.toSimpleGraphInclusive`. -/
def toSimpleGraphInclusive {G : Digraph U} {H : Digraph V} (f : G.Copy H) :
    SimpleGraph.Copy G.toSimpleGraphInclusive H.toSimpleGraphInclusive where
  toHom := ⟨f, fun huv ↦ by
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv ⊢
    exact ⟨f.injective.ne huv.1, huv.2.imp f.map_adj f.map_adj⟩⟩
  injective' := f.injective

@[simp] theorem toSimpleGraphInclusive_apply {G : Digraph U} {H : Digraph V} (f : G.Copy H)
    (u : U) : f.toSimpleGraphInclusive u = f u := rfl

/-- The canonical copy of an induced subdigraph `G.induce S` inside `G`. -/
def induce (G : Digraph U) (S : Set U) : (G.induce S).Copy G where
  toHom := ⟨Subtype.val, fun huv ↦ induce_adj.mp huv⟩; injective' := Subtype.val_injective

@[simp] theorem induce_apply (G : Digraph U) (S : Set U) (x : S) : induce G S x = x.val := rfl

/-- A digraph copy cannot decrease vertex outdegrees. -/
theorem outDegree_le [Fintype U] [Fintype V] {G : Digraph U} {H : Digraph V}
    (f : G.Copy H) (u : U) : G.outDegree u ≤ H.outDegree (f u) := by
  rw [outDegree_def, outDegree_def, ← Set.ncard_image_of_injective _ f.injective]
  exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact f.map_adj hw) (Set.toFinite _)

/-- A digraph copy cannot decrease vertex indegrees. -/
theorem inDegree_le [Fintype U] [Fintype V] {G : Digraph U} {H : Digraph V}
    (f : G.Copy H) (u : U) : G.inDegree u ≤ H.inDegree (f u) := by
  simpa [outDegree_reverse] using f.reverse.outDegree_le u

/-- A digraph copy cannot decrease vertex total degrees. -/
theorem totalDegree_le [Fintype U] [Fintype V] {G : Digraph U} {H : Digraph V}
    (f : G.Copy H) (u : U) : G.totalDegree u ≤ H.totalDegree (f u) := by
  rw [totalDegree_def, totalDegree_def]; exact Nat.add_le_add (f.outDegree_le u) (f.inDegree_le u)

/-- A digraph copy cannot decrease total arc count. -/
theorem arcCount_le [Fintype U] [Fintype V] {G : Digraph U} {H : Digraph V}
    (f : G.Copy H) : G.arcCount ≤ H.arcCount := by
  rw [arcCount_def, arcCount_def,
    ← Set.ncard_image_of_injective _ (f.injective.prodMap f.injective)]
  exact Set.ncard_le_ncard (by rintro _ ⟨⟨u, v⟩, huv, rfl⟩; exact f.map_adj huv) (Set.toFinite _)

/-- A digraph copy implies `Fintype.card U ≤ Fintype.card V`. -/
theorem card_le [Fintype U] [Fintype V] {G : Digraph U} {H : Digraph V} (f : G.Copy H) :
    Fintype.card U ≤ Fintype.card V := Fintype.card_le_of_injective f f.injective

/-- Any copy of a tournament `G` into an oriented digraph `H` is automatically an induced
embedding: `H.Adj (f u) (f v) ↔ G.Adj u v`. -/
theorem map_adj_iff_of_isTournament {G : Digraph U} {H : Digraph V} (f : G.Copy H)
    (hG : G.IsTournament) (hH : H.IsOriented) (u v : U) : H.Adj (f u) (f v) ↔ G.Adj u v := by
  refine ⟨fun huv ↦ ?_, f.map_adj⟩
  have hne : u ≠ v := fun heq ↦ hH.isLoopless.not_adj_self (f u) (heq ▸ huv)
  exact (hG.adj_or_adj hne).resolve_right fun hgvu ↦ hH.not_adj_symm huv (f.map_adj hgvu)

/-- Any copy of a tournament `G` into an oriented digraph `H` induces a digraph isomorphism
`G.Iso (H.induce (Set.range f))`. -/
noncomputable def isoInduceRangeOfIsTournament {G : Digraph U} {H : Digraph V} (f : G.Copy H)
    (hG : G.IsTournament) (hH : H.IsOriented) : G.Iso (H.induce (Set.range f)) where
  toEquiv := Equiv.ofInjective f f.injective
  map_rel_iff' := by intro u v; simpa [induce_adj] using f.map_adj_iff_of_isTournament hG hH u v

@[simp] theorem isoInduceRangeOfIsTournament_apply_coe {G : Digraph U} {H : Digraph V}
    (f : G.Copy H) (hG : G.IsTournament) (hH : H.IsOriented) (u : U) :
    ((f.isoInduceRangeOfIsTournament hG hH u : Set.range f) : V) = f u := rfl

end Copy

/-- `G.ContainsCopy H` holds when `H` contains a copy of `G`, i.e., `Nonempty (G.Copy H)`. -/
def ContainsCopy (G : Digraph U) (H : Digraph V) : Prop := Nonempty (G.Copy H)

/-- Definitional unfolding of `Digraph.ContainsCopy`. -/
lemma containsCopy_def (G : Digraph U) (H : Digraph V) :
    G.ContainsCopy H = Nonempty (G.Copy H) := rfl

@[grind =] theorem containsCopy_iff {G : Digraph U} {H : Digraph V} :
    G.ContainsCopy H ↔ Nonempty (G.Copy H) := .rfl

/-- Every digraph contains a copy of itself. -/
theorem ContainsCopy.refl (G : Digraph U) : G.ContainsCopy G := ⟨Copy.id G⟩

/-- Spanning subdigraph inclusion yields a copy. -/
theorem ContainsCopy.of_le {G₁ G₂ : Digraph U} (h : G₁ ≤ G₂) : G₁.ContainsCopy G₂ := ⟨Copy.ofLE h⟩

/-- Containment of digraph copies is transitive. -/
theorem ContainsCopy.trans {G : Digraph U} {H : Digraph V} {K : Digraph W}
    (hGH : G.ContainsCopy H) (hHK : H.ContainsCopy K) : G.ContainsCopy K :=
  hGH.elim fun f ↦ hHK.elim fun g ↦ ⟨g.comp f⟩

/-- Isomorphic pattern digraphs are contained in the same host digraphs. -/
theorem Iso.containsCopy_iff_left {G₁ : Digraph U} {G₂ : Digraph V} {H : Digraph W}
    (φ : G₁.Iso G₂) : G₁.ContainsCopy H ↔ G₂.ContainsCopy H :=
  ⟨fun ⟨f⟩ ↦ ⟨f.comp (Copy.ofIso φ.symm)⟩, fun ⟨f⟩ ↦ ⟨f.comp (Copy.ofIso φ)⟩⟩

/-- Isomorphic host digraphs contain the same pattern digraphs. -/
theorem Iso.containsCopy_iff_right {G : Digraph U} {H₁ : Digraph V} {H₂ : Digraph W}
    (φ : H₁.Iso H₂) : G.ContainsCopy H₁ ↔ G.ContainsCopy H₂ :=
  ⟨fun ⟨f⟩ ↦ ⟨(Copy.ofIso φ).comp f⟩, fun ⟨f⟩ ↦ ⟨(Copy.ofIso φ.symm).comp f⟩⟩

/-- Reversing both digraphs preserves and reflects copy containment. -/
@[simp] theorem containsCopy_reverse_iff {G : Digraph U} {H : Digraph V} :
    G.reverse.ContainsCopy H.reverse ↔ G.ContainsCopy H :=
  ⟨fun ⟨f⟩ ↦ ⟨f.reverse⟩, fun ⟨f⟩ ↦ ⟨f.reverse⟩⟩

/-- `G.IsFree H` holds when `H` contains no copy of `G`, i.e., `¬ G.ContainsCopy H`. -/
def IsFree (G : Digraph U) (H : Digraph V) : Prop := ¬ G.ContainsCopy H

/-- Definitional unfolding of `Digraph.IsFree`. -/
lemma isFree_def (G : Digraph U) (H : Digraph V) : G.IsFree H = ¬ G.ContainsCopy H := rfl

@[grind =] theorem isFree_iff {G : Digraph U} {H : Digraph V} :
    G.IsFree H ↔ ¬ G.ContainsCopy H := .rfl

/-- `G`-freeness is antitone in the host digraph with respect to copy containment. -/
theorem IsFree.anti {G : Digraph U} {H₁ : Digraph V} {H₂ : Digraph W}
    (h : G.IsFree H₂) (hsub : H₁.ContainsCopy H₂) : G.IsFree H₁ := fun hGH₁ ↦ h (hGH₁.trans hsub)

/-- Every finite acyclic digraph `G` on `U` embeds as a copy into the transitive tournament
`ofLinearOrder l` on any finite type `V` with `Fintype.card U ≤ Fintype.card V`. -/
theorem containsCopy_of_isAcyclic_ofLinearOrder [Fintype U] [Fintype V] {G : Digraph U}
    (hG : G.IsAcyclic) (l : LinearOrder V) (hcard : Fintype.card U ≤ Fintype.card V) :
    G.ContainsCopy (ofLinearOrder l) := by
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hG
  let eV : Fin (Fintype.card V) ≃o V := @Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl
  let emb : U ↪ V :=
    (σ.toEmbedding.trans (Fin.castLEOrderEmb hcard).toEmbedding).trans eV.toEquiv.toEmbedding
  refine ⟨⟨⟨emb, fun {u v} huv ↦ ?_⟩, emb.injective⟩⟩
  rw [ofLinearOrder_adj]
  have hlt : (Fin.castLE hcard (σ u) : Fin (Fintype.card V)) < Fin.castLE hcard (σ v) :=
    Fin.lt_def.mpr (hσ huv)
  exact @lt_of_le_of_ne V l.toPartialOrder _ _
    (eV.map_rel_iff.mpr (le_of_lt hlt)) (eV.injective.ne (ne_of_lt hlt))

/-- Every finite acyclic digraph `G` on `U` embeds as a copy into any finite transitive tournament
`T` on `V` with `Fintype.card U ≤ Fintype.card V`. -/
theorem containsCopy_of_isAcyclic_of_isTournament_of_isTrans [Fintype U] [Fintype V]
    {G : Digraph U} {T : Digraph V} (hG : G.IsAcyclic) (hT : T.IsTournament)
    (htrans : IsTrans V T.Adj) (hcard : Fintype.card U ≤ Fintype.card V) :
    G.ContainsCopy T := by
  have hEq : ofLinearOrder (hT.toLinearOrder htrans) = T := by ext u v; simp [ofLinearOrder_adj]
  simpa [hEq] using containsCopy_of_isAcyclic_ofLinearOrder hG (hT.toLinearOrder htrans) hcard

end Copy

section Constructions
variable {U V W ι : Type*}

/-- Disjoint union `G₁.sum G₂` of two digraphs on `U ⊕ W`, with no arcs between summands. -/
def sum (G₁ : Digraph U) (G₂ : Digraph W) : Digraph (U ⊕ W) where
  Adj x y := match x, y with
    | .inl u₁, .inl u₂ => G₁.Adj u₁ u₂ | .inr w₁, .inr w₂ => G₂.Adj w₁ w₂ | _, _ => False

/-- Definitional unfolding of `Digraph.sum`. -/
lemma sum_def (G₁ : Digraph U) (G₂ : Digraph W) :
    G₁.sum G₂ = ⟨fun x y ↦ match x, y with
      | .inl u₁, .inl u₂ => G₁.Adj u₁ u₂ | .inr w₁, .inr w₂ => G₂.Adj w₁ w₂ | _, _ => False⟩ := rfl

@[simp, grind =] theorem sum_adj_inl_inl (G₁ : Digraph U) (G₂ : Digraph W) (u₁ u₂ : U) :
    (G₁.sum G₂).Adj (.inl u₁) (.inl u₂) ↔ G₁.Adj u₁ u₂ := .rfl

@[simp, grind =] theorem sum_adj_inr_inr (G₁ : Digraph U) (G₂ : Digraph W) (w₁ w₂ : W) :
    (G₁.sum G₂).Adj (.inr w₁) (.inr w₂) ↔ G₂.Adj w₁ w₂ := .rfl

@[simp] theorem sum_adj_inl_inr (G₁ : Digraph U) (G₂ : Digraph W) (u : U) (w : W) :
    ¬ (G₁.sum G₂).Adj (.inl u) (.inr w) := id

@[simp] theorem sum_adj_inr_inl (G₁ : Digraph U) (G₂ : Digraph W) (w : W) (u : U) :
    ¬ (G₁.sum G₂).Adj (.inr w) (.inl u) := id

/-- A disjoint union `G₁.sum G₂` is oriented if and only if both summands are oriented. -/
theorem isOriented_sum_iff {G₁ : Digraph U} {G₂ : Digraph W} :
    (G₁.sum G₂).IsOriented ↔ G₁.IsOriented ∧ G₂.IsOriented := by
  refine ⟨fun h ↦ ⟨fun u₁ u₂ huv hvu ↦ h (u := .inl u₁) (v := .inl u₂) huv hvu,
    fun w₁ w₂ huv hvu ↦ h (u := .inr w₁) (v := .inr w₂) huv hvu⟩, fun ⟨h₁, h₂⟩ x y hxy hyx ↦ ?_⟩
  cases x <;> cases y; exacts [h₁ hxy hyx, hxy, hxy, h₂ hxy hyx]

private theorem transGen_sum_inl_iff {G₁ : Digraph U} {G₂ : Digraph W} {u : U} {x : U ⊕ W} :
    TransGen (G₁.sum G₂).Adj (.inl u) x ↔ ∃ u', x = .inl u' ∧ TransGen G₁.Adj u u' := by
  constructor
  · intro h; induction h with
    | @single y hy => cases y with | inl u' => exact ⟨u', rfl, .single hy⟩ | inr _ => exact hy.elim
    | @tail y z _ hyz ih =>
      rcases ih with ⟨u', rfl, hu'⟩
      cases z with | inl u'' => exact ⟨u'', rfl, hu'.tail hyz⟩ | inr _ => exact hyz.elim
  · rintro ⟨_, rfl, h⟩; induction h with
    | single huv => exact .single huv | tail _ hxy ih => exact ih.tail hxy

private theorem transGen_sum_inr_iff {G₁ : Digraph U} {G₂ : Digraph W} {w : W} {x : U ⊕ W} :
    TransGen (G₁.sum G₂).Adj (.inr w) x ↔ ∃ w', x = .inr w' ∧ TransGen G₂.Adj w w' := by
  constructor
  · intro h; induction h with
    | @single y hy => cases y with | inl _ => exact hy.elim | inr w' => exact ⟨w', rfl, .single hy⟩
    | @tail y z _ hyz ih =>
      rcases ih with ⟨w', rfl, hw'⟩
      cases z with | inl _ => exact hyz.elim | inr w'' => exact ⟨w'', rfl, hw'.tail hyz⟩
  · rintro ⟨_, rfl, h⟩; induction h with
    | single hww => exact .single hww | tail _ hxy ih => exact ih.tail hxy

/-- A disjoint union `G₁.sum G₂` is acyclic if and only if both summands are acyclic. -/
theorem isAcyclic_sum_iff {G₁ : Digraph U} {G₂ : Digraph W} :
    (G₁.sum G₂).IsAcyclic ↔ G₁.IsAcyclic ∧ G₂.IsAcyclic := by
  refine ⟨fun h ↦ ⟨fun u hu ↦ h (.inl u) (transGen_sum_inl_iff.mpr ⟨u, rfl, hu⟩),
    fun w hw ↦ h (.inr w) (transGen_sum_inr_iff.mpr ⟨w, rfl, hw⟩)⟩, fun ⟨h₁, h₂⟩ x hx ↦ ?_⟩
  cases x with
  | inl u => rcases transGen_sum_inl_iff.mp hx with ⟨_, heq, hu⟩; exact h₁ u (Sum.inl.inj heq ▸ hu)
  | inr w => rcases transGen_sum_inr_iff.mp hx with ⟨_, heq, hw⟩; exact h₂ w (Sum.inr.inj heq ▸ hw)

@[simp] theorem outDegree_sum_inl [Fintype U] [Fintype W] (G₁ : Digraph U) (G₂ : Digraph W)
    (u : U) : (G₁.sum G₂).outDegree (.inl u) = G₁.outDegree u := by
  rw [outDegree_def, outDegree_def,
    ← Set.ncard_image_of_injective (G₁.outNeighborSet u) (Sum.inl_injective (β := W))]
  congr 1; ext x; cases x <;> simp

@[simp] theorem outDegree_sum_inr [Fintype U] [Fintype W] (G₁ : Digraph U) (G₂ : Digraph W)
    (w : W) : (G₁.sum G₂).outDegree (.inr w) = G₂.outDegree w := by
  rw [outDegree_def, outDegree_def,
    ← Set.ncard_image_of_injective (G₂.outNeighborSet w) (Sum.inr_injective (α := U))]
  congr 1; ext x; cases x <;> simp

@[simp] theorem inDegree_sum_inl [Fintype U] [Fintype W] (G₁ : Digraph U) (G₂ : Digraph W)
    (u : U) : (G₁.sum G₂).inDegree (.inl u) = G₁.inDegree u := by
  rw [inDegree_def, inDegree_def,
    ← Set.ncard_image_of_injective (G₁.inNeighborSet u) (Sum.inl_injective (β := W))]
  congr 1; ext x; cases x <;> simp

@[simp] theorem inDegree_sum_inr [Fintype U] [Fintype W] (G₁ : Digraph U) (G₂ : Digraph W)
    (w : W) : (G₁.sum G₂).inDegree (.inr w) = G₂.inDegree w := by
  rw [inDegree_def, inDegree_def,
    ← Set.ncard_image_of_injective (G₂.inNeighborSet w) (Sum.inr_injective (α := U))]
  congr 1; ext x; cases x <;> simp

@[simp] theorem totalDegree_sum_inl [Fintype U] [Fintype W] (G₁ : Digraph U) (G₂ : Digraph W)
    (u : U) : (G₁.sum G₂).totalDegree (.inl u) = G₁.totalDegree u := by
  rw [totalDegree_def, totalDegree_def, outDegree_sum_inl, inDegree_sum_inl]

@[simp] theorem totalDegree_sum_inr [Fintype U] [Fintype W] (G₁ : Digraph U) (G₂ : Digraph W)
    (w : W) : (G₁.sum G₂).totalDegree (.inr w) = G₂.totalDegree w := by
  rw [totalDegree_def, totalDegree_def, outDegree_sum_inr, inDegree_sum_inr]

@[simp] theorem arcCount_sum [Fintype U] [Fintype W] (G₁ : Digraph U) (G₂ : Digraph W) :
    (G₁.sum G₂).arcCount = G₁.arcCount + G₂.arcCount := by
  rw [← sum_outDegree_eq_arcCount, Fintype.sum_sum_type]; simp [sum_outDegree_eq_arcCount]

/-- Canonical copy of `G₁` into the left summand of `G₁.sum G₂`. -/
def Copy.inl (G₁ : Digraph U) (G₂ : Digraph W) : G₁.Copy (G₁.sum G₂) where
  toHom := ⟨Sum.inl, fun huv ↦ huv⟩; injective' := Sum.inl_injective

@[simp] theorem Copy.inl_apply (G₁ : Digraph U) (G₂ : Digraph W) (u : U) :
    Copy.inl G₁ G₂ u = .inl u := rfl

/-- Canonical copy of `G₂` into the right summand of `G₁.sum G₂`. -/
def Copy.inr (G₁ : Digraph U) (G₂ : Digraph W) : G₂.Copy (G₁.sum G₂) where
  toHom := ⟨Sum.inr, fun huv ↦ huv⟩; injective' := Sum.inr_injective

@[simp] theorem Copy.inr_apply (G₁ : Digraph U) (G₂ : Digraph W) (w : W) :
    Copy.inr G₁ G₂ w = .inr w := rfl

/-- The indexed disjoint union of `ι`-many copies of a digraph `G`, on vertex set `ι × V`. -/
def disjointCopies (ι : Type*) (G : Digraph V) : Digraph (ι × V) where
  Adj p q := p.1 = q.1 ∧ G.Adj p.2 q.2

/-- Definitional unfolding of `Digraph.disjointCopies`. -/
lemma disjointCopies_def (ι : Type*) (G : Digraph V) :
    disjointCopies ι G = ⟨fun p q ↦ p.1 = q.1 ∧ G.Adj p.2 q.2⟩ := rfl

@[simp, grind =] theorem disjointCopies_adj (ι : Type*) (G : Digraph V) (p q : ι × V) :
    (disjointCopies ι G).Adj p q ↔ p.1 = q.1 ∧ G.Adj p.2 q.2 := .rfl

/-- For nonempty `ι`, `disjointCopies ι G` is oriented if and only if `G` is oriented. -/
theorem isOriented_disjointCopies_iff [Nonempty ι] {G : Digraph V} :
    (disjointCopies ι G).IsOriented ↔ G.IsOriented := by
  refine ⟨fun h u v huv hvu ↦ ?_, fun h _ _ hpq hqp ↦ h hpq.2 hqp.2⟩
  obtain ⟨i⟩ := ‹Nonempty ι›; exact h (u := (i, u)) (v := (i, v)) ⟨rfl, huv⟩ ⟨rfl, hvu⟩

@[simp] theorem arcCount_disjointCopies [Fintype ι] [Fintype V] (G : Digraph V) :
    (disjointCopies ι G).arcCount = Fintype.card ι * G.arcCount := by
  rw [← sum_outDegree_eq_arcCount, Fintype.sum_prod_type]
  have hout : ∀ (i : ι) (v : V), (disjointCopies ι G).outDegree (i, v) = G.outDegree v := by
    intro i v
    rw [outDegree_def, outDegree_def,
      ← Set.ncard_image_of_injective (G.outNeighborSet v) (Prod.mk_right_injective i)]
    congr 1; ext ⟨j, w⟩; simp [eq_comm, and_comm]
  simp [hout, sum_outDegree_eq_arcCount]

/-- The single-arc digraph `0 → 1` on `Fin 2`. -/
def singleArc : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1

/-- Definitional unfolding of `Digraph.singleArc`. -/
lemma singleArc_def : singleArc = ⟨fun u v ↦ u = 0 ∧ v = 1⟩ := rfl

@[simp, grind =] theorem singleArc_adj (u v : Fin 2) : singleArc.Adj u v ↔ u = 0 ∧ v = 1 := .rfl

/-- Decidable adjacency instance for `Digraph.singleArc`. -/
instance instDecidableRelSingleArcAdj : DecidableRel singleArc.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- `singleArc` is oriented. -/
theorem isOriented_singleArc : singleArc.IsOriented :=
  fun _ _ ⟨_, h1⟩ ⟨h0, _⟩ ↦ Fin.zero_ne_one (h0.symm.trans h1)

/-- `singleArc` is acyclic. -/
theorem isAcyclic_singleArc : singleArc.IsAcyclic :=
  isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, by rintro _ _ ⟨rfl, rfl⟩; decide⟩

@[simp] theorem arcCount_singleArc : singleArc.arcCount = 1 := by
  rw [arcCount_eq_card_filter]; decide

/-- Adjoining a single isolated vertex (`none`) to a digraph `G` on `U`. -/
def addIsoVertex (G : Digraph U) : Digraph (Option U) where
  Adj x y := match x, y with | some u, some v => G.Adj u v | _, _ => False

/-- Definitional unfolding of `Digraph.addIsoVertex`. -/
lemma addIsoVertex_def (G : Digraph U) :
    G.addIsoVertex = ⟨fun x y ↦ match x, y with | some u, some v => G.Adj u v | _, _ => False⟩ :=
  rfl

@[simp, grind =] theorem addIsoVertex_adj_some_some (G : Digraph U) (u v : U) :
    G.addIsoVertex.Adj (some u) (some v) ↔ G.Adj u v := .rfl

@[simp] theorem addIsoVertex_adj_none_left (G : Digraph U) (x : Option U) :
    ¬ G.addIsoVertex.Adj none x := id

@[simp] theorem addIsoVertex_adj_none_right (G : Digraph U) (x : Option U) :
    ¬ G.addIsoVertex.Adj x none := by cases x <;> exact id

/-- `G.addIsoVertex` is oriented if and only if `G` is oriented. -/
theorem isOriented_addIsoVertex_iff {G : Digraph U} :
    G.addIsoVertex.IsOriented ↔ G.IsOriented := by
  refine ⟨fun h u v huv hvu ↦ h (u := some u) (v := some v) huv hvu, fun h x y hxy hyx ↦ ?_⟩
  cases x <;> cases y; exacts [hxy, hxy, hxy, h hxy hyx]

private theorem transGen_addIsoVertex_some_iff {G : Digraph U} {u : U} {x : Option U} :
    TransGen G.addIsoVertex.Adj (some u) x ↔ ∃ u', x = some u' ∧ TransGen G.Adj u u' := by
  constructor
  · intro h; induction h with
    | @single y hy => cases y with | none => exact hy.elim | some u' => exact ⟨u', rfl, .single hy⟩
    | @tail y z _ hyz ih =>
      rcases ih with ⟨u', rfl, hu'⟩
      cases z with | none => exact hyz.elim | some u'' => exact ⟨u'', rfl, hu'.tail hyz⟩
  · rintro ⟨_, rfl, h⟩; induction h with
    | single huv => exact .single huv | tail _ hxy ih => exact ih.tail hxy

/-- `G.addIsoVertex` is acyclic if and only if `G` is acyclic. -/
theorem isAcyclic_addIsoVertex_iff {G : Digraph U} :
    G.addIsoVertex.IsAcyclic ↔ G.IsAcyclic := by
  refine ⟨fun h u hu ↦ h (some u) (transGen_addIsoVertex_some_iff.mpr ⟨u, rfl, hu⟩),
    fun h x hx ↦ ?_⟩
  cases x with
  | none => obtain ⟨_, hy, -⟩ := TransGen.head'_iff.mp hx; exact hy.elim
  | some u =>
    rcases transGen_addIsoVertex_some_iff.mp hx with ⟨_, heq, hu⟩
    exact h u (Option.some.inj heq ▸ hu)

@[simp] theorem arcCount_addIsoVertex [Fintype U] (G : Digraph U) :
    G.addIsoVertex.arcCount = G.arcCount := by
  rw [← sum_outDegree_eq_arcCount, Fintype.sum_option]
  have hnone : G.addIsoVertex.outDegree none = 0 :=
    outDegree_eq_zero_iff.mpr fun _ ↦ addIsoVertex_adj_none_left G _
  have hsome : ∀ u : U, G.addIsoVertex.outDegree (some u) = G.outDegree u := fun u ↦ by
    rw [outDegree_def, outDegree_def,
      ← Set.ncard_image_of_injective (G.outNeighborSet u) (Option.some_injective U)]
    congr 1; ext x; cases x <;> simp
  simp [hnone, hsome, sum_outDegree_eq_arcCount]

/-- When `Fintype.card U < Fintype.card V`, a host digraph `H` on `V` contains a copy of
`G.addIsoVertex` if and only if `H` contains a copy of `G`. -/
theorem containsCopy_addIsoVertex_iff [Fintype U] [Fintype V] {G : Digraph U} {H : Digraph V}
    (hcard : Fintype.card U < Fintype.card V) :
    G.addIsoVertex.ContainsCopy H ↔ G.ContainsCopy H := by
  refine ⟨fun ⟨f⟩ ↦ ⟨⟨⟨fun u ↦ f (some u), fun huv ↦ f.map_adj huv⟩,
    f.injective.comp (Option.some_injective U)⟩⟩, fun ⟨f⟩ ↦ ?_⟩
  classical
  have hlt : #(Finset.univ.image f) < #(@Finset.univ V _) := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Finset.card_univ]
    exact hcard
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hv₀_ne : ∀ u : U, f u ≠ v₀ := fun u heq ↦
    hv₀ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq⟩)
  refine ⟨⟨⟨Option.elim' v₀ f, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
  · cases x with | none => exact hxy.elim | some _ =>
      cases y with | none => exact hxy.elim | some _ => exact f.map_adj hxy
  · cases x with
    | none => cases y with | none => rfl | some u => exact (hv₀_ne u hxy.symm).elim
    | some u => cases y with
      | none => exact (hv₀_ne u hxy).elim | some _ => exact congrArg some (f.injective hxy)

/-- Adjoining a single isolated directed arc to a digraph `G`. -/
def addIsoEdge (G : Digraph U) : Digraph (U ⊕ Fin 2) := G.sum singleArc

/-- Definitional unfolding of `Digraph.addIsoEdge`. -/
lemma addIsoEdge_def (G : Digraph U) : G.addIsoEdge = G.sum singleArc := rfl

/-- `G.addIsoEdge` is oriented if and only if `G` is oriented. -/
theorem isOriented_addIsoEdge_iff {G : Digraph U} : G.addIsoEdge.IsOriented ↔ G.IsOriented := by
  rw [addIsoEdge_def, isOriented_sum_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isOriented_singleArc⟩⟩

/-- `G.addIsoEdge` is acyclic if and only if `G` is acyclic. -/
theorem isAcyclic_addIsoEdge_iff {G : Digraph U} : G.addIsoEdge.IsAcyclic ↔ G.IsAcyclic := by
  rw [addIsoEdge_def, isAcyclic_sum_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, isAcyclic_singleArc⟩⟩

@[simp] theorem arcCount_addIsoEdge [Fintype U] (G : Digraph U) :
    G.addIsoEdge.arcCount = G.arcCount + 1 := by
  rw [addIsoEdge_def, arcCount_sum, arcCount_singleArc]

/-- Inserting a single directed arc `(u, v)` into a digraph `H`. -/
def insertArc (H : Digraph V) (u v : V) : Digraph V where
  Adj x y := H.Adj x y ∨ (x = u ∧ y = v)

/-- Definitional unfolding of `Digraph.insertArc`. -/
lemma insertArc_def (H : Digraph V) (u v : V) :
    H.insertArc u v = ⟨fun x y ↦ H.Adj x y ∨ (x = u ∧ y = v)⟩ := rfl

@[simp, grind =] theorem insertArc_adj (H : Digraph V) (u v x y : V) :
    (H.insertArc u v).Adj x y ↔ H.Adj x y ∨ (x = u ∧ y = v) := .rfl

/-- Inserting an arc yields a superdigraph of `H`. -/
theorem le_insertArc (H : Digraph V) (u v : V) : H ≤ H.insertArc u v := fun _ _ h ↦ .inl h

/-- Inserting `(u, v)` into an oriented digraph `H` preserves asymmetry provided `u ≠ v` and
`¬ H.Adj v u`. -/
theorem insertArc_isOriented {H : Digraph V} (hH : H.IsOriented) {u v : V}
    (hne : u ≠ v) (hvu : ¬ H.Adj v u) : (H.insertArc u v).IsOriented := by
  rintro x y (hxy | ⟨rfl, rfl⟩) (hyx | ⟨hx, hy⟩)
  · exact hH hxy hyx
  · subst hx; subst hy; exact hvu hxy
  · exact hvu hyx
  · exact hne hx.symm

/-- Inserting a non-existing arc `(u, v)` increases the arc count by `1`. -/
theorem arcCount_insertArc_of_not_adj [Fintype V] {H : Digraph V} {u v : V}
    (huv : ¬ H.Adj u v) : (H.insertArc u v).arcCount = H.arcCount + 1 := by
  rw [arcCount_def, arcCount_def]
  have hset : (H.insertArc u v).arcSet = insert (u, v) H.arcSet := by
    ext ⟨x, y⟩; simp [or_comm, Prod.mk.injEq]
  rw [hset, Set.ncard_insert_of_notMem huv (Set.toFinite _)]

/-- Arc reversal commutes with single-arc insertion by swapping the inserted endpoints. -/
theorem insertArc_reverse (H : Digraph V) (u v : V) :
    (H.insertArc u v).reverse = H.reverse.insertArc v u := by ext x y; simp [and_comm]

/-- Outdegree after inserting a single arc `(u, v)`. -/
theorem outDegree_insertArc [Fintype V] (H : Digraph V) (u v x : V)
    [Decidable (x = u ∧ ¬ H.Adj u v)] :
    (H.insertArc u v).outDegree x = H.outDegree x + if x = u ∧ ¬ H.Adj u v then 1 else 0 := by
  rw [outDegree_def, outDegree_def]
  by_cases hx : x = u
  · subst hx; by_cases huv : H.Adj x v
    · simp only [true_and, huv, not_true_eq_false, ↓reduceIte, add_zero]
      congr 1; ext y; simp only [mem_outNeighborSet_iff, insertArc_adj, true_and]
      exact ⟨fun h ↦ h.elim id (fun hy ↦ hy ▸ huv), .inl⟩
    · simp only [true_and, huv, not_false_eq_true, ↓reduceIte]
      have hset : (H.insertArc x v).outNeighborSet x = insert v (H.outNeighborSet x) := by
        ext y; simp [or_comm]
      rw [hset, Set.ncard_insert_of_notMem huv (Set.toFinite _)]
  · simp only [hx, false_and, ↓reduceIte, add_zero]; congr 1; ext y; simp [hx]

/-- Indegree after inserting a single arc `(u, v)`. -/
theorem inDegree_insertArc [Fintype V] (H : Digraph V) (u v x : V)
    [Decidable (x = v ∧ ¬ H.Adj u v)] :
    (H.insertArc u v).inDegree x = H.inDegree x + if x = v ∧ ¬ H.Adj u v then 1 else 0 := by
  classical
  have h := outDegree_insertArc H.reverse v u x
  rw [← insertArc_reverse, outDegree_reverse, outDegree_reverse] at h
  simpa [reverse_adj] using h

/-- Erasing a single directed arc `(u, v)` from a digraph `H`. -/
def eraseArc (H : Digraph V) (u v : V) : Digraph V where
  Adj x y := H.Adj x y ∧ ¬ (x = u ∧ y = v)

/-- Definitional unfolding of `Digraph.eraseArc`. -/
lemma eraseArc_def (H : Digraph V) (u v : V) :
    H.eraseArc u v = ⟨fun x y ↦ H.Adj x y ∧ ¬ (x = u ∧ y = v)⟩ := rfl

@[simp, grind =] theorem eraseArc_adj (H : Digraph V) (u v x y : V) :
    (H.eraseArc u v).Adj x y ↔ H.Adj x y ∧ ¬ (x = u ∧ y = v) := .rfl

/-- Erasing an arc yields a spanning subdigraph of `H`. -/
theorem eraseArc_le (H : Digraph V) (u v : V) : H.eraseArc u v ≤ H := fun _ _ h ↦ h.1

/-- Erasing an arc from an oriented digraph preserves asymmetry (`IsOriented`). -/
theorem IsOriented.eraseArc {H : Digraph V} (hH : H.IsOriented) (u v : V) :
    (H.eraseArc u v).IsOriented := hH.anti (H.eraseArc_le u v)

end Constructions

section IsolatedAndCompatible
variable {U V : Type*}

/-- A vertex `v` is isolated in `G` if no arc leaves or enters `v`. -/
def IsIsolatedVertex (G : Digraph V) (v : V) : Prop := ∀ w, ¬ G.Adj v w ∧ ¬ G.Adj w v

/-- Definitional unfolding of `Digraph.IsIsolatedVertex`. -/
lemma isIsolatedVertex_def (G : Digraph V) (v : V) :
    G.IsIsolatedVertex v = ∀ w, ¬ G.Adj v w ∧ ¬ G.Adj w v := rfl

@[grind =] theorem isIsolatedVertex_iff {G : Digraph V} {v : V} :
    G.IsIsolatedVertex v ↔ ∀ w, ¬ G.Adj v w ∧ ¬ G.Adj w v := .rfl

/-- In a finite digraph, a vertex is isolated if and only if its total degree is zero. -/
theorem isIsolatedVertex_iff_totalDegree_eq_zero [Fintype V] {G : Digraph V} {v : V} :
    G.IsIsolatedVertex v ↔ G.totalDegree v = 0 := by
  rw [isIsolatedVertex_iff, totalDegree_def, Nat.add_eq_zero_iff,
    outDegree_eq_zero_iff, inDegree_eq_zero_iff, forall_and]

/-- The set of non-isolated vertices of a digraph `G`. -/
def nonIsolatedSet (G : Digraph V) : Set V := {v | ¬ G.IsIsolatedVertex v}

/-- Definitional unfolding of `Digraph.nonIsolatedSet`. -/
lemma nonIsolatedSet_def (G : Digraph V) : G.nonIsolatedSet = {v | ¬ G.IsIsolatedVertex v} := rfl

@[simp, grind =] theorem mem_nonIsolatedSet_iff {G : Digraph V} {v : V} :
    v ∈ G.nonIsolatedSet ↔ ¬ G.IsIsolatedVertex v := .rfl

/-- The number of non-isolated vertices of a finite digraph `G`. -/
noncomputable def nonIsolatedCount [Fintype V] (G : Digraph V) : ℕ := by
  classical exact #{v : V | ¬ G.IsIsolatedVertex v}

/-- Definitional `Set.ncard` characterization of `Digraph.nonIsolatedCount`. -/
lemma nonIsolatedCount_def [Fintype V] (G : Digraph V) :
    G.nonIsolatedCount = G.nonIsolatedSet.ncard := by
  classical rw [nonIsolatedCount, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- Every finite digraph has at most `2 * G.arcCount` non-isolated vertices. -/
theorem nonIsolatedCount_le_two_mul_arcCount [Fintype V] (G : Digraph V) :
    G.nonIsolatedCount ≤ 2 * G.arcCount := by
  classical
  rw [nonIsolatedCount_def, ← sum_outDegree_eq_arcCount, two_mul]
  have hcard : G.nonIsolatedSet.ncard = #(Finset.univ.filter fun v ↦ ¬ G.IsIsolatedVertex v) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  rw [hcard]
  calc
    #(Finset.univ.filter fun v ↦ ¬ G.IsIsolatedVertex v)
        = ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ G.IsIsolatedVertex v), 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ G.IsIsolatedVertex v), G.totalDegree v :=
        Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero fun h0 ↦
          (Finset.mem_filter.mp hv).2 (isIsolatedVertex_iff_totalDegree_eq_zero.mpr h0)
    _ ≤ ∑ v : V, G.totalDegree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = ∑ v : V, G.outDegree v + ∑ v : V, G.inDegree v := by
        simp_rw [totalDegree_def]; exact Finset.sum_add_distrib
    _ = ∑ v : V, G.outDegree v + ∑ v : V, G.outDegree v := by
        rw [sum_inDegree_eq_arcCount, sum_outDegree_eq_arcCount]

/-- Digraph isomorphisms preserve the number of non-isolated vertices. -/
theorem Iso.nonIsolatedCount_eq [Fintype U] [Fintype V] {G : Digraph U} {H : Digraph V}
    (φ : G.Iso H) : H.nonIsolatedCount = G.nonIsolatedCount := by
  rw [nonIsolatedCount_def, nonIsolatedCount_def, ← Set.ncard_image_of_injective _ φ.injective]
  congr 1; ext y; refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := φ.surjective y
    refine ⟨x, fun hx ↦ hy fun w ↦ ?_, rfl⟩
    obtain ⟨u, rfl⟩ := φ.surjective w
    exact ⟨fun h ↦ (hx u).1 (φ.map_rel_iff.mp h), fun h ↦ (hx u).2 (φ.map_rel_iff.mp h)⟩
  · rintro ⟨x, hx, rfl⟩ hy
    exact hx fun u ↦ ⟨fun h ↦ (hy (φ u)).1 (φ.map_rel_iff.mpr h),
      fun h ↦ (hy (φ u)).2 (φ.map_rel_iff.mpr h)⟩

/-- An arc `(u, v)` is isolated in `G` if `G.Adj u v` and neither `u` nor `v` is adjacent in
`G.toSimpleGraphInclusive` to any third vertex. -/
def IsIsolatedArc (G : Digraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w, (G.toSimpleGraphInclusive.Adj u w → w = v) ∧
    (G.toSimpleGraphInclusive.Adj v w → w = u)

/-- Definitional unfolding of `Digraph.IsIsolatedArc`. -/
lemma isIsolatedArc_def (G : Digraph V) (u v : V) :
    G.IsIsolatedArc u v = (G.Adj u v ∧ ∀ w, (G.toSimpleGraphInclusive.Adj u w → w = v) ∧
      (G.toSimpleGraphInclusive.Adj v w → w = u)) := rfl

@[grind =] theorem isIsolatedArc_iff {G : Digraph V} {u v : V} :
    G.IsIsolatedArc u v ↔ G.Adj u v ∧ ∀ w, (G.toSimpleGraphInclusive.Adj u w → w = v) ∧
      (G.toSimpleGraphInclusive.Adj v w → w = u) := .rfl

/-- A digraph `G` has an isolated arc if there exist vertices `u, v` with `G.IsIsolatedArc u v`. -/
def HasIsolatedArc (G : Digraph V) : Prop := ∃ u v, G.IsIsolatedArc u v

/-- Definitional unfolding of `Digraph.HasIsolatedArc`. -/
lemma hasIsolatedArc_def (G : Digraph V) : G.HasIsolatedArc = ∃ u v, G.IsIsolatedArc u v := rfl

@[grind =] theorem hasIsolatedArc_iff {G : Digraph V} :
    G.HasIsolatedArc ↔ ∃ u v, G.IsIsolatedArc u v := .rfl

/-- An oriented digraph `G` containing an isolated arc `(u, v)` is isomorphic to
`(G.induce ({u, v} : Set V)ᶜ).addIsoEdge`. -/
theorem IsOriented.iso_addIsoEdge_of_isIsolatedArc {G : Digraph V} (hG : G.IsOriented)
    {u v : V} (hiso : G.IsIsolatedArc u v) :
    Nonempty (G.Iso (G.induce ({u, v} : Set V)ᶜ).addIsoEdge) := by
  classical
  have huv : G.Adj u v := hiso.1
  have hne : u ≠ v := hG.isLoopless.ne_of_adj huv
  have hno_u : ∀ w, w ∉ ({u, v} : Set V) → ¬ G.Adj u w ∧ ¬ G.Adj w u := fun w hw ↦
    ⟨fun hadj ↦ hw (.inr ((hiso.2 w).1 ⟨fun h ↦ hw (.inl h.symm), .inl hadj⟩)),
      fun hadj ↦ hw (.inr ((hiso.2 w).1 ⟨fun h ↦ hw (.inl h.symm), .inr hadj⟩))⟩
  have hno_v : ∀ w, w ∉ ({u, v} : Set V) → ¬ G.Adj v w ∧ ¬ G.Adj w v := fun w hw ↦
    ⟨fun hadj ↦ hw (.inl ((hiso.2 w).2 ⟨fun h ↦ hw (.inr h.symm), .inl hadj⟩)),
      fun hadj ↦ hw (.inl ((hiso.2 w).2 ⟨fun h ↦ hw (.inr h.symm), .inr hadj⟩))⟩
  let S : Set V := ({u, v} : Set V)ᶜ
  let toFun : V → S ⊕ Fin 2 := fun x ↦
    if hxu : x = u then .inr 0 else if hxv : x = v then .inr 1 else .inl ⟨x, by simp [S, hxu, hxv]⟩
  let invFun : S ⊕ Fin 2 → V := fun z ↦
    match z with | .inl x => x.val | .inr i => if i = 0 then u else v
  refine ⟨⟨⟨toFun, invFun, fun x ↦ ?_, ?_⟩, fun {x y} ↦ ?_⟩⟩
  · dsimp only [toFun]; split_ifs with hxu hxv <;> simp_all [invFun]
  · rintro (⟨x, hx⟩ | i)
    · simp [toFun, invFun, show x ≠ u from fun h ↦ hx (by simp [h]),
        show x ≠ v from fun h ↦ hx (by simp [h])]
    · fin_cases i
      · simp [toFun, invFun]
      · simp [toFun, invFun, hne.symm]
  · dsimp only [Equiv.coe_fn_mk, toFun, addIsoEdge]
    by_cases hxu : x = u <;> by_cases hxv : x = v <;>
      by_cases hyu : y = u <;> by_cases hyv : y = v
    all_goals try (subst hxu; subst hxv; exact (hne rfl).elim)
    all_goals try (subst hyu; subst hyv; exact (hne rfl).elim)
    · subst hxu; subst hyu; simp [hG.isLoopless.not_adj_self _]
    · subst hxu; subst hyv; simp [hne.symm, huv]
    · subst hxu; simp [hyu, hyv, (hno_u y (by simp [hyu, hyv])).1]
    · subst hxv; subst hyu; simp [hne.symm, hG.not_adj_symm huv]
    · subst hxv; subst hyv; simp [hne.symm, hG.isLoopless.not_adj_self _]
    · subst hxv; simp [hne.symm, hyu, hyv, (hno_v y (by simp [hyu, hyv])).1]
    · subst hyu; simp [hxu, hxv, (hno_u x (by simp [hxu, hxv])).2]
    · subst hyv; simp [hne.symm, hxu, hxv, (hno_v x (by simp [hxu, hxv])).2]
    · simp [hxu, hxv, hyu, hyv, induce_adj]

/-- For every digraph `G`, `G.addIsoEdge` has an isolated arc (the newly adjoined arc). -/
theorem hasIsolatedArc_addIsoEdge (G : Digraph U) : G.addIsoEdge.HasIsolatedArc := by
  refine ⟨.inr 0, .inr 1, ⟨rfl, rfl⟩, fun w ↦ ?_⟩
  cases w with
  | inl _ => exact ⟨fun h ↦ h.2.elim False.elim False.elim, fun h ↦ h.2.elim False.elim False.elim⟩
  | inr i => exact ⟨fun h ↦ h.2.elim (fun h' ↦ congrArg Sum.inr h'.2)
      (fun h' ↦ (Fin.zero_ne_one h'.2).elim),
      fun h ↦ h.2.elim (fun h' ↦ (Fin.zero_ne_one h'.1.symm).elim) (fun h' ↦ congrArg Sum.inr h'.1)⟩

/-- An arc `(u, v)` of `G` has a compatible common neighborhood if every common undirected neighbor
`w` of `u` and `v` is either a common in-neighbor or a common out-neighbor of `u` and `v`. -/
def HasCompatibleNeighborhood (G : Digraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w, G.toSimpleGraphInclusive.Adj u w → G.toSimpleGraphInclusive.Adj v w →
    (G.Adj w u ∧ G.Adj w v) ∨ (G.Adj u w ∧ G.Adj v w)

/-- Definitional unfolding of `Digraph.HasCompatibleNeighborhood`. -/
lemma hasCompatibleNeighborhood_def (G : Digraph V) (u v : V) :
    G.HasCompatibleNeighborhood u v =
      (G.Adj u v ∧ ∀ w, G.toSimpleGraphInclusive.Adj u w → G.toSimpleGraphInclusive.Adj v w →
        (G.Adj w u ∧ G.Adj w v) ∨ (G.Adj u w ∧ G.Adj v w)) := rfl

@[grind =] theorem hasCompatibleNeighborhood_iff {G : Digraph V} {u v : V} :
    G.HasCompatibleNeighborhood u v ↔
      G.Adj u v ∧ ∀ w, G.toSimpleGraphInclusive.Adj u w → G.toSimpleGraphInclusive.Adj v w →
        (G.Adj w u ∧ G.Adj w v) ∨ (G.Adj u w ∧ G.Adj v w) := .rfl

/-- In an oriented digraph `G`, an arc `(u, v)` fails to have a compatible neighborhood if and only
if there exists a vertex `w` forming either a transitive shortcut `u → w → v` or a directed
triangle `u → v → w → u`. -/
theorem IsOriented.not_hasCompatibleNeighborhood_iff {G : Digraph V} (hG : G.IsOriented)
    {u v : V} (huv : G.Adj u v) :
    ¬ G.HasCompatibleNeighborhood u v ↔
      ∃ w, (G.Adj u w ∧ G.Adj w v) ∨ (G.Adj v w ∧ G.Adj w u) := by
  rw [hasCompatibleNeighborhood_iff]
  constructor
  · intro h; push Not at h; obtain ⟨w, huw, hvw, h1, h2⟩ := h huv
    rcases huw.2 with huw' | hwu' <;> rcases hvw.2 with hvw' | hwv'
    exacts [(h2 huw' hvw').elim, ⟨w, .inl ⟨huw', hwv'⟩⟩, ⟨w, .inr ⟨hvw', hwu'⟩⟩,
      (h1 hwu' hwv').elim]
  · rintro ⟨w, ⟨huw, hwv⟩ | ⟨hvw, hwu⟩⟩ ⟨-, hcompat⟩
    · rcases hcompat w ⟨hG.isLoopless.ne_of_adj huw, .inl huw⟩
        ⟨(hG.isLoopless.ne_of_adj hwv).symm, .inr hwv⟩ with ⟨hwu, _⟩ | ⟨_, hvw⟩
      exacts [hG.not_adj_symm huw hwu, hG.not_adj_symm hwv hvw]
    · rcases hcompat w ⟨(hG.isLoopless.ne_of_adj hwu).symm, .inr hwu⟩
        ⟨hG.isLoopless.ne_of_adj hvw, .inl hvw⟩ with ⟨_, hwv⟩ | ⟨huw, _⟩
      exacts [hG.not_adj_symm hvw hwv, hG.not_adj_symm hwu huw]

end IsolatedAndCompatible

section DeletionHomogeneity
variable {U V W : Type*}

/-- A digraph `D` is deletion-homogeneous if all single-vertex deletions `D.induce {v}ᶜ` are
pairwise isomorphic. -/
def IsDeletionHomogeneous (D : Digraph V) : Prop :=
  ∀ u v : V, Nonempty ((D.induce {u}ᶜ).Iso (D.induce {v}ᶜ))

/-- Definitional unfolding of `Digraph.IsDeletionHomogeneous`. -/
lemma isDeletionHomogeneous_def (D : Digraph V) :
    D.IsDeletionHomogeneous = ∀ u v : V, Nonempty ((D.induce {u}ᶜ).Iso (D.induce {v}ᶜ)) := rfl

@[grind =] theorem isDeletionHomogeneous_iff {D : Digraph V} :
    D.IsDeletionHomogeneous ↔ ∀ u v : V, Nonempty ((D.induce {u}ᶜ).Iso (D.induce {v}ᶜ)) := .rfl

/-- Digraph isomorphisms preserve and reflect deletion-homogeneity. -/
theorem Iso.isDeletionHomogeneous_iff {D : Digraph U} {E : Digraph V} (φ : D.Iso E) :
    D.IsDeletionHomogeneous ↔ E.IsDeletionHomogeneous := by
  have himg : ∀ x : U, φ '' ({x}ᶜ : Set U) = ({φ x}ᶜ : Set V) := fun x ↦ by
    ext y; refine ⟨?_, fun hy ↦ ⟨φ.symm y, fun hx ↦ hy ?_, φ.apply_symm_apply y⟩⟩
    · rintro ⟨u, hu, rfl⟩ hEq; exact hu (φ.injective hEq)
    · have hxy : φ.symm y = x := hx; rw [← hxy, φ.apply_symm_apply]; rfl
  refine ⟨fun hD x y ↦ ?_, fun hE u v ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y; obtain ⟨ψ⟩ := hD u v
    exact ⟨(φ.induce (himg u)).symm.trans (ψ.trans (φ.induce (himg v)))⟩
  · obtain ⟨ψ⟩ := hE (φ u) (φ v)
    exact ⟨(φ.induce (himg u)).trans (ψ.trans (φ.induce (himg v)).symm)⟩

/-- Arc reversal preserves and reflects deletion-homogeneity. -/
@[simp] theorem isDeletionHomogeneous_reverse_iff {D : Digraph V} :
    D.reverse.IsDeletionHomogeneous ↔ D.IsDeletionHomogeneous :=
  ⟨fun h u v ↦ let ⟨ψ⟩ := h u v; ⟨by simpa [reverse_induce] using ψ.reverse⟩,
    fun h u v ↦ let ⟨ψ⟩ := h u v; ⟨by simpa [reverse_induce] using ψ.reverse⟩⟩

/-- Every vertex-transitive digraph is deletion-homogeneous. -/
theorem IsVertexTransitive.isDeletionHomogeneous {D : Digraph V} (h : D.IsVertexTransitive) :
    D.IsDeletionHomogeneous := fun u v ↦ by
  obtain ⟨φ, hφ⟩ := h u v
  refine ⟨φ.induce (by
    ext y; refine ⟨?_, fun hy ↦ ⟨φ.symm y, fun hu ↦ hy ?_, φ.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩ hEq; exact hx (φ.injective (hEq.trans hφ.symm))
    · have hyu : φ.symm y = u := hu; rw [← hφ, ← hyu, φ.apply_symm_apply]; rfl)⟩

/-- Every finite transitive tournament `ofLinearOrder l` is deletion-homogeneous. -/
theorem isDeletionHomogeneous_ofLinearOrder [Finite V] (l : LinearOrder V) :
    (ofLinearOrder l).IsDeletionHomogeneous := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro u v
  have hcard : Fintype.card ({u}ᶜ : Set V) = Fintype.card ({v}ᶜ : Set V) := Fintype.card_congr
    { toFun := fun x ↦ ⟨Equiv.swap u v x.val, fun hx ↦ x.property
        (by simpa using congrArg (Equiv.swap u v) (hx : Equiv.swap u v x.val = v))⟩
      invFun := fun y ↦ ⟨Equiv.swap u v y.val, fun hy ↦ y.property
        (by simpa using congrArg (Equiv.swap u v) (hy : Equiv.swap u v y.val = u))⟩
      left_inv := fun x ↦ Subtype.ext (Equiv.swap_apply_self u v x.val)
      right_inv := fun y ↦ Subtype.ext (Equiv.swap_apply_self u v y.val) }
  let lU : LinearOrder ({u}ᶜ : Set V) := @Subtype.instLinearOrder V l _
  let lV : LinearOrder ({v}ᶜ : Set V) := @Subtype.instLinearOrder V l _
  let e : ({u}ᶜ : Set V) ≃o ({v}ᶜ : Set V) :=
    ((@Fintype.orderIsoFinOfCardEq _ lU _ _ rfl).symm.trans (Fin.castOrderIso hcard)).trans
      (@Fintype.orderIsoFinOfCardEq _ lV _ _ rfl)
  refine ⟨⟨e.toEquiv, fun {a b} ↦ ?_⟩⟩
  simp only [induce_adj, ofLinearOrder_adj]
  change @LT.lt _ lV.toLT (e a) (e b) ↔ @LT.lt _ lU.toLT a b
  rw [@lt_iff_le_not_ge _ lV.toPreorder, @lt_iff_le_not_ge _ lU.toPreorder]
  exact and_congr e.map_rel_iff (not_congr e.map_rel_iff)

/-- The lexicographic product `G₁.lexProd G₂` ($G_1 \circ G_2$) on `U × W`, with an arc from
`(u₁, w₁)` to `(u₂, w₂)` whenever `G₁.Adj u₁ u₂` or (`u₁ = u₂` and `G₂.Adj w₁ w₂`). -/
def lexProd (G₁ : Digraph U) (G₂ : Digraph W) : Digraph (U × W) where
  Adj p q := G₁.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2)

/-- Definitional unfolding of `Digraph.lexProd`. -/
lemma lexProd_def (G₁ : Digraph U) (G₂ : Digraph W) :
    G₁.lexProd G₂ = ⟨fun p q ↦ G₁.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2)⟩ := rfl

@[simp, grind =] theorem lexProd_adj (G₁ : Digraph U) (G₂ : Digraph W) (p q : U × W) :
    (G₁.lexProd G₂).Adj p q ↔ G₁.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2) := .rfl

/-- For nonempty `U` and `W`, `G₁.lexProd G₂` is oriented if and only if both `G₁` and `G₂` are
oriented. -/
theorem isOriented_lexProd_iff [Nonempty U] [Nonempty W] {G₁ : Digraph U} {G₂ : Digraph W} :
    (G₁.lexProd G₂).IsOriented ↔ G₁.IsOriented ∧ G₂.IsOriented := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u₀⟩ := ‹Nonempty U›; obtain ⟨w₀⟩ := ‹Nonempty W›
    exact ⟨fun u₁ u₂ h12 h21 ↦ h (u := (u₁, w₀)) (v := (u₂, w₀)) (.inl h12) (.inl h21),
      fun w₁ w₂ h12 h21 ↦ h (u := (u₀, w₁)) (v := (u₀, w₂)) (.inr ⟨rfl, h12⟩) (.inr ⟨rfl, h21⟩)⟩
  · rintro ⟨h₁, h₂⟩ p q (hpq | ⟨heq, hpq⟩) (hqp | ⟨heq', hqp⟩)
    exacts [h₁ hpq hqp, h₁.isLoopless.not_adj_self p.1 (heq' ▸ hpq),
      h₁.isLoopless.not_adj_self p.1 (heq ▸ hqp), h₂ hpq hqp]

/-- For nonempty `U` and `W`, `G₁.lexProd G₂` is a tournament if and only if both `G₁` and `G₂`
are tournaments. -/
theorem isTournament_lexProd_iff [Nonempty U] [Nonempty W] {G₁ : Digraph U} {G₂ : Digraph W} :
    (G₁.lexProd G₂).IsTournament ↔ G₁.IsTournament ∧ G₂.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isTournament_iff_isLoopless_and_forall_ne,
    isTournament_iff_isLoopless_and_forall_ne]
  constructor
  · rintro ⟨hloop, hdich⟩; obtain ⟨u₀⟩ := ‹Nonempty U›; obtain ⟨w₀⟩ := ‹Nonempty W›
    refine ⟨⟨fun u hu ↦ hloop (u, w₀) (.inl hu), fun u₁ u₂ hne ↦ ?_⟩,
      ⟨fun w hw ↦ hloop (u₀, w) (.inr ⟨rfl, hw⟩), fun w₁ w₂ hne ↦ ?_⟩⟩
    · simpa [lexProd_adj, hne, hne.symm] using
        hdich (show (u₁, w₀) ≠ (u₂, w₀) from fun h ↦ hne (congrArg Prod.fst h))
    · simpa [lexProd_adj, show ¬ G₁.Adj u₀ u₀ from fun h ↦ hloop (u₀, w₁) (.inl h)] using
        hdich (show (u₀, w₁) ≠ (u₀, w₂) from fun h ↦ hne (congrArg Prod.snd h))
  · rintro ⟨⟨hloop₁, hdich₁⟩, ⟨hloop₂, hdich₂⟩⟩
    refine ⟨fun p hp ↦ hp.elim (hloop₁ p.1) fun h ↦ hloop₂ p.2 h.2, fun p q hpq ↦ ?_⟩
    by_cases hfst : p.1 = q.1
    · simpa [lexProd_adj, hfst, hloop₁ q.1] using hdich₂ fun h ↦ hpq (Prod.ext hfst h)
    · simpa [lexProd_adj, hfst, Ne.symm hfst] using hdich₁ hfst

/-- If `G₁` is vertex-transitive and `G₂` is deletion-homogeneous, then the lexicographic product
`G₁.lexProd G₂` is deletion-homogeneous. -/
theorem IsVertexTransitive.isDeletionHomogeneous_lexProd {G₁ : Digraph U} {G₂ : Digraph W}
    (h₁ : G₁.IsVertexTransitive) (h₂ : G₂.IsDeletionHomogeneous) :
    (G₁.lexProd G₂).IsDeletionHomogeneous := by
  classical
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  obtain ⟨φ, hφ⟩ := h₁ u₁ u₂; obtain ⟨ψ⟩ := h₂ w₁ w₂
  have hφ_symm : φ.symm u₂ = u₁ := by rw [← hφ, φ.symm_apply_apply]
  let toFun : ({(u₁, w₁)}ᶜ : Set (U × W)) → ({(u₂, w₂)}ᶜ : Set (U × W)) := fun p ↦
    if hp : p.val.1 = u₁ then
      have hw : p.val.2 ≠ w₁ := fun h ↦ p.property (Prod.ext hp h)
      ⟨(u₂, (ψ ⟨p.val.2, hw⟩).val), fun hEq ↦ (ψ ⟨p.val.2, hw⟩).property (congrArg Prod.snd hEq)⟩
    else ⟨(φ p.val.1, p.val.2), fun hEq ↦ hp (φ.injective ((congrArg Prod.fst hEq).trans hφ.symm))⟩
  let invFun : ({(u₂, w₂)}ᶜ : Set (U × W)) → ({(u₁, w₁)}ᶜ : Set (U × W)) := fun q ↦
    if hq : q.val.1 = u₂ then
      have hw : q.val.2 ≠ w₂ := fun h ↦ q.property (Prod.ext hq h)
      ⟨(u₁, (ψ.symm ⟨q.val.2, hw⟩).val), fun hEq ↦ (ψ.symm ⟨q.val.2, hw⟩).property
          (congrArg Prod.snd hEq)⟩
    else ⟨(φ.symm q.val.1, q.val.2), fun hEq ↦
      hq (φ.symm.injective ((congrArg Prod.fst hEq).trans hφ_symm.symm))⟩
  have hfst_to : ∀ p : ({(u₁, w₁)}ᶜ : Set (U × W)), (toFun p).val.1 = φ p.val.1 := fun p ↦ by
    dsimp only [toFun]; split_ifs with hp
    · rw [hp, hφ]
    · rfl
  refine ⟨⟨⟨toFun, invFun, fun p ↦ ?_, fun q ↦ ?_⟩, fun {a b} ↦ ?_⟩⟩
  · dsimp only [toFun, invFun]; split_ifs with hp h1 h2
    exacts [Subtype.ext (Prod.ext hp.symm (congrArg Subtype.val (ψ.symm_apply_apply _))),
      (h1 rfl).elim, (hp (φ.injective (h2.trans hφ.symm))).elim,
      Subtype.ext (Prod.ext (φ.symm_apply_apply p.val.1) rfl)]
  · dsimp only [toFun, invFun]; split_ifs with hq h1 h2
    exacts [Subtype.ext (Prod.ext hq.symm (congrArg Subtype.val (ψ.apply_symm_apply _))),
      (h1 rfl).elim, (hq (φ.symm.injective (h2.trans hφ_symm.symm))).elim,
      Subtype.ext (Prod.ext (φ.apply_symm_apply q.val.1) rfl)]
  · simp only [induce_adj, lexProd_adj, Equiv.coe_fn_mk, hfst_to, φ.map_rel_iff, φ.injective.eq_iff]
    refine or_congr_right (and_congr_right fun hab ↦ ?_)
    dsimp only [toFun]
    by_cases ha : a.val.1 = u₁
    · simp only [ha, hab.symm.trans ha, ↓reduceDIte]
      simpa [induce_adj] using ψ.map_rel_iff (a := ⟨a.val.2, _⟩) (b := ⟨b.val.2, _⟩)
    · simp only [ha, show b.val.1 ≠ u₁ from fun h ↦ ha (hab.trans h), ↓reduceDIte]

end DeletionHomogeneity

section Witnesses

/-- Nontrivial positive and negative witnesses on `Fin 3` for `Copy`, `ContainsCopy`, and `IsFree`:
`singleArc` embeds into `cycTournamentFinThree`, while `cycTournamentFinThree` does not embed into
the transitive tournament on `Fin 3`. -/
theorem exists_fin_three_copy_and_isFree :
    singleArc.ContainsCopy cycTournamentFinThree ∧
      cycTournamentFinThree.IsFree (ofLinearOrder (inferInstance : LinearOrder (Fin 3))) := by
  refine ⟨⟨⟨⟨fun i ↦ if i = 0 then 0 else 1, ?_⟩, ?_⟩⟩, fun ⟨f⟩ ↦ lt_irrefl (f 0)
    (((f.map_adj (v := 1) (by decide)).trans (f.map_adj (v := 2) (by decide))).trans
      (f.map_adj (by decide)))⟩
  · rintro u v ⟨rfl, rfl⟩; simp
  · intro u v h; fin_cases u <;> fin_cases v <;> simp_all

/-- Nontrivial positive and negative witnesses on `Fin 2` for `HasIsolatedArc`. -/
theorem exists_fin_two_hasIsolatedArc_and_not :
    singleArc.HasIsolatedArc ∧ ¬ (⊥ : Digraph (Fin 2)).HasIsolatedArc := by
  refine ⟨⟨0, 1, ⟨rfl, rfl⟩, fun w ↦ ?_⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  fin_cases w <;> simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- Nontrivial positive and negative witnesses on `Fin 3` for `HasCompatibleNeighborhood`. -/
theorem exists_fin_three_hasCompatibleNeighborhood_and_not :
    (∃ D : Digraph (Fin 3), ∃ u v : Fin 3, D.HasCompatibleNeighborhood u v) ∧
      ¬ cycTournamentFinThree.HasCompatibleNeighborhood 0 1 := by
  refine ⟨⟨⟨fun u v ↦ u = 0 ∧ v = 1⟩, 0, 1, ⟨rfl, rfl⟩, fun w huw hvw ↦ ?_⟩, ?_⟩
  · exact huw.2.elim (fun h ↦ (hvw.1 h.2.symm).elim) (fun h ↦ (Fin.zero_ne_one h.2).elim)
  · rw [isTournament_cycTournamentFinThree.isOriented.not_hasCompatibleNeighborhood_iff (by decide)]
    exact ⟨2, .inr ⟨by decide, by decide⟩⟩

/-- Nontrivial positive and negative witnesses on `Fin 3` for `IsDeletionHomogeneous`. -/
theorem exists_fin_three_isDeletionHomogeneous_and_not :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsDeletionHomogeneous ∧
      ∃ D : Digraph (Fin 3), ¬ D.IsDeletionHomogeneous := by
  refine ⟨isDeletionHomogeneous_ofLinearOrder _, ⟨⟨fun u v ↦ u = 0 ∧ v = 1⟩, fun h ↦ ?_⟩⟩
  obtain ⟨φ⟩ := h 0 2
  have harc := φ.arcCount_eq
  have h0_arcs : (({Adj := fun u v : Fin 3 ↦ u = 0 ∧ v = 1} : Digraph (Fin 3)).induce
      ({0}ᶜ : Set (Fin 3))).arcCount = 0 := by
    rw [arcCount_eq_zero_iff]; ext a b; simp [induce_adj, show a.val ≠ 0 from a.property]
  have h2_arcs : 0 < (({Adj := fun u v : Fin 3 ↦ u = 0 ∧ v = 1} : Digraph (Fin 3)).induce
      ({2}ᶜ : Set (Fin 3))).arcCount :=
    arcCount_pos_iff.mpr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, induce_adj.mpr ⟨rfl, rfl⟩⟩
  omega

/-- The cyclic `3`-tournament is vertex-transitive. -/
theorem isVertexTransitive_cycTournamentFinThree : cycTournamentFinThree.IsVertexTransitive := by
  intro u v; let d : Fin 3 := v - u
  refine ⟨⟨{ toFun := fun x ↦ x + d, invFun := fun x ↦ x - d
             left_inv := fun x ↦ add_sub_cancel_right x d
             right_inv := fun x ↦ sub_add_cancel x d }, ?_⟩, add_sub_cancel u v⟩
  intro a b; fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> decide

/-- `cycTournamentFinThree.lexProd singleArc` is a `6`-vertex tournament on `Fin 3 × Fin 2`. -/
theorem isTournament_cycTournamentFinThree_lexProd_singleArc :
    (cycTournamentFinThree.lexProd singleArc).IsTournament := by
  refine isTournament_lexProd_iff.mpr ⟨isTournament_cycTournamentFinThree,
    isTournament_iff_isLoopless_and_forall_ne.mpr ⟨isOriented_singleArc.isLoopless, ?_⟩⟩
  intro u v hne; fin_cases u <;> fin_cases v <;> simp_all

/-- `cycTournamentFinThree.lexProd singleArc` is deletion-homogeneous. -/
theorem isDeletionHomogeneous_cycTournamentFinThree_lexProd_singleArc :
    (cycTournamentFinThree.lexProd singleArc).IsDeletionHomogeneous := by
  refine isVertexTransitive_cycTournamentFinThree.isDeletionHomogeneous_lexProd ?_
  have hEq : singleArc = ofLinearOrder (inferInstance : LinearOrder (Fin 2)) := by
    ext u v; simp only [singleArc_adj, ofLinearOrder_adj]; fin_cases u <;> fin_cases v <;> decide
  rw [hEq]; exact isDeletionHomogeneous_ofLinearOrder _

/-- `cycTournamentFinThree.lexProd singleArc` is not vertex-transitive: `(0, 0)` has outdegree `3`
while `(0, 1)` has outdegree `2`. -/
theorem not_isVertexTransitive_cycTournamentFinThree_lexProd_singleArc :
    ¬ (cycTournamentFinThree.lexProd singleArc).IsVertexTransitive := by
  intro hvt; obtain ⟨φ, hφ⟩ := hvt (0, 0) (0, 1)
  have hdeg := φ.outDegree_eq (0, 0); rw [hφ] at hdeg
  let : DecidableRel (cycTournamentFinThree.lexProd singleArc).Adj := fun p q ↦
    inferInstanceAs (Decidable (cycTournamentFinThree.Adj p.1 q.1 ∨
      (p.1 = q.1 ∧ singleArc.Adj p.2 q.2)))
  have h00 : (cycTournamentFinThree.lexProd singleArc).outDegree (0, 0) = 3 := by
    rw [outDegree_eq_card_filter]; decide
  have h01 : (cycTournamentFinThree.lexProd singleArc).outDegree (0, 1) = 2 := by
    rw [outDegree_eq_card_filter]; decide
  omega

end Witnesses
end Digraph
