module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.Degeneracy
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Berge Copies, Expansions, Saturation, and Extremal Numbers in Uniform Hypergraphs

This module develops Berge copies, exact realizations, uniform expansions, Berge saturation and
extremal numbers for simple graphs (`SimpleGraph W`) and general hypergraphs (`Hypergraph W`)
inside finite `k`-uniform hypergraphs (`TauCeti.UniformHypergraph k V`), together with the
canonical higher-uniformity Berge saturation conjecture.

## Main declarations

- **Graph Berge copies & saturation**: `TauCeti.UniformHypergraph.BergeCopy`,
  `BergeCopy.coreVerts`, `ContainsBerge`, `IsBergeFree`, `IsExactBerge`, `expansionHypergraph`,
  `IsBergeSaturated`, `bergeSaturationNumber`, `bergeExtremalNumber`,
  `isExactBerge_iff_containsBerge_and_card_edges`, `containsBerge_iff_exists_sub_isExactBerge`,
  `card_edges_expansionHypergraph`, `isExactBerge_expansionHypergraph`,
  `exists_subset_isBergeSaturated_of_isBergeFree`, `exists_isBergeSaturated_of_ne_bot`,
  `bergeSaturationNumber_le_extremalNumber`, `containsBerge_induce_support_iff`,
  `bergeSaturationNumber_eq_induce_support_of_le`,
  `bergeSaturationNumber_isBigO_induce_support_iff`, `bergeSaturationNumber_isBigO_of_le_one`,
  `bergeSaturationNumber_isBigO_iff_exists_le_mul`.
- **Hypergraph Berge copies & higher-uniformity saturation conjecture**:
  `TauCeti.UniformHypergraph.BergeHypergraphCopy`, `ContainsBergeHypergraph`,
  `IsBergeHypergraphFree`, `IsExactBergeHypergraph`, `IsBergeHypergraphSaturated`,
  `bergeHypergraphSaturationNumber`, `bergeHypergraphExtremalNumber`,
  `bergeHypergraphCopyToUniformHypergraphEquiv`, `HigherUniformBergeSaturationConjecture`,
  `higherUniformBergeSaturationConjecture_iff_forall_finite`.
- **Non-vacuity witnesses**: `TauCeti.UniformHypergraph.singleEdgeThreeFin3`,
  `exists_nontrivial_berge_witnesses`, `exists_nontrivial_bergeHypergraph_witnesses`.
-/

public section

open Finset
open scoped Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### Private structural helpers -/

section Helpers

private lemma exists_maximal_edges_of_prop {k : ℕ} {V : Type*} [Finite V] [DecidableEq V]
    {P : UniformHypergraph k V → Prop} {H₀ : UniformHypergraph k V} (h₀ : P H₀) :
    ∃ H : UniformHypergraph k V, H₀.edges ⊆ H.edges ∧ P H ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → ¬ P (H.insertEdge e he) := by
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ m (H : UniformHypergraph k V), (Fintype.card V).choose k - #H.edges = m → P H →
      ∃ H' : UniformHypergraph k V, H.edges ⊆ H'.edges ∧ P H' ∧
        ∀ (e : Finset V) (he : #e = k), e ∉ H'.edges → ¬ P (H'.insertEdge e he) from
    this _ H₀ rfl h₀
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro H hm hPH
    by_cases hsat : ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → ¬ P (H.insertEdge e he)
    · exact ⟨H, Subset.rfl, hPH, hsat⟩
    · push Not at hsat
      rcases hsat with ⟨e, he, hnot, hP'⟩
      have hcard' := card_edges_insertEdge_of_notMem he hnot
      have hle' := (H.insertEdge e he).card_edges_le
      rcases ih _ (by omega) (H.insertEdge e he) rfl hP' with ⟨H', hsub', hPH', hsat'⟩
      exact ⟨H', (edges_subset_insertEdge H e he).trans hsub', hPH', hsat'⟩

private def Iso.insertEdgeIso {k : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {H₁ : UniformHypergraph k V₁} {H₂ : UniformHypergraph k V₂} (eH : H₁.Iso H₂)
    (e : Finset V₁) (he : #e = k) :
    (H₁.insertEdge e he).Iso
      (H₂.insertEdge (e.map eH.toEquiv.toEmbedding) (by simpa using he)) where
  toEquiv := eH.toEquiv
  mem_edges_iff f _ := by
    simp only [mem_insertEdge_edges_iff, Iso.map_mem_edges_iff]
    exact or_congr (Finset.map_injective eH.toEquiv.toEmbedding).eq_iff.symm Iff.rfl

private def Iso.edgeEquiv {k : ℕ} {V₁ V₂ : Type*} {H₁ : UniformHypergraph k V₁}
    {H₂ : UniformHypergraph k V₂} (eH : H₁.Iso H₂) : H₁.edges ≃ H₂.edges where
  toFun e := ⟨e.val.map eH.toEquiv.toEmbedding, eH.map_mem_edges_iff.mpr e.property⟩
  invFun e := ⟨e.val.map eH.symm.toEquiv.toEmbedding, eH.symm.map_mem_edges_iff.mpr e.property⟩
  left_inv e := Subtype.ext (by
    dsimp; rw [Iso.symm_toEquiv, Finset.map_map]; ext v
    simp only [mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨u, hu, h⟩ ↦ by rw [Equiv.symm_apply_apply] at h; exact h ▸ hu,
      fun hv ↦ ⟨v, hv, eH.toEquiv.symm_apply_apply v⟩⟩)
  right_inv e := Subtype.ext (by
    dsimp; rw [Iso.symm_toEquiv, Finset.map_map]; ext v
    simp only [mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨u, hu, h⟩ ↦ by rw [Equiv.apply_symm_apply] at h; exact h ▸ hu,
      fun hv ↦ ⟨v, hv, eH.toEquiv.apply_symm_apply v⟩⟩)

private lemma iso_saturated_mp {k : ℕ} {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {P₁ : UniformHypergraph k V₁ → Prop} {P₂ : UniformHypergraph k V₂ → Prop}
    {H₁ : UniformHypergraph k V₁} {H₂ : UniformHypergraph k V₂} (eH : H₁.Iso H₂)
    (hinv : ∀ {G₁ : UniformHypergraph k V₁} {G₂ : UniformHypergraph k V₂},
      G₁.Iso G₂ → (P₁ G₁ ↔ P₂ G₂))
    (hsat : ¬ P₁ H₁ ∧ ∀ (e : Finset V₁) (he : #e = k), e ∉ H₁.edges → P₁ (H₁.insertEdge e he)) :
    ¬ P₂ H₂ ∧ ∀ (e : Finset V₂) (he : #e = k), e ∉ H₂.edges → P₂ (H₂.insertEdge e he) := by
  refine ⟨fun h ↦ hsat.1 ((hinv eH).mpr h), fun e he hnot ↦ ?_⟩
  let e₀ : Finset V₁ := e.map eH.symm.toEquiv.toEmbedding
  have he₀ : #e₀ = k := by simpa [e₀] using he
  have hnot₀ : e₀ ∉ H₁.edges := fun hmem ↦ hnot (eH.symm.map_mem_edges_iff.mp hmem)
  have hmap : e₀.map eH.toEquiv.toEmbedding = e := by
    simp only [e₀, Iso.symm_toEquiv]; ext v; simp
  have hC := (hinv (eH.insertEdgeIso e₀ he₀)).mp (hsat.2 e₀ he₀ hnot₀)
  have hEq : H₂.insertEdge (e₀.map eH.toEquiv.toEmbedding) (by simpa using he₀) =
      H₂.insertEdge e he := UniformHypergraph.ext (by simp [hmap])
  rwa [hEq] at hC

private def graphIsoEdgeEquiv {W₁ W₂ : Type*} {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (eF : F₁ ≃g F₂) : F₁.edgeSet ≃ F₂.edgeSet where
  toFun := eF.toCopy.mapEdgeSet
  invFun := eF.symm.toCopy.mapEdgeSet
  left_inv e := Subtype.ext (by
    change Sym2.map eF.symm (Sym2.map eF e.val) = e.val
    rw [Sym2.map_map, show (eF.symm ∘ eF : W₁ → W₁) = id from funext eF.symm_apply_apply,
      Sym2.map_id]; rfl)
  right_inv e := Subtype.ext (by
    change Sym2.map eF (Sym2.map eF.symm e.val) = e.val
    rw [Sym2.map_map, show (eF ∘ eF.symm : W₂ → W₂) = id from funext eF.apply_symm_apply,
      Sym2.map_id]; rfl)

private noncomputable def edgeEquivInduceSupport {W : Type*} (F : SimpleGraph W) :
    (F.induce F.support).edgeSet ≃ F.edgeSet :=
  Equiv.ofBijective (SimpleGraph.Copy.induce F F.support).mapEdgeSet
    ⟨(SimpleGraph.Copy.induce F F.support).mapEdgeSet.injective, fun ⟨e, he⟩ ↦ by
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      have hadj : F.Adj u v := F.mem_edgeSet.mp huv
      refine ⟨⟨s(⟨u, hadj.mem_support_left⟩, ⟨v, hadj.mem_support_right⟩),
        (F.induce F.support).mem_edgeSet.mpr hadj⟩, Subtype.ext rfl⟩⟩

private def toHypergraphVertexEquiv {r : ℕ} {U : Type*} (G : UniformHypergraph r U) :
    V(G.toHypergraph) ≃ U where
  toFun v := v.val
  invFun u := ⟨u, G.toHypergraph_vertexSet ▸ Set.mem_univ u⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def imageSubhypergraph {k : ℕ} {V α : Type*} [Fintype α]
    (H : UniformHypergraph k V) (f : α ↪ H.edges) : UniformHypergraph k V where
  edges := by classical exact univ.image (fun a ↦ (f a).val)
  edge_card _ hf := by
    classical rcases mem_image.mp hf with ⟨a, _, rfl⟩; exact H.edge_card _ (f a).property

end Helpers

/-! ### Graph Berge copies, exact realizations, expansions, and saturation -/

section GraphBerge

variable {k : ℕ} {V V' W W₁ W₂ : Type*}

/-- A **Berge copy** of a simple graph `F` on `W` inside a `k`-uniform hypergraph `H` on `V`: an
injective vertex map `toVert : W ↪ V` together with an injective edge map
`toEdge : F.edgeSet ↪ H.edges` preserving vertex-edge incidence. -/
@[ext] structure BergeCopy (F : SimpleGraph W) (H : UniformHypergraph k V) where
  /-- Injection sending the vertices of `F` to the core vertices in `V`. -/
  toVert : W ↪ V
  /-- Injection assigning a distinct hyperedge of `H` to each edge of `F`. -/
  toEdge : F.edgeSet ↪ H.edges
  /-- Incidence preservation: if `w ∈ e`, then `toVert w ∈ toEdge e`. -/
  mem_toEdge : ∀ (e : F.edgeSet) {w : W}, w ∈ e.val → toVert w ∈ (toEdge e).val

/-- The set of **core vertices** `Set.range b.toVert` of a Berge copy `b : BergeCopy F H`. -/
def BergeCopy.coreVerts {F : SimpleGraph W} {H : UniformHypergraph k V} (b : BergeCopy F H) :
    Set V := Set.range b.toVert

lemma BergeCopy.coreVerts_def {F : SimpleGraph W} {H : UniformHypergraph k V} (b : BergeCopy F H) :
    b.coreVerts = Set.range b.toVert := by rfl

@[simp, grind =] lemma BergeCopy.mem_coreVerts_iff {F : SimpleGraph W} {H : UniformHypergraph k V}
    {b : BergeCopy F H} {v : V} : v ∈ b.coreVerts ↔ ∃ w : W, b.toVert w = v := by rfl

/-- The core vertex set of `b : BergeCopy F H` has natural cardinality `Nat.card W`. -/
theorem BergeCopy.ncard_coreVerts {F : SimpleGraph W} {H : UniformHypergraph k V}
    (b : BergeCopy F H) : b.coreVerts.ncard = Nat.card W := by
  rw [coreVerts_def, Set.ncard_def]
  exact Nat.card_congr (Equiv.ofInjective b.toVert b.toVert.injective).symm

/-- Push a Berge copy forward along an inclusion `H.edges ⊆ H'.edges` of hyperedge sets. -/
def BergeCopy.mapEdgesSubset {F : SimpleGraph W} {H H' : UniformHypergraph k V}
    (b : BergeCopy F H) (hsub : H.edges ⊆ H'.edges) : BergeCopy F H' where
  toVert := b.toVert
  toEdge := ⟨fun e ↦ ⟨(b.toEdge e).val, hsub (b.toEdge e).property⟩,
    fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))⟩
  mem_toEdge e _ hw := b.mem_toEdge e hw

/-- Push a Berge copy forward along a vertex embedding `f : V ↪ V'` into `H.map f`. -/
def BergeCopy.mapEmb {F : SimpleGraph W} {H : UniformHypergraph k V}
    (b : BergeCopy F H) (f : V ↪ V') : BergeCopy F (H.map f) where
  toVert := b.toVert.trans f
  toEdge := ⟨fun e ↦ ⟨(b.toEdge e).val.map f, map_mem_map_edges.mpr (b.toEdge e).property⟩,
    fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext (Finset.map_injective f (Subtype.mk.inj hEq)))⟩
  mem_toEdge e _ hw := mem_map.mpr ⟨b.toVert _, b.mem_toEdge e hw, rfl⟩

/-- Transport a Berge copy along `eF : F ≃g F'` and `eH : H.Iso H'`. -/
def BergeCopy.mapIso {F : SimpleGraph W₁} {F' : SimpleGraph W₂}
    {H : UniformHypergraph k V} {H' : UniformHypergraph k V'}
    (b : BergeCopy F H) (eF : F ≃g F') (eH : H.Iso H') : BergeCopy F' H' where
  toVert := eF.symm.toEquiv.toEmbedding.trans (b.toVert.trans eH.toEquiv.toEmbedding)
  toEdge := ((graphIsoEdgeEquiv eF).symm.toEmbedding.trans b.toEdge).trans eH.edgeEquiv.toEmbedding
  mem_toEdge _ w hw := mem_map.mpr
    ⟨b.toVert (eF.symm w), b.mem_toEdge _ (Sym2.mem_map.mpr ⟨w, hw, rfl⟩), rfl⟩

/-- Pull a Berge copy of `F₂` back along `c : SimpleGraph.Copy F₁ F₂`. -/
def BergeCopy.compCopy {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} {H : UniformHypergraph k V}
    (b : BergeCopy F₂ H) (c : SimpleGraph.Copy F₁ F₂) : BergeCopy F₁ H where
  toVert := c.toEmbedding.trans b.toVert
  toEdge := c.mapEdgeSet.trans b.toEdge
  mem_toEdge e w hw := b.mem_toEdge (c.mapEdgeSet e) (Sym2.mem_map.mpr ⟨w, hw, rfl⟩)

/-- `H` **contains a Berge copy** of a simple graph `F` if `BergeCopy F H` is nonempty. -/
def ContainsBerge (H : UniformHypergraph k V) (F : SimpleGraph W) : Prop := Nonempty (BergeCopy F H)

lemma containsBerge_def (H : UniformHypergraph k V) (F : SimpleGraph W) :
    H.ContainsBerge F = Nonempty (BergeCopy F H) := by rfl

@[grind =] lemma containsBerge_iff {H : UniformHypergraph k V} {F : SimpleGraph W} :
    H.ContainsBerge F ↔ Nonempty (BergeCopy F H) := by rfl

lemma ContainsBerge.mono_edges {H H' : UniformHypergraph k V} {F : SimpleGraph W}
    (h : H.ContainsBerge F) (hsub : H.edges ⊆ H'.edges) : H'.ContainsBerge F :=
  let ⟨b⟩ := h; ⟨b.mapEdgesSubset hsub⟩

lemma ContainsBerge.mapEmb {H : UniformHypergraph k V} {F : SimpleGraph W}
    (h : H.ContainsBerge F) (f : V ↪ V') : (H.map f).ContainsBerge F :=
  let ⟨b⟩ := h; ⟨b.mapEmb f⟩

lemma ContainsBerge.of_copy {H : UniformHypergraph k V} {F₁ : SimpleGraph W₁}
    {F₂ : SimpleGraph W₂} (h : H.ContainsBerge F₂) (c : SimpleGraph.Copy F₁ F₂) :
    H.ContainsBerge F₁ := let ⟨b⟩ := h; ⟨b.compCopy c⟩

/-- `ContainsBerge` is invariant under graph and hypergraph isomorphisms. -/
theorem containsBerge_congr {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eF : F₁ ≃g F₂) (eH : H₁.Iso H₂) : H₁.ContainsBerge F₁ ↔ H₂.ContainsBerge F₂ :=
  ⟨fun ⟨b⟩ ↦ ⟨b.mapIso eF eH⟩, fun ⟨b⟩ ↦ ⟨b.mapIso eF.symm eH.symm⟩⟩

/-- Hypergraph isomorphisms preserve `ContainsBerge`. -/
theorem Iso.containsBerge_iff {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eH : H₁.Iso H₂) {F : SimpleGraph W} : H₁.ContainsBerge F ↔ H₂.ContainsBerge F :=
  containsBerge_congr SimpleGraph.Iso.refl eH

/-- `H` is **Berge-`F`-free** if `H` contains no Berge copy of `F`. -/
def IsBergeFree (H : UniformHypergraph k V) (F : SimpleGraph W) : Prop := ¬ H.ContainsBerge F

lemma isBergeFree_def (H : UniformHypergraph k V) (F : SimpleGraph W) :
    H.IsBergeFree F = ¬ H.ContainsBerge F := by rfl

@[simp, grind =] lemma isBergeFree_iff {H : UniformHypergraph k V} {F : SimpleGraph W} :
    H.IsBergeFree F ↔ ¬ H.ContainsBerge F := by rfl

lemma IsBergeFree.anti_edges {H H' : UniformHypergraph k V} {F : SimpleGraph W}
    (h : H'.IsBergeFree F) (hsub : H.edges ⊆ H'.edges) : H.IsBergeFree F :=
  fun hH ↦ h (hH.mono_edges hsub)

/-- Hypergraph isomorphisms preserve `IsBergeFree`. -/
theorem Iso.isBergeFree_iff {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eH : H₁.Iso H₂) {F : SimpleGraph W} : H₁.IsBergeFree F ↔ H₂.IsBergeFree F :=
  not_congr eH.containsBerge_iff

/-- Whenever `F ≠ ⊥`, the empty `k`-uniform hypergraph on any vertex type is Berge-`F`-free. -/
theorem isBergeFree_empty_of_ne_bot {F : SimpleGraph W} (hF : F ≠ ⊥) :
    (empty k V).IsBergeFree F := by
  rintro ⟨b⟩; rcases SimpleGraph.edgeSet_nonempty.mpr hF with ⟨e, he⟩
  have hmem : (b.toEdge ⟨e, he⟩).val ∈ (empty k V).edges := (b.toEdge ⟨e, he⟩).property
  simp at hmem

/-- `H` is an **exact Berge copy** of `F` if some `b : BergeCopy F H` has bijective `b.toEdge`. -/
def IsExactBerge (H : UniformHypergraph k V) (F : SimpleGraph W) : Prop :=
  ∃ b : BergeCopy F H, Function.Bijective b.toEdge

lemma isExactBerge_def (H : UniformHypergraph k V) (F : SimpleGraph W) :
    H.IsExactBerge F = ∃ b : BergeCopy F H, Function.Bijective b.toEdge := by rfl

@[grind =] lemma isExactBerge_iff {H : UniformHypergraph k V} {F : SimpleGraph W} :
    H.IsExactBerge F ↔ ∃ b : BergeCopy F H, Function.Bijective b.toEdge := by rfl

lemma IsExactBerge.containsBerge {H : UniformHypergraph k V} {F : SimpleGraph W}
    (h : H.IsExactBerge F) : H.ContainsBerge F := let ⟨b, _⟩ := h; ⟨b⟩

/-- `IsExactBerge` is invariant under graph and hypergraph isomorphisms. -/
theorem isExactBerge_congr {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eF : F₁ ≃g F₂) (eH : H₁.Iso H₂) : H₁.IsExactBerge F₁ ↔ H₂.IsExactBerge F₂ :=
  ⟨fun ⟨b, hbij⟩ ↦ ⟨b.mapIso eF eH,
      eH.edgeEquiv.bijective.comp (hbij.comp (graphIsoEdgeEquiv eF).symm.bijective)⟩,
    fun ⟨b, hbij⟩ ↦ ⟨b.mapIso eF.symm eH.symm,
      eH.symm.edgeEquiv.bijective.comp (hbij.comp (graphIsoEdgeEquiv eF.symm).symm.bijective)⟩⟩

/-- On a finite graph `F`, `H` is an exact Berge copy of `F` iff `H` contains a Berge copy of `F`
and `#H.edges = Nat.card F.edgeSet`. -/
theorem isExactBerge_iff_containsBerge_and_card_edges [Finite W] {H : UniformHypergraph k V}
    {F : SimpleGraph W} :
    H.IsExactBerge F ↔ H.ContainsBerge F ∧ #H.edges = Nat.card F.edgeSet := by
  have : Fintype F.edgeSet := Fintype.ofFinite _
  refine ⟨fun ⟨b, hbij⟩ ↦ ⟨⟨b⟩, ?_⟩, fun ⟨⟨b⟩, hcard⟩ ↦ ⟨b, ?_⟩⟩
  · simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
      Nat.card_congr (Equiv.ofBijective b.toEdge hbij).symm
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨b.toEdge.injective,
      by simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard.symm⟩

/-- On a finite graph `F`, `H` contains a Berge copy of `F` iff some spanning subhypergraph `H'`
of `H` is an exact Berge copy of `F`. -/
theorem containsBerge_iff_exists_sub_isExactBerge [Finite W] {H : UniformHypergraph k V}
    {F : SimpleGraph W} :
    H.ContainsBerge F ↔
      ∃ H' : UniformHypergraph k V, H'.edges ⊆ H.edges ∧ H'.IsExactBerge F := by
  refine ⟨fun ⟨b⟩ ↦ ?_, fun ⟨_, hsub, hex⟩ ↦ hex.containsBerge.mono_edges hsub⟩
  classical
  have : Fintype F.edgeSet := Fintype.ofFinite _
  let H' := imageSubhypergraph H b.toEdge
  have hsub : H'.edges ⊆ H.edges := fun _ hf ↦ by
    rcases mem_image.mp hf with ⟨e, _, rfl⟩; exact (b.toEdge e).property
  let b' : BergeCopy F H' :=
    { toVert := b.toVert
      toEdge := ⟨fun e ↦ ⟨(b.toEdge e).val, mem_image.mpr ⟨e, mem_univ e, rfl⟩⟩,
        fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))⟩
      mem_toEdge := fun e _ hw ↦ b.mem_toEdge e hw }
  refine ⟨H', hsub, b', b'.toEdge.injective, fun ⟨_, hf⟩ ↦ ?_⟩
  rcases mem_image.mp hf with ⟨e, _, rfl⟩; exact ⟨e, Subtype.ext rfl⟩

private def expansionEdge [DecidableEq W] (F : SimpleGraph W) (k : ℕ) (e : F.edgeSet) :
    Finset (W ⊕ F.edgeSet × Fin (k - 2)) :=
  e.val.toFinset.map Function.Embedding.inl ∪
    univ.map ⟨fun i : Fin (k - 2) ↦ Sum.inr (e, i), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩

private lemma card_expansionEdge [DecidableEq W] {F : SimpleGraph W} {k : ℕ} (hk : 2 ≤ k)
    (e : F.edgeSet) : #(expansionEdge F k e) = k := by
  have h2 : #e.val.toFinset = 2 := by
    rcases e with ⟨e, he⟩
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [show s(u, v).toFinset = {u, v} by ext w; simp, card_pair (F.mem_edgeSet.mp huv).ne]
  have hdisj : Disjoint (e.val.toFinset.map Function.Embedding.inl)
      (univ.map ⟨fun i : Fin (k - 2) ↦ Sum.inr (e, i),
        fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2⟩) := by
    refine disjoint_left.mpr fun _ hx1 hx2 ↦ ?_
    rcases mem_map.mp hx1 with ⟨_, _, rfl⟩; rcases mem_map.mp hx2 with ⟨_, _, hEq⟩
    exact Sum.inr_ne_inl hEq
  rw [expansionEdge, card_union_of_disjoint hdisj, card_map, card_map, h2, card_univ,
    Fintype.card_fin]
  omega

private lemma expansionEdge_injective [DecidableEq W] (F : SimpleGraph W) (k : ℕ) :
    Function.Injective (expansionEdge F k) := fun e₁ e₂ hEq ↦ Subtype.ext (Sym2.ext fun w ↦ by
  have hiff : (Sum.inl w : W ⊕ F.edgeSet × Fin (k - 2)) ∈ expansionEdge F k e₁ ↔
      Sum.inl w ∈ expansionEdge F k e₂ := by rw [hEq]
  simpa [expansionEdge] using hiff)

/-- The **`k`-uniform expansion** `F⁺` of a finite simple graph `F` (`2 ≤ k`), obtained by adjoining
`k - 2` private vertices to each edge of `F`. -/
def expansionHypergraph [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (k : ℕ) (hk : 2 ≤ k) : UniformHypergraph k (W ⊕ F.edgeSet × Fin (k - 2)) where
  edges := univ.map ⟨expansionEdge F k, expansionEdge_injective F k⟩
  edge_card _ hf := by rcases mem_map.mp hf with ⟨e, _, rfl⟩; exact card_expansionEdge hk e

/-- The `k`-uniform expansion `F⁺` has `Fintype.card F.edgeSet` hyperedges. -/
theorem card_edges_expansionHypergraph [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (k : ℕ) (hk : 2 ≤ k) :
    #(expansionHypergraph F k hk).edges = Fintype.card F.edgeSet := by
  rw [expansionHypergraph, card_map, card_univ]

/-- The `k`-uniform expansion `F⁺` is an exact Berge copy of `F`. -/
theorem isExactBerge_expansionHypergraph [Fintype W] [DecidableEq W] (F : SimpleGraph W)
    [DecidableRel F.Adj] (k : ℕ) (hk : 2 ≤ k) :
    (expansionHypergraph F k hk).IsExactBerge F := by
  let f : F.edgeSet ↪ Finset (W ⊕ F.edgeSet × Fin (k - 2)) :=
    ⟨expansionEdge F k, expansionEdge_injective F k⟩
  let b : BergeCopy F (expansionHypergraph F k hk) :=
    { toVert := Function.Embedding.inl
      toEdge := ⟨fun e ↦ ⟨f e, mem_map.mpr ⟨e, mem_univ e, rfl⟩⟩,
        fun _ _ hEq ↦ f.injective (Subtype.mk.inj hEq)⟩
      mem_toEdge := fun e w hw ↦
        mem_union_left _ (mem_map.mpr ⟨w, Sym2.mem_toFinset.mpr hw, rfl⟩) }
  refine ⟨b, b.toEdge.injective, fun ⟨_, hg⟩ ↦ ?_⟩
  rcases mem_map.mp hg with ⟨e, _, rfl⟩; exact ⟨e, Subtype.ext rfl⟩

/-- `H` is **Berge-`F`-saturated** if `H` is Berge-`F`-free and inserting any missing `k`-element
hyperedge creates a Berge copy of `F`. -/
def IsBergeSaturated [DecidableEq V] (H : UniformHypergraph k V) (F : SimpleGraph W) : Prop :=
  H.IsBergeFree F ∧
    ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → (H.insertEdge e he).ContainsBerge F

lemma isBergeSaturated_def [DecidableEq V] (H : UniformHypergraph k V) (F : SimpleGraph W) :
    H.IsBergeSaturated F = (H.IsBergeFree F ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → (H.insertEdge e he).ContainsBerge F) := by rfl

@[grind =] lemma isBergeSaturated_iff [DecidableEq V] {H : UniformHypergraph k V}
    {F : SimpleGraph W} : H.IsBergeSaturated F ↔ H.IsBergeFree F ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges → (H.insertEdge e he).ContainsBerge F := by rfl

/-- Hypergraph isomorphisms preserve `IsBergeSaturated`. -/
theorem Iso.isBergeSaturated_iff [DecidableEq V] [DecidableEq V']
    {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'} (eH : H₁.Iso H₂)
    {F : SimpleGraph W} : H₁.IsBergeSaturated F ↔ H₂.IsBergeSaturated F :=
  ⟨iso_saturated_mp eH (fun eG ↦ eG.containsBerge_iff),
    iso_saturated_mp eH.symm (fun eG ↦ eG.containsBerge_iff)⟩

/-- Graph isomorphisms preserve `IsBergeSaturated`. -/
theorem isBergeSaturated_congr_right [DecidableEq V] {H : UniformHypergraph k V}
    {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂} (eF : F₁ ≃g F₂) :
    H.IsBergeSaturated F₁ ↔ H.IsBergeSaturated F₂ := by
  simp only [isBergeSaturated_iff, isBergeFree_iff]
  exact and_congr (not_congr (containsBerge_congr eF (Iso.refl H)))
    (forall₃_congr fun e he _ ↦ containsBerge_congr eF (Iso.refl (H.insertEdge e he)))

/-- **Greedy Berge saturation extension**: every Berge-`F`-free `k`-uniform hypergraph on a finite
vertex type `V` extends to a Berge-`F`-saturated `k`-uniform hypergraph on `V`. -/
theorem exists_subset_isBergeSaturated_of_isBergeFree [Finite V] [DecidableEq V]
    {H₀ : UniformHypergraph k V} {F : SimpleGraph W} (hfree : H₀.IsBergeFree F) :
    ∃ H : UniformHypergraph k V, H₀.edges ⊆ H.edges ∧ H.IsBergeSaturated F := by
  rcases exists_maximal_edges_of_prop (P := fun H ↦ H.IsBergeFree F) hfree with
    ⟨H, hsub, hHfree, hmax⟩
  exact ⟨H, hsub, hHfree, fun e he hnot ↦ by simpa [isBergeFree_iff] using hmax e he hnot⟩

/-- Whenever `F ≠ ⊥`, there exists a Berge-`F`-saturated `k`-uniform hypergraph on `Fin n`. -/
theorem exists_isBergeSaturated_of_ne_bot {F : SimpleGraph W} (hF : F ≠ ⊥) (k n : ℕ) :
    ∃ H : UniformHypergraph k (Fin n), H.IsBergeSaturated F :=
  let ⟨H, _, hsat⟩ := exists_subset_isBergeSaturated_of_isBergeFree (H₀ := empty k (Fin n))
    (isBergeFree_empty_of_ne_bot hF)
  ⟨H, hsat⟩

/-- The **Berge saturation number** $\mathrm{sat}_k(n, \mathrm{Berge}\text{-}F)$: the minimum
number of hyperedges in a Berge-`F`-saturated `k`-uniform hypergraph on `Fin n`. -/
noncomputable def bergeSaturationNumber (k n : ℕ) (F : SimpleGraph W) : ℕ :=
  sInf {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsBergeSaturated F ∧ #H.edges = m}

lemma bergeSaturationNumber_def (k n : ℕ) (F : SimpleGraph W) : bergeSaturationNumber k n F =
    sInf {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsBergeSaturated F ∧ #H.edges = m} := by rfl

/-- The **Berge extremal number** $\mathrm{ex}_k(n, \mathrm{Berge}\text{-}F)$: the maximum number
of hyperedges in a Berge-`F`-free `k`-uniform hypergraph on `Fin n`. -/
noncomputable def bergeExtremalNumber (k n : ℕ) (F : SimpleGraph W) : ℕ :=
  sSup {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsBergeFree F ∧ #H.edges = m}

lemma bergeExtremalNumber_def (k n : ℕ) (F : SimpleGraph W) : bergeExtremalNumber k n F =
    sSup {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsBergeFree F ∧ #H.edges = m} := by rfl

lemma bergeSaturationNumber_le_of_isBergeSaturated {n : ℕ} {H : UniformHypergraph k (Fin n)}
    {F : SimpleGraph W} (hsat : H.IsBergeSaturated F) : bergeSaturationNumber k n F ≤ #H.edges :=
  Nat.sInf_le ⟨H, hsat, rfl⟩

lemma card_edges_le_bergeExtremalNumber {n : ℕ} {H : UniformHypergraph k (Fin n)}
    {F : SimpleGraph W} (hfree : H.IsBergeFree F) : #H.edges ≤ bergeExtremalNumber k n F :=
  le_csSup ⟨n.choose k, by rintro _ ⟨G, _, rfl⟩; simpa using G.card_edges_le⟩ ⟨H, hfree, rfl⟩

/-- Isomorphic graphs have the same Berge saturation number. -/
theorem bergeSaturationNumber_congr (k n : ℕ) {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (eF : F₁ ≃g F₂) : bergeSaturationNumber k n F₁ = bergeSaturationNumber k n F₂ := by
  rw [bergeSaturationNumber_def, bergeSaturationNumber_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ isBergeSaturated_congr_right eF

/-- Every Berge saturation number on `Fin n` is at most `n.choose k`. -/
theorem bergeSaturationNumber_le_choose (k n : ℕ) (F : SimpleGraph W) :
    bergeSaturationNumber k n F ≤ n.choose k := by
  by_cases hne : ∃ H : UniformHypergraph k (Fin n), H.IsBergeSaturated F
  · rcases hne with ⟨H, hsat⟩
    exact (bergeSaturationNumber_le_of_isBergeSaturated hsat).trans (by simpa using H.card_edges_le)
  · have hemp : {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
        H.IsBergeSaturated F ∧ #H.edges = m} = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, hsat, _⟩; exact hne ⟨H, hsat⟩
    rw [bergeSaturationNumber_def, hemp, Nat.sInf_empty]; exact Nat.zero_le _

/-- Whenever `F ≠ ⊥`, the Berge saturation number does not exceed the Berge extremal number. -/
theorem bergeSaturationNumber_le_extremalNumber (k n : ℕ) {F : SimpleGraph W} (hF : F ≠ ⊥) :
    bergeSaturationNumber k n F ≤ bergeExtremalNumber k n F := by
  rcases exists_isBergeSaturated_of_ne_bot hF k n with ⟨H, hsat⟩
  exact (bergeSaturationNumber_le_of_isBergeSaturated hsat).trans
    (card_edges_le_bergeExtremalNumber hsat.1)

/-- **Isolated-vertex invariance of `ContainsBerge`**: when `Nat.card W ≤ Nat.card V` (on finite
types `W` and `V`), `H.ContainsBerge F ↔ H.ContainsBerge (F.induce F.support)`. -/
theorem containsBerge_induce_support_iff [Finite W] [Finite V] {H : UniformHypergraph k V}
    {F : SimpleGraph W} (hcard : Nat.card W ≤ Nat.card V) :
    H.ContainsBerge F ↔ H.ContainsBerge (F.induce F.support) := by
  refine ⟨fun h ↦ h.of_copy (SimpleGraph.Copy.induce F F.support), fun ⟨b⟩ ↦ ?_⟩
  classical
  have : Fintype W := Fintype.ofFinite W
  have : Fintype V := Fintype.ofFinite V
  have hcompl_le : Fintype.card {w : W // w ∉ F.support} ≤
      Fintype.card {v : V // v ∉ Set.range b.toVert} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    have hR : Fintype.card {v : V // v ∈ Set.range b.toVert} =
        Fintype.card {w : W // w ∈ F.support} :=
      (Fintype.card_congr (Equiv.ofInjective b.toVert b.toVert.injective)).symm
    have hWV : Fintype.card W ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using hcard
    omega
  rcases Function.Embedding.nonempty_of_card_le hcompl_le with ⟨rest⟩
  let toVert : W ↪ V :=
    ⟨fun w ↦ if hw : w ∈ F.support then b.toVert ⟨w, hw⟩ else (rest ⟨w, hw⟩).val, by
      intro w₁ w₂ hEq
      by_cases h1 : w₁ ∈ F.support <;> by_cases h2 : w₂ ∈ F.support
      · simp only [h1, h2, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (b.toVert.injective hEq)
      · simp only [h1, h2, ↓reduceDIte] at hEq; exact absurd ⟨⟨w₁, h1⟩, hEq⟩
          (rest ⟨w₂, h2⟩).property
      · simp only [h1, h2, ↓reduceDIte] at hEq; exact absurd ⟨⟨w₂, h2⟩, hEq.symm⟩
          (rest ⟨w₁, h1⟩).property
      · simp only [h1, h2, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (rest.injective (Subtype.ext hEq))⟩
  let eEquiv := edgeEquivInduceSupport F
  refine ⟨{ toVert := toVert, toEdge := eEquiv.symm.toEmbedding.trans b.toEdge,
            mem_toEdge := fun e w hw ↦ ?_ }⟩
  have hsupp : w ∈ F.support := by
    rcases e with ⟨e, he⟩
    refine Sym2.ind (fun u v huv hmem ↦ ?_) e he hw
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact (F.mem_edgeSet.mp huv).mem_support_left
    · exact (F.mem_edgeSet.mp huv).mem_support_right
  have he_eq : Sym2.map Subtype.val (eEquiv.symm e).val = e.val :=
    congrArg Subtype.val (eEquiv.apply_symm_apply e)
  rcases Sym2.mem_map.mp (he_eq.symm ▸ hw) with ⟨u, hu, huw⟩
  have htv : toVert w = b.toVert u := by
    rw [show u = ⟨w, hsupp⟩ from Subtype.ext huw]
    change (if hw : w ∈ F.support then b.toVert ⟨w, hw⟩ else (rest ⟨w, hw⟩).val) = _
    simp [hsupp]
  rw [htv]; exact b.mem_toEdge (eEquiv.symm e) hu

/-- **Isolated-vertex invariance of `IsBergeSaturated`**: when `Nat.card W ≤ Nat.card V`,
`H.IsBergeSaturated F ↔ H.IsBergeSaturated (F.induce F.support)`. -/
theorem isBergeSaturated_induce_support_iff [Finite W] [Finite V] [DecidableEq V]
    {H : UniformHypergraph k V} {F : SimpleGraph W} (hcard : Nat.card W ≤ Nat.card V) :
    H.IsBergeSaturated F ↔ H.IsBergeSaturated (F.induce F.support) := by
  simp only [isBergeSaturated_iff, isBergeFree_iff]
  exact and_congr (not_congr (containsBerge_induce_support_iff hcard))
    (forall₃_congr fun _ _ _ ↦ containsBerge_induce_support_iff hcard)

/-- For `Nat.card W ≤ n`, deleting isolated vertices of `F` preserves
`bergeSaturationNumber k n F`. -/
theorem bergeSaturationNumber_eq_induce_support_of_le [Finite W] (k : ℕ) {n : ℕ}
    (hn : Nat.card W ≤ n) (F : SimpleGraph W) :
    bergeSaturationNumber k n F = bergeSaturationNumber k n (F.induce F.support) := by
  rw [bergeSaturationNumber_def, bergeSaturationNumber_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq]
  have hcard : Nat.card W ≤ Nat.card (Fin n) := by simpa using hn
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ isBergeSaturated_induce_support_iff hcard

/-- Linear asymptotic growth `sat_k(n, Berge-F) = O(n)` is invariant under deleting isolated
vertices of a finite graph `F`. -/
theorem bergeSaturationNumber_isBigO_induce_support_iff [Finite W] (k : ℕ) (F : SimpleGraph W) :
    ((fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ↔
      ((fun n ↦ (bergeSaturationNumber k n (F.induce F.support) : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ))) := by
  have hev : (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =ᶠ[Filter.atTop]
      (fun n ↦ (bergeSaturationNumber k n (F.induce F.support) : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (Nat.card W)] with n hn
    rw [bergeSaturationNumber_eq_induce_support_of_le k hn F]
  exact Asymptotics.isBigO_congr hev Filter.EventuallyEq.rfl

/-- For uniformity `k ≤ 1`, `bergeSaturationNumber k n F` grows at most linearly in `n`. -/
theorem bergeSaturationNumber_isBigO_of_le_one {k : ℕ} (hk : k ≤ 1) (F : SimpleGraph W) :
    (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hle : bergeSaturationNumber k n F ≤ n := by
    have hch := bergeSaturationNumber_le_choose k n F
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [Nat.choose_zero_right] at hch; omega
    · rwa [Nat.choose_one_right] at hch
  rw [Real.norm_natCast, Real.norm_natCast, one_mul]; exact_mod_cast hle

/-- For `1 ≤ k`, `sat_k(n, Berge-F) = O(n)` holds iff there exists `C : ℕ` such that
`bergeSaturationNumber k n F ≤ C * n` for every `n : ℕ`. -/
theorem bergeSaturationNumber_isBigO_iff_exists_le_mul {k : ℕ} (hk : 1 ≤ k) (F : SimpleGraph W) :
    ((fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ↔
      ∃ C : ℕ, ∀ n : ℕ, bergeSaturationNumber k n F ≤ C * n := by
  constructor
  · intro hO
    rw [Asymptotics.isBigO_iff] at hO; rcases hO with ⟨c, hc⟩
    rw [Filter.eventually_atTop] at hc; rcases hc with ⟨N, hN⟩
    let M : ℕ := max ⌈c⌉₊ ((range N).sup (fun m ↦ bergeSaturationNumber k m F))
    refine ⟨M, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 : bergeSaturationNumber k 0 F ≤ 0 := by
        simpa [Nat.choose_eq_zero_of_lt hk] using bergeSaturationNumber_le_choose k 0 F
      exact h0.trans (Nat.zero_le _)
    · by_cases hn : N ≤ n
      · have hreal := hN n hn
        rw [Real.norm_natCast, Real.norm_natCast] at hreal
        have hcM : c ≤ (M : ℝ) := (Nat.le_ceil c).trans (by exact_mod_cast le_max_left _ _)
        exact_mod_cast hreal.trans (mul_le_mul_of_nonneg_right hcM (Nat.cast_nonneg n))
      · have hsup : bergeSaturationNumber k n F ≤ M :=
          (le_sup (f := fun m ↦ bergeSaturationNumber k m F)
            (mem_range.mpr (Nat.lt_of_not_ge hn))).trans (le_max_right _ _)
        exact hsup.trans (Nat.le_mul_of_pos_right M hpos)
  · rintro ⟨C, hC⟩
    refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_natCast, Real.norm_natCast]; exact_mod_cast hC n

end GraphBerge

/-! ### General and higher-uniformity Berge hypergraph copies and saturation conjecture -/

section HypergraphBerge

variable {k : ℕ} {V V' W W₁ W₂ : Type*}

/-- A **Berge hypergraph copy** of a general hypergraph `F : Hypergraph W` inside a `k`-uniform
hypergraph `H : UniformHypergraph k V`: injective vertex and hyperedge maps preserving incidence. -/
@[ext] structure BergeHypergraphCopy (F : Hypergraph W) (H : UniformHypergraph k V) where
  /-- Injection sending the vertices of `F` into `V`. -/
  toVert : V(F) ↪ V
  /-- Injection assigning a distinct hyperedge of `H` to each hyperedge of `F`. -/
  toEdge : E(F) ↪ H.edges
  /-- Incidence preservation: if `w ∈ e`, then `toVert w ∈ toEdge e`. -/
  mem_toEdge : ∀ (e : E(F)) (w : V(F)), w.val ∈ e.val → toVert w ∈ (toEdge e).val

/-- Push a Berge hypergraph copy forward along an inclusion `H.edges ⊆ H'.edges`. -/
def BergeHypergraphCopy.mapEdgesSubset {F : Hypergraph W} {H H' : UniformHypergraph k V}
    (b : BergeHypergraphCopy F H) (hsub : H.edges ⊆ H'.edges) : BergeHypergraphCopy F H' where
  toVert := b.toVert
  toEdge := ⟨fun e ↦ ⟨(b.toEdge e).val, hsub (b.toEdge e).property⟩,
    fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))⟩
  mem_toEdge e w hw := b.mem_toEdge e w hw

/-- Push a Berge hypergraph copy forward along a host hypergraph isomorphism `eH : H.Iso H'`. -/
def BergeHypergraphCopy.mapIsoHost {F : Hypergraph W} {H : UniformHypergraph k V}
    {H' : UniformHypergraph k V'} (b : BergeHypergraphCopy F H) (eH : H.Iso H') :
    BergeHypergraphCopy F H' where
  toVert := b.toVert.trans eH.toEquiv.toEmbedding
  toEdge := b.toEdge.trans eH.edgeEquiv.toEmbedding
  mem_toEdge e w hw := mem_map.mpr ⟨b.toVert w, b.mem_toEdge e w hw, rfl⟩

/-- `H` **contains a Berge hypergraph copy** of `F` if `BergeHypergraphCopy F H` is nonempty. -/
def ContainsBergeHypergraph (H : UniformHypergraph k V) (F : Hypergraph W) : Prop :=
  Nonempty (BergeHypergraphCopy F H)

lemma containsBergeHypergraph_def (H : UniformHypergraph k V) (F : Hypergraph W) :
    H.ContainsBergeHypergraph F = Nonempty (BergeHypergraphCopy F H) := by rfl

@[grind =] lemma containsBergeHypergraph_iff {H : UniformHypergraph k V} {F : Hypergraph W} :
    H.ContainsBergeHypergraph F ↔ Nonempty (BergeHypergraphCopy F H) := by rfl

lemma ContainsBergeHypergraph.mono_edges {H H' : UniformHypergraph k V} {F : Hypergraph W}
    (h : H.ContainsBergeHypergraph F) (hsub : H.edges ⊆ H'.edges) :
    H'.ContainsBergeHypergraph F := let ⟨b⟩ := h; ⟨b.mapEdgesSubset hsub⟩

/-- Host hypergraph isomorphisms preserve `ContainsBergeHypergraph`. -/
theorem Iso.containsBergeHypergraph_iff {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eH : H₁.Iso H₂) {F : Hypergraph W} :
    H₁.ContainsBergeHypergraph F ↔ H₂.ContainsBergeHypergraph F :=
  ⟨fun ⟨b⟩ ↦ ⟨b.mapIsoHost eH⟩, fun ⟨b⟩ ↦ ⟨b.mapIsoHost eH.symm⟩⟩

/-- `H` is **Berge-`F`-free** for a hypergraph pattern `F` if `H` contains no Berge copy of `F`. -/
def IsBergeHypergraphFree (H : UniformHypergraph k V) (F : Hypergraph W) : Prop :=
  ¬ H.ContainsBergeHypergraph F

lemma isBergeHypergraphFree_def (H : UniformHypergraph k V) (F : Hypergraph W) :
    H.IsBergeHypergraphFree F = ¬ H.ContainsBergeHypergraph F := by rfl

@[simp, grind =] lemma isBergeHypergraphFree_iff {H : UniformHypergraph k V} {F : Hypergraph W} :
    H.IsBergeHypergraphFree F ↔ ¬ H.ContainsBergeHypergraph F := by rfl

lemma IsBergeHypergraphFree.anti_edges {H H' : UniformHypergraph k V} {F : Hypergraph W}
    (h : H'.IsBergeHypergraphFree F) (hsub : H.edges ⊆ H'.edges) : H.IsBergeHypergraphFree F :=
  fun hH ↦ h (hH.mono_edges hsub)

/-- Host hypergraph isomorphisms preserve `IsBergeHypergraphFree`. -/
theorem Iso.isBergeHypergraphFree_iff {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'}
    (eH : H₁.Iso H₂) {F : Hypergraph W} :
    H₁.IsBergeHypergraphFree F ↔ H₂.IsBergeHypergraphFree F :=
  not_congr eH.containsBergeHypergraph_iff

/-- Whenever `E(F)` is nonempty, the empty `k`-uniform hypergraph is Berge-`F`-free. -/
theorem isBergeHypergraphFree_empty_of_edgeSet_nonempty {F : Hypergraph W}
    (hF : E(F).Nonempty) : (empty k V).IsBergeHypergraphFree F := by
  rintro ⟨b⟩; rcases hF with ⟨e, he⟩
  have hmem : (b.toEdge ⟨e, he⟩).val ∈ (empty k V).edges := (b.toEdge ⟨e, he⟩).property
  simp at hmem

/-- `H` is an **exact Berge hypergraph copy** of `F` if some `b : BergeHypergraphCopy F H` has
bijective `b.toEdge`. -/
def IsExactBergeHypergraph (H : UniformHypergraph k V) (F : Hypergraph W) : Prop :=
  ∃ b : BergeHypergraphCopy F H, Function.Bijective b.toEdge

lemma isExactBergeHypergraph_def (H : UniformHypergraph k V) (F : Hypergraph W) :
    H.IsExactBergeHypergraph F = ∃ b : BergeHypergraphCopy F H, Function.Bijective b.toEdge := by
  rfl

@[grind =] lemma isExactBergeHypergraph_iff {H : UniformHypergraph k V} {F : Hypergraph W} :
    H.IsExactBergeHypergraph F ↔ ∃ b : BergeHypergraphCopy F H, Function.Bijective b.toEdge := by
  rfl

lemma IsExactBergeHypergraph.containsBergeHypergraph {H : UniformHypergraph k V}
    {F : Hypergraph W} (h : H.IsExactBergeHypergraph F) : H.ContainsBergeHypergraph F :=
  let ⟨b, _⟩ := h; ⟨b⟩

/-- When `E(F)` is finite, `H` is an exact Berge hypergraph copy of `F` iff `H` contains a Berge
hypergraph copy of `F` and `#H.edges = E(F).ncard`. -/
theorem isExactBergeHypergraph_iff_contains_and_card_eq {H : UniformHypergraph k V}
    {F : Hypergraph W} (hE : E(F).Finite) :
    H.IsExactBergeHypergraph F ↔ H.ContainsBergeHypergraph F ∧ #H.edges = E(F).ncard := by
  have : Fintype E(F) := hE.fintype
  refine ⟨fun ⟨b, hbij⟩ ↦ ⟨⟨b⟩, ?_⟩, fun ⟨⟨b⟩, hcard⟩ ↦ ⟨b, ?_⟩⟩
  · simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
      Nat.card_congr (Equiv.ofBijective b.toEdge hbij).symm
  · rw [Fintype.bijective_iff_injective_and_card]
    have hEcard : Fintype.card E(F) = E(F).ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact ⟨b.toEdge.injective, by simpa [Fintype.card_coe, hEcard] using hcard.symm⟩

/-- When `E(F)` is finite, `H` contains a Berge hypergraph copy of `F` iff some spanning
subhypergraph `H'` of `H` is an exact Berge hypergraph copy of `F`. -/
theorem containsBergeHypergraph_iff_exists_sub_isExactBergeHypergraph {H : UniformHypergraph k V}
    {F : Hypergraph W} (hE : E(F).Finite) :
    H.ContainsBergeHypergraph F ↔
      ∃ H' : UniformHypergraph k V, H'.edges ⊆ H.edges ∧ H'.IsExactBergeHypergraph F := by
  refine ⟨fun ⟨b⟩ ↦ ?_, fun ⟨_, hsub, hex⟩ ↦ hex.containsBergeHypergraph.mono_edges hsub⟩
  classical
  have : Fintype E(F) := hE.fintype
  let H' := imageSubhypergraph H b.toEdge
  have hsub : H'.edges ⊆ H.edges := fun _ hf ↦ by
    rcases mem_image.mp hf with ⟨e, _, rfl⟩; exact (b.toEdge e).property
  let b' : BergeHypergraphCopy F H' :=
    { toVert := b.toVert
      toEdge := ⟨fun e ↦ ⟨(b.toEdge e).val, mem_image.mpr ⟨e, mem_univ e, rfl⟩⟩,
        fun _ _ hEq ↦ b.toEdge.injective (Subtype.ext (Subtype.mk.inj hEq))⟩
      mem_toEdge := fun e w hw ↦ b.mem_toEdge e w hw }
  refine ⟨H', hsub, b', b'.toEdge.injective, fun ⟨_, hf⟩ ↦ ?_⟩
  rcases mem_image.mp hf with ⟨e, _, rfl⟩; exact ⟨e, Subtype.ext rfl⟩

/-- `H` is **Berge-`F`-saturated** for a general hypergraph `F` if `H` is Berge-`F`-free and
inserting any missing `k`-element hyperedge creates a Berge hypergraph copy of `F`. -/
def IsBergeHypergraphSaturated [DecidableEq V] (H : UniformHypergraph k V)
    (F : Hypergraph W) : Prop :=
  H.IsBergeHypergraphFree F ∧ ∀ (e : Finset V) (he : #e = k), e ∉ H.edges →
    (H.insertEdge e he).ContainsBergeHypergraph F

lemma isBergeHypergraphSaturated_def [DecidableEq V] (H : UniformHypergraph k V)
    (F : Hypergraph W) : H.IsBergeHypergraphSaturated F = (H.IsBergeHypergraphFree F ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges →
        (H.insertEdge e he).ContainsBergeHypergraph F) := by rfl

@[grind =] lemma isBergeHypergraphSaturated_iff [DecidableEq V] {H : UniformHypergraph k V}
    {F : Hypergraph W} : H.IsBergeHypergraphSaturated F ↔ H.IsBergeHypergraphFree F ∧
      ∀ (e : Finset V) (he : #e = k), e ∉ H.edges →
        (H.insertEdge e he).ContainsBergeHypergraph F := by rfl

/-- Host hypergraph isomorphisms preserve `IsBergeHypergraphSaturated`. -/
theorem Iso.isBergeHypergraphSaturated_iff [DecidableEq V] [DecidableEq V']
    {H₁ : UniformHypergraph k V} {H₂ : UniformHypergraph k V'} (eH : H₁.Iso H₂)
    {F : Hypergraph W} : H₁.IsBergeHypergraphSaturated F ↔ H₂.IsBergeHypergraphSaturated F :=
  ⟨iso_saturated_mp eH (fun eG ↦ eG.containsBergeHypergraph_iff),
    iso_saturated_mp eH.symm (fun eG ↦ eG.containsBergeHypergraph_iff)⟩

/-- **Greedy Berge hypergraph saturation extension**: every Berge-`F`-free `k`-uniform hypergraph on
a finite vertex type `V` extends to a Berge-`F`-saturated `k`-uniform hypergraph on `V`. -/
theorem exists_subset_isBergeHypergraphSaturated_of_isBergeHypergraphFree [Finite V]
    [DecidableEq V] {H₀ : UniformHypergraph k V} {F : Hypergraph W}
    (hfree : H₀.IsBergeHypergraphFree F) :
    ∃ H : UniformHypergraph k V, H₀.edges ⊆ H.edges ∧ H.IsBergeHypergraphSaturated F := by
  rcases exists_maximal_edges_of_prop (P := fun H ↦ H.IsBergeHypergraphFree F) hfree with
    ⟨H, hsub, hHfree, hmax⟩
  exact ⟨H, hsub, hHfree, fun e he hnot ↦ by simpa [isBergeHypergraphFree_iff] using hmax e he hnot⟩

/-- Whenever `E(F)` is nonempty, there exists a Berge-`F`-saturated `k`-uniform hypergraph on
`Fin n`. -/
theorem exists_isBergeHypergraphSaturated_of_edgeSet_nonempty {F : Hypergraph W}
    (hF : E(F).Nonempty) (k n : ℕ) :
    ∃ H : UniformHypergraph k (Fin n), H.IsBergeHypergraphSaturated F :=
  let ⟨H, _, hsat⟩ := exists_subset_isBergeHypergraphSaturated_of_isBergeHypergraphFree
    (H₀ := empty k (Fin n)) (isBergeHypergraphFree_empty_of_edgeSet_nonempty hF)
  ⟨H, hsat⟩

/-- The **Berge hypergraph saturation number** $\mathrm{sat}_k(n, \mathrm{Berge}\text{-}F)$ for a
general hypergraph pattern `F : Hypergraph W`. -/
noncomputable def bergeHypergraphSaturationNumber (k n : ℕ) (F : Hypergraph W) : ℕ :=
  sInf {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsBergeHypergraphSaturated F ∧ #H.edges = m}

lemma bergeHypergraphSaturationNumber_def (k n : ℕ) (F : Hypergraph W) :
    bergeHypergraphSaturationNumber k n F = sInf {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
      H.IsBergeHypergraphSaturated F ∧ #H.edges = m} := by rfl

/-- The **Berge hypergraph extremal number** $\mathrm{ex}_k(n, \mathrm{Berge}\text{-}F)$ for a
general hypergraph pattern `F : Hypergraph W`. -/
noncomputable def bergeHypergraphExtremalNumber (k n : ℕ) (F : Hypergraph W) : ℕ :=
  sSup {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsBergeHypergraphFree F ∧ #H.edges = m}

lemma bergeHypergraphExtremalNumber_def (k n : ℕ) (F : Hypergraph W) :
    bergeHypergraphExtremalNumber k n F = sSup {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
      H.IsBergeHypergraphFree F ∧ #H.edges = m} := by rfl

lemma bergeHypergraphSaturationNumber_le_of_isBergeHypergraphSaturated {n : ℕ}
    {H : UniformHypergraph k (Fin n)} {F : Hypergraph W}
    (hsat : H.IsBergeHypergraphSaturated F) : bergeHypergraphSaturationNumber k n F ≤ #H.edges :=
  Nat.sInf_le ⟨H, hsat, rfl⟩

lemma card_edges_le_bergeHypergraphExtremalNumber {n : ℕ} {H : UniformHypergraph k (Fin n)}
    {F : Hypergraph W} (hfree : H.IsBergeHypergraphFree F) :
    #H.edges ≤ bergeHypergraphExtremalNumber k n F :=
  le_csSup ⟨n.choose k, by rintro _ ⟨G, _, rfl⟩; simpa using G.card_edges_le⟩ ⟨H, hfree, rfl⟩

/-- If every Berge-`F`-free `k`-uniform hypergraph on `Fin n` has at most `M` hyperedges, then
`bergeHypergraphExtremalNumber k n F ≤ M`. -/
theorem bergeHypergraphExtremalNumber_le_of_forall {n M : ℕ} {F : Hypergraph W}
    (hM : ∀ H : UniformHypergraph k (Fin n), H.IsBergeHypergraphFree F → #H.edges ≤ M) :
    bergeHypergraphExtremalNumber k n F ≤ M :=
  csSup_le' fun _ ⟨H, hfree, hEq⟩ ↦ hEq ▸ hM H hfree

/-- Whenever `E(F)` is nonempty, `bergeHypergraphSaturationNumber k n F` does not exceed
`bergeHypergraphExtremalNumber k n F`. -/
theorem bergeHypergraphSaturationNumber_le_extremalNumber (k n : ℕ) {F : Hypergraph W}
    (hF : E(F).Nonempty) :
    bergeHypergraphSaturationNumber k n F ≤ bergeHypergraphExtremalNumber k n F := by
  rcases exists_isBergeHypergraphSaturated_of_edgeSet_nonempty hF k n with ⟨H, hsat⟩
  exact (bergeHypergraphSaturationNumber_le_of_isBergeHypergraphSaturated hsat).trans
    (card_edges_le_bergeHypergraphExtremalNumber hsat.1)

/-- Whenever `E(F)` is nonempty, `bergeHypergraphSaturationNumber k n F` is attained by an actual
Berge-`F`-saturated `k`-uniform hypergraph on `Fin n`. -/
theorem exists_isBergeHypergraphSaturated_card_eq_saturationNumber {F : Hypergraph W}
    (hF : E(F).Nonempty) (k n : ℕ) :
    ∃ H : UniformHypergraph k (Fin n),
      H.IsBergeHypergraphSaturated F ∧ #H.edges = bergeHypergraphSaturationNumber k n F := by
  rcases exists_isBergeHypergraphSaturated_of_edgeSet_nonempty hF k n with ⟨H₀, hsat₀⟩
  exact Nat.sInf_mem (s := {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
    H.IsBergeHypergraphSaturated F ∧ #H.edges = m}) ⟨#H₀.edges, H₀, hsat₀, rfl⟩

private def BergeHypergraphCopy.mapIsoUniformPattern {r : ℕ} {F₁ : UniformHypergraph r W₁}
    {F₂ : UniformHypergraph r W₂} {H : UniformHypergraph k V}
    (b : BergeHypergraphCopy F₁.toHypergraph H) (eF : F₁.Iso F₂) :
    BergeHypergraphCopy F₂.toHypergraph H where
  toVert :=
    ((toHypergraphVertexEquiv F₂).trans (eF.symm.toEquiv.trans
      (toHypergraphVertexEquiv F₁).symm)).toEmbedding.trans b.toVert
  toEdge :=
    ⟨fun ⟨s, hs⟩ ↦ b.toEdge ⟨eF.symm '' s, by
        rw [F₂.toHypergraph_edgeSet] at hs; rcases hs with ⟨f, hf, hfe⟩
        rw [F₁.toHypergraph_edgeSet]
        refine ⟨f.map eF.symm.toEquiv.toEmbedding, eF.symm.map_mem_edges_iff.mpr hf, ?_⟩
        rw [Finset.coe_map, ← hfe]; rfl⟩,
      fun _ _ hEq ↦ Subtype.ext (Set.image_injective.mpr eF.symm.injective
        (congrArg Subtype.val (b.toEdge.injective hEq)))⟩
  mem_toEdge := fun ⟨_, _⟩ w hw ↦
    b.mem_toEdge _ ((toHypergraphVertexEquiv F₁).symm (eF.symm w.val))
      (Set.mem_image_of_mem eF.symm hw)

private lemma Iso.containsBergeHypergraph_toHypergraph_iff {r : ℕ}
    {F₁ : UniformHypergraph r W₁} {F₂ : UniformHypergraph r W₂} (eF : F₁.Iso F₂)
    {H : UniformHypergraph k V} :
    H.ContainsBergeHypergraph F₁.toHypergraph ↔ H.ContainsBergeHypergraph F₂.toHypergraph :=
  ⟨fun ⟨b⟩ ↦ ⟨b.mapIsoUniformPattern eF⟩, fun ⟨b⟩ ↦ ⟨b.mapIsoUniformPattern eF.symm⟩⟩

private lemma Iso.isBergeHypergraphSaturated_toHypergraph_iff {r : ℕ} [DecidableEq V]
    {F₁ : UniformHypergraph r W₁} {F₂ : UniformHypergraph r W₂} (eF : F₁.Iso F₂)
    {H : UniformHypergraph k V} :
    H.IsBergeHypergraphSaturated F₁.toHypergraph ↔
      H.IsBergeHypergraphSaturated F₂.toHypergraph := by
  simp only [UniformHypergraph.isBergeHypergraphSaturated_iff,
    UniformHypergraph.isBergeHypergraphFree_iff]
  exact and_congr (not_congr eF.containsBergeHypergraph_toHypergraph_iff)
    (forall₃_congr fun _ _ _ ↦ eF.containsBergeHypergraph_toHypergraph_iff)

/-- Isomorphic `r`-uniform pattern hypergraphs have the same Berge hypergraph saturation number. -/
theorem bergeHypergraphSaturationNumber_toHypergraph_congr {r : ℕ} (k n : ℕ)
    {F₁ : UniformHypergraph r W₁} {F₂ : UniformHypergraph r W₂} (eF : F₁.Iso F₂) :
    bergeHypergraphSaturationNumber k n F₁.toHypergraph =
      bergeHypergraphSaturationNumber k n F₂.toHypergraph := by
  rw [bergeHypergraphSaturationNumber_def, bergeHypergraphSaturationNumber_def]
  congr 1; ext m; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦ eF.isBergeHypergraphSaturated_toHypergraph_iff

/-- Isomorphic `r`-uniform pattern hypergraphs have the same Berge hypergraph extremal number. -/
theorem bergeHypergraphExtremalNumber_toHypergraph_congr {r : ℕ} (k n : ℕ)
    {F₁ : UniformHypergraph r W₁} {F₂ : UniformHypergraph r W₂} (eF : F₁.Iso F₂) :
    bergeHypergraphExtremalNumber k n F₁.toHypergraph =
      bergeHypergraphExtremalNumber k n F₂.toHypergraph := by
  rw [bergeHypergraphExtremalNumber_def, bergeHypergraphExtremalNumber_def]
  congr 1; ext m; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_congr_left fun _ ↦
    not_congr eF.containsBergeHypergraph_toHypergraph_iff

/-! ### Exact `r = 2` consistency with `SimpleGraph.toUniformHypergraph` -/

private noncomputable def edgeSetEquivToUniformHypergraph [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] :
    F.edgeSet ≃ E(F.toUniformHypergraph.toHypergraph) :=
  Equiv.ofBijective
    (fun e ↦ ⟨(e.val.toFinset : Set W), coe_mem_toHypergraph_edgeSet.mpr (by
      rcases e with ⟨e, he⟩
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      rw [show s(u, v).toFinset = {u, v} by ext w; simp]
      exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (F.mem_edgeSet.mp huv))⟩)
    ⟨fun e₁ e₂ hEq ↦ Subtype.ext (Sym2.ext fun w ↦ by
        have hset : (e₁.val.toFinset : Set W) = (e₂.val.toFinset : Set W) := Subtype.mk.inj hEq
        simpa [Sym2.mem_toFinset] using congrFun (congrArg Membership.mem hset) w),
      fun ⟨_, hs⟩ ↦ by
        rw [F.toUniformHypergraph.toHypergraph_edgeSet] at hs
        rcases hs with ⟨f, hf, rfl⟩
        rcases Finset.card_eq_two.mp (F.toUniformHypergraph.edge_card f hf) with ⟨u, v, _, rfl⟩
        refine ⟨⟨s(u, v), F.mem_edgeSet.mpr
          (SimpleGraph.insert_mem_toUniformHypergraph_edges.mp hf)⟩, Subtype.ext ?_⟩
        ext w; simp⟩

/-- Canonical equivalence between Berge hypergraph copies of `F.toUniformHypergraph.toHypergraph`
and graph Berge copies of `F`. -/
noncomputable def bergeHypergraphCopyToUniformHypergraphEquiv [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (H : UniformHypergraph k V) :
    BergeHypergraphCopy F.toUniformHypergraph.toHypergraph H ≃ BergeCopy F H where
  toFun b :=
    { toVert := (toHypergraphVertexEquiv F.toUniformHypergraph).symm.toEmbedding.trans b.toVert
      toEdge := (edgeSetEquivToUniformHypergraph F).toEmbedding.trans b.toEdge
      mem_toEdge := fun e w hw ↦ by
        have hw' : ((toHypergraphVertexEquiv F.toUniformHypergraph).symm w).val ∈
            (edgeSetEquivToUniformHypergraph F e).val := by
          change w ∈ (e.val.toFinset : Set W); exact Finset.mem_coe.mpr (Sym2.mem_toFinset.mpr hw)
        exact b.mem_toEdge (edgeSetEquivToUniformHypergraph F e) _ hw' }
  invFun b :=
    { toVert := (toHypergraphVertexEquiv F.toUniformHypergraph).toEmbedding.trans b.toVert
      toEdge := (edgeSetEquivToUniformHypergraph F).symm.toEmbedding.trans b.toEdge
      mem_toEdge := fun e w hw ↦ by
        have hEq : (((edgeSetEquivToUniformHypergraph F).symm e).val.toFinset : Set W) = e.val :=
          congrArg Subtype.val ((edgeSetEquivToUniformHypergraph F).apply_symm_apply e)
        exact b.mem_toEdge _ (Sym2.mem_toFinset.mp (Finset.mem_coe.mp (hEq.symm ▸ hw))) }
  left_inv b := by ext <;> simp
  right_inv b := by ext <;> simp

/-- `H` contains a Berge hypergraph copy of `F.toUniformHypergraph.toHypergraph` iff `H` contains
a Berge copy of `F`. -/
theorem containsBergeHypergraph_toUniformHypergraph_iff [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {H : UniformHypergraph k V} :
    H.ContainsBergeHypergraph F.toUniformHypergraph.toHypergraph ↔ H.ContainsBerge F :=
  (bergeHypergraphCopyToUniformHypergraphEquiv F H).nonempty_congr

/-- `H` is an exact Berge hypergraph copy of `F.toUniformHypergraph.toHypergraph` iff `H` is an
exact Berge copy of `F`. -/
theorem isExactBergeHypergraph_toUniformHypergraph_iff [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {H : UniformHypergraph k V} :
    H.IsExactBergeHypergraph F.toUniformHypergraph.toHypergraph ↔ H.IsExactBerge F :=
  ⟨fun ⟨b, hbij⟩ ↦ ⟨bergeHypergraphCopyToUniformHypergraphEquiv F H b,
      hbij.comp (edgeSetEquivToUniformHypergraph F).bijective⟩,
    fun ⟨b, hbij⟩ ↦ ⟨(bergeHypergraphCopyToUniformHypergraphEquiv F H).symm b,
      hbij.comp (edgeSetEquivToUniformHypergraph F).symm.bijective⟩⟩

/-- `H` is Berge-saturated for `F.toUniformHypergraph.toHypergraph` iff `H` is
Berge-`F`-saturated. -/
theorem isBergeHypergraphSaturated_toUniformHypergraph_iff [Fintype W] [DecidableEq W]
    [DecidableEq V] {F : SimpleGraph W} [DecidableRel F.Adj] {H : UniformHypergraph k V} :
    H.IsBergeHypergraphSaturated F.toUniformHypergraph.toHypergraph ↔ H.IsBergeSaturated F := by
  simp only [isBergeHypergraphSaturated_iff, isBergeHypergraphFree_iff, isBergeSaturated_iff,
    isBergeFree_iff, containsBergeHypergraph_toUniformHypergraph_iff]

/-- The Berge hypergraph saturation number of `F.toUniformHypergraph.toHypergraph` agrees with
`bergeSaturationNumber k n F`. -/
theorem bergeHypergraphSaturationNumber_toUniformHypergraph_eq [Fintype W] [DecidableEq W]
    (k n : ℕ) (F : SimpleGraph W) [DecidableRel F.Adj] :
    bergeHypergraphSaturationNumber k n F.toUniformHypergraph.toHypergraph =
      bergeSaturationNumber k n F := by
  rw [bergeHypergraphSaturationNumber_def, bergeSaturationNumber_def]
  congr 1; ext m; simp only [Set.mem_ofPred_eq, isBergeHypergraphSaturated_toUniformHypergraph_iff]

/-- The Berge hypergraph extremal number of `F.toUniformHypergraph.toHypergraph` agrees with
`bergeExtremalNumber k n F`. -/
theorem bergeHypergraphExtremalNumber_toUniformHypergraph_eq [Fintype W] [DecidableEq W]
    (k n : ℕ) (F : SimpleGraph W) [DecidableRel F.Adj] :
    bergeHypergraphExtremalNumber k n F.toUniformHypergraph.toHypergraph =
      bergeExtremalNumber k n F := by
  rw [bergeHypergraphExtremalNumber_def, bergeExtremalNumber_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, isBergeHypergraphFree_iff, isBergeFree_iff,
    containsBergeHypergraph_toUniformHypergraph_iff]

/-! ### Canonical Open Conjecture: Higher-Uniformity Berge Saturation -/

/-- **Higher-Uniformity Berge Saturation Conjecture**: for all uniformities `3 ≤ r < k` and every
finite `r`-uniform hypergraph `F` on `Fin m`, $\mathrm{sat}_k(n, \mathrm{Berge}\text{-}F) =
O(n^{r - 1})$ as $n \to \infty$. -/
def HigherUniformBergeSaturationConjecture : Prop :=
  ∀ (r k : ℕ), 3 ≤ r → r < k → ∀ (m : ℕ) (F : UniformHypergraph r (Fin m)),
    (fun n ↦ (bergeHypergraphSaturationNumber k n F.toHypergraph : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (r - 1))

lemma higherUniformBergeSaturationConjecture_def : HigherUniformBergeSaturationConjecture =
    ∀ (r k : ℕ), 3 ≤ r → r < k → ∀ (m : ℕ) (F : UniformHypergraph r (Fin m)),
      (fun n ↦ (bergeHypergraphSaturationNumber k n F.toHypergraph : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (r - 1)) := by rfl

/-- Logical characterization of `HigherUniformBergeSaturationConjecture`. -/
theorem higherUniformBergeSaturationConjecture_iff : HigherUniformBergeSaturationConjecture ↔
    ∀ (r k : ℕ), 3 ≤ r → r < k → ∀ (m : ℕ) (F : UniformHypergraph r (Fin m)),
      (fun n ↦ (bergeHypergraphSaturationNumber k n F.toHypergraph : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (r - 1)) := by rfl

/-- Assuming `HigherUniformBergeSaturationConjecture`, every `r`-uniform hypergraph `F` on an
arbitrary finite vertex type `W` (`3 ≤ r < k`) satisfies
$\mathrm{sat}_k(n, \mathrm{Berge}\text{-}F) = O(n^{r - 1})$. -/
theorem HigherUniformBergeSaturationConjecture.isBigO_of_finite [Finite W] {r k : ℕ}
    (hconj : HigherUniformBergeSaturationConjecture) (hr : 3 ≤ r) (hrk : r < k)
    (F : UniformHypergraph r W) :
    (fun n ↦ (bergeHypergraphSaturationNumber k n F.toHypergraph : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (r - 1)) := by
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  have hcongr : (fun n ↦ (bergeHypergraphSaturationNumber k n F.toHypergraph : ℝ)) =
      (fun n ↦ (bergeHypergraphSaturationNumber k n (F.mapEquiv e).toHypergraph : ℝ)) :=
    funext fun n ↦ congrArg Nat.cast
      (bergeHypergraphSaturationNumber_toHypergraph_congr k n (F.isoMapEquiv e))
  rw [hcongr]; exact hconj r k hr hrk (Nat.card W) (F.mapEquiv e)

/-- Universe-polymorphic characterization of `HigherUniformBergeSaturationConjecture` over all
finite vertex types `W : Type u`. -/
theorem higherUniformBergeSaturationConjecture_iff_forall_finite.{u} :
    HigherUniformBergeSaturationConjecture ↔
      ∀ (r k : ℕ), 3 ≤ r → r < k → ∀ (W : Type u) [Finite W] (F : UniformHypergraph r W),
        (fun n ↦ (bergeHypergraphSaturationNumber k n F.toHypergraph : ℝ)) =O[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (r - 1)) := by
  refine ⟨fun h r k hr hrk _ _ F ↦ h.isBigO_of_finite hr hrk F, fun h r k hr hrk m F ↦ ?_⟩
  let e : Fin m ≃ ULift.{u} (Fin m) := Equiv.ulift.symm
  have hcongr : (fun n ↦ (bergeHypergraphSaturationNumber k n F.toHypergraph : ℝ)) =
      (fun n ↦ (bergeHypergraphSaturationNumber k n (F.mapEquiv e).toHypergraph : ℝ)) :=
    funext fun n ↦ congrArg Nat.cast
      (bergeHypergraphSaturationNumber_toHypergraph_congr k n (F.isoMapEquiv e))
  rw [hcongr]; exact h r k hr hrk (ULift.{u} (Fin m)) (F.mapEquiv e)

end HypergraphBerge

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

/-- The `3`-uniform hypergraph on `Fin 3` having the single hyperedge `{0, 1, 2}`. -/
def singleEdgeThreeFin3 : UniformHypergraph 3 (Fin 3) :=
  ⟨{{0, 1, 2}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩

@[simp] lemma edges_singleEdgeThreeFin3 : singleEdgeThreeFin3.edges = {{0, 1, 2}} := by rfl

private lemma singleEdgeThreeFin3_isExactBerge_top_fin2 :
    singleEdgeThreeFin3.IsExactBerge (⊤ : SimpleGraph (Fin 2)) := by
  let b : BergeCopy (⊤ : SimpleGraph (Fin 2)) singleEdgeThreeFin3 :=
    { toVert := ⟨Fin.castSucc, Fin.castSucc_injective 2⟩
      toEdge :=
        ⟨fun _ ↦ ⟨{0, 1, 2}, by simp⟩, fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ _ ↦ Subtype.ext (by
          refine Sym2.ind (fun u₁ v₁ h₁ ↦ Sym2.ind (fun u₂ v₂ h₂ ↦ ?_) e₂ he₂) e₁ he₁
          have hne₁ : u₁ ≠ v₁ := (⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp h₁
          have hne₂ : u₂ ≠ v₂ := (⊤ : SimpleGraph (Fin 2)).mem_edgeSet.mp h₂
          fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
            simp_all [Sym2.eq_swap])⟩
      mem_toEdge := fun _ w _ ↦ by
        change w.castSucc ∈ ({0, 1, 2} : Finset (Fin 3)); fin_cases w <;> decide }
  refine ⟨b, b.toEdge.injective, fun ⟨_, hf⟩ ↦ ⟨⟨s(0, 1), by simp⟩, Subtype.ext ?_⟩⟩
  rw [edges_singleEdgeThreeFin3, mem_singleton] at hf; exact hf.symm

private lemma not_containsBerge_singleEdgeThreeFin3_top_fin3 :
    ¬ singleEdgeThreeFin3.ContainsBerge (⊤ : SimpleGraph (Fin 3)) := by
  rintro ⟨b⟩
  have hle : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet ≤
      Fintype.card singleEdgeThreeFin3.edges :=
    Fintype.card_le_of_injective b.toEdge b.toEdge.injective
  have h1 : Fintype.card singleEdgeThreeFin3.edges = 1 := by
    rw [Fintype.card_coe, edges_singleEdgeThreeFin3, card_singleton]
  have h2 : 2 ≤ Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet := by
    have hne : (⟨s((0 : Fin 3), 1), by simp⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) ≠
        ⟨s(0, 2), by simp⟩ := by decide
    have hcard : #({⟨s((0 : Fin 3), 1), by simp⟩, ⟨s(0, 2), by simp⟩} :
        Finset (⊤ : SimpleGraph (Fin 3)).edgeSet) = 2 := card_pair hne
    exact hcard ▸ card_le_univ _
  omega

private lemma empty_three_fin3_isBergeSaturated_top_fin2 :
    (empty 3 (Fin 3)).IsBergeSaturated (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨isBergeFree_empty_of_ne_bot (by
    intro h; have : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [h] at this; exact this), fun e he _ ↦ ?_⟩
  have heq : e = {0, 1, 2} := by rw [eq_univ_of_card e (by simpa using he)]; decide
  have hEq : (empty 3 (Fin 3)).insertEdge e he = singleEdgeThreeFin3 :=
    UniformHypergraph.ext (by simp [heq])
  rw [hEq]; exact singleEdgeThreeFin3_isExactBerge_top_fin2.containsBerge

private lemma singleEdgeThreeFin3_isBergeSaturated_top_fin3 :
    singleEdgeThreeFin3.IsBergeSaturated (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨not_containsBerge_singleEdgeThreeFin3_top_fin3, fun e he hnot ↦ ?_⟩
  have heq : e = {0, 1, 2} := by rw [eq_univ_of_card e (by simpa using he)]; decide
  exact absurd (by simp [heq]) hnot

/-- Positive and negative non-vacuity witnesses on `Fin 3` for graph `ContainsBerge`,
`IsExactBerge`, and `IsBergeSaturated`. -/
theorem exists_nontrivial_berge_witnesses :
    singleEdgeThreeFin3.ContainsBerge (⊤ : SimpleGraph (Fin 2)) ∧
      ¬ singleEdgeThreeFin3.ContainsBerge (⊤ : SimpleGraph (Fin 3)) ∧
      singleEdgeThreeFin3.IsExactBerge (⊤ : SimpleGraph (Fin 2)) ∧
      ¬ singleEdgeThreeFin3.IsExactBerge (⊥ : SimpleGraph (Fin 2)) ∧
      (empty 3 (Fin 3)).IsBergeSaturated (⊤ : SimpleGraph (Fin 2)) ∧
      singleEdgeThreeFin3.IsBergeSaturated (⊤ : SimpleGraph (Fin 3)) ∧
      ¬ singleEdgeThreeFin3.IsBergeSaturated (⊤ : SimpleGraph (Fin 2)) ∧
      ¬ (empty 3 (Fin 3)).IsBergeSaturated (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨singleEdgeThreeFin3_isExactBerge_top_fin2.containsBerge,
    not_containsBerge_singleEdgeThreeFin3_top_fin3,
    singleEdgeThreeFin3_isExactBerge_top_fin2, fun hex ↦ ?_,
    empty_three_fin3_isBergeSaturated_top_fin2,
    singleEdgeThreeFin3_isBergeSaturated_top_fin3,
    fun hsat ↦ hsat.1 singleEdgeThreeFin3_isExactBerge_top_fin2.containsBerge, fun hsat ↦ ?_⟩
  · have hcard := (isExactBerge_iff_containsBerge_and_card_edges.mp hex).2
    have hbot : Nat.card (⊥ : SimpleGraph (Fin 2)).edgeSet = 0 := by simp
    rw [edges_singleEdgeThreeFin3, card_singleton, hbot] at hcard; omega
  · have hC := hsat.2 {0, 1, 2} (by decide) (by simp)
    have hEq : (empty 3 (Fin 3)).insertEdge {0, 1, 2} (by decide) = singleEdgeThreeFin3 :=
      UniformHypergraph.ext (by simp)
    rw [hEq] at hC; exact not_containsBerge_singleEdgeThreeFin3_top_fin3 hC

/-- Positive and negative non-vacuity witnesses on `Fin 3` for hypergraph
`ContainsBergeHypergraph`, `IsExactBergeHypergraph`, and `IsBergeHypergraphSaturated`. -/
theorem exists_nontrivial_bergeHypergraph_witnesses :
    singleEdgeThreeFin3.ContainsBergeHypergraph
        (⊤ : SimpleGraph (Fin 2)).toUniformHypergraph.toHypergraph ∧
      ¬ singleEdgeThreeFin3.ContainsBergeHypergraph
          (⊤ : SimpleGraph (Fin 3)).toUniformHypergraph.toHypergraph ∧
      singleEdgeThreeFin3.IsExactBergeHypergraph
          (⊤ : SimpleGraph (Fin 2)).toUniformHypergraph.toHypergraph ∧
      ¬ singleEdgeThreeFin3.IsExactBergeHypergraph
          (⊥ : SimpleGraph (Fin 2)).toUniformHypergraph.toHypergraph ∧
      singleEdgeThreeFin3.IsExactBergeHypergraph singleEdgeThreeFin3.toHypergraph ∧
      ¬ (empty 3 (Fin 3)).ContainsBergeHypergraph singleEdgeThreeFin3.toHypergraph ∧
      singleEdgeThreeFin3.IsBergeHypergraphSaturated
          (⊤ : SimpleGraph (Fin 3)).toUniformHypergraph.toHypergraph ∧
      ¬ singleEdgeThreeFin3.IsBergeHypergraphSaturated
          (⊤ : SimpleGraph (Fin 2)).toUniformHypergraph.toHypergraph := by
  refine ⟨containsBergeHypergraph_toUniformHypergraph_iff.mpr
      singleEdgeThreeFin3_isExactBerge_top_fin2.containsBerge,
    fun h ↦ not_containsBerge_singleEdgeThreeFin3_top_fin3
      (containsBergeHypergraph_toUniformHypergraph_iff.mp h),
    isExactBergeHypergraph_toUniformHypergraph_iff.mpr singleEdgeThreeFin3_isExactBerge_top_fin2,
    fun h ↦ exists_nontrivial_berge_witnesses.2.2.2.1
      (isExactBergeHypergraph_toUniformHypergraph_iff.mp h), ?_,
    isBergeHypergraphFree_empty_of_edgeSet_nonempty
      ⟨({0, 1, 2} : Finset (Fin 3)), coe_mem_toHypergraph_edgeSet.mpr (by simp)⟩,
    isBergeHypergraphSaturated_toUniformHypergraph_iff.mpr
      singleEdgeThreeFin3_isBergeSaturated_top_fin3,
    fun h ↦ exists_nontrivial_berge_witnesses.2.2.2.2.2.2.1
      (isBergeHypergraphSaturated_toUniformHypergraph_iff.mp h)⟩
  let b : BergeHypergraphCopy singleEdgeThreeFin3.toHypergraph singleEdgeThreeFin3 :=
    { toVert := (toHypergraphVertexEquiv singleEdgeThreeFin3).toEmbedding
      toEdge := ⟨fun _ ↦ ⟨{0, 1, 2}, by simp⟩, fun ⟨_, h1⟩ ⟨_, h2⟩ _ ↦ by
        rw [singleEdgeThreeFin3.toHypergraph_edgeSet] at h1 h2
        rcases h1 with ⟨f₁, hf₁, rfl⟩; rcases h2 with ⟨f₂, hf₂, rfl⟩
        rw [edges_singleEdgeThreeFin3, mem_singleton] at hf₁ hf₂
        exact Subtype.ext (by dsimp; rw [hf₁, hf₂])⟩
      mem_toEdge := fun _ ⟨w, _⟩ _ ↦ by
        change w ∈ ({0, 1, 2} : Finset (Fin 3)); fin_cases w <;> decide }
  refine ⟨b, b.toEdge.injective, fun ⟨_, hf⟩ ↦
    ⟨⟨({0, 1, 2} : Finset (Fin 3)), coe_mem_toHypergraph_edgeSet.mpr (by simp)⟩, Subtype.ext ?_⟩⟩
  rw [edges_singleEdgeThreeFin3, mem_singleton] at hf; exact hf.symm

end Witnesses

end TauCeti.UniformHypergraph
