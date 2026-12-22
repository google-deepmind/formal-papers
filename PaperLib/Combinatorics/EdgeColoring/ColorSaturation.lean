module

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Color Sets, Rainbow Subgraphs, and Color Saturation

Reusable foundations for global color sets, rainbow edge labelings, rainbow subgraphs
and cliques, vertex color saturation, and minimal (ideal) color saturation on
`SimpleGraph.EdgeLabeling`:

1. **Color sets, rainbow labelings, and rainbow subgraphs/cliques**:
   - `colorSet`, `colorFinset`, and their membership, cardinality, pullback, and post-composition
     API.
   - Rainbow (injective) edge labelings (`Function.Injective C`, `card_colorFinset_eq_of_injective`,
     `injective_compRight_iff_of_injOn`), rainbow subgraph containment `HasRainbowSubgraph`,
     rainbow cliques `HasRainbowClique` (including `hasRainbowClique_iff_exists_isNClique`), and
     finite-graph `ℕ`-palette reindexing (`exists_compRight_nat`,
     `hasRainbowSubgraph_iff_exists_nat`).
2. **Color saturation and ideal saturation**:
   - `saturatedColors`, `saturatedColorFinset`, `saturatedColorCount`, the vertex-deletion
     identities `colorFinset_sdiff_induce_compl` and `card_colorFinset_eq_add_saturatedColorCount`,
     and `saturatedColorCount_singleton_le_degree`.
   - Double counting of singleton saturations via `multiColors` / `uniqueColors`:
     `sum_saturatedColorCount_singleton_eq`,
     `sum_saturatedColorCount_singleton_add_card_multiColors_le`,
     `sum_saturatedColorCount_singleton_le_two_mul_sub`,
     `sum_saturatedColorCount_singleton_le`, and equality forcing
     `exists_singleton_saturatedColors_of_sum_eq`.
   - `ideallySaturatedColors`, `ideallySaturatedColorFinset`, `ideallySaturatedColorCount`, and
     chain disjointness `ideallySaturatedColors_disjoint`.
3. **Core saturation lemmas and $K_3$ witnesses**:
   - `mem_saturatedColors_iff_exists_subset_ideallySaturated`,
     `saturatedColorCount_le_sum_ideallySaturated`,
     `mem_incidentColorSet_of_mem_ideallySaturatedColors`, `seqIdealSatCount`, and
     `exists_rainbow_star_edges_of_le_seqIdealSatCount`.
   - Concrete `[Nontrivial]` `Fin 3` witnesses on $K_3$ for rainbow `3`-cliques, exact
     saturation counts, and the `#multiColors = 1` equality case.

## References

* Jürgen Kritschgau, tahda queer, Cyrus Young, Wohua Zhou, *Note on vertex disjoint rainbow
  triangles in edge-colored graphs*, arXiv:2402.18053 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph.EdgeLabeling

/-! ### 1. Color Sets, Rainbow Labelings, and Rainbow Subgraphs/Cliques -/

section ColorSets

variable {V V' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The set of colors appearing on at least one edge of `G` under `C`. -/
def colorSet (C : G.EdgeLabeling K) : Set K := Set.range C

/-- Definitional expansion of `EdgeLabeling.colorSet`. -/
lemma colorSet_def (C : G.EdgeLabeling K) : C.colorSet = Set.range C := rfl

/-- Membership characterization of `EdgeLabeling.colorSet`. -/
@[simp, grind =]
lemma mem_colorSet_iff {C : G.EdgeLabeling K} {r : K} :
    r ∈ C.colorSet ↔ ∃ e : G.edgeSet, C e = r := Iff.rfl

/-- The color of an edge `u ~ v` belongs to `C.colorSet`. -/
lemma mem_colorSet_of_adj (C : G.EdgeLabeling K) {u v : V} (h : G.Adj u v) :
    C.get u v h ∈ C.colorSet := ⟨⟨s(u, v), h⟩, rfl⟩

/-- Every color incident to a vertex belongs to `C.colorSet`. -/
lemma incidentColorSet_subset_colorSet (C : G.EdgeLabeling K) (v : V) :
    C.incidentColorSet v ⊆ C.colorSet := by
  rintro r ⟨u, hu, rfl⟩; exact C.mem_colorSet_of_adj hu

/-- The color set of the edgeless graph is empty. -/
@[simp]
lemma colorSet_bot (C : (⊥ : SimpleGraph V).EdgeLabeling K) : C.colorSet = ∅ := by
  ext r; simp

/-- Pulling back an edge labeling along a graph homomorphism shrinks its color set. -/
lemma colorSet_pullback_hom_subset (C : G.EdgeLabeling K) (f : G' →g G) :
    (C.pullback f).colorSet ⊆ C.colorSet := by
  rintro r ⟨e, rfl⟩; exact ⟨f.mapEdgeSet e, rfl⟩

/-- Post-composing an edge labeling with `g : K → K'` maps `C.colorSet` by `g`. -/
@[simp]
lemma colorSet_compRight (C : G.EdgeLabeling K) (g : K → K') :
    (C.compRight g).colorSet = g '' C.colorSet := by
  rw [colorSet_def, colorSet_def]; exact Set.range_comp g C

/-- When `G.edgeSet` is finite, `C.colorSet` is finite. -/
lemma finite_colorSet (C : G.EdgeLabeling K) [Finite G.edgeSet] : C.colorSet.Finite :=
  Set.finite_range C

/-- The finset of colors appearing on edges of `G` under `C`. -/
def colorFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K] : Finset K :=
  Finset.univ.image C

/-- Definitional expansion of `EdgeLabeling.colorFinset`. -/
lemma colorFinset_def (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K] :
    C.colorFinset = Finset.univ.image C := rfl

/-- Coercing `C.colorFinset` to `Set K` recovers `C.colorSet`. -/
@[simp, norm_cast]
lemma coe_colorFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K] :
    (C.colorFinset : Set K) = C.colorSet := by
  ext r
  let C' : G.edgeSet → K := C
  change r ∈ Finset.univ.image C' ↔ r ∈ C.colorSet
  rw [Finset.mem_image]
  simp [C', mem_colorSet_iff]

/-- Membership characterization of `EdgeLabeling.colorFinset`. -/
@[simp, grind =]
lemma mem_colorFinset_iff {C : G.EdgeLabeling K} [Fintype G.edgeSet] [DecidableEq K] {r : K} :
    r ∈ C.colorFinset ↔ r ∈ C.colorSet := by
  rw [← Finset.mem_coe, coe_colorFinset]

/-- Existential edge characterization of membership in `C.colorFinset`. -/
lemma mem_colorFinset_iff_exists {C : G.EdgeLabeling K} [Fintype G.edgeSet] [DecidableEq K]
    {r : K} : r ∈ C.colorFinset ↔ ∃ e : G.edgeSet, C e = r := by simp

/-- The number of distinct colors used by `C` is at most the number of edges of `G`. -/
lemma card_colorFinset_le_card_edgeFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] : #C.colorFinset ≤ #G.edgeFinset := by
  simpa [colorFinset_def, edgeFinset_card] using Finset.card_image_le (f := C) (s := Finset.univ)

/-- Pulling back an edge labeling along a homomorphism shrinks `colorFinset`. -/
lemma colorFinset_pullback_hom_subset (C : G.EdgeLabeling K) (f : G' →g G)
    [Fintype G'.edgeSet] [Fintype G.edgeSet] [DecidableEq K] :
    (C.pullback f).colorFinset ⊆ C.colorFinset := by
  rw [← Finset.coe_subset, coe_colorFinset, coe_colorFinset]
  exact C.colorSet_pullback_hom_subset f

/-- Post-composing an edge labeling with `g : K → K'` maps `colorFinset` by `g`. -/
@[simp]
lemma colorFinset_compRight (C : G.EdgeLabeling K) (g : K → K') [Fintype G.edgeSet]
    [DecidableEq K] [DecidableEq K'] :
    (C.compRight g).colorFinset = C.colorFinset.image g := by ext r'; simp

end ColorSets

section Rainbow

variable {V V' V'' W K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {G'' : SimpleGraph V''}

private lemma pullback_comp (C : G.EdgeLabeling K) (f : G' →g G) (g : G'' →g G') :
    (C.pullback f).pullback g = C.pullback (f.comp g) := by
  funext ⟨e, he⟩
  apply congrArg C
  apply Subtype.ext
  simp [Hom.mapEdgeSet_coe, Sym2.map_map]

/-- An injective (rainbow) edge labeling uses as many colors as edges of `G`. -/
lemma card_colorFinset_eq_of_injective (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (hC : Function.Injective C) : #C.colorFinset = #G.edgeFinset := by
  rw [colorFinset_def, Finset.card_image_of_injective _ hC, Finset.card_univ, edgeFinset_card]

/-- Post-composing with a map injective on `C.colorSet` preserves and reflects injectivity. -/
lemma injective_compRight_iff_of_injOn (C : G.EdgeLabeling K) {g : K → K'}
    (hg : Set.InjOn g C.colorSet) :
    Function.Injective (C.compRight g) ↔ Function.Injective C :=
  ⟨fun h ↦ Function.Injective.of_comp (f := g) h, fun h _ _ he ↦ h (hg ⟨_, rfl⟩ ⟨_, rfl⟩ he)⟩

private lemma injective_pullback_of_injective {C : G.EdgeLabeling K} (hC : Function.Injective C)
    {f : G' →g G} (hf : Function.Injective f) : Function.Injective (C.pullback f) :=
  hC.comp (Hom.mapEdgeSet.injective f hf)

/-- An edge labeling `C` of `G` **has a rainbow copy of `H`** if some copy `f : H.Copy G`
pulls back `C` to an injective (rainbow) labeling on `H`. -/
def HasRainbowSubgraph (C : G.EdgeLabeling K) (H : SimpleGraph W) : Prop :=
  ∃ f : H.Copy G, Function.Injective (C.pullback f.toHom)

/-- Definitional expansion of `EdgeLabeling.HasRainbowSubgraph`. -/
lemma hasRainbowSubgraph_def (C : G.EdgeLabeling K) (H : SimpleGraph W) :
    C.HasRainbowSubgraph H = ∃ f : H.Copy G, Function.Injective (C.pullback f.toHom) := rfl

/-- Characterization of `EdgeLabeling.HasRainbowSubgraph`. -/
lemma hasRainbowSubgraph_iff {C : G.EdgeLabeling K} {H : SimpleGraph W} :
    C.HasRainbowSubgraph H ↔ ∃ f : H.Copy G, Function.Injective (C.pullback f.toHom) := Iff.rfl

/-- Monotonicity of `HasRainbowSubgraph` in the target subgraph `H₁ ≤ H₂`. -/
lemma HasRainbowSubgraph.mono {H₁ H₂ : SimpleGraph W} {C : G.EdgeLabeling K}
    (hC : C.HasRainbowSubgraph H₂) (h : H₁ ≤ H₂) : C.HasRainbowSubgraph H₁ := by
  obtain ⟨f, hf⟩ := hC
  refine ⟨f.comp (Copy.ofLE H₁ H₂ h), ?_⟩
  change Function.Injective (C.pullback (f.toHom.comp (Hom.ofLE h)))
  rw [← pullback_comp]
  exact injective_pullback_of_injective hf Function.injective_id

/-- Monotonicity of `HasRainbowSubgraph` under supergraph inclusion `G₁ ≤ G₂`. -/
lemma HasRainbowSubgraph.mono_graph {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {C : G₂.EdgeLabeling K} {H : SimpleGraph W}
    (hC : (C.pullback (Hom.ofLE h)).HasRainbowSubgraph H) : C.HasRainbowSubgraph H := by
  obtain ⟨f, hf⟩ := hC
  refine ⟨(Copy.ofLE G₁ G₂ h).comp f, ?_⟩
  change Function.Injective (C.pullback ((Hom.ofLE h).comp f.toHom))
  rwa [← pullback_comp]

/-- Post-composing an edge labeling with an injective color map preserves rainbow subgraphs. -/
lemma HasRainbowSubgraph.compRight_of_injective {C : G.EdgeLabeling K} {H : SimpleGraph W}
    (hC : C.HasRainbowSubgraph H) {g : K → K'} (hg : Function.Injective g) :
    (C.compRight g).HasRainbowSubgraph H := by
  obtain ⟨f, hf⟩ := hC; exact ⟨f, hg.comp hf⟩

/-- Post-composing with a map injective on `C.colorSet` preserves and reflects rainbow
subgraphs. -/
lemma hasRainbowSubgraph_compRight_iff_of_injOn (C : G.EdgeLabeling K) (H : SimpleGraph W)
    {g : K → K'} (hg : Set.InjOn g C.colorSet) :
    (C.compRight g).HasRainbowSubgraph H ↔ C.HasRainbowSubgraph H := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun _ _ he ↦ hf (congrArg g he)⟩, fun ⟨f, hf⟩ ↦ ⟨f, ?_⟩⟩
  exact fun _ _ he ↦ hf (hg ⟨f.toHom.mapEdgeSet _, rfl⟩ ⟨f.toHom.mapEdgeSet _, rfl⟩ he)

/-- Post-composing with an injective color map preserves and reflects rainbow subgraphs. -/
@[simp]
lemma hasRainbowSubgraph_compRight_iff_of_injective (C : G.EdgeLabeling K) (H : SimpleGraph W)
    {g : K → K'} (hg : Function.Injective g) :
    (C.compRight g).HasRainbowSubgraph H ↔ C.HasRainbowSubgraph H :=
  C.hasRainbowSubgraph_compRight_iff_of_injOn H hg.injOn

/-- Pulling back a rainbow subgraph witness along an injective homomorphism `f : G →g G'`
produces a rainbow subgraph in `G'`. -/
lemma HasRainbowSubgraph.pullback_of_injective {C' : G'.EdgeLabeling K} {H : SimpleGraph W}
    {f : G →g G'} (hf : Function.Injective f) (hC : (C'.pullback f).HasRainbowSubgraph H) :
    C'.HasRainbowSubgraph H := by
  obtain ⟨g, hg⟩ := hC
  refine ⟨(f.toCopy hf).comp g, ?_⟩
  change Function.Injective (C'.pullback (f.comp g.toHom))
  rwa [← pullback_comp]

/-- An edge labeling `C` **has a rainbow `k`-clique** if it contains a rainbow copy of the
complete graph on `Fin k`. -/
def HasRainbowClique (C : G.EdgeLabeling K) (k : ℕ) : Prop :=
  C.HasRainbowSubgraph (⊤ : SimpleGraph (Fin k))

/-- Definitional expansion of `EdgeLabeling.HasRainbowClique`. -/
lemma hasRainbowClique_def (C : G.EdgeLabeling K) (k : ℕ) :
    C.HasRainbowClique k = C.HasRainbowSubgraph (⊤ : SimpleGraph (Fin k)) := rfl

/-- Characterization of `EdgeLabeling.HasRainbowClique`. -/
lemma hasRainbowClique_iff {C : G.EdgeLabeling K} {k : ℕ} :
    C.HasRainbowClique k ↔ C.HasRainbowSubgraph (⊤ : SimpleGraph (Fin k)) := Iff.rfl

/-- Characterization of `C.HasRainbowClique k` in terms of `G.IsNClique k s` and rainbow
induced restriction on `s`. -/
theorem hasRainbowClique_iff_exists_isNClique {C : G.EdgeLabeling K} {k : ℕ} :
    C.HasRainbowClique k ↔
      ∃ s : Finset V, G.IsNClique k s ∧
        Function.Injective (C.pullback (Embedding.induce (s : Set V)).toHom) := by
  constructor
  · rintro ⟨f, hf⟩
    let s : Finset V := Finset.univ.map f.toEmbedding
    refine ⟨s, by simpa [s] using isNClique_map_copy_top f, ?_⟩
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    obtain ⟨a₁, _, ha₁⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u₁.property)
    obtain ⟨b₁, _, hb₁⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v₁.property)
    obtain ⟨a₂, _, ha₂⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u₂.property)
    obtain ⟨b₂, _, hb₂⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v₂.property)
    change f a₁ = u₁.val at ha₁
    change f b₁ = v₁.val at hb₁
    change f a₂ = u₂.val at ha₂
    change f b₂ = v₂.val at hb₂
    have hab₁ : a₁ ≠ b₁ := fun h ↦ by
      change G.Adj u₁.val v₁.val at he₁
      rw [← ha₁, ← hb₁, h] at he₁
      exact G.loopless.irrefl (f b₁) he₁
    have hab₂ : a₂ ≠ b₂ := fun h ↦ by
      change G.Adj u₂.val v₂.val at he₂
      rw [← ha₂, ← hb₂, h] at he₂
      exact G.loopless.irrefl (f b₂) he₂
    have hf₁ : f.toHom.mapEdgeSet ⟨s(a₁, b₁), hab₁⟩ =
        (Embedding.induce (s : Set V)).toHom.mapEdgeSet ⟨s(u₁, v₁), he₁⟩ := by
      apply Subtype.ext
      change s(f a₁, f b₁) = s(u₁.val, v₁.val)
      rw [ha₁, hb₁]
    have hf₂ : f.toHom.mapEdgeSet ⟨s(a₂, b₂), hab₂⟩ =
        (Embedding.induce (s : Set V)).toHom.mapEdgeSet ⟨s(u₂, v₂), he₂⟩ := by
      apply Subtype.ext
      change s(f a₂, f b₂) = s(u₂.val, v₂.val)
      rw [ha₂, hb₂]
    have heq := hf (by
      change C (f.toHom.mapEdgeSet ⟨s(a₁, b₁), hab₁⟩) =
        C (f.toHom.mapEdgeSet ⟨s(a₂, b₂), hab₂⟩)
      rw [hf₁, hf₂]
      exact hcol)
    have hsym := congrArg Subtype.val heq
    have hpair : s(u₁.val, v₁.val) = s(u₂.val, v₂.val) := by
      rw [← ha₁, ← hb₁, ← ha₂, ← hb₂]
      exact congrArg (Sym2.map f) hsym
    apply Subtype.ext
    rcases Sym2.eq_iff.mp hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
  · rintro ⟨s, hs, hR⟩
    let eqv : Fin k ≃ s := (Finset.equivFinOfCardEq hs.card_eq).symm
    let φ : (⊤ : SimpleGraph (Fin k)) →g G.induce (s : Set V) :=
      { toFun := eqv
        map_rel' := fun {a b} hab ↦
          hs.isClique (eqv a).property (eqv b).property (Subtype.coe_ne_coe.mpr
              (eqv.injective.ne hab)) }
    refine ⟨((Embedding.induce (s : Set V)).toHom.comp φ).toCopy
      (Subtype.val_injective.comp eqv.injective), ?_⟩
    change Function.Injective (C.pullback ((Embedding.induce (s : Set V)).toHom.comp φ))
    rw [← pullback_comp]
    exact injective_pullback_of_injective hR eqv.injective

/-- Every edge labeling has a rainbow `0`-clique. -/
@[simp]
lemma hasRainbowClique_zero (C : G.EdgeLabeling K) : C.HasRainbowClique 0 :=
  hasRainbowClique_iff_exists_isNClique.mpr ⟨∅, isNClique_empty.mpr rfl, fun ⟨e, _⟩ ↦ by
    induction e using Sym2.ind with
    | _ a _ => exact False.elim (Finset.notMem_empty a.val (Finset.mem_coe.mp a.property))⟩

/-- Any graph with at least one vertex has a rainbow `1`-clique under every edge labeling. -/
lemma hasRainbowClique_one [Nonempty V] (C : G.EdgeLabeling K) : C.HasRainbowClique 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine hasRainbowClique_iff_exists_isNClique.mpr ⟨{v}, isNClique_one.mpr ⟨v, rfl⟩, ?_⟩
  intro ⟨x, hx⟩
  exfalso
  induction x using Sym2.ind with | _ a b =>
  have hab : a = b := Subtype.ext (by
    have ha : a.val = v := Finset.mem_singleton.mp (Finset.mem_coe.mp a.property)
    have hb : b.val = v := Finset.mem_singleton.mp (Finset.mem_coe.mp b.property)
    exact ha.trans hb.symm)
  exact G.loopless.irrefl a.val (hab ▸ hx)

/-- Smaller cliques inherit rainbowness from larger cliques. -/
lemma HasRainbowClique.mono {C : G.EdgeLabeling K} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hC : C.HasRainbowClique k₂) : C.HasRainbowClique k₁ := by
  obtain ⟨f, hf⟩ := hC
  let ι : (⊤ : SimpleGraph (Fin k₁)) →g (⊤ : SimpleGraph (Fin k₂)) :=
    { toFun := Fin.castLE hk
      map_rel' := fun h ↦ by simpa [Fin.ext_iff] using h }
  refine ⟨f.comp (ι.toCopy (Fin.castLE_injective hk)), ?_⟩
  change Function.Injective (C.pullback (f.toHom.comp ι))
  rw [← pullback_comp]
  exact injective_pullback_of_injective hf (Fin.castLE_injective hk)

/-- Post-composing with an injective color map preserves rainbow cliques. -/
lemma HasRainbowClique.compRight_of_injective {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.HasRainbowClique k) {g : K → K'} (hg : Function.Injective g) :
    (C.compRight g).HasRainbowClique k :=
  HasRainbowSubgraph.compRight_of_injective hC hg

/-- Pulling back a rainbow clique along an injective homomorphism yields a rainbow clique. -/
lemma HasRainbowClique.pullback_of_injective {C' : G'.EdgeLabeling K} {k : ℕ}
    {f : G →g G'} (hf : Function.Injective f) (hC : (C'.pullback f).HasRainbowClique k) :
    C'.HasRainbowClique k :=
  HasRainbowSubgraph.pullback_of_injective hf hC

/-- Any edge labeling on a graph with finite edge set can be post-composed into `ℕ` injectively on
`C.colorFinset`, preserving `colorFinset` cardinality and equality of edge colors. -/
lemma exists_compRight_nat (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K] :
    ∃ g : K → ℕ, Set.InjOn g (C.colorFinset : Set K) ∧
      #(C.compRight g).colorFinset = #C.colorFinset ∧
      (∀ e₁ e₂ : G.edgeSet, C.compRight g e₁ = C.compRight g e₂ ↔ C e₁ = C e₂) := by
  classical
  let e := C.colorFinset.equivFin
  let g : K → ℕ := fun r ↦ if hr : r ∈ C.colorFinset then (e ⟨r, hr⟩).val else 0
  have hinj : Set.InjOn g (C.colorFinset : Set K) := by
    intro r₁ hr₁ r₂ hr₂ h
    have hr₁' : r₁ ∈ C.colorFinset := Finset.mem_coe.mp hr₁
    have hr₂' : r₂ ∈ C.colorFinset := Finset.mem_coe.mp hr₂
    simp only [g, hr₁', hr₂', ↓reduceDIte] at h
    exact congrArg Subtype.val (e.injective (Fin.ext h))
  refine ⟨g, hinj, ?_, fun e₁ e₂ ↦ ⟨fun h ↦ hinj ?_ ?_ h, fun h ↦ congrArg g h⟩⟩
  · rw [colorFinset_compRight, Finset.card_image_of_injOn hinj]
  · exact Finset.mem_coe.mpr (mem_colorFinset_iff.mpr ⟨e₁, rfl⟩)
  · exact Finset.mem_coe.mpr (mem_colorFinset_iff.mpr ⟨e₂, rfl⟩)

/-- Reindexing lemma for finite edge sets: `C.HasRainbowSubgraph H` holds iff `C` admits a
reindexing into `ℕ` injective on `C.colorFinset` that preserves `#colorFinset` and has a rainbow
copy of `H`. -/
theorem hasRainbowSubgraph_iff_exists_nat (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (H : SimpleGraph W) :
    C.HasRainbowSubgraph H ↔
      ∃ g : K → ℕ, Set.InjOn g (C.colorFinset : Set K) ∧
        #(C.compRight g).colorFinset = #C.colorFinset ∧
        (C.compRight g).HasRainbowSubgraph H := by
  constructor
  · intro hC
    obtain ⟨g, hinj, hcard, _⟩ := C.exists_compRight_nat
    have hinj' : Set.InjOn g C.colorSet := by simpa [coe_colorFinset] using hinj
    exact ⟨g, hinj, hcard, (C.hasRainbowSubgraph_compRight_iff_of_injOn H hinj').mpr hC⟩
  · rintro ⟨g, hinj, _, hC⟩
    have hinj' : Set.InjOn g C.colorSet := by simpa [coe_colorFinset] using hinj
    exact (C.hasRainbowSubgraph_compRight_iff_of_injOn H hinj').mp hC

end Rainbow

/-! ### 2. Color Saturation and Ideal Saturation -/

section Saturation

variable {V K : Type*} {G : SimpleGraph V}

/-- The set of colors appearing in `C` all of whose edges in `G` have at least one endpoint in
`A`. -/
def saturatedColors (C : G.EdgeLabeling K) (A : Set V) : Set K :=
  {r ∈ C.colorSet | ∀ e : G.edgeSet, C e = r → ∃ v ∈ A, v ∈ (e : Sym2 V)}

/-- Definitional expansion of `EdgeLabeling.saturatedColors`. -/
lemma saturatedColors_def (C : G.EdgeLabeling K) (A : Set V) :
    C.saturatedColors A =
      {r ∈ C.colorSet | ∀ e : G.edgeSet, C e = r → ∃ v ∈ A, v ∈ (e : Sym2 V)} := rfl

/-- Membership characterization of `EdgeLabeling.saturatedColors`. -/
@[simp, grind =]
lemma mem_saturatedColors_iff {C : G.EdgeLabeling K} {A : Set V} {r : K} :
    r ∈ C.saturatedColors A ↔
      r ∈ C.colorSet ∧ ∀ e : G.edgeSet, C e = r → ∃ v ∈ A, v ∈ (e : Sym2 V) := Iff.rfl

/-- No colors are saturated by the empty vertex set. -/
@[simp]
lemma saturatedColors_empty (C : G.EdgeLabeling K) : C.saturatedColors ∅ = ∅ := by
  ext r
  simp only [mem_saturatedColors_iff, mem_colorSet_iff, Set.mem_empty_iff_false, false_and,
    exists_false, imp_false, iff_false]
  rintro ⟨⟨e, rfl⟩, h⟩; exact h e rfl

/-- Monotonicity of `EdgeLabeling.saturatedColors` in the vertex set `A`. -/
lemma saturatedColors_mono (C : G.EdgeLabeling K) {A B : Set V} (hAB : A ⊆ B) :
    C.saturatedColors A ⊆ C.saturatedColors B := by
  rintro r ⟨hr, h⟩
  refine ⟨hr, fun e he ↦ ?_⟩
  obtain ⟨v, hvA, hve⟩ := h e he
  exact ⟨v, hAB hvA, hve⟩

/-- Every saturated color belongs to `C.colorSet`. -/
lemma saturatedColors_subset_colorSet (C : G.EdgeLabeling K) (A : Set V) :
    C.saturatedColors A ⊆ C.colorSet := fun _ hr ↦ hr.1

/-- The finset of colors saturated by `A : Set V`. -/
noncomputable def saturatedColorFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) : Finset K := by
  classical exact C.colorFinset.filter (· ∈ C.saturatedColors A)

/-- Definitional expansion of `EdgeLabeling.saturatedColorFinset`. -/
lemma saturatedColorFinset_def (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) :
    C.saturatedColorFinset A =
      @Finset.filter K (· ∈ C.saturatedColors A) (Classical.decPred _) C.colorFinset := rfl

/-- Coercing `C.saturatedColorFinset A` to `Set K` recovers `C.saturatedColors A`. -/
@[simp, norm_cast]
lemma coe_saturatedColorFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) :
    (C.saturatedColorFinset A : Set K) = C.saturatedColors A := by
  classical
  ext r
  simp only [saturatedColorFinset, Finset.coe_filter, Set.mem_ofPred_eq, mem_colorFinset_iff,
    and_iff_right_iff_imp]
  exact fun hr ↦ hr.1

/-- Membership characterization of `EdgeLabeling.saturatedColorFinset`. -/
@[simp, grind =]
lemma mem_saturatedColorFinset_iff {C : G.EdgeLabeling K} [Fintype G.edgeSet]
    [DecidableEq K] {A : Set V} {r : K} :
    r ∈ C.saturatedColorFinset A ↔ r ∈ C.saturatedColors A := by
  rw [← Finset.mem_coe, coe_saturatedColorFinset]

/-- The saturated color finset of the empty vertex set is empty. -/
@[simp]
lemma saturatedColorFinset_empty (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] : C.saturatedColorFinset ∅ = ∅ := by ext r; simp

/-- Monotonicity of `saturatedColorFinset` in the vertex set `A`. -/
lemma saturatedColorFinset_mono (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] {A B : Set V} (hAB : A ⊆ B) :
    C.saturatedColorFinset A ⊆ C.saturatedColorFinset B := fun _ hr ↦
  mem_saturatedColorFinset_iff.mpr (C.saturatedColors_mono hAB (mem_saturatedColorFinset_iff.mp hr))

/-- Every element of `C.saturatedColorFinset A` belongs to `C.colorFinset`. -/
lemma saturatedColorFinset_subset_colorFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) :
    C.saturatedColorFinset A ⊆ C.colorFinset := fun _ hr ↦
  mem_colorFinset_iff.mpr (mem_saturatedColorFinset_iff.mp hr).1

/-- The number of colors saturated by `A : Set V`. -/
noncomputable def saturatedColorCount (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) : ℕ := #(C.saturatedColorFinset A)

/-- Definitional expansion of `EdgeLabeling.saturatedColorCount`. -/
lemma saturatedColorCount_def (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) :
    C.saturatedColorCount A = #(C.saturatedColorFinset A) := rfl

/-- The empty vertex set saturates `0` colors. -/
@[simp]
lemma saturatedColorCount_empty (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] : C.saturatedColorCount ∅ = 0 := by
  simp [saturatedColorCount_def]

/-- Monotonicity of `saturatedColorCount` in the vertex set `A`. -/
lemma saturatedColorCount_mono (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] {A B : Set V} (hAB : A ⊆ B) :
    C.saturatedColorCount A ≤ C.saturatedColorCount B :=
  Finset.card_le_card (C.saturatedColorFinset_mono hAB)

/-- The number of colors saturated by `A` is at most `#C.colorFinset`. -/
lemma saturatedColorCount_le_card_colorFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) : C.saturatedColorCount A ≤ #C.colorFinset :=
  Finset.card_le_card (C.saturatedColorFinset_subset_colorFinset A)

/-- Vertex-deletion identity: removing the colors still present in `G.induce Aᶜ` from
`C.colorFinset` yields precisely `C.saturatedColorFinset A`. -/
theorem colorFinset_sdiff_induce_compl (C : G.EdgeLabeling K) (A : Set V)
    [Fintype G.edgeSet] [Fintype (G.induce Aᶜ).edgeSet] [DecidableEq K] :
    C.colorFinset \ (C.pullback (Embedding.induce Aᶜ).toHom).colorFinset =
      C.saturatedColorFinset A := by
  ext r
  simp only [Finset.mem_sdiff, mem_colorFinset_iff, mem_saturatedColorFinset_iff,
    mem_saturatedColors_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ⟨e, he⟩ hCer ↦ ?_, fun h ⟨e', he'r⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    induction e using Sym2.ind with | _ u v =>
    have hu : u ∈ Aᶜ := fun huA ↦ hno u huA (Sym2.mem_mk_left u v)
    have hv : v ∈ Aᶜ := fun hvA ↦ hno v hvA (Sym2.mem_mk_right u v)
    refine h ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩, ?_⟩
    change C ((Embedding.induce Aᶜ).toHom.mapEdgeSet ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩) = r
    have hmap : (Embedding.induce Aᶜ).toHom.mapEdgeSet ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩ =
        ⟨s(u, v), he⟩ := Subtype.ext rfl
    rw [hmap]
    exact hCer
  · let e : G.edgeSet := (Embedding.induce Aᶜ).toHom.mapEdgeSet e'
    obtain ⟨v, hvA, hve⟩ := h e he'r
    obtain ⟨x, hx⟩ := e'
    induction x using Sym2.ind with | _ a b =>
    simp only [e, Hom.mapEdgeSet_coe, RelEmbedding.coe_toRelHom, Embedding.induce,
      Embedding.comap_apply, Function.Embedding.coe_subtype, Sym2.map_mk, Sym2.mem_iff] at hve
    rcases hve with h1 | h2
    · exact a.property (h1 ▸ hvA)
    · exact b.property (h2 ▸ hvA)

/-- Cardinality form of vertex deletion: `#C.colorFinset` equals the color count of `G.induce Aᶜ`
plus `C.saturatedColorCount A`. -/
theorem card_colorFinset_eq_add_saturatedColorCount (C : G.EdgeLabeling K) (A : Set V)
    [Fintype G.edgeSet] [Fintype (G.induce Aᶜ).edgeSet] [DecidableEq K] :
    #C.colorFinset =
      #(C.pullback (Embedding.induce Aᶜ).toHom).colorFinset + C.saturatedColorCount A := by
  have hsub := C.colorFinset_pullback_hom_subset (Embedding.induce Aᶜ).toHom
  rw [saturatedColorCount_def, ← C.colorFinset_sdiff_induce_compl A, add_comm]
  exact (Finset.card_sdiff_add_card_eq_card hsub).symm

/-- Every color saturated by `{v}` is incident to `v`, so `C.saturatedColorCount {v} ≤ G.degree v`.
-/
theorem saturatedColorCount_singleton_le_degree (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (v : V) [Fintype (G.neighborSet v)] :
    C.saturatedColorCount {v} ≤ G.degree v := by
  classical
  let s : Finset K := (G.neighborFinset v).attach.image fun u ↦
    C.get v u.val ((G.mem_neighborFinset v u.val).mp u.property)
  have hsub : C.saturatedColorFinset {v} ⊆ s := by
    intro r hr
    rw [mem_saturatedColorFinset_iff, mem_saturatedColors_iff] at hr
    obtain ⟨e, rfl⟩ := hr.1
    obtain ⟨w, hw, hwe⟩ := hr.2 e rfl
    rw [Set.mem_singleton_iff] at hw
    subst hw
    obtain ⟨x, hx⟩ := e
    induction x using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff] at hwe
    rcases hwe with rfl | rfl
    · exact Finset.mem_image.mpr ⟨⟨b, (G.mem_neighborFinset w b).mpr hx⟩,
        Finset.mem_attach _ _, rfl⟩
    · refine Finset.mem_image.mpr ⟨⟨a, (G.mem_neighborFinset w a).mpr hx.symm⟩,
        Finset.mem_attach _ _, ?_⟩
      simp [EdgeLabeling.get_eq, Sym2.eq_swap]
  calc C.saturatedColorCount {v} ≤ #s := Finset.card_le_card hsub
    _ ≤ #(G.neighborFinset v).attach := Finset.card_image_le
    _ = G.degree v := by simp [SimpleGraph.card_neighborFinset_eq_degree]

/-- Colors appearing on at least `2` edges of `G` under `C`. -/
noncomputable def multiColors (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K] :
    Finset K := by
  classical
  exact C.colorFinset.filter (fun r ↦ 2 ≤ ({e : G.edgeSet | C e = r}).ncard)

/-- Membership characterization of `EdgeLabeling.multiColors`. -/
@[simp, grind =]
lemma mem_multiColors_iff {C : G.EdgeLabeling K} [Fintype G.edgeSet] [DecidableEq K] {r : K} :
    r ∈ C.multiColors ↔ r ∈ C.colorFinset ∧ 2 ≤ ({e : G.edgeSet | C e = r}).ncard := by
  classical simp [multiColors]

/-- Coercion characterization of `EdgeLabeling.multiColors`. -/
lemma coe_multiColors (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K] :
    (C.multiColors : Set K) = {r ∈ C.colorSet | 2 ≤ ({e : G.edgeSet | C e = r}).ncard} := by
  ext r; simp

/-- Every multi-edge color belongs to `C.colorFinset`. -/
lemma multiColors_subset_colorFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K] :
    C.multiColors ⊆ C.colorFinset := by
  classical exact Finset.filter_subset _ _

/-- Colors appearing on a unique edge of `G` under `C`. -/
noncomputable def uniqueColors (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K] :
    Finset K := by
  classical
  exact C.colorFinset.filter (fun r ↦ ({e : G.edgeSet | C e = r}).ncard = 1)

/-- Membership characterization of `EdgeLabeling.uniqueColors`. -/
lemma mem_uniqueColors_iff {C : G.EdgeLabeling K} [Fintype G.edgeSet] [DecidableEq K] {r : K} :
    r ∈ C.uniqueColors ↔ r ∈ C.colorFinset ∧ ({e : G.edgeSet | C e = r}).ncard = 1 := by
  classical simp [uniqueColors]

/-- Characterization of `C.uniqueColors` as `C.colorFinset \ C.multiColors`. -/
lemma uniqueColors_eq_sdiff_multiColors (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] : C.uniqueColors = C.colorFinset \ C.multiColors := by
  ext r
  simp only [mem_uniqueColors_iff, mem_multiColors_iff, Finset.mem_sdiff, mem_colorFinset_iff,
    mem_colorSet_iff]
  constructor
  · rintro ⟨hr, h1⟩; exact ⟨hr, fun h ↦ by omega⟩
  · rintro ⟨⟨e, rfl⟩, h⟩
    refine ⟨⟨e, rfl⟩, ?_⟩
    have hpos : 0 < ({e' : G.edgeSet | C e' = C e}).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, rfl⟩
    have hnot2 : ¬ 2 ≤ ({e' : G.edgeSet | C e' = C e}).ncard := fun h2 ↦ h ⟨⟨e, rfl⟩, h2⟩
    omega

private lemma ncard_singleton_saturated_eq_two {V K : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K]
    {r : K} (hr : r ∈ C.colorFinset \ C.multiColors) :
    ({v : V | r ∈ C.saturatedColors {v}}).ncard = 2 := by
  classical
  rw [← uniqueColors_eq_sdiff_multiColors, mem_uniqueColors_iff, mem_colorFinset_iff] at hr
  obtain ⟨hrC, hcard⟩ := hr
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hcard
  have hCer : C e = r := by
    have hmem : e ∈ ({e' : G.edgeSet | C e' = r} : Set G.edgeSet) := by
      rw [he]; exact Set.mem_singleton e
    exact hmem
  have hset : {v : V | r ∈ C.saturatedColors {v}} = ((e : Sym2 V).toFinset : Set V) := by
    ext v
    simp only [Set.mem_ofPred_eq, mem_saturatedColors_iff, Set.mem_singleton_iff, exists_eq_left,
      Finset.mem_coe, Sym2.mem_toFinset]
    refine ⟨fun ⟨_, h⟩ ↦ h e hCer, fun hv ↦ ⟨hrC, fun e' he' ↦ ?_⟩⟩
    have hmem : e' ∈ ({e} : Set G.edgeSet) := by
      rw [← he]; exact (he' : e' ∈ {e'' : G.edgeSet | C e'' = r})
    rwa [Set.mem_singleton_iff.mp hmem]
  rw [hset, Set.ncard_coe_finset]
  exact Sym2.card_toFinset_of_not_isDiag e.val (G.not_isDiag_of_mem_edgeSet e.property)

private lemma ncard_singleton_saturated_le_one {V K : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling K) [Fintype G.edgeSet] [DecidableEq K]
    {r : K} (hr : r ∈ C.multiColors) :
    ({v : V | r ∈ C.saturatedColors {v}}).ncard ≤ 1 := by
  classical
  rw [mem_multiColors_iff] at hr
  have h1lt : 1 < ({e : G.edgeSet | C e = r}).ncard := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h1lt
  have hc₁ : C e₁ = r := he₁
  have hc₂ : C e₂ = r := he₂
  have hsub_fin : ({v : V | r ∈ C.saturatedColors {v}} : Set V).Finite := by
    obtain ⟨x₁, hx₁⟩ := e₁
    induction x₁ using Sym2.ind with | _ a b =>
    refine ((Set.finite_singleton a).union (Set.finite_singleton b)).subset fun v hv ↦ ?_
    obtain ⟨w, hw, hwe⟩ := hv.2 ⟨s(a, b), hx₁⟩ hc₁
    exact Sym2.mem_iff.mp ((Set.mem_singleton_iff.mp hw) ▸ hwe)
  refine (Set.ncard_le_one hsub_fin).mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  by_contra hvv
  simp only [Set.mem_ofPred_eq, mem_saturatedColors_iff, Set.mem_singleton_iff,
    exists_eq_left] at hv₁ hv₂
  have eq_pair : ∀ e : Sym2 V, v₁ ∈ e → v₂ ∈ e → e = s(v₁, v₂) := by
    intro e h1 h2
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hvv rfl).elim
    · rfl
    · rw [Sym2.eq_swap]
    · exact (hvv rfl).elim
  exact hne (Subtype.ext
    ((eq_pair e₁.val (hv₁.2 e₁ hc₁) (hv₂.2 e₁ hc₁)).trans
      (eq_pair e₂.val (hv₁.2 e₂ hc₂) (hv₂.2 e₂ hc₂)).symm))

/-- Double-counting formula for singleton color saturations:
`∑ v : V, C.saturatedColorCount {v}` equals `2 * (#C.colorFinset - #C.multiColors)` plus the sum
over `r ∈ C.multiColors` of the number of vertices saturating `r` alone. -/
theorem sum_saturatedColorCount_singleton_eq (C : G.EdgeLabeling K) [Fintype V]
    [Fintype G.edgeSet] [DecidableEq K] :
    ∑ v : V, C.saturatedColorCount {v} =
      2 * (#C.colorFinset - #C.multiColors) +
        ∑ r ∈ C.multiColors, ({v : V | r ∈ C.saturatedColors {v}}).ncard := by
  classical
  have hswap : ∑ v : V, C.saturatedColorCount {v} =
      ∑ r ∈ C.colorFinset, ({v : V | r ∈ C.saturatedColors {v}}).ncard := by
    calc ∑ v : V, C.saturatedColorCount {v}
        = ∑ v : V, ∑ r ∈ C.colorFinset, if r ∈ C.saturatedColors {v} then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [saturatedColorCount_def, saturatedColorFinset, Finset.card_filter]
      _ = ∑ r ∈ C.colorFinset, ∑ v : V, if r ∈ C.saturatedColors {v} then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ r ∈ C.colorFinset, ({v : V | r ∈ C.saturatedColors {v}}).ncard := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hcf : (∑ v : V, if r ∈ C.saturatedColors {v} then 1 else 0) =
                #(Finset.univ.filter fun v : V ↦ r ∈ C.saturatedColors {v}) :=
              (Finset.card_filter _ _).symm
            rw [hcf, ← Set.ncard_coe_finset]
            congr 1
            ext v
            simp
  rw [hswap, ← Finset.sum_sdiff C.multiColors_subset_colorFinset,
    ← Finset.card_sdiff_of_subset C.multiColors_subset_colorFinset]
  congr 1
  calc ∑ r ∈ C.colorFinset \ C.multiColors, ({v : V | r ∈ C.saturatedColors {v}}).ncard
      = ∑ _r ∈ C.colorFinset \ C.multiColors, 2 :=
          Finset.sum_congr rfl fun r hr ↦ ncard_singleton_saturated_eq_two C hr
    _ = 2 * #(C.colorFinset \ C.multiColors) := by simp [Nat.mul_comm]

/-- Double-counting inequality with multi-color correction:
`∑ v : V, C.saturatedColorCount {v} + #C.multiColors ≤ 2 * #C.colorFinset`. -/
theorem sum_saturatedColorCount_singleton_add_card_multiColors_le (C : G.EdgeLabeling K)
    [Fintype V] [Fintype G.edgeSet] [DecidableEq K] :
    ∑ v : V, C.saturatedColorCount {v} + #C.multiColors ≤ 2 * #C.colorFinset := by
  have hle_multi :
      ∑ r ∈ C.multiColors, ({v : V | r ∈ C.saturatedColors {v}}).ncard ≤ #C.multiColors := by
    calc ∑ r ∈ C.multiColors, ({v : V | r ∈ C.saturatedColors {v}}).ncard
        ≤ ∑ _r ∈ C.multiColors, 1 :=
            Finset.sum_le_sum fun r hr ↦ ncard_singleton_saturated_le_one C hr
      _ = #C.multiColors := by simp
  have hsub := Finset.card_le_card C.multiColors_subset_colorFinset
  rw [C.sum_saturatedColorCount_singleton_eq]
  omega

/-- Subtracted form of the double-counting bound:
`∑ v : V, C.saturatedColorCount {v} ≤ 2 * #C.colorFinset - #C.multiColors`. -/
theorem sum_saturatedColorCount_singleton_le_two_mul_sub (C : G.EdgeLabeling K)
    [Fintype V] [Fintype G.edgeSet] [DecidableEq K] :
    ∑ v : V, C.saturatedColorCount {v} ≤ 2 * #C.colorFinset - #C.multiColors := by
  have h := C.sum_saturatedColorCount_singleton_add_card_multiColors_le; omega

/-- Direct double-counting bound on singleton color saturations:
`∑ v : V, C.saturatedColorCount {v} ≤ 2 * #C.colorFinset`. -/
theorem sum_saturatedColorCount_singleton_le (C : G.EdgeLabeling K)
    [Fintype V] [Fintype G.edgeSet] [DecidableEq K] :
    ∑ v : V, C.saturatedColorCount {v} ≤ 2 * #C.colorFinset :=
  C.sum_saturatedColorCount_singleton_le_two_mul_sub.trans (Nat.sub_le _ _)

/-- Equality forcing in singleton double-counting: if equality holds in
`∑ v : V, C.saturatedColorCount {v} + #C.multiColors = 2 * #C.colorFinset`, then every
multi-edge color `α ∈ C.multiColors` is saturated by some single vertex `w : V`. -/
theorem exists_singleton_saturatedColors_of_sum_eq (C : G.EdgeLabeling K)
    [Fintype V] [Fintype G.edgeSet] [DecidableEq K]
    (heq : ∑ v : V, C.saturatedColorCount {v} + #C.multiColors = 2 * #C.colorFinset)
    {α : K} (hα : α ∈ C.multiColors) : ∃ w : V, α ∈ C.saturatedColors {w} := by
  let f : K → ℕ := fun r ↦ ({v : V | r ∈ C.saturatedColors {v}}).ncard
  have hsub := Finset.card_le_card C.multiColors_subset_colorFinset
  have hsum_eq : ∑ r ∈ C.multiColors, f r = #C.multiColors := by
    have h1 : ∑ v : V, C.saturatedColorCount {v} =
        2 * (#C.colorFinset - #C.multiColors) + ∑ r ∈ C.multiColors, f r :=
      C.sum_saturatedColorCount_singleton_eq
    omega
  by_contra hno
  push Not at hno
  have hemp : ({v : V | α ∈ C.saturatedColors {v}} : Set V) = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv ↦ hno v hv
  have hfα : f α = 0 := by dsimp [f]; rw [hemp, Set.ncard_empty]
  have hlt : ∑ r ∈ C.multiColors, f r < #C.multiColors := by
    rw [← Finset.sum_erase_add C.multiColors f hα, hfα, add_zero]
    have hle_rest : ∑ r ∈ C.multiColors.erase α, f r ≤ #(C.multiColors.erase α) := by
      calc ∑ r ∈ C.multiColors.erase α, f r
          ≤ ∑ _r ∈ C.multiColors.erase α, 1 := Finset.sum_le_sum fun r hr ↦
              ncard_singleton_saturated_le_one C (Finset.mem_of_mem_erase hr)
        _ = #(C.multiColors.erase α) := by simp
    have hcard_erase := Finset.card_erase_add_one hα
    omega
  omega

/-- Specialization of `exists_singleton_saturatedColors_of_sum_eq` when `C.multiColors = {α}`. -/
theorem exists_singleton_saturatedColors_of_multiColors_eq_singleton (C : G.EdgeLabeling K)
    [Fintype V] [Fintype G.edgeSet] [DecidableEq K]
    (heq : ∑ v : V, C.saturatedColorCount {v} = 2 * #C.colorFinset - #C.multiColors)
    {α : K} (hmulti : C.multiColors = {α}) : ∃ w : V, α ∈ C.saturatedColors {w} := by
  have hsub := Finset.card_le_card C.multiColors_subset_colorFinset
  exact C.exists_singleton_saturatedColors_of_sum_eq (by omega)
    (hmulti ▸ Finset.mem_singleton_self α)

/-- The set of colors **ideally saturated** by `A : Set V`, i.e., saturated by `A` and by no
proper subset `B ⊂ A`. -/
def ideallySaturatedColors (C : G.EdgeLabeling K) (A : Set V) : Set K :=
  {r ∈ C.saturatedColors A | ∀ B ⊂ A, r ∉ C.saturatedColors B}

/-- Definitional expansion of `EdgeLabeling.ideallySaturatedColors`. -/
lemma ideallySaturatedColors_def (C : G.EdgeLabeling K) (A : Set V) :
    C.ideallySaturatedColors A = {r ∈ C.saturatedColors A | ∀ B ⊂ A, r ∉ C.saturatedColors B} :=
  rfl

/-- Membership characterization of `EdgeLabeling.ideallySaturatedColors`. -/
@[simp, grind =]
lemma mem_ideallySaturatedColors_iff {C : G.EdgeLabeling K} {A : Set V} {r : K} :
    r ∈ C.ideallySaturatedColors A ↔ r ∈ C.saturatedColors A ∧ ∀ B ⊂ A, r ∉ C.saturatedColors B :=
  Iff.rfl

/-- Every ideally saturated color of `A` is saturated by `A`. -/
lemma ideallySaturatedColors_subset_saturatedColors (C : G.EdgeLabeling K) (A : Set V) :
    C.ideallySaturatedColors A ⊆ C.saturatedColors A := fun _ hr ↦ hr.1

/-- No colors are ideally saturated by the empty vertex set. -/
@[simp]
lemma ideallySaturatedColors_empty (C : G.EdgeLabeling K) : C.ideallySaturatedColors ∅ = ∅ := by
  ext r; simp

/-- On a singleton vertex set `{v}`, ideal saturation coincides with saturation. -/
@[simp]
lemma ideallySaturatedColors_singleton (C : G.EdgeLabeling K) (v : V) :
    C.ideallySaturatedColors {v} = C.saturatedColors {v} := by
  ext r
  simp only [mem_ideallySaturatedColors_iff, and_iff_left_iff_imp]
  intro _ B hB
  rw [Set.ssubset_singleton_iff] at hB
  subst hB; simp

/-- Ideally saturated color sets are disjoint whenever one vertex set is a proper subset of the
other (`A ⊂ B` or `B ⊂ A`). Note: incomparable sets such as `{u}` and `{v}` can share an
ideally saturated color when that color appears on the single edge `{u, v}`. -/
lemma ideallySaturatedColors_disjoint (C : G.EdgeLabeling K) {A B : Set V}
    (hAB : A ⊂ B ∨ B ⊂ A) :
    Disjoint (C.ideallySaturatedColors A) (C.ideallySaturatedColors B) := by
  rw [Set.disjoint_left]
  intro r hrA hrB
  rcases hAB with h | h
  · exact hrB.2 A h hrA.1
  · exact hrA.2 B h hrB.1

/-- Disjointness of `ideallySaturatedColors` under strict inclusion `A ⊂ B`. -/
lemma ideallySaturatedColors_disjoint_of_ssubset (C : G.EdgeLabeling K) {A B : Set V}
    (hAB : A ⊂ B) : Disjoint (C.ideallySaturatedColors A) (C.ideallySaturatedColors B) :=
  C.ideallySaturatedColors_disjoint (Or.inl hAB)

/-- The finset of colors ideally saturated by `A : Set V`. -/
noncomputable def ideallySaturatedColorFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) : Finset K := by
  classical exact C.colorFinset.filter (· ∈ C.ideallySaturatedColors A)

/-- Definitional expansion of `EdgeLabeling.ideallySaturatedColorFinset`. -/
lemma ideallySaturatedColorFinset_def (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) :
    C.ideallySaturatedColorFinset A =
      @Finset.filter K (· ∈ C.ideallySaturatedColors A) (Classical.decPred _) C.colorFinset :=
  rfl

/-- Coercing `C.ideallySaturatedColorFinset A` to `Set K` recovers
`C.ideallySaturatedColors A`. -/
@[simp, norm_cast]
lemma coe_ideallySaturatedColorFinset (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) :
    (C.ideallySaturatedColorFinset A : Set K) = C.ideallySaturatedColors A := by
  classical
  ext r
  simp only [ideallySaturatedColorFinset, Finset.coe_filter, Set.mem_ofPred_eq,
    mem_colorFinset_iff, and_iff_right_iff_imp]
  exact fun hr ↦ hr.1.1

/-- Membership characterization of `EdgeLabeling.ideallySaturatedColorFinset`. -/
@[simp, grind =]
lemma mem_ideallySaturatedColorFinset_iff {C : G.EdgeLabeling K} [Fintype G.edgeSet]
    [DecidableEq K] {A : Set V} {r : K} :
    r ∈ C.ideallySaturatedColorFinset A ↔ r ∈ C.ideallySaturatedColors A := by
  rw [← Finset.mem_coe, coe_ideallySaturatedColorFinset]

/-- The number of colors ideally saturated by `A : Set V`. -/
noncomputable def ideallySaturatedColorCount (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) : ℕ := #(C.ideallySaturatedColorFinset A)

/-- Definitional expansion of `EdgeLabeling.ideallySaturatedColorCount`. -/
lemma ideallySaturatedColorCount_def (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (A : Set V) :
    C.ideallySaturatedColorCount A = #(C.ideallySaturatedColorFinset A) := rfl

/-- The empty vertex set ideally saturates `0` colors. -/
@[simp]
lemma ideallySaturatedColorCount_empty (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] : C.ideallySaturatedColorCount ∅ = 0 := by
  simp [ideallySaturatedColorCount_def, ideallySaturatedColorFinset]

/-- On a singleton vertex set `{v}`, `ideallySaturatedColorCount` equals `saturatedColorCount`. -/
@[simp]
lemma ideallySaturatedColorCount_singleton (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq K] (v : V) :
    C.ideallySaturatedColorCount {v} = C.saturatedColorCount {v} := by
  rw [ideallySaturatedColorCount_def, saturatedColorCount_def]
  congr 1; ext r; simp

/-- The ideally saturated color count of `A` is at most its saturated color count. -/
lemma ideallySaturatedColorCount_le_saturatedColorCount (C : G.EdgeLabeling K)
    [Fintype G.edgeSet] [DecidableEq K] (A : Set V) :
    C.ideallySaturatedColorCount A ≤ C.saturatedColorCount A := by
  refine Finset.card_le_card fun r hr ↦ ?_
  exact mem_saturatedColorFinset_iff.mpr (mem_ideallySaturatedColorFinset_iff.mp hr).1

end Saturation

/-! ### 3. Core Saturation Lemmas and K₃ Benchmarks -/

section CoreSaturation

variable {V K : Type*} {G : SimpleGraph V}

private lemma exists_finset_ideallySaturated_subset {C : G.EdgeLabeling K} {A : Finset V} {r : K}
    (hr : r ∈ C.saturatedColors (A : Set V)) :
    ∃ B ∈ A.powerset, r ∈ C.ideallySaturatedColors (B : Set V) := by
  classical
  let S : Finset (Finset V) := A.powerset.filter fun B ↦ r ∈ C.saturatedColors (B : Set V)
  have hAne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self A, hr⟩⟩
  obtain ⟨B, hBS, hBmin⟩ := Finset.exists_min_image S Finset.card hAne
  have hBpow : B ∈ A.powerset := (Finset.mem_filter.mp hBS).1
  refine ⟨B, hBpow, (Finset.mem_filter.mp hBS).2, fun S' hS' hsat' ↦ ?_⟩
  have hS'fin : S'.Finite := B.finite_toSet.subset hS'.le
  let B' : Finset V := hS'fin.toFinset
  have hB'ssub : B' ⊂ B := by rw [← Finset.coe_ssubset, hS'fin.coe_toFinset]; exact hS'
  have hB'pow : B' ∈ A.powerset :=
    Finset.mem_powerset.mpr (hB'ssub.subset.trans (Finset.mem_powerset.mp hBpow))
  have hmem : B' ∈ S := Finset.mem_filter.mpr ⟨hB'pow, hS'fin.coe_toFinset ▸ hsat'⟩
  exact absurd (hBmin B' hmem) (not_le_of_gt (Finset.card_lt_card hB'ssub))

/-- Every color saturated by `A : Set V` (on a finite vertex type) is ideally saturated by some
subset `B ⊆ A`. -/
theorem mem_saturatedColors_iff_exists_subset_ideallySaturated [Finite V]
    {C : G.EdgeLabeling K} {A : Set V} {r : K} :
    r ∈ C.saturatedColors A ↔ ∃ B ⊆ A, r ∈ C.ideallySaturatedColors B := by
  refine ⟨fun hr ↦ ?_, fun ⟨B, hBA, hBid⟩ ↦ C.saturatedColors_mono hBA hBid.1⟩
  have hAfin : A.Finite := Set.toFinite A
  obtain ⟨B, hBpow, hBid⟩ := exists_finset_ideallySaturated_subset (C := C)
    (A := hAfin.toFinset) (by simpa [hAfin.coe_toFinset] using hr)
  exact ⟨(B : Set V), (Finset.coe_subset.mpr (Finset.mem_powerset.mp hBpow)).trans
    hAfin.coe_toFinset.subset, hBid⟩

/-- Union bound over subsets: `C.saturatedColorCount (A : Set V)` is at most the sum of
`C.ideallySaturatedColorCount (B : Set V)` over `B ∈ A.powerset`. -/
theorem saturatedColorCount_le_sum_ideallySaturated (C : G.EdgeLabeling K)
    [Fintype G.edgeSet] [DecidableEq K] (A : Finset V) :
    C.saturatedColorCount (A : Set V) ≤
      ∑ B ∈ A.powerset, C.ideallySaturatedColorCount (B : Set V) := by
  have hsub : C.saturatedColorFinset (A : Set V) ⊆
      A.powerset.biUnion fun B ↦ C.ideallySaturatedColorFinset (B : Set V) := by
    intro r hr
    obtain ⟨B, hBpow, hBid⟩ :=
      exists_finset_ideallySaturated_subset (mem_saturatedColorFinset_iff.mp hr)
    exact Finset.mem_biUnion.mpr ⟨B, hBpow, mem_ideallySaturatedColorFinset_iff.mpr hBid⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- If color `r` is ideally saturated by `A` and `v ∈ A`, then `r` appears on an edge incident
to `v` (in fact on an edge meeting `A` only at `v`). -/
theorem mem_incidentColorSet_of_mem_ideallySaturatedColors {C : G.EdgeLabeling K}
    {A : Set V} {v : V} {r : K} (hr : r ∈ C.ideallySaturatedColors A) (hv : v ∈ A) :
    r ∈ C.incidentColorSet v := by
  have hssub : A \ {v} ⊂ A := ⟨Set.sdiff_subset, fun h ↦ (h hv).2 rfl⟩
  have hnot : r ∉ C.saturatedColors (A \ {v}) := hr.2 (A \ {v}) hssub
  rw [mem_saturatedColors_iff] at hnot
  push Not at hnot
  obtain ⟨e, hCer, hno⟩ := hnot hr.1.1
  obtain ⟨w, hwA, hwe⟩ := hr.1.2 e hCer
  have hwv : w = v := by by_contra hne; exact hno w ⟨hwA, hne⟩ hwe
  subst hwv
  obtain ⟨x, hx⟩ := e
  induction x using Sym2.ind with | _ a b =>
  simp only [Sym2.mem_iff] at hwe
  rcases hwe with rfl | rfl
  · exact ⟨b, hx, hCer⟩
  · exact ⟨a, hx.symm, by simpa [EdgeLabeling.get_eq, Sym2.eq_swap] using hCer⟩

/-- Sequential ideal saturation count along a vertex list `vs`: the sum of
`C.ideallySaturatedColorCount` over the non-empty prefixes `(vs.take (i + 1)).toFinset`. -/
noncomputable def seqIdealSatCount (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq V] [DecidableEq K] (vs : List V) : ℕ :=
  ∑ i ∈ Finset.range vs.length, C.ideallySaturatedColorCount (vs.take (i + 1)).toFinset

/-- Definitional expansion of `EdgeLabeling.seqIdealSatCount`. -/
lemma seqIdealSatCount_def (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq V] [DecidableEq K] (vs : List V) :
    C.seqIdealSatCount vs =
      ∑ i ∈ Finset.range vs.length, C.ideallySaturatedColorCount (vs.take (i + 1)).toFinset :=
  rfl

/-- The sequential ideal saturation count of the empty list is `0`. -/
@[simp]
lemma seqIdealSatCount_nil (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq V] [DecidableEq K] : C.seqIdealSatCount [] = 0 := by
  simp [seqIdealSatCount_def]

/-- The sequential ideal saturation count of a singleton list `[v]` is
`C.ideallySaturatedColorCount {v}`. -/
@[simp]
lemma seqIdealSatCount_singleton (C : G.EdgeLabeling K) [Fintype G.edgeSet]
    [DecidableEq V] [DecidableEq K] (v : V) :
    C.seqIdealSatCount [v] = C.ideallySaturatedColorCount {v} := by
  simp [seqIdealSatCount_def]

private lemma take_toFinset_ssubset_of_nodup {V : Type*} [DecidableEq V] {vs : List V}
    (hnodup : vs.Nodup) {i j : ℕ} (hij : i < j) (hj : j < vs.length) :
    ((vs.take (i + 1)).toFinset : Set V) ⊂ ((vs.take (j + 1)).toFinset : Set V) := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_coe, List.mem_toFinset] at hx ⊢
    exact List.IsPrefix.mem hx (List.take_prefix_take_left (by omega : i + 1 ≤ j + 1))
  · have hmem : vs[j] ∈ ((vs.take (j + 1)).toFinset : Set V) := by
      simp only [Finset.mem_coe, List.mem_toFinset]
      have hidx : j < (vs.take (j + 1)).length := by simp [List.length_take]; omega
      have hget : (vs.take (j + 1))[j] = vs[j] := List.getElem_take
      rw [← hget]
      exact List.getElem_mem hidx
    have hmem_i := hsub hmem
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_take_iff_getElem] at hmem_i
    obtain ⟨t, ht, ht_eq⟩ := hmem_i
    have htj : t = j := hnodup.getElem_inj_iff.mp ht_eq
    omega

/-- **Rainbow star extraction from sequential ideal saturation**: if `vs` has no duplicate vertices
and is nonempty, and `k + vs.length - 1 ≤ C.seqIdealSatCount vs`, then there exists a rainbow set
`E₀` of at least `k` edges all incident to `vs.head hnn` and containing no other vertex of `vs`,
each colored by a color saturated by some prefix `vs.take M` (`1 ≤ M ≤ vs.length`). -/
theorem exists_rainbow_star_edges_of_le_seqIdealSatCount (C : G.EdgeLabeling K)
    [Fintype G.edgeSet] [DecidableEq V] [DecidableEq K] {vs : List V}
    (hnodup : vs.Nodup) (hnn : vs ≠ []) {k : ℕ}
    (hk : k + vs.length - 1 ≤ C.seqIdealSatCount vs) :
    ∃ E₀ : Finset G.edgeSet, k ≤ #E₀ ∧
      (∀ e ∈ E₀, ∀ v ∈ vs, v ∈ (e : Sym2 V) ↔ v = vs.head hnn) ∧
      Set.InjOn C (E₀ : Set G.edgeSet) ∧
      (∀ e ∈ E₀, ∃ M ≤ vs.length, 1 ≤ M ∧
        C e ∈ C.saturatedColors ((vs.take M).toFinset : Set V)) := by
  classical
  let v₀ : V := vs.head hnn
  have hlen_pos : 0 < vs.length := List.length_pos_of_ne_nil hnn
  let A : ℕ → Set V := fun i ↦ ((vs.take (i + 1)).toFinset : Set V)
  let I : ℕ → Finset K := fun i ↦ C.ideallySaturatedColorFinset (A i)
  have hdisj : Set.PairwiseDisjoint (Finset.range vs.length : Set ℕ) I := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    change Disjoint (I i) (I j)
    rw [← Finset.disjoint_coe, coe_ideallySaturatedColorFinset, coe_ideallySaturatedColorFinset]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact C.ideallySaturatedColors_disjoint_of_ssubset
        (take_toFinset_ssubset_of_nodup hnodup hlt hj)
    · exact (C.ideallySaturatedColors_disjoint_of_ssubset
        (take_toFinset_ssubset_of_nodup hnodup hgt hi)).symm
  let S : Finset K := (Finset.range vs.length).biUnion I
  have hS_card : #S = C.seqIdealSatCount vs := by rw [Finset.card_biUnion hdisj]; rfl
  have hex_edge : ∀ r ∈ S, ∃ i < vs.length, ∃ e : G.edgeSet, ∃ w : V,
      r ∈ C.ideallySaturatedColors (A i) ∧ C e = r ∧ G.Adj v₀ w ∧
        (e : Sym2 V) = s(v₀, w) := by
    intro r hrS
    obtain ⟨i, hi_rng, hrI⟩ := Finset.mem_biUnion.mp hrS
    have hi : i < vs.length := Finset.mem_range.mp hi_rng
    have hr_id : r ∈ C.ideallySaturatedColors (A i) := mem_ideallySaturatedColorFinset_iff.mp hrI
    have hv₀_Ai : v₀ ∈ A i := by
      simp only [A, Finset.mem_coe, List.mem_toFinset]
      have h0 : 0 < (vs.take (i + 1)).length := by simp [List.length_take]; omega
      change vs.head hnn ∈ vs.take (i + 1)
      have hget : (vs.take (i + 1))[0] = vs[0] := List.getElem_take
      rw [List.head_eq_getElem hnn, ← hget]
      exact List.getElem_mem h0
    have hnot : r ∉ C.saturatedColors (A i \ {v₀}) :=
      hr_id.2 (A i \ {v₀}) ⟨Set.sdiff_subset, fun h ↦ (h hv₀_Ai).2 rfl⟩
    rw [mem_saturatedColors_iff] at hnot
    push Not at hnot
    obtain ⟨e, hCer, hno⟩ := hnot hr_id.1.1
    obtain ⟨u, huAi, hue⟩ := hr_id.1.2 e hCer
    have huv₀ : u = v₀ := by by_contra hne; exact hno u ⟨huAi, hne⟩ hue
    subst huv₀
    obtain ⟨x, hx⟩ := e
    induction x using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff] at hue
    rcases hue with rfl | rfl
    · exact ⟨i, hi, ⟨s(v₀, b), hx⟩, b, hr_id, hCer, hx, rfl⟩
    · exact ⟨i, hi, ⟨s(a, v₀), hx⟩, a, hr_id, hCer, hx.symm, Sym2.eq_swap⟩
  let iOf (r : {x : K // x ∈ S}) : ℕ := Classical.choose (hex_edge r.val r.property)
  let h1 (r : {x : K // x ∈ S}) := Classical.choose_spec (hex_edge r.val r.property)
  let eOf (r : {x : K // x ∈ S}) : G.edgeSet := Classical.choose (h1 r).2
  let h2 (r : {x : K // x ∈ S}) := Classical.choose_spec (h1 r).2
  let wOf (r : {x : K // x ∈ S}) : V := Classical.choose (h2 r)
  have hspec : ∀ r : {x : K // x ∈ S},
      iOf r < vs.length ∧ r.val ∈ C.ideallySaturatedColors (A (iOf r)) ∧
      C (eOf r) = r.val ∧ G.Adj v₀ (wOf r) ∧ (eOf r : Sym2 V) = s(v₀, wOf r) :=
    fun r ↦ ⟨(h1 r).1, Classical.choose_spec (h2 r)⟩
  have heOf_inj : Function.Injective eOf := fun r₁ r₂ heq ↦
    Subtype.ext (by rw [← (hspec r₁).2.2.1, ← (hspec r₂).2.2.1, heq])
  have hwOf_inj : Function.Injective wOf := fun r₁ r₂ heq ↦ heOf_inj (Subtype.ext (by
    rw [(hspec r₁).2.2.2.2, (hspec r₂).2.2.2.2, heq]))
  let S' : Finset {x : K // x ∈ S} := S.attach.filter fun r ↦ wOf r ∉ vs
  let B : Finset {x : K // x ∈ S} := S.attach.filter fun r ↦ wOf r ∈ vs
  have hB_sub : B.image wOf ⊆ vs.tail.toFinset := by
    intro w hw
    obtain ⟨r, hrB, rfl⟩ := Finset.mem_image.mp hw
    have hw_mem : wOf r ∈ vs := (Finset.mem_filter.mp hrB).2
    have hw_ne : wOf r ≠ v₀ := (G.ne_of_adj (hspec r).2.2.2.1).symm
    rw [← List.cons_head_tail hnn, List.mem_cons] at hw_mem
    exact List.mem_toFinset.mpr (hw_mem.resolve_left hw_ne)
  have hB_card : #B ≤ vs.length - 1 := by
    calc #B = #(B.image wOf) := (Finset.card_image_of_injective B hwOf_inj).symm
      _ ≤ #vs.tail.toFinset := Finset.card_le_card hB_sub
      _ ≤ vs.tail.length := List.toFinset_card_le _
      _ = vs.length - 1 := List.length_tail
  have hpart : #S' + #B = #S := by
    have hdisj_SB : Disjoint S' B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    have hunion_SB : S' ∪ B = S.attach := by
      ext r; simp only [S', B, Finset.mem_union, Finset.mem_filter, Finset.mem_attach, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj_SB, hunion_SB, Finset.card_attach]
  have hkS' : k ≤ #S' := by omega
  let E₀ : Finset G.edgeSet := S'.image eOf
  refine ⟨E₀, ?_, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective S' heOf_inj]
  · intro e he v hv
    obtain ⟨r, hrS', rfl⟩ := Finset.mem_image.mp he
    have hw_not : wOf r ∉ vs := (Finset.mem_filter.mp hrS').2
    rw [(hspec r).2.2.2.2, Sym2.mem_iff]
    exact ⟨fun h ↦ h.elim id (fun hvw ↦ (hw_not (hvw ▸ hv)).elim), fun h ↦ Or.inl h⟩
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
    have hr_eq : r₁ = r₂ := Subtype.ext (by
      rw [← (hspec r₁).2.2.1, ← (hspec r₂).2.2.1]; exact heq)
    rw [hr_eq]
  · intro e he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
    have hi := (hspec r).1
    refine ⟨iOf r + 1, by omega, by omega, ?_⟩
    rw [(hspec r).2.2.1]
    exact (hspec r).2.1.1

end CoreSaturation

section Witnesses

/-- Rainbow `3`-edge-coloring of `K₃` (`⊤ : SimpleGraph (Fin 3)`) assigning color `-(x + y)` to
edge `{x, y}`. -/
def finThreeRainbow : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (fun x y _ ↦ -(x + y)) (fun x y _ ↦ by rw [add_comm])

/-- Definitional expansion of `EdgeLabeling.finThreeRainbow`. -/
lemma finThreeRainbow_def :
    finThreeRainbow =
      EdgeLabeling.mk (fun x y _ ↦ -(x + y)) (fun x y _ ↦ by rw [add_comm]) := rfl

/-- Evaluation of `EdgeLabeling.finThreeRainbow` on adjacent vertices of `K₃`. -/
@[simp, grind =]
lemma finThreeRainbow_get (x y : Fin 3) (h : x ≠ y) :
    finThreeRainbow.get x y h = -(x + y) := rfl

private lemma finThreeRainbow_mk (a b : Fin 3) (h : a ≠ b) :
    finThreeRainbow ⟨s(a, b), h⟩ = -(a + b) := rfl

private lemma finThreeRainbow_edge_mem (e : (⊤ : SimpleGraph (Fin 3)).edgeSet)
    (v : Fin 3) : finThreeRainbow e ≠ v ↔ v ∈ (e : Sym2 (Fin 3)) := by
  obtain ⟨x, hx⟩ := e
  induction x using Sym2.ind with | _ a b =>
  rw [mem_edgeSet, top_adj] at hx
  rw [finThreeRainbow_mk a b hx, Sym2.mem_iff]
  fin_cases v <;> fin_cases a <;> fin_cases b <;> first | exact absurd rfl hx | decide

/-- `EdgeLabeling.finThreeRainbow` is an injective (rainbow) edge labeling of `K₃`. -/
theorem injective_finThreeRainbow : Function.Injective finThreeRainbow := by
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  rw [mem_edgeSet, top_adj] at he₁ he₂
  rw [finThreeRainbow_mk a₁ b₁ he₁, finThreeRainbow_mk a₂ b₂ he₂] at h
  apply Subtype.ext
  rw [Sym2.eq_iff]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    first | exact absurd rfl he₁ | exact absurd rfl he₂ | exact absurd h (by decide) | decide

/-- `EdgeLabeling.finThreeRainbow` has a rainbow `3`-clique. -/
theorem hasRainbowClique_three_finThreeRainbow : finThreeRainbow.HasRainbowClique 3 :=
  ⟨Copy.id (⊤ : SimpleGraph (Fin 3)),
    injective_pullback_of_injective injective_finThreeRainbow Function.injective_id⟩

/-- Every color in `Fin 3` appears on `K₃` under `finThreeRainbow`. -/
@[simp]
lemma colorFinset_finThreeRainbow : finThreeRainbow.colorFinset = Finset.univ := by
  ext r
  simp only [mem_colorFinset_iff, mem_colorSet_iff, Finset.mem_univ, iff_true]
  fin_cases r
  · exact ⟨⟨s(1, 2), by decide⟩, by decide⟩
  · exact ⟨⟨s(0, 2), by decide⟩, by decide⟩
  · exact ⟨⟨s(0, 1), by decide⟩, by decide⟩

/-- Under `finThreeRainbow`, every single vertex of `K₃` saturates `2` colors. -/
theorem saturatedColorCount_singleton_finThreeRainbow (v : Fin 3) :
    finThreeRainbow.saturatedColorCount {v} = 2 := by
  classical
  have hset : finThreeRainbow.saturatedColorFinset {v} = Finset.univ.erase v := by
    ext r
    simp only [mem_saturatedColorFinset_iff, mem_saturatedColors_iff, Finset.mem_erase,
      Finset.mem_univ, and_true, Set.mem_singleton_iff, exists_eq_left]
    have hmem : r ∈ finThreeRainbow.colorSet := by
      rw [← mem_colorFinset_iff, colorFinset_finThreeRainbow]; exact Finset.mem_univ r
    refine ⟨fun ⟨_, h⟩ heq ↦ ?_, fun hne ↦ ⟨hmem, fun e hcer ↦ ?_⟩⟩
    · obtain ⟨e, he⟩ := mem_colorSet_iff.mp hmem
      have hve := h e he
      rw [← finThreeRainbow_edge_mem e v, he, heq] at hve
      exact hve rfl
    · rw [← finThreeRainbow_edge_mem e v, hcer]
      exact hne
  rw [saturatedColorCount_def, hset, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_fin]

/-- Under `finThreeRainbow`, every single vertex of `K₃` ideally saturates `2` colors. -/
theorem ideallySaturatedColorCount_finThreeRainbow (v : Fin 3) :
    finThreeRainbow.ideallySaturatedColorCount {v} = 2 := by
  rw [ideallySaturatedColorCount_singleton, saturatedColorCount_singleton_finThreeRainbow]

/-- Under `finThreeRainbow`, a pair `{u, v}` of distinct vertices saturates all `3` colors but
ideally saturates `0` colors. -/
theorem saturatedColorCount_pair_finThreeRainbow {u v : Fin 3} (huv : u ≠ v) :
    finThreeRainbow.saturatedColorCount {u, v} = 3 ∧
      finThreeRainbow.ideallySaturatedColorCount {u, v} = 0 := by
  classical
  have hsat : finThreeRainbow.saturatedColorFinset {u, v} = Finset.univ := by
    ext r
    simp only [mem_saturatedColorFinset_iff, mem_saturatedColors_iff, Finset.mem_univ, iff_true]
    refine ⟨by rw [← mem_colorFinset_iff, colorFinset_finThreeRainbow]; exact Finset.mem_univ r,
      fun e _ ↦ ?_⟩
    obtain ⟨x, hx⟩ := e
    induction x using Sym2.ind with | _ a b =>
    rw [mem_edgeSet, top_adj] at hx
    fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases b <;> simp_all
  have hid : finThreeRainbow.ideallySaturatedColorFinset {u, v} = ∅ := by
    ext r
    simp only [mem_ideallySaturatedColorFinset_iff, mem_ideallySaturatedColors_iff,
      Finset.notMem_empty, iff_false, not_and]
    intro _
    push Not
    have hmem : r ∈ finThreeRainbow.colorSet := by
      rw [← mem_colorFinset_iff, colorFinset_finThreeRainbow]; exact Finset.mem_univ r
    have hex : ∃ w ∈ ({u, v} : Set (Fin 3)), w ≠ r := by
      fin_cases u <;> fin_cases v <;> fin_cases r <;> simp_all
    obtain ⟨w, hw, hwr⟩ := hex
    refine ⟨{w}, ⟨Set.singleton_subset_iff.mpr hw, fun hsub ↦ ?_⟩, hmem, fun e hcer ↦ ?_⟩
    · rcases hw with rfl | rfl
      · exact huv (hsub (by simp : v ∈ ({w, v} : Set (Fin 3)))).symm
      · exact huv (hsub (by simp : u ∈ ({u, w} : Set (Fin 3))))
    · refine ⟨w, Set.mem_singleton w, ?_⟩
      rw [← finThreeRainbow_edge_mem e w, hcer]
      exact hwr.symm
  refine ⟨?_, ?_⟩
  · rw [saturatedColorCount_def, hsat, Finset.card_fin]
  · rw [ideallySaturatedColorCount_def, hid, Finset.card_empty]

/-- `[Nontrivial]` `K₃` benchmark witness: there exists a rainbow `3`-edge-coloring of
`⊤ : SimpleGraph (Fin 3)` with a rainbow `3`-clique, `#C.colorFinset = 3`,
`∑ v, C.saturatedColorCount {v} = 2 * #C.colorFinset`, and `C.ideallySaturatedColorCount {v} = 2`
for every `v`. -/
theorem exists_nontrivial_rainbow_clique_fin_three :
    Nontrivial (Fin 3) ∧
    ∃ C : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 3),
      Function.Injective C ∧ C.HasRainbowClique 3 ∧ #C.colorFinset = 3 ∧
      ∑ v : Fin 3, C.saturatedColorCount {v} = 2 * #C.colorFinset ∧
      (∀ v : Fin 3, C.ideallySaturatedColorCount {v} = 2) :=
  ⟨inferInstance, finThreeRainbow, injective_finThreeRainbow,
    hasRainbowClique_three_finThreeRainbow, by simp,
    by simp [saturatedColorCount_singleton_finThreeRainbow],
    ideallySaturatedColorCount_finThreeRainbow⟩

/-- `[Nontrivial]` `K₃` sharpness witness for the `#multiColors = 1` equality case in singleton
double-counting: coloring `s(0, 1)` and `s(0, 2)` with `0` and `s(1, 2)` with `1` yields
`#C.multiColors = 1`, `∑ v, C.saturatedColorCount {v} + #C.multiColors = 2 * #C.colorFinset`,
and `0 ∈ C.saturatedColors {0}` while `¬ C.HasRainbowClique 3`. -/
theorem exists_sharp_multiColors_one_fin_three :
    ∃ C : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2),
      ¬ C.HasRainbowClique 3 ∧ C.multiColors = {0} ∧
      ∑ v : Fin 3, C.saturatedColorCount {v} + #C.multiColors = 2 * #C.colorFinset ∧
      (0 : Fin 2) ∈ C.saturatedColors {0} := by
  classical
  let C : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun x y _ ↦ if x = 0 ∨ y = 0 then 0 else 1)
      (fun x y _ ↦ by simp only [or_comm])
  have hCmk : ∀ a b (h : a ≠ b),
      C ⟨s(a, b), h⟩ = if a = 0 ∨ b = 0 then 0 else 1 := fun _ _ _ ↦ rfl
  have hcol : C.colorFinset = Finset.univ := by
    ext r
    simp only [mem_colorFinset_iff, mem_colorSet_iff, Finset.mem_univ, iff_true]
    fin_cases r
    · exact ⟨⟨s(0, 1), by decide⟩, by decide⟩
    · exact ⟨⟨s(1, 2), by decide⟩, by decide⟩
  have hmulti : C.multiColors = {0} := by
    ext r
    simp only [mem_multiColors_iff, hcol, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases r
    · refine ⟨fun _ ↦ rfl, fun _ ↦ (Set.one_lt_ncard (Set.toFinite _)).mpr
        ⟨⟨s(0, 1), by decide⟩, by rw [Set.mem_ofPred_eq, hCmk 0 1 (by decide)]; decide,
         ⟨s(0, 2), by decide⟩, by rw [Set.mem_ofPred_eq, hCmk 0 2 (by decide)]; decide,
         by decide⟩⟩
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
      change 2 ≤ ({e : (⊤ : SimpleGraph (Fin 3)).edgeSet | C e = 1}).ncard at h
      have huniq : ({e : (⊤ : SimpleGraph (Fin 3)).edgeSet | C e = 1} :
          Set (⊤ : SimpleGraph (Fin 3)).edgeSet) = {⟨s(1, 2), by decide⟩} := by
        ext ⟨x, hx⟩
        induction x using Sym2.ind with | _ a b =>
        rw [mem_edgeSet, top_adj] at hx
        simp only [Set.mem_ofPred_eq, hCmk a b hx, Set.mem_singleton_iff, Subtype.ext_iff]
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hx | decide
      rw [huniq, Set.ncard_singleton] at h
      exact absurd h (by decide)
  have hsat_iff : ∀ v : Fin 3, ∀ r : Fin 2,
      r ∈ C.saturatedColors {v} ↔ ((v = 0 ∧ r = 0) ∨ (v ≠ 0 ∧ r = 1)) := by
    intro v r
    simp only [mem_saturatedColors_iff, Set.mem_singleton_iff, exists_eq_left]
    have hrC : r ∈ C.colorSet := by rw [← mem_colorFinset_iff, hcol]; exact Finset.mem_univ r
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hrC, fun ⟨x, hx⟩ hcx ↦ ?_⟩⟩
    · fin_cases v <;> fin_cases r
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd (h ⟨s(1, 2), by decide⟩ (by decide)) (by decide)
      · exact absurd (h ⟨s(0, 2), by decide⟩ (by decide)) (by decide)
      · exact Or.inr ⟨by decide, rfl⟩
      · exact absurd (h ⟨s(0, 1), by decide⟩ (by decide)) (by decide)
      · exact Or.inr ⟨by decide, rfl⟩
    · induction x using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, top_adj] at hx
      rw [hCmk a b hx] at hcx
      rw [Sym2.mem_iff]
      rcases h with ⟨rfl, rfl⟩ | ⟨hv, rfl⟩
      · fin_cases a <;> fin_cases b <;> simp_all
      · fin_cases v <;> fin_cases a <;> fin_cases b <;> simp_all
  have hsat_card : ∀ v : Fin 3, C.saturatedColorCount {v} = 1 := by
    intro v
    have hs : C.saturatedColorFinset {v} = {if v = 0 then (0 : Fin 2) else 1} := by
      ext r
      rw [mem_saturatedColorFinset_iff, hsat_iff, Finset.mem_singleton]
      fin_cases v <;> fin_cases r <;> decide
    rw [saturatedColorCount_def, hs, Finset.card_singleton]
  have hno3 : ¬ C.HasRainbowClique 3 := by
    rintro ⟨f, hf⟩
    have hcard_le := Finset.card_le_card (C.colorFinset_pullback_hom_subset f.toHom)
    have hcard_eq : #(C.pullback f.toHom).colorFinset = #(⊤ : SimpleGraph (Fin 3)).edgeFinset :=
      (C.pullback f.toHom).card_colorFinset_eq_of_injective hf
    have he : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
    have hc : #C.colorFinset = 2 := by rw [hcol, Finset.card_fin]
    omega
  refine ⟨C, hno3, hmulti, ?_, (hsat_iff 0 0).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have hsum : ∑ v : Fin 3, C.saturatedColorCount {v} = 3 := by
    rw [Fin.sum_univ_three, hsat_card 0, hsat_card 1, hsat_card 2]
  rw [hsum, hmulti, Finset.card_singleton, hcol, Finset.card_fin]

end Witnesses

end SimpleGraph.EdgeLabeling
