module

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.EdgeColoring.RainbowBounds

/-!
# Rainbow-Forbidden Subgraphs, Color Degrees, and Thomason–Wagner

Reusable foundations for rainbow subgraph avoidance on edge-colored graphs and complete
graphs, the rainbow-forbidden preorder $H_1 \le H_2$, used-color and maximum-color-degree bounds,
and a proof of the Thomason–Wagner theorem on rainbow $4$-vertex paths under standard Lean axioms.

## Main declarations

- **Rainbow edge labelings and rainbow copies**: `SimpleGraph.EdgeLabeling.IsRainbowLabeling`,
  `SimpleGraph.EdgeLabeling.isRainbowLabeling_iff`,
  `SimpleGraph.EdgeLabeling.IsRainbowLabeling.colorDegree_eq_degree`,
  `SimpleGraph.EdgeLabeling.IsRainbowLabeling.card_edgeFinset_le_natCard`,
  `SimpleGraph.EdgeLabeling.IsRainbowGraphCopy`, `SimpleGraph.EdgeLabeling.isRainbowGraphCopy_iff`,
  `SimpleGraph.EdgeLabeling.IsRainbowGraphCopy.degree_le_colorDegree`,
  `SimpleGraph.Walk.IsPath.isRainbowGraphCopy_pathGraphCopy`,
  `SimpleGraph.EdgeLabeling.exists_isPath_isRainbow_of_isRainbowGraphCopy_pathGraph`.
- **Rainbow-free edge labelings**: `SimpleGraph.EdgeLabeling.IsRainbowFree`,
  `SimpleGraph.EdgeLabeling.isRainbowFree_iff`,
  `SimpleGraph.EdgeLabeling.IsRainbowFree.anti_left`,
  `SimpleGraph.EdgeLabeling.IsRainbowFree.congr_left`,
  `SimpleGraph.EdgeLabeling.IsRainbowFree.pullback`,
  `SimpleGraph.EdgeLabeling.IsRainbowFree.compRight`.
- **Used colors, color count, and maximum color degree**:
  `SimpleGraph.EdgeLabeling.usedColors`, `SimpleGraph.EdgeLabeling.colorCount`,
  `SimpleGraph.EdgeLabeling.maxColorDegree`,
  `SimpleGraph.EdgeLabeling.IsRainbowGraphCopy.card_edgeFinset_le_colorCount`,
  `SimpleGraph.EdgeLabeling.IsRainbowFree.of_colorCount_lt_card_edgeFinset`,
  `SimpleGraph.EdgeLabeling.IsRainbowGraphCopy.degree_le_maxColorDegree`,
  `SimpleGraph.EdgeLabeling.IsRainbowGraphCopy.maxDegree_le_maxColorDegree`,
  `SimpleGraph.EdgeLabeling.IsRainbowFree.of_maxColorDegree_lt_maxDegree`.
- **Rainbow-forbidden preorder and equivalence**: `SimpleGraph.RainbowPreorder`,
  `SimpleGraph.RainbowEquiv`, `SimpleGraph.RainbowPreorder.refl`,
  `SimpleGraph.RainbowPreorder.trans`, `SimpleGraph.RainbowPreorder.of_isContained`,
  `SimpleGraph.rainbowPreorder_congr`, `SimpleGraph.rainbowPreorder_iff_fin`,
  `SimpleGraph.RainbowPreorder.exists_threshold_forall_finite`.
- **Thomason–Wagner theorem and witnesses**:
  `SimpleGraph.TopEdgeLabeling.not_isRainbowFree_pathGraph_four_of_exists_four_colors`,
  `SimpleGraph.TopEdgeLabeling.not_isRainbowFree_pathGraph_four`,
  `SimpleGraph.RainbowPreorder.of_isContained_pathGraph_four`,
  `SimpleGraph.TopEdgeLabeling.exists_isRainbowGraphCopy_pathGraph_four_fin_four`,
  `SimpleGraph.TopEdgeLabeling.exists_three_color_isRainbowFree_pathGraph_four`.

## References

* Shun-ichi Maezawa, Akira Saito, *Preorder induced by rainbow forbidden subgraphs*,
  arXiv:2502.00667 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

namespace EdgeLabeling

/-! ### 1. Rainbow Edge Labelings and Rainbow Copies -/

section IsRainbowLabeling

variable {V V' W W' K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {H : SimpleGraph W} {H' : SimpleGraph W'}

/-- An edge labeling `C : G.EdgeLabeling K` is *rainbow* if distinct edges of `G` receive
distinct colors. -/
def IsRainbowLabeling (C : G.EdgeLabeling K) : Prop :=
  Function.Injective C

/-- Definitional expansion of `EdgeLabeling.IsRainbowLabeling`. -/
lemma isRainbowLabeling_def (C : G.EdgeLabeling K) :
    C.IsRainbowLabeling = Function.Injective C := rfl

/-- Characterization of `EdgeLabeling.IsRainbowLabeling`. -/
@[grind =]
lemma isRainbowLabeling_iff {C : G.EdgeLabeling K} :
    C.IsRainbowLabeling ↔ Function.Injective C := Iff.rfl

/-- Characterization of `EdgeLabeling.IsRainbowLabeling` in terms of `EdgeLabeling.get`. -/
lemma isRainbowLabeling_iff_get {C : G.EdgeLabeling K} :
    C.IsRainbowLabeling ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
        C.get u₁ v₁ h₁ = C.get u₂ v₂ h₂ → s(u₁, v₁) = s(u₂, v₂) := by
  refine ⟨fun hC u₁ v₁ u₂ v₂ h₁ h₂ heq ↦ congrArg Subtype.val (hC heq), fun hC e₁ e₂ heq ↦ ?_⟩
  rcases e₁ with ⟨s₁, h₁⟩
  rcases e₂ with ⟨s₂, h₂⟩
  induction s₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction s₂ using Sym2.ind with
    | _ u₂ v₂ =>
      exact Subtype.ext (hC h₁ h₂ heq)

/-- Distinct edges of a rainbow edge labeling have distinct colors. -/
lemma IsRainbowLabeling.ne_of_adj {C : G.EdgeLabeling K} (hC : C.IsRainbowLabeling)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    C.get u₁ v₁ h₁ ≠ C.get u₂ v₂ h₂ :=
  fun heq ↦ hne ((isRainbowLabeling_iff_get.mp hC) h₁ h₂ heq)

/-- Every edge labeling of the edgeless graph `⊥` is rainbow. -/
@[simp]
lemma isRainbowLabeling_bot (C : (⊥ : SimpleGraph V).EdgeLabeling K) : C.IsRainbowLabeling :=
  fun e ↦ False.elim (by simpa using e.property)

private lemma pullback_pullback (C : G.EdgeLabeling K) (g : G' →g G) (f : H →g G') :
    (C.pullback g).pullback f = C.pullback (g.comp f) := by
  funext e
  apply congrArg C
  apply Subtype.ext
  change Sym2.map g (Sym2.map f e.val) = Sym2.map (g ∘ f) e.val
  exact Sym2.map_map e.val

/-- Pulling back a rainbow edge labeling along a copy preserves rainbow-ness. -/
lemma IsRainbowLabeling.pullback {C : G.EdgeLabeling K} (hC : C.IsRainbowLabeling) (f : Copy G' G) :
    (C.pullback f.toHom).IsRainbowLabeling :=
  hC.comp (Hom.mapEdgeSet.injective f.toHom f.injective)

/-- If post-composing `C` with `φ : K → K'` yields a rainbow labeling, then `C` is rainbow. -/
lemma IsRainbowLabeling.of_compRight {C : G.EdgeLabeling K} {φ : K → K'}
    (hC : (C.compRight φ).IsRainbowLabeling) : C.IsRainbowLabeling :=
  fun _ _ heq ↦ hC (congrArg φ heq)

/-- Post-composition by an injective color map preserves and reflects rainbow-ness. -/
lemma isRainbowLabeling_compRight_iff {C : G.EdgeLabeling K} {φ : K → K'}
    (hφ : Function.Injective φ) :
    (C.compRight φ).IsRainbowLabeling ↔ C.IsRainbowLabeling :=
  ⟨IsRainbowLabeling.of_compRight, fun hC ↦ hφ.comp hC⟩

/-- At every locally finite vertex of a rainbow labeling, color degree equals graph degree. -/
lemma IsRainbowLabeling.colorDegree_eq_degree {C : G.EdgeLabeling K} (hC : C.IsRainbowLabeling)
    [G.LocallyFinite] (v : V) : C.colorDegree v = G.degree v := by
  classical
  refine le_antisymm (C.colorDegree_le_degree v) ?_
  let f : G.neighborFinset v → K := fun u ↦
    C.get v u.val ((G.mem_neighborFinset v u.val).mp u.property)
  have hf_inj : Function.Injective f := by
    rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
    have hs := isRainbowLabeling_iff_get.mp hC ((G.mem_neighborFinset v u₁).mp hu₁)
      ((G.mem_neighborFinset v u₂).mp hu₂) heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, h12⟩ | ⟨hv2, _⟩
    · exact Subtype.ext h12
    · exact absurd hv2 ((G.mem_neighborFinset v u₂).mp hu₂).ne
  have himg : ((G.neighborFinset v).attach.image f : Set K) ⊆ C.incidentColorSet v := by
    intro c hc
    rw [Finset.mem_coe, Finset.mem_image] at hc
    obtain ⟨u, _, rfl⟩ := hc
    exact C.mem_incidentColorSet_of_adj ((G.mem_neighborFinset v u.val).mp u.property)
  calc G.degree v = (G.neighborFinset v).attach.card := by
        simp [SimpleGraph.card_neighborFinset_eq_degree]
    _ = ((G.neighborFinset v).attach.image f).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
    _ = (((G.neighborFinset v).attach.image f : Finset K) : Set K).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ (C.incidentColorSet v).ncard :=
        Set.ncard_le_ncard himg (C.finite_incidentColorSet v)

/-- In a finite rainbow graph with finite palette `K`, `|E(G)| ≤ Nat.card K`. -/
lemma IsRainbowLabeling.card_edgeFinset_le_natCard {C : G.EdgeLabeling K} (hC : C.IsRainbowLabeling)
    [Fintype V] [DecidableRel G.Adj] [Finite K] :
    G.edgeFinset.card ≤ Nat.card K := by
  rw [G.edgeFinset_card, ← Nat.card_eq_fintype_card (α := G.edgeSet)]
  exact Nat.card_le_card_of_injective C hC

/-- In a finite rainbow graph with `[Fintype K]`, `|E(G)| ≤ Fintype.card K`. -/
lemma IsRainbowLabeling.card_edgeFinset_le_card {C : G.EdgeLabeling K} (hC : C.IsRainbowLabeling)
    [Fintype V] [DecidableRel G.Adj] [Fintype K] :
    G.edgeFinset.card ≤ Fintype.card K := by
  simpa [Nat.card_eq_fintype_card] using hC.card_edgeFinset_le_natCard

/-- A copy `f : Copy H G` is *rainbow* under `C : G.EdgeLabeling K` if all edges in the image of
`f` receive pairwise distinct colors. -/
def IsRainbowGraphCopy (C : G.EdgeLabeling K) (f : Copy H G) : Prop :=
  (C.pullback f.toHom).IsRainbowLabeling

/-- Definitional expansion of `EdgeLabeling.IsRainbowGraphCopy`. -/
lemma isRainbowGraphCopy_def (C : G.EdgeLabeling K) (f : Copy H G) :
    C.IsRainbowGraphCopy f = (C.pullback f.toHom).IsRainbowLabeling := rfl

/-- Characterization of `EdgeLabeling.IsRainbowGraphCopy`. -/
@[grind =]
lemma isRainbowGraphCopy_iff {C : G.EdgeLabeling K} {f : Copy H G} :
    C.IsRainbowGraphCopy f ↔ Function.Injective (C.pullback f.toHom) := Iff.rfl

/-- Edge-pair characterization of `EdgeLabeling.IsRainbowGraphCopy`. -/
lemma isRainbowGraphCopy_iff_get {C : G.EdgeLabeling K} {f : Copy H G} :
    C.IsRainbowGraphCopy f ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        C.get (f u₁) (f v₁) (f.toHom.map_adj h₁) = C.get (f u₂) (f v₂) (f.toHom.map_adj h₂) →
          s(u₁, v₁) = s(u₂, v₂) :=
  isRainbowLabeling_iff_get

/-- Distinct edges of a rainbow copy receive distinct colors. -/
lemma IsRainbowGraphCopy.ne_of_adj {C : G.EdgeLabeling K} {f : Copy H G}
    (hf : C.IsRainbowGraphCopy f)
    {u₁ v₁ u₂ v₂ : W} (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    C.get (f u₁) (f v₁) (f.toHom.map_adj h₁) ≠ C.get (f u₂) (f v₂) (f.toHom.map_adj h₂) :=
  IsRainbowLabeling.ne_of_adj hf h₁ h₂ hne

/-- Any copy from an empty vertex type is rainbow. -/
@[simp]
lemma isRainbowGraphCopy_of_isEmpty [IsEmpty W] (C : G.EdgeLabeling K) (f : Copy H G) :
    C.IsRainbowGraphCopy f :=
  fun e ↦ False.elim (IsEmpty.false (Quot.out e.val).1)

/-- Any copy of the edgeless graph `⊥` is rainbow. -/
@[simp]
lemma isRainbowGraphCopy_bot (C : G.EdgeLabeling K) (f : Copy (⊥ : SimpleGraph W) G) :
    C.IsRainbowGraphCopy f :=
  isRainbowLabeling_bot _

/-- Pullback compatibility of `EdgeLabeling.IsRainbowGraphCopy`. -/
@[simp]
lemma isRainbowGraphCopy_pullback_iff (C : G.EdgeLabeling K) (g : Copy G' G) (f : Copy H G') :
    (C.pullback g.toHom).IsRainbowGraphCopy f ↔ C.IsRainbowGraphCopy (g.comp f) := by
  simp only [isRainbowGraphCopy_def, pullback_pullback]
  rfl

/-- Composing a rainbow copy `f : Copy H G` on the left with `g : Copy H' H` yields a rainbow
copy `f.comp g`. -/
lemma IsRainbowGraphCopy.comp_left {C : G.EdgeLabeling K} {f : Copy H G}
    (hf : C.IsRainbowGraphCopy f)
    (g : Copy H' H) : C.IsRainbowGraphCopy (f.comp g) :=
  (isRainbowGraphCopy_pullback_iff C f g).mp (IsRainbowLabeling.pullback hf g)

/-- Any copy into a graph carrying a rainbow labeling is rainbow. -/
lemma IsRainbowLabeling.isRainbowGraphCopy {C : G.EdgeLabeling K} (hC : C.IsRainbowLabeling)
    (f : Copy H G) :
    C.IsRainbowGraphCopy f :=
  hC.pullback f

/-- If a copy is rainbow after relabeling colors by `φ`, it was already rainbow before. -/
lemma IsRainbowGraphCopy.of_compRight {C : G.EdgeLabeling K} {φ : K → K'} {f : Copy H G}
    (hf : (C.compRight φ).IsRainbowGraphCopy f) : C.IsRainbowGraphCopy f :=
  IsRainbowLabeling.of_compRight hf

/-- Relabeling colors by an injective map preserves and reflects rainbow copies. -/
lemma isRainbowGraphCopy_compRight_iff {C : G.EdgeLabeling K} {φ : K → K'}
    (hφ : Function.Injective φ)
    (f : Copy H G) : (C.compRight φ).IsRainbowGraphCopy f ↔ C.IsRainbowGraphCopy f :=
  isRainbowLabeling_compRight_iff hφ

/-- In a rainbow copy `f : Copy H G`, the `H`-degree of `w` is at most the color degree of `f w`
under `C`. -/
lemma IsRainbowGraphCopy.degree_le_colorDegree {C : G.EdgeLabeling K} {f : Copy H G}
    (hf : C.IsRainbowGraphCopy f) [H.LocallyFinite] (w : W)
    (hfin : (C.incidentColorSet (f w)).Finite) :
    H.degree w ≤ C.colorDegree (f w) := by
  rw [← IsRainbowLabeling.colorDegree_eq_degree hf w]
  exact C.colorDegree_pullback_le f hfin

/-- An edge labeling `C : G.EdgeLabeling K` is *rainbow `H`-free* if `G` contains no rainbow copy
of `H` under `C`. -/
def IsRainbowFree (C : G.EdgeLabeling K) (H : SimpleGraph W) : Prop :=
  ∀ f : Copy H G, ¬ C.IsRainbowGraphCopy f

/-- Definitional expansion of `EdgeLabeling.IsRainbowFree`. -/
lemma isRainbowFree_def (C : G.EdgeLabeling K) (H : SimpleGraph W) :
    C.IsRainbowFree H = ∀ f : Copy H G, ¬ C.IsRainbowGraphCopy f := rfl

/-- Characterization of `EdgeLabeling.IsRainbowFree`. -/
@[grind =]
lemma isRainbowFree_iff {C : G.EdgeLabeling K} {H : SimpleGraph W} :
    C.IsRainbowFree H ↔ ∀ f : Copy H G, ¬ C.IsRainbowGraphCopy f := Iff.rfl

/-- Negation of `EdgeLabeling.IsRainbowFree` yields a rainbow copy. -/
lemma not_isRainbowFree_iff {C : G.EdgeLabeling K} {H : SimpleGraph W} :
    ¬ C.IsRainbowFree H ↔ ∃ f : Copy H G, C.IsRainbowGraphCopy f := by
  simp [IsRainbowFree]

/-- If `H' ⊑ H` and `C` is rainbow `H'`-free, then `C` is rainbow `H`-free. -/
lemma IsRainbowFree.anti_left {C : G.EdgeLabeling K} (hsub : H' ⊑ H)
    (hfree : C.IsRainbowFree H') : C.IsRainbowFree H := by
  obtain ⟨g⟩ := hsub
  intro f hf
  exact hfree (f.comp g) (hf.comp_left g)

/-- Graph isomorphisms preserve rainbow-freeness in the pattern argument. -/
lemma IsRainbowFree.congr_left {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {C : G.EdgeLabeling K} (e : H₁ ≃g H₂) :
    C.IsRainbowFree H₁ ↔ C.IsRainbowFree H₂ :=
  ⟨fun h ↦ h.anti_left ⟨e.toCopy⟩, fun h ↦ h.anti_left ⟨e.symm.toCopy⟩⟩

/-- Pulling back a rainbow `H`-free labeling along a copy yields a rainbow `H`-free labeling. -/
lemma IsRainbowFree.pullback {C : G.EdgeLabeling K} (hfree : C.IsRainbowFree H) (g : Copy G' G) :
    (C.pullback g.toHom).IsRainbowFree H := by
  intro f hf
  exact hfree (g.comp f) ((isRainbowGraphCopy_pullback_iff C g f).mp hf)

/-- Restricting a rainbow `H`-free labeling of `G` to a spanning subgraph preserves
rainbow-freeness. -/
lemma IsRainbowFree.of_le {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {C : G₂.EdgeLabeling K}
    (hfree : C.IsRainbowFree H) : (C.pullback (Hom.ofLE hle)).IsRainbowFree H :=
  hfree.pullback (Copy.ofLE G₁ G₂ hle)

/-- Recoloring the palette of a rainbow `H`-free labeling cannot create a rainbow copy of `H`. -/
lemma IsRainbowFree.compRight {C : G.EdgeLabeling K} (hfree : C.IsRainbowFree H) (φ : K → K') :
    (C.compRight φ).IsRainbowFree H := by
  intro f hf
  exact hfree f hf.of_compRight

end IsRainbowLabeling

end EdgeLabeling

namespace Walk

section RainbowPathCopy

variable {V K : Type*} {G : SimpleGraph V}

/-- Every rainbow simple path `p : G.Walk u v` under `C` induces a rainbow copy of
`pathGraph (p.length + 1)` in `G`. -/
theorem IsPath.isRainbowGraphCopy_pathGraphCopy [DecidableEq V] {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {C : G.EdgeLabeling K} (hpr : p.IsRainbow C) :
    C.IsRainbowGraphCopy hp.pathGraphCopy := by
  classical
  rw [EdgeLabeling.isRainbowGraphCopy_iff]
  let f : Copy (pathGraph (p.length + 1)) G := hp.pathGraphCopy
  let ψ : (pathGraph (p.length + 1)).edgeSet → p.toSubgraph.coe.edgeSet :=
    hp.pathGraphIsoToSubgraph.toHom.mapEdgeSet
  have hmem_list : ∀ e : p.toSubgraph.coe.edgeSet,
      p.toSubgraph.coeCopy.toHom.mapEdgeSet e ∈ p.edgeList := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ x y =>
      have hmem : s(x.val, y.val) ∈ p.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hs
      exact Walk.mem_edgeList_iff.mpr hmem
  have hinj_sub : Function.Injective (C ∘ p.toSubgraph.coeCopy.toHom.mapEdgeSet) := by
    intro e₁ e₂ heq
    have hmem₁ := hmem_list e₁
    have hmem₂ := hmem_list e₂
    have hinj_list : ∀ {a b : G.edgeSet},
        a ∈ p.edgeList → b ∈ p.edgeList → C a = C b → a = b := by
      intro a b ha hb hceq
      have hidx : p.edgeList.idxOf a = p.edgeList.idxOf b := by
        have hi₁ := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
        have hi₂ := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
        have hlt₁ : p.edgeList.idxOf a < (p.edgeList.map (C ·)).length := by
          rw [List.length_map]
          exact List.idxOf_lt_length_iff.mpr ha
        have hlt₂ : p.edgeList.idxOf b < (p.edgeList.map (C ·)).length := by
          rw [List.length_map]
          exact List.idxOf_lt_length_iff.mpr hb
        have heq_map : (p.edgeList.map (C ·))[p.edgeList.idxOf a]'hlt₁ =
            (p.edgeList.map (C ·))[p.edgeList.idxOf b]'hlt₂ := by
          simpa [hi₁, hi₂] using hceq
        exact hpr.getElem_inj_iff.mp heq_map
      rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)]
      simp [hidx]
    exact (Hom.mapEdgeSet.injective p.toSubgraph.coeCopy.toHom p.toSubgraph.coeCopy.injective)
      (hinj_list hmem₁ hmem₂ heq)
  have hcomp : C.pullback f.toHom = (C ∘ p.toSubgraph.coeCopy.toHom.mapEdgeSet) ∘ ψ := by
    funext e
    apply congrArg C
    apply Subtype.ext
    change Sym2.map (p.toSubgraph.coeCopy.toHom ∘ hp.pathGraphIsoToSubgraph.toHom) e.val =
      Sym2.map p.toSubgraph.coeCopy.toHom (Sym2.map hp.pathGraphIsoToSubgraph.toHom e.val)
    exact (Sym2.map_map (g := p.toSubgraph.coeCopy.toHom)
      (f := hp.pathGraphIsoToSubgraph.toHom) e.val).symm
  rw [hcomp]
  exact hinj_sub.comp (Hom.mapEdgeSet.injective hp.pathGraphIsoToSubgraph.toHom
    hp.pathGraphIsoToSubgraph.injective)

end RainbowPathCopy

end Walk

namespace EdgeLabeling

/-- Any rainbow copy of `pathGraph (n + 1)` under `C : G.EdgeLabeling K` yields a rainbow simple
path of length `n` in `G`. -/
theorem exists_isPath_isRainbow_of_isRainbowGraphCopy_pathGraph {V K : Type*} {G : SimpleGraph V}
    {n : ℕ} {C : G.EdgeLabeling K} (f : Copy (pathGraph (n + 1)) G)
    (hf : C.IsRainbowGraphCopy f) :
    ∃ p : G.Walk (f ⟨0, Nat.succ_pos n⟩) (f ⟨n, Nat.lt_succ_self n⟩),
      p.length = n ∧ p.IsPath ∧ p.IsRainbow C := by
  classical
  have hwalk : ∃ p : (pathGraph (n + 1)).Walk ⟨0, Nat.succ_pos n⟩ ⟨n, Nat.lt_succ_self n⟩,
      p.length = n ∧ p.IsPath := by
    clear f hf C G
    induction n with
    | zero => exact ⟨Walk.nil, rfl, Walk.IsPath.nil⟩
    | succ m ih =>
      obtain ⟨q, hlen, hqp⟩ := ih
      let ι : pathGraph (m + 1) →g pathGraph (m + 2) :=
        ⟨Fin.castSucc, fun h ↦ by simpa [pathGraph_adj] using h⟩
      have hι_inj : Function.Injective ι := Fin.castSucc_injective (m + 1)
      let q' : (pathGraph (m + 2)).Walk ⟨0, by omega⟩ ⟨m, by omega⟩ := q.map ι
      have hq'p : q'.IsPath := hqp.map hι_inj
      have hadj : (pathGraph (m + 2)).Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
        simp [pathGraph_adj]
      have hnotmem : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉ q'.support := by
        intro hmem
        rw [Walk.support_map, List.mem_map] at hmem
        obtain ⟨x, _, hx⟩ := hmem
        have : x.val = m + 1 := congrArg Fin.val hx
        omega
      refine ⟨q'.concat hadj, ?_, hq'p.concat hnotmem hadj⟩
      rw [Walk.length_concat, Walk.length_map, hlen]
  obtain ⟨p₀, hp₀_len, hp₀_path⟩ := hwalk
  have hp₀_rb : p₀.IsRainbow (C.pullback f.toHom) :=
    hp₀_path.isTrail.isRainbow_of_injective hf
  refine ⟨p₀.map f.toHom, ?_, hp₀_path.map f.injective, ?_⟩
  · rw [Walk.length_map, hp₀_len]
  · rwa [Walk.isRainbow_map_iff]

end EdgeLabeling

/-! ### 2. Used Colors, Color Count, and Maximum Color Degree -/

namespace EdgeLabeling

section ColorCount

variable {V V' W K K' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}

/-- The set of colors realized on at least one edge of `G` under `C`. -/
def usedColors (C : G.EdgeLabeling K) : Set K :=
  Set.range C

/-- Definitional expansion of `EdgeLabeling.usedColors`. -/
lemma usedColors_def (C : G.EdgeLabeling K) : C.usedColors = Set.range C := rfl

/-- Membership characterization for `EdgeLabeling.usedColors`. -/
@[simp, grind =]
lemma mem_usedColors_iff {C : G.EdgeLabeling K} {c : K} :
    c ∈ C.usedColors ↔ ∃ e : G.edgeSet, C e = c := Iff.rfl

/-- Every realized edge color `C.get u v h` belongs to `C.usedColors`. -/
lemma mem_usedColors_get (C : G.EdgeLabeling K) {u v : V} (h : G.Adj u v) :
    C.get u v h ∈ C.usedColors :=
  ⟨⟨s(u, v), h⟩, rfl⟩

/-- When `G` has finitely many edges (in particular when `V` is finite), `C.usedColors` is
finite. -/
lemma finite_usedColors (C : G.EdgeLabeling K) [Finite G.edgeSet] : C.usedColors.Finite :=
  Set.finite_range C

/-- Pulling back an edge labeling along a homomorphism shrinks `usedColors`. -/
lemma usedColors_pullback_subset (C : G.EdgeLabeling K) (f : G' →g G) :
    (C.pullback f).usedColors ⊆ C.usedColors := by
  rintro c ⟨e, rfl⟩
  exact ⟨f.mapEdgeSet e, rfl⟩

/-- Post-composing an edge labeling by `φ : K → K'` maps `usedColors` by `φ`. -/
@[simp]
lemma usedColors_compRight (C : G.EdgeLabeling K) (φ : K → K') :
    (C.compRight φ).usedColors = φ '' C.usedColors := by
  ext c'
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨C e, ⟨e, rfl⟩, rfl⟩
  · rintro ⟨c, ⟨e, rfl⟩, rfl⟩
    exact ⟨e, rfl⟩

/-- The number of distinct colors realized by `C : G.EdgeLabeling K` (totalized to `0` if
`C.usedColors` is infinite). -/
noncomputable def colorCount (C : G.EdgeLabeling K) : ℕ :=
  C.usedColors.ncard

/-- Definitional expansion of `EdgeLabeling.colorCount`. -/
lemma colorCount_def (C : G.EdgeLabeling K) : C.colorCount = C.usedColors.ncard := rfl

/-- Pulling back an edge labeling does not increase `colorCount` when the target edge set is
finite. -/
lemma colorCount_pullback_le (C : G.EdgeLabeling K) [Finite G.edgeSet] (f : G' →g G) :
    (C.pullback f).colorCount ≤ C.colorCount :=
  Set.ncard_le_ncard (C.usedColors_pullback_subset f) C.finite_usedColors

/-- Post-composition does not increase `colorCount` when `C.usedColors` is finite. -/
lemma colorCount_compRight_le (C : G.EdgeLabeling K) [Finite G.edgeSet] (φ : K → K') :
    (C.compRight φ).colorCount ≤ C.colorCount := by
  rw [colorCount_def, colorCount_def, usedColors_compRight]
  exact Set.ncard_image_le C.finite_usedColors

/-- Lower bound on `colorCount` from `k` pairwise distinct realized colors. -/
lemma le_colorCount_of_injective_fin (C : G.EdgeLabeling K) (hfin : C.usedColors.Finite)
    {k : ℕ} (g : Fin k → K) (hinj : Function.Injective g) (hmem : ∀ i, g i ∈ C.usedColors) :
    k ≤ C.colorCount := by
  have hle : (Set.range g).ncard ≤ C.usedColors.ncard := by
    refine Set.ncard_le_ncard ?_ hfin
    rintro c ⟨i, rfl⟩
    exact hmem i
  have hcard : (Set.range g).ncard = k := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective g hinj).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  simpa [colorCount_def, hcard] using hle

/-- In a rainbow copy `f : Copy H G`, the edge count of finite `H` is at most `C.colorCount`
whenever `C.usedColors` is finite. -/
lemma IsRainbowGraphCopy.card_edgeFinset_le_colorCount {C : G.EdgeLabeling K} {f : Copy H G}
    (hf : C.IsRainbowGraphCopy f) [Fintype W] [DecidableRel H.Adj] (hfin : C.usedColors.Finite) :
    H.edgeFinset.card ≤ C.colorCount := by
  let g : H.edgeSet → K := C.pullback f.toHom
  have hsub : Set.range g ⊆ C.usedColors := by
    rintro c ⟨e, rfl⟩
    exact ⟨f.toHom.mapEdgeSet e, rfl⟩
  have hncard := Set.ncard_le_ncard hsub hfin
  have hcard : (Set.range g).ncard = H.edgeFinset.card := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective g hf).symm,
      Nat.card_eq_fintype_card, H.card_edgeSet]
  simpa [colorCount_def, hcard] using hncard

/-- If `C` uses strictly fewer colors than `|E(H)|`, then `C` is rainbow `H`-free. -/
lemma IsRainbowFree.of_colorCount_lt_card_edgeFinset {C : G.EdgeLabeling K}
    [Fintype W] [DecidableRel H.Adj] (hfin : C.usedColors.Finite)
    (hlt : C.colorCount < H.edgeFinset.card) : C.IsRainbowFree H := by
  intro f hf
  have hle := hf.card_edgeFinset_le_colorCount hfin
  omega

/-- The maximum color degree `Δ_c(G, C)` over all vertices of a finite graph `G`. -/
noncomputable def maxColorDegree [Fintype V] (C : G.EdgeLabeling K) : ℕ :=
  Finset.univ.sup C.colorDegree

/-- Definitional expansion of `EdgeLabeling.maxColorDegree`. -/
lemma maxColorDegree_def [Fintype V] (C : G.EdgeLabeling K) :
    C.maxColorDegree = Finset.univ.sup C.colorDegree := rfl

/-- Every vertex's color degree is at most `C.maxColorDegree`. -/
lemma colorDegree_le_maxColorDegree [Fintype V] (C : G.EdgeLabeling K) (v : V) :
    C.colorDegree v ≤ C.maxColorDegree :=
  Finset.le_sup (Finset.mem_univ v)

/-- Upper-bound characterization of `EdgeLabeling.maxColorDegree`. -/
lemma maxColorDegree_le_iff [Fintype V] {C : G.EdgeLabeling K} {k : ℕ} :
    C.maxColorDegree ≤ k ↔ ∀ v : V, C.colorDegree v ≤ k := by
  simp [maxColorDegree_def]

/-- `C.maxColorDegree ≤ G.maxDegree` for any finite graph `G`. -/
lemma maxColorDegree_le_maxDegree [Fintype V] [DecidableRel G.Adj] (C : G.EdgeLabeling K) :
    C.maxColorDegree ≤ G.maxDegree :=
  maxColorDegree_le_iff.mpr fun v ↦
    (C.colorDegree_le_degree v).trans (G.degree_le_maxDegree v)

/-- In a rainbow copy `f : Copy H G` in a finite host graph, every vertex degree of `H` is at most
`C.maxColorDegree`. -/
lemma IsRainbowGraphCopy.degree_le_maxColorDegree [Fintype V] {C : G.EdgeLabeling K}
    {f : Copy H G} (hf : C.IsRainbowGraphCopy f) [H.LocallyFinite] (w : W) :
    H.degree w ≤ C.maxColorDegree :=
  (hf.degree_le_colorDegree w (C.finite_incidentColorSet_of_finite (f w))).trans
    (C.colorDegree_le_maxColorDegree (f w))

/-- In a rainbow copy `f : Copy H G` between finite graphs, `H.maxDegree ≤ C.maxColorDegree`. -/
lemma IsRainbowGraphCopy.maxDegree_le_maxColorDegree [Fintype V] [Fintype W] [DecidableRel H.Adj]
    {C : G.EdgeLabeling K} {f : Copy H G} (hf : C.IsRainbowGraphCopy f) :
    H.maxDegree ≤ C.maxColorDegree :=
  H.maxDegree_le_of_forall_degree_le _ fun w ↦ hf.degree_le_maxColorDegree w

/-- If `C.maxColorDegree < H.maxDegree`, then `C` is rainbow `H`-free. -/
lemma IsRainbowFree.of_maxColorDegree_lt_maxDegree [Fintype V] [Fintype W] [DecidableRel H.Adj]
    {C : G.EdgeLabeling K} (hlt : C.maxColorDegree < H.maxDegree) :
    C.IsRainbowFree H := by
  intro f hf
  have hle := hf.maxDegree_le_maxColorDegree
  omega

end ColorCount

end EdgeLabeling

namespace TopEdgeLabeling

variable {V V' W K : Type*} {H : SimpleGraph W}

/-- Pulling back a rainbow `H`-free edge labeling of a complete graph along `f : V' ↪ V` yields
a rainbow `H`-free labeling on `V'`. -/
lemma IsRainbowFree.pullback {C : TopEdgeLabeling V K} (hfree : C.IsRainbowFree H) (f : V' ↪ V) :
    (C.pullback f).IsRainbowFree H :=
  EdgeLabeling.IsRainbowFree.pullback hfree ⟨⟨f, by simp⟩, f.injective⟩

end TopEdgeLabeling

/-! ### 3. Rainbow-Forbidden Preorder and Equivalence -/

section Preorder

variable {W₁ W₂ W₃ W₄ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
  {H₃ : SimpleGraph W₃} {H₄ : SimpleGraph W₄}

/-- `RainbowPreorder H₁ H₂` asserts that there exists a positive integer `t` such that every
edge-colored finite complete graph colored in at least `t` colors that is rainbow `H₁`-free is also
rainbow `H₂`-free. -/
def RainbowPreorder (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : Prop :=
  ∃ t : ℕ, 0 < t ∧
    ∀ (V : Type) [Fintype V] (C : TopEdgeLabeling V ℕ),
      t ≤ C.colorCount → C.IsRainbowFree H₁ → C.IsRainbowFree H₂

/-- Definitional expansion of `SimpleGraph.RainbowPreorder`. -/
lemma rainbowPreorder_def (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    RainbowPreorder H₁ H₂ =
      (∃ t : ℕ, 0 < t ∧
        ∀ (V : Type) [Fintype V] (C : TopEdgeLabeling V ℕ),
          t ≤ C.colorCount → C.IsRainbowFree H₁ → C.IsRainbowFree H₂) := rfl

/-- Characterization of `SimpleGraph.RainbowPreorder`. -/
@[grind =]
lemma rainbowPreorder_iff {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} :
    RainbowPreorder H₁ H₂ ↔
      ∃ t : ℕ, 0 < t ∧
        ∀ (V : Type) [Fintype V] (C : TopEdgeLabeling V ℕ),
          t ≤ C.colorCount → C.IsRainbowFree H₁ → C.IsRainbowFree H₂ := Iff.rfl

/-- Mutual rainbow preorder equivalence `H₁ ≈ᵣ H₂`. -/
def RainbowEquiv (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) : Prop :=
  RainbowPreorder H₁ H₂ ∧ RainbowPreorder H₂ H₁

/-- Definitional expansion of `SimpleGraph.RainbowEquiv`. -/
lemma rainbowEquiv_def (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    RainbowEquiv H₁ H₂ = (RainbowPreorder H₁ H₂ ∧ RainbowPreorder H₂ H₁) := rfl

/-- Characterization of `SimpleGraph.RainbowEquiv`. -/
@[grind =]
lemma rainbowEquiv_iff {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} :
    RainbowEquiv H₁ H₂ ↔ RainbowPreorder H₁ H₂ ∧ RainbowPreorder H₂ H₁ := Iff.rfl

/-- `RainbowPreorder` is reflexive. -/
@[refl]
theorem RainbowPreorder.refl (H : SimpleGraph W₁) : RainbowPreorder H H :=
  ⟨1, Nat.one_pos, fun _ _ _ _ h ↦ h⟩

/-- `RainbowPreorder` is transitive. -/
theorem RainbowPreorder.trans (h₁₂ : RainbowPreorder H₁ H₂) (h₂₃ : RainbowPreorder H₂ H₃) :
    RainbowPreorder H₁ H₃ := by
  obtain ⟨t₁, ht₁, hP₁⟩ := h₁₂
  obtain ⟨t₂, ht₂, hP₂⟩ := h₂₃
  refine ⟨max t₁ t₂, lt_of_lt_of_le ht₁ (le_max_left _ _), fun V _ C hcnt hfree ↦ ?_⟩
  exact hP₂ V C (le_trans (le_max_right _ _) hcnt)
    (hP₁ V C (le_trans (le_max_left _ _) hcnt) hfree)

/-- Subgraph containment implies rainbow preorder: `H₁ ⊑ H₂ → RainbowPreorder H₁ H₂`. -/
theorem RainbowPreorder.of_isContained (hsub : H₁ ⊑ H₂) : RainbowPreorder H₁ H₂ :=
  ⟨1, Nat.one_pos, fun _ _ _ _ hfree ↦ hfree.anti_left hsub⟩

/-- Congruence of `RainbowPreorder` under graph isomorphisms on both sides. -/
theorem rainbowPreorder_congr (e₁ : H₁ ≃g H₃) (e₂ : H₂ ≃g H₄) :
    RainbowPreorder H₁ H₂ ↔ RainbowPreorder H₃ H₄ :=
  ⟨fun h ↦ (RainbowPreorder.of_isContained ⟨e₁.symm.toCopy⟩).trans
      (h.trans (RainbowPreorder.of_isContained ⟨e₂.toCopy⟩)),
   fun h ↦ (RainbowPreorder.of_isContained ⟨e₁.toCopy⟩).trans
      (h.trans (RainbowPreorder.of_isContained ⟨e₂.symm.toCopy⟩))⟩

/-- Congruence of `RainbowPreorder` on the left argument under graph isomorphism. -/
theorem rainbowPreorder_congr_left (e : H₁ ≃g H₃) :
    RainbowPreorder H₁ H₂ ↔ RainbowPreorder H₃ H₂ :=
  rainbowPreorder_congr e Iso.refl

/-- Congruence of `RainbowPreorder` on the right argument under graph isomorphism. -/
theorem rainbowPreorder_congr_right (e : H₂ ≃g H₄) :
    RainbowPreorder H₁ H₂ ↔ RainbowPreorder H₁ H₄ :=
  rainbowPreorder_congr Iso.refl e

/-- Reflexivity of `RainbowEquiv`. -/
@[refl]
theorem RainbowEquiv.refl (H : SimpleGraph W₁) : RainbowEquiv H H :=
  ⟨RainbowPreorder.refl H, RainbowPreorder.refl H⟩

/-- Symmetry of `RainbowEquiv`. -/
@[symm]
theorem RainbowEquiv.symm (h : RainbowEquiv H₁ H₂) : RainbowEquiv H₂ H₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `RainbowEquiv`. -/
theorem RainbowEquiv.trans (h₁₂ : RainbowEquiv H₁ H₂) (h₂₃ : RainbowEquiv H₂ H₃) :
    RainbowEquiv H₁ H₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Graph isomorphisms induce `RainbowEquiv`. -/
theorem RainbowEquiv.of_iso (e : H₁ ≃g H₂) : RainbowEquiv H₁ H₂ :=
  ⟨RainbowPreorder.of_isContained ⟨e.toCopy⟩,
   RainbowPreorder.of_isContained ⟨e.symm.toCopy⟩⟩

/-- Reduction of `RainbowPreorder` to complete graphs on `Fin n`. -/
theorem rainbowPreorder_iff_fin {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} :
    RainbowPreorder H₁ H₂ ↔
      ∃ t : ℕ, 0 < t ∧
        ∀ (n : ℕ) (C : TopEdgeLabeling (Fin n) ℕ),
          t ≤ C.colorCount → C.IsRainbowFree H₁ → C.IsRainbowFree H₂ := by
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, fun n C hc hf ↦ h (Fin n) C hc hf⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, fun V _ C hc hf ↦ ?_⟩⟩
  let e := Fintype.equivFin V
  let eTop : (⊤ : SimpleGraph (Fin (Fintype.card V))) ≃g (⊤ : SimpleGraph V) :=
    Iso.completeGraph e.symm
  let C' : TopEdgeLabeling (Fin (Fintype.card V)) ℕ := EdgeLabeling.pullback C eTop.toHom
  have hmap_cancel : ∀ e₀ : (⊤ : SimpleGraph V).edgeSet,
      eTop.toHom.mapEdgeSet (eTop.symm.toHom.mapEdgeSet e₀) = e₀ := fun e₀ ↦ by
    apply Subtype.ext
    change Sym2.map e.symm (Sym2.map e e₀.val) = e₀.val
    rw [Sym2.map_map]
    simp
  have hcnt : C'.colorCount = C.colorCount := by
    refine congrArg Set.ncard ?_
    ext c
    refine ⟨fun ⟨e₀, he₀⟩ ↦ ⟨eTop.toHom.mapEdgeSet e₀, he₀⟩, fun ⟨e₀, he₀⟩ ↦ ?_⟩
    exact ⟨eTop.symm.toHom.mapEdgeSet e₀, by
      change C (eTop.toHom.mapEdgeSet (eTop.symm.toHom.mapEdgeSet e₀)) = c
      rwa [hmap_cancel]⟩
  have hfree' : C'.IsRainbowFree H₁ :=
    EdgeLabeling.IsRainbowFree.pullback hf eTop.toCopy
  have hfree₂' := h (Fintype.card V) C' (hcnt ▸ hc) hfree'
  have hpull := EdgeLabeling.IsRainbowFree.pullback hfree₂' eTop.symm.toCopy
  have hC_eq : EdgeLabeling.pullback C' eTop.symm.toCopy.toHom = C := by
    funext e₀
    change C (eTop.toHom.mapEdgeSet (eTop.symm.toHom.mapEdgeSet e₀)) = C e₀
    rw [hmap_cancel]
  exact hC_eq ▸ hpull

/-- Any `RainbowPreorder H₁ H₂` threshold `t` applies to complete graphs on arbitrary universe
`V : Type*` (`[Finite V]`) and arbitrary color palette `K : Type*`. -/
theorem RainbowPreorder.exists_threshold_forall_finite (h : RainbowPreorder H₁ H₂) :
    ∃ t : ℕ, 0 < t ∧
      ∀ {V K : Type*} [Finite V] (C : TopEdgeLabeling V K),
        t ≤ C.colorCount → C.IsRainbowFree H₁ → C.IsRainbowFree H₂ := by
  obtain ⟨t, ht, hFin⟩ := rainbowPreorder_iff_fin.mp h
  refine ⟨t, ht, fun {V K} _ C hcnt hfree₁ ↦ ?_⟩
  classical
  have := Fintype.ofFinite V
  let eV := Fintype.equivFin V
  have hfin : C.usedColors.Finite := C.finite_usedColors
  let eC : hfin.toFinset ≃ Fin C.colorCount :=
    hfin.toFinset.equivFinOfCardEq (Set.ncard_eq_toFinset_card C.usedColors hfin).symm
  let φ : K → ℕ := fun k ↦ if hk : k ∈ hfin.toFinset then (eC ⟨k, hk⟩).val else 0
  have hφ_injOn : Set.InjOn φ C.usedColors := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hk₁
    have hk₂' : k₂ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hk₂
    dsimp [φ] at heq
    rw [dite_eq_left hk₁', dite_eq_left hk₂'] at heq
    exact congrArg Subtype.val (eC.injective (Fin.ext heq))
  let eTop : (⊤ : SimpleGraph (Fin (Fintype.card V))) ≃g (⊤ : SimpleGraph V) :=
    Iso.completeGraph eV.symm
  let C₁ : TopEdgeLabeling (Fin (Fintype.card V)) ℕ :=
    EdgeLabeling.pullback (C.compRight φ) eTop.toHom
  have hmap_cancel : ∀ e' : (⊤ : SimpleGraph V).edgeSet,
      eTop.toHom.mapEdgeSet (eTop.symm.toHom.mapEdgeSet e') = e' := fun e' ↦ by
    apply Subtype.ext
    change Sym2.map eV.symm (Sym2.map eV e'.val) = e'.val
    rw [Sym2.map_map]
    simp
  have hused₁ : C₁.usedColors = φ '' C.usedColors := by
    ext c
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨C (eTop.toHom.mapEdgeSet e), ⟨_, rfl⟩, rfl⟩
    · rintro ⟨k, ⟨e', rfl⟩, rfl⟩
      refine ⟨eTop.symm.toHom.mapEdgeSet e', ?_⟩
      change φ (C (eTop.toHom.mapEdgeSet (eTop.symm.toHom.mapEdgeSet e'))) = φ (C e')
      rw [hmap_cancel]
  have hcnt₁ : C₁.colorCount = C.colorCount := by
    rw [EdgeLabeling.colorCount_def, hused₁, hφ_injOn.ncard_image, ← EdgeLabeling.colorCount_def]
  have hfree₁' : C₁.IsRainbowFree H₁ :=
    EdgeLabeling.IsRainbowFree.pullback (hfree₁.compRight φ) eTop.toCopy
  have hfree₂' : C₁.IsRainbowFree H₂ := hFin (Fintype.card V) C₁ (hcnt₁ ▸ hcnt) hfree₁'
  intro f hf
  let gTop : Copy (⊤ : SimpleGraph V) (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    eTop.symm.toCopy
  refine hfree₂' (gTop.comp f) ?_
  intro e₁ e₂ heq
  have he_eq : ∀ e : H₂.edgeSet,
      EdgeLabeling.pullback C₁ (gTop.comp f).toHom e = φ (C (f.toHom.mapEdgeSet e)) := fun e ↦ by
    have hstep : (gTop.comp f).toHom.mapEdgeSet e =
        eTop.symm.toHom.mapEdgeSet (f.toHom.mapEdgeSet e) := by
      apply Subtype.ext
      exact (Sym2.map_map (g := eTop.symm.toHom) (f := f.toHom) e.val).symm
    change φ (C (eTop.toHom.mapEdgeSet ((gTop.comp f).toHom.mapEdgeSet e))) =
      φ (C (f.toHom.mapEdgeSet e))
    rw [hstep, hmap_cancel]
  rw [he_eq e₁, he_eq e₂] at heq
  exact hf (hφ_injOn ⟨_, rfl⟩ ⟨_, rfl⟩ heq)

/-- Disproving `RainbowPreorder H₁ H₂` via families of finite complete-graph colorings on `Fin n`
using at least `t` colors that are rainbow `H₁`-free yet contain a rainbow copy of `H₂`. -/
theorem not_rainbowPreorder_of_forall
    (h : ∀ t : ℕ, 0 < t → ∃ (n : ℕ) (C : TopEdgeLabeling (Fin n) ℕ),
      t ≤ C.colorCount ∧ C.IsRainbowFree H₁ ∧ ¬ C.IsRainbowFree H₂) :
    ¬ RainbowPreorder H₁ H₂ := by
  intro hpre
  obtain ⟨t, ht, hforall⟩ := hpre.exists_threshold_forall_finite
  obtain ⟨n, C, hcnt, hfree₁, hnot₂⟩ := h t ht
  exact hnot₂ (hforall C hcnt hfree₁)

/-- Disproving `RainbowPreorder H₁ H₂` via families of finite complete-graph colorings on arbitrary
finite vertex types and color palettes. -/
theorem not_rainbowPreorder_of_forall_finite
    (h : ∀ t : ℕ, 0 < t → ∃ (V : Type*) (_ : Finite V) (K : Type*)
      (C : TopEdgeLabeling V K), t ≤ C.colorCount ∧ C.IsRainbowFree H₁ ∧ ¬ C.IsRainbowFree H₂) :
    ¬ RainbowPreorder H₁ H₂ := by
  intro hpre
  obtain ⟨t, ht, hforall⟩ := hpre.exists_threshold_forall_finite
  obtain ⟨V, _, K, C, hcnt, hfree₁, hnot₂⟩ := h t ht
  exact hnot₂ (hforall C hcnt hfree₁)

end Preorder

/-! ### 4. Thomason–Wagner Theorem and Sharpness Witnesses -/

namespace TopEdgeLabeling

section ThomasonWagner

variable {V K : Type*}

private lemma topGet_swap (C : TopEdgeLabeling V K) {u v : V} (h1 : u ≠ v) (h2 : v ≠ u) :
    C.get u v h1 = C.get v u h2 :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma copy_pathGraph_four_of_inj {C : TopEdgeLabeling V K}
    {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hc1 : C.get v₀ v₁ h01 ≠ C.get v₁ v₂ h12)
    (hc2 : C.get v₀ v₁ h01 ≠ C.get v₂ v₃ h23)
    (hc3 : C.get v₁ v₂ h12 ≠ C.get v₂ v₃ h23) :
    ¬ C.IsRainbowFree (pathGraph 4) := by
  classical
  let p₀ : (⊤ : SimpleGraph V).Walk v₀ v₃ := .cons h01 (.cons h12 (.cons h23 .nil))
  have hp₀ : p₀.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩, ?_⟩ <;> simp [h01, h02, h03, h12, h13, h23]
  have hpr : p₀.IsRainbow C := by
    change ([C.get v₀ v₁ h01, C.get v₁ v₂ h12, C.get v₂ v₃ h23] : List K).Nodup
    simp [hc1, hc2, hc3]
  exact fun hfree ↦ hfree hp₀.pathGraphCopy (hp₀.isRainbowGraphCopy_pathGraphCopy hpr)

private lemma exists_rainbow_path4_with_outside_edge {C : TopEdgeLabeling V K}
    {a b x y w : V}
    (hab : a ≠ b) (hxy : x ≠ y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwx : w ≠ x) (hwy : w ≠ y)
    (hdiff : C.get a b hab ≠ C.get x y hxy)
    (hw1 : C.get w a hwa ≠ C.get a b hab)
    (hw2 : C.get w a hwa ≠ C.get x y hxy) :
    ¬ C.IsRainbowFree (pathGraph 4) := by
  by_cases hax1 : C.get a x hax = C.get a b hab
  · exact copy_pathGraph_four_of_inj hwa hwx hwy hax hay hxy
      (by rw [hax1]; exact hw1) hw2 (by rw [hax1]; exact hdiff)
  · by_cases hax2 : C.get a x hax = C.get x y hxy
    · by_cases hbx1 : C.get b x hbx = C.get a b hab
      · exact copy_pathGraph_four_of_inj hwa hwx hwb hax hab hbx.symm
          (by rw [hax2]; exact hw2)
          (by rw [topGet_swap C hbx.symm hbx, hbx1]; exact hw1)
          (by rw [hax2, topGet_swap C hbx.symm hbx, hbx1]; exact hdiff.symm)
      · by_cases hbx2 : C.get b x hbx = C.get x y hxy
        · exact copy_pathGraph_four_of_inj hwa hwb hwx hab hax hbx
            hw1 (by rw [hbx2]; exact hw2) (by rw [hbx2]; exact hdiff)
        · exact copy_pathGraph_four_of_inj hab hax hay hbx hby hxy
            (fun h ↦ hbx1 h.symm) hdiff hbx2
    · exact copy_pathGraph_four_of_inj hab.symm hbx hby hax hay hxy
        (by rw [topGet_swap C hab.symm hab]; exact Ne.symm hax1)
        (by rw [topGet_swap C hab.symm hab]; exact hdiff)
        hax2

private lemma exists_rainbow_path4_of_disjoint_and_third_edge {C : TopEdgeLabeling V K}
    {a b x y p q : V}
    (hab : a ≠ b) (hxy : x ≠ y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hdiff : C.get a b hab ≠ C.get x y hxy)
    (hpq : p ≠ q)
    (hgp1 : C.get p q hpq ≠ C.get a b hab)
    (hgp2 : C.get p q hpq ≠ C.get x y hxy) :
    ¬ C.IsRainbowFree (pathGraph 4) := by
  have case_outside : ∀ {a b x y p q : V} (hab : a ≠ b) (hxy : x ≠ y)
      (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
      (hd : C.get a b hab ≠ C.get x y hxy) (hpq : p ≠ q)
      (hgp1 : C.get p q hpq ≠ C.get a b hab) (hgp2 : C.get p q hpq ≠ C.get x y hxy)
      (hpa : p ≠ a) (hpb : p ≠ b) (hpx : p ≠ x) (hpy : p ≠ y),
      ¬ C.IsRainbowFree (pathGraph 4) := by
    intro a b x y p q hab hxy hax hay hbx hby hd hpq hgp1 hgp2 hpa hpb hpx hpy
    by_cases hqa : q = a
    · subst hqa
      exact exists_rainbow_path4_with_outside_edge hab hxy hax hay hbx hby hpa hpb hpx hpy hd
        hgp1 hgp2
    · by_cases hqb : q = b
      · subst hqb
        exact exists_rainbow_path4_with_outside_edge hab.symm hxy hbx hby hax hay hpb hpa hpx hpy
          (by rw [topGet_swap C hab.symm hab]; exact hd)
          (by rw [topGet_swap C hab.symm hab]; exact hgp1) hgp2
      · by_cases hqx : q = x
        · subst hqx
          exact exists_rainbow_path4_with_outside_edge hxy hab hax.symm hbx.symm hay.symm hby.symm
            hpx hpy hpa hpb hd.symm hgp2 hgp1
        · by_cases hqy : q = y
          · subst hqy
            exact exists_rainbow_path4_with_outside_edge hxy.symm hab hay.symm hby.symm
              hax.symm hbx.symm hpy hpx hpa hpb
              (by rw [topGet_swap C hxy.symm hxy]; exact hd.symm)
              (by rw [topGet_swap C hxy.symm hxy]; exact hgp2) hgp1
          · by_cases hpa_c : C.get p a hpa = C.get p q hpq
            · exact exists_rainbow_path4_with_outside_edge hab hxy hax hay hbx hby hpa hpb hpx hpy
                hd (hpa_c ▸ hgp1) (hpa_c ▸ hgp2)
            · by_cases hpa_a : C.get p a hpa = C.get a b hab
              · by_cases hqx_c : C.get q x hqx = C.get p q hpq
                · exact exists_rainbow_path4_with_outside_edge hxy hab hax.symm hbx.symm hay.symm
                    hby.symm hqx hqy hqa hqb hd.symm (hqx_c ▸ hgp2) (hqx_c ▸ hgp1)
                · by_cases hqx_x : C.get q x hqx = C.get x y hxy
                  · exact copy_pathGraph_four_of_inj hpa.symm (Ne.symm hqa) hax hpq hpx hqx
                      (by rw [topGet_swap C hpa.symm hpa, hpa_a]; exact Ne.symm hgp1)
                      (by rw [topGet_swap C hpa.symm hpa, hpa_a, hqx_x]; exact hd)
                      (by rw [hqx_x]; exact hgp2)
                  · exact copy_pathGraph_four_of_inj hpq hpx hpy hqx hqy hxy
                      (Ne.symm hqx_c) hgp2 hqx_x
              · exact copy_pathGraph_four_of_inj hpq.symm hqa hqb hpa hpb hab
                  (by rw [topGet_swap C hpq.symm hpq]; exact Ne.symm hpa_c)
                  (by rw [topGet_swap C hpq.symm hpq]; exact hgp1)
                  hpa_a
  by_cases hp_out : p ≠ a ∧ p ≠ b ∧ p ≠ x ∧ p ≠ y
  · exact case_outside hab hxy hax hay hbx hby hdiff hpq hgp1 hgp2
      hp_out.1 hp_out.2.1 hp_out.2.2.1 hp_out.2.2.2
  · by_cases hq_out : q ≠ a ∧ q ≠ b ∧ q ≠ x ∧ q ≠ y
    · exact case_outside hab hxy hax hay hbx hby hdiff hpq.symm
        (by rw [topGet_swap C hpq.symm hpq]; exact hgp1)
        (by rw [topGet_swap C hpq.symm hpq]; exact hgp2)
        hq_out.1 hq_out.2.1 hq_out.2.2.1 hq_out.2.2.2
    · have cross : ∀ {u v : V} (huv : u ≠ v),
          (u = a ∨ u = b) → (v = x ∨ v = y) →
          C.get u v huv ≠ C.get a b hab → C.get u v huv ≠ C.get x y hxy →
          ¬ C.IsRainbowFree (pathGraph 4) := by
        intro u v huv hu hv h1 h2
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact copy_pathGraph_four_of_inj hab.symm hbx hby hax hay hxy
            (by rw [topGet_swap C hab.symm hab]; exact h1.symm)
            (by rw [topGet_swap C hab.symm hab]; exact hdiff) h2
        · exact copy_pathGraph_four_of_inj hab.symm hby hbx hay hax hxy.symm
            (by rw [topGet_swap C hab.symm hab]; exact h1.symm)
            (by rw [topGet_swap C hab.symm hab, topGet_swap C hxy.symm hxy]; exact hdiff)
            (by rw [topGet_swap C hxy.symm hxy]; exact h2)
        · exact copy_pathGraph_four_of_inj hab hax hay hbx hby hxy h1.symm hdiff h2
        · exact copy_pathGraph_four_of_inj hab hay hax hby hbx hxy.symm
            h1.symm (by rw [topGet_swap C hxy.symm hxy]; exact hdiff)
            (by rw [topGet_swap C hxy.symm hxy]; exact h2)
      have eq_ab : ∀ {u v : V} (huv : u ≠ v),
          u = a ∨ u = b → v = a ∨ v = b → C.get u v huv = C.get a b hab := by
        intro u v huv hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · rfl
        · exact topGet_swap C hab.symm hab
        · exact absurd rfl huv
      have eq_xy : ∀ {u v : V} (huv : u ≠ v),
          u = x ∨ u = y → v = x ∨ v = y → C.get u v huv = C.get x y hxy := by
        intro u v huv hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · rfl
        · exact topGet_swap C hxy.symm hxy
        · exact absurd rfl huv
      push Not at hp_out hq_out
      have hp_mem : (p = a ∨ p = b) ∨ (p = x ∨ p = y) := by tauto
      have hq_mem : (q = a ∨ q = b) ∨ (q = x ∨ q = y) := by tauto
      rcases hp_mem with hp1 | hp2 <;> rcases hq_mem with hq1 | hq2
      · exact absurd (eq_ab hpq hp1 hq1) hgp1
      · exact cross hpq hp1 hq2 hgp1 hgp2
      · exact cross hpq.symm hq1 hp2
          (by rw [topGet_swap C hpq.symm hpq]; exact hgp1)
          (by rw [topGet_swap C hpq.symm hpq]; exact hgp2)
      · exact absurd (eq_xy hpq hp2 hq2) hgp2

private lemma exists_rainbow_path4_of_star_four {C : TopEdgeLabeling V K}
    {r : V} {u : Fin 4 → V} (hu_inj : Function.Injective u) (hur : ∀ i, u i ≠ r)
    (hc_inj : Function.Injective (fun i ↦ C.get r (u i) (hur i).symm)) :
    ¬ C.IsRainbowFree (pathGraph 4) := by
  have h01 : u 0 ≠ u 1 := hu_inj.ne (by decide)
  have h02 : u 0 ≠ u 2 := hu_inj.ne (by decide)
  have h03 : u 0 ≠ u 3 := hu_inj.ne (by decide)
  have h12 : u 1 ≠ u 2 := hu_inj.ne (by decide)
  have h13 : u 1 ≠ u 3 := hu_inj.ne (by decide)
  by_cases h0 : C.get (u 0) (u 1) h01 = C.get r (u 0) (hur 0).symm
  · exact copy_pathGraph_four_of_inj h01 (hur 0) h02 (hur 1) h12 (hur 2).symm
      (by
        rw [h0, topGet_swap C (hur 1) (hur 1).symm]
        exact hc_inj.ne (by decide : (0 : Fin 4) ≠ 1))
      (by rw [h0]; exact hc_inj.ne (by decide : (0 : Fin 4) ≠ 2))
      (by rw [topGet_swap C (hur 1) (hur 1).symm]; exact hc_inj.ne (by decide : (1 : Fin 4) ≠ 2))
  · by_cases h1 : C.get (u 0) (u 1) h01 = C.get r (u 1) (hur 1).symm
    · exact copy_pathGraph_four_of_inj h01.symm (hur 1) h12 (hur 0) h02 (hur 2).symm
        (by
          rw [topGet_swap C h01.symm h01, h1, topGet_swap C (hur 0) (hur 0).symm]
          exact hc_inj.ne (by decide : (1 : Fin 4) ≠ 0))
        (by
          rw [topGet_swap C h01.symm h01, h1]
          exact hc_inj.ne (by decide : (1 : Fin 4) ≠ 2))
        (by rw [topGet_swap C (hur 0) (hur 0).symm]; exact hc_inj.ne (by decide : (0 : Fin 4) ≠ 2))
    · by_cases h2 : C.get (u 0) (u 1) h01 = C.get r (u 2) (hur 2).symm
      · exact copy_pathGraph_four_of_inj (hur 3) h03.symm h13.symm (hur 0).symm (hur 1).symm h01
          (by
            rw [topGet_swap C (hur 3) (hur 3).symm]
            exact hc_inj.ne (by decide : (3 : Fin 4) ≠ 0))
          (by
            rw [topGet_swap C (hur 3) (hur 3).symm, h2]
            exact hc_inj.ne (by decide : (3 : Fin 4) ≠ 2))
          (Ne.symm h0)
      · exact copy_pathGraph_four_of_inj (hur 2) h02.symm h12.symm (hur 0).symm (hur 1).symm h01
          (by
            rw [topGet_swap C (hur 2) (hur 2).symm]
            exact hc_inj.ne (by decide : (2 : Fin 4) ≠ 0))
          (by rw [topGet_swap C (hur 2) (hur 2).symm]; exact Ne.symm h2)
          (Ne.symm h0)

/-- Any complete-graph edge labeling realizing `4` distinct edge colors contains a rainbow copy
of `pathGraph 4` (Thomason–Wagner, edge-tuple form). -/
theorem not_isRainbowFree_pathGraph_four_of_exists_four_colors (C : TopEdgeLabeling V K)
    (e : Fin 4 → (⊤ : SimpleGraph V).edgeSet) (hinj : Function.Injective (C ∘ e)) :
    ¬ C.IsRainbowFree (pathGraph 4) := by
  classical
  have hpick : ∀ i : Fin 4, ∃ a b : V, a ≠ b ∧ (e i).val = s(a, b) := fun i ↦ by
    obtain ⟨s, hs⟩ := e i
    induction s using Sym2.ind with
    | _ a b => exact ⟨a, b, hs, rfl⟩
  by_cases hdisj : ∃ i j : Fin 4, Disjoint ((e i).val : Set V) ((e j).val : Set V)
  · obtain ⟨i, j, hij⟩ := hdisj
    have hne_ij : i ≠ j := by
      rintro rfl
      obtain ⟨a, b, _, heq⟩ := hpick i
      have : a ∈ ((e i).val : Set V) := by rw [heq]; simp
      exact Set.disjoint_left.mp hij this this
    have hk_ex : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne_ij | decide
    obtain ⟨k, hki, hkj⟩ := hk_ex
    obtain ⟨a, b, hab, hei⟩ := hpick i
    obtain ⟨x, y, hxy, hej⟩ := hpick j
    obtain ⟨p, q, hpq, hek⟩ := hpick k
    have hd : ∀ {u v : V}, u ∈ s(a, b) → v ∈ s(x, y) → u ≠ v := fun hu hv heq ↦
      Set.disjoint_left.mp hij (hei ▸ hu) (hej ▸ heq ▸ hv)
    have hc_ne : ∀ {m n : Fin 4}, m ≠ n → C (e m) ≠ C (e n) := fun hmn ↦ hinj.ne hmn
    have hget : ∀ {m : Fin 4} {u v : V} (huv : u ≠ v), (e m).val = s(u, v) →
        C.get u v huv = C (e m) := fun huv hm ↦ congrArg C (Subtype.ext hm.symm)
    exact exists_rainbow_path4_of_disjoint_and_third_edge hab hxy
      (hd (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
      (hd (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))
      (hd (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _))
      (hd (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _))
      (by rw [hget hab hei, hget hxy hej]; exact hc_ne hne_ij)
      hpq
      (by rw [hget hpq hek, hget hab hei]; exact hc_ne hki)
      (by rw [hget hpq hek, hget hxy hej]; exact hc_ne hkj)
  · push Not at hdisj
    have hmeet : ∀ i j : Fin 4, ∃ v : V, v ∈ (e i).val ∧ v ∈ (e j).val := fun i j ↦
      Set.not_disjoint_iff.mp (hdisj i j)
    have hstar : ∀ (r : V), (∀ i : Fin 4, r ∈ (e i).val) → ¬ C.IsRainbowFree (pathGraph 4) := by
      intro r hr
      have hnb : ∀ i : Fin 4, ∃ u : V, u ≠ r ∧ (e i).val = s(r, u) := fun i ↦ by
        obtain ⟨a, b, hab, hei⟩ := hpick i
        have hmem : r ∈ s(a, b) := hei ▸ hr i
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact ⟨b, hab.symm, hei⟩
        · exact ⟨a, hab, by rw [hei, Sym2.eq_swap]⟩
      choose u hur heu using hnb
      have hu_inj : Function.Injective u := fun i j hij ↦ hinj <| congrArg C <|
        Subtype.ext <| by rw [heu i, heu j, hij]
      exact exists_rainbow_path4_of_star_four hu_inj hur fun i j heq ↦ hinj <| by
        have h1 : C (e i) = C.get r (u i) (hur i).symm := congrArg C (Subtype.ext (heu i))
        have h2 : C (e j) = C.get r (u j) (hur j).symm := congrArg C (Subtype.ext (heu j))
        exact h1.trans (heq.trans h2.symm)
    obtain ⟨a, b, hab, he0⟩ := hpick 0
    by_cases ha : ∀ i : Fin 4, a ∈ (e i).val
    · exact hstar a ha
    · push Not at ha
      obtain ⟨i, hai⟩ := ha
      have hi0 : i ≠ 0 := fun h ↦ hai (h ▸ he0 ▸ Sym2.mem_mk_left _ _)
      obtain ⟨v0, hv0, hvi⟩ := hmeet 0 i
      have hbi : b ∈ (e i).val := by
        rw [he0, Sym2.mem_iff] at hv0
        rcases hv0 with rfl | rfl
        · exact absurd hvi hai
        · exact hvi
      obtain ⟨u, v, huv, hei⟩ := hpick i
      have hx_ex : ∃ x : V, x ≠ a ∧ x ≠ b ∧ (e i).val = s(b, x) := by
        rcases Sym2.mem_iff.mp (hei ▸ hbi) with rfl | rfl
        · exact ⟨v, fun h ↦ hai (h ▸ hei ▸ Sym2.mem_mk_right _ _), huv.symm, hei⟩
        · exact ⟨u, fun h ↦ hai (h ▸ hei ▸ Sym2.mem_mk_left _ _), huv, by rw [hei, Sym2.eq_swap]⟩
      obtain ⟨x, hxa, hxb, heix⟩ := hx_ex
      by_cases hb : ∀ j : Fin 4, b ∈ (e j).val
      · exact hstar b hb
      · push Not at hb
        obtain ⟨j, hbj⟩ := hb
        have hj0 : j ≠ 0 := fun h ↦ hbj (h ▸ he0 ▸ Sym2.mem_mk_right _ _)
        have hji : j ≠ i := fun h ↦ hbj (h ▸ heix ▸ Sym2.mem_mk_left _ _)
        obtain ⟨w0, hw0, hwj0⟩ := hmeet 0 j
        obtain ⟨wi, hwi, hwji⟩ := hmeet i j
        have haj : a ∈ (e j).val := by
          rw [he0, Sym2.mem_iff] at hw0
          rcases hw0 with rfl | rfl <;> [exact hwj0; exact absurd hwj0 hbj]
        have hxj : x ∈ (e j).val := by
          rw [heix, Sym2.mem_iff] at hwi
          rcases hwi with rfl | rfl <;> [exact absurd hwji hbj; exact hwji]
        have hej : (e j).val = s(a, x) := by
          obtain ⟨p, q, hpq, hejpq⟩ := hpick j
          rw [hejpq, Sym2.mem_iff] at haj hxj
          rcases haj with rfl | rfl <;> rcases hxj with rfl | rfl
          · exact absurd rfl hxa
          · exact hejpq
          · rw [hejpq, Sym2.eq_swap]
          · exact absurd rfl hxa
        have hk_ex : ∃ k : Fin 4, k ≠ 0 ∧ k ≠ i ∧ k ≠ j := by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hi0 | exact absurd rfl hj0 | exact absurd rfl hji | decide
        obtain ⟨k, hk0, hki, hkj⟩ := hk_ex
        obtain ⟨r0, hr0, hrk0⟩ := hmeet 0 k
        obtain ⟨ri, hri, hrki⟩ := hmeet i k
        obtain ⟨rj, hrj, hrkj⟩ := hmeet j k
        obtain ⟨p, q, hpq, hek⟩ := hpick k
        rw [he0, Sym2.mem_iff] at hr0
        rw [heix, Sym2.mem_iff] at hri
        rw [hej, Sym2.mem_iff] at hrj
        have htwo : (a ∈ (e k).val ∧ b ∈ (e k).val) ∨ (b ∈ (e k).val ∧ x ∈ (e k).val) ∨
            (a ∈ (e k).val ∧ x ∈ (e k).val) := by
          rcases hr0 with rfl | rfl <;> rcases hri with rfl | rfl <;> rcases hrj with rfl | rfl <;>
            tauto
        have hsub : ∀ {u v : V}, u ≠ v → u ∈ (e k).val → v ∈ (e k).val → (e k).val = s(u, v) := by
          intro u v huv huk hvk
          rw [hek, Sym2.mem_iff] at huk hvk
          rcases huk with rfl | rfl <;> rcases hvk with rfl | rfl
          · exact absurd rfl huv
          · exact hek
          · rw [hek, Sym2.eq_swap]
          · exact absurd rfl huv
        rcases htwo with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hk0 (hinj (congrArg C (Subtype.ext ((hsub hab h1 h2).trans he0.symm))))).elim
        · exact (hki (hinj (congrArg C (Subtype.ext ((hsub hxb.symm h1 h2).trans heix.symm))))).elim
        · exact (hkj (hinj (congrArg C (Subtype.ext ((hsub hxa.symm h1 h2).trans hej.symm))))).elim

/-- **Thomason–Wagner Theorem**: any complete-graph edge labeling realizing at least `4` colors
is not rainbow `P_4`-free. -/
theorem not_isRainbowFree_pathGraph_four (C : TopEdgeLabeling V K) (hcnt : 4 ≤ C.colorCount) :
    ¬ C.IsRainbowFree (pathGraph 4) := by
  classical
  have hfin : C.usedColors.Finite :=
    Set.finite_of_ncard_pos (by rw [← EdgeLabeling.colorCount_def]; omega)
  have hcard : Fintype.card hfin.toFinset = C.colorCount := by
    rw [Fintype.card_coe, EdgeLabeling.colorCount_def, Set.ncard_eq_toFinset_card _ hfin]
  let equivC := (Fintype.equivFinOfCardEq hcard).symm
  let c4 : Fin 4 → hfin.toFinset := fun i ↦ equivC ⟨i.val, lt_of_lt_of_le i.isLt hcnt⟩
  have hc4_inj : Function.Injective c4 := fun i j h ↦
    Fin.ext (congrArg (Fin.val : Fin C.colorCount → ℕ) (equivC.injective h))
  have he_ex : ∀ i : Fin 4, ∃ e : (⊤ : SimpleGraph V).edgeSet, C e = (c4 i).val :=
    fun i ↦ hfin.mem_toFinset.mp (c4 i).property
  choose e he using he_ex
  exact not_isRainbowFree_pathGraph_four_of_exists_four_colors C e fun i j hij ↦
    hc4_inj (Subtype.ext (by rw [← he i, ← he j]; exact hij))

end ThomasonWagner

end TopEdgeLabeling

section PreorderThomasonWagner

/-- By the Thomason–Wagner theorem, every subgraph `H₁ ⊑ pathGraph 4` precedes every graph
`H₂` vacuously in the rainbow-forbidden preorder. -/
theorem RainbowPreorder.of_isContained_pathGraph_four {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} (H₂ : SimpleGraph W₂) (hsub : H₁ ⊑ pathGraph 4) :
    RainbowPreorder H₁ H₂ := by
  refine ⟨4, by decide, fun V _ C hcnt hfree₁ ↦ ?_⟩
  exact absurd (hfree₁.anti_left hsub) (TopEdgeLabeling.not_isRainbowFree_pathGraph_four C hcnt)

end PreorderThomasonWagner

namespace TopEdgeLabeling

private def fin4FourPairColor : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun a b ↦
    if min a.val b.val = 0 ∧ max a.val b.val = 1 then 0
    else if min a.val b.val = 1 ∧ max a.val b.val = 2 then 1
    else if min a.val b.val = 2 ∧ max a.val b.val = 3 then 2
    else 3, by
      intro a b
      simp only [min_comm, max_comm]⟩

private noncomputable def fin4FourColorLabeling : TopEdgeLabeling (Fin 4) ℕ :=
  EdgeLabeling.ofSym2 ⊤ fin4FourPairColor

/-- Positive witness: `K_4` with `4` colors contains a rainbow copy of `pathGraph 4`. -/
theorem exists_isRainbowGraphCopy_pathGraph_four_fin_four :
    ∃ (C : TopEdgeLabeling (Fin 4) ℕ) (f : Copy (pathGraph 4) (⊤ : SimpleGraph (Fin 4))),
      C.colorCount = 4 ∧ C.IsRainbowGraphCopy f := by
  let C : TopEdgeLabeling (Fin 4) ℕ := fin4FourColorLabeling
  let p₀ : (⊤ : SimpleGraph (Fin 4)).Walk 0 3 :=
    .cons (v := (1 : Fin 4)) (by decide)
      (.cons (v := (2 : Fin 4)) (by decide) (.cons (by decide) .nil))
  have hp₀ : p₀.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨⟨Walk.IsPath.nil, by decide⟩, by decide⟩, by decide⟩
  have hpr : p₀.IsRainbow C := by
    change ([C.get 0 1 (by decide), C.get 1 2 (by decide), C.get 2 3 (by decide)] : List ℕ).Nodup
    simp [C, fin4FourColorLabeling, EdgeLabeling.ofSym2_get, fin4FourPairColor]
  refine ⟨C, hp₀.pathGraphCopy, ?_, hp₀.isRainbowGraphCopy_pathGraphCopy hpr⟩
  have hsub : C.usedColors = ({0, 1, 2, 3} : Finset ℕ) := by
    ext c
    simp only [EdgeLabeling.mem_usedColors_iff, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨s, hs⟩, rfl⟩
      induction s using Sym2.ind with
      | _ a b =>
        simp only [C, fin4FourColorLabeling, EdgeLabeling.ofSym2_apply, fin4FourPairColor,
          Sym2.lift_mk]
        split_ifs <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨s(0, 1), by decide⟩, by
          simp [C, fin4FourColorLabeling, EdgeLabeling.ofSym2_apply, fin4FourPairColor]⟩
      · exact ⟨⟨s(1, 2), by decide⟩, by
          simp [C, fin4FourColorLabeling, EdgeLabeling.ofSym2_apply, fin4FourPairColor]⟩
      · exact ⟨⟨s(2, 3), by decide⟩, by
          simp [C, fin4FourColorLabeling, EdgeLabeling.ofSym2_apply, fin4FourPairColor]⟩
      · exact ⟨⟨s(0, 2), by decide⟩, by
          simp [C, fin4FourColorLabeling, EdgeLabeling.ofSym2_apply, fin4FourPairColor]⟩
  rw [EdgeLabeling.colorCount_def, hsub, Set.ncard_coe_finset]
  decide

private def fin4ThreePairColor : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun a b ↦
    if a.val + b.val = 1 ∨ a.val + b.val = 5 then 0
    else if a.val + b.val = 2 ∨ a.val + b.val = 4 then 1
    else 2, by
      intro a b
      simp only [add_comm]⟩

private noncomputable def fin4ThreeColorLabeling : TopEdgeLabeling (Fin 4) ℕ :=
  EdgeLabeling.ofSym2 ⊤ fin4ThreePairColor

private lemma fin4ThreePairColor_disjoint_eq {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    fin4ThreePairColor s(a, b) = fin4ThreePairColor s(c, d) := by
  have ha : a.val < 4 := a.isLt
  have hb : b.val < 4 := b.isLt
  have hc : c.val < 4 := c.isLt
  have hd : d.val < 4 := d.isLt
  have hsum : a.val + b.val + c.val + d.val = 6 := by
    fin_cases a <;> fin_cases b <;> simp_all <;> omega
  simp only [fin4ThreePairColor, Sym2.lift_mk]
  split_ifs <;> omega

/-- Sharpness witness for the Thomason–Wagner theorem: the `1`-factorization `3`-coloring of
`K_4` uses `3` colors and is rainbow `pathGraph 4`-free. -/
theorem exists_three_color_isRainbowFree_pathGraph_four :
    ∃ C : TopEdgeLabeling (Fin 4) ℕ, C.colorCount = 3 ∧ C.IsRainbowFree (pathGraph 4) := by
  let C : TopEdgeLabeling (Fin 4) ℕ := fin4ThreeColorLabeling
  refine ⟨C, ?_, ?_⟩
  · have hsub : C.usedColors = ({0, 1, 2} : Finset ℕ) := by
      ext c
      simp only [EdgeLabeling.mem_usedColors_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨s, hs⟩, rfl⟩
        induction s using Sym2.ind with
        | _ a b =>
          simp only [C, fin4ThreeColorLabeling, EdgeLabeling.ofSym2_apply, fin4ThreePairColor,
            Sym2.lift_mk]
          split_ifs <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨s(0, 1), by decide⟩, by
            simp [C, fin4ThreeColorLabeling, EdgeLabeling.ofSym2_apply, fin4ThreePairColor]⟩
        · exact ⟨⟨s(0, 2), by decide⟩, by
            simp [C, fin4ThreeColorLabeling, EdgeLabeling.ofSym2_apply, fin4ThreePairColor]⟩
        · exact ⟨⟨s(0, 3), by decide⟩, by
            simp [C, fin4ThreeColorLabeling, EdgeLabeling.ofSym2_apply, fin4ThreePairColor]⟩
    rw [EdgeLabeling.colorCount_def, hsub, Set.ncard_coe_finset]
    decide
  · intro f hf
    have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have h03 : f 0 ≠ f 3 := f.injective.ne (by decide)
    have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
    have h23 : f 2 ≠ f 3 := f.injective.ne (by decide)
    have hne_col : C.get (f 0) (f 1) (f.toHom.map_adj (by simp [pathGraph_adj])) ≠
        C.get (f 2) (f 3) (f.toHom.map_adj (by simp [pathGraph_adj])) :=
      hf.ne_of_adj (by simp [pathGraph_adj]) (by simp [pathGraph_adj]) (by decide)
    apply hne_col
    simp only [C, fin4ThreeColorLabeling, EdgeLabeling.ofSym2_get]
    exact fin4ThreePairColor_disjoint_eq h01 h02 h03 h12 h13 h23

end TopEdgeLabeling

end SimpleGraph
