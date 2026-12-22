module

public import PaperLib.Combinatorics.EdgeColoring.ConflictFree
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Subgraph and Partial Conflict-Free Edge Colorings

This module develops subgraph conflict-free edge colorings, $k$-subgraph-conflict-free edge
colorability, equivalences with general `SimpleGraph.Subgraph` colorings and partial edge
colorings into `Option`, efficient edge-dominating set characterizations for $k = 1$, and the
subgraph conflict-free chromatic index $\chi'_{\mathrm{sCF}}(G)$ on canonical Mathlib
`SimpleGraph`, `SimpleGraph.EdgeLabeling`, and `SimpleGraph.Subgraph` carriers.

## Main declarations

- `SimpleGraph.IsSubgraphConflictFreeEdgeColoring`,
  `SimpleGraph.IsSubgraphConflictFreeEdgeColorable`,
  `SimpleGraph.IsSubgraphConflictFreeEdgeColorable.isConflictFreeEdgeColorable_succ`.
- `SimpleGraph.IsEfficientEdgeDominatingSet`,
  `SimpleGraph.isSubgraphConflictFreeEdgeColorable_one_iff`,
  `SimpleGraph.isSubgraphConflictFreeEdgeColorable_iff_forall_connectedComponent`,
  `SimpleGraph.isSubgraphConflictFreeEdgeColorable_iff_subgraph`,
  `SimpleGraph.isSubgraphConflictFreeEdgeColorable_iff_option`.
- `SimpleGraph.subgraphConflictFreeChromaticIndex`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_le_iff_isSubgraphConflictFreeEdgeColorable`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_eq_one_iff`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_le_conflictFreeChromaticIndex`,
  `SimpleGraph.conflictFreeChromaticIndex_le_subgraphConflictFreeChromaticIndex_add_one`,
  `SimpleGraph.subgraphConflictFreeChromaticIndex_eq_iSup_connectedComponent`.

## References

* Yuxin Jin, Yuping Gao, *Conflict-free chromatic index of bipartite graphs*, arXiv:2604.24183
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Subgraph Conflict-Free Edge Colorings and Chromatic Index -/

section SubgraphConflictFree

variable {V W α β : Type*}

/-- Given a subgraph `H ≤ G`, an edge labeling `φ : H.EdgeLabeling α` is a *subgraph
conflict-free edge coloring* of `G` if every edge `e` of `G` sees some color `c : α` on a unique
edge `e'` of `H` lying in `G.closedEdgeNeighborSet e`. -/
def IsSubgraphConflictFreeEdgeColoring {G H : SimpleGraph V} (hHG : H ≤ G)
    (φ : H.EdgeLabeling α) : Prop :=
  ∀ e : G.edgeSet, ∃ c : α, ∃! e' : H.edgeSet,
    (⟨e'.val, edgeSet_mono hHG e'.property⟩ : G.edgeSet) ∈ G.closedEdgeNeighborSet e ∧ φ e' = c

/-- Definitional expansion of `SimpleGraph.IsSubgraphConflictFreeEdgeColoring`. -/
lemma isSubgraphConflictFreeEdgeColoring_def {G H : SimpleGraph V} (hHG : H ≤ G)
    (φ : H.EdgeLabeling α) :
    G.IsSubgraphConflictFreeEdgeColoring hHG φ =
      (∀ e : G.edgeSet, ∃ c : α, ∃! e' : H.edgeSet,
        (⟨e'.val, edgeSet_mono hHG e'.property⟩ : G.edgeSet) ∈ G.closedEdgeNeighborSet e ∧
            φ e' = c) := rfl

/-- Logical characterization of `SimpleGraph.IsSubgraphConflictFreeEdgeColoring`. -/
@[simp, grind =]
lemma isSubgraphConflictFreeEdgeColoring_iff {G H : SimpleGraph V} {hHG : H ≤ G}
    {φ : H.EdgeLabeling α} :
    G.IsSubgraphConflictFreeEdgeColoring hHG φ ↔
      ∀ e : G.edgeSet, ∃ c : α, ∃! e' : H.edgeSet,
        (⟨e'.val, edgeSet_mono hHG e'.property⟩ : G.edgeSet) ∈ G.closedEdgeNeighborSet e ∧
            φ e' = c :=
  Iff.rfl

/-- Post-composing a subgraph conflict-free edge coloring with an injective map on colors
preserves subgraph conflict-freeness. -/
theorem IsSubgraphConflictFreeEdgeColoring.compRight_of_injective {G H : SimpleGraph V}
    {hHG : H ≤ G} {φ : H.EdgeLabeling α} (hφ : G.IsSubgraphConflictFreeEdgeColoring hHG φ)
    {f : α → β} (hf : Function.Injective f) :
    G.IsSubgraphConflictFreeEdgeColoring hHG (φ.compRight f) := fun e ↦ by
  obtain ⟨c, e₀, ⟨he₀, hc⟩, huniq⟩ := hφ e
  exact ⟨f c, e₀, ⟨he₀, by simp [hc]⟩,
    fun e' ⟨he', hcol⟩ ↦ huniq e' ⟨he', hf (by simpa using hcol)⟩⟩

/-- Every full conflict-free edge coloring of `G` is a subgraph conflict-free edge coloring with
`H = G`. -/
theorem IsConflictFreeEdgeColoring.isSubgraphConflictFreeEdgeColoring {G : SimpleGraph V}
    {φ : G.EdgeLabeling α} (hφ : G.IsConflictFreeEdgeColoring φ) :
    G.IsSubgraphConflictFreeEdgeColoring le_rfl φ := hφ

/-- A simple graph `G` is *`k`-subgraph-conflict-free edge-colorable* if some spanning subgraph
`H ≤ G` admits a `Fin k`-edge labeling that is subgraph conflict-free for `G`. -/
def IsSubgraphConflictFreeEdgeColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (H : SimpleGraph V) (hHG : H ≤ G) (φ : H.EdgeLabeling (Fin k)),
    G.IsSubgraphConflictFreeEdgeColoring hHG φ

/-- Definitional expansion of `SimpleGraph.IsSubgraphConflictFreeEdgeColorable`. -/
lemma isSubgraphConflictFreeEdgeColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsSubgraphConflictFreeEdgeColorable k =
      ∃ (H : SimpleGraph V) (hHG : H ≤ G) (φ : H.EdgeLabeling (Fin k)),
        G.IsSubgraphConflictFreeEdgeColoring hHG φ := rfl

/-- Logical characterization of `SimpleGraph.IsSubgraphConflictFreeEdgeColorable`. -/
@[grind =]
lemma isSubgraphConflictFreeEdgeColorable_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsSubgraphConflictFreeEdgeColorable k ↔
      ∃ (H : SimpleGraph V) (hHG : H ≤ G) (φ : H.EdgeLabeling (Fin k)),
        G.IsSubgraphConflictFreeEdgeColoring hHG φ := Iff.rfl

/-- Monotonicity of `SimpleGraph.IsSubgraphConflictFreeEdgeColorable` in the palette size. -/
theorem IsSubgraphConflictFreeEdgeColorable.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : G.IsSubgraphConflictFreeEdgeColorable k₁) : G.IsSubgraphConflictFreeEdgeColorable k₂ :=
  let ⟨H, hHG, φ, hφ⟩ := h
  ⟨H, hHG, φ.compRight (Fin.castLE hle), hφ.compRight_of_injective (Fin.castLE_injective hle)⟩

/-- Every `k`-conflict-free edge-colorable graph is `k`-subgraph-conflict-free edge-colorable. -/
theorem IsConflictFreeEdgeColorable.isSubgraphConflictFreeEdgeColorable {G : SimpleGraph V}
    {k : ℕ} (h : G.IsConflictFreeEdgeColorable k) : G.IsSubgraphConflictFreeEdgeColorable k :=
  let ⟨φ, hφ⟩ := h; ⟨G, le_rfl, φ, hφ.isSubgraphConflictFreeEdgeColoring⟩

/-- Any `k`-subgraph-conflict-free edge coloring of `G` extends to a full `(k + 1)`-conflict-free
edge coloring of `G` by assigning the reserve color `Fin.last k` to all edges outside `H`. -/
theorem IsSubgraphConflictFreeEdgeColorable.isConflictFreeEdgeColorable_succ {G : SimpleGraph V}
    {k : ℕ} (h : G.IsSubgraphConflictFreeEdgeColorable k) :
    G.IsConflictFreeEdgeColorable (k + 1) := by
  classical
  obtain ⟨H, hHG, φ, hφ⟩ := h
  let ψ : G.EdgeLabeling (Fin (k + 1)) := fun e ↦
    if he : e.val ∈ H.edgeSet then (φ ⟨e.val, he⟩).castSucc else Fin.last k
  refine ⟨ψ, fun e ↦ ?_⟩
  obtain ⟨c, e₀, ⟨he₀, hc⟩, huniq⟩ := hφ e
  refine ⟨c.castSucc, ⟨e₀.val, edgeSet_mono hHG e₀.property⟩, ⟨he₀, ?_⟩, fun e' ⟨he', hcol⟩ ↦ ?_⟩
  · dsimp only [ψ]; split_ifs with hmem
    · exact congrArg Fin.castSucc hc
    · exact False.elim (hmem e₀.property)
  · dsimp only [ψ] at hcol; split_ifs at hcol with he'H
    · exact Subtype.ext (congrArg (Subtype.val : H.edgeSet → Sym2 V)
        (huniq ⟨e'.val, he'H⟩ ⟨he', Fin.castSucc_injective k hcol⟩))
    · exact False.elim ((Fin.castSucc_lt_last c).ne' hcol)

/-- `G` is `0`-subgraph-conflict-free edge-colorable if and only if `G = ⊥`. -/
@[simp]
theorem isSubgraphConflictFreeEdgeColorable_zero_iff (G : SimpleGraph V) :
    G.IsSubgraphConflictFreeEdgeColorable 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨_, _, _, hφ⟩ ↦ ?_, fun h ↦
    h ▸ (isConflictFreeEdgeColorable_bot 0).isSubgraphConflictFreeEdgeColorable⟩
  ext u v; exact ⟨fun huv ↦ (hφ ⟨s(u, v), huv⟩).choose.elim0, False.elim⟩

/-- The edgeless graph `⊥` is `k`-subgraph-conflict-free edge-colorable for every `k : ℕ`. -/
theorem isSubgraphConflictFreeEdgeColorable_bot (k : ℕ) :
    (⊥ : SimpleGraph V).IsSubgraphConflictFreeEdgeColorable k :=
  (isConflictFreeEdgeColorable_bot k).isSubgraphConflictFreeEdgeColorable

/-- A subset `F : Set G.edgeSet` of edges of `G` is an *efficient edge-dominating set* if every
closed edge neighborhood `G.closedEdgeNeighborSet e` meets `F` in a unique edge. -/
def IsEfficientEdgeDominatingSet (G : SimpleGraph V) (F : Set G.edgeSet) : Prop :=
  ∀ e : G.edgeSet, ∃! f : G.edgeSet, f ∈ G.closedEdgeNeighborSet e ∧ f ∈ F

/-- Definitional expansion of `SimpleGraph.IsEfficientEdgeDominatingSet`. -/
lemma isEfficientEdgeDominatingSet_def (G : SimpleGraph V) (F : Set G.edgeSet) :
    G.IsEfficientEdgeDominatingSet F =
      (∀ e : G.edgeSet, ∃! f : G.edgeSet, f ∈ G.closedEdgeNeighborSet e ∧ f ∈ F) := rfl

/-- Logical characterization of `SimpleGraph.IsEfficientEdgeDominatingSet`. -/
@[simp, grind =]
lemma isEfficientEdgeDominatingSet_iff {G : SimpleGraph V} {F : Set G.edgeSet} :
    G.IsEfficientEdgeDominatingSet F ↔
      ∀ e : G.edgeSet, ∃! f : G.edgeSet, f ∈ G.closedEdgeNeighborSet e ∧ f ∈ F := Iff.rfl

/-- `G` is `1`-subgraph-conflict-free edge-colorable if and only if `G` admits an efficient
edge-dominating set. -/
theorem isSubgraphConflictFreeEdgeColorable_one_iff (G : SimpleGraph V) :
    G.IsSubgraphConflictFreeEdgeColorable 1 ↔
      ∃ F : Set G.edgeSet, G.IsEfficientEdgeDominatingSet F := by
  refine ⟨fun ⟨H, hHG, _, hφ⟩ ↦ ?_, fun ⟨F, hF⟩ ↦ ?_⟩
  · refine ⟨{f : G.edgeSet | f.val ∈ H.edgeSet}, fun e ↦ ?_⟩
    obtain ⟨_, ⟨f₀, hf₀H⟩, ⟨hf₀_mem, _⟩, huniq⟩ := hφ e
    refine ⟨⟨f₀, edgeSet_mono hHG hf₀H⟩, ⟨hf₀_mem, hf₀H⟩, fun ⟨f', _⟩ ⟨hf'_mem, hf'H⟩ ↦ ?_⟩
    exact Subtype.ext (congrArg (Subtype.val : H.edgeSet → Sym2 V)
      (huniq ⟨f', hf'H⟩ ⟨hf'_mem, Subsingleton.elim _ _⟩))
  · let H : SimpleGraph V := SimpleGraph.fromEdgeSet (Subtype.val '' F)
    have hHG : H ≤ G := fun u v huv ↦ by
      rw [fromEdgeSet_adj] at huv; obtain ⟨⟨⟨_, he'G⟩, _, rfl⟩, _⟩ := huv
      exact G.mem_edgeSet.mp he'G
    have hmemH : ∀ f : G.edgeSet, f.val ∈ H.edgeSet ↔ f ∈ F := by
      rintro ⟨f, hfG⟩; induction f using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, fromEdgeSet_adj]
        refine ⟨fun ⟨⟨⟨f', hf'G⟩, hf'F, hval⟩, _⟩ ↦
          (Subtype.ext hval : (⟨f', hf'G⟩ : G.edgeSet) = ⟨s(u, v), hfG⟩) ▸ hf'F,
          fun hfF ↦ ⟨⟨⟨s(u, v), hfG⟩, hfF, rfl⟩, G.ne_of_adj hfG⟩⟩
    refine ⟨H, hHG, fun _ ↦ 0, fun e ↦ ?_⟩
    obtain ⟨f₀, ⟨hf₀_nbhd, hf₀F⟩, huniq⟩ := hF e
    refine ⟨0, ⟨f₀.val, (hmemH f₀).mpr hf₀F⟩, ⟨hf₀_nbhd, rfl⟩, fun ⟨f', hf'H⟩ ⟨hf'_nbhd, _⟩ ↦ ?_⟩
    exact Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) (huniq
      ⟨f', edgeSet_mono hHG hf'H⟩ ⟨hf'_nbhd, (hmemH ⟨f', edgeSet_mono hHG hf'H⟩).mp hf'H⟩))

/-- If some edge `e₀` of `G` belongs to every closed edge neighborhood of `G`, then `G` is
`1`-subgraph-conflict-free edge-colorable (via the single-edge subgraph `{e₀}`). -/
theorem isSubgraphConflictFreeEdgeColorable_one_of_exists_edge {G : SimpleGraph V}
    (h : ∃ e₀ : G.edgeSet, ∀ e : G.edgeSet, e₀ ∈ G.closedEdgeNeighborSet e) :
    G.IsSubgraphConflictFreeEdgeColorable 1 := by
  obtain ⟨e₀, hdom⟩ := h; rw [isSubgraphConflictFreeEdgeColorable_one_iff]
  exact ⟨{e₀}, fun e ↦ ⟨e₀, ⟨hdom e, Set.mem_singleton e₀⟩, fun _ ⟨_, hf⟩ ↦ hf⟩⟩

private lemma isSubgraphConflictFreeEdgeColorable_of_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') {k : ℕ} (h : G.IsSubgraphConflictFreeEdgeColorable k) :
    G'.IsSubgraphConflictFreeEdgeColorable k := by
  obtain ⟨H, hHG, φ, hφ⟩ := h
  let H' : SimpleGraph W := H.comap f.symm
  have hH'G' : H' ≤ G' := fun u' v' hadj ↦ by simpa using f.map_adj_iff.mpr (hHG hadj)
  let fH : H' ≃g H := { toEquiv := f.symm.toEquiv, map_rel_iff' := Iff.rfl }
  refine ⟨H', hH'G', φ.pullback fH.toHom, fun e' ↦ ?_⟩
  obtain ⟨c, e₀, ⟨he₀, hc⟩, huniq⟩ := hφ (f.symm.toHom.mapEdgeSet e')
  let e₀' : H'.edgeSet := fH.symm.toHom.mapEdgeSet e₀
  have hmap_val : (⟨e₀'.val, edgeSet_mono hH'G' e₀'.property⟩ : G'.edgeSet) =
      f.toHom.mapEdgeSet ⟨e₀.val, edgeSet_mono hHG e₀.property⟩ :=
    Subtype.ext (by rcases e₀ with ⟨e₀, _⟩; induction e₀ using Sym2.ind with | _ u v => rfl)
  refine ⟨c, e₀', ⟨?_, ?_⟩, fun e₁' ⟨he₁', hcol₁⟩ ↦ ?_⟩
  · rw [hmap_val]; obtain ⟨v, hv₁, hv₂⟩ := he₀; obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hv₁
    exact ⟨f (f.symm w), by simpa using hw, Sym2.mem_map.mpr ⟨_, hv₂, rfl⟩⟩
  · change φ (fH.toHom.mapEdgeSet (fH.symm.toHom.mapEdgeSet e₀)) = c
    have hinv : fH.toHom.mapEdgeSet (fH.symm.toHom.mapEdgeSet e₀) = e₀ := Subtype.ext (by
      rcases e₀ with ⟨e₀, _⟩
      induction e₀ using Sym2.ind with | _ u v => change s(f.symm (f u), f.symm (f v)) = _; simp)
    exact hinv.symm ▸ hc
  · let e₁ : H.edgeSet := fH.toHom.mapEdgeSet e₁'
    have he₁_mem : (⟨e₁.val, edgeSet_mono hHG e₁.property⟩ : G.edgeSet) ∈
        G.closedEdgeNeighborSet (f.symm.toHom.mapEdgeSet e') :=
      let ⟨w, hw₁, hw₂⟩ := he₁'
      ⟨f.symm w, Sym2.mem_map.mpr ⟨_, hw₁, rfl⟩, Sym2.mem_map.mpr ⟨_, hw₂, rfl⟩⟩
    have hval : Sym2.map f.symm e₁'.val = e₀.val :=
      congrArg (Subtype.val : H.edgeSet → Sym2 V) (huniq e₁ ⟨he₁_mem, hcol₁⟩)
    apply Subtype.ext; change e₁'.val = Sym2.map f e₀.val; rw [← hval]
    rcases e₁' with ⟨e₁', _⟩; induction e₁' using Sym2.ind with | _ u' v' => simp

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsSubgraphConflictFreeEdgeColorable`. -/
theorem Iso.isSubgraphConflictFreeEdgeColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') (k : ℕ) :
    G.IsSubgraphConflictFreeEdgeColorable k ↔ G'.IsSubgraphConflictFreeEdgeColorable k :=
  ⟨isSubgraphConflictFreeEdgeColorable_of_iso f,
    isSubgraphConflictFreeEdgeColorable_of_iso f.symm⟩

/-- `G` is `k`-subgraph-conflict-free edge-colorable if and only if each of its connected
components is `k`-subgraph-conflict-free edge-colorable. -/
theorem isSubgraphConflictFreeEdgeColorable_iff_forall_connectedComponent (G : SimpleGraph V)
    (k : ℕ) :
    G.IsSubgraphConflictFreeEdgeColorable k ↔
      ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsSubgraphConflictFreeEdgeColorable k := by
  refine ⟨fun ⟨H, hHG, φ, hφ⟩ c ↦ ?_, fun h ↦ ?_⟩
  · let Hc : SimpleGraph c := H.induce c.supp
    have hHc : Hc ≤ c.toSimpleGraph := fun _ _ hadj ↦ hHG hadj
    let homHc : Hc →g H := (Embedding.induce c.supp).toHom
    refine ⟨Hc, hHc, φ.pullback homHc, fun e ↦ ?_⟩
    obtain ⟨col, e₀, ⟨he₀, hcol⟩, huniq⟩ := hφ (c.toSimpleGraph_hom.mapEdgeSet e)
    obtain ⟨e₀_c, he₀_c, he₀_map⟩ :=
      (mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff c e ⟨e₀.val, edgeSet_mono hHG
          e₀.property⟩).mp he₀
    have he₀_Hc : e₀_c.val ∈ Hc.edgeSet := by
      rcases e₀_c with ⟨e₀_c, _⟩; induction e₀_c using Sym2.ind with
      | _ u v =>
        have hval : s(u.val, v.val) = e₀.val := congrArg (Subtype.val : G.edgeSet → Sym2 V) he₀_map
        exact H.mem_edgeSet.mp (hval ▸ e₀.property)
    let e₀' : Hc.edgeSet := ⟨e₀_c.val, he₀_Hc⟩
    have hmap₀ : homHc.mapEdgeSet e₀' = e₀ :=
      Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V) he₀_map)
    refine ⟨col, e₀', ⟨he₀_c, by change φ (homHc.mapEdgeSet e₀') = col; exact hmap₀.symm ▸ hcol⟩,
        fun e₁' ⟨he₁', hcol₁⟩ ↦ ?_⟩
    have hmem₁ : (⟨(homHc.mapEdgeSet e₁').val, edgeSet_mono hHG (homHc.mapEdgeSet e₁').property⟩ :
        G.edgeSet) ∈ G.closedEdgeNeighborSet (c.toSimpleGraph_hom.mapEdgeSet e) :=
      (mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff c e _).mpr
        ⟨⟨e₁'.val, edgeSet_mono hHc e₁'.property⟩, he₁', Subtype.ext (by
          rcases e₁' with ⟨e₁', _⟩; induction e₁' using Sym2.ind with | _ u v => rfl)⟩
    have heq : homHc.mapEdgeSet e₁' = homHc.mapEdgeSet e₀' :=
      (huniq (homHc.mapEdgeSet e₁') ⟨hmem₁, hcol₁⟩).trans hmap₀.symm
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective
      (congrArg (Subtype.val : H.edgeSet → Sym2 V) heq))
  · classical
    choose Hc hHc φ_c hφ_c using h
    let H : SimpleGraph V :=
      { Adj := fun u v ↦ ∃ (c : G.ConnectedComponent) (hu : u ∈ c) (hv : v ∈ c),
          (Hc c).Adj ⟨u, hu⟩ ⟨v, hv⟩
        symm := ⟨fun _ _ ⟨c, hu, hv, hadj⟩ ↦ ⟨c, hv, hu, hadj.symm⟩⟩
        loopless := ⟨fun u ⟨c, hu, _, hadj⟩ ↦ (Hc c).loopless.irrefl ⟨u, hu⟩ hadj⟩ }
    have hHG : H ≤ G := fun _ _ ⟨c, _, _, hadj⟩ ↦ hHc c hadj
    have hH_iff : ∀ (c : G.ConnectedComponent) (u v : V) (hu : u ∈ c) (hv : v ∈ c),
        H.Adj u v ↔ (Hc c).Adj ⟨u, hu⟩ ⟨v, hv⟩ := fun c u v hu hv ↦
      ⟨fun ⟨c', hu', _, hadj⟩ ↦ by have hc : c' = c := hu'.symm.trans hu; subst hc; exact hadj,
        fun hadj ↦ ⟨c, hu, hv, hadj⟩⟩
    let g : ∀ c : G.ConnectedComponent, ∀ x y : V,
        ∀ (hx : x ∈ c) (hy : y ∈ c), (Hc c).Adj ⟨x, hx⟩ ⟨y, hy⟩ → Fin k :=
      fun c x y hx hy hxy ↦ φ_c c ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
    have hg_congr : ∀ {c₁ c₂ : G.ConnectedComponent} (_ : c₁ = c₂)
        (x y : V) hx₁ hy₁ hx₂ hy₂ hxy₁ hxy₂,
        g c₁ x y hx₁ hy₁ hxy₁ = g c₂ x y hx₂ hy₂ hxy₂ := by
      rintro c _ rfl x y hx₁ hy₁ hx₂ hy₂ hxy₁ hxy₂; rfl
    let f : ∀ u v : V, H.Adj u v → Fin k := fun u v huv ↦
      g (G.connectedComponentMk u) u v ConnectedComponent.connectedComponentMk_mem
        ((G.connectedComponentMk u).mem_supp_of_adj_mem_supp
          ConnectedComponent.connectedComponentMk_mem (hHG huv))
        ((hH_iff (G.connectedComponentMk u) u v ConnectedComponent.connectedComponentMk_mem
          ((G.connectedComponentMk u).mem_supp_of_adj_mem_supp
            ConnectedComponent.connectedComponentMk_mem (hHG huv))).mp huv)
    have hf_symm : ∀ (u v : V) (huv : H.Adj u v), f v u huv.symm = f u v huv := fun u v huv ↦ by
      have hc : G.connectedComponentMk v = G.connectedComponentMk u :=
        ConnectedComponent.connectedComponentMk_eq_of_adj (hHG huv).symm
      exact (hg_congr hc v u _ _
        ((G.connectedComponentMk u).mem_supp_of_adj_mem_supp
          ConnectedComponent.connectedComponentMk_mem (hHG huv))
        ConnectedComponent.connectedComponentMk_mem _
        ((hH_iff (G.connectedComponentMk u) v u
          ((G.connectedComponentMk u).mem_supp_of_adj_mem_supp
            ConnectedComponent.connectedComponentMk_mem (hHG huv))
          ConnectedComponent.connectedComponentMk_mem).mp huv.symm)).trans
        (congrArg (φ_c (G.connectedComponentMk u)) (Subtype.ext Sym2.eq_swap))
    let φ : H.EdgeLabeling (Fin k) := EdgeLabeling.mk f hf_symm
    have hφ_mk : ∀ (c : G.ConnectedComponent) (u v : c) (huv : (Hc c).Adj u v),
        φ ⟨s(u.val, v.val), (hH_iff c u.val v.val u.property v.property).mpr huv⟩ =
            φ_c c ⟨s(u, v), huv⟩ := by
      intro c ⟨u, hu⟩ ⟨v, hv⟩ huv
      rw [← EdgeLabeling.get_eq φ u v ((hH_iff c u v hu hv).mpr huv), EdgeLabeling.get_mk]
      exact hg_congr (hu : G.connectedComponentMk u = c) u v _ _ hu hv _ huv
    refine ⟨H, hHG, φ, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      let c := G.connectedComponentMk u
      have hu : u ∈ c := ConnectedComponent.connectedComponentMk_mem
      let e_c : c.toSimpleGraph.edgeSet := ⟨s(⟨u, hu⟩, ⟨v, c.mem_supp_of_adj_mem_supp hu he⟩), he⟩
      have hmap_e : c.toSimpleGraph_hom.mapEdgeSet e_c = ⟨s(u, v), he⟩ := Subtype.ext rfl
      obtain ⟨col, ⟨e₀_c, he₀_c⟩, ⟨he₀_mem, hcol⟩, huniq⟩ := hφ_c c e_c
      induction e₀_c using Sym2.ind with
      | _ x y =>
        let e₀H : H.edgeSet :=
            ⟨s(x.val, y.val), (hH_iff c x.val y.val x.property y.property).mpr he₀_c⟩
        refine ⟨col, e₀H, ⟨?_, (hφ_mk c x y he₀_c).trans hcol⟩,
            fun ⟨e₁, he₁H⟩ ⟨he₁_mem, hcol₁⟩ ↦ ?_⟩
        · rw [← hmap_e]
          exact (mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff c e_c _).mpr
            ⟨⟨s(x, y), hHc c he₀_c⟩, he₀_mem, Subtype.ext rfl⟩
        · rw [← hmap_e] at he₁_mem
          obtain ⟨⟨e₁_c, _⟩, he₁_c_mem, he₁_map⟩ :=
            (mem_closedEdgeNeighborSet_toSimpleGraph_hom_iff c e_c
              ⟨e₁, edgeSet_mono hHG he₁H⟩).mp he₁_mem
          induction e₁_c using Sym2.ind with
          | _ a b =>
            have hval : s(a.val, b.val) = e₁ := congrArg (Subtype.val : G.edgeSet → Sym2 V) he₁_map
            subst hval
            have hab_Hc : (Hc c).Adj a b := (hH_iff c a.val b.val a.property b.property).mp he₁H
            have heq_c : (⟨s(a, b), hab_Hc⟩ : (Hc c).edgeSet) = ⟨s(x, y), he₀_c⟩ :=
              huniq ⟨s(a, b), hab_Hc⟩ ⟨he₁_c_mem, (hφ_mk c a b hab_Hc).symm.trans hcol₁⟩
            exact Subtype.ext (congrArg (Sym2.map (Subtype.val : c → V))
              (congrArg (Subtype.val : (Hc c).edgeSet → Sym2 c) heq_c))

/-- Equivalence between `SimpleGraph.IsSubgraphConflictFreeEdgeColorable` (defined via spanning
subgraphs `H ≤ G`) and the formulation over arbitrary `H : G.Subgraph` and
`H.coe.EdgeLabeling`. -/
theorem isSubgraphConflictFreeEdgeColorable_iff_subgraph (G : SimpleGraph V) (k : ℕ) :
    G.IsSubgraphConflictFreeEdgeColorable k ↔
      ∃ (H : G.Subgraph) (φ : H.coe.EdgeLabeling (Fin k)),
        ∀ e : G.edgeSet, ∃ c : Fin k, ∃! e' : H.coe.edgeSet,
          H.hom.mapEdgeSet e' ∈ G.closedEdgeNeighborSet e ∧ φ e' = c := by
  refine ⟨fun ⟨H₀, hH₀, φ₀, hφ₀⟩ ↦ ?_, fun ⟨H, φ, hφ⟩ ↦ ?_⟩
  · let H : G.Subgraph :=
      { verts := Set.univ, Adj := H₀.Adj, adj_sub := fun h ↦ hH₀ h,
        edge_vert := fun _ ↦ Set.mem_univ _, symm := H₀.symm }
    let g : H.coe →g H₀ := { toFun := Subtype.val, map_rel' := id }
    refine ⟨H, φ₀.pullback g, fun e ↦ ?_⟩
    obtain ⟨c, ⟨e₀, he₀⟩, ⟨he₀_mem, hc⟩, huniq⟩ := hφ₀ e
    induction e₀ using Sym2.ind with
    | _ u v =>
      refine ⟨c, ⟨s(⟨u, Set.mem_univ u⟩, ⟨v, Set.mem_univ v⟩), he₀⟩, ⟨he₀_mem, hc⟩,
          fun ⟨e₁, he₁⟩ ⟨he₁_mem, hcol₁⟩ ↦ ?_⟩
      induction e₁ using Sym2.ind with | _ x y =>
        exact Subtype.ext (Sym2.map.injective Subtype.val_injective
          (congrArg (Subtype.val : H₀.edgeSet → Sym2 V)
            (huniq ⟨s(x.val, y.val), he₁⟩ ⟨he₁_mem, hcol₁⟩)))
  · let f : ∀ u v : V, H.spanningCoe.Adj u v → Fin k := fun u v huv ↦
      φ ⟨s(⟨u, H.edge_vert huv⟩, ⟨v, H.edge_vert huv.symm⟩), huv⟩
    have hf_symm : ∀ (u v : V) (huv : H.spanningCoe.Adj u v), f v u huv.symm = f u v huv :=
      fun _ _ _ ↦ congrArg φ (Subtype.ext Sym2.eq_swap)
    refine ⟨H.spanningCoe, H.spanningCoe_le, EdgeLabeling.mk f hf_symm, fun e ↦ ?_⟩
    obtain ⟨c, ⟨e₀, he₀⟩, ⟨he₀_mem, hc⟩, huniq⟩ := hφ e
    induction e₀ using Sym2.ind with
    | _ u v =>
      refine ⟨c, ⟨s(u.val, v.val), he₀⟩, ⟨he₀_mem, hc⟩, fun ⟨e₁, he₁⟩ ⟨he₁_mem, hcol₁⟩ ↦ ?_⟩
      induction e₁ using Sym2.ind with | _ x y =>
        have hxy : H.Adj x y := he₁
        have heq := huniq
          ⟨s(⟨x, H.edge_vert hxy⟩, ⟨y, H.edge_vert hxy.symm⟩), hxy⟩ ⟨he₁_mem, hcol₁⟩
        exact Subtype.ext (congrArg (Sym2.map (Subtype.val : H.verts → V))
          (congrArg (Subtype.val : H.coe.edgeSet → Sym2 H.verts) heq))

/-- Equivalence between `SimpleGraph.IsSubgraphConflictFreeEdgeColorable` and the partial
edge-coloring formulation using `G.EdgeLabeling (Option (Fin k))`. -/
theorem isSubgraphConflictFreeEdgeColorable_iff_option (G : SimpleGraph V) (k : ℕ) :
    G.IsSubgraphConflictFreeEdgeColorable k ↔
      ∃ ψ : G.EdgeLabeling (Option (Fin k)),
        ∀ e : G.edgeSet, ∃ c : Fin k, ∃! f : G.edgeSet,
          f ∈ G.closedEdgeNeighborSet e ∧ ψ f = some c := by
  classical
  refine ⟨fun ⟨H, hHG, φ, hφ⟩ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  · let ψ : G.EdgeLabeling (Option (Fin k)) := fun f ↦
      if hf : f.val ∈ H.edgeSet then some (φ ⟨f.val, hf⟩) else none
    refine ⟨ψ, fun e ↦ ?_⟩
    obtain ⟨c, e₀, ⟨he₀, hc⟩, huniq⟩ := hφ e
    refine ⟨c, ⟨e₀.val, edgeSet_mono hHG e₀.property⟩, ⟨he₀, ?_⟩, fun f ⟨hf_mem, hf_col⟩ ↦ ?_⟩
    · dsimp only [ψ]; split_ifs with hmem
      · exact congrArg some hc
      · exact False.elim (hmem e₀.property)
    · dsimp only [ψ] at hf_col; split_ifs at hf_col with hfH
      · exact Subtype.ext (congrArg (Subtype.val : H.edgeSet → Sym2 V)
          (huniq ⟨f.val, hfH⟩ ⟨hf_mem, Option.some.inj hf_col⟩))
  · let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e' : Sym2 V | ∃ f : G.edgeSet,
      f.val = e' ∧ (ψ f).isSome}
    have hHG : H ≤ G := fun u v huv ↦ by
      rw [fromEdgeSet_adj] at huv; obtain ⟨⟨⟨_, he'G⟩, rfl, _⟩, _⟩ := huv
      exact G.mem_edgeSet.mp he'G
    have hmemH : ∀ f : G.edgeSet, f.val ∈ H.edgeSet ↔ (ψ f).isSome := by
      rintro ⟨f, hfG⟩; induction f using Sym2.ind with | _ u v =>
        rw [mem_edgeSet, fromEdgeSet_adj]
        exact ⟨fun ⟨⟨⟨f', hf'G⟩, hval, hsome⟩, _⟩ ↦
          (Subtype.ext hval : (⟨f', hf'G⟩ : G.edgeSet) = ⟨s(u, v), hfG⟩) ▸ hsome,
          fun hsome ↦ ⟨⟨⟨s(u, v), hfG⟩, rfl, hsome⟩, G.ne_of_adj hfG⟩⟩
    let φ : H.EdgeLabeling (Fin k) := fun e' ↦
      (ψ ⟨e'.val, edgeSet_mono hHG e'.property⟩).get
          ((hmemH ⟨e'.val, edgeSet_mono hHG e'.property⟩).mp e'.property)
    refine ⟨H, hHG, φ, fun e ↦ ?_⟩
    obtain ⟨c, f₀, ⟨hf₀_mem, hf₀_col⟩, huniq⟩ := hψ e
    have hf₀H : f₀.val ∈ H.edgeSet := (hmemH f₀).mpr (by simp [hf₀_col])
    refine ⟨c, ⟨f₀.val, hf₀H⟩, ⟨hf₀_mem, Option.some_inj.mp (by dsimp only [φ]; simp [hf₀_col])⟩,
        fun ⟨f', hf'H⟩ ⟨hf'_mem, hf'_col⟩ ↦ ?_⟩
    have hf'_some : ψ ⟨f', edgeSet_mono hHG hf'H⟩ = some c := by
      rw [← hf'_col]; dsimp only [φ]; exact (Option.some_get _).symm
    exact Subtype.ext (congrArg (Subtype.val : G.edgeSet → Sym2 V)
      (huniq ⟨f', edgeSet_mono hHG hf'H⟩ ⟨hf'_mem, hf'_some⟩))

/-- The *subgraph conflict-free chromatic index* $\chi'_{\mathrm{sCF}}(G) \in \mathbb{N}_\infty$:
the least `k : ℕ` for which `G` is `k`-subgraph-conflict-free edge-colorable, or `⊤` if none
exists. -/
noncomputable def subgraphConflictFreeChromaticIndex (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsSubgraphConflictFreeEdgeColorable k), (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.subgraphConflictFreeChromaticIndex`. -/
lemma subgraphConflictFreeChromaticIndex_def (G : SimpleGraph V) :
    G.subgraphConflictFreeChromaticIndex =
      ⨅ (k : ℕ) (_ : G.IsSubgraphConflictFreeEdgeColorable k), (k : ℕ∞) := rfl

/-- If `G` is `k`-subgraph-conflict-free edge-colorable, then
`G.subgraphConflictFreeChromaticIndex ≤ k`. -/
theorem IsSubgraphConflictFreeEdgeColorable.subgraphConflictFreeChromaticIndex_le
    {G : SimpleGraph V} {k : ℕ} (h : G.IsSubgraphConflictFreeEdgeColorable k) :
    G.subgraphConflictFreeChromaticIndex ≤ k := iInf₂_le k h

/-- Threshold characterization: `G.subgraphConflictFreeChromaticIndex ≤ k` if and only if
`G.IsSubgraphConflictFreeEdgeColorable k`. -/
theorem subgraphConflictFreeChromaticIndex_le_iff_isSubgraphConflictFreeEdgeColorable
    (G : SimpleGraph V) (k : ℕ) :
    G.subgraphConflictFreeChromaticIndex ≤ k ↔ G.IsSubgraphConflictFreeEdgeColorable k := by
  refine ⟨fun hle ↦ ?_, IsSubgraphConflictFreeEdgeColorable.subgraphConflictFreeChromaticIndex_le⟩
  by_contra hnot
  have hgt : ((k + 1 : ℕ) : ℕ∞) ≤ G.subgraphConflictFreeChromaticIndex :=
    le_iInf₂ fun n hn ↦ Nat.cast_le.mpr (Nat.lt_of_not_ge fun hnk ↦ hnot (hn.mono hnk))
  exact (Nat.lt_succ_self k).not_ge (Nat.cast_le.mp (hgt.trans hle))

/-- Exact value characterization of `G.subgraphConflictFreeChromaticIndex = k` in `ℕ∞`. -/
theorem subgraphConflictFreeChromaticIndex_eq_iff (G : SimpleGraph V) (k : ℕ) :
    G.subgraphConflictFreeChromaticIndex = k ↔
      G.IsSubgraphConflictFreeEdgeColorable k ∧
        ∀ m < k, ¬ G.IsSubgraphConflictFreeEdgeColorable m := by
  refine ⟨fun h ↦ ⟨
    (G.subgraphConflictFreeChromaticIndex_le_iff_isSubgraphConflictFreeEdgeColorable k).mp h.le,
    fun m hm hcm ↦ hm.not_ge (Nat.cast_le.mp (h ▸ hcm.subgraphConflictFreeChromaticIndex_le))⟩,
    fun ⟨hk, hmin⟩ ↦ ?_⟩
  refine le_antisymm hk.subgraphConflictFreeChromaticIndex_le ?_
  simp only [subgraphConflictFreeChromaticIndex_def, le_iInf_iff, Nat.cast_le]
  exact fun m hm ↦ Decidable.byContradiction fun hlt ↦ hmin m (Nat.lt_of_not_ge hlt) hm

/-- Successor characterization of `G.subgraphConflictFreeChromaticIndex = k + 1`. -/
theorem subgraphConflictFreeChromaticIndex_eq_succ_iff (G : SimpleGraph V) (k : ℕ) :
    G.subgraphConflictFreeChromaticIndex = (k + 1 : ℕ) ↔
      G.IsSubgraphConflictFreeEdgeColorable (k + 1) ∧
        ¬ G.IsSubgraphConflictFreeEdgeColorable k := by
  rw [subgraphConflictFreeChromaticIndex_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 k (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm hmcol ↦ h2 (hmcol.mono (Nat.lt_succ_iff.mp hm))⟩⟩

/-- `G.subgraphConflictFreeChromaticIndex = 0` if and only if `G = ⊥`. -/
@[simp]
theorem subgraphConflictFreeChromaticIndex_eq_zero_iff (G : SimpleGraph V) :
    G.subgraphConflictFreeChromaticIndex = 0 ↔ G = ⊥ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero,
    subgraphConflictFreeChromaticIndex_le_iff_isSubgraphConflictFreeEdgeColorable,
    isSubgraphConflictFreeEdgeColorable_zero_iff]

/-- The edgeless graph `⊥` has subgraph conflict-free chromatic index `0`. -/
theorem subgraphConflictFreeChromaticIndex_bot :
    (⊥ : SimpleGraph V).subgraphConflictFreeChromaticIndex = 0 :=
  (subgraphConflictFreeChromaticIndex_eq_zero_iff (⊥ : SimpleGraph V)).mpr rfl

/-- `G.subgraphConflictFreeChromaticIndex = 1` if and only if `G ≠ ⊥` and `G` admits an efficient
edge-dominating set. -/
theorem subgraphConflictFreeChromaticIndex_eq_one_iff (G : SimpleGraph V) :
    G.subgraphConflictFreeChromaticIndex = 1 ↔
      G ≠ ⊥ ∧ ∃ F : Set G.edgeSet, G.IsEfficientEdgeDominatingSet F := by
  rw [show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) by rfl, subgraphConflictFreeChromaticIndex_eq_succ_iff,
    isSubgraphConflictFreeEdgeColorable_one_iff, isSubgraphConflictFreeEdgeColorable_zero_iff,
    and_comm]

/-- Lower sandwich inequality: $\chi'_{\mathrm{sCF}}(G) \le \chi'_{\mathrm{CF}}(G)$. -/
theorem subgraphConflictFreeChromaticIndex_le_conflictFreeChromaticIndex (G : SimpleGraph V) :
    G.subgraphConflictFreeChromaticIndex ≤ G.conflictFreeChromaticIndex := by
  rw [conflictFreeChromaticIndex_def]; simp only [le_iInf_iff]
  exact fun _ hk ↦ hk.isSubgraphConflictFreeEdgeColorable.subgraphConflictFreeChromaticIndex_le

/-- Upper sandwich inequality: $\chi'_{\mathrm{CF}}(G) \le \chi'_{\mathrm{sCF}}(G) + 1$. -/
theorem conflictFreeChromaticIndex_le_subgraphConflictFreeChromaticIndex_add_one
    (G : SimpleGraph V) :
    G.conflictFreeChromaticIndex ≤ G.subgraphConflictFreeChromaticIndex + 1 := by
  by_cases htop : G.subgraphConflictFreeChromaticIndex = ⊤
  · simp [htop]
  · let k := G.subgraphConflictFreeChromaticIndex.toNat
    have hk_eq : (k : ℕ∞) = G.subgraphConflictFreeChromaticIndex := ENat.natCast_toNat htop
    have hk : G.IsSubgraphConflictFreeEdgeColorable k :=
      (G.subgraphConflictFreeChromaticIndex_le_iff_isSubgraphConflictFreeEdgeColorable k).mp
        hk_eq.ge
    calc G.conflictFreeChromaticIndex ≤ ((k + 1 : ℕ) : ℕ∞) :=
          hk.isConflictFreeEdgeColorable_succ.conflictFreeChromaticIndex_le
      _ = (k : ℕ∞) + 1 := by push_cast; rfl
      _ = G.subgraphConflictFreeChromaticIndex + 1 := by rw [hk_eq]

/-- Finiteness equivalence: $\chi'_{\mathrm{CF}}(G) \ne \top$ if and only if
$\chi'_{\mathrm{sCF}}(G) \ne \top$. -/
theorem conflictFreeChromaticIndex_ne_top_iff_subgraphConflictFreeChromaticIndex_ne_top
    (G : SimpleGraph V) :
    G.conflictFreeChromaticIndex ≠ ⊤ ↔ G.subgraphConflictFreeChromaticIndex ≠ ⊤ := by
  refine ⟨fun hcf hscf ↦ hcf (top_unique ?_), fun hscf hcf ↦ ?_⟩
  · rw [← hscf]; exact G.subgraphConflictFreeChromaticIndex_le_conflictFreeChromaticIndex
  · let k := G.subgraphConflictFreeChromaticIndex.toNat
    have hk : G.IsSubgraphConflictFreeEdgeColorable k :=
      (G.subgraphConflictFreeChromaticIndex_le_iff_isSubgraphConflictFreeEdgeColorable k).mp
        (ENat.natCast_toNat hscf).ge
    have hle := hk.isConflictFreeEdgeColorable_succ.conflictFreeChromaticIndex_le
    rw [hcf] at hle; exact ENat.natCast_ne_top (k + 1) (top_unique hle)

/-- Graph isomorphisms preserve `SimpleGraph.subgraphConflictFreeChromaticIndex`. -/
theorem Iso.subgraphConflictFreeChromaticIndex_eq {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') :
    G.subgraphConflictFreeChromaticIndex = G'.subgraphConflictFreeChromaticIndex := by
  simp only [subgraphConflictFreeChromaticIndex_def, f.isSubgraphConflictFreeEdgeColorable_iff]

/-- Each connected component of `G` has subgraph conflict-free chromatic index at most that of
`G`. -/
theorem subgraphConflictFreeChromaticIndex_toSimpleGraph_le (G : SimpleGraph V)
    (c : G.ConnectedComponent) :
    c.toSimpleGraph.subgraphConflictFreeChromaticIndex ≤
      G.subgraphConflictFreeChromaticIndex := by
  rw [G.subgraphConflictFreeChromaticIndex_def]; simp only [le_iInf_iff]
  exact fun k hk ↦ ((G.isSubgraphConflictFreeEdgeColorable_iff_forall_connectedComponent k).mp hk
    c).subgraphConflictFreeChromaticIndex_le

/-- If every connected component of `G` has subgraph conflict-free chromatic index at most `k`,
then so does `G`. -/
theorem subgraphConflictFreeChromaticIndex_le_of_forall_connectedComponent {G : SimpleGraph V}
    {k : ℕ∞}
    (h : ∀ c : G.ConnectedComponent, c.toSimpleGraph.subgraphConflictFreeChromaticIndex ≤ k) :
    G.subgraphConflictFreeChromaticIndex ≤ k := by
  by_cases htop : k = ⊤
  · simp [htop]
  · rw [← ENat.natCast_toNat htop,
      subgraphConflictFreeChromaticIndex_le_iff_isSubgraphConflictFreeEdgeColorable,
      isSubgraphConflictFreeEdgeColorable_iff_forall_connectedComponent]
    intro c
    rw [← subgraphConflictFreeChromaticIndex_le_iff_isSubgraphConflictFreeEdgeColorable,
      ENat.natCast_toNat htop]
    exact h c

/-- The subgraph conflict-free chromatic index of `G` is the supremum over its connected
components. -/
theorem subgraphConflictFreeChromaticIndex_eq_iSup_connectedComponent (G : SimpleGraph V) :
    G.subgraphConflictFreeChromaticIndex =
      ⨆ c : G.ConnectedComponent, c.toSimpleGraph.subgraphConflictFreeChromaticIndex :=
  le_antisymm
    (subgraphConflictFreeChromaticIndex_le_of_forall_connectedComponent fun c ↦
      le_iSup
        (fun c' : G.ConnectedComponent ↦ c'.toSimpleGraph.subgraphConflictFreeChromaticIndex) c)
    (iSup_le G.subgraphConflictFreeChromaticIndex_toSimpleGraph_le)

end SubgraphConflictFree

end SimpleGraph
