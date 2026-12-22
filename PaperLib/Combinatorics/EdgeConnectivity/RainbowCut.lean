module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.EdgeConnectivity.Mader

/-!
# Rainbow Cuts, Rainbow Disconnection Colorings, and Rainbow Disconnection Number

This module develops rainbow edge sets, rainbow edge cuts, rainbow disconnection colorings, and
the rainbow disconnection number $\mathrm{rd}(G)$ of simple graphs (`SimpleGraph V`), built on
Mathlib's `SimpleGraph.EdgeLabeling` (`G.edgeSet → α`), `SimpleGraph.lineGraph`, Mathlib's edge
connectivity, and PaperLib's Mader-type edge connectivity API (`SimpleGraph.edgeConnectivity`,
`SimpleGraph.edgeReachability`, `SimpleGraph.upperEdgeConnectivity`):

1. **Rainbow edge sets (`PaperLib.SimpleGraph.IsRainbowSet`)**: `c` is injective on edges of `G` in
   `F`, with monotonicity, injective relabeling, subgraph/isomorphism transport, cardinality bounds,
   and incidence-set rainbow-ness for proper edge colorings.
2. **Rainbow cuts (`PaperLib.SimpleGraph.IsRainbowCut`)**: `F ⊆ G.edgeSet` separating `u` and `v`
   and rainbow under `c`, with symmetry, local edge-reachability lower bound
   `G.edgeReachability u v ≤ F.encard`, subgraph/isomorphism transport, incidence-set cuts, and
   size-`≤ 1` cuts in acyclic graphs.
3. **Rainbow disconnection colorings (`PaperLib.SimpleGraph.IsRainbowDisconnectionColoring`)**:
   every pair `u ≠ v` admits a rainbow cut, with finite-cut equivalences, all-but-one-vertex
   incidence criterion, and implications from proper edge colorings and acyclicity.
4. **Rainbow disconnection number (`PaperLib.SimpleGraph.IsKRainbowDisconnectionColorable`,
   `PaperLib.SimpleGraph.rainbowDisconnectionNumber`)**: `ℕ∞`-valued infimum
   $\mathrm{rd}(G) = \inf \{k \in \mathbb{N} \mid G \text{ is }
   k\text{-rainbow-disconnection-colorable}\}$, with threshold equivalences, monotonicity,
   isomorphism invariance, $\mathrm{rd}(G) = 0 \iff G = \bot$, and
   $\mathrm{rd}(G) \le 1 \iff G.\mathrm{IsAcyclic}$.
5. **Connectivity, chromatic-index, Mader, and tree bounds**: proves
   $\lambda(G) \le \lambda^+(G) \le \mathrm{rd}(G) \le \chi'(G) \le \Delta(G) + 1$,
   $\mathrm{rd}(G) = 1 \iff G.\mathrm{IsTree}$ for nontrivial connected graphs, and the Mader bound
   $2 |E(G)| \le (k + 1)(|V| - 1)$ whenever $\mathrm{rd}(G) \le k$ and $k + 1 \le |V|$.
6. **Extension/lifting lemmas and complete graphs**: proves the finite edge-addition bound
   $\mathrm{rd}(G) \le \mathrm{rd}(H) + |E(G) \setminus E(H)|$, the connected minimum-size bound
   $|V| + k - 2 \le |E(G)|$ for $k \le \mathrm{rd}(G)$, missing-color cone and fresh-color
   single-extra-edge lifting lemmas, and $\mathrm{rd}(K_n) = n - 1$ for every finite vertex type.
7. **Exact evaluations and `[Nontrivial]` witnesses**: `⊥` (`Fin 2`), `pathGraph 3`, $K_2$, $K_3$
   (with $\mathrm{rd}(K_3) = 2 < 3 = \chi'(K_3)$), $K_4$, and positive/negative separations.

## Main declarations

- `PaperLib.SimpleGraph.IsRainbowSet`, `PaperLib.SimpleGraph.isRainbowSet_def`,
  `PaperLib.SimpleGraph.isRainbowSet_iff`, `PaperLib.SimpleGraph.isRainbowSet_iff_forall`,
  `PaperLib.SimpleGraph.IsRainbowSet.mono`, `PaperLib.SimpleGraph.IsRainbowSet.encard_le_card`,
  `PaperLib.SimpleGraph.IsRainbowSet.finite_of_subset`,
  `PaperLib.SimpleGraph.IsRainbowSet.ncard_le_card`,
  `PaperLib.SimpleGraph.IsProperEdgeColoring.isRainbowSet_incidenceSet`
- `PaperLib.SimpleGraph.IsRainbowCut`, `PaperLib.SimpleGraph.isRainbowCut_def`,
  `PaperLib.SimpleGraph.isRainbowCut_iff`, `PaperLib.SimpleGraph.IsRainbowCut.ne`,
  `PaperLib.SimpleGraph.IsRainbowCut.symm`,
  `PaperLib.SimpleGraph.IsRainbowCut.edgeReachability_le`,
  `PaperLib.SimpleGraph.IsRainbowCut.edgeReachability_le_card`,
  `PaperLib.SimpleGraph.isRainbowCut_incidenceSet_of_isRainbowSet`,
  `PaperLib.SimpleGraph.IsProperEdgeColoring.isRainbowCut_incidenceSet`,
  `PaperLib.SimpleGraph.IsAcyclic.exists_isRainbowCut`
- `PaperLib.SimpleGraph.IsRainbowDisconnectionColoring`,
  `PaperLib.SimpleGraph.isRainbowDisconnectionColoring_def`,
  `PaperLib.SimpleGraph.isRainbowDisconnectionColoring_iff`,
  `PaperLib.SimpleGraph.isRainbowDisconnectionColoring_iff_finset`,
  `PaperLib.SimpleGraph.isRainbowDisconnectionColoring_of_forall_ne_isRainbowSet_incidenceSet`,
  `PaperLib.SimpleGraph.IsProperEdgeColoring.isRainbowDisconnectionColoring`,
  `PaperLib.SimpleGraph.IsAcyclic.isRainbowDisconnectionColoring`
- `PaperLib.SimpleGraph.IsKRainbowDisconnectionColorable`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_le_iff_isKRainbowDisconnectionColorable`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_eq_add_one_iff`,
  `PaperLib.SimpleGraph.isKRainbowDisconnectionColorable_zero_iff`,
  `PaperLib.SimpleGraph.isKRainbowDisconnectionColorable_one_iff`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_mono`,
  `PaperLib.SimpleGraph.Iso.rainbowDisconnectionNumber_eq`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_le_ncard_edgeSet`
- `PaperLib.SimpleGraph.upperEdgeConnectivity_le_rainbowDisconnectionNumber`,
  `PaperLib.SimpleGraph.edgeConnectivity_le_rainbowDisconnectionNumber`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_le_chromaticNumber_lineGraph`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_le_maxDegree_add_one`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_bounds`,
  `PaperLib.SimpleGraph.two_mul_card_edgeFinset_le_of_rainbowDisconnectionNumber_le`,
  `PaperLib.SimpleGraph.ncard_edgeSet_le_of_rainbowDisconnectionNumber_le`,
  `PaperLib.SimpleGraph.isTree_iff_connected_and_rainbowDisconnectionNumber_le_one`,
  `PaperLib.SimpleGraph.Connected.rainbowDisconnectionNumber_eq_one_iff`
- `PaperLib.SimpleGraph.rainbowDisconnectionNumber_le_add_ncard_sdiff`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_sup_edge_le`,
  `PaperLib.SimpleGraph.isRainbowDisconnectionColoring_of_isProperEdgeColoring_cone`,
  `PaperLib.SimpleGraph.isKRainbowDisconnectionColorable_of_le_of_degree_lt`,
  `PaperLib.SimpleGraph.isKRainbowDisconnectionColorable_succ_of_le_of_subsingleton`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_top`,
`PaperLib.SimpleGraph.Connected.card_add_sub_two_le_ncard_edgeSet_of_le_rainbowDisconnectionNumber`
- `PaperLib.SimpleGraph.rainbowDisconnectionNumber_bot_fin_two`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_pathGraph_three`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_top_fin_two`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_top_fin_three`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_lt_chromaticNumber_lineGraph_top_fin_three`,
  `PaperLib.SimpleGraph.rainbowDisconnectionNumber_top_fin_four`,
  `PaperLib.SimpleGraph.exists_nontrivial_isRainbowSet_separation`,
  `PaperLib.SimpleGraph.exists_nontrivial_isRainbowCut_separation`,
  `PaperLib.SimpleGraph.exists_nontrivial_isRainbowDisconnectionColoring_separation`
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Rainbow Edge Sets -/

section RainbowSet

variable {V W α β : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- A set of unordered vertex pairs `F : Set (Sym2 V)` is *rainbow* in `G` under an edge labeling
`c : G.EdgeLabeling α` if distinct edges of `G` belonging to `F` receive distinct colors. -/
@[expose]
def IsRainbowSet (G : SimpleGraph V) (c : G.EdgeLabeling α) (F : Set (Sym2 V)) : Prop :=
  Set.InjOn (c ·) {e : G.edgeSet | (e : Sym2 V) ∈ F}

/-- Definitional expansion of `PaperLib.SimpleGraph.IsRainbowSet`. -/
lemma isRainbowSet_def (G : SimpleGraph V) (c : G.EdgeLabeling α) (F : Set (Sym2 V)) :
    IsRainbowSet G c F = Set.InjOn (c ·) {e : G.edgeSet | (e : Sym2 V) ∈ F} := rfl

@[grind =]
theorem isRainbowSet_iff {c : G.EdgeLabeling α} {F : Set (Sym2 V)} :
    IsRainbowSet G c F ↔ Set.InjOn (c ·) {e : G.edgeSet | (e : Sym2 V) ∈ F} := Iff.rfl

theorem isRainbowSet_iff_forall {c : G.EdgeLabeling α} {F : Set (Sym2 V)} :
    IsRainbowSet G c F ↔
      ∀ ⦃e₁ e₂ : G.edgeSet⦄, (e₁ : Sym2 V) ∈ F → (e₂ : Sym2 V) ∈ F → c e₁ = c e₂ → e₁ = e₂ :=
  ⟨fun h _ _ h₁ h₂ hc ↦ h h₁ h₂ hc, fun h _ h₁ _ h₂ hc ↦ h h₁ h₂ hc⟩

@[simp]
theorem isRainbowSet_empty (c : G.EdgeLabeling α) : IsRainbowSet G c ∅ :=
  fun _ h₁ ↦ False.elim h₁

@[simp]
theorem isRainbowSet_singleton (c : G.EdgeLabeling α) (e : Sym2 V) : IsRainbowSet G c {e} :=
  fun _ h₁ _ h₂ _ ↦ Subtype.ext (h₁.trans h₂.symm)

@[simp]
theorem isRainbowSet_bot (c : (⊥ : SimpleGraph V).EdgeLabeling α) (F : Set (Sym2 V)) :
    IsRainbowSet (⊥ : SimpleGraph V) c F :=
  fun e₁ _ ↦ False.elim (by simpa using e₁.property)

@[simp]
theorem isRainbowSet_inter_edgeSet (c : G.EdgeLabeling α) (F : Set (Sym2 V)) :
    IsRainbowSet G c (F ∩ G.edgeSet) ↔ IsRainbowSet G c F :=
  ⟨fun h e₁ h₁ e₂ h₂ hc ↦ h ⟨h₁, e₁.property⟩ ⟨h₂, e₂.property⟩ hc, fun h _ h₁ _ h₂ hc ↦ h h₁.1
      h₂.1 hc⟩

/-- Every subset of a rainbow edge set is rainbow. -/
theorem IsRainbowSet.mono {c : G.EdgeLabeling α} {F₁ F₂ : Set (Sym2 V)}
    (h : IsRainbowSet G c F₂) (hsub : F₁ ⊆ F₂) : IsRainbowSet G c F₁ :=
  Set.InjOn.mono (fun _ he ↦ hsub he) h

/-- Under an injective edge labeling, every edge set is rainbow. -/
theorem isRainbowSet_of_injective {c : G.EdgeLabeling α} (hc : Function.Injective (c ·))
    (F : Set (Sym2 V)) : IsRainbowSet G c F :=
  fun _ _ _ _ h ↦ hc h

@[simp]
theorem isRainbowSet_compRight_iff_of_injective (c : G.EdgeLabeling α) {f : α → β}
    (hf : Function.Injective f) (F : Set (Sym2 V)) :
    IsRainbowSet G (c.compRight f) F ↔ IsRainbowSet G c F :=
  ⟨fun h _ h₁ _ h₂ hc ↦ h h₁ h₂ (congrArg f hc), fun h _ h₁ _ h₂ hc ↦ h h₁ h₂ (hf hc)⟩

/-- Post-composing with an injective color map preserves rainbow edge sets. -/
theorem IsRainbowSet.compRight_of_injective {c : G.EdgeLabeling α} {F : Set (Sym2 V)}
    (h : IsRainbowSet G c F) {f : α → β} (hf : Function.Injective f) :
    IsRainbowSet G (c.compRight f) F :=
  (isRainbowSet_compRight_iff_of_injective c hf F).mpr h

/-- Pulling back a rainbow edge set to a subgraph `H ≤ G` preserves rainbow-ness. -/
theorem IsRainbowSet.of_le (hHG : H ≤ G) {c : G.EdgeLabeling α} {F : Set (Sym2 V)}
    (h : IsRainbowSet G c F) : IsRainbowSet H (c.pullback (.ofLE hHG)) F := by
  intro e₁ h₁ e₂ h₂ hc
  exact Subtype.ext (by
    simpa using congrArg Subtype.val (h (by simpa using h₁) (by simpa using h₂) hc))

/-- Graph isomorphisms preserve and reflect rainbow edge sets under pullback. -/
theorem Iso.isRainbowSet_pullback_iff (e : G ≃g G') (c' : G'.EdgeLabeling α) (F : Set (Sym2 V)) :
    IsRainbowSet G (c'.pullback e.toHom) F ↔ IsRainbowSet G' c' (Sym2.map e '' F) := by
  constructor
  · intro h e₁ ⟨x₁, hx₁, hfx₁⟩ e₂ ⟨x₂, hx₂, hfx₂⟩ hc
    have hx₁G : x₁ ∈ G.edgeSet := e.map_mem_edgeSet_iff.mp (hfx₁ ▸ e₁.property)
    have hx₂G : x₂ ∈ G.edgeSet := e.map_mem_edgeSet_iff.mp (hfx₂ ▸ e₂.property)
    have hm₁ : e.toHom.mapEdgeSet ⟨x₁, hx₁G⟩ = e₁ := Subtype.ext hfx₁
    have hm₂ : e.toHom.mapEdgeSet ⟨x₂, hx₂G⟩ = e₂ := Subtype.ext hfx₂
    have hEq := h (x₁ := ⟨x₁, hx₁G⟩) (x₂ := ⟨x₂, hx₂G⟩) hx₁ hx₂ (by
      simpa [EdgeLabeling.pullback_apply, hm₁, hm₂] using hc)
    exact Subtype.ext (hfx₁.symm.trans ((congrArg (Sym2.map e) (congrArg Subtype.val hEq)).trans
      hfx₂))
  · intro h e₁ h₁ e₂ h₂ hc
    have hEq := h ⟨e₁.val, h₁, rfl⟩ ⟨e₂.val, h₂, rfl⟩ hc
    exact Subtype.ext (Sym2.map.injective e.injective (congrArg Subtype.val hEq))

/-- The number of edges of `G` in a rainbow set is at most the cardinality of the color palette. -/
theorem IsRainbowSet.encard_inter_edgeSet_le_card {c : G.EdgeLabeling α} {F : Set (Sym2 V)}
    (h : IsRainbowSet G c F) : (F ∩ G.edgeSet).encard ≤ ENat.card α := by
  let s : Set G.edgeSet := {e : G.edgeSet | (e : Sym2 V) ∈ F}
  have himg : (Subtype.val : G.edgeSet → Sym2 V) '' s = F ∩ G.edgeSet := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, s]
    exact ⟨fun ⟨e, heF, hval⟩ ↦ hval ▸ ⟨heF, e.property⟩, fun ⟨hxF, hxG⟩ ↦ ⟨⟨x, hxG⟩, hxF, rfl⟩⟩
  calc
    (F ∩ G.edgeSet).encard = ((Subtype.val : G.edgeSet → Sym2 V) '' s).encard := by rw [himg]
    _ = s.encard := Subtype.val_injective.encard_image s
    _ = ((c ·) '' s).encard := (Set.InjOn.encard_image h).symm
    _ ≤ ENat.card α := Set.encard_le_card

/-- Any rainbow subset of `G.edgeSet` has `encard` at most `ENat.card α`. -/
theorem IsRainbowSet.encard_le_card {c : G.EdgeLabeling α} {F : Set (Sym2 V)}
    (h : IsRainbowSet G c F) (hsub : F ⊆ G.edgeSet) : F.encard ≤ ENat.card α := by
  simpa [Set.inter_eq_left.mpr hsub] using h.encard_inter_edgeSet_le_card

/-- Under a finite color palette, every rainbow subset of `G.edgeSet` is finite. -/
theorem IsRainbowSet.finite_of_subset [Finite α] {c : G.EdgeLabeling α} {F : Set (Sym2 V)}
    (h : IsRainbowSet G c F) (hsub : F ⊆ G.edgeSet) : F.Finite :=
  Set.encard_lt_top_iff.mp ((h.encard_le_card hsub).trans_lt (ENat.card_lt_top.mpr ‹Finite α›))

/-- Under a finite color palette, any rainbow subset of `G.edgeSet` has `ncard` at most
`Nat.card α`. -/
theorem IsRainbowSet.ncard_le_card [Finite α] {c : G.EdgeLabeling α} {F : Set (Sym2 V)}
    (h : IsRainbowSet G c F) (hsub : F ⊆ G.edgeSet) : F.ncard ≤ Nat.card α := by
  have hle := h.encard_le_card hsub
  rwa [← (h.finite_of_subset hsub).cast_ncard_eq, ENat.card_eq_coe_natCard, Nat.cast_le] at hle

/-- In a proper edge coloring, the set of edges incident to any vertex `u` is rainbow. -/
theorem IsProperEdgeColoring.isRainbowSet_incidenceSet {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) (u : V) : IsRainbowSet G c (G.incidenceSet u) := by
  rw [isProperEdgeColoring_iff_forall_adj] at hc
  rintro ⟨e₁, he₁⟩ h₁ ⟨e₂, he₂⟩ h₂ hcol
  obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp h₁.2
  obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp h₂.2
  obtain rfl : w₁ = w₂ := hc u w₁ w₂ he₁ he₂ hcol
  rfl

end RainbowSet

/-! ### Rainbow Edge Cuts -/

section RainbowCut

variable {V W α β : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- An edge set `F : Set (Sym2 V)` is a *rainbow `u`–`v` cut* of `G` under `c : G.EdgeLabeling α`
if `F ⊆ G.edgeSet`, deleting `F` leaves `u` and `v` unreachable in `G.deleteEdges F`, and `F` is
rainbow under `c`. -/
@[expose]
def IsRainbowCut (G : SimpleGraph V) (c : G.EdgeLabeling α) (u v : V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ ¬ (G.deleteEdges F).Reachable u v ∧ IsRainbowSet G c F

/-- Definitional expansion of `PaperLib.SimpleGraph.IsRainbowCut`. -/
lemma isRainbowCut_def (G : SimpleGraph V) (c : G.EdgeLabeling α) (u v : V) (F : Set (Sym2 V)) :
    IsRainbowCut G c u v F =
      (F ⊆ G.edgeSet ∧ ¬ (G.deleteEdges F).Reachable u v ∧ IsRainbowSet G c F) := rfl

@[grind =]
theorem isRainbowCut_iff {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)} :
    IsRainbowCut G c u v F ↔
      F ⊆ G.edgeSet ∧ ¬ (G.deleteEdges F).Reachable u v ∧ IsRainbowSet G c F := Iff.rfl

theorem IsRainbowCut.subset_edgeSet {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : F ⊆ G.edgeSet := h.1

theorem IsRainbowCut.not_reachable {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : ¬ (G.deleteEdges F).Reachable u v := h.2.1

theorem IsRainbowCut.isRainbowSet {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : IsRainbowSet G c F := h.2.2

/-- Vertices separated by a rainbow cut are distinct. -/
theorem IsRainbowCut.ne {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : u ≠ v :=
  fun heq ↦ h.not_reachable (heq ▸ Reachable.rfl)

/-- Rainbow cuts are symmetric in the separated pair of vertices. -/
theorem IsRainbowCut.symm {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : IsRainbowCut G c v u F :=
  ⟨h.subset_edgeSet, fun hr ↦ h.not_reachable hr.symm, h.isRainbowSet⟩

theorem isRainbowCut_comm {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)} :
    IsRainbowCut G c u v F ↔ IsRainbowCut G c v u F :=
  ⟨IsRainbowCut.symm, IsRainbowCut.symm⟩

@[simp]
theorem isRainbowCut_empty_iff (c : G.EdgeLabeling α) (u v : V) :
    IsRainbowCut G c u v ∅ ↔ ¬ G.Reachable u v := by
  simp [isRainbowCut_iff]

/-- Every rainbow cut has `encard` at most the cardinality of the color palette. -/
theorem IsRainbowCut.encard_le_card {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : F.encard ≤ ENat.card α :=
  h.isRainbowSet.encard_le_card h.subset_edgeSet

/-- Under a finite color palette, every rainbow cut is finite. -/
theorem IsRainbowCut.finite [Finite α] {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : F.Finite :=
  h.isRainbowSet.finite_of_subset h.subset_edgeSet

/-- Under a finite color palette, every rainbow cut has `ncard` at most `Nat.card α`. -/
theorem IsRainbowCut.ncard_le_card [Finite α] {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : F.ncard ≤ Nat.card α :=
  h.isRainbowSet.ncard_le_card h.subset_edgeSet

/-- A rainbow `u`–`v` cut of size strictly less than `k` witnesses `¬ G.IsEdgeReachable k u v`. -/
theorem IsRainbowCut.not_isEdgeReachable {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    {k : ℕ∞} (h : IsRainbowCut G c u v F) (hk : F.encard < k) : ¬ G.IsEdgeReachable k u v :=
  fun hr ↦ h.not_reachable (hr hk)

/-- Local edge connectivity between `u` and `v` is at most the size of any rainbow `u`–`v` cut. -/
theorem IsRainbowCut.edgeReachability_le {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : G.edgeReachability u v ≤ F.encard := by
  by_contra hlt
  exact h.not_reachable (isEdgeReachable_iff_le_edgeReachability.mpr le_rfl (not_le.mp hlt))

/-- Existence of a rainbow `u`–`v` cut under `c : G.EdgeLabeling α` bounds local edge connectivity
by `ENat.card α`. -/
theorem IsRainbowCut.edgeReachability_le_card {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) : G.edgeReachability u v ≤ ENat.card α :=
  h.edgeReachability_le.trans h.encard_le_card

@[simp]
theorem isRainbowCut_compRight_iff_of_injective (c : G.EdgeLabeling α) {f : α → β}
    (hf : Function.Injective f) (u v : V) (F : Set (Sym2 V)) :
    IsRainbowCut G (c.compRight f) u v F ↔ IsRainbowCut G c u v F := by
  simp only [isRainbowCut_iff, isRainbowSet_compRight_iff_of_injective c hf F]

/-- Restricting a rainbow `u`–`v` cut of `G` to a subgraph `H ≤ G` yields a rainbow `u`–`v` cut
of `H`. -/
theorem IsRainbowCut.of_le (hHG : H ≤ G) {c : G.EdgeLabeling α} {u v : V} {F : Set (Sym2 V)}
    (h : IsRainbowCut G c u v F) :
    IsRainbowCut H (c.pullback (.ofLE hHG)) u v (F ∩ H.edgeSet) := by
  refine ⟨Set.inter_subset_right, fun hr ↦ h.not_reachable (hr.mono fun a b hab ↦ ?_),
    (h.isRainbowSet.mono Set.inter_subset_left).of_le hHG⟩
  rw [deleteEdges_adj] at hab ⊢
  exact ⟨hHG hab.1, fun hF ↦ hab.2 ⟨hF, hab.1⟩⟩

/-- Graph isomorphisms preserve and reflect rainbow cuts under pullback. -/
theorem Iso.isRainbowCut_pullback_iff (e : G ≃g G') (c' : G'.EdgeLabeling α) (u v : V)
    (F : Set (Sym2 V)) :
    IsRainbowCut G (c'.pullback e.toHom) u v F ↔
      IsRainbowCut G' c' (e u) (e v) (Sym2.map e '' F) := by
  have hdel : (G.deleteEdges F).Reachable u v ↔
      (G'.deleteEdges (Sym2.map e '' F)).Reachable (e u) (e v) := by
    let isoDel : G.deleteEdges F ≃g G'.deleteEdges (Sym2.map e '' F) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          simp only [deleteEdges_adj]
          exact and_congr e.map_adj_iff (not_congr
            ⟨fun ⟨x, hxF, hxEq⟩ ↦
              have hEq : x = s(a, b) := Sym2.map.injective e.injective hxEq
              hEq ▸ hxF,
              fun hmem ↦ ⟨s(a, b), hmem, rfl⟩⟩) }
    exact isoDel.reachable_iff.symm
  have hsub : F ⊆ G.edgeSet ↔ Sym2.map e '' F ⊆ G'.edgeSet :=
    ⟨fun h _ ⟨x, hxF, hEq⟩ ↦ hEq ▸ e.map_mem_edgeSet_iff.mpr (h hxF),
      fun h x hxF ↦ e.map_mem_edgeSet_iff.mp (h ⟨x, hxF, rfl⟩)⟩
  rw [isRainbowCut_iff, isRainbowCut_iff, hsub, hdel, Iso.isRainbowSet_pullback_iff e c' F]

/-- If the edges incident to `u` form a rainbow set and `u ≠ v`, then `G.incidenceSet u` is a
rainbow `u`–`v` cut. -/
theorem isRainbowCut_incidenceSet_of_isRainbowSet {c : G.EdgeLabeling α} {u v : V} (hne : u ≠ v)
    (h : IsRainbowSet G c (G.incidenceSet u)) : IsRainbowCut G c u v (G.incidenceSet u) := by
  refine ⟨G.incidenceSet_subset u, fun ⟨p⟩ ↦ ?_, h⟩
  cases p with
  | nil => exact hne rfl
  | @cons _ w _ hadj _ =>
    rw [deleteEdges_adj] at hadj
    exact hadj.2 (G.mk'_mem_incidenceSet_left_iff.mpr hadj.1)

/-- In a proper edge coloring, `G.incidenceSet u` is a rainbow `u`–`v` cut for every `u ≠ v`. -/
theorem IsProperEdgeColoring.isRainbowCut_incidenceSet {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) {u v : V} (hne : u ≠ v) :
    IsRainbowCut G c u v (G.incidenceSet u) :=
  isRainbowCut_incidenceSet_of_isRainbowSet hne
    (IsProperEdgeColoring.isRainbowSet_incidenceSet hc u)

/-- In an acyclic graph, every pair of distinct vertices admits a rainbow cut of size at most `1`
under any edge labeling. -/
theorem IsAcyclic.exists_isRainbowCut (hG : G.IsAcyclic) (c : G.EdgeLabeling α) {u v : V}
    (hne : u ≠ v) : ∃ F : Set (Sym2 V), IsRainbowCut G c u v F ∧ F.encard ≤ 1 := by
  by_cases hreach : G.Reachable u v
  · obtain ⟨p, hp⟩ := hreach.exists_isPath
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ huw p' =>
      refine ⟨{s(u, w)}, ⟨Set.singleton_subset_iff.mpr huw, ?_, isRainbowSet_singleton c _⟩,
        by simp⟩
      intro hreach'
      obtain ⟨q, hq⟩ := hreach'.exists_isPath
      have heq : (⟨q.map (Hom.ofLE (deleteEdges_le {s(u, w)})), hq.map Function.injective_id⟩ :
            G.Path u v) = ⟨Walk.cons huw p', hp⟩ :=
        (hG.subsingleton_path u v).elim _ _
      have hmem : s(u, w) ∈ (q.map (Hom.ofLE (deleteEdges_le {s(u, w)}))).edges := by
        rw [congrArg (fun x : G.Path u v ↦ x.val.edges) heq]; simp
      obtain ⟨e, heq_mem, he_map⟩ := List.mem_map.mp (Walk.edges_map _ _ ▸ hmem)
      have he_edge := q.edges_subset_edgeSet heq_mem
      have he_eq : e = s(u, w) := by simpa using he_map
      rw [he_eq, mem_edgeSet, deleteEdges_adj] at he_edge
      exact he_edge.2 (Set.mem_singleton _)
  · exact ⟨∅, (isRainbowCut_empty_iff c u v).mpr hreach, by simp⟩

end RainbowCut

/-! ### Rainbow Disconnection Colorings -/

section RainbowDisconnectionColoring

variable {V W α β : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- An edge labeling `c : G.EdgeLabeling α` is a *rainbow disconnection coloring* of `G` if every
pair of distinct vertices `u ≠ v` admits a rainbow `u`–`v` cut in `G`. -/
@[expose]
def IsRainbowDisconnectionColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ F : Set (Sym2 V), IsRainbowCut G c u v F

/-- Definitional expansion of `PaperLib.SimpleGraph.IsRainbowDisconnectionColoring`. -/
lemma isRainbowDisconnectionColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    IsRainbowDisconnectionColoring G c =
      (∀ ⦃u v : V⦄, u ≠ v → ∃ F : Set (Sym2 V), IsRainbowCut G c u v F) := rfl

@[grind =]
theorem isRainbowDisconnectionColoring_iff {c : G.EdgeLabeling α} :
    IsRainbowDisconnectionColoring G c ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ F : Set (Sym2 V), IsRainbowCut G c u v F := Iff.rfl

/-- Under a finite color palette, a rainbow disconnection coloring is equivalently one in which
every pair of distinct vertices is separated by a finite (`Finset`) rainbow cut. -/
theorem isRainbowDisconnectionColoring_iff_finset [Finite α] {c : G.EdgeLabeling α} :
    IsRainbowDisconnectionColoring G c ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ F : Finset (Sym2 V), IsRainbowCut G c u v (F : Set (Sym2 V)) :=
  ⟨fun hc _ _ huv ↦ let ⟨F, hF⟩ := hc huv; ⟨hF.finite.toFinset, by simpa using hF⟩,
    fun hc _ _ huv ↦ let ⟨F, hF⟩ := hc huv; ⟨(F : Set (Sym2 V)), hF⟩⟩

/-- On a graph with finitely many edges, every rainbow cut is finite. -/
theorem isRainbowDisconnectionColoring_iff_finset_of_finite [Finite G.edgeSet]
    {c : G.EdgeLabeling α} :
    IsRainbowDisconnectionColoring G c ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ F : Finset (Sym2 V), IsRainbowCut G c u v (F : Set (Sym2 V)) :=
  ⟨fun hc _ _ huv ↦ let ⟨F, hF⟩ := hc huv
    ⟨(Set.Finite.subset (Set.toFinite G.edgeSet) hF.subset_edgeSet).toFinset, by simpa using hF⟩,
    fun hc _ _ huv ↦ let ⟨F, hF⟩ := hc huv; ⟨(F : Set (Sym2 V)), hF⟩⟩

/-- Every edge labeling on a subsingleton vertex type is vacuously a rainbow disconnection
coloring. -/
theorem IsRainbowDisconnectionColoring.of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (c : G.EdgeLabeling α) : IsRainbowDisconnectionColoring G c :=
  fun u v huv ↦ (huv (Subsingleton.elim u v)).elim

@[simp]
theorem isRainbowDisconnectionColoring_bot (c : (⊥ : SimpleGraph V).EdgeLabeling α) :
    IsRainbowDisconnectionColoring (⊥ : SimpleGraph V) c := by
  intro u v huv
  refine ⟨∅, (isRainbowCut_empty_iff c u v).mpr fun ⟨p⟩ ↦ ?_⟩
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => exact hadj

@[simp]
theorem isRainbowDisconnectionColoring_compRight_iff_of_injective (c : G.EdgeLabeling α)
    {f : α → β} (hf : Function.Injective f) :
    IsRainbowDisconnectionColoring G (c.compRight f) ↔ IsRainbowDisconnectionColoring G c := by
  simp only [isRainbowDisconnectionColoring_iff, isRainbowCut_compRight_iff_of_injective c hf]

/-- Post-composing with an injective color map preserves rainbow disconnection colorings. -/
theorem IsRainbowDisconnectionColoring.compRight_of_injective {c : G.EdgeLabeling α}
    (hc : IsRainbowDisconnectionColoring G c) {f : α → β} (hf : Function.Injective f) :
    IsRainbowDisconnectionColoring G (c.compRight f) :=
  (isRainbowDisconnectionColoring_compRight_iff_of_injective c hf).mpr hc

/-- Restricting a rainbow disconnection coloring of `G` to a subgraph `H ≤ G` yields one of `H`. -/
theorem IsRainbowDisconnectionColoring.of_le (hHG : H ≤ G) {c : G.EdgeLabeling α}
    (hc : IsRainbowDisconnectionColoring G c) :
    IsRainbowDisconnectionColoring H (c.pullback (.ofLE hHG)) :=
  fun _ _ huv ↦ let ⟨F, hF⟩ := hc huv; ⟨F ∩ H.edgeSet, hF.of_le hHG⟩

/-- Graph isomorphisms preserve and reflect rainbow disconnection colorings under pullback. -/
theorem Iso.isRainbowDisconnectionColoring_pullback_iff (e : G ≃g G') (c' : G'.EdgeLabeling α) :
    IsRainbowDisconnectionColoring G (c'.pullback e.toHom) ↔
      IsRainbowDisconnectionColoring G' c' := by
  constructor
  · intro hc u' v' huv'
    obtain ⟨F, hF⟩ := hc (fun heq ↦ huv' (e.symm.injective heq))
    exact ⟨Sym2.map e '' F, by
      simpa [e.apply_symm_apply] using
        (Iso.isRainbowCut_pullback_iff e c' (e.symm u') (e.symm v') F).mp hF⟩
  · intro hc' u v huv
    obtain ⟨F', hF'⟩ := hc' (e.injective.ne huv)
    let F : Set (Sym2 V) := Sym2.map e.symm '' F'
    have hmap : Sym2.map e '' F = F' := by
      ext x
      simp only [F, Set.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, hEq⟩, hEq'⟩ ↦ by simpa [Sym2.map_map, ← hEq, ← hEq'] using hy,
        fun hx ↦ ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩⟩
    exact ⟨F, (Iso.isRainbowCut_pullback_iff e c' u v F).mpr (hmap ▸ hF')⟩

/-- If every vertex other than `u₀` has a rainbow incidence set under `c`, then `c` is a rainbow
disconnection coloring of `G`. -/
theorem isRainbowDisconnectionColoring_of_forall_ne_isRainbowSet_incidenceSet
    {c : G.EdgeLabeling α} (u₀ : V) (h : ∀ x ≠ u₀, IsRainbowSet G c (G.incidenceSet x)) :
    IsRainbowDisconnectionColoring G c := by
  intro u v huv
  by_cases hu : u = u₀
  · exact ⟨G.incidenceSet v,
      (isRainbowCut_incidenceSet_of_isRainbowSet huv.symm
        (h v (fun hvu ↦ huv (hu.trans hvu.symm)))).symm⟩
  · exact ⟨G.incidenceSet u, isRainbowCut_incidenceSet_of_isRainbowSet huv (h u hu)⟩

/-- Every proper edge coloring is a rainbow disconnection coloring. -/
theorem IsProperEdgeColoring.isRainbowDisconnectionColoring {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) : IsRainbowDisconnectionColoring G c :=
  fun u _ huv ↦ ⟨G.incidenceSet u, IsProperEdgeColoring.isRainbowCut_incidenceSet hc huv⟩

/-- Every injective edge labeling is a rainbow disconnection coloring. -/
theorem isRainbowDisconnectionColoring_of_injective {c : G.EdgeLabeling α}
    (hc : Function.Injective (c ·)) : IsRainbowDisconnectionColoring G c :=
  fun u _ huv ↦ ⟨G.incidenceSet u,
    isRainbowCut_incidenceSet_of_isRainbowSet huv (isRainbowSet_of_injective hc _)⟩

/-- Every edge labeling of an acyclic graph is a rainbow disconnection coloring. -/
theorem IsAcyclic.isRainbowDisconnectionColoring (hG : G.IsAcyclic) (c : G.EdgeLabeling α) :
    IsRainbowDisconnectionColoring G c :=
  fun _ _ huv ↦ let ⟨F, hF, _⟩ := IsAcyclic.exists_isRainbowCut hG c huv; ⟨F, hF⟩

end RainbowDisconnectionColoring

/-! ### `k`-Rainbow-Disconnection Colorability and Rainbow Disconnection Number -/

section RainbowDisconnectionNumber

variable {V W : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- A simple graph `G` is *`k`-rainbow-disconnection-colorable* if it admits a rainbow
disconnection coloring using palette `Fin k`. -/
@[expose]
def IsKRainbowDisconnectionColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), IsRainbowDisconnectionColoring G c

/-- Definitional expansion of `PaperLib.SimpleGraph.IsKRainbowDisconnectionColorable`. -/
lemma isKRainbowDisconnectionColorable_def (G : SimpleGraph V) (k : ℕ) :
    IsKRainbowDisconnectionColorable G k =
      (∃ c : G.EdgeLabeling (Fin k), IsRainbowDisconnectionColoring G c) := rfl

@[grind =]
theorem isKRainbowDisconnectionColorable_iff {k : ℕ} :
    IsKRainbowDisconnectionColorable G k ↔
      ∃ c : G.EdgeLabeling (Fin k), IsRainbowDisconnectionColoring G c := Iff.rfl

/-- Increasing the color budget preserves `k`-rainbow-disconnection-colorability. -/
theorem IsKRainbowDisconnectionColorable.mono {k l : ℕ} (hkl : k ≤ l)
    (h : IsKRainbowDisconnectionColorable G k) : IsKRainbowDisconnectionColorable G l :=
  let ⟨c, hc⟩ := h
  ⟨c.compRight (Fin.castLE hkl), hc.compRight_of_injective (Fin.castLE_injective hkl)⟩

/-- Any graph admitting a rainbow disconnection coloring with a finite palette `α` is
`Fintype.card α`-rainbow-disconnection-colorable. -/
theorem IsRainbowDisconnectionColoring.isKRainbowDisconnectionColorable {α : Type*} [Fintype α]
    {c : G.EdgeLabeling α} (hc : IsRainbowDisconnectionColoring G c) :
    IsKRainbowDisconnectionColorable G (Fintype.card α) :=
  ⟨c.compRight (Fintype.equivFin α), hc.compRight_of_injective (Fintype.equivFin α).injective⟩

/-- Taking a subgraph preserves `k`-rainbow-disconnection-colorability. -/
theorem IsKRainbowDisconnectionColorable.of_le (hHG : H ≤ G) {k : ℕ}
    (h : IsKRainbowDisconnectionColorable G k) : IsKRainbowDisconnectionColorable H k :=
  let ⟨c, hc⟩ := h; ⟨c.pullback (.ofLE hHG), hc.of_le hHG⟩

/-- Graph isomorphisms preserve `k`-rainbow-disconnection-colorability. -/
theorem Iso.isKRainbowDisconnectionColorable_iff (e : G ≃g G') {k : ℕ} :
    IsKRainbowDisconnectionColorable G k ↔ IsKRainbowDisconnectionColorable G' k :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.pullback e.symm.toHom,
      (Iso.isRainbowDisconnectionColoring_pullback_iff e.symm c).mpr hc⟩,
    fun ⟨c', hc'⟩ ↦ ⟨c'.pullback e.toHom,
      (Iso.isRainbowDisconnectionColoring_pullback_iff e c').mpr hc'⟩⟩

@[simp]
theorem isKRainbowDisconnectionColorable_zero_iff :
    IsKRainbowDisconnectionColorable G 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨c, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun e ↦ False.elim (by simpa using e.property),
    isRainbowDisconnectionColoring_bot _⟩⟩
  ext u v
  simp only [bot_adj, iff_false]
  exact fun h ↦ Fin.elim0 (c ⟨s(u, v), h⟩)

@[simp]
theorem isKRainbowDisconnectionColorable_one_iff :
    IsKRainbowDisconnectionColorable G 1 ↔ G.IsAcyclic := by
  refine ⟨fun ⟨c, hc⟩ ↦ isAcyclic_iff_pairwise_not_isEdgeReachable_two.mpr fun u v huv ↦ ?_,
    fun hG ↦ ⟨fun _ ↦ 0, IsAcyclic.isRainbowDisconnectionColoring hG _⟩⟩
  obtain ⟨F, hF⟩ := hc huv
  have hle : F.encard ≤ 1 := by simpa using hF.encard_le_card
  exact hF.not_isEdgeReachable (hle.trans_lt (by norm_cast))

/-- Every graph with finitely many edges is `G.edgeSet.ncard`-rainbow-disconnection-colorable. -/
theorem isKRainbowDisconnectionColorable_ncard_edgeSet [Finite G.edgeSet] :
    IsKRainbowDisconnectionColorable G G.edgeSet.ncard := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hc : IsRainbowDisconnectionColoring G (id : G.EdgeLabeling G.edgeSet) :=
    isRainbowDisconnectionColoring_of_injective Function.injective_id
  exact Set.fintypeCard_eq_ncard G.edgeSet ▸ hc.isKRainbowDisconnectionColorable

/-- The *rainbow disconnection number* $\mathrm{rd}(G) \in \mathbb{N} \cup \{\infty\}$ of `G`,
defined as the infimum of all `k : ℕ` for which `G` is `k`-rainbow-disconnection-colorable. -/
noncomputable def rainbowDisconnectionNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (IsKRainbowDisconnectionColorable G), (n : ℕ∞)

/-- Definitional expansion of `PaperLib.SimpleGraph.rainbowDisconnectionNumber`. -/
lemma rainbowDisconnectionNumber_def (G : SimpleGraph V) :
    rainbowDisconnectionNumber G =
      ⨅ n ∈ Set.ofPred (IsKRainbowDisconnectionColorable G), (n : ℕ∞) := by rfl

/-- Characterization of `G.rainbowDisconnectionNumber` as `sInf` when finitely colorable. -/
theorem IsKRainbowDisconnectionColorable.rainbowDisconnectionNumber_eq_sInf {k : ℕ}
    (hk : IsKRainbowDisconnectionColorable G k) :
    rainbowDisconnectionNumber G = sInf {n : ℕ | IsKRainbowDisconnectionColorable G n} := by
  rw [ENat.natCast_sInf ⟨k, hk⟩, rainbowDisconnectionNumber]

/-- A `k`-rainbow-disconnection-colorable graph satisfies `G.rainbowDisconnectionNumber ≤ k`. -/
theorem IsKRainbowDisconnectionColorable.rainbowDisconnectionNumber_le {k : ℕ}
    (hk : IsKRainbowDisconnectionColorable G k) : rainbowDisconnectionNumber G ≤ k := by
  rw [hk.rainbowDisconnectionNumber_eq_sInf]
  exact Nat.cast_le.mpr (Nat.sInf_le hk)

theorem rainbowDisconnectionNumber_ne_top_iff_exists :
    rainbowDisconnectionNumber G ≠ ⊤ ↔ ∃ k : ℕ, IsKRainbowDisconnectionColorable G k := by
  simp [rainbowDisconnectionNumber]

theorem le_rainbowDisconnectionNumber_iff {k : ℕ} :
    (k : ℕ∞) ≤ rainbowDisconnectionNumber G ↔
      ∀ m : ℕ, IsKRainbowDisconnectionColorable G m → k ≤ m := by
  simp [rainbowDisconnectionNumber]

/-- Upper-bound threshold characterization: `G.rainbowDisconnectionNumber ≤ k` iff
`G.IsKRainbowDisconnectionColorable k`. -/
theorem rainbowDisconnectionNumber_le_iff_isKRainbowDisconnectionColorable {k : ℕ} :
    rainbowDisconnectionNumber G ≤ k ↔ IsKRainbowDisconnectionColorable G k := by
  refine ⟨fun h ↦ ?_, IsKRainbowDisconnectionColorable.rainbowDisconnectionNumber_le⟩
  obtain ⟨m, hm⟩ := rainbowDisconnectionNumber_ne_top_iff_exists.mp
    (h.trans_lt (ENat.natCast_lt_top k)).ne
  rw [hm.rainbowDisconnectionNumber_eq_sInf, Nat.cast_le] at h
  exact (Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | IsKRainbowDisconnectionColorable G n}.Nonempty)).mono h

/-- `G.rainbowDisconnectionNumber = k + 1` iff `G` is `(k + 1)`- and not
`k`-rainbow-disconnection-colorable. -/
theorem rainbowDisconnectionNumber_eq_add_one_iff {k : ℕ} :
    rainbowDisconnectionNumber G = k + 1 ↔
      IsKRainbowDisconnectionColorable G (k + 1) ∧ ¬ IsKRainbowDisconnectionColorable G k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    rainbowDisconnectionNumber_le_iff_isKRainbowDisconnectionColorable, ← Nat.cast_add_one,
    rainbowDisconnectionNumber_le_iff_isKRainbowDisconnectionColorable]

/-- Any `k`-rainbow-disconnection-colorable graph admits an optimal coloring using
`G.rainbowDisconnectionNumber.toNat` colors. -/
theorem IsKRainbowDisconnectionColorable.isKRainbowDisconnectionColorable_toNat {k : ℕ}
    (hk : IsKRainbowDisconnectionColorable G k) :
    IsKRainbowDisconnectionColorable G (rainbowDisconnectionNumber G).toNat := by
  have hmem := Nat.sInf_mem (⟨k, hk⟩ : {n : ℕ | IsKRainbowDisconnectionColorable G n}.Nonempty)
  rwa [hk.rainbowDisconnectionNumber_eq_sInf, ENat.toNat_natCast]

/-- Whenever `G.rainbowDisconnectionNumber ≠ ⊤`, `G` is
`G.rainbowDisconnectionNumber.toNat`-rainbow-disconnection-colorable. -/
theorem isKRainbowDisconnectionColorable_toNat_of_ne_top
    (h : rainbowDisconnectionNumber G ≠ ⊤) :
    IsKRainbowDisconnectionColorable G (rainbowDisconnectionNumber G).toNat :=
  let ⟨_, hk⟩ := rainbowDisconnectionNumber_ne_top_iff_exists.mp h
  hk.isKRainbowDisconnectionColorable_toNat

@[simp]
theorem rainbowDisconnectionNumber_eq_zero_iff :
    rainbowDisconnectionNumber G = 0 ↔ G = ⊥ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero,
    rainbowDisconnectionNumber_le_iff_isKRainbowDisconnectionColorable,
    isKRainbowDisconnectionColorable_zero_iff]

@[simp]
theorem rainbowDisconnectionNumber_bot : rainbowDisconnectionNumber (⊥ : SimpleGraph V) = 0 :=
  rainbowDisconnectionNumber_eq_zero_iff.mpr rfl

@[simp]
theorem rainbowDisconnectionNumber_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    rainbowDisconnectionNumber G = 0 := by
  rw [rainbowDisconnectionNumber_eq_zero_iff]
  ext u v
  simp only [bot_adj, iff_false]
  exact fun h ↦ G.ne_of_adj h (Subsingleton.elim u v)

theorem one_le_rainbowDisconnectionNumber_iff :
    1 ≤ rainbowDisconnectionNumber G ↔ G ≠ ⊥ := by
  rw [Order.one_le_iff_pos, pos_iff_ne_zero, ne_eq, rainbowDisconnectionNumber_eq_zero_iff]

/-- Every connected graph on a nontrivial vertex type has rainbow disconnection number `≥ 1`. -/
theorem Connected.one_le_rainbowDisconnectionNumber [Nontrivial V] (hG : G.Connected) :
    1 ≤ rainbowDisconnectionNumber G := by
  rw [one_le_rainbowDisconnectionNumber_iff]
  rintro rfl
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG.preconnected u v
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => exact hadj

theorem rainbowDisconnectionNumber_le_one_iff :
    rainbowDisconnectionNumber G ≤ 1 ↔ G.IsAcyclic := by
  rw [← Nat.cast_one, rainbowDisconnectionNumber_le_iff_isKRainbowDisconnectionColorable,
    isKRainbowDisconnectionColorable_one_iff]

/-- On a graph with finitely many edges, `G.rainbowDisconnectionNumber ≤ G.edgeSet.ncard`. -/
theorem rainbowDisconnectionNumber_le_ncard_edgeSet [Finite G.edgeSet] :
    rainbowDisconnectionNumber G ≤ G.edgeSet.ncard :=
  isKRainbowDisconnectionColorable_ncard_edgeSet.rainbowDisconnectionNumber_le

/-- Every graph with finitely many edges has finite rainbow disconnection number. -/
theorem rainbowDisconnectionNumber_ne_top [Finite G.edgeSet] :
    rainbowDisconnectionNumber G ≠ ⊤ :=
  (rainbowDisconnectionNumber_le_ncard_edgeSet.trans_lt (ENat.natCast_lt_top _)).ne

/-- Rainbow disconnection number is monotone in the graph (`H ≤ G → rd(H) ≤ rd(G)`). -/
@[gcongr]
theorem rainbowDisconnectionNumber_mono (hHG : H ≤ G) :
    rainbowDisconnectionNumber H ≤ rainbowDisconnectionNumber G := by
  rw [rainbowDisconnectionNumber_def, rainbowDisconnectionNumber_def]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  exact fun _ hk ↦ (hk.of_le hHG).rainbowDisconnectionNumber_le

/-- Graph isomorphisms preserve the rainbow disconnection number. -/
theorem Iso.rainbowDisconnectionNumber_eq (e : G ≃g G') :
    rainbowDisconnectionNumber G = rainbowDisconnectionNumber G' := by
  refine le_antisymm ?_ ?_ <;>
  · rw [rainbowDisconnectionNumber_def, rainbowDisconnectionNumber_def]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro _ hk
    first
    | exact ((Iso.isKRainbowDisconnectionColorable_iff e).mpr hk).rainbowDisconnectionNumber_le
    | exact ((Iso.isKRainbowDisconnectionColorable_iff e).mp hk).rainbowDisconnectionNumber_le

end RainbowDisconnectionNumber

/-! ### Connectivity, Chromatic-Index, Mader, and Tree Characterizations -/

section BoundsAndTrees

variable {V α : Type*} {G : SimpleGraph V}

/-- Every rainbow disconnection coloring with palette `α` bounds `λ⁺(G)` by `ENat.card α`. -/
theorem IsRainbowDisconnectionColoring.upperEdgeConnectivity_le {c : G.EdgeLabeling α}
    (hc : IsRainbowDisconnectionColoring G c) :
    G.upperEdgeConnectivity ≤ ENat.card α := by
  rw [upperEdgeConnectivity_def]
  refine iSup₂_le fun u v ↦ iSup_le fun huv ↦ ?_
  exact (hc huv).choose_spec.edgeReachability_le_card

/-- Upper edge connectivity bounds rainbow disconnection number from below (`λ⁺(G) ≤ rd(G)`). -/
theorem upperEdgeConnectivity_le_rainbowDisconnectionNumber (G : SimpleGraph V) :
    G.upperEdgeConnectivity ≤ rainbowDisconnectionNumber G := by
  rw [rainbowDisconnectionNumber_def]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  rintro k ⟨c, hc⟩
  simpa [ENat.card_eq_coe_fintype_card] using hc.upperEdgeConnectivity_le

/-- On a nontrivial vertex type, global edge connectivity is at most `rd(G)` (`λ(G) ≤ rd(G)`). -/
theorem edgeConnectivity_le_rainbowDisconnectionNumber [Nontrivial V] (G : SimpleGraph V) :
    G.edgeConnectivity ≤ rainbowDisconnectionNumber G :=
  (edgeConnectivity_le_upperEdgeConnectivity G).trans
    (upperEdgeConnectivity_le_rainbowDisconnectionNumber G)

/-- A proper `k`-edge-coloring (`G.lineGraph.Colorable k`) witnesses
`k`-rainbow-disconnection-colorability. -/
theorem isKRainbowDisconnectionColorable_of_colorable_lineGraph {k : ℕ}
    (hc : G.lineGraph.Colorable k) : IsKRainbowDisconnectionColorable G k :=
  let ⟨c, hc'⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hc
  ⟨c, IsProperEdgeColoring.isRainbowDisconnectionColoring hc'⟩

/-- The rainbow disconnection number is at most the chromatic index (`rd(G) ≤ χ'(G)`). -/
theorem rainbowDisconnectionNumber_le_chromaticNumber_lineGraph (G : SimpleGraph V) :
    rainbowDisconnectionNumber G ≤ G.lineGraph.chromaticNumber := by
  rw [chromaticNumber_eq_biInf]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  exact fun _ hk ↦
    (isKRainbowDisconnectionColorable_of_colorable_lineGraph hk).rainbowDisconnectionNumber_le

/-- For any finite simple graph, `rd(G) ≤ Δ(G) + 1`. -/
theorem rainbowDisconnectionNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : rainbowDisconnectionNumber G ≤ G.maxDegree + 1 :=
  (rainbowDisconnectionNumber_le_chromaticNumber_lineGraph G).trans
    G.chromaticNumber_lineGraph_le_maxDegree_add_one

/-- Full chain of fundamental bounds on the rainbow disconnection number of a finite simple graph
on a nontrivial vertex type: `λ(G) ≤ λ⁺(G) ≤ rd(G) ≤ χ'(G) ≤ Δ(G) + 1`. -/
theorem rainbowDisconnectionNumber_bounds [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeConnectivity ≤ G.upperEdgeConnectivity ∧
      G.upperEdgeConnectivity ≤ rainbowDisconnectionNumber G ∧
      rainbowDisconnectionNumber G ≤ G.lineGraph.chromaticNumber ∧
      G.lineGraph.chromaticNumber ≤ G.maxDegree + 1 :=
  ⟨edgeConnectivity_le_upperEdgeConnectivity G,
    upperEdgeConnectivity_le_rainbowDisconnectionNumber G,
    rainbowDisconnectionNumber_le_chromaticNumber_lineGraph G,
    G.chromaticNumber_lineGraph_le_maxDegree_add_one⟩

/-- Mader edge-count bound for rainbow disconnection number: if a finite simple graph `G` on
`n ≥ k + 1` vertices satisfies `rd(G) ≤ k`, then `2 * #G.edgeFinset ≤ (k + 1) * (n - 1)`. -/
theorem two_mul_card_edgeFinset_le_of_rainbowDisconnectionNumber_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : k + 1 ≤ Fintype.card V) (hk : rainbowDisconnectionNumber G ≤ k) :
    2 * #G.edgeFinset ≤ (k + 1) * (Fintype.card V - 1) := by
  by_cases hn2 : k + 2 ≤ Fintype.card V
  · by_contra hlt
    have hge := le_upperEdgeConnectivity_of_mul_lt_two_mul_card_edgeFinset G hn2 (not_le.mp hlt)
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) :=
      hge.trans ((upperEdgeConnectivity_le_rainbowDisconnectionNumber G).trans hk)
    rw [Nat.cast_le] at hle; omega
  · have hkeq : k + 1 = Fintype.card V := by omega
    rw [← G.sum_degrees_eq_twice_card_edges, hkeq]
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
      _ = Fintype.card V * (Fintype.card V - 1) := by simp

/-- Edge-count upper bound in terms of `Set.ncard`: if `n ≥ k + 1` and `rd(G) ≤ k`, then
`G.edgeSet.ncard ≤ (k + 1) * (n - 1) / 2`. -/
theorem ncard_edgeSet_le_of_rainbowDisconnectionNumber_le [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hn : k + 1 ≤ Fintype.card V) (hk : rainbowDisconnectionNumber G ≤ k) :
    G.edgeSet.ncard ≤ (k + 1) * (Fintype.card V - 1) / 2 := by
  classical
  have h2 := two_mul_card_edgeFinset_le_of_rainbowDisconnectionNumber_le G hn hk
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]; omega

/-- A simple graph is a tree iff it is connected and has rainbow disconnection number `≤ 1`. -/
theorem isTree_iff_connected_and_rainbowDisconnectionNumber_le_one :
    G.IsTree ↔ G.Connected ∧ rainbowDisconnectionNumber G ≤ 1 := by
  rw [isTree_iff, rainbowDisconnectionNumber_le_one_iff]

/-- A connected graph on a nontrivial vertex type has `rd(G) = 1` iff it is a tree. -/
theorem Connected.rainbowDisconnectionNumber_eq_one_iff [Nontrivial V] (hG : G.Connected) :
    rainbowDisconnectionNumber G = 1 ↔ G.IsTree := by
  rw [le_antisymm_iff, and_iff_left (Connected.one_le_rainbowDisconnectionNumber hG),
    rainbowDisconnectionNumber_le_one_iff, isTree_iff, and_iff_right hG]

end BoundsAndTrees

/-! ### Extension Lemmas, Connected Minimum Size, and Complete Graphs -/

section ExtensionsAndComplete

variable {V α : Type*} {G H : SimpleGraph V}

/-- Extending a `k`-rainbow-disconnection coloring of a subgraph `H ≤ G` by assigning pairwise
distinct fresh colors to finitely many additional edges in `G \ H` increases the palette size by
at most `(G.edgeSet \ H.edgeSet).ncard`. -/
theorem IsKRainbowDisconnectionColorable.of_le_add_ncard_sdiff (hHG : H ≤ G) {k : ℕ}
    (hfin : (G.edgeSet \ H.edgeSet).Finite) (hk : IsKRainbowDisconnectionColorable H k) :
    IsKRainbowDisconnectionColorable G (k + (G.edgeSet \ H.edgeSet).ncard) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hk
  let D : Set (Sym2 V) := G.edgeSet \ H.edgeSet
  have : Fintype D := hfin.fintype
  let eD : D ≃ Fin D.ncard :=
    (Fintype.equivFin D).trans (finCongr (Set.fintypeCard_eq_ncard D))
  let cSum : G.EdgeLabeling (Fin k ⊕ Fin D.ncard) := fun e ↦
    if hH : e.val ∈ H.edgeSet then Sum.inl (c₀ ⟨e.val, hH⟩) else Sum.inr
        (eD ⟨e.val, e.property, hH⟩)
  have hcSum : IsRainbowDisconnectionColoring G cSum := by
    intro u v huv
    obtain ⟨F₀, hF₀⟩ := hc₀ huv
    refine ⟨F₀ ∪ D, Set.union_subset (hF₀.subset_edgeSet.trans (edgeSet_mono hHG))
      Set.sdiff_subset, fun hr ↦ hF₀.not_reachable (hr.mono fun a b hab ↦ ?_), ?_⟩
    · rw [deleteEdges_adj] at hab ⊢
      have hH_adj : H.Adj a b := by by_contra hnH; exact hab.2 (Or.inr ⟨hab.1, hnH⟩)
      exact ⟨hH_adj, fun hmem ↦ hab.2 (Or.inl hmem)⟩
    · intro e₁ h₁ e₂ h₂ hcol
      by_cases he₁ : e₁.val ∈ H.edgeSet <;> by_cases he₂ : e₂.val ∈ H.edgeSet <;>
        simp only [cSum, he₁, he₂, ↓reduceDIte] at hcol
      · have hsub : (⟨e₁.val, he₁⟩ : H.edgeSet) = ⟨e₂.val, he₂⟩ :=
          hF₀.isRainbowSet (h₁.resolve_right fun hD ↦ hD.2 he₁)
            (h₂.resolve_right fun hD ↦ hD.2 he₂) (Sum.inl.inj hcol)
        exact Subtype.ext (congrArg (Subtype.val : H.edgeSet → Sym2 V) hsub)
      · cases hcol
      · cases hcol
      · have hsub : (⟨e₁.val, e₁.property, he₁⟩ : D) = ⟨e₂.val, e₂.property, he₂⟩ :=
          eD.injective (Sum.inr.inj hcol)
        exact Subtype.ext (congrArg (Subtype.val : D → Sym2 V) hsub)
  have hcard : Fintype.card (Fin k ⊕ Fin D.ncard) = k + D.ncard := by simp
  exact hcard ▸ hcSum.isKRainbowDisconnectionColorable

/-- Adding finitely many edges to a subgraph `H ≤ G` increases `rd` by at most the number of added
edges. -/
theorem rainbowDisconnectionNumber_le_add_ncard_sdiff (hHG : H ≤ G)
    (hfin : (G.edgeSet \ H.edgeSet).Finite) :
    rainbowDisconnectionNumber G ≤
      rainbowDisconnectionNumber H + (G.edgeSet \ H.edgeSet).ncard := by
  by_cases htop : rainbowDisconnectionNumber H = ⊤
  · simp [htop]
  · have hle := ((isKRainbowDisconnectionColorable_toNat_of_ne_top htop).of_le_add_ncard_sdiff
      hHG hfin).rainbowDisconnectionNumber_le
    simpa [Nat.cast_add, ENat.natCast_toNat htop] using hle

/-- Adding a single edge `s(u, v)` increases the rainbow disconnection number by at most `1`. -/
theorem rainbowDisconnectionNumber_sup_edge_le (G : SimpleGraph V) (u v : V) :
    rainbowDisconnectionNumber (G ⊔ edge u v) ≤ rainbowDisconnectionNumber G + 1 := by
  have hsub : (G ⊔ edge u v).edgeSet \ G.edgeSet ⊆ {s(u, v)} := fun e he ↦ by
    rw [Set.mem_sdiff, edgeSet_sup, Set.mem_union] at he
    have hedge : e ∈ (edge u v).edgeSet := he.1.resolve_left he.2
    rw [edgeSet_edge, Set.mem_sdiff] at hedge
    exact hedge.1
  have hfin : ((G ⊔ edge u v).edgeSet \ G.edgeSet).Finite :=
    (Set.finite_singleton s(u, v)).subset hsub
  have hcard : ((G ⊔ edge u v).edgeSet \ G.edgeSet).ncard ≤ 1 :=
    (Set.ncard_le_ncard hsub (Set.finite_singleton s(u, v))).trans (by simp)
  exact (rainbowDisconnectionNumber_le_add_ncard_sdiff le_sup_left hfin).trans
    (add_le_add_right (Nat.cast_le.mpr hcard) _)

/-- Connected minimum-size lower bound: every finite connected simple graph `G` with
`k ≤ G.rainbowDisconnectionNumber` has at least `Fintype.card V + k - 2` edges. -/
theorem Connected.card_add_sub_two_le_ncard_edgeSet_of_le_rainbowDisconnectionNumber [Fintype V]
    (hG : G.Connected) {k : ℕ} (hk : (k : ℕ∞) ≤ rainbowDisconnectionNumber G) :
    Fintype.card V + k - 2 ≤ G.edgeSet.ncard := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hT_edges : T.edgeSet.ncard + 1 = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hT.ncard_edgeSet_add_one
  have hT_le_G : T.edgeSet ⊆ G.edgeSet := edgeSet_mono hTG
  have hbound : rainbowDisconnectionNumber G ≤
      ((1 + (G.edgeSet \ T.edgeSet).ncard : ℕ) : ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (rainbowDisconnectionNumber_le_add_ncard_sdiff hTG (Set.toFinite _)).trans
      (add_le_add_left (rainbowDisconnectionNumber_le_one_iff.mpr hT.isAcyclic) _)
  have hk_le : k ≤ 1 + (G.edgeSet \ T.edgeSet).ncard := Nat.cast_le.mp (hk.trans hbound)
  have hsdiff : (G.edgeSet \ T.edgeSet).ncard = G.edgeSet.ncard - T.edgeSet.ncard :=
    Set.ncard_sdiff hT_le_G (Set.toFinite _)
  have hT_card_le : T.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard hT_le_G (Set.toFinite _)
  omega

/-- **Missing-color cone extension lemma**: if `c₀` is a proper edge coloring of `H`, every edge
of `G \ H` is incident to a hub vertex `u`, and every neighbor `x` of `u` in `G \ H` has a color
`m x` unused on edges of `H` incident to `x`, then `G` admits a rainbow disconnection coloring in
the same palette `α`. -/
theorem isRainbowDisconnectionColoring_of_isProperEdgeColoring_cone (u : V)
    {c₀ : H.EdgeLabeling α} (hc₀ : H.IsProperEdgeColoring c₀)
    (hstar : ∀ ⦃a b : V⦄, G.Adj a b → ¬ H.Adj a b → a = u ∨ b = u)
    (m : V → α)
    (hm : ∀ ⦃x : V⦄, G.Adj u x → ¬ H.Adj u x →
      ∀ ⦃y : V⦄ (hxy : H.Adj x y), c₀ ⟨s(x, y), hxy⟩ ≠ m x) :
    ∃ c : G.EdgeLabeling α, IsRainbowDisconnectionColoring G c := by
  classical
  let f : ∀ a b : V, G.Adj a b → α := fun a b _ ↦
    if hH : H.Adj a b then c₀ ⟨s(a, b), hH⟩ else if a = u then m b else m a
  have hf_symm : ∀ (a b : V) (hab : G.Adj a b), f b a hab.symm = f a b hab := by
    intro a b hab
    by_cases hH : H.Adj a b
    · simp only [f, hH, hH.symm, ↓reduceDIte]
      exact congrArg c₀ (Subtype.ext Sym2.eq_swap)
    · have hH' : ¬ H.Adj b a := fun h ↦ hH h.symm
      simp only [f, hH, hH', ↓reduceDIte]
      rcases hstar hab hH with rfl | rfl <;> simp [hab.ne, hab.ne.symm]
  refine ⟨EdgeLabeling.mk f hf_symm,
    isRainbowDisconnectionColoring_of_forall_ne_isRainbowSet_incidenceSet u fun x hx ↦ ?_⟩
  rw [isProperEdgeColoring_iff_forall_adj] at hc₀
  rintro ⟨e₁, he₁⟩ h₁ ⟨e₂, he₂⟩ h₂ hcol
  obtain ⟨y₁, rfl⟩ := Sym2.mem_iff_exists.mp h₁.2
  obtain ⟨y₂, rfl⟩ := Sym2.mem_iff_exists.mp h₂.2
  have hcol' : f x y₁ he₁ = f x y₂ he₂ := hcol
  dsimp only [f] at hcol'
  simp only [hx, ↓reduceIte] at hcol'
  by_cases hH₁ : H.Adj x y₁ <;> by_cases hH₂ : H.Adj x y₂ <;>
    simp only [hH₁, hH₂, ↓reduceDIte] at hcol'
  · obtain rfl : y₁ = y₂ := hc₀ x y₁ y₂ hH₁ hH₂ hcol'; rfl
  · obtain rfl : y₂ = u := (hstar he₂ hH₂).resolve_left hx
    exact False.elim (hm he₂.symm (fun h ↦ hH₂ h.symm) hH₁ hcol')
  · obtain rfl : y₁ = u := (hstar he₁ hH₁).resolve_left hx
    exact False.elim (hm he₁.symm (fun h ↦ hH₁ h.symm) hH₂ hcol'.symm)
  · have hy₁ : y₁ = u := (hstar he₁ hH₁).resolve_left hx
    have hy₂ : y₂ = u := (hstar he₂ hH₂).resolve_left hx
    subst hy₁; subst hy₂; rfl

/-- Bounded-degree cone extension: if every edge of `G \ H` is incident to `u`, `H.lineGraph` is
`k`-colorable, and every neighbor `x` of `u` in `G \ H` has `H.degree x < k`, then `G` is
`k`-rainbow-disconnection-colorable. -/
theorem isKRainbowDisconnectionColorable_of_le_of_degree_lt (u : V)
    {k : ℕ} [H.LocallyFinite] (hcol : H.lineGraph.Colorable k)
    (hstar : ∀ ⦃a b : V⦄, G.Adj a b → ¬ H.Adj a b → a = u ∨ b = u)
    (hdeg : ∀ ⦃x : V⦄, G.Adj u x → ¬ H.Adj u x → H.degree x < k) :
    IsKRainbowDisconnectionColorable G k := by
  classical
  obtain ⟨c₀, hc₀⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  have hfree : ∀ x : V, G.Adj u x → ¬ H.Adj u x →
      ∃ a : Fin k, ∀ ⦃y : V⦄ (hxy : H.Adj x y), c₀ ⟨s(x, y), hxy⟩ ≠ a := by
    intro x hux hnux
    let used : Finset (Fin k) := (H.neighborFinset x).attach.image fun y ↦
      c₀ ⟨s(x, y.val), H.mem_edgeSet.mpr ((H.mem_neighborFinset x y.val).mp y.property)⟩
    have hlt : #used < #(Finset.univ : Finset (Fin k)) := by
      have hle : #used ≤ H.degree x :=
        Finset.card_image_le.trans (by rw [Finset.card_attach, H.card_neighborFinset_eq_degree])
      rw [Finset.card_univ, Fintype.card_fin]
      exact hle.trans_lt (hdeg hux hnux)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, fun y hxy hEq ↦ ha (Finset.mem_image.mpr
      ⟨⟨y, (H.mem_neighborFinset x y).mpr hxy⟩, Finset.mem_attach _ _, hEq⟩)⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · refine isKRainbowDisconnectionColorable_zero_iff.mpr ?_
    ext a b
    simp only [bot_adj, iff_false]
    intro hab
    by_cases hH : H.Adj a b
    · exact Fin.elim0 (c₀ ⟨s(a, b), hH⟩)
    · rcases hstar hab hH with rfl | rfl
      · exact Nat.not_lt_zero _ (hdeg hab hH)
      · exact Nat.not_lt_zero _ (hdeg hab.symm (fun h ↦ hH h.symm))
  · let m : V → Fin k := fun x ↦
      if h : G.Adj u x ∧ ¬ H.Adj u x then (hfree x h.1 h.2).choose else ⟨0, hkpos⟩
    exact isRainbowDisconnectionColoring_of_isProperEdgeColoring_cone u hc₀ hstar m
      fun x hux hnux y hxy ↦ by
        simp only [m, hux, hnux, not_false_eq_true, and_self, ↓reduceDIte]
        exact (hfree x hux hnux).choose_spec hxy

/-- **Fresh-color single-extra-edge lifting lemma**: if `H.lineGraph` is `r`-colorable and every
vertex `x ≠ u` is incident to at most one edge of `G \ H`, then `G` is
`(r + 1)`-rainbow-disconnection-colorable. -/
theorem isKRainbowDisconnectionColorable_succ_of_le_of_subsingleton (u : V) {r : ℕ}
    (hcol : H.lineGraph.Colorable r)
    (huniq : ∀ ⦃x y z : V⦄, x ≠ u → G.Adj x y → ¬ H.Adj x y → G.Adj x z → ¬ H.Adj x z → y = z) :
    IsKRainbowDisconnectionColorable G (r + 1) := by
  classical
  obtain ⟨c₀, hc₀⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  let c : G.EdgeLabeling (Fin (r + 1)) := fun e ↦
    if hH : e.val ∈ H.edgeSet then Fin.castSucc (c₀ ⟨e.val, hH⟩) else Fin.last r
  refine ⟨c, isRainbowDisconnectionColoring_of_forall_ne_isRainbowSet_incidenceSet u fun x hx ↦ ?_⟩
  rw [isProperEdgeColoring_iff_forall_adj] at hc₀
  rintro ⟨e₁, he₁⟩ h₁ ⟨e₂, he₂⟩ h₂ hcol'
  obtain ⟨y₁, rfl⟩ := Sym2.mem_iff_exists.mp h₁.2
  obtain ⟨y₂, rfl⟩ := Sym2.mem_iff_exists.mp h₂.2
  by_cases hH₁ : H.Adj x y₁ <;> by_cases hH₂ : H.Adj x y₂ <;>
    simp only [c, mem_edgeSet, hH₁, hH₂, ↓reduceDIte] at hcol'
  · obtain rfl : y₁ = y₂ := hc₀ x y₁ y₂ hH₁ hH₂ (Fin.castSucc_injective r hcol'); rfl
  · exact False.elim (Fin.castSucc_ne_last _ hcol')
  · exact False.elim (Fin.castSucc_ne_last _ hcol'.symm)
  · obtain rfl : y₁ = y₂ := huniq hx he₁ hH₁ he₂ hH₂; rfl

/-- The rainbow disconnection number of the complete graph `⊤` on any finite vertex type `V` is
`Fintype.card V - 1`. -/
@[simp]
theorem rainbowDisconnectionNumber_top [Fintype V] :
    rainbowDisconnectionNumber (⊤ : SimpleGraph V) = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  classical
  rcases subsingleton_or_nontrivial V with _ | _
  · have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    have hcard : Fintype.card V - 1 = 0 := by omega
    rw [hcard, Nat.cast_zero, rainbowDisconnectionNumber_eq_zero_of_subsingleton]
  · refine le_antisymm ?_ (upperEdgeConnectivity_top.symm.trans_le
      (upperEdgeConnectivity_le_rainbowDisconnectionNumber ⊤))
    obtain ⟨u⟩ := (inferInstance : Nonempty V)
    let H : SimpleGraph V := (⊤ : SimpleGraph V).deleteEdges ((⊤ : SimpleGraph V).incidenceSet u)
    have hstar : ∀ ⦃a b : V⦄, (⊤ : SimpleGraph V).Adj a b → ¬ H.Adj a b → a = u ∨ b = u := by
      intro a b hab hnH
      rw [deleteEdges_adj, not_and, Classical.not_not] at hnH
      exact (Sym2.mem_iff.mp (hnH hab).2).imp Eq.symm Eq.symm
    have hdeg_le : ∀ v : V, H.degree v ≤ Fintype.card V - 2 := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        have h0 : H.neighborFinset v = ∅ := by
          ext w
          simp only [mem_neighborFinset, Finset.notMem_empty, iff_false, H, deleteEdges_adj,
            top_adj, not_and, Classical.not_not]
          exact fun hne ↦ (⊤ : SimpleGraph V).mk'_mem_incidenceSet_left_iff.mpr hne
        rw [← H.card_neighborFinset_eq_degree, h0, Finset.card_empty]
        exact Nat.zero_le _
      · have hsub : H.neighborFinset v ⊆ (Finset.univ.erase u).erase v := by
          intro w hw
          rw [mem_neighborFinset, deleteEdges_adj] at hw
          have hwu : w ≠ u := fun h ↦
            hw.2 (h ▸ (⊤ : SimpleGraph V).mk'_mem_incidenceSet_right_iff.mpr hw.1)
          exact Finset.mem_erase.mpr ⟨hw.1.ne', Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
        rw [← H.card_neighborFinset_eq_degree]
        refine (Finset.card_le_card hsub).trans ?_
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        omega
    have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    have hcol : H.lineGraph.Colorable (Fintype.card V - 1) := by
      have hv := H.colorable_lineGraph_add_one_of_forall_degree_le (Fintype.card V - 2) hdeg_le
      have heq : Fintype.card V - 2 + 1 = Fintype.card V - 1 := by omega
      rwa [heq] at hv
    exact (isKRainbowDisconnectionColorable_of_le_of_degree_lt u hcol hstar
      fun x _ _ ↦ (hdeg_le x).trans_lt (by omega)).rainbowDisconnectionNumber_le

end ExtensionsAndComplete

/-! ### Exact Evaluations and `[Nontrivial]` Witnesses -/

section Witnesses

/-- The edgeless graph on `Fin 2` has rainbow disconnection number `0`. -/
theorem rainbowDisconnectionNumber_bot_fin_two :
    rainbowDisconnectionNumber (⊥ : SimpleGraph (Fin 2)) = 0 :=
  rainbowDisconnectionNumber_bot

/-- The `3`-vertex path `pathGraph 3` is a nontrivial tree with `rd(P₃) = 1`. -/
theorem rainbowDisconnectionNumber_pathGraph_three :
    rainbowDisconnectionNumber (pathGraph 3) = 1 :=
  (Connected.rainbowDisconnectionNumber_eq_one_iff (connected_pathGraph_add_one 2)).mpr
    (isTree_pathGraph_add_one 2)

/-- The complete graph `K₂` has rainbow disconnection number `1`. -/
theorem rainbowDisconnectionNumber_top_fin_two :
    rainbowDisconnectionNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by simp

/-- The complete graph `K₃` has rainbow disconnection number `2`. -/
theorem rainbowDisconnectionNumber_top_fin_three :
    rainbowDisconnectionNumber (⊤ : SimpleGraph (Fin 3)) = 2 := by simp

/-- Strict separation on `K₃`: `rd(K₃) = 2 < 3 = χ'(K₃)`. -/
theorem rainbowDisconnectionNumber_lt_chromaticNumber_lineGraph_top_fin_three :
    rainbowDisconnectionNumber (⊤ : SimpleGraph (Fin 3)) <
      (⊤ : SimpleGraph (Fin 3)).lineGraph.chromaticNumber := by
  rw [rainbowDisconnectionNumber_top_fin_three, chromaticNumber_lineGraph_top_fin_three]
  norm_cast

/-- The complete graph `K₄` has rainbow disconnection number `3`. -/
theorem rainbowDisconnectionNumber_top_fin_four :
    rainbowDisconnectionNumber (⊤ : SimpleGraph (Fin 4)) = 3 := by simp

/-- Explicit `Fin 2`-coloring of `K₃` giving color `1` to `s(0, 2)` and `0` to the other edges. -/
private def topFinThreeTwoColoring : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2) :=
  fun e ↦ if e.val = s((0 : Fin 3), 2) then 1 else 0

private lemma isRainbowSet_incidenceSet_topFinThree (v : Fin 3) (hv : v ≠ 1) :
    IsRainbowSet (⊤ : SimpleGraph (Fin 3)) topFinThreeTwoColoring
      ((⊤ : SimpleGraph (Fin 3)).incidenceSet v) := by
  rintro ⟨e₁, he₁⟩ h₁ ⟨e₂, he₂⟩ h₂ hcol
  obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp h₁.2
  obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp h₂.2
  simp only [mem_edgeSet, top_adj] at he₁ he₂
  fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> simp_all [topFinThreeTwoColoring]

/-- Positive and negative `[Nontrivial]` witnesses for `PaperLib.SimpleGraph.IsRainbowSet`
on `K₃`. -/
theorem exists_nontrivial_isRainbowSet_separation :
    ∃ (c : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2)) (F₁ F₂ : Set (Sym2 (Fin 3))),
      Nontrivial (Fin 3) ∧ IsRainbowSet (⊤ : SimpleGraph (Fin 3)) c F₁ ∧
        ¬ IsRainbowSet (⊤ : SimpleGraph (Fin 3)) c F₂ := by
  refine ⟨topFinThreeTwoColoring, (⊤ : SimpleGraph (Fin 3)).incidenceSet 0,
    (⊤ : SimpleGraph (Fin 3)).edgeSet, inferInstance,
    isRainbowSet_incidenceSet_topFinThree 0 (by decide), fun h ↦ ?_⟩
  have heq := h (x₁ := ⟨s(0, 1), by decide⟩) (x₂ := ⟨s(1, 2), by decide⟩)
    (by decide) (by decide) (by simp [topFinThreeTwoColoring])
  exact (by decide : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2)) (congrArg Subtype.val heq)

/-- Positive and negative `[Nontrivial]` witnesses for `PaperLib.SimpleGraph.IsRainbowCut`
on `K₃`. -/
theorem exists_nontrivial_isRainbowCut_separation :
    ∃ (c : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2)) (F₁ F₂ : Set (Sym2 (Fin 3))),
      Nontrivial (Fin 3) ∧ IsRainbowCut (⊤ : SimpleGraph (Fin 3)) c 0 1 F₁ ∧
        ¬ IsRainbowCut (⊤ : SimpleGraph (Fin 3)) c 0 1 F₂ := by
  refine ⟨topFinThreeTwoColoring, (⊤ : SimpleGraph (Fin 3)).incidenceSet 0,
    {s((0 : Fin 3), 1)}, inferInstance,
    isRainbowCut_incidenceSet_of_isRainbowSet (by decide)
      (isRainbowSet_incidenceSet_topFinThree 0 (by decide)), fun hcut ↦ ?_⟩
  have h02 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s((0 : Fin 3), 1)}).Adj 0 2 := by
    rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  have h21 : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s((0 : Fin 3), 1)}).Adj 2 1 := by
    rw [deleteEdges_adj]; exact ⟨by decide, by decide⟩
  exact hcut.not_reachable (h02.reachable.trans h21.reachable)

/-- Positive and negative `[Nontrivial]` witnesses for
`PaperLib.SimpleGraph.IsRainbowDisconnectionColoring` on `K₃`. -/
theorem exists_nontrivial_isRainbowDisconnectionColoring_separation :
    ∃ c₁ c₂ : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2),
      Nontrivial (Fin 3) ∧
        IsRainbowDisconnectionColoring (⊤ : SimpleGraph (Fin 3)) c₁ ∧
        ¬ IsRainbowDisconnectionColoring (⊤ : SimpleGraph (Fin 3)) c₂ := by
  refine ⟨topFinThreeTwoColoring, fun _ ↦ 0, inferInstance,
    isRainbowDisconnectionColoring_of_forall_ne_isRainbowSet_incidenceSet (1 : Fin 3)
      isRainbowSet_incidenceSet_topFinThree, fun hc ↦ ?_⟩
  let c₀ : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 1) := fun _ ↦ 0
  have heq : (fun _ ↦ (0 : Fin 2)) = c₀.compRight (Fin.castLE (by decide)) := rfl
  rw [heq, isRainbowDisconnectionColoring_compRight_iff_of_injective c₀
    (Fin.castLE_injective (by decide))] at hc
  have hle : rainbowDisconnectionNumber (⊤ : SimpleGraph (Fin 3)) ≤ 1 :=
    rainbowDisconnectionNumber_le_iff_isKRainbowDisconnectionColorable.mpr ⟨c₀, hc⟩
  rw [rainbowDisconnectionNumber_top_fin_three] at hle
  norm_cast at hle

end Witnesses

end PaperLib.SimpleGraph
