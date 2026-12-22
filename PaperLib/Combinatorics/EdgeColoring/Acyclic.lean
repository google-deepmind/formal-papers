module

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Acyclic Edge Colorings and the Acyclic Chromatic Index

This module develops acyclic edge colorings of simple graphs on Mathlib's `SimpleGraph.EdgeLabeling`
and `SimpleGraph.IsAcyclic`, together with the `ℕ∞`-valued acyclic chromatic index $a'(G)$ and
Fiamčík's acyclic edge-coloring conjecture:

1. **Acyclic edge colorings (`SimpleGraph.IsAcyclicEdgeColoring`)**: a proper edge coloring
   `c : G.EdgeLabeling α` in which every two-color subgraph `c.labelGraph a ⊔ c.labelGraph b` is
   acyclic (equivalently, `c` is proper and no cycle of `G` uses at most two colors, or
   equivalently, every cycle uses at least three distinct edge colors). Establishes permanence under
   subgraphs, injective graph homomorphisms, injective color relabelings, graph isomorphisms,
   edge-injective colorings, and full equivalence with properness on forests (`G.IsAcyclic`).
2. **Acyclic `k`-edge-colorability (`SimpleGraph.IsAcyclicEdgeColorable`)**: existence of an
   acyclic edge coloring with palette `Fin k`, including palette monotonicity, graph monotonicity,
   line-graph colorability bridges, zero-color characterization (`⊥`), and finiteness via
   `|E(G)|`.
3. **Acyclic chromatic index (`SimpleGraph.acyclicChromaticIndex`)**: the `ℕ∞`-valued infimum
   $a'(G) = \inf \{k \in \mathbb{N} \mid G \text{ is acyclically } k\text{-edge-colorable}\}$, with
   threshold characterizations, lower bounds `χ'(G) ≤ a'(G)` and `Δ(G) ≤ a'(G)`, finite edge-count
   upper bound `a'(G) ≤ |E(G)|`, forest identity `a'(G) = χ'(G)`, and isomorphism invariance.
4. **Fiamčík's conjecture and `[Nontrivial]` witnesses**: canonical `Prop` formulation
   `SimpleGraph.FiamcikAcyclicEdgeColoringConjecture` ($a'(G) \le \Delta(G) + 2$),
   universe-polymorphic finite-type equivalences, and concrete positive, negative, and separation
   witnesses on `⊤ : SimpleGraph (Fin 3)`, `⊤ : SimpleGraph (Fin 4)`, `cycleGraph 4`
   (`χ'(C_4) = 2 < 3 = a'(C_4)`), and `pathGraph 4` (`a'(P_4) = 2`).

## Main declarations

- `SimpleGraph.IsAcyclicEdgeColoring`, `isAcyclicEdgeColoring_def`,
  `isAcyclicEdgeColoring_iff`, `isAcyclicEdgeColoring_iff_forall_isCycle`,
  `isAcyclicEdgeColoring_iff_forall_isCycle_exists_three`,
  `IsAcyclicEdgeColoring.compRight_of_injective`,
  `isAcyclicEdgeColoring_compRight_iff_of_injective`,
  `IsAcyclicEdgeColoring.pullback_of_injective`, `IsAcyclicEdgeColoring.mono`,
  `Iso.isAcyclicEdgeColoring_pullback_iff`,
  `IsAcyclic.isAcyclicEdgeColoring_of_isProperEdgeColoring`,
  `isAcyclicEdgeColoring_of_injective`.
- `SimpleGraph.IsAcyclicEdgeColorable`, `isAcyclicEdgeColorable_def`,
  `isAcyclicEdgeColorable_iff`, `IsAcyclicEdgeColorable.mono`,
  `IsAcyclicEdgeColorable.mono_graph`, `Iso.isAcyclicEdgeColorable_iff`,
  `IsAcyclicEdgeColorable.colorable_lineGraph`, `isAcyclicEdgeColorable_zero_iff`,
  `isAcyclicEdgeColorable_ncard_edgeSet`.
- `SimpleGraph.acyclicChromaticIndex`, `acyclicChromaticIndex_def`,
  `IsAcyclicEdgeColorable.acyclicChromaticIndex_le`,
  `acyclicChromaticIndex_le_iff_isAcyclicEdgeColorable`, `le_acyclicChromaticIndex_iff`,
  `chromaticNumber_lineGraph_le_acyclicChromaticIndex`, `degree_le_acyclicChromaticIndex`,
  `maxDegree_le_acyclicChromaticIndex`, `acyclicChromaticIndex_le_ncard_edgeSet`,
  `acyclicChromaticIndex_ne_top_of_finite`,
  `IsAcyclic.acyclicChromaticIndex_eq_chromaticNumber_lineGraph`,
  `acyclicChromaticIndex_mono`, `Iso.acyclicChromaticIndex_eq`.
- `SimpleGraph.FiamcikAcyclicEdgeColoringConjecture`,
  `fiamcikAcyclicEdgeColoringConjecture_def`,
  `fiamcikAcyclicEdgeColoringConjecture_iff_forall_fintype`,
  `fiamcikAcyclicEdgeColoringConjecture_iff_forall_isAcyclicEdgeColorable`.
- Witnesses: `acyclicChromaticIndex_top_fin_three`,
  `chromaticNumber_lineGraph_cycleGraph_four`,
  `acyclicChromaticIndex_cycleGraph_four`,
  `chromaticNumber_lineGraph_cycleGraph_four_lt_acyclicChromaticIndex`,
  `not_isAcyclicEdgeColoring_topFinFour`,
  `acyclicChromaticIndex_pathGraph_four`.

## References

* Nevil Anto, Manu Basavaraju, Suresh Manjanath Hegde, Shashanka Kulamarva, *Upper Bounds on the
  Acyclic Chromatic Index of Degenerate Graphs*, arXiv:2305.01948 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Acyclic edge colorings -/

section IsAcyclicEdgeColoring

variable {V W α β : Type*}

/-- An edge labeling `c : G.EdgeLabeling α` is an *acyclic edge coloring* of `G` if `c` is a
proper edge coloring and every two-color subgraph `c.labelGraph a ⊔ c.labelGraph b` is acyclic. -/
def IsAcyclicEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  G.IsProperEdgeColoring c ∧ ∀ a b : α, (c.labelGraph a ⊔ c.labelGraph b).IsAcyclic

/-- Definitional expansion of `SimpleGraph.IsAcyclicEdgeColoring`. -/
lemma isAcyclicEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsAcyclicEdgeColoring c =
      (G.IsProperEdgeColoring c ∧ ∀ a b : α, (c.labelGraph a ⊔ c.labelGraph b).IsAcyclic) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsAcyclicEdgeColoring`. -/
@[grind =]
theorem isAcyclicEdgeColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsAcyclicEdgeColoring c ↔
      G.IsProperEdgeColoring c ∧ ∀ a b : α, (c.labelGraph a ⊔ c.labelGraph b).IsAcyclic := by
  rfl

/-- An acyclic edge coloring is in particular a proper edge coloring. -/
lemma IsAcyclicEdgeColoring.isProperEdgeColoring {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsAcyclicEdgeColoring c) : G.IsProperEdgeColoring c := by
  exact hc.1

/-- Every bichromatic subgraph induced by an acyclic edge coloring is acyclic. -/
lemma IsAcyclicEdgeColoring.isAcyclic_sup {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsAcyclicEdgeColoring c) (a b : α) :
    (c.labelGraph a ⊔ c.labelGraph b).IsAcyclic := by
  exact hc.2 a b

/-- Every monochromatic subgraph induced by an acyclic edge coloring is acyclic. -/
lemma IsAcyclicEdgeColoring.isAcyclic_labelGraph {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsAcyclicEdgeColoring c) (a : α) : (c.labelGraph a).IsAcyclic := by
  simpa using hc.2 a a

/-- An edge labeling `c` of `G` is an acyclic edge coloring if and only if `c` is proper and no
cycle of `G` has all its edges colored by at most two colors. -/
theorem isAcyclicEdgeColoring_iff_forall_isCycle {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsAcyclicEdgeColoring c ↔
      G.IsProperEdgeColoring c ∧
        ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle →
          ¬ ∃ a b : α, ∀ e ∈ p.edgeList, c e = a ∨ c e = b := by
  constructor
  · rintro ⟨hprop, hacyc⟩
    refine ⟨hprop, fun v p hp ⟨a, b, hab⟩ ↦ ?_⟩
    have hmem : ∀ e ∈ p.edges, e ∈ (c.labelGraph a ⊔ c.labelGraph b).edgeSet := by
      intro e he
      induction e using Sym2.ind with | _ x y =>
      have hedg : ⟨s(x, y), p.edges_subset_edgeSet he⟩ ∈ p.edgeList :=
        Walk.mem_edgeList_iff.mpr he
      have hadjG : G.Adj x y := p.edges_subset_edgeSet he
      rcases hab _ hedg with ha | hb
      · left; exact (EdgeLabeling.labelGraph_adj x y).mpr ⟨hadjG, ha⟩
      · right; exact (EdgeLabeling.labelGraph_adj x y).mpr ⟨hadjG, hb⟩
    exact hacyc a b (p.transfer _ hmem) (hp.transfer hmem)
  · rintro ⟨hprop, hcyc⟩
    refine ⟨hprop, fun a b v q hq ↦ ?_⟩
    have hle : c.labelGraph a ⊔ c.labelGraph b ≤ G :=
      sup_le (c.labelGraph_le) (c.labelGraph_le)
    refine hcyc (q.mapLe hle) (hq.mapLe hle) ⟨a, b, fun e he ↦ ?_⟩
    rcases e with ⟨e, heG⟩
    have heq_edges : e ∈ (q.mapLe hle).edges := Walk.mem_edgeList_iff.mp he
    rw [Walk.edges_mapLe_eq_edges] at heq_edges
    induction e using Sym2.ind with | _ x y =>
    have hadj_sup : (c.labelGraph a ⊔ c.labelGraph b).Adj x y :=
      q.edges_subset_edgeSet heq_edges
    rcases hadj_sup with ha | hb
    · obtain ⟨_, hcol⟩ := (EdgeLabeling.labelGraph_adj x y).mp ha
      exact Or.inl hcol
    · obtain ⟨_, hcol⟩ := (EdgeLabeling.labelGraph_adj x y).mp hb
      exact Or.inr hcol

/-- In an acyclic edge coloring, every cycle in `G` uses at least three pairwise distinct colors. -/
theorem IsAcyclicEdgeColoring.exists_three_colors_of_isCycle {G : SimpleGraph V}
    {c : G.EdgeLabeling α} (hc : G.IsAcyclicEdgeColoring c) {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) :
    ∃ e₁ ∈ p.edgeList, ∃ e₂ ∈ p.edgeList, ∃ e₃ ∈ p.edgeList,
      c e₁ ≠ c e₂ ∧ c e₁ ≠ c e₃ ∧ c e₂ ≠ c e₃ := by
  cases p with
  | nil => exact (hp.not_nil .nil).elim
  | @cons _ w _ hvw q =>
    cases q with
    | nil =>
      have hlen := hp.three_le_length
      simp at hlen
    | @cons _ u _ hwu r =>
      let e₁ : G.edgeSet := ⟨s(v, w), hvw⟩
      let e₂ : G.edgeSet := ⟨s(w, u), hwu⟩
      have he₁ : e₁ ∈ (Walk.cons hvw (Walk.cons hwu r)).edgeList := by simp [e₁]
      have he₂ : e₂ ∈ (Walk.cons hvw (Walk.cons hwu r)).edgeList := by simp [e₂]
      have hne_vu : v ≠ u := by
        intro hvu
        subst hvu
        have hedg := hp.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hedg
        exact hedg.1 (Or.inl Sym2.eq_swap.symm)
      have hcol12 : c e₁ ≠ c e₂ := by
        intro heq
        exact hne_vu (isProperEdgeColoring_iff_forall_adj.mp hc.isProperEdgeColoring w v u
          hvw.symm hwu (by simpa [e₁, e₂, Sym2.eq_swap] using heq))
      have hno2 := (isAcyclicEdgeColoring_iff_forall_isCycle.mp hc).2 _ hp
      have hex : ∃ e₃ ∈ (Walk.cons hvw (Walk.cons hwu r)).edgeList,
          c e₃ ≠ c e₁ ∧ c e₃ ≠ c e₂ := by
        by_contra hnot
        push Not at hnot
        refine hno2 ⟨c e₁, c e₂, fun e he ↦ ?_⟩
        by_cases h1 : c e = c e₁
        · exact Or.inl h1
        · exact Or.inr (hnot e he h1)
      obtain ⟨e₃, he₃, h13, h23⟩ := hex
      exact ⟨e₁, he₁, e₂, he₂, e₃, he₃, hcol12, h13.symm, h23.symm⟩

/-- An edge labeling `c` of `G` is acyclic iff it is proper and every cycle of `G` contains at
least three edges with pairwise distinct colors. -/
theorem isAcyclicEdgeColoring_iff_forall_isCycle_exists_three {G : SimpleGraph V}
    {c : G.EdgeLabeling α} :
    G.IsAcyclicEdgeColoring c ↔
      G.IsProperEdgeColoring c ∧
        ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle →
          ∃ e₁ ∈ p.edgeList, ∃ e₂ ∈ p.edgeList, ∃ e₃ ∈ p.edgeList,
            c e₁ ≠ c e₂ ∧ c e₁ ≠ c e₃ ∧ c e₂ ≠ c e₃ := by
  refine ⟨fun hc ↦ ⟨hc.isProperEdgeColoring, fun v p hp ↦ hc.exists_three_colors_of_isCycle hp⟩,
    fun ⟨hprop, h3⟩ ↦ isAcyclicEdgeColoring_iff_forall_isCycle.mpr ⟨hprop, ?_⟩⟩
  rintro v p hp ⟨a, b, hab⟩
  obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23⟩ := h3 p hp
  rcases hab e₁ he₁ with h1a | h1b <;> rcases hab e₂ he₂ with h2a | h2b <;>
    rcases hab e₃ he₃ with h3a | h3b
  · exact h12 (h1a.trans h2a.symm)
  · exact h12 (h1a.trans h2a.symm)
  · exact h13 (h1a.trans h3a.symm)
  · exact h23 (h2b.trans h3b.symm)
  · exact h23 (h2a.trans h3a.symm)
  · exact h13 (h1b.trans h3b.symm)
  · exact h12 (h1b.trans h2b.symm)
  · exact h12 (h1b.trans h2b.symm)

/-- On the edgeless graph `⊥`, every edge labeling is an acyclic edge coloring. -/
@[simp]
theorem isAcyclicEdgeColoring_bot (c : (⊥ : SimpleGraph V).EdgeLabeling α) :
    (⊥ : SimpleGraph V).IsAcyclicEdgeColoring c := by
  exact ⟨isProperEdgeColoring_bot c, fun _ _ ↦
    isAcyclic_bot.anti (sup_le c.labelGraph_le c.labelGraph_le)⟩

/-- On a subsingleton vertex type, every edge labeling is an acyclic edge coloring. -/
theorem IsAcyclicEdgeColoring.of_subsingleton [Subsingleton V] {G : SimpleGraph V}
    (c : G.EdgeLabeling α) : G.IsAcyclicEdgeColoring c :=
  isAcyclicEdgeColoring_iff_forall_isCycle.mpr
    ⟨fun ⟨e, he⟩ _ _ ↦ by
      induction e using Sym2.ind with | _ u v =>
      exact (G.ne_of_adj he (Subsingleton.elim u v)).elim,
      fun _ _ hp ↦ (IsAcyclic.of_subsingleton _ hp).elim⟩

/-- In an acyclic graph (forest), every proper edge coloring is an acyclic edge coloring. -/
theorem IsAcyclic.isAcyclicEdgeColoring_of_isProperEdgeColoring {G : SimpleGraph V}
    (hG : G.IsAcyclic) {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) :
    G.IsAcyclicEdgeColoring c := by
  exact ⟨hc, fun _ _ ↦ hG.anti (sup_le c.labelGraph_le c.labelGraph_le)⟩

/-- In an acyclic graph (forest), an edge labeling is acyclic if and only if it is proper. -/
theorem IsAcyclic.isAcyclicEdgeColoring_iff_isProperEdgeColoring {G : SimpleGraph V}
    (hG : G.IsAcyclic) {c : G.EdgeLabeling α} :
    G.IsAcyclicEdgeColoring c ↔ G.IsProperEdgeColoring c :=
  ⟨IsAcyclicEdgeColoring.isProperEdgeColoring, hG.isAcyclicEdgeColoring_of_isProperEdgeColoring⟩

/-- Any injective edge labeling (assigning distinct colors to distinct edges) is acyclic. -/
theorem isAcyclicEdgeColoring_of_injective {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : Function.Injective c) : G.IsAcyclicEdgeColoring c := by
  refine isAcyclicEdgeColoring_iff_forall_isCycle_exists_three.mpr
    ⟨fun _ _ hadj hcol ↦ hadj.ne (hc hcol), fun _ p hp ↦ ?_⟩
  have hlen : 3 ≤ p.edgeList.length := by simpa using hp.three_le_length
  have hnodup : p.edgeList.Nodup := by
    have hedg := hp.edges_nodup
    rw [← Walk.edgeList_map_val] at hedg
    exact hedg.of_map Subtype.val
  exact ⟨p.edgeList[0], List.getElem_mem _, p.edgeList[1], List.getElem_mem _,
    p.edgeList[2], List.getElem_mem _,
    fun h ↦ (hnodup.getElem_inj_iff.not.mpr (by decide)) (hc h),
    fun h ↦ (hnodup.getElem_inj_iff.not.mpr (by decide)) (hc h),
    fun h ↦ (hnodup.getElem_inj_iff.not.mpr (by decide)) (hc h)⟩

/-- Post-composing an acyclic edge coloring with an injective color map yields an acyclic edge
coloring. -/
theorem IsAcyclicEdgeColoring.compRight_of_injective {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsAcyclicEdgeColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsAcyclicEdgeColoring (c.compRight f) := by
  rw [isAcyclicEdgeColoring_iff_forall_isCycle] at hc ⊢
  refine ⟨hc.1.compRight_of_injective hf, fun v p hp ⟨a', b', hab⟩ ↦ ?_⟩
  by_cases ha : ∃ e₁ ∈ p.edgeList, (c.compRight f) e₁ = a'
  · obtain ⟨e₁, he₁, ha₁⟩ := ha
    by_cases hb : ∃ e₂ ∈ p.edgeList, (c.compRight f) e₂ = b'
    · obtain ⟨e₂, he₂, hb₂⟩ := hb
      refine hc.2 p hp ⟨c e₁, c e₂, fun e he ↦ ?_⟩
      rcases hab e he with heq | heq
      · exact Or.inl (hf (heq.trans ha₁.symm))
      · exact Or.inr (hf (heq.trans hb₂.symm))
    · refine hc.2 p hp ⟨c e₁, c e₁, fun e he ↦ ?_⟩
      rcases hab e he with heq | heq
      · exact Or.inl (hf (heq.trans ha₁.symm))
      · exact False.elim (hb ⟨e, he, heq⟩)
  · have hlen : 0 < p.edgeList.length := by
      have h3 := hp.three_le_length
      rw [← Walk.length_edgeList] at h3
      omega
    have he₀ : p.edgeList[0] ∈ p.edgeList := List.getElem_mem _
    refine hc.2 p hp ⟨c p.edgeList[0], c p.edgeList[0], fun e he ↦ ?_⟩
    rcases hab e he with heq | heq
    · exact False.elim (ha ⟨e, he, heq⟩)
    · have he₀' : (c.compRight f) p.edgeList[0] = b' :=
        (hab _ he₀).resolve_left (fun h ↦ ha ⟨p.edgeList[0], he₀, h⟩)
      exact Or.inl (hf (heq.trans he₀'.symm))

/-- Post-composition with an injective color map `f` preserves and reflects acyclicity of an edge
coloring. -/
theorem isAcyclicEdgeColoring_compRight_iff_of_injective {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {f : α → β} (hf : Function.Injective f) :
    G.IsAcyclicEdgeColoring (c.compRight f) ↔ G.IsAcyclicEdgeColoring c := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.compRight_of_injective hf⟩
  rw [isAcyclicEdgeColoring_iff_forall_isCycle] at hc ⊢
  refine ⟨fun e₁ e₂ hadj hcol ↦ hc.1 hadj (congrArg f hcol), fun v p hp ⟨a, b, hab⟩ ↦ ?_⟩
  refine hc.2 p hp ⟨f a, f b, fun e he ↦ ?_⟩
  rcases hab e he with h | h
  · exact Or.inl (congrArg f h)
  · exact Or.inr (congrArg f h)

/-- Pulling back an acyclic edge coloring along an injective graph homomorphism yields an acyclic
edge coloring. -/
theorem IsAcyclicEdgeColoring.pullback_of_injective {G : SimpleGraph V} {G' : SimpleGraph W}
    {c : G.EdgeLabeling α} (hc : G.IsAcyclicEdgeColoring c) (f : G' →g G)
    (hf : Function.Injective f) : G'.IsAcyclicEdgeColoring (c.pullback f) := by
  refine ⟨hc.1.pullback_of_injective f hf, fun a b ↦ ?_⟩
  let g : (c.pullback f).labelGraph a ⊔ (c.pullback f).labelGraph b →g
      c.labelGraph a ⊔ c.labelGraph b :=
    { toFun := f
      map_rel' := by
        rintro u v (hu | hv)
        · obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj u v).mp hu
          left; exact (EdgeLabeling.labelGraph_adj (f u) (f v)).mpr ⟨f.map_adj hadj, hcol⟩
        · obtain ⟨hadj, hcol⟩ := (EdgeLabeling.labelGraph_adj u v).mp hv
          right; exact (EdgeLabeling.labelGraph_adj (f u) (f v)).mpr ⟨f.map_adj hadj, hcol⟩ }
  exact (hc.2 a b).comap g hf

/-- Restricting an acyclic edge coloring of `G` to a subgraph `H ≤ G` yields an acyclic edge
coloring of `H`. -/
theorem IsAcyclicEdgeColoring.mono {G H : SimpleGraph V} (h : H ≤ G) {c : G.EdgeLabeling α}
    (hc : G.IsAcyclicEdgeColoring c) : H.IsAcyclicEdgeColoring (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective (Hom.ofLE h) Function.injective_id

/-- Graph isomorphisms preserve and reflect acyclic edge colorings via pullback. -/
theorem Iso.isAcyclicEdgeColoring_pullback_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (c : G'.EdgeLabeling α) :
    G.IsAcyclicEdgeColoring (c.pullback e.toHom) ↔ G'.IsAcyclicEdgeColoring c := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.pullback_of_injective e.toHom e.injective⟩
  have heq : (c.pullback e.toHom).pullback e.symm.toHom = c := by
    ext x y h
    exact congrArg c (Subtype.ext (by simp [Hom.mapEdgeSet]))
  rw [← heq]
  exact hc.pullback_of_injective e.symm.toHom e.symm.injective

end IsAcyclicEdgeColoring

/-! ### Acyclic k-edge-colorability -/

section IsAcyclicEdgeColorable

variable {V W : Type*}

/-- A simple graph `G` is *acyclically `k`-edge-colorable* if it admits an acyclic edge coloring
with palette `Fin k`. -/
def IsAcyclicEdgeColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), G.IsAcyclicEdgeColoring c

/-- Definitional expansion of `SimpleGraph.IsAcyclicEdgeColorable`. -/
lemma isAcyclicEdgeColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsAcyclicEdgeColorable k = ∃ c : G.EdgeLabeling (Fin k), G.IsAcyclicEdgeColoring c := by
  rfl

/-- Logical characterization of `SimpleGraph.IsAcyclicEdgeColorable`. -/
@[grind =]
theorem isAcyclicEdgeColorable_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsAcyclicEdgeColorable k ↔ ∃ c : G.EdgeLabeling (Fin k), G.IsAcyclicEdgeColoring c := by
  rfl

/-- An acyclic edge coloring with `Fin k` witnesses `k`-acyclic-edge-colorability. -/
lemma IsAcyclicEdgeColoring.isAcyclicEdgeColorable {G : SimpleGraph V} {k : ℕ}
    {c : G.EdgeLabeling (Fin k)} (hc : G.IsAcyclicEdgeColoring c) :
    G.IsAcyclicEdgeColorable k := by
  exact ⟨c, hc⟩

/-- An acyclic edge coloring with a finite palette `α` yields acyclic
`Nat.card α`-edge-colorability. -/
theorem IsAcyclicEdgeColoring.isAcyclicEdgeColorable_of_finite {α : Type*} [Finite α]
    {G : SimpleGraph V} {c : G.EdgeLabeling α} (hc : G.IsAcyclicEdgeColoring c) :
    G.IsAcyclicEdgeColorable (Nat.card α) := by
  let e := Finite.equivFin α
  exact ⟨c.compRight e, hc.compRight_of_injective e.injective⟩

/-- Monotonicity of acyclic edge-colorability in the number of colors. -/
theorem IsAcyclicEdgeColorable.mono {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : G.IsAcyclicEdgeColorable k₁) (hle : k₁ ≤ k₂) : G.IsAcyclicEdgeColorable k₂ := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c.compRight (Fin.castLE hle), hc.compRight_of_injective (Fin.castLE_injective hle)⟩

/-- Pulling back along an injective graph homomorphism preserves acyclic `k`-edge-colorability. -/
theorem IsAcyclicEdgeColorable.of_hom_injective {G : SimpleGraph V} {G' : SimpleGraph W} {k : ℕ}
    (h : G.IsAcyclicEdgeColorable k) (f : G' →g G) (hf : Function.Injective f) :
    G'.IsAcyclicEdgeColorable k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c.pullback f, hc.pullback_of_injective f hf⟩

/-- Passing to a spanning subgraph preserves acyclic `k`-edge-colorability. -/
theorem IsAcyclicEdgeColorable.mono_graph {G H : SimpleGraph V} (h : H ≤ G) {k : ℕ}
    (hc : G.IsAcyclicEdgeColorable k) : H.IsAcyclicEdgeColorable k :=
  hc.of_hom_injective (Hom.ofLE h) Function.injective_id

/-- Graph isomorphisms preserve acyclic `k`-edge-colorability. -/
theorem Iso.isAcyclicEdgeColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} :
    G.IsAcyclicEdgeColorable k ↔ G'.IsAcyclicEdgeColorable k :=
  ⟨fun h ↦ h.of_hom_injective e.symm.toHom e.symm.injective,
    fun h ↦ h.of_hom_injective e.toHom e.injective⟩

/-- Acyclic `k`-edge-colorability implies `k`-colorability of the line graph `G.lineGraph`. -/
theorem IsAcyclicEdgeColorable.colorable_lineGraph {G : SimpleGraph V} {k : ℕ}
    (h : G.IsAcyclicEdgeColorable k) : G.lineGraph.Colorable k := by
  obtain ⟨c, hc⟩ := h
  exact colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨c, hc.isProperEdgeColoring⟩

/-- The edgeless graph `⊥` is acyclically `k`-edge-colorable for every `k : ℕ`. -/
theorem isAcyclicEdgeColorable_bot (k : ℕ) : (⊥ : SimpleGraph V).IsAcyclicEdgeColorable k := by
  exact ⟨fun e ↦ False.elim (by simpa using e.property), isAcyclicEdgeColoring_bot _⟩

/-- Every graph on a subsingleton vertex type is acyclically `k`-edge-colorable for all `k`. -/
theorem isAcyclicEdgeColorable_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (k : ℕ) :
    G.IsAcyclicEdgeColorable k := by
  have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    exact G.ne_of_adj he (Subsingleton.elim u v)⟩
  exact ⟨fun e ↦ isEmptyElim e, IsAcyclicEdgeColoring.of_subsingleton _⟩

/-- A graph is acyclically `0`-edge-colorable if and only if it is edgeless (`G = ⊥`). -/
@[simp]
theorem isAcyclicEdgeColorable_zero_iff {G : SimpleGraph V} :
    G.IsAcyclicEdgeColorable 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨c, _⟩ ↦ ?_, fun h ↦ h ▸ isAcyclicEdgeColorable_bot 0⟩
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  exact Fin.elim0 (c ⟨s(u, v), huv⟩)

/-- For an acyclic graph (forest), acyclic `k`-edge-colorability is equivalent to `k`-colorability
of the line graph `G.lineGraph`. -/
theorem IsAcyclic.isAcyclicEdgeColorable_iff_colorable_lineGraph {G : SimpleGraph V}
    (hG : G.IsAcyclic) {k : ℕ} :
    G.IsAcyclicEdgeColorable k ↔ G.lineGraph.Colorable k := by
  rw [isAcyclicEdgeColorable_iff, colorable_lineGraph_iff_exists_isProperEdgeColoring]
  exact exists_congr fun _ ↦ hG.isAcyclicEdgeColoring_iff_isProperEdgeColoring

/-- Every graph with finitely many edges is acyclically `G.edgeSet.ncard`-edge-colorable. -/
theorem isAcyclicEdgeColorable_ncard_edgeSet {G : SimpleGraph V} [Finite G.edgeSet] :
    G.IsAcyclicEdgeColorable G.edgeSet.ncard := by
  have hcol : G.IsAcyclicEdgeColoring (id : G.EdgeLabeling G.edgeSet) :=
    isAcyclicEdgeColoring_of_injective Function.injective_id
  simpa using hcol.isAcyclicEdgeColorable_of_finite

end IsAcyclicEdgeColorable

/-! ### Acyclic chromatic index -/

section AcyclicChromaticIndex

variable {V W : Type*} {G H : SimpleGraph V}

/-- The *acyclic chromatic index* $a'(G) \in \mathbb{N} \cup \{\infty\}$ of a simple graph `G`,
defined as the infimum of all `k : ℕ` for which `G` admits an acyclic `k`-edge-coloring. -/
noncomputable def acyclicChromaticIndex (G : SimpleGraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred G.IsAcyclicEdgeColorable, (n : ℕ∞)

/-- Definitional expansion of `SimpleGraph.acyclicChromaticIndex`. -/
lemma acyclicChromaticIndex_def (G : SimpleGraph V) :
    G.acyclicChromaticIndex = ⨅ n ∈ Set.ofPred G.IsAcyclicEdgeColorable, (n : ℕ∞) := by
  rfl

/-- When `G` is acyclically `k`-edge-colorable for some `k : ℕ`, `G.acyclicChromaticIndex` equals
the natural-number infimum `sInf {n : ℕ | G.IsAcyclicEdgeColorable n}`. -/
theorem IsAcyclicEdgeColorable.acyclicChromaticIndex_eq_sInf {k : ℕ}
    (hk : G.IsAcyclicEdgeColorable k) :
    G.acyclicChromaticIndex = sInf {n : ℕ | G.IsAcyclicEdgeColorable n} := by
  rw [ENat.natCast_sInf ⟨k, hk⟩, acyclicChromaticIndex]

/-- If `G` is acyclically `k`-edge-colorable, then `G.acyclicChromaticIndex ≤ k`. -/
theorem IsAcyclicEdgeColorable.acyclicChromaticIndex_le {k : ℕ}
    (hk : G.IsAcyclicEdgeColorable k) : G.acyclicChromaticIndex ≤ k := by
  rw [hk.acyclicChromaticIndex_eq_sInf]
  exact Nat.cast_le.mpr (Nat.sInf_le hk)

/-- `G.acyclicChromaticIndex ≠ ⊤` if and only if `G` is acyclically `k`-edge-colorable for some
`k : ℕ`. -/
theorem acyclicChromaticIndex_ne_top_iff_exists :
    G.acyclicChromaticIndex ≠ ⊤ ↔ ∃ k : ℕ, G.IsAcyclicEdgeColorable k := by
  simp [acyclicChromaticIndex]

/-- Lower-bound characterization of `SimpleGraph.acyclicChromaticIndex`. -/
theorem le_acyclicChromaticIndex_iff {k : ℕ} :
    (k : ℕ∞) ≤ G.acyclicChromaticIndex ↔ ∀ m : ℕ, G.IsAcyclicEdgeColorable m → k ≤ m := by
  simp [acyclicChromaticIndex]

/-- Upper-bound threshold characterization: `G.acyclicChromaticIndex ≤ k` if and only if `G` is
acyclically `k`-edge-colorable. -/
theorem acyclicChromaticIndex_le_iff_isAcyclicEdgeColorable {k : ℕ} :
    G.acyclicChromaticIndex ≤ k ↔ G.IsAcyclicEdgeColorable k := by
  refine ⟨fun h ↦ ?_, IsAcyclicEdgeColorable.acyclicChromaticIndex_le⟩
  have hne : G.acyclicChromaticIndex ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ := acyclicChromaticIndex_ne_top_iff_exists.mp hne
  rw [hm.acyclicChromaticIndex_eq_sInf, Nat.cast_le] at h
  have hmem : G.IsAcyclicEdgeColorable (sInf {n : ℕ | G.IsAcyclicEdgeColorable n}) :=
    Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | G.IsAcyclicEdgeColorable n}.Nonempty)
  exact hmem.mono h

/-- `G.acyclicChromaticIndex = k + 1` iff `G` is acyclically `(k + 1)`-edge-colorable and not
acyclically `k`-edge-colorable. -/
theorem acyclicChromaticIndex_eq_add_one_iff {k : ℕ} :
    G.acyclicChromaticIndex = k + 1 ↔
      G.IsAcyclicEdgeColorable (k + 1) ∧ ¬ G.IsAcyclicEdgeColorable k := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top k), ← not_le,
    acyclicChromaticIndex_le_iff_isAcyclicEdgeColorable, ← Nat.cast_add_one,
    acyclicChromaticIndex_le_iff_isAcyclicEdgeColorable]

/-- Any acyclically `k`-edge-colorable graph is acyclically
`G.acyclicChromaticIndex.toNat`-edge-colorable. -/
theorem IsAcyclicEdgeColorable.isAcyclicEdgeColorable_toNat {k : ℕ}
    (hk : G.IsAcyclicEdgeColorable k) :
    G.IsAcyclicEdgeColorable G.acyclicChromaticIndex.toNat := by
  have hmem : G.IsAcyclicEdgeColorable (sInf {n : ℕ | G.IsAcyclicEdgeColorable n}) :=
    Nat.sInf_mem (⟨k, hk⟩ : {n : ℕ | G.IsAcyclicEdgeColorable n}.Nonempty)
  rwa [hk.acyclicChromaticIndex_eq_sInf, ENat.toNat_natCast]

/-- Whenever `G.acyclicChromaticIndex ≠ ⊤`, `G` is acyclically
`G.acyclicChromaticIndex.toNat`-edge-colorable. -/
theorem isAcyclicEdgeColorable_toNat_of_ne_top (h : G.acyclicChromaticIndex ≠ ⊤) :
    G.IsAcyclicEdgeColorable G.acyclicChromaticIndex.toNat :=
  let ⟨_, hk⟩ := acyclicChromaticIndex_ne_top_iff_exists.mp h
  hk.isAcyclicEdgeColorable_toNat

/-- The chromatic index `G.lineGraph.chromaticNumber` is at most the acyclic chromatic index
`G.acyclicChromaticIndex`. -/
theorem chromaticNumber_lineGraph_le_acyclicChromaticIndex :
    G.lineGraph.chromaticNumber ≤ G.acyclicChromaticIndex := by
  rw [acyclicChromaticIndex]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro k hk
  exact hk.colorable_lineGraph.chromaticNumber_le

/-- For every locally finite vertex `v`, `G.degree v ≤ G.acyclicChromaticIndex`. -/
theorem degree_le_acyclicChromaticIndex (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : (G.degree v : ℕ∞) ≤ G.acyclicChromaticIndex :=
  (G.degree_le_chromaticNumber_lineGraph v).trans
    G.chromaticNumber_lineGraph_le_acyclicChromaticIndex

/-- For every finite graph `G`, `G.maxDegree ≤ G.acyclicChromaticIndex`. -/
theorem maxDegree_le_acyclicChromaticIndex (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : (G.maxDegree : ℕ∞) ≤ G.acyclicChromaticIndex :=
  G.maxDegree_le_chromaticNumber_lineGraph.trans
    G.chromaticNumber_lineGraph_le_acyclicChromaticIndex

/-- Passing to a spanning subgraph cannot increase the acyclic chromatic index: if `H ≤ G`, then
`H.acyclicChromaticIndex ≤ G.acyclicChromaticIndex`. -/
@[gcongr]
theorem acyclicChromaticIndex_mono (h : H ≤ G) :
    H.acyclicChromaticIndex ≤ G.acyclicChromaticIndex := by
  rw [acyclicChromaticIndex, acyclicChromaticIndex]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro k hk
  exact (hk.mono_graph h).acyclicChromaticIndex_le

/-- Graph isomorphisms preserve the acyclic chromatic index. -/
theorem Iso.acyclicChromaticIndex_eq {G' : SimpleGraph W} (e : G ≃g G') :
    G.acyclicChromaticIndex = G'.acyclicChromaticIndex := by
  refine le_antisymm ?_ ?_
  · rw [acyclicChromaticIndex, acyclicChromaticIndex]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact (e.isAcyclicEdgeColorable_iff.mpr hk).acyclicChromaticIndex_le
  · rw [acyclicChromaticIndex, acyclicChromaticIndex]
    simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro k hk
    exact (e.isAcyclicEdgeColorable_iff.mp hk).acyclicChromaticIndex_le

/-- `G.acyclicChromaticIndex = 0` if and only if `G = ⊥`. -/
@[simp]
theorem acyclicChromaticIndex_eq_zero_iff : G.acyclicChromaticIndex = 0 ↔ G = ⊥ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, acyclicChromaticIndex_le_iff_isAcyclicEdgeColorable,
    isAcyclicEdgeColorable_zero_iff]

/-- The edgeless graph `⊥` has acyclic chromatic index `0`. -/
@[simp]
theorem acyclicChromaticIndex_bot : (⊥ : SimpleGraph V).acyclicChromaticIndex = 0 :=
  acyclicChromaticIndex_eq_zero_iff.mpr rfl

/-- Every graph on a subsingleton vertex type has acyclic chromatic index `0`. -/
theorem acyclicChromaticIndex_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.acyclicChromaticIndex = 0 :=
  acyclicChromaticIndex_eq_zero_iff.mpr (Subsingleton.elim G ⊥)

/-- On any graph with finitely many edges, `G.acyclicChromaticIndex ≤ G.edgeSet.ncard`. -/
theorem acyclicChromaticIndex_le_ncard_edgeSet [Finite G.edgeSet] :
    G.acyclicChromaticIndex ≤ G.edgeSet.ncard :=
  (isAcyclicEdgeColorable_ncard_edgeSet (G := G)).acyclicChromaticIndex_le

/-- On any graph with finitely many edges, `G.acyclicChromaticIndex ≠ ⊤`. -/
theorem acyclicChromaticIndex_ne_top_of_finite_edgeSet [Finite G.edgeSet] :
    G.acyclicChromaticIndex ≠ ⊤ :=
  (acyclicChromaticIndex_le_ncard_edgeSet.trans_lt (ENat.natCast_lt_top _)).ne

/-- On any graph with a finite vertex type, `G.acyclicChromaticIndex ≠ ⊤`. -/
theorem acyclicChromaticIndex_ne_top_of_finite [Finite V] (G : SimpleGraph V) :
    G.acyclicChromaticIndex ≠ ⊤ :=
  acyclicChromaticIndex_ne_top_of_finite_edgeSet

/-- On any acyclic graph (forest), the acyclic chromatic index equals the chromatic index
`G.lineGraph.chromaticNumber`. -/
theorem IsAcyclic.acyclicChromaticIndex_eq_chromaticNumber_lineGraph (hG : G.IsAcyclic) :
    G.acyclicChromaticIndex = G.lineGraph.chromaticNumber := by
  refine le_antisymm ?_ G.chromaticNumber_lineGraph_le_acyclicChromaticIndex
  rw [SimpleGraph.chromaticNumber, acyclicChromaticIndex]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro k hk
  exact (hG.isAcyclicEdgeColorable_iff_colorable_lineGraph.mpr hk).acyclicChromaticIndex_le

end AcyclicChromaticIndex

/-! ### Fiamčík's Acyclic Edge-Coloring Conjecture -/

section Conjecture

/-- **Fiamčík's Acyclic Edge-Coloring Conjecture** (also conjectured independently by
Alon, Sudakov, and Zaks): every finite simple graph `G` has acyclic chromatic index
`G.acyclicChromaticIndex ≤ G.maxDegree + 2`. -/
def FiamcikAcyclicEdgeColoringConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.acyclicChromaticIndex ≤ G.maxDegree + 2

/-- Definitional expansion of `SimpleGraph.FiamcikAcyclicEdgeColoringConjecture`. -/
lemma fiamcikAcyclicEdgeColoringConjecture_def :
    FiamcikAcyclicEdgeColoringConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.acyclicChromaticIndex ≤ G.maxDegree + 2 := by
  rfl

/-- Universe-polymorphic characterization of `FiamcikAcyclicEdgeColoringConjecture` across all
finite vertex types. -/
theorem fiamcikAcyclicEdgeColoringConjecture_iff_forall_fintype.{u} :
    FiamcikAcyclicEdgeColoringConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.acyclicChromaticIndex ≤ G.maxDegree + 2 := by
  constructor
  · intro hconj V _ G _
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.toEmbedding
    have instH : DecidableRel H.Adj := Classical.decRel H.Adj
    have hiso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    rw [← hiso.acyclicChromaticIndex_eq, ← hiso.maxDegree_eq]
    exact hconj (Fintype.card V) H
  · intro h n G _
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let H : SimpleGraph (ULift.{u} (Fin n)) := G.comap e.toEmbedding
    have instH : DecidableRel H.Adj := Classical.decRel H.Adj
    have hiso : H ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    rw [← hiso.acyclicChromaticIndex_eq, ← hiso.maxDegree_eq]
    exact h H

/-- Equivalence between `FiamcikAcyclicEdgeColoringConjecture` and acyclic
`(Δ(G) + 2)`-edge-colorability for all finite simple graphs. -/
theorem fiamcikAcyclicEdgeColoringConjecture_iff_forall_isAcyclicEdgeColorable :
    FiamcikAcyclicEdgeColoringConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsAcyclicEdgeColorable (G.maxDegree + 2) := by
  refine forall₂_congr fun n G ↦ forall_congr' fun _ ↦ ?_
  simpa [Nat.cast_add] using
    acyclicChromaticIndex_le_iff_isAcyclicEdgeColorable (G := G) (k := G.maxDegree + 2)

/-- Conditional consequence of Fiamčík's conjecture for any finite simple graph `G`. -/
theorem FiamcikAcyclicEdgeColoringConjecture.acyclicChromaticIndex_le
    (hconj : FiamcikAcyclicEdgeColoringConjecture) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.acyclicChromaticIndex ≤ G.maxDegree + 2 :=
  fiamcikAcyclicEdgeColoringConjecture_iff_forall_fintype.mp hconj G

end Conjecture

/-! ### Non-vacuity, sharpness, and separation witnesses -/

section Witnesses

/-- Every `3`-edge-coloring of `K_3` uses only `3` colors and every proper `3`-edge-coloring is
acyclic; in particular `a'(K_3) = 3`. -/
theorem isAcyclicEdgeColoring_topFinThree :
    (⊤ : SimpleGraph (Fin 3)).IsAcyclicEdgeColoring topFinThreeEdgeColoring := by
  refine isAcyclicEdgeColoring_iff_forall_isCycle_exists_three.mpr
    ⟨isProperEdgeColoring_topFinThree, fun v p hp ↦ ?_⟩
  have hlen : 3 ≤ p.edgeList.length := by simpa using hp.three_le_length
  have hnodup : p.edgeList.Nodup := by
    have hedg := hp.edges_nodup
    rw [← Walk.edgeList_map_val] at hedg
    exact hedg.of_map Subtype.val
  have hinj : Function.Injective topFinThreeEdgeColoring := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    simp only [mem_edgeSet, top_adj] at he₁ he₂
    change -(a + b) = -(c + d) at hcol
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [Sym2.eq_swap]
  exact ⟨p.edgeList[0], List.getElem_mem _, p.edgeList[1], List.getElem_mem _,
    p.edgeList[2], List.getElem_mem _,
    fun h ↦ (hnodup.getElem_inj_iff.not.mpr (by decide)) (hinj h),
    fun h ↦ (hnodup.getElem_inj_iff.not.mpr (by decide)) (hinj h),
    fun h ↦ (hnodup.getElem_inj_iff.not.mpr (by decide)) (hinj h)⟩

/-- Exact evaluation on `K_3`: `(⊤ : SimpleGraph (Fin 3)).acyclicChromaticIndex = 3`. -/
theorem acyclicChromaticIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).acyclicChromaticIndex = 3 := by
  refine le_antisymm
    isAcyclicEdgeColoring_topFinThree.isAcyclicEdgeColorable.acyclicChromaticIndex_le ?_
  rw [← chromaticNumber_lineGraph_top_fin_three]
  exact chromaticNumber_lineGraph_le_acyclicChromaticIndex

/-- Explicit proper `2`-edge-coloring of `cycleGraph 4` (`0-1` and `2-3` receive `0`; `1-2` and
`3-0` receive `1`). -/
private def cycleGraphFourProperColoring : (cycleGraph 4).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      then 0 else 1)
    (fun u v _ ↦ by fin_cases u <;> fin_cases v <;> decide)

/-- Explicit acyclic `3`-edge-coloring of `cycleGraph 4` (`0-1` and `2-3` receive `0`, `1-2`
receives `1`, and `3-0` receives `2`). -/
private def cycleGraphFourAcyclicColoring : (cycleGraph 4).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk
    (fun u v _ ↦
      if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1
      else if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 2
      else 0)
    (fun u v _ ↦ by fin_cases u <;> fin_cases v <;> decide)

private lemma isAcyclicEdgeColoring_cycleGraphFour :
    (cycleGraph 4).IsAcyclicEdgeColoring cycleGraphFourAcyclicColoring := by
  refine isAcyclicEdgeColoring_iff.mpr ⟨?_, fun a b ↦ ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;>
      first
      | exact absurd h₁ (by decide)
      | exact absurd h₂ (by decide)
      | exact rfl
      | (exfalso; simp_all [cycleGraphFourAcyclicColoring, EdgeLabeling.mk])
  · let f₀₁ : Fin 4 → ℕ := fun i ↦ i.val
    let f₀₂ : Fin 4 → ℕ := fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
    let f₁₂ : Fin 4 → ℕ := fun i ↦ i.val
    have hdecide : ∀ (a b : Fin 3) (f : Fin 4 → ℕ),
        (∀ v u w : Fin 4,
          ((cycleGraphFourAcyclicColoring.labelGraph a ⊔
              cycleGraphFourAcyclicColoring.labelGraph b).Adj v u →
            (cycleGraphFourAcyclicColoring.labelGraph a ⊔
              cycleGraphFourAcyclicColoring.labelGraph b).Adj v w →
            f u ≤ f v → f w ≤ f v → u = w)) →
        (cycleGraphFourAcyclicColoring.labelGraph a ⊔
          cycleGraphFourAcyclicColoring.labelGraph b).IsAcyclic :=
      fun _ _ f h ↦ isAcyclic_of_forall_adj_le_eq f h
    fin_cases a <;> fin_cases b
    · exact hdecide 0 0 f₀₁ (by decide)
    · exact hdecide 0 1 f₀₁ (by decide)
    · exact hdecide 0 2 f₀₂ (by decide)
    · exact hdecide 1 0 f₀₁ (by decide)
    · exact hdecide 1 1 f₁₂ (by decide)
    · exact hdecide 1 2 f₁₂ (by decide)
    · exact hdecide 2 0 f₀₂ (by decide)
    · exact hdecide 2 1 f₁₂ (by decide)
    · exact hdecide 2 2 f₁₂ (by decide)

/-- The $4$-cycle `cycleGraph 4` is not acyclically `2`-edge-colorable. -/
theorem not_isAcyclicEdgeColorable_cycleGraph_four_two :
    ¬ (cycleGraph 4).IsAcyclicEdgeColorable 2 := by
  rintro ⟨c, hc⟩
  obtain ⟨e₁, _, e₂, _, e₃, _, h12, h13, h23⟩ :=
    hc.exists_three_colors_of_isCycle (cycleGraph.isCycle_cycle (n := 1))
  have hv₁ := (c e₁).isLt
  have hv₂ := (c e₂).isLt
  have hv₃ := (c e₃).isLt
  have h12' : (c e₁).val ≠ (c e₂).val := fun h ↦ h12 (Fin.ext h)
  have h13' : (c e₁).val ≠ (c e₃).val := fun h ↦ h13 (Fin.ext h)
  have h23' : (c e₂).val ≠ (c e₃).val := fun h ↦ h23 (Fin.ext h)
  omega

/-- Exact evaluation on `cycleGraph 4`: `(cycleGraph 4).acyclicChromaticIndex = 3`. -/
theorem acyclicChromaticIndex_cycleGraph_four :
    (cycleGraph 4).acyclicChromaticIndex = 3 := by
  rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl, acyclicChromaticIndex_eq_add_one_iff]
  exact ⟨isAcyclicEdgeColoring_cycleGraphFour.isAcyclicEdgeColorable,
    not_isAcyclicEdgeColorable_cycleGraph_four_two⟩

/-- Exact evaluation of the chromatic index of `cycleGraph 4`:
`(cycleGraph 4).lineGraph.chromaticNumber = 2`. -/
theorem chromaticNumber_lineGraph_cycleGraph_four :
    (cycleGraph 4).lineGraph.chromaticNumber = 2 := by
  have hprop : (cycleGraph 4).IsProperEdgeColoring cycleGraphFourProperColoring := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;>
      first
      | exact absurd h₁ (by decide)
      | exact absurd h₂ (by decide)
      | exact rfl
      | (exfalso; simp_all [cycleGraphFourProperColoring, EdgeLabeling.mk])
  have hle : (cycleGraph 4).lineGraph.chromaticNumber ≤ 2 :=
    (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
      ⟨cycleGraphFourProperColoring, hprop⟩).chromaticNumber_le
  have hdeg : (cycleGraph 4).degree (0 : Fin 4) = 2 := by decide
  have hge : (2 : ℕ∞) ≤ (cycleGraph 4).lineGraph.chromaticNumber := by
    simpa [hdeg] using (cycleGraph 4).degree_le_chromaticNumber_lineGraph 0
  exact le_antisymm hle hge

/-- Strict separation between chromatic index and acyclic chromatic index on `cycleGraph 4`:
`χ'(C_4) = 2 < 3 = a'(C_4)`. -/
theorem chromaticNumber_lineGraph_cycleGraph_four_lt_acyclicChromaticIndex :
    (cycleGraph 4).lineGraph.chromaticNumber < (cycleGraph 4).acyclicChromaticIndex := by
  rw [chromaticNumber_lineGraph_cycleGraph_four, acyclicChromaticIndex_cycleGraph_four]
  decide

private def topFinFourBichromaticCycle : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 3)
    (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 3 1)
      (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
        (Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 0) Walk.nil)))

/-- The proper `3`-edge-coloring `topFinFourEdgeColoring` of `K_4` is not acyclic (`0-3-1-2-0` forms
a `(0, 1)`-bichromatic cycle), separating proper and acyclic edge colorings on `K_4`. -/
theorem not_isAcyclicEdgeColoring_topFinFour :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsAcyclicEdgeColoring topFinFourEdgeColoring := by
  intro hc
  have hp : topFinFourBichromaticCycle.IsCycle :=
    { edges_nodup := by decide
      ne_nil := by simp [topFinFourBichromaticCycle]
      support_nodup := by decide }
  refine (isAcyclicEdgeColoring_iff_forall_isCycle.mp hc).2 topFinFourBichromaticCycle hp
    ⟨0, 1, fun e he ↦ ?_⟩
  rcases e with ⟨e, heG⟩
  rw [Walk.mem_edgeList_iff] at he
  simp only [topFinFourBichromaticCycle, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · left; rfl
  · right; rfl
  · left; rfl
  · right; rfl

/-- Explicit proper `2`-edge-coloring of `pathGraph 4` (`0-1 ↦ 0`, `1-2 ↦ 1`, `2-3 ↦ 0`). -/
private def pathGraphFourEdgeColoring : (pathGraph 4).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk
    (fun u v _ ↦ if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1 else 0)
    (fun u v _ ↦ by fin_cases u <;> fin_cases v <;> decide)

/-- Exact evaluation on the acyclic path `pathGraph 4`:
`(pathGraph 4).acyclicChromaticIndex = 2`. -/
theorem acyclicChromaticIndex_pathGraph_four :
    (pathGraph 4).acyclicChromaticIndex = 2 := by
  have hprop : (pathGraph 4).IsProperEdgeColoring pathGraphFourEdgeColoring := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;>
      first
      | exact absurd h₁ (by decide)
      | exact absurd h₂ (by decide)
      | exact rfl
      | (exfalso; simp_all [pathGraphFourEdgeColoring, EdgeLabeling.mk])
  have hacyc : (pathGraph 4).IsAcyclicEdgeColoring pathGraphFourEdgeColoring :=
    (isAcyclic_pathGraph 4).isAcyclicEdgeColoring_of_isProperEdgeColoring hprop
  have hdeg : (pathGraph 4).degree (1 : Fin 4) = 2 := by decide
  have h2 : (2 : ℕ∞) ≤ (pathGraph 4).acyclicChromaticIndex := by
    simpa [hdeg] using (pathGraph 4).degree_le_acyclicChromaticIndex 1
  exact le_antisymm hacyc.isAcyclicEdgeColorable.acyclicChromaticIndex_le h2

end Witnesses

end SimpleGraph
