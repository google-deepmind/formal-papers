module

public import PaperLib.Combinatorics.SimpleGraph.InducedForest.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Induced-Forest Gluing, the Albertson–Berman Conjecture, and the Planar Induced-Forest Constant

This file proves the connected-intersection union theorem for induced forests
(`PaperLib.SimpleGraph.IsInducedForest.union_of_preconnected_inter`) together with its disjoint,
subsingleton-overlap, and edge-overlap corollaries and sharpness counterexamples on `cycleGraph 4`
and `completeGraph (Fin 3)`. It also formulates the open Albertson–Berman conjecture
(`PaperLib.SimpleGraph.AlbertsonBermanConjecture`) across equivalent topological, straight-line
(Fáry), Kuratowski, and Wagner planarity models, and defines the optimal planar induced-forest
constant (`PaperLib.SimpleGraph.planarInducedForestConstant`) with unconditional bounds
`1 / 5 ≤ planarInducedForestConstant ≤ 1 / 2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.SimpleGraph.AlbertsonBermanConjecture`: the open conjecture that every finite planar
  simple graph `G` on `V` satisfies `|V| / 2 ≤ inducedForestNum G`.
- `PaperLib.SimpleGraph.planarInducedForestConstant`: the infimum of `inducedForestNum G / |V|`
  over all nonempty finite topologically planar simple graphs `G`.

## Main results

- `PaperLib.SimpleGraph.IsInducedForest.union_of_preconnected_inter`,
  `PaperLib.SimpleGraph.IsInducedForest.union_of_disjoint`,
  `PaperLib.SimpleGraph.IsInducedForest.union_of_subsingleton_inter`,
  `PaperLib.SimpleGraph.IsInducedForest.union_of_pair_inter_adj`: gluing theorems for induced
  forests with preconnected overlap and no cross-edges.
- `PaperLib.SimpleGraph.isInducedForest_cycleGraph_four_triple_left`,
  `PaperLib.SimpleGraph.isInducedForest_cycleGraph_four_triple_right`,
  `PaperLib.SimpleGraph.not_preconnected_cycleGraph_four_inter_triples`,
  `PaperLib.SimpleGraph.not_adj_cycleGraph_four_sdiff_triples`,
  `PaperLib.SimpleGraph.not_isInducedForest_cycleGraph_four_union_triples`,
  `PaperLib.SimpleGraph.preconnected_completeGraph_fin_three_inter_pairs`,
  `PaperLib.SimpleGraph.not_isInducedForest_completeGraph_fin_three_union_pairs`,
  `PaperLib.SimpleGraph.not_isInducedForest_completeGraph_fin_three_union_disjoint`: sharpness
  counterexamples on `C_4` and `K_3`.
- `PaperLib.SimpleGraph.albertsonBermanConjecture_iff_nat`,
  `PaperLib.SimpleGraph.AlbertsonBermanConjecture.apply_of_finite`,
  `PaperLib.SimpleGraph.AlbertsonBermanConjecture.natCard_le_two_mul_inducedForestNum`,
  `PaperLib.SimpleGraph.albertsonBermanConjecture_iff_isWagnerPlanar`,
  `PaperLib.SimpleGraph.albertsonBermanConjecture_iff_isKuratowskiPlanar`,
  `PaperLib.SimpleGraph.albertsonBermanConjecture_iff_isStraightLinePlanar`: division-free,
  universe-polymorphic, and planarity-model equivalences for the Albertson–Berman conjecture.
- `PaperLib.SimpleGraph.planarInducedForestConstant_le_of_isTopologicallyPlanar`,
  `PaperLib.SimpleGraph.one_fifth_le_planarInducedForestConstant`,
  `PaperLib.SimpleGraph.planarInducedForestConstant_le_one_half`,
  `PaperLib.SimpleGraph.albertsonBermanConjecture_iff_planarInducedForestConstant_eq_one_half`,
  `PaperLib.SimpleGraph.inducedForestNum_disjointCliqueFour`: universal density bounds
  `1 / 5 ≤ planarInducedForestConstant ≤ 1 / 2` and arbitrarily large `k * K_4` witnesses.

## References

- M. O. Albertson and D. M. Berman, *A conjecture on planar graphs*, in *Graph Theory and Related
  Topics* (J. A. Bondy and U. S. R. Murty, eds.), Academic Press, 1979, p. 357.
- O. V. Borodin, *On acyclic colorings of planar graphs*, Discrete Mathematics **25** (1979),
  DOI `10.1016/0012-365x(79)90077-3`.
- J. Akiyama and M. Watanabe, *Maximum induced forests of planar graphs*, Graphs and Combinatorics
  **3** (1987), DOI `10.1007/bf01788541`.
- N. Alon, D. Mubayi, and R. Thomas, *Large induced forests in sparse graphs*, Journal of Graph
  Theory **38** (2001), DOI `10.1002/jgt.1028`.
- M. R. Salavatipour, *Large Induced Forests in Triangle-Free Planar Graphs*, Graphs and
  Combinatorics **22** (2006), DOI `10.1007/s00373-006-0642-7`.
- R. Diestel, *Graph Theory*, Springer, 2017, DOI `10.1007/978-3-662-53622-3`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2008,
  DOI `10.1007/978-1-84628-970-5`.
* Heejae Jung, *A 15/31 Counterexample Family to the Albertson-Berman Conjecture*,
  arXiv:2608.17350 (2026) (source licensed under CC BY 4.0).

## Tags

graph theory, induced forest, acyclic subgraph, planar graph, Albertson-Berman conjecture
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Connected-Intersection Induced-Forest Gluing -/

section Gluing

variable {V : Type*} {G : SimpleGraph V}

private lemma isCycle_induce_of_isCycle {S : Set V} {u : V} {w : G.Walk u u}
    (hw : w.IsCycle) (hmem : ∀ x ∈ w.support, x ∈ S) : (w.induce S hmem).IsCycle := by
  let f : G.induce S →g G := (Embedding.induce S).toHom
  have hmap : (w.induce S hmem).map f = w := w.map_induce hmem
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · have hedges : (w.induce S hmem).edges.map (Sym2.map f) = w.edges := by
      rw [← Walk.edges_map, hmap]; rfl
    exact List.Nodup.of_map _ (hedges ▸ hw.edges_nodup)
  · intro hnil
    have hwnil : w = .nil := by rw [← hmap, hnil]; rfl
    exact hw.ne_nil hwnil
  · have hsupp : (w.induce S hmem).support.tail.map f = w.support.tail := by
      rw [List.map_tail, ← Walk.support_map, hmap]; rfl
    exact List.Nodup.of_map _ (hsupp ▸ hw.support_nodup)

private lemma isPath_induce_of_isPath {S : Set V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hmem : ∀ x ∈ p.support, x ∈ S) : (p.induce S hmem).IsPath := by
  let f : G.induce S →g G := (Embedding.induce S).toHom
  rw [Walk.isPath_def]
  have hsupp : (p.induce S hmem).support.map f = p.support := by
    rw [← Walk.support_map, p.map_induce hmem]; rfl
  exact List.Nodup.of_map _ (hsupp ▸ hp.support_nodup)

private lemma eq_of_mem_takeUntil_of_mem_dropUntil [DecidableEq V] {a b x : V} {p : G.Walk a b}
    (hp : p.IsPath) (hx : x ∈ p.support) {z : V}
    (h1 : z ∈ (p.takeUntil x hx).support) (h2 : z ∈ (p.dropUntil x hx).support) : z = x := by
  by_contra hzx
  have hnd := hp.support_nodup
  rw [← Walk.take_spec p hx, Walk.support_append, List.nodup_append] at hnd
  have htail : z ∈ (p.dropUntil x hx).support.tail := by
    cases hq : p.dropUntil x hx with
    | nil => rw [hq, Walk.support_nil, List.mem_singleton] at h2; exact (hzx h2).elim
    | cons _ _ =>
      rw [hq, Walk.support_cons, List.mem_cons] at h2
      simpa [hq] using h2.resolve_left hzx
  exact hnd.2.2 z h1 z htail rfl

private lemma exists_prefix_to_inter {S₁ S₂ : Set V}
    (hcross : ∀ ⦃x y : V⦄, x ∈ S₁ \ S₂ → y ∈ S₂ \ S₁ → ¬ G.Adj x y)
    {u v : V} (q : G.Walk u v) (hu : u ∉ S₁) (hv : v ∈ S₁)
    (hU : ∀ z ∈ q.support, z ∈ S₁ ∪ S₂) :
    ∃ (x : V) (r : G.Walk u x), x ∈ S₁ ∩ S₂ ∧ r.IsPath ∧
      ∀ z ∈ r.support, z ∈ q.support ∧ z ∈ S₂ := by
  classical
  induction q with
  | nil => exact (hu hv).elim
  | @cons u w v hadj q' ih =>
    have hu2 : u ∈ S₂ \ S₁ := ⟨(hU u (Walk.start_mem_support _)).resolve_left hu, hu⟩
    by_cases hw : w ∈ S₁
    · have hw2 : w ∈ S₂ := by_contra fun hw2 ↦ hcross ⟨hw, hw2⟩ hu2 hadj.symm
      refine ⟨w, .cons hadj .nil, ⟨hw, hw2⟩, hadj.isPath_toWalk, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨Walk.start_mem_support _, hu2.1⟩
      · exact ⟨List.mem_cons_of_mem _ (Walk.start_mem_support _), hw2⟩
    · obtain ⟨x, r', hx, _, hr'⟩ :=
        ih hw hv (fun z hz ↦ hU z (List.mem_cons_of_mem _ hz))
      let p := (Walk.cons hadj r').toPath
      refine ⟨x, p.val, hx, p.property, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp (Walk.support_toPath_subset_support (Walk.cons hadj r') hz) with
        rfl | hzr'
      · exact ⟨Walk.start_mem_support _, hu2.1⟩
      · exact ⟨List.mem_cons_of_mem _ (hr' z hzr').1, (hr' z hzr').2⟩

/-- **Connected-intersection forest union theorem**: if `S₁` and `S₂` are induced forests of `G`,
their overlap induces a preconnected subgraph `G.induce (S₁ ∩ S₂)`, and there are no edges of `G`
between `S₁ \ S₂` and `S₂ \ S₁`, then `S₁ ∪ S₂` is an induced forest of `G`. -/
theorem IsInducedForest.union_of_preconnected_inter {S₁ S₂ : Set V}
    (h₁ : IsInducedForest G S₁) (h₂ : IsInducedForest G S₂)
    (hinter : (G.induce (S₁ ∩ S₂)).Preconnected)
    (hcross : ∀ ⦃x y : V⦄, x ∈ S₁ \ S₂ → y ∈ S₂ \ S₁ → ¬ G.Adj x y) :
    IsInducedForest G (S₁ ∪ S₂) := by
  classical
  rw [isInducedForest_iff] at h₁ h₂ ⊢
  intro u₀ c₀ hc₀
  let fU : G.induce (S₁ ∪ S₂) →g G := (Embedding.induce (S₁ ∪ S₂)).toHom
  let c := c₀.map fU
  have hc : c.IsCycle := hc₀.map Subtype.val_injective
  have hU : ∀ z ∈ c.support, z ∈ S₁ ∪ S₂ := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨w, _, rfl⟩
    exact w.property
  by_cases hsub₁ : ∀ z ∈ c.support, z ∈ S₁
  · exact h₁ (c.induce S₁ hsub₁) (isCycle_induce_of_isCycle hc hsub₁)
  by_cases hsub₂ : ∀ z ∈ c.support, z ∈ S₂
  · exact h₂ (c.induce S₂ hsub₂) (isCycle_induce_of_isCycle hc hsub₂)
  push Not at hsub₁ hsub₂
  obtain ⟨b, hb_supp, hb_not1⟩ := hsub₁
  obtain ⟨a, ha_supp, ha_not2⟩ := hsub₂
  have ha_1 : a ∈ S₁ := (hU a ha_supp).resolve_right ha_not2
  have hb_2 : b ∈ S₂ := (hU b hb_supp).resolve_left hb_not1
  have hba : b ≠ a := fun h ↦ hb_not1 (h ▸ ha_1)
  let c' : G.Walk a a := c.rotate a ha_supp
  have hc' : c'.IsCycle := hc.rotate ha_supp
  have hU' : ∀ z ∈ c'.support, z ∈ S₁ ∪ S₂ :=
    fun z hz ↦ hU z ((c.mem_support_rotate_iff a ha_supp).mp hz)
  have hb_c' : b ∈ c'.support := (c.mem_support_rotate_iff a ha_supp).mpr hb_supp
  cases hc'_eq : c' with
  | nil => exact hc'.ne_nil hc'_eq
  | @cons _ u₁ _ hadj₀ w₀ =>
    have hw₀ : w₀.IsPath := by
      rw [Walk.isPath_def]
      simpa [hc'_eq] using hc'.support_nodup
    have hb₀ : b ∈ w₀.support := by
      rw [hc'_eq, Walk.support_cons, List.mem_cons] at hb_c'
      exact hb_c'.resolve_left hba
    let q₁ : G.Walk b a := (Walk.cons hadj₀ (w₀.takeUntil b hb₀)).reverse
    let q₂ : G.Walk b a := w₀.dropUntil b hb₀
    have hq₁_U : ∀ z ∈ q₁.support, z ∈ S₁ ∪ S₂ := by
      intro z hz
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzt
      · exact Or.inl ha_1
      · exact hU' z (by
          rw [hc'_eq, Walk.support_cons]
          exact List.mem_cons_of_mem _ (w₀.support_takeUntil_subset_support hb₀ hzt))
    have hq₂_U : ∀ z ∈ q₂.support, z ∈ S₁ ∪ S₂ := fun z hz ↦ hU' z (by
      rw [hc'_eq, Walk.support_cons]
      exact List.mem_cons_of_mem _ (w₀.support_dropUntil_subset_support hb₀ hz))
    obtain ⟨x₁, r₁, hx₁, hr₁_path, hr₁_sub⟩ :=
      exists_prefix_to_inter hcross q₁ hb_not1 ha_1 hq₁_U
    obtain ⟨x₂, r₂, hx₂, hr₂_path, hr₂_sub⟩ :=
      exists_prefix_to_inter hcross q₂ hb_not1 ha_1 hq₂_U
    have hr_inter : ∀ z, z ∈ r₁.support → z ∈ r₂.support → z = b := by
      intro z hz₁ hz₂
      have hzq₁ := (hr₁_sub z hz₁).1
      have hzq₂ := (hr₂_sub z hz₂).1
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hzq₁
      rcases hzq₁ with rfl | hzt
      · exact (ha_not2 (hr₁_sub z hz₁).2).elim
      · exact eq_of_mem_takeUntil_of_mem_dropUntil hw₀ hb₀ hzt hzq₂
    let P : G.Walk x₁ x₂ := r₁.reverse.append r₂
    have hP_path : P.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hr₁_path.reverse.support_nodup, hr₂_path.support_nodup.tail, fun z hz₁ _ hz₂ hzz ↦ ?_⟩
      subst hzz
      rw [Walk.support_reverse, List.mem_reverse] at hz₁
      have hzb := hr_inter z hz₁ (List.mem_of_mem_tail hz₂)
      subst hzb
      have hnd2 := hr₂_path.support_nodup
      cases r₂ with
      | nil => exact List.not_mem_nil hz₂
      | cons _ _ => exact (List.nodup_cons.mp hnd2).1 hz₂
    have hP_S₂ : ∀ z ∈ P.support, z ∈ S₂ := by
      intro z hz
      rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse] at hz
      rcases hz with hz₁ | hz₂
      · exact (hr₁_sub z hz₁).2
      · exact (hr₂_sub z (List.mem_of_mem_tail hz₂)).2
    let P₂ : (G.induce S₂).Walk ⟨x₁, hx₁.2⟩ ⟨x₂, hx₂.2⟩ := P.induce S₂ hP_S₂
    have hP₂_path : P₂.IsPath := isPath_induce_of_isPath hP_path hP_S₂
    let incl : G.induce (S₁ ∩ S₂) →g G.induce S₂ := ⟨fun u ↦ ⟨u.val, u.property.2⟩, fun h ↦ h⟩
    obtain ⟨Q₀⟩ := hinter ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    let Q₂ : (G.induce S₂).Path ⟨x₁, hx₁.2⟩ ⟨x₂, hx₂.2⟩ := (Q₀.map incl).toPath
    have heq_path : (⟨P₂, hP₂_path⟩ : (G.induce S₂).Path ⟨x₁, hx₁.2⟩ ⟨x₂, hx₂.2⟩) = Q₂ :=
      (h₂.subsingleton_path _ _).elim _ _
    have hb_P₂ : (⟨b, hb_2⟩ : S₂) ∈ P₂.support := by
      have hb_P : b ∈ P.support := by
        rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse]
        exact Or.inl r₁.start_mem_support
      let f₂ : G.induce S₂ →g G := (Embedding.induce S₂).toHom
      have hmap_P : P₂.support.map f₂ = P.support := by
        rw [← Walk.support_map, P.map_induce hP_S₂]; rfl
      rw [← hmap_P, List.mem_map] at hb_P
      rcases hb_P with ⟨w, hw, hwb⟩
      have hwb' : w = ⟨b, hb_2⟩ := Subtype.ext hwb
      exact hwb' ▸ hw
    have hb_Q₂ : (⟨b, hb_2⟩ : S₂) ∈ Q₂.val.support := by
      rwa [← congrArg Subtype.val heq_path]
    have hb_Q₀ := Walk.support_toPath_subset_support (Q₀.map incl) hb_Q₂
    rw [Walk.support_map, List.mem_map] at hb_Q₀
    rcases hb_Q₀ with ⟨w, _, hwb⟩
    have hbw : w.val = b := congrArg Subtype.val hwb
    exact hb_not1 (hbw ▸ w.property.1)

/-- Disjoint induced-forest union: the union of two disjoint induced forests with no edges between
them is an induced forest. -/
theorem IsInducedForest.union_of_disjoint {S₁ S₂ : Set V}
    (h₁ : IsInducedForest G S₁) (h₂ : IsInducedForest G S₂) (hdisj : Disjoint S₁ S₂)
    (hcross : ∀ ⦃x y : V⦄, x ∈ S₁ → y ∈ S₂ → ¬ G.Adj x y) :
    IsInducedForest G (S₁ ∪ S₂) :=
  h₁.union_of_preconnected_inter h₂
    (fun ⟨_, hx⟩ ↦ (Set.disjoint_left.mp hdisj hx.1 hx.2).elim)
    (fun _ _ hx hy ↦ hcross hx.1 hy.1)

/-- Subsingleton-overlap induced-forest union: if `S₁` and `S₂` are induced forests intersecting in
at most one vertex and having no cross-edges between `S₁ \ S₂` and `S₂ \ S₁`, then `S₁ ∪ S₂` is an
induced forest. -/
theorem IsInducedForest.union_of_subsingleton_inter {S₁ S₂ : Set V}
    (h₁ : IsInducedForest G S₁) (h₂ : IsInducedForest G S₂)
    (hinter : (S₁ ∩ S₂).Subsingleton)
    (hcross : ∀ ⦃x y : V⦄, x ∈ S₁ \ S₂ → y ∈ S₂ \ S₁ → ¬ G.Adj x y) :
    IsInducedForest G (S₁ ∪ S₂) :=
  h₁.union_of_preconnected_inter h₂
    (fun a b ↦ Subtype.ext (hinter a.property b.property) ▸ Reachable.refl a) hcross

/-- Edge-overlap induced-forest union: if `S₁` and `S₂` are induced forests with `S₁ ∩ S₂ ⊆ {u, v}`
such that `u = v ∨ G.Adj u v` whenever both `u, v ∈ S₁ ∩ S₂`, and with no cross-edges between
`S₁ \ S₂` and `S₂ \ S₁`, then `S₁ ∪ S₂` is an induced forest. -/
theorem IsInducedForest.union_of_pair_inter_adj {S₁ S₂ : Set V} {u v : V}
    (h₁ : IsInducedForest G S₁) (h₂ : IsInducedForest G S₂)
    (hsub : S₁ ∩ S₂ ⊆ {u, v})
    (hadj : u ∈ S₁ ∩ S₂ → v ∈ S₁ ∩ S₂ → u = v ∨ G.Adj u v)
    (hcross : ∀ ⦃x y : V⦄, x ∈ S₁ \ S₂ → y ∈ S₂ \ S₁ → ¬ G.Adj x y) :
    IsInducedForest G (S₁ ∪ S₂) := by
  refine h₁.union_of_preconnected_inter h₂ (fun a b ↦ ?_) hcross
  rcases hsub a.property with ha | ha <;> rcases hsub b.property with hb | hb
  · exact Subtype.ext (ha.trans hb.symm) ▸ Reachable.refl a
  · rcases hadj (ha ▸ a.property) (hb ▸ b.property) with huv | huv
    · exact Subtype.ext (ha.trans (huv.trans hb.symm)) ▸ Reachable.refl a
    · exact Adj.reachable (show G.Adj a.val b.val by rw [ha, hb]; exact huv)
  · rcases hadj (hb ▸ b.property) (ha ▸ a.property) with huv | huv
    · exact Subtype.ext (ha.trans (huv.symm.trans hb.symm)) ▸ Reachable.refl a
    · exact Adj.reachable (show G.Adj a.val b.val by rw [ha, hb]; exact huv.symm)
  · exact Subtype.ext (ha.trans hb.symm) ▸ Reachable.refl a

end Gluing

/-! ### 2. Hypothesis-Sharpness Counterexamples for Gluing -/

section GluingSharpness

/-- Sharpness setup on `cycleGraph 4`: `{0, 1, 2}` is an induced forest. -/
theorem isInducedForest_cycleGraph_four_triple_left :
    IsInducedForest (cycleGraph 4) ({0, 1, 2} : Set (Fin 4)) := by
  let f : (cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4)) →g pathGraph 4 :=
    { toFun := Subtype.val
      map_rel' := by
        rintro ⟨u, _⟩ ⟨v, hv⟩ huv
        change (cycleGraph 4).Adj u v at huv
        revert u v hv huv
        decide }
  exact (isAcyclic_pathGraph 4).comap f Subtype.val_injective

/-- Sharpness setup on `cycleGraph 4`: `{0, 2, 3}` is an induced forest. -/
theorem isInducedForest_cycleGraph_four_triple_right :
    IsInducedForest (cycleGraph 4) ({0, 2, 3} : Set (Fin 4)) := by
  have heq : ({0, 2, 3} : Set (Fin 4)) = ({1} : Set (Fin 4))ᶜ := by
    ext x; fin_cases x <;> decide
  let rot : cycleGraph 4 ≃g cycleGraph 4 :=
    { toFun := fun x ↦ x + 1
      invFun := fun x ↦ x - 1
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> decide }
  have himg : rot '' ({0}ᶜ : Set (Fin 4)) = ({1} : Set (Fin 4))ᶜ := by
    ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩; fin_cases y <;> simp_all [rot]
    · intro hx; refine ⟨x - 1, ?_, by simp [rot]⟩; fin_cases x <;> simp_all
  rw [heq, ← himg, Iso.isInducedForest_image_iff rot,
    isInducedForest_iff_isFeedbackVertexSet_compl, compl_compl]
  exact isFeedbackVertexSet_cycleGraph_four_singleton

/-- Sharpness of `hinter` on `cycleGraph 4`: the 2-vertex overlap `{0, 1, 2} ∩ {0, 2, 3} = {0, 2}`
induces a disconnected edgeless subgraph. -/
theorem not_preconnected_cycleGraph_four_inter_triples :
    ¬ ((cycleGraph 4).induce (({0, 1, 2} : Set (Fin 4)) ∩ {0, 2, 3})).Preconnected := by
  have hno : ∀ w : Fin 4, w ∈ ({0, 1, 2} : Set (Fin 4)) →
      w ∈ ({0, 2, 3} : Set (Fin 4)) → ¬ (cycleGraph 4).Adj 0 w := by decide
  intro hconn
  obtain ⟨p⟩ := hconn ⟨0, by simp, by simp⟩ ⟨2, by simp, by simp⟩
  cases p with
  | @cons _ w _ hadj _ => exact hno w.val w.property.1 w.property.2 hadj

/-- Sharpness setup on `cycleGraph 4`: `{0, 1, 2}` and `{0, 2, 3}` satisfy the no-cross-edge
hypothesis (`1` and `3` are nonadjacent in `cycleGraph 4`). -/
theorem not_adj_cycleGraph_four_sdiff_triples :
    ∀ ⦃x y : Fin 4⦄, x ∈ ({0, 1, 2} : Set (Fin 4)) \ {0, 2, 3} →
      y ∈ ({0, 2, 3} : Set (Fin 4)) \ {0, 1, 2} → ¬ (cycleGraph 4).Adj x y := by
  intro x y hx hy
  fin_cases x <;> fin_cases y <;> simp_all [cycleGraph_adj]

/-- Sharpness conclusion on `cycleGraph 4`: despite both `{0, 1, 2}` and `{0, 2, 3}` being induced
forests with no cross-edges, their union `{0, 1, 2} ∪ {0, 2, 3} = univ` is not an induced forest
because their 2-vertex overlap `{0, 2}` is disconnected. -/
theorem not_isInducedForest_cycleGraph_four_union_triples :
    ¬ IsInducedForest (cycleGraph 4) (({0, 1, 2} : Set (Fin 4)) ∪ {0, 2, 3}) := by
  have huniv : (({0, 1, 2} : Set (Fin 4)) ∪ {0, 2, 3}) = Set.univ := by
    ext x; fin_cases x <;> simp
  rw [huniv, isInducedForest_univ, ← isFeedbackVertexSet_empty]
  exact not_isFeedbackVertexSet_cycleGraph_four_empty

/-- Sharpness setup on `completeGraph (Fin 3)`: `{0, 1} ∩ {1, 2} = {1}` induces a preconnected
subgraph. -/
theorem preconnected_completeGraph_fin_three_inter_pairs :
    ((completeGraph (Fin 3)).induce (({0, 1} : Set (Fin 3)) ∩ {1, 2})).Preconnected := by
  intro u v
  have hu1 : u.val = 1 := by
    rcases u with ⟨a, ha₁, ha₂⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha₁ ha₂
    fin_cases a <;> simp_all
  have hv1 : v.val = 1 := by
    rcases v with ⟨b, hb₁, hb₂⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁ hb₂
    fin_cases b <;> simp_all
  exact Subtype.ext (hu1.trans hv1.symm) ▸ Reachable.refl u

/-- Sharpness of `hcross` on `completeGraph (Fin 3)` (1-vertex overlap): `{0, 1}` and `{1, 2}` are
induced forests with connected intersection `{1}`, yet `{0, 1} ∪ {1, 2}` is not an induced forest
due to the cross-edge `0 ~ 2`. -/
theorem not_isInducedForest_completeGraph_fin_three_union_pairs :
    ¬ IsInducedForest (completeGraph (Fin 3)) (({0, 1} : Set (Fin 3)) ∪ {1, 2}) := by
  have huniv : (({0, 1} : Set (Fin 3)) ∪ {1, 2}) = Set.univ := by
    ext x; fin_cases x <;> simp
  rw [huniv, isInducedForest_univ]
  intro hacyc
  exact hacyc.cliqueFree_three Finset.univ ⟨by decide, by simp⟩

/-- Sharpness of `hcross` on `completeGraph (Fin 3)` (disjoint sets): `{0, 1}` and `{2}` are
disjoint induced forests, yet `{0, 1} ∪ {2}` is not an induced forest due to cross-edges. -/
theorem not_isInducedForest_completeGraph_fin_three_union_disjoint :
    ¬ IsInducedForest (completeGraph (Fin 3)) (({0, 1} : Set (Fin 3)) ∪ {2}) := by
  have huniv : (({0, 1} : Set (Fin 3)) ∪ {2}) = Set.univ := by
    ext x; fin_cases x <;> simp
  rw [huniv, isInducedForest_univ]
  intro hacyc
  exact hacyc.cliqueFree_three Finset.univ ⟨by decide, by simp⟩

end GluingSharpness

/-! ### 3. Albertson--Berman Conjecture and Planarity Equivalences -/

section AlbertsonBerman

/-- **The Albertson--Berman Conjecture** (Albertson and Berman, *A conjecture on planar graphs*,
1979; open problem, formulated strictly as a `Prop` predicate): every finite planar simple graph
`G` on `V` admits an induced forest on at least half of its vertices, i.e.,
`|V| / 2 ≤ inducedForestNum G`. -/
def AlbertsonBermanConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsTopologicallyPlanar → (Fintype.card V : ℝ) / 2 ≤ (inducedForestNum G : ℝ)

/-- Definitional expansion of `PaperLib.SimpleGraph.AlbertsonBermanConjecture`. -/
theorem albertsonBermanConjecture_def :
    AlbertsonBermanConjecture =
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.IsTopologicallyPlanar → (Fintype.card V : ℝ) / 2 ≤ (inducedForestNum G : ℝ) := by
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.AlbertsonBermanConjecture`. -/
@[grind =]
theorem albertsonBermanConjecture_iff :
    AlbertsonBermanConjecture ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.IsTopologicallyPlanar → (Fintype.card V : ℝ) / 2 ≤ (inducedForestNum G : ℝ) := by
  rfl

private lemma div_two_le_iff_le_two_mul {a b : ℕ} :
    (a : ℝ) / 2 ≤ (b : ℝ) ↔ a ≤ 2 * b := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : (a : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp h'
  · have h' : (a : ℝ) ≤ ((2 * b : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h'
    linarith

/-- Division-free `ℕ` formulation of `PaperLib.SimpleGraph.AlbertsonBermanConjecture`:
`Fintype.card V ≤ 2 * inducedForestNum G` for every finite topologically planar graph `G`. -/
theorem albertsonBermanConjecture_iff_nat :
    AlbertsonBermanConjecture ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.IsTopologicallyPlanar → Fintype.card V ≤ 2 * inducedForestNum G := by
  rw [albertsonBermanConjecture_iff]
  exact forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun G ↦
    imp_congr_right fun _ ↦ div_two_le_iff_le_two_mul

private lemma exists_fin_iso_of_isTopologicallyPlanar {W : Type*} [Finite W] {G : SimpleGraph W}
    (hG : G.IsTopologicallyPlanar) :
    ∃ G' : SimpleGraph (Fin (Nat.card W)),
      Nonempty (G ≃g G') ∧ G'.IsTopologicallyPlanar := by
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let G' : SimpleGraph (Fin (Nat.card W)) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  have hG'_sl : G'.IsStraightLinePlanar :=
    iso.isStraightLinePlanar_iff.mp ((isTopologicallyPlanar_iff_isStraightLinePlanar G).mp hG)
  exact ⟨G', ⟨iso⟩, hG'_sl.isTopologicallyPlanar⟩

/-- Universe-polymorphic `[Finite W]` elimination principle for `AlbertsonBermanConjecture`. -/
theorem AlbertsonBermanConjecture.apply_of_finite (hAB : AlbertsonBermanConjecture)
    {W : Type*} [Finite W] {G : SimpleGraph W} (hG : G.IsTopologicallyPlanar) :
    (Nat.card W : ℝ) / 2 ≤ (inducedForestNum G : ℝ) := by
  obtain ⟨G', ⟨iso⟩, hG'⟩ := exists_fin_iso_of_isTopologicallyPlanar hG
  have h := hAB (Fin (Nat.card W)) G' hG'
  rwa [Fintype.card_fin, ← Iso.inducedForestNum_eq iso] at h

/-- Universe-polymorphic `ℕ` bound under `AlbertsonBermanConjecture`. -/
theorem AlbertsonBermanConjecture.natCard_le_two_mul_inducedForestNum
    (hAB : AlbertsonBermanConjecture) {W : Type*} [Finite W] {G : SimpleGraph W}
    (hG : G.IsTopologicallyPlanar) : Nat.card W ≤ 2 * inducedForestNum G :=
  div_two_le_iff_le_two_mul.mp (hAB.apply_of_finite hG)

/-- Equivalence of `AlbertsonBermanConjecture` with the formulation over Wagner-planar graphs. -/
theorem albertsonBermanConjecture_iff_isWagnerPlanar :
    AlbertsonBermanConjecture ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.IsWagnerPlanar → (Fintype.card V : ℝ) / 2 ≤ (inducedForestNum G : ℝ) := by
  rw [albertsonBermanConjecture_iff]
  exact forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun G ↦
    imp_congr_left (isTopologicallyPlanar_iff_isWagnerPlanar G)

/-- Equivalence of `AlbertsonBermanConjecture` with the formulation over Kuratowski-planar
graphs. -/
theorem albertsonBermanConjecture_iff_isKuratowskiPlanar :
    AlbertsonBermanConjecture ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.IsKuratowskiPlanar → (Fintype.card V : ℝ) / 2 ≤ (inducedForestNum G : ℝ) := by
  rw [albertsonBermanConjecture_iff]
  exact forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun G ↦
    imp_congr_left (isTopologicallyPlanar_iff_isKuratowskiPlanar G)

/-- Equivalence of `AlbertsonBermanConjecture` with the formulation over straight-line (Fáry)
planar graphs. -/
theorem albertsonBermanConjecture_iff_isStraightLinePlanar :
    AlbertsonBermanConjecture ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.IsStraightLinePlanar → (Fintype.card V : ℝ) / 2 ≤ (inducedForestNum G : ℝ) := by
  rw [albertsonBermanConjecture_iff]
  exact forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun G ↦
    imp_congr_left (isTopologicallyPlanar_iff_isStraightLinePlanar G)

end AlbertsonBerman

/-! ### 4. Optimal Planar Induced-Forest Constant and Unconditional Bounds -/

section PlanarConstant

/-- The **optimal planar induced-forest constant** is the infimum of the induced-forest ratio
`inducedForestNum G / |V|` over all nonempty finite topologically planar simple graphs `G`. -/
noncomputable def planarInducedForestConstant : ℝ :=
  sInf {r : ℝ | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
    G.IsTopologicallyPlanar ∧ r = (inducedForestNum G : ℝ) / (Fintype.card V : ℝ)}

/-- Definitional expansion of `PaperLib.SimpleGraph.planarInducedForestConstant`. -/
theorem planarInducedForestConstant_def :
    planarInducedForestConstant =
      sInf {r : ℝ | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
        G.IsTopologicallyPlanar ∧ r = (inducedForestNum G : ℝ) / (Fintype.card V : ℝ)} := by
  rfl

private lemma one_fifth_mem_lowerBounds_planarRatios :
    (1 : ℝ) / 5 ∈ lowerBounds
      {r : ℝ | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
        G.IsTopologicallyPlanar ∧ r = (inducedForestNum G : ℝ) / (Fintype.card V : ℝ)} := by
  rintro r ⟨V, _, _, G, hG, rfl⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h5_indep : Nat.card V ≤ 5 * G.indepNum :=
    le_mul_indepNum_of_colorable hG.colorable_five
  have h5_forest : Fintype.card V ≤ 5 * inducedForestNum G := by
    rw [← Nat.card_eq_fintype_card]
    exact h5_indep.trans (Nat.mul_le_mul_left 5 (indepNum_le_inducedForestNum G))
  have hcast : (Fintype.card V : ℝ) ≤ 5 * (inducedForestNum G : ℝ) := by
    exact_mod_cast h5_forest
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 5) hpos]
  linarith

private lemma bddBelow_planarRatios :
    BddBelow {r : ℝ | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      G.IsTopologicallyPlanar ∧ r = (inducedForestNum G : ℝ) / (Fintype.card V : ℝ)} :=
  ⟨(1 : ℝ) / 5, one_fifth_mem_lowerBounds_planarRatios⟩

private lemma one_half_mem_planarRatios :
    (1 : ℝ) / 2 ∈ {r : ℝ | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      G.IsTopologicallyPlanar ∧ r = (inducedForestNum G : ℝ) / (Fintype.card V : ℝ)} := by
  refine ⟨Fin 4, inferInstance, inferInstance, completeGraph (Fin 4),
    isTopologicallyPlanar_completeGraph_fin4, ?_⟩
  rw [inducedForestNum_completeGraph_fin_four, Fintype.card_fin]
  norm_num

/-- Every nonempty finite topologically planar simple graph `G` has induced-forest density at least
`PaperLib.SimpleGraph.planarInducedForestConstant`. -/
theorem planarInducedForestConstant_le_of_isTopologicallyPlanar {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar) :
    planarInducedForestConstant ≤ (inducedForestNum G : ℝ) / (Nat.card V : ℝ) := by
  obtain ⟨G', ⟨iso⟩, hG'⟩ := exists_fin_iso_of_isTopologicallyPlanar hG
  have hne : Nonempty (Fin (Nat.card V)) := Equiv.nonempty iso.toEquiv.symm
  rw [planarInducedForestConstant_def]
  refine csInf_le bddBelow_planarRatios
    ⟨Fin (Nat.card V), inferInstance, hne, G', hG', ?_⟩
  rw [Fintype.card_fin, Iso.inducedForestNum_eq iso]

/-- Unconditional lower bound under standard Lean axioms (via planar 5-colorability):
`(1 : ℝ) / 5 ≤ planarInducedForestConstant`. -/
theorem one_fifth_le_planarInducedForestConstant :
    (1 : ℝ) / 5 ≤ planarInducedForestConstant := by
  rw [planarInducedForestConstant_def]
  exact le_csInf ⟨(1 : ℝ) / 2, one_half_mem_planarRatios⟩ one_fifth_mem_lowerBounds_planarRatios

/-- Unconditional upper bound witnessed by $K_4$: `planarInducedForestConstant ≤ 1 / 2`. -/
theorem planarInducedForestConstant_le_one_half :
    planarInducedForestConstant ≤ 1 / 2 := by
  rw [planarInducedForestConstant_def]
  exact csInf_le bddBelow_planarRatios one_half_mem_planarRatios

/-- The Albertson--Berman conjecture holds if and only if
`planarInducedForestConstant = 1 / 2`. -/
theorem albertsonBermanConjecture_iff_planarInducedForestConstant_eq_one_half :
    AlbertsonBermanConjecture ↔ planarInducedForestConstant = 1 / 2 := by
  refine ⟨fun hAB ↦ le_antisymm planarInducedForestConstant_le_one_half ?_, fun heq ↦ ?_⟩
  · rw [planarInducedForestConstant_def]
    refine le_csInf ⟨(1 : ℝ) / 2, one_half_mem_planarRatios⟩ ?_
    rintro r ⟨V, _, _, G, hG, rfl⟩
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hle := hAB V G hG
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2) hpos]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2)] at hle
    linarith
  · rw [albertsonBermanConjecture_iff]
    intro V _ G hG
    by_cases hne : Nonempty V
    · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hle := planarInducedForestConstant_le_of_isTopologicallyPlanar hG
      rw [heq, Nat.card_eq_fintype_card,
        div_le_div_iff₀ (by positivity : (0 : ℝ) < 2) hpos] at hle
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2)]
      linarith
    · rw [not_nonempty_iff] at hne
      rw [Fintype.card_eq_zero]
      simp

/-- Exact induced forest number of $k \cdot K_4$ (`disjointCliqueFour k`):
`inducedForestNum (disjointCliqueFour k) = 2 * k`, showing that the planar induced-forest ratio
`1 / 2` is realized on arbitrarily large planar graphs. -/
theorem inducedForestNum_disjointCliqueFour (k : ℕ) :
    inducedForestNum (disjointCliqueFour k) = 2 * k := by
  classical
  refine le_antisymm (inducedForestNum_le_iff.mpr fun S hS ↦ ?_) ?_
  · have hfiber : ∀ i : Fin k, (Finset.univ.filter fun a : Fin 4 ↦ (i, a) ∈ S).card ≤ 2 := by
      intro i
      by_contra hgt
      push Not at hgt
      obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq (n := 3) hgt
      let emb : {a : Fin 4 // a ∈ t} ↪ (S : Set (Fin k × Fin 4)) :=
        ⟨fun a ↦ ⟨(i, a.val), (Finset.mem_filter.mp (hts a.property)).2⟩,
          fun a b h ↦ Subtype.ext (Prod.mk.inj (congrArg Subtype.val h)).2⟩
      let u : Finset (S : Set (Fin k × Fin 4)) := t.attach.map emb
      refine (isInducedForest_iff.mp hS).cliqueFree_three u
        ⟨fun x hx y hy hxy ↦ ?_, by simp [u, ht_card]⟩
      simp only [u, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and] at hx hy
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      exact disjointCliqueFour_adj.mpr ⟨rfl, fun hab ↦ hxy (congrArg emb (Subtype.ext hab))⟩
    have hsum : S.card = ∑ i : Fin k, (Finset.univ.filter fun a : Fin 4 ↦ (i, a) ∈ S).card := by
      have heq : S = (Finset.univ : Finset (Fin k × Fin 4)).filter (· ∈ S) := by
        ext p; simp
      conv_lhs => rw [heq]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Finset.card_filter]
    rw [hsum]
    calc ∑ i : Fin k, (Finset.univ.filter fun a : Fin 4 ↦ (i, a) ∈ S).card
        ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum fun i _ ↦ hfiber i
      _ = 2 * k := by simp [mul_comm]
  · let S₀ : Finset (Fin k × Fin 4) := Finset.univ ×ˢ ({0, 1} : Finset (Fin 4))
    have hcard : S₀.card = 2 * k := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have h01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
      rw [h01, mul_comm]
    have hS₀ : IsInducedForest (disjointCliqueFour k) (S₀ : Set (Fin k × Fin 4)) := by
      rw [isInducedForest_iff]
      refine isAcyclic_of_forall_adj_le_eq (fun p : (S₀ : Set (Fin k × Fin 4)) ↦ p.val.2.val) ?_
      intro p q r hpq hpr hq hr
      have hp_mem : p.val.2 = 0 ∨ p.val.2 = 1 := by simpa [S₀] using p.property
      have hq_mem : q.val.2 = 0 ∨ q.val.2 = 1 := by simpa [S₀] using q.property
      have hr_mem : r.val.2 = 0 ∨ r.val.2 = 1 := by simpa [S₀] using r.property
      obtain ⟨hpq1, hpq2⟩ := disjointCliqueFour_adj.mp hpq
      obtain ⟨hpr1, hpr2⟩ := disjointCliqueFour_adj.mp hpr
      have hq0 : q.val.2 = 0 := by
        rcases hp_mem with hp0 | hp1 <;> rcases hq_mem with hq0 | hq1
        · exact absurd (hp0.trans hq0.symm) hpq2
        · exfalso; simp [hp0, hq1] at hq
        · exact hq0
        · exact absurd (hp1.trans hq1.symm) hpq2
      have hr0 : r.val.2 = 0 := by
        rcases hp_mem with hp0 | hp1 <;> rcases hr_mem with hr0 | hr1
        · exact absurd (hp0.trans hr0.symm) hpr2
        · exfalso; simp [hp0, hr1] at hr
        · exact hr0
        · exact absurd (hp1.trans hr1.symm) hpr2
      exact Subtype.ext (Prod.ext (hpq1.symm.trans hpr1) (hq0.trans hr0.symm))
    exact hcard ▸ hS₀.card_le_inducedForestNum

end PlanarConstant

end PaperLib.SimpleGraph
