module

public import PaperLib.Combinatorics.SimpleGraph.ConvexSeparator

import PaperLib.Combinatorics.GraphConvexity.ChordalPaths

/-!
# Atom Convexity, Prime Subgraph Persistence, and Separator Boundaries

This module develops structural properties of prime induced subgraphs and atoms in finite simple
graphs with respect to monophonic convexity (`SimpleGraph.IsMonophonicConvex`), complementary
connected components (`SimpleGraph.IsConnectedComponentOf`), and clique minimal separators:

- **Prime subgraph non-separation and neighborhood persistence**: no two vertices of a prime
  subgraph `H ⊆ H'` can be separated in `G.induce H'` by a clique
  (`SimpleGraph.IsPrimeSubgraph.not_isVertexSep_induce_of_isClique`), and every prime subgraph
  meeting the complement of a monophonically convex set `H` is contained in the closed
  neighborhood of the corresponding complementary component
  (`SimpleGraph.IsPrimeSubgraph.subset_setClosedNeighborSet_of_isMonophonicConvex` and
  `SimpleGraph.IsPrimeSubgraph.subset_setClosedNeighborSet_compl_of_not_subset`).
- **Monophonic convexity of atoms**: every atom of a finite simple graph is monophonically convex
  (`SimpleGraph.IsAtom.isMonophonicConvex`).
- **Clique atoms and external neighborhoods**: no clique atom `H` can be contained in the external
  neighborhood of a nonempty connected induced subgraph of `Hᶜ`
  (`SimpleGraph.IsAtom.not_subset_externalNeighborSet_of_isClique`), so
  `H \ G.externalNeighborSet M` is nonempty for every connected component `M` of `G.induce Hᶜ`
  (`SimpleGraph.IsAtom.sdiff_externalNeighborSet_nonempty`).
- **Atoms in closed neighborhoods and clique minimal separator boundaries**: characterization of
  atoms in `G.induce (G.setClosedNeighborSet M)`
  (`SimpleGraph.isAtom_induce_setClosedNeighborSet_iff`) and proof that `G.externalNeighborSet M`
  is a clique minimal separator separating `M` from `H \ G.externalNeighborSet M`
  (`SimpleGraph.IsAtom.isMinVertexSep_externalNeighborSet` and
  `SimpleGraph.IsAtom.isCliqueMinimalSeparator_externalNeighborSet`).

## Main declarations

- `SimpleGraph.IsPrimeSubgraph.not_isVertexSep_induce_of_isClique`
- `SimpleGraph.IsPrimeSubgraph.subset_setClosedNeighborSet_of_isMonophonicConvex`
- `SimpleGraph.IsPrimeSubgraph.subset_setClosedNeighborSet_compl_of_not_subset`
- `SimpleGraph.IsAtom.isMonophonicConvex`
- `SimpleGraph.IsAtom.not_subset_externalNeighborSet_of_isClique`
- `SimpleGraph.IsAtom.sdiff_externalNeighborSet_nonempty`
- `SimpleGraph.isAtom_induce_setClosedNeighborSet_iff`
- `SimpleGraph.IsAtom.isMinVertexSep_externalNeighborSet`
- `SimpleGraph.IsAtom.isCliqueMinimalSeparator_externalNeighborSet`

## References

* Pei Heng, Yi Sun, Jianhua Guo, *An efficient recursive decomposition algorithm for undirected
  graphs*, arXiv:2602.19189 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section AtomConvexity

variable {V : Type*} {G : SimpleGraph V}

private lemma reachable_induce_iff {S : Set V} {u v : S} :
    (G.induce S).Reachable u v ↔ ∃ p : G.Walk u.val v.val, ∀ w ∈ p.support, w ∈ S := by
  refine ⟨fun ⟨p⟩ ↦ ⟨p.map (Embedding.induce S).toHom, fun w hw ↦ ?_⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.induce S hp⟩⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp (Walk.support_map (Embedding.induce S).toHom p ▸ hw)
  exact z.property

/-- On a finite graph, no two vertices of a prime subgraph `H ⊆ H'` can be separated in
`G.induce H'` by a clique `S₀` of `G.induce H'`. -/
theorem IsPrimeSubgraph.not_isVertexSep_induce_of_isClique [Finite V] {H H' : Set V}
    (hH : G.IsPrimeSubgraph H) (hHH' : H ⊆ H') {S₀ : Set H'}
    (hS₀ : (G.induce H').IsClique S₀) {x y : H'} (hxH : x.val ∈ H) (hyH : y.val ∈ H) :
    ¬ (G.induce H').IsVertexSep x y S₀ := by
  intro hsep
  let f : G.induce H ↪g G.induce H' :=
    { toFun := fun z ↦ ⟨z.val, hHH' z.property⟩
      map_rel_iff' := Iff.rfl
      inj' := fun _ _ hab ↦ Subtype.ext (congrArg (fun w : H' ↦ w.val) hab) }
  let T : Set H := f ⁻¹' S₀
  have hsepT : (G.induce H).IsVertexSep ⟨x.val, hxH⟩ ⟨y.val, hyH⟩ T := by
    refine SimpleGraph.isVertexSep_iff.mpr ⟨hsep.1, hsep.2.1, fun p ↦ ?_⟩
    obtain ⟨w, hw, hwS₀⟩ := hsep.2.2 (p.map f.toHom)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Walk.support_map f.toHom p ▸ hw)
    exact ⟨z, hz, hwS₀⟩
  obtain ⟨T', hT'T, hT'min⟩ := (G.induce H).exists_subset_isMinVertexSep (Set.toFinite T) hsepT
  exact hH.not_hasCliqueMinimalSeparatorIn <| hasCliqueMinimalSeparatorIn_iff.mpr
    ⟨T', isCliqueMinimalSeparator_iff.mpr
      ⟨SimpleGraph.isMinimalSeparator_iff.mpr ⟨⟨x.val, hxH⟩, ⟨y.val, hyH⟩, hT'min⟩,
        fun a ha b hb hab ↦ hS₀ (hT'T ha) (hT'T hb) (f.injective.ne hab)⟩⟩

/-- If `H` is monophonically convex in `G`, `A` is a prime subgraph of `G`, and `y ∈ A \ H`, then
`A` is contained in `G.setClosedNeighborSet (G.connectedComponentOf Hᶜ y hyHc)`. -/
theorem IsPrimeSubgraph.subset_setClosedNeighborSet_of_isMonophonicConvex [Finite V]
    {H A : Set V} (hH : G.IsMonophonicConvex H) (hA : G.IsPrimeSubgraph A)
    {y : V} (hyA : y ∈ A) (hyHc : y ∈ Hᶜ) :
    A ⊆ G.setClosedNeighborSet (G.connectedComponentOf Hᶜ y hyHc) := by
  let M := G.connectedComponentOf Hᶜ y hyHc
  have hM : G.IsConnectedComponentOf Hᶜ M :=
    isConnectedComponentOf_connectedComponentOf G Hᶜ hyHc
  have hyM : y ∈ M := self_mem_connectedComponentOf G Hᶜ hyHc
  let K := G.externalNeighborSet M
  have hK : G.IsClique K :=
    (isMonophonicConvex_iff_forall_isConnectedComponentOf_isClique.mp hH) M hM
  intro x hxA
  rw [G.setClosedNeighborSet_eq_union_externalNeighborSet M]
  by_contra hxMK
  have hanti : G.IsAntiCompleteBetween M (Kᶜ \ M) :=
    fun _ ha _ hb hadj ↦ hb.1 ⟨hb.2, _, ha, hadj⟩
  have hsepA : (G.induce A).IsVertexSep ⟨y, hyA⟩ ⟨x, hxA⟩ (Subtype.val ⁻¹' K) := by
    refine SimpleGraph.isVertexSep_iff.mpr
      ⟨fun hyK ↦ hyK.1 hyM, fun hxK ↦ hxMK (Or.inr hxK), fun p ↦ ?_⟩
    by_contra! hp
    have hpG : ∀ w ∈ (p.map (Embedding.induce A).toHom).support, w ∈ Kᶜ := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Walk.support_map (Embedding.induce A).toHom p ▸ hw)
      exact hp z hz
    exact hxMK (Or.inl (walk_mem_of_isAntiCompleteBetween hanti
      (p.map (Embedding.induce A).toHom) hyM hpG))
  exact hA.not_isVertexSep_induce_of_isClique Set.Subset.rfl
    (fun _ ha _ hb hab ↦ hK ha hb (Subtype.coe_ne_coe.mpr hab)) hyA hxA hsepA

/-- If `H` is monophonically convex in `G` and `A` is a prime subgraph of `G` with `¬ (A ⊆ H)`,
then `A ⊆ G.setClosedNeighborSet Hᶜ`. -/
theorem IsPrimeSubgraph.subset_setClosedNeighborSet_compl_of_not_subset [Finite V]
    {H A : Set V} (hH : G.IsMonophonicConvex H) (hA : G.IsPrimeSubgraph A)
    (hnot : ¬ (A ⊆ H)) :
    A ⊆ G.setClosedNeighborSet Hᶜ := by
  rw [Set.not_subset] at hnot
  obtain ⟨y, hyA, hyHc⟩ := hnot
  refine (hA.subset_setClosedNeighborSet_of_isMonophonicConvex hH hyA hyHc).trans ?_
  rw [G.setClosedNeighborSet_eq_union_externalNeighborSet,
    G.setClosedNeighborSet_eq_union_externalNeighborSet]
  rintro x (hxM | ⟨hxM, z, hzM, hadj⟩)
  · exact Or.inl (connectedComponentOf_subset G Hᶜ hyHc hxM)
  · classical
    exact if hxHc : x ∈ Hᶜ then Or.inl hxHc
      else Or.inr ⟨hxHc, z, connectedComponentOf_subset G Hᶜ hyHc hzM, hadj⟩

private lemma exists_minimal_inducedPath_not_subset {H : Set V} {u v : V}
    (hu : u ∈ H) (hv : v ∈ H) (p : G.Walk u v) (hp : p.IsInducedPath)
    (hz : ∃ z ∈ p.support, z ∉ H) :
    ∃ a b : V, a ∈ H ∧ b ∈ H ∧ ∃ q : G.Walk a b, q.IsInducedPath ∧
      (∃ w ∈ q.support, w ∉ H) ∧ ∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ H := by
  classical
  have step : ∀ (n : ℕ) ⦃u v : V⦄, u ∈ H → v ∈ H → ∀ ⦃p : G.Walk u v⦄,
      p.length ≤ n → p.IsInducedPath → (∃ z ∈ p.support, z ∉ H) →
      ∃ a b : V, a ∈ H ∧ b ∈ H ∧ ∃ q : G.Walk a b, q.IsInducedPath ∧
        (∃ w ∈ q.support, w ∉ H) ∧ ∀ w ∈ q.support, w ≠ a → w ≠ b → w ∉ H := by
    intro n
    induction n with
    | zero =>
      intro u v hu _ p hlen _ ⟨z, hz_supp, hzH⟩
      cases p with
      | nil =>
        rw [Walk.support_nil, List.mem_singleton] at hz_supp
        exact (hzH (hz_supp ▸ hu)).elim
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u v hu hv p hlen hp hz
      by_cases hint : ∀ w ∈ p.support, w ≠ u → w ≠ v → w ∉ H
      · exact ⟨u, v, hu, hv, p, hp, hz, hint⟩
      · push Not at hint
        obtain ⟨w, hw_supp, hwu, hwv, hwH⟩ := hint
        let p₁ := p.takeUntil w hw_supp
        let p₂ := p.dropUntil w hw_supp
        have hspec : p₁.append p₂ = p := p.take_spec hw_supp
        have hlen_sum : p₁.length + p₂.length = p.length := by rw [← Walk.length_append, hspec]
        have hp₁_pos : 0 < p₁.length := by cases p₁ <;> [exact (hwu rfl).elim; simp]
        have hp₂_pos : 0 < p₂.length := by cases p₂ <;> [exact (hwv rfl).elim; simp]
        have hp₁_le : p₁.length ≤ n := by omega
        have hp₂_le : p₂.length ≤ n := by omega
        obtain ⟨z, hz_supp, hzH⟩ := hz
        rcases (Walk.mem_support_append_iff p₁ p₂).mp (hspec ▸ hz_supp) with hz₁ | hz₂
        · exact ih hu hwH hp₁_le (hp.takeUntil hw_supp) ⟨z, hz₁, hzH⟩
        · exact ih hwH hv hp₂_le (hp.dropUntil hw_supp) ⟨z, hz₂, hzH⟩
  exact step p.length hu hv le_rfl hp hz

/-- Every atom `H` of a finite simple graph `G` is monophonically convex in `G`. -/
theorem IsAtom.isMonophonicConvex [Finite V] {H : Set V} (hH : G.IsAtom H) :
    G.IsMonophonicConvex H := by
  classical
  rw [G.isMonophonicConvex_iff_forall_isInducedPath]
  by_contra hnot
  push Not at hnot
  obtain ⟨u, v, hu, hv, p, hp, z₀, hz₀_supp, hz₀H⟩ := hnot
  obtain ⟨a, b, ha, hb, q, hq, ⟨z, hz_supp, hzH⟩, hq_int⟩ :=
    exists_minimal_inducedPath_not_subset hu hv p hp ⟨z₀, hz₀_supp, hz₀H⟩
  let I : Set V := {w : V | w ∈ q.support ∧ w ≠ a ∧ w ≠ b}
  let H' : Set V := H ∪ I
  have hzI : z ∈ I := ⟨hz_supp, fun h ↦ hzH (h ▸ ha), fun h ↦ hzH (h ▸ hb)⟩
  have hHH' : H ⊆ H' := Set.subset_union_left
  have hne_H' : H' ≠ H := fun hEq ↦ hzH (hEq ▸ Or.inr hzI)
  have hq_sub : ∀ w ∈ q.support, w ∈ H' := by
    intro w hw
    by_cases hwa : w = a
    · exact Or.inl (hwa ▸ ha)
    · by_cases hwb : w = b
      · exact Or.inl (hwb ▸ hb)
      · exact Or.inr ⟨hw, hwa, hwb⟩
  have hconn_H' : (G.induce H').Connected := by
    rw [connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨⟨a, Or.inl ha⟩⟩⟩
    have hreach_a (x : H') : (G.induce H').Reachable ⟨a, Or.inl ha⟩ x := by
      rcases x.property with hxH | hxI
      · obtain ⟨r, hr⟩ := reachable_induce_iff.mp (hH.connected.preconnected ⟨a, ha⟩ ⟨x.val, hxH⟩)
        exact reachable_induce_iff.mpr ⟨r, fun w hw ↦ Or.inl (hr w hw)⟩
      · exact Walk.reachable_of_mem_support (q.induce H' hq_sub).start_mem_support
          (mem_support_induce_of_mem_support (u := ⟨a, Or.inl ha⟩) (v := ⟨b, Or.inl hb⟩)
            hq_sub hxI.1)
    exact (hreach_a x).symm.trans (hreach_a y)
  have hsep_H' : G.HasCliqueMinimalSeparatorIn H' := by
    by_contra hnot_sep
    exact hne_H' (hH.eq_of_isPrimeSubgraph_of_subset
      (isPrimeSubgraph_iff.mpr ⟨hconn_H', hnot_sep⟩) hHH')
  obtain ⟨S₀, hS₀⟩ := hasCliqueMinimalSeparatorIn_iff.mp hsep_H'
  obtain ⟨hS₀min, hS₀cl⟩ := isCliqueMinimalSeparator_iff.mp hS₀
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ :=
    SimpleGraph.isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hS₀min
  have hnot_both : ¬ ((∃ x ∈ C₁, x.val ∈ H) ∧ (∃ y ∈ C₂, y.val ∈ H)) := by
    rintro ⟨⟨x, hxC₁, hxH⟩, ⟨y, hyC₂, hyH⟩⟩
    have hsep_xy : (G.induce H').IsVertexSep x y S₀ := by
      refine SimpleGraph.isVertexSep_iff.mpr ⟨hC₁.1 hxC₁, hC₂.1 hyC₂, fun r ↦ ?_⟩
      by_contra! hr
      exact Set.disjoint_left.mp hdisj
        (walk_mem_of_isAntiCompleteBetween hC₁.2.2.1 r hxC₁ hr) hyC₂
    exact hH.isPrimeSubgraph.not_isVertexSep_induce_of_isClique hHH' hS₀cl hxH hyH hsep_xy
  have hC_ex : ∃ C : Set H', (G.induce H').IsFullComponentOf S₀ C ∧ ∀ x ∈ C, x.val ∈ I := by
    by_cases h1 : ∃ x ∈ C₁, x.val ∈ H
    · have h2 : ¬ ∃ y ∈ C₂, y.val ∈ H := fun h2 ↦ hnot_both ⟨h1, h2⟩
      push Not at h2
      exact ⟨C₂, hC₂, fun y hyC₂ ↦ y.property.resolve_left (h2 y hyC₂)⟩
    · push Not at h1
      exact ⟨C₁, hC₁, fun x hxC₁ ↦ x.property.resolve_left (h1 x hxC₁)⟩
  obtain ⟨C, hC, hCI⟩ := hC_ex
  obtain ⟨c, hcC⟩ := hC.nonempty
  have hc_supp : c.val ∈ q.support := (hCI c hcC).1
  have ha_notC : (⟨a, Or.inl ha⟩ : H') ∉ C := fun haC ↦ (hCI _ haC).2.1 rfl
  have hb_notC : (⟨b, Or.inl hb⟩ : H') ∉ C := fun hbC ↦ (hCI _ hbC).2.2 rfl
  let q₁ := q.takeUntil c.val hc_supp
  let q₂ := q.dropUntil c.val hc_supp
  have hspec : q₁.append q₂ = q := q.take_spec hc_supp
  have hq₁_sub : ∀ w ∈ q₁.support, w ∈ H' :=
    fun w hw ↦ hq_sub w (hspec ▸ (Walk.mem_support_append_iff q₁ q₂).mpr (Or.inl hw))
  have hq₂_sub : ∀ w ∈ q₂.support, w ∈ H' :=
    fun w hw ↦ hq_sub w (hspec ▸ (Walk.mem_support_append_iff q₁ q₂).mpr (Or.inr hw))
  have hex₁ : ∃ s₁ ∈ q₁.support, ∃ hs₁ : s₁ ∈ H', (⟨s₁, hs₁⟩ : H') ∈ S₀ := by
    by_contra! hno
    exact ha_notC <| walk_mem_of_isAntiCompleteBetween hC.2.2.1
      ((q₁.induce H' hq₁_sub).reverse) hcC fun w hw ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hw
        exact hno w.val (Walk.mem_support_of_mem_support_induce (u := ⟨a, Or.inl ha⟩) (v := c)
          hq₁_sub hw) w.property
  have hex₂ : ∃ s₂ ∈ q₂.support, ∃ hs₂ : s₂ ∈ H', (⟨s₂, hs₂⟩ : H') ∈ S₀ := by
    by_contra! hno
    exact hb_notC <| walk_mem_of_isAntiCompleteBetween hC.2.2.1
      (q₂.induce H' hq₂_sub) hcC fun w hw ↦
        hno w.val (Walk.mem_support_of_mem_support_induce (u := c) (v := ⟨b, Or.inl hb⟩)
          hq₂_sub hw) w.property
  obtain ⟨s₁, hs₁_q₁, hs₁H', hs₁S₀⟩ := hex₁
  obtain ⟨s₂, hs₂_q₂, hs₂H', hs₂S₀⟩ := hex₂
  have hs₁_ne_c : s₁ ≠ c.val := fun h ↦ hC.1 hcC ((Subtype.ext h : (⟨s₁, hs₁H'⟩ : H') = c) ▸ hs₁S₀)
  have hs₂_ne_c : s₂ ≠ c.val := fun h ↦ hC.1 hcC ((Subtype.ext h : (⟨s₂, hs₂H'⟩ : H') = c) ▸ hs₂S₀)
  have hnodup : (q₁.support ++ q₂.support.tail).Nodup := by
    rw [← Walk.support_append, hspec]
    exact hq.isPath.support_nodup
  have hdisj_supp := (List.nodup_append.mp hnodup).2.2
  have hq₂_cons : ∀ {u' v' : V} (r : G.Walk u' v'), u' :: r.support.tail = r.support := by
    intro u' v' r
    cases r <;> rfl
  have hs₂_tail : s₂ ∈ q₂.support.tail := by
    rw [← hq₂_cons q₂, List.mem_cons] at hs₂_q₂
    exact hs₂_q₂.resolve_left hs₂_ne_c
  have hs₂_not_q₁ : s₂ ∉ q₁.support := fun h ↦ hdisj_supp s₂ h s₂ hs₂_tail rfl
  have hs₁_not_q₂ : s₁ ∉ q₂.support := by
    rw [← hq₂_cons q₂, List.mem_cons]
    exact fun h ↦ h.elim hs₁_ne_c fun h' ↦ hdisj_supp s₁ hs₁_q₁ s₁ h' rfl
  have hadj_s : G.Adj s₁ s₂ := hS₀cl hs₁S₀ hs₂S₀ fun h ↦ by
    have hval : s₁ = s₂ := congrArg Subtype.val h
    exact hs₂_not_q₁ (hval ▸ hs₁_q₁)
  have hedge : s(s₁, s₂) ∈ q.edges :=
    hq.mem_edges_of_adj (hspec ▸ (Walk.mem_support_append_iff q₁ q₂).mpr (Or.inl hs₁_q₁))
      (hspec ▸ (Walk.mem_support_append_iff q₁ q₂).mpr (Or.inr hs₂_q₂)) hadj_s
  rw [← hspec, Walk.edges_append, List.mem_append] at hedge
  rcases hedge with he₁ | he₂
  · exact hs₂_not_q₁ (q₁.mem_support_of_mem_edges he₁ (by simp))
  · exact hs₁_not_q₂ (q₂.mem_support_of_mem_edges he₂ (by simp))

private lemma exists_ssubset_externalNeighborSet_of_isClique {H M₀ : Set V}
    (hH : G.IsAtom H) (hHcl : G.IsClique H) (hM₀Hc : M₀ ⊆ Hᶜ)
    (hM₀ne : M₀.Nonempty) (hM₀conn : (G.induce M₀).Connected)
    (hHM₀ : H ⊆ G.externalNeighborSet M₀) :
    ∃ M₁ : Set V, M₁ ⊂ M₀ ∧ M₁.Nonempty ∧ (G.induce M₁).Connected ∧
      H ⊆ G.externalNeighborSet M₁ := by
  classical
  let H' : Set V := H ∪ M₀
  have hHH' : H ⊆ H' := Set.subset_union_left
  have hne_H' : H' ≠ H := by
    obtain ⟨y, hyM₀⟩ := hM₀ne
    exact fun hEq ↦ hM₀Hc hyM₀ (hEq ▸ Or.inr hyM₀)
  have hconn_H' : (G.induce H').Connected := by
    obtain ⟨y₀, hy₀⟩ := hM₀ne
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨y₀, Or.inr hy₀⟩⟩⟩
    have hreach (z : H') : (G.induce H').Reachable ⟨y₀, Or.inr hy₀⟩ z := by
      rcases z.property with hzH | hzM₀
      · obtain ⟨_, w, hwM₀, hadj⟩ := hHM₀ hzH
        obtain ⟨r, hr⟩ := reachable_induce_iff.mp (hM₀conn.preconnected ⟨y₀, hy₀⟩ ⟨w, hwM₀⟩)
        have hr' : (G.induce H').Reachable ⟨y₀, Or.inr hy₀⟩ ⟨w, Or.inr hwM₀⟩ :=
          reachable_induce_iff.mpr ⟨r, fun x hx ↦ Or.inr (hr x hx)⟩
        exact hr'.trans (Adj.reachable (G := G.induce H') (u := ⟨w, Or.inr hwM₀⟩) (v := z) hadj)
      · obtain ⟨r, hr⟩ := reachable_induce_iff.mp (hM₀conn.preconnected ⟨y₀, hy₀⟩ ⟨z.val, hzM₀⟩)
        exact reachable_induce_iff.mpr ⟨r, fun x hx ↦ Or.inr (hr x hx)⟩
    exact (hreach a).symm.trans (hreach b)
  have hsep_H' : G.HasCliqueMinimalSeparatorIn H' := by
    by_contra hnot
    exact hne_H' (hH.eq_of_isPrimeSubgraph_of_subset
      (isPrimeSubgraph_iff.mpr ⟨hconn_H', hnot⟩) hHH')
  obtain ⟨T₀, hT₀⟩ := hasCliqueMinimalSeparatorIn_iff.mp hsep_H'
  obtain ⟨hT₀min, hT₀cl⟩ := isCliqueMinimalSeparator_iff.mp hT₀
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ :=
    SimpleGraph.isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hT₀min
  have hnot_both : ¬ ((∃ x ∈ C₁, x.val ∈ H) ∧ (∃ y ∈ C₂, y.val ∈ H)) := by
    rintro ⟨⟨x, hxC₁, hxH⟩, ⟨y, hyC₂, hyH⟩⟩
    have hxy : x ≠ y := fun h ↦ Set.disjoint_left.mp hdisj hxC₁ (h ▸ hyC₂)
    exact hC₁.2.2.1 hxC₁ ⟨hC₂.1 hyC₂, Set.disjoint_left.mp hdisj.symm hyC₂⟩
      (hHcl hxH hyH (Subtype.coe_ne_coe.mpr hxy))
  have hC_ex : ∃ C C' : Set H',
      (G.induce H').IsFullComponentOf T₀ C ∧ (G.induce H').IsFullComponentOf T₀ C' ∧
      Disjoint C C' ∧ ∀ x ∈ C, x.val ∈ M₀ := by
    by_cases h1 : ∃ x ∈ C₁, x.val ∈ H
    · have h2 : ¬ ∃ y ∈ C₂, y.val ∈ H := fun h2 ↦ hnot_both ⟨h1, h2⟩
      push Not at h2
      exact ⟨C₂, C₁, hC₂, hC₁, hdisj.symm, fun y hyC₂ ↦ y.property.resolve_left (h2 y hyC₂)⟩
    · push Not at h1
      exact ⟨C₁, C₂, hC₁, hC₂, hdisj, fun x hxC₁ ↦ x.property.resolve_left (h1 x hxC₁)⟩
  obtain ⟨C, C', hC, hC', hCC', hCM₀⟩ := hC_ex
  let T : Set V := Subtype.val '' T₀
  have hTcl : G.IsClique T := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hT₀cl ha hb (Subtype.coe_ne_coe.mp hne)
  let C_V : Set V := Subtype.val '' C
  have hCV_sub : C_V ⊆ M₀ := by
    rintro _ ⟨x, hxC, rfl⟩
    exact hCM₀ x hxC
  let M₁ : Set V := M₀ \ C_V
  have hM₁_ne : M₁.Nonempty := by
    by_contra hM₁_emp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hM₁_emp
    have hM₀_eq : M₀ = C_V := Set.Subset.antisymm hM₁_emp hCV_sub
    obtain ⟨z, hzC'⟩ := hC'.nonempty
    have hzH : z.val ∈ H := z.property.resolve_right fun hzM₀ ↦ by
      rw [hM₀_eq] at hzM₀
      obtain ⟨w, hwC, hwz⟩ := hzM₀
      exact Set.disjoint_left.mp hCC' hwC (Subtype.ext hwz ▸ hzC')
    obtain ⟨_, m, hmM₀, hadj⟩ := hHM₀ hzH
    rw [hM₀_eq] at hmM₀
    obtain ⟨w, hwC, rfl⟩ := hmM₀
    exact hC.2.2.1 hwC ⟨hC'.1 hzC', Set.disjoint_left.mp hCC'.symm hzC'⟩ hadj
  have hTM₁_ne : (T ∩ M₁).Nonempty := by
    obtain ⟨c₀, hc₀C⟩ := hC.nonempty
    obtain ⟨m₁, hm₁M₁⟩ := hM₁_ne
    obtain ⟨r, hr⟩ := reachable_induce_iff.mp
      (hM₀conn.preconnected ⟨c₀.val, hCM₀ c₀ hc₀C⟩ ⟨m₁, hm₁M₁.1⟩)
    have hex : ∀ {a b : V} (q : G.Walk a b),
        a ∈ C_V → b ∈ M₁ → (∀ w ∈ q.support, w ∈ M₀) → (T ∩ M₁).Nonempty := by
      intro a b q
      induction q with
      | nil => intro ha hb _; exact (hb.2 ha).elim
      | @cons a d b hadj_ad q' ih_q =>
        intro haCV hbM₁ hq
        by_cases hdCV : d ∈ C_V
        · exact ih_q hdCV hbM₁ fun w hw ↦ hq w (List.mem_cons_of_mem a hw)
        · have hdM₁ : d ∈ M₁ := ⟨hq d (by simp), hdCV⟩
          obtain ⟨a', ha'C, rfl⟩ := haCV
          have hdH' : d ∈ H' := Or.inr hdM₁.1
          have hdT₀ : (⟨d, hdH'⟩ : H') ∈ T₀ := by
            by_contra hdnotT₀
            exact hdCV ⟨⟨d, hdH'⟩, by
              by_contra hdnotC
              exact hC.2.2.1 ha'C ⟨hdnotT₀, hdnotC⟩ hadj_ad, rfl⟩
          exact ⟨d, ⟨⟨d, hdH'⟩, hdT₀, rfl⟩, hdM₁⟩
    exact hex r ⟨c₀, hc₀C, rfl⟩ hm₁M₁ hr
  obtain ⟨m₀, hm₀T, hm₀M₁⟩ := hTM₁_ne
  have hM₁_conn : (G.induce M₁).Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨m₀, hm₀M₁⟩⟩⟩
    have hreach_m₀ (z : M₁) : (G.induce M₁).Reachable z ⟨m₀, hm₀M₁⟩ := by
      obtain ⟨r, hr⟩ := reachable_induce_iff.mp
        (hM₀conn.preconnected ⟨z.val, z.property.1⟩ ⟨m₀, hm₀M₁.1⟩)
      have walk_m₁ : ∀ {x y : V} (q : G.Walk x y) (hxM₁ : x ∈ M₁) (hy : y = m₀),
          (∀ w ∈ q.support, w ∈ M₀) → (G.induce M₁).Reachable ⟨x, hxM₁⟩ ⟨m₀, hm₀M₁⟩ := by
        intro x y q
        induction q with
        | @nil u =>
          intro hxM₁ hy _
          exact (Subtype.ext hy : (⟨u, hxM₁⟩ : M₁) = ⟨m₀, hm₀M₁⟩) ▸ .refl _
        | @cons x d y hadj_xd q' ih_q =>
          intro hxM₁ hy hq
          by_cases hdM₁ : d ∈ M₁
          · exact (Adj.reachable (G := G.induce M₁)
              (u := ⟨x, hxM₁⟩) (v := ⟨d, hdM₁⟩) hadj_xd).trans
              (ih_q hdM₁ hy fun w hw ↦ hq w (List.mem_cons_of_mem x hw))
          · have hdCV : d ∈ C_V := by
              by_contra hdnotCV
              exact hdM₁ ⟨hq d (by simp), hdnotCV⟩
            obtain ⟨d', hd'C, rfl⟩ := hdCV
            have hxH' : x ∈ H' := Or.inr hxM₁.1
            have hxT₀ : (⟨x, hxH'⟩ : H') ∈ T₀ := by
              by_contra hxnotT₀
              exact hxM₁.2 ⟨⟨x, hxH'⟩, by
                by_contra hxnotC
                exact hC.2.2.1 hd'C ⟨hxnotT₀, hxnotC⟩ hadj_xd.symm, rfl⟩
            have hxT : x ∈ T := ⟨⟨x, hxH'⟩, hxT₀, rfl⟩
            by_cases hxm₀ : x = m₀
            · exact (Subtype.ext hxm₀ : (⟨x, hxM₁⟩ : M₁) = ⟨m₀, hm₀M₁⟩) ▸ .refl _
            · exact Adj.reachable (G := G.induce M₁)
                (u := ⟨x, hxM₁⟩) (v := ⟨m₀, hm₀M₁⟩) (hTcl hxT hm₀T hxm₀)
      exact walk_m₁ r z.property rfl hr
    exact (hreach_m₀ a).trans (hreach_m₀ b).symm
  have hHM₁ : H ⊆ G.externalNeighborSet M₁ := by
    intro h hhH
    refine ⟨fun hhM₁ ↦ hM₀Hc hhM₁.1 hhH, ?_⟩
    by_cases hhT : h ∈ T
    · exact ⟨m₀, hm₀M₁, hTcl hm₀T hhT fun hEq ↦ hM₀Hc hm₀M₁.1 (hEq ▸ hhH)⟩
    · obtain ⟨_, m, hmM₀, hadj⟩ := hHM₀ hhH
      refine ⟨m, ⟨hmM₀, fun hmCV ↦ ?_⟩, hadj⟩
      obtain ⟨m', hm'C, rfl⟩ := hmCV
      have hhH' : h ∈ H' := Or.inl hhH
      exact hC.2.2.1 hm'C ⟨fun hT₀ ↦ hhT ⟨⟨h, hhH'⟩, hT₀, rfl⟩,
        fun hC ↦ hM₀Hc (hCM₀ ⟨h, hhH'⟩ hC) hhH⟩ hadj
  obtain ⟨c₀, hc₀C⟩ := hC.nonempty
  have hM₁_ssub : M₁ ⊂ M₀ :=
    ⟨Set.sdiff_subset, fun hsub ↦ (hsub (hCM₀ c₀ hc₀C)).2 ⟨c₀, hc₀C, rfl⟩⟩
  exact ⟨M₁, hM₁_ssub, hM₁_ne, hM₁_conn, hHM₁⟩

/-- No clique atom `H` of a finite simple graph `G` can be contained in the external neighborhood of
a nonempty connected induced subgraph `M₀ ⊆ Hᶜ`. -/
theorem IsAtom.not_subset_externalNeighborSet_of_isClique [Finite V] {H M₀ : Set V}
    (hH : G.IsAtom H) (hHcl : G.IsClique H) (hM₀Hc : M₀ ⊆ Hᶜ)
    (hM₀ne : M₀.Nonempty) (hM₀conn : (G.induce M₀).Connected) :
    ¬ (H ⊆ G.externalNeighborSet M₀) := by
  classical
  have step : ∀ (k : ℕ) {M₀ : Set V}, M₀.ncard ≤ k → M₀ ⊆ Hᶜ →
      M₀.Nonempty → (G.induce M₀).Connected → H ⊆ G.externalNeighborSet M₀ → False := by
    intro k
    induction k with
    | zero =>
      intro M₀ hk _ hne _ _
      exact hne.ne_empty ((Set.ncard_eq_zero (Set.toFinite M₀)).mp (Nat.le_zero.mp hk))
    | succ k ih =>
      intro M₀ hk hM₀Hc hM₀ne hM₀conn hHM₀
      obtain ⟨M₁, hM₁sub, hM₁ne, hM₁conn, hHM₁⟩ :=
        exists_ssubset_externalNeighborSet_of_isClique hH hHcl hM₀Hc hM₀ne hM₀conn hHM₀
      have hlt : M₁.ncard < M₀.ncard := Set.ncard_lt_ncard hM₁sub (Set.toFinite M₀)
      exact ih (by omega) (hM₁sub.subset.trans hM₀Hc) hM₁ne hM₁conn hHM₁
  exact step M₀.ncard le_rfl hM₀Hc hM₀ne hM₀conn

/-- If `H` is an atom of a finite simple graph `G` and `M` is a connected component of
`G.induce Hᶜ`, then `H \ G.externalNeighborSet M` is nonempty. -/
theorem IsAtom.sdiff_externalNeighborSet_nonempty [Finite V] {H M : Set V}
    (hH : G.IsAtom H) (hM : G.IsConnectedComponentOf Hᶜ M) :
    (H \ G.externalNeighborSet M).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  have hHeq : H = G.externalNeighborSet M :=
    Set.Subset.antisymm hemp hM.externalNeighborSet_subset
  have hHcl : G.IsClique H := hHeq ▸
    (isMonophonicConvex_iff_forall_isConnectedComponentOf_isClique.mp hH.isMonophonicConvex M hM)
  exact hH.not_subset_externalNeighborSet_of_isClique hHcl hM.subset hM.nonempty hM.connected hemp

/-- If `H` is monophonically convex in `G` and `M` is a connected component of `G.induce Hᶜ`, then
the atoms of `G.induce (G.setClosedNeighborSet M)` are precisely the atoms of `G` contained in
`G.setClosedNeighborSet M`. -/
theorem isAtom_induce_setClosedNeighborSet_iff [Finite V] {H M B : Set V}
    (hH : G.IsMonophonicConvex H) (hM : G.IsConnectedComponentOf Hᶜ M)
    (hBU : B ⊆ G.setClosedNeighborSet M) :
    (G.induce (G.setClosedNeighborSet M)).IsAtom (Subtype.val ⁻¹' B) ↔ G.IsAtom B := by
  refine ⟨fun hB' ↦ ?_, fun hB ↦ hB.induce_preimage hBU⟩
  let UM := G.setClosedNeighborSet M
  let K := G.externalNeighborSet M
  have hKcl : G.IsClique K :=
    (isMonophonicConvex_iff_forall_isConnectedComponentOf_isClique.mp hH) M hM
  have hB_notK : ¬ (B ⊆ K) := by
    intro hBK
    have hB'cl : (G.induce UM).IsClique (Subtype.val ⁻¹' B) :=
      fun _ hx _ hy hxy ↦ hKcl (hBK hx) (hBK hy) (Subtype.coe_ne_coe.mpr hxy)
    let M' : Set UM := Subtype.val ⁻¹' M
    have hM'Bc : M' ⊆ (Subtype.val ⁻¹' B)ᶜ := fun _ hxM hxB ↦ (hBK hxB).1 hxM
    obtain ⟨m₀, hm₀M⟩ := hM.nonempty
    have hMU : M ⊆ UM := by
      dsimp only [UM]
      rw [G.setClosedNeighborSet_eq_union_externalNeighborSet M]
      exact Set.subset_union_left
    have hM'ne : M'.Nonempty := ⟨⟨m₀, hMU hm₀M⟩, hm₀M⟩
    have hM'conn : ((G.induce UM).induce M').Connected := by
      rw [connected_iff]
      refine ⟨fun a b ↦ ?_, ⟨⟨⟨m₀, hMU hm₀M⟩, hm₀M⟩⟩⟩
      obtain ⟨r, hr⟩ := reachable_induce_iff.mp
        (hM.connected.preconnected ⟨a.val.val, a.property⟩ ⟨b.val.val, b.property⟩)
      have hrU : ∀ w ∈ r.support, w ∈ UM := fun w hw ↦ hMU (hr w hw)
      exact reachable_induce_iff.mpr ⟨r.induce UM hrU, fun z hz ↦
        hr z.val (Walk.mem_support_of_mem_support_induce hrU hz)⟩
    have hB'_ext : Subtype.val ⁻¹' B ⊆ (G.induce UM).externalNeighborSet M' := by
      intro x hxB
      obtain ⟨hxM, z, hzM, hadj⟩ := hBK hxB
      exact ⟨hxM, ⟨z, hMU hzM⟩, hzM, hadj⟩
    exact hB'.not_subset_externalNeighborSet_of_isClique hB'cl hM'Bc hM'ne hM'conn hB'_ext
  rw [Set.not_subset] at hB_notK
  obtain ⟨y, hyB, hy_notK⟩ := hB_notK
  have hyM : y ∈ M := by
    have hyUM := hBU hyB
    rw [G.setClosedNeighborSet_eq_union_externalNeighborSet] at hyUM
    exact hyUM.resolve_right hy_notK
  obtain ⟨A, hBA, hA⟩ :=
    ((isPrimeSubgraph_induce_preimage_iff hBU).mp hB'.isPrimeSubgraph).exists_subset_isAtom
  have hA_sub : A ⊆ UM := by
    dsimp only [UM]
    rw [hM.eq_connectedComponentOf hyM]
    exact hA.isPrimeSubgraph.subset_setClosedNeighborSet_of_isMonophonicConvex hH (hBA hyB)
      (hM.subset hyM)
  have hEq' : Subtype.val ⁻¹' A = Subtype.val ⁻¹' B :=
    hB'.eq_of_isPrimeSubgraph_of_subset (hA.induce_preimage hA_sub).isPrimeSubgraph
      (fun _ hz ↦ hBA hz)
  have hEq : A = B := by
    ext x
    refine ⟨fun hxA ↦ ?_, fun hxB ↦ ?_⟩
    · have hx : (⟨x, hA_sub hxA⟩ : UM) ∈ Subtype.val ⁻¹' A := hxA
      rwa [hEq'] at hx
    · have hx : (⟨x, hBU hxB⟩ : UM) ∈ Subtype.val ⁻¹' B := hxB
      rwa [← hEq'] at hx
  exact hEq ▸ hA

/-- If `H` is an atom of a finite simple graph `G` and `M` is a connected component of
`G.induce Hᶜ`, then `S := G.externalNeighborSet M` is a clique in `G`, `H \ S` is nonempty, and
for every `x ∈ H \ S` and `y ∈ M`, `S` is a minimal `x`–`y` separator in `G`. -/
theorem IsAtom.isMinVertexSep_externalNeighborSet [Finite V] {H M : Set V}
    (hH : G.IsAtom H) (hM : G.IsConnectedComponentOf Hᶜ M) :
    G.IsClique (G.externalNeighborSet M) ∧ (H \ G.externalNeighborSet M).Nonempty ∧
      ∀ x ∈ H \ G.externalNeighborSet M, ∀ y ∈ M,
        G.IsMinVertexSep x y (G.externalNeighborSet M) := by
  let S := G.externalNeighborSet M
  have hScl : G.IsClique S :=
    (isMonophonicConvex_iff_forall_isConnectedComponentOf_isClique.mp hH.isMonophonicConvex) M hM
  have hSH : S ⊆ H := hM.externalNeighborSet_subset
  refine ⟨hScl, hH.sdiff_externalNeighborSet_nonempty hM, fun x hx y hy ↦ ?_⟩
  have hM_full : G.IsFullComponentOf S M := by
    rw [isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq]
    refine ⟨isConnectedComponentOf_iff.mpr
      ⟨hM.subset.trans (Set.compl_subset_compl.mpr hSH), hM.connected, fun _ ha _ hb hadj ↦
        hb.1 ⟨hb.2, _, ha, hadj⟩⟩, rfl⟩
  let Cx := G.connectedComponentOf Sᶜ x hx.2
  have hCx_comp : G.IsConnectedComponentOf Sᶜ Cx :=
    isConnectedComponentOf_connectedComponentOf G Sᶜ hx.2
  have hxCx : x ∈ Cx := self_mem_connectedComponentOf G Sᶜ hx.2
  have hdisj : Disjoint Cx M :=
    (hCx_comp.eq_or_disjoint (isFullComponentOf_isConnectedComponentOf hM_full)).resolve_left
      fun hEq ↦ hM.subset (hEq ▸ hxCx) hx.1
  have hCx_full : G.IsFullComponentOf S Cx := by
    rw [isFullComponentOf_iff_isConnectedComponentOf_and_externalNeighborSet_eq]
    refine ⟨hCx_comp, Set.Subset.antisymm hCx_comp.externalNeighborSet_subset fun s hs ↦ ?_⟩
    by_contra hs_not_ext
    have hsH : s ∈ H := hSH hs
    let T₀ : Set H := Subtype.val ⁻¹' (S \ {s})
    have hT₀cl : (G.induce H).IsClique T₀ := fun _ ha _ hb hab ↦
      hScl ha.1 hb.1 (Subtype.coe_ne_coe.mpr hab)
    have hsepH : (G.induce H).IsVertexSep ⟨x, hx.1⟩ ⟨s, hsH⟩ T₀ := by
      refine SimpleGraph.isVertexSep_iff.mpr ⟨fun h ↦ hx.2 h.1, fun h ↦ h.2 rfl, fun p ↦ ?_⟩
      by_contra! hp
      have hpG : ∀ w ∈ (p.map (Embedding.induce H).toHom).support, w ∈ (S \ {s})ᶜ := by
        intro w hw
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Walk.support_map (Embedding.induce H).toHom p ▸ hw)
        exact hp z hz
      have hanti_Cx : G.IsAntiCompleteBetween Cx ((S \ {s})ᶜ \ Cx) := by
        intro a ha b hb hadj
        have hbS : b ∈ S := by
          by_contra hbnotS
          exact hCx_comp.isAntiCompleteBetween ha ⟨hbnotS, hb.2⟩ hadj
        have hbs : b = s := by
          by_contra hne
          exact hb.1 ⟨hbS, hne⟩
        exact hs_not_ext ⟨fun hsCx ↦ hCx_comp.subset hsCx hs, a, ha, hbs ▸ hadj⟩
      exact hCx_comp.subset
        (walk_mem_of_isAntiCompleteBetween hanti_Cx (p.map (Embedding.induce H).toHom) hxCx hpG) hs
    exact hH.isPrimeSubgraph.not_isVertexSep_induce_of_isClique Set.Subset.rfl hT₀cl hx.1 hsH hsepH
  exact SimpleGraph.isMinVertexSep_iff_exists_isFullComponentOf.mpr
    ⟨Cx, M, hCx_full, hM_full, hdisj, hxCx, hy⟩

/-- If `H` is an atom of a finite simple graph `G` and `M` is a connected component of
`G.induce Hᶜ`, then `G.externalNeighborSet M` is a clique minimal separator of `G`. -/
theorem IsAtom.isCliqueMinimalSeparator_externalNeighborSet [Finite V] {H M : Set V}
    (hH : G.IsAtom H) (hM : G.IsConnectedComponentOf Hᶜ M) :
    G.IsCliqueMinimalSeparator (G.externalNeighborSet M) := by
  obtain ⟨hScl, ⟨x, hx⟩, hmin⟩ := hH.isMinVertexSep_externalNeighborSet hM
  obtain ⟨y, hy⟩ := hM.nonempty
  exact isCliqueMinimalSeparator_iff.mpr
    ⟨SimpleGraph.isMinimalSeparator_iff.mpr ⟨x, y, hmin x hx y hy⟩, hScl⟩

end AtomConvexity

end SimpleGraph
