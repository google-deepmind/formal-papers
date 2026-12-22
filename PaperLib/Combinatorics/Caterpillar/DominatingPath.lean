module

public import PaperLib.Combinatorics.Caterpillar.Basic

/-!
# Small Trees and Dominating-Path Spanning Caterpillars

Reusable theory of small-tree caterpillar classification, seven-vertex sharpness, and
dominating-path spanning caterpillars on canonical Mathlib `SimpleGraph` carriers, proved under
standard Lean axioms:

1. **Small trees (`≤ 6` vertices) and sharpness at `7`**: every finite tree on at most `6`
   vertices is a caterpillar (`SimpleGraph.IsTree.isCaterpillar_of_natCard_le_six`,
   `SimpleGraph.IsTree.isCaterpillar_of_card_le_six`), whereas no non-caterpillar tree admits a
   spanning caterpillar subgraph
   (`SimpleGraph.IsTree.not_exists_isCaterpillar_le_of_not_isCaterpillar`), witnessed sharply at
   `7` vertices by the subdivided claw (`SimpleGraph.not_exists_isCaterpillar_le_subdividedClaw`).
2. **Dominating paths and spanning caterpillars**: on an arbitrary (not necessarily finite) vertex
   type `V`, any simple path `p` whose support dominates `G` extends by pendant-leaf attachment to
   a spanning caterpillar subgraph `T ≤ G` (`SimpleGraph.Walk.IsPath.exists_isCaterpillar_le`,
   `SimpleGraph.Walk.IsPath.exists_isSpanning_isCaterpillar`).

## Main declarations

- `SimpleGraph.IsTree.isCaterpillar_of_natCard_le_six`: every finite tree with `Nat.card V ≤ 6` is
  a caterpillar.
- `SimpleGraph.IsTree.isCaterpillar_of_card_le_six`: every finite tree with `Fintype.card V ≤ 6`
  is a caterpillar.
- `SimpleGraph.IsTree.not_exists_isCaterpillar_le_of_not_isCaterpillar`: a non-caterpillar tree
  admits no spanning caterpillar subgraph `T ≤ G`.
- `SimpleGraph.not_exists_isCaterpillar_le_subdividedClaw`: the `7`-vertex subdivided claw admits
  no spanning caterpillar subgraph.
- `SimpleGraph.Walk.IsPath.exists_isCaterpillar_le`: any dominating simple path in `G` extends to
  a spanning caterpillar `T ≤ G` on arbitrary (not necessarily finite) vertex types.
- `SimpleGraph.Walk.IsPath.exists_isSpanning_isCaterpillar`: `SimpleGraph.Subgraph` formulation
  producing `H : G.Subgraph` with `H.IsSpanning` and `H.coe.IsCaterpillar`.

## References

* Dhanyamol Antony, Anita Das, Shirish Gosavi, Dalu Jacob, Shashanka Kulamarva, *Spanning
  caterpillar in biconvex bipartite graphs*, arXiv:2312.10956 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Small Trees Are Caterpillars and Sharpness at Seven Vertices -/

section SmallTrees

private lemma not_triangle_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hA : G.IsAcyclic)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  refine isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hA hab) ?_
  have h1 : (G.deleteEdges {s(a, b)}).Adj a c := deleteEdges_adj.mpr ⟨hca.symm, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, heq⟩ | ⟨heq, _⟩
    · exact G.ne_of_adj hbc heq.symm
    · exact G.ne_of_adj hab heq⟩
  have h2 : (G.deleteEdges {s(a, b)}).Adj c b := deleteEdges_adj.mpr ⟨hbc.symm, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨heq, _⟩ | ⟨_, heq⟩
    · exact G.ne_of_adj hca heq
    · exact G.ne_of_adj hab heq.symm⟩
  exact h1.reachable.trans h2.reachable

private lemma not_four_cycle_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hA : G.IsAcyclic)
    {v u₁ u₂ w : V} (hv1 : G.Adj v u₁) (hv2 : G.Adj v u₂) (hu1w : G.Adj u₁ w)
    (hu2w : G.Adj u₂ w) (h12 : u₁ ≠ u₂) (hwv : w ≠ v) : False := by
  refine isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hA hv1) ?_
  have h1 : (G.deleteEdges {s(v, u₁)}).Adj v u₂ := deleteEdges_adj.mpr ⟨hv2, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, heq⟩ | ⟨heq, _⟩
    · exact h12 heq.symm
    · exact G.ne_of_adj hv1 heq⟩
  have h2 : (G.deleteEdges {s(v, u₁)}).Adj u₂ w := deleteEdges_adj.mpr ⟨hu2w, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact G.ne_of_adj hv2 heq.symm
    · exact h12 heq.symm⟩
  have h3 : (G.deleteEdges {s(v, u₁)}).Adj w u₁ := deleteEdges_adj.mpr ⟨hu1w.symm, fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hwv heq
    · exact G.ne_of_adj hu1w heq.symm⟩
  exact (h1.reachable.trans h2.reachable).trans h3.reachable

/-- Every finite tree with at most `6` vertices is a caterpillar (`[Finite V]` guards
`Nat.card V = 0` on infinite types). -/
theorem IsTree.isCaterpillar_of_natCard_le_six {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) (hcard : Nat.card V ≤ 6) : G.IsCaterpillar := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hnc
  have hncf : ¬ G.IsCaterpillarForest := fun hcf ↦ hnc ((isCaterpillar_iff G).mpr ⟨hT, hcf⟩)
  rw [isCaterpillarForest_iff, not_and, not_forall] at hncf
  obtain ⟨v, hv⟩ := hncf hT.isAcyclic
  push Not at hv
  obtain ⟨u₁, u₂, u₃, hv1, hv2, hv3, hn1, hn2, hn3, h12, h13, h23⟩ := hv
  obtain ⟨w₁, hw1, hw1v⟩ := hn1.exists_ne v
  obtain ⟨w₂, hw2, hw2v⟩ := hn2.exists_ne v
  obtain ⟨w₃, hw3, hw3v⟩ := hn3.exists_ne v
  have htri : ∀ {a b : V}, G.Adj v a → G.Adj v b → G.Adj b a → False := fun ha hb hba ↦
    not_triangle_of_isAcyclic hT.isAcyclic ha hba.symm hb.symm
  have hu1w2 : u₁ ≠ w₂ := by rintro rfl; exact htri hv1 hv2 hw2
  have hu1w3 : u₁ ≠ w₃ := by rintro rfl; exact htri hv1 hv3 hw3
  have hu2w1 : u₂ ≠ w₁ := by rintro rfl; exact htri hv2 hv1 hw1
  have hu2w3 : u₂ ≠ w₃ := by rintro rfl; exact htri hv2 hv3 hw3
  have hu3w1 : u₃ ≠ w₁ := by rintro rfl; exact htri hv3 hv1 hw1
  have hu3w2 : u₃ ≠ w₂ := by rintro rfl; exact htri hv3 hv2 hw2
  have hw1w2 : w₁ ≠ w₂ := by
    rintro rfl; exact not_four_cycle_of_isAcyclic hT.isAcyclic hv1 hv2 hw1 hw2 h12 hw1v
  have hw1w3 : w₁ ≠ w₃ := by
    rintro rfl; exact not_four_cycle_of_isAcyclic hT.isAcyclic hv1 hv3 hw1 hw3 h13 hw1v
  have hw2w3 : w₂ ≠ w₃ := by
    rintro rfl; exact not_four_cycle_of_isAcyclic hT.isAcyclic hv2 hv3 hw2 hw3 h23 hw2v
  have hnodup : ([v, u₁, u₂, u₃, w₁, w₂, w₃] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨G.ne_of_adj hv1, G.ne_of_adj hv2, G.ne_of_adj hv3, hw1v.symm, hw2v.symm, hw3v.symm⟩,
      ⟨h12, h13, G.ne_of_adj hw1, hu1w2, hu1w3⟩,
      ⟨h23, hu2w1, G.ne_of_adj hw2, hu2w3⟩,
      ⟨hu3w1, hu3w2, G.ne_of_adj hw3⟩,
      ⟨hw1w2, hw1w3⟩,
      hw2w3⟩
  have hle : ([v, u₁, u₂, u₃, w₁, w₂, w₃] : List V).toFinset.card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hnodup, ← Nat.card_eq_fintype_card] at hle
  simp only [List.length_cons, List.length_nil] at hle
  omega

/-- Every finite tree with `Fintype.card V ≤ 6` is a caterpillar. -/
theorem IsTree.isCaterpillar_of_card_le_six {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hT : G.IsTree) (hcard : Fintype.card V ≤ 6) : G.IsCaterpillar :=
  hT.isCaterpillar_of_natCard_le_six (Nat.card_eq_fintype_card.trans_le hcard)

/-- A tree that is not a caterpillar admits no spanning caterpillar subgraph (since a tree is
minimally connected). -/
theorem IsTree.not_exists_isCaterpillar_le_of_not_isCaterpillar {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (hnc : ¬ G.IsCaterpillar) : ¬ ∃ T ≤ G, T.IsCaterpillar := by
  rintro ⟨T, hTG, hT⟩
  have hmin : Minimal Connected G := isTree_iff_minimal_connected.mp hG
  have heq : T = G := le_antisymm hTG (hmin.le_of_le hT.isTree.connected hTG)
  exact hnc (heq ▸ hT)

/-- Sharpness at `7` vertices: the `7`-vertex subdivided claw `subdividedClaw` is a connected tree
admitting no spanning caterpillar subgraph. -/
theorem not_exists_isCaterpillar_le_subdividedClaw :
    ¬ ∃ T ≤ subdividedClaw, T.IsCaterpillar :=
  isTree_subdividedClaw.not_exists_isCaterpillar_le_of_not_isCaterpillar
    not_isCaterpillar_subdividedClaw

end SmallTrees

/-! ### 2. Dominating Paths and Spanning Caterpillars -/

section DominatingPath

/-- **Dominating-path spanning caterpillar criterion**: in any simple graph `G` on an arbitrary
(not necessarily finite) vertex type `V`, if `p` is a simple path whose support dominates `G`,
then `G` contains a spanning caterpillar subgraph `T ≤ G`. -/
theorem Walk.IsPath.exists_isCaterpillar_le {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hdom : ∀ x : V, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y) :
    ∃ T ≤ G, T.IsCaterpillar := by
  classical
  let S : Set V := p.toSubgraph.verts
  have mem_S_iff : ∀ {x : V}, x ∈ S ↔ x ∈ p.support := fun {x} ↦ p.mem_verts_toSubgraph
  have hdomS : ∀ x : V, x ∉ S → ∃ y ∈ S, G.Adj x y := fun x hx ↦ by
    obtain ⟨y, hy, hadj⟩ := (hdom x).resolve_left (hx ∘ mem_S_iff.mpr)
    exact ⟨y, mem_S_iff.mpr hy, hadj⟩
  let par : ∀ x : V, x ∉ S → V := fun x hx ↦ (hdomS x hx).choose
  have par_mem : ∀ (x : V) (hx : x ∉ S), par x hx ∈ S := fun x hx ↦ (hdomS x hx).choose_spec.1
  have adj_par : ∀ (x : V) (hx : x ∉ S), G.Adj x (par x hx) := fun x hx ↦
    (hdomS x hx).choose_spec.2
  let R : V → V → Prop := fun a b ↦
    p.toSubgraph.Adj a b ∨ (∃ ha : a ∉ S, b = par a ha) ∨ (∃ hb : b ∉ S, a = par b hb)
  have hRG : ∀ {a b : V}, R a b → G.Adj a b := by
    rintro a b (hab | ⟨ha, rfl⟩ | ⟨hb, rfl⟩)
    · exact hab.adj_sub
    · exact adj_par a ha
    · exact (adj_par b hb).symm
  let T : SimpleGraph V :=
    { Adj := R
      symm := ⟨fun a b h ↦ Or.elim h (fun h1 ↦ Or.inl h1.symm) fun h2 ↦
        Or.elim h2 (fun h3 ↦ Or.inr (Or.inr h3)) fun h3 ↦ Or.inr (Or.inl h3)⟩
      loopless := ⟨fun a h ↦ G.loopless.irrefl a (hRG h)⟩ }
  have hTG : T ≤ G := fun _ _ h ↦ hRG h
  have hadj_notS : ∀ {x y : V} (hx : x ∉ S), T.Adj x y ↔ y = par x hx := fun {x y} hx ↦ by
    refine ⟨?_, fun hy ↦ Or.inr (Or.inl ⟨hx, hy⟩)⟩
    rintro (hxy | ⟨_, rfl⟩ | ⟨hy, rfl⟩)
    · exact absurd hxy.fst_mem hx
    · rfl
    · exact absurd (par_mem y hy) hx
  have hadj_S : ∀ {a b : V}, a ∈ S → b ∈ S → (T.Adj a b ↔ p.toSubgraph.Adj a b) :=
    fun {a b} ha hb ↦ ⟨fun h ↦ h.elim id fun h' ↦
      h'.elim (fun ⟨hna, _⟩ ↦ absurd ha hna) fun ⟨hnb, _⟩ ↦ absurd hb hnb, Or.inl⟩
  have mem_S_of_nontrivial : ∀ {w : V}, (T.neighborSet w).Nontrivial → w ∈ S := fun {w} hw ↦ by
    by_contra hnw
    obtain ⟨a, ha, b, hb, hab⟩ := hw
    exact hab (((hadj_notS hnw).mp ha).trans ((hadj_notS hnw).mp hb).symm)
  let eSub : T.induce S ≃g p.toSubgraph.coe :=
    { toEquiv := Equiv.refl S
      map_rel_iff' := fun {a b} ↦ (hadj_S a.property b.property).symm }
  let ePath : T.induce S ≃g pathGraph (p.length + 1) :=
    eSub.trans hp.pathGraphIsoToSubgraph.symm
  have hTreeS : (T.induce S).IsTree :=
    ePath.isTree_iff.mpr (isTree_pathGraph.mpr (Nat.succ_ne_zero p.length))
  have huS : u ∈ S := mem_S_iff.mpr (Walk.start_mem_support p)
  have hreach_S : ∀ {y : V}, y ∈ S → T.Reachable u y := fun {y} hy ↦ by
    obtain ⟨q⟩ := hTreeS.connected.preconnected ⟨u, huS⟩ ⟨y, hy⟩
    exact ⟨q.map (Embedding.induce S).toHom⟩
  have hConn : T.Connected := by
    have : Nonempty V := ⟨u⟩
    refine ⟨fun x y ↦ ?_⟩
    have hr : ∀ z : V, T.Reachable u z := fun z ↦ by
      by_cases hz : z ∈ S
      · exact hreach_S hz
      · exact (hreach_S (par_mem z hz)).trans
          (Adj.reachable ((hadj_notS hz).mpr rfl).symm)
    exact (hr x).symm.trans (hr y)
  have hleaf_bridge : ∀ {x y : V} (hx : x ∉ S) (hxy : T.Adj x y), T.IsBridge s(x, y) :=
    fun {x y} hx hxy ↦ isBridge_iff.mpr <|
      not_reachable_of_neighborSet_left_eq_empty (T.ne_of_adj hxy) <| by
        ext w
        simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hxw
        have hwy : w = y := ((hadj_notS hx).mp hxw).trans ((hadj_notS hx).mp hxy).symm
        subst hwy; rfl
  have hAcyc : T.IsAcyclic := by
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro a b hab
    by_cases ha : a ∈ S; swap
    · exact hleaf_bridge ha hab
    by_cases hb : b ∈ S; swap
    · rw [Sym2.eq_swap]; exact hleaf_bridge hb hab.symm
    have hbrS : (T.induce S).IsBridge s(⟨a, ha⟩, ⟨b, hb⟩) :=
      isAcyclic_iff_forall_adj_isBridge.mp hTreeS.isAcyclic hab
    rw [isBridge_iff]
    rintro ⟨q⟩
    refine isBridge_iff.mp hbrS ?_
    let ret : V → S := fun z ↦ if hz : z ∈ S then ⟨z, hz⟩ else ⟨par z hz, par_mem z hz⟩
    have hret_S : ∀ {z : V} (hz : z ∈ S), ret z = ⟨z, hz⟩ := fun {z} hz ↦ by
      dsimp only [ret]; split_ifs; rfl
    have hret_notS : ∀ {z : V} (hz : z ∉ S), ret z = ⟨par z hz, par_mem z hz⟩ := fun {z} hz ↦ by
      dsimp only [ret]; split_ifs; rfl
    suffices ∀ {x y : V},
        (T.deleteEdges {s(a, b)}).Walk x y →
        ((T.induce S).deleteEdges {s(⟨a, ha⟩, ⟨b, hb⟩)}).Reachable (ret x) (ret y) by
      simpa [hret_S ha, hret_S hb] using this q
    intro x y w
    induction w with
    | nil => exact .refl _
    | @cons x z y hstep _ ih =>
      obtain ⟨hxz, hne⟩ := deleteEdges_adj.mp hstep
      by_cases hx : x ∈ S
      · by_cases hz : z ∈ S
        · have hne' : s(ret x, ret z) ∉ ({s(⟨a, ha⟩, ⟨b, hb⟩)} : Set (Sym2 S)) := fun heq ↦ by
            apply hne
            rw [Set.mem_singleton_iff, hret_S hx, hret_S hz, Sym2.eq_iff] at heq
            rw [Set.mem_singleton_iff, Sym2.eq_iff]
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          have hadj' : ((T.induce S).deleteEdges {s(⟨a, ha⟩, ⟨b, hb⟩)}).Adj (ret x) (ret z) :=
            deleteEdges_adj.mpr ⟨by simpa [hret_S hx, hret_S hz] using hxz, hne'⟩
          exact hadj'.reachable.trans ih
        · have hxeq : x = par z hz := (hadj_notS hz).mp hxz.symm
          have hret_eq : ret x = ret z :=
            Subtype.ext (by rw [hret_S hx, hret_notS hz]; exact hxeq)
          exact hret_eq ▸ ih
      · have hzeq : z = par x hx := (hadj_notS hx).mp hxz
        have hzS : z ∈ S := hzeq ▸ par_mem x hx
        have hret_eq : ret x = ret z :=
          Subtype.ext (by rw [hret_notS hx, hret_S hzS]; exact hzeq.symm)
        exact hret_eq ▸ ih
  have hCatF : T.IsCaterpillarForest := by
    rw [isCaterpillarForest_iff]
    refine ⟨hAcyc, fun w u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
    have hu1 : u₁ ∈ S := mem_S_of_nontrivial hn1
    have hu2 : u₂ ∈ S := mem_S_of_nontrivial hn2
    have hu3 : u₃ ∈ S := mem_S_of_nontrivial hn3
    by_cases hw : w ∈ S
    · by_contra hne; push Not at hne; obtain ⟨h12, h13, h23⟩ := hne
      have hp1 : (pathGraph (p.length + 1)).Adj (ePath ⟨w, hw⟩) (ePath ⟨u₁, hu1⟩) :=
        ePath.map_adj_iff.mpr h1
      have hp2 : (pathGraph (p.length + 1)).Adj (ePath ⟨w, hw⟩) (ePath ⟨u₂, hu2⟩) :=
        ePath.map_adj_iff.mpr h2
      have hp3 : (pathGraph (p.length + 1)).Adj (ePath ⟨w, hw⟩) (ePath ⟨u₃, hu3⟩) :=
        ePath.map_adj_iff.mpr h3
      rw [pathGraph_adj] at hp1 hp2 hp3
      have ne_val : ∀ {a b : S}, a.val ≠ b.val → (ePath a).val ≠ (ePath b).val :=
        fun hab heq ↦ hab (congrArg Subtype.val (ePath.injective (Fin.ext heq)))
      have := ne_val (a := ⟨u₁, hu1⟩) (b := ⟨u₂, hu2⟩) h12
      have := ne_val (a := ⟨u₁, hu1⟩) (b := ⟨u₃, hu3⟩) h13
      have := ne_val (a := ⟨u₂, hu2⟩) (b := ⟨u₃, hu3⟩) h23
      omega
    · exact Or.inl (((hadj_notS hw).mp h1).trans ((hadj_notS hw).mp h2).symm)
  exact ⟨T, hTG, (isCaterpillar_iff T).mpr ⟨⟨hConn, hAcyc⟩, hCatF⟩⟩

/-- Subgraph formulation of `Walk.IsPath.exists_isCaterpillar_le`: any dominating simple path in
`G` yields a spanning subgraph `H : G.Subgraph` whose coerced graph `H.coe` is a caterpillar. -/
theorem Walk.IsPath.exists_isSpanning_isCaterpillar {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hdom : ∀ x : V, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y) :
    ∃ H : G.Subgraph, H.IsSpanning ∧ H.coe.IsCaterpillar := by
  obtain ⟨T, hTG, hT⟩ := hp.exists_isCaterpillar_le hdom
  let H : G.Subgraph :=
    { verts := Set.univ
      Adj := T.Adj
      adj_sub := @hTG
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := T.symm }
  let e : T ≃g H.coe :=
    { toEquiv := (Equiv.Set.univ V).symm
      map_rel_iff' := Iff.rfl }
  exact ⟨H, Subgraph.isSpanning_iff.mpr rfl, e.isCaterpillar_iff.mp hT⟩

end DominatingPath

end SimpleGraph
