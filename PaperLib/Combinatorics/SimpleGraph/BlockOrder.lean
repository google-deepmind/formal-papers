module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Block Order and Block-Transversal Independent Sets of Simple Graphs

This module introduces the block order `SimpleGraph.blockOrder` of a simple graph — the maximum
vertex cardinality among its blocks — and establishes its foundational order, containment,
isomorphism, and structural properties together with the **Block-Transversal Independent Set
Theorem** and its block-order reduction corollary.

## Main declarations

* `SimpleGraph.blockOrder`, `SimpleGraph.blockOrder_def`: supremum of `B.ncard` over all blocks
  `B` of `G`.
* `SimpleGraph.blockOrder_of_isEmpty`, `SimpleGraph.IsBlock.ncard_le_blockOrder`,
  `SimpleGraph.blockOrder_le_natCard`, `SimpleGraph.exists_isBlock_ncard_eq_blockOrder`,
  `SimpleGraph.one_le_blockOrder`, `SimpleGraph.blockOrder_bot`,
  `SimpleGraph.two_le_blockOrder_of_adj`, `SimpleGraph.two_le_blockOrder_iff_ne_bot`,
  `SimpleGraph.blockOrder_eq_one_iff`: attainment, bounds, and characterizations of edgeless
  vs. nonempty-edge finite graphs.
* `SimpleGraph.Copy.exists_isBlock_image_subset`,
  `SimpleGraph.Copy.ncard_isBlock_le_blockOrder`, `SimpleGraph.IsContained.blockOrder_le`,
  `SimpleGraph.IsIndContained.blockOrder_le`, `SimpleGraph.blockOrder_mono`,
  `SimpleGraph.blockOrder_induce_le`, `SimpleGraph.Iso.blockOrder_eq`: monotonicity under
  subgraph and induced-subgraph containment and invariance under graph isomorphism.
* `SimpleGraph.IsAcyclic.blockOrder_le_two`, `SimpleGraph.IsAcyclic.blockOrder_eq_two`,
  `SimpleGraph.IsTree.blockOrder_eq_two`, `SimpleGraph.blockOrder_top`,
  `SimpleGraph.blockOrder_cycleGraph_add_three`: exact formulas on forests, trees, complete
  graphs, and cycle graphs.
* `SimpleGraph.exists_isIndepSet_forall_isBlock_inter_nonempty`: every finite connected simple
  graph admits a nonempty independent set meeting every block.
* `SimpleGraph.exists_isIndepSet_blockOrder_induce_compl_lt`: every finite connected simple
  graph with at least one edge admits an independent set whose deletion leaves a nonempty vertex
  set with strictly smaller block order.
* `SimpleGraph.blockOrder_pathGraph_three`, `SimpleGraph.blockOrder_cycleGraph_three`,
  `SimpleGraph.blockOrder_induce_compl_endpoints_pathGraph_three`,
  `SimpleGraph.blockOrder_induce_compl_leaf_pathGraph_three`,
  `SimpleGraph.blockOrder_induce_compl_singleton_cycleGraph_three`: concrete `[Nontrivial]`
  witnesses on `pathGraph 3` and `cycleGraph 3`.

## References

* Maria Axenovich, Patrick Schmitteckert, *Non-isomorphic graphs have distinct vertex-Ramsey
  classes*, arXiv:2610.03704 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definition and Basic Properties of Block Order -/

section Basic

variable {V : Type*} {G : SimpleGraph V} {B : Set V} {u v : V}

/-- The block order of a simple graph `G`, defined as the supremum of the cardinalities `B.ncard`
over all blocks `B` of `G`. -/
noncomputable def blockOrder (G : SimpleGraph V) : ℕ :=
  sSup (Set.ncard '' {B : Set V | G.IsBlock B})

/-- Definitional unfolding of `SimpleGraph.blockOrder`. -/
theorem blockOrder_def (G : SimpleGraph V) :
    G.blockOrder = sSup (Set.ncard '' {B : Set V | G.IsBlock B}) :=
  rfl

/-- On an empty vertex type, every simple graph has block order `0`. -/
@[simp]
theorem blockOrder_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.blockOrder = 0 := by
  have hemp : {B : Set V | G.IsBlock B} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hB ↦ isEmptyElim hB.nonempty.some
  simp [blockOrder, hemp]

private lemma bddAbove_image_ncard_isBlock [Finite V] (G : SimpleGraph V) :
    BddAbove (Set.ncard '' {B : Set V | G.IsBlock B}) :=
  ⟨Nat.card V, by
    rintro _ ⟨B, -, rfl⟩
    exact Set.ncard_univ V ▸ Set.ncard_le_ncard (Set.subset_univ B)⟩

/-- In a finite graph, the cardinality of every block is at most the block order. -/
theorem IsBlock.ncard_le_blockOrder [Finite V] (hB : G.IsBlock B) : B.ncard ≤ G.blockOrder :=
  le_csSup (bddAbove_image_ncard_isBlock G) ⟨B, hB, rfl⟩

/-- In a finite graph, the block order is at most the number of vertices. -/
theorem blockOrder_le_natCard [Finite V] (G : SimpleGraph V) : G.blockOrder ≤ Nat.card V :=
  csSup_le' fun _ ⟨B, _, h⟩ ↦ h ▸ (Set.ncard_univ V ▸ Set.ncard_le_ncard (Set.subset_univ B))

/-- Every finite nonempty simple graph has a block attaining its block order. -/
theorem exists_isBlock_ncard_eq_blockOrder [Finite V] [Nonempty V] :
    ∃ B, G.IsBlock B ∧ B.ncard = G.blockOrder := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨B₀, hB₀, -⟩ := G.exists_isBlock_mem v
  obtain ⟨B, hB, hcard⟩ :=
    Nat.sSup_mem (Set.Nonempty.image Set.ncard ⟨B₀, hB₀⟩) (bddAbove_image_ncard_isBlock G)
  exact ⟨B, hB, hcard⟩

/-- Every finite nonempty simple graph has block order at least `1`. -/
theorem one_le_blockOrder [Finite V] [Nonempty V] : 1 ≤ G.blockOrder := by
  obtain ⟨B, hB, hcard⟩ := G.exists_isBlock_ncard_eq_blockOrder
  rw [← hcard]
  exact (Set.ncard_pos B.toFinite).mpr hB.nonempty

private lemma ncard_le_one_of_subsingleton {s : Set V} (hs : s.Subsingleton) : s.ncard ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [hs.eq_singleton_of_mem hx]
    simp

/-- The edgeless simple graph on a finite nonempty vertex type has block order `1`. -/
@[simp]
theorem blockOrder_bot [Finite V] [Nonempty V] : (⊥ : SimpleGraph V).blockOrder = 1 := by
  refine le_antisymm ?_ one_le_blockOrder
  obtain ⟨B, hB, hcard⟩ := (⊥ : SimpleGraph V).exists_isBlock_ncard_eq_blockOrder
  rw [← hcard]
  refine ncard_le_one_of_subsingleton fun x hx y hy ↦ ?_
  obtain ⟨p⟩ := hB.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim (induce_adj.mp hadj)

/-- A finite simple graph containing an edge has block order at least `2`. -/
theorem two_le_blockOrder_of_adj [Finite V] (h : G.Adj u v) : 2 ≤ G.blockOrder := by
  obtain ⟨B, hB, huvB⟩ := h.exists_isBlock_superset_pair
  calc
    2 = ({u, v} : Set V).ncard := (Set.ncard_pair h.ne).symm
    _ ≤ B.ncard := Set.ncard_le_ncard huvB
    _ ≤ G.blockOrder := hB.ncard_le_blockOrder

/-- A finite simple graph has block order at least `2` if and only if it is not edgeless. -/
theorem two_le_blockOrder_iff_ne_bot [Finite V] : 2 ≤ G.blockOrder ↔ G ≠ ⊥ := by
  constructor
  · rintro h2 rfl
    cases isEmpty_or_nonempty V
    · rw [blockOrder_of_isEmpty] at h2
      omega
    · rw [blockOrder_bot] at h2
      omega
  · intro hne
    have hex : ∃ u v, G.Adj u v := by
      by_contra! hall
      apply hne
      ext u v
      simp [hall u v]
    obtain ⟨u, v, hadj⟩ := hex
    exact two_le_blockOrder_of_adj hadj

/-- A finite nonempty simple graph has block order `1` if and only if it is edgeless. -/
@[simp, grind =]
theorem blockOrder_eq_one_iff [Finite V] [Nonempty V] : G.blockOrder = 1 ↔ G = ⊥ := by
  constructor
  · intro h1
    by_contra hne
    have h2 : 2 ≤ G.blockOrder := two_le_blockOrder_iff_ne_bot.mpr hne
    omega
  · rintro rfl
    exact blockOrder_bot

end Basic

/-! ### 2. Containment Monotonicity and Isomorphism Invariance -/

section Containment

variable {V W : Type*} {G G₁ G₂ : SimpleGraph V} {H : SimpleGraph W}

private lemma induce_image_connected_of_copy (f : Copy H G) {B : Set W}
    (hconn : (H.induce B).Connected) : (G.induce (f '' B)).Connected := by
  let g : H.induce B →g G.induce (f '' B) :=
    { toFun := fun x ↦ ⟨f x.val, x.val, x.property, rfl⟩
      map_rel' := fun {x y} hxy ↦ f.toHom.map_adj (induce_adj.mp hxy) }
  have : Nonempty ↑(f '' B) := (hconn.nonempty.map g).map id
  refine ⟨fun a b ↦ ?_⟩
  rcases a with ⟨_, x, hx, rfl⟩
  rcases b with ⟨_, y, hy, rfl⟩
  exact (hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map g

private lemma not_isCutVertex_induce_image_of_copy (f : Copy H G) {B : Set W}
    (hB : H.IsBlock B) (v : ↑(f '' B)) : ¬ (G.induce (f '' B)).IsCutVertex v := by
  apply not_isCutVertex_induce_of_exists_walk
  intro x hx a ha b hb hax hbx
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  have ha₀x₀ : a₀ ≠ x₀ := fun h ↦ hax (congrArg f h)
  have hb₀x₀ : b₀ ≠ x₀ := fun h ↦ hbx (congrArg f h)
  obtain ⟨q, hq⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
    ha₀ hb₀ ha₀x₀ hb₀x₀
  refine ⟨q.map f.toHom, fun z hz ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨⟨y, (hq y hy).1, rfl⟩, f.injective.ne (hq y hy).2⟩

/-- Under a copy `f : Copy H G` into a finite graph `G`, the image of every block of `H` is
contained in some block of `G`. -/
theorem Copy.exists_isBlock_image_subset [Finite V] (f : Copy H G) {B : Set W}
    (hB : H.IsBlock B) : ∃ C, G.IsBlock C ∧ f '' B ⊆ C :=
  exists_isBlock_superset (induce_image_connected_of_copy f hB.connected)
    (not_isCutVertex_induce_image_of_copy f hB)

/-- Under a copy `f : Copy H G` into a finite graph `G`, every block of `H` has cardinality at
most `G.blockOrder`. -/
theorem Copy.ncard_isBlock_le_blockOrder [Finite V] (f : Copy H G) {B : Set W}
    (hB : H.IsBlock B) : B.ncard ≤ G.blockOrder := by
  obtain ⟨C, hC, hsub⟩ := f.exists_isBlock_image_subset hB
  calc
    B.ncard = (f '' B).ncard := (Set.ncard_image_of_injective B f.injective).symm
    _ ≤ C.ncard := Set.ncard_le_ncard hsub
    _ ≤ G.blockOrder := hC.ncard_le_blockOrder

/-- Subgraph containment `H ⊑ G` into a finite graph `G` preserves `blockOrder` monotonically. -/
theorem IsContained.blockOrder_le [Finite V] (h : H ⊑ G) : H.blockOrder ≤ G.blockOrder := by
  obtain ⟨f⟩ := h
  exact csSup_le' fun _ ⟨B, hB, hcard⟩ ↦ hcard ▸ f.ncard_isBlock_le_blockOrder hB

/-- Induced-subgraph containment `H ⊴ G` into a finite graph `G` preserves `blockOrder`
monotonically. -/
theorem IsIndContained.blockOrder_le [Finite V] (h : H ⊴ G) : H.blockOrder ≤ G.blockOrder :=
  h.isContained.blockOrder_le

/-- Adding edges to a finite graph can only increase its block order. -/
theorem blockOrder_mono [Finite V] (h : G₁ ≤ G₂) : G₁.blockOrder ≤ G₂.blockOrder :=
  (IsContained.of_le h).blockOrder_le

/-- Passing to any induced subgraph of a finite graph does not increase its block order. -/
theorem blockOrder_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).blockOrder ≤ G.blockOrder :=
  (Embedding.induce s).isIndContained.blockOrder_le

private lemma iso_isBlock_image (e : G ≃g H) {B : Set V} (hB : G.IsBlock B) :
    H.IsBlock (e '' B) := by
  rw [isBlock_iff]
  refine ⟨induce_image_connected_of_copy e.toCopy hB.connected,
    not_isCutVertex_induce_image_of_copy e.toCopy hB, fun {C} hconnC hcutC hBC ↦ ?_⟩
  let B' : Set V := e.symm '' C
  have hBB' : B ⊆ B' := fun x hx ↦ ⟨e x, hBC ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hconnB' : (G.induce B').Connected := induce_image_connected_of_copy e.symm.toCopy hconnC
  have hcutB' : ∀ v, ¬ (G.induce B').IsCutVertex v := by
    apply not_isCutVertex_induce_of_exists_walk
    intro x hx a ha b hb hax hbx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    obtain ⟨b₀, hb₀, rfl⟩ := hb
    obtain ⟨q, hq⟩ := exists_walk_forall_mem_support_mem_and_ne hconnC hcutC ha₀ hb₀
      (fun h ↦ hax (congrArg e.symm h)) (fun h ↦ hbx (congrArg e.symm h))
    refine ⟨q.map e.symm.toHom, fun z hz ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨⟨y, (hq y hy).1, rfl⟩, e.symm.injective.ne (hq y hy).2⟩
  have heq : B = B' := hB.eq_of_subset hconnB' hcutB' hBB'
  refine Set.Subset.antisymm hBC fun y hyC ↦ ?_
  have hmem : e.symm y ∈ B := heq ▸ ⟨y, hyC, rfl⟩
  exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩

/-- Graph isomorphisms preserve the block order. -/
theorem Iso.blockOrder_eq (e : G ≃g H) : G.blockOrder = H.blockOrder := by
  have himg : Set.ncard '' {B : Set V | G.IsBlock B} =
      Set.ncard '' {C : Set W | H.IsBlock C} := by
    ext n
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨e '' B, iso_isBlock_image e hB, Set.ncard_image_of_injective B e.injective⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨e.symm '' C, iso_isBlock_image e.symm hC,
        Set.ncard_image_of_injective C e.symm.injective⟩
  simp [blockOrder, himg]

end Containment

/-! ### 3. Exact Block Orders of Acyclic, Complete, and Cycle Graphs -/

section Families

variable {V : Type*} {G : SimpleGraph V}

/-- Every acyclic simple graph has block order at most `2`. -/
theorem IsAcyclic.blockOrder_le_two (hG : G.IsAcyclic) : G.blockOrder ≤ 2 := by
  refine csSup_le' fun _ ⟨B, hB, hcard⟩ ↦ ?_
  rw [← hcard]
  rcases B.subsingleton_or_nontrivial with hsub | hnt
  · exact (ncard_le_one_of_subsingleton hsub).trans (by decide)
  · obtain ⟨u, v, hadj, rfl⟩ := hG.exists_adj_pair_of_isBlock hB hnt
    exact (Set.ncard_pair hadj.ne).le

/-- Every finite acyclic simple graph with at least one edge has block order `2`. -/
theorem IsAcyclic.blockOrder_eq_two [Finite V] (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    G.blockOrder = 2 :=
  le_antisymm hG.blockOrder_le_two (two_le_blockOrder_iff_ne_bot.mpr hne)

/-- Every finite tree on at least two vertices has block order `2`. -/
theorem IsTree.blockOrder_eq_two [Finite V] [Nontrivial V] (hG : G.IsTree) :
    G.blockOrder = 2 := by
  apply hG.isAcyclic.blockOrder_eq_two
  rintro rfl
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG.connected.preconnected u v
  cases p with
  | nil => exact huv rfl
  | cons hadj _ => exact hadj

private lemma connected_induce_univ {W : Type*} {H : SimpleGraph W} (hH : H.Connected) :
    (H.induce (Set.univ : Set W)).Connected := by
  have : Nonempty W := hH.nonempty
  have : Nonempty ↑(Set.univ : Set W) := Set.univ_nonempty.to_subtype
  exact ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦
    (hH.preconnected a b).elim fun p ↦ ⟨p.induce Set.univ fun _ _ ↦ trivial⟩⟩

/-- The complete graph on a finite vertex type `V` has block order `Nat.card V`. -/
@[simp]
theorem blockOrder_top [Finite V] : (⊤ : SimpleGraph V).blockOrder = Nat.card V := by
  cases isEmpty_or_nonempty V
  · have := Fintype.ofFinite V
    simp [Nat.card_eq_fintype_card]
  · refine le_antisymm (blockOrder_le_natCard _) ?_
    have hconn : ((⊤ : SimpleGraph V).induce (Set.univ : Set V)).Connected :=
      connected_induce_univ connected_top
    have hcut : ∀ v, ¬ ((⊤ : SimpleGraph V).induce (Set.univ : Set V)).IsCutVertex v := by
      apply not_isCutVertex_induce_of_exists_walk
      intro x _ a _ b _ hax hbx
      by_cases hab : a = b
      · subst hab
        exact ⟨.nil, by simp [hax]⟩
      · refine ⟨(show (⊤ : SimpleGraph V).Adj a b from hab).toWalk, fun y hy ↦ ⟨trivial, ?_⟩⟩
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hy
        rcases hy with rfl | rfl <;> assumption
    have hblk : (⊤ : SimpleGraph V).IsBlock Set.univ :=
      isBlock_iff.mpr ⟨hconn, hcut, fun {_} _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩
    simpa [Set.ncard_univ] using hblk.ncard_le_blockOrder

/-- Every cycle graph `cycleGraph (n + 3)` on at least three vertices is a single block of order
`n + 3`. -/
theorem blockOrder_cycleGraph_add_three (n : ℕ) :
    (cycleGraph (n + 3)).blockOrder = n + 3 := by
  refine le_antisymm (by simpa using blockOrder_le_natCard (cycleGraph (n + 3))) ?_
  have hconn : ((cycleGraph (n + 3)).induce (Set.univ : Set (Fin (n + 3)))).Connected :=
    connected_induce_univ connected_cycleGraph_add_one
  have hcut : ∀ v,
      ¬ ((cycleGraph (n + 3)).induce (Set.univ : Set (Fin (n + 3)))).IsCutVertex v := by
    apply not_isCutVertex_induce_of_exists_walk
    intro x _ a _ b _ hax hbx
    let fFun : Fin (n + 2) → ↑({x}ᶜ : Set (Fin (n + 3))) := fun i ↦
      ⟨x + i.succ, by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h
        have h0 : x + i.succ = x + 0 := by rwa [add_zero]
        exact Fin.succ_ne_zero i (add_left_cancel h0)⟩
    let emb : Copy (pathGraph (n + 2)) ((cycleGraph (n + 3)).induce ({x}ᶜ : Set (Fin (n + 3)))) :=
      { toHom :=
          { toFun := fFun
            map_rel' := fun {i j} hij ↦ by
              rw [induce_adj, cycleGraph_adj]
              rw [pathGraph_adj] at hij
              rcases hij with hij | hji
              · right
                have hji' : j.succ = i.succ + 1 := Fin.ext (by
                  simp only [Fin.val_succ, Fin.val_add, Fin.val_one, hij]
                  exact (Nat.mod_eq_of_lt (by omega : j.val + 1 < n + 3)).symm)
                change (x + j.succ) - (x + i.succ) = 1
                rw [hji', ← add_assoc, add_sub_cancel_left]
              · left
                have hij' : i.succ = j.succ + 1 := Fin.ext (by
                  simp only [Fin.val_succ, Fin.val_add, Fin.val_one, hji]
                  exact (Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 3)).symm)
                change (x + i.succ) - (x + j.succ) = 1
                rw [hij', ← add_assoc, add_sub_cancel_left] }
        injective' := fun i j hij ↦
          Fin.succ_injective _ (add_left_cancel (congrArg Subtype.val hij)) }
    have hsurj : Function.Surjective emb := by
      rintro ⟨y, hy⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
      let d : Fin (n + 3) := y - x
      have hd0 : d.val ≠ 0 := fun h0 ↦ hy (sub_eq_zero.mp (Fin.ext h0))
      refine ⟨⟨d.val - 1, by omega⟩, Subtype.ext ?_⟩
      have hsucc : (⟨d.val - 1, by omega⟩ : Fin (n + 2)).succ = d := Fin.ext (by simp; omega)
      change x + (⟨d.val - 1, by omega⟩ : Fin (n + 2)).succ = y
      rw [hsucc]
      exact add_sub_cancel x y
    obtain ⟨ia, hia⟩ := hsurj ⟨a, hax⟩
    obtain ⟨ib, hib⟩ := hsurj ⟨b, hbx⟩
    obtain ⟨p₀⟩ := (connected_pathGraph_add_one (n + 1)).preconnected ia ib
    let p₁ : ((cycleGraph (n + 3)).induce ({x}ᶜ : Set (Fin (n + 3)))).Walk ⟨a, hax⟩ ⟨b, hbx⟩ :=
      (p₀.map emb.toHom).copy hia hib
    have hq : ∀ y ∈ (p₁.map (Embedding.induce ({x}ᶜ : Set (Fin (n + 3)))).toHom).support,
        y ∈ (Set.univ : Set (Fin (n + 3))) ∧ y ≠ x := by
      intro y hy
      rw [Walk.support_map, List.mem_map] at hy
      obtain ⟨z, -, rfl⟩ := hy
      exact ⟨trivial, z.property⟩
    exact ⟨_, hq⟩
  have hblk : (cycleGraph (n + 3)).IsBlock Set.univ :=
    isBlock_iff.mpr ⟨hconn, hcut, fun {_} _ _ hsub ↦ (Set.eq_univ_of_univ_subset hsub).symm⟩
  simpa [Set.ncard_univ] using hblk.ncard_le_blockOrder

end Families

/-! ### 4. The Block-Transversal Independent Set Theorem -/

section BlockTransversal

variable {V : Type*}

private lemma not_isIsolated_of_connected_of_ne_bot {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊥) (v : V) : ¬ G.IsIsolated v := by
  intro hiso
  have hex : ∃ x y, G.Adj x y := by
    by_contra! hall
    apply hne
    ext x y
    simp [hall x y]
  obtain ⟨x, y, hxy⟩ := hex
  have hw : ∃ w, w ≠ v := by
    by_cases hxv : x = v
    · exact ⟨y, hxv ▸ hxy.ne.symm⟩
    · exact ⟨x, hxv⟩
  obtain ⟨w, hwv⟩ := hw
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact hwv rfl
  | cons hadj _ => exact hiso _ hadj

private noncomputable def treePath {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r z : W) :
    T.Walk r z :=
  (hT.existsUnique_path r z).choose

private lemma treePath_isPath {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r z : W) :
    (treePath hT r z).IsPath :=
  (hT.existsUnique_path r z).choose_spec.1

private lemma treePath_eq {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) {r z : W}
    (q : T.Walk r z) (hq : q.IsPath) : q = treePath hT r z :=
  (hT.existsUnique_path r z).choose_spec.2 q hq

private lemma treePath_self {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (r : W) :
    treePath hT r r = .nil :=
  (treePath_eq hT .nil Walk.IsPath.nil).symm

private lemma walk_head_support {W : Type*} {T : SimpleGraph W} {x y : W} (w : T.Walk x y) :
    w.support.head? = some x := by
  cases w <;> rfl

private lemma walk_adj_dichotomy_of_isTree {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (r : W) {x y : W} (hadj : T.Adj x y) :
    treePath hT r y = (treePath hT r x).concat hadj ∨
      treePath hT r x = (treePath hT r y).concat hadj.symm := by
  by_cases hx : x ∈ (treePath hT r y).support
  · exact Or.inl (hT.isAcyclic.path_concat (treePath_isPath hT r x) (treePath_isPath hT r y)
      hadj hx)
  · have hy : y ∈ (treePath hT r x).support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (treePath_isPath hT r x) (treePath_isPath hT r y) hadj hx
    exact Or.inr (hT.isAcyclic.path_concat (treePath_isPath hT r y) (treePath_isPath hT r x)
      hadj.symm hy)

private lemma exists_parent_block_of_ne_root {G : SimpleGraph V}
    (hT : G.blockCutGraph.IsTree) (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    ∃ (P : G.BlockVertex) (c : G.CutVertex)
      (hPc : G.blockCutGraph.Adj (.inl P) (.inr c))
      (hcB : G.blockCutGraph.Adj (.inr c) (.inl B)),
      treePath hT (.inl B₀) (.inl B) =
        ((treePath hT (.inl B₀) (.inl P)).concat hPc).concat hcB := by
  have hrev_path : (treePath hT (.inl B₀) (.inl B)).reverse.IsPath :=
    (treePath_isPath hT (.inl B₀) (.inl B)).reverse
  cases hr : (treePath hT (.inl B₀) (.inl B)).reverse with
  | nil => exact False.elim (hB rfl)
  | @cons _ y₁ _ h₁ r₁ =>
    rcases y₁ with C | c
    · exact False.elim (G.not_blockCutGraph_adj_block_block B C h₁)
    · cases r₁ with
      | @cons _ y₂ _ h₂ r₂ =>
        rcases y₂ with P | w
        · refine ⟨P, c, h₂.symm, h₁.symm, ?_⟩
          rw [hr] at hrev_path
          have hr₂ : r₂.IsPath := hrev_path.of_cons.of_cons
          have hP_eq : r₂.reverse = treePath hT (.inl B₀) (.inl P) :=
            treePath_eq hT r₂.reverse hr₂.reverse
          have hB_eq : treePath hT (.inl B₀) (.inl B) =
              (Walk.cons h₁ (Walk.cons h₂ r₂)).reverse := by
            rw [← hr, Walk.reverse_reverse]
          simp only [Walk.reverse_cons, hP_eq] at hB_eq
          exact hB_eq
        · exact False.elim (G.not_blockCutGraph_adj_cutVertex_cutVertex c w h₂)

private lemma concat_concat_inj_cut_block {G : SimpleGraph V} {B₀ P P' B : G.BlockVertex}
    {c c' : G.CutVertex}
    {p : G.blockCutGraph.Walk (.inl B₀) (.inl P)}
    {p' : G.blockCutGraph.Walk (.inl B₀) (.inl P')}
    {hPc : G.blockCutGraph.Adj (.inl P) (.inr c)}
    {hcB : G.blockCutGraph.Adj (.inr c) (.inl B)}
    {hPc' : G.blockCutGraph.Adj (.inl P') (.inr c')}
    {hcB' : G.blockCutGraph.Adj (.inr c') (.inl B)}
    (heq : (p.concat hPc).concat hcB = (p'.concat hPc').concat hcB') :
    c = c' ∧ P = P' := by
  have hsupp : ((p.concat hPc).concat hcB).reverse.support =
      ((p'.concat hPc').concat hcB').reverse.support :=
    congrArg (fun w ↦ w.reverse.support) heq
  simp only [Walk.reverse_concat, Walk.support_cons] at hsupp
  injection hsupp with _ h1
  injection h1 with hc h2
  have hhead : p.reverse.support.head? = p'.reverse.support.head? := congrArg List.head? h2
  rw [walk_head_support p.reverse, walk_head_support p'.reverse] at hhead
  exact ⟨Sum.inr.inj hc, Sum.inl.inj (Option.some.inj hhead)⟩

private noncomputable def parentBlock {G : SimpleGraph V}
    (hT : G.blockCutGraph.IsTree) (B₀ B : G.BlockVertex) (hB : B ≠ B₀) : G.BlockVertex :=
  (exists_parent_block_of_ne_root hT B₀ B hB).choose

private noncomputable def parentCut {G : SimpleGraph V}
    (hT : G.blockCutGraph.IsTree) (B₀ B : G.BlockVertex) (hB : B ≠ B₀) : G.CutVertex :=
  (exists_parent_block_of_ne_root hT B₀ B hB).choose_spec.choose

private lemma parent_path_eq {G : SimpleGraph V}
    (hT : G.blockCutGraph.IsTree) (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    ∃ (hPc : G.blockCutGraph.Adj (.inl (parentBlock hT B₀ B hB)) (.inr (parentCut hT B₀ B hB)))
      (hcB : G.blockCutGraph.Adj (.inr (parentCut hT B₀ B hB)) (.inl B)),
      treePath hT (.inl B₀) (.inl B) =
        ((treePath hT (.inl B₀) (.inl (parentBlock hT B₀ B hB))).concat hPc).concat hcB :=
  (exists_parent_block_of_ne_root hT B₀ B hB).choose_spec.choose_spec

private lemma parent_length_lt {G : SimpleGraph V}
    (hT : G.blockCutGraph.IsTree) (B₀ B : G.BlockVertex) (hB : B ≠ B₀) :
    (treePath hT (.inl B₀) (.inl (parentBlock hT B₀ B hB))).length <
      (treePath hT (.inl B₀) (.inl B)).length := by
  obtain ⟨_, _, heq⟩ := parent_path_eq hT B₀ B hB
  rw [heq, Walk.length_concat, Walk.length_concat]
  omega

private lemma shared_vertex_parent_of_ne {G : SimpleGraph V}
    (hT : G.blockCutGraph.IsTree) (B₀ : G.BlockVertex) {B B' : G.BlockVertex} {z : V}
    (hzB : z ∈ (B : Set V)) (hzB' : z ∈ (B' : Set V)) (hBB' : B ≠ B')
    (hne_cut : ∀ (hB : B ≠ B₀), z ≠ (parentCut hT B₀ B hB : V)) :
    ∃ hB' : B' ≠ B₀, parentBlock hT B₀ B' hB' = B ∧ (parentCut hT B₀ B' hB' : V) = z := by
  have hset_ne : (B : Set V) ≠ (B' : Set V) := fun h ↦ hBB' (Subtype.ext h)
  let cz : G.CutVertex := ⟨z, B.property.isCutVertex_of_ne B'.property hset_ne hzB hzB'⟩
  have hadjB : G.blockCutGraph.Adj (.inl B) (.inr cz) :=
    (G.blockCutGraph_adj_block_cutVertex B cz).mpr hzB
  have hadjB' : G.blockCutGraph.Adj (.inl B') (.inr cz) :=
    (G.blockCutGraph_adj_block_cutVertex B' cz).mpr hzB'
  have hB_branch : treePath hT (.inl B₀) (.inr cz) =
      (treePath hT (.inl B₀) (.inl B)).concat hadjB := by
    rcases walk_adj_dichotomy_of_isTree hT (.inl B₀) hadjB with h1 | h2
    · exact h1
    · exfalso
      have hB : B ≠ B₀ := by
        intro hEq
        have hlen := congrArg Walk.length h2
        rw [Walk.length_concat, hEq, treePath_self hT (.inl B₀), Walk.length_nil] at hlen
        omega
      obtain ⟨hPc, hcB, heqB⟩ := parent_path_eq hT B₀ B hB
      have hsupp : (treePath hT (.inl B₀) (.inl B)).reverse.support =
          ((treePath hT (.inl B₀) (.inr cz)).concat hadjB.symm).reverse.support :=
        congrArg (fun w ↦ w.reverse.support) h2
      rw [heqB] at hsupp
      simp only [Walk.reverse_concat, Walk.support_cons] at hsupp
      injection hsupp with _ htail
      have hhead := congrArg List.head? htail
      rw [List.head?_cons, walk_head_support] at hhead
      have hc_eq : parentCut hT B₀ B hB = cz := Sum.inr.inj (Option.some.inj hhead)
      exact hne_cut hB (congrArg Subtype.val hc_eq).symm
  rcases walk_adj_dichotomy_of_isTree hT (.inl B₀) hadjB' with hA | hB'2
  · exfalso
    have heq_cz : (treePath hT (.inl B₀) (.inl B)).concat hadjB =
        (treePath hT (.inl B₀) (.inl B')).concat hadjB' :=
      hB_branch.symm.trans hA
    have hsupp := congrArg (fun w ↦ w.reverse.support) heq_cz
    simp only [Walk.reverse_concat, Walk.support_cons] at hsupp
    injection hsupp with _ htail
    have hhead : (treePath hT (.inl B₀) (.inl B)).reverse.support.head? =
        (treePath hT (.inl B₀) (.inl B')).reverse.support.head? := congrArg List.head? htail
    rw [walk_head_support, walk_head_support] at hhead
    exact hBB' (Sum.inl.inj (Option.some.inj hhead))
  · have heqB' : treePath hT (.inl B₀) (.inl B') =
        ((treePath hT (.inl B₀) (.inl B)).concat hadjB).concat hadjB'.symm := by
      rw [hB'2, hB_branch]
    have hB'_ne : B' ≠ B₀ := by
      intro hEq
      have hlen := congrArg Walk.length heqB'
      rw [Walk.length_concat, Walk.length_concat, hEq, treePath_self hT (.inl B₀),
        Walk.length_nil] at hlen
      omega
    obtain ⟨hPc', hcB', heq_parent⟩ := parent_path_eq hT B₀ B' hB'_ne
    obtain ⟨hc_eq, hP_eq⟩ := concat_concat_inj_cut_block (heq_parent.symm.trans heqB')
    exact ⟨hB'_ne, hP_eq, congrArg Subtype.val hc_eq⟩

private noncomputable def blockChoice {G : SimpleGraph V} [DecidableEq V]
    [DecidableEq G.BlockVertex] (hT : G.blockCutGraph.IsTree)
    (hnontriv : ∀ B : G.BlockVertex, (B : Set V).Nontrivial)
    (B₀ : G.BlockVertex) (v₀ : V) (B : G.BlockVertex) : Option V :=
  if hB : B = B₀ then
    some v₀
  else if blockChoice hT hnontriv B₀ v₀ (parentBlock hT B₀ B hB) =
      some (parentCut hT B₀ B hB : V) then
    none
  else
    some ((hnontriv B).exists_ne (parentCut hT B₀ B hB : V)).choose
termination_by (treePath hT (.inl B₀) (.inl B)).length
decreasing_by exact parent_length_lt hT B₀ B hB

private lemma blockChoice_root {G : SimpleGraph V} [DecidableEq V]
    [DecidableEq G.BlockVertex] (hT : G.blockCutGraph.IsTree)
    (hnontriv : ∀ B : G.BlockVertex, (B : Set V).Nontrivial)
    (B₀ : G.BlockVertex) (v₀ : V) :
    blockChoice hT hnontriv B₀ v₀ B₀ = some v₀ := by
  rw [blockChoice]
  simp

private lemma blockChoice_ne_root {G : SimpleGraph V} [DecidableEq V]
    [DecidableEq G.BlockVertex] (hT : G.blockCutGraph.IsTree)
    (hnontriv : ∀ B : G.BlockVertex, (B : Set V).Nontrivial)
    (B₀ : G.BlockVertex) (v₀ : V) {B : G.BlockVertex} (hB : B ≠ B₀) :
    blockChoice hT hnontriv B₀ v₀ B =
      if blockChoice hT hnontriv B₀ v₀ (parentBlock hT B₀ B hB) =
          some (parentCut hT B₀ B hB : V) then
        none
      else
        some ((hnontriv B).exists_ne (parentCut hT B₀ B hB : V)).choose := by
  conv_lhs => rw [blockChoice]
  simp only [hB, ↓reduceDIte]

/-- **Block-Transversal Independent Set Theorem.** Every finite connected simple graph `G` admits
a nonempty independent set `I` whose intersection with every block of `G` is nonempty. -/
theorem exists_isIndepSet_forall_isBlock_inter_nonempty [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ I : Set V, G.IsIndepSet I ∧ I.Nonempty ∧ ∀ B, G.IsBlock B → (I ∩ B).Nonempty := by
  classical
  have : Nonempty V := hconn.nonempty
  by_cases hbot : G = ⊥
  · subst hbot
    refine ⟨Set.univ, ?_, Set.univ_nonempty, fun B hB ↦ ?_⟩
    · intro u _ v _ _ hadj
      exact hadj
    · simpa using hB.nonempty
  · have hnontriv (B : G.BlockVertex) : (B : Set V).Nontrivial :=
      B.property.nontrivial_of_not_isIsolated B.property.nonempty.some_mem
        (not_isIsolated_of_connected_of_ne_bot hconn hbot _)
    have hT : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hconn
    obtain ⟨B₀_set, hB₀_blk, -⟩ := G.exists_isBlock_mem (Classical.arbitrary V)
    let B₀ : G.BlockVertex := ⟨B₀_set, hB₀_blk⟩
    let v₀ : V := B₀.property.nonempty.some
    have hv₀ : v₀ ∈ (B₀ : Set V) := B₀.property.nonempty.some_mem
    let ch : G.BlockVertex → Option V := blockChoice hT hnontriv B₀ v₀
    have choice_root : ch B₀ = some v₀ := blockChoice_root hT hnontriv B₀ v₀
    have choice_mem {B : G.BlockVertex} {z : V} (hz : ch B = some z) : z ∈ (B : Set V) := by
      by_cases hB : B = B₀
      · subst hB
        rw [choice_root, Option.some.injEq] at hz
        exact hz ▸ hv₀
      · dsimp only [ch] at hz
        rw [blockChoice_ne_root hT hnontriv B₀ v₀ hB] at hz
        split_ifs at hz
        rw [Option.some.injEq] at hz
        exact hz ▸ ((hnontriv B).exists_ne (parentCut hT B₀ B hB : V)).choose_spec.1
    have choice_ne_parentCut {B : G.BlockVertex} (hB : B ≠ B₀) {z : V}
        (hz : ch B = some z) : z ≠ (parentCut hT B₀ B hB : V) := by
      dsimp only [ch] at hz
      rw [blockChoice_ne_root hT hnontriv B₀ v₀ hB] at hz
      split_ifs at hz
      rw [Option.some.injEq] at hz
      exact hz ▸ ((hnontriv B).exists_ne (parentCut hT B₀ B hB : V)).choose_spec.2
    let I : Set V := {z : V | ∃ B : G.BlockVertex, ch B = some z}
    refine ⟨I, ?_, ⟨v₀, B₀, choice_root⟩, ?_⟩
    · intro u ⟨Bu, hBu⟩ v ⟨Bv, hBv⟩ huv hadj
      obtain ⟨Be_set, hBe_blk, huvBe⟩ := hadj.exists_isBlock_superset_pair
      let Be : G.BlockVertex := ⟨Be_set, hBe_blk⟩
      have huBe : u ∈ (Be : Set V) := huvBe (by simp)
      have hvBe : v ∈ (Be : Set V) := huvBe (by simp)
      have hnone_of_ne {B : G.BlockVertex} {w : V} (hw : ch B = some w)
          (hwBe : w ∈ (Be : Set V)) (hne : B ≠ Be) :
          ∃ hBe : Be ≠ B₀, ch Be = none ∧ (parentCut hT B₀ Be hBe : V) = w := by
        obtain ⟨hBe, hP, hc⟩ := shared_vertex_parent_of_ne hT B₀ (choice_mem hw) hwBe hne
          (fun hB ↦ choice_ne_parentCut hB hw)
        refine ⟨hBe, ?_, hc⟩
        dsimp only [ch] at hw ⊢
        rw [blockChoice_ne_root hT hnontriv B₀ v₀ hBe, hP, hc, hw]
        simp
      have hBu_ne : Bu ≠ Be := by
        intro hEq
        subst hEq
        have hBv_ne : Bv ≠ Be := fun h ↦ huv (Option.some.inj (hBu.symm.trans (h ▸ hBv)))
        obtain ⟨-, hBe_none, -⟩ := hnone_of_ne hBv hvBe hBv_ne
        exact Option.some_ne_none u (hBu.symm.trans hBe_none)
      have hBv_ne : Bv ≠ Be := by
        intro hEq
        subst hEq
        obtain ⟨-, hBe_none, -⟩ := hnone_of_ne hBu huBe hBu_ne
        exact Option.some_ne_none v (hBv.symm.trans hBe_none)
      obtain ⟨_, -, hcu⟩ := hnone_of_ne hBu huBe hBu_ne
      obtain ⟨_, -, hcv⟩ := hnone_of_ne hBv hvBe hBv_ne
      exact huv (hcu.symm.trans hcv)
    · intro B_set hB_blk
      let B : G.BlockVertex := ⟨B_set, hB_blk⟩
      by_cases hB : B = B₀
      · have hset : B_set = (B₀ : Set V) := congrArg Subtype.val hB
        exact ⟨v₀, ⟨B₀, choice_root⟩, hset.symm ▸ hv₀⟩
      · by_cases hp : ch (parentBlock hT B₀ B hB) = some (parentCut hT B₀ B hB : V)
        · obtain ⟨_, hcB, _⟩ := parent_path_eq hT B₀ B hB
          have hc_mem : (parentCut hT B₀ B hB : V) ∈ B_set :=
            (G.blockCutGraph_adj_cutVertex_block (parentCut hT B₀ B hB) B).mp hcB
          exact ⟨(parentCut hT B₀ B hB : V), ⟨parentBlock hT B₀ B hB, hp⟩, hc_mem⟩
        · let w := ((hnontriv B).exists_ne (parentCut hT B₀ B hB : V)).choose
          have hw_choice : ch B = some w := by
            dsimp only [ch] at hp ⊢
            rw [blockChoice_ne_root hT hnontriv B₀ v₀ hB]
            simp [hp, w]
          exact ⟨w, ⟨B, hw_choice⟩, choice_mem hw_choice⟩

/-- Every finite connected simple graph with at least one edge admits an independent set `I`
whose complement `Iᶜ` is nonempty and induces a subgraph of strictly smaller block order. -/
theorem exists_isIndepSet_blockOrder_induce_compl_lt [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊥) :
    ∃ I : Set V, G.IsIndepSet I ∧ (Iᶜ : Set V).Nonempty ∧
      (G.induce Iᶜ).blockOrder < G.blockOrder := by
  obtain ⟨I, hI, -, hHit⟩ := exists_isIndepSet_forall_isBlock_inter_nonempty hconn
  have hex : ∃ u v, G.Adj u v := by
    by_contra! hall
    apply hne
    ext u v
    simp [hall u v]
  obtain ⟨u, v, hadj⟩ := hex
  have hc : (Iᶜ : Set V).Nonempty := by
    by_cases hu : u ∈ I
    · exact ⟨v, fun hv ↦ hI hu hv hadj.ne hadj⟩
    · exact ⟨u, hu⟩
  refine ⟨I, hI, hc, ?_⟩
  have : Nonempty ↑(Iᶜ : Set V) := hc.to_subtype
  obtain ⟨B', hB', hcard'⟩ := (G.induce Iᶜ).exists_isBlock_ncard_eq_blockOrder
  obtain ⟨C, hC, hsub⟩ := (Copy.induce G Iᶜ).exists_isBlock_image_subset hB'
  obtain ⟨w, hwI, hwC⟩ := hHit C hC
  have hw_not_mem : w ∉ (Copy.induce G Iᶜ) '' B' := by
    rintro ⟨x, -, rfl⟩
    exact x.property hwI
  have hssub : (Copy.induce G Iᶜ) '' B' ⊂ C :=
    ⟨hsub, fun hCsub ↦ hw_not_mem (hCsub hwC)⟩
  calc
    (G.induce Iᶜ).blockOrder = B'.ncard := hcard'.symm
    _ = ((Copy.induce G Iᶜ) '' B').ncard :=
      (Set.ncard_image_of_injective B' (Copy.induce G Iᶜ).injective).symm
    _ < C.ncard := Set.ncard_lt_ncard hssub
    _ ≤ G.blockOrder := hC.ncard_le_blockOrder

end BlockTransversal

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- The 3-vertex path graph `pathGraph 3` has block order `2` (its two blocks are the bridge
edges `{0, 1}` and `{1, 2}`). -/
theorem blockOrder_pathGraph_three : (pathGraph 3).blockOrder = 2 :=
  (isTree_pathGraph_add_one 2).blockOrder_eq_two

/-- The 3-vertex cycle graph `cycleGraph 3` (`K₃`) has block order `3`. -/
theorem blockOrder_cycleGraph_three : (cycleGraph 3).blockOrder = 3 :=
  blockOrder_cycleGraph_add_three 0

/-- Deleting the block-transversal independent set `{0, 2}` of endpoints from `pathGraph 3`
leaves the singleton `{1}`, strictly reducing the block order from `2` to `1`. -/
theorem blockOrder_induce_compl_endpoints_pathGraph_three :
    (pathGraph 3).IsIndepSet ({0, 2} : Set (Fin 3)) ∧
      (({0, 2} : Set (Fin 3))ᶜ).Nonempty ∧
      ((pathGraph 3).induce ({0, 2} : Set (Fin 3))ᶜ).blockOrder = 1 := by
  have hind : (pathGraph 3).IsIndepSet ({0, 2} : Set (Fin 3)) := by
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [pathGraph_adj] at huv ⊢
  have hne : (({0, 2} : Set (Fin 3))ᶜ).Nonempty := ⟨1, by decide⟩
  refine ⟨hind, hne, ?_⟩
  have : Nonempty ↑(({0, 2} : Set (Fin 3))ᶜ) := hne.to_subtype
  rw [blockOrder_eq_one_iff]
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [induce_adj, bot_adj, iff_false]
  have hu1 : u = 1 := by
    fin_cases u <;> simp at hu ⊢
  have hv1 : v = 1 := by
    fin_cases v <;> simp at hv ⊢
  subst hu1 hv1
  exact fun h ↦ (pathGraph 3).ne_of_adj h rfl

/-- Deleting the non-transversal independent set `{0}` (missing the block `{1, 2}`) from
`pathGraph 3` leaves an induced edge `{1, 2}` whose block order is still `2`, demonstrating
that intersecting every block in `exists_isIndepSet_forall_isBlock_inter_nonempty` is essential
for strict block-order reduction. -/
theorem blockOrder_induce_compl_leaf_pathGraph_three :
    (pathGraph 3).IsIndepSet ({0} : Set (Fin 3)) ∧
      ((pathGraph 3).induce ({0} : Set (Fin 3))ᶜ).blockOrder = 2 := by
  refine ⟨Set.pairwise_singleton _ _, le_antisymm ?_ ?_⟩
  · exact ((pathGraph 3).blockOrder_induce_le _).trans_eq blockOrder_pathGraph_three
  · refine two_le_blockOrder_of_adj (u := ⟨1, by decide⟩) (v := ⟨2, by decide⟩) ?_
    simp [pathGraph_adj]

/-- Deleting the singleton independent set `{0}` from `cycleGraph 3` leaves the adjacent pair
`{1, 2}`, strictly reducing the block order from `3` to `2`. -/
theorem blockOrder_induce_compl_singleton_cycleGraph_three :
    (cycleGraph 3).IsIndepSet ({0} : Set (Fin 3)) ∧
      (({0} : Set (Fin 3))ᶜ).Nonempty ∧
      ((cycleGraph 3).induce ({0} : Set (Fin 3))ᶜ).blockOrder = 2 := by
  refine ⟨Set.pairwise_singleton _ _, ⟨1, by decide⟩, le_antisymm ?_ ?_⟩
  · refine (blockOrder_le_natCard _).trans ?_
    rw [Nat.card_eq_fintype_card]
    decide
  · refine two_le_blockOrder_of_adj (u := ⟨1, by decide⟩) (v := ⟨2, by decide⟩) ?_
    simp [cycleGraph_adj]

end Witnesses

end SimpleGraph
