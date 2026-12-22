module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircuit

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

/-!
# Circuit-Graph Reductions for the Chen--Yu Planar Circumference Theorem

This module upgrades the outer-cycle planar surgeries of `PlanarSurgery` to full `IsCircuitGraph`
preservation theorems used throughout the Chen--Yu induction:

* `IsCircuitGraph.of_outerDeleted_block`: deleting an outer vertex and restricting to a
  $2$-connected block preserving exterior reachability yields a circuit graph.
* `IsBlock.no_external_path`: no simple path of length $\ge 2$ between two vertices of a block has
  all internal vertices outside the block.
* `IsCircuitGraph.induce_compl_singleton_isVertexConnected_two_of_triangle`: deleting an outer
  vertex from a circuit graph with a triangle outer cycle preserves $2$-vertex-connectivity.
* `twoCutSplit_circuit`: splitting a circuit graph across an outer $2$-cut `{a, b}` and adding the
  boundary edge `s(a, b)` yields a circuit graph.
* `degTwoReduce_circuit`: smoothing a degree-$2$ outer vertex yields a circuit graph.
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Metric Real Set SimpleGraph TauCeti
open scoped unitInterval

/-! ### 1. Outer-deleted blocks and universal block helpers -/

section OuterDeletedBlock

variable {V : Type*}

private lemma mem_support_map_induce_val {G : SimpleGraph V} {s : Set V} {a b : s}
    (q : (G.induce s).Walk a b) {x : V}
    (hx : x ∈ (q.map (Embedding.induce s).toHom).support) :
    ∃ u : s, u ∈ q.support ∧ u.val = x := by
  rw [Walk.support_map, List.mem_map] at hx
  exact hx

private lemma val_mem_support_of_induce {G : SimpleGraph V} {s : Set V} {a b : V}
    {w : G.Walk a b} {hw : ∀ z ∈ w.support, z ∈ s} {u : s}
    (hu : u ∈ (w.induce s hw).support) : u.val ∈ w.support := by
  induction w with
  | nil =>
    simp only [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hu ⊢
    exact congrArg Subtype.val hu
  | cons _ _ ih =>
    simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (ih hu')

private lemma notMem_dropUntil_of_mem_takeUntil [DecidableEq V] {G : SimpleGraph V}
    {x y c z : V} {p : G.Walk x y} (hp : p.IsPath) (hcp : c ∈ p.support) (hzc : z ≠ c)
    (hz : z ∈ (p.takeUntil c hcp).support) : z ∉ (p.dropUntil c hcp).support := by
  intro hv_drop
  have hspec := p.take_spec hcp
  have hnd : ((p.takeUntil c hcp).append (p.dropUntil c hcp)).support.Nodup := by
    rw [hspec]; exact hp.support_nodup
  rw [Walk.support_append] at hnd
  have hlt : (p.takeUntil c hcp).support = (p.takeUntil c hcp).support.dropLast ++ [c] := by
    have hlast := Walk.getLast_support (p.takeUntil c hcp)
    exact (List.dropLast_append_getLast _).symm.trans (by rw [hlast])
  have hmem_t : z ∈ (p.takeUntil c hcp).support.dropLast := by
    rw [hlt, List.mem_append, List.mem_singleton] at hz
    exact hz.resolve_right hzc
  have hdrop_tail : z ∈ (p.dropUntil c hcp).support.tail := by
    cases hd : (p.dropUntil c hcp).support with
    | nil => exact (Walk.support_ne_nil _ hd).elim
    | cons h0 t0 =>
      have hh0 : h0 = c := by simpa [hd] using Walk.head_support (p.dropUntil c hcp)
      rw [hd, List.mem_cons] at hv_drop
      exact hv_drop.resolve_left (hh0 ▸ hzc)
  exact (List.nodup_append.mp hnd).2.2 z (List.dropLast_subset _ hmem_t) z hdrop_tail rfl

private lemma notMem_takeUntil_of_mem_dropUntil [DecidableEq V] {G : SimpleGraph V}
    {x y c z : V} {p : G.Walk x y} (hp : p.IsPath) (hcp : c ∈ p.support) (hzc : z ≠ c)
    (hz : z ∈ (p.dropUntil c hcp).support) : z ∉ (p.takeUntil c hcp).support :=
  fun ht ↦ notMem_dropUntil_of_mem_takeUntil hp hcp hzc ht hz

lemma isVertexConnected_two_of_natCard [Finite V] {G : SimpleGraph V}
    (h3 : 3 ≤ Nat.card V) (hconn : G.Connected) (hncut : ∀ v : V, ¬ G.IsCutVertex v) :
    G.IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff]
  refine ⟨?_, hconn, hncut⟩
  rw [ENat.card_eq_coe_natCard]
  exact_mod_cast h3

lemma not_isCutVertex_of_forall_avoid {G : SimpleGraph V} {v : V}
    (h : ∀ u w : V, u ≠ v → w ≠ v → ∃ p : G.Walk u w, v ∉ p.support) :
    ¬ G.IsCutVertex v := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨u, w, huv, hwv, -, hall⟩
  obtain ⟨p, hp⟩ := h u w huv hwv
  exact hp (hall p)

/-- **Outer-deleted block circuit preservation**: if `D` is a $2$-vertex-connected induced subgraph
of a circuit graph `(G, ν, γ, C)` missing an outer vertex `a ∈ C` such that every vertex outside
`D` reaches `a` avoiding `D`, then `G.induce D` is a circuit graph whose outer cycle `C_D`
preserves outer vertices/edges of `C`, places `V \ D` in `jordanOutside C_D`, and puts every
boundary attachment of `D` on `C_D`. -/
theorem IsCircuitGraph.of_outerDeleted_block [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) {a : V} (haC : a ∈ C) {D : Set V} (haD : a ∉ D)
    (hD2 : (G.induce D).IsVertexConnected 2)
    (hreach : ∀ x : V, x ∉ D → ∃ p : G.Walk a x, ∀ z ∈ p.support, z ∉ D) :
    ∃ C_D : List D,
      IsCircuitGraph (G.induce D) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_D ∧
      (∀ x : D, x.val ∈ C → x ∈ C_D) ∧
      (∀ x y : D, s(x.val, y.val) ∈ cycleEdgeSet C → s(x, y) ∈ cycleEdgeSet C_D) ∧
      (∀ x : V, x ∉ D → ν x ∈ jordanOutside (cycleCurve ν γ (C_D.map Subtype.val))) ∧
      (∀ (x : D) (y : V), G.Adj x.val y → y ∉ D → x ∈ C_D) := by
  obtain ⟨C_D, hOCD, hvert, hedge, hadj_out⟩ := block_outerCycle h.outer hD2
  have hCD_G : IsSimpleCycle G (C_D.map Subtype.val) :=
    isSimpleCycle_map_val_of_induce hOCD.cycle
  have ha_notCD : a ∉ C_D.map Subtype.val := fun hm ↦ by
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hm
    exact haD w.property
  have ha_out : ν a ∈ jordanOutside (cycleCurve ν γ (C_D.map Subtype.val)) :=
    h.outer.mem_jordanOutside_of_mem_parentCycle_of_notMem hCD_G haC ha_notCD
  have h_out : ∀ x : V, x ∉ D →
      ν x ∈ jordanOutside (cycleCurve ν γ (C_D.map Subtype.val)) := by
    intro x hxD
    obtain ⟨p, hp⟩ := hreach x hxD
    refine IsPlanarDrawing.mem_jordanOutside_of_walk_avoiding h.outer.drawing hCD_G p ha_out ?_
    intro z hz hm
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hm
    exact hp w.val hz w.property
  exact ⟨C_D, h.of_outerBlock hD2 hOCD h_out, hvert, hedge, h_out,
    fun x y hxy hyD ↦ hadj_out x y hxy (h_out y hyD)⟩

/-- A block of a finite graph with at least $3$ vertices is $2$-vertex-connected. -/
lemma IsBlock.isVertexConnected_two_of_natCard [Finite V] {H : SimpleGraph V} {B : Set V}
    (hB : H.IsBlock B) (h3 : 3 ≤ Nat.card B) : (H.induce B).IsVertexConnected 2 := by
  apply hB.isVertexConnected_two
  rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_natCard]
  exact_mod_cast h3

/-- No simple path of length $\ge 2$ between two vertices of a block `B` has all internal vertices
outside `B`. -/
theorem IsBlock.no_external_path {H : SimpleGraph V} {B : Set V} (hB : H.IsBlock B)
    {x y : V} (hxB : x ∈ B) (hyB : y ∈ B) (p : H.Walk x y) (hp : p.IsPath)
    (hlen : 2 ≤ p.length)
    (hint : ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ B) : False := by
  classical
  have hxy : x ≠ y := by
    intro hEq; subst hEq
    cases p with
    | nil => simp at hlen
    | cons _ p' =>
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 p'.end_mem_support
  let S : Set V := B ∪ {z : V | z ∈ p.support}
  have hsub : B ⊆ S := subset_union_left
  have hBS_conn : (H.induce S).Connected := by
    refine @SimpleGraph.Connected.mk S (H.induce S) (fun a b ↦ ?_) ⟨⟨x, hsub hxB⟩⟩
    have hreach_x : ∀ c : S, (H.induce S).Reachable c ⟨x, hsub hxB⟩ := by
      rintro ⟨c, hcB | hcp⟩
      · obtain ⟨q⟩ := hB.connected ⟨c, hcB⟩ ⟨x, hxB⟩
        exact ⟨(q.map (Embedding.induce B).toHom).induce S fun z hz ↦ Or.inl (by
          obtain ⟨w, -, rfl⟩ := mem_support_map_induce_val q hz; exact w.property)⟩
      · let q := (p.takeUntil c hcp).reverse
        exact ⟨q.induce S fun z hz ↦ Or.inr (by
          rw [Walk.support_reverse, List.mem_reverse] at hz
          exact p.support_takeUntil_subset_support hcp hz)⟩
    exact (hreach_x a).trans (hreach_x b).symm
  have hBS_ncut : ∀ v : S, ¬ (H.induce S).IsCutVertex v := by
    intro v
    have hne : ∃ a0 : S, a0 ≠ v ∧ a0.val ∈ B := by
      by_cases hvx : v.val = x
      · refine ⟨⟨y, hsub hyB⟩, fun hEq ↦ hxy ?_, hyB⟩
        rw [← hvx, ← congrArg Subtype.val hEq]
      · exact ⟨⟨x, hsub hxB⟩, fun hEq ↦ hvx (congrArg Subtype.val hEq).symm, hxB⟩
    obtain ⟨a0, ha0_ne, ha0B⟩ := hne
    have hB_to_a0 : ∀ (b0 : V) (hb0B : b0 ∈ B), b0 ≠ v.val →
        ∃ r : (H.induce S).Walk ⟨b0, Or.inl hb0B⟩ a0, v ∉ r.support := by
      intro b0 hb0B hb0v
      by_cases hvB : v.val ∈ B
      · obtain ⟨r, hr⟩ := exists_walk_forall_mem_support_mem_and_ne
          hB.connected hB.not_isCutVertex hb0B ha0B hb0v
          (fun hEq ↦ ha0_ne (Subtype.ext hEq))
        refine ⟨r.induce S fun z hz ↦ Or.inl (hr z hz).1, fun hv_mem ↦ ?_⟩
        exact (hr v.val (val_mem_support_of_induce hv_mem)).2 rfl
      · obtain ⟨q⟩ := hB.connected ⟨b0, hb0B⟩ ⟨a0.val, ha0B⟩
        let r : H.Walk b0 a0.val := q.map (Embedding.induce B).toHom
        refine ⟨r.induce S fun z hz ↦ Or.inl ?_, fun hv_mem ↦ ?_⟩
        · obtain ⟨w, -, rfl⟩ := mem_support_map_induce_val q hz; exact w.property
        · obtain ⟨w, -, hwv⟩ := mem_support_map_induce_val q (val_mem_support_of_induce hv_mem)
          exact hvB (hwv ▸ w.property)
    have hto_a0 : ∀ c : S, c ≠ v → ∃ r : (H.induce S).Walk c a0, v ∉ r.support := by
      rintro ⟨c, hcB | hcp⟩ hcv
      · exact hB_to_a0 c hcB (fun hEq ↦ hcv (Subtype.ext hEq))
      · by_cases hv_take : v.val ∈ (p.takeUntil c hcp).support
        · have hv_not_drop : v.val ∉ (p.dropUntil c hcp).support :=
            notMem_dropUntil_of_mem_takeUntil hp hcp
              (fun hEq ↦ hcv (Subtype.ext hEq.symm)) hv_take
          have hyv : y ≠ v.val := fun hEq ↦
            hv_not_drop (hEq ▸ (p.dropUntil c hcp).end_mem_support)
          obtain ⟨r2, hr2v⟩ := hB_to_a0 y hyB hyv
          let r1 : (H.induce S).Walk ⟨c, Or.inr hcp⟩ ⟨y, Or.inl hyB⟩ :=
            (p.dropUntil c hcp).induce S fun z hz ↦
              Or.inr (p.support_dropUntil_subset_support hcp hz)
          refine ⟨r1.append r2, fun hv_mem ↦ ?_⟩
          rcases (Walk.mem_support_append_iff r1 r2).mp hv_mem with h1 | h2
          · exact hv_not_drop (val_mem_support_of_induce h1)
          · exact hr2v h2
        · have hxv : x ≠ v.val := fun hEq ↦
            hv_take (hEq ▸ (p.takeUntil c hcp).start_mem_support)
          obtain ⟨r2, hr2v⟩ := hB_to_a0 x hxB hxv
          let r1 : (H.induce S).Walk ⟨c, Or.inr hcp⟩ ⟨x, Or.inl hxB⟩ :=
            (p.takeUntil c hcp).reverse.induce S fun z hz ↦ Or.inr (by
              rw [Walk.support_reverse, List.mem_reverse] at hz
              exact p.support_takeUntil_subset_support hcp hz)
          refine ⟨r1.append r2, fun hv_mem ↦ ?_⟩
          rcases (Walk.mem_support_append_iff r1 r2).mp hv_mem with h1 | h2
          · have hv' := val_mem_support_of_induce h1
            rw [Walk.support_reverse, List.mem_reverse] at hv'
            exact hv_take hv'
          · exact hr2v h2
    refine not_isCutVertex_of_forall_avoid fun u w huv hwv ↦ ?_
    obtain ⟨r1, hr1⟩ := hto_a0 u huv
    obtain ⟨r2, hr2⟩ := hto_a0 w hwv
    refine ⟨r1.append r2.reverse, fun hv_mem ↦ ?_⟩
    rcases (Walk.mem_support_append_iff r1 r2.reverse).mp hv_mem with h1 | h2
    · exact hr1 h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hr2 h2
  have hSeq : B = S := hB.eq_of_subset hBS_conn hBS_ncut hsub
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hxw p' =>
    cases p' with
    | nil => simp at hlen
    | @cons _ w2 _ hww2 p'' =>
      have hw_mem : w ∈ (Walk.cons hxw (Walk.cons hww2 p'')).support := by simp
      have hnd := hp.support_nodup
      rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
      have hwx : w ≠ x := fun hEq ↦ hnd.1 (by simp [hEq])
      have hwy : w ≠ y := fun hEq ↦ hnd.2.1 (hEq ▸ p''.end_mem_support)
      have hw_notB : w ∉ B := hint w hw_mem hwx hwy
      exact hw_notB (hSeq ▸ Or.inr hw_mem)

/-- Deleting an outer vertex of a circuit graph whose outer cycle is a triangle `[a, b, c]`
(with `4 ≤ Nat.card V`) yields a $2$-vertex-connected graph. -/
theorem IsCircuitGraph.induce_compl_singleton_isVertexConnected_two_of_triangle [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {C : List V} (h : IsCircuitGraph G ν γ C) {a b c : V} (hC : C = [a, b, c])
    (h4 : 4 ≤ Nat.card V) :
    (G.induce ({w : V | w ≠ a} : Set V)).IsVertexConnected 2 := by
  let Va : Set V := {w : V | w ≠ a}
  let H : SimpleGraph Va := G.induce Va
  have hba : b ≠ a := fun hEq ↦ (List.nodup_cons.mp (hC ▸ h.outer.cycle.1)).1 (by simp [hEq])
  have hH_conn : H.Connected :=
    @SimpleGraph.Connected.mk Va H (fun x y ↦ by
      obtain ⟨p, hpa⟩ := h.exists_walk_notMem x.property y.property
      exact ⟨p.induce Va fun z hz hEq ↦ hpa (hEq ▸ hz)⟩) ⟨⟨b, hba⟩⟩
  have hH_ncut : ∀ v : Va, ¬ H.IsCutVertex v := by
    intro v hcut
    obtain ⟨k, hk0, hk1, -, -, -⟩ := deleteOuter_cutVertex_dichotomy h hC hcut
    simp at hk1
    omega
  have hcard : 3 ≤ Nat.card Va := by
    have hcompl : Va ∪ {a} = (Set.univ : Set V) := by
      ext w; simp [Va, eq_or_ne]
    have h4u : (4 : ENat) ≤ (Set.univ : Set V).encard := by
      rw [Set.encard_univ, ENat.card_eq_coe_natCard]; exact_mod_cast h4
    have hle : (Set.univ : Set V).encard ≤ Va.encard + 1 := by
      rw [← hcompl]
      exact (Set.encard_union_le Va {a}).trans (by rw [Set.encard_singleton])
    have h3Va : (3 : ENat) ≤ Va.encard := by
      have : (3 : ENat) + 1 ≤ Va.encard + 1 := by
        calc (3 : ENat) + 1 = 4 := by norm_num
          _ ≤ (Set.univ : Set V).encard := h4u
          _ ≤ Va.encard + 1 := hle
      exact ENat.add_le_add_iff_right (by simp) |>.mp this
    rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_natCard] at h3Va
    exact_mod_cast h3Va
  exact isVertexConnected_two_of_natCard hcard hH_conn hH_ncut

end OuterDeletedBlock

/-! ### 2. Outer 2-cut split (`twoCutSplit_circuit`) -/

section TwoCutSplit

variable {V : Type*}

private lemma mem_support_pL_or_pR_of_mem_cycle {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {a b : V} {pL pR : G.Walk a b}
    (hC_edges : ∀ e : Sym2 V, e ∈ cycleEdgeSet C ↔ e ∈ pL.edges ∨ e ∈ pR.edges)
    {w : V} (hw : w ∈ C) : w ∈ pL.support ∨ w ∈ pR.support := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have he : s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by have := hC.2.1; omega))) ∈
      cycleEdgeSet C := ⟨i, hi, rfl⟩
  rcases (hC_edges _).mp he with hL | hR
  · exact Or.inl (pL.fst_mem_support_of_mem_edges hL)
  · exact Or.inr (pR.fst_mem_support_of_mem_edges hR)

/-- **Outer $2$-cut circuit preservation**: splitting a circuit graph `(G, ν, γ, C)` along a
$2$-cut `{a, b}` (`a, b ∈ C`) into `L` (containing the outer arc `pL` of length $\ge 3$ vertices)
and adding the edge `s(a, b)` yields a circuit graph with outer cycle `pL.support` and outer edge
`s(a, b)`. -/
theorem twoCutSplit_circuit [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) {a b : V} (hab : a ≠ b)
    {L : Set V} (haL : a ∈ L) (hbL : b ∈ L)
    {pL pR : G.Walk a b} (hpL : pL.IsPath) (hpR : pR.IsPath)
    (hinter : ∀ x, x ∈ pL.support → x ∈ pR.support → x = a ∨ x = b)
    (hC_edges : ∀ e : Sym2 V, e ∈ cycleEdgeSet C ↔ e ∈ pL.edges ∨ e ∈ pR.edges)
    (hpL_sub : ∀ x ∈ pL.support, x ∈ L)
    (hpR_inter : ∀ x ∈ pR.support, x ∈ L → x = a ∨ x = b)
    (hpL_len : 3 ≤ pL.support.length)
    (hcut : ∀ x ∈ L, x ≠ a → x ≠ b → ∀ y : V, G.Adj x y → y ∈ L) :
    ∃ (C_L : List L)
      (γL : ∀ ⦃u v : L⦄,
        (addEdge (G.induce L) ⟨a, haL⟩ ⟨b, hbL⟩).Adj u v → _root_.Path (ν u.val) (ν v.val)),
      IsCircuitGraph (addEdge (G.induce L) ⟨a, haL⟩ ⟨b, hbL⟩)
        (ν ∘ Subtype.val) γL C_L ∧
      C_L.map Subtype.val = pL.support ∧
      s((⟨a, haL⟩ : L), ⟨b, hbL⟩) ∈ cycleEdgeSet C_L := by
  classical
  let a' : L := ⟨a, haL⟩
  let b' : L := ⟨b, hbL⟩
  let G_L : SimpleGraph L := addEdge (G.induce L) a' b'
  have hstay_L : ∀ {u w : V} (q : G.Walk u w), u ∈ L →
      a ∉ q.support → b ∉ q.support →
      ∀ z ∈ q.support, z ∈ L ∧ z ≠ a ∧ z ≠ b := by
    intro u w q huL hqa hqb
    induction q with
    | @nil u0 =>
      intro z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact ⟨huL, fun hEq ↦ hqa (by simp [hEq]), fun hEq ↦ hqb (by simp [hEq])⟩
    | @cons u1 u2 w0 hu12 q' ih =>
      have hu1a : u1 ≠ a := fun hEq ↦ hqa (by simp [hEq])
      have hu1b : u1 ≠ b := fun hEq ↦ hqb (by simp [hEq])
      have hu2L : u2 ∈ L := hcut u1 huL hu1a hu1b u2 hu12
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨huL, hu1a, hu1b⟩
      · exact ih hu2L (fun hm ↦ hqa (List.mem_cons_of_mem u1 hm))
          (fun hm ↦ hqb (List.mem_cons_of_mem u1 hm)) z hz'
  have hreach : ∀ x ∈ L, x ≠ a → x ≠ b →
      ∃ w ∈ pL.support, w ≠ a ∧ w ≠ b ∧
        ∃ q : G.Walk x w, ∀ z ∈ q.support, z ∈ L ∧ z ≠ a ∧ z ≠ b := by
    intro x hxL hxa hxb
    obtain ⟨w, hwC, hwa, hwb, q, hqa, hqb⟩ := h.noInnerTwoCut a b x hxa hxb
    have hq_in := hstay_L q hxL hqa hqb
    have hwL : w ∈ L := (hq_in w q.end_mem_support).1
    have hw_pL : w ∈ pL.support := by
      rcases mem_support_pL_or_pR_of_mem_cycle h.outer.cycle hC_edges hwC with h1 | h2
      · exact h1
      · rcases hpR_inter w h2 hwL with rfl | rfl
        · exact (hwa rfl).elim
        · exact (hwb rfl).elim
    exact ⟨w, hw_pL, hwa, hwb, q, hq_in⟩
  obtain ⟨C_L, γL, hOCD_L, hCL_map, hab_mem⟩ :=
    twoCutSplit_outerCycle h.outer hab haL hbL hpL hpR hinter hC_edges hpL_sub hpR_inter hpL_len
      hreach
  have hmem_CL : ∀ x : L, x.val ∈ pL.support → x ∈ C_L := by
    intro x hx
    rw [← hCL_map, List.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact Subtype.ext hyx ▸ hy
  let liftL : (G.induce L) →g G_L := ⟨id, fun huv ↦ Or.inl huv⟩
  have hGL_ab : G_L.Adj a' b' :=
    Or.inr ⟨rfl, fun hEq ↦ hab (congrArg Subtype.val hEq)⟩
  have hGL_conn : G_L.Connected := by
    refine @SimpleGraph.Connected.mk L G_L (fun x y ↦ ?_) ⟨a'⟩
    have hto_a : ∀ x : L, G_L.Reachable x a' := by
      intro x
      by_cases hxa : x = a'
      · rw [hxa]
      · by_cases hxb : x = b'
        · rw [hxb]; exact hGL_ab.symm.reachable
        · obtain ⟨w, hwpL, -, -, q, hq⟩ := hreach x.val x.property
            (fun hEq ↦ hxa (Subtype.ext hEq)) (fun hEq ↦ hxb (Subtype.ext hEq))
          have h1 : G_L.Reachable x ⟨w, hpL_sub w hwpL⟩ :=
            ⟨(q.induce L fun z hz ↦ (hq z hz).1).map liftL⟩
          let q2 := (pL.takeUntil w hwpL).reverse
          have h2 : G_L.Reachable ⟨w, hpL_sub w hwpL⟩ a' :=
            ⟨(q2.induce L fun z hz ↦ hpL_sub z (by
              rw [Walk.support_reverse, List.mem_reverse] at hz
              exact pL.support_takeUntil_subset_support hwpL hz)).map liftL⟩
          exact h1.trans h2
    exact (hto_a x).trans (hto_a y).symm
  have hGL_ncut : ∀ z : L, ¬ G_L.IsCutVertex z := by
    intro z
    by_cases hza : z = a'
    · subst hza
      have hto_b : ∀ x : L, x ≠ a' → ∃ r : G_L.Walk x b', a' ∉ r.support := by
        intro x hxa
        by_cases hxb : x = b'
        · subst hxb
          exact ⟨Walk.nil, fun hm ↦ hxa (List.mem_singleton.mp hm).symm⟩
        · obtain ⟨w, hwpL, hwa, -, q, hq⟩ := hreach x.val x.property
            (fun hEq ↦ hxa (Subtype.ext hEq)) (fun hEq ↦ hxb (Subtype.ext hEq))
          let r1 : G_L.Walk x ⟨w, hpL_sub w hwpL⟩ :=
            (q.induce L fun u hu ↦ (hq u hu).1).map liftL
          have hr1_a : a' ∉ r1.support := fun hm ↦ by
            rw [Walk.support_map, List.mem_map] at hm
            obtain ⟨u, hu, rfl⟩ := hm
            exact (hq a (val_mem_support_of_induce hu)).2.1 rfl
          have ha_not_drop : a ∉ (pL.dropUntil w hwpL).support :=
            notMem_dropUntil_of_mem_takeUntil hpL hwpL hwa.symm (Walk.start_mem_support _)
          let r2 : G_L.Walk ⟨w, hpL_sub w hwpL⟩ b' :=
            ((pL.dropUntil w hwpL).induce L fun u hu ↦
              hpL_sub u (pL.support_dropUntil_subset_support hwpL hu)).map liftL
          have hr2_a : a' ∉ r2.support := fun hm ↦ by
            rw [Walk.support_map, List.mem_map] at hm
            obtain ⟨u, hu, rfl⟩ := hm
            exact ha_not_drop (val_mem_support_of_induce hu)
          refine ⟨r1.append r2, fun hm ↦ ?_⟩
          rcases (Walk.mem_support_append_iff r1 r2).mp hm with h1 | h2
          · exact hr1_a h1
          · exact hr2_a h2
      refine not_isCutVertex_of_forall_avoid fun u w hua hwa ↦ ?_
      obtain ⟨r1, hr1⟩ := hto_b u hua
      obtain ⟨r2, hr2⟩ := hto_b w hwa
      refine ⟨r1.append r2.reverse, fun hm ↦ ?_⟩
      rcases (Walk.mem_support_append_iff r1 r2.reverse).mp hm with h1 | h2
      · exact hr1 h1
      · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hr2 h2
    · by_cases hzb : z = b'
      · subst hzb
        have hto_a : ∀ x : L, x ≠ b' → ∃ r : G_L.Walk x a', b' ∉ r.support := by
          intro x hxb
          by_cases hxa : x = a'
          · subst hxa
            exact ⟨Walk.nil, fun hm ↦ hxb (List.mem_singleton.mp hm).symm⟩
          · obtain ⟨w, hwpL, -, hwb, q, hq⟩ := hreach x.val x.property
              (fun hEq ↦ hxa (Subtype.ext hEq)) (fun hEq ↦ hxb (Subtype.ext hEq))
            let r1 : G_L.Walk x ⟨w, hpL_sub w hwpL⟩ :=
              (q.induce L fun u hu ↦ (hq u hu).1).map liftL
            have hr1_b : b' ∉ r1.support := fun hm ↦ by
              rw [Walk.support_map, List.mem_map] at hm
              obtain ⟨u, hu, rfl⟩ := hm
              exact (hq b (val_mem_support_of_induce hu)).2.2 rfl
            have hb_not_take : b ∉ (pL.takeUntil w hwpL).support :=
              notMem_takeUntil_of_mem_dropUntil hpL hwpL hwb.symm (Walk.end_mem_support _)
            let r2 : G_L.Walk ⟨w, hpL_sub w hwpL⟩ a' :=
              ((pL.takeUntil w hwpL).reverse.induce L fun u hu ↦ hpL_sub u (by
                rw [Walk.support_reverse, List.mem_reverse] at hu
                exact pL.support_takeUntil_subset_support hwpL hu)).map liftL
            have hr2_b : b' ∉ r2.support := fun hm ↦ by
              rw [Walk.support_map, List.mem_map] at hm
              obtain ⟨u, hu, rfl⟩ := hm
              have hu' := val_mem_support_of_induce hu
              rw [Walk.support_reverse, List.mem_reverse] at hu'
              exact hb_not_take hu'
            refine ⟨r1.append r2, fun hm ↦ ?_⟩
            rcases (Walk.mem_support_append_iff r1 r2).mp hm with h1 | h2
            · exact hr1_b h1
            · exact hr2_b h2
        refine not_isCutVertex_of_forall_avoid fun u w hub hwb ↦ ?_
        obtain ⟨r1, hr1⟩ := hto_a u hub
        obtain ⟨r2, hr2⟩ := hto_a w hwb
        refine ⟨r1.append r2.reverse, fun hm ↦ ?_⟩
        rcases (Walk.mem_support_append_iff r1 r2.reverse).mp hm with h1 | h2
        · exact hr1 h1
        · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hr2 h2
      · have hto_a : ∀ x : L, x ≠ z → ∃ r : G_L.Walk x a', z ∉ r.support := by
          intro x hxz
          obtain ⟨q, hqz⟩ := h.exists_walk_notMem
            (fun hEq ↦ hxz (Subtype.ext hEq)) (fun hEq ↦ hza (Subtype.ext hEq.symm))
          have hind : ∀ {u w0 : V} (r : G.Walk u w0) (huL : u ∈ L), w0 = a →
              z.val ∉ r.support → ∃ t : G_L.Walk ⟨u, huL⟩ a', z ∉ t.support := by
            intro u w0 r huL hw0 hrz
            induction r with
            | @nil u0 =>
              subst hw0
              exact ⟨Walk.nil, fun hm ↦ hza (List.mem_singleton.mp hm)⟩
            | @cons u1 u2 w1 hu12 r' ih =>
              have hu1z : (⟨u1, huL⟩ : L) ≠ z := fun hEq ↦
                hrz (by rw [← congrArg Subtype.val hEq]; exact Walk.start_mem_support _)
              by_cases hu1a : u1 = a
              · subst hu1a
                exact ⟨Walk.nil, fun hm ↦ hu1z (List.mem_singleton.mp hm).symm⟩
              · by_cases hu1b : u1 = b
                · subst hu1b
                  refine ⟨Walk.cons hGL_ab.symm Walk.nil, fun hm ↦ ?_⟩
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hm
                  rcases hm with h1 | h2
                  · exact hzb h1
                  · exact hza h2
                · have hu2L : u2 ∈ L := hcut u1 huL hu1a hu1b u2 hu12
                  obtain ⟨t', ht'z⟩ := ih hu2L hw0 (fun hm ↦ hrz (List.mem_cons_of_mem u1 hm))
                  refine ⟨Walk.cons
                    (Or.inl (show (G.induce L).Adj ⟨u1, huL⟩ ⟨u2, hu2L⟩ from hu12)) t', fun hm ↦ ?_⟩
                  rcases List.mem_cons.mp hm with h1 | h2
                  · exact hu1z h1.symm
                  · exact ht'z h2
          exact hind q x.property rfl hqz
        refine not_isCutVertex_of_forall_avoid fun u w huz hwz ↦ ?_
        obtain ⟨r1, hr1⟩ := hto_a u huz
        obtain ⟨r2, hr2⟩ := hto_a w hwz
        refine ⟨r1.append r2.reverse, fun hm ↦ ?_⟩
        rcases (Walk.mem_support_append_iff r1 r2.reverse).mp hm with h1 | h2
        · exact hr1 h1
        · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hr2 h2
  have hGL_conn2 : G_L.IsVertexConnected 2 := by
    have hcard : 3 ≤ Nat.card L := by
      have hsub : {w : V | w ∈ pL.support} ⊆ L := fun w hw ↦ hpL_sub w hw
      have h1 : (pL.support.length : ENat) ≤ ({w : V | w ∈ pL.support} : Set V).encard := by
        have hEq : ({w : V | w ∈ pL.support} : Set V) = ↑pL.support.toFinset := by
          ext w; simp
        rw [hEq, Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup hpL.support_nodup]
      have h3L : (3 : ENat) ≤ L.encard :=
        (by exact_mod_cast hpL_len : (3 : ENat) ≤ pL.support.length).trans
          (h1.trans (Set.encard_le_encard hsub))
      rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_natCard] at h3L
      exact_mod_cast h3L
    exact isVertexConnected_two_of_natCard hcard hGL_conn hGL_ncut
  refine ⟨C_L, γL, ⟨hOCD_L, hGL_conn2, ?_⟩, hCL_map, hab_mem⟩
  intro x y z hzx hzy
  obtain ⟨w0, hw0C, hw0x, hw0y, p, hpx, hpy⟩ := h.noInnerTwoCut x.val y.val z.val
    (fun hEq ↦ hzx (Subtype.ext hEq)) (fun hEq ↦ hzy (Subtype.ext hEq))
  have haux : ∀ {u w1 : V} (q : G.Walk u w1) (huL : u ∈ L), w1 ∈ C →
      x.val ∉ q.support → y.val ∉ q.support →
      ∃ w : L, w ∈ C_L ∧ w ≠ x ∧ w ≠ y ∧
        ∃ r : G_L.Walk ⟨u, huL⟩ w, x ∉ r.support ∧ y ∉ r.support := by
    intro u w1 q huL hw1C hqx hqy
    induction q with
    | @nil u0 =>
      have hu_pL : u0 ∈ pL.support := by
        rcases mem_support_pL_or_pR_of_mem_cycle h.outer.cycle hC_edges hw1C with h1 | h2
        · exact h1
        · rcases hpR_inter u0 h2 huL with rfl | rfl
          · exact pL.start_mem_support
          · exact pL.end_mem_support
      have hux : (⟨u0, huL⟩ : L) ≠ x := fun hEq ↦
        hqx (by rw [← congrArg Subtype.val hEq]; exact Walk.start_mem_support _)
      have huy : (⟨u0, huL⟩ : L) ≠ y := fun hEq ↦
        hqy (by rw [← congrArg Subtype.val hEq]; exact Walk.start_mem_support _)
      exact ⟨⟨u0, huL⟩, hmem_CL _ hu_pL, hux, huy, Walk.nil,
        fun hm ↦ hux (List.mem_singleton.mp hm).symm,
        fun hm ↦ huy (List.mem_singleton.mp hm).symm⟩
    | @cons u1 u2 w2 hu12 q' ih =>
      have hu1x : (⟨u1, huL⟩ : L) ≠ x := fun hEq ↦
        hqx (by rw [← congrArg Subtype.val hEq]; exact Walk.start_mem_support _)
      have hu1y : (⟨u1, huL⟩ : L) ≠ y := fun hEq ↦
        hqy (by rw [← congrArg Subtype.val hEq]; exact Walk.start_mem_support _)
      by_cases hu2L : u2 ∈ L
      · obtain ⟨w, hwCL, hwx, hwy, r', hr'x, hr'y⟩ := ih hu2L hw1C
          (fun hm ↦ hqx (List.mem_cons_of_mem u1 hm))
          (fun hm ↦ hqy (List.mem_cons_of_mem u1 hm))
        refine ⟨w, hwCL, hwx, hwy, Walk.cons
          (Or.inl (show (G.induce L).Adj ⟨u1, huL⟩ ⟨u2, hu2L⟩ from hu12)) r', ?_, ?_⟩
        · intro hm; rcases List.mem_cons.mp hm with h1 | h2
          · exact hu1x h1.symm
          · exact hr'x h2
        · intro hm; rcases List.mem_cons.mp hm with h1 | h2
          · exact hu1y h1.symm
          · exact hr'y h2
      · have hu1_ab : u1 = a ∨ u1 = b := by
          by_contra hnab; push Not at hnab
          exact hu2L (hcut u1 huL hnab.1 hnab.2 u2 hu12)
        have hu1_pL : u1 ∈ pL.support := by
          rcases hu1_ab with rfl | rfl
          · exact pL.start_mem_support
          · exact pL.end_mem_support
        exact ⟨⟨u1, huL⟩, hmem_CL _ hu1_pL, hu1x, hu1y, Walk.nil,
          fun hm ↦ hu1x (List.mem_singleton.mp hm).symm,
          fun hm ↦ hu1y (List.mem_singleton.mp hm).symm⟩
  exact haux p z.property hw0C hpx hpy

end TwoCutSplit

/-! ### 3. Degree-2 outer-vertex reduction (`degTwoReduce_circuit`) -/

section DegTwoReduce

variable {V : Type*}

/-- **Degree-$2$ outer-vertex circuit reduction**: smoothing a degree-$2$ outer-cycle vertex `v`
with neighbors `a, b` in a circuit graph with at least $4$ vertices produces a circuit graph on
`{w | w ≠ v}` with added edge `s(a, b)` on its outer cycle. -/
theorem degTwoReduce_circuit [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsCircuitGraph G ν γ C) (h4 : 4 ≤ Nat.card V)
    {v a b : V} (hvC : v ∈ C) (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hdeg : ∀ y : V, G.Adj v y → y = a ∨ y = b) :
    ∃ (C' : List ({w : V | w ≠ v} : Set V))
      (γ' : ∀ ⦃x y : ({w : V | w ≠ v} : Set V)⦄,
        (addEdge (G.induce ({w : V | w ≠ v} : Set V))
          ⟨a, hva.ne.symm⟩ ⟨b, hvb.ne.symm⟩).Adj x y → _root_.Path (ν x.val) (ν y.val)),
      IsCircuitGraph (addEdge (G.induce ({w : V | w ≠ v} : Set V))
        ⟨a, hva.ne.symm⟩ ⟨b, hvb.ne.symm⟩) (ν ∘ Subtype.val) γ' C' ∧
      s((⟨a, hva.ne.symm⟩ : ({w : V | w ≠ v} : Set V)),
        ⟨b, hvb.ne.symm⟩) ∈ cycleEdgeSet C' := by
  obtain ⟨P, k, hrot_eq, hP_len⟩ := exists_rotate_head h.outer.cycle hvC
  have hrot : IsCircuitGraph G ν γ (v :: P) := hrot_eq ▸ h.rotate k
  have hnodup : (v :: P).Nodup := hrot.outer.cycle.1
  rw [List.nodup_cons] at hnodup
  obtain ⟨hv_notP, hP_nodup⟩ := hnodup
  have hP0_adj : G.Adj v (P[0]'(by omega)) := by
    have hadj := hrot.outer.cycle.2.2 0 (by simp)
    have hmod : (0 + 1) % (v :: P).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
    simpa only [hmod, List.getElem_cons_zero, List.getElem_cons_succ] using hadj
  have hlast_eq : (v :: P)[P.length]'(by simp) = P[P.length - 1]'(by omega) := by
    rw [List.getElem_cons]
    simp [show P.length ≠ 0 by omega]
  have hPlast_adj : G.Adj v (P[P.length - 1]'(by omega)) := by
    have hadj := hrot.outer.cycle.2.2 P.length (by simp)
    have hmod : (P.length + 1) % (v :: P).length = 0 := by
      rw [List.length_cons, Nat.mod_self]
    have hstep : G.Adj (P[P.length - 1]'(by omega)) v := by
      simpa only [hmod, hlast_eq, List.getElem_cons_zero] using hadj
    exact hstep.symm
  have hP0_ne_last : P[0]'(by omega) ≠ P[P.length - 1]'(by omega) := by
    intro hEq
    have hinj := List.nodup_iff_injective_getElem.mp hP_nodup
    have hfin : (⟨0, by omega⟩ : Fin P.length) = ⟨P.length - 1, by omega⟩ := hinj hEq
    simp only [Fin.mk.injEq] at hfin; omega
  have hP_ends : (P[0]'(by omega) = a ∧ P[P.length - 1]'(by omega) = b) ∨
      (P[0]'(by omega) = b ∧ P[P.length - 1]'(by omega) = a) := by
    rcases hdeg _ hP0_adj with h1 | h1 <;> rcases hdeg _ hPlast_adj with h2 | h2
    · exact (hP0_ne_last (h1.trans h2.symm)).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact (hP0_ne_last (h1.trans h2.symm)).elim
  have hP_ge3 : 3 ≤ P.length := by
    by_contra hlt
    have hP2 : P.length = 2 := by omega
    have hC1_sub : ∀ w ∈ (v :: P), w = v ∨ w = a ∨ w = b := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwP
      · exact Or.inl rfl
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwP
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · exact Or.inr (hdeg _ hP0_adj)
        · exact Or.inr (hdeg _ (by simpa [hP2] using hPlast_adj))
    have hex_z : ∃ z : V, z ≠ v ∧ z ≠ a ∧ z ≠ b := by
      by_contra hnone; push Not at hnone
      have hsub : (Set.univ : Set V) ⊆ {v, a, b} := fun z _ ↦ by
        by_cases hzv : z = v
        · exact Or.inl hzv
        · by_cases hza : z = a
          · exact Or.inr (Or.inl hza)
          · exact Or.inr (Or.inr (hnone z hzv hza))
      have h2_le : ({a, b} : Set V).encard ≤ 2 :=
        (Set.encard_insert_le ({b} : Set V) a).trans (by rw [Set.encard_singleton]; norm_num)
      have h3_le : ({v, a, b} : Set V).encard ≤ 3 :=
        (Set.encard_insert_le ({a, b} : Set V) v).trans
          ((add_le_add_left h2_le 1).trans (by norm_num))
      have hle : (Set.univ : Set V).encard ≤ 3 := (Set.encard_le_encard hsub).trans h3_le
      have hV4 : (4 : ENat) ≤ (Set.univ : Set V).encard := by
        rw [Set.encard_univ, ENat.card_eq_coe_natCard]; exact_mod_cast h4
      exact not_lt_of_ge hV4 (lt_of_le_of_lt hle (by norm_num))
    obtain ⟨z, hzv, hza, hzb⟩ := hex_z
    obtain ⟨w, hwC1, hwa, hwb, q, hqa, hqb⟩ := hrot.noInnerTwoCut a b z hza hzb
    have hwv : w = v := by
      rcases hC1_sub w hwC1 with rfl | rfl | rfl
      · rfl
      · exact (hwa rfl).elim
      · exact (hwb rfl).elim
    subst hwv
    cases hqr : q.reverse with
    | nil => exact hzv rfl
    | @cons _ y _ hvy q' =>
      have hy_ab := hdeg y hvy
      have hy_supp : y ∈ q.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hqr]; simp
      rcases hy_ab with rfl | rfl
      · exact hqa hy_supp
      · exact hqb hy_supp
  have hP_ne : P ≠ [] := fun hnil ↦ by simp [hnil] at hP_ge3
  have hP_ch : IsAdjChain G P := fun i hi ↦ by
    have hadj := hrot.outer.cycle.2.2 (i + 1) (by simp; omega)
    have hmod : (i + 1 + 1) % (v :: P).length = i + 2 := Nat.mod_eq_of_lt (by simp; omega)
    simpa only [hmod, List.getElem_cons_succ] using hadj
  let pP : G.Walk (P.head hP_ne) (P.getLast hP_ne) := walkOfAdjChain P hP_ne hP_ch
  have hpP_supp : pP.support = P := walkOfAdjChain_support P hP_ne hP_ch
  have hP_head : P.head hP_ne = P[0]'(by omega) := List.head_eq_getElem_zero hP_ne
  have hP_last : P.getLast hP_ne = P[P.length - 1]'(by omega) := List.getLast_eq_getElem hP_ne
  have hC1_edges_P : ∀ e : Sym2 V, e ∈ cycleEdgeSet (v :: P) ↔
      e ∈ pP.edges ∨ e = s(v, P[0]'(by omega)) ∨ e = s(v, P[P.length - 1]'(by omega)) := by
    intro e
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        have hmod : (0 + 1) % (v :: P).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hmod, List.getElem_cons_zero, List.getElem_cons_succ, true_or, or_true]
      · by_cases hilast : i = P.length
        · subst hilast
          have hmod : (P.length + 1) % (v :: P).length = 0 := by
            rw [List.length_cons, Nat.mod_self]
          simp only [hmod, hlast_eq, List.getElem_cons_zero]
          exact Or.inr (Or.inr Sym2.eq_swap)
        · left
          rw [mem_edges_walkOfAdjChain_iff]
          have hi' : i - 1 + 1 < P.length := by simp at hi; omega
          have hmod : (i + 1) % (v :: P).length = i + 1 :=
            Nat.mod_eq_of_lt (by simp at hi ⊢; omega)
          refine ⟨i - 1, hi', ?_⟩
          simp only [hmod]
          cases i with
          | zero => exact (hi0 rfl).elim
          | succ j => simp
    · rintro (he | rfl | rfl)
      · rw [mem_edges_walkOfAdjChain_iff] at he
        obtain ⟨j, hj, rfl⟩ := he
        refine ⟨j + 1, by simp; omega, ?_⟩
        have hmod : (j + 1 + 1) % (v :: P).length = j + 2 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hmod, List.getElem_cons_succ]
      · refine ⟨0, by simp, ?_⟩
        have hmod : (0 + 1) % (v :: P).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [hmod, List.getElem_cons_zero, List.getElem_cons_succ]
      · refine ⟨P.length, by simp, ?_⟩
        have hmod : (P.length + 1) % (v :: P).length = 0 := by
          rw [List.length_cons, Nat.mod_self]
        simp only [hmod, hlast_eq, List.getElem_cons_zero, Sym2.eq_swap]
  let pR : G.Walk a b := Walk.cons hva.symm (Walk.cons hvb Walk.nil)
  have hpR_path : pR.IsPath := by
    rw [Walk.isPath_def]; simp [pR, hva.ne.symm, hvb.ne, hab]
  have hpR_supp : pR.support = [a, v, b] := rfl
  have hpR_edges : pR.edges = [s(a, v), s(v, b)] := rfl
  have hpL_exists : ∃ pL : G.Walk a b, pL.IsPath ∧
      (∀ x, x ∈ pL.support ↔ x ∈ P) ∧ (∀ e, e ∈ pL.edges ↔ e ∈ pP.edges) ∧
      3 ≤ pL.support.length := by
    rcases hP_ends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨pP.copy (hP_head.trans h0) (hP_last.trans h1), ?_, ?_, ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_copy, hpP_supp]; exact hP_nodup
      · intro x; rw [Walk.support_copy, hpP_supp]
      · intro e; rw [Walk.edges_copy]
      · rw [Walk.support_copy, hpP_supp]; exact hP_ge3
    · refine ⟨pP.reverse.copy (hP_last.trans h1) (hP_head.trans h0), ?_, ?_, ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_copy, Walk.support_reverse, hpP_supp]
        exact List.nodup_reverse.mpr hP_nodup
      · intro x; rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse, hpP_supp]
      · intro e; rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]
      · rw [Walk.support_copy, Walk.support_reverse, List.length_reverse, hpP_supp]
        exact hP_ge3
  obtain ⟨pL, hpL_path, hpL_mem, hpL_edges, hpL_len⟩ := hpL_exists
  have hinter : ∀ x, x ∈ pL.support → x ∈ pR.support → x = a ∨ x = b := by
    intro x hxL hxR
    rw [hpR_supp] at hxR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR
    rcases hxR with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hv_notP ((hpL_mem x).mp hxL)).elim
    · exact Or.inr rfl
  have hC1_edges : ∀ e : Sym2 V,
      e ∈ cycleEdgeSet (v :: P) ↔ e ∈ pL.edges ∨ e ∈ pR.edges := by
    intro e
    rw [hC1_edges_P, hpL_edges, hpR_edges]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hP_ends with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    · simp only [Sym2.eq_swap (a := v) (b := a)]
    · simp only [Sym2.eq_swap (a := v) (b := a), or_comm (a := e = s(v, b))]
  obtain ⟨C', γ', hcirc', -, hab'⟩ := twoCutSplit_circuit hrot hab (L := {w : V | w ≠ v})
    hva.ne.symm hvb.ne.symm hpL_path hpR_path hinter hC1_edges
    (fun x hx hxv ↦ hv_notP (hxv ▸ (hpL_mem x).mp hx))
    (fun x hx hxne ↦ by
      rw [hpR_supp] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hxne rfl).elim
      · exact Or.inr rfl)
    hpL_len
    (fun x _ hxa hxb y hxy hyv ↦ by
      subst hyv
      rcases hdeg x hxy.symm with rfl | rfl
      · exact hxa rfl
      · exact hxb rfl)
  exact ⟨C', γ', hcirc', hab'⟩

end DegTwoReduce

end ChenYuPlanar
