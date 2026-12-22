module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Brooks' Theorem, Even-Order 2-Regular Coloring, and Matching-Augmented Colorings

This module develops Lovász's proof of Brooks' theorem (`Δ ≥ 3`, `K_{Δ+1}`-free graphs are
`Δ`-colorable), together with connected non-regular degeneracy colorings, even-order `2`-regular
and `Δ ≤ 2` `2`-colorings, independent-set lower bounds from colorings, matching-augmented
colorings `R ⊔ M`, and concrete `[Nontrivial]` sharpness and non-vacuity witnesses.

Note that componentwise colorability (`SimpleGraph.colorable_iff_forall_connectedComponent`) is
already provided by Mathlib (`Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex`) with
`C.toSimpleGraph = G.induce C.supp`, and is used directly throughout.

## Main declarations

- `SimpleGraph.isSubgraphDegenerate_of_connected_of_exists_degree_lt`,
  `SimpleGraph.colorable_of_connected_of_exists_degree_lt`
- `SimpleGraph.colorable_two_of_forall_degree_le_two_of_even_twoRegular`
- `SimpleGraph.colorable_of_forall_degree_le_of_cliqueFree`,
  `SimpleGraph.colorable_of_maxDegree_le_of_cliqueFree`
- `SimpleGraph.exists_isNIndepSet_of_colorable`,
  `SimpleGraph.colorable_sup_of_even_of_degree_le_one`
- `SimpleGraph.not_colorable_top_fin_four_three`,
  `SimpleGraph.not_colorable_cycleGraph_five_two`,
  `SimpleGraph.colorable_cycleGraph_six_two`,
  `SimpleGraph.colorable_completeBipartiteGraph_fin_three_three`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### Private Connectivity and Induced-Subgraph Helpers -/

section Helpers

variable {V : Type*}

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] (v : S) :
    (G.induce S).degree v ≤ G.degree v.val := by
  classical
  refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_coe.mpr
    ((mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma degree_induce_eq_of_neighbors_mem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] (v : S) (h : ∀ w, G.Adj v.val w → w ∈ S) :
    (G.induce S).degree v = G.degree v.val := by
  classical
  refine le_antisymm (degree_induce_le v)
    (Finset.card_le_card_of_injOn (fun w ↦ if hw : w ∈ S then ⟨w, hw⟩ else v) ?_ ?_)
  · intro w hw
    have hadj : G.Adj v.val w := (mem_neighborFinset G v.val w).mp hw
    have hwS : w ∈ S := h w hadj
    simp only [hwS, ↓reduceDIte]
    exact Finset.mem_coe.mpr ((mem_neighborFinset (G.induce S) v ⟨w, hwS⟩).mpr hadj)
  · intro w₁ hw₁ w₂ hw₂ heq
    have hw₁S : w₁ ∈ S := h w₁ ((mem_neighborFinset G v.val w₁).mp hw₁)
    have hw₂S : w₂ ∈ S := h w₂ ((mem_neighborFinset G v.val w₂).mp hw₂)
    simp only [hw₁S, hw₂S, ↓reduceDIte] at heq
    exact congrArg Subtype.val heq

private lemma cliqueFree_induce {G : SimpleGraph V} {m : ℕ} (h : G.CliqueFree m) (S : Set V) :
    (G.induce S).CliqueFree m := by
  intro s hs
  refine h (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, by simpa using hs.card_eq⟩
  rintro _ ha _ hb hab
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
  exact hs.isClique ha' hb' (fun hEq ↦ hab (congrArg Subtype.val hEq))

private lemma card_subtype_lt_of_notMem [Fintype V] {S : Set V} [Fintype S] {w : V} (hw : w ∉ S) :
    Fintype.card S < Fintype.card V := by
  classical
  rw [← Set.toFinset_card, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun h ↦ hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩)

end Helpers

/-! ### Connected Non-Regular Degeneracy Coloring -/

section NonRegular

variable {V : Type*}

/-- Every finite connected graph with maximum degree at most `k` and at least one vertex of degree
strictly less than `k` is `(k - 1)`-subgraph-degenerate. -/
theorem isSubgraphDegenerate_of_connected_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k)
    (hlt : ∃ v, G.degree v < k) : G.IsSubgraphDegenerate (k - 1) := by
  obtain ⟨v₀, hv₀⟩ := hlt
  intro S _ hSne
  by_cases hv₀S : v₀ ∈ S
  · refine ⟨v₀, hv₀S, ?_⟩
    calc {w ∈ S | G.Adj v₀ w}.ncard
        ≤ (G.neighborSet v₀).ncard := Set.ncard_le_ncard (fun _ hw ↦ hw.2) (Set.toFinite _)
      _ = G.degree v₀ := ncard_neighborSet G v₀
      _ ≤ k - 1 := Nat.le_sub_one_of_lt hv₀
  · obtain ⟨u, huS⟩ := hSne
    obtain ⟨p⟩ := hconn u v₀
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_adj_mem_notMem_of_walk p huS hv₀S
    refine ⟨x, hxS, ?_⟩
    have hlt' : {w ∈ S | G.Adj x w}.ncard < (G.neighborSet x).ncard :=
      Set.ncard_lt_ncard ⟨fun _ hw ↦ hw.2, fun hsub ↦ hyS (hsub hxy).1⟩ (Set.toFinite _)
    rw [ncard_neighborSet G x] at hlt'
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_le hlt' (hdeg x))

/-- Every finite connected graph with maximum degree at most `k` and at least one vertex of degree
strictly less than `k` is `k`-colorable. -/
theorem colorable_of_connected_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k)
    (hlt : ∃ v, G.degree v < k) : G.Colorable k := by
  have ⟨_, hv₀⟩ := hlt
  have hk : k - 1 + 1 = k := by omega
  rw [← hk]
  exact (isSubgraphDegenerate_of_connected_of_exists_degree_lt hconn hdeg hlt).colorable_of_finite

end NonRegular

/-! ### Even-Order 2-Regular and Δ ≤ 2 Coloring -/

section TwoRegular

variable {V : Type*}

private lemma colorable_two_of_connected_of_isRegularOfDegree_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2)
    (heven : Even (Fintype.card V)) : G.Colorable 2 := by
  classical
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    obtain ⟨v, _, hcard⟩ :=
      hacyc.isSubgraphDegenerate_one Set.univ Set.finite_univ ⟨hconn.nonempty.some, trivial⟩
    have hle : G.degree v ≤ 1 := by rw [← ncard_neighborSet]; simpa [neighborSet] using hcard
    have := hreg v; omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  obtain ⟨v₀, c, hc⟩ := hnot_acyc
  set m := c.length
  have hm3 : 3 ≤ m := hc.three_le_length
  have : NeZero m := ⟨by omega⟩
  let f : Fin m → V := fun i ↦ c.getVert (i.val + 1)
  have hf_inj : Function.Injective f := fun i j heq ↦ by
    have hlt : ∀ k : Fin m, k.val < c.support.tail.length := fun k ↦ by
      rw [List.length_tail, Walk.length_support]; omega
    have hget : ∀ k : Fin m, c.support.tail[k.val]'(hlt k) = f k := fun k ↦ by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hc.support_nodup).mp
      ((hget i).trans (heq.trans (hget j).symm)))
  have hval_add : ∀ i : Fin m, (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := fun i ↦ by
    rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hf_adj : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 = m
    · have h0 : f i = c.getVert 0 := by
        simp only [f, hlast, m, Walk.getVert_length, Walk.getVert_zero]
      have h1 : f (i + 1) = c.getVert 1 := by simp only [f, hval_add i, hlast, ↓reduceIte, zero_add]
      rw [h0, h1]; exact c.adj_getVert_succ (by omega)
    · have h1 : (i + 1).val = i.val + 1 := by simp [hval_add i, hlast]
      simpa only [f, h1] using c.adj_getVert_succ (show i.val + 1 < c.length by omega)
  have hf_adj_prev : ∀ i : Fin m, G.Adj (f i) (f (i - 1)) := fun i ↦ by
    simpa only [sub_add_cancel] using (hf_adj (i - 1)).symm
  have hnbr : ∀ (i : Fin m) (w : V), G.Adj (f i) w → w = f (i + 1) ∨ w = f (i - 1) := by
    intro i w hadj
    have hab : f (i + 1) ≠ f (i - 1) := fun h ↦ by
      have hstep : i + 1 + 1 = i := by rw [hf_inj h, sub_add_cancel]
      have hv := congrArg Fin.val hstep
      rw [hval_add (i + 1), hval_add i] at hv
      split_ifs at hv <;> omega
    have hsub : ({f (i + 1), f (i - 1)} : Finset V) ⊆ G.neighborFinset (f i) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset G _ _).mpr (hf_adj i)
      · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset G _ _).mpr (hf_adj_prev i)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hreg (f i), Finset.card_pair hab])
    have hw : w ∈ ({f (i + 1), f (i - 1)} : Finset V) :=
      heq.symm ▸ (mem_neighborFinset G _ _).mpr hadj
    exact (Finset.mem_insert.mp hw).imp id Finset.mem_singleton.mp
  have hf_surj : Function.Surjective f := fun u ↦ by
    by_contra hu
    obtain ⟨p⟩ := hconn (f 0) u
    obtain ⟨_, ⟨i, rfl⟩, y, hy, hxy⟩ :=
      exists_adj_mem_notMem_of_walk (S := Set.range f) p ⟨0, rfl⟩ hu
    exact (hnbr i y hxy).elim (fun h ↦ hy ⟨i + 1, h.symm⟩) (fun h ↦ hy ⟨i - 1, h.symm⟩)
  let e : Fin m ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hm_card : m = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr e
  obtain ⟨r, hr⟩ : Even m := hm_card ▸ heven
  refine ⟨Coloring.mk (fun u ↦ ⟨(e.symm u).val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  intro x y hxy hcol
  set i := e.symm x; set j := e.symm y
  have hxy' : G.Adj (f i) (f j) := by
    have hx : f i = x := e.apply_symm_apply x; have hy : f j = y := e.apply_symm_apply y
    rwa [hx, hy]
  have hmod : i.val % 2 = j.val % 2 := congrArg Fin.val hcol
  rcases hnbr i (f j) hxy' with h1 | h2
  · have hj := congrArg Fin.val (hf_inj h1); rw [hval_add i] at hj; split_ifs at hj <;> omega
  · have hi := congrArg Fin.val (show j + 1 = i by rw [hf_inj h2, sub_add_cancel])
    rw [hval_add j] at hi; split_ifs at hi <;> omega

/-- A finite simple graph of maximum degree at most `2` is `2`-colorable whenever every `2`-regular
connected component has an even number of vertices. -/
theorem colorable_two_of_forall_degree_le_two_of_even_twoRegular [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2)
    (heven : ∀ C : G.ConnectedComponent,
      (G.induce C.supp).IsRegularOfDegree 2 → Even (Fintype.card C.supp)) :
    G.Colorable 2 := by
  rw [colorable_iff_forall_connectedComponent]
  intro C
  change (G.induce C.supp).Colorable 2
  have hconn : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  have hdegC : ∀ v : C.supp, (G.induce C.supp).degree v ≤ 2 :=
    fun v ↦ (degree_induce_le v).trans (hdeg v.val)
  by_cases hlt : ∃ v : C.supp, (G.induce C.supp).degree v < 2
  · exact colorable_of_connected_of_exists_degree_lt hconn hdegC hlt
  · push Not at hlt
    have hreg : (G.induce C.supp).IsRegularOfDegree 2 := fun v ↦ le_antisymm (hdegC v) (hlt v)
    exact colorable_two_of_connected_of_isRegularOfDegree_two hconn hreg (heven C hreg)

end TwoRegular

/-! ### Brooks' Theorem (`k ≥ 3`) via Lovász's Proof -/

section Brooks

variable {V : Type*}

/-- Predicate on a vertex list `L` asserting that every entry `v ≠ r` has a neighbor appearing
strictly later in `L`. -/
private def HasLaterNeighbor (G : SimpleGraph V) (r : V) : List V → Prop
  | [] => True
  | v :: tail => (v = r ∨ ∃ w ∈ tail, G.Adj v w) ∧ HasLaterNeighbor G r tail

private lemma exists_hasLaterNeighbor_list [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) :
    ∃ L : List V, L.Nodup ∧ (∀ v : V, v ∈ L) ∧ HasLaterNeighbor G r L := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hgrow : ∀ (n : ℕ) (L : List V), Fintype.card V - L.length = n →
      L.Nodup → r ∈ L → HasLaterNeighbor G r L →
      ∃ L' : List V, L'.Nodup ∧ (∀ v : V, v ∈ L') ∧ HasLaterNeighbor G r L' := by
    intro n
    induction n with
    | zero =>
      intro L hlen hnd _ hhl
      refine ⟨L, hnd, fun v ↦ ?_, hhl⟩
      have hcard : L.toFinset.card = Fintype.card V := by
        rw [List.toFinset_card_of_nodup hnd]
        have hle : L.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ L.toFinset
        omega
      exact List.mem_toFinset.mp ((Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ v)
    | succ m ih =>
      intro L hlen hnd hrL hhl
      have hlt : L.toFinset.card < Fintype.card V := by
        rw [List.toFinset_card_of_nodup hnd]; omega
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ L := by
        by_contra hall; push Not at hall
        have huniv : L.toFinset = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (hall v)
        rw [huniv, Finset.card_univ] at hlt; omega
      obtain ⟨p⟩ := hconn r w
      obtain ⟨a, haL, b, hbL, hab⟩ := exists_adj_mem_notMem_of_walk (S := {u | u ∈ L}) p hrL hw
      exact ih (b :: L) (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨hbL, hnd⟩) (List.mem_cons_of_mem b hrL)
        ⟨Or.inr ⟨a, haL, hab.symm⟩, hhl⟩
  exact hgrow (Fintype.card V - 1) [r] rfl (List.nodup_singleton r) (List.mem_singleton_self r)
    ⟨Or.inl rfl, trivial⟩

private lemma extend_cherry_coloring [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ k) {r x y : V} (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) :
    ∀ (M : List V) (S : Finset V), M.Nodup → HasLaterNeighbor G r M →
      (∀ v : V, v ∈ M ↔ v ∉ S) → ∀ (hxS : x ∈ S) (hyS : y ∈ S),
      (∃ C : (G.induce (S : Set V)).Coloring (Fin k), C ⟨x, hxS⟩ = C ⟨y, hyS⟩) →
      G.Colorable k := by
  classical
  intro M
  induction M with
  | nil =>
    intro S _ _ hpart _ _ ⟨C, _⟩
    have hS : ∀ v : V, v ∈ S := fun v ↦ by simpa using (hpart v).not_left
    exact ⟨Coloring.mk (fun v ↦ C ⟨v, hS v⟩) fun h ↦ C.valid h⟩
  | cons v tail ih =>
    intro S hnd hhl hpart hxS hyS ⟨C, hCxy⟩
    have hv_notS : v ∉ S := (hpart v).mp List.mem_cons_self
    let nbrS : Finset V := (G.neighborFinset v).filter (· ∈ S)
    let used : Finset (Fin k) :=
        nbrS.attach.image fun u ↦ C ⟨u.val, (Finset.mem_filter.mp u.property).2⟩
    have hused_lt : #used < k := by
      rcases hhl.1 with hvr | ⟨w, hw_tail, hvw⟩
      · have hx_nbr : x ∈ nbrS :=
          Finset.mem_filter.mpr ⟨(mem_neighborFinset G v x).mpr (hvr ▸ hrx), hxS⟩
        have hy_nbr : y ∈ nbrS :=
          Finset.mem_filter.mpr ⟨(mem_neighborFinset G v y).mpr (hvr ▸ hry), hyS⟩
        have hsub : used ⊆ (nbrS.erase y).attach.image fun u ↦
            C ⟨u.val, (Finset.mem_filter.mp (Finset.mem_of_mem_erase u.property)).2⟩ := by
          intro c hc
          obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hc
          by_cases huy : u = y
          · subst huy
            exact Finset.mem_image.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hxy_ne, hx_nbr⟩⟩,
              Finset.mem_attach _ _, hCxy⟩
          · exact Finset.mem_image.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huy, hu⟩⟩,
              Finset.mem_attach _ _, rfl⟩
        calc #used ≤ #((nbrS.erase y).attach.image fun u ↦
                C ⟨u.val, (Finset.mem_filter.mp (Finset.mem_of_mem_erase u.property)).2⟩) :=
              Finset.card_le_card hsub
          _ ≤ #(nbrS.erase y).attach := Finset.card_image_le
          _ = #(nbrS.erase y) := Finset.card_attach
          _ = #nbrS - 1 := Finset.card_erase_of_mem hy_nbr
          _ ≤ G.degree v - 1 := Nat.sub_le_sub_right
              (by rw [← card_neighborFinset_eq_degree]
                  exact Finset.card_le_card (Finset.filter_subset _ _)) 1
          _ < k := by have := hdeg v; omega
      · have hw_notS : w ∉ S := (hpart w).mp (List.mem_cons_of_mem v hw_tail)
        have hss : nbrS ⊂ G.neighborFinset v := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦
            hw_notS (Finset.mem_filter.mp (heq.symm ▸ (mem_neighborFinset G v w).mpr hvw)).2⟩
        calc #used ≤ #nbrS.attach := Finset.card_image_le
          _ = #nbrS := Finset.card_attach
          _ < #(G.neighborFinset v) := Finset.card_lt_card hss
          _ = G.degree v := card_neighborFinset_eq_degree G v
          _ ≤ k := hdeg v
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card (by simpa using hused_lt :
      #used < #(Finset.univ : Finset (Fin k)))
    have havoid : ∀ u (huS : u ∈ S), G.Adj v u → C ⟨u, huS⟩ ≠ c₀ := fun u huS hvu hEq ↦
      hc₀ (Finset.mem_image.mpr ⟨⟨u, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G v u).mpr hvu, huS⟩⟩, Finset.mem_attach _ _, hEq⟩)
    let S' : Finset V := insert v S
    let C' : (G.induce (S' : Set V)).Coloring (Fin k) :=
      Coloring.mk (fun u ↦ if h : u.val = v then c₀ else
        C ⟨u.val, (Finset.mem_insert.mp u.property).resolve_left h⟩) <| by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hab' : G.Adj a b := hab
        by_cases hav : a = v <;> by_cases hbv : b = v
        · exact (hab'.ne (hav.trans hbv.symm)).elim
        · simp only [hav, hbv, ↓reduceDIte]
          exact (havoid b ((Finset.mem_insert.mp hb).resolve_left hbv) (hav ▸ hab')).symm
        · simp only [hav, hbv, ↓reduceDIte]
          exact havoid a ((Finset.mem_insert.mp ha).resolve_left hav) (hbv ▸ hab'.symm)
        · simp only [hav, hbv, ↓reduceDIte]; exact C.valid hab'
    have hC'xy : C' ⟨x, Finset.mem_insert_of_mem hxS⟩ = C' ⟨y, Finset.mem_insert_of_mem hyS⟩ := by
      have hxv : x ≠ v := fun h ↦ hv_notS (h ▸ hxS)
      have hyv : y ≠ v := fun h ↦ hv_notS (h ▸ hyS)
      change (if h : x = v then c₀ else C ⟨x, _⟩) = (if h : y = v then c₀ else C ⟨y, _⟩)
      simp only [hxv, hyv, ↓reduceDIte]; exact hCxy
    refine ih S' (List.nodup_cons.mp hnd).2 hhl.2 (fun u ↦ ?_)
      (Finset.mem_insert_of_mem hxS) (Finset.mem_insert_of_mem hyS) ⟨C', hC'xy⟩
    have := hpart u
    have hv_nt : v ∉ tail := (List.nodup_cons.mp hnd).1
    simp only [S', Finset.mem_insert, List.mem_cons, not_or] at this ⊢
    exact ⟨fun hu ↦ ⟨fun h ↦ hv_nt (h ▸ hu), this.mp (Or.inr hu)⟩,
      fun ⟨hne, huS⟩ ↦ (this.mpr huS).resolve_left hne⟩

private lemma colorable_of_cherry [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ k) {r x y : V}
    (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hconn : (G.induce ({x, y}ᶜ : Set V)).Connected) : G.Colorable k := by
  classical
  have hr_mem : r ∈ ({x, y}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hrx.ne, hry.ne⟩
  obtain ⟨Lsub, hLsub_nd, hLsub_all, hLsub_hl⟩ := exists_hasLaterNeighbor_list hconn ⟨r, hr_mem⟩
  let L : List V := Lsub.map Subtype.val
  have hL_hl : HasLaterNeighbor G r L := by
    clear hLsub_all
    induction Lsub with
    | nil => trivial
    | cons a tail ih =>
      rcases hLsub_hl with ⟨ha, htail⟩
      refine ⟨?_, ih (List.nodup_cons.mp hLsub_nd).2 htail⟩
      rcases ha with rfl | ⟨w, hw, hadj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w.val, List.mem_map_of_mem hw, hadj⟩
  let S₀ : Finset V := {x, y}
  let C₀ : (G.induce (S₀ : Set V)).Coloring (Fin k) :=
    Coloring.mk (fun _ ↦ ⟨0, hk⟩) <| by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : G.Adj a b := hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab'.ne rfl).elim
      · rw [Finset.mem_singleton.mp hb'] at hab'; exact (hxy_nadj hab').elim
      · rw [Finset.mem_singleton.mp ha'] at hab'; exact (hxy_nadj hab'.symm).elim
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab'
        exact (hab'.ne rfl).elim
  refine extend_cherry_coloring hdeg hrx hry hxy_ne L S₀
    (hLsub_nd.map Subtype.val_injective) hL_hl (fun v ↦ ?_)
    (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    ⟨C₀, rfl⟩
  simp only [L, S₀, List.mem_map, Subtype.exists, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun ⟨w, hw, _, hEq⟩ ↦ hEq ▸ hw, fun hv ↦ ⟨v, hv, hLsub_all ⟨v, by simpa using hv⟩, rfl⟩⟩

private lemma colorable_glue_at_vertex {G : SimpleGraph V} {k : ℕ} {v : V} {S₁ S₂ : Set V}
    (hv₁ : v ∈ S₁) (hv₂ : v ∈ S₂) (hcov : ∀ w, w ∈ S₁ ∨ w ∈ S₂)
    (hsep : ∀ a ∈ S₁, ∀ b ∈ S₂, G.Adj a b → a = v ∨ b = v)
    (hcol₁ : (G.induce S₁).Colorable k) (hcol₂ : (G.induce S₂).Colorable k) :
    G.Colorable k := by
  classical
  obtain ⟨C₁⟩ := hcol₁; obtain ⟨C₂⟩ := hcol₂
  let σ : Fin k ≃ Fin k := Equiv.swap (C₂ ⟨v, hv₂⟩) (C₁ ⟨v, hv₁⟩)
  let C₂' : (G.induce S₂).Coloring (Fin k) :=
    Coloring.mk (fun w ↦ σ (C₂ w)) fun h ↦ σ.injective.ne (C₂.valid h)
  have hagree : C₂' ⟨v, hv₂⟩ = C₁ ⟨v, hv₁⟩ := Equiv.swap_apply_left _ _
  refine ⟨Coloring.mk (fun w ↦ if hw : w ∈ S₁ then C₁ ⟨w, hw⟩ else
    C₂' ⟨w, (hcov w).resolve_left hw⟩) ?_⟩
  intro a b hab
  by_cases ha : a ∈ S₁ <;> by_cases hb : b ∈ S₁
  · simp only [ha, hb, ↓reduceDIte]; exact C₁.valid hab
  · simp only [ha, hb, ↓reduceDIte]
    rcases hsep a ha b ((hcov b).resolve_left hb) hab with rfl | rfl
    · rw [← hagree]; exact C₂'.valid hab
    · exact (hb hv₁).elim
  · simp only [ha, hb, ↓reduceDIte]
    rcases hsep b hb a ((hcov a).resolve_left ha) hab.symm with rfl | rfl
    · rw [← hagree]; exact C₂'.valid hab
    · exact (ha hv₁).elim
  · simp only [ha, hb, ↓reduceDIte]; exact C₂'.valid hab

/-- A proper connected component `S` of `H \ {c}` separated from the rest of `H` by the cut-vertex
`c`. -/
private structure IsCutComp {W : Type*} (H : SimpleGraph W) (c : W) (S : Finset W) : Prop where
  nonempty : S.Nonempty
  notMem : c ∉ S
  exists_outside : ∃ w : W, w ≠ c ∧ w ∉ S
  connected : (H.induce (S : Set W)).Connected
  boundary : ∀ a ∈ S, ∀ b : W, H.Adj a b → b = c ∨ b ∈ S

private lemma exists_isCutComp_of_not_connected [Finite V] {H : SimpleGraph V}
    {c w : V} (hwc : w ≠ c) (hnc : ¬ (H.induce ({c}ᶜ : Set V)).Connected) :
    ∃ S : Finset V, w ∈ S ∧ IsCutComp H c S := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let Hc := H.induce ({c}ᶜ : Set V)
  let comp : Hc.ConnectedComponent := Hc.connectedComponentMk ⟨w, hwc⟩
  let S : Finset V := Finset.univ.filter fun u ↦ ∃ hu : u ≠ c, (⟨u, hu⟩ : ({c}ᶜ : Set V)) ∈ comp
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwc, rfl⟩
  have hcS : c ∉ S := fun h ↦ let ⟨hc, _⟩ := (Finset.mem_filter.mp h).2; hc rfl
  have hex_out : ∃ z : V, z ≠ c ∧ z ∉ S := by
    by_contra hall; push Not at hall
    apply hnc
    have : Nonempty ({c}ᶜ : Set V) := ⟨⟨w, hwc⟩⟩
    exact Connected.mk fun a b ↦ ConnectedComponent.eq.mp
      ((Finset.mem_filter.mp (hall a.val a.property)).2.2.trans
        (Finset.mem_filter.mp (hall b.val b.property)).2.2.symm)
  have hS_conn : (H.induce (S : Set V)).Connected := by
    have : Nonempty (S : Set V) := ⟨⟨w, hwS⟩⟩
    refine Connected.mk fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_
    obtain ⟨ha_ne, ha_c⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb_ne, hb_c⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨p⟩ : Hc.Reachable ⟨a, ha_ne⟩ ⟨b, hb_ne⟩ :=
      ConnectedComponent.eq.mp (ha_c.trans hb_c.symm)
    have hwalk : ∀ {x y : ({c}ᶜ : Set V)} (q : Hc.Walk x y) (hx : x ∈ comp),
        (H.induce (S : Set V)).Reachable
          ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ x.val, x.property, hx⟩⟩
          ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ y.val, y.property,
            (ConnectedComponent.eq.mpr ⟨q⟩).symm.trans hx⟩⟩ := by
      intro x y q
      induction q with
      | nil => intro _; exact Reachable.refl _
      | @cons u v z huv r ih =>
        intro hu
        have hv : v ∈ comp := (comp.mem_supp_congr_adj huv).mp hu
        have hadjS : (H.induce (S : Set V)).Adj
            ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ u.val, u.property, hu⟩⟩
            ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_univ v.val, v.property, hv⟩⟩ := huv
        exact Reachable.trans (Adj.reachable hadjS) (ih hv)
    exact hwalk p ha_c
  refine ⟨S, hwS, ⟨⟨w, hwS⟩, hcS, hex_out, hS_conn, fun a ha b hab ↦ ?_⟩⟩
  by_cases hbc : b = c
  · exact Or.inl hbc
  · obtain ⟨ha_ne, ha_c⟩ := (Finset.mem_filter.mp ha).2
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbc,
      (comp.mem_supp_congr_adj (show Hc.Adj ⟨a, ha_ne⟩ ⟨b, hbc⟩ from hab)).mp ha_c⟩)

private lemma not_cut_of_minimal_isCutComp [Finite V] {H : SimpleGraph V}
    (hHconn : H.Connected) {R : Finset V} {c : V} {S : Finset V}
    (hS : IsCutComp H c S) (hSR : S ⊆ R)
    (hmin : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S ≤ #S')
    {x : V} (hxS : x ∈ S) : (H.induce ({x}ᶜ : Set V)).Connected := by
  have : Fintype V := Fintype.ofFinite V
  classical
  by_contra hnc
  have hcx : c ≠ x := fun h ↦ hS.notMem (h ▸ hxS)
  have hcompl_reach : ∀ (z : V) (hzS : z ∉ S),
      (H.induce ({x}ᶜ : Set V)).Reachable ⟨z, fun h ↦ hzS (h ▸ hxS)⟩ ⟨c, hcx⟩ := by
    intro z hzS
    obtain ⟨p⟩ := hHconn z c
    have haux : ∀ {a b : V}, H.Walk a b → ∀ (haS : a ∉ S), b = c →
        (H.induce ({x}ᶜ : Set V)).Reachable ⟨a, fun h ↦ haS (h ▸ hxS)⟩ ⟨c, hcx⟩ := by
      intro a b q
      induction q with
      | nil => intro _ rfl; exact Reachable.refl _
      | @cons u v w huv r ih =>
        intro huS hw
        by_cases hvS : v ∈ S
        · rcases hS.boundary v hvS u huv.symm with rfl | hu'
          · exact Reachable.refl _
          · exact (huS hu').elim
        · have hadjx : (H.induce ({x}ᶜ : Set V)).Adj
              ⟨u, fun h ↦ huS (h ▸ hxS)⟩ ⟨v, fun h ↦ hvS (h ▸ hxS)⟩ := huv
          exact Reachable.trans (Adj.reachable hadjx) (ih hvS hw)
    exact haux p hzS rfl
  obtain ⟨y, hyx, hy_not_reach⟩ : ∃ y : V, ∃ hyx : y ≠ x,
      ¬ (H.induce ({x}ᶜ : Set V)).Reachable ⟨y, hyx⟩ ⟨c, hcx⟩ := by
    by_contra hall; push Not at hall
    have : Nonempty ({x}ᶜ : Set V) := ⟨⟨c, hcx⟩⟩
    exact hnc (Connected.mk fun a b ↦ (hall a.val a.property).trans (hall b.val b.property).symm)
  obtain ⟨S', hyS', hS'⟩ := exists_isCutComp_of_not_connected hyx hnc
  have hS'_sub : S' ⊆ S.erase x := by
    intro u huS'
    have hux : u ≠ x := fun h ↦ hS'.notMem (h ▸ huS')
    refine Finset.mem_erase.mpr ⟨hux, ?_⟩
    by_contra huS
    obtain ⟨p⟩ := hS'.connected ⟨y, hyS'⟩ ⟨u, huS'⟩
    let hmap : H.induce (S' : Set V) →g H.induce ({x}ᶜ : Set V) :=
      { toFun := fun a ↦ ⟨a.val, fun h ↦ hS'.notMem (h ▸ a.property)⟩, map_rel' := id }
    have hyu : (H.induce ({x}ᶜ : Set V)).Reachable ⟨y, hyx⟩ ⟨u, hux⟩ :=
      ⟨(p.map hmap).copy rfl rfl⟩
    exact hy_not_reach (hyu.trans (hcompl_reach u huS))
  have hlt : #S' < #S := (Finset.card_le_card hS'_sub).trans_lt (Finset.card_erase_lt_of_mem hxS)
  have hge := hmin x S' hS' (hS'_sub.trans ((Finset.erase_subset x S).trans hSR))
  omega

private lemma exists_cherry_caseA [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) {u : V}
    (hH2 : ∀ w : ({u}ᶜ : Set V), ((G.induce ({u}ᶜ : Set V)).induce ({w}ᶜ)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by
  classical
  have hex_nadj : ∃ w : V, w ≠ u ∧ ¬ G.Adj u w := by
    by_contra hall; push Not at hall
    have hcard : Fintype.card V = k + 1 := by
      have hsub : Finset.univ.erase u = G.neighborFinset u := by
        ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
        exact ⟨fun h ↦ hall w h, fun h ↦ h.ne'⟩
      have hc := congrArg Finset.card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        card_neighborFinset_eq_degree, hreg u] at hc
      have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    refine hclique Finset.univ ⟨fun a _ b _ hab ↦ ?_, by rw [Finset.card_univ, hcard]⟩
    have hfull : G.neighborFinset a = Finset.univ.erase a :=
      Finset.eq_of_subset_of_card_le
        (fun z hz ↦ Finset.mem_erase.mpr
          ⟨((mem_neighborFinset G a z).mp hz).ne', Finset.mem_univ z⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          card_neighborFinset_eq_degree, hreg a, hcard]; omega)
    exact (mem_neighborFinset G a b).mp
      (hfull.symm ▸ Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  obtain ⟨w₀, hw₀_ne, hw₀_nadj⟩ := hex_nadj
  let A : Set V := insert u (G.neighborSet u)
  obtain ⟨p⟩ := hconn u w₀
  obtain ⟨r, hrA, w, hwA, hrw⟩ := exists_adj_mem_notMem_of_walk (S := A) p (Set.mem_insert u _)
    (by simp only [A, Set.mem_insert_iff, mem_neighborSet, not_or]; exact ⟨hw₀_ne, hw₀_nadj⟩)
  have hwu : w ≠ u := fun h ↦ hwA (h ▸ Set.mem_insert u _)
  have huw_nadj : ¬ G.Adj u w := fun h ↦ hwA (Set.mem_insert_of_mem u h)
  have hur : G.Adj u r := hrA.elim (fun h ↦ (huw_nadj (h ▸ hrw)).elim) id
  refine ⟨r, u, w, hur.symm, hrw, hwu.symm, huw_nadj, ?_⟩
  let iso : ((G.induce ({u}ᶜ : Set V)).induce ({(⟨w, hwu⟩ : ({u}ᶜ : Set V))}ᶜ)) ≃g
      G.induce ({u, w}ᶜ : Set V) :=
    { toFun := fun a ↦ ⟨a.val.val, by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨a.val.property, fun h ↦ a.property (Subtype.ext h)⟩⟩
      invFun := fun a ↦ ⟨⟨a.val, fun h ↦ a.property (Set.mem_insert_iff.mpr (Or.inl h))⟩,
        fun h ↦ a.property (Set.mem_insert_iff.mpr (Or.inr (congrArg Subtype.val h)))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mp (hH2 ⟨w, hwu⟩)

private lemma exists_two_disjoint_minimal_cutComps [Fintype V] {H : SimpleGraph V}
    (hHconn : H.Connected) (hcard : 3 ≤ Fintype.card V)
    {c₀ : V} (hc₀ : ¬ (H.induce ({c₀}ᶜ : Set V)).Connected) :
    ∃ (c₁ c₂ : V) (S₁ S₂ : Finset V), IsCutComp H c₁ S₁ ∧ IsCutComp H c₂ S₂ ∧
      (∀ y ∈ S₂, y ≠ c₁ ∧ y ∉ S₁) ∧
      (∀ x ∈ S₁, (H.induce ({x}ᶜ : Set V)).Connected) ∧
      (∀ y ∈ S₂, (H.induce ({y}ᶜ : Set V)).Connected) := by
  classical
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ≠ c₀ := by
    by_contra hall; push Not at hall
    have := Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm; omega
  obtain ⟨S₀, _, hS₀⟩ := exists_isCutComp_of_not_connected hw₀ hc₀
  have hex₁ : ∃ n, ∃ c S, IsCutComp H c S ∧ #S = n := ⟨#S₀, c₀, S₀, hS₀, rfl⟩
  obtain ⟨c₁, S₁, hS₁, hcard₁⟩ := Nat.find_spec hex₁
  have hmin₁ : ∀ c' S', IsCutComp H c' S' → S' ⊆ Finset.univ → #S₁ ≤ #S' := fun c' S' hS' _ ↦
    hcard₁ ▸ Nat.find_min' hex₁ ⟨c', S', hS', rfl⟩
  let R : Finset V := (insert c₁ S₁)ᶜ
  obtain ⟨w₁, hw₁_ne, hw₁_notS₁⟩ := hS₁.exists_outside
  have hnc₁ : ¬ (H.induce ({c₁}ᶜ : Set V)).Connected := by
    intro hc
    obtain ⟨a, haS₁⟩ := hS₁.nonempty
    obtain ⟨p⟩ := hc ⟨a, fun h ↦ hS₁.notMem (h ▸ haS₁)⟩ ⟨w₁, hw₁_ne⟩
    obtain ⟨x, hxS₁, y, hyS₁, hxy⟩ :=
      exists_adj_mem_notMem_of_walk (S := {z : ({c₁}ᶜ : Set V) | z.val ∈ S₁}) p haS₁ hw₁_notS₁
    exact (hS₁.boundary x.val hxS₁ y.val hxy).elim y.property hyS₁
  obtain ⟨S_out, hw₁_out, hS_out⟩ := exists_isCutComp_of_not_connected hw₁_ne hnc₁
  have hS_out_sub : S_out ⊆ R := by
    intro z hz
    rw [Finset.mem_compl, Finset.mem_insert, not_or]
    refine ⟨fun h ↦ hS_out.notMem (h ▸ hz), fun hzS₁ ↦ ?_⟩
    obtain ⟨p⟩ := hS_out.connected ⟨z, hz⟩ ⟨w₁, hw₁_out⟩
    obtain ⟨a, haS₁, b, hbS₁, hab⟩ :=
      exists_adj_mem_notMem_of_walk (S := {q : (S_out : Set V) | q.val ∈ S₁}) p hzS₁ hw₁_notS₁
    exact (hS₁.boundary a.val haS₁ b.val hab).elim (fun h ↦ hS_out.notMem (h ▸ b.property)) hbS₁
  have hex₂ : ∃ n, ∃ c S, IsCutComp H c S ∧ S ⊆ R ∧ #S = n :=
    ⟨#S_out, c₁, S_out, hS_out, hS_out_sub, rfl⟩
  obtain ⟨c₂, S₂, hS₂, hS₂_sub, hcard₂⟩ := Nat.find_spec hex₂
  have hmin₂ : ∀ c' S', IsCutComp H c' S' → S' ⊆ R → #S₂ ≤ #S' := fun c' S' hS' hsub' ↦
    hcard₂ ▸ Nat.find_min' hex₂ ⟨c', S', hS', hsub', rfl⟩
  exact ⟨c₁, c₂, S₁, S₂, hS₁, hS₂,
    fun y hy ↦ by simpa only [Finset.mem_insert, not_or] using Finset.mem_compl.mp (hS₂_sub hy),
    fun x hx ↦ not_cut_of_minimal_isCutComp hHconn hS₁ (Finset.subset_univ S₁) hmin₁ hx,
    fun y hy ↦ not_cut_of_minimal_isCutComp hHconn hS₂ hS₂_sub hmin₂ hy⟩

private lemma connected_compl_pair_of_cutComp [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) {u : V} (hdeg_u : G.degree u = k)
    {c₁ x y : ({u}ᶜ : Set V)} {S₁ : Finset ({u}ᶜ : Set V)}
    (hS₁ : IsCutComp (G.induce ({u}ᶜ : Set V)) c₁ S₁)
    (hxS₁ : x ∈ S₁) (hyc₁ : y ≠ c₁) (hyS₁ : y ∉ S₁)
    (hHx : ((G.induce ({u}ᶜ : Set V)).induce ({x}ᶜ)).Connected)
    (hHy : ((G.induce ({u}ᶜ : Set V)).induce ({y}ᶜ)).Connected) :
    (G.induce ({x.val, y.val}ᶜ : Set V)).Connected := by
  classical
  have hmem_xy : ∀ {z : ({u}ᶜ : Set V)}, z ≠ x → z ≠ y → z.val ∈ ({x.val, y.val}ᶜ : Set V) :=
    fun hzx hzy h ↦ h.elim (fun heq ↦ hzx (Subtype.ext heq)) (fun heq ↦ hzy (Subtype.ext heq))
  have hc₁_mem : c₁.val ∈ ({x.val, y.val}ᶜ : Set V) :=
    hmem_xy (fun h ↦ hS₁.notMem (h ▸ hxS₁)) hyc₁.symm
  have hreach_H : ∀ (v : ({u}ᶜ : Set V)) (hv : v.val ∈ ({x.val, y.val}ᶜ : Set V)),
      (G.induce ({x.val, y.val}ᶜ : Set V)).Reachable ⟨v.val, hv⟩ ⟨c₁.val, hc₁_mem⟩ := by
    intro v hv
    have hvx : v ≠ x := fun h ↦ hv (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))
    have hvy : v ≠ y := fun h ↦ hv (Set.mem_insert_iff.mpr (Or.inr (congrArg Subtype.val h)))
    by_cases hvS₁ : v ∈ S₁
    · obtain ⟨p⟩ := hHx ⟨v, hvx⟩ ⟨c₁, fun h ↦ hS₁.notMem (h ▸ hxS₁)⟩
      have haux : ∀ {a b : ({x}ᶜ : Set ({u}ᶜ : Set V))},
          ((G.induce ({u}ᶜ : Set V)).induce ({x}ᶜ)).Walk a b → ∀ (ha : a.val ∈ S₁), b.val ∉ S₁ →
          (G.induce ({x.val, y.val}ᶜ : Set V)).Reachable
            ⟨a.val.val, hmem_xy a.property (fun h ↦ hyS₁ (h ▸ ha))⟩ ⟨c₁.val, hc₁_mem⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons a₁ a₂ b' ha₁₂ r ih =>
          intro ha₁ hb'
          by_cases ha₂ : a₂.val ∈ S₁
          · have hadj : (G.induce ({x.val, y.val}ᶜ : Set V)).Adj
                ⟨a₁.val.val, hmem_xy a₁.property (fun h ↦ hyS₁ (h ▸ ha₁))⟩
                ⟨a₂.val.val, hmem_xy a₂.property (fun h ↦ hyS₁ (h ▸ ha₂))⟩ := ha₁₂
            exact Reachable.trans (Adj.reachable hadj) (ih ha₂ hb')
          · rcases hS₁.boundary a₁.val ha₁ a₂.val ha₁₂ with hc_eq | ha₂'
            · exact Adj.reachable (show G.Adj a₁.val.val c₁.val from hc_eq ▸ ha₁₂)
            · exact (ha₂ ha₂').elim
      exact haux p hvS₁ hS₁.notMem
    · obtain ⟨p⟩ := hHy ⟨v, hvy⟩ ⟨c₁, hyc₁.symm⟩
      have haux : ∀ {a b : ({y}ᶜ : Set ({u}ᶜ : Set V))},
          ((G.induce ({u}ᶜ : Set V)).induce ({y}ᶜ)).Walk a b → ∀ (ha : a.val ∉ S₁), b.val = c₁ →
          (G.induce ({x.val, y.val}ᶜ : Set V)).Reachable
            ⟨a.val.val, hmem_xy (fun h ↦ ha (h ▸ hxS₁)) a.property⟩ ⟨c₁.val, hc₁_mem⟩ := by
        intro a b q
        induction q with
        | nil => intro _ rfl; exact Reachable.refl _
        | @cons a₁ a₂ b' ha₁₂ r ih =>
          intro ha₁ hb'
          by_cases ha₂ : a₂.val ∈ S₁
          · rcases hS₁.boundary a₂.val ha₂ a₁.val ha₁₂.symm with hc_eq | ha₁'
            · exact (by subst hc_eq; exact Reachable.refl _)
            · exact (ha₁ ha₁').elim
          · have hadj : (G.induce ({x.val, y.val}ᶜ : Set V)).Adj
                ⟨a₁.val.val, hmem_xy (fun h ↦ ha₁ (h ▸ hxS₁)) a₁.property⟩
                ⟨a₂.val.val, hmem_xy (fun h ↦ ha₂ (h ▸ hxS₁)) a₂.property⟩ := ha₁₂
            exact Reachable.trans (Adj.reachable hadj) (ih ha₂ hb')
      exact haux p hvS₁ rfl
  have hreach_all : ∀ z : ({x.val, y.val}ᶜ : Set V),
      (G.induce ({x.val, y.val}ᶜ : Set V)).Reachable z ⟨c₁.val, hc₁_mem⟩ := by
    intro z
    by_cases hzu : z.val = u
    · have hnot_sub : ¬ G.neighborFinset u ⊆ ({x.val, y.val} : Finset V) := fun hsub ↦ by
        have hc := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, hdeg_u] at hc
        have : #({x.val, y.val} : Finset V) ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨w, hw_nbr, hw_not⟩ := Finset.not_subset.mp hnot_sub
      have huw : G.Adj u w := (mem_neighborFinset G u w).mp hw_nbr
      have hw_mem : w ∈ ({x.val, y.val}ᶜ : Set V) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff] using hw_not
      exact (Adj.reachable (show (G.induce ({x.val, y.val}ᶜ : Set V)).Adj z ⟨w, hw_mem⟩ from by
        change G.Adj z.val w; rw [hzu]; exact huw)).trans (hreach_H ⟨w, huw.ne'⟩ hw_mem)
    · exact hreach_H ⟨z.val, hzu⟩ z.property
  have : Nonempty ({x.val, y.val}ᶜ : Set V) := ⟨⟨c₁.val, hc₁_mem⟩⟩
  exact Connected.mk fun a b ↦ (hreach_all a).trans (hreach_all b).symm

private lemma exists_cherry_of_twoConnected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hconn : G.Connected) (hreg : ∀ v, G.degree v = k)
    (hclique : G.CliqueFree (k + 1)) (h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) :
    ∃ r x y : V, G.Adj r x ∧ G.Adj r y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by
  classical
  obtain ⟨u⟩ := hconn.nonempty
  let H := G.induce ({u}ᶜ : Set V)
  by_cases hH2 : ∀ w : ({u}ᶜ : Set V), (H.induce ({w}ᶜ)).Connected
  · exact exists_cherry_caseA hconn hreg hclique hH2
  · push Not at hH2
    obtain ⟨c₀, hc₀⟩ := hH2
    have hV_ge : 3 ≤ Fintype.card ({u}ᶜ : Set V) := by
      have hc := Finset.card_le_card (show G.neighborFinset u ⊆ Finset.univ.erase u from fun z hz ↦
        Finset.mem_erase.mpr ⟨((mem_neighborFinset G u z).mp hz).ne', Finset.mem_univ z⟩)
      rw [card_neighborFinset_eq_degree, hreg u, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ] at hc
      have hcompl : Fintype.card ({u}ᶜ : Set V) = Fintype.card V - 1 := by
        rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl, Set.toFinset_singleton,
          Finset.card_singleton]
      omega
    obtain ⟨c₁, c₂, S₁, S₂, hS₁, hS₂, hS₂_sub, hHx_all, hHy_all⟩ :=
      exists_two_disjoint_minimal_cutComps (h2conn u) hV_ge hc₀
    have hex_adj_u : ∀ (c : ({u}ᶜ : Set V)) (S : Finset ({u}ᶜ : Set V)),
        IsCutComp H c S → ∃ x ∈ S, G.Adj u x.val := by
      intro c S hS
      by_contra hnone; push Not at hnone
      obtain ⟨a, haS⟩ := hS.nonempty
      have hac : a.val ≠ c.val := fun h ↦ hS.notMem (Subtype.ext h ▸ haS)
      have huc : u ≠ c.val := fun h ↦ c.property (h ▸ Set.mem_singleton u)
      obtain ⟨p⟩ := h2conn c.val ⟨a.val, hac⟩ ⟨u, huc⟩
      let T : Set ({c.val}ᶜ : Set V) := {z | ∃ hz : z.val ≠ u, (⟨z.val, hz⟩ : ({u}ᶜ : Set V)) ∈ S}
      obtain ⟨p₁, ⟨hp₁u, hp₁S⟩, p₂, hp₂T, hp₁₂⟩ :=
        exists_adj_mem_notMem_of_walk (S := T) p ⟨a.property, haS⟩ (fun ⟨h, _⟩ ↦ h rfl)
      have hp₁₂' : G.Adj p₁.val p₂.val := hp₁₂
      by_cases hp₂u : p₂.val = u
      · rw [hp₂u] at hp₁₂'; exact hnone ⟨p₁.val, hp₁u⟩ hp₁S hp₁₂'.symm
      · rcases hS.boundary ⟨p₁.val, hp₁u⟩ hp₁S ⟨p₂.val, hp₂u⟩ hp₁₂' with heq | hmem
        · exact p₂.property (congrArg Subtype.val heq)
        · exact hp₂T ⟨hp₂u, hmem⟩
    obtain ⟨x, hxS₁, hux⟩ := hex_adj_u c₁ S₁ hS₁
    obtain ⟨y, hyS₂, huy⟩ := hex_adj_u c₂ S₂ hS₂
    have hyR : y ≠ c₁ ∧ y ∉ S₁ := hS₂_sub y hyS₂
    exact ⟨u, x.val, y.val, hux, huy, fun h ↦ hyR.2 (Subtype.ext h ▸ hxS₁),
      fun h ↦ (hS₁.boundary x hxS₁ y h).elim hyR.1 hyR.2,
      connected_compl_pair_of_cutComp hk (hreg u) hS₁ hxS₁ hyR.1 hyR.2
        (hHx_all x hxS₁) (hHy_all y hyS₂)⟩

private lemma brooks_strong_ind {k : ℕ} (hk : 3 ≤ k) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v, G.degree v ≤ k) → G.CliqueFree (k + 1) → G.Colorable k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hn hdeg hclique
    classical
    by_cases hconn : G.Connected
    · by_cases hlt : ∃ v, G.degree v < k
      · exact colorable_of_connected_of_exists_degree_lt hconn hdeg hlt
      · push Not at hlt
        have hreg : ∀ v, G.degree v = k := fun v ↦ le_antisymm (hdeg v) (hlt v)
        by_cases h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected
        · obtain ⟨r, x, y, hrx, hry, hxy_ne, hxy_nadj, hxy_conn⟩ :=
            exists_cherry_of_twoConnected hk hconn hreg hclique h2conn
          exact colorable_of_cherry (by omega) hdeg hrx hry hxy_ne hxy_nadj hxy_conn
        · push Not at h2conn
          obtain ⟨v, hv_nc⟩ := h2conn
          obtain ⟨w, hw_nbr⟩ : (G.neighborFinset v).Nonempty :=
            Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hreg v]; omega)
          obtain ⟨S, hwS, hS⟩ :=
            exists_isCutComp_of_not_connected ((mem_neighborFinset G v w).mp hw_nbr).ne' hv_nc
          let S₁ : Set V := insert v (S : Set V); let S₂ : Set V := (S : Set V)ᶜ
          have hcard₁ : Fintype.card S₁ < n := by
            obtain ⟨z, hzv, hzS⟩ := hS.exists_outside
            exact hn ▸ card_subtype_lt_of_notMem (w := z) (fun hz ↦ hz.elim hzv hzS)
          have hcard₂ : Fintype.card S₂ < n :=
            hn ▸ card_subtype_lt_of_notMem (w := w) (by simp [S₂, hwS])
          refine colorable_glue_at_vertex (Set.mem_insert v _) hS.notMem
            (fun u ↦ by by_cases hu : u ∈ S <;> simp [S₂, hu])
            (fun a ha b hb hab ↦ ha.elim Or.inl fun haS ↦
              (hS.boundary a haS b hab).elim Or.inr fun hbS ↦ (hb hbS).elim)
            (ih _ hcard₁ (G.induce S₁) rfl
              (fun x ↦ (degree_induce_le x).trans (hdeg x.val)) (cliqueFree_induce hclique S₁))
            (ih _ hcard₂ (G.induce S₂) rfl
              (fun x ↦ (degree_induce_le x).trans (hdeg x.val)) (cliqueFree_induce hclique S₂))
    · cases isEmpty_or_nonempty V with
      | inl _ => exact Colorable.of_isEmpty k
      | inr _ =>
        rw [colorable_iff_forall_connectedComponent]
        intro C
        change (G.induce C.supp).Colorable k
        have hlt_card : Fintype.card C.supp < n := by
          obtain ⟨w, hw⟩ : ∃ w : V, w ∉ C.supp := by
            by_contra hall; push Not at hall
            exact hconn (Connected.mk fun a b ↦
              ConnectedComponent.eq.mp ((hall a).trans (hall b).symm))
          exact hn ▸ card_subtype_lt_of_notMem hw
        exact ih _ hlt_card (G.induce C.supp) rfl
          (fun x ↦ (degree_induce_le x).trans (hdeg x.val)) (cliqueFree_induce hclique C.supp)

/-- **Brooks' Theorem**: Every finite simple graph with `∀ v, G.degree v ≤ k` (`3 ≤ k`) that
contains no `(k + 1)`-clique is `k`-colorable. -/
theorem colorable_of_forall_degree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k :=
  brooks_strong_ind hk (Fintype.card V) G rfl hdeg hclique

/-- **Brooks' Theorem** (in terms of `maxDegree`): Every finite simple graph with
`G.maxDegree ≤ k` (`3 ≤ k`) that contains no `(k + 1)`-clique is `k`-colorable. -/
theorem colorable_of_maxDegree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : G.maxDegree ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k :=
  colorable_of_forall_degree_le_of_cliqueFree hk
    (fun v ↦ (G.degree_le_maxDegree v).trans hdeg) hclique

end Brooks

/-! ### Independent-Set Lower Bound and Matching-Augmented Coloring -/

section MatchingColoring

variable {V : Type*}

/-- Pigeonhole independent-set lower bound from a `k`-coloring: if `G` is `k`-colorable and
`k * (n - 1) < Fintype.card V`, then `G` contains an independent set of size `n`. -/
theorem exists_isNIndepSet_of_colorable [Fintype V] {G : SimpleGraph V} {k n : ℕ}
    (hcol : G.Colorable k) (hn : k * (n - 1) < Fintype.card V) :
    ∃ S : Finset V, G.IsNIndepSet n S := by
  classical
  cases n with
  | zero => exact ⟨∅, ⟨by simp, Finset.card_empty⟩⟩
  | succ m =>
    obtain ⟨C⟩ := hcol
    have hsum : ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c) = Fintype.card V := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    obtain ⟨c, _, hc⟩ := Finset.exists_lt_of_sum_lt (by simpa [hsum] using hn :
      ∑ _c : Fin k, m < ∑ c : Fin k, #(Finset.univ.filter fun v : V ↦ C v = c))
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
    exact ⟨S, ⟨fun a ha b hb _ hadj ↦ C.valid hadj
      ((Finset.mem_filter.mp (hSsub ha)).2.trans (Finset.mem_filter.mp (hSsub hb)).2.symm), hScard⟩⟩

/-- Matching-augmented Brooks coloring: for even `k ≥ 2`, if every vertex has degree at most
`k - 1` in `R` and at most `1` in `M`, then `R ⊔ M` is `k`-colorable. -/
theorem colorable_sup_of_even_of_degree_le_one [Fintype V] {k : ℕ} (heven : Even k) (hk : 2 ≤ k)
    (R M : SimpleGraph V) [DecidableRel R.Adj] [DecidableRel M.Adj]
    (hR : ∀ v, R.degree v ≤ k - 1) (hM : ∀ v, M.degree v ≤ 1) :
    (R ⊔ M).Colorable k := by
  classical
  have hdeg_sup : ∀ v, (R ⊔ M).degree v ≤ R.degree v + M.degree v := fun v ↦ by
    have hsub : (R ⊔ M).neighborFinset v ⊆ R.neighborFinset v ∪ M.neighborFinset v := fun w hw ↦
      ((mem_neighborFinset (R ⊔ M) v w).mp hw).elim
        (fun h ↦ Finset.mem_union_left _ ((mem_neighborFinset R v w).mpr h))
        (fun h ↦ Finset.mem_union_right _ ((mem_neighborFinset M v w).mpr h))
    calc (R ⊔ M).degree v = #((R ⊔ M).neighborFinset v) := (card_neighborFinset_eq_degree _ _).symm
      _ ≤ #(R.neighborFinset v ∪ M.neighborFinset v) := Finset.card_le_card hsub
      _ ≤ R.degree v + M.degree v := by
        simpa [card_neighborFinset_eq_degree] using Finset.card_union_le
          (R.neighborFinset v) (M.neighborFinset v)
  have hdeg : ∀ v, (R ⊔ M).degree v ≤ k := fun v ↦ by
    have := hdeg_sup v; have := hR v; have := hM v; omega
  have hM_deg_eq_one : ∀ v, (R ⊔ M).degree v = k → M.degree v = 1 := fun v hv ↦ by
    have := hdeg_sup v; have := hR v; have := hM v; omega
  by_cases hk2 : k = 2
  · subst hk2
    refine colorable_two_of_forall_degree_le_two_of_even_twoRegular hdeg fun C hreg ↦ ?_
    have hM_ind : ∀ v : C.supp, (M.induce C.supp).degree v = 1 := fun v ↦ by
      rw [degree_induce_eq_of_neighbors_mem v (fun w h ↦ (C.mem_supp_congr_adj
          (Or.inr h)).mp v.property)]
      exact hM_deg_eq_one v.val (by
        rw [← degree_induce_eq_of_neighbors_mem v (fun w h ↦
            (C.mem_supp_congr_adj h).mp v.property)]
        exact hreg v)
    have hshake := (M.induce C.supp).sum_degrees_eq_twice_card_edges
    simp only [hM_ind, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hshake
    exact ⟨#(M.induce C.supp).edgeFinset, by omega⟩
  · refine colorable_of_forall_degree_le_of_cliqueFree (by omega) hdeg fun S hS ↦ ?_
    have hM_ind : ∀ v : (S : Set V), (M.induce (S : Set V)).degree v = 1 := fun v ↦ by
      have hsub : S.erase v.val ⊆ (R ⊔ M).neighborFinset v.val := fun w hw ↦
        (mem_neighborFinset (R ⊔ M) v.val w).mpr
          (hS.isClique v.property (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm)
      have hdeg_v : (R ⊔ M).degree v.val = k := le_antisymm (hdeg v.val) (by
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem v.property, hS.card_eq, card_neighborFinset_eq_degree] at h
        omega)
      have hnbr_eq : (R ⊔ M).neighborFinset v.val = S.erase v.val :=
        (Finset.eq_of_subset_of_card_le hsub (by
          rw [card_neighborFinset_eq_degree, hdeg_v, Finset.card_erase_of_mem v.property,
              hS.card_eq]
          omega)).symm
      rw [degree_induce_eq_of_neighbors_mem v fun w hw ↦
        Finset.mem_of_mem_erase
          (hnbr_eq ▸ (mem_neighborFinset (R ⊔ M) v.val w).mpr (Or.inr hw))]
      exact hM_deg_eq_one v.val hdeg_v
    have hshake := (M.induce (S : Set V)).sum_degrees_eq_twice_card_edges
    simp only [hM_ind, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hshake
    have hcardS : Fintype.card (S : Set V) = k + 1 := by simp [hS.card_eq]
    rw [hcardS] at hshake
    obtain ⟨r, hr⟩ := heven; omega

end MatchingColoring

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Sharpness of the `CliqueFree (k + 1)` hypothesis in Brooks' theorem: `K₄` is `3`-regular yet
not `3`-colorable. -/
theorem not_colorable_top_fin_four_three : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := fun h ↦
  (h.cliqueFree (by omega : 3 < 4)) Finset.univ ⟨fun _ _ _ _ hne ↦ hne, by simp⟩

/-- Sharpness of `3 ≤ k` in Brooks' theorem and the even-component hypothesis in the `Δ ≤ 2`
coloring theorem: `C₅` is `2`-regular and `K₃`-free yet not `2`-colorable. -/
theorem not_colorable_cycleGraph_five_two : ¬ (cycleGraph 5).Colorable 2 := fun h ↦ by
  have hev := isBipartite_iff_forall_walk_even_length.mp h 0 (cycleGraph.cycle 2)
  rw [cycleGraph.length_cycle] at hev
  obtain ⟨r, hr⟩ := hev; omega

/-- Positive witness for even-order `2`-regular coloring: `C₆` is `2`-colorable. -/
theorem colorable_cycleGraph_six_two : (cycleGraph 6).Colorable 2 := by
  refine colorable_two_of_forall_degree_le_two_of_even_twoRegular
    (fun v ↦ (cycleGraph_degree_three_le (n := 3) (v := v)).le) fun C _ ↦ ?_
  have huniv : C.supp = Set.univ := by
    ext v
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    obtain ⟨w, hw⟩ := C.nonempty_supp
    exact (ConnectedComponent.eq.mpr (preconnected_cycleGraph v w)).trans hw
  rw [show Fintype.card C.supp = 6 from by simp [huniv]]
  exact ⟨3, rfl⟩

/-- Positive non-vacuity witness for Brooks' theorem at `k = 3`: the `3`-regular triangle-free
complete bipartite graph `K_{3,3}` is `3`-colorable. -/
theorem colorable_completeBipartiteGraph_fin_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Colorable 3 := by
  classical
  refine colorable_of_forall_degree_le_of_cliqueFree (k := 3) le_rfl ?_ ?_
  · rintro (v | w)
    · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inl v) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp [mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (Sum.inr w) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x; cases x <;> simp [mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · exact ((CompleteBipartiteGraph.bicoloring (Fin 3) (Fin 3)).colorable).cliqueFree (by simp)

end Witnesses

end SimpleGraph
