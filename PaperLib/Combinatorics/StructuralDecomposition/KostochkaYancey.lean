module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Kostochka--Yancey Edge Bound for 4-Critical Graphs

Proves the $k = 4$ case of Ore's conjecture due to Kostochka and Yancey (2014): every finite
$4$-critical simple graph $G$ satisfies
$$5 |V(G)| \le 3 |E(G)| + 2.$$

## Main declarations

* `SimpleGraph.IsFourCritical`: predicate asserting that a simple graph is not `3`-colorable,
  every proper induced subgraph is `3`-colorable, and deleting any single edge yields a
  `3`-colorable graph.
* `SimpleGraph.exists_isFourCritical_subgraph`: every finite non-`3`-colorable simple graph
  contains a `4`-critical subgraph on some induced vertex subset.
* `SimpleGraph.IsFourCritical.isVertexConnected_two`: every finite `4`-critical simple graph is
  `2`-vertex-connected.
* `SimpleGraph.IsFourCritical.five_mul_card_le_three_mul_ncard_edgeSet`: Kostochka--Yancey bound
  $5 |V(G)| \le 3 |E(G)| + 2$.
-/

@[expose] public section

namespace SimpleGraph

section KostochkaYancey

variable {V W : Type*}

/-- A simple graph `G` is *4-critical* if it is not `3`-colorable, every proper induced subgraph
is `3`-colorable, and deleting any single edge produces a `3`-colorable graph. -/
def IsFourCritical (G : SimpleGraph V) : Prop :=
  ¬ G.Colorable 3 ∧
  (∀ S : Set V, S ≠ Set.univ → (G.induce S).Colorable 3) ∧
  (∀ e : Sym2 V, e ∈ G.edgeSet → (G.deleteEdges {e}).Colorable 3)

theorem isFourCritical_iff {G : SimpleGraph V} :
    G.IsFourCritical ↔
      ¬ G.Colorable 3 ∧
      (∀ S : Set V, S ≠ Set.univ → (G.induce S).Colorable 3) ∧
      (∀ e : Sym2 V, e ∈ G.edgeSet → (G.deleteEdges {e}).Colorable 3) :=
  Iff.rfl

private theorem IsFourCritical.of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsFourCritical) (e : G ≃g H) : H.IsFourCritical := by
  refine ⟨fun hcol ↦ hG.1 (hcol.of_hom e.toHom), ?_, ?_⟩
  · intro S hS
    have hpre : (e ⁻¹' S) ≠ Set.univ := by
      intro huniv
      apply hS
      ext w
      simp only [Set.mem_univ, iff_true]
      have : e.symm w ∈ e ⁻¹' S := by rw [huniv]; trivial
      simpa using this
    obtain ⟨c⟩ := hG.2.1 (e ⁻¹' S) hpre
    refine ⟨⟨fun x ↦ c ⟨e.symm x.val, by simp⟩, ?_⟩⟩
    intro x y hxy
    exact c.valid (by simpa [e.symm.map_rel_iff] using hxy)
  · intro ed hed
    let ed' : Sym2 V := Sym2.map e.symm ed
    have hed' : ed' ∈ G.edgeSet := by
      induction ed using Sym2.ind with
      | _ u v =>
        simpa [ed', SimpleGraph.mem_edgeSet, e.symm.map_rel_iff] using hed
    obtain ⟨c⟩ := hG.2.2 ed' hed'
    refine ⟨⟨fun w ↦ c (e.symm w), ?_⟩⟩
    intro u v huv
    apply c.valid
    simp only [deleteEdges_adj, Set.mem_singleton_iff] at huv ⊢
    refine ⟨e.symm.map_rel_iff.mpr huv.1, ?_⟩
    intro heq
    apply huv.2
    have hmap := congrArg (Sym2.map e) heq
    simpa [ed', Sym2.map_map] using hmap

/-- Every finite non-`3`-colorable simple graph has a `4`-critical subgraph on an induced subset
of vertices. -/
theorem exists_isFourCritical_subgraph [Finite V] {G : SimpleGraph V} (hnc : ¬ G.Colorable 3) :
    ∃ (U : Set V) (H : SimpleGraph U), H ≤ G.induce U ∧ H.IsFourCritical := by
  classical
  obtain ⟨_⟩ := nonempty_fintype V
  let P : Finset V → Prop := fun U ↦ ¬ (G.induce (U : Set V)).Colorable 3
  have hex : ∃ U : Finset V, P U := by
    refine ⟨Finset.univ, fun hcol ↦ hnc ?_⟩
    obtain ⟨c⟩ := hcol
    exact ⟨⟨fun v ↦ c ⟨v, by simp⟩, fun h ↦ c.valid h⟩⟩
  let S_sets : Finset (Finset V) := Finset.univ.filter P
  have hS_ne : S_sets.Nonempty := by
    obtain ⟨U, hU⟩ := hex
    exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩⟩
  obtain ⟨U, hU_mem, hU_min⟩ := S_sets.exists_min_image Finset.card hS_ne
  have hU_nc : ¬ (G.induce (U : Set V)).Colorable 3 := (Finset.mem_filter.mp hU_mem).2
  have hU_proper : ∀ T : Set U, T ≠ Set.univ → ((G.induce (U : Set V)).induce T).Colorable 3 := by
    intro T hT
    let U' : Finset V := U.filter (fun v ↦ ∃ hv : v ∈ U, (⟨v, hv⟩ : U) ∈ T)
    have hsub : U' ⊆ U := Finset.filter_subset _ _
    have hlt : U'.card < U.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hT ?_⟩
      ext ⟨v, hv⟩
      simp only [Set.mem_univ, iff_true]
      have : v ∈ U' := heq ▸ hv
      obtain ⟨_, hv', hmem⟩ := Finset.mem_filter.mp this
      exact hmem
    have hcolU' : (G.induce (U' : Set V)).Colorable 3 := by
      by_contra hnc'
      have hmem' : U' ∈ S_sets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc'⟩
      exact absurd (hU_min U' hmem') (not_le.mpr hlt)
    obtain ⟨c⟩ := hcolU'
    refine ⟨⟨fun x ↦ c ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.val.property,
      x.property⟩⟩, ?_⟩⟩
    intro x y hxy
    exact c.valid hxy
  -- Step 2: minimize edge count among spanning subgraphs of `G.induce U` that are not 3-colorable.
  let Q : Finset (Sym2 U) → Prop :=
    fun E ↦ (E : Set (Sym2 U)) ⊆ (G.induce (U : Set V)).edgeSet ∧
      ¬ (SimpleGraph.fromEdgeSet (E : Set (Sym2 U))).Colorable 3
  have hQ_ex : ∃ E : Finset (Sym2 U), Q E := by
    refine ⟨(G.induce (U : Set V)).edgeFinset, by simp [SimpleGraph.coe_edgeFinset], ?_⟩
    rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]; exact hU_nc
  let E_sets : Finset (Finset (Sym2 U)) := Finset.univ.filter Q
  have hE_ne : E_sets.Nonempty := by
    obtain ⟨E, hE⟩ := hQ_ex
    exact ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
  obtain ⟨E, hE_mem, hE_min⟩ := E_sets.exists_min_image Finset.card hE_ne
  obtain ⟨hE_sub, hE_nc⟩ := (Finset.mem_filter.mp hE_mem).2
  let H : SimpleGraph U := SimpleGraph.fromEdgeSet (E : Set (Sym2 U))
  have hH_le : H ≤ G.induce (U : Set V) := by
    intro x y hxy
    have hmem : s(x, y) ∈ (E : Set (Sym2 U)) := hxy.1
    exact hE_sub hmem
  refine ⟨(U : Set V), H, hH_le, hE_nc, ?_, ?_⟩
  · intro T hT
    exact (hU_proper T hT).mono_left (comap_monotone _ hH_le)
  · intro e he
    have heE : e ∈ E := by
      have : e ∈ H.edgeSet := he
      simp only [H, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff] at this
      exact this.1
    let E' := E.erase e
    have hlt : E'.card < E.card := Finset.card_erase_lt_of_mem heE
    have hE'_sub : (E' : Set (Sym2 U)) ⊆ (G.induce (U : Set V)).edgeSet := by
      intro x hx
      exact hE_sub (Finset.mem_of_mem_erase hx)
    have hE'_col : (SimpleGraph.fromEdgeSet (E' : Set (Sym2 U))).Colorable 3 := by
      by_contra hnc'
      have hmem' : E' ∈ E_sets := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE'_sub, hnc'⟩
      exact absurd (hE_min E' hmem') (not_le.mpr hlt)
    have hle' : H.deleteEdges {e} ≤ SimpleGraph.fromEdgeSet (E' : Set (Sym2 U)) := by
      intro x y hxy
      simp only [deleteEdges_adj, Set.mem_singleton_iff] at hxy
      refine ⟨?_, hxy.1.2⟩
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxy.2, hxy.1.1⟩)
    exact hE'_col.mono_left hle'

private theorem IsFourCritical.nonempty {G : SimpleGraph V} (hG : G.IsFourCritical) :
    Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hG.1 ⟨⟨fun v ↦ IsEmpty.elim h v, fun {v} _ ↦ IsEmpty.elim h v⟩⟩

/-- Every vertex of a finite `4`-critical simple graph has degree at least `3`. -/
theorem IsFourCritical.three_le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsFourCritical) (v : V) : 3 ≤ G.degree v := by
  classical
  by_contra hlt
  have hle : G.degree v ≤ 2 := by omega
  have hne : ({v}ᶜ : Set V) ≠ Set.univ := fun h ↦ by
    have : v ∈ ({v}ᶜ : Set V) := h ▸ Set.mem_univ v
    simp at this
  obtain ⟨c⟩ := hG.2.1 ({v}ᶜ) hne
  let used : Finset (Fin 3) :=
    (G.neighborFinset v).attach.image (fun u ↦ c ⟨u.val, fun heq ↦ G.ne_of_adj
      ((G.mem_neighborFinset v u.val).mp u.property) heq.symm⟩)
  have hcard_used : used.card ≤ 2 := by
    calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = G.degree v := by rw [Finset.card_attach, G.card_neighborFinset_eq_degree]
      _ ≤ 2 := hle
  have hne_compl : (Finset.univ \ used).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    simp at this; omega
  obtain ⟨col, hcol⟩ := hne_compl
  have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
  refine hG.1 ⟨⟨fun x ↦ if hx : x = v then col else c ⟨x, hx⟩, ?_⟩⟩
  intro x y hxy
  by_cases hx : x = v
  · subst hx
    have hy : y ≠ x := (G.ne_of_adj hxy).symm
    simp only [dite_true, dite_eq_right hy]
    intro heq
    apply hcol_not
    rw [heq]
    exact Finset.mem_image.mpr ⟨⟨y, (G.mem_neighborFinset x y).mpr hxy⟩, Finset.mem_attach _ _, rfl⟩
  · by_cases hy : y = v
    · subst hy
      simp only [dite_eq_right hx, dite_true]
      intro heq
      apply hcol_not
      rw [← heq]
      exact Finset.mem_image.mpr
        ⟨⟨x, (G.mem_neighborFinset y x).mpr hxy.symm⟩, Finset.mem_attach _ _, rfl⟩
    · simp only [dite_eq_right hx, dite_eq_right hy]
      exact c.valid hxy

private theorem IsFourCritical.four_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.IsFourCritical) : 4 ≤ Fintype.card V := by
  classical
  obtain ⟨v⟩ := hG.nonempty
  have hd := hG.three_le_degree v
  have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

private theorem IsFourCritical.two_le_boundary_card [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hG : G.IsFourCritical) {R : Finset V}
    (hR_card : 2 ≤ R.card) (hR_ne : R ≠ Finset.univ) :
    2 ≤ (R.filter (fun u ↦ ∃ v, v ∉ R ∧ G.Adj u v)).card := by
  classical
  set S := R.filter (fun u ↦ ∃ v, v ∉ R ∧ G.Adj u v)
  by_contra hlt
  have hS_le : S.card ≤ 1 := by omega
  have hR_set_ne : (R : Set V) ≠ Set.univ := by
    intro h; apply hR_ne; ext v
    have : v ∈ (R : Set V) := by rw [h]; trivial
    simpa using this
  obtain ⟨c₁⟩ := hG.2.1 (R : Set V) hR_set_ne
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS_le with h0 | h1
  · have hS_emp : S = ∅ := Finset.card_eq_zero.mp h0
    have hRc_ne : ((R : Set V)ᶜ) ≠ Set.univ := by
      intro h
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have : r ∈ (R : Set V)ᶜ := by rw [h]; trivial
      exact this hr
    obtain ⟨c₂⟩ := hG.2.1 (R : Set V)ᶜ hRc_ne
    refine hG.1 ⟨⟨fun v ↦ if hv : v ∈ R then c₁ ⟨v, hv⟩ else c₂ ⟨v, hv⟩, ?_⟩⟩
    intro x y hxy
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · simp only [dite_eq_left hx, dite_eq_left hy]; exact c₁.valid hxy
    · exfalso
      have : x ∈ S := Finset.mem_filter.mpr ⟨hx, y, hy, hxy⟩
      simp [hS_emp] at this
    · exfalso
      have : y ∈ S := Finset.mem_filter.mpr ⟨hy, x, hx, hxy.symm⟩
      simp [hS_emp] at this
    · simp only [dite_eq_right hx, dite_eq_right hy]; exact c₂.valid hxy
  · obtain ⟨u, huS⟩ := Finset.card_eq_one.mp h1
    have huR : u ∈ R := (Finset.mem_filter.mp (huS ▸ Finset.mem_singleton_self u)).1
    let T : Set V := (R : Set V)ᶜ ∪ {u}
    have hT_ne : T ≠ Set.univ := by
      intro h
      have hpos : 0 < (R.erase u).card := by
        rw [Finset.card_erase_of_mem huR]; omega
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
      have hr' := Finset.mem_erase.mp hr
      have : r ∈ T := by rw [h]; trivial
      rcases this with hnr | hru
      · exact hnr hr'.2
      · exact hr'.1 hru
    obtain ⟨c₂⟩ := hG.2.1 T hT_ne
    let σ := Equiv.swap (c₂ ⟨u, Or.inr rfl⟩) (c₁ ⟨u, huR⟩)
    refine hG.1 ⟨⟨fun v ↦ if hv : v ∈ R then c₁ ⟨v, hv⟩ else σ (c₂ ⟨v, Or.inl hv⟩), ?_⟩⟩
    intro x y hxy
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · simp only [dite_eq_left hx, dite_eq_left hy]; exact c₁.valid hxy
    · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, y, hy, hxy⟩
      have hxu : x = u := by simpa [huS] using hxS
      subst hxu
      simp only [dite_eq_left hx, dite_eq_right hy]
      have hneq : c₂ ⟨x, Or.inr rfl⟩ ≠ c₂ ⟨y, Or.inl hy⟩ := c₂.valid hxy
      intro heq
      apply hneq
      apply σ.injective
      rw [Equiv.swap_apply_left, heq]
    · have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hy, x, hx, hxy.symm⟩
      have hyu : y = u := by simpa [huS] using hyS
      subst hyu
      simp only [dite_eq_right hx, dite_eq_left hy]
      have hneq : c₂ ⟨x, Or.inl hx⟩ ≠ c₂ ⟨y, Or.inr rfl⟩ := c₂.valid hxy
      intro heq
      apply hneq
      apply σ.injective
      rw [Equiv.swap_apply_left, heq]
    · simp only [dite_eq_right hx, dite_eq_right hy]
      exact fun heq ↦ c₂.valid (show (G.induce T).Adj ⟨x, Or.inl hx⟩ ⟨y, Or.inl hy⟩ from hxy)
        (σ.injective heq)

/-- Every finite `4`-critical simple graph is `2`-vertex-connected. -/
theorem IsFourCritical.isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (hG : G.IsFourCritical) : G.IsVertexConnected 2 := by
  classical
  obtain ⟨_⟩ := nonempty_fintype V
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]
    have h4 := hG.four_le_card
    exact_mod_cast (by omega : 2 + 1 ≤ Fintype.card V)
  · intro s hs
    have hscard : s.ncard ≤ 1 := by
      have hfin : s.Finite := Set.toFinite s
      rw [← hfin.cast_ncard_eq] at hs
      have h2 : s.ncard < 2 := by exact_mod_cast hs
      omega
    intro a b
    by_contra hnr
    let C : Finset V :=
      Finset.univ.filter (fun v ↦ ∃ hv : v ∈ sᶜ, (G.induce sᶜ).Reachable a ⟨v, hv⟩)
    have haC : a.val ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property, Reachable.refl a⟩
    have hbC : b.val ∉ C := by
      intro hb
      obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp hb
      exact hnr hreach
    have hC_sub : (C : Set V) ⊆ sᶜ := fun v hv ↦ (Finset.mem_filter.mp hv).2.1
    let R₁ : Set V := (C : Set V) ∪ s
    let R₂ : Set V := (C : Set V)ᶜ
    have hR₁_ne : R₁ ≠ Set.univ := by
      intro h
      have : b.val ∈ R₁ := by rw [h]; trivial
      rcases this with h1 | h2
      · exact hbC h1
      · exact b.property h2
    have hR₂_ne : R₂ ≠ Set.univ := by
      intro h
      have : a.val ∈ R₂ := by rw [h]; trivial
      exact this haC
    obtain ⟨c₁⟩ := hG.2.1 R₁ hR₁_ne
    obtain ⟨c₂⟩ := hG.2.1 R₂ hR₂_ne
    have hno_cross : ∀ x ∈ C, ∀ y, y ∉ C → y ∉ s → ¬ G.Adj x y := by
      intro x hx y hyC hys hxy
      obtain ⟨_, hxsc, hrx⟩ := Finset.mem_filter.mp hx
      have hry : (G.induce sᶜ).Reachable a ⟨y, hys⟩ :=
        hrx.trans (Adj.reachable (show (G.induce sᶜ).Adj ⟨x, hxsc⟩ ⟨y, hys⟩ from hxy))
      exact hyC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hys, hry⟩)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hscard with h0 | h1
    · have hs_emp : s = ∅ := (Set.ncard_eq_zero (Set.toFinite s)).mp h0
      refine hG.1 ⟨⟨fun v ↦ if hv : v ∈ C then c₁ ⟨v, Or.inl hv⟩ else c₂ ⟨v, hv⟩, ?_⟩⟩
      intro x y hxy
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · simp only [dite_eq_left hx, dite_eq_left hy]; exact c₁.valid hxy
      · exact absurd hxy (hno_cross x hx y hy (by simp [hs_emp]))
      · exact absurd hxy.symm (hno_cross y hy x hx (by simp [hs_emp]))
      · simp only [dite_eq_right hx, dite_eq_right hy]; exact c₂.valid hxy
    · obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
      have huC : u ∉ C := fun h ↦ hC_sub h (by simp [hu])
      let σ := Equiv.swap (c₂ ⟨u, huC⟩) (c₁ ⟨u, Or.inr (by simp [hu])⟩)
      refine hG.1 ⟨⟨fun v ↦ if hv : v ∈ C then c₁ ⟨v, Or.inl hv⟩ else σ (c₂ ⟨v, hv⟩), ?_⟩⟩
      intro x y hxy
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · simp only [dite_eq_left hx, dite_eq_left hy]; exact c₁.valid hxy
      · have hys : y ∈ s := by by_contra hns; exact hno_cross x hx y hy hns hxy
        have hyu : y = u := by simpa [hu] using hys
        subst hyu
        simp only [dite_eq_left hx, dite_eq_right hy]
        have hneq : c₁ ⟨x, Or.inl hx⟩ ≠ c₁ ⟨y, Or.inr (by simp [hu])⟩ := c₁.valid hxy
        intro heq; apply hneq; rw [heq, Equiv.swap_apply_left]
      · have hxs : x ∈ s := by by_contra hns; exact hno_cross y hy x hx hns hxy.symm
        have hxu : x = u := by simpa [hu] using hxs
        subst hxu
        simp only [dite_eq_right hx, dite_eq_left hy]
        have hneq : c₁ ⟨x, Or.inr (by simp [hu])⟩ ≠ c₁ ⟨y, Or.inl hy⟩ := c₁.valid hxy
        intro heq; apply hneq; rw [← heq, Equiv.swap_apply_left]
      · simp only [dite_eq_right hx, dite_eq_right hy]
        exact fun heq ↦ c₂.valid (show (G.induce R₂).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
          (σ.injective heq)

/-! ### Edge Counting Helpers -/

private lemma ncard_edgeSet_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma card_edgeFinset_induce_union (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] {R A : Finset V} (hdisj : Disjoint R A) :
    (G.induce ((R ∪ A : Finset V) : Set V)).edgeFinset.card =
      (G.induce (R : Set V)).edgeFinset.card +
      (G.induce (A : Set V)).edgeFinset.card +
      ((A ×ˢ R).filter (fun p ↦ G.Adj p.1 p.2)).card := by
  classical
  let H := G.induce ((R ∪ A : Finset V) : Set V)
  let E_all : Finset (Sym2 V) := H.edgeFinset.image (Sym2.map Subtype.val)
  let E_R := E_all.filter (fun e ↦ ∀ x ∈ e, x ∈ R)
  let E_A := E_all.filter (fun e ↦ ∀ x ∈ e, x ∈ A)
  let E_cross := E_all.filter (fun e ↦ (∃ x ∈ A, x ∈ e) ∧ (∃ y ∈ R, y ∈ e))
  have hE_all_card : H.edgeFinset.card = E_all.card :=
    (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  have hmem_Eall : ∀ e : Sym2 V, e ∈ E_all ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ R ∪ A := by
    intro e
    simp only [E_all, Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v =>
        refine ⟨he', fun x hx ↦ ?_⟩
        rcases Sym2.mem_iff.mp (by simpa using hx) with rfl | rfl
        · exact u.property
        · exact v.property
    · rintro ⟨heG, heRA⟩
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨s(⟨u, heRA u (Sym2.mem_mk_left _ _)⟩, ⟨v, heRA v (Sym2.mem_mk_right _ _)⟩),
          heG, by simp⟩
  have hbij_ind : ∀ S : Finset V, S ⊆ R ∪ A →
      (G.induce (S : Set V)).edgeFinset.card =
        (E_all.filter (fun e ↦ ∀ x ∈ e, x ∈ S)).card := by
    intro S hS
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.induce_adj] at he
        refine Finset.mem_filter.mpr ⟨(hmem_Eall _).mpr ⟨he, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
        · rcases Sym2.mem_iff.mp (by simpa using hx) with rfl | rfl
          · exact hS u.property
          · exact hS v.property
        · rcases Sym2.mem_iff.mp (by simpa using hx) with rfl | rfl
          · exact u.property
          · exact v.property
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      obtain ⟨heall, heS⟩ := Finset.mem_filter.mp he
      have heG := ((hmem_Eall e).mp heall).1
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ S := heS u (Sym2.mem_mk_left u v)
        have hv : v ∈ S := heS v (Sym2.mem_mk_right u v)
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp⟩
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using heG
  have hbij_cross :
      E_cross.card = ((A ×ˢ R).filter (fun p ↦ G.Adj p.1 p.2)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpAR, hadj⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpAR
      refine Finset.mem_filter.mpr ⟨(hmem_Eall _).mpr ⟨hadj, fun x hx ↦ ?_⟩,
        ⟨p.1, h1, Sym2.mem_mk_left _ _⟩, ⟨p.2, h2, Sym2.mem_mk_right _ _⟩⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.mem_union_right _ h1
      · exact Finset.mem_union_left _ h2
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨h1A, h1R⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
      obtain ⟨h2A, h2R⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        exact Finset.disjoint_left.mp hdisj h2R (h1 ▸ h1A)
    · intro e he
      obtain ⟨heall, ⟨x, hxA, hxe⟩, ⟨y, hyR, hye⟩⟩ := Finset.mem_filter.mp he
      have heG := ((hmem_Eall e).mp heall).1
      have hne : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hyR (h ▸ hxA)
      have hexy : e = s(x, y) := by
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hxe with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact absurd rfl hne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hyR⟩, ?_⟩, hexy.symm⟩
      rw [hexy] at heG
      exact heG
  have hunion : E_all = E_R ∪ E_A ∪ E_cross := by
    ext e
    simp only [E_R, E_A, E_cross, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro heall
      have hmem := ((hmem_Eall e).mp heall).2
      induction e using Sym2.ind with
      | _ u v =>
        rcases Finset.mem_union.mp (hmem u (Sym2.mem_mk_left u v)) with huR | huA <;>
        rcases Finset.mem_union.mp (hmem v (Sym2.mem_mk_right u v)) with hvR | hvA
        · left; left; refine ⟨heall, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        · right; exact ⟨heall, ⟨v, hvA, Sym2.mem_mk_right _ _⟩, ⟨u, huR, Sym2.mem_mk_left _ _⟩⟩
        · right; exact ⟨heall, ⟨u, huA, Sym2.mem_mk_left _ _⟩, ⟨v, hvR, Sym2.mem_mk_right _ _⟩⟩
        · left; right; refine ⟨heall, fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · rintro ((⟨heall, _⟩ | ⟨heall, _⟩) | ⟨heall, _, _⟩) <;> exact heall
  have hd1 : Disjoint E_R E_A := by
    rw [Finset.disjoint_left]
    intro e heR heA
    induction e using Sym2.ind with
    | _ u v =>
      exact Finset.disjoint_left.mp hdisj
        ((Finset.mem_filter.mp heR).2 u (Sym2.mem_mk_left _ _))
        ((Finset.mem_filter.mp heA).2 u (Sym2.mem_mk_left _ _))
  have hd2 : Disjoint (E_R ∪ E_A) E_cross := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨_, ⟨x, hxA, hxe⟩, ⟨y, hyR, hye⟩⟩ := Finset.mem_filter.mp he2
    rcases Finset.mem_union.mp he1 with heR | heA
    · exact Finset.disjoint_left.mp hdisj ((Finset.mem_filter.mp heR).2 x hxe) hxA
    · exact Finset.disjoint_left.mp hdisj hyR ((Finset.mem_filter.mp heA).2 y hye)
  rw [hbij_ind R Finset.subset_union_left, hbij_ind A Finset.subset_union_right, ← hbij_cross]
  change H.edgeFinset.card = E_R.card + E_A.card + E_cross.card
  rw [hE_all_card, hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

private lemma card_edgeFinset_le_choose_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
    Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

private lemma card_edgeFinset_induce_univ [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v => simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
  · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨s(⟨u, Finset.mem_univ _⟩, ⟨v, Finset.mem_univ _⟩),
        by simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he, by simp⟩

private lemma five_mul_le_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : 5 * Fintype.card W ≤ 3 * H.edgeSet.ncard + 2) :
    5 * Fintype.card V ≤ 3 * G.edgeSet.ncard + 2 := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hedge : G.edgeSet.ncard = H.edgeSet.ncard := by
    rw [ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset]
    refine Finset.card_bij (fun ed _ ↦ Sym2.map e ed) ?_ ?_ ?_
    · intro ed hed
      induction ed using Sym2.ind with
      | _ u v =>
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, e.map_rel_iff] using hed
    · intro ed₁ _ ed₂ _ heq
      exact Sym2.map.injective e.injective heq
    · intro ed hed
      induction ed using Sym2.ind with
      | _ u v =>
        refine ⟨s(e.symm u, e.symm v), ?_, by simp⟩
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, e.symm.map_rel_iff] using hed
  omega

private lemma filter_isLeft_disjoint_and_union {α β : Type*}
    (S : Set (α ⊕ β)) [Fintype S] [DecidableEq S] :
    Disjoint (Finset.univ.filter (fun x : S ↦ x.val.isLeft))
      (Finset.univ.filter (fun x : S ↦ !x.val.isLeft)) ∧
    Finset.univ.filter (fun x : S ↦ x.val.isLeft) ∪
      Finset.univ.filter (fun x : S ↦ !x.val.isLeft) = Finset.univ := by
  refine ⟨Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_, ?_⟩
  · have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    simp [h1'] at h2'
  · ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x.val.isLeft <;> simp

/-! ### The Main Strong Induction -/

/-- $\phi$-collapse lemma for a minimal counterexample to Kostochka--Yancey. -/
private lemma phi_collapse_step [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hG : G.IsFourCritical)
    (ih : ∀ m < Fintype.card V, ∀ H : SimpleGraph (Fin m), H.IsFourCritical →
      5 * m ≤ 3 * H.edgeSet.ncard + 2)
    {R : Finset V} (hR4 : 4 ≤ R.card)
    (φ : (G.induce (R : Set V)).Coloring (Fin 3)) :
    ∃ (A : Finset V) (B : Finset (Fin 3)),
      Disjoint R A ∧ A.Nonempty ∧ B.Nonempty ∧
      (5 * (R ∪ A).card + 3 * (G.induce (R : Set V)).edgeFinset.card + 3 ≤
        5 * R.card + 3 * (G.induce ((R ∪ A : Finset V) : Set V)).edgeFinset.card) ∧
      (5 * (R ∪ A).card + 3 * (G.induce (R : Set V)).edgeFinset.card + 3 =
        5 * R.card + 3 * (G.induce ((R ∪ A : Finset V) : Set V)).edgeFinset.card →
          B.card = 1 ∧
          ∀ v ∈ A, ∀ u, (hu : u ∈ R) → G.Adj v u → φ ⟨u, hu⟩ ∈ B) := by
  classical
  let Vφ := {v : V // v ∉ R} ⊕ Fin 3
  have hcard_Vφ : Fintype.card Vφ < Fintype.card V := by
    have hle : R.card ≤ Fintype.card V := Finset.card_le_univ R
    have hcomp : Fintype.card {v : V // v ∉ R} = Fintype.card V - R.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    simp only [Vφ, Fintype.card_sum, Fintype.card_fin, hcomp]
    omega
  let adjφ : Vφ → Vφ → Prop
    | Sum.inl u, Sum.inl v => G.Adj u.val v.val
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl v, Sum.inr i => ∃ (u : V) (hu : u ∈ R), G.Adj v.val u ∧ φ ⟨u, hu⟩ = i
    | Sum.inr i, Sum.inl v => ∃ (u : V) (hu : u ∈ R), G.Adj v.val u ∧ φ ⟨u, hu⟩ = i
  let Gφ : SimpleGraph Vφ :=
    { Adj := adjφ
      symm := ⟨by
        rintro (u | i) (v | j) h
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨by
        rintro (u | i) h
        · exact G.loopless.irrefl u.val h
        · exact h rfl⟩ }
  have hGφ_nc : ¬ Gφ.Colorable 3 := by
    intro ⟨c⟩
    have hinj : Function.Injective (fun i : Fin 3 ↦ c (Sum.inr i)) := by
      intro i j hij
      by_contra hne
      exact c.valid (show Gφ.Adj (Sum.inr i) (Sum.inr j) from hne) hij
    refine hG.1 ⟨⟨fun v ↦ if hv : v ∈ R then c (Sum.inr (φ ⟨v, hv⟩)) else c (Sum.inl ⟨v, hv⟩), ?_⟩⟩
    intro x y hxy
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · simp only [dite_eq_left hx, dite_eq_left hy]
      exact fun heq ↦ φ.valid (show (G.induce (R : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) (hinj heq)
    · simp only [dite_eq_left hx, dite_eq_right hy]
      exact c.valid
        (show Gφ.Adj (Sum.inr (φ ⟨x, hx⟩)) (Sum.inl ⟨y, hy⟩) from ⟨x, hx, hxy.symm, rfl⟩)
    · simp only [dite_eq_right hx, dite_eq_left hy]
      exact c.valid (show Gφ.Adj (Sum.inl ⟨x, hx⟩) (Sum.inr (φ ⟨y, hy⟩)) from ⟨y, hy, hxy, rfl⟩)
    · simp only [dite_eq_right hx, dite_eq_right hy]
      exact c.valid (show Gφ.Adj (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩) from hxy)
  obtain ⟨UW, W, hW_le, hW_crit⟩ := exists_isFourCritical_subgraph hGφ_nc
  let eW : UW ≃ Fin (Fintype.card UW) := Fintype.equivFin UW
  have hUW_lt : Fintype.card UW < Fintype.card V :=
    lt_of_le_of_lt (Fintype.card_subtype_le _) hcard_Vφ
  let Wfin : SimpleGraph (Fin (Fintype.card UW)) := W.comap eW.symm
  have hW_iso : W ≃g Wfin :=
    { toEquiv := eW
      map_rel_iff' := by intro a b; simp [Wfin] }
  have hW_ky : 5 * Fintype.card UW ≤ 3 * W.edgeFinset.card + 2 := by
    rw [← ncard_edgeSet_eq_card_edgeFinset]
    exact five_mul_le_of_iso hW_iso (by simpa using ih _ hUW_lt Wfin (hW_crit.of_iso hW_iso))
  let A : Finset V := Finset.univ.filter (fun v ↦ ∃ hv : v ∉ R, Sum.inl ⟨v, hv⟩ ∈ UW)
  let B : Finset (Fin 3) := Finset.univ.filter (fun i ↦ Sum.inr i ∈ UW)
  have hdisj : Disjoint R A := by
    rw [Finset.disjoint_left]
    intro v hvR hvA
    obtain ⟨_, hv, _⟩ := Finset.mem_filter.mp hvA
    exact hv hvR
  let UL : Finset UW := Finset.univ.filter (fun x : UW ↦ x.val.isLeft)
  let UR : Finset UW := Finset.univ.filter (fun x : UW ↦ !x.val.isLeft)
  obtain ⟨hU_disj, hU_union⟩ := filter_isLeft_disjoint_and_union UW
  have hUL_card : UL.card = A.card := by
    symm
    refine Finset.card_bij (fun v hv ↦ ⟨Sum.inl ⟨v, (Finset.mem_filter.mp hv).2.1⟩,
        (Finset.mem_filter.mp hv).2.2⟩) ?_ ?_ ?_
    · intro v hv; simp [UL]
    · intro v₁ _ v₂ _ heq
      exact congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val heq))
    · rintro ⟨u | i, hmem⟩ hx
      · exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property, hmem⟩, rfl⟩
      · simp [UL] at hx
  have hUR_card : UR.card = B.card := by
    symm
    refine Finset.card_bij (fun i hi ↦ ⟨Sum.inr i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro i hi; simp [UR]
    · intro i₁ _ i₂ _ heq
      exact Sum.inr.inj (congrArg Subtype.val heq)
    · rintro ⟨u | i, hmem⟩ hx
      · simp [UR] at hx
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
  have hcard_UW : Fintype.card UW = A.card + B.card := by
    have hsum : Fintype.card UW = UL.card + UR.card := by
      rw [← Finset.card_union_of_disjoint hU_disj, hU_union, Finset.card_univ]
    omega
  have hA_ne : A.Nonempty := by
    have h4 := hW_crit.four_le_card
    have hB3 : B.card ≤ 3 := by simpa using Finset.card_le_univ B
    exact Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := by
    by_contra hBe
    rw [Finset.not_nonempty_iff_eq_empty] at hBe
    have hA_ne_univ : (A : Set V) ≠ Set.univ := by
      intro h
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have : r ∈ (A : Set V) := by rw [h]; trivial
      exact Finset.disjoint_left.mp hdisj hr this
    obtain ⟨cA⟩ := hG.2.1 (A : Set V) hA_ne_univ
    let toA0 : UW → A := fun ⟨val, hmem⟩ ↦ match val, hmem with
      | Sum.inl u, hmem => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property, hmem⟩⟩
      | Sum.inr i, hmem => by
          have : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
          simp [hBe] at this
    refine hW_crit.1 ⟨⟨fun x ↦ cA (toA0 x), ?_⟩⟩
    rintro ⟨u | i, hxm⟩ ⟨v | j, hym⟩ hxy
    · have hGxy : G.Adj u.val v.val := by simpa [Gφ, adjφ] using hW_le hxy
      exact cA.valid (show (G.induce (A : Set V)).Adj _ _ from hGxy)
    · have : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hym⟩
      simp [hBe] at this
    · have : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxm⟩
      simp [hBe] at this
    · have : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxm⟩
      simp [hBe] at this
  have hW_edges : W.edgeFinset.card =
      (W.induce (UL : Set UW)).edgeFinset.card +
      (W.induce (UR : Set UW)).edgeFinset.card +
      ((UR ×ˢ UL).filter (fun p ↦ W.Adj p.1 p.2)).card := by
    have h := card_edgeFinset_induce_union W hU_disj
    rw [hU_union, card_edgeFinset_induce_univ] at h
    exact h
  -- Bound 1: `E_W(UL, UL) ≤ E_G(A, A)`.
  have hE_AA : (W.induce (UL : Set UW)).edgeFinset.card ≤
      (G.induce (A : Set V)).edgeFinset.card := by
    let toA : UL → A := fun ⟨⟨val, hmem⟩, hL⟩ ↦ match val, hmem, hL with
      | Sum.inl u, hmem, _ => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property, hmem⟩⟩
      | Sum.inr _, _, hL => by simp [UL] at hL
    have htoA_inj : Function.Injective toA := by
      rintro ⟨⟨u | _, hxm⟩, hxL⟩ ⟨⟨v | _, hym⟩, hyL⟩ heq
      · simp only [toA, Subtype.mk.injEq] at heq
        exact Subtype.ext (Subtype.ext (congrArg Sum.inl (Subtype.ext heq)))
      · simp [UL] at hyL
      · simp [UL] at hxL
      · simp [UL] at hxL
    refine Finset.card_le_card_of_injOn (Sym2.map toA) ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with ⟨⟨u | _, hxm⟩, hxL⟩
        · rcases y with ⟨⟨v | _, hym⟩, hyL⟩
          · simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
              SimpleGraph.induce_adj] at he ⊢
            simpa [toA, Gφ, adjφ] using hW_le he
          · simp [UL] at hyL
        · simp [UL] at hxL
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective htoA_inj heq
  -- Bound 2: `3 * E_W(UR, UR) + 5 ≤ 5 * B.card`, and `+ 6` if `B.card ≥ 2`.
  have hE_BB_le : 2 * (W.induce (UR : Set UW)).edgeFinset.card ≤ B.card * (B.card - 1) := by
    have h := card_edgeFinset_le_choose_two (W.induce (UR : Set UW))
    have hcardUR : Fintype.card (UR : Set UW) = UR.card := by simp
    rw [hcardUR, hUR_card] at h
    exact h
  have hB_le3 : B.card ≤ 3 := by simpa using Finset.card_le_univ B
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
  have hE_BB_ineq : 3 * (W.induce (UR : Set UW)).edgeFinset.card + 5 ≤ 5 * B.card := by
    have : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
    rcases this with h1 | h2 | h3
    · rw [h1] at hE_BB_le ⊢; omega
    · rw [h2] at hE_BB_le ⊢; omega
    · rw [h3] at hE_BB_le ⊢; omega
  have hE_BB_strict : 2 ≤ B.card →
      3 * (W.induce (UR : Set UW)).edgeFinset.card + 6 ≤ 5 * B.card := by
    intro h2
    have : B.card = 2 ∨ B.card = 3 := by omega
    rcases this with h | h
    · rw [h] at hE_BB_le ⊢; omega
    · rw [h] at hE_BB_le ⊢; omega
  -- Bound 3: `E_W(UR, UL) ≤ E_hit ≤ E_G(A, R)`.
  let E_AR := (A ×ˢ R).filter (fun p ↦ G.Adj p.1 p.2)
  let E_hit := E_AR.filter (fun p ↦ ∃ hu : p.2 ∈ R, φ ⟨p.2, hu⟩ ∈ B)
  have hhit_sub : E_hit ⊆ E_AR := Finset.filter_subset _ _
  have hhit_le : E_hit.card ≤ E_AR.card := Finset.card_le_card hhit_sub
  have hE_cross_le : ((UR ×ˢ UL).filter (fun p ↦ W.Adj p.1 p.2)).card ≤ E_hit.card := by
    let crossW := (UR ×ˢ UL).filter (fun p ↦ W.Adj p.1 p.2)
    have hex_u : ∀ p ∈ crossW, ∃ (v : V) (u : V) (hu : u ∈ R),
        (v, u) ∈ E_hit ∧
        (∃ hv : v ∉ R, p.2.val = Sum.inl ⟨v, hv⟩) ∧
        p.1.val = Sum.inr (φ ⟨u, hu⟩) := by
      intro p hp
      obtain ⟨hpprod, hadjW⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpprod
      rcases h1 : p.1.val with _ | i
      · simp [UR, h1] at hp1
      · rcases h2 : p.2.val with v | _
        · have hadjφ : Gφ.Adj p.1.val p.2.val := hW_le hadjW
          rw [h1, h2] at hadjφ
          obtain ⟨u, hu, hvu, hφu⟩ := hadjφ
          have hvA : v.val ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.property, h2 ▸ p.2.property⟩
          have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ p.1.property⟩
          refine ⟨v.val, u, hu, ?_, ⟨v.property, rfl⟩, by rw [hφu]⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvA, hu⟩, hvu⟩, hu, hφu ▸ hiB⟩
        · simp [UL, h2] at hp2
    let pick : UW × UW → V × V := fun p ↦
      if hp : p ∈ crossW then
        let h := hex_u p hp
        (h.choose, h.choose_spec.choose)
      else (hA_ne.choose, hA_ne.choose)
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro p hp
      have hp' : p ∈ crossW := hp
      simp only [pick, dite_eq_left hp']
      exact (hex_u p hp').choose_spec.choose_spec.choose_spec.1
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' : p₁ ∈ crossW := hp₁
      have hp₂' : p₂ ∈ crossW := hp₂
      simp only [pick, dite_eq_left hp₁', dite_eq_left hp₂'] at heq
      have h1 := (hex_u p₁ hp₁').choose_spec.choose_spec.choose_spec
      have h2 := (hex_u p₂ hp₂').choose_spec.choose_spec.choose_spec
      have hv_eq : (hex_u p₁ hp₁').choose = (hex_u p₂ hp₂').choose := congrArg Prod.fst heq
      have hu_eq : (hex_u p₁ hp₁').choose_spec.choose = (hex_u p₂ hp₂').choose_spec.choose :=
        congrArg Prod.snd heq
      obtain ⟨hv1, hp12⟩ := h1.2.1
      obtain ⟨hv2, hp22⟩ := h2.2.1
      ext
      · rw [h1.2.2, h2.2.2]
        congr 2
        exact Subtype.ext hu_eq
      · rw [hp12, hp22]
        congr 1
        exact Subtype.ext hv_eq
  -- Combine all bounds!
  have hRA_card : (R ∪ A).card = R.card + A.card := Finset.card_union_of_disjoint hdisj
  have hRA_edges := card_edgeFinset_induce_union G hdisj
  have hE_AR_def : E_AR.card = ((A ×ˢ R).filter (fun p ↦ G.Adj p.1 p.2)).card := rfl
  refine ⟨A, B, hdisj, hA_ne, hB_ne, ?_, ?_⟩
  · omega
  · intro heq
    have hB1 : B.card = 1 := by
      by_contra hne1
      have h2 : 2 ≤ B.card := by omega
      have hstr := hE_BB_strict h2
      omega
    have hhit_eq : E_hit.card = E_AR.card := by omega
    have hset_eq : E_hit = E_AR := Finset.eq_of_subset_of_card_le hhit_sub (by omega)
    refine ⟨hB1, fun v hvA u huR hvu ↦ ?_⟩
    have hmem : (v, u) ∈ E_hit := by
      rw [hset_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvA, huR⟩, hvu⟩
    obtain ⟨_, hu', hφB⟩ := Finset.mem_filter.mp hmem
    exact hφB

/-- Helper: a `4`-vertex set containing $K_4^-$ spans at least `5` edges. -/
private lemma card_edgeFinset_ge_five_of_k4minus {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ u₂ u₃ : V}
    (hv1 : G.Adj v u₁) (hv2 : G.Adj v u₂) (hv3 : G.Adj v u₃)
    (ha12 : G.Adj u₁ u₂) (ha23 : G.Adj u₂ u₃) (h13 : u₁ ≠ u₃) :
    5 ≤ (G.induce (({v, u₁, u₂, u₃} : Finset V) : Set V)).edgeFinset.card := by
  classical
  have hvu1 : v ≠ u₁ := G.ne_of_adj hv1
  have hvu2 : v ≠ u₂ := G.ne_of_adj hv2
  have hvu3 : v ≠ u₃ := G.ne_of_adj hv3
  have h12 : u₁ ≠ u₂ := G.ne_of_adj ha12
  have h23 : u₂ ≠ u₃ := G.ne_of_adj ha23
  let R : Finset V := {v, u₁, u₂, u₃}
  have hvR : v ∈ R := by simp [R]
  have h1R : u₁ ∈ R := by simp [R]
  have h2R : u₂ ∈ R := by simp [R]
  have h3R : u₃ ∈ R := by simp [R]
  let e1 : Sym2 R := s(⟨v, hvR⟩, ⟨u₁, h1R⟩)
  let e2 : Sym2 R := s(⟨v, hvR⟩, ⟨u₂, h2R⟩)
  let e3 : Sym2 R := s(⟨v, hvR⟩, ⟨u₃, h3R⟩)
  let e4 : Sym2 R := s(⟨u₁, h1R⟩, ⟨u₂, h2R⟩)
  let e5 : Sym2 R := s(⟨u₂, h2R⟩, ⟨u₃, h3R⟩)
  let es : Finset (Sym2 R) := {e1, e2, e3, e4, e5}
  have hne : ∀ {a b c d : R}, (a.val ≠ c.val ∨ b.val ≠ d.val) → (a.val ≠ d.val ∨ b.val ≠ c.val) →
      (s(a, b) : Sym2 R) ≠ s(c, d) := by
    intro a b c d h1 h2 heq
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases h1 with h | h <;> exact h (congrArg Subtype.val (by assumption))
    · rcases h2 with h | h <;> exact h (congrArg Subtype.val (by assumption))
  have hcard : es.card = 5 := by
    dsimp only [es]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hne (Or.inl h12) (Or.inl h13)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (Or.inl hvu1) (Or.inl hvu2), hne (Or.inl hvu2) (Or.inl hvu3)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (Or.inr h23) (Or.inl hvu3), hne (Or.inl hvu1) (Or.inl hvu2),
        hne (Or.inl hvu2) (Or.inl hvu3)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne (Or.inr h12) (Or.inl hvu2), hne (Or.inr h13) (Or.inl hvu3),
        hne (Or.inl hvu1) (Or.inl hvu2), hne (Or.inl hvu2) (Or.inl hvu3)⟩
  have hsub : es ⊆ (G.induce (R : Set V)).edgeFinset := by
    intro e he
    simp only [es, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simpa [e1, e2, e3, e4, e5, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact hcard ▸ Finset.card_le_card hsub

/-- Double counting on `D₃` and `D₄` closes the Kostochka--Yancey bound. -/
private lemma ky_double_count {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.IsFourCritical) (h5 : 5 ≤ n)
    (hClaim1 : ∀ R : Finset (Fin n), 2 ≤ R.card → R ≠ Finset.univ →
      3 * (G.induce (R : Set (Fin n))).edgeFinset.card + 6 ≤ 5 * R.card)
    (hClaim3 : ∀ (v u₁ u₂ u₃ : Fin n), G.neighborFinset v = {u₁, u₂, u₃} →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → ¬ G.Adj u₁ u₂ → 4 ≤ G.degree u₃) :
    5 * n ≤ 3 * G.edgeFinset.card + 2 := by
  classical
  let D₃ : Finset (Fin n) := Finset.univ.filter (fun v ↦ G.degree v = 3)
  let D₄ : Finset (Fin n) := Finset.univ.filter (fun v ↦ 4 ≤ G.degree v)
  have hD_disj : Disjoint D₃ D₄ := Finset.disjoint_left.mpr fun v h3 h4 ↦ by
    have := (Finset.mem_filter.mp h3).2; have := (Finset.mem_filter.mp h4).2; omega
  have hD_union : D₃ ∪ D₄ = Finset.univ := by
    ext v; simp only [D₃, D₄, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; have := hG.three_le_degree v; omega
  have hno_K4minus : ∀ (v u₁ u₂ u₃ : Fin n), G.neighborFinset v = {u₁, u₂, u₃} →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → ¬ (G.Adj u₁ u₂ ∧ G.Adj u₂ u₃) := by
    intro v u₁ u₂ u₃ hN h12 h13 h23 ⟨ha12, ha23⟩
    have hv1 : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp (by simp [hN])
    have hv2 : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp (by simp [hN])
    have hv3 : G.Adj v u₃ := (G.mem_neighborFinset v u₃).mp (by simp [hN])
    have hR4 : ({v, u₁, u₂, u₃} : Finset (Fin n)).card = 4 := by
      simp [G.ne_of_adj hv1, G.ne_of_adj hv2, G.ne_of_adj hv3, h12, h13, h23]
    have hRne : ({v, u₁, u₂, u₃} : Finset (Fin n)) ≠ Finset.univ := fun h ↦ by
      have := congrArg Finset.card h; simp [hR4] at this; omega
    have hE5 := card_edgeFinset_ge_five_of_k4minus hv1 hv2 hv3 ha12 ha23 h13
    have h1 := hClaim1 {v, u₁, u₂, u₃} (by omega) hRne
    omega
  have hD3_nbrs : ∀ v ∈ D₃, 2 ≤ ((G.neighborFinset v).filter (· ∈ D₄)).card := by
    intro v hv
    have hdeg3 : (G.neighborFinset v).card = 3 := by
      rw [G.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp hv).2
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hN⟩ := Finset.card_eq_three.mp hdeg3
    have hN231 : G.neighborFinset v = {u₂, u₃, u₁} := by rw [hN]; ext x; simp; tauto
    have hN132 : G.neighborFinset v = {u₁, u₃, u₂} := by rw [hN]; ext x; simp; tauto
    have hN213 : G.neighborFinset v = {u₂, u₁, u₃} := by rw [hN]; ext x; simp; tauto
    have hpair : ∀ {a b : Fin n}, a ≠ b → a ∈ ({u₁, u₂, u₃} : Finset (Fin n)) →
        b ∈ ({u₁, u₂, u₃} : Finset (Fin n)) → 4 ≤ G.degree a → 4 ≤ G.degree b →
        2 ≤ ((G.neighborFinset v).filter (· ∈ D₄)).card := by
      intro a b hab ha hb hda hdb
      have hsub : ({a, b} : Finset (Fin n)) ⊆ (G.neighborFinset v).filter (· ∈ D₄) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨hN ▸ ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda⟩⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨hN ▸ hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdb⟩⟩
      simpa [Finset.card_pair hab] using Finset.card_le_card hsub
    by_cases h_12 : G.Adj u₁ u₂
    · exact hpair h12 (by simp) (by simp)
        (hClaim3 v u₂ u₃ u₁ hN231 h23 h12.symm h13.symm fun h ↦
          hno_K4minus v u₁ u₂ u₃ hN h12 h13 h23 ⟨h_12, h⟩)
        (hClaim3 v u₁ u₃ u₂ hN132 h13 h12 h23.symm fun h ↦
          hno_K4minus v u₂ u₁ u₃ hN213 h12.symm h23 h13 ⟨h_12.symm, h⟩)
    · have hd3 := hClaim3 v u₁ u₂ u₃ hN h12 h13 h23 h_12
      by_cases h_13 : G.Adj u₁ u₃
      · exact hpair h13 (by simp) (by simp)
          (hClaim3 v u₂ u₃ u₁ hN231 h23 h12.symm h13.symm fun h ↦
            hno_K4minus v u₁ u₃ u₂ hN132 h13 h12 h23.symm ⟨h_13, h.symm⟩) hd3
      · exact hpair h23 (by simp) (by simp)
          (hClaim3 v u₁ u₃ u₂ hN132 h13 h12 h23.symm h_13) hd3
  have hdbl_left : 2 * D₃.card ≤ ∑ v ∈ D₃, ((G.neighborFinset v).filter (· ∈ D₄)).card := by
    calc 2 * D₃.card = ∑ _v ∈ D₃, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ D₃, ((G.neighborFinset v).filter (· ∈ D₄)).card := Finset.sum_le_sum hD3_nbrs
  have hdbl_eq : ∑ v ∈ D₃, ((G.neighborFinset v).filter (· ∈ D₄)).card =
      ∑ w ∈ D₄, ((G.neighborFinset w).filter (· ∈ D₃)).card := by
    have h1 : ∀ v, ((G.neighborFinset v).filter (· ∈ D₄)).card =
        ∑ w ∈ D₄, if G.Adj v w then 1 else 0 := fun v ↦ by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext w
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∀ w, ((G.neighborFinset w).filter (· ∈ D₃)).card =
        ∑ v ∈ D₃, if G.Adj v w then 1 else 0 := fun w ↦ by
      rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext v
      simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]
    simp_rw [h1, h2]; exact Finset.sum_comm
  have hdbl_right : ∑ w ∈ D₄, ((G.neighborFinset w).filter (· ∈ D₃)).card ≤
      ∑ w ∈ D₄, G.degree w := Finset.sum_le_sum fun w _ ↦ by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_deg : ∑ v : Fin n, G.degree v = 3 * D₃.card + ∑ w ∈ D₄, G.degree w := by
    rw [← hD_union, Finset.sum_union hD_disj]; congr 1
    calc ∑ v ∈ D₃, G.degree v = ∑ _v ∈ D₃, 3 :=
          Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = 3 * D₃.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hD4_bound : 20 * D₄.card + ∑ w ∈ D₄, G.degree w ≤ 6 * ∑ w ∈ D₄, G.degree w := by
    rw [Finset.mul_sum]
    calc 20 * D₄.card + ∑ w ∈ D₄, G.degree w = ∑ w ∈ D₄, (20 + G.degree w) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ D₄, 6 * G.degree w := Finset.sum_le_sum fun w hw ↦ by
            have h4 := (Finset.mem_filter.mp hw).2; omega
  have hhandshake := G.sum_degrees_eq_twice_card_edges
  have hcard_part : D₃.card + D₄.card = n := by
    rw [← Finset.card_union_of_disjoint hD_disj, hD_union, Finset.card_univ, Fintype.card_fin]
  omega

/-- Core Kostochka--Yancey theorem on `Fin n` by strong induction on `n`. -/
private theorem ky_fin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsFourCritical → 5 * n ≤ 3 * G.edgeSet.ncard + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hG
    classical
    rw [ncard_edgeSet_eq_card_edgeFinset]
    by_contra hlt
    have hpotG : 3 * G.edgeFinset.card + 3 ≤ 5 * n := by omega
    have h4 : 4 ≤ n := by simpa using hG.four_le_card
    have h5 : 5 ≤ n := by
      by_contra hn5
      have hn4 : n = 4 := by omega
      subst hn4
      have hdeg : ∀ v : Fin 4, G.degree v = 3 := fun v ↦
        le_antisymm (Nat.le_sub_one_of_lt (by simpa using G.degree_lt_card_verts v))
          (hG.three_le_degree v)
      have hsum := G.sum_degrees_eq_twice_card_edges
      simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega
    -- Claim 1: every proper subset `R` with `2 ≤ R.card` satisfies `3 * E(G[R]) + 6 ≤ 5 * R.card`.
    have hClaim1 : ∀ R : Finset (Fin n), 2 ≤ R.card → R ≠ Finset.univ →
        3 * (G.induce (R : Set (Fin n))).edgeFinset.card + 6 ≤ 5 * R.card := by
      -- First handle `4 ≤ R.card` by minimizing `5 * R.card - 3 * E(G[R])` as an integer.
      have hClaim1_ge4 : ∀ R : Finset (Fin n), 4 ≤ R.card → R ≠ Finset.univ →
          3 * (G.induce (R : Set (Fin n))).edgeFinset.card + 6 ≤ 5 * R.card := by
        let F4 : Finset (Finset (Fin n)) :=
          Finset.univ.filter (fun R ↦ 4 ≤ R.card ∧ R ≠ Finset.univ)
        intro R hR4 hRne
        have hRmem : R ∈ F4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR4, hRne⟩
        let score : Finset (Fin n) → ℤ :=
          fun S ↦ 5 * (S.card : ℤ) - 3 * ((G.induce (S : Set (Fin n))).edgeFinset.card : ℤ)
        obtain ⟨R₀, hR₀_mem, hR₀_min⟩ := F4.exists_min_image score ⟨R, hRmem⟩
        obtain ⟨_, hR₀4, hR₀ne⟩ := Finset.mem_filter.mp hR₀_mem
        have hR₀_set_ne : (R₀ : Set (Fin n)) ≠ Set.univ := by
          intro h; apply hR₀ne; ext v
          have : v ∈ (R₀ : Set (Fin n)) := by rw [h]; trivial
          simpa using this
        obtain ⟨φ⟩ := hG.2.1 (R₀ : Set (Fin n)) hR₀_set_ne
        have ih' : ∀ m < Fintype.card (Fin n), ∀ H : SimpleGraph (Fin m),
            H.IsFourCritical → 5 * m ≤ 3 * H.edgeSet.ncard + 2 := by
          simpa using ih
        obtain ⟨A, _, hdisj, hAne, _, hstep, _⟩ := phi_collapse_step hG ih' hR₀4 φ
        have hR₀'_eq : R₀ ∪ A = Finset.univ := by
          by_contra hne_u
          have h4' : 4 ≤ (R₀ ∪ A).card := by
            rw [Finset.card_union_of_disjoint hdisj]; omega
          have hmem' : R₀ ∪ A ∈ F4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4', hne_u⟩
          have hle := hR₀_min (R₀ ∪ A) hmem'
          dsimp only [score] at hle
          omega
        have hscore_R₀ : 6 ≤ score R₀ := by
          have hG_eq : (G.induce ((R₀ ∪ A : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
              G.edgeFinset.card := by
            rw [hR₀'_eq, card_edgeFinset_induce_univ]
          have hcard_u : (R₀ ∪ A).card = n := by rw [hR₀'_eq, Finset.card_univ, Fintype.card_fin]
          dsimp only [score]
          omega
        have hleR := hR₀_min R hRmem
        dsimp only [score] at hleR hscore_R₀
        omega
      intro R hR2 hRne
      by_cases hR4 : 4 ≤ R.card
      · exact hClaim1_ge4 R hR4 hRne
      · have hE := card_edgeFinset_le_choose_two (G.induce (R : Set (Fin n)))
        have hcardR : Fintype.card (R : Set (Fin n)) = R.card := by simp
        rw [hcardR] at hE
        have : R.card = 2 ∨ R.card = 3 := by omega
        rcases this with h2 | h3
        · rw [h2] at hE ⊢; omega
        · rw [h3] at hE ⊢; omega
    -- Claim 2: every proper subset `R` with `4 ≤ R.card` satisfies `3 * E(G[R]) + 7 ≤ 5 * R.card`.
    have hClaim2 : ∀ R : Finset (Fin n), 4 ≤ R.card → R ≠ Finset.univ →
        3 * (G.induce (R : Set (Fin n))).edgeFinset.card + 7 ≤ 5 * R.card := by
      intro R hR4 hRne
      by_contra hlt7
      have h6 := hClaim1 R (by omega) hRne
      have heq6 : 3 * (G.induce (R : Set (Fin n))).edgeFinset.card + 6 = 5 * R.card := by omega
      have hbd := hG.two_le_boundary_card (by omega) hRne
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hbd)
      simp only [Finset.mem_filter] at ha hb
      obtain ⟨haR, va, hvaR, hava⟩ := ha
      obtain ⟨hbR, vb, hvbR, hbvb⟩ := hb
      by_cases hsep : ∃ φ : (G.induce (R : Set (Fin n))).Coloring (Fin 3),
          φ ⟨a, haR⟩ ≠ φ ⟨b, hbR⟩
      · obtain ⟨φ, hφab⟩ := hsep
        have ih' : ∀ m < Fintype.card (Fin n), ∀ H : SimpleGraph (Fin m),
            H.IsFourCritical → 5 * m ≤ 3 * H.edgeSet.ncard + 2 := by
          simpa using ih
        obtain ⟨A, B, hdisj, hAne, _, hstep, htight⟩ := phi_collapse_step hG ih' hR4 φ
        have hRA_univ : R ∪ A = Finset.univ := by
          by_contra hne_u
          have h1 := hClaim1 (R ∪ A) (by rw [Finset.card_union_of_disjoint hdisj]; omega) hne_u
          omega
        have hRA_edges : (G.induce ((R ∪ A : Finset (Fin n)) : Set (Fin n))).edgeFinset.card =
            G.edgeFinset.card := by
          rw [hRA_univ, card_edgeFinset_induce_univ]
        have hRA_card : (R ∪ A).card = n := by rw [hRA_univ, Finset.card_univ, Fintype.card_fin]
        have heq_step : 5 * (R ∪ A).card + 3 * (G.induce (R : Set (Fin n))).edgeFinset.card + 3 =
            5 * R.card +
              3 * (G.induce ((R ∪ A : Finset (Fin n)) : Set (Fin n))).edgeFinset.card := by
          omega
        obtain ⟨hB1, hall⟩ := htight heq_step
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hB1
        have hvaA : va ∈ A := by
          have : va ∈ R ∪ A := by rw [hRA_univ]; exact Finset.mem_univ _
          exact (Finset.mem_union.mp this).resolve_left hvaR
        have hvbA : vb ∈ A := by
          have : vb ∈ R ∪ A := by rw [hRA_univ]; exact Finset.mem_univ _
          exact (Finset.mem_union.mp this).resolve_left hvbR
        have hφa : φ ⟨a, haR⟩ = i₀ := by simpa [hi₀] using hall va hvaA a haR hava.symm
        have hφb : φ ⟨b, hbR⟩ = i₀ := by simpa [hi₀] using hall vb hvbA b hbR hbvb.symm
        exact hφab (hφa.trans hφb.symm)
      · push Not at hsep
        let Gplus : SimpleGraph R :=
          G.induce (R : Set (Fin n)) ⊔ SimpleGraph.fromEdgeSet {s(⟨a, haR⟩, ⟨b, hbR⟩)}
        have hplus_nc : ¬ Gplus.Colorable 3 := by
          intro ⟨φ⟩
          let φR : (G.induce (R : Set (Fin n))).Coloring (Fin 3) :=
            ⟨φ, fun h ↦ φ.valid (Or.inl h)⟩
          have heq := hsep φR
          have hadj : Gplus.Adj ⟨a, haR⟩ ⟨b, hbR⟩ :=
            Or.inr ⟨Set.mem_singleton _, fun h ↦ hab (congrArg Subtype.val h)⟩
          exact φ.valid hadj heq
        obtain ⟨U₀, W₀, hW₀_le, hW₀_crit⟩ := exists_isFourCritical_subgraph hplus_nc
        have hU₀_lt : Fintype.card U₀ < n := by
          have hle1 : Fintype.card U₀ ≤ Fintype.card R := Fintype.card_subtype_le _
          have hlt2 : R.card < n := by
            have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hRne)
            simpa using this
          rw [Fintype.card_coe] at hle1
          omega
        let eW₀ := Fintype.equivFin U₀
        let W₀fin := W₀.comap eW₀.symm
        have hW₀_iso : W₀ ≃g W₀fin := ⟨eW₀, by intro x y; simp [W₀fin]⟩
        have hW₀_ky : 5 * Fintype.card U₀ ≤ 3 * W₀.edgeFinset.card + 2 := by
          rw [← ncard_edgeSet_eq_card_edgeFinset]
          exact five_mul_le_of_iso hW₀_iso
            (by simpa using ih _ hU₀_lt W₀fin (hW₀_crit.of_iso hW₀_iso))
        let U : Finset (Fin n) := Finset.univ.image (fun x : U₀ ↦ x.val.val)
        have hU_card : U.card = Fintype.card U₀ := by
          rw [Finset.card_image_of_injective _ (fun x y h ↦ Subtype.ext (Subtype.ext h)),
            Finset.card_univ]
        have hU_sub : U ⊆ R := by
          intro v hv
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
          exact x.val.property
        have hU_ne : U ≠ Finset.univ := fun h ↦
          hRne (Finset.eq_univ_iff_forall.mpr fun x ↦ hU_sub (h ▸ Finset.mem_univ x))
        have hU_ge4 : 4 ≤ U.card := by rw [hU_card]; exact hW₀_crit.four_le_card
        -- Every edge of `W₀` except at most `s(a, b)` maps injectively into `E(G[U])`.
        let eab : Sym2 (Fin n) := s(a, b)
        let f_edge : Sym2 U₀ → Sym2 (Fin n) := Sym2.map (fun x : U₀ ↦ x.val.val)
        have hf_inj : Function.Injective f_edge :=
          Sym2.map.injective (fun x y h ↦ Subtype.ext (Subtype.ext h))
        let W₀_noab := W₀.edgeFinset.filter (fun e ↦ f_edge e ≠ eab)
        have hW₀_card_le : W₀.edgeFinset.card ≤ W₀_noab.card + 1 := by
          have hdisj_ab : Disjoint W₀_noab (W₀.edgeFinset.filter (fun e ↦ f_edge e = eab)) :=
            Finset.disjoint_left.mpr fun e h1 h2 ↦
              (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hunion_ab :
              W₀_noab ∪ W₀.edgeFinset.filter (fun e ↦ f_edge e = eab) = W₀.edgeFinset := by
            ext e; simp only [W₀_noab, Finset.mem_union, Finset.mem_filter]; tauto
          have hpart : W₀.edgeFinset.card =
              W₀_noab.card + (W₀.edgeFinset.filter (fun e ↦ f_edge e = eab)).card := by
            rw [← Finset.card_union_of_disjoint hdisj_ab, hunion_ab]
          have h1 : (W₀.edgeFinset.filter (fun e ↦ f_edge e = eab)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro e₁ he₁ e₂ he₂
            exact hf_inj ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
          omega
        have hnoab_le : W₀_noab.card ≤ (G.induce (U : Set (Fin n))).edgeFinset.card := by
          let toU : U₀ → U := fun x ↦ ⟨x.val.val, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
          have htoU_inj : Function.Injective toU := fun x y h ↦
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : U → Fin n) h))
          refine Finset.card_le_card_of_injOn (Sym2.map toU) ?_ ?_
          · intro e he
            obtain ⟨heW, hne_ab⟩ := Finset.mem_filter.mp he
            induction e using Sym2.ind with
            | _ x y =>
              have hadj : Gplus.Adj x.val y.val := hW₀_le ((W₀.mem_edgeFinset).mp heW)
              rcases hadj with hGxy | hnew
              · simpa [toU, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hGxy
              · exfalso
                apply hne_ab
                have hmem : s(x.val, y.val) = s(⟨a, haR⟩, ⟨b, hbR⟩) := hnew.1
                have := congrArg (Sym2.map Subtype.val) hmem
                simpa [f_edge, eab] using this
          · intro e₁ _ e₂ _ heq; exact Sym2.map.injective htoU_inj heq
        have h1 := hClaim1 U (by omega) hU_ne
        omega
    -- Claim 3: if `G.degree v = 3` with distinct neighbors `u₁, u₂, u₃` and `¬ G.Adj u₁ u₂`,
    -- then `4 ≤ G.degree u₃`.
    have hClaim3 : ∀ (v u₁ u₂ u₃ : Fin n),
        G.neighborFinset v = {u₁, u₂, u₃} →
        u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ → ¬ G.Adj u₁ u₂ → 4 ≤ G.degree u₃ := by
      intro v u₁ u₂ u₃ hN h12 h13 h23 hn12
      have hv1 : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp (by simp [hN])
      have hv2 : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp (by simp [hN])
      have hv3 : G.Adj v u₃ := (G.mem_neighborFinset v u₃).mp (by simp [hN])
      have hvu1 : v ≠ u₁ := G.ne_of_adj hv1
      have hvu2 : v ≠ u₂ := G.ne_of_adj hv2
      have hvu3 : v ≠ u₃ := G.ne_of_adj hv3
      let K : Finset (Fin n) := {v, u₁, u₂}
      have hK_card : K.card = 3 := by
        simp [K, hvu1, hvu2, h12]
      let V' := {x : Fin n // x ∉ K} ⊕ Unit
      have hcard_V' : Fintype.card V' = n - 2 := by
        have hcomp : Fintype.card {x : Fin n // x ∉ K} = n - 3 := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, hK_card, Fintype.card_fin]
        simp only [V', Fintype.card_sum, Fintype.card_unit, hcomp]
        omega
      let adj' : V' → V' → Prop
        | Sum.inl x, Sum.inl y => G.Adj x.val y.val
        | Sum.inr _, Sum.inr _ => False
        | Sum.inl x, Sum.inr _ => G.Adj x.val u₁ ∨ G.Adj x.val u₂
        | Sum.inr _, Sum.inl x => G.Adj x.val u₁ ∨ G.Adj x.val u₂
      let G' : SimpleGraph V' :=
        { Adj := adj'
          symm := ⟨by
            rintro (x | _) (y | _) h
            · exact h.symm
            · exact h
            · exact h
            · exact h⟩
          loopless := ⟨by
            rintro (x | _) h
            · exact G.loopless.irrefl x.val h
            · exact h⟩ }
      have hG'_nc : ¬ G'.Colorable 3 := by
        intro ⟨c⟩
        let f₀ : Fin n → Fin 3 := fun x ↦
          if hx : x ∈ K then c (Sum.inr ()) else c (Sum.inl ⟨x, hx⟩)
        let used : Finset (Fin 3) := {c (Sum.inr ()), f₀ u₃}
        have hused_le : used.card ≤ 2 := Finset.card_le_two
        have hex_col : ∃ col : Fin 3, col ∉ used := by
          by_contra hall
          push Not at hall
          have hsub : Finset.univ ⊆ used := fun x _ ↦ hall x
          have := Finset.card_le_card hsub
          simp at this
          omega
        obtain ⟨col, hcol⟩ := hex_col
        have hcol1 : col ≠ c (Sum.inr ()) := fun h ↦ hcol (by simp [used, h])
        have hcol3 : col ≠ f₀ u₃ := fun h ↦ hcol (by simp [used, h])
        refine hG.1 ⟨⟨fun x ↦ if x = v then col else f₀ x, ?_⟩⟩
        intro x y hxy
        by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ x := (G.ne_of_adj hxy).symm
          simp only [ite_true, ite_eq_right hyv]
          have hyN : y ∈ ({u₁, u₂, u₃} : Finset (Fin n)) :=
            hN ▸ (G.mem_neighborFinset x y).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
          rcases hyN with rfl | rfl | rfl
          · simpa [f₀, K] using hcol1
          · simpa [f₀, K] using hcol1
          · exact hcol3
        · by_cases hyv : y = v
          · subst hyv
            simp only [ite_eq_right hxv, ite_true]
            have hxN : x ∈ ({u₁, u₂, u₃} : Finset (Fin n)) :=
              hN ▸ (G.mem_neighborFinset y x).mpr hxy.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
            rcases hxN with rfl | rfl | rfl
            · simpa [f₀, K] using hcol1.symm
            · simpa [f₀, K] using hcol1.symm
            · exact hcol3.symm
          · simp only [ite_eq_right hxv, ite_eq_right hyv, f₀]
            by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
            · exfalso
              have hx12 : x = u₁ ∨ x = u₂ := by simpa [K, hxv] using hxK
              have hy12 : y = u₁ ∨ y = u₂ := by simpa [K, hyv] using hyK
              rcases hx12 with rfl | rfl <;> rcases hy12 with rfl | rfl
              · exact G.loopless.irrefl _ hxy
              · exact hn12 hxy
              · exact hn12 hxy.symm
              · exact G.loopless.irrefl _ hxy
            · simp only [dite_eq_left hxK, dite_eq_right hyK]
              have hx12 : x = u₁ ∨ x = u₂ := by simpa [K, hxv] using hxK
              exact c.valid (show G'.Adj (Sum.inr ()) (Sum.inl ⟨y, hyK⟩) by
                rcases hx12 with rfl | rfl
                · exact Or.inl hxy.symm
                · exact Or.inr hxy.symm)
            · simp only [dite_eq_right hxK, dite_eq_left hyK]
              have hy12 : y = u₁ ∨ y = u₂ := by simpa [K, hyv] using hyK
              exact c.valid (show G'.Adj (Sum.inl ⟨x, hxK⟩) (Sum.inr ()) by
                rcases hy12 with rfl | rfl
                · exact Or.inl hxy
                · exact Or.inr hxy)
            · simp only [dite_eq_right hxK, dite_eq_right hyK]
              exact c.valid (show G'.Adj (Sum.inl ⟨x, hxK⟩) (Sum.inl ⟨y, hyK⟩) from hxy)
      obtain ⟨UW, W, hW_le, hW_crit⟩ := exists_isFourCritical_subgraph hG'_nc
      have hUW_lt : Fintype.card UW < n := by
        have hle : Fintype.card UW ≤ Fintype.card V' :=
          Fintype.card_subtype_le (fun x : V' ↦ x ∈ UW)
        omega
      let eW := Fintype.equivFin UW
      let Wfin := W.comap eW.symm
      have hW_iso : W ≃g Wfin := ⟨eW, by intro a b; simp [Wfin]⟩
      have hW_ky : 5 * Fintype.card UW ≤ 3 * W.edgeFinset.card + 2 := by
        rw [← ncard_edgeSet_eq_card_edgeFinset]
        exact five_mul_le_of_iso hW_iso
          (by simpa using ih _ hUW_lt Wfin (hW_crit.of_iso hW_iso))
      have hinr : Sum.inr () ∈ UW := by
        by_contra hninr
        have hK_ne : ((K : Set (Fin n))ᶜ) ≠ Set.univ := by
          intro h
          have : v ∈ (K : Set (Fin n))ᶜ := by rw [h]; trivial
          exact this (by simp [K])
        obtain ⟨c⟩ := hG.2.1 (K : Set (Fin n))ᶜ hK_ne
        let toC : UW → ((K : Set (Fin n))ᶜ : Set (Fin n)) := fun ⟨val, hmem⟩ ↦ match val, hmem with
          | Sum.inl y, _ => ⟨y.val, y.property⟩
          | Sum.inr (), hmem => absurd hmem hninr
        refine hW_crit.1 ⟨⟨fun x ↦ c (toC x), ?_⟩⟩
        rintro ⟨a | ⟨⟩, hxm⟩ ⟨b | ⟨⟩, hym⟩ hxy
        · have hGxy : G.Adj a.val b.val := by simpa [G', adj'] using hW_le hxy
          exact c.valid (show (G.induce (K : Set (Fin n))ᶜ).Adj _ _ from hGxy)
        · exact absurd hym hninr
        · exact absurd hxm hninr
        · exact absurd hxm hninr
      let A : Finset (Fin n) := Finset.univ.filter (fun x ↦ ∃ hx : x ∉ K, Sum.inl ⟨x, hx⟩ ∈ UW)
      have hdisj : Disjoint K A := by
        rw [Finset.disjoint_left]
        intro x hxK hxA
        exact (Finset.mem_filter.mp hxA).2.1 hxK
      let UL : Finset UW := Finset.univ.filter (fun x : UW ↦ x.val.isLeft)
      let UR : Finset UW := Finset.univ.filter (fun x : UW ↦ !x.val.isLeft)
      obtain ⟨hU_disj, hU_union⟩ := filter_isLeft_disjoint_and_union UW
      have hUL_card : UL.card = A.card := by
        symm
        refine Finset.card_bij (fun x hx ↦ ⟨Sum.inl ⟨x, (Finset.mem_filter.mp hx).2.1⟩,
            (Finset.mem_filter.mp hx).2.2⟩) ?_ ?_ ?_
        · intro x hx; simp [UL]
        · intro x₁ _ x₂ _ heq
          exact congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val heq))
        · rintro ⟨y | ⟨⟩, hmem⟩ hx
          · exact ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property, hmem⟩, rfl⟩
          · simp [UL] at hx
      have hUR_card : UR.card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨Sum.inr (), hinr⟩, ?_⟩
        ext x
        simp only [UR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rcases hx : x.val with y | ⟨⟩ <;> simp [Subtype.ext_iff, hx]
      have hcard_UW : Fintype.card UW = A.card + 1 := by
        have hsum : Fintype.card UW = UL.card + UR.card := by
          rw [← Finset.card_union_of_disjoint hU_disj, hU_union, Finset.card_univ]
        omega
      let R : Finset (Fin n) := K ∪ A
      have hR_card : R.card = A.card + 3 := by
        rw [Finset.card_union_of_disjoint hdisj, hK_card]; omega
      -- Bound `W.edgeFinset.card + 2 ≤ (G.induce R).edgeFinset.card`.
      have hE_W_le : W.edgeFinset.card + 2 ≤ (G.induce (R : Set (Fin n))).edgeFinset.card := by
        have hW_edges : W.edgeFinset.card =
            (W.induce (UL : Set UW)).edgeFinset.card +
            (W.induce (UR : Set UW)).edgeFinset.card +
            ((UR ×ˢ UL).filter (fun p ↦ W.Adj p.1 p.2)).card := by
          have h := card_edgeFinset_induce_union W hU_disj
          rw [hU_union, card_edgeFinset_induce_univ] at h
          exact h
        have hUR_edges : (W.induce (UR : Set UW)).edgeFinset.card = 0 := by
          have h := card_edgeFinset_le_choose_two (W.induce (UR : Set UW))
          have hcardUR : Fintype.card (UR : Set UW) = UR.card := by simp
          rw [hcardUR, hUR_card] at h; omega
        have hR_edges : (G.induce (R : Set (Fin n))).edgeFinset.card =
            (G.induce (K : Set (Fin n))).edgeFinset.card +
            (G.induce (A : Set (Fin n))).edgeFinset.card +
            ((A ×ˢ K).filter (fun p ↦ G.Adj p.1 p.2)).card :=
          card_edgeFinset_induce_union G hdisj
        have hK_edges : 2 ≤ (G.induce (K : Set (Fin n))).edgeFinset.card := by
          have hv1K : v ∈ K := by simp [K]
          have hu1K : u₁ ∈ K := by simp [K]
          have hu2K : u₂ ∈ K := by simp [K]
          let e1 : Sym2 K := s(⟨v, hv1K⟩, ⟨u₁, hu1K⟩)
          let e2 : Sym2 K := s(⟨v, hv1K⟩, ⟨u₂, hu2K⟩)
          have hne : e1 ≠ e2 := by
            intro h
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h12 (congrArg Subtype.val h2)
            · exact hvu2 (congrArg Subtype.val h1)
          have hsub : ({e1, e2} : Finset (Sym2 K)) ⊆ (G.induce (K : Set (Fin n))).edgeFinset := by
            intro e he
            rcases Finset.mem_insert.mp he with rfl | he'
            · simpa [e1, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hv1
            · rw [Finset.mem_singleton.mp he']
              simpa [e2, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hv2
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hne] at this
          exact this
        have hAA_le : (W.induce (UL : Set UW)).edgeFinset.card ≤
            (G.induce (A : Set (Fin n))).edgeFinset.card := by
          let toA : UL → A := fun ⟨⟨val, hmem⟩, hL⟩ ↦ match val, hmem, hL with
            | Sum.inl y, hmem, _ => ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property,
              hmem⟩⟩
            | Sum.inr _, _, hL => by simp [UL] at hL
          have htoA_inj : Function.Injective toA := by
            rintro ⟨⟨a | _, hxm⟩, hxL⟩ ⟨⟨b | _, hym⟩, hyL⟩ heq
            · simp only [toA, Subtype.mk.injEq] at heq
              exact Subtype.ext (Subtype.ext (congrArg Sum.inl (Subtype.ext heq)))
            · simp [UL] at hyL
            · simp [UL] at hxL
            · simp [UL] at hxL
          refine Finset.card_le_card_of_injOn (Sym2.map toA) ?_ ?_
          · intro e he
            induction e using Sym2.ind with
            | _ x y =>
              rcases x with ⟨⟨a | _, hxm⟩, hxL⟩
              · rcases y with ⟨⟨b | _, hym⟩, hyL⟩
                · simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
                    SimpleGraph.induce_adj] at he ⊢
                  simpa [toA, G', adj'] using hW_le he
                · simp [UL] at hyL
              · simp [UL] at hxL
          · intro e₁ _ e₂ _ h; exact Sym2.map.injective htoA_inj h
        have hcross_le : ((UR ×ˢ UL).filter (fun p ↦ W.Adj p.1 p.2)).card ≤
            ((A ×ˢ K).filter (fun p ↦ G.Adj p.1 p.2)).card := by
          let pick : UW × UW → Fin n × Fin n := fun p ↦ match p.2.val with
            | Sum.inl y => if G.Adj y.val u₁ then (y.val, u₁) else (y.val, u₂)
            | Sum.inr _ => (v, v)
          refine Finset.card_le_card_of_injOn pick ?_ ?_
          · intro p hp
            obtain ⟨hpprod, hadjW⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpprod
            rcases h1 : p.1.val with _ | ⟨⟩
            · simp [UR, h1] at hp1
            · rcases h2 : p.2.val with y | _
              · have hadjG' : G.Adj y.val u₁ ∨ G.Adj y.val u₂ := by
                  have := hW_le hadjW; simpa [G', adj', h1, h2] using this
                have hyA : y.val ∈ A :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property, h2 ▸ p.2.property⟩
                simp only [pick, h2]
                by_cases h1a : G.Adj y.val u₁
                · simp only [ite_eq_left h1a, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
                  exact ⟨⟨hyA, by simp [K]⟩, h1a⟩
                · simp only [ite_eq_right h1a, Finset.mem_coe, Finset.mem_filter,
                    Finset.mem_product]
                  exact ⟨⟨hyA, by simp [K]⟩, hadjG'.resolve_left h1a⟩
              · simp [UL, h2] at hp2
          · intro p₁ hp₁ p₂ hp₂ heq
            obtain ⟨h11, h12⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
            obtain ⟨h21, h22⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
            rcases h1a : p₁.1.val with _ | ⟨⟩
            · simp [UR, h1a] at h11
            · rcases h2a : p₂.1.val with _ | ⟨⟩
              · simp [UR, h2a] at h21
              · rcases h1b : p₁.2.val with y₁ | _
                · rcases h2b : p₂.2.val with y₂ | _
                  · have hy_eq : y₁.val = y₂.val := by
                      have := congrArg Prod.fst heq
                      simp only [pick, h1b, h2b] at this
                      split_ifs at this <;> exact this
                    ext
                    · rw [h1a, h2a]
                    · rw [h1b, h2b]; congr 1; exact Subtype.ext hy_eq
                  · simp [UL, h2b] at h22
                · simp [UL, h1b] at h12
        omega
      have hR_univ : R = Finset.univ := by
        by_contra hne_u
        have hR4 : 4 ≤ R.card := by have := hW_crit.four_le_card; omega
        have h2 := hClaim2 R hR4 hne_u
        omega
      have hu3A : u₃ ∈ A := by
        have hu3R : u₃ ∈ R := by rw [hR_univ]; exact Finset.mem_univ _
        have hu3K : u₃ ∉ K := by simp [K, hvu3.symm, h13.symm, h23.symm]
        exact (Finset.mem_union.mp hu3R).resolve_left hu3K
      obtain ⟨_, hu3K, hu3UW⟩ := Finset.mem_filter.mp hu3A
      let w₃ : UW := ⟨Sum.inl ⟨u₃, hu3K⟩, hu3UW⟩
      have hw3_deg : 3 ≤ W.degree w₃ := hW_crit.three_le_degree w₃
      let mapNbr : UW → Fin n := fun z ↦ match z.val with
        | Sum.inl y => y.val
        | Sum.inr _ => if G.Adj u₃ u₁ then u₁ else u₂
      have hinj_nbr : (W.neighborFinset w₃).card ≤ ((G.neighborFinset u₃).erase v).card := by
        refine Finset.card_le_card_of_injOn mapNbr ?_ ?_
        · intro z hz
          have hadj : W.Adj w₃ z := (W.mem_neighborFinset w₃ z).mp hz
          have hadj' : G'.Adj w₃.val z.val := hW_le hadj
          rcases hz1 : z.val with y | ⟨⟩
          · have hGy : G.Adj u₃ y.val := by simpa [w₃, G', adj', hz1] using hadj'
            have hyv : y.val ≠ v := fun h ↦ y.property (by simp [K, h])
            simp only [mapNbr, hz1, Finset.mem_coe, Finset.mem_erase,
              SimpleGraph.mem_neighborFinset]
            exact ⟨hyv, hGy⟩
          · have hG12 : G.Adj u₃ u₁ ∨ G.Adj u₃ u₂ := by
              simpa [w₃, G', adj', hz1] using hadj'
            simp only [mapNbr, hz1, Finset.mem_coe, Finset.mem_erase,
              SimpleGraph.mem_neighborFinset]
            by_cases h1 : G.Adj u₃ u₁
            · simp only [ite_eq_left h1]; exact ⟨hvu1.symm, h1⟩
            · simp only [ite_eq_right h1]; exact ⟨hvu2.symm, hG12.resolve_left h1⟩
        · intro z₁ _ z₂ _ heq
          rcases h1 : z₁.val with y₁ | ⟨⟩ <;> rcases h2 : z₂.val with y₂ | ⟨⟩
          · simp only [mapNbr, h1, h2] at heq
            ext; rw [h1, h2]; congr 1; exact Subtype.ext heq
          · simp only [mapNbr, h1, h2] at heq
            exact (y₁.property (by split_ifs at heq <;> simp [K, heq])).elim
          · simp only [mapNbr, h1, h2] at heq
            exact (y₂.property (by split_ifs at heq <;> simp [K, ← heq])).elim
          · ext; rw [h1, h2]
      have hv_nbr : v ∈ G.neighborFinset u₃ := (G.mem_neighborFinset u₃ v).mpr hv3.symm
      rw [W.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hv_nbr,
        G.card_neighborFinset_eq_degree] at hinj_nbr
      omega
    exact hlt (ky_double_count hG h5 hClaim1 hClaim3)

/-- **Kostochka--Yancey Theorem** (2014): every finite `4`-critical simple graph $G$ satisfies
$5 |V(G)| \le 3 |E(G)| + 2$. -/
theorem IsFourCritical.five_mul_card_le_three_mul_ncard_edgeSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsFourCritical) : 5 * Nat.card V ≤ 3 * G.edgeSet.ncard + 2 := by
  obtain ⟨_⟩ := nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Gfin : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have hiso : G ≃g Gfin := ⟨e, by intro a b; simp [Gfin]⟩
  exact five_mul_le_of_iso hiso (by simpa using ky_fin _ Gfin (hG.of_iso hiso))

end KostochkaYancey

end SimpleGraph
