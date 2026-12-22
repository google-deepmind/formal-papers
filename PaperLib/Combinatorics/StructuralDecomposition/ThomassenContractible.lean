module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap

/-!
# Contractible Edges, Cyclic Separation, and Cycle-Edge Minor Obstructions

Provides the three pure graph-theoretic ingredients for the combinatorial Wagner planarity
induction on finite `3`-connected Wagner-planar graphs:

1. **Contractible Edge Lemma (`SimpleGraph.exists_contractEdge_isVertexConnected_three`)**:
   every finite `3`-connected graph on at least `5` vertices admits an edge `G.Adj x y` whose
   contraction `G.contractEdge s(x, y)` remains `3`-connected (Tutte / Thomassen).
2. **Cyclic Separation Lemma (`SimpleGraph.cyclic_separate_or_obstruction`)**:
   two subsets `A, B ⊆ Fin m` of cardinality at least `2` either share `3` elements, alternate
   along the cyclic order of `Fin m`, or can be separated into complementary closed cyclic arcs
   with both endpoints in `A`.
3. **Cycle-plus-Edge Minor Obstructions (`SimpleGraph.isMinor_completeGraph_fin5_of_cycle_common`,
   `SimpleGraph.isMinor_completeBipartiteGraph_fin3_of_cycle_alt`)**:
   three common neighbors of an adjacent pair `(x, y)` on a vertex-disjoint cycle produce a $K_5$
   minor, while an alternating quadruple produces a $K_{3,3}$ minor.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Contractible Edge Lemma for `3`-Connected Graphs -/

section ContractibleEdge

variable {V : Type*}

/-- Along any walk in `G` starting inside a set `C` and ending outside `C`, there is a first edge
crossing from `C` to `Cᶜ`. -/
private lemma exists_adj_of_walk_mem_notMem {G : SimpleGraph V} {C : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ C) (hb : b ∉ C) :
    ∃ u ∈ C, ∃ v ∉ C, G.Adj u v ∧ v ∈ p.support := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w huv q ih =>
    by_cases hv : v ∈ C
    · obtain ⟨x, hx, y, hy, hxy, hmem⟩ := ih hv hb
      exact ⟨x, hx, y, hy, hxy, List.mem_cons_of_mem u hmem⟩
    · exact ⟨u, ha, v, hv, huv, List.mem_cons_of_mem u (Walk.start_mem_support q)⟩

/-- In a `3`-connected finite graph `G`, if `C` is a nonempty subset disjoint from `{a, b, c}`
such that every edge leaving `C` enters `{a, b, c}`, and `c ∉ {a, b}`, then `c` has a neighbor
in `C`. -/
private lemma exists_adj_of_three_cut_component [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {a b c : V} {C : Finset V}
    (hCne : C.Nonempty) (hdisj : ∀ v ∈ C, v ≠ a ∧ v ≠ b ∧ v ≠ c)
    (hclosed : ∀ u ∈ C, ∀ w : V, G.Adj u w → w ∈ C ∨ w = a ∨ w = b ∨ w = c)
    (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ w ∈ C, G.Adj c w := by
  let _ := Fintype.ofFinite V
  obtain ⟨v₀, hv₀⟩ := hCne
  have hconn := ((isVertexConnected_three_iff_pair G).mp h3).2 a b
  have hv₀_mem : v₀ ∈ ({a, b}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(hdisj v₀ hv₀).1, (hdisj v₀ hv₀).2.1⟩
  have hc_mem : c ∈ ({a, b}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hca, hcb⟩
  obtain ⟨p⟩ := hconn.preconnected ⟨v₀, hv₀_mem⟩ ⟨c, hc_mem⟩
  let f := (Embedding.induce (G := G) ({a, b}ᶜ : Set V)).toHom
  have hc_notC : f ⟨c, hc_mem⟩ ∉ (C : Set V) := fun h ↦ (hdisj c h).2.2 rfl
  obtain ⟨u, hu, v, hv, huv, hsupp⟩ := exists_adj_of_walk_mem_notMem (p.map f) hv₀ hc_notC
  have hv_mem : v ∈ ({a, b}ᶜ : Set V) := by
    rw [Walk.support_map] at hsupp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hsupp
    exact x.property
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv_mem
  rcases hclosed u hu v huv with hC | rfl | rfl | rfl
  · exact (hv hC).elim
  · exact (hv_mem.1 rfl).elim
  · exact (hv_mem.2 rfl).elim
  · exact ⟨u, hu, huv.symm⟩

/-- Surjective homomorphisms preserve connectedness of graphs. -/
private lemma connected_of_surjective_hom {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hsurj : Function.Surjective f)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v))
    (hG : G.Connected) : H.Connected := by
  rw [connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨f hG.nonempty.some⟩⟩
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  obtain ⟨p⟩ := hG.preconnected a b
  induction p with
  | nil => exact .refl _
  | @cons u v _ huv _ ih =>
    rcases hadj huv with heq | h'
    · rwa [heq]
    · exact h'.reachable.trans ih

/-- If contracting `G.Adj x y` destroys `3`-connectivity in a `3`-connected graph on at least `5`
vertices, then there exists `z ∉ {x, y}` such that `G - {x, y, z}` is disconnected. -/
private lemma exists_third_cut_of_not_contractEdge_three [Fintype V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Fintype.card V) {x y : V} (hxy : G.Adj x y)
    (hnot : ¬ (G.contractEdge s(x, y)).IsVertexConnected 3) :
    ∃ z : V, z ≠ x ∧ z ≠ y ∧ ¬ (G.induce ({x, y, z}ᶜ : Set V)).Connected := by
  classical
  let Q := Quotient (edgeSetoid s(x, y))
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcardQ : Fintype.card Q + 1 = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hxy.natCard_quotient_edgeSetoid_add_one
  have h4Q : 4 ≤ Fintype.card Q := by omega
  rw [isVertexConnected_three_iff_pair] at hnot
  push Not at hnot
  obtain ⟨c₁, c₂, hdisc⟩ := hnot h4Q
  set c_xy : Q := contractProj s(x, y) x
  have hproj_y : contractProj s(x, y) y = c_xy :=
    contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hproj_eq_cxy : ∀ v : V, contractProj s(x, y) v = c_xy ↔ v = x ∨ v = y := fun v ↦ by
    rw [contractProj_eq_iff, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact Or.inl h
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  -- At least one of c₁, c₂ must equal c_xy
  have hmem_cxy : c₁ = c_xy ∨ c₂ = c_xy := by
    by_contra hne
    push Not at hne
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c₂
    have hu_not : u ≠ x ∧ u ≠ y := by
      have h := (hproj_eq_cxy u).not.mp hne.1; tauto
    have hv_not : v ≠ x ∧ v ≠ y := by
      have h := (hproj_eq_cxy v).not.mp hne.2; tauto
    have hGuv : (G.induce ({u, v}ᶜ : Set V)).Connected :=
      ((isVertexConnected_three_iff_pair G).mp h3).2 u v
    have hmap_mem : ∀ w : ({u, v}ᶜ : Set V),
        contractProj s(x, y) w.val ∈
          ({contractProj s(x, y) u, contractProj s(x, y) v}ᶜ : Set Q) := by
      intro ⟨w, hw⟩
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw ⊢
      constructor
      · intro h
        rcases contractProj_eq_iff.mp h with h1 | hpair
        · exact hw.1 h1
        · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hu_not.2 h2
          · exact hu_not.1 h2
      · intro h
        rcases contractProj_eq_iff.mp h with h1 | hpair
        · exact hw.2 h1
        · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hv_not.2 h2
          · exact hv_not.1 h2
    let f : ({u, v}ᶜ : Set V) → ({contractProj s(x, y) u, contractProj s(x, y) v}ᶜ : Set Q) :=
      fun w ↦ ⟨contractProj s(x, y) w.val, hmap_mem w⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨q, hq⟩
      obtain ⟨w, rfl⟩ := Quotient.exists_rep q
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
      have hw : w ∈ ({u, v}ᶜ : Set V) := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ hq.1 (congrArg _ h), fun h ↦ hq.2 (congrArg _ h)⟩
      exact ⟨⟨w, hw⟩, rfl⟩
    have hadj : ∀ ⦃a b : ({u, v}ᶜ : Set V)⦄, (G.induce ({u, v}ᶜ : Set V)).Adj a b →
        f a = f b ∨ ((G.contractEdge s(x, y)).induce
          ({contractProj s(x, y) u, contractProj s(x, y) v}ᶜ : Set Q)).Adj (f a) (f b) := by
      intro a b hab
      by_cases heq : contractProj s(x, y) a.val = contractProj s(x, y) b.val
      · exact Or.inl (Subtype.ext heq)
      · exact Or.inr (contractEdge_adj_iff.mpr ⟨heq, a.val, b.val, hab, rfl, rfl⟩)
    exact hdisc (connected_of_surjective_hom f hsurj hadj hGuv)
  -- Extract the second vertex c' ≠ c_xy
  have hex_other : ∃ c' : Q, c' ≠ c_xy ∧
      ¬ ((G.contractEdge s(x, y)).induce ({c_xy, c'}ᶜ : Set Q)).Connected := by
    have hnot_eq :
        ¬ ((G.contractEdge s(x, y)).induce ({c_xy, c_xy}ᶜ : Set Q)).Connected → False := by
      intro hdisc0
      have hGxy : (G.induce ({x, y}ᶜ : Set V)).Connected :=
        ((isVertexConnected_three_iff_pair G).mp h3).2 x y
      let f : ({x, y}ᶜ : Set V) → ({c_xy, c_xy}ᶜ : Set Q) := fun w ↦
        ⟨contractProj s(x, y) w.val, by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, or_self]
          rw [hproj_eq_cxy]
          have hw := w.property
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
          tauto⟩
      have hsurj : Function.Surjective f := by
        rintro ⟨q, hq⟩
        obtain ⟨w, rfl⟩ := Quotient.exists_rep q
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hq
        have hw : w ∈ ({x, y}ᶜ : Set V) := by
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          have := (hproj_eq_cxy w).not.mp hq; tauto
        exact ⟨⟨w, hw⟩, rfl⟩
      have hadj : ∀ ⦃a b : ({x, y}ᶜ : Set V)⦄, (G.induce ({x, y}ᶜ : Set V)).Adj a b →
          f a = f b ∨
            ((G.contractEdge s(x, y)).induce ({c_xy, c_xy}ᶜ : Set Q)).Adj (f a) (f b) := by
        intro a b hab
        by_cases heq : contractProj s(x, y) a.val = contractProj s(x, y) b.val
        · exact Or.inl (Subtype.ext heq)
        · exact Or.inr (contractEdge_adj_iff.mpr ⟨heq, a.val, b.val, hab, rfl, rfl⟩)
      exact hdisc0 (connected_of_surjective_hom f hsurj hadj hGxy)
    rcases hmem_cxy with rfl | rfl
    · by_cases h2 : c₂ = c_xy
      · subst h2; exact (hnot_eq hdisc).elim
      · exact ⟨c₂, h2, hdisc⟩
    · by_cases h1 : c₁ = c_xy
      · subst h1; exact (hnot_eq hdisc).elim
      · exact ⟨c₁, h1, by rwa [Set.pair_comm]⟩
  obtain ⟨c', hc'_ne, hdisc'⟩ := hex_other
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c'
  have hz_ne : z ≠ x ∧ z ≠ y := by
    have h := (hproj_eq_cxy z).not.mp hc'_ne; tauto
  refine ⟨z, hz_ne.1, hz_ne.2, fun hconn_xyz ↦ hdisc' ?_⟩
  let f : ({x, y, z}ᶜ : Set V) → ({c_xy, contractProj s(x, y) z}ᶜ : Set Q) := fun w ↦
    ⟨contractProj s(x, y) w.val, by
      have hw := w.property
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw ⊢
      refine ⟨by rw [hproj_eq_cxy]; tauto, fun h ↦ ?_⟩
      rcases contractProj_eq_iff.mp h with h1 | hpair
      · exact hw.2.2 h1
      · rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hz_ne.2 h2
        · exact hz_ne.1 h2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
    have hw_xy : w ≠ x ∧ w ≠ y := by
      have := (hproj_eq_cxy w).not.mp hq.1; tauto
    have hw : w ∈ ({x, y, z}ᶜ : Set V) := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hw_xy.1, hw_xy.2, fun h ↦ hq.2 (congrArg _ h)⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  have hadj : ∀ ⦃a b : ({x, y, z}ᶜ : Set V)⦄, (G.induce ({x, y, z}ᶜ : Set V)).Adj a b →
      f a = f b ∨
        ((G.contractEdge s(x, y)).induce
          ({c_xy, contractProj s(x, y) z}ᶜ : Set Q)).Adj (f a) (f b) := by
    intro a b hab
    by_cases heq : contractProj s(x, y) a.val = contractProj s(x, y) b.val
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr (contractEdge_adj_iff.mpr ⟨heq, a.val, b.val, hab, rfl, rfl⟩)
  exact connected_of_surjective_hom f hsurj hadj hconn_xyz

/-- **Contractible Edge Lemma** (Tutte / Thomassen): every finite `3`-vertex-connected simple
graph on at least `5` vertices contains an edge `G.Adj x y` whose contraction
`G.contractEdge s(x, y)` is still `3`-vertex-connected. -/
theorem exists_contractEdge_isVertexConnected_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Nat.card V) :
    ∃ x y : V, G.Adj x y ∧ (G.contractEdge s(x, y)).IsVertexConnected 3 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have h5f : 5 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
  by_contra hno
  push Not at hno
  -- Predicate for a 3-cut (x, y, z) with G.Adj x y and a proper component C of G - {x, y, z}
  let IsSepComp (x y z : V) (C : Finset V) : Prop :=
    G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧ C.Nonempty ∧
      (∀ v ∈ C, v ≠ x ∧ v ≠ y ∧ v ≠ z) ∧
      (G.induce (C : Set V)).Connected ∧
      (∀ u ∈ C, ∀ w : V, G.Adj u w → w ∈ C ∨ w = x ∨ w = y ∨ w = z) ∧
      (∃ v : V, v ∉ C ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z)
  -- Helper: from a disconnected G - {a, b, c} (with G.Adj a b, c ∉ {a, b}), extract a component
  -- containing a given vertex d₀ ∉ {a, b, c} that avoids a given non-reachable vertex p₀
  have mkComp : ∀ {a b c d₀ p₀ : V},
      G.Adj a b → c ≠ a → c ≠ b →
      ∀ (hd₀ : d₀ ∈ ({a, b, c}ᶜ : Set V)) (hp₀ : p₀ ∈ ({a, b, c}ᶜ : Set V)),
      ¬ (G.induce ({a, b, c}ᶜ : Set V)).Reachable ⟨d₀, hd₀⟩ ⟨p₀, hp₀⟩ →
      ∃ C : Finset V, IsSepComp a b c C ∧
        (∀ v : V, v ∈ C ↔
          ∃ hv : v ∈ ({a, b, c}ᶜ : Set V),
            (G.induce ({a, b, c}ᶜ : Set V)).Reachable ⟨d₀, hd₀⟩ ⟨v, hv⟩) := by
    intro a b c d₀ p₀ hab hca hcb hd₀ hp₀ hnreach
    let H := G.induce ({a, b, c}ᶜ : Set V)
    let C : Finset V := Finset.univ.filter fun v ↦
      ∃ hv : v ∈ ({a, b, c}ᶜ : Set V), H.Reachable ⟨d₀, hd₀⟩ ⟨v, hv⟩
    have hmemC : ∀ v : V, v ∈ C ↔
        ∃ hv : v ∈ ({a, b, c}ᶜ : Set V), H.Reachable ⟨d₀, hd₀⟩ ⟨v, hv⟩ := by
      intro v; simp [C]
    have hd₀_C : d₀ ∈ C := (hmemC d₀).mpr ⟨hd₀, .refl _⟩
    have hdisj : ∀ v ∈ C, v ≠ a ∧ v ≠ b ∧ v ≠ c := by
      intro v hv
      obtain ⟨hvc, _⟩ := (hmemC v).mp hv
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hvc
      exact ⟨hvc.1, hvc.2.1, hvc.2.2⟩
    have hclosed : ∀ u ∈ C, ∀ w : V, G.Adj u w → w ∈ C ∨ w = a ∨ w = b ∨ w = c := by
      intro u hu w huw
      by_cases hwa : w = a
      · exact Or.inr (Or.inl hwa)
      · by_cases hwb : w = b
        · exact Or.inr (Or.inr (Or.inl hwb))
        · by_cases hwc : w = c
          · exact Or.inr (Or.inr (Or.inr hwc))
          · left
            obtain ⟨huc, hru⟩ := (hmemC u).mp hu
            have hwc' : w ∈ ({a, b, c}ᶜ : Set V) := by
              simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨hwa, hwb, hwc⟩
            exact (hmemC w).mpr
              ⟨hwc', hru.trans (Adj.reachable (show H.Adj ⟨u, huc⟩ ⟨w, hwc'⟩ from huw))⟩
    have hconnC : (G.induce (C : Set V)).Connected := by
      rw [connected_iff]
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨d₀, hd₀_C⟩⟩⟩
      have hreach_d0 : ∀ x : (C : Set V),
          (G.induce (C : Set V)).Reachable ⟨d₀, hd₀_C⟩ x := by
        intro ⟨x, hx⟩
        obtain ⟨hxc, hrx⟩ := (hmemC x).mp hx
        obtain ⟨p⟩ := hrx
        have hl : ∀ {s t : ({a, b, c}ᶜ : Set V)} (q : H.Walk s t) (hs : s.val ∈ C),
            (G.induce (C : Set V)).Reachable ⟨s.val, hs⟩ ⟨t.val, by
              obtain ⟨_, hrs⟩ := (hmemC s.val).mp hs
              exact (hmemC t.val).mpr ⟨t.property, hrs.trans ⟨q⟩⟩⟩ := by
          intro s t q hs
          induction q with
          | nil => exact .refl _
          | @cons s₁ s₂ s₃ h12 q' ih =>
            have hs₂ : s₂.val ∈ C := by
              obtain ⟨_, hr1⟩ := (hmemC s₁.val).mp hs
              exact (hmemC s₂.val).mpr ⟨s₂.property, hr1.trans (Adj.reachable h12)⟩
            have hadjC : (G.induce (C : Set V)).Adj ⟨s₁.val, hs⟩ ⟨s₂.val, hs₂⟩ := h12
            exact (Adj.reachable hadjC).trans (ih hs₂)
        exact hl p hd₀_C
      exact (hreach_d0 ⟨u, hu⟩).symm.trans (hreach_d0 ⟨v, hv⟩)
    have hp₀_notC : p₀ ∉ C := fun h ↦ by
      obtain ⟨_, hr⟩ := (hmemC p₀).mp h
      exact hnreach hr
    have hp₀_ne : p₀ ≠ a ∧ p₀ ≠ b ∧ p₀ ≠ c := by
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp₀
      exact ⟨hp₀.1, hp₀.2.1, hp₀.2.2⟩
    exact ⟨C, ⟨hab, hca, hcb, ⟨d₀, hd₀_C⟩, hdisj, hconnC, hclosed,
      ⟨p₀, hp₀_notC, hp₀_ne.1, hp₀_ne.2.1, hp₀_ne.2.2⟩⟩, hmemC⟩
  -- Show there exists at least one IsSepComp tuple
  have hex : ∃ k : ℕ, ∃ x y z : V, ∃ C : Finset V, IsSepComp x y z C ∧ C.card = k := by
    have h2 : G.IsVertexConnected 2 := h3.anti (by norm_num)
    have hv₀ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let x₀ : V := Classical.arbitrary V
    have hdeg := h2.two_le_degree_of_two x₀
    have hpos : 0 < (G.neighborFinset x₀).card := by
      rw [G.card_neighborFinset_eq_degree]; omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
    have hx₀y₀ : G.Adj x₀ y₀ := (G.mem_neighborFinset x₀ y₀).mp hy₀
    obtain ⟨z₀, hz₀x, hz₀y, hdisc⟩ :=
      exists_third_cut_of_not_contractEdge_three h3 h5f hx₀y₀ (hno x₀ y₀ hx₀y₀)
    have hne_compl : Nonempty (({x₀, y₀, z₀}ᶜ : Set V)) := by
      have hlt : ({x₀, y₀, z₀} : Finset V).card < (Finset.univ : Finset V).card := by
        have hle : ({x₀, y₀, z₀} : Finset V).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        rw [Finset.card_univ]; omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact ⟨⟨v, by simp [hv.1, hv.2.1, hv.2.2]⟩⟩
    rw [connected_iff] at hdisc
    have hnot_pre : ¬ (G.induce ({x₀, y₀, z₀}ᶜ : Set V)).Preconnected :=
      fun hp ↦ hdisc ⟨hp, hne_compl⟩
    unfold Preconnected at hnot_pre
    push Not at hnot_pre
    obtain ⟨⟨d₀, hd₀⟩, ⟨p₀, hp₀⟩, hnreach⟩ := hnot_pre
    obtain ⟨C, hC, _⟩ := mkComp hx₀y₀ hz₀x hz₀y hd₀ hp₀ hnreach
    exact ⟨C.card, x₀, y₀, z₀, C, hC, rfl⟩
  -- Pick a minimum-cardinality component (x, y, z, C)
  let kmin := Nat.find hex
  obtain ⟨x, y, z, C, hC, hcardC⟩ := Nat.find_spec hex
  rcases hC with ⟨hxy, hzx, hzy, hCne, hCdisj, _, hCclosed, _⟩
  -- Step 1: z has a neighbor w ∈ C
  obtain ⟨w, hwC, hzw⟩ := exists_adj_of_three_cut_component h3 hCne hCdisj hCclosed hzx hzy
  have hw_ne : w ≠ x ∧ w ≠ y ∧ w ≠ z := hCdisj w hwC
  -- Step 2: edge z-w has a third cut vertex u ∉ {z, w}
  obtain ⟨u, huz, huw, hdisc_u⟩ :=
    exists_third_cut_of_not_contractEdge_three h3 h5f hzw (hno z w hzw)
  -- Step 3: pick p ∈ {x, y} \ {u}
  have hex_p : ∃ p : V, (p = x ∨ p = y) ∧ p ≠ u := by
    by_cases hxu : x = u
    · exact ⟨y, Or.inr rfl, fun hyu ↦ hxy.ne (hxu.trans hyu.symm)⟩
    · exact ⟨x, Or.inl rfl, hxu⟩
  obtain ⟨p, hp_xy, hpu⟩ := hex_p
  have hp_mem : p ∈ ({z, w, u}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    rcases hp_xy with rfl | rfl
    · exact ⟨hzx.symm, hw_ne.1.symm, hpu⟩
    · exact ⟨hzy.symm, hw_ne.2.1.symm, hpu⟩
  -- Step 4: find d₀ ∈ {z, w, u}ᶜ not reachable from p in G - {z, w, u}
  have hex_d0 : ∃ d₀ : ({z, w, u}ᶜ : Set V),
      ¬ (G.induce ({z, w, u}ᶜ : Set V)).Reachable d₀ ⟨p, hp_mem⟩ := by
    by_contra hall
    push Not at hall
    exact hdisc_u ((connected_iff _).mpr
      ⟨fun a b ↦ (hall a).trans (hall b).symm, ⟨⟨p, hp_mem⟩⟩⟩)
  obtain ⟨⟨d₀, hd₀⟩, hnreach⟩ := hex_d0
  -- Step 5: take component D of d₀ in G - {z, w, u}
  obtain ⟨D, hD, hmemD⟩ := mkComp hzw huz huw hd₀ hp_mem hnreach
  rcases hD with ⟨_, _, _, hDne, hDdisj, hDconn, hDclosed, _⟩
  -- Both x and y are outside D
  have hx_notD : x ∉ D := fun hxD ↦ by
    obtain ⟨hxm, hrx⟩ := (hmemD x).mp hxD
    rcases hp_xy with hpx | hpy
    · exact hnreach (by convert hrx using 1; exact Subtype.ext hpx)
    · have hadj : (G.induce ({z, w, u}ᶜ : Set V)).Adj ⟨x, hxm⟩ ⟨p, hp_mem⟩ := hpy ▸ hxy
      exact hnreach (hrx.trans hadj.reachable)
  have hy_notD : y ∉ D := fun hyD ↦ by
    obtain ⟨hym, hry⟩ := (hmemD y).mp hyD
    rcases hp_xy with hpx | hpy
    · have hadj : (G.induce ({z, w, u}ᶜ : Set V)).Adj ⟨y, hym⟩ ⟨p, hp_mem⟩ :=
        hpx ▸ hxy.symm
      exact hnreach (hry.trans hadj.reachable)
    · exact hnreach (by convert hry using 1; exact Subtype.ext hpy)
  have hz_notD : z ∉ D := fun hzD ↦ (hDdisj z hzD).1 rfl
  have hw_notD : w ∉ D := fun hwD ↦ (hDdisj w hwD).2.1 rfl
  -- Step 6: w has a neighbor d ∈ D
  have hDdisj' : ∀ v ∈ D, v ≠ z ∧ v ≠ u ∧ v ≠ w := fun v hv ↦
    ⟨(hDdisj v hv).1, (hDdisj v hv).2.2, (hDdisj v hv).2.1⟩
  have hDclosed' : ∀ a ∈ D, ∀ b : V, G.Adj a b → b ∈ D ∨ b = z ∨ b = u ∨ b = w := by
    intro a ha b hab
    rcases hDclosed a ha b hab with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  obtain ⟨d, hdD, hwd⟩ :=
    exists_adj_of_three_cut_component h3 hDne hDdisj' hDclosed' hzw.ne' huw.symm
  -- Step 7: D ⊆ C
  have hdC : d ∈ C := by
    rcases hCclosed w hwC d hwd with h | rfl | rfl | rfl
    · exact h
    · exact (hx_notD hdD).elim
    · exact (hy_notD hdD).elim
    · exact (hz_notD hdD).elim
  have hDsubC : D ⊆ C := by
    intro v hvD
    obtain ⟨q⟩ := hDconn.preconnected ⟨d, hdD⟩ ⟨v, hvD⟩
    have hl : ∀ {a b : (D : Set V)} (r : (G.induce (D : Set V)).Walk a b),
        a.val ∈ C → b.val ∈ C := by
      intro a b r haC
      induction r with
      | nil => exact haC
      | @cons a₁ a₂ a₃ h12 _ ih =>
        have ha₂C : a₂.val ∈ C := by
          rcases hCclosed a₁.val haC a₂.val h12 with h | heq | heq | heq
          · exact h
          · exact (hx_notD (heq ▸ a₂.property)).elim
          · exact (hy_notD (heq ▸ a₂.property)).elim
          · exact (hz_notD (heq ▸ a₂.property)).elim
        exact ih ha₂C
    exact hl q hdC
  -- Step 8: w ∈ C \ D gives D.card < C.card, contradicting minimality
  have hDltC : D.card < C.card := Finset.card_lt_card ⟨hDsubC, fun hsub ↦ hw_notD (hsub hwC)⟩
  have hp_ne : p ≠ z ∧ p ≠ w ∧ p ≠ u := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp_mem
    exact ⟨hp_mem.1, hp_mem.2.1, hp_mem.2.2⟩
  have hDcomp : IsSepComp z w u D :=
    ⟨hzw, huz, huw, hDne, hDdisj, hDconn, hDclosed,
      ⟨p, fun hpD ↦ hnreach ((hmemD p).mp hpD).2, hp_ne.1, hp_ne.2.1, hp_ne.2.2⟩⟩
  have hmin : kmin ≤ D.card := Nat.find_min' hex ⟨z, w, u, D, hDcomp, rfl⟩
  omega

end ContractibleEdge

/-! ### 2. Cyclic Separation Lemma on `Fin m` -/

section CyclicSeparation

/-- Forward cyclic distance from `p` to `x` in `Fin m`. -/
def cycDist {m : ℕ} (p x : Fin m) : ℕ := (x.val + m - p.val) % m

theorem cycDist_lt {m : ℕ} (p x : Fin m) : cycDist p x < m :=
  Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)

theorem cycDist_self {m : ℕ} (p : Fin m) : cycDist p p = 0 := by
  unfold cycDist
  rw [Nat.add_sub_cancel_left, Nat.mod_self]

theorem cycDist_eq_zero_iff {m : ℕ} (p x : Fin m) : cycDist p x = 0 ↔ x = p := by
  unfold cycDist
  constructor
  · intro h
    apply Fin.ext
    by_cases hpx : p.val ≤ x.val
    · have h1 : x.val + m - p.val = m + (x.val - p.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl; exact cycDist_self x

theorem cycDist_shift {m : ℕ} (p : Fin m) {k : ℕ} (hk : k < m) :
    cycDist p ⟨(p.val + k) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)⟩ = k := by
  unfold cycDist; dsimp only
  by_cases hlt : p.val + k < m
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : p.val + k + m - p.val = m + k := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  · have hmod : (p.val + k) % m = p.val + k - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : p.val + k - m + m - p.val = k := by omega
    rw [h1, Nat.mod_eq_of_lt hk]

private lemma cycDist_eq_of_le {m : ℕ} {p z : Fin m} (h : p.val ≤ z.val) :
    cycDist p z = z.val - p.val := by
  unfold cycDist
  have h1 : z.val + m - p.val = m + (z.val - p.val) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma cycDist_eq_of_lt {m : ℕ} {p z : Fin m} (h : z.val < p.val) :
    cycDist p z = z.val + m - p.val := by
  unfold cycDist
  exact Nat.mod_eq_of_lt (by omega)

/-- Shifting `p` forward by `cycDist p z` modulo `m` recovers `z.1`. -/
theorem shift_cycDist_val {m : ℕ} (p z : Fin m) :
    (p.val + cycDist p z) % m = z.val := by
  by_cases h : p.val ≤ z.val
  · rw [cycDist_eq_of_le h]
    have h2 : p.val + (z.val - p.val) = z.val := by omega
    rw [h2, Nat.mod_eq_of_lt z.isLt]
  · rw [cycDist_eq_of_lt (by omega)]
    have h2 : p.val + (z.val + m - p.val) = m + z.val := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt z.isLt]

/-- Cyclic shift by `b₀` of a strictly increasing `(0, a₁, b₁, a₂)` quadruple produces a
strictly increasing alternating quadruple in `Fin m`. -/
private lemma alternating_of_shifted_quad {m : ℕ} {A B : Finset (Fin m)} (hm : 0 < m)
    (b₀ : Fin m) {a₁ b₁ a₂ : ℕ}
    (h0 : 0 < a₁) (h1 : a₁ < b₁) (h2 : b₁ < a₂) (h3 : a₂ < m)
    (hb₀ : b₀ ∈ B)
    (ha₁ : ⟨(b₀.val + a₁) % m, Nat.mod_lt _ hm⟩ ∈ A)
    (hb₁ : ⟨(b₀.val + b₁) % m, Nat.mod_lt _ hm⟩ ∈ B)
    (ha₂ : ⟨(b₀.val + a₂) % m, Nat.mod_lt _ hm⟩ ∈ A) :
    ∃ i₁ j₁ i₂ j₂ : Fin m, i₁ < j₁ ∧ j₁ < i₂ ∧ i₂ < j₂ ∧
      ((i₁ ∈ A ∧ i₂ ∈ A ∧ j₁ ∈ B ∧ j₂ ∈ B) ∨
        (i₁ ∈ B ∧ i₂ ∈ B ∧ j₁ ∈ A ∧ j₂ ∈ A)) := by
  let v₁ : Fin m := ⟨(b₀.val + a₁) % m, Nat.mod_lt _ hm⟩
  let v₂ : Fin m := ⟨(b₀.val + b₁) % m, Nat.mod_lt _ hm⟩
  let v₃ : Fin m := ⟨(b₀.val + a₂) % m, Nat.mod_lt _ hm⟩
  have hmod_sub : ∀ k : ℕ, k < m → m ≤ b₀.val + k →
      (b₀.val + k) % m = b₀.val + k - m := fun k hk hge ↦ by
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  by_cases c3 : b₀.val + a₂ < m
  · refine ⟨b₀, v₁, v₂, v₃, ?_, ?_, ?_, Or.inr ⟨hb₀, hb₁, ha₁, ha₂⟩⟩
    · change b₀.val < (b₀.val + a₁) % m; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · change (b₀.val + a₁) % m < (b₀.val + b₁) % m
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · change (b₀.val + b₁) % m < (b₀.val + a₂) % m
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases c2 : b₀.val + b₁ < m
    · refine ⟨v₃, b₀, v₁, v₂, ?_, ?_, ?_, Or.inl ⟨ha₂, ha₁, hb₀, hb₁⟩⟩
      · change (b₀.val + a₂) % m < b₀.val; rw [hmod_sub a₂ h3 (by omega)]; omega
      · change b₀.val < (b₀.val + a₁) % m; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · change (b₀.val + a₁) % m < (b₀.val + b₁) % m
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases c1 : b₀.val + a₁ < m
      · refine ⟨v₂, v₃, b₀, v₁, ?_, ?_, ?_, Or.inr ⟨hb₁, hb₀, ha₂, ha₁⟩⟩
        · change (b₀.val + b₁) % m < (b₀.val + a₂) % m
          rw [hmod_sub b₁ (by omega) (by omega), hmod_sub a₂ h3 (by omega)]; omega
        · change (b₀.val + a₂) % m < b₀.val; rw [hmod_sub a₂ h3 (by omega)]; omega
        · change b₀.val < (b₀.val + a₁) % m; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨v₁, v₂, v₃, b₀, ?_, ?_, ?_, Or.inl ⟨ha₁, ha₂, hb₁, hb₀⟩⟩
        · change (b₀.val + a₁) % m < (b₀.val + b₁) % m
          rw [hmod_sub a₁ (by omega) (by omega), hmod_sub b₁ (by omega) (by omega)]; omega
        · change (b₀.val + b₁) % m < (b₀.val + a₂) % m
          rw [hmod_sub b₁ (by omega) (by omega), hmod_sub a₂ h3 (by omega)]; omega
        · change (b₀.val + a₂) % m < b₀.val; rw [hmod_sub a₂ h3 (by omega)]; omega

/-- Core case of cyclic separation when `∃ b₀ ∈ B \ A`. -/
private lemma cyclic_separate_of_exists_diff {m : ℕ} (hm : 3 ≤ m) {A B : Finset (Fin m)}
    (hA : 2 ≤ A.card) {b₀ : Fin m} (hb₀B : b₀ ∈ B) (hb₀A : b₀ ∉ A) :
    (∃ i₁ j₁ i₂ j₂ : Fin m, i₁ < j₁ ∧ j₁ < i₂ ∧ i₂ < j₂ ∧
      ((i₁ ∈ A ∧ i₂ ∈ A ∧ j₁ ∈ B ∧ j₂ ∈ B) ∨
        (i₁ ∈ B ∧ i₂ ∈ B ∧ j₁ ∈ A ∧ j₂ ∈ A))) ∨
    (∃ (p : Fin m) (s : ℕ), 0 < s ∧ s < m ∧
      p ∈ A ∧ ⟨(p.val + s) % m, Nat.mod_lt _ (by omega)⟩ ∈ A ∧
      (∀ a ∈ A, cycDist p a ≤ s) ∧
      (∀ b ∈ B, cycDist p b = 0 ∨ s ≤ cycDist p b)) := by
  have hm0 : 0 < m := by omega
  let SA : Finset ℕ := A.image (cycDist b₀)
  have hshift_back : ∀ z : Fin m, ⟨(b₀.val + cycDist b₀ z) % m, Nat.mod_lt _ hm0⟩ = z :=
    fun z ↦ Fin.ext (shift_cycDist_val b₀ z)
  have hSA_card : 2 ≤ SA.card := by
    have hinj : Set.InjOn (cycDist b₀) (A : Set (Fin m)) := fun x _ y _ hxy ↦ by
      rw [← hshift_back x, ← hshift_back y, hxy]
    rw [Finset.card_image_of_injOn hinj]; exact hA
  have hSA_ne : SA.Nonempty := Finset.card_pos.mp (by omega)
  let a₁ := SA.min' hSA_ne
  let a₂ := SA.max' hSA_ne
  have ha₁_mem : a₁ ∈ SA := Finset.min'_mem SA hSA_ne
  have ha₂_mem : a₂ ∈ SA := Finset.max'_mem SA hSA_ne
  obtain ⟨x₁, hx₁A, hx₁d⟩ := Finset.mem_image.mp ha₁_mem
  obtain ⟨x₂, hx₂A, hx₂d⟩ := Finset.mem_image.mp ha₂_mem
  have ha₁_pos : 0 < a₁ := by
    by_contra h0
    have hzero : cycDist b₀ x₁ = 0 := by omega
    exact hb₀A ((cycDist_eq_zero_iff b₀ x₁).mp hzero ▸ hx₁A)
  have ha₂_lt : a₂ < m := hx₂d ▸ cycDist_lt b₀ x₂
  have ha₁_lt_a₂ : a₁ < a₂ := by
    have hle : a₁ ≤ a₂ := Finset.min'_le SA a₂ ha₂_mem
    by_contra hge
    have heq : a₁ = a₂ := by omega
    have hsub : SA ⊆ {a₁} := fun k hk ↦ by
      simp only [Finset.mem_singleton]
      have h1 : a₁ ≤ k := Finset.min'_le SA k hk
      have h2 : k ≤ a₂ := Finset.le_max' SA k hk
      omega
    have := Finset.card_le_card hsub
    simp at this; omega
  -- Check whether any b ∈ B strictly lies in (a₁, a₂)
  by_cases hmid : ∃ b ∈ B, a₁ < cycDist b₀ b ∧ cycDist b₀ b < a₂
  · left
    obtain ⟨b, hbB, h1, h2⟩ := hmid
    have hx₁_eq : (⟨(b₀.val + a₁) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x₁ := by
      apply Fin.ext; dsimp only; rw [← hx₁d, shift_cycDist_val]
    have hx₂_eq : (⟨(b₀.val + a₂) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x₂ := by
      apply Fin.ext; dsimp only; rw [← hx₂d, shift_cycDist_val]
    have hb_eq : (⟨(b₀.val + cycDist b₀ b) % m, Nat.mod_lt _ hm0⟩ : Fin m) = b :=
      hshift_back b
    exact alternating_of_shifted_quad hm0 b₀ ha₁_pos h1 h2 ha₂_lt hb₀B
      (by rwa [hx₁_eq]) (by rwa [hb_eq]) (by rwa [hx₂_eq])
  · right
    push Not at hmid
    -- Shift to p := x₁ and s := a₂ - a₁
    have hdist_x1 : ∀ z : Fin m,
        cycDist x₁ z = if a₁ ≤ cycDist b₀ z then cycDist b₀ z - a₁
          else cycDist b₀ z + m - a₁ := fun z ↦ by
      set d := cycDist b₀ z
      have hd_lt : d < m := cycDist_lt b₀ z
      have hz' : z.val = (b₀.val + d) % m := (shift_cycDist_val b₀ z).symm
      have hx' : x₁.val = (b₀.val + a₁) % m := by
        rw [← hx₁d]; exact (shift_cycDist_val b₀ x₁).symm
      split_ifs with hle
      · have h1 : (x₁.val + (d - a₁)) % m = z.val := by
          rw [hx', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hz']
          congr 1; omega
        have h2 := cycDist_shift x₁ (k := d - a₁) (by omega)
        convert h2 using 2; apply Fin.ext; exact h1.symm
      · have h1 : (x₁.val + (d + m - a₁)) % m = z.val := by
          rw [hx', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hz']
          have : b₀.val + a₁ + (d + m - a₁) = m + (b₀.val + d) := by omega
          rw [this, Nat.add_mod_left]
        have h2 := cycDist_shift x₁ (k := d + m - a₁) (by omega)
        convert h2 using 2; apply Fin.ext; exact h1.symm
    have hx₂_shift :
        (⟨(x₁.val + (a₂ - a₁)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = x₂ := by
      apply Fin.ext; dsimp only
      have hx : x₁.val = (b₀.val + a₁) % m := by
        rw [← hx₁d]; exact (shift_cycDist_val b₀ x₁).symm
      have hy : x₂.val = (b₀.val + a₂) % m := by
        rw [← hx₂d]; exact (shift_cycDist_val b₀ x₂).symm
      rw [hx, hy, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    refine ⟨x₁, a₂ - a₁, by omega, by omega, hx₁A, by rwa [hx₂_shift], ?_, ?_⟩
    · intro a haA
      have h1 : a₁ ≤ cycDist b₀ a := Finset.min'_le SA _ (Finset.mem_image_of_mem _ haA)
      have h2 : cycDist b₀ a ≤ a₂ := Finset.le_max' SA _ (Finset.mem_image_of_mem _ haA)
      rw [hdist_x1 a]; simp only [h1, ↓reduceIte]; omega
    · intro b hbB
      rw [hdist_x1 b]
      by_cases h1 : a₁ ≤ cycDist b₀ b
      · simp only [h1, ↓reduceIte]
        by_cases heq : cycDist b₀ b = a₁
        · left; omega
        · right; have h2 := hmid b hbB (by omega); omega
      · simp only [h1, ↓reduceIte]; right; omega

/-- **Cyclic Separation Lemma**: for `3 ≤ m` and `A, B : Finset (Fin m)` with `2 ≤ A.card` and
`2 ≤ B.card`, either `A` and `B` share at least `3` elements, or they alternate on `Fin m`, or
they separate into complementary closed cyclic arcs `[p, p + s]` and `[p + s, p]` with both
endpoints in `A`. -/
theorem cyclic_separate_or_obstruction {m : ℕ} (hm : 3 ≤ m) {A B : Finset (Fin m)}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    3 ≤ (A ∩ B).card ∨
    (∃ i₁ j₁ i₂ j₂ : Fin m, i₁ < j₁ ∧ j₁ < i₂ ∧ i₂ < j₂ ∧
      ((i₁ ∈ A ∧ i₂ ∈ A ∧ j₁ ∈ B ∧ j₂ ∈ B) ∨
        (i₁ ∈ B ∧ i₂ ∈ B ∧ j₁ ∈ A ∧ j₂ ∈ A))) ∨
    (∃ (p : Fin m) (s : ℕ), 0 < s ∧ s < m ∧
      p ∈ A ∧ ⟨(p.val + s) % m, Nat.mod_lt _ (by omega)⟩ ∈ A ∧
      (∀ a ∈ A, cycDist p a ≤ s) ∧
      (∀ b ∈ B, cycDist p b = 0 ∨ s ≤ cycDist p b)) := by
  have hm0 : 0 < m := by omega
  by_cases hBA : (B \ A).Nonempty
  · obtain ⟨b₀, hb₀⟩ := hBA
    rw [Finset.mem_sdiff] at hb₀
    rcases cyclic_separate_of_exists_diff hm hA hb₀.1 hb₀.2 with halt | hsep
    · exact Or.inr (Or.inl halt)
    · exact Or.inr (Or.inr hsep)
  · have hBsubA : B ⊆ A :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hBA)
    have hinter : A ∩ B = B := Finset.inter_eq_right.mpr hBsubA
    by_cases hB3 : 3 ≤ B.card
    · exact Or.inl (by rw [hinter]; exact hB3)
    · have hB2 : B.card = 2 := by omega
      by_cases hAB : (A \ B).Nonempty
      · obtain ⟨a₀, ha₀⟩ := hAB
        rw [Finset.mem_sdiff] at ha₀
        rcases cyclic_separate_of_exists_diff hm hB ha₀.1 ha₀.2 with halt | hsep
        · refine Or.inr (Or.inl ?_)
          obtain ⟨i₁, j₁, i₂, j₂, h1, h2, h3, hor⟩ := halt
          exact ⟨i₁, j₁, i₂, j₂, h1, h2, h3, hor.symm⟩
        · obtain ⟨p', s', hs'0, hs'm, hp'B, hq'B, hB_le, hA_out⟩ := hsep
          let q' : Fin m := ⟨(p'.val + s') % m, Nat.mod_lt _ hm0⟩
          have hq'A : q' ∈ A := hBsubA hq'B
          have hp'A : p' ∈ A := hBsubA hp'B
          have hshift_back :
              (⟨(q'.val + (m - s')) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = p' := by
            apply Fin.ext; dsimp only [q']
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : p'.val + s' + (m - s') = m + p'.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt p'.isLt]
          have hdist_q : ∀ z : Fin m,
              cycDist q' z = if s' ≤ cycDist p' z then cycDist p' z - s'
                else cycDist p' z + m - s' := fun z ↦ by
            set d := cycDist p' z
            have hd_lt : d < m := cycDist_lt p' z
            have hz : z.val = (p'.val + d) % m := (shift_cycDist_val p' z).symm
            split_ifs with hle
            · have h1 : (q'.val + (d - s')) % m = z.val := by
                dsimp only [q']
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hz]
                congr 1; omega
              have h2 := cycDist_shift q' (k := d - s') (by omega)
              convert h2 using 2; apply Fin.ext; exact h1.symm
            · have h1 : (q'.val + (d + m - s')) % m = z.val := by
                dsimp only [q']
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hz]
                have : p'.val + s' + (d + m - s') = m + (p'.val + d) := by omega
                rw [this, Nat.add_mod_left]
              have h2 := cycDist_shift q' (k := d + m - s') (by omega)
              convert h2 using 2; apply Fin.ext; exact h1.symm
          refine Or.inr (Or.inr ⟨q', m - s', by omega, by omega, hq'A, by rwa [hshift_back],
            ?_, ?_⟩)
          · intro a haA
            rw [hdist_q a]
            rcases hA_out a haA with h0 | hge
            · rw [h0]; split_ifs <;> omega
            · have hlt := cycDist_lt p' a
              simp only [hge, ↓reduceIte]; omega
          · intro b hbB
            have hle := hB_le b hbB
            rw [hdist_q b]
            by_cases heq : cycDist p' b = s'
            · left; split_ifs <;> omega
            · right; split_ifs <;> omega
      · -- A = B of size 2
        have hAsubB : A ⊆ B :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hAB)
        have hABeq : A = B := Finset.Subset.antisymm hAsubB hBsubA
        obtain ⟨u, v, huv, hBeq⟩ := Finset.card_eq_two.mp hB2
        have huA : u ∈ A := by rw [hABeq, hBeq]; simp
        have hvA : v ∈ A := by rw [hABeq, hBeq]; simp
        have hshift_v : (⟨(u.val + cycDist u v) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v :=
          Fin.ext (shift_cycDist_val u v)
        have hs0 : 0 < cycDist u v := by
          by_contra h0
          exact huv ((cycDist_eq_zero_iff u v).mp (by omega)).symm
        refine Or.inr (Or.inr ⟨u, cycDist u v, hs0, cycDist_lt u v, huA, by rwa [hshift_v],
          ?_, ?_⟩)
        · intro a ha
          rw [hABeq, hBeq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · rw [cycDist_self]; omega
          · exact le_rfl
        · intro b hb
          rw [hBeq] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact Or.inl (cycDist_self b)
          · exact Or.inr le_rfl

end CyclicSeparation

/-! ### 3. Cycle-plus-Edge $K_5$ and $K_{3,3}$ Minor Obstructions -/

section CycleEdgeMinors

variable {V : Type*}

/-- Half-open forward cyclic arc `[a, b)` mapped through a cycle embedding `c : Fin m → V`. -/
def cycleArc {m : ℕ} (c : Fin m → V) (a b : Fin m) : Set V :=
  {v | ∃ i : Fin m, cycDist a i < cycDist a b ∧ c i = v}

private lemma mem_cycleArc_start {m : ℕ} (c : Fin m → V) {a b : Fin m} (hne : a ≠ b) :
    c a ∈ cycleArc c a b := by
  refine ⟨a, ?_, rfl⟩
  rw [cycDist_self]
  by_contra h0
  exact hne ((cycDist_eq_zero_iff a b).mp (by omega)).symm

private lemma connected_induce_cycleArc {G : SimpleGraph V} {m : ℕ} (hm : 0 < m)
    {c : Fin m → V} (hadj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩))
    {a b : Fin m} (hne : a ≠ b) :
    (G.induce (cycleArc c a b)).Connected := by
  rw [connected_iff]
  have ha_mem : c a ∈ cycleArc c a b := mem_cycleArc_start c hne
  have hreach : ∀ k : ℕ, (hk : k < cycDist a b) →
      (G.induce (cycleArc c a b)).Reachable ⟨c a, ha_mem⟩
        ⟨c ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩,
          ⟨⟨(a.val + k) % m, Nat.mod_lt _ hm⟩,
            by rw [cycDist_shift a (lt_trans hk (cycDist_lt a b))]; exact hk, rfl⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨(a.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = a := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
      convert SimpleGraph.Reachable.refl
        (G := G.induce (cycleArc c a b)) ⟨c a, ha_mem⟩ using 1
      apply Subtype.ext; exact congrArg c h0
    | succ k ih =>
      intro hlt
      let i_k : Fin m := ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩
      let i_s : Fin m := ⟨(a.val + (k + 1)) % m, Nat.mod_lt _ hm⟩
      have hnext : (⟨(i_k.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = i_s := by
        apply Fin.ext; dsimp only [i_k, i_s]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hstep : G.Adj (c i_k) (c i_s) := hnext ▸ hadj i_k
      exact (ih (by omega)).trans (Adj.reachable hstep)
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨c a, ha_mem⟩⟩⟩
  have hto : ∀ w : (cycleArc c a b),
      (G.induce (cycleArc c a b)).Reachable ⟨c a, ha_mem⟩ w := by
    rintro ⟨w, ⟨i, hi, rfl⟩⟩
    have hi_eq : (⟨(a.val + cycDist a i) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
      Fin.ext (shift_cycDist_val a i)
    convert hreach (cycDist a i) hi using 1
    apply Subtype.ext; exact congrArg c hi_eq.symm
  exact (hto ⟨u, hu⟩).symm.trans (hto ⟨v, hv⟩)

private lemma exists_adj_cycleArc_end {G : SimpleGraph V} {m : ℕ} (hm : 0 < m)
    {c : Fin m → V} (hadj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩))
    {a b : Fin m} (hne : a ≠ b) :
    ∃ v ∈ cycleArc c a b, G.Adj v (c b) := by
  have hd_pos : 0 < cycDist a b := by
    by_contra h0; exact hne ((cycDist_eq_zero_iff a b).mp (by omega)).symm
  have hd_lt : cycDist a b < m := cycDist_lt a b
  let k := cycDist a b - 1
  let j : Fin m := ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩
  have hj_mem : c j ∈ cycleArc c a b :=
    ⟨j, by rw [cycDist_shift a (by omega)]; omega, rfl⟩
  have hj_next : (⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = b := by
    apply Fin.ext; dsimp only [j]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : a.val + k + 1 = a.val + cycDist a b := by omega
    rw [h1, shift_cycDist_val]
  exact ⟨c j, hj_mem, hj_next ▸ hadj j⟩

private lemma cycDist_lt_iff_of_lt {m : ℕ} {a b : Fin m} (hab : a < b) (i : Fin m) :
    cycDist a i < cycDist a b ↔ a.val ≤ i.val ∧ i.val < b.val := by
  rw [cycDist_eq_of_le (le_of_lt hab)]
  by_cases h : a.val ≤ i.val
  · rw [cycDist_eq_of_le h]; omega
  · rw [cycDist_eq_of_lt (by omega)]; omega

private lemma cycDist_lt_iff_of_gt {m : ℕ} {a b : Fin m} (hba : b < a) (i : Fin m) :
    cycDist a i < cycDist a b ↔ a.val ≤ i.val ∨ i.val < b.val := by
  rw [cycDist_eq_of_lt hba]
  by_cases h : a.val ≤ i.val
  · rw [cycDist_eq_of_le h]; omega
  · rw [cycDist_eq_of_lt (by omega)]; omega

/-- Three common neighbors of an adjacent pair `(x, y)` on a vertex-disjoint cycle produce a
$K_5$ minor. -/
theorem isMinor_completeGraph_fin5_of_cycle_common {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) {m : ℕ} (hm : 3 ≤ m) {c : Fin m → V} (hc_inj : Function.Injective c)
    (hcx : ∀ i, c i ≠ x) (hcy : ∀ i, c i ≠ y)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {i₀ i₁ i₂ : Fin m} (h01 : i₀ < i₁) (h12 : i₁ < i₂)
    (hx0 : G.Adj x (c i₀)) (hx1 : G.Adj x (c i₁)) (hx2 : G.Adj x (c i₂))
    (hy0 : G.Adj y (c i₀)) (hy1 : G.Adj y (c i₁)) (hy2 : G.Adj y (c i₂)) :
    IsMinor (completeGraph (Fin 5)) G := by
  have hm0 : 0 < m := by omega
  have h02 : i₀ < i₂ := lt_trans h01 h12
  let B : Fin 5 → Set V := fun k ↦
    match k.val with
    | 0 => {x}
    | 1 => {y}
    | 2 => cycleArc c i₀ i₁
    | 3 => cycleArc c i₁ i₂
    | _ => cycleArc c i₂ i₀
  have hsing_conn : ∀ v : V, (G.induce ({v} : Set V)).Connected := fun v ↦
    (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simp only [Set.mem_singleton_iff] at ha hb
      subst ha; subst hb; exact .refl _, ⟨⟨v, rfl⟩⟩⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · exact Set.singleton_nonempty x
    · exact Set.singleton_nonempty y
    · exact ⟨c i₀, mem_cycleArc_start c (ne_of_lt h01)⟩
    · exact ⟨c i₁, mem_cycleArc_start c (ne_of_lt h12)⟩
    · exact ⟨c i₂, mem_cycleArc_start c (ne_of_gt h02)⟩
  · intro k; fin_cases k
    · exact hsing_conn x
    · exact hsing_conn y
    · exact connected_induce_cycleArc hm0 hc_adj (ne_of_lt h01)
    · exact connected_induce_cycleArc hm0 hc_adj (ne_of_lt h12)
    · exact connected_induce_cycleArc hm0 hc_adj (ne_of_gt h02)
  · intro a b hab
    rw [Set.disjoint_left]
    intro v hva hvb
    fin_cases a <;> fin_cases b
    all_goals try exact hab rfl
    all_goals simp only [B] at hva hvb
    · exact hxy.ne (hva.symm.trans hvb)
    · obtain ⟨i, _, rfl⟩ := hvb; exact hcx i hva
    · obtain ⟨i, _, rfl⟩ := hvb; exact hcx i hva
    · obtain ⟨i, _, rfl⟩ := hvb; exact hcx i hva
    · exact hxy.ne (hvb.symm.trans hva)
    · obtain ⟨i, _, rfl⟩ := hvb; exact hcy i hva
    · obtain ⟨i, _, rfl⟩ := hvb; exact hcy i hva
    · obtain ⟨i, _, rfl⟩ := hvb; exact hcy i hva
    · obtain ⟨i, _, rfl⟩ := hva; exact hcx i hvb
    · obtain ⟨i, _, rfl⟩ := hva; exact hcy i hvb
    · obtain ⟨i, hi, rfl⟩ := hva; obtain ⟨j, hj, hEq⟩ := hvb
      have hij := hc_inj hEq; subst hij
      rw [cycDist_lt_iff_of_lt h01] at hi; rw [cycDist_lt_iff_of_lt h12] at hj; omega
    · obtain ⟨i, hi, rfl⟩ := hva; obtain ⟨j, hj, hEq⟩ := hvb
      have hij := hc_inj hEq; subst hij
      rw [cycDist_lt_iff_of_lt h01] at hi; rw [cycDist_lt_iff_of_gt h02] at hj; omega
    · obtain ⟨i, _, rfl⟩ := hva; exact hcx i hvb
    · obtain ⟨i, _, rfl⟩ := hva; exact hcy i hvb
    · obtain ⟨i, hi, rfl⟩ := hva; obtain ⟨j, hj, hEq⟩ := hvb
      have hij := hc_inj hEq; subst hij
      rw [cycDist_lt_iff_of_lt h12] at hi; rw [cycDist_lt_iff_of_lt h01] at hj; omega
    · obtain ⟨i, hi, rfl⟩ := hva; obtain ⟨j, hj, hEq⟩ := hvb
      have hij := hc_inj hEq; subst hij
      rw [cycDist_lt_iff_of_lt h12] at hi; rw [cycDist_lt_iff_of_gt h02] at hj; omega
    · obtain ⟨i, _, rfl⟩ := hva; exact hcx i hvb
    · obtain ⟨i, _, rfl⟩ := hva; exact hcy i hvb
    · obtain ⟨i, hi, rfl⟩ := hva; obtain ⟨j, hj, hEq⟩ := hvb
      have hij := hc_inj hEq; subst hij
      rw [cycDist_lt_iff_of_gt h02] at hi; rw [cycDist_lt_iff_of_lt h01] at hj; omega
    · obtain ⟨i, hi, rfl⟩ := hva; obtain ⟨j, hj, hEq⟩ := hvb
      have hij := hc_inj hEq; subst hij
      rw [cycDist_lt_iff_of_gt h02] at hi; rw [cycDist_lt_iff_of_lt h12] at hj; omega
  · intro a b hab
    have hne : a ≠ b := hab
    have hm2 : c i₀ ∈ cycleArc c i₀ i₁ := mem_cycleArc_start c (ne_of_lt h01)
    have hm3 : c i₁ ∈ cycleArc c i₁ i₂ := mem_cycleArc_start c (ne_of_lt h12)
    have hm4 : c i₂ ∈ cycleArc c i₂ i₀ := mem_cycleArc_start c (ne_of_gt h02)
    obtain ⟨v23, hv23, hadj23⟩ := exists_adj_cycleArc_end hm0 hc_adj (ne_of_lt h01)
    obtain ⟨v34, hv34, hadj34⟩ := exists_adj_cycleArc_end hm0 hc_adj (ne_of_lt h12)
    obtain ⟨v42, hv42, hadj42⟩ := exists_adj_cycleArc_end hm0 hc_adj (ne_of_gt h02)
    fin_cases a <;> fin_cases b
    all_goals try exact (hne rfl).elim
    · exact ⟨x, rfl, y, rfl, hxy⟩
    · exact ⟨x, rfl, c i₀, hm2, hx0⟩
    · exact ⟨x, rfl, c i₁, hm3, hx1⟩
    · exact ⟨x, rfl, c i₂, hm4, hx2⟩
    · exact ⟨y, rfl, x, rfl, hxy.symm⟩
    · exact ⟨y, rfl, c i₀, hm2, hy0⟩
    · exact ⟨y, rfl, c i₁, hm3, hy1⟩
    · exact ⟨y, rfl, c i₂, hm4, hy2⟩
    · exact ⟨c i₀, hm2, x, rfl, hx0.symm⟩
    · exact ⟨c i₀, hm2, y, rfl, hy0.symm⟩
    · exact ⟨v23, hv23, c i₁, hm3, hadj23⟩
    · exact ⟨c i₀, hm2, v42, hv42, hadj42.symm⟩
    · exact ⟨c i₁, hm3, x, rfl, hx1.symm⟩
    · exact ⟨c i₁, hm3, y, rfl, hy1.symm⟩
    · exact ⟨c i₁, hm3, v23, hv23, hadj23.symm⟩
    · exact ⟨v34, hv34, c i₂, hm4, hadj34⟩
    · exact ⟨c i₂, hm4, x, rfl, hx2.symm⟩
    · exact ⟨c i₂, hm4, y, rfl, hy2.symm⟩
    · exact ⟨v42, hv42, c i₀, hm2, hadj42⟩
    · exact ⟨c i₂, hm4, v34, hv34, hadj34.symm⟩

/-- An alternating quadruple `i₁ < j₁ < i₂ < j₂` of neighbors of an adjacent pair `(x, y)`
on a vertex-disjoint cycle produces a $K_{3,3}$ minor. -/
theorem isMinor_completeBipartiteGraph_fin3_of_cycle_alt {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) {m : ℕ} (hm : 3 ≤ m) {c : Fin m → V} (hc_inj : Function.Injective c)
    (hcx : ∀ i, c i ≠ x) (hcy : ∀ i, c i ≠ y)
    (hc_adj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    {i₁ j₁ i₂ j₂ : Fin m} (h1 : i₁ < j₁) (h2 : j₁ < i₂) (h3 : i₂ < j₂)
    (hx1 : G.Adj x (c i₁)) (hx2 : G.Adj x (c i₂))
    (hy1 : G.Adj y (c j₁)) (hy2 : G.Adj y (c j₂)) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  have hm0 : 0 < m := by omega
  have h14 : i₁ < j₂ := lt_trans (lt_trans h1 h2) h3
  let B : Fin 3 ⊕ Fin 3 → Set V := fun s ↦
    match s with
    | Sum.inl ⟨0, _⟩ => {x}
    | Sum.inl ⟨1, _⟩ => cycleArc c j₁ i₂
    | Sum.inl _ => cycleArc c j₂ i₁
    | Sum.inr ⟨0, _⟩ => {y}
    | Sum.inr ⟨1, _⟩ => cycleArc c i₁ j₁
    | Sum.inr _ => cycleArc c i₂ j₂
  have hsing_conn : ∀ v : V, (G.induce ({v} : Set V)).Connected := fun v ↦
    (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simp only [Set.mem_singleton_iff] at ha hb
      subst ha; subst hb; exact .refl _, ⟨⟨v, rfl⟩⟩⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rintro (k | k) <;> fin_cases k
    · exact Set.singleton_nonempty x
    · exact ⟨c j₁, mem_cycleArc_start c (ne_of_lt h2)⟩
    · exact ⟨c j₂, mem_cycleArc_start c (ne_of_gt h14)⟩
    · exact Set.singleton_nonempty y
    · exact ⟨c i₁, mem_cycleArc_start c (ne_of_lt h1)⟩
    · exact ⟨c i₂, mem_cycleArc_start c (ne_of_lt h3)⟩
  · rintro (k | k) <;> fin_cases k
    · exact hsing_conn x
    · exact connected_induce_cycleArc hm0 hc_adj (ne_of_lt h2)
    · exact connected_induce_cycleArc hm0 hc_adj (ne_of_gt h14)
    · exact hsing_conn y
    · exact connected_induce_cycleArc hm0 hc_adj (ne_of_lt h1)
    · exact connected_induce_cycleArc hm0 hc_adj (ne_of_lt h3)
  · intro a b hab
    rw [Set.disjoint_left]
    intro v hva hvb
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b
    all_goals try exact hab rfl
    all_goals simp only [B] at hva hvb
    all_goals try (exact hxy.ne (hva.symm.trans hvb))
    all_goals try (exact hxy.ne (hvb.symm.trans hva))
    all_goals try (obtain ⟨i, _, rfl⟩ := hvb; exact hcx i hva)
    all_goals try (obtain ⟨i, _, rfl⟩ := hvb; exact hcy i hva)
    all_goals try (obtain ⟨i, _, rfl⟩ := hva; exact hcx i hvb)
    all_goals try (obtain ⟨i, _, rfl⟩ := hva; exact hcy i hvb)
    all_goals
      obtain ⟨i, hi, rfl⟩ := hva
      obtain ⟨j, hj, hEq⟩ := hvb
      have hij := hc_inj hEq; subst hij
      try rw [cycDist_lt_iff_of_lt h1] at hi
      try rw [cycDist_lt_iff_of_lt h2] at hi
      try rw [cycDist_lt_iff_of_lt h3] at hi
      try rw [cycDist_lt_iff_of_gt h14] at hi
      try rw [cycDist_lt_iff_of_lt h1] at hj
      try rw [cycDist_lt_iff_of_lt h2] at hj
      try rw [cycDist_lt_iff_of_lt h3] at hj
      try rw [cycDist_lt_iff_of_gt h14] at hj
      omega
  · intro a b hab
    have hl1 : c j₁ ∈ cycleArc c j₁ i₂ := mem_cycleArc_start c (ne_of_lt h2)
    have hl2 : c j₂ ∈ cycleArc c j₂ i₁ := mem_cycleArc_start c (ne_of_gt h14)
    have hr1 : c i₁ ∈ cycleArc c i₁ j₁ := mem_cycleArc_start c (ne_of_lt h1)
    have hr2 : c i₂ ∈ cycleArc c i₂ j₂ := mem_cycleArc_start c (ne_of_lt h3)
    obtain ⟨v1, hv1, hadj1⟩ := exists_adj_cycleArc_end hm0 hc_adj (ne_of_lt h1)
    obtain ⟨v2, hv2, hadj2⟩ := exists_adj_cycleArc_end hm0 hc_adj (ne_of_lt h2)
    obtain ⟨v3, hv3, hadj3⟩ := exists_adj_cycleArc_end hm0 hc_adj (ne_of_lt h3)
    obtain ⟨v4, hv4, hadj4⟩ := exists_adj_cycleArc_end hm0 hc_adj (ne_of_gt h14)
    rcases a with a | a <;> rcases b with b | b
    · simp [completeBipartiteGraph] at hab
    · fin_cases a <;> fin_cases b
      · exact ⟨x, rfl, y, rfl, hxy⟩
      · exact ⟨x, rfl, c i₁, hr1, hx1⟩
      · exact ⟨x, rfl, c i₂, hr2, hx2⟩
      · exact ⟨c j₁, hl1, y, rfl, hy1.symm⟩
      · exact ⟨c j₁, hl1, v1, hv1, hadj1.symm⟩
      · exact ⟨v2, hv2, c i₂, hr2, hadj2⟩
      · exact ⟨c j₂, hl2, y, rfl, hy2.symm⟩
      · exact ⟨v4, hv4, c i₁, hr1, hadj4⟩
      · exact ⟨c j₂, hl2, v3, hv3, hadj3.symm⟩
    · fin_cases a <;> fin_cases b
      · exact ⟨y, rfl, x, rfl, hxy.symm⟩
      · exact ⟨y, rfl, c j₁, hl1, hy1⟩
      · exact ⟨y, rfl, c j₂, hl2, hy2⟩
      · exact ⟨c i₁, hr1, x, rfl, hx1.symm⟩
      · exact ⟨v1, hv1, c j₁, hl1, hadj1⟩
      · exact ⟨c i₁, hr1, v4, hv4, hadj4.symm⟩
      · exact ⟨c i₂, hr2, x, rfl, hx2.symm⟩
      · exact ⟨c i₂, hr2, v2, hv2, hadj2.symm⟩
      · exact ⟨v3, hv3, c j₂, hl2, hadj3⟩
    · simp [completeBipartiteGraph] at hab

end CycleEdgeMinors

end SimpleGraph
