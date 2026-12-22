module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-!
# Contraction and Cyclic-Order Obstructions for Kuratowski Planarity

Purely combinatorial graph-theoretic lemmas supporting Thomassen's convex straight-line drawing
proof of Kuratowski's theorem:

1. **Thomassen's contractible-edge lemma**: every finite `3`-vertex-connected simple graph on at
   least `5` vertices admits an edge `e = s(x, y)` whose contraction `G.contractEdge e` remains
   `3`-vertex-connected.
2. **Cyclic-order Kuratowski obstruction and contiguous-arc partition**: if `x ~ y` in a
   Kuratowski-planar graph `G` and `L` is a cycle in `G - {x, y}` visiting `w₀, …, w_{d-1}` in
   cyclic order with `N_G(x) \ {y}` and `N_G(y) \ {x}` covering `{w₀, …, w_{d-1}}` and each of size
   at least `2`, then one of the two neighbor sets forms a contiguous non-wrapping interval `[p, q]`
   whose open interior `(p, q)` is disjoint from the other neighbor set.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 2. Thomassen's Contractible-Edge Lemma for `3`-Connected Graphs -/

section ThomassenContractibleEdge

variable {V : Type*}

private lemma walk_of_induce_pc {G : SimpleGraph V} {S : Set V} {u v : S}
    (p : (G.induce S).Walk u v) :
    ∃ q : G.Walk u.val v.val, q.support = p.support.map Subtype.val := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a b c h _ ih =>
    obtain ⟨q, hq⟩ := ih
    have h' : G.Adj a.val b.val := h
    exact ⟨Walk.cons h' q, by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hq]⟩

private lemma exists_cross_edge_of_walk_pc {G : SimpleGraph V} {A : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ a b : V, a ∈ A ∧ b ∉ A ∧ s(a, b) ∈ p.edges := by
  classical
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c h r ih =>
    by_cases hb : b ∈ A
    · obtain ⟨x, y, hx, hy, he⟩ := ih hb hv
      exact ⟨x, y, hx, hy, List.mem_cons_of_mem _ he⟩
    · exact ⟨a, b, hu, hb, List.mem_cons_self ..⟩

private lemma exists_three_cut_of_not_isVertexConnected_contractEdge [Finite V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) (hcard : 5 ≤ Nat.card V)
    {x y : V} (hxy : G.Adj x y) (hnot : ¬ (G.contractEdge s(x, y)).IsVertexConnected 3) :
    ∃ z : V, z ≠ x ∧ z ≠ y ∧ ¬ (G.induce ({x, y, z}ᶜ : Set V)).Preconnected := by
  classical
  let e : Sym2 V := s(x, y)
  have hqcard : Nat.card (Quotient (edgeSetoid e)) + 1 = Nat.card V :=
    hxy.natCard_quotient_edgeSetoid_add_one
  have hq4 : (4 : ℕ∞) ≤ ENat.card (Quotient (edgeSetoid e)) := by
    have h1 : 4 ≤ Nat.card (Quotient (edgeSetoid e)) := by omega
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast h1
  rw [isVertexConnected_iff] at hnot
  push Not at hnot
  obtain ⟨S, hSlt, hSdisc⟩ := hnot hq4
  have hSfin : S.Finite := Set.toFinite S
  have hScard : S.ncard ≤ 2 := by
    have h1 : (S.ncard : ℕ∞) = S.encard := hSfin.cast_ncard_eq
    have hlt : S.ncard < 3 := by exact_mod_cast h1.trans_lt hSlt
    omega
  let c₀ : Quotient (edgeSetoid e) := contractProj e x
  have hpre_disc : ¬ (G.induce ((contractProj e ⁻¹' S)ᶜ : Set V)).Preconnected := by
    intro hpre
    apply hSdisc
    intro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨u, rfl⟩ := Quotient.exists_rep a
    obtain ⟨v, rfl⟩ := Quotient.exists_rep b
    obtain ⟨p⟩ := hpre ⟨u, ha⟩ ⟨v, hb⟩
    -- Project walk p along contractProj e (dropping any step between x and y).
    have hproj : ∀ {w₁ w₂ : ↥((contractProj e ⁻¹' S)ᶜ : Set V)},
        (G.induce ((contractProj e ⁻¹' S)ᶜ : Set V)).Walk w₁ w₂ →
        ((G.contractEdge e).induce Sᶜ).Reachable
          ⟨contractProj e w₁.val, w₁.property⟩ ⟨contractProj e w₂.val, w₂.property⟩ := by
      intro w₁ w₂ r
      induction r with
      | nil => exact Reachable.refl _
      | @cons a' b' c' hab' r' ih =>
        by_cases heq : contractProj e a'.val = contractProj e b'.val
        · have : (⟨contractProj e a'.val, a'.property⟩ : ↥Sᶜ) =
            ⟨contractProj e b'.val, b'.property⟩ :=
            Subtype.ext heq
          exact this ▸ ih
        · have hadj : ((G.contractEdge e).induce Sᶜ).Adj
              ⟨contractProj e a'.val, a'.property⟩ ⟨contractProj e b'.val, b'.property⟩ :=
            ⟨heq, a'.val, b'.val, hab', rfl, rfl⟩
          exact hadj.reachable.trans ih
    exact hproj p
  -- First, c₀ MUST lie in S (otherwise contractProj e ⁻¹' S has size ≤ 2, contradicting h3!).
  have hc₀S : c₀ ∈ S := by
    by_contra hc₀nS
    have hinj : Set.InjOn (contractProj e) (contractProj e ⁻¹' S) := by
      intro a ha b hb hab
      rcases contractProj_eq_iff.mp hab with rfl | hpair
      · rfl
      · exfalso
        have hax : a = x ∨ a = y := by
          rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        have : contractProj e a = c₀ := by
          rcases hax with rfl | rfl
          · rfl
          · exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
        exact hc₀nS (this ▸ ha)
    have hcard_pre : (contractProj e ⁻¹' S).ncard ≤ 2 := by
      calc (contractProj e ⁻¹' S).ncard
          = (contractProj e '' (contractProj e ⁻¹' S)).ncard :=
            hinj.ncard_image.symm
        _ ≤ S.ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) hSfin
        _ ≤ 2 := hScard
    have hlt3 : (contractProj e ⁻¹' S).encard < 3 := by
      rw [← (Set.toFinite _).cast_ncard_eq]
      exact_mod_cast (by omega : (contractProj e ⁻¹' S).ncard < 3)
    exact hpre_disc ((isVertexConnected_iff.mp h3).2 hlt3)
  -- Since c₀ ∈ S and S.ncard ≤ 2, S \ {c₀} has at most 1 element.
  have hSdiff_card : (S \ {c₀}).ncard ≤ 1 := by
    have h1 := Set.ncard_sdiff_singleton_add_one hc₀S hSfin
    omega
  by_cases hSonly : S \ {c₀} = ∅
  · -- S = {c₀}, so preimage is {x, y} (size 2), contradicting h3!
    exfalso
    have hpre_eq : contractProj e ⁻¹' S = {x, y} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hvS
        have hvc : contractProj e v = c₀ := by
          by_contra hne
          have : contractProj e v ∈ S \ {c₀} := ⟨hvS, hne⟩
          rw [hSonly] at this; exact this
        rcases contractProj_eq_iff.mp hvc with rfl | hpair
        · exact Or.inl rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rintro (hvx | hvy)
        · rw [hvx]; exact hc₀S
        · rw [hvy]
          have : contractProj e y = c₀ := contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
          rwa [this]
    rw [hpre_eq] at hpre_disc
    have hlt3 : ({x, y} : Set V).encard < 3 := by
      rw [← (Set.toFinite _).cast_ncard_eq]
      have hle : ({x, y} : Set V).ncard ≤ 2 := (Set.ncard_insert_le x {y}).trans (by simp)
      exact_mod_cast (by omega : ({x, y} : Set V).ncard < 3)
    exact hpre_disc ((isVertexConnected_iff.mp h3).2 hlt3)
  · obtain ⟨c₁, hc₁⟩ := Set.ne_empty_iff_nonempty.mp hSonly
    have hSdiff_eq : S \ {c₀} = {c₁} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨hc₁, fun c₂ hc₂ ↦ ?_⟩
      by_contra hne
      have hle := Set.ncard_le_ncard (Set.pair_subset hc₁ hc₂) hSfin.sdiff
      rw [Set.ncard_pair (Ne.symm hne)] at hle
      omega
    obtain ⟨z, rfl⟩ := Quotient.exists_rep c₁
    have hzx : z ≠ x := fun h ↦ hc₁.2 (by rw [h]; rfl)
    have hzy : z ≠ y := fun h ↦ hc₁.2 (by
      rw [h]; exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))
    have hpre_eq : contractProj e ⁻¹' S = {x, y, z} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hvS
        by_cases hvc : contractProj e v = c₀
        · rcases contractProj_eq_iff.mp hvc with rfl | hpair
          · exact Or.inl rfl
          · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        · have hmem : contractProj e v ∈ S \ {c₀} := ⟨hvS, hvc⟩
          rw [hSdiff_eq, Set.mem_singleton_iff] at hmem
          rcases contractProj_eq_iff.mp hmem with rfl | hpair
          · exact Or.inr (Or.inr rfl)
          · rcases Sym2.eq_iff.mp hpair with ⟨_, hzy'⟩ | ⟨_, hzx'⟩
            · exact (hzy hzy').elim
            · exact (hzx hzx').elim
      · rintro (hvx | hvy | hvz)
        · rw [hvx]; exact hc₀S
        · rw [hvy]
          have : contractProj e y = c₀ := contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
          rwa [this]
        · rw [hvz]; exact hc₁.1
    rw [hpre_eq] at hpre_disc
    exact ⟨z, hzx, hzy, hpre_disc⟩

/-- **Thomassen's Contractible-Edge Lemma**: every finite `3`-vertex-connected simple graph on at
least `5` vertices admits an edge `s(x, y)` whose single-edge contraction remains `3`-connected. -/
theorem exists_contractible_edge_of_isVertexConnected_three [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hcard : 5 ≤ Nat.card V) :
    ∃ x y : V, G.Adj x y ∧ (G.contractEdge s(x, y)).IsVertexConnected 3 := by
  classical
  by_contra hnone
  push Not at hnone
  -- Define valid 3-cut components (x, y, z, C) where G.Adj x y, z ∉ {x,y}, C is a nonempty proper
  -- union of components of G - {x, y, z} (in particular a single component).
  let Good (k : ℕ) : Prop :=
    ∃ (x y z : V) (C : Set V), G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧
      C.Nonempty ∧ C ⊆ ({x, y, z}ᶜ : Set V) ∧
      (({x, y, z}ᶜ : Set V) \ C).Nonempty ∧
      (∀ ⦃a b : V⦄, G.Adj a b → a ∈ C → b ∈ ({x, y, z}ᶜ : Set V) \ C → False) ∧
      C.ncard = k
  have hex_edge : ∃ x y : V, G.Adj x y := by
    have hconn : G.Connected := h3.connected (by decide)
    have hnt : Nontrivial V := (isVertexConnected_one.mp (h3.anti (by decide))).2
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact (huv rfl).elim
    | cons h _ => exact ⟨_, _, h⟩
  have hex_good : ∃ k, Good k := by
    obtain ⟨x₀, y₀, hxy₀⟩ := hex_edge
    obtain ⟨z₀, hzx₀, hzy₀, hdisc₀⟩ :=
      exists_three_cut_of_not_isVertexConnected_contractEdge h3 hcard hxy₀ (hnone x₀ y₀ hxy₀)
    simp only [Preconnected, not_forall] at hdisc₀
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, hnr⟩ := hdisc₀
    let C₀ : Set V :=
      {w : V | ∃ hw : w ∈ ({x₀, y₀, z₀}ᶜ : Set V),
        (G.induce ({x₀, y₀, z₀}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩}
    refine ⟨C₀.ncard, x₀, y₀, z₀, C₀, hxy₀, hzx₀, hzy₀, ⟨u, hu, Reachable.refl _⟩,
      fun _ ⟨hw, _⟩ ↦ hw, ⟨v, hv, fun ⟨_, hr⟩ ↦ hnr hr⟩, ?_, rfl⟩
    intro a b hab ⟨ha, hra⟩ ⟨hb, hbnC⟩
    exact hbnC ⟨hb, hra.trans (Adj.reachable (by exact hab))⟩
  let kmin := Nat.find hex_good
  have hmin_spec : Good kmin := Nat.find_spec hex_good
  have hmin_le : ∀ k, Good k → kmin ≤ k := fun k hk ↦ Nat.find_min' hex_good hk
  obtain ⟨x, y, z, C, hxy, hzx, hzy, hCne, hCsub, hDne, hsepCD, hCcard⟩ := hmin_spec
  let D : Set V := ({x, y, z}ᶜ : Set V) \ C
  -- Step 1: z has a neighbor w ∈ C (otherwise {x, y} separates C from D ∪ {z}!).
  have hex_w : ∃ w ∈ C, G.Adj z w := by
    by_contra hno_zw
    push Not at hno_zw
    have hpre : (G.induce ({x, y}ᶜ : Set V)).Preconnected :=
      (isVertexConnected_iff.mp h3).2 (by
        rw [← (Set.toFinite _).cast_ncard_eq]
        have hle : ({x, y} : Set V).ncard ≤ 2 := (Set.ncard_insert_le x {y}).trans (by simp)
        exact_mod_cast (by omega : ({x, y} : Set V).ncard < 3))
    obtain ⟨c₀, hc₀⟩ := hCne
    have hc₀xy : c₀ ∉ ({x, y} : Set V) := by
      have hc := hCsub hc₀
      rintro (rfl | rfl)
      · exact hc (Or.inl rfl)
      · exact hc (Or.inr (Or.inl rfl))
    have hzxy : z ∉ ({x, y} : Set V) := by
      rintro (rfl | rfl)
      · exact hzx rfl
      · exact hzy rfl
    obtain ⟨p⟩ := hpre ⟨c₀, hc₀xy⟩ ⟨z, hzxy⟩
    obtain ⟨pG, hpGsup⟩ := walk_of_induce_pc p
    have hz_not_C : z ∉ C := fun hzC ↦ hCsub hzC (Or.inr (Or.inr rfl))
    obtain ⟨a, b, haC, hbC, he⟩ := exists_cross_edge_of_walk_pc pG hc₀ hz_not_C
    have hab : G.Adj a b := pG.adj_of_mem_edges he
    have hb_in : b ∈ ({x, y}ᶜ : Set V) := by
      have hb_sup := Walk.snd_mem_support_of_mem_edges pG he
      rw [hpGsup, List.mem_map] at hb_sup
      rcases hb_sup with ⟨⟨w, hw⟩, _, hwb⟩
      exact hwb ▸ hw
    by_cases hbz : b = z
    · subst hbz; exact hno_zw a haC hab.symm
    · have hbD : b ∈ D := ⟨by
        rintro (rfl | rfl | rfl)
        · exact hb_in (Or.inl rfl)
        · exact hb_in (Or.inr rfl)
        · exact hbz rfl, hbC⟩
      exact hsepCD hab haC hbD
  obtain ⟨w, hwC, hzw⟩ := hex_w
  -- Step 2: Contract zw is not 3-connected, so ∃ u ∉ {z, w} with G - {z, w, u} disconnected.
  obtain ⟨u, huz, huw, hdisc_zwu⟩ :=
    exists_three_cut_of_not_isVertexConnected_contractEdge h3 hcard hzw (hnone z w hzw)
  simp only [Preconnected, not_forall] at hdisc_zwu
  obtain ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, hnr_p⟩ := hdisc_zwu
  -- Step 3: Pick a component B of G - {z, w, u} disjoint from {x, y}.
  have hwx : w ≠ x := fun h ↦ hCsub (h ▸ hwC) (Or.inl rfl)
  have hwy : w ≠ y := fun h ↦ hCsub (h ▸ hwC) (Or.inr (Or.inl rfl))
  have hx_not_zw : x ∉ ({z, w} : Set V) := by
    rintro (rfl | rfl)
    · exact hzx rfl
    · exact hwx rfl
  have hy_not_zw : y ∉ ({z, w} : Set V) := by
    rintro (rfl | rfl)
    · exact hzy rfl
    · exact hwy rfl
  -- Pick a base vertex b₀ ∈ {z, w, u}ᶜ whose component in G - {z, w, u} avoids BOTH x and y!
  have hex_b₀ : ∃ (b₀ : ↥({z, w, u}ᶜ : Set V)),
      (∀ hx' : x ∈ ({z, w, u}ᶜ : Set V), ¬ (G.induce ({z, w, u}ᶜ : Set V)).Reachable b₀ ⟨x, hx'⟩) ∧
      (∀ hy' : y ∈ ({z, w, u}ᶜ : Set V),
        ¬ (G.induce ({z, w, u}ᶜ : Set V)).Reachable b₀ ⟨y, hy'⟩) := by
    by_cases hxu : x = u
    · -- x = u, so y ≠ u (since x ≠ y), hence y ∈ {z, w, u}ᶜ!
      have hy' : y ∈ ({z, w, u}ᶜ : Set V) := by
        rintro (rfl | rfl | rfl)
        · exact hzy rfl
        · exact hwy rfl
        · exact hxy.ne hxu
      by_cases hr1 : (G.induce ({z, w, u}ᶜ : Set V)).Reachable ⟨p₁, hp₁⟩ ⟨y, hy'⟩
      · refine ⟨⟨p₂, hp₂⟩, fun hx' ↦ (hx' (Or.inr (Or.inr hxu))).elim, fun _ hr2 ↦
          hnr_p (hr1.trans hr2.symm)⟩
      · refine ⟨⟨p₁, hp₁⟩, fun hx' ↦ (hx' (Or.inr (Or.inr hxu))).elim, fun _ hr2 ↦ hr1 hr2⟩
    · have hx' : x ∈ ({z, w, u}ᶜ : Set V) := by
        rintro (rfl | rfl | rfl)
        · exact hzx rfl
        · exact hwx rfl
        · exact hxu rfl
      by_cases hyu : y = u
      · by_cases hr1 : (G.induce ({z, w, u}ᶜ : Set V)).Reachable ⟨p₁, hp₁⟩ ⟨x, hx'⟩
        · refine ⟨⟨p₂, hp₂⟩, fun _ hr2 ↦ hnr_p (hr1.trans hr2.symm),
            fun hy' ↦ (hy' (Or.inr (Or.inr hyu))).elim⟩
        · refine ⟨⟨p₁, hp₁⟩, fun _ hr2 ↦ hr1 hr2,
            fun hy' ↦ (hy' (Or.inr (Or.inr hyu))).elim⟩
      · have hy' : y ∈ ({z, w, u}ᶜ : Set V) := by
          rintro (rfl | rfl | rfl)
          · exact hzy rfl
          · exact hwy rfl
          · exact hyu rfl
        have hxy_r : (G.induce ({z, w, u}ᶜ : Set V)).Reachable ⟨x, hx'⟩ ⟨y, hy'⟩ :=
          Adj.reachable hxy
        by_cases hr1 : (G.induce ({z, w, u}ᶜ : Set V)).Reachable ⟨p₁, hp₁⟩ ⟨x, hx'⟩
        · refine ⟨⟨p₂, hp₂⟩, fun _ hr2 ↦ hnr_p (hr1.trans hr2.symm),
            fun _ hr2 ↦ hnr_p (hr1.trans (hxy_r.trans hr2.symm))⟩
        · refine ⟨⟨p₁, hp₁⟩, fun _ hr2 ↦ hr1 hr2,
            fun _ hr2 ↦ hr1 (hr2.trans hxy_r.symm)⟩
  obtain ⟨b₀, hb₀x, hb₀y⟩ := hex_b₀
  let B : Set V :=
    {v : V | ∃ hv : v ∈ ({z, w, u}ᶜ : Set V), (G.induce ({z, w, u}ᶜ : Set V)).Reachable b₀ ⟨v, hv⟩}
  have hBne : B.Nonempty := ⟨b₀.val, b₀.property, Reachable.refl _⟩
  have hBsub : B ⊆ ({z, w, u}ᶜ : Set V) := fun _ ⟨hv, _⟩ ↦ hv
  have hxB : x ∉ B := fun ⟨hx', hr⟩ ↦ hb₀x hx' hr
  have hyB : y ∉ B := fun ⟨hy', hr⟩ ↦ hb₀y hy' hr
  have hBsep : ∀ ⦃a b : V⦄, G.Adj a b → a ∈ B → b ∈ ({z, w, u}ᶜ : Set V) \ B → False := by
    intro a b hab ⟨ha, hra⟩ ⟨hb, hbnB⟩
    exact hbnB ⟨hb, hra.trans (Adj.reachable (by exact hab))⟩
  -- Step 4: Show B ∩ D = ∅ (otherwise {z, u} separates B ∩ D from w!).
  have hBD_empty : B ∩ D = ∅ := by
    by_contra hne
    obtain ⟨b, hbB, hbD⟩ := Set.ne_empty_iff_nonempty.mp hne
    have hpre : (G.induce ({z, u}ᶜ : Set V)).Preconnected :=
      (isVertexConnected_iff.mp h3).2 (by
        rw [← (Set.toFinite _).cast_ncard_eq]
        have hle : ({z, u} : Set V).ncard ≤ 2 := (Set.ncard_insert_le z {u}).trans (by simp)
        exact_mod_cast (by omega : ({z, u} : Set V).ncard < 3))
    have hb_zu : b ∉ ({z, u} : Set V) := by
      have h := hBsub hbB
      rintro (rfl | rfl)
      · exact h (Or.inl rfl)
      · exact h (Or.inr (Or.inr rfl))
    have hw_zu : w ∉ ({z, u} : Set V) := by
      rintro (rfl | rfl)
      · exact hzw.ne rfl
      · exact huw rfl
    obtain ⟨p⟩ := hpre ⟨b, hb_zu⟩ ⟨w, hw_zu⟩
    obtain ⟨pG, hpGsup⟩ := walk_of_induce_pc p
    have hw_not_BD : w ∉ B ∩ D := fun ⟨_, hwD⟩ ↦ hwD.2 hwC
    obtain ⟨a', v', ha'BD, hv'BD, he⟩ :=
      exists_cross_edge_of_walk_pc (A := B ∩ D) pG ⟨hbB, hbD⟩ hw_not_BD
    have hadj : G.Adj a' v' := pG.adj_of_mem_edges he
    have hv'_zu : v' ∉ ({z, u} : Set V) := by
      have hsup := Walk.snd_mem_support_of_mem_edges pG he
      rw [hpGsup, List.mem_map] at hsup
      rcases hsup with ⟨⟨t, ht⟩, _, htv⟩
      exact htv ▸ ht
    have hv'_not_C : v' ∉ C := fun hvC ↦ hsepCD hadj.symm hvC ha'BD.2
    have hv'_not_w : v' ≠ w := fun h ↦ hv'_not_C (h ▸ hwC)
    have hv'_in_zwu : v' ∈ ({z, w, u}ᶜ : Set V) := by
      rintro (rfl | rfl | rfl)
      · exact hv'_zu (Or.inl rfl)
      · exact hv'_not_w rfl
      · exact hv'_zu (Or.inr rfl)
    have hv'_in_B : v' ∈ B := by
      by_contra hnotB
      exact hBsep hadj ha'BD.1 ⟨hv'_in_zwu, hnotB⟩
    have hv'_not_xy : v' ≠ x ∧ v' ≠ y := ⟨fun h ↦ hxB (h ▸ hv'_in_B), fun h ↦ hyB (h ▸ hv'_in_B)⟩
    have hv'_in_D : v' ∈ D := ⟨by
      rintro (rfl | rfl | rfl)
      · exact hv'_not_xy.1 rfl
      · exact hv'_not_xy.2 rfl
      · exact hv'_zu (Or.inl rfl), hv'_not_C⟩
    exact hv'BD ⟨hv'_in_B, hv'_in_D⟩
  -- Step 5: Therefore B ⊆ C and w ∈ C \ B, so B.ncard < C.ncard = kmin, contradicting minimality!
  have hBsubC : B ⊆ C := by
    intro v hvB
    by_contra hvC
    have hv_not_xyz : v ∈ ({x, y, z}ᶜ : Set V) := by
      rintro (rfl | rfl | rfl)
      · exact hxB hvB
      · exact hyB hvB
      · exact hBsub hvB (Or.inl rfl)
    have hmem : v ∈ B ∩ D := ⟨hvB, hv_not_xyz, hvC⟩
    rw [hBD_empty] at hmem
    exact hmem
  have hw_not_B : w ∉ B := fun hwB ↦ hBsub hwB (Or.inr (Or.inl rfl))
  have hBssubC : B ⊂ C := Set.ssubset_iff_subset_ne.mpr ⟨hBsubC, fun heq ↦ hw_not_B (heq ▸ hwC)⟩
  have hBlt : B.ncard < C.ncard := Set.ncard_lt_ncard hBssubC (Set.toFinite C)
  -- Check that (z, w, u, B) satisfies `Good B.ncard`!
  have hBcomp_ne : (({z, w, u}ᶜ : Set V) \ B).Nonempty := by
    by_cases hxu : x = u
    · have hy' : y ∈ ({z, w, u}ᶜ : Set V) := by
        rintro (rfl | rfl | rfl)
        · exact hzy rfl
        · exact hwy rfl
        · exact hxy.ne hxu
      exact ⟨y, hy', hyB⟩
    · have hx' : x ∈ ({z, w, u}ᶜ : Set V) := by
        rintro (rfl | rfl | rfl)
        · exact hzx rfl
        · exact hwx rfl
        · exact hxu rfl
      exact ⟨x, hx', hxB⟩
  have hgoodB : Good B.ncard :=
    ⟨z, w, u, B, hzw, huz, huw, hBne, hBsub, hBcomp_ne, hBsep, rfl⟩
  have hle := hmin_le B.ncard hgoodB
  omega

end ThomassenContractibleEdge

/-! ### 3. Cyclic-Order Kuratowski Obstructions and Contiguous-Arc Partition -/

section CyclicKuratowskiObstruction

variable {V : Type*}

/-- A list `L : List V` represents a simple cycle of `G` if it has length at least `3`, no
duplicate vertices, and consecutive elements (cyclically) are adjacent in `G`. -/
def IsCycleList (G : SimpleGraph V) (L : List V) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧
    ∀ i : Fin L.length,
      G.Adj L[i.val]
        (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

/-- Definitional expansion of `SimpleGraph.IsCycleList`. -/
theorem isCycleList_def (G : SimpleGraph V) (L : List V) :
    G.IsCycleList L = (3 ≤ L.length ∧ L.Nodup ∧
      ∀ i : Fin L.length,
        G.Adj L[i.val]
          (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) :=
  rfl

@[simp, grind =]
theorem isCycleList_iff {G : SimpleGraph V} {L : List V} :
    G.IsCycleList L ↔ 3 ≤ L.length ∧ L.Nodup ∧
      ∀ i : Fin L.length,
        G.Adj L[i.val]
          (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))) :=
  Iff.rfl

/-- Walk along a cycle list `L` forward by `k` steps from index `i₀`, staying strictly inside the
visited cyclic arc. -/
private lemma cycleList_arc_walk {G : SimpleGraph V} {L : List V} (hL : G.IsCycleList L)
    (i₀ : Fin L.length) (k : ℕ) (hk : k < L.length) :
    ∃ p : G.Walk L[i₀.val]
        (L[(i₀.val + k) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt))),
      p.IsPath ∧
      ∀ z : V, z ∈ p.support ↔
        ∃ t ≤ k, z = L[(i₀.val + t) % L.length]'(Nat.mod_lt _ (by omega)) := by
  obtain ⟨hlen, hnd, hadj⟩ := hL
  have hpos : 0 < L.length := by omega
  induction k with
  | zero =>
    have hmod : (i₀.val + 0) % L.length = i₀.val := Nat.mod_eq_of_lt i₀.isLt
    have hget : L[i₀.val] = L[(i₀.val + 0) % L.length]'(Nat.mod_lt _ hpos) := by
      congr 1; exact hmod.symm
    refine ⟨Walk.copy Walk.nil rfl hget,
      Walk.IsPath.mk' (by rw [Walk.support_copy]; exact Walk.IsPath.nil.support_nodup), fun z ↦ ?_⟩
    rw [Walk.support_copy, Walk.support_nil, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, le_rfl, hget⟩
    · rintro ⟨t, ht, rfl⟩
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0; exact hget.symm
  | succ k ih =>
    obtain ⟨p, hpp, hpsup⟩ := ih (by omega)
    let idx_k : Fin L.length := ⟨(i₀.val + k) % L.length, Nat.mod_lt _ hpos⟩
    have hstep : G.Adj L[idx_k.val]
        (L[(idx_k.val + 1) % L.length]'(Nat.mod_lt _ hpos)) := hadj idx_k
    have hmod_eq : (idx_k.val + 1) % L.length = (i₀.val + (k + 1)) % L.length := by
      simp [idx_k, Nat.add_assoc]
    have hstep' : G.Adj (L[(i₀.val + k) % L.length]'(Nat.mod_lt _ hpos))
        (L[(i₀.val + (k + 1)) % L.length]'(Nat.mod_lt _ hpos)) := by
      have h1 : L[(idx_k.val + 1) % L.length]'(Nat.mod_lt _ hpos) =
          L[(i₀.val + (k + 1)) % L.length]'(Nat.mod_lt _ hpos) := by congr 1
      rwa [← h1]
    let q : G.Walk L[i₀.val] (L[(i₀.val + (k + 1)) % L.length]'(Nat.mod_lt _ hpos)) :=
      p.append (Walk.cons hstep' Walk.nil)
    have hnot_in : L[(i₀.val + (k + 1)) % L.length]'(Nat.mod_lt _ hpos) ∉ p.support := by
      rw [hpsup]
      rintro ⟨t, htk, heq⟩
      have hidx_eq : (i₀.val + (k + 1)) % L.length = (i₀.val + t) % L.length :=
        (List.Nodup.getElem_inj_iff hnd).mp heq
      have hi₀ := i₀.isLt
      have h1 : (i₀.val + (k + 1)) % L.length =
          if i₀.val + (k + 1) < L.length then i₀.val + (k + 1)
          else i₀.val + (k + 1) - L.length := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
      have h2 : (i₀.val + t) % L.length =
          if i₀.val + t < L.length then i₀.val + t else i₀.val + t - L.length := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hidx_eq
      split_ifs at hidx_eq <;> omega
    have hqp : q.IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.nodup_append]
      refine ⟨hpp.support_nodup, List.nodup_singleton _, fun z hz w hw hzw ↦ ?_⟩
      subst hzw
      rw [List.mem_singleton] at hw
      subst hw
      exact hnot_in hz
    refine ⟨q, hqp, fun z ↦ ?_⟩
    rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_append, List.mem_singleton, hpsup]
    constructor
    · rintro (⟨t, htk, rfl⟩ | rfl)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨k + 1, le_rfl, rfl⟩
    · rintro ⟨t, htk, rfl⟩
      by_cases ht : t = k + 1
      · exact Or.inr (by subst ht; rfl)
      · exact Or.inl ⟨t, by omega, rfl⟩

/-- Arc walk between two strictly ordered indices `i < j` of a cycle list `L`. -/
private lemma cycleList_forward_arc {G : SimpleGraph V} {L : List V} (hL : G.IsCycleList L)
    {i j : Fin L.length} (hij : i < j) :
    ∃ p : G.Walk L[i.val] L[j.val], p.IsPath ∧
      ∀ z : V, z ∈ p.support ↔
        ∃ m : Fin L.length, i.val ≤ m.val ∧ m.val ≤ j.val ∧ z = L[m.val] := by
  have hi := i.isLt
  have hj := j.isLt
  have hijv : i.val < j.val := hij
  obtain ⟨p, hpp, hpsup⟩ := cycleList_arc_walk hL i (j.val - i.val) (by omega)
  have hmod : (i.val + (j.val - i.val)) % L.length = j.val := by
    have : i.val + (j.val - i.val) = j.val := by omega
    rw [this, Nat.mod_eq_of_lt hj]
  have hget : L[(i.val + (j.val - i.val)) % L.length]'(Nat.mod_lt _ (by omega)) = L[j.val] := by
    congr 1
  refine ⟨p.copy rfl hget,
    Walk.IsPath.mk' (by rw [Walk.support_copy]; exact hpp.support_nodup), fun z ↦ ?_⟩
  rw [Walk.support_copy, hpsup]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨i.val + t, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
    congr 1; exact Nat.mod_eq_of_lt (by omega)
  · rintro ⟨m, h1, h2, rfl⟩
    refine ⟨m.val - i.val, by omega, ?_⟩
    congr 1
    have hadd : i.val + (m.val - i.val) = m.val := by omega
    rw [hadd, Nat.mod_eq_of_lt m.isLt]

/-- Wrap-around arc walk from `j` forward through `0` back to `i` (`i < j`). -/
private lemma cycleList_wrap_arc {G : SimpleGraph V} {L : List V} (hL : G.IsCycleList L)
    {i j : Fin L.length} (hij : i < j) :
    ∃ p : G.Walk L[j.val] L[i.val], p.IsPath ∧
      ∀ z : V, z ∈ p.support ↔
        ∃ m : Fin L.length, (j.val ≤ m.val ∨ m.val ≤ i.val) ∧ z = L[m.val] := by
  have hi := i.isLt
  have hj := j.isLt
  have hijv : i.val < j.val := hij
  obtain ⟨p, hpp, hpsup⟩ := cycleList_arc_walk hL j (L.length - j.val + i.val) (by omega)
  have hmod : (j.val + (L.length - j.val + i.val)) % L.length = i.val := by
    have : j.val + (L.length - j.val + i.val) = L.length + i.val := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  have hget :
      L[(j.val + (L.length - j.val + i.val)) % L.length]'(Nat.mod_lt _ (by omega)) = L[i.val] := by
    congr 1
  refine ⟨p.copy rfl hget,
    Walk.IsPath.mk' (by rw [Walk.support_copy]; exact hpp.support_nodup), fun z ↦ ?_⟩
  rw [Walk.support_copy, hpsup]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨(j.val + t) % L.length, Nat.mod_lt _ (by omega)⟩, ?_, rfl⟩
    dsimp only
    by_cases hlt : j.val + t < L.length
    · left; rw [Nat.mod_eq_of_lt hlt]; omega
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · rintro ⟨m, h1 | h2, rfl⟩
    · refine ⟨m.val - j.val, by omega, ?_⟩
      congr 1
      have : j.val + (m.val - j.val) = m.val := by omega
      rw [this, Nat.mod_eq_of_lt m.isLt]
    · refine ⟨L.length - j.val + m.val, by omega, ?_⟩
      congr 1
      have : j.val + (L.length - j.val + m.val) = L.length + m.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt m.isLt]

private lemma single_edge_isPath {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (Walk.cons h Walk.nil).IsPath :=
  Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne])

/-- Three common neighbors of an adjacent pair `x ~ y` along a cycle `L` in `G - {x, y}` yield a
`K_5` topological minor in `G`. -/
private lemma isTopologicalMinor_completeGraph_fin5_of_three_common {G : SimpleGraph V}
    {L : List V} (hL : G.IsCycleList L) {x y : V} (hxy : G.Adj x y)
    (hxL : x ∉ L) (hyL : y ∉ L) {a b c : Fin L.length} (hab : a < b) (hbc : b < c)
    (hxa : G.Adj x L[a.val]) (hxb : G.Adj x L[b.val]) (hxc : G.Adj x L[c.val])
    (hya : G.Adj y L[a.val]) (hyb : G.Adj y L[b.val]) (hyc : G.Adj y L[c.val]) :
    IsTopologicalMinor (completeGraph (Fin 5)) G := by
  classical
  have hnd : L.Nodup := hL.2.1
  obtain ⟨pab, hpab_p, hpab_s⟩ := cycleList_forward_arc hL hab
  obtain ⟨pbc, hpbc_p, hpbc_s⟩ := cycleList_forward_arc hL hbc
  obtain ⟨pca, hpca_p, hpca_s⟩ := cycleList_wrap_arc hL (hab.trans hbc)
  let f : Fin 5 → V := fun i ↦ match i with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => y
    | ⟨2, _⟩ => L[a.val]
    | ⟨3, _⟩ => L[b.val]
    | ⟨4, _⟩ => L[c.val]
  have hf : Function.Injective f := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hfin : ∀ k < 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hfin i hi with rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin j hj with rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only [f] at hij
    all_goals first
      | rfl
      | exact (hxy.ne hij).elim
      | exact (hxy.ne hij.symm).elim
      | exact (hxL (by rw [hij]; exact List.getElem_mem _)).elim
      | exact (hxL (by rw [← hij]; exact List.getElem_mem _)).elim
      | exact (hyL (by rw [hij]; exact List.getElem_mem _)).elim
      | exact (hyL (by rw [← hij]; exact List.getElem_mem _)).elim
      | (have := (List.Nodup.getElem_inj_iff hnd).mp hij; omega)
  let edgeWalk : ∀ (u v : Fin 5), (completeGraph (Fin 5)).Adj u v → G.Walk (f u) (f v) :=
    fun u v h ↦ match u, v, h with
      | ⟨0, _⟩, ⟨1, _⟩, _ => Walk.cons hxy Walk.nil
      | ⟨0, _⟩, ⟨2, _⟩, _ => Walk.cons hxa Walk.nil
      | ⟨0, _⟩, ⟨3, _⟩, _ => Walk.cons hxb Walk.nil
      | ⟨0, _⟩, ⟨4, _⟩, _ => Walk.cons hxc Walk.nil
      | ⟨1, _⟩, ⟨0, _⟩, _ => Walk.cons hxy.symm Walk.nil
      | ⟨1, _⟩, ⟨2, _⟩, _ => Walk.cons hya Walk.nil
      | ⟨1, _⟩, ⟨3, _⟩, _ => Walk.cons hyb Walk.nil
      | ⟨1, _⟩, ⟨4, _⟩, _ => Walk.cons hyc Walk.nil
      | ⟨2, _⟩, ⟨0, _⟩, _ => Walk.cons hxa.symm Walk.nil
      | ⟨2, _⟩, ⟨1, _⟩, _ => Walk.cons hya.symm Walk.nil
      | ⟨2, _⟩, ⟨3, _⟩, _ => pab
      | ⟨2, _⟩, ⟨4, _⟩, _ => pca.reverse
      | ⟨3, _⟩, ⟨0, _⟩, _ => Walk.cons hxb.symm Walk.nil
      | ⟨3, _⟩, ⟨1, _⟩, _ => Walk.cons hyb.symm Walk.nil
      | ⟨3, _⟩, ⟨2, _⟩, _ => pab.reverse
      | ⟨3, _⟩, ⟨4, _⟩, _ => pbc
      | ⟨4, _⟩, ⟨0, _⟩, _ => Walk.cons hxc.symm Walk.nil
      | ⟨4, _⟩, ⟨1, _⟩, _ => Walk.cons hyc.symm Walk.nil
      | ⟨4, _⟩, ⟨2, _⟩, _ => pca
      | ⟨4, _⟩, ⟨3, _⟩, _ => pbc.reverse
      | ⟨0, _⟩, ⟨0, _⟩, h => (h rfl).elim
      | ⟨1, _⟩, ⟨1, _⟩, h => (h rfl).elim
      | ⟨2, _⟩, ⟨2, _⟩, h => (h rfl).elim
      | ⟨3, _⟩, ⟨3, _⟩, h => (h rfl).elim
      | ⟨4, _⟩, ⟨4, _⟩, h => (h rfl).elim
  have hnot_f_int : ∀ (w : Fin 5) (m : Fin L.length),
      f w = L[m.val] → m.val = a.val ∨ m.val = b.val ∨ m.val = c.val := by
    rintro ⟨w, hw⟩ m hm
    have hfin : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
    rcases hfin with rfl | rfl | rfl | rfl | rfl
    · dsimp only [f] at hm; exact (hxL (by rw [hm]; exact List.getElem_mem m.isLt)).elim
    · dsimp only [f] at hm; exact (hyL (by rw [hm]; exact List.getElem_mem m.isLt)).elim
    · exact Or.inl ((List.Nodup.getElem_inj_iff hnd).mp hm).symm
    · exact Or.inr (Or.inl ((List.Nodup.getElem_inj_iff hnd).mp hm).symm)
    · exact Or.inr (Or.inr ((List.Nodup.getElem_inj_iff hnd).mp hm).symm)
  have harc_mem_L : ∀ {u v : Fin 5} (h : (completeGraph (Fin 5)).Adj u v) (z : V),
      z ∈ (edgeWalk u v h).support → z = f u ∨ z = f v ∨
        (s(u, v) = s(2, 3) ∧
          ∃ m : Fin L.length, a.val < m.val ∧ m.val < b.val ∧ z = L[m.val]) ∨
        (s(u, v) = s(3, 4) ∧
          ∃ m : Fin L.length, b.val < m.val ∧ m.val < c.val ∧ z = L[m.val]) ∨
        (s(u, v) = s(4, 2) ∧
          ∃ m : Fin L.length, (c.val < m.val ∨ m.val < a.val) ∧ z = L[m.val]) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h z hz
    have hfin : ∀ k < 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hfin u hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin v hv with rfl | rfl | rfl | rfl | rfl
    all_goals try first
      | exact (h rfl).elim
      | (simp only [edgeWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz; exact hz.imp id Or.inl)
    · -- (2, 3) : pab
      dsimp only [edgeWalk] at hz
      rw [hpab_s] at hz; rcases hz with ⟨m, h1, h2, rfl⟩
      by_cases hma : m.val = a.val
      · exact Or.inl (by dsimp only [f]; congr 1)
      · by_cases hmb : m.val = b.val
        · exact Or.inr (Or.inl (by dsimp only [f]; congr 1))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, m, by omega, by omega, rfl⟩))
    · -- (2, 4) : pca.reverse
      dsimp only [edgeWalk] at hz
      rw [Walk.support_reverse, List.mem_reverse, hpca_s] at hz; rcases hz with ⟨m, h12, rfl⟩
      by_cases hma : m.val = a.val
      · exact Or.inl (by dsimp only [f]; congr 1)
      · by_cases hmc : m.val = c.val
        · exact Or.inr (Or.inl (by dsimp only [f]; congr 1))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, m,
            h12.imp (fun h' ↦ by omega) (fun h' ↦ by omega), rfl⟩)))
    · -- (3, 2) : pab.reverse
      dsimp only [edgeWalk] at hz
      rw [Walk.support_reverse, List.mem_reverse, hpab_s] at hz; rcases hz with ⟨m, h1, h2, rfl⟩
      by_cases hmb : m.val = b.val
      · exact Or.inl (by dsimp only [f]; congr 1)
      · by_cases hma : m.val = a.val
        · exact Or.inr (Or.inl (by dsimp only [f]; congr 1))
        · exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, m, by omega, by omega, rfl⟩))
    · -- (3, 4) : pbc
      dsimp only [edgeWalk] at hz
      rw [hpbc_s] at hz; rcases hz with ⟨m, h1, h2, rfl⟩
      by_cases hmb : m.val = b.val
      · exact Or.inl (by dsimp only [f]; congr 1)
      · by_cases hmc : m.val = c.val
        · exact Or.inr (Or.inl (by dsimp only [f]; congr 1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, m, by omega, by omega, rfl⟩)))
    · -- (4, 2) : pca
      dsimp only [edgeWalk] at hz
      rw [hpca_s] at hz; rcases hz with ⟨m, h12, rfl⟩
      by_cases hmc : m.val = c.val
      · exact Or.inl (by dsimp only [f]; congr 1)
      · by_cases hma : m.val = a.val
        · exact Or.inr (Or.inl (by dsimp only [f]; congr 1))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, m,
            h12.imp (fun h' ↦ by omega) (fun h' ↦ by omega), rfl⟩)))
    · -- (4, 3) : pbc.reverse
      dsimp only [edgeWalk] at hz
      rw [Walk.support_reverse, List.mem_reverse, hpbc_s] at hz; rcases hz with ⟨m, h1, h2, rfl⟩
      by_cases hmc : m.val = c.val
      · exact Or.inl (by dsimp only [f]; congr 1)
      · by_cases hmb : m.val = b.val
        · exact Or.inr (Or.inl (by dsimp only [f]; congr 1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, m, by omega, by omega, rfl⟩)))
  have havoid_aux : ∀ ⦃u v : Fin 5⦄ (h : (completeGraph (Fin 5)).Adj u v) (w : Fin 5),
      f w ∈ (edgeWalk u v h).support → f w = f u ∨ f w = f v := by
    intro u v h w hw
    rcases harc_mem_L h (f w) hw with h1 | h2 | ⟨_, m, h1, h2, hm⟩ |
        ⟨_, m, h1, h2, hm⟩ | ⟨_, m, h12, hm⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso; rcases hnot_f_int w m hm with h' | h' | h' <;> omega
    · exfalso; rcases hnot_f_int w m hm with h' | h' | h' <;> omega
    · exfalso; rcases hnot_f_int w m hm with h' | h' | h' <;> rcases h12 with h'' | h'' <;> omega
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf edgeWalk ?_
    (fun u v h w hw ↦ (havoid_aux h w hw).imp (fun h' ↦ hf h') (fun h' ↦ hf h')) ?_⟩
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    have hfin : ∀ k < 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hfin u hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases hfin v hv with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (h rfl).elim
      | exact single_edge_isPath _
      | exact hpab_p
      | exact hpab_p.reverse
      | exact hpbc_p
      | exact hpbc_p.reverse
      | exact hpca_p
      | exact hpca_p.reverse
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rcases harc_mem_L h₁ z hz₁ with rfl | rfl | ⟨he1, m₁, ha1, hb1, rfl⟩ |
        ⟨he1, m₁, hb1, hc1, rfl⟩ | ⟨he1, m₁, hca1, rfl⟩
    · exact ⟨Or.inl rfl, havoid_aux h₂ u₁ hz₂⟩
    · exact ⟨Or.inr rfl, havoid_aux h₂ v₁ hz₂⟩
    · rcases harc_mem_L h₂ L[m₁.val] hz₂ with h2 | h2 | ⟨he2, m₂, _, _, _⟩ |
          ⟨he2, m₂, hb2, hc2, hm⟩ | ⟨he2, m₂, hca2, hm⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ u₂ (h2 ▸ hz₁), Or.inl h2⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ v₂ (h2 ▸ hz₁), Or.inr h2⟩
      · exact (hne (he1.trans he2.symm)).elim
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hca2 with h' | h' <;> omega
    · rcases harc_mem_L h₂ L[m₁.val] hz₂ with h2 | h2 | ⟨he2, m₂, ha2, hb2, hm⟩ |
          ⟨he2, m₂, _, _, _⟩ | ⟨he2, m₂, hca2, hm⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ u₂ (h2 ▸ hz₁), Or.inl h2⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ v₂ (h2 ▸ hz₁), Or.inr h2⟩
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; omega
      · exact (hne (he1.trans he2.symm)).elim
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hca2 with h' | h' <;> omega
    · rcases harc_mem_L h₂ L[m₁.val] hz₂ with h2 | h2 | ⟨he2, m₂, ha2, hb2, hm⟩ |
          ⟨he2, m₂, hb2, hc2, hm⟩ | ⟨he2, m₂, _, _⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ u₂ (h2 ▸ hz₁), Or.inl h2⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ v₂ (h2 ▸ hz₁), Or.inr h2⟩
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hca1 with h' | h' <;> omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hca1 with h' | h' <;> omega
      · exact (hne (he1.trans he2.symm)).elim

/-- An alternating quadruple `a < b < c < d` of neighbors of an adjacent pair `x ~ y` along a cycle
`L` in `G - {x, y}` yields a `K_{3,3}` topological minor in `G`. -/
private lemma isTopologicalMinor_completeBipartiteGraph_fin3_of_alternating {G : SimpleGraph V}
    {L : List V} (hL : G.IsCycleList L) {x y : V} (hxy : G.Adj x y)
    (hxL : x ∉ L) (hyL : y ∉ L) {a b c d : Fin L.length}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hxa : G.Adj x L[a.val]) (hxc : G.Adj x L[c.val])
    (hyb : G.Adj y L[b.val]) (hyd : G.Adj y L[d.val]) :
    IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  classical
  have hnd : L.Nodup := hL.2.1
  obtain ⟨pab, hpab_p, hpab_s⟩ := cycleList_forward_arc hL hab
  obtain ⟨pbc, hpbc_p, hpbc_s⟩ := cycleList_forward_arc hL hbc
  obtain ⟨pcd, hpcd_p, hpcd_s⟩ := cycleList_forward_arc hL hcd
  obtain ⟨pda, hpda_p, hpda_s⟩ := cycleList_wrap_arc hL ((hab.trans hbc).trans hcd)
  let fL : Fin 3 → V := fun i ↦ match i with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => L[b.val]
    | ⟨2, _⟩ => L[d.val]
  let fR : Fin 3 → V := fun j ↦ match j with
    | ⟨0, _⟩ => y
    | ⟨1, _⟩ => L[a.val]
    | ⟨2, _⟩ => L[c.val]
  let f : Fin 3 ⊕ Fin 3 → V := Sum.elim fL fR
  have hf : Function.Injective f := by
    have hfin3 : ∀ k < 3, k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) hs <;>
      rcases hfin3 i hi with rfl | rfl | rfl <;> rcases hfin3 j hj with rfl | rfl | rfl
    all_goals dsimp only [f, Sum.elim, fL, fR] at hs
    all_goals first
      | rfl
      | exact (hxy.ne hs).elim
      | exact (hxy.ne hs.symm).elim
      | exact (hxL (by rw [hs]; exact List.getElem_mem _)).elim
      | exact (hxL (by rw [← hs]; exact List.getElem_mem _)).elim
      | exact (hyL (by rw [hs]; exact List.getElem_mem _)).elim
      | exact (hyL (by rw [← hs]; exact List.getElem_mem _)).elim
      | (have := (List.Nodup.getElem_inj_iff hnd).mp hs; omega)
  let edgeLR : ∀ (i j : Fin 3), G.Walk (fL i) (fR j) := fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Walk.cons hxy Walk.nil
    | ⟨0, _⟩, ⟨1, _⟩ => Walk.cons hxa Walk.nil
    | ⟨0, _⟩, ⟨2, _⟩ => Walk.cons hxc Walk.nil
    | ⟨1, _⟩, ⟨0, _⟩ => Walk.cons hyb.symm Walk.nil
    | ⟨1, _⟩, ⟨1, _⟩ => pab.reverse
    | ⟨1, _⟩, ⟨2, _⟩ => pbc
    | ⟨2, _⟩, ⟨0, _⟩ => Walk.cons hyd.symm Walk.nil
    | ⟨2, _⟩, ⟨1, _⟩ => pda
    | ⟨2, _⟩, ⟨2, _⟩ => pcd.reverse
  let edgeWalk : ∀ (u v : Fin 3 ⊕ Fin 3),
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v → G.Walk (f u) (f v) := fun u v h ↦
    match u, v, h with
    | Sum.inl i, Sum.inr j, _ => edgeLR i j
    | Sum.inr j, Sum.inl i, _ => (edgeLR i j).reverse
    | Sum.inl _, Sum.inl _, h => (by simp [completeBipartiteGraph_adj] at h)
    | Sum.inr _, Sum.inr _, h => (by simp [completeBipartiteGraph_adj] at h)
  have hedgeLR_path : ∀ i j : Fin 3, (edgeLR i j).IsPath := by
    have hfin3 : ∀ k < 3, k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hfin3 i hi with rfl | rfl | rfl <;> rcases hfin3 j hj with rfl | rfl | rfl
    all_goals first
      | exact single_edge_isPath _
      | exact hpab_p.reverse
      | exact hpbc_p
      | exact hpda_p
      | exact hpcd_p.reverse
  have hedgeLR_mem : ∀ (i j : Fin 3) (z : V), z ∈ (edgeLR i j).support →
      z = fL i ∨ z = fR j ∨
        (i = 1 ∧ j = 1 ∧ ∃ m : Fin L.length, a.val < m.val ∧ m.val < b.val ∧ z = L[m.val]) ∨
        (i = 1 ∧ j = 2 ∧ ∃ m : Fin L.length, b.val < m.val ∧ m.val < c.val ∧ z = L[m.val]) ∨
        (i = 2 ∧ j = 2 ∧ ∃ m : Fin L.length, c.val < m.val ∧ m.val < d.val ∧ z = L[m.val]) ∨
        (i = 2 ∧ j = 1 ∧ ∃ m : Fin L.length, (d.val < m.val ∨ m.val < a.val) ∧ z = L[m.val]) := by
    have hfin3 : ∀ k < 3, k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rintro ⟨i, hi⟩ ⟨j, hj⟩ z hz
    rcases hfin3 i hi with rfl | rfl | rfl <;> rcases hfin3 j hj with rfl | rfl | rfl
    all_goals try (simp only [edgeLR, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz; exact hz.imp id Or.inl)
    · dsimp only [edgeLR] at hz
      rw [Walk.support_reverse, List.mem_reverse, hpab_s] at hz; rcases hz with ⟨m, h1, h2, rfl⟩
      by_cases hmb : m.val = b.val
      · exact Or.inl (by dsimp only [fL]; congr 1)
      · by_cases hma : m.val = a.val
        · exact Or.inr (Or.inl (by dsimp only [fR]; congr 1))
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, m, by omega, by omega, rfl⟩))
    · dsimp only [edgeLR] at hz
      rw [hpbc_s] at hz; rcases hz with ⟨m, h1, h2, rfl⟩
      by_cases hmb : m.val = b.val
      · exact Or.inl (by dsimp only [fL]; congr 1)
      · by_cases hmc : m.val = c.val
        · exact Or.inr (Or.inl (by dsimp only [fR]; congr 1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, m, by omega, by omega, rfl⟩)))
    · dsimp only [edgeLR] at hz
      rw [hpda_s] at hz; rcases hz with ⟨m, h12, rfl⟩
      by_cases hmd : m.val = d.val
      · exact Or.inl (by dsimp only [fL]; congr 1)
      · by_cases hma : m.val = a.val
        · exact Or.inr (Or.inl (by dsimp only [fR]; congr 1))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, m,
            h12.imp (fun h' ↦ by omega) (fun h' ↦ by omega), rfl⟩))))
    · dsimp only [edgeLR] at hz
      rw [Walk.support_reverse, List.mem_reverse, hpcd_s] at hz; rcases hz with ⟨m, h1, h2, rfl⟩
      by_cases hmd : m.val = d.val
      · exact Or.inl (by dsimp only [fL]; congr 1)
      · by_cases hmc : m.val = c.val
        · exact Or.inr (Or.inl (by dsimp only [fR]; congr 1))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, m, by omega, by omega, rfl⟩))))
  have harc_mem : ∀ {u v : Fin 3 ⊕ Fin 3} (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v)
      (z : V), z ∈ (edgeWalk u v h).support → z = f u ∨ z = f v ∨
        (s(u, v) = s(Sum.inl 1, Sum.inr 1) ∧
          ∃ m : Fin L.length, a.val < m.val ∧ m.val < b.val ∧ z = L[m.val]) ∨
        (s(u, v) = s(Sum.inl 1, Sum.inr 2) ∧
          ∃ m : Fin L.length, b.val < m.val ∧ m.val < c.val ∧ z = L[m.val]) ∨
        (s(u, v) = s(Sum.inl 2, Sum.inr 2) ∧
          ∃ m : Fin L.length, c.val < m.val ∧ m.val < d.val ∧ z = L[m.val]) ∨
        (s(u, v) = s(Sum.inl 2, Sum.inr 1) ∧
          ∃ m : Fin L.length, (d.val < m.val ∨ m.val < a.val) ∧ z = L[m.val]) := by
    rintro (i | j) (j' | i') h z hz
    · exact (by simp [completeBipartiteGraph_adj] at h)
    · rcases hedgeLR_mem i i' z hz with h1 | h2 | ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ |
          ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hm⟩))))
    · dsimp only [edgeWalk] at hz
      have hz' : z ∈ (edgeLR j' j).reverse.support := hz
      rw [Walk.support_reverse, List.mem_reverse] at hz'
      rcases hedgeLR_mem j' j z hz' with h1 | h2 | ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ |
          ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hm⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, hm⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, hm⟩))))
    · exact (by simp [completeBipartiteGraph_adj] at h)
  have hnot_f_int : ∀ (w : Fin 3 ⊕ Fin 3) (m : Fin L.length),
      f w = L[m.val] → m.val = a.val ∨ m.val = b.val ∨ m.val = c.val ∨ m.val = d.val := by
    have hfin3 : ∀ k < 3, k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rintro (⟨i, hi⟩ | ⟨i, hi⟩) m hm <;> rcases hfin3 i hi with rfl | rfl | rfl
    · dsimp only [f, Sum.elim, fL] at hm
      exact (hxL (by rw [hm]; exact List.getElem_mem m.isLt)).elim
    · exact Or.inr (Or.inl ((List.Nodup.getElem_inj_iff hnd).mp hm).symm)
    · exact Or.inr (Or.inr (Or.inr ((List.Nodup.getElem_inj_iff hnd).mp hm).symm))
    · dsimp only [f, Sum.elim, fR] at hm
      exact (hyL (by rw [hm]; exact List.getElem_mem m.isLt)).elim
    · exact Or.inl ((List.Nodup.getElem_inj_iff hnd).mp hm).symm
    · exact Or.inr (Or.inr (Or.inl ((List.Nodup.getElem_inj_iff hnd).mp hm).symm))
  have havoid_aux : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄ (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v)
      (w : Fin 3 ⊕ Fin 3), f w ∈ (edgeWalk u v h).support → f w = f u ∨ f w = f v := by
    intro u v h w hw
    rcases harc_mem h (f w) hw with h1 | h2 | ⟨_, m, h1, h2, hm⟩ | ⟨_, m, h1, h2, hm⟩ |
        ⟨_, m, h1, h2, hm⟩ | ⟨_, m, h12, hm⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso; rcases hnot_f_int w m hm with h' | h' | h' | h' <;> omega
    · exfalso; rcases hnot_f_int w m hm with h' | h' | h' | h' <;> omega
    · exfalso; rcases hnot_f_int w m hm with h' | h' | h' | h' <;> omega
    · exfalso
      rcases hnot_f_int w m hm with h' | h' | h' | h' <;> rcases h12 with h'' | h'' <;> omega
  refine ⟨f, IsTopologicalMinorModel.of_unsymmetrized hf edgeWalk ?_ (fun u v h w hw ↦
    (havoid_aux h w hw).imp (fun h' ↦ hf h') (fun h' ↦ hf h')) ?_⟩
  · rintro (i | j) (j' | i') h
    · exact (by simp [completeBipartiteGraph_adj] at h)
    · exact hedgeLR_path i i'
    · exact (hedgeLR_path j' j).reverse
    · exact (by simp [completeBipartiteGraph_adj] at h)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rcases harc_mem h₁ z hz₁ with rfl | rfl | ⟨he1, m₁, ha1, hb1, rfl⟩ |
        ⟨he1, m₁, hb1, hc1, rfl⟩ | ⟨he1, m₁, hc1, hd1, rfl⟩ | ⟨he1, m₁, hda1, rfl⟩
    · exact ⟨Or.inl rfl, havoid_aux h₂ u₁ hz₂⟩
    · exact ⟨Or.inr rfl, havoid_aux h₂ v₁ hz₂⟩
    · rcases harc_mem h₂ L[m₁.val] hz₂ with h2 | h2 | ⟨he2, m₂, _, _, _⟩ |
          ⟨he2, m₂, hb2, hc2, hm⟩ | ⟨he2, m₂, hc2, hd2, hm⟩ | ⟨he2, m₂, hda2, hm⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ u₂ (h2 ▸ hz₁), Or.inl h2⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ v₂ (h2 ▸ hz₁), Or.inr h2⟩
      · exact (hne (he1.trans he2.symm)).elim
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hda2 with h' | h' <;> omega
    · rcases harc_mem h₂ L[m₁.val] hz₂ with h2 | h2 | ⟨he2, m₂, ha2, hb2, hm⟩ |
          ⟨he2, m₂, _, _, _⟩ | ⟨he2, m₂, hc2, hd2, hm⟩ | ⟨he2, m₂, hda2, hm⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ u₂ (h2 ▸ hz₁), Or.inl h2⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ v₂ (h2 ▸ hz₁), Or.inr h2⟩
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; omega
      · exact (hne (he1.trans he2.symm)).elim
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hda2 with h' | h' <;> omega
    · rcases harc_mem h₂ L[m₁.val] hz₂ with h2 | h2 | ⟨he2, m₂, ha2, hb2, hm⟩ |
          ⟨he2, m₂, hb2, hc2, hm⟩ | ⟨he2, m₂, _, _, _⟩ | ⟨he2, m₂, hda2, hm⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ u₂ (h2 ▸ hz₁), Or.inl h2⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ v₂ (h2 ▸ hz₁), Or.inr h2⟩
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; omega
      · exact (hne (he1.trans he2.symm)).elim
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hda2 with h' | h' <;> omega
    · rcases harc_mem h₂ L[m₁.val] hz₂ with h2 | h2 | ⟨he2, m₂, ha2, hb2, hm⟩ |
          ⟨he2, m₂, hb2, hc2, hm⟩ | ⟨he2, m₂, hc2, hd2, hm⟩ | ⟨he2, m₂, _, _⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ u₂ (h2 ▸ hz₁), Or.inl h2⟩
      · exact ⟨by rw [h2]; exact havoid_aux h₁ v₂ (h2 ▸ hz₁), Or.inr h2⟩
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hda1 with h' | h' <;> omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hda1 with h' | h' <;> omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hm; rcases hda1 with h' | h' <;> omega
      · exact (hne (he1.trans he2.symm)).elim

/-- Pure combinatorial contiguous-arc partition lemma on `Fin d`: if `X, Y : Finset (Fin d)`
cover `Fin d`, each has size at least `2`, they have no `3` common elements, and they contain no
alternating quadruple `a < b < c < d'`, then one of `X` or `Y` is a contiguous non-wrapping
interval `[p, q]` (`p < q`) whose open interior `(p, q)` is disjoint from the other set. -/
private lemma exists_contiguous_interval_of_no_alt {d : ℕ} {X Y : Finset (Fin d)}
    (hcover : ∀ i : Fin d, i ∈ X ∨ i ∈ Y) (hX2 : 2 ≤ X.card) (hY2 : 2 ≤ Y.card)
    (hno3 : ∀ a b c : Fin d, a < b → b < c → a ∈ X → a ∈ Y → b ∈ X → b ∈ Y → c ∈ X → c ∈ Y → False)
    (hnoAlt : ∀ a b c e : Fin d, a < b → b < c → c < e →
      ((a ∈ X ∧ c ∈ X ∧ b ∈ Y ∧ e ∈ Y) ∨ (a ∈ Y ∧ c ∈ Y ∧ b ∈ X ∧ e ∈ X)) → False) :
    (∃ p q : Fin d, p < q ∧ (∀ i : Fin d, i ∈ X ↔ p ≤ i ∧ i ≤ q) ∧
      (∀ i : Fin d, p < i → i < q → i ∉ Y)) ∨
    (∃ p q : Fin d, p < q ∧ (∀ i : Fin d, i ∈ Y ↔ p ≤ i ∧ i ≤ q) ∧
      (∀ i : Fin d, p < i → i < q → i ∉ X)) := by
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  let pX : Fin d := X.min' hXne
  let qX : Fin d := X.max' hXne
  let pY : Fin d := Y.min' hYne
  let qY : Fin d := Y.max' hYne
  have hpX : pX ∈ X := Finset.min'_mem X hXne
  have hqX : qX ∈ X := Finset.max'_mem X hXne
  have hpY : pY ∈ Y := Finset.min'_mem Y hYne
  have hqY : qY ∈ Y := Finset.max'_mem Y hYne
  have hpXqX : pX < qX := by
    by_contra hle
    have hle' : qX ≤ pX := not_lt.mp hle
    have hsub : X ⊆ {pX} := fun i hi ↦ by
      rw [Finset.mem_singleton]
      exact le_antisymm ((Finset.le_max' X i hi).trans hle') (Finset.min'_le X i hi)
    have h1 := Finset.card_le_card hsub
    simp at h1; omega
  have hpYqY : pY < qY := by
    by_contra hle
    have hle' : qY ≤ pY := not_lt.mp hle
    have hsub : Y ⊆ {pY} := fun i hi ↦ by
      rw [Finset.mem_singleton]
      exact le_antisymm ((Finset.le_max' Y i hi).trans hle') (Finset.min'_le Y i hi)
    have h1 := Finset.card_le_card hsub
    simp at h1; omega
  by_cases hY_in : ∃ b ∈ Y, pX < b ∧ b < qX
  · obtain ⟨b, hbY, hpXb, hbqX⟩ := hY_in
    -- Every y ∈ Y must lie in [pX, qX] (otherwise alternates with pX, b, qX).
    have hY_sub : ∀ y ∈ Y, pX ≤ y ∧ y ≤ qX := fun y hy ↦ by
      constructor
      · by_contra hlt
        exact hnoAlt y pX b qX (not_le.mp hlt) hpXb hbqX (Or.inr ⟨hy, hbY, hpX, hqX⟩)
      · by_contra hlt
        exact hnoAlt pX b qX y hpXb hbqX (not_le.mp hlt) (Or.inl ⟨hpX, hqX, hbY, hy⟩)
    have hpXpY : pX ≤ pY := (hY_sub pY hpY).1
    have hqYqX : qY ≤ qX := (hY_sub qY hqY).2
    -- Now NO a ∈ X can lie strictly in (pY, qY)!
    have hno_X_in : ∀ a : Fin d, pY < a → a < qY → a ∉ X := by
      intro a hpYa haqY haX
      by_cases h1 : pX < pY
      · exact hnoAlt pX pY a qY h1 hpYa haqY (Or.inl ⟨hpX, haX, hpY, hqY⟩)
      · have hpEq : pX = pY := le_antisymm hpXpY (not_lt.mp h1)
        by_cases h2 : qY < qX
        · exact hnoAlt pY a qY qX hpYa haqY h2 (Or.inr ⟨hpY, hqY, haX, hqX⟩)
        · have hqEq : qY = qX := le_antisymm hqYqX (not_lt.mp h2)
          rcases lt_trichotomy a b with hab | rfl | hba
          · exact hnoAlt pY a b qX hpYa hab hbqX (Or.inr ⟨hpY, hbY, haX, hqX⟩)
          · exact hno3 pX a qX hpXb hbqX hpX (hpEq ▸ hpY) haX hbY hqX (hqEq ▸ hqY)
          · exact hnoAlt pX b a qY hpXb hba haqY (Or.inl ⟨hpX, haX, hbY, hqY⟩)
    right
    refine ⟨pY, qY, hpYqY, fun i ↦ ?_, hno_X_in⟩
    constructor
    · intro hi; exact ⟨Finset.min'_le Y i hi, Finset.le_max' Y i hi⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact hpY
      · rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact hqY
        · exact (hcover i).resolve_left (hno_X_in i h1' h2')
  · push Not at hY_in
    have hno_Y_in : ∀ i : Fin d, pX < i → i < qX → i ∉ Y := fun i h1 h2 hiY ↦
      (not_lt.mpr (hY_in i hiY h1)) h2
    left
    refine ⟨pX, qX, hpXqX, fun i ↦ ?_, hno_Y_in⟩
    constructor
    · intro hi; exact ⟨Finset.min'_le X i hi, Finset.le_max' X i hi⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact hpX
      · rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact hqX
        · exact (hcover i).resolve_right (hno_Y_in i h1' h2')

/-- **Cyclic-Order Contiguous-Arc Theorem for Kuratowski-Planar Graphs**:
Given an edge `x ~ y` in a Kuratowski-planar graph `G` and a cycle `L` in `G - {x, y}` visiting
distinct vertices `L[idx 0], …, L[idx (d-1)]` in strictly increasing cyclic order (`d ≥ 3`) that
cover `N_G(x) \ {y}` and `N_G(y) \ {x}` (each of cardinality at least `2`), one of the two neighbor
sets forms a contiguous non-wrapping interval `[p, q]` (`p < q`) whose open interior `(p, q)` is
disjoint from the other neighbor set. -/
theorem exists_contiguous_arc_partition_of_isKuratowskiPlanar {G : SimpleGraph V}
    (hK : G.IsKuratowskiPlanar) {L : List V} (hL : G.IsCycleList L)
    {x y : V} (hxy : G.Adj x y) (hxL : x ∉ L) (hyL : y ∉ L)
    {d : ℕ} (idx : Fin d → Fin L.length) (hmono : StrictMono idx)
    (hcover : ∀ i : Fin d, G.Adj x L[(idx i).val] ∨ G.Adj y L[(idx i).val])
    (hX2 : 2 ≤ ({i : Fin d | G.Adj x L[(idx i).val]} : Set (Fin d)).ncard)
    (hY2 : 2 ≤ ({i : Fin d | G.Adj y L[(idx i).val]} : Set (Fin d)).ncard) :
    (∃ p q : Fin d, p < q ∧
      (∀ i : Fin d, G.Adj x L[(idx i).val] ↔ p ≤ i ∧ i ≤ q) ∧
      (∀ i : Fin d, p < i → i < q → ¬ G.Adj y L[(idx i).val])) ∨
    (∃ p q : Fin d, p < q ∧
      (∀ i : Fin d, G.Adj y L[(idx i).val] ↔ p ≤ i ∧ i ≤ q) ∧
      (∀ i : Fin d, p < i → i < q → ¬ G.Adj x L[(idx i).val])) := by
  classical
  let X : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ G.Adj x L[(idx i).val])
  let Y : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ G.Adj y L[(idx i).val])
  have hXcard : X.card = ({i : Fin d | G.Adj x L[(idx i).val]} : Set (Fin d)).ncard := by
    rw [← Set.ncard_coe_finset X]
    congr 1; ext i; simp [X]
  have hYcard : Y.card = ({i : Fin d | G.Adj y L[(idx i).val]} : Set (Fin d)).ncard := by
    rw [← Set.ncard_coe_finset Y]
    congr 1; ext i; simp [Y]
  have hres := exists_contiguous_interval_of_no_alt (X := X) (Y := Y)
    (fun i ↦ by simpa [X, Y] using hcover i)
    (by omega) (by omega)
    (fun a b c hab hbc hax hay hbx hby hcx hcy ↦ by
      simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hax hay hbx hby hcx hcy
      exact hK.1 (isTopologicalMinor_completeGraph_fin5_of_three_common hL hxy hxL hyL
        (hmono hab) (hmono hbc) hax hbx hcx hay hby hcy))
    (fun a b c e hab hbc hce hor ↦ by
      simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hor
      rcases hor with ⟨hax, hcx, hby, hey⟩ | ⟨hay, hcy, hbx, hex⟩
      · exact hK.2 (isTopologicalMinor_completeBipartiteGraph_fin3_of_alternating hL hxy hxL hyL
          (hmono hab) (hmono hbc) (hmono hce) hax hcx hby hey)
      · exact hK.2 (isTopologicalMinor_completeBipartiteGraph_fin3_of_alternating hL hxy.symm
          hyL hxL (hmono hab) (hmono hbc) (hmono hce) hay hcy hbx hex))
  simpa [X, Y] using hres

end CyclicKuratowskiObstruction

end SimpleGraph
