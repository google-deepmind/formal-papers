module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessMenger

/-!
# Canonical Tutte Torsos and Torso Graphs

This module constructs the canonical Tutte torsos of a locally finite 2-vertex-connected graph as
maximal sets unseparated by any Tutte pair, equips each torso `B` with its virtual-edge graph
`G.torsoGraph B`, proves that each torso contains at least three vertices, characterizes the
connected components of `G - B` by their bounding Tutte pairs, and proves that `G.torsoGraph B` is
a locally finite minor of `G` (hence Wagner-planar when `G` is Wagner-planar) with exact
separation equivalence to `G`.

## Main declarations

* `SimpleGraph.sepComp`, `SimpleGraph.IsUnseparated`, `SimpleGraph.IsTorso`,
  `SimpleGraph.exists_isTorso_superset`, `SimpleGraph.IsTorso.exists_three`,
  `SimpleGraph.IsTorso.exists_tuttePair_of_notMem`: canonical Tutte torsos and characterization of
  components of `G - B`.
* `SimpleGraph.torsoGraph`, `SimpleGraph.Iso.torsoGraph`, `SimpleGraph.locallyFiniteTorsoGraph`,
  `SimpleGraph.isMinor_torsoGraph`, `SimpleGraph.IsWagnerPlanar.torsoGraph`,
  `SimpleGraph.torsoGraph_reachable_iff`: torso graph construction, local finiteness, minor
  heredity, and separation equivalence.
-/

@[expose] public section

namespace SimpleGraph

universe u

section TorsoBasics

variable {V : Type u}

/-- Helper: every nonempty finite set equipped with a strict partial order (irreflexive and
transitive relation on the set) has a maximal element. -/
lemma exists_maximal_of_strictOrder {α : Type*} {W : Set α} (hfin : W.Finite) (hne : W.Nonempty)
    (r : α → α → Prop) (hirr : ∀ x ∈ W, ¬ r x x)
    (htrans : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, r x y → r y z → r x z) :
    ∃ m ∈ W, ∀ y ∈ W, ¬ r m y := by
  classical
  have hmain : ∀ n (F : Finset α), F.card = n → F.Nonempty → (↑F : Set α) ⊆ W →
      ∃ m ∈ F, ∀ y ∈ F, ¬ r m y := by
    intro n
    induction n with
    | zero =>
      intro F hcard hneF _
      exact absurd (Finset.card_pos.mpr hneF) (by omega)
    | succ k ih =>
      intro F hcard hneF hsub
      obtain ⟨a, haF⟩ := hneF
      let F' := F.erase a
      by_cases hF' : F'.Nonempty
      · have hcard' : F'.card = k := by
          have h1 : F'.card = F.card - 1 := Finset.card_erase_of_mem haF
          omega
        have hsub' : (↑F' : Set α) ⊆ W := fun x hx ↦
          hsub (Finset.mem_of_mem_erase hx)
        obtain ⟨m, hmF', hmmax⟩ := ih F' hcard' hF' hsub'
        by_cases hma : r m a
        · refine ⟨a, haF, fun y hyF hay ↦ ?_⟩
          by_cases hya : y = a
          · exact hirr a (hsub haF) (hya ▸ hay)
          · have hyF' : y ∈ F' := Finset.mem_erase.mpr ⟨hya, hyF⟩
            exact hmmax y hyF' (htrans m (hsub' hmF') a (hsub haF) y (hsub' hyF') hma hay)
        · refine ⟨m, Finset.mem_of_mem_erase hmF', fun y hyF hmy ↦ ?_⟩
          by_cases hya : y = a
          · exact hma (hya ▸ hmy)
          · exact hmmax y (Finset.mem_erase.mpr ⟨hya, hyF⟩) hmy
      · rw [Finset.not_nonempty_iff_eq_empty] at hF'
        refine ⟨a, haF, fun y hyF hay ↦ ?_⟩
        have hya : y = a := by
          by_contra hne'
          have : y ∈ F' := Finset.mem_erase.mpr ⟨hne', hyF⟩
          rw [hF'] at this
          exact Finset.notMem_empty y this
        exact hirr a (hsub haF) (hya ▸ hay)
  obtain ⟨m, hmF, hmax⟩ := hmain hfin.toFinset.card hfin.toFinset rfl
    (hfin.toFinset_nonempty.mpr hne) (fun x hx ↦ hfin.mem_toFinset.mp hx)
  exact ⟨m, hfin.mem_toFinset.mp hmF, fun y hy ↦ hmax y (hfin.mem_toFinset.mpr hy)⟩

/-- In a 2-vertex-connected graph, every vertex has a neighbor distinct from any given vertex
`v`. -/
lemma IsVertexConnected.exists_neighbor_ne {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    (u v : V) : ∃ w : V, w ≠ v ∧ G.Adj u w := by
  have hex3 : ∃ z : V, z ≠ u ∧ z ≠ v := by
    by_contra hno
    push Not at hno
    have hsub : (Set.univ : Set V) ⊆ ({u, v} : Set V) := fun z _ ↦ by
      by_cases hzu : z = u
      · exact Or.inl hzu
      · exact Or.inr (hno z hzu)
    have hfin2 : ({u, v} : Set V).Finite := (Set.finite_singleton u).union (Set.finite_singleton v)
    have hVfin : Finite V := Set.finite_univ_iff.mp (hfin2.subset hsub)
    have h3 : 2 + 1 ≤ Nat.card V := hG.add_one_le_natCard (n := 2)
    have hle : Nat.card V ≤ ({u, v} : Set V).ncard := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard hsub hfin2
    have h2 : ({u, v} : Set V).ncard ≤ 2 := by
      by_cases huv : u = v
      · subst huv; simp
      · rw [Set.ncard_pair huv]
    omega
  obtain ⟨z, hzu, hzv⟩ := hex3
  by_cases huv : u = v
  · subst huv
    have h0 : (∅ : Set V).encard < 2 := by simp
    obtain ⟨p⟩ := isVertexReachable_def.mp (hG.isVertexReachable u z) h0 (Set.notMem_empty u)
      (Set.notMem_empty z)
    cases p with
    | nil => exact absurd rfl hzu.symm
    | @cons _ w _ huw _ => exact ⟨w.val, fun h ↦ huw.ne (Subtype.ext h.symm), huw⟩
  · have h1 : ({v} : Set V).encard < 2 := by simp
    obtain ⟨p⟩ := isVertexReachable_def.mp (hG.isVertexReachable u z) h1 huv hzv
    cases p with
    | nil => exact absurd rfl hzu.symm
    | @cons _ w _ huw _ => exact ⟨w.val, w.property, huw⟩

/-- Helper: given a vertex `x ∉ S`, the vertex set of the connected component of `G - S`
containing `x`. -/
def sepComp (G : SimpleGraph V) (S : Set V) (x : V) (hx : x ∉ S) : Set V :=
  {v : V | ∃ hv : v ∉ S, (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨v, hv⟩}

@[simp]
lemma mem_sepComp_iff {G : SimpleGraph V} {S : Set V} {x : V} {hx : x ∉ S} {v : V} :
    v ∈ G.sepComp S x hx ↔ ∃ hv : v ∉ S, (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨v, hv⟩ := Iff.rfl

lemma sepComp_mem_self {G : SimpleGraph V} {S : Set V} {x : V} (hx : x ∉ S) :
    x ∈ G.sepComp S x hx :=
  ⟨hx, Reachable.refl _⟩

lemma sepComp_subset_compl {G : SimpleGraph V} {S : Set V} {x : V} (hx : x ∉ S) :
    G.sepComp S x hx ⊆ Sᶜ :=
  fun _ ⟨hv, _⟩ ↦ hv

lemma sepComp_connected {G : SimpleGraph V} {S : Set V} {x : V} (hx : x ∉ S) :
    (G.induce (G.sepComp S x hx)).Connected := by
  classical
  refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨x, sepComp_mem_self hx⟩⟩
  have hto : ∀ c : G.sepComp S x hx,
      (G.induce (G.sepComp S x hx)).Reachable ⟨x, sepComp_mem_self hx⟩ c := by
    intro ⟨c, hcS, hreach⟩
    obtain ⟨p⟩ := hreach
    have hp : ∀ v ∈ (p.map (Embedding.induce (G := G) Sᶜ).toHom).support,
        v ∈ G.sepComp S x hx := by
      intro v hv
      have hv' : v ∈ (p.map (Embedding.induce (G := G) Sᶜ).toHom).support := hv
      rw [Walk.support_map] at hv'
      obtain ⟨w, hw, hwv⟩ := List.mem_map.mp hv'
      have hweq : w.val = v := hwv
      subst hweq
      exact ⟨w.property, ⟨p.takeUntil w hw⟩⟩
    exact ⟨((p.map (Embedding.induce (G := G) Sᶜ).toHom).induce (G.sepComp S x hx) hp).copy
      rfl rfl⟩
  exact (hto a).symm.trans (hto b)

lemma sepComp_eq_of_mem {G : SimpleGraph V} {S : Set V} {x y : V} {hx : x ∉ S}
    (hy : y ∈ G.sepComp S x hx) : G.sepComp S y hy.1 = G.sepComp S x hx := by
  ext v
  constructor
  · rintro ⟨hv, hr⟩
    exact ⟨hv, hy.2.trans hr⟩
  · rintro ⟨hv, hr⟩
    exact ⟨hv, hy.2.symm.trans hr⟩

lemma sepComp_disjoint_of_notMem {G : SimpleGraph V} {S : Set V} {x y : V} {hx : x ∉ S}
    {hy : y ∉ S} (h : y ∉ G.sepComp S x hx) :
    Disjoint (G.sepComp S x hx) (G.sepComp S y hy) := by
  rw [Set.disjoint_left]
  intro v hvx hvy
  exact h ⟨hy, hvx.2.trans hvy.2.symm⟩

lemma sepComp_adj_mem_or_mem {G : SimpleGraph V} {S : Set V} {x : V} {hx : x ∉ S}
    {v w : V} (hv : v ∈ G.sepComp S x hx) (hvw : G.Adj v w) :
    w ∈ G.sepComp S x hx ∨ w ∈ S := by
  by_cases hwS : w ∈ S
  · exact Or.inr hwS
  · exact Or.inl ⟨hwS, hv.2.trans (Adj.reachable (G := G.induce Sᶜ) hvw)⟩

lemma sepComp_exists_adj_of_isTwoSep {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {S : Set V} (hS : G.IsTwoSep S) {x : V} (hx : x ∉ S) {u : V} (hu : u ∈ S) :
    ∃ w ∈ G.sepComp S x hx, G.Adj u w := by
  obtain ⟨w, hwc, hwa⟩ := hS.exists_adj_in_component hG hu
    ((G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩)
  exact ⟨w.val, ⟨w.property, (ConnectedComponent.exact hwc).symm⟩, hwa⟩

lemma sepComp_subset_of_connected {G : SimpleGraph V} {S A : Set V} {x : V} (hx : x ∉ S)
    (hA : (G.induce A).Connected) (hAS : Disjoint A S) (hxA : x ∈ A) :
    A ⊆ G.sepComp S x hx := by
  intro v hv
  have hvS : v ∉ S := Set.disjoint_left.mp hAS hv
  obtain ⟨p⟩ := hA.preconnected ⟨x, hxA⟩ ⟨v, hv⟩
  let φ : G.induce A →g G.induce Sᶜ :=
    { toFun := fun z ↦ ⟨z.val, Set.disjoint_left.mp hAS z.property⟩
      map_rel' := id }
  exact ⟨hvS, ⟨(p.map φ).copy rfl rfl⟩⟩

/-- A vertex set `A` is *unseparated* in `G` if no Tutte pair of `G` separates two vertices of
`A`. -/
def IsUnseparated (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ S : Set V, G.IsTuttePair S → ∀ a ∈ A, ∀ b ∈ A, ¬ G.Separates S a b

@[simp]
lemma isUnseparated_iff {G : SimpleGraph V} {A : Set V} :
    G.IsUnseparated A ↔
      ∀ S : Set V, G.IsTuttePair S → ∀ a ∈ A, ∀ b ∈ A, ¬ G.Separates S a b := Iff.rfl

/-- A *Tutte torso* of `G` is a maximal unseparated vertex set under inclusion. -/
def IsTorso (G : SimpleGraph V) (B : Set V) : Prop :=
  Maximal G.IsUnseparated B

@[simp]
lemma isTorso_iff {G : SimpleGraph V} {B : Set V} :
    G.IsTorso B ↔ Maximal G.IsUnseparated B := Iff.rfl

lemma IsUnseparated.mono {G : SimpleGraph V} {A B : Set V} (h : G.IsUnseparated B)
    (hAB : A ⊆ B) : G.IsUnseparated A :=
  fun S hS a ha b hb ↦ h S hS a (hAB ha) b (hAB hb)

lemma isUnseparated_pair_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.IsUnseparated {u, v} := by
  intro S _ a ha b hb hsep
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hsep.ne rfl
  · exact hsep.not_adj h
  · exact hsep.not_adj h.symm
  · exact hsep.ne rfl

lemma IsTuttePair.isUnseparated {G : SimpleGraph V} {S : Set V} (hS : G.IsTuttePair S) :
    G.IsUnseparated S :=
  fun T hT a ha b hb ↦ hS.2 T hT.1 a ha b hb

lemma Iso.isUnseparated_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {A : Set V} : H.IsUnseparated (e '' A) ↔ G.IsUnseparated A := by
  constructor
  · intro h S hS a ha b hb hsep
    exact h (e '' S) ((e.isTuttePair_iff).mpr hS) (e a) ⟨a, ha, rfl⟩ (e b) ⟨b, hb, rfl⟩
      ((e.separates_iff).mpr hsep)
  · intro h S hS a ha b hb hsep
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hSeq : e '' (e.symm '' S) = S := by ext x; simp
    rw [← hSeq] at hS hsep
    exact h (e.symm '' S) ((e.isTuttePair_iff).mp hS) a' ha' b' hb' ((e.separates_iff).mp hsep)

lemma Iso.isTorso_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {B : Set V} : H.IsTorso (e '' B) ↔ G.IsTorso B := by
  constructor
  · intro ⟨hu, hmax⟩
    refine ⟨(e.isUnseparated_iff).mp hu, fun C hC hBC ↦ ?_⟩
    have hsub : e '' C ⊆ e '' B :=
      hmax ((e.isUnseparated_iff).mpr hC) (Set.image_mono hBC)
    intro x hx
    have ⟨y, hyB, hyx⟩ := hsub ⟨x, hx, rfl⟩
    exact e.injective hyx ▸ hyB
  · intro ⟨hu, hmax⟩
    refine ⟨(e.isUnseparated_iff).mpr hu, fun C hC hBC ↦ ?_⟩
    have hCe : e '' (e.symm '' C) = C := by ext x; simp
    have hsub : e.symm '' C ⊆ B := by
      refine hmax ((e.isUnseparated_iff).mp (hCe.symm ▸ hC)) ?_
      intro x hxB
      exact ⟨e x, hBC ⟨x, hxB, rfl⟩, e.symm_apply_apply x⟩
    intro y hyC
    exact ⟨e.symm y, hsub ⟨y, hyC, rfl⟩, e.apply_symm_apply y⟩

/-- Every unseparated set is contained in a Tutte torso (by Zorn's lemma). -/
theorem exists_isTorso_superset {G : SimpleGraph V} {A : Set V} (hA : G.IsUnseparated A) :
    ∃ B : Set V, A ⊆ B ∧ G.IsTorso B := by
  obtain ⟨B, hAB, hmax⟩ := zorn_subset_nonempty {C : Set V | G.IsUnseparated C}
    (fun c hc hchain hne ↦ by
      refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      intro S hS a ⟨s₁, hs₁, has₁⟩ b ⟨s₂, hs₂, hbs₂⟩
      rcases hchain.total hs₁ hs₂ with hsub | hsub
      · exact hc hs₂ S hS a (hsub has₁) b hbs₂
      · exact hc hs₁ S hS a has₁ b (hsub hbs₂))
    A hA
  exact ⟨B, hAB, hmax⟩

/-- Every Tutte torso of a locally finite 2-vertex-connected graph contains at least three
distinct vertices. -/
theorem IsTorso.exists_three {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexConnected 2) {B : Set V} (hB : G.IsTorso B) :
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  classical
  -- Step 1: `B` is nonempty.
  have hBne : B.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hVne : Nonempty V := by
      by_contra hno
      rw [not_nonempty_iff] at hno
      have hcard : 2 + 1 ≤ Nat.card V := hG.add_one_le_natCard (n := 2)
      simp at hcard
    obtain ⟨u⟩ := hVne
    obtain ⟨v, _, huv⟩ := hG.exists_neighbor_ne u u
    have hsub : ({u, v} : Set V) ⊆ B :=
      hB.2 (isUnseparated_pair_of_adj huv) (by simp [hemp])
    rw [hemp] at hsub
    exact hsub (Set.mem_insert u {v})
  obtain ⟨u, huB⟩ := hBne
  -- Step 2: `B` has at least two vertices.
  have hex2 : ∃ v ∈ B, v ≠ u := by
    by_contra hno
    push Not at hno
    have hBeq : B = {u} := Set.Subset.antisymm (fun x hx ↦ hno x hx)
      (Set.singleton_subset_iff.mpr huB)
    obtain ⟨v, _, huv⟩ := hG.exists_neighbor_ne u u
    have hsub : ({u, v} : Set V) ⊆ B :=
      hB.2 (isUnseparated_pair_of_adj huv) (by rw [hBeq]; simp)
    exact huv.ne.symm (hno v (hsub (by simp)))
  obtain ⟨v, hvB, hvu⟩ := hex2
  -- Step 3: Suppose `B = {u, v}` and derive a contradiction.
  by_contra hno3
  push Not at hno3
  have hBeq : B = {u, v} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.pair_subset huB hvB)
    by_contra hnx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnx
    exact (Ne.symm hnx.1) (hno3 u huB v hvB x hx hvu.symm (Ne.symm hnx.2))
  obtain ⟨w₀, hw₀v, huw₀⟩ := hG.exists_neighbor_ne u v
  have hw₀u : w₀ ≠ u := huw₀.ne.symm
  have hw₀nB : w₀ ∉ B := by rw [hBeq]; simp [hw₀u, hw₀v]
  have hnot_unsep : ¬ G.IsUnseparated (insert w₀ B) := fun h ↦
    hw₀nB (hB.2 h (Set.subset_insert w₀ B) (Set.mem_insert w₀ B))
  unfold IsUnseparated at hnot_unsep
  push Not at hnot_unsep
  obtain ⟨T₀, hT₀, a, ha, b, hb, hsep₀⟩ := hnot_unsep
  -- `T₀` must separate `w₀` from `v`, and must contain `u`.
  have hT₀_sep_v : G.Separates T₀ w₀ v := by
    rcases ha with rfl | haB <;> rcases hb with rfl | hbB
    · exact absurd rfl hsep₀.ne
    · rw [hBeq] at hbB
      rcases hbB with rfl | rfl
      · exact absurd huw₀.symm hsep₀.not_adj
      · exact hsep₀
    · rw [hBeq] at haB
      rcases haB with rfl | rfl
      · exact absurd huw₀ hsep₀.not_adj
      · exact hsep₀.symm
    · exact absurd hsep₀ (hB.1 T₀ hT₀ a haB b hbB)
  have huT₀ : u ∈ T₀ := by
    by_contra hunT₀
    have hreach_uv : (G.induce T₀ᶜ).Reachable ⟨u, hunT₀⟩ ⟨v, hT₀_sep_v.2.1⟩ := by
      by_contra hnr
      exact hB.1 T₀ hT₀ u huB v hvB ⟨hunT₀, hT₀_sep_v.2.1, hnr⟩
    have hreach_wu : (G.induce T₀ᶜ).Reachable ⟨w₀, hT₀_sep_v.1⟩ ⟨u, hunT₀⟩ :=
      Adj.reachable (G := G.induce T₀ᶜ) huw₀.symm
    exact hT₀_sep_v.2.2 (hreach_wu.trans hreach_uv)
  obtain ⟨t₁, ht₁T₀, ht₁u⟩ : ∃ t₁ ∈ T₀, t₁ ≠ u := by
    obtain ⟨p, q, hpq, hEq⟩ := Set.ncard_eq_two.mp hT₀.1.1
    rw [hEq] at huT₀ ⊢
    rcases huT₀ with rfl | rfl
    · exact ⟨q, by simp, hpq.symm⟩
    · exact ⟨p, by simp, hpq⟩
  have hT₀eq : T₀ = {u, t₁} :=
    (Set.eq_of_subset_of_ncard_le (Set.pair_subset huT₀ ht₁T₀)
      (by rw [Set.ncard_pair ht₁u.symm, hT₀.1.1]) hT₀.1.finite).symm
  have ht₁v : t₁ ≠ v := fun h ↦ hT₀_sep_v.2.1 (h ▸ ht₁T₀)
  -- Consider the finite nonempty set `W` of all `t ∉ {u, v}` with `{u, t}` a Tutte pair.
  let W : Set V := {t : V | t ≠ u ∧ t ≠ v ∧ G.IsTuttePair {u, t}}
  have hWne : W.Nonempty := ⟨t₁, ht₁u, ht₁v, hT₀eq ▸ hT₀⟩
  have hWfin : W.Finite := by
    let F := {S : Set V | G.IsTuttePair S ∧ u ∈ S}
    have hFfin : F.Finite := finite_isTuttePair_mem hG u
    have hUfin : (⋃ S ∈ F, S).Finite := hFfin.biUnion fun S hS ↦ hS.1.1.finite
    refine hUfin.subset fun t ⟨_, _, hT⟩ ↦ ?_
    exact Set.mem_biUnion ⟨hT, Set.mem_insert u {t}⟩ (by simp)
  -- Strict partial order `r t₁ t₂ := G.Separates {u, t₂} t₁ v` on `W`.
  let r : V → V → Prop := fun x y ↦ G.Separates {u, y} x v
  have hirr : ∀ x ∈ W, ¬ r x x := fun x _ h ↦ h.1 (by simp)
  have htrans : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, r x y → r y z → r x z := by
    intro x hxW y hyW z hzW hxy hyz
    have hx_nuy : x ∉ ({u, y} : Set V) := hxy.1
    have hv_nuy : v ∉ ({u, y} : Set V) := hxy.2.1
    let K := G.sepComp {u, y} x hx_nuy
    let L := G.sepComp {u, y} v hv_nuy
    have hKL : Disjoint K L := sepComp_disjoint_of_notMem (fun hvK ↦ hxy.2.2 hvK.2)
    have hznK : z ∉ K := by
      intro hzK
      have hLdisj : Disjoint L ({u, z} : Set V) := by
        rw [Set.disjoint_right]
        rintro w (rfl | rfl) hwL
        · exact hwL.1 (by simp)
        · exact Set.disjoint_left.mp hKL hzK hwL
      obtain ⟨w, hwL, hyw⟩ :=
        sepComp_exists_adj_of_isTwoSep hG hyW.2.2.1 hv_nuy (u := y) (by simp)
      have hw_nuz : w ∉ ({u, z} : Set V) := Set.disjoint_left.mp hLdisj hwL
      have hvw_reach : (G.induce ({u, z} : Set V)ᶜ).Reachable ⟨v, hyz.2.1⟩ ⟨w, hw_nuz⟩ :=
        (sepComp_subset_of_connected hyz.2.1 (sepComp_connected hv_nuy) hLdisj
          (sepComp_mem_self hv_nuy) hwL).2
      have hwy_reach : (G.induce ({u, z} : Set V)ᶜ).Reachable ⟨w, hw_nuz⟩ ⟨y, hyz.1⟩ :=
        Adj.reachable (G := G.induce ({u, z} : Set V)ᶜ) hyw.symm
      exact hyz.2.2 (hvw_reach.trans hwy_reach).symm
    have hKdisj : Disjoint K ({u, z} : Set V) := by
      rw [Set.disjoint_right]
      rintro w (rfl | rfl) hwK
      · exact hwK.1 (by simp)
      · exact hznK hwK
    have hx_nuz : x ∉ ({u, z} : Set V) := Set.disjoint_left.mp hKdisj (sepComp_mem_self hx_nuy)
    obtain ⟨w, hwK, hyw⟩ :=
      sepComp_exists_adj_of_isTwoSep hG hyW.2.2.1 hx_nuy (u := y) (by simp)
    have hw_nuz : w ∉ ({u, z} : Set V) := Set.disjoint_left.mp hKdisj hwK
    have hxw_reach : (G.induce ({u, z} : Set V)ᶜ).Reachable ⟨x, hx_nuz⟩ ⟨w, hw_nuz⟩ :=
      (sepComp_subset_of_connected hx_nuz (sepComp_connected hx_nuy) hKdisj
        (sepComp_mem_self hx_nuy) hwK).2
    have hwy_reach : (G.induce ({u, z} : Set V)ᶜ).Reachable ⟨w, hw_nuz⟩ ⟨y, hyz.1⟩ :=
      Adj.reachable (G := G.induce ({u, z} : Set V)ᶜ) hyw.symm
    exact ⟨hx_nuz, hyz.2.1, fun hxv ↦ hyz.2.2 ((hxw_reach.trans hwy_reach).symm.trans hxv)⟩
  obtain ⟨t, htW, htmax⟩ := exists_maximal_of_strictOrder hWfin hWne r hirr htrans
  -- Show `insert t B` is unseparated, contradicting maximality of `B`.
  have ht_unsep : G.IsUnseparated (insert t B) := by
    intro S hS a ha b hb hsep
    have hsep_tv : G.Separates S t v := by
      rcases ha with ha | haB <;> rcases hb with hb | hbB
      · exact absurd (ha.trans hb.symm) hsep.ne
      · rw [hBeq] at hbB
        rcases hbB with hb | hb
        · exact absurd (ha ▸ hb ▸ hsep) (htW.2.2.2 S hS.1 t (by simp) u (by simp))
        · exact ha ▸ hb ▸ hsep
      · rw [hBeq] at haB
        rcases haB with ha | ha
        · exact absurd (ha ▸ hb ▸ hsep) (htW.2.2.2 S hS.1 u (by simp) t (by simp))
        · exact (ha ▸ hb ▸ hsep).symm
      · exact absurd hsep (hB.1 S hS a haB b hbB)
    have huS : u ∈ S := by
      by_contra hunS
      have htu : (G.induce Sᶜ).Reachable ⟨t, hsep_tv.1⟩ ⟨u, hunS⟩ := by
        by_contra hnr
        exact htW.2.2.2 S hS.1 t (by simp) u (by simp) ⟨hsep_tv.1, hunS, hnr⟩
      have huv : (G.induce Sᶜ).Reachable ⟨u, hunS⟩ ⟨v, hsep_tv.2.1⟩ := by
        by_contra hnr
        exact hB.1 S hS u huB v hvB ⟨hunS, hsep_tv.2.1, hnr⟩
      exact hsep_tv.2.2 (htu.trans huv)
    obtain ⟨t', ht'S, ht'u⟩ : ∃ t' ∈ S, t' ≠ u := by
      obtain ⟨p, q, hpq, hEq⟩ := Set.ncard_eq_two.mp hS.1.1
      rw [hEq] at huS ⊢
      rcases huS with rfl | rfl
      · exact ⟨q, by simp, hpq.symm⟩
      · exact ⟨p, by simp, hpq⟩
    have hSeq : S = {u, t'} :=
      (Set.eq_of_subset_of_ncard_le (Set.pair_subset huS ht'S)
        (by rw [Set.ncard_pair ht'u.symm, hS.1.1]) hS.1.finite).symm
    have ht'v : t' ≠ v := fun h ↦ hsep_tv.2.1 (h ▸ ht'S)
    exact htmax t' ⟨ht'u, ht'v, hSeq ▸ hS⟩ (show G.Separates {u, t'} t v from hSeq ▸ hsep_tv)
  have htB : t ∈ B := hB.2 ht_unsep (Set.subset_insert t B) (Set.mem_insert t B)
  rw [hBeq] at htB
  rcases htB with h | h
  · exact htW.1 h
  · exact htW.2.1 h

/-- For a Tutte torso `B` and a vertex `x ∉ B`, there exists a Tutte pair `S ⊆ B` such that
`G.sepComp B x hx = G.sepComp S x ...` (equivalently, the component of `G - B` containing `x` is
a connected component of `G - S` disjoint from `B`). -/
theorem IsTorso.exists_tuttePair_of_notMem {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexConnected 2) {B : Set V} (hB : G.IsTorso B) {x : V} (hx : x ∉ B) :
    ∃ S : Set V, G.IsTuttePair S ∧ S ⊆ B ∧
      ∃ hxS : x ∉ S, G.sepComp B x hx = G.sepComp S x hxS := by
  classical
  obtain ⟨a, haB, b, hbB, c, hcB, hab, hbc, hac⟩ := hB.exists_three hG
  -- `ℱ` is the set of Tutte pairs separating `x` from some vertex of `B`.
  let ℱ : Set (Set V) := {T : Set V | G.IsTuttePair T ∧ ∃ y ∈ B, G.Separates T x y}
  have hℱne : ℱ.Nonempty := by
    have hnot : ¬ G.IsUnseparated (insert x B) := fun h ↦
      hx (hB.2 h (Set.subset_insert x B) (Set.mem_insert x B))
    unfold IsUnseparated at hnot
    push Not at hnot
    obtain ⟨T, hT, u, hu, v, hv, hsep⟩ := hnot
    rcases hu with rfl | huB <;> rcases hv with rfl | hvB
    · exact absurd rfl hsep.ne
    · exact ⟨T, hT, v, hvB, hsep⟩
    · exact ⟨T, hT, u, huB, hsep.symm⟩
    · exact absurd hsep (hB.1 T hT u huB v hvB)
  have hℱfin : ℱ.Finite := by
    have hsub : ℱ ⊆ {T | T.ncard = 2 ∧ G.Separates T x a} ∪
        ({T | T.ncard = 2 ∧ G.Separates T x b} ∪ {T | T.ncard = 2 ∧ G.Separates T x c}) := by
      intro T ⟨hT, y, hyB, hsep⟩
      have hex : a ∉ T ∨ b ∉ T ∨ c ∉ T := by
        by_contra hall
        push Not at hall
        have h3 : ({a, b, c} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
        have hle : ({a, b, c} : Set V).ncard ≤ T.ncard :=
          Set.ncard_le_ncard (fun z hz ↦ by
            rcases hz with rfl | rfl | rfl <;> [exact hall.1; exact hall.2.1; exact hall.2.2])
            hT.1.finite
        have h2 : T.ncard = 2 := hT.1.1
        omega
      have hsep_of : ∀ z ∈ B, z ∉ T → G.Separates T x z := fun z hzB hzT ↦ by
        refine ⟨hsep.1, hzT, fun hxz ↦ hsep.2.2 ?_⟩
        have hzy : (G.induce Tᶜ).Reachable ⟨z, hzT⟩ ⟨y, hsep.2.1⟩ := by
          by_contra hnr
          exact hB.1 T hT z hzB y hyB ⟨hzT, hsep.2.1, hnr⟩
        exact hxz.trans hzy
      rcases hex with haT | hbT | hcT
      · exact Or.inl ⟨hT.1.1, hsep_of a haB haT⟩
      · exact Or.inr (Or.inl ⟨hT.1.1, hsep_of b hbB hbT⟩)
      · exact Or.inr (Or.inr ⟨hT.1.1, hsep_of c hcB hcT⟩)
    exact ((finite_twoSep_separating hG x a).union
      ((finite_twoSep_separating hG x b).union (finite_twoSep_separating hG x c))).subset hsub
  -- For any `T ∈ ℱ`, let `comp T` be the component of `G - T` containing `x`.
  let comp : Set V → Set V := fun T ↦
    if hxT : x ∉ T then G.sepComp T x hxT else ∅
  -- Pick `S ∈ ℱ` maximizing `comp S` under strict inclusion.
  obtain ⟨S, hSℱ, hSmax⟩ := exists_maximal_of_strictOrder hℱfin hℱne
    (fun T₁ T₂ ↦ comp T₁ ⊂ comp T₂)
    (fun _ _ h ↦ lt_irrefl _ h)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
  obtain ⟨hS, y₀, hy₀B, hsepS⟩ := hSℱ
  have hxS : x ∉ S := hsepS.1
  have hcompS : comp S = G.sepComp S x hxS := by simp [comp, hxS]
  -- First show `S ⊆ B`.
  have hSB : S ⊆ B := by
    intro s hsS
    by_contra hsnB
    have hnot : ¬ G.IsUnseparated (insert s B) := fun h ↦
      hsnB (hB.2 h (Set.subset_insert s B) (Set.mem_insert s B))
    unfold IsUnseparated at hnot
    push Not at hnot
    obtain ⟨T', hT', u, hu, v, hv, hsep'⟩ := hnot
    have hex_sep : ∃ y₁ ∈ B, G.Separates T' s y₁ := by
      rcases hu with rfl | huB <;> rcases hv with rfl | hvB
      · exact absurd rfl hsep'.ne
      · exact ⟨v, hvB, hsep'⟩
      · exact ⟨u, huB, hsep'.symm⟩
      · exact absurd hsep' (hB.1 T' hT' u huB v hvB)
    obtain ⟨y₁, hy₁B, hsep_sy₁⟩ := hex_sep
    have hy₁nS : y₁ ∉ S := by
      intro hy₁S
      exact hS.2 T' hT'.1 s hsS y₁ hy₁S hsep_sy₁
    -- `y₁` lies in the `B`-side component `L := G.sepComp S y₀ hsepS.2.1` of `G - S`.
    let L := G.sepComp S y₀ hsepS.2.1
    have hy₁L : y₁ ∈ L := by
      refine ⟨hy₁nS, ?_⟩
      by_contra hnr
      exact hB.1 S hS y₀ hy₀B y₁ hy₁B ⟨hsepS.2.1, hy₁nS, hnr⟩
    -- `T'` must intersect `L`, else `L ∪ {s}` connects `s` to `y₁` in `G - T'`.
    have hT'L : (T' ∩ L).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hLdisj : Disjoint L T' := Set.disjoint_iff_inter_eq_empty.mpr (by rwa [Set.inter_comm])
      obtain ⟨w, hwL, hsw⟩ := sepComp_exists_adj_of_isTwoSep hG hS.1 hsepS.2.1 hsS
      have hwT' : w ∉ T' := Set.disjoint_left.mp hLdisj hwL
      have hwy₁ : (G.induce T'ᶜ).Reachable ⟨w, hwT'⟩ ⟨y₁, hsep_sy₁.2.1⟩ := by
        have : w ∈ G.sepComp T' y₁ hsep_sy₁.2.1 :=
          sepComp_subset_of_connected hsep_sy₁.2.1 (sepComp_connected hsepS.2.1) hLdisj hy₁L hwL
        exact this.2.symm
      have hsw_reach : (G.induce T'ᶜ).Reachable ⟨s, hsep_sy₁.1⟩ ⟨w, hwT'⟩ :=
        Adj.reachable (G := G.induce T'ᶜ) hsw
      exact hsep_sy₁.2.2 (hsw_reach.trans hwy₁)
    obtain ⟨t', ht'T', ht'L⟩ := hT'L
    -- Therefore `T'` is disjoint from `C := G.sepComp S x hxS`.
    let C := G.sepComp S x hxS
    have hCL : Disjoint C L := sepComp_disjoint_of_notMem (fun hy₀C ↦ hsepS.2.2 hy₀C.2)
    have hCdisj : Disjoint C T' := by
      rw [Set.disjoint_left]
      intro z hzC hzT'
      exact hT'.2 S hS.1 z hzT' t' ht'T' ⟨hzC.1, ht'L.1, fun hzt ↦
        Set.disjoint_left.mp hCL hzC ⟨hzC.1, ht'L.2.trans hzt.symm⟩⟩
    -- Since `s` has a neighbor in `C` and `C ∩ T' = ∅`, `C ∪ {s}` is connected in `G - T'`.
    obtain ⟨w, hwC, hsw⟩ := sepComp_exists_adj_of_isTwoSep hG hS.1 hxS hsS
    have hxT' : x ∉ T' := Set.disjoint_left.mp hCdisj (sepComp_mem_self hxS)
    have hwT' : w ∉ T' := Set.disjoint_left.mp hCdisj hwC
    have hCsub : C ⊆ G.sepComp T' x hxT' :=
      sepComp_subset_of_connected hxT' (sepComp_connected hxS) hCdisj (sepComp_mem_self hxS)
    have hxw_reach : (G.induce T'ᶜ).Reachable ⟨x, hxT'⟩ ⟨w, hwT'⟩ := (hCsub hwC).2
    have hws_reach : (G.induce T'ᶜ).Reachable ⟨w, hwT'⟩ ⟨s, hsep_sy₁.1⟩ :=
      Adj.reachable (G := G.induce T'ᶜ) hsw.symm
    have hxs_reach : (G.induce T'ᶜ).Reachable ⟨x, hxT'⟩ ⟨s, hsep_sy₁.1⟩ :=
      hxw_reach.trans hws_reach
    have hT'ℱ : T' ∈ ℱ :=
      ⟨hT', y₁, hy₁B, hxT', hsep_sy₁.2.1, fun hxy₁ ↦ hsep_sy₁.2.2 (hxs_reach.symm.trans hxy₁)⟩
    have hcompT' : comp T' = G.sepComp T' x hxT' := by simp [comp, hxT']
    have hstrict : comp S ⊂ comp T' := by
      rw [hcompS, hcompT']
      refine Set.ssubset_iff_subset_ne.mpr ⟨hCsub, fun hEq ↦ ?_⟩
      have hsC : s ∈ G.sepComp S x hxS := hEq.symm ▸ ⟨hsep_sy₁.1, hxs_reach⟩
      exact hsC.1 hsS
    exact hSmax T' hT'ℱ hstrict
  -- Now show `G.sepComp B x hx = G.sepComp S x hxS`.
  refine ⟨S, hS, hSB, hxS, Set.Subset.antisymm ?_ ?_⟩
  · -- `G.sepComp B x hx ⊆ G.sepComp S x hxS` because `S ⊆ B`.
    refine sepComp_subset_of_connected hxS (sepComp_connected hx) ?_ (sepComp_mem_self hx)
    exact (disjoint_compl_left (a := B)).mono (sepComp_subset_compl hx) hSB
  · -- `G.sepComp S x hxS ⊆ G.sepComp B x hx` because `G.sepComp S x hxS` is disjoint from `B`.
    refine sepComp_subset_of_connected hx (sepComp_connected hxS) ?_ (sepComp_mem_self hxS)
    rw [Set.disjoint_left]
    intro z hzC hzB
    by_cases hzS : z ∈ S
    · exact hzC.1 hzS
    · have hy₀z : (G.induce Sᶜ).Reachable ⟨y₀, hsepS.2.1⟩ ⟨z, hzS⟩ := by
        by_contra hnr
        exact hB.1 S hS y₀ hy₀B z hzB ⟨hsepS.2.1, hzS, hnr⟩
      exact hsepS.2.2 (hzC.2.trans hy₀z.symm)

/-- Uniqueness of the Tutte pair bounding a component of `G - B`: any two Tutte pairs `S₁, S₂`
whose `x`-components are equal must themselves be equal. -/
lemma IsTwoSep.eq_of_sepComp_eq {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {S₁ S₂ : Set V} (hS₁ : G.IsTwoSep S₁) (hS₂ : G.IsTwoSep S₂)
    {x : V} (hx₁ : x ∉ S₁) (hx₂ : x ∉ S₂)
    (hEq : G.sepComp S₁ x hx₁ = G.sepComp S₂ x hx₂) : S₁ = S₂ := by
  ext u
  constructor
  · intro hu₁
    obtain ⟨w, hw₁, huw⟩ := sepComp_exists_adj_of_isTwoSep hG hS₁ hx₁ hu₁
    have hw₂ : w ∈ G.sepComp S₂ x hx₂ := hEq ▸ hw₁
    rcases sepComp_adj_mem_or_mem hw₂ huw.symm with hu₂ | hu₂
    · have hu₁' : u ∈ G.sepComp S₁ x hx₁ := hEq.symm ▸ hu₂
      exact absurd hu₁ hu₁'.1
    · exact hu₂
  · intro hu₂
    obtain ⟨w, hw₂, huw⟩ := sepComp_exists_adj_of_isTwoSep hG hS₂ hx₂ hu₂
    have hw₁ : w ∈ G.sepComp S₁ x hx₁ := hEq.symm ▸ hw₂
    rcases sepComp_adj_mem_or_mem hw₁ huw.symm with hu₁ | hu₁
    · have hu₂' : u ∈ G.sepComp S₂ x hx₂ := hEq ▸ hu₁
      exact absurd hu₂ hu₂'.1
    · exact hu₁

/-- Every Tutte pair `S` has at least one connected component of `G - S` disjoint from any given
torso `B`. -/
lemma IsTorso.exists_sepComp_disjoint {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {B S : Set V} (hB : G.IsTorso B) (hS : G.IsTuttePair S) :
    ∃ (x : V) (hx : x ∉ S), Disjoint (G.sepComp S x hx) B := by
  obtain ⟨a, b, haS, hbS, hnr⟩ := hS.1.exists_separates hG
  by_cases ha : Disjoint (G.sepComp S a haS) B
  · exact ⟨a, haS, ha⟩
  · refine ⟨b, hbS, ?_⟩
    rw [Set.not_disjoint_iff] at ha
    obtain ⟨u, huA, huB⟩ := ha
    rw [Set.disjoint_left]
    intro v hvB_comp hvB
    have huv : (G.induce Sᶜ).Reachable ⟨u, huA.1⟩ ⟨v, hvB_comp.1⟩ := by
      by_contra hnr'
      exact hB.1 S hS u huB v hvB ⟨huA.1, hvB_comp.1, hnr'⟩
    exact hnr ((huA.2.trans huv).trans hvB_comp.2.symm)

end TorsoBasics

section TorsoGraph

variable {V : Type u}

/-- The **torso graph** `G.torsoGraph B` on a vertex subset `B`: two distinct vertices of `B` are
adjacent if they are adjacent in `G` or form a Tutte pair of `G`. -/
def torsoGraph (G : SimpleGraph V) (B : Set V) : SimpleGraph B where
  Adj u v := u ≠ v ∧ (G.Adj u.val v.val ∨ G.IsTuttePair ({u.val, v.val} : Set V))
  symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with hadj | htut
    · exact Or.inl hadj.symm
    · exact Or.inr (Set.pair_comm u.val v.val ▸ htut)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma torsoGraph_adj_iff {G : SimpleGraph V} {B : Set V} {u v : B} :
    (G.torsoGraph B).Adj u v ↔
      u ≠ v ∧ (G.Adj u.val v.val ∨ G.IsTuttePair ({u.val, v.val} : Set V)) := Iff.rfl

/-- Graph isomorphisms induce isomorphisms between torso graphs. -/
def Iso.torsoGraph {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (B : Set V) : G.torsoGraph B ≃g H.torsoGraph (e '' B) where
  toFun u := ⟨e u.val, Set.mem_image_of_mem e u.property⟩
  invFun w := ⟨e.symm w.val, by
    obtain ⟨x, hxB, hxw⟩ := w.property
    rw [← hxw, e.symm_apply_apply]
    exact hxB⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.val)
  right_inv w := Subtype.ext (e.apply_symm_apply w.val)
  map_rel_iff' := by
    intro u v
    have hpair : ({e u.val, e v.val} : Set W) = e '' ({u.val, v.val} : Set V) := by
      ext z; simp
    change (⟨e u.val, _⟩ : e '' B) ≠ ⟨e v.val, _⟩ ∧
        (H.Adj (e u.val) (e v.val) ∨ H.IsTuttePair ({e u.val, e v.val} : Set W)) ↔
      u ≠ v ∧ (G.Adj u.val v.val ∨ G.IsTuttePair ({u.val, v.val} : Set V))
    rw [hpair, e.isTuttePair_iff, e.map_rel_iff]
    simp [Subtype.ext_iff, e.injective.eq_iff]

/-- Every torso graph of a locally finite 2-vertex-connected graph is locally finite. -/
@[instance_reducible]
noncomputable def locallyFiniteTorsoGraph {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexConnected 2) (B : Set V) : (G.torsoGraph B).LocallyFinite := by
  classical
  intro u
  have h1 : {v : B | G.Adj u.val v.val}.Finite :=
    ((G.neighborFinset u.val).finite_toSet.preimage Subtype.val_injective.injOn).subset
      fun v hv ↦ (G.mem_neighborFinset u.val v.val).mpr hv
  have h2 : {v : B | G.IsTuttePair ({u.val, v.val} : Set V)}.Finite := by
    let F := {S : Set V | G.IsTuttePair S ∧ u.val ∈ S}
    have hF : F.Finite := finite_isTuttePair_mem hG u.val
    have hU : (⋃ S ∈ F, S).Finite := hF.biUnion fun S hS ↦ hS.1.1.finite
    exact (hU.preimage Subtype.val_injective.injOn).subset fun v hv ↦
      Set.mem_biUnion ⟨hv, Set.mem_insert u.val {v.val}⟩ (by simp)
  have hsub : ((G.torsoGraph B).neighborSet u).Finite :=
    (h1.union h2).subset fun v hv ↦ ((torsoGraph_adj_iff.mp hv).2)
  exact hsub.fintype

/-- The torso graph `G.torsoGraph B` of any Tutte torso `B` is a graph minor of `G`. -/
theorem isMinor_torsoGraph {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {B : Set V} (hB : G.IsTorso B) : IsMinor (G.torsoGraph B) G := by
  classical
  let P : Set (Set V) := {S : Set V | G.IsTuttePair S ∧ S ⊆ B}
  let K : ∀ S : P, Set V := fun S ↦
    let h := hB.exists_sepComp_disjoint hG S.property.1
    G.sepComp S.val h.choose h.choose_spec.choose
  have hK_conn : ∀ S : P, (G.induce (K S)).Connected := fun S ↦ sepComp_connected _
  have hK_disjB : ∀ S : P, Disjoint (K S) B := fun S ↦
    (hB.exists_sepComp_disjoint hG S.property.1).choose_spec.choose_spec
  have hK_adj : ∀ (S : P) {w : V}, w ∈ S.val → ∃ z ∈ K S, G.Adj w z := fun S w hw ↦
    sepComp_exists_adj_of_isTwoSep hG S.property.1.1 _ hw
  have hK_pw_disj : Pairwise fun S₁ S₂ : P ↦ Disjoint (K S₁) (K S₂) := by
    intro S₁ S₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    apply Subtype.ext
    have hEq1 : G.sepComp S₁.val z hz₁.1 = K S₁ := sepComp_eq_of_mem hz₁
    have hEq2 : G.sepComp S₂.val z hz₂.1 = K S₂ := sepComp_eq_of_mem hz₂
    have hzB : z ∉ B := Set.disjoint_left.mp (hK_disjB S₁) hz₁
    have hB1 : G.sepComp B z hzB = G.sepComp S₁.val z hz₁.1 := by
      refine Set.Subset.antisymm ?_ ?_
      · exact sepComp_subset_of_connected hz₁.1 (sepComp_connected hzB)
          ((disjoint_compl_left (a := B)).mono (sepComp_subset_compl hzB) S₁.property.2)
          (sepComp_mem_self hzB)
      · exact sepComp_subset_of_connected hzB (sepComp_connected hz₁.1)
          (hEq1.symm ▸ hK_disjB S₁) (sepComp_mem_self hz₁.1)
    have hB2 : G.sepComp B z hzB = G.sepComp S₂.val z hz₂.1 := by
      refine Set.Subset.antisymm ?_ ?_
      · exact sepComp_subset_of_connected hz₂.1 (sepComp_connected hzB)
          ((disjoint_compl_left (a := B)).mono (sepComp_subset_compl hzB) S₂.property.2)
          (sepComp_mem_self hzB)
      · exact sepComp_subset_of_connected hzB (sepComp_connected hz₂.1)
          (hEq2.symm ▸ hK_disjB S₂) (sepComp_mem_self hz₂.1)
    exact IsTwoSep.eq_of_sepComp_eq hG S₁.property.1.1 S₂.property.1.1 hz₁.1 hz₂.1
        (hB1.symm.trans hB2)
  have hP_ne : ∀ S : P, S.val.Nonempty := fun S ↦
    Set.nonempty_of_ncard_ne_zero (by rw [S.property.1.1.1]; decide)
  let owner : P → V := fun S ↦ (hP_ne S).choose
  have howner_mem : ∀ S : P, owner S ∈ S.val := fun S ↦ (hP_ne S).choose_spec
  let branch : B → Set V := fun u ↦
    {u.val} ∪ ⋃ (S : {S : P // owner S = u.val}), K S.val
  refine ⟨branch, ?_, ?_, ?_, ?_⟩
  · intro u; exact ⟨u.val, Or.inl rfl⟩
  · intro u
    refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨u.val, Or.inl rfl⟩⟩
    have hto : ∀ z : branch u,
        (G.induce (branch u)).Reachable ⟨u.val, Or.inl rfl⟩ z := by
      intro ⟨z, hz⟩
      rcases hz with rfl | hzU
      · exact Reachable.refl _
      · obtain ⟨⟨S, hSu⟩, hzS⟩ := Set.mem_iUnion.mp hzU
        obtain ⟨w, hwS, huw⟩ := hK_adj S (hSu ▸ howner_mem S)
        have hKsub : K S ⊆ branch u := fun t ht ↦
          Or.inr (Set.mem_iUnion.mpr ⟨⟨S, hSu⟩, ht⟩)
        obtain ⟨p⟩ := (hK_conn S).preconnected ⟨w, hwS⟩ ⟨z, hzS⟩
        let φ : G.induce (K S) →g G.induce (branch u) :=
          { toFun := fun t ↦ ⟨t.val, hKsub t.property⟩, map_rel' := id }
        have hw_reach : (G.induce (branch u)).Reachable ⟨u.val, Or.inl rfl⟩ ⟨w, hKsub hwS⟩ :=
          Adj.reachable (G := G.induce (branch u)) huw
        exact hw_reach.trans ⟨(p.map φ).copy rfl rfl⟩
    exact (hto a).symm.trans (hto b)
  · intro u v huv
    rw [Set.disjoint_left]
    intro z hzu hzv
    rcases hzu with rfl | hzu <;> rcases hzv with hzv | hzv
    · exact huv (Subtype.ext hzv)
    · obtain ⟨⟨S, _⟩, hzS⟩ := Set.mem_iUnion.mp hzv
      exact Set.disjoint_left.mp (hK_disjB S) hzS u.property
    · obtain ⟨⟨S, _⟩, hzS⟩ := Set.mem_iUnion.mp hzu
      exact Set.disjoint_left.mp (hK_disjB S) hzS (hzv ▸ v.property)
    · obtain ⟨⟨S₁, hS₁u⟩, hz₁⟩ := Set.mem_iUnion.mp hzu
      obtain ⟨⟨S₂, hS₂v⟩, hz₂⟩ := Set.mem_iUnion.mp hzv
      have hne : S₁ ≠ S₂ := fun hEq ↦ huv (Subtype.ext
        (hS₁u.symm.trans ((congrArg owner hEq).trans hS₂v)))
      exact Set.disjoint_left.mp (hK_pw_disj hne) hz₁ hz₂
  · intro u v ⟨hne, h⟩
    rcases h with hadj | htut
    · exact ⟨u.val, Or.inl rfl, v.val, Or.inl rfl, hadj⟩
    · let S : P := ⟨{u.val, v.val}, htut, Set.pair_subset u.property v.property⟩
      have hown : owner S = u.val ∨ owner S = v.val := howner_mem S
      rcases hown with hown | hown
      · obtain ⟨z, hzS, hvz⟩ := hK_adj S (w := v.val) (by simp [S])
        exact ⟨z, Or.inr (Set.mem_iUnion.mpr ⟨⟨S, hown⟩, hzS⟩), v.val, Or.inl rfl, hvz.symm⟩
      · obtain ⟨z, hzS, huz⟩ := hK_adj S (w := u.val) (by simp [S])
        exact ⟨u.val, Or.inl rfl, z, Or.inr (Set.mem_iUnion.mpr ⟨⟨S, hown⟩, hzS⟩), huz⟩

/-- Every torso graph of a Wagner-planar 2-vertex-connected graph is Wagner-planar. -/
theorem IsWagnerPlanar.torsoGraph {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    (hplan : G.IsWagnerPlanar) {B : Set V} (hB : G.IsTorso B) :
    (G.torsoGraph B).IsWagnerPlanar :=
  hplan.of_isMinor (isMinor_torsoGraph hG hB)

/-- Reachability equivalence between deleting a subset `U ⊆ B` from the torso graph `G.torsoGraph B`
and deleting `Subtype.val '' U` from `G`. -/
theorem torsoGraph_reachable_iff {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexConnected 2) {B : Set V} (hB : G.IsTorso B) (U : Set B)
    {a b : B} (ha : a ∉ U) (hb : b ∉ U) :
    ((G.torsoGraph B).induce Uᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ ↔
      (G.induce (Subtype.val '' U)ᶜ).Reachable
        ⟨a.val, fun ⟨_, hxU, hxa⟩ ↦ ha (Subtype.ext hxa ▸ hxU)⟩
        ⟨b.val, fun ⟨_, hxU, hxb⟩ ↦ hb (Subtype.ext hxb ▸ hxU)⟩ := by
  classical
  have hmem : ∀ z : (Uᶜ : Set B), z.val.val ∉ Subtype.val '' U :=
    fun z ⟨_, hxU, hxz⟩ ↦ z.property (Subtype.ext hxz ▸ hxU)
  constructor
  · intro ⟨p⟩
    have hfwd : ∀ {x y : (Uᶜ : Set B)}, ((G.torsoGraph B).induce Uᶜ).Walk x y →
        (G.induce (Subtype.val '' U)ᶜ).Reachable ⟨x.val.val, hmem x⟩ ⟨y.val.val, hmem y⟩ := by
      intro x y q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hstep : (G.induce (Subtype.val '' U)ᶜ).Reachable
            ⟨x.val.val, hmem x⟩ ⟨y.val.val, hmem y⟩ := by
          rcases hxy.2 with hadj | htut
          · exact Adj.reachable (G := G.induce (Subtype.val '' U)ᶜ) hadj
          · obtain ⟨w, hwS, hdisj⟩ := hB.exists_sepComp_disjoint hG htut
            obtain ⟨z₁, hz₁K, hxz₁⟩ :=
              sepComp_exists_adj_of_isTwoSep hG htut.1 hwS (u := x.val.val) (by simp)
            obtain ⟨z₂, hz₂K, hyz₂⟩ :=
              sepComp_exists_adj_of_isTwoSep hG htut.1 hwS (u := y.val.val) (by simp)
            obtain ⟨q'⟩ := (sepComp_connected hwS).preconnected ⟨z₁, hz₁K⟩ ⟨z₂, hz₂K⟩
            let φ : G.induce (G.sepComp {x.val.val, y.val.val} w hwS) →g
                G.induce (Subtype.val '' U)ᶜ :=
              { toFun := fun t ↦ ⟨t.val, fun ⟨s, _, hst⟩ ↦
                  Set.disjoint_left.mp hdisj t.property (hst ▸ s.property)⟩
                map_rel' := id }
            have h1 : (G.induce (Subtype.val '' U)ᶜ).Reachable ⟨x.val.val, hmem x⟩ (φ ⟨z₁, hz₁K⟩) :=
              Adj.reachable (G := G.induce (Subtype.val '' U)ᶜ) hxz₁
            have h2 : (G.induce (Subtype.val '' U)ᶜ).Reachable (φ ⟨z₁, hz₁K⟩) (φ ⟨z₂, hz₂K⟩) :=
              ⟨q'.map φ⟩
            have h3 : (G.induce (Subtype.val '' U)ᶜ).Reachable (φ ⟨z₂, hz₂K⟩) ⟨y.val.val, hmem y⟩ :=
              Adj.reachable (G := G.induce (Subtype.val '' U)ᶜ) hyz₂.symm
            exact (h1.trans h2).trans h3
        exact hstep.trans ih
    exact hfwd p
  · intro ⟨p⟩
    have hmain : ∀ (n : ℕ) {a' b' : ((Subtype.val '' U)ᶜ : Set V)}
        (q : (G.induce (Subtype.val '' U)ᶜ).Walk a' b'), q.length = n →
        (haB : a'.val ∈ B) → (hbB : b'.val ∈ B) →
        ((G.torsoGraph B).induce Uᶜ).Reachable
          ⟨⟨a'.val, haB⟩, fun h ↦ a'.property ⟨⟨a'.val, haB⟩, h, rfl⟩⟩
          ⟨⟨b'.val, hbB⟩, fun h ↦ b'.property ⟨⟨b'.val, hbB⟩, h, rfl⟩⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro a' b' q hlen haB hbB
        cases q with
        | nil => exact Reachable.refl _
        | @cons _ w _ hxw q' =>
          by_cases hwB : w.val ∈ B
          · have hadj : ((G.torsoGraph B).induce Uᶜ).Adj
                ⟨⟨a'.val, haB⟩, fun h ↦ a'.property ⟨⟨a'.val, haB⟩, h, rfl⟩⟩
                ⟨⟨w.val, hwB⟩, fun h ↦ w.property ⟨⟨w.val, hwB⟩, h, rfl⟩⟩ :=
              ⟨fun hEq ↦ hxw.ne (Subtype.ext (congrArg (fun x : B ↦ x.val) hEq)), Or.inl hxw⟩
            exact (Adj.reachable hadj).trans
              (ih q'.length (by simp [← hlen]) q' rfl hwB hbB)
          · have hret : ∀ (m : ℕ) {s : ((Subtype.val '' U)ᶜ : Set V)}
                (r : (G.induce (Subtype.val '' U)ᶜ).Walk s b'),
                r.length = m → s.val ∈ G.sepComp B w.val hwB →
                ∃ (z : ((Subtype.val '' U)ᶜ : Set V)) (hzB : z.val ∈ B)
                  (t : V) (htK : t ∈ G.sepComp B w.val hwB)
                  (r₂ : (G.induce (Subtype.val '' U)ᶜ).Walk z b'),
                  G.Adj t z.val ∧ r₂.length ≤ r.length := by
              intro m
              induction m with
              | zero =>
                intro s r hrlen hsK
                cases r with
                | nil => exact absurd hbB hsK.1
                | cons _ _ => simp at hrlen
              | succ k ihk =>
                intro s r hrlen hsK
                cases r with
                | nil => simp at hrlen
                | @cons _ u _ hsu r' =>
                  by_cases huB : u.val ∈ B
                  · exact ⟨u, huB, s.val, hsK, r', hsu, by simp⟩
                  · have huK : u.val ∈ G.sepComp B w.val hwB :=
                      (sepComp_adj_mem_or_mem hsK hsu).resolve_right huB
                    obtain ⟨z, hzB, t, htK, r₂, htz, hle⟩ := ihk r' (by simpa using hrlen) huK
                    exact ⟨z, hzB, t, htK, r₂, htz, by simp; omega⟩
            obtain ⟨z, hzB, t, htK, r₂, htz, hle⟩ :=
              hret q'.length q' rfl (sepComp_mem_self hwB)
            obtain ⟨S, hS, hSB, hwS, hcompEq⟩ := hB.exists_tuttePair_of_notMem hG hwB
            have hxS : a'.val ∈ S := by
              have hwK' : w.val ∈ G.sepComp S w.val hwS := sepComp_mem_self hwS
              rcases sepComp_adj_mem_or_mem hwK' hxw.symm with hxK | hxS
              · have hxB' : a'.val ∈ G.sepComp B w.val hwB := hcompEq.symm ▸ hxK
                exact absurd haB hxB'.1
              · exact hxS
            have hzS : z.val ∈ S := by
              have htK' : t ∈ G.sepComp S w.val hwS := hcompEq ▸ htK
              rcases sepComp_adj_mem_or_mem htK' htz with hzK | hzS
              · have hzB' : z.val ∈ G.sepComp B w.val hwB := hcompEq.symm ▸ hzK
                exact absurd hzB hzB'.1
              · exact hzS
            have hlt : r₂.length < n := by simp only [Walk.length_cons] at hlen; omega
            have htail := ih r₂.length hlt r₂ rfl hzB hbB
            by_cases hxz : a'.val = z.val
            · have hEq : (⟨⟨a'.val, haB⟩, fun h ↦ a'.property ⟨⟨a'.val, haB⟩, h, rfl⟩⟩ :
                (Uᶜ : Set B)) =
                  ⟨⟨z.val, hzB⟩, fun h ↦ z.property ⟨⟨z.val, hzB⟩, h, rfl⟩⟩ :=
                Subtype.ext (Subtype.ext hxz)
              exact hEq ▸ htail
            · have hSeq : ({a'.val, z.val} : Set V) = S :=
                Set.eq_of_subset_of_ncard_le (Set.pair_subset hxS hzS)
                  (by rw [Set.ncard_pair hxz, hS.1.1]) hS.1.finite
              have hadj : ((G.torsoGraph B).induce Uᶜ).Adj
                  ⟨⟨a'.val, haB⟩, fun h ↦ a'.property ⟨⟨a'.val, haB⟩, h, rfl⟩⟩
                  ⟨⟨z.val, hzB⟩, fun h ↦ z.property ⟨⟨z.val, hzB⟩, h, rfl⟩⟩ :=
                ⟨fun hEq ↦ hxz (congrArg (fun x : B ↦ x.val) hEq),
                  Or.inr (hSeq.symm ▸ hS)⟩
              exact (Adj.reachable hadj).trans htail
    exact hmain p.length p rfl a.property b.property

end TorsoGraph

end SimpleGraph
