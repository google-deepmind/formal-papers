module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# End-Support Vertices, Degree-Two Smoothing, and Tree Geodesic Transversals

This module develops end-support vertices, single-vertex and global degree-two smoothing on simple
graphs, maximal-geodesic characterizations in trees, and the degree-two smoothing and end-support
reduction theorems for the geodesic transversal number of trees (Manuel--Brešar--Klavžar 2022,
*Appl. Math. Comput.* 413, 126621, Lemmas 4.2 and 4.3).

## Main declarations

- **End-support vertices**: `IsEndSupportVertex`, `isEndSupportVertex_def`,
  `isEndSupportVertex_iff`, `Iso.isEndSupportVertex_iff`, `IsTree.exists_isEndSupportVertex`,
  `two_le_ncard_leafNeighbors_of_isEndSupportVertex`.
- **Single-vertex degree-two smoothing**: `suppressVertex`, `suppressVertex_def`,
  `suppressVertex_adj`, `IsTree.isTree_suppressVertex`,
  `IsTree.ncard_neighborSet_suppressVertex`, `IsTree.isLeaf_suppressVertex_iff`.
- **Global degree-two smoothing**: `suppressDegTwo`, `suppressDegTwo_def`, `suppressDegTwo_adj`,
  `Iso.suppressDegTwoCongr`, `IsTree.suppressDegTwoIsoOfNoDegTwo`,
  `IsTree.suppressDegTwoIsoSuppressVertex`, `IsTree.isTree_suppressDegTwo`,
  `IsTree.isLeaf_suppressDegTwo_iff`, `IsTree.no_deg_two_suppressDegTwo`,
  `IsTree.support_uniquePath_suppressVertex_subset`, `IsTree.disjoint_uniquePath_of_suppressVertex`,
  `IsTree.support_uniquePath_suppressDegTwo_subset`, `IsTree.disjoint_uniquePath_of_suppressDegTwo`.
- **Maximal geodesics and geodesic transversal reductions**:
  `IsTree.isMaximalGeodesic_iff_isLeaf`, `IsTree.isMaximalGeodesic_uniquePath_of_isLeaf`,
  `IsTree.geodesicTransversalNum_suppressVertex`, `IsTree.geodesicTransversalNum_suppressDegTwo`,
  `IsTree.isTree_induce_compl_endSupport`, `IsTree.isLeaf_induce_compl_endSupport_iff`,
  `IsTree.geodesicTransversalNum_eraseEndSupport`.
- **Non-vacuity and sharpness witnesses**: `pathGraph 4` and `starGraph (0 : Fin 4)` witnesses.

## References

* Paul Manuel, Boštjan Brešar, Sandi Klavžar, *Geodesic packing in graphs*, arXiv:2210.15325
  (2022) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

/-! ### 1. End Support Vertices -/

section EndSupport

variable {V W : Type*} {G T : SimpleGraph V} {H : SimpleGraph W}

private lemma iso_image_neighborSet (e : G ≃g H) (v : V) :
    e '' G.neighborSet v = H.neighborSet (e v) := by
  ext w
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact e.map_adj_iff.mpr hx,
    fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩

private lemma exists_adj_of_connected_nontrivial [Nontrivial V] (hG : G.Connected) (v : V) :
    ∃ w : V, G.Adj v w := by
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hG u v
  cases p.reverse with | nil => exact absurd rfl huv.symm | cons hadj _ => exact ⟨_, hadj⟩

/-- A vertex `v` is an **end-support vertex** of `G` if `v` is a support vertex (adjacent to at
least one leaf) and has at most one non-leaf neighbor. -/
def IsEndSupportVertex (G : SimpleGraph V) (v : V) : Prop :=
  G.IsSupportVertex v ∧ (G.neighborSet v \ G.leafSet).Subsingleton

/-- Definitional expansion of `SimpleGraph.IsEndSupportVertex`. -/
lemma isEndSupportVertex_def (G : SimpleGraph V) (v : V) :
    G.IsEndSupportVertex v = (G.IsSupportVertex v ∧ (G.neighborSet v \ G.leafSet).Subsingleton) :=
  (rfl)

/-- Characterization of `SimpleGraph.IsEndSupportVertex`. -/
@[simp, grind =] lemma isEndSupportVertex_iff {v : V} :
    G.IsEndSupportVertex v ↔
      (∃ w, G.Adj v w ∧ G.IsLeaf w) ∧ (G.neighborSet v \ G.leafSet).Subsingleton :=
  (Iff.rfl)

/-- Graph isomorphisms preserve end-support vertices. -/
theorem Iso.isEndSupportVertex_iff (e : G ≃g H) (v : V) :
    G.IsEndSupportVertex v ↔ H.IsEndSupportVertex (e v) := by
  rw [isEndSupportVertex_def, isEndSupportVertex_def, e.isSupportVertex_iff v]
  have himg : e '' (G.neighborSet v \ G.leafSet) = H.neighborSet (e v) \ H.leafSet := by
    rw [Set.image_sdiff e.injective, iso_image_neighborSet, e.image_leafSet]
  rw [← himg]
  exact and_congr Iff.rfl ⟨fun h _ ⟨x, hx, he⟩ _ ⟨y, hy, he'⟩ ↦ he ▸ he' ▸ congrArg e (h hx hy),
    fun h x hx y hy ↦ e.injective (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩

/-- Every finite tree with at least `2` vertices has an end-support vertex. -/
theorem IsTree.exists_isEndSupportVertex [Finite V] (hT : T.IsTree) (h2 : 2 ≤ Nat.card V) :
    ∃ v : V, T.IsEndSupportVertex v := by
  classical
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rcases Nat.lt_trichotomy {u : V | T.IsNonLeaf u}.ncard 1 with h0 | h1 | _
  · have hempty : {u : V | T.IsNonLeaf u} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    obtain ⟨v⟩ := hT.connected.nonempty
    obtain ⟨w, hvw⟩ := exists_adj_of_connected_nontrivial hT.connected v
    have hleaf : ∀ x : V, T.IsLeaf x := fun x ↦ by
      by_contra hl
      have hxN : x ∈ ({u : V | T.IsNonLeaf u} : Set V) :=
        (isNonLeaf_iff_not_isLeaf hT.connected).mpr hl
      rw [hempty] at hxN; exact hxN
    exact ⟨v, ⟨w, hvw, hleaf w⟩, fun x hx _ _ ↦ False.elim (hx.2 (hleaf x))⟩
  · obtain ⟨c, ⟨w, hcw, _⟩, heq, _, _⟩ := hT.eq_starGraph_of_ncard_isNonLeaf_eq_one h1
    have hleaf : ∀ x : V, T.Adj c x → T.IsLeaf x := fun x hcx ↦
      ⟨c, hcx.symm, fun _ hz ↦
        (starGraph_adj.mp (heq ▸ hz)).2.resolve_left (T.ne_of_adj hcx).symm⟩
    exact ⟨c, ⟨w, hcw, hleaf w hcw⟩, fun x hx _ _ ↦ False.elim (hx.2 (hleaf x hx.1))⟩
  · obtain ⟨v, u, _, ⟨a, ha, b, hb, hab⟩, _, huniq⟩ := hT.exists_isEndStemPair (by omega)
    have hsup : T.IsSupportVertex v := by
      by_cases hau : a = u
      · exact ⟨b, hb, not_not.mp (mt (isNonLeaf_iff_not_isLeaf hT.connected).mpr
          fun h ↦ (hau ▸ hab.symm) (huniq b hb h))⟩
      · exact ⟨a, ha, not_not.mp (mt (isNonLeaf_iff_not_isLeaf hT.connected).mpr
          fun h ↦ hau (huniq a ha h))⟩
    exact ⟨v, hsup, fun x ⟨hvx, hx⟩ y ⟨hvy, hy⟩ ↦
      (huniq x hvx ((isNonLeaf_iff_not_isLeaf hT.connected).mpr hx)).trans
        (huniq y hvy ((isNonLeaf_iff_not_isLeaf hT.connected).mpr hy)).symm⟩

/-- In a finite tree with at least `3` vertices and no degree-`2` vertices, every end-support
vertex has at least `2` leaf neighbors. -/
theorem two_le_ncard_leafNeighbors_of_isEndSupportVertex [Finite V] (hT : T.IsTree)
    (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) (h3 : 3 ≤ Nat.card V)
    {u : V} (hu : T.IsEndSupportVertex u) : 2 ≤ (T.leafNeighbors u).ncard := by
  have h2 := Set.one_lt_ncard_iff_nontrivial.mpr (hu.1.isNonLeaf_of_three_le_card hT.connected h3)
  have h3deg : 3 ≤ (T.neighborSet u).ncard := by have := hdeg2 u; omega
  have hsub : T.neighborSet u ⊆ T.leafNeighbors u ∪ (T.neighborSet u \ T.leafSet) := fun _ hw ↦
    (Classical.em (_ ∈ T.leafSet)).elim (fun h ↦ Or.inl ⟨hw, h⟩) (fun h ↦ Or.inr ⟨hw, h⟩)
  have hle1 : (T.neighborSet u \ T.leafSet).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr hu.2
  have hunion := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Set.ncard_union_le (T.leafNeighbors u) (T.neighborSet u \ T.leafSet))
  omega

end EndSupport

/-! ### 2. Degree-Two Smoothing -/

section SuppressVertex

variable {V W : Type*} {G T : SimpleGraph V}

/-- Single-vertex smoothing `G.suppressVertex u` deletes vertex `u` and joins all distinct pairs of
neighbors of `u` (alongside all remaining edges of `G`). -/
def suppressVertex (G : SimpleGraph V) (u : V) : SimpleGraph {v : V // v ≠ u} where
  Adj a b := a ≠ b ∧ (G.Adj a.val b.val ∨ (G.Adj a.val u ∧ G.Adj b.val u))
  symm.symm _ _ := by
    rintro ⟨hne, h | ⟨ha, hb⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨hb, ha⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.suppressVertex`. -/
lemma suppressVertex_def (G : SimpleGraph V) (u : V) :
    (G.suppressVertex u).Adj = fun a b ↦ a ≠ b ∧ (G.Adj a.val b.val ∨ (G.Adj a.val u ∧
        G.Adj b.val u)) :=
  (rfl)

/-- Adjacency characterization for `SimpleGraph.suppressVertex`. -/
@[simp, grind =] theorem suppressVertex_adj {G : SimpleGraph V} {u : V} {a b : {v : V // v ≠ u}} :
    (G.suppressVertex u).Adj a b ↔ a ≠ b ∧ (G.Adj a.val b.val ∨ (G.Adj a.val u ∧ G.Adj b.val u)) :=
  (Iff.rfl)

private lemma mem_internalVertices_iff_of_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {w : V} : w ∈ p.internalVertices ↔ w ∈ p.support ∧ w ≠ u ∧ w ≠ v := by
  cases p with
  | nil => simp
  | @cons _ x _ _ q =>
    cases q with
    | nil =>
      simp only [Walk.internalVertices_cons_nil, List.not_mem_nil, Walk.support_cons,
        Walk.support_nil, List.mem_cons, false_iff, not_and]
      rintro (rfl | rfl | hm) h1 h2 <;> [exact h1 rfl; exact h2 rfl; exact hm]
    | @cons _ y _ h₁ r =>
      have hnd := hp.support_nodup
      rw [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
      have hne := Walk.support_ne_nil (Walk.cons h₁ r)
      have happ := List.dropLast_append_getLast hne
      rw [show (Walk.cons h₁ r).support.getLast hne = v by simp] at happ
      have hndq : (Walk.cons h₁ r).support.Nodup := (List.nodup_cons.mp hnd).2
      rw [← happ, List.nodup_append] at hndq
      refine ⟨fun hw ↦ ⟨List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hw),
          fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_of_mem_dropLast hw),
          fun heq ↦ by subst heq; exact hndq.2.2 _ hw _ (List.mem_singleton.mpr rfl) rfl⟩,
        fun ⟨hw, hwu, hwv⟩ ↦ ?_⟩
      have hq := (List.mem_cons.mp hw).resolve_left hwu
      rw [← happ, List.mem_append, List.mem_singleton] at hq
      exact hq.resolve_right hwv

private lemma exists_pair_neighborSet_eq_pair {α : Type*} {s : Set α} (hs : s.ncard = 2) :
    ∃ a b : α, a ≠ b ∧ s = {a, b} := by
  classical
  have hfin : s.Finite := Set.finite_of_ncard_pos (by omega)
  have hcard : hfin.toFinset.card = 2 := by rw [← Set.ncard_eq_toFinset_card _ hfin, hs]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  exact ⟨a, b, hab, Set.ext fun x ↦ by simpa [hfin.mem_toFinset] using Finset.ext_iff.mp heq x⟩

private lemma sym2_suppressVertex_eq {G : SimpleGraph V} {u a₁ a₂ : V}
    (hnb : G.neighborSet u = {a₁, a₂}) (ha₁ : a₁ ≠ u) (ha₂ : a₂ ≠ u)
    {c d : {v : V // v ≠ u}} (hcd : (G.suppressVertex u).Adj c d) (hnot : ¬ G.Adj c.val d.val) :
    s(c, d) = s(⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩) := by
  rcases (suppressVertex_adj.mp hcd).2 with h | ⟨hc, hd⟩
  · exact (hnot h).elim
  · have hcm : c.val ∈ ({a₁, a₂} : Set V) := hnb ▸ (show c.val ∈ G.neighborSet u from hc.symm)
    have hdm : d.val ∈ ({a₁, a₂} : Set V) := hnb ▸ (show d.val ∈ G.neighborSet u from hd.symm)
    rcases hcm with hc1 | hc2 <;> rcases hdm with hd1 | hd2
    · exact False.elim ((suppressVertex_adj.mp hcd).1 (Subtype.ext (hc1.trans hd1.symm)))
    · rw [show c = ⟨a₁, ha₁⟩ from Subtype.ext hc1, show d = ⟨a₂, ha₂⟩ from Subtype.ext hd2]
    · rw [show c = ⟨a₂, ha₂⟩ from Subtype.ext hc2, show d = ⟨a₁, ha₁⟩ from Subtype.ext hd1,
        Sym2.eq_swap]
    · exact False.elim ((suppressVertex_adj.mp hcd).1 (Subtype.ext (hc2.trans hd2.symm)))

private lemma exists_walk_map_of_edges {G : SimpleGraph V} {H : SimpleGraph W} (f : W → V) :
    ∀ {x y : W} (q : H.Walk x y),
      (∀ c d : W, H.Adj c d → s(c, d) ∈ q.edges → G.Adj (f c) (f d)) →
      ∃ p : G.Walk (f x) (f y), p.support = q.support.map f
  | _, _, .nil, _ => ⟨Walk.nil, rfl⟩
  | x, _, .cons (v := z) hxz q', hf => by
    obtain ⟨p', hp'⟩ := exists_walk_map_of_edges f q'
      (fun c d hcd he ↦ hf c d hcd (List.mem_cons_of_mem _ he))
    exact ⟨Walk.cons (hf x z hxz List.mem_cons_self) p',
      by rw [Walk.support_cons, hp', Walk.support_cons, List.map_cons]⟩

private lemma exists_walk_suppressVertex_of_notMem {u : V} :
    ∀ {a b : V} (ha : a ≠ u) (hb : b ≠ u) (r : G.Walk a b),
      (∀ z ∈ r.support, z ≠ u) →
      ∃ q : (G.suppressVertex u).Walk ⟨a, ha⟩ ⟨b, hb⟩, q.support.map Subtype.val = r.support
  | _, _, _, _, .nil, _ => ⟨Walk.nil, rfl⟩
  | a, b, ha, hb, .cons (v := v) h₀ r', hno => by
    have hv := hno v (List.mem_cons_of_mem _ (Walk.start_mem_support r'))
    obtain ⟨q', hq'⟩ := exists_walk_suppressVertex_of_notMem hv hb r'
      (fun z hz ↦ hno z (List.mem_cons_of_mem _ hz))
    refine ⟨Walk.cons (suppressVertex_adj.mpr
      ⟨fun h ↦ G.ne_of_adj h₀ (congrArg Subtype.val h), Or.inl h₀⟩) q', ?_⟩
    rw [Walk.support_cons, List.map_cons, hq', Walk.support_cons]

private lemma walk_suppressVertex_of_isPath_core {u : V} :
    ∀ {a b : V} (ha : a ≠ u) (hb : b ≠ u) (p : G.Walk a b), p.IsPath →
      ∃ q : (G.suppressVertex u).Walk ⟨a, ha⟩ ⟨b, hb⟩,
        q.IsPath ∧ (1 ≤ p.length → 1 ≤ q.length) ∧ ∀ w ∈ q.support, w.val ∈ p.support
  | _, _, _, _, .nil, _ => ⟨Walk.nil, Walk.IsPath.nil, fun h ↦ by simp at h, by simp⟩
  | a, b, ha, hb, .cons (v := v) h₀ p', hp => by
    by_cases hv : v = u
    · cases p' with
      | nil => exact absurd hv hb
      | @cons _ c _ h₁ r =>
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        have hc : c ≠ u := fun h ↦ hnd.2.1 (by rw [hv, ← h]; exact Walk.start_mem_support r)
        have hne : a ≠ c :=
          fun h ↦ hnd.1 (by rw [h]; exact List.mem_cons_of_mem _ (Walk.start_mem_support r))
        obtain ⟨r', hr'_map⟩ := exists_walk_suppressVertex_of_notMem hc hb r
          (fun z hz hzu ↦ hnd.2.1 (by rw [hv, ← hzu]; exact hz))
        have hr'_path : r'.IsPath := Walk.IsPath.mk'
          (by rw [← List.nodup_map_iff Subtype.val_injective, hr'_map]; exact hnd.2.2)
        have hadj : (G.suppressVertex u).Adj ⟨a, ha⟩ ⟨c, hc⟩ :=
          ⟨fun h ↦ hne (congrArg Subtype.val h), Or.inr ⟨hv ▸ h₀, (hv ▸ h₁).symm⟩⟩
        have ha_not : ⟨a, ha⟩ ∉ r'.support :=
          fun hm ↦ hnd.1 (List.mem_cons_of_mem _ (hr'_map ▸ List.mem_map_of_mem hm))
        refine ⟨Walk.cons hadj r', (Walk.cons_isPath_iff hadj r').mpr ⟨hr'_path, ha_not⟩,
          fun _ ↦ by simp, fun w hw ↦ (List.mem_cons.mp hw).elim (fun h ↦ h ▸
            Walk.start_mem_support _) (fun hwr ↦ List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (hr'_map ▸ List.mem_map_of_mem hwr)))⟩
    · obtain ⟨q', hq'_path, _, hq'_supp⟩ := walk_suppressVertex_of_isPath_core hv hb p' hp.of_cons
      have hadj : (G.suppressVertex u).Adj ⟨a, ha⟩ ⟨v, hv⟩ :=
        ⟨fun h ↦ G.ne_of_adj h₀ (congrArg Subtype.val h), Or.inl h₀⟩
      have ha_not : ⟨a, ha⟩ ∉ q'.support :=
        fun hm ↦ (List.nodup_cons.mp hp.support_nodup).1 (hq'_supp ⟨a, ha⟩ hm)
      refine ⟨Walk.cons hadj q', (Walk.cons_isPath_iff hadj q').mpr ⟨hq'_path, ha_not⟩,
        fun _ ↦ by simp, fun w hw ↦ (List.mem_cons.mp hw).elim (fun h ↦ h ▸
          Walk.start_mem_support _) (fun hwq ↦ List.mem_cons_of_mem _ (hq'_supp w hwq))⟩

private lemma walk_suppressVertex_of_isPath {u a b : V} (ha : a ≠ u) (hb : b ≠ u)
    (p : G.Walk a b) (hp : p.IsPath) :
    ∃ q : (G.suppressVertex u).Walk ⟨a, ha⟩ ⟨b, hb⟩, q.IsPath ∧ (1 ≤ p.length → 1 ≤ q.length) ∧
      (∀ w ∈ q.support, w.val ∈ p.support) ∧
      (∀ w ∈ q.internalVertices, w.val ∈ p.internalVertices) := by
  obtain ⟨q, hq_path, hq_len, hq_supp⟩ := walk_suppressVertex_of_isPath_core ha hb p hp
  refine ⟨q, hq_path, hq_len, hq_supp, fun w hw ↦ ?_⟩
  rw [mem_internalVertices_iff_of_isPath hq_path] at hw
  rw [mem_internalVertices_iff_of_isPath hp]
  exact ⟨hq_supp w hw.1, fun h1 ↦ hw.2.1 (Subtype.ext h1), fun h2 ↦ hw.2.2 (Subtype.ext h2)⟩

private lemma walk_of_isPath_suppressVertex_core {u : V} (a₁ a₂ : V) (ha₁ : G.Adj a₁ u)
    (ha₂ : G.Adj a₂ u) (hnb : G.neighborSet u = {a₁, a₂}) :
    ∀ {x y : {v : V // v ≠ u}} (q : (G.suppressVertex u).Walk x y), q.IsPath →
      ∃ p : G.Walk x.val y.val, p.IsPath ∧ (1 ≤ q.length → 1 ≤ p.length) ∧
        ∀ w ∈ p.support, w = u ∨ ∃ w' ∈ q.support, w'.val = w
  | _, _, .nil, _ => ⟨Walk.nil, Walk.IsPath.nil, fun h ↦ by simp at h, fun _ hw ↦
      Or.inr ⟨_, Walk.start_mem_support _, (List.mem_singleton.mp hw).symm⟩⟩
  | x, _, .cons (v := z) hxz q', hq => by
    by_cases hG_xz : G.Adj x.val z.val
    · obtain ⟨p', hp'_path, _, hp'_supp⟩ :=
        walk_of_isPath_suppressVertex_core a₁ a₂ ha₁ ha₂ hnb q' hq.of_cons
      have hx_not : x.val ∉ p'.support := fun hm ↦ by
        rcases hp'_supp x.val hm with hxu | ⟨w', hw', hweq⟩
        · exact x.property hxu
        · exact (List.nodup_cons.mp hq.support_nodup).1 ((Subtype.ext hweq : w' = x) ▸ hw')
      refine ⟨Walk.cons hG_xz p', (Walk.cons_isPath_iff hG_xz p').mpr ⟨hp'_path, hx_not⟩,
        fun _ ↦ by simp, fun w hw ↦ ?_⟩
      rcases List.mem_cons.mp hw with rfl | hwp'
      · exact Or.inr ⟨x, Walk.start_mem_support _, rfl⟩
      · rcases hp'_supp w hwp' with rfl | ⟨w', hw', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', rfl⟩
    · have hed := sym2_suppressVertex_eq hnb (G.ne_of_adj ha₁) (G.ne_of_adj ha₂) hxz hG_xz
      have hnot_ed : s(⟨a₁, G.ne_of_adj ha₁⟩, ⟨a₂, G.ne_of_adj ha₂⟩) ∉ q'.edges := by
        have hnd := hq.isTrail.edges_nodup; rw [Walk.edges_cons, List.nodup_cons, hed] at hnd
        exact hnd.1
      obtain ⟨p', hp'_supp⟩ := exists_walk_map_of_edges (G := G) Subtype.val q'
        fun c d hcd he ↦ by
          by_contra hnot; exact hnot_ed ((sym2_suppressVertex_eq hnb _ _ hcd hnot) ▸ he)
      have hp'_path : p'.IsPath := Walk.IsPath.mk'
        (by rw [hp'_supp]; exact hq.of_cons.support_nodup.map Subtype.val_injective)
      rcases (suppressVertex_adj.mp hxz).2 with h | ⟨hxu, hzu⟩
      · exact (hG_xz h).elim
      · have hu_not : u ∉ p'.support := fun hm ↦ by
          rw [hp'_supp, List.mem_map] at hm; obtain ⟨w', -, hwu⟩ := hm; exact w'.property hwu
        have hx_not : x.val ∉ p'.support := fun hm ↦ by
          rw [hp'_supp, List.mem_map] at hm; obtain ⟨w', hw', hwx⟩ := hm
          exact (List.nodup_cons.mp hq.support_nodup).1 ((Subtype.ext hwx : w' = x) ▸ hw')
        have hp_path : (Walk.cons hxu (Walk.cons hzu.symm p')).IsPath := by
          rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
          exact ⟨⟨hp'_path, hu_not⟩, fun hm ↦ (List.mem_cons.mp hm).elim x.property hx_not⟩
        refine ⟨Walk.cons hxu (Walk.cons hzu.symm p'), hp_path, fun _ ↦ by simp, fun w hw ↦ ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw1
        · exact Or.inr ⟨x, Walk.start_mem_support _, rfl⟩
        · rcases List.mem_cons.mp hw1 with rfl | hwp'
          · exact Or.inl rfl
          · rw [hp'_supp, List.mem_map] at hwp'; obtain ⟨w', hw', rfl⟩ := hwp'
            exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', rfl⟩

private lemma walk_of_isPath_suppressVertex {u : V} (a₁ a₂ : V) (ha₁ : G.Adj a₁ u)
    (ha₂ : G.Adj a₂ u) (hnb : G.neighborSet u = {a₁, a₂})
    {x y : {v : V // v ≠ u}} (q : (G.suppressVertex u).Walk x y) (hq : q.IsPath) :
    ∃ p : G.Walk x.val y.val, p.IsPath ∧ (1 ≤ q.length → 1 ≤ p.length) ∧
      (∀ w ∈ p.support, w = u ∨ ∃ w' ∈ q.support, w'.val = w) ∧
      (∀ w ∈ p.internalVertices, w = u ∨ ∃ w' ∈ q.internalVertices, w'.val = w) := by
  obtain ⟨p, hp_path, hp_len, hp_supp⟩ := walk_of_isPath_suppressVertex_core a₁ a₂ ha₁ ha₂ hnb q hq
  refine ⟨p, hp_path, hp_len, hp_supp, fun w hw ↦ ?_⟩
  rw [mem_internalVertices_iff_of_isPath hp_path] at hw
  rcases hp_supp w hw.1 with rfl | ⟨w', hw'q, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w', (mem_internalVertices_iff_of_isPath hq).mpr ⟨hw'q,
      fun h ↦ hw.2.1 (congrArg Subtype.val h), fun h ↦ hw.2.2 (congrArg Subtype.val h)⟩, rfl⟩

private lemma reachable_deleteEdges_lift {u : V} {x y : {v : V // v ≠ u}} :
    ∀ {c d : {v : V // v ≠ u}},
      ((T.suppressVertex u).deleteEdges {s(x, y)}).Walk c d →
      (T.deleteEdges {s(x.val, y.val)}).Reachable c.val d.val
  | _, _, .nil => Reachable.refl _
  | c, _, .cons (v := b) hab q' => by
    classical
    have ih := reachable_deleteEdges_lift q'
    obtain ⟨hab_adj, hab_ne⟩ := deleteEdges_adj.mp hab
    have hne_s : s(c.val, b.val) ∉ ({s(x.val, y.val)} : Set (Sym2 V)) := fun heq ↦ hab_ne <| by
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
      exact heq.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)
    by_cases hT_cb : T.Adj c.val b.val
    · exact Reachable.trans ⟨Walk.cons (deleteEdges_adj.mpr ⟨hT_cb, hne_s⟩) Walk.nil⟩ ih
    · obtain ⟨hau, hbu⟩ := (suppressVertex_adj.mp hab_adj).2.resolve_left hT_cb
      have h1 : s(c.val, u) ∉ ({s(x.val, y.val)} : Set (Sym2 V)) := by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]; rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
          [exact y.property h.symm; exact x.property h.symm]
      have h2 : s(u, b.val) ∉ ({s(x.val, y.val)} : Set (Sym2 V)) := by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
          [exact x.property h.symm; exact y.property h.symm]
      exact Reachable.trans ⟨Walk.cons (deleteEdges_adj.mpr ⟨hau, h1⟩)
        (Walk.cons (deleteEdges_adj.mpr ⟨hbu.symm, h2⟩) Walk.nil)⟩ ih

/-- Smoothing a degree-`2` vertex of a tree yields a tree. -/
theorem IsTree.isTree_suppressVertex (hT : T.IsTree) {u : V} (hu : (T.neighborSet u).ncard = 2) :
    (T.suppressVertex u).IsTree := by
  obtain ⟨a₁, a₂, _, hnb⟩ := exists_pair_neighborSet_eq_pair hu
  have ha₁ : T.Adj a₁ u := (hnb.symm ▸ Set.mem_insert a₁ _ : a₁ ∈ T.neighborSet u).symm
  have ha₂ : T.Adj a₂ u := (hnb.symm ▸ Set.mem_insert_of_mem a₁ rfl : a₂ ∈ T.neighborSet u).symm
  have hconn : (T.suppressVertex u).Connected := by
    have : Nonempty {v : V // v ≠ u} := ⟨⟨a₁, T.ne_of_adj ha₁⟩⟩
    exact ⟨fun x y ↦ ⟨(walk_suppressVertex_of_isPath x.property y.property
        (hT.uniquePath x.val y.val)
      (hT.uniquePath_isPath x.val y.val)).choose⟩⟩
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
  rw [isBridge_iff]; rintro ⟨q⟩
  by_cases hT_xy : T.Adj x.val y.val
  · exact (isBridge_iff.mp (hT.isBridge_of_adj hT_xy)) (reachable_deleteEdges_lift q)
  · rcases (suppressVertex_adj.mp hxy).2 with h | ⟨hxu, hyu⟩
    · exact hT_xy h
    · have heq_xy := sym2_suppressVertex_eq hnb (T.ne_of_adj ha₁) (T.ne_of_adj ha₂) hxy hT_xy
      obtain ⟨q_T, -⟩ := exists_walk_map_of_edges (G := T.deleteEdges {s(x.val, u)})
        Subtype.val q fun c d hcd he ↦ by
          obtain ⟨hcd_adj, hcd_ne⟩ := deleteEdges_adj.mp hcd
          have hT_cd : T.Adj c.val d.val := by
            by_contra hnot
            exact hcd_ne (heq_xy ▸ (sym2_suppressVertex_eq hnb _ _ hcd_adj hnot) ▸ rfl)
          refine deleteEdges_adj.mpr ⟨hT_cd, fun hm ↦ ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
          rcases hm with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact d.property h; exact c.property h]
      have hyu_del : (T.deleteEdges {s(x.val, u)}).Adj y.val u := by
        refine deleteEdges_adj.mpr ⟨hyu, fun hm ↦ ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
        rcases hm with ⟨h, _⟩ | ⟨_, h⟩ <;>
          [exact (suppressVertex_adj.mp hxy).1 (Subtype.ext h.symm); exact x.property h.symm]
      exact (isBridge_iff.mp (hT.isBridge_of_adj hxu)) ⟨q_T.concat hyu_del⟩

/-- Smoothing a degree-`2` vertex `u` of a tree preserves the neighborhood cardinality of every
remaining vertex `x ≠ u`. -/
theorem IsTree.ncard_neighborSet_suppressVertex (hT : T.IsTree) {u : V}
    (hu : (T.neighborSet u).ncard = 2) (x : {v : V // v ≠ u}) :
    ((T.suppressVertex u).neighborSet x).ncard = (T.neighborSet x.val).ncard := by
  classical
  by_cases hxu : T.Adj x.val u
  · obtain ⟨a₁, a₂, hne, hnb⟩ := exists_pair_neighborSet_eq_pair hu
    have hxm : x.val ∈ ({a₁, a₂} : Set V) := hnb ▸ (show x.val ∈ T.neighborSet u from hxu.symm)
    obtain ⟨y₀, hy₀_ne, hy₀_adj, hy₀_mem⟩ : ∃ y₀ : V, y₀ ≠ x.val ∧ T.Adj u y₀ ∧
        ∀ z : V, T.Adj z u → z ≠ x.val → z = y₀ := by
      rcases hxm with rfl | rfl
      · exact ⟨a₂, hne.symm, show a₂ ∈ T.neighborSet u by rw [hnb]; simp, fun z hz hzx ↦
          (show z ∈ ({x.val, a₂} : Set V) from hnb ▸ hz.symm).resolve_left hzx⟩
      · exact ⟨a₁, hne, show a₁ ∈ T.neighborSet u by rw [hnb]; simp, fun z hz hzx ↦
          (show z ∈ ({a₁, x.val} : Set V) from hnb ▸ hz.symm).resolve_right hzx⟩
    have hy₀_not_adj : ¬ T.Adj x.val y₀ := fun hadj ↦
      hT.isAcyclic.cliqueFree_three {x.val, u, y₀} (is3Clique_triple_iff.mpr ⟨hxu, hadj, hy₀_adj⟩)
    have himg : Subtype.val '' (T.suppressVertex u).neighborSet x =
        insert y₀ (T.neighborSet x.val \ {u}) := by
      ext z
      simp only [Set.mem_image, mem_neighborSet, suppressVertex_adj, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, ⟨hwx, hxw | ⟨_, hwu⟩⟩, rfl⟩
        · exact Or.inr ⟨hxw, w.property⟩
        · exact Or.inl (hy₀_mem w.val hwu (fun h ↦ hwx (Subtype.ext h.symm)))
      · rintro (hz | ⟨hxz, hzu⟩)
        · subst hz; exact ⟨⟨z, (T.ne_of_adj hy₀_adj).symm⟩,
            ⟨fun h ↦ hy₀_ne (congrArg Subtype.val h.symm), Or.inr ⟨hxu, hy₀_adj.symm⟩⟩, rfl⟩
        · exact ⟨⟨z, hzu⟩, ⟨fun h ↦ (T.ne_of_adj hxz) (congrArg Subtype.val h), Or.inl hxz⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    by_cases hfin : (T.neighborSet x.val).Finite
    · have hy₀_notMem : y₀ ∉ T.neighborSet x.val \ {u} := fun h ↦ hy₀_not_adj h.1
      rw [Set.ncard_insert_of_notMem hy₀_notMem hfin.sdiff,
        Set.ncard_sdiff_singleton_add_one hxu hfin]
    · have hinf : (insert y₀ (T.neighborSet x.val \ {u})).Infinite :=
        (Set.Infinite.sdiff hfin (Set.finite_singleton u)).mono (Set.subset_insert _ _)
      rw [Set.Infinite.ncard hinf, Set.Infinite.ncard hfin]
  · have himg : Subtype.val '' (T.suppressVertex u).neighborSet x = T.neighborSet x.val := by
      ext z; simp only [Set.mem_image, mem_neighborSet, suppressVertex_adj]
      refine ⟨?_, fun hxz ↦ ⟨⟨z, fun h ↦ hxu (h ▸ hxz)⟩,
        ⟨fun h ↦ (T.ne_of_adj hxz) (congrArg Subtype.val h), Or.inl hxz⟩, rfl⟩⟩
      rintro ⟨w, ⟨_, h | ⟨h, _⟩⟩, rfl⟩ <;> [exact h; exact (hxu h).elim]
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]

/-- Smoothing a degree-`2` vertex of a tree preserves leaf status on all remaining vertices. -/
theorem IsTree.isLeaf_suppressVertex_iff (hT : T.IsTree) {u : V} (hu : (T.neighborSet u).ncard = 2)
    (x : {v : V // v ≠ u}) : (T.suppressVertex u).IsLeaf x ↔ T.IsLeaf x.val := by
  rw [isLeaf_iff_ncard_neighborSet_eq_one, isLeaf_iff_ncard_neighborSet_eq_one,
    hT.ncard_neighborSet_suppressVertex hu x]

/-- Every vertex on the unique path between `x` and `y` in `T.suppressVertex u` already lies on
the unique path between `x.1` and `y.1` in `T`. -/
theorem IsTree.support_uniquePath_suppressVertex_subset (hT : T.IsTree) {u : V}
    (hu : (T.neighborSet u).ncard = 2) {x y : {v : V // v ≠ u}} :
    ∀ w ∈ ((hT.isTree_suppressVertex hu).uniquePath x y).support,
      w.val ∈ (hT.uniquePath x.val y.val).support := by
  intro w hw
  obtain ⟨q, hq_path, _, hq_supp, _⟩ :=
    walk_suppressVertex_of_isPath x.property y.property (hT.uniquePath x.val y.val)
        (hT.uniquePath_isPath x.val y.val)
  rw [← (hT.isTree_suppressVertex hu).uniquePath_eq_of_isPath hq_path] at hw
  exact hq_supp w hw

/-- Disjointness of unique paths in `T.suppressVertex u` lifts to disjointness of the
corresponding unique paths in `T` (including at the smoothed degree-`2` vertex `u`). -/
theorem IsTree.disjoint_uniquePath_of_suppressVertex (hT : T.IsTree) {u : V}
    (hu : (T.neighborSet u).ncard = 2) {x₁ y₁ x₂ y₂ : {v : V // v ≠ u}}
    (hdisj : ∀ w, w ∈ ((hT.isTree_suppressVertex hu).uniquePath x₁ y₁).support →
      w ∉ ((hT.isTree_suppressVertex hu).uniquePath x₂ y₂).support) :
    ∀ w, w ∈ (hT.uniquePath x₁.val y₁.val).support → w ∉ (hT.uniquePath x₂.val y₂.val).support := by
  let T' := T.suppressVertex u
  have hT' := hT.isTree_suppressVertex hu
  obtain ⟨a₁, a₂, _, hnb⟩ := exists_pair_neighborSet_eq_pair hu
  have ha₁ : T.Adj a₁ u := (hnb.symm ▸ Set.mem_insert a₁ _ : a₁ ∈ T.neighborSet u).symm
  have ha₂ : T.Adj a₂ u := (hnb.symm ▸ Set.mem_insert_of_mem a₁ rfl : a₂ ∈ T.neighborSet u).symm
  let a₁' : {v : V // v ≠ u} := ⟨a₁, T.ne_of_adj ha₁⟩
  let a₂' : {v : V // v ≠ u} := ⟨a₂, T.ne_of_adj ha₂⟩
  have hmem_edge : ∀ {a b : {v : V // v ≠ u}},
      u ∈ (hT.uniquePath a.val b.val).support → s(a₁', a₂') ∈ (hT'.uniquePath a b).edges := by
    intro a b hu_mem
    by_contra hnot
    obtain ⟨p₀, hp₀_supp⟩ := exists_walk_map_of_edges (G := T) Subtype.val
      (hT'.uniquePath a b) fun c d hcd he ↦ by
        by_contra hno; exact hnot ((sym2_suppressVertex_eq hnb _ _ hcd hno) ▸ he)
    have hp₀_path : p₀.IsPath := Walk.IsPath.mk'
      (by rw [hp₀_supp]; exact (hT'.uniquePath_isPath a b).support_nodup.map Subtype.val_injective)
    rw [← hT.uniquePath_eq_of_isPath hp₀_path, hp₀_supp, List.mem_map] at hu_mem
    obtain ⟨z, -, hzu⟩ := hu_mem; exact z.property hzu
  intro w hw₁ hw₂
  by_cases hwu : w = u
  · subst hwu
    exact hdisj a₁' (Walk.fst_mem_support_of_mem_edges _ (hmem_edge hw₁))
      (Walk.fst_mem_support_of_mem_edges _ (hmem_edge hw₂))
  · obtain ⟨p₁, hp₁_path, _, hp₁_supp, _⟩ :=
      walk_of_isPath_suppressVertex a₁ a₂ ha₁ ha₂ hnb (hT'.uniquePath x₁ y₁)
        (hT'.uniquePath_isPath x₁ y₁)
    obtain ⟨p₂, hp₂_path, _, hp₂_supp, _⟩ :=
      walk_of_isPath_suppressVertex a₁ a₂ ha₁ ha₂ hnb (hT'.uniquePath x₂ y₂)
        (hT'.uniquePath_isPath x₂ y₂)
    rw [← hT.uniquePath_eq_of_isPath hp₁_path] at hw₁
    rw [← hT.uniquePath_eq_of_isPath hp₂_path] at hw₂
    obtain ⟨w₁, hw₁q, hw₁_eq⟩ := (hp₁_supp w hw₁).resolve_left hwu
    obtain ⟨w₂, hw₂q, hw₂_eq⟩ := (hp₂_supp w hw₂).resolve_left hwu
    exact hdisj w₁ hw₁q ((Subtype.ext (hw₁_eq.trans hw₂_eq.symm)) ▸ hw₂q)

end SuppressVertex

section SuppressDegTwo

variable {V W : Type*} {G T : SimpleGraph V} {H : SimpleGraph W}

/-- Global degree-`2` smoothing `G.suppressDegTwo` restricts to vertices of degree different from
`2`, joining distinct vertices `a, b` whenever they are adjacent in `G` or connected by a simple
path of length at least `1` all of whose internal vertices have degree `2` in `G`. -/
def suppressDegTwo (G : SimpleGraph V) : SimpleGraph {v : V | (G.neighborSet v).ncard ≠ 2} where
  Adj a b := a ≠ b ∧ (G.Adj a.val b.val ∨ ∃ p : G.Walk a.val b.val,
    p.IsPath ∧ 1 ≤ p.length ∧ ∀ w ∈ p.internalVertices, (G.neighborSet w).ncard = 2)
  symm.symm _ _ := by
    rintro ⟨hne, hadj | ⟨p, hp, hlen, hint⟩⟩
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · refine ⟨hne.symm, Or.inr ⟨p.reverse, hp.reverse, by simpa using hlen, fun w hw ↦ ?_⟩⟩
      rw [Walk.internalVertices_reverse, List.mem_reverse] at hw; exact hint w hw
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.suppressDegTwo`. -/
lemma suppressDegTwo_def (G : SimpleGraph V) :
    G.suppressDegTwo.Adj = fun a b ↦ a ≠ b ∧ (G.Adj a.val b.val ∨ ∃ p : G.Walk a.val b.val,
      p.IsPath ∧ 1 ≤ p.length ∧ ∀ w ∈ p.internalVertices, (G.neighborSet w).ncard = 2) :=
  (rfl)

/-- Adjacency characterization for `SimpleGraph.suppressDegTwo`. -/
theorem suppressDegTwo_adj {G : SimpleGraph V}
    {a b : {v : V | (G.neighborSet v).ncard ≠ 2}} :
    G.suppressDegTwo.Adj a b ↔ a ≠ b ∧ (G.Adj a.val b.val ∨ ∃ p : G.Walk a.val b.val,
      p.IsPath ∧ 1 ≤ p.length ∧ ∀ w ∈ p.internalVertices, (G.neighborSet w).ncard = 2) :=
  (Iff.rfl)

private lemma adj_walk_isPath {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    (Walk.cons h Walk.nil).IsPath :=
  (Walk.cons_isPath_iff h Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [G.ne_of_adj h]⟩

private lemma suppressDegTwo_adj_iff_exists_isPath {G : SimpleGraph V}
    {a b : {v : V | (G.neighborSet v).ncard ≠ 2}} :
    G.suppressDegTwo.Adj a b ↔ a ≠ b ∧ ∃ p : G.Walk a.val b.val,
      p.IsPath ∧ 1 ≤ p.length ∧ ∀ w ∈ p.internalVertices, (G.neighborSet w).ncard = 2 := by
  rw [suppressDegTwo_adj]; refine and_congr Iff.rfl ⟨?_, Or.inr⟩
  rintro (h | ⟨p, hp⟩)
  · exact ⟨Walk.cons h Walk.nil, adj_walk_isPath h, by simp, by simp⟩
  · exact ⟨p, hp⟩

private lemma iso_suppressDegTwo_path_mp (e : G ≃g H) {a b : V}
    (h : ∃ p : G.Walk a b,
      p.IsPath ∧ 1 ≤ p.length ∧ ∀ w ∈ p.internalVertices, (G.neighborSet w).ncard = 2) :
    ∃ q : H.Walk (e a) (e b),
      q.IsPath ∧ 1 ≤ q.length ∧ ∀ z ∈ q.internalVertices, (H.neighborSet z).ncard = 2 := by
  obtain ⟨p, hp_path, hp_len, hp_int⟩ := h
  refine ⟨p.map e.toHom, hp_path.map e.injective, by simpa using hp_len, fun z hz ↦ ?_⟩
  rw [Walk.internalVertices_map, List.mem_map] at hz; obtain ⟨w, hw, rfl⟩ := hz
  change (H.neighborSet (e w)).ncard = 2
  rw [← iso_image_neighborSet e w, Set.ncard_image_of_injective _ e.injective]
  exact hp_int w hw

/-- Graph isomorphisms induce isomorphisms on degree-`2`-smoothed graphs. -/
def Iso.suppressDegTwoCongr (e : G ≃g H) : G.suppressDegTwo ≃g H.suppressDegTwo := by
  have hdeg : ∀ v : V, (H.neighborSet (e v)).ncard = (G.neighborSet v).ncard := fun v ↦ by
    rw [← iso_image_neighborSet e v, Set.ncard_image_of_injective _ e.injective]
  let toFun : {v : V | (G.neighborSet v).ncard ≠ 2} →
      {w : W | (H.neighborSet w).ncard ≠ 2} :=
    fun v ↦ ⟨e v.val, by change (H.neighborSet (e v.val)).ncard ≠ 2; rw [hdeg]; exact v.property⟩
  let invFun : {w : W | (H.neighborSet w).ncard ≠ 2} →
      {v : V | (G.neighborSet v).ncard ≠ 2} :=
    fun w ↦ ⟨e.symm w.val, by
      change (G.neighborSet (e.symm w.val)).ncard ≠ 2
      have hv := hdeg (e.symm w.val); simp only [e.apply_symm_apply] at hv; rw [← hv]; exact
          w.property⟩
  refine ⟨⟨toFun, invFun, fun v ↦ Subtype.ext (e.symm_apply_apply v.val),
    fun w ↦ Subtype.ext (e.apply_symm_apply w.val)⟩, fun {a b} ↦ ?_⟩
  change H.suppressDegTwo.Adj (toFun a) (toFun b) ↔ G.suppressDegTwo.Adj a b
  rw [suppressDegTwo_adj, suppressDegTwo_adj]
  have hne : toFun a ≠ toFun b ↔ a ≠ b :=
    not_congr ⟨fun h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)),
      fun h ↦ congrArg toFun h⟩
  rw [hne, show H.Adj (toFun a).val (toFun b).val ↔ G.Adj a.val b.val from e.map_adj_iff]
  refine and_congr Iff.rfl (or_congr Iff.rfl ⟨fun ⟨q, hq_path, hq_len, hq_int⟩ ↦ ?_,
    iso_suppressDegTwo_path_mp e⟩)
  obtain ⟨p, hp_path, hp_len, hp_int⟩ :=
    iso_suppressDegTwo_path_mp e.symm ⟨q, hq_path, hq_len, hq_int⟩
  exact ⟨p.copy (e.symm_apply_apply a.val) (e.symm_apply_apply b.val),
    (Walk.isPath_copy _ _ _).mpr hp_path, by simpa using hp_len,
    fun w hw ↦ hp_int w (by simpa [Walk.internalVertices_def] using hw)⟩

/-- Value formula for `SimpleGraph.Iso.suppressDegTwoCongr`. -/
@[simp] lemma Iso.suppressDegTwoCongr_apply (e : G ≃g H)
    (v : {v : V | (G.neighborSet v).ncard ≠ 2}) : (e.suppressDegTwoCongr v).val = e v.val := (rfl)

/-- Inverse value formula for `SimpleGraph.Iso.suppressDegTwoCongr`. -/
@[simp] lemma Iso.suppressDegTwoCongr_symm_apply (e : G ≃g H)
    (w : {w : W | (H.neighborSet w).ncard ≠ 2}) : (e.suppressDegTwoCongr.symm w).val =
        e.symm w.val :=
  (rfl)

private lemma adj_of_isPath_internal_deg_two {T : SimpleGraph V}
    (h : ∀ v : V, (T.neighborSet v).ncard ≠ 2) {x y : V} (p : T.Walk x y)
    (hp : p.IsPath) (hint : ∀ w ∈ p.internalVertices, (T.neighborSet w).ncard = 2)
    (hne : x ≠ y) : T.Adj x y := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ haw q =>
    cases q with
    | nil => exact haw
    | @cons _ z _ hwz r =>
      have hw_int : w ∈ (Walk.cons haw (Walk.cons hwz r)).internalVertices := by
        rw [mem_internalVertices_iff_of_isPath hp]
        have hnd := hp.support_nodup; simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact ⟨List.mem_cons_of_mem _ (Walk.start_mem_support (Walk.cons hwz r)),
          fun heq ↦ hnd.1 (by rw [heq]; exact List.mem_cons_self),
          fun heq ↦ hnd.2.1 (by rw [heq]; exact Walk.end_mem_support r)⟩
      exact False.elim (h w (hint w hw_int))

/-- When a tree `T` has no vertex of degree `2`, `T.suppressDegTwo` is canonically isomorphic to
`T`. -/
def IsTree.suppressDegTwoIsoOfNoDegTwo (_hT : T.IsTree)
    (h : ∀ v : V, (T.neighborSet v).ncard ≠ 2) : T.suppressDegTwo ≃g T where
  toFun v := v.val
  invFun v := ⟨v, h v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    change T.Adj a.val b.val ↔ T.suppressDegTwo.Adj a b
    rw [suppressDegTwo_adj_iff_exists_isPath]
    exact ⟨fun hadj ↦ ⟨fun heq ↦ T.ne_of_adj hadj (congrArg Subtype.val heq),
        Walk.cons hadj Walk.nil, adj_walk_isPath hadj, by simp, by simp⟩,
      fun ⟨hne, p, hp, _, hint⟩ ↦
        adj_of_isPath_internal_deg_two h p hp hint (fun heq ↦ hne (Subtype.ext heq))⟩

/-- Value formula for `SimpleGraph.IsTree.suppressDegTwoIsoOfNoDegTwo`. -/
@[simp] lemma IsTree.suppressDegTwoIsoOfNoDegTwo_apply (hT : T.IsTree)
    (h : ∀ v : V, (T.neighborSet v).ncard ≠ 2) (v : {v : V | (T.neighborSet v).ncard ≠ 2}) :
    hT.suppressDegTwoIsoOfNoDegTwo h v = v.val := (rfl)

/-- Inverse value formula for `SimpleGraph.IsTree.suppressDegTwoIsoOfNoDegTwo`. -/
@[simp] lemma IsTree.suppressDegTwoIsoOfNoDegTwo_symm_apply (hT : T.IsTree)
    (h : ∀ v : V, (T.neighborSet v).ncard ≠ 2) (v : V) :
    ((hT.suppressDegTwoIsoOfNoDegTwo h).symm v).val = v := (rfl)

/-- Smoothing a single degree-`2` vertex `u` of a tree `T` commutes up to graph isomorphism with
global degree-`2` smoothing. -/
noncomputable def IsTree.suppressDegTwoIsoSuppressVertex (hT : T.IsTree) {u : V}
    (hu : (T.neighborSet u).ncard = 2) :
    T.suppressDegTwo ≃g (T.suppressVertex u).suppressDegTwo := by
  classical
  have hnb_ex := exists_pair_neighborSet_eq_pair hu
  let a₁ := hnb_ex.choose
  let a₂ := hnb_ex.choose_spec.choose
  have hnb : T.neighborSet u = {a₁, a₂} := hnb_ex.choose_spec.choose_spec.2
  have ha₁ : T.Adj a₁ u := (hnb.symm ▸ Set.mem_insert a₁ _ : a₁ ∈ T.neighborSet u).symm
  have ha₂ : T.Adj a₂ u := (hnb.symm ▸ Set.mem_insert_of_mem a₁ rfl : a₂ ∈ T.neighborSet u).symm
  let toFun : {v : V | (T.neighborSet v).ncard ≠ 2} →
      {x : {v : V // v ≠ u} | ((T.suppressVertex u).neighborSet x).ncard ≠ 2} :=
    fun v ↦ ⟨⟨v.val, fun h ↦ v.property (h ▸ hu)⟩, by
      change ((T.suppressVertex u).neighborSet _).ncard ≠ 2
      rw [hT.ncard_neighborSet_suppressVertex hu]; exact v.property⟩
  let invFun : {x : {v : V // v ≠ u} | ((T.suppressVertex u).neighborSet x).ncard ≠ 2} →
      {v : V | (T.neighborSet v).ncard ≠ 2} :=
    fun x ↦ ⟨x.val.val, by
      change (T.neighborSet x.val.val).ncard ≠ 2
      rw [← hT.ncard_neighborSet_suppressVertex hu x.val]; exact x.property⟩
  refine ⟨⟨toFun, invFun, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩,
    fun {a b} ↦ ?_⟩
  change (T.suppressVertex u).suppressDegTwo.Adj (toFun a) (toFun b) ↔ T.suppressDegTwo.Adj a b
  rw [suppressDegTwo_adj_iff_exists_isPath, suppressDegTwo_adj_iff_exists_isPath]
  have hne : toFun a ≠ toFun b ↔ a ≠ b :=
    not_congr ⟨fun h ↦ Subtype.ext (congrArg (fun z ↦ z.val.val) h), fun h ↦ congrArg toFun h⟩
  refine and_congr hne ⟨?_, ?_⟩
  · rintro ⟨q, hq_path, hq_len, hq_int⟩
    obtain ⟨p, hp_path, hp_len, _, hp_int⟩ :=
      walk_of_isPath_suppressVertex a₁ a₂ ha₁ ha₂ hnb q hq_path
    refine ⟨p, hp_path, hp_len hq_len, fun w hw ↦ ?_⟩
    rcases hp_int w hw with rfl | ⟨w', hw', rfl⟩
    · exact hu
    · rw [← hT.ncard_neighborSet_suppressVertex hu w']; exact hq_int w' hw'
  · rintro ⟨p, hp_path, hp_len, hp_int⟩
    obtain ⟨q, hq_path, hq_len, _, hq_int⟩ :=
      walk_suppressVertex_of_isPath (G := T) (toFun a).val.property (toFun b).val.property p hp_path
    refine ⟨q, hq_path, hq_len hp_len, fun w hw ↦ ?_⟩
    rw [hT.ncard_neighborSet_suppressVertex hu w]; exact hp_int w.val (hq_int w hw)

/-- Value formula for `SimpleGraph.IsTree.suppressDegTwoIsoSuppressVertex`. -/
@[simp] lemma IsTree.suppressDegTwoIsoSuppressVertex_apply (hT : T.IsTree) {u : V}
    (hu : (T.neighborSet u).ncard = 2) (v : {v : V | (T.neighborSet v).ncard ≠ 2}) :
    ((hT.suppressDegTwoIsoSuppressVertex hu v).val : {w : V // w ≠ u}).val = v.val := (rfl)

/-- Inverse value formula for `SimpleGraph.IsTree.suppressDegTwoIsoSuppressVertex`. -/
@[simp] lemma IsTree.suppressDegTwoIsoSuppressVertex_symm_apply (hT : T.IsTree) {u : V}
    (hu : (T.neighborSet u).ncard = 2)
    (w : {x : {v : V // v ≠ u} | ((T.suppressVertex u).neighborSet x).ncard ≠ 2}) :
    ((hT.suppressDegTwoIsoSuppressVertex hu).symm w).val = w.val.val := (rfl)

section Induction
universe u
private lemma suppressDegTwo_induction {P : ∀ (V : Type u) [Finite V] (T : SimpleGraph V),
    T.IsTree → Prop}
    (hno : ∀ (V : Type u) [Finite V] (T : SimpleGraph V) (hT : T.IsTree),
      (∀ v : V, (T.neighborSet v).ncard ≠ 2) → P V T hT)
    (hstep : ∀ (V : Type u) [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (u : V)
      (hu : (T.neighborSet u).ncard = 2),
      P {v : V // v ≠ u} (T.suppressVertex u) (hT.isTree_suppressVertex hu) → P V T hT) :
    ∀ (V : Type u) [Finite V] (T : SimpleGraph V) (hT : T.IsTree), P V T hT := by
  intro V _ T hT
  suffices h : ∀ (n : ℕ) (W : Type u) [Finite W] (S : SimpleGraph W) (hS : S.IsTree),
      Nat.card W = n → P W S hS from h (Nat.card V) V T hT rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ S hS hcard
    by_cases hex : ∃ u : W, (S.neighborSet u).ncard = 2
    · obtain ⟨u, hu⟩ := hex
      have hcard' : Nat.card {v : W // v ≠ u} < n := by
        have hlt : ({v : W | v ≠ u} : Set W).ncard < (Set.univ : Set W).ncard :=
          Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦ by
            have : u ∈ ({v : W | v ≠ u} : Set W) := h ▸ Set.mem_univ u; exact this rfl)
            (Set.toFinite _)
        rw [Set.ncard_univ, ← Nat.card_coe_set_eq] at hlt
        change Nat.card {v : W // v ≠ u} < Nat.card W at hlt
        omega
      exact hstep W S hS u hu (ih (Nat.card {v : W // v ≠ u}) hcard' {v : W // v ≠ u}
        (S.suppressVertex u) (hS.isTree_suppressVertex hu) rfl)
    · push Not at hex; exact hno W S hS hex
end Induction

/-- Global degree-`2` smoothing of any finite tree is a tree. -/
theorem IsTree.isTree_suppressDegTwo [Finite V] (hT : T.IsTree) : T.suppressDegTwo.IsTree :=
  suppressDegTwo_induction (P := fun _ _ T _ ↦ T.suppressDegTwo.IsTree)
    (fun _ _ _ hT hno ↦ (hT.suppressDegTwoIsoOfNoDegTwo hno).isTree_iff.mpr hT)
    (fun _ _ _ hT _ hu ih ↦ (hT.suppressDegTwoIsoSuppressVertex hu).isTree_iff.mpr ih) V T hT

/-- Leaves of `T.suppressDegTwo` are precisely the leaves of `T`. -/
theorem IsTree.isLeaf_suppressDegTwo_iff [Finite V] (hT : T.IsTree)
    (v : {v : V | (T.neighborSet v).ncard ≠ 2}) : T.suppressDegTwo.IsLeaf v ↔ T.IsLeaf v.val := by
  revert v
  refine suppressDegTwo_induction
    (P := fun V _ T _ ↦ ∀ v : {v : V | (T.neighborSet v).ncard ≠ 2},
      T.suppressDegTwo.IsLeaf v ↔ T.IsLeaf v.val)
    (fun _ _ _ hT hno v ↦ by simpa using (hT.suppressDegTwoIsoOfNoDegTwo hno).isLeaf_iff v)
    (fun _ _ _ hT _ hu ih v ↦ ?_) V T hT
  rw [(hT.suppressDegTwoIsoSuppressVertex hu).isLeaf_iff v,
    ih (hT.suppressDegTwoIsoSuppressVertex hu v),
    hT.isLeaf_suppressVertex_iff hu _, IsTree.suppressDegTwoIsoSuppressVertex_apply]

/-- Every vertex of `T.suppressDegTwo` has degree different from `2`. -/
theorem IsTree.no_deg_two_suppressDegTwo [Finite V] (hT : T.IsTree)
    (v : {v : V | (T.neighborSet v).ncard ≠ 2}) : (T.suppressDegTwo.neighborSet v).ncard ≠ 2 := by
  revert v
  refine suppressDegTwo_induction
    (P := fun V _ T _ ↦ ∀ v : {v : V | (T.neighborSet v).ncard ≠ 2},
      (T.suppressDegTwo.neighborSet v).ncard ≠ 2)
    (fun _ _ _ hT hno v ↦ by
      let e := hT.suppressDegTwoIsoOfNoDegTwo hno
      rw [← Set.ncard_image_of_injective _ e.injective, iso_image_neighborSet]; exact hno (e v))
    (fun _ _ _ hT _ hu ih v ↦ by
      let e := hT.suppressDegTwoIsoSuppressVertex hu
      rw [← Set.ncard_image_of_injective _ e.injective, iso_image_neighborSet]; exact ih (e v))
    V T hT

/-- Every vertex on the unique path between `x` and `y` in `T.suppressDegTwo` already lies on
the unique path between `x.1` and `y.1` in `T`. -/
theorem IsTree.support_uniquePath_suppressDegTwo_subset [Finite V] (hT : T.IsTree)
    {x y : {v : V | (T.neighborSet v).ncard ≠ 2}} :
    ∀ w ∈ (hT.isTree_suppressDegTwo.uniquePath x y).support,
      w.val ∈ (hT.uniquePath x.val y.val).support := by
  refine suppressDegTwo_induction
    (P := fun V _ T hT ↦ ∀ x y : {v : V | (T.neighborSet v).ncard ≠ 2},
      ∀ w ∈ (hT.isTree_suppressDegTwo.uniquePath x y).support,
        w.val ∈ (hT.uniquePath x.val y.val).support)
    (fun _ _ _ hT hno x y w hw ↦ ?_) (fun _ _ _ hT _ hu ih x y w hw ↦ ?_) V T hT x y
  · let e := hT.suppressDegTwoIsoOfNoDegTwo hno
    have hmap := hT.uniquePath_eq_of_isPath
      ((hT.isTree_suppressDegTwo.uniquePath_isPath x y).map (f := e.toHom) e.injective)
    have hmem : e.toHom w ∈ (hT.uniquePath (e.toHom x) (e.toHom y)).support := by
      rw [← hmap, Walk.support_map]
      exact List.mem_map_of_mem hw
    exact hmem
  · let e := hT.suppressDegTwoIsoSuppressVertex hu
    have hmap := (hT.isTree_suppressVertex hu).isTree_suppressDegTwo.uniquePath_eq_of_isPath
      ((hT.isTree_suppressDegTwo.uniquePath_isPath x y).map (f := e.toHom) e.injective)
    have hew : e.toHom w ∈ ((hT.isTree_suppressVertex hu).isTree_suppressDegTwo.uniquePath
        (e.toHom x) (e.toHom y)).support := by
      rw [← hmap, Walk.support_map]; exact List.mem_map_of_mem hw
    exact hT.support_uniquePath_suppressVertex_subset hu _ (ih (e x) (e y) (e w) hew)

/-- Disjointness of unique paths in `T.suppressDegTwo` lifts to disjointness of the
corresponding unique paths in `T` (including at smoothed degree-`2` vertices). -/
theorem IsTree.disjoint_uniquePath_of_suppressDegTwo [Finite V] (hT : T.IsTree)
    {x₁ y₁ x₂ y₂ : {v : V | (T.neighborSet v).ncard ≠ 2}}
    (hdisj : ∀ w, w ∈ (hT.isTree_suppressDegTwo.uniquePath x₁ y₁).support →
      w ∉ (hT.isTree_suppressDegTwo.uniquePath x₂ y₂).support) :
    ∀ w, w ∈ (hT.uniquePath x₁.val y₁.val).support → w ∉ (hT.uniquePath x₂.val y₂.val).support := by
  refine suppressDegTwo_induction
    (P := fun V _ T hT ↦ ∀ x₁ y₁ x₂ y₂ : {v : V | (T.neighborSet v).ncard ≠ 2},
      (∀ w, w ∈ (hT.isTree_suppressDegTwo.uniquePath x₁ y₁).support →
        w ∉ (hT.isTree_suppressDegTwo.uniquePath x₂ y₂).support) →
      ∀ w, w ∈ (hT.uniquePath x₁.val y₁.val).support → w ∉ (hT.uniquePath x₂.val y₂.val).support)
    (fun _ _ _ hT hno x₁ y₁ x₂ y₂ hdisj w hw₁ hw₂ ↦ ?_)
    (fun _ _ _ hT _ hu ih x₁ y₁ x₂ y₂ hdisj ↦ ?_) V T hT x₁ y₁ x₂ y₂ hdisj
  · let e := hT.suppressDegTwoIsoOfNoDegTwo hno
    have hmap : ∀ a b, ((hT.isTree_suppressDegTwo.uniquePath a b).map e.toHom) =
        hT.uniquePath (e.toHom a) (e.toHom b) := fun a b ↦
      hT.uniquePath_eq_of_isPath
        ((hT.isTree_suppressDegTwo.uniquePath_isPath a b).map (f := e.toHom) e.injective)
    have hw₁' : w ∈ (hT.uniquePath (e.toHom x₁) (e.toHom y₁)).support := hw₁
    have hw₂' : w ∈ (hT.uniquePath (e.toHom x₂) (e.toHom y₂)).support := hw₂
    rw [← hmap x₁ y₁, Walk.support_map, List.mem_map] at hw₁'
    rw [← hmap x₂ y₂, Walk.support_map, List.mem_map] at hw₂'
    obtain ⟨w₁, hw₁'', hw₁_eq⟩ := hw₁'
    obtain ⟨w₂, hw₂'', hw₂_eq⟩ := hw₂'
    exact hdisj w₁ hw₁'' ((e.injective (hw₁_eq.trans hw₂_eq.symm)) ▸ hw₂'')
  · let e := hT.suppressDegTwoIsoSuppressVertex hu
    have hmap : ∀ a b, ((hT.isTree_suppressDegTwo.uniquePath a b).map e.toHom) =
        ((hT.isTree_suppressVertex hu).isTree_suppressDegTwo.uniquePath
          (e.toHom a) (e.toHom b)) := fun a b ↦
      (hT.isTree_suppressVertex hu).isTree_suppressDegTwo.uniquePath_eq_of_isPath
        ((hT.isTree_suppressDegTwo.uniquePath_isPath a b).map (f := e.toHom) e.injective)
    refine hT.disjoint_uniquePath_of_suppressVertex hu
      (ih (e x₁) (e y₁) (e x₂) (e y₂) fun z hz₁ hz₂ ↦ ?_)
    change z ∈ ((hT.isTree_suppressVertex hu).isTree_suppressDegTwo.uniquePath
      (e.toHom x₁) (e.toHom y₁)).support at hz₁
    change z ∈ ((hT.isTree_suppressVertex hu).isTree_suppressDegTwo.uniquePath
      (e.toHom x₂) (e.toHom y₂)).support at hz₂
    rw [← hmap x₁ y₁, Walk.support_map, List.mem_map] at hz₁
    rw [← hmap x₂ y₂, Walk.support_map, List.mem_map] at hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := hz₁; obtain ⟨w₂, hw₂, hw₂_eq⟩ := hz₂
    exact hdisj w₁ hw₁ ((e.injective hw₂_eq) ▸ hw₂)

end SuppressDegTwo

/-! ### 3. Tree Maximal Geodesics and Manuel–Brešar–Klavžar Lemmas 4.2 & 4.3 -/

section TreeGeodesicTransversal

variable {V : Type*} {T : SimpleGraph V}

/-- In a finite tree with at least `2` vertices, a walk `p : T.Walk u v` is a maximal geodesic
if and only if it is a simple path between two distinct leaves `u ≠ v`. -/
theorem IsTree.isMaximalGeodesic_iff_isLeaf [Finite V] (hT : T.IsTree) (h2 : 2 ≤ Nat.card V)
    {u v : V} (p : T.Walk u v) :
    p.IsMaximalGeodesic ↔ p.IsPath ∧ T.IsLeaf u ∧ T.IsLeaf v ∧ u ≠ v := by
  classical
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hp
    have hne : u ≠ v := by
      rintro rfl
      obtain ⟨w, hwu⟩ := exists_adj_of_connected_nontrivial hT.connected u
      have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.1 w hwu.symm
      rw [dist_eq_one_iff_adj.mpr hwu.symm, dist_self] at hle; omega
    have hleaf_left : ∀ {a b : V} (q : T.Walk a b), q.IsMaximalGeodesic → a ≠ b → T.IsLeaf a := by
      intro a b q hq hab
      have hq_fa := (Walk.isMaximalGeodesic_iff_forall_adj q).mp hq
      cases q with
      | nil => exact (hab rfl).elim
      | @cons _ x _ hax r =>
        refine ⟨x, hax, fun y hay ↦ ?_⟩
        by_contra hyx
        have hnot : y ∉ (Walk.cons hax r).support := fun hm ↦ by
          have hym_r := (List.mem_cons.mp hm).resolve_left (T.ne_of_adj hay).symm
          have heq := (hT.uniquePath_eq_of_isPath (hq.isPath.takeUntil hm)).trans
            (hT.uniquePath_eq_of_isPath (adj_walk_isPath hay)).symm
          rw [Walk.takeUntil_cons hym_r (T.ne_of_adj hay) hax] at heq
          have hget := congrArg (fun w ↦ w.getVert 1) heq
          simp at hget; exact hyx hget.symm
        have hcons_path : (Walk.cons hay.symm (Walk.cons hax r)).IsPath :=
          (Walk.cons_isPath_iff hay.symm (Walk.cons hax r)).mpr ⟨hq.isPath, hnot⟩
        have hdist_y : T.dist y b = (Walk.cons hax r).length + 1 := by
          rw [← hT.uniquePath_length_eq_dist y b, ← hT.uniquePath_eq_of_isPath hcons_path,
            Walk.length_cons]
        have hdist_a : T.dist a b = (Walk.cons hax r).length := by
          rw [← hT.uniquePath_length_eq_dist a b, ← hT.uniquePath_eq_of_isPath hq.isPath]
        have hle := hq_fa.2.1 y hay.symm; omega
    exact ⟨hp.isPath, hleaf_left p hp hne, hleaf_left p.reverse hp.reverse hne.symm, hne⟩
  · rintro ⟨hp, hu, hv, hne⟩
    have hgeo : p.IsGeodesic := by
      rw [Walk.isGeodesic_iff, ← hT.uniquePath_length_eq_dist u v, hT.uniquePath_eq_of_isPath hp]
    have hleft_dist : ∀ {a b : V} (q : T.Walk a b), q.IsPath → T.IsLeaf a → a ≠ b →
        ∀ a', T.Adj a' a → T.dist a' b ≤ T.dist a b := by
      intro a b q hq ha hab a' ha'
      cases q with
      | nil => exact (hab rfl).elim
      | @cons _ x _ hax r =>
        obtain rfl : a' = x := ha.eq_of_adj ha'.symm hax
        have hdx : T.dist a' b = r.length := by
          rw [← hT.uniquePath_length_eq_dist a' b, ← hT.uniquePath_eq_of_isPath hq.of_cons]
        have hda : T.dist a b = r.length + 1 := by
          rw [← hT.uniquePath_length_eq_dist a b, ← hT.uniquePath_eq_of_isPath hq,
            Walk.length_cons]
        omega
    rw [Walk.isMaximalGeodesic_iff_forall_adj]
    refine ⟨hgeo, hleft_dist p hp hu hne, fun v' hv' ↦ ?_⟩
    simpa only [dist_comm] using hleft_dist p.reverse hp.reverse hv hne.symm v' hv'.symm

/-- In a finite tree, the unique path between two distinct leaves `u ≠ v` is a maximal
geodesic. -/
theorem IsTree.isMaximalGeodesic_uniquePath_of_isLeaf [Finite V] (hT : T.IsTree) {u v : V}
    (hu : T.IsLeaf u) (hv : T.IsLeaf v) (hne : u ≠ v) :
    (hT.uniquePath u v).IsMaximalGeodesic :=
  (hT.isMaximalGeodesic_iff_isLeaf (Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨u, v, hne⟩⟩)
    (hT.uniquePath u v)).mpr ⟨hT.uniquePath_isPath u v, hu, hv, hne⟩

/-- Smoothing a single degree-`2` vertex of a finite tree preserves the geodesic transversal
number. -/
theorem IsTree.geodesicTransversalNum_suppressVertex [Finite V] (hT : T.IsTree) {u : V}
    (hu : (T.neighborSet u).ncard = 2) :
    (T.suppressVertex u).geodesicTransversalNum = T.geodesicTransversalNum := by
  classical
  let T' := T.suppressVertex u
  have hT' : T'.IsTree := hT.isTree_suppressVertex hu
  obtain ⟨a₁, a₂, hne, hnb⟩ := exists_pair_neighborSet_eq_pair hu
  have ha₁ : T.Adj a₁ u := (hnb.symm ▸ Set.mem_insert a₁ _ : a₁ ∈ T.neighborSet u).symm
  have ha₂ : T.Adj a₂ u := (hnb.symm ▸ Set.mem_insert_of_mem a₁ rfl : a₂ ∈ T.neighborSet u).symm
  let a₁' : {v : V // v ≠ u} := ⟨a₁, T.ne_of_adj ha₁⟩
  let a₂' : {v : V // v ≠ u} := ⟨a₂, T.ne_of_adj ha₂⟩
  have h3V : 3 ≤ Nat.card V := by
    have hnot : u ∉ ({a₁, a₂} : Set V) := by
      rintro (rfl | rfl) <;> [exact T.ne_of_adj ha₁ rfl; exact T.ne_of_adj ha₂ rfl]
    have hsub := Set.ncard_le_ncard (Set.subset_univ ({u, a₁, a₂} : Set V)) (Set.toFinite _)
    rw [Set.ncard_univ, Set.ncard_insert_of_notMem hnot, Set.ncard_pair hne] at hsub
    exact hsub
  have h2V' : 2 ≤ Nat.card {v : V // v ≠ u} :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨a₁', a₂', fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hnot_leaf_u : ¬ T.IsLeaf u := by
    rw [isLeaf_iff_ncard_neighborSet_eq_one, hu]; omega
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ := T.exists_finset_card_eq_geodesicTransversalNum
    let S₀ : Finset V := if u ∈ S then insert a₁ (S.erase u) else S
    have hS₀_card : S₀.card ≤ S.card := by
      by_cases huS : u ∈ S
      · simp only [S₀, huS, ↓reduceIte]
        have := Finset.card_insert_le a₁ (S.erase u)
        have := Finset.card_erase_add_one huS; omega
      · simp [S₀, huS]
    have hu_not_S₀ : u ∉ S₀ := by
      by_cases huS : u ∈ S
      · simp only [S₀, huS, ↓reduceIte, Finset.mem_insert, Finset.mem_erase, ne_eq,
          not_true_eq_false, false_and, or_false]
        exact (T.ne_of_adj ha₁).symm
      · simp [S₀, huS]
    let S' : Finset {v : V // v ≠ u} := S₀.subtype (fun v ↦ v ≠ u)
    have hS'_card : S'.card = S₀.card := by
      rw [Finset.card_subtype]
      exact congrArg Finset.card (Finset.filter_true_of_mem fun v hv hvu ↦ hu_not_S₀ (hvu ▸ hv))
    have hS'_trans : T'.IsGeodesicTransversal (S' : Set {v : V // v ≠ u}) := by
      intro x y q hq
      obtain ⟨hq_path, hx_leaf, hy_leaf, hxy⟩ := (hT'.isMaximalGeodesic_iff_isLeaf h2V' q).mp hq
      obtain ⟨w, hwp, hwS⟩ := hS (hT.uniquePath x.val y.val)
        (hT.isMaximalGeodesic_uniquePath_of_isLeaf
          ((hT.isLeaf_suppressVertex_iff hu x).mp hx_leaf)
          ((hT.isLeaf_suppressVertex_iff hu y).mp hy_leaf) (fun h ↦ hxy (Subtype.ext h)))
      by_cases hwu : w = u
      · subst hwu
        have hed : s(a₁', a₂') ∈ q.edges := by
          by_contra hnot
          obtain ⟨p₀, hp₀_supp⟩ := exists_walk_map_of_edges (G := T) Subtype.val q
            fun c d hcd he ↦ by
              by_contra hno; exact hnot ((sym2_suppressVertex_eq hnb _ _ hcd hno) ▸ he)
          have hp₀_path : p₀.IsPath := Walk.IsPath.mk'
            (by rw [hp₀_supp]; exact hq_path.support_nodup.map Subtype.val_injective)
          rw [← hT.uniquePath_eq_of_isPath hp₀_path, hp₀_supp, List.mem_map] at hwp
          obtain ⟨z, -, hzu⟩ := hwp; exact z.property hzu
        have hwS' : w ∈ S := hwS
        refine ⟨a₁', Walk.fst_mem_support_of_mem_edges q hed, ?_⟩
        dsimp [S', S₀, a₁']; simp [hwS']
      · obtain ⟨p₀, hp₀_path, _, hp₀_supp, _⟩ :=
          walk_of_isPath_suppressVertex a₁ a₂ ha₁ ha₂ hnb q hq_path
        rw [← hT.uniquePath_eq_of_isPath hp₀_path] at hwp
        obtain ⟨w', hw'q, rfl⟩ := (hp₀_supp w hwp).resolve_left hwu
        have hw'_S₀ : w'.val ∈ S₀ := by
          have hwS' : w'.val ∈ S := hwS
          by_cases huS : u ∈ S
          · simp only [S₀, huS, ↓reduceIte]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, hwS'⟩)
          · simp [S₀, huS, hwS']
        exact ⟨w', hw'q, by simpa [S'] using hw'_S₀⟩
    exact (geodesicTransversalNum_le_of_isGeodesicTransversal hS'_trans).trans (by omega)
  · obtain ⟨S', hS'_card, hS'⟩ := T'.exists_finset_card_eq_geodesicTransversalNum
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_trans : T.IsGeodesicTransversal (S : Set V) := by
      intro x y p hp
      obtain ⟨hp_path, hx_leaf, hy_leaf, hxy⟩ :=
        (hT.isMaximalGeodesic_iff_isLeaf (by omega) p).mp hp
      have hxu : x ≠ u := fun h ↦ hnot_leaf_u (h ▸ hx_leaf)
      have hyu : y ≠ u := fun h ↦ hnot_leaf_u (h ▸ hy_leaf)
      obtain ⟨w', hw'q, hw'S'⟩ := hS' (hT'.uniquePath ⟨x, hxu⟩ ⟨y, hyu⟩)
        (hT'.isMaximalGeodesic_uniquePath_of_isLeaf
          ((hT.isLeaf_suppressVertex_iff hu ⟨x, hxu⟩).mpr hx_leaf)
          ((hT.isLeaf_suppressVertex_iff hu ⟨y, hyu⟩).mpr hy_leaf)
          (fun h ↦ hxy (congrArg Subtype.val h)))
      obtain ⟨q₀, hq₀_path, _, hq₀_supp, _⟩ := walk_suppressVertex_of_isPath hxu hyu p hp_path
      rw [← hT'.uniquePath_eq_of_isPath hq₀_path] at hw'q
      exact ⟨w'.val, hq₀_supp w' hw'q,
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨w', hw'S', rfl⟩)⟩
    exact (geodesicTransversalNum_le_of_isGeodesicTransversal hS_trans).trans_eq
      ((Finset.card_map _).trans hS'_card)

/-- **Degree-two smoothing invariance (Manuel--Brešar--Klavžar 2022, Lemma 4.2)**: smoothing all
degree-`2` vertices of a finite tree preserves its geodesic transversal number. -/
theorem IsTree.geodesicTransversalNum_suppressDegTwo [Finite V] (hT : T.IsTree) :
    T.suppressDegTwo.geodesicTransversalNum = T.geodesicTransversalNum := by
  refine suppressDegTwo_induction
    (P := fun _ _ T _ ↦ T.suppressDegTwo.geodesicTransversalNum = T.geodesicTransversalNum)
    (fun _ _ _ hT hno ↦ (hT.suppressDegTwoIsoOfNoDegTwo hno).geodesicTransversalNum_eq)
    (fun _ _ _ hT _ hu ih ↦ ?_) V T hT
  rw [(hT.suppressDegTwoIsoSuppressVertex hu).geodesicTransversalNum_eq, ih,
    hT.geodesicTransversalNum_suppressVertex hu]

private lemma exists_adj_pred_succ_of_append_isPath {a u b : V} (ha : a ≠ u) (hb : b ≠ u)
    {p₁ : T.Walk a u} {p₂ : T.Walk u b} (hp : (p₁.append p₂).IsPath) :
    ∃ x y : V, x ≠ y ∧ x ∈ (p₁.append p₂).support ∧ y ∈ (p₁.append p₂).support ∧
      T.Adj x u ∧ T.Adj u y := by
  cases p₁ using Walk.concatRec with
  | Hnil => exact (ha rfl).elim
  | @Hconcat _ x _ q₁ hxu =>
    cases p₂ with
    | nil => exact (hb rfl).elim
    | @cons _ y _ huy q₂ =>
      have hnd := hp.support_nodup
      rw [Walk.support_append, Walk.support_concat, Walk.support_cons, List.tail_cons,
        List.nodup_append] at hnd
      exact ⟨x, y, fun heq ↦ hnd.2.2 x (by simp) y (Walk.start_mem_support q₂) heq,
        by rw [Walk.support_append, Walk.support_concat]; simp,
        by rw [Walk.support_append, Walk.support_cons]; simp [Walk.start_mem_support], hxu, huy⟩

private lemma mem_compl_endSupport_of_uniquePath {u : V} (hT : T.IsTree)
    (hu : T.IsEndSupportVertex u) {a b : V} (ha : a ∈ (insert u (T.leafNeighbors u))ᶜ)
    (hb : b ∈ (insert u (T.leafNeighbors u))ᶜ) :
    ∀ w ∈ (hT.uniquePath a b).support, w ∈ (insert u (T.leafNeighbors u))ᶜ := by
  have hp := hT.uniquePath_isPath a b
  have hno_leaf : ∀ ℓ ∈ T.leafNeighbors u, ℓ ∉ (hT.uniquePath a b).support := fun ℓ hℓ hmem ↦
    hp.notMem_support_of_subsingleton_neighborSet (fun h ↦ ha (Or.inr (h ▸ hℓ)))
      (fun h ↦ hb (Or.inr (h ▸ hℓ))) hℓ.2.subsingleton_neighborSet hmem
  have hno_u : u ∉ (hT.uniquePath a b).support := fun hu_mem ↦ by
    have hsplit := hT.uniquePath_append_of_mem_support hu_mem
    obtain ⟨x, y, hxy, hxp, hyp, hxu, huy⟩ := exists_adj_pred_succ_of_append_isPath
      (fun h ↦ ha (Or.inl h)) (fun h ↦ hb (Or.inl h)) (hsplit.symm ▸ hp)
    rw [hsplit] at hxp hyp
    exact hxy (hu.2 ⟨hxu.symm, fun hl ↦ hno_leaf x ⟨hxu.symm, hl⟩ hxp⟩
      ⟨huy, fun hl ↦ hno_leaf y ⟨huy, hl⟩ hyp⟩)
  intro w hw hnot; rcases hnot with rfl | hwl <;> [exact hno_u hw; exact hno_leaf w hwl hw]

/-- Deleting an end-support vertex `u` and all its leaf neighbors from a tree `T` leaves a tree
whenever the remaining vertex set is nonempty. -/
theorem IsTree.isTree_induce_compl_endSupport (hT : T.IsTree) {u : V}
    (hu : T.IsEndSupportVertex u)
    (hnonempty : ((insert u (T.leafNeighbors u))ᶜ : Set V).Nonempty) :
    (T.induce (insert u (T.leafNeighbors u))ᶜ).IsTree := by
  let R : Set V := (insert u (T.leafNeighbors u))ᶜ
  have : Nonempty (R : Set V) := ⟨⟨hnonempty.some, hnonempty.some_mem⟩⟩
  refine ⟨⟨fun a b ↦ ⟨((hT.uniquePath a.val b.val).induce R
    (mem_compl_endSupport_of_uniquePath hT hu a.property b.property)).copy
      (Subtype.ext rfl) (Subtype.ext rfl)⟩⟩,
    hT.isAcyclic.induce R⟩

private lemma nontrivial_compl_endSupport {u : V} (hT : T.IsTree) (hu : T.IsEndSupportVertex u)
    (hnonempty : ((insert u (T.leafNeighbors u))ᶜ : Set V).Nonempty) :
    Nontrivial ((insert u (T.leafNeighbors u))ᶜ : Set V) := by
  obtain ⟨z, hz⟩ := hnonempty
  by_contra hss; rw [not_nontrivial_iff_subsingleton] at hss
  have hz_ne_u : z ≠ u := fun h ↦ hz (Or.inl h)
  have hsub_u : T.neighborSet z ⊆ {u} := fun y hy ↦ by
    by_contra hyu
    have hyR : y ∈ ((insert u (T.leafNeighbors u))ᶜ : Set V) := fun h ↦
      h.elim hyu fun ⟨huy, hyl⟩ ↦ hz_ne_u (hyl.eq_of_adj hy.symm huy.symm)
    exact T.ne_of_adj hy (congrArg Subtype.val (@Subsingleton.elim _ hss ⟨y, hyR⟩ ⟨z, hz⟩)).symm
  have : Nontrivial V := ⟨⟨z, u, hz_ne_u⟩⟩
  obtain ⟨y₀, hy₀⟩ := exists_adj_of_connected_nontrivial hT.connected z
  have hyeq : y₀ = u := hsub_u hy₀; subst hyeq
  exact hz (Or.inr ⟨hy₀.symm, ⟨y₀, hy₀, fun w hw ↦ hsub_u hw⟩⟩)

/-- When a finite tree `T` has no degree-`2` vertices, deleting an end-support vertex `u` and its
leaf neighbors preserves `IsLeaf` on all remaining vertices. -/
theorem IsTree.isLeaf_induce_compl_endSupport_iff [Finite V] (hT : T.IsTree)
    (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) {u : V} (hu : T.IsEndSupportVertex u)
    (x : ((insert u (T.leafNeighbors u))ᶜ : Set V)) :
    (T.induce (insert u (T.leafNeighbors u))ᶜ).IsLeaf x ↔ T.IsLeaf x.val := by
  let R : Set V := (insert u (T.leafNeighbors u))ᶜ
  have hTR := hT.isTree_induce_compl_endSupport hu ⟨x.val, x.property⟩
  obtain ⟨ℓ₀, huℓ₀, hℓ₀⟩ := hu.1
  have h3V : 3 ≤ Nat.card V := by
    have hnot : u ∉ ({ℓ₀, x.val} : Set V) := fun h ↦
      h.elim (T.ne_of_adj huℓ₀) fun h' ↦ x.property (Or.inl h'.symm)
    have hne : ℓ₀ ≠ x.val := fun h ↦ x.property (Or.inr (by rw [← h]; exact ⟨huℓ₀, hℓ₀⟩))
    have hsub := Set.ncard_le_ncard (Set.subset_univ ({u, ℓ₀, x.val} : Set V)) (Set.toFinite _)
    rw [Set.ncard_univ, Set.ncard_insert_of_notMem hnot, Set.ncard_pair hne] at hsub
    exact hsub
  refine ⟨fun hx_ind ↦ ?_, fun hx_leaf ↦ ?_⟩
  · by_contra hnot_leaf
    have hntV : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have h2 : 2 ≤ (T.neighborSet x.val).ncard :=
      Set.one_lt_ncard_iff_nontrivial.mpr ((isNonLeaf_iff_not_isLeaf hT.connected).mpr hnot_leaf)
    have h3 : 3 ≤ (T.neighborSet x.val).ncard := by have := hdeg2 x.val; omega
    have hsub : T.neighborSet x.val \ {u} ⊆ Subtype.val '' ((T.induce R).neighborSet x) := by
      intro y ⟨hxy, hyu⟩
      have hyR : y ∈ R := by
        rintro (rfl | ⟨huy, hyleaf⟩)
        · exact hyu rfl
        · exact x.property (Or.inl (hyleaf.eq_of_adj hxy.symm huy.symm))
      exact ⟨⟨y, hyR⟩, hxy, rfl⟩
    have hcard_ind : ((T.induce R).neighborSet x).ncard = 1 :=
      isLeaf_iff_ncard_neighborSet_eq_one.mp hx_ind
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      (Set.ncard_image_of_injective _ Subtype.val_injective)
    have hdiff : (T.neighborSet x.val).ncard - 1 ≤ (T.neighborSet x.val \ {u}).ncard := by
      by_cases hxu : u ∈ T.neighborSet x.val
      · have := Set.ncard_sdiff_singleton_add_one hxu (Set.toFinite _); omega
      · rw [sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hxu)]; omega
    omega
  · have hntR := nontrivial_compl_endSupport hT hu ⟨x.val, x.property⟩
    obtain ⟨⟨y, hyR⟩, hxy⟩ := exists_adj_of_connected_nontrivial hTR.connected x
    exact ⟨⟨y, hyR⟩, hxy, fun z hz ↦ Subtype.ext (hx_leaf.eq_of_adj hz hxy)⟩

private lemma mem_support_of_adj_leafNeighbor_left {u x y : V} {p : T.Walk x y}
    (hp_max : p.IsMaximalGeodesic) (hx : x ∈ T.leafNeighbors u) : u ∈ p.support := by
  have hne : x ≠ y := by
    rintro rfl
    have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp_max).2.1 u hx.1
    rw [dist_eq_one_iff_adj.mpr hx.1, dist_self] at hle; omega
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hxz q =>
    obtain rfl : z = u := hx.2.eq_of_adj hxz hx.1.symm
    exact List.mem_cons_of_mem _ (Walk.start_mem_support q)

private lemma mem_support_of_adj_leafNeighbor {u x y : V} {p : T.Walk x y}
    (hp_max : p.IsMaximalGeodesic)
    (hx : x ∈ T.leafNeighbors u ∨ y ∈ T.leafNeighbors u) : u ∈ p.support :=
  hx.elim (mem_support_of_adj_leafNeighbor_left hp_max) fun hy ↦ by
    rw [← List.mem_reverse, ← Walk.support_reverse]
    exact mem_support_of_adj_leafNeighbor_left hp_max.reverse hy

/-- **End-support reduction (Manuel--Brešar--Klavžar 2022, Lemma 4.3)**: in a finite tree `T`
with no degree-`2` vertices, deleting an end-support vertex `u` and all its leaf neighbors decreases
the geodesic transversal number by exactly `1` (including the `K₂` and star cases where the
complement is empty and has geodesic transversal number `0`), and `T` admits a minimum geodesic
transversal containing `u`. -/
theorem IsTree.geodesicTransversalNum_eraseEndSupport [Finite V] (hT : T.IsTree)
    (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2)
    {u : V} (hu : T.IsEndSupportVertex u) :
    T.geodesicTransversalNum =
      (T.induce (insert u (T.leafNeighbors u))ᶜ).geodesicTransversalNum + 1 ∧
      ∃ S : Finset V,
        S.card = T.geodesicTransversalNum ∧ T.IsGeodesicTransversal (S : Set V) ∧ u ∈ S := by
  classical
  let R : Set V := (insert u (T.leafNeighbors u))ᶜ
  let T' := T.induce R
  rcases Set.eq_empty_or_nonempty R with hR_empty | hR_ne
  · have : IsEmpty R := Set.isEmpty_coe_sort.mpr hR_empty
    have hgt'_zero : T'.geodesicTransversalNum = 0 :=
      Nat.eq_zero_of_le_zero (geodesicTransversalNum_le_of_isGeodesicTransversal
        (S := (∅ : Finset R)) fun x _ _ _ ↦ IsEmpty.elim' inferInstance x)
    have htrans_u : T.IsGeodesicTransversal ({u} : Set V) := fun x _ p hp ↦ by
      have hx_mem : x ∈ insert u (T.leafNeighbors u) := by
        by_contra hnot; have hxR : x ∈ R := hnot; rw [hR_empty] at hxR; exact hxR
      rcases hx_mem with rfl | hln
      · exact ⟨x, p.start_mem_support, rfl⟩
      · exact ⟨u, mem_support_of_adj_leafNeighbor hp (Or.inl hln), rfl⟩
    have hgt_le : T.geodesicTransversalNum ≤ 1 := by
      simpa using geodesicTransversalNum_le_of_isGeodesicTransversal (S := ({u} : Finset V))
        (by simpa using htrans_u)
    have : Nonempty V := hT.connected.nonempty
    have hgt_ge := one_le_geodesicTransversalNum T
    have hgt_one : T.geodesicTransversalNum = 1 := by omega
    exact ⟨by rw [hgt'_zero, hgt_one], {u}, by simp [hgt_one], by simpa using htrans_u,
      Finset.mem_singleton_self u⟩
  · have hTR : T'.IsTree := hT.isTree_induce_compl_endSupport hu hR_ne
    have h2R : 2 ≤ Nat.card R :=
      Finite.one_lt_card_iff_nontrivial.mpr (nontrivial_compl_endSupport hT hu hR_ne)
    have h3 : 3 ≤ Nat.card V := by
      have hsub : R ⊂ Set.univ :=
        Set.ssubset_univ_iff.mpr fun h ↦ (h ▸ Set.mem_univ u) (Or.inl rfl)
      have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
      rw [Set.ncard_univ, ← Nat.card_coe_set_eq] at hlt
      omega
    have hnot_leaf_u : ¬ T.IsLeaf u :=
      (hu.1.isNonLeaf_of_three_le_card hT.connected h3).not_isLeaf
    have hle : T.geodesicTransversalNum ≤ T'.geodesicTransversalNum + 1 := by
      obtain ⟨S', hS'_card, hS'⟩ := T'.exists_finset_card_eq_geodesicTransversalNum
      let S_up : Finset V := insert u (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
      have hu_not_map : u ∉ S'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        rintro ⟨v, hv⟩ _ (rfl : v = u); exact hv (Or.inl rfl)
      have hS_up_card : S_up.card = S'.card + 1 := by
        rw [Finset.card_insert_of_notMem hu_not_map, Finset.card_map]
      have hS_up_trans : T.IsGeodesicTransversal (S_up : Set V) := by
        intro x y p hp
        obtain ⟨_, hx_leaf, hy_leaf, hxy⟩ := (hT.isMaximalGeodesic_iff_isLeaf (by omega) p).mp hp
        by_cases hln : x ∈ T.leafNeighbors u ∨ y ∈ T.leafNeighbors u
        · exact ⟨u, mem_support_of_adj_leafNeighbor hp hln, by simp [S_up]⟩
        · push Not at hln
          let x' : R := ⟨x, fun h ↦ h.elim (fun he ↦ hnot_leaf_u (he ▸ hx_leaf)) hln.1⟩
          let y' : R := ⟨y, fun h ↦ h.elim (fun he ↦ hnot_leaf_u (he ▸ hy_leaf)) hln.2⟩
          obtain ⟨w', hw'q, hw'S'⟩ := hS' (hTR.uniquePath x' y')
            (hTR.isMaximalGeodesic_uniquePath_of_isLeaf
              ((hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu x').mpr hx_leaf)
              ((hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu y').mpr hy_leaf)
              (fun h ↦ hxy (congrArg Subtype.val h)))
          obtain ⟨q_map, hq_map_supp⟩ := exists_walk_map_of_edges (G := T) Subtype.val
            (hTR.uniquePath x' y') fun _ _ hcd _ ↦ hcd
          have hq' : (q_map : T.Walk x y).IsPath := Walk.IsPath.mk' (by
            rw [hq_map_supp]
            exact List.Nodup.map Subtype.val_injective
              (hTR.uniquePath_isPath x' y').support_nodup)
          have hw_p : w'.val ∈ p.support := by
            rw [(hT.uniquePath_eq_of_isPath hp.isPath).trans
              (hT.uniquePath_eq_of_isPath hq').symm, hq_map_supp]
            exact List.mem_map_of_mem hw'q
          exact ⟨w'.val, hw_p, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨w', hw'S', rfl⟩))⟩
      have := geodesicTransversalNum_le_of_isGeodesicTransversal hS_up_trans; omega
    obtain ⟨S₀, hS₀_card, hS₀⟩ := T.exists_finset_card_eq_geodesicTransversalNum
    have h2ln := two_le_ncard_leafNeighbors_of_isEndSupportVertex hT hdeg2 h3 hu
    obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hℓ_ne⟩ :=
      Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < (T.leafNeighbors u).ncard)
    have hp₁₂_path : (Walk.cons hℓ₁.1.symm (Walk.cons hℓ₂.1 Walk.nil) : T.Walk ℓ₁ ℓ₂).IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      refine ⟨⟨Walk.IsPath.nil, fun hm ↦ (T.ne_of_adj hℓ₂.1) (List.mem_singleton.mp hm)⟩, ?_⟩
      intro hm; rcases List.mem_cons.mp hm with h1 | h2
      · exact T.ne_of_adj hℓ₁.1 h1.symm
      · exact hℓ_ne (List.mem_singleton.mp h2)
    obtain ⟨z₀, hz₀_supp, hz₀_S₀⟩ := hS₀ _
      ((hT.isMaximalGeodesic_iff_isLeaf (by omega) _).mpr ⟨hp₁₂_path, hℓ₁.2, hℓ₂.2, hℓ_ne⟩)
    have hz₀_notR : z₀ ∉ R := fun h ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hz₀_supp
      rcases hz₀_supp with rfl | rfl | rfl | hm
      · exact h (Or.inr hℓ₁)
      · exact h (Or.inl rfl)
      · exact h (Or.inr hℓ₂)
      · exact List.not_mem_nil hm
    let S₁ : Finset V := insert u (S₀.filter (· ∈ R))
    have hu_not_f : u ∉ S₀.filter (· ∈ R) := fun h ↦ (Finset.mem_filter.mp h).2 (Or.inl rfl)
    have hS₁_card_le : S₁.card ≤ S₀.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := S₀) (· ∈ R)
      have hpos : 1 ≤ (S₀.filter (· ∉ R)).card :=
        Finset.card_pos.mpr ⟨z₀, Finset.mem_filter.mpr ⟨hz₀_S₀, hz₀_notR⟩⟩
      rw [Finset.card_insert_of_notMem hu_not_f]; omega
    have hS₁_trans : T.IsGeodesicTransversal (S₁ : Set V) := by
      intro x y p hp
      obtain ⟨hp_path, hx_leaf, hy_leaf, _⟩ :=
        (hT.isMaximalGeodesic_iff_isLeaf (by omega) p).mp hp
      by_cases hln : x ∈ T.leafNeighbors u ∨ y ∈ T.leafNeighbors u
      · exact ⟨u, mem_support_of_adj_leafNeighbor hp hln, by simp [S₁]⟩
      · push Not at hln; obtain ⟨w, hwp, hwS₀⟩ := hS₀ p hp
        have hwR := mem_compl_endSupport_of_uniquePath hT hu
          (fun h ↦ h.elim (fun he ↦ hnot_leaf_u (he ▸ hx_leaf)) hln.1)
          (fun h ↦ h.elim (fun he ↦ hnot_leaf_u (he ▸ hy_leaf)) hln.2)
          w ((hT.uniquePath_eq_of_isPath hp_path) ▸ hwp)
        exact ⟨w, hwp, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hwS₀, hwR⟩))⟩
    have hS₁_card : S₁.card = T.geodesicTransversalNum :=
      le_antisymm (hS₁_card_le.trans_eq hS₀_card)
        (geodesicTransversalNum_le_of_isGeodesicTransversal hS₁_trans)
    let S'' : Finset R := (S₀.filter (· ∈ R)).subtype (· ∈ R)
    have hS''_card : S''.card + 1 = S₁.card := by
      have hc : S''.card = (S₀.filter (· ∈ R)).card := by
        rw [Finset.card_subtype]
        exact congrArg Finset.card
          (Finset.filter_true_of_mem fun _ hv ↦ (Finset.mem_filter.mp hv).2)
      rw [hc, Finset.card_insert_of_notMem hu_not_f]
    have hS''_trans : T'.IsGeodesicTransversal (S'' : Set R) := by
      intro a b q hq
      obtain ⟨hq_path, ha_leaf, hb_leaf, hab⟩ := (hTR.isMaximalGeodesic_iff_isLeaf h2R q).mp hq
      obtain ⟨w, hwm, hwS₁⟩ := hS₁_trans (q.map (Embedding.induce R).toHom)
        ((hT.isMaximalGeodesic_iff_isLeaf (by omega) _).mpr ⟨hq_path.map Subtype.val_injective,
          (hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu a).mp ha_leaf,
          (hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu b).mp hb_leaf,
          fun h ↦ hab (Subtype.ext h)⟩)
      rw [Walk.support_map, List.mem_map] at hwm; obtain ⟨w', hw'q, rfl⟩ := hwm
      simp only [S₁, Finset.coe_insert, Finset.coe_filter, Set.mem_insert_iff,
        Set.mem_ofPred_eq] at hwS₁
      exact ⟨w', hw'q, Finset.mem_coe.mpr (Finset.mem_subtype.mpr (Finset.mem_filter.mpr
        ⟨(hwS₁.resolve_left fun h ↦ w'.property (Or.inl h)).1, w'.property⟩))⟩
    have hle'' := geodesicTransversalNum_le_of_isGeodesicTransversal hS''_trans
    have hge : T'.geodesicTransversalNum + 1 ≤ T.geodesicTransversalNum := by
      have hS₁' := hS₁_card
      rw [← hS''_card] at hS₁'
      omega
    exact ⟨le_antisymm hle hge, S₁, hS₁_card, hS₁_trans, Finset.mem_insert_self u _⟩

end TreeGeodesicTransversal

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isLeaf_pathGraph_four_iff {v : Fin 4} : (pathGraph 4).IsLeaf v ↔ v = 0 ∨ v = 3 := by
  fin_cases v <;> constructor <;> intro h
  · exact Or.inl rfl
  · exact ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  · exact absurd (h.eq_of_adj (by decide : (pathGraph 4).Adj 1 0)
      (by decide : (pathGraph 4).Adj 1 2)) (by decide)
  · simp at h
  · exact absurd (h.eq_of_adj (by decide : (pathGraph 4).Adj 2 1)
      (by decide : (pathGraph 4).Adj 2 3)) (by decide)
  · simp at h
  · exact Or.inr rfl
  · exact ⟨2, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩

private lemma ncard_neighborSet_pathGraph_four (v : Fin 4) :
    ((pathGraph 4).neighborSet v).ncard = if v = 0 ∨ v = 3 then 1 else 2 := by
  classical
  fin_cases v <;> dsimp
  · rw [show (pathGraph 4).neighborSet 0 = {1} by ext w; fin_cases w <;> decide,
      Set.ncard_singleton]
  · rw [show (pathGraph 4).neighborSet 1 = {0, 2} by ext w; fin_cases w <;> decide,
      Set.ncard_pair (by decide)]
  · rw [show (pathGraph 4).neighborSet 2 = {1, 3} by ext w; fin_cases w <;> decide,
      Set.ncard_pair (by decide)]
  · rw [show (pathGraph 4).neighborSet 3 = {2} by ext w; fin_cases w <;> decide,
      Set.ncard_singleton]

/-- Positive non-vacuity witness for `IsEndSupportVertex`: vertex `1` in `pathGraph 4`. -/
theorem isEndSupportVertex_pathGraph_four_one : (pathGraph 4).IsEndSupportVertex 1 := by
  refine ⟨⟨0, by decide, isLeaf_pathGraph_four_iff.mpr (Or.inl rfl)⟩, fun x hx y hy ↦ ?_⟩
  have h1x : (pathGraph 4).Adj 1 x := hx.1
  have h1y : (pathGraph 4).Adj 1 y := hy.1
  fin_cases x <;> fin_cases y <;> first
    | rfl | exact False.elim (hx.2 (isLeaf_pathGraph_four_iff.mpr (Or.inl rfl)))
    | exact False.elim (hy.2 (isLeaf_pathGraph_four_iff.mpr (Or.inl rfl)))
    | (exfalso; revert h1x; decide) | (exfalso; revert h1y; decide)

/-- Negative witness for `IsEndSupportVertex`: leaf `0` in `pathGraph 4` is not an end-support
vertex (its sole neighbor `1` is not a leaf). -/
theorem not_isEndSupportVertex_pathGraph_four_zero : ¬ (pathGraph 4).IsEndSupportVertex 0 := by
  rintro ⟨⟨w, h0w, hwl⟩, -⟩
  fin_cases w
  · exact absurd h0w (by decide)
  · rcases isLeaf_pathGraph_four_iff.mp hwl with h | h <;> exact absurd h (by decide)
  · exact absurd h0w (by decide)
  · exact absurd h0w (by decide)

/-- Sharpness witness for the no-degree-`2` hypothesis in
`two_le_ncard_leafNeighbors_of_isEndSupportVertex`: in `pathGraph 4`, vertex `1` is an
end-support vertex yet has only `1` leaf neighbor. -/
theorem ncard_leafNeighbors_pathGraph_four_one : ((pathGraph 4).leafNeighbors 1).ncard = 1 := by
  have hs : (pathGraph 4).leafNeighbors 1 = {0} := by
    ext w; simp only [mem_leafNeighbors_iff, Set.mem_singleton_iff, isLeaf_pathGraph_four_iff]
    fin_cases w <;> decide
  rw [hs, Set.ncard_singleton]

/-- Concrete smoothing witness: `(pathGraph 4).suppressDegTwo` is isomorphic to `pathGraph 2`. -/
theorem nonempty_iso_pathGraph_two_suppressDegTwo_pathGraph_four :
    Nonempty ((pathGraph 4).suppressDegTwo ≃g pathGraph 2) := by
  have h0 : ((pathGraph 4).neighborSet 0).ncard ≠ 2 := by
    rw [ncard_neighborSet_pathGraph_four]; decide
  have h3 : ((pathGraph 4).neighborSet 3).ncard ≠ 2 := by
    rw [ncard_neighborSet_pathGraph_four]; decide
  have hmem : ∀ v : {x : Fin 4 | ((pathGraph 4).neighborSet x).ncard ≠ 2}, v.val = 0 ∨
      v.val = 3 := by
    rintro ⟨v, hv⟩; dsimp at hv
    rw [ncard_neighborSet_pathGraph_four] at hv
    fin_cases v <;> simp_all
  have hadj03 : (pathGraph 4).suppressDegTwo.Adj ⟨0, h0⟩ ⟨3, h3⟩ := by
    rw [suppressDegTwo_adj]; refine ⟨by simp [Subtype.ext_iff], Or.inr ?_⟩
    let p : (pathGraph 4).Walk 0 3 := Walk.cons (by decide : (pathGraph 4).Adj 0 1)
      (Walk.cons (by decide : (pathGraph 4).Adj 1 2)
        (Walk.cons (by decide : (pathGraph 4).Adj 2 3) Walk.nil))
    refine ⟨p, Walk.IsPath.mk' (by simp [p]), by simp [p], fun w hw ↦ ?_⟩
    rcases (by simpa [p, Walk.internalVertices_def] using hw : w = 1 ∨ w = 2) with rfl | rfl <;>
      rw [ncard_neighborSet_pathGraph_four] <;> decide
  let toFun : {x : Fin 4 | ((pathGraph 4).neighborSet x).ncard ≠ 2} → Fin 2 :=
    fun v ↦ if v.val = 0 then 0 else 1
  let invFun : Fin 2 → {x : Fin 4 | ((pathGraph 4).neighborSet x).ncard ≠ 2}
    | 0 => ⟨0, h0⟩
    | 1 => ⟨3, h3⟩
  refine ⟨⟨⟨toFun, invFun, fun v ↦ ?_, fun i ↦ by fin_cases i <;> rfl⟩, fun {a b} ↦ ?_⟩⟩
  · rcases hmem v with hv | hv <;> apply Subtype.ext <;> simp [toFun, invFun, hv]
  · change (pathGraph 2).Adj (toFun a) (toFun b) ↔ (pathGraph 4).suppressDegTwo.Adj a b
    have hp2 : ∀ x y : Fin 2, (pathGraph 2).Adj x y ↔ x ≠ y := by
      intro x y; fin_cases x <;> fin_cases y <;> decide
    have hsm : ∀ a b, (pathGraph 4).suppressDegTwo.Adj a b ↔ a ≠ b := fun a b ↦
      ⟨fun h ↦ h.1, fun hne ↦ by
        rcases hmem a with ha | ha <;> rcases hmem b with hb | hb
        · exact (hne (Subtype.ext (ha.trans hb.symm))).elim
        · exact (Subtype.ext ha : a = ⟨0, h0⟩) ▸ (Subtype.ext hb : b = ⟨3, h3⟩) ▸ hadj03
        · exact (Subtype.ext ha : a = ⟨3, h3⟩) ▸ (Subtype.ext hb : b = ⟨0, h0⟩) ▸ hadj03.symm
        · exact (hne (Subtype.ext (ha.trans hb.symm))).elim⟩
    rw [hp2, hsm]
    refine ⟨fun h heq ↦ h (congrArg toFun heq), fun h heq ↦ h ?_⟩
    rcases hmem a with ha | ha <;> rcases hmem b with hb | hb <;>
      simp only [toFun, ha, hb, ↓reduceIte] at heq <;>
      first | exact Subtype.ext (ha.trans hb.symm) | exact absurd heq (by decide)

/-- Geodesic transversal evaluation on `pathGraph 4` and its degree-`2` smoothing. -/
theorem geodesicTransversalNum_pathGraph_four :
    (pathGraph 4).geodesicTransversalNum = 1 ∧
      (pathGraph 4).suppressDegTwo.geodesicTransversalNum = 1 := by
  obtain ⟨e⟩ := nonempty_iso_pathGraph_two_suppressDegTwo_pathGraph_four
  have hst : (starGraph (0 : Fin 2)) = pathGraph 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [starGraph_adj, pathGraph_adj]
  have hs : (pathGraph 4).suppressDegTwo.geodesicTransversalNum = 1 :=
    e.geodesicTransversalNum_eq.trans (hst ▸ geodesicTransversalNum_starGraph (0 : Fin 2))
  exact ⟨((isTree_pathGraph.mpr (by decide)).geodesicTransversalNum_suppressDegTwo.symm).trans hs,
    hs⟩

private lemma isLeaf_starGraph_fin_four {w : Fin 4} (hw : w ≠ 0) :
    (starGraph (0 : Fin 4)).IsLeaf w :=
  ⟨0, starGraph_center_adj' hw.symm, fun _ hz ↦ (starGraph_adj.mp hz).2.resolve_left hw⟩

/-- Non-vacuity witness for `IsEndSupportVertex` and empty-complement star base case on
`starGraph (0 : Fin 4)`. -/
theorem isEndSupportVertex_starGraph_fin_four_zero :
    (starGraph (0 : Fin 4)).IsEndSupportVertex 0 ∧
      ((starGraph (0 : Fin 4)).neighborSet 0).ncard = 3 ∧
      ((insert (0 : Fin 4) ((starGraph (0 : Fin 4)).leafNeighbors 0))ᶜ : Set (Fin 4)) = ∅ := by
  have hset : (starGraph (0 : Fin 4)).neighborSet 0 = {1, 2, 3} := by
    ext w; fin_cases w <;> simp [starGraph_adj]
  have h3 : ((starGraph (0 : Fin 4)).neighborSet 0).ncard = 3 := by
    rw [hset, Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  have hcompl : ((insert (0 : Fin 4) ((starGraph (0 : Fin 4)).leafNeighbors 0))ᶜ : Set (Fin 4)) =
      ∅ := by
    ext w; simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_leafNeighbors_iff,
      Set.mem_empty_iff_false, iff_false, not_not]
    fin_cases w <;> first | exact Or.inl rfl |
      exact Or.inr ⟨starGraph_center_adj (by decide), isLeaf_starGraph_fin_four (by decide)⟩
  exact ⟨⟨⟨1, starGraph_center_adj (by decide), isLeaf_starGraph_fin_four (by decide)⟩,
    fun _ hx _ _ ↦ False.elim (hx.2 (isLeaf_starGraph_fin_four
      ((starGraph (0 : Fin 4)).ne_of_adj hx.1).symm))⟩, h3, hcompl⟩

/-- End-support reduction witness on `starGraph (0 : Fin 4)` illustrating the empty-complement
star-graph case where `(starGraph (0 : Fin 4)).geodesicTransversalNum = 0 + 1`. -/
theorem geodesicTransversalNum_starGraph_fin_four_eraseEndSupport :
    (starGraph (0 : Fin 4)).geodesicTransversalNum = 1 ∧
      ((starGraph (0 : Fin 4)).induce
        (insert (0 : Fin 4) ((starGraph (0 : Fin 4)).leafNeighbors 0))ᶜ).geodesicTransversalNum =
        0 := by
  have hdeg2 : ∀ v : Fin 4, ((starGraph (0 : Fin 4)).neighborSet v).ncard ≠ 2 := by
    intro v
    fin_cases v <;> dsimp
    · rw [isEndSupportVertex_starGraph_fin_four_zero.2.1]; decide
    all_goals
      rw [isLeaf_iff_ncard_neighborSet_eq_one.mp (isLeaf_starGraph_fin_four (by decide))]
      decide
  have hred := ((isTree_starGraph (0 : Fin 4)).geodesicTransversalNum_eraseEndSupport hdeg2
    isEndSupportVertex_starGraph_fin_four_zero.1).1
  have hgt := geodesicTransversalNum_starGraph (0 : Fin 4)
  exact ⟨hgt, by omega⟩

end Witnesses

end SimpleGraph
