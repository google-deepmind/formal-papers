module

public import PaperLib.Combinatorics.GraphMinor.Bramble
public import Mathlib.Basic.Finite.Sum

import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FiniteMenger
import PaperLib.Combinatorics.GraphMinor.TTree

/-!
# Seymour–Thomas Treewidth–Bramble Duality

This module proves (under standard Lean axioms) the exact **Seymour–Thomas Theorem**
characterizing treewidth via brambles on finite simple graphs, following the Menger-based
inductive construction of Bellenbaum and Diestel (2002):

1. **Bramble-admissible tree decompositions (`SimpleGraph.IsBrambleAdmissible`)**: tree
   decompositions `(T, X)` in which every bag hitting every member of a bramble `ℬ` has
   cardinality at most `k`. Whenever every bramble in a finite graph `G` has order at most `k`,
   every bramble `ℬ` admits a finite `ℬ`-admissible tree decomposition of `G`
   (`SimpleGraph.IsBramble.exists_isBrambleAdmissible`), proved by reverse induction on `ℬ.ncard`
   using `SimpleGraph.exists_disjoint_paths_menger` to re-route hitting bags around a
   touching component.
2. **Seymour–Thomas Duality**: taking `ℬ = ∅` yields
   `SimpleGraph.hasTreewidthLe_of_forall_brambleOrder_le`,
   `SimpleGraph.hasTreewidthLe_iff_forall_brambleOrder_le`,
   `SimpleGraph.treewidth_le_iff_forall_brambleOrder_le`,
   `SimpleGraph.treewidth_add_one_eq_brambleNumber`,
   `SimpleGraph.treewidth_eq_brambleNumber_sub_one`,
   `SimpleGraph.exists_isBramble_brambleOrder_eq_treewidth_add_one`,
   `SimpleGraph.le_treewidth_iff_exists_isBramble`, and the bramble-number balanced separator
   theorem `SimpleGraph.exists_isWeightedBalancedSeparator_le_brambleNumber`.
3. **Classical Witnesses and Sharpness**: exact bramble numbers of complete graphs
   `completeGraph (Fin n)` (`n ≥ 1`), complete bipartite graphs `completeBipartiteGraph V W`,
   `K_{3,3}` (`tw(K_{3,3}) = 3`, `bn(K_{3,3}) = 4`), nontrivial finite forests (`bn(G) = 2`),
   characterization `G.brambleNumber = 1 ↔ G = ⊥`, and a nontrivial admissibility separation
   witness on `cycleGraph 4`.

## Main declarations

* `SimpleGraph.IsBrambleAdmissible`, `SimpleGraph.isBrambleAdmissible_def`,
  `SimpleGraph.isBrambleAdmissible_iff`, `SimpleGraph.IsBrambleAdmissible.isTreeDecomposition`,
  `SimpleGraph.IsBrambleAdmissible.card_le_of_isBrambleCover`,
  `SimpleGraph.IsBramble.exists_isBrambleAdmissible`.
* `SimpleGraph.hasTreewidthLe_of_forall_brambleOrder_le`,
  `SimpleGraph.hasTreewidthLe_iff_forall_brambleOrder_le`,
  `SimpleGraph.treewidth_le_iff_forall_brambleOrder_le`,
  `SimpleGraph.treewidth_add_one_eq_brambleNumber`,
  `SimpleGraph.treewidth_eq_brambleNumber_sub_one`,
  `SimpleGraph.exists_isBramble_brambleOrder_eq_treewidth_add_one`,
  `SimpleGraph.le_treewidth_iff_exists_isBramble`,
  `SimpleGraph.exists_isWeightedBalancedSeparator_le_brambleNumber`.
* `SimpleGraph.brambleNumber_completeGraph_fin`,
  `SimpleGraph.brambleNumber_completeBipartiteGraph`,
  `SimpleGraph.brambleNumber_completeBipartiteGraph_fin`,
  `SimpleGraph.treewidth_completeBipartiteGraph_three_three`,
  `SimpleGraph.brambleNumber_completeBipartiteGraph_three_three`,
  `SimpleGraph.IsAcyclic.brambleNumber_eq_two`, `SimpleGraph.brambleNumber_eq_one_iff_eq_bot`,
  `SimpleGraph.exists_nontrivial_isBrambleAdmissible_and_not`.

## References

* David Eppstein, Daniel Frishberg, William Maxwell, *On the treewidth of Hanoi graphs*,
  arXiv:2005.00179 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph.Bramble

/-! ### 1. Bramble-Admissible Tree Decompositions -/

section BrambleAdmissible

variable {V I : Type*}

/-- A tree decomposition `(T, X)` of `G` is *`ℬ`-admissible of bound `k`*
(`G.IsBrambleAdmissible T X ℬ k`) if every bag `X t` that hits every member of `ℬ` is finite of
cardinality at most `k`. -/
def IsBrambleAdmissible (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (ℬ : Set (Set V)) (k : ℕ) : Prop :=
  G.IsTreeDecomposition T X ∧
    ∀ t : I, IsBrambleCover ℬ (X t) → (X t).Finite ∧ (X t).ncard ≤ k

/-- Definitional expansion of `SimpleGraph.IsBrambleAdmissible`. -/
lemma isBrambleAdmissible_def (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (ℬ : Set (Set V)) (k : ℕ) :
    G.IsBrambleAdmissible T X ℬ k =
      (G.IsTreeDecomposition T X ∧
        ∀ t : I, IsBrambleCover ℬ (X t) → (X t).Finite ∧ (X t).ncard ≤ k) := by rfl

/-- Characterization of `SimpleGraph.IsBrambleAdmissible`. -/
@[simp, grind =]
lemma isBrambleAdmissible_iff {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {ℬ : Set (Set V)} {k : ℕ} :
    G.IsBrambleAdmissible T X ℬ k ↔
      G.IsTreeDecomposition T X ∧
        ∀ t : I, IsBrambleCover ℬ (X t) → (X t).Finite ∧ (X t).ncard ≤ k := Iff.rfl

/-- Any `ℬ`-admissible tree decomposition is in particular a tree decomposition. -/
theorem IsBrambleAdmissible.isTreeDecomposition {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {ℬ : Set (Set V)} {k : ℕ} (h : G.IsBrambleAdmissible T X ℬ k) :
    G.IsTreeDecomposition T X :=
  h.1

/-- Any `ℬ`-covering bag of a `ℬ`-admissible tree decomposition is finite of size at most `k`. -/
theorem IsBrambleAdmissible.card_le_of_isBrambleCover {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {ℬ : Set (Set V)} {k : ℕ} (h : G.IsBrambleAdmissible T X ℬ k) {t : I}
    (hcov : IsBrambleCover ℬ (X t)) : (X t).Finite ∧ (X t).ncard ≤ k :=
  h.2 t hcov

private lemma isBrambleAdmissible_of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {ℬ : Set (Set V)} {k : ℕ} (h : G.IsBrambleAdmissible T X ℬ k) :
    ∃ (n : ℕ) (T' : SimpleGraph (Fin n)) (X' : Fin n → Set V),
      G.IsBrambleAdmissible T' X' ℬ k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, T.comap e, X ∘ e, ?_, fun t ht ↦ h.2 (e t) ht⟩
  exact h.1.comap_treeIso { toEquiv := e, map_rel_iff' := Iff.rfl }

end BrambleAdmissible

/-! ### 2. Private Helpers for the Bellenbaum–Diestel Menger Induction -/

section BellenbaumDiestelHelpers

private lemma isTree_pathGraph_two : (pathGraph 2).IsTree := by
  have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, isAcyclic_pathGraph 2⟩
  fin_cases a <;> fin_cases b
  · exact .refl _
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact .refl _

private lemma connected_induce_walk_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : (G.induce {z : V | z ∈ p.support}).Connected := by
  classical
  let S : Set V := {z : V | z ∈ p.support}
  have to_u : ∀ z : S, (G.induce S).Reachable ⟨u, p.start_mem_support⟩ z := fun ⟨z, hz⟩ ↦
    ⟨(p.takeUntil z hz).induce S fun _ hx ↦ Walk.support_takeUntil_subset_support p hz hx⟩
  exact (connected_iff _).mpr ⟨fun a b ↦ (to_u a).symm.trans (to_u b), ⟨⟨u, p.start_mem_support⟩⟩⟩

private lemma connected_induce_component_supp {V : Type*} (G : SimpleGraph V) (U : Set V)
    (C : (G.induce U).ConnectedComponent) :
    (G.induce (Subtype.val '' C.supp)).Connected := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  have : Nonempty (Subtype.val '' C.supp) := ⟨⟨x₀.val, x₀, hx₀, rfl⟩⟩
  refine ⟨fun ⟨_, x, hx, hu⟩ ⟨_, y, hy, hv⟩ ↦ ?_⟩
  subst hu hv
  have hreach : (G.induce U).Reachable x y :=
    ConnectedComponent.exact (((C.mem_supp_iff x).mp hx).trans ((C.mem_supp_iff y).mp hy).symm)
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : U} (q : (G.induce U).Walk a b) (ha : a ∈ C.supp),
      ∃ hb : b ∈ C.supp,
        (G.induce (Subtype.val '' C.supp)).Reachable ⟨a.val, a, ha, rfl⟩ ⟨b.val, b, hb, rfl⟩ := by
    intro a b q ha
    induction q with
    | nil => exact ⟨ha, Reachable.refl _⟩
    | @cons a a' _ hadj _ ih =>
      have ha' : a' ∈ C.supp := by
        rw [C.mem_supp_iff] at ha ⊢
        exact (ConnectedComponent.eq.mpr ⟨hadj.toWalk⟩).symm.trans ha
      obtain ⟨hb, hrb⟩ := ih ha'
      have hadj' : (G.induce (Subtype.val '' C.supp)).Adj
          ⟨a.val, a, ha, rfl⟩ ⟨a'.val, a', ha', rfl⟩ := hadj
      exact ⟨hb, hadj'.reachable.trans hrb⟩
  exact (hwalk p hx).2

private lemma exists_mem_of_walk_component_to_notMem {V : Type*} {G : SimpleGraph V} {X : Set V}
    {C : (G.induce Xᶜ).ConnectedComponent} {u v : V} (q : G.Walk u v)
    (hu : u ∈ Subtype.val '' C.supp) (hv : v ∉ Subtype.val '' C.supp) :
    ∃ w ∈ q.support, w ∈ X := by
  by_contra hno
  push Not at hno
  have hsub : ∀ w ∈ q.support, w ∈ Xᶜ := fun w hw ↦ hno w hw
  let q' : (G.induce Xᶜ).Walk ⟨u, hsub u q.start_mem_support⟩ ⟨v, hsub v q.end_mem_support⟩ :=
    q.induce Xᶜ hsub
  obtain ⟨⟨u', hu'X⟩, hu'C, hu'eq⟩ := hu
  have hu_eq : (⟨u, hsub u q.start_mem_support⟩ : ↥Xᶜ) = ⟨u', hu'X⟩ := Subtype.ext hu'eq.symm
  have hmk : (G.induce Xᶜ).connectedComponentMk ⟨v, hsub v q.end_mem_support⟩ = C := by
    rw [← (C.mem_supp_iff ⟨u', hu'X⟩).mp hu'C, ← hu_eq]
    exact (ConnectedComponent.eq.mpr ⟨q'⟩).symm
  exact hv ⟨⟨v, hsub v q.end_mem_support⟩, (C.mem_supp_iff _).mpr hmk, rfl⟩

/-- Component-level invariant needed to glue component decompositions onto a central root bag
`X`: `(T, W)` decomposes `G[X ∪ U]` with root bag `W r = X` and every `ℬ`-covering bag bounded
by `k`. -/
private def IsCompDecomp {V : Type*} (G : SimpleGraph V) (X U : Set V) (ℬ : Set (Set V))
    (k : ℕ) {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n) (W : Fin n → Set V) : Prop :=
  T.IsTree ∧ (∀ t, W t ⊆ X ∪ U) ∧ W r = X ∧ (X ∪ U ⊆ ⋃ t, W t) ∧
    (∀ ⦃u v : V⦄, u ∈ X ∪ U → v ∈ X ∪ U → G.Adj u v → ∃ t, u ∈ W t ∧ v ∈ W t) ∧
    (∀ v ∈ X ∪ U, (T.induce {t | v ∈ W t}).Preconnected) ∧
    (∀ t, IsBrambleCover ℬ (W t) → (W t).Finite ∧ (W t).ncard ≤ k)

private lemma isCompDecomp_nonTouching {V : Type*} [Finite V] {G : SimpleGraph V} {X U : Set V}
    {ℬ : Set (Set V)} {k : ℕ} (hX_le : X.ncard ≤ k)
    {B₀ : Set V} (hB₀ : B₀ ∈ ℬ) (hnot : ¬ Touches G U B₀) :
    let W : Fin 2 → Set V := fun
      | 0 => X
      | 1 => U ∪ (X \ B₀)
    IsCompDecomp G X U ℬ k (pathGraph 2) 0 W := by
  intro W
  have hU_disj_B₀ : Disjoint U B₀ :=
    Set.disjoint_left.mpr fun x hxU hxB ↦ hnot (Touches.of_nonempty_inter ⟨x, hxU, hxB⟩)
  have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  refine ⟨isTree_pathGraph_two, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t
    · exact Set.subset_union_left
    · exact Set.union_subset Set.subset_union_right
        (Set.sdiff_subset.trans Set.subset_union_left)
  · intro v hv
    simp only [Set.mem_iUnion]
    rcases hv with hvX | hvU
    · exact ⟨0, hvX⟩
    · exact ⟨1, Or.inl hvU⟩
  · intro u v hu hv hadj
    rcases hu with huX | huU <;> rcases hv with hvX | hvU
    · exact ⟨0, huX, hvX⟩
    · have hu_notB : u ∉ B₀ := fun huB ↦ hnot (Touches.of_adj hvU huB hadj.symm)
      exact ⟨1, Or.inr ⟨huX, hu_notB⟩, Or.inl hvU⟩
    · have hv_notB : v ∉ B₀ := fun hvB ↦ hnot (Touches.of_adj huU hvB hadj)
      exact ⟨1, Or.inl huU, Or.inr ⟨hvX, hv_notB⟩⟩
    · exact ⟨1, Or.inl huU, Or.inl hvU⟩
  · intro v hv ⟨a, ha⟩ ⟨b, hb⟩
    fin_cases a <;> fin_cases b
    · exact .refl _
    · exact Adj.reachable h01
    · exact Adj.reachable h01.symm
    · exact .refl _
  · intro t hcov
    fin_cases t
    · exact ⟨Set.toFinite _, hX_le⟩
    · exfalso
      obtain ⟨w, hwW, hwB⟩ := hcov B₀ hB₀
      rcases hwW with hwU | ⟨_, hw_notB⟩
      · exact Set.disjoint_left.mp hU_disj_B₀ hwU hwB
      · exact hw_notB hwB

private lemma isCompDecomp_touching {V : Type*} [Finite V] {G : SimpleGraph V} {X : Set V}
    {C : (G.induce Xᶜ).ConnectedComponent} {ℬ : Set (Set V)} {k : ℕ}
    (hℬ : IsBramble G ℬ) (hX_cov : IsBrambleCover ℬ X)
    (hX_ord : X.ncard = brambleOrder ℬ) (hX_le : X.ncard ≤ k)
    {n : ℕ} {T : SimpleGraph (Fin n)} {V_bag : Fin n → Set V}
    (hAdm : G.IsBrambleAdmissible T V_bag (insert (Subtype.val '' C.supp) ℬ) k)
    {t₀ : Fin n} (ht₀_cov : IsBrambleCover ℬ (V_bag t₀))
    (ht₀_disj : Disjoint (V_bag t₀) (Subtype.val '' C.supp)) :
    let U : Set V := Subtype.val '' C.supp
    let S : V → Set (Fin n) := fun x ↦
      {t : Fin n | ∀ F : Set (Fin n), (T.induce F).Preconnected →
        t₀ ∈ F → (∀ u, x ∈ V_bag u → u ∈ F) → t ∈ F}
    let W : Fin n → Set V := fun t ↦ (V_bag t ∩ U) ∪ {x ∈ X | t ∈ S x}
    IsCompDecomp G X U ℬ k T t₀ W := by
  classical
  intro U S W
  have hTD : G.IsTreeDecomposition T V_bag := hAdm.1
  have hT : T.IsTree := hTD.isTree
  have hXU_disj : Disjoint X U := Set.disjoint_left.mpr fun _ hxX ⟨⟨_, hyc⟩, _, rfl⟩ ↦
    hyc hxX
  have ht₀_S (x : V) : t₀ ∈ S x := fun _ _ ht₀ _ ↦ ht₀
  have hV_sub_S (u : V) (t : Fin n) (hx : u ∈ V_bag t) : t ∈ S u :=
    fun _ _ _ hF ↦ hF t hx
  have hS_preconn (x : V) : (T.induce (S x)).Preconnected := by
    rw [hT.preconnected_induce_iff_forall_isPath_subset]
    intro u v hu hv p hp w hw F hF ht₀ hFx
    exact (hT.preconnected_induce_iff_forall_isPath_subset.mp hF)
      (hu F hF ht₀ hFx) (hv F hF ht₀ hFx) hp hw
  -- Every `X`–`(V_bag t₀)` separator in `G` covers `ℬ`, hence has size ≥ `X.ncard`.
  have hsep_ge : ∀ Sep : Set V, G.IsABSeparator X (V_bag t₀) Sep → X.ncard ≤ Sep.ncard := by
    intro Sep hSep
    rw [hX_ord]
    refine IsBrambleCover.brambleOrder_le_ncard fun B hB ↦ ?_
    obtain ⟨a, haX, haB⟩ := hX_cov B hB
    obtain ⟨b, hbV, hbB⟩ := ht₀_cov B hB
    obtain ⟨p⟩ := (hℬ.connected_of_mem hB).preconnected ⟨a, haB⟩ ⟨b, hbB⟩
    let ι : G.induce B →g G := { toFun := Subtype.val, map_rel' := fun h ↦ h }
    obtain ⟨z, hz_supp, hz_sep⟩ := hSep haX hbV (p.map ι)
    rw [Walk.support_map, List.mem_map] at hz_supp
    obtain ⟨⟨z', hz'B⟩, _, rfl⟩ := hz_supp
    exact ⟨z', hz_sep, hz'B⟩
  obtain ⟨a, b, p, haX, hbV, hp_path, hp_disj⟩ :=
    G.exists_disjoint_paths_menger X (V_bag t₀) X.ncard hsep_ge
  -- `a : Fin X.ncard → X` is injective (by path disjointness) and hence surjective.
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    by_contra hne
    exact hp_disj i j hne (a i) (Walk.start_mem_support (p i))
      (by rw [hij]; exact Walk.start_mem_support (p j))
  have ha_surj : ∀ x ∈ X, ∃ i : Fin X.ncard, a i = x := by
    let _ : Fintype V := Fintype.ofFinite V
    have hXfin : X.Finite := Set.toFinite X
    let sX : Finset V := hXfin.toFinset
    have hcard_eq : Fintype.card (Fin X.ncard) = Fintype.card sX := by
      rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card X hXfin]
    let f : Fin X.ncard → sX := fun i ↦ ⟨a i, hXfin.mem_toFinset.mpr (haX i)⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ ha_inj (congrArg Subtype.val hij)
    have hf_surj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
    intro x hxX
    obtain ⟨i, hi⟩ := hf_surj ⟨x, hXfin.mem_toFinset.mpr hxX⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  -- Each path `p i` meets `X` only at `a i` and avoids `U` completely.
  have hp_inter_X : ∀ (i : Fin X.ncard) {z : V}, z ∈ (p i).support → z ∈ X → z = a i := by
    intro i z hz hzX
    obtain ⟨j, hj⟩ := ha_surj z hzX
    by_cases hij : i = j
    · exact hj.symm.trans (congrArg a hij.symm)
    · exact False.elim (hp_disj i j hij z hz (by rw [← hj]; exact Walk.start_mem_support (p j)))
  have hp_disj_U : ∀ i : Fin X.ncard, ∀ z ∈ (p i).support, z ∉ U := by
    intro i z hz hzU
    have hb_notU : b i ∉ U := Set.disjoint_left.mp ht₀_disj (hbV i)
    let q := (p i).dropUntil z hz
    obtain ⟨w, hwq, hwX⟩ := exists_mem_of_walk_component_to_notMem q hzU hb_notU
    have hwp : w ∈ (p i).support := Walk.support_dropUntil_subset_support _ _ hwq
    have hwa : w = a i := hp_inter_X i hwp hwX
    have hza_ne : z ≠ a i := fun h ↦
      Set.disjoint_left.mp hXU_disj (by rw [h]; exact haX i) hzU
    have hnodup : (p i).support.Nodup := (hp_path i).support_nodup
    rw [← Walk.take_spec (p i) hz, Walk.support_append, List.nodup_append] at hnodup
    have hcons : ∀ {u v : V} (w : G.Walk u v), w.support = u :: w.support.tail := by
      intro u v w; cases w <;> rfl
    have hq_cons : q.support = z :: q.support.tail := hcons q
    have hwa_tail : a i ∈ q.support.tail := by
      have hwq' : a i ∈ q.support := hwa ▸ hwq
      rw [hq_cons] at hwq'
      exact (List.mem_cons.mp hwq').resolve_left hza_ne.symm
    exact hnodup.2.2 (a i) (Walk.start_mem_support ((p i).takeUntil z hz))
      (a i) hwa_tail rfl
  -- Every `t ∈ S (a i)` gives a bag `V_bag t` hitting `(p i).support`.
  have hbag_hits_path : ∀ (i : Fin X.ncard) {t : Fin n}, t ∈ S (a i) →
      ∃ y ∈ V_bag t, y ∈ (p i).support := by
    intro i t htS
    let P_set : Set V := {z : V | z ∈ (p i).support}
    let F : Set (Fin n) := bagFiber V_bag P_set
    have hF_preconn : (T.induce F).Preconnected :=
      (hTD.connected_bagFiber (connected_induce_walk_support (p i))).preconnected
    have ht₀F : t₀ ∈ F := ⟨b i, hbV i, Walk.end_mem_support (p i)⟩
    have hFx : ∀ u, a i ∈ V_bag u → u ∈ F := fun u hu ↦ ⟨a i, hu, Walk.start_mem_support (p i)⟩
    obtain ⟨y, hyV, hyP⟩ := htS F hF_preconn ht₀F hFx
    exact ⟨y, hyV, hyP⟩
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rintro v (⟨_, hvU⟩ | ⟨hvX, _⟩)
    · exact Or.inr hvU
    · exact Or.inl hvX
  · ext v
    simp only [W, Set.mem_union, Set.mem_inter_iff, Set.mem_sep_iff]
    constructor
    · rintro (⟨hvV, hvU⟩ | ⟨hvX, _⟩)
      · exact False.elim (Set.disjoint_left.mp ht₀_disj hvV hvU)
      · exact hvX
    · intro hvX
      exact Or.inr ⟨hvX, ht₀_S v⟩
  · rintro v (hvX | hvU)
    · exact Set.mem_iUnion.mpr ⟨t₀, Or.inr ⟨hvX, ht₀_S v⟩⟩
    · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex v
      exact Set.mem_iUnion.mpr ⟨t, Or.inl ⟨ht, hvU⟩⟩
  · intro u v hu hv hadj
    rcases hu with huX | huU <;> rcases hv with hvX | hvU
    · exact ⟨t₀, Or.inr ⟨huX, ht₀_S u⟩, Or.inr ⟨hvX, ht₀_S v⟩⟩
    · obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj hadj
      exact ⟨t, Or.inr ⟨huX, hV_sub_S u t htu⟩, Or.inl ⟨htv, hvU⟩⟩
    · obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj hadj
      exact ⟨t, Or.inl ⟨htu, huU⟩, Or.inr ⟨hvX, hV_sub_S v t htv⟩⟩
    · obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj hadj
      exact ⟨t, Or.inl ⟨htu, huU⟩, Or.inl ⟨htv, hvU⟩⟩
  · rintro v (hvX | hvU)
    · have hnotU : v ∉ U := fun hvU ↦ Set.disjoint_left.mp hXU_disj hvX hvU
      have hset : {t : Fin n | v ∈ W t} = S v := by
        ext t
        simp only [W, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun hU ↦ False.elim (hnotU hU.2)) (fun hS ↦ hS.2),
          fun hS ↦ Or.inr ⟨hvX, hS⟩⟩
      change (T.induce {t : Fin n | v ∈ W t}).Preconnected
      rw [hset]
      exact hS_preconn v
    · have hnotX : v ∉ X := fun hvX ↦ Set.disjoint_left.mp hXU_disj hvX hvU
      have hset : {t : Fin n | v ∈ W t} = {t : Fin n | v ∈ V_bag t} := by
        ext t
        simp only [W, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
        exact ⟨fun h ↦ h.elim (fun hV ↦ hV.1) (fun hX ↦ False.elim (hnotX hX.1)),
          fun hV ↦ Or.inl ⟨hV, hvU⟩⟩
      change (T.induce {t : Fin n | v ∈ W t}).Preconnected
      rw [hset]
      exact hTD.preconnected_fiber v
  · intro t hW_cov
    refine ⟨Set.toFinite _, ?_⟩
    by_cases hV_hitU : (V_bag t ∩ U).Nonempty
    · -- Since `V_bag t` hits `U` and `W t` covers `ℬ`, `V_bag t` covers `insert U ℬ`,
      -- so `(V_bag t).ncard ≤ k`; injecting `{x ∈ X | t ∈ S x}` into `V_bag t \ U` gives the bound.
      have hV_cov : IsBrambleCover (insert U ℬ) (V_bag t) := by
        rintro B (rfl | hB)
        · exact hV_hitU
        · obtain ⟨z, hzW, hzB⟩ := hW_cov B hB
          rcases hzW with ⟨hzV, _⟩ | ⟨hzX, hzS⟩
          · exact ⟨z, hzV, hzB⟩
          · let F : Set (Fin n) := bagFiber V_bag B
            have hF_preconn : (T.induce F).Preconnected :=
              (hTD.connected_bagFiber (hℬ.connected_of_mem hB)).preconnected
            have ht₀F : t₀ ∈ F := ht₀_cov B hB
            have hFz : ∀ u, z ∈ V_bag u → u ∈ F := fun u hu ↦ ⟨z, hu, hzB⟩
            exact hzS F hF_preconn ht₀F hFz
      have hV_card : (V_bag t).ncard ≤ k := (hAdm.2 t hV_cov).2
      let A_t : Set V := {x ∈ X | t ∈ S x}
      have hA_le : A_t.ncard ≤ (V_bag t \ U).ncard := by
        let pick : V → V := fun x ↦
          if hx : x ∈ X ∧ t ∈ S x then
            let i := (ha_surj x hx.1).choose
            have hi : a i = x := (ha_surj x hx.1).choose_spec
            (hbag_hits_path i (hi ▸ hx.2)).choose
          else x
        have hpick_spec {x : V} (hx : x ∈ A_t) :
            let i := (ha_surj x hx.1).choose
            pick x ∈ V_bag t ∧ pick x ∈ (p i).support := by
          dsimp only [pick]
          split_ifs with h
          · have hi : a (ha_surj x hx.1).choose = x := (ha_surj x hx.1).choose_spec
            have hS : t ∈ S (a (ha_surj x hx.1).choose) := by rw [hi]; exact hx.2
            exact (hbag_hits_path (ha_surj x hx.1).choose hS).choose_spec
          · exact (h hx).elim
        have hmaps : ∀ x ∈ A_t, pick x ∈ V_bag t \ U := fun x hx ↦ by
          have hspec := hpick_spec hx
          exact ⟨hspec.1, hp_disj_U _ _ hspec.2⟩
        have hinj : Set.InjOn pick A_t := fun x₁ hx₁ x₂ hx₂ heq ↦ by
          let i₁ := (ha_surj x₁ hx₁.1).choose
          let i₂ := (ha_surj x₂ hx₂.1).choose
          have hi₁ : a i₁ = x₁ := (ha_surj x₁ hx₁.1).choose_spec
          have hi₂ : a i₂ = x₂ := (ha_surj x₂ hx₂.1).choose_spec
          have h1 := (hpick_spec hx₁).2
          have h2 := heq ▸ (hpick_spec hx₂).2
          have hi_eq : i₁ = i₂ := by
            by_contra hne
            exact hp_disj i₁ i₂ hne (pick x₁) h1 h2
          rw [← hi₁, ← hi₂, hi_eq]
        exact Set.ncard_le_ncard_of_injOn pick hmaps hinj (Set.toFinite _)
      have hsplit : (V_bag t ∩ U).ncard + (V_bag t \ U).ncard = (V_bag t).ncard :=
        Set.ncard_inter_add_ncard_sdiff_eq_ncard (V_bag t) U (Set.toFinite _)
      have hW_le : (W t).ncard ≤ (V_bag t ∩ U).ncard + A_t.ncard :=
        Set.ncard_union_le (V_bag t ∩ U) A_t
      omega
    · have hV_empty : V_bag t ∩ U = ∅ := Set.not_nonempty_iff_eq_empty.mp hV_hitU
      have hW_sub : W t ⊆ X := by
        intro v hv
        rcases hv with hvU | hvX
        · rw [hV_empty] at hvU; exact hvU.elim
        · exact hvX.1
      exact (Set.ncard_le_ncard hW_sub (Set.toFinite X)).trans hX_le

private def glueTree {Comp : Type*} {nC : Comp → ℕ}
    (TC : ∀ C, SimpleGraph (Fin (nC C))) (rC : ∀ C, Fin (nC C)) :
    SimpleGraph (Option (Σ C : Comp, Fin (nC C))) where
  Adj
    | none, some ⟨C, t⟩ => t = rC C
    | some ⟨C, t⟩, none => t = rC C
    | some ⟨C₁, t₁⟩, some ⟨C₂, t₂⟩ => ∃ h : C₁ = C₂, (TC C₂).Adj (h ▸ t₁) t₂
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨C₁, t₁⟩) (_ | ⟨C₂, t₂⟩) hadj
    · exact hadj
    · exact hadj
    · exact hadj
    · rcases hadj with ⟨rfl, h⟩; exact ⟨rfl, h.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨C, t⟩) hadj
    · exact hadj
    · rcases hadj with ⟨w, h⟩
      rw [show w = rfl from rfl] at h
      exact (TC C).ne_of_adj h rfl⟩

private lemma walk_dropLast_same_comp {Comp : Type*} {nC : Comp → ℕ}
    {TC : ∀ C, SimpleGraph (Fin (nC C))} {rC : ∀ C, Fin (nC C)} :
    ∀ {u v : Option (Σ C : Comp, Fin (nC C))}
      (q : (glueTree TC rC).Walk u v),
      (∀ z ∈ q.support.dropLast, z ≠ none) →
      ∀ {C₁ t₁ C₂ t₂}, u = some ⟨C₁, t₁⟩ → q.penultimate = some ⟨C₂, t₂⟩ → C₁ = C₂ := by
  intro u v q hdrop C₁ t₁ C₂ t₂ hu hpen
  induction q generalizing C₁ t₁ with
  | nil =>
    rw [hu] at hpen
    have hEq := Option.some.inj hpen
    exact congrArg Sigma.fst hEq
  | @cons a b c hadj q' ih =>
    cases q' with
    | nil =>
      change a = some ⟨C₂, t₂⟩ at hpen
      rw [hu] at hpen
      exact congrArg Sigma.fst (Option.some.inj hpen)
    | @cons b d c' hadj' q'' =>
      have hne_q'' : q''.support ≠ [] := Walk.support_ne_nil q''
      have hne_cons : (Walk.cons hadj' q'').support ≠ [] := Walk.support_ne_nil _
      have h_drop_eq :
          (Walk.cons hadj (Walk.cons hadj' q'')).support.dropLast =
            a :: (Walk.cons hadj' q'').support.dropLast := by
        change (a :: (Walk.cons hadj' q'').support).dropLast = _
        exact List.dropLast_cons_of_ne_nil hne_cons
      have h_q'_drop_eq :
          (Walk.cons hadj' q'').support.dropLast = b :: q''.support.dropLast := by
        change (b :: q''.support).dropLast = _
        exact List.dropLast_cons_of_ne_nil hne_q''
      have hb_mem : b ∈ (Walk.cons hadj (Walk.cons hadj' q'')).support.dropLast := by
        rw [h_drop_eq, h_q'_drop_eq]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hb_ne : b ≠ none := hdrop b hb_mem
      rcases hb_eq : b with _ | ⟨C', t'⟩
      · exact (hb_ne hb_eq).elim
      · rw [hu, hb_eq] at hadj
        rcases hadj with ⟨hCC', _⟩
        have hdrop' : ∀ z ∈ (Walk.cons hadj' q'').support.dropLast, z ≠ none := fun z hz ↦
          hdrop z (by rw [h_drop_eq]; exact List.mem_cons_of_mem _ hz)
        have hpen' : (Walk.cons hadj' q'').penultimate = some ⟨C₂, t₂⟩ := by
          simpa [Walk.penultimate] using hpen
        exact hCC'.trans (ih hdrop' hb_eq hpen')

private lemma glue_isCompDecomp {V : Type*} [Finite V] {G : SimpleGraph V} {X : Set V}
    {ℬ : Set (Set V)} {k : ℕ} (hX_le : X.ncard ≤ k)
    (nC : (G.induce Xᶜ).ConnectedComponent → ℕ)
    (TC : ∀ C, SimpleGraph (Fin (nC C)))
    (rC : ∀ C, Fin (nC C))
    (WC : ∀ C, Fin (nC C) → Set V)
    (hC : ∀ C, IsCompDecomp G X (Subtype.val '' C.supp) ℬ k (TC C) (rC C) (WC C)) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (Z : Fin n → Set V),
      G.IsBrambleAdmissible T Z ℬ k := by
  classical
  let Comp := (G.induce Xᶜ).ConnectedComponent
  let I := Option (Σ C : Comp, Fin (nC C))
  have : Finite Comp := inferInstance
  have : Finite I := inferInstance
  let T : SimpleGraph I := glueTree TC rC
  have hT : T.IsTree := by
    refine ⟨?_, ?_⟩
    · have to_none : ∀ a : I, T.Reachable none a := by
        rintro (_ | ⟨C, t⟩)
        · exact .refl _
        · have hadj0 : T.Adj none (some ⟨C, rC C⟩) := rfl
          obtain ⟨p⟩ := (hC C).1.connected (rC C) t
          let φ : TC C →g T :=
            { toFun := fun s ↦ some ⟨C, s⟩
              map_rel' := fun h ↦ ⟨rfl, h⟩ }
          exact hadj0.reachable.trans ⟨p.map φ⟩
      exact (connected_iff _).mpr ⟨fun a b ↦ (to_none a).symm.trans (to_none b), ⟨none⟩⟩
    · intro a c hc
      by_cases hnone : none ∈ c.support
      · have hcr : (c.rotate none hnone).IsCycle := hc.rotate hnone
        have hlen3 : 3 ≤ (c.rotate none hnone).length := hcr.three_le_length
        cases hcr_eq : c.rotate none hnone with
        | nil => exact (hcr.not_nil (by rw [hcr_eq]; exact Walk.Nil.nil)).elim
        | @cons _ v _ hadj1 q =>
          have hv_ne : v ≠ none := (T.ne_of_adj hadj1).symm
          rcases hv_eq : v with _ | ⟨C₁, t₁⟩
          · exact (hv_ne hv_eq).elim
          · rw [hv_eq] at hadj1
            have ht₁ : t₁ = rC C₁ := hadj1
            have hq_not_nil : ¬ q.Nil := by
              intro hnil
              have hq0 : q.length = 0 := Walk.length_eq_zero_iff.mpr hnil
              have hlen3' := hlen3
              rw [hcr_eq, Walk.length_cons] at hlen3'
              omega
            have hq_nodup : q.support.Nodup := by
              have hnodup := hcr.support_nodup
              rw [hcr_eq, Walk.support_cons] at hnodup
              exact hnodup
            have hq_drop : ∀ z ∈ q.support.dropLast, z ≠ none := by
              intro z hz hzn
              subst hzn
              have hlast : q.support.getLast (Walk.support_ne_nil q) = none := by simp
              have hsplit := List.dropLast_append_getLast (Walk.support_ne_nil q)
              rw [hlast] at hsplit
              rw [← hsplit, List.nodup_append] at hq_nodup
              exact hq_nodup.2.2 none hz none (List.mem_singleton.mpr rfl) rfl
            have hadj2 : T.Adj q.penultimate none := by
              have hp := (c.rotate none hnone).adj_penultimate hcr.not_nil
              have hpen_eq : (c.rotate none hnone).penultimate = q.penultimate := by
                rw [hcr_eq]
                cases hq : q with
                | nil => exact (hq_not_nil (by rw [hq]; exact Walk.Nil.nil)).elim
                | cons _ _ => rfl
              rwa [hpen_eq] at hp
            rcases hpen_eq : q.penultimate with _ | ⟨C₂, t₂⟩
            · exact (T.ne_of_adj hadj2) hpen_eq
            · have ht₂ : t₂ = rC C₂ := by rw [hpen_eq] at hadj2; exact hadj2
              have hC_eq : C₁ = C₂ :=
                walk_dropLast_same_comp q hq_drop hv_eq hpen_eq
              have hpen_cr : (c.rotate none hnone).penultimate = some ⟨C₂, t₂⟩ := by
                rw [hcr_eq]
                cases hq : q with
                | nil => exact (hq_not_nil (by rw [hq]; exact Walk.Nil.nil)).elim
                | cons _ _ => simpa [hq] using hpen_eq
              have hsnd_cr : (c.rotate none hnone).snd = some ⟨C₁, t₁⟩ := by
                rw [hcr_eq, Walk.snd_cons, hv_eq]
              have heq_sp :
                  (c.rotate none hnone).snd = (c.rotate none hnone).penultimate := by
                rw [hsnd_cr, hpen_cr, ht₁, ht₂, hC_eq]
              exact hcr.snd_ne_penultimate heq_sp
      · rcases ha_eq : a with _ | ⟨C₀, t₀⟩
        · exact hnone (ha_eq ▸ c.start_mem_support)
        · let S₀ : Set I := {z : I | ∃ t : Fin (nC C₀), z = some ⟨C₀, t⟩}
          have hwalk_S₀ : ∀ {u v : I} (q : T.Walk u v),
              u ∈ S₀ → none ∉ q.support → ∀ z ∈ q.support, z ∈ S₀ := by
            intro u v q hu hno z hz
            induction q with
            | nil =>
              rw [Walk.support_nil, List.mem_singleton] at hz
              exact hz ▸ hu
            | @cons x y w hxy q' ih =>
              have hy_ne : y ≠ none := fun h ↦
                hno (List.mem_cons_of_mem _ (h ▸ q'.start_mem_support))
              rcases hx : x with _ | ⟨Cx, tx⟩
              · exact (hno (hx ▸ Walk.start_mem_support _)).elim
              · rcases hy : y with _ | ⟨Cy, ty⟩
                · exact (hy_ne hy).elim
                · rcases hu with ⟨t', ht'⟩
                  have hCx : Cx = C₀ :=
                    (Sigma.ext_iff.mp (Option.some.inj (hx.symm.trans ht'))).1
                  subst hCx
                  rw [hx, hy] at hxy
                  rcases hxy with ⟨rfl, _⟩
                  rcases List.mem_cons.mp hz with rfl | hzq'
                  · exact ⟨tx, hx⟩
                  · exact ih ⟨ty, hy⟩ (fun h ↦ hno (List.mem_cons_of_mem _ h)) hzq'
          have hc_sub : ∀ z ∈ c.support, z ∈ S₀ :=
            hwalk_S₀ c ⟨t₀, ha_eq⟩ hnone
          let cS := c.induce S₀ hc_sub
          have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hc_sub).symm ▸ hc)
          have hS₀_eq : ∀ {C : Comp} {t : Fin (nC C)}, (some ⟨C, t⟩ : I) ∈ S₀ → C = C₀ := by
            rintro C t ⟨t', ht⟩
            exact (Sigma.ext_iff.mp (Option.some.inj ht)).1
          let f : T.induce S₀ →g TC C₀ :=
            { toFun := fun ⟨z, _⟩ ↦ match z with
                | some ⟨C, t⟩ => if h : C = C₀ then h ▸ t else t₀
                | none => t₀
              map_rel' := by
                rintro ⟨_ | ⟨C₁, t₁⟩, h₁⟩ ⟨_ | ⟨C₂, t₂⟩, h₂⟩ hadj
                · rcases h₁ with ⟨_, h⟩; cases h
                · rcases h₁ with ⟨_, h⟩; cases h
                · rcases h₂ with ⟨_, h⟩; cases h
                · have hC₁ : C₁ = C₀ := hS₀_eq h₁
                  rcases hadj with ⟨rfl, hadj'⟩
                  cases hC₁
                  simp only [↓reduceDIte]
                  exact hadj' }
          have hf_val : ∀ {C : Comp} (t : Fin (nC C)) (h : (some ⟨C, t⟩ : I) ∈ S₀)
              (hC : C = C₀), f ⟨some ⟨C, t⟩, h⟩ = hC ▸ t := fun {C} t _ hC ↦ by
            change (if h' : C = C₀ then h' ▸ t else t₀) = hC ▸ t
            simp only [hC, ↓reduceDIte]
          have hrec : ∀ {A B : Comp} (h : A = B) (x : Fin (nC A)), HEq (h ▸ x) x := by
            rintro A _ rfl x; exact HEq.rfl
          have hfinj : Function.Injective f := by
            rintro ⟨_ | ⟨C₁, t₁⟩, h₁⟩ ⟨_ | ⟨C₂, t₂⟩, h₂⟩ heq
            · rcases h₁ with ⟨_, h⟩; cases h
            · rcases h₁ with ⟨_, h⟩; cases h
            · rcases h₂ with ⟨_, h⟩; cases h
            · have hC₁ : C₁ = C₀ := hS₀_eq h₁
              have hC₂ : C₂ = C₀ := hS₀_eq h₂
              rw [hf_val t₁ h₁ hC₁, hf_val t₂ h₂ hC₂] at heq
              have hheq : HEq t₁ t₂ :=
                (hrec hC₁ t₁).symm.trans ((heq_of_eq heq).trans (hrec hC₂ t₂))
              exact Subtype.ext (congrArg some (Sigma.ext (hC₁.trans hC₂.symm) hheq))
          exact (hC C₀).1.isAcyclic (cS.map f) (hcS.map hfinj)
  let Z : I → Set V := fun
    | none => X
    | some ⟨C, t⟩ => WC C t
  have hAdmI : G.IsBrambleAdmissible T Z ℬ k := by
    refine ⟨⟨hT, ?_, ?_, ?_⟩, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hvX : v ∈ X
      · exact ⟨none, hvX⟩
      · let C := (G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩
        have hvU : v ∈ Subtype.val '' C.supp :=
          ⟨⟨v, hvX⟩, (C.mem_supp_iff _).mpr rfl, rfl⟩
        obtain ⟨_, ⟨t, rfl⟩, hvt⟩ := (hC C).2.2.2.1 (Or.inr hvU)
        exact ⟨some ⟨C, t⟩, hvt⟩
    · intro u v hadj
      by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
      · exact ⟨none, huX, hvX⟩
      · let C := (G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩
        have hvU : v ∈ Subtype.val '' C.supp :=
          ⟨⟨v, hvX⟩, (C.mem_supp_iff _).mpr rfl, rfl⟩
        obtain ⟨t, htu, htv⟩ := (hC C).2.2.2.2.1 (Or.inl huX) (Or.inr hvU) hadj
        exact ⟨some ⟨C, t⟩, htu, htv⟩
      · let C := (G.induce Xᶜ).connectedComponentMk ⟨u, huX⟩
        have huU : u ∈ Subtype.val '' C.supp :=
          ⟨⟨u, huX⟩, (C.mem_supp_iff _).mpr rfl, rfl⟩
        obtain ⟨t, htu, htv⟩ := (hC C).2.2.2.2.1 (Or.inr huU) (Or.inl hvX) hadj
        exact ⟨some ⟨C, t⟩, htu, htv⟩
      · let C := (G.induce Xᶜ).connectedComponentMk ⟨u, huX⟩
        have huU : u ∈ Subtype.val '' C.supp :=
          ⟨⟨u, huX⟩, (C.mem_supp_iff _).mpr rfl, rfl⟩
        have hadj' : (G.induce Xᶜ).Adj ⟨u, huX⟩ ⟨v, hvX⟩ := hadj
        have hmk : (G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩ = C :=
          (ConnectedComponent.eq.mpr ⟨hadj'.toWalk⟩).symm
        have hvU : v ∈ Subtype.val '' C.supp :=
          ⟨⟨v, hvX⟩, (C.mem_supp_iff _).mpr hmk, rfl⟩
        obtain ⟨t, htu, htv⟩ := (hC C).2.2.2.2.1 (Or.inr huU) (Or.inr hvU) hadj
        exact ⟨some ⟨C, t⟩, htu, htv⟩
    · intro v
      by_cases hvX : v ∈ X
      · have hv_root : v ∈ Z none := hvX
        have to_none : ∀ a : {t : I | v ∈ Z t},
            (T.induce {t : I | v ∈ Z t}).Reachable ⟨none, hv_root⟩ a := by
          rintro ⟨_ | ⟨C, t⟩, hvt⟩
          · exact .refl _
          · have hv_rC : v ∈ Z (some ⟨C, rC C⟩) := by
              change v ∈ WC C (rC C)
              rw [(hC C).2.2.1]
              exact hvX
            have hadj0 : (T.induce {t : I | v ∈ Z t}).Adj
                ⟨none, hv_root⟩ ⟨some ⟨C, rC C⟩, hv_rC⟩ := rfl
            obtain ⟨p⟩ := (hC C).2.2.2.2.2.1 v (Or.inl hvX)
              ⟨rC C, hv_rC⟩ ⟨t, hvt⟩
            let φ : (TC C).induce {s | v ∈ WC C s} →g T.induce {s | v ∈ Z s} :=
              { toFun := fun ⟨s, hs⟩ ↦ ⟨some ⟨C, s⟩, hs⟩
                map_rel' := fun h ↦ ⟨rfl, h⟩ }
            exact hadj0.reachable.trans ⟨p.map φ⟩
        exact fun a b ↦ (to_none a).symm.trans (to_none b)
      · let C₀ := (G.induce Xᶜ).connectedComponentMk ⟨v, hvX⟩
        have hvU₀ : v ∈ Subtype.val '' C₀.supp :=
          ⟨⟨v, hvX⟩, (C₀.mem_supp_iff _).mpr rfl, rfl⟩
        rintro ⟨_ | ⟨C₁, t₁⟩, h₁⟩ ⟨_ | ⟨C₂, t₂⟩, h₂⟩
        · exact (hvX h₁).elim
        · exact (hvX h₁).elim
        · exact (hvX h₂).elim
        · have hC₁ : C₁ = C₀ := by
            rcases (hC C₁).2.1 t₁ h₁ with hvX' | ⟨⟨y, hyc⟩, hyC₁, rfl⟩
            · exact (hvX hvX').elim
            · exact ((C₁.mem_supp_iff _).mp hyC₁).symm
          have hC₂ : C₂ = C₀ := by
            rcases (hC C₂).2.1 t₂ h₂ with hvX' | ⟨⟨y, hyc⟩, hyC₂, rfl⟩
            · exact (hvX hvX').elim
            · exact ((C₂.mem_supp_iff _).mp hyC₂).symm
          subst hC₁ hC₂
          obtain ⟨p⟩ := (hC C₀).2.2.2.2.2.1 v (Or.inr hvU₀) ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
          let φ : (TC C₀).induce {s | v ∈ WC C₀ s} →g T.induce {s | v ∈ Z s} :=
            { toFun := fun ⟨s, hs⟩ ↦ ⟨some ⟨C₀, s⟩, hs⟩
              map_rel' := fun h ↦ ⟨rfl, h⟩ }
          exact ⟨p.map φ⟩
    · rintro (_ | ⟨C, t⟩) hcov
      · exact ⟨Set.toFinite _, hX_le⟩
      · exact (hC C).2.2.2.2.2.2 t hcov
  exact isBrambleAdmissible_of_finite hAdmI

end BellenbaumDiestelHelpers

/-! ### 3. Bellenbaum–Diestel Lemma and Main Seymour–Thomas Duality Theorems -/

section SeymourThomasMain

variable {V : Type*}

private lemma exists_isBrambleAdmissible_aux [Finite V] (G : SimpleGraph V) (k : ℕ)
    (hord : ∀ ℬ' : Set (Set V), IsBramble G ℬ' → brambleOrder ℬ' ≤ k) :
    ∀ (m : ℕ) (ℬ : Set (Set V)), IsBramble G ℬ →
      (Set.univ : Set (Set V)).ncard - ℬ.ncard = m →
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
        G.IsBrambleAdmissible T X ℬ k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro ℬ hℬ hm
    classical
    obtain ⟨X, hX_cov, hX_ord⟩ := hℬ.exists_isBrambleCover_ncard_eq
    have hX_le : X.ncard ≤ k := hX_ord.symm ▸ hord ℬ hℬ
    have hX_disj : ∀ C : (G.induce Xᶜ).ConnectedComponent,
        Disjoint X (Subtype.val '' C.supp) := fun C ↦
      Set.disjoint_left.mpr fun _ hxX ⟨⟨_, hyc⟩, _, rfl⟩ ↦ hyc hxX
    let Comp := (G.induce Xᶜ).ConnectedComponent
    have h_ih_comp : ∀ C : Comp, (∀ B ∈ ℬ, Touches G (Subtype.val '' C.supp) B) →
        ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (V_bag : Fin n → Set V),
          G.IsBrambleAdmissible T V_bag (insert (Subtype.val '' C.supp) ℬ) k := by
      intro C htouch
      let U : Set V := Subtype.val '' C.supp
      have hU_conn : (G.induce U).Connected := connected_induce_component_supp G Xᶜ C
      have hℬ' : IsBramble G (insert U ℬ) := by
        refine ⟨?_, ?_⟩
        · rintro B (rfl | hB)
          · exact hU_conn
          · exact hℬ.connected_of_mem hB
        · rintro B₁ (rfl | h₁) B₂ (rfl | h₂)
          · obtain ⟨x, hx⟩ := hU_conn.nonempty
            exact Touches.of_nonempty_inter ⟨x, hx, hx⟩
          · exact htouch B₂ h₂
          · exact (htouch B₁ h₁).symm
          · exact hℬ.touches h₁ h₂
      have hU_notMem : U ∉ ℬ := fun hUℬ ↦ by
        obtain ⟨x, hxX, hxU⟩ := hX_cov U hUℬ
        exact Set.disjoint_left.mp (hX_disj C) hxX hxU
      have hℬ_fin : ℬ.Finite := Set.toFinite ℬ
      have huniv_fin : (Set.univ : Set (Set V)).Finite := Set.toFinite _
      have hcard_ins : (insert U ℬ).ncard = ℬ.ncard + 1 :=
        Set.ncard_insert_of_notMem hU_notMem hℬ_fin
      have hcard_le : (insert U ℬ).ncard ≤ (Set.univ : Set (Set V)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) huniv_fin
      have hm' : (Set.univ : Set (Set V)).ncard - (insert U ℬ).ncard < m := by omega
      exact ih _ hm' (insert U ℬ) hℬ' rfl
    by_cases h_early : ∃ (C : Comp) (_ : ∀ B ∈ ℬ, Touches G (Subtype.val '' C.supp) B)
        (n : ℕ) (T : SimpleGraph (Fin n)) (V_bag : Fin n → Set V),
        G.IsBrambleAdmissible T V_bag (insert (Subtype.val '' C.supp) ℬ) k ∧
        (∀ t : Fin n, IsBrambleCover ℬ (V_bag t) →
          (V_bag t ∩ Subtype.val '' C.supp).Nonempty)
    · rcases h_early with ⟨C, _, n, T, V_bag, hAdm, hhit⟩
      refine ⟨n, T, V_bag, hAdm.1, fun t ht ↦ hAdm.2 t ?_⟩
      rintro B (rfl | hB)
      · exact hhit t ht
      · exact ht B hB
    · push Not at h_early
      have hcomp_data : ∀ C : Comp, ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (r : Fin n)
          (W : Fin n → Set V), IsCompDecomp G X (Subtype.val '' C.supp) ℬ k T r W := by
        intro C
        by_cases htouch : ∀ B ∈ ℬ, Touches G (Subtype.val '' C.supp) B
        · obtain ⟨n, T, V_bag, hAdm⟩ := h_ih_comp C htouch
          obtain ⟨t₀, ht₀_cov, ht₀_empty⟩ := h_early C htouch n T V_bag hAdm
          have ht₀_disj : Disjoint (V_bag t₀) (Subtype.val '' C.supp) :=
            Set.disjoint_iff_inter_eq_empty.mpr ht₀_empty
          exact ⟨n, T, t₀, _,
            isCompDecomp_touching hℬ hX_cov hX_ord hX_le hAdm ht₀_cov ht₀_disj⟩
        · push Not at htouch
          obtain ⟨B₀, hB₀, hnot⟩ := htouch
          exact ⟨2, pathGraph 2, 0, _,
            isCompDecomp_nonTouching hX_le hB₀ hnot⟩
      exact glue_isCompDecomp hX_le
        (fun C ↦ (hcomp_data C).choose)
        (fun C ↦ (hcomp_data C).choose_spec.choose)
        (fun C ↦ (hcomp_data C).choose_spec.choose_spec.choose)
        (fun C ↦ (hcomp_data C).choose_spec.choose_spec.choose_spec.choose)
        (fun C ↦ (hcomp_data C).choose_spec.choose_spec.choose_spec.choose_spec)

/-- **Bellenbaum–Diestel Bramble-Admissible Tree-Decomposition Lemma**: if every bramble in a
finite simple graph `G` has order at most `k`, then every bramble `ℬ` in `G` admits a finite
`ℬ`-admissible tree decomposition of bound `k`. -/
theorem IsBramble.exists_isBrambleAdmissible [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    {k : ℕ} (hord : ∀ ℬ' : Set (Set V), IsBramble G ℬ' → brambleOrder ℬ' ≤ k)
    (hℬ : IsBramble G ℬ) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
      G.IsBrambleAdmissible T X ℬ k :=
  exists_isBrambleAdmissible_aux G k hord _ ℬ hℬ rfl

/-- **Seymour–Thomas Treewidth Upper Bound**: if every bramble in a finite simple graph `G` has
order at most `k + 1`, then `G.HasTreewidthLe k`. -/
theorem hasTreewidthLe_of_forall_brambleOrder_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ ℬ : Set (Set V), IsBramble G ℬ → brambleOrder ℬ ≤ k + 1) :
    G.HasTreewidthLe k := by
  obtain ⟨n, T, X, hTD, hbags⟩ :=
    SimpleGraph.IsBramble.exists_isBrambleAdmissible h (isBramble_empty G)
  exact ⟨n, T, X, hTD, fun t ↦ hbags t (isBrambleCover_empty _)⟩

/-- **Seymour–Thomas Treewidth-Bramble Equivalence**: a finite simple graph `G` has treewidth at
most `k` if and only if every bramble in `G` has order at most `k + 1`. -/
theorem hasTreewidthLe_iff_forall_brambleOrder_le [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.HasTreewidthLe k ↔ ∀ ℬ : Set (Set V), IsBramble G ℬ → brambleOrder ℬ ≤ k + 1 := by
  refine ⟨fun htw ℬ hℬ ↦ ?_, hasTreewidthLe_of_forall_brambleOrder_le⟩
  have hle : G.treewidth ≤ k := treewidth_le_iff_hasTreewidthLe.mpr htw
  exact hℬ.brambleOrder_le_treewidth_add_one.trans (Nat.add_le_add_right hle 1)

/-- **Seymour–Thomas Treewidth Bound Equivalence**: `G.treewidth ≤ k` if and only if every
bramble in `G` has order at most `k + 1`. -/
theorem treewidth_le_iff_forall_brambleOrder_le [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.treewidth ≤ k ↔ ∀ ℬ : Set (Set V), IsBramble G ℬ → brambleOrder ℬ ≤ k + 1 :=
  treewidth_le_iff_hasTreewidthLe.trans hasTreewidthLe_iff_forall_brambleOrder_le

/-- **Seymour–Thomas Duality Theorem**: for every nonempty finite simple graph `G`,
`G.treewidth + 1 = brambleNumber G`. -/
theorem treewidth_add_one_eq_brambleNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.treewidth + 1 = brambleNumber G := by
  have hpos : 1 ≤ brambleNumber G := one_le_brambleNumber G
  have hle : G.treewidth ≤ brambleNumber G - 1 := by
    rw [treewidth_le_iff_forall_brambleOrder_le]
    intro ℬ hℬ
    have := hℬ.brambleOrder_le_brambleNumber
    omega
  have hge := brambleNumber_le_treewidth_add_one G
  omega

/-- **Seymour–Thomas Duality Theorem (Subtraction Form)**: for every finite simple graph `G`,
`G.treewidth = brambleNumber G - 1`. -/
theorem treewidth_eq_brambleNumber_sub_one [Finite V] (G : SimpleGraph V) :
    G.treewidth = brambleNumber G - 1 := by
  rcases isEmpty_or_nonempty V with h_empty | _
  · have htw0 : G.treewidth = 0 := treewidth_eq_zero_iff.mpr (Subsingleton.elim G ⊥)
    have hbn0 : brambleNumber G ≤ 0 := by simpa using brambleNumber_le_natCard G
    omega
  · have h := G.treewidth_add_one_eq_brambleNumber
    omega

/-- **Optimal Bramble Attainment**: every nonempty finite simple graph `G` admits a bramble of
order exactly `G.treewidth + 1`. -/
theorem exists_isBramble_brambleOrder_eq_treewidth_add_one [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ ℬ : Set (Set V), IsBramble G ℬ ∧ brambleOrder ℬ = G.treewidth + 1 := by
  obtain ⟨ℬ, hℬ, hord⟩ := exists_isBramble_brambleOrder_eq_brambleNumber G
  exact ⟨ℬ, hℬ, hord.trans G.treewidth_add_one_eq_brambleNumber.symm⟩

/-- **Lower-Bound Certificate Equivalence**: for every nonempty finite simple graph `G` and
`k : ℕ`, `k ≤ G.treewidth` if and only if `G` admits a bramble of order at least `k + 1`. -/
theorem le_treewidth_iff_exists_isBramble [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.treewidth ↔ ∃ ℬ : Set (Set V), IsBramble G ℬ ∧ k + 1 ≤ brambleOrder ℬ := by
  constructor
  · intro hk
    obtain ⟨ℬ, hℬ, hord⟩ := G.exists_isBramble_brambleOrder_eq_treewidth_add_one
    exact ⟨ℬ, hℬ, by omega⟩
  · rintro ⟨ℬ, hℬ, hord⟩
    have hle := hℬ.brambleOrder_le_treewidth_add_one
    omega

/-- **Bramble-Number Balanced Separator Theorem**: every finite simple graph `G` admits, for every
nonnegative vertex weight function `μ : V → ℝ`, a `1/2`-weighted balanced separator of cardinality
at most `brambleNumber G`. -/
theorem exists_isWeightedBalancedSeparator_le_brambleNumber [Finite V] (G : SimpleGraph V)
    {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) :
    ∃ S : Set V, IsWeightedBalancedSeparator G μ (brambleNumber G) S := by
  rcases isEmpty_or_nonempty V with h_empty | _
  · refine ⟨∅, by simp, fun C ↦ ?_⟩
    obtain ⟨⟨x, _⟩, _⟩ := C.nonempty_supp
    exact (IsEmpty.false x).elim
  · rw [← G.treewidth_add_one_eq_brambleNumber]
    exact exists_isWeightedBalancedSeparator_le_treewidth_add_one G hμ

end SeymourThomasMain

/-! ### 4. Classical Witnesses and Sharpness -/

section ClassicalWitnesses

universe u v

/-- Exact bramble number of the complete graph `completeGraph (Fin n)` for `n ≥ 1`. -/
theorem brambleNumber_completeGraph_fin {n : ℕ} (hn : 1 ≤ n) :
    brambleNumber (completeGraph (Fin n)) = n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← (completeGraph (Fin n)).treewidth_add_one_eq_brambleNumber, treewidth_completeGraph_fin]
  omega

/-- Exact bramble number of the complete bipartite graph `completeBipartiteGraph V W` whenever at
least one side is nonempty. -/
theorem brambleNumber_completeBipartiteGraph {V : Type u} {W : Type v}
    [Finite V] [Finite W] [Nonempty (V ⊕ W)] :
    brambleNumber (completeBipartiteGraph V W) = min (Nat.card V) (Nat.card W) + 1 := by
  rw [← (completeBipartiteGraph V W).treewidth_add_one_eq_brambleNumber,
    treewidth_completeBipartiteGraph]

/-- Exact bramble number of `completeBipartiteGraph (Fin m) (Fin n)` when `0 < m + n`. -/
theorem brambleNumber_completeBipartiteGraph_fin {m n : ℕ} (h : 0 < m + n) :
    brambleNumber (completeBipartiteGraph (Fin m) (Fin n)) = min m n + 1 := by
  have : Nonempty (Fin m ⊕ Fin n) := by
    by_cases hm : 0 < m
    · exact ⟨Sum.inl ⟨0, hm⟩⟩
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
  rw [brambleNumber_completeBipartiteGraph, Nat.card_fin, Nat.card_fin]

/-- Exact treewidth of the utility graph `K_{3, 3}`. -/
theorem treewidth_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).treewidth = 3 := by
  simp [treewidth_completeBipartiteGraph_fin]

/-- Exact bramble number of the utility graph `K_{3, 3}`. -/
theorem brambleNumber_completeBipartiteGraph_three_three :
    brambleNumber (completeBipartiteGraph (Fin 3) (Fin 3)) = 4 := by
  rw [brambleNumber_completeBipartiteGraph_fin (by omega)]
  decide

/-- Every nonempty finite acyclic graph with at least one edge has bramble number `2`. -/
theorem IsAcyclic.brambleNumber_eq_two {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (hne : G ≠ ⊥) : brambleNumber G = 2 := by
  rw [← G.treewidth_add_one_eq_brambleNumber, treewidth_eq_one_iff.mpr ⟨hacyc, hne⟩]

/-- Characterization of bramble number `1`: a nonempty finite simple graph has bramble number `1`
if and only if it is edgeless (`G = ⊥`). -/
theorem brambleNumber_eq_one_iff_eq_bot {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V} :
    brambleNumber G = 1 ↔ G = ⊥ := by
  rw [← G.treewidth_add_one_eq_brambleNumber, Nat.add_eq_right, treewidth_eq_zero_iff]

/-- Nontrivial admissibility separation witness on `cycleGraph 4`: `cycleGraph 4` admits a
`∅`-admissible tree decomposition of bound `3` (matching `tw(C_4) + 1 = 3`), whereas no
`∅`-admissible tree decomposition of bound `2` exists because `C_4` has a bramble of order `3`. -/
theorem exists_nontrivial_isBrambleAdmissible_and_not :
    (∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set (Fin 4)),
      (cycleGraph 4).IsBrambleAdmissible T X ∅ 3) ∧
    ¬ ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set (Fin 4)),
      (cycleGraph 4).IsBrambleAdmissible T X ∅ 2 := by
  constructor
  · obtain ⟨n, T, X, hTD, hbags⟩ :=
      hasTreewidthLe_iff.mp (treewidth_le_iff_hasTreewidthLe.mp (by rw [treewidth_cycleGraph_four]))
    exact ⟨n, T, X, hTD, fun t _ ↦ hbags t⟩
  · rintro ⟨n, T, X, hTD, hbags⟩
    have htw : (cycleGraph 4).HasTreewidthLe 1 :=
      ⟨n, T, X, hTD, fun t ↦ hbags t (isBrambleCover_empty _)⟩
    have hle := treewidth_le_iff_hasTreewidthLe.mpr htw
    rw [treewidth_cycleGraph_four] at hle
    omega

end ClassicalWitnesses

end SimpleGraph

