/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.SignedLift
public import PaperLib.Combinatorics.StructuralDecomposition.SignedBlock

import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps

/-!
# Dual Fano Minors from `oddK4` Configurations and Contractible-Edge Reductions

This module proves the three core signed-coextension minor reductions for Case B of Gerards's proof
of Tutte's excluded-minor theorem for graphic matroids:

1. `Matroid.OddK4Config.hasIsoMinor_fanoMatroid_dual`: every `OddK4Config G sig` produces a minor
   of `signedCoext G sig` isomorphic to `fanoMatroid✶`, proved directly via binary cycle spaces.
2. `Matroid.exists_fanoDual_of_four_verts`: every non-graphic signed coextension of a `3`-connected
   simple graph on `4` vertices (`K₄`) contains a minor isomorphic to `fanoMatroid✶`.
3. `Matroid.exists_fanoDual_or_oddCyclePair_of_five_le_verts`: every minor-minimal non-graphic
   signed coextension of a `3`-connected simple graph on at least `5` vertices either contains a
   minor isomorphic to `fanoMatroid✶` or admits a switching with an `OddCyclePair`.
-/

@[expose] public section

open Set Function Submodule
open scoped Graph Matroid symmDiff

namespace Matroid

/-! ### 1. Dual Fano Minor from an `OddK4Config` -/

section OddK4MinorFano

variable {α β : Type*}

private lemma walk_cons_of_ne {H : Graph α β} {x y : α} (p : H.Walk x y) (hxy : x ≠ y) :
    ∃ (z : α) (e : β) (he : H.IsLink e x z) (q : H.Walk z y), p = .cons e he q := by
  cases p with
  | nil => exact (hxy rfl).elim
  | cons e he q => exact ⟨_, e, he, q, rfl⟩

private lemma walk_mem_vertexSet' {H : Graph α β} {x y w : α} (p : H.Walk x y)
    (hx : x ∈ V(H)) (hw : w ∈ p.support) : w ∈ V(H) := by
  induction p with
  | nil => rw [Graph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hx
  | cons _ he _ ih =>
    simp only [Graph.Walk.support_cons, List.mem_cons] at hw
    exact hw.elim (fun h ↦ h ▸ he.left_mem) (ih he.right_mem)

private lemma walk_mem_edgeSet' {H : Graph α β} {x y : α} {e : β} (p : H.Walk x y)
    (he : e ∈ p.edges) : e ∈ E(H) := by
  induction p with
  | nil => simp at he
  | cons _ hf _ ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons] at he
    exact he.elim (fun h ↦ h ▸ hf.edge_mem) ih

private lemma walk_edge_endpoints_mem_support {H : Graph α β} {x y : α} {e : β}
    (p : H.Walk x y) (he : e ∈ p.edges) :
    ∃ a b, H.IsLink e a b ∧ a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons a b c f hf q ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | heq
    · exact ⟨a, b, hf, by simp, by simp [q.start_mem_support]⟩
    · obtain ⟨u, v, huv, hu, hv⟩ := ih heq
      exact ⟨u, v, huv, by simp [hu], by simp [hv]⟩

private lemma walk_support_subset_vertexSet {H : Graph α β} {x y w : α} (p : H.Walk x y)
    {z : α} (hz : z ∈ p.support) (hzV : z ∈ V(H)) (hw : w ∈ p.support) : w ∈ V(H) := by
  cases p with
  | nil =>
    rw [Graph.Walk.support_nil, List.mem_singleton] at hz hw
    exact (hw.trans hz.symm) ▸ hzV
  | cons _ he q =>
    exact walk_mem_vertexSet' (.cons _ he q) he.left_mem hw

private lemma sum_graphIncVec_mem_set {G : Graph α β} {S : Finset α}
    {e : β} {a b : α} (hab : G.IsLink e a b) :
    ∑ x ∈ S, graphIncVec G e x =
      (by classical exact (if a ∈ S then (1 : ZMod 2) else 0) + (if b ∈ S then 1 else 0)) := by
  classical
  simp_rw [graphIncVec_of_isLink hab]
  rw [Finset.sum_add_distrib]
  have hpt : ∀ c : α,
      ∑ x ∈ S, (@ite _ (x = c) (Classical.propDecidable _) (1 : ZMod 2) 0) =
        if c ∈ S then 1 else 0 := fun c ↦ by
    have h1 : ∀ x ∈ S,
        (@ite _ (x = c) (Classical.propDecidable _) (1 : ZMod 2) 0) =
          if x = c then 1 else 0 := fun x _ ↦ by
      by_cases h : x = c <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  rw [hpt a, hpt b]

private lemma sum_ite_eq_mul_graphIncVec {G : Graph α β} [DecidableEq β]
    [Fintype G.cycleMatroid.E] {e₀ : β} (he₀ : e₀ ∈ E(G)) (val : ZMod 2) (x : α) :
    ∑ e : G.cycleMatroid.E, (if e.val = e₀ then val else 0) * graphIncVec G e.val x =
      val * graphIncVec G e₀ x := by
  have he₀M : e₀ ∈ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact he₀
  rw [Finset.sum_eq_single ⟨e₀, he₀M⟩]
  · simp
  · intro e _ hne
    have hne' : e.val ≠ e₀ := fun h ↦ hne (Subtype.ext h)
    simp [hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma fanoVec_row_eval (c : Fin 3 → ZMod 2) :
    (∑ j : Fin 3, c j * fanoVec 0 j = c 0) ∧
    (∑ j : Fin 3, c j * fanoVec 1 j = c 1) ∧
    (∑ j : Fin 3, c j * fanoVec 2 j = c 2) ∧
    (∑ j : Fin 3, c j * fanoVec 3 j = c 0 + c 1) ∧
    (∑ j : Fin 3, c j * fanoVec 4 j = c 1 + c 2) ∧
    (∑ j : Fin 3, c j * fanoVec 5 j = c 0 + c 2) ∧
    (∑ j : Fin 3, c j * fanoVec 6 j = c 0 + c 1 + c 2) := by
  revert c; decide

private lemma mem_fanoMatroid_dual_ground (i : Fin 7) : i ∈ fanoMatroid✶.E := by
  rw [dual_ground, fanoMatroid_ground]; trivial

private lemma delete_binaryCycleSpace_cast {M : Matroid α} [M.Finite] (hbin : M.IsBinary)
    (D : Set α) {z : (M ＼ D).E → ZMod 2} [DecidablePred (· ∈ (M ＼ D).E)] :
    z ∈ (M ＼ D).binaryCycleSpace ↔
      (fun e : M.E ↦ if h : e.val ∈ (M ＼ D).E then z ⟨e.val, h⟩ else 0) ∈
        M.binaryCycleSpace := by
  rw [mem_delete_binaryCycleSpace_iff hbin D]
  refine iff_of_eq (congrArg (· ∈ M.binaryCycleSpace) (funext fun e ↦ ?_))
  by_cases h : e.val ∈ (M ＼ D).E <;> simp only [h, ↓reduceDIte]

private lemma mem_delete_signedCoext_binaryCycleSpace_iff (G : Graph α β) [Finite E(G)]
    (sig : Set β) (D : Set (Option β)) {u : ((signedCoext G sig) ＼ D).E → ZMod 2}
    [DecidablePred (· ∈ ((signedCoext G sig) ＼ D).E)] :
    u ∈ ((signedCoext G sig) ＼ D).binaryCycleSpace ↔
      (fun e : signedCoextGround G ↦
        if h : e.val ∈ ((signedCoext G sig) ＼ D).E then u ⟨e.val, h⟩ else 0) ∈
        signedCoextSpace G sig := by
  rw [delete_binaryCycleSpace_cast (signedCoext_isBinary G sig) D, signedCoext_binaryCycleSpace]
  rfl

/-- Every `OddK4Config G sig` produces a minor of `signedCoext G sig` isomorphic to
`fanoMatroid✶`. -/
theorem OddK4Config.hasIsoMinor_fanoMatroid_dual {α β : Type*} {G : Graph α β}
    [Finite E(G)] {sig : Set β} (cfg : OddK4Config G sig) :
    ∃ N, N ≤m signedCoext G sig ∧ N.IsIso fanoMatroid✶ := by
  classical
  have hq_ne : cfg.q₁ ≠ cfg.q₂ := fun h ↦ cfg.hdisj cfg.hq₁ (h ▸ cfg.hq₂)
  obtain ⟨q₁', eQ, heQ, Q', hQeq⟩ := walk_cons_of_ne cfg.Q hq_ne
  have hQ_path : (Graph.Walk.cons eQ heQ Q').IsPath := hQeq ▸ cfg.hQ
  have hq₁_not_Q' : cfg.q₁ ∉ Q'.support :=
    ((Graph.Walk.isPath_cons eQ heQ Q').mp hQ_path).2
  have hQ'_disj_P₁ : ∀ w ∈ Q'.support, w ∉ cfg.P₁.support := fun w hw ↦
    cfg.hQ_int₁ w (by rw [hQeq, Graph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw)
      (fun h ↦ hq₁_not_Q' (h ▸ hw))
  have hq₁'_not_P₁ : q₁' ∉ cfg.P₁.support := hQ'_disj_P₁ q₁' Q'.start_mem_support
  have hq₁_not_P₂ : cfg.q₁ ∉ cfg.P₂.support := cfg.hdisj cfg.hq₁
  have hq₁V : cfg.q₁ ∈ V(G.deleteVerts {cfg.u, cfg.v}) := heQ.left_mem
  have hq₂V : cfg.q₂ ∈ V(G.deleteVerts {cfg.u, cfg.v}) :=
    walk_mem_vertexSet' Q' heQ.right_mem Q'.end_mem_support
  have hne_uv : ∀ w ∈ V(G.deleteVerts {cfg.u, cfg.v}), w ≠ cfg.u ∧ w ≠ cfg.v := by
    intro w hw; rw [Graph.vertexSet_deleteVerts] at hw
    simpa [mem_insert_iff, mem_singleton_iff, not_or] using hw.2
  have hP₁V : ∀ w ∈ cfg.P₁.support, w ≠ cfg.u ∧ w ≠ cfg.v := fun w hw ↦
    hne_uv w (walk_support_subset_vertexSet cfg.P₁ cfg.hq₁ hq₁V hw)
  have hP₂V : ∀ w ∈ cfg.P₂.support, w ≠ cfg.u ∧ w ≠ cfg.v := fun w hw ↦
    hne_uv w (walk_support_subset_vertexSet cfg.P₂ cfg.hq₂ hq₂V hw)
  have hQ'V : ∀ w ∈ Q'.support, w ≠ cfg.u ∧ w ≠ cfg.v := fun w hw ↦
    hne_uv w (walk_mem_vertexSet' Q' heQ.right_mem hw)
  have ha₁_uv := hP₁V cfg.a₁ cfg.P₁.start_mem_support
  have hb₁_uv := hP₁V cfg.b₁ cfg.P₁.end_mem_support
  have ha₂_uv := hP₂V cfg.a₂ cfg.P₂.start_mem_support
  have hb₂_uv := hP₂V cfg.b₂ cfg.P₂.end_mem_support
  have hq₁_uv := hP₁V cfg.q₁ cfg.hq₁
  have hq₁'_uv := hQ'V q₁' Q'.start_mem_support
  have heQ_G : G.IsLink eQ cfg.q₁ q₁' := ((G.deleteVerts_isLink _).mp heQ).1
  have heQ_even : eQ ∉ sig :=
    cfg.hQ_even eQ (by rw [hQeq, Graph.Walk.edges_cons]; exact List.mem_cons_self)
  have hQ'_even : ∀ e ∈ Q'.edges, e ∉ sig := fun e he ↦
    cfg.hQ_even e (by rw [hQeq, Graph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he)
  -- Pairwise distinctness of the 6 edges of `E₆`.
  let e₆ : Fin 6 → β
    | 0 => cfg.ev1 | 1 => cfg.eu1 | 2 => cfg.euv
    | 3 => eQ | 4 => cfg.eu2 | 5 => cfg.ev2
  have hnot_inc_eq : ∀ {e f : β} {a b c d : α}, G.IsLink e a b → G.IsLink f c d →
      a ≠ c → a ≠ d → e ≠ f := fun he hf hac had hEq ↦ by
    subst hEq
    rcases he.eq_and_eq_or_eq_and_eq hf with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hac rfl
    · exact had rfl
  have he₆_lt : ∀ i j : Fin 6, i < j → e₆ i ≠ e₆ j := fun i j hlt ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hlt <;> dsimp [e₆]
    all_goals first
      | omega
      | exact fun h ↦ cfg.heu1Even (h ▸ cfg.hev1Odd)
      | exact fun h ↦ cfg.heuvEven (h ▸ cfg.hev1Odd)
      | exact fun h ↦ heQ_even (h ▸ cfg.hev1Odd)
      | exact fun h ↦ cfg.hev2Even (h ▸ cfg.hev1Odd)
      | exact fun h ↦ cfg.heu1Even (h.symm ▸ cfg.heu2Odd)
      | exact fun h ↦ cfg.heuvEven (h.symm ▸ cfg.heu2Odd)
      | exact fun h ↦ heQ_even (h.symm ▸ cfg.heu2Odd)
      | exact fun h ↦ cfg.hev2Even (h ▸ cfg.heu2Odd)
      | exact (hnot_inc_eq cfg.heu2 cfg.hev1 cfg.huv_ne hb₁_uv.1.symm).symm
      | exact hnot_inc_eq cfg.heu1.symm cfg.heuv ha₁_uv.1 ha₁_uv.2
      | exact hnot_inc_eq cfg.heu1 heQ_G hq₁_uv.1.symm hq₁'_uv.1.symm
      | exact hnot_inc_eq cfg.heu1 cfg.hev2 cfg.huv_ne ha₂_uv.1.symm
      | exact hnot_inc_eq cfg.heuv heQ_G hq₁_uv.1.symm hq₁'_uv.1.symm
      | exact hnot_inc_eq cfg.heuv cfg.hev2 cfg.huv_ne ha₂_uv.1.symm
      | exact (hnot_inc_eq cfg.hev2 heQ_G hq₁_uv.2.symm hq₁'_uv.2.symm).symm
  have he₆_inj : Injective e₆ := fun i j hij ↦
    (lt_trichotomy i j).elim (fun h ↦ (he₆_lt i j h hij).elim)
      (fun h ↦ h.elim id fun h ↦ (he₆_lt j i h hij.symm).elim)
  let E₆ : Set β := Set.range e₆
  let C : Set β := {e | e ∈ cfg.P₁.edges ∨ e ∈ cfg.P₂.edges ∨ e ∈ Q'.edges}
  let D : Set β := E(G) \ (E₆ ∪ C)
  have hE₆_sub : E₆ ⊆ E(G) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [cfg.hev1.edge_mem, cfg.heu1.edge_mem, cfg.heuv.edge_mem,
      heQ_G.edge_mem, cfg.heu2.edge_mem, cfg.hev2.edge_mem]
  have hC_sub_G' : C ⊆ E(G.deleteVerts {cfg.u, cfg.v}) := by
    rintro e (he | he | he)
    exacts [walk_mem_edgeSet' cfg.P₁ he, walk_mem_edgeSet' cfg.P₂ he, walk_mem_edgeSet' Q' he]
  have hC_even : ∀ e ∈ C, e ∉ sig := by
    rintro e (he | he | he)
    exacts [cfg.hP₁_even e he, cfg.hP₂_even e he, hQ'_even e he]
  have hdisj_E₆C : Disjoint E₆ C := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ heC
    have hnot_uv : ∀ {x y : α}, G.IsLink (e₆ i) x y →
        (x = cfg.u ∨ x = cfg.v) → False := fun hxy hxv ↦ by
      have hG' := hC_sub_G' heC
      rw [Graph.edgeSet_deleteVerts] at hG'
      obtain ⟨a, b, hab, ha, hb⟩ := hG'
      rcases hxy.eq_and_eq_or_eq_and_eq hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ha (by simpa [mem_insert_iff, mem_singleton_iff] using hxv)
      · exact hb (by simpa [mem_insert_iff, mem_singleton_iff] using hxv)
    fin_cases i
    · exact hnot_uv cfg.hev1 (Or.inr rfl)
    · exact hnot_uv cfg.heu1 (Or.inl rfl)
    · exact hnot_uv cfg.heuv (Or.inl rfl)
    · rcases heC with heP₁ | heP₂ | heQ'
      · obtain ⟨a, b, hab, ha, hb⟩ := walk_edge_endpoints_mem_support cfg.P₁ heP₁
        rcases heQ.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq₁'_not_P₁ hb
        · exact hq₁'_not_P₁ ha
      · obtain ⟨a, b, hab, ha, hb⟩ := walk_edge_endpoints_mem_support cfg.P₂ heP₂
        rcases heQ.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq₁_not_P₂ ha
        · exact hq₁_not_P₂ hb
      · obtain ⟨a, b, hab, ha, hb⟩ := walk_edge_endpoints_mem_support Q' heQ'
        rcases heQ.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq₁_not_Q' ha
        · exact hq₁_not_Q' hb
    · exact hnot_uv cfg.heu2 (Or.inl rfl)
    · exact hnot_uv cfg.hev2 (Or.inr rfl)
  -- Define the minor `N` and establish its ground set and isomorphism to `fanoMatroid✶`.
  let N : Matroid (Option β) := ((signedCoext G sig) ＼ (some '' D)) ／ (some '' C)
  have hN_minor : N ≤m signedCoext G sig :=
    Matroid.IsMinor.trans
      (⟨some '' C, ∅, by simp [N]⟩ : N ≤m (signedCoext G sig) ＼ (some '' D))
      ⟨∅, some '' D, by simp⟩
  have hN_bin : N.IsBinary := ((signedCoext_isBinary G sig).delete _).contract _
  have hN_fin : N.Finite := ⟨(signedCoext G sig).ground_finite.subset hN_minor.subset⟩
  have hN_ground : N.E = insert none (some '' E₆) := by
    rw [contract_ground, delete_ground, signedCoext_ground, signedCoextGround_def]
    ext x; simp only [mem_sdiff, mem_insert_iff, mem_image]
    constructor
    · rintro ⟨⟨rfl | ⟨e, heG, rfl⟩, hnotD⟩, hnotC⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨e, ?_, rfl⟩
        by_contra heE₆
        apply hnotD
        exact ⟨e, ⟨heG, fun h ↦ h.elim heE₆ fun heC ↦ hnotC ⟨e, heC, rfl⟩⟩, rfl⟩
    · rintro (rfl | ⟨e, heE₆, rfl⟩)
      · exact ⟨⟨Or.inl rfl, by simp⟩, by simp⟩
      · refine ⟨⟨Or.inr ⟨e, hE₆_sub heE₆, rfl⟩, ?_⟩, ?_⟩
        · rintro ⟨f, hfD, hfe⟩
          exact hfD.2 (Or.inl (Option.some.inj hfe ▸ heE₆))
        · rintro ⟨f, hfC, hfe⟩
          exact disjoint_left.mp hdisj_E₆C heE₆ (Option.some.inj hfe ▸ hfC)
  let eFun : Fin 7 → Option β := Fin.lastCases none (fun i ↦ some (e₆ i))
  have heFun_cast : ∀ i : Fin 6, eFun i.castSucc = some (e₆ i) := fun i ↦ by simp [eFun]
  have heFun_last : eFun (Fin.last 6) = none := Fin.lastCases_last
  have heFun_mem : ∀ i : Fin 7, eFun i ∈ N.E := fun i ↦ by
    rw [hN_ground]
    refine Fin.lastCases (by rw [heFun_last]; exact Or.inl rfl) (fun j ↦ ?_) i
    rw [heFun_cast]; exact Or.inr ⟨e₆ j, ⟨j, rfl⟩, rfl⟩
  have heFun_inj : Injective eFun := fun i j hij ↦ by
    refine Fin.lastCases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i hij
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j hij
      rw [heFun_last, heFun_cast] at hij; exact (Option.some_ne_none _ hij.symm).elim
    · refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j hij
      · rw [heFun_cast, heFun_last] at hij; exact (Option.some_ne_none _ hij).elim
      · rw [heFun_cast, heFun_cast] at hij
        exact congrArg Fin.castSucc (he₆_inj (Option.some.inj hij))
  have heFun_surj : ∀ y : N.E, ∃ i : Fin 7, eFun i = y.val := fun ⟨x, hx⟩ ↦ by
    rw [hN_ground] at hx
    rcases hx with rfl | ⟨_, ⟨i, rfl⟩, rfl⟩
    · exact ⟨Fin.last 6, heFun_last⟩
    · exact ⟨i.castSucc, heFun_cast i⟩
  let eEquiv : fanoMatroid✶.E ≃ N.E :=
    Equiv.ofBijective (fun i : fanoMatroid✶.E ↦ ⟨eFun i.val, heFun_mem i.val⟩)
      ⟨fun i j h ↦ Subtype.ext (heFun_inj (congrArg Subtype.val h)), fun y ↦
        let ⟨i, hi⟩ := heFun_surj y
        ⟨⟨i, mem_fanoMatroid_dual_ground i⟩, Subtype.ext hi⟩⟩
  have hFanoFin : fanoMatroid✶.Finite := ⟨Set.toFinite _⟩
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  -- Lift the 5 path pieces to `G` for the `(→)` cycle construction.
  let hle : G.deleteVerts {cfg.u, cfg.v} ≤ G := Graph.deleteVerts_le
  let p1a : G.Walk cfg.a₁ cfg.q₁ := (cfg.P₁.takeUntil cfg.q₁ cfg.hq₁).mapLe hle
  let p1b : G.Walk cfg.q₁ cfg.b₁ := (cfg.P₁.dropUntil cfg.q₁ cfg.hq₁).mapLe hle
  let p2a : G.Walk cfg.a₂ cfg.q₂ := (cfg.P₂.takeUntil cfg.q₂ cfg.hq₂).mapLe hle
  let p2b : G.Walk cfg.q₂ cfg.b₂ := (cfg.P₂.dropUntil cfg.q₂ cfg.hq₂).mapLe hle
  let q' : G.Walk q₁' cfg.q₂ := Q'.mapLe hle
  have hp1a_C : ∀ e ∈ p1a.edges, e ∈ C := fun e he ↦ Or.inl <|
    cfg.P₁.edges_takeUntil_subset_edges cfg.hq₁ (by simpa [p1a] using he)
  have hp1b_C : ∀ e ∈ p1b.edges, e ∈ C := fun e he ↦ Or.inl <|
    cfg.P₁.edges_dropUntil_subset_edges cfg.hq₁ (by simpa [p1b] using he)
  have hp2a_C : ∀ e ∈ p2a.edges, e ∈ C := fun e he ↦ Or.inr <| Or.inl <|
    cfg.P₂.edges_takeUntil_subset_edges cfg.hq₂ (by simpa [p2a] using he)
  have hp2b_C : ∀ e ∈ p2b.edges, e ∈ C := fun e he ↦ Or.inr <| Or.inl <|
    cfg.P₂.edges_dropUntil_subset_edges cfg.hq₂ (by simpa [p2b] using he)
  have hq'_C : ∀ e ∈ q'.edges, e ∈ C := fun e he ↦
    Or.inr <| Or.inr <| by simpa [q'] using he
  have hwalk_zero_notC : ∀ {s t : α} (p : G.Walk s t), (∀ e ∈ p.edges, e ∈ C) →
      ∀ e : β, e ∉ C → walkVec p e = 0 := fun p hpC e heC ↦
    walkVec_eq_zero_of_notMem p fun h ↦ heC (hpC e h)
  -- Helper: simplify `∑ e, if e ∈ sig then w e else 0` when `w` vanishes on `D`.
  have he₆_M : ∀ i : Fin 6, e₆ i ∈ G.cycleMatroid.E := fun i ↦ by
    rw [Graph.cycleMatroid_ground]; exact hE₆_sub ⟨i, rfl⟩
  have hsig_sum : ∀ (w : G.cycleMatroid.E → ZMod 2),
      (∀ e : G.cycleMatroid.E, e.val ∈ D → w e = 0) →
      (∑ e : G.cycleMatroid.E, if e.val ∈ sig then w e else 0) =
        w ⟨e₆ 0, he₆_M 0⟩ + w ⟨e₆ 4, he₆_M 4⟩ := by
    intro w hwD
    have hne_pair :
        (⟨e₆ 0, he₆_M 0⟩ : G.cycleMatroid.E) ≠ ⟨e₆ 4, he₆_M 4⟩ := fun h ↦
      absurd (he₆_inj (a₁ := 0) (a₂ := 4) (congrArg Subtype.val h)) (by decide)
    have hsub_u : ({⟨e₆ 0, he₆_M 0⟩, ⟨e₆ 4, he₆_M 4⟩} :
        Finset G.cycleMatroid.E) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub_u]
    · rw [Finset.sum_pair hne_pair]
      simp [e₆, cfg.hev1Odd, cfg.heu2Odd]
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.ext_iff] at hnot
      split_ifs with hsig
      · have he_notC : e.val ∉ C := fun hc ↦ hC_even e.val hc hsig
        have he_notE₆ : e.val ∉ E₆ := by
          rintro ⟨i, hi⟩
          fin_cases i <;> dsimp [e₆] at hi
          exacts [hnot.1 hi.symm, cfg.heu1Even (hi ▸ hsig), cfg.heuvEven (hi ▸ hsig),
            heQ_even (hi ▸ hsig), hnot.2 hi.symm, cfg.hev2Even (hi ▸ hsig)]
        exact hwD e ⟨by rw [← Graph.cycleMatroid_ground]; exact e.property,
          fun h ↦ h.elim he_notE₆ he_notC⟩
      · rfl
  -- Prove isomorphism `fanoMatroid✶ ≃ N` via binary cycle spaces.
  refine ⟨N, hN_minor, ⟨(isoOfBinaryCycleSpaceEquiv isBinary_fanoMatroid.dual hN_bin eEquiv
    fun y ↦ ?_).symm⟩⟩
  rw [mem_fanoMatroid_dual_binaryCycleSpace_iff,
    mem_contract_binaryCycleSpace_iff ((signedCoext_isBinary G sig).delete (some '' D))
      (some '' C)]
  have hdel_mem : ∀ u : ((signedCoext G sig) ＼ (some '' D)).E → ZMod 2,
      u ∈ ((signedCoext G sig) ＼ (some '' D)).binaryCycleSpace ↔
        (fun e : signedCoextGround G ↦
          if h : e.val ∈ ((signedCoext G sig) ＼ (some '' D)).E then u ⟨e.val, h⟩ else 0) ∈
          signedCoextSpace G sig := fun u ↦
    mem_delete_signedCoext_binaryCycleSpace_iff G sig (some '' D)
  have hy_apply : ∀ i : Fin 7,
      y (eEquiv.symm ⟨eFun i, heFun_mem i⟩) =
        y ⟨i, mem_fanoMatroid_dual_ground i⟩ := fun i ↦ by
    have hEq : eEquiv ⟨i, mem_fanoMatroid_dual_ground i⟩ = ⟨eFun i, heFun_mem i⟩ := rfl
    rw [← hEq, Equiv.symm_apply_apply]
  constructor
  · -- `(→)` Construct the explicit lift `w` in `G.cycleMatroid.binaryCycleSpace`.
    rintro ⟨c, hc⟩
    obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩ := fanoVec_row_eval c
    have hy0 : y ⟨0, mem_fanoMatroid_dual_ground 0⟩ = c 0 := (hc _).trans hf0
    have hy1 : y ⟨1, mem_fanoMatroid_dual_ground 1⟩ = c 1 := (hc _).trans hf1
    have hy2 : y ⟨2, mem_fanoMatroid_dual_ground 2⟩ = c 2 := (hc _).trans hf2
    have hy3 : y ⟨3, mem_fanoMatroid_dual_ground 3⟩ = c 0 + c 1 := (hc _).trans hf3
    have hy4 : y ⟨4, mem_fanoMatroid_dual_ground 4⟩ = c 1 + c 2 := (hc _).trans hf4
    have hy5 : y ⟨5, mem_fanoMatroid_dual_ground 5⟩ = c 0 + c 2 := (hc _).trans hf5
    have hy6 : y ⟨6, mem_fanoMatroid_dual_ground 6⟩ = c 0 + c 1 + c 2 := (hc _).trans hf6
    let val : Fin 6 → ZMod 2
      | 0 => c 0 | 1 => c 1 | 2 => c 2
      | 3 => c 0 + c 1 | 4 => c 1 + c 2 | 5 => c 0 + c 2
    let w : G.cycleMatroid.E → ZMod 2 := fun e ↦
      (∑ i : Fin 6, if e.val = e₆ i then val i else 0) +
      c 1 * walkVec p1a e.val + c 0 * walkVec p1b e.val +
      (c 0 + c 2) * walkVec p2a e.val + (c 1 + c 2) * walkVec p2b e.val +
      (c 0 + c 1) * walkVec q' e.val
    have hw_cycle : w ∈ G.cycleMatroid.binaryCycleSpace := by
      rw [mem_cycleMatroid_binaryCycleSpace_iff G]
      intro x
      simp only [w, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have h6 : ∑ i : Fin 6, ∑ e : G.cycleMatroid.E,
          (if e.val = e₆ i then val i else 0) * graphIncVec G e.val x =
          ∑ i : Fin 6, val i * graphIncVec G (e₆ i) x :=
        Finset.sum_congr rfl fun i _ ↦
          sum_ite_eq_mul_graphIncVec (hE₆_sub ⟨i, rfl⟩) (val i) x
      rw [h6, Fin.sum_univ_six]
      dsimp only [e₆, val]
      rw [graphIncVec_of_isLink cfg.hev1 x, graphIncVec_of_isLink cfg.heu1 x,
        graphIncVec_of_isLink cfg.heuv x, graphIncVec_of_isLink heQ_G x,
        graphIncVec_of_isLink cfg.heu2 x, graphIncVec_of_isLink cfg.hev2 x,
        sum_walkVec_mul_graphIncVec p1a x, sum_walkVec_mul_graphIncVec p1b x,
        sum_walkVec_mul_graphIncVec p2a x, sum_walkVec_mul_graphIncVec p2b x,
        sum_walkVec_mul_graphIncVec q' x]
      have h2 : (2 : ZMod 2) = 0 := rfl
      ring_nf; simp [h2]
    have hw_D : ∀ e : G.cycleMatroid.E, e.val ∈ D → w e = 0 := fun e heD ↦ by
      have hnotE₆ : e.val ∉ E₆ := fun h ↦ heD.2 (Or.inl h)
      have hnotC : e.val ∉ C := fun h ↦ heD.2 (Or.inr h)
      have hsum0 : ∑ i : Fin 6, (if e.val = e₆ i then val i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          ite_eq_right_iff.mpr fun h ↦ (hnotE₆ ⟨i, h.symm⟩).elim
      simp only [w, hsum0, hwalk_zero_notC p1a hp1a_C e.val hnotC,
        hwalk_zero_notC p1b hp1b_C e.val hnotC, hwalk_zero_notC p2a hp2a_C e.val hnotC,
        hwalk_zero_notC p2b hp2b_C e.val hnotC, hwalk_zero_notC q' hq'_C e.val hnotC,
        mul_zero, add_zero]
    have hw_E₆ : ∀ i : Fin 6,
        w ⟨e₆ i, he₆_M i⟩ =
          y ⟨i.castSucc, mem_fanoMatroid_dual_ground i.castSucc⟩ := fun i ↦ by
      have hnotC : e₆ i ∉ C := disjoint_left.mp hdisj_E₆C ⟨i, rfl⟩
      have hsum : ∑ j : Fin 6, (if e₆ i = e₆ j then val j else 0) = val i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; exact ite_eq_right_iff.mpr fun h ↦ (hji (he₆_inj h).symm).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hval_y : val i = y ⟨i.castSucc, mem_fanoMatroid_dual_ground i.castSucc⟩ := by
        fin_cases i
        exacts [hy0.symm, hy1.symm, hy2.symm, hy3.symm, hy4.symm, hy5.symm]
      simp only [w, hsum, hwalk_zero_notC p1a hp1a_C _ hnotC,
        hwalk_zero_notC p1b hp1b_C _ hnotC, hwalk_zero_notC p2a hp2a_C _ hnotC,
        hwalk_zero_notC p2b hp2b_C _ hnotC, hwalk_zero_notC q' hq'_C _ hnotC,
        mul_zero, add_zero, hval_y]
    let u : ((signedCoext G sig) ＼ (some '' D)).E → ZMod 2 := fun x ↦
      match x.val, x.property with
      | none, _ => y ⟨6, mem_fanoMatroid_dual_ground 6⟩
      | some e, hx => w ⟨e, by
          rw [delete_ground, signedCoext_ground, signedCoextGround_def] at hx
          rw [Graph.cycleMatroid_ground]
          simpa using hx.1⟩
    refine ⟨u, (hdel_mem u).mpr ?_, fun x ↦ ?_⟩
    · rw [mem_signedCoextSpace_iff G sig]
      have hcoe : (fun e : G.cycleMatroid.E ↦
          if h : (some e.val : Option β) ∈ ((signedCoext G sig) ＼ (some '' D)).E then
            u ⟨some e.val, h⟩ else 0) = w := by
        ext e
        by_cases h : (some e.val : Option β) ∈ ((signedCoext G sig) ＼ (some '' D)).E
        · simp only [h, ↓reduceDIte, u]
        · simp only [h, ↓reduceDIte]
          rw [delete_ground, signedCoext_ground, signedCoextGround_def] at h
          have heE : (some e.val : Option β) ∈ insert none (some '' E(G)) :=
            Or.inr ⟨e.val, by rw [← Graph.cycleMatroid_ground]; exact e.property, rfl⟩
          have heD : e.val ∈ D := by
            by_contra hnD
            exact h ⟨heE, fun ⟨f, hfD, hfe⟩ ↦ hnD (Option.some.inj hfe ▸ hfD)⟩
          exact (hw_D e heD).symm
      refine ⟨hcoe.symm ▸ hw_cycle, ?_⟩
      have hnone_del : (none : Option β) ∈ ((signedCoext G sig) ＼ (some '' D)).E := by
        rw [delete_ground, signedCoext_ground, signedCoextGround_def]
        exact ⟨Or.inl rfl, by simp⟩
      simp only [hnone_del, ↓reduceDIte, u]
      have hsum_eq : (∑ e : G.cycleMatroid.E, if e.val ∈ sig then
          (if h : (some e.val : Option β) ∈ ((signedCoext G sig) ＼ (some '' D)).E then
            u ⟨some e.val, h⟩ else 0) else 0) =
          ∑ e : G.cycleMatroid.E, if e.val ∈ sig then w e else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by rw [congrFun hcoe e]
      rw [hsum_eq, hsig_sum w hw_D, hw_E₆ 0, hw_E₆ 4]
      change y ⟨6, mem_fanoMatroid_dual_ground 6⟩ =
        y ⟨0, mem_fanoMatroid_dual_ground 0⟩ + y ⟨4, mem_fanoMatroid_dual_ground 4⟩
      rw [hy0, hy4, hy6]; ring
    · obtain ⟨i, hi⟩ := heFun_surj x
      have hx_eq : x = ⟨eFun i, heFun_mem i⟩ := Subtype.ext hi.symm
      rw [hx_eq, hy_apply i]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hsub : (⟨eFun (Fin.last 6), (heFun_mem (Fin.last 6)).1⟩ :
            ((signedCoext G sig) ＼ (some '' D)).E) =
            ⟨none, heFun_last ▸ (heFun_mem (Fin.last 6)).1⟩ :=
          Subtype.ext heFun_last
        rw [hsub]; rfl
      · simp only [u, heFun_cast]; exact hw_E₆ j
  · -- `(←)` Extract the 4 linear relations among `y 0, …, y 6` from a lift `w`.
    rintro ⟨u, hu, hu_eq⟩
    have hu_sp := (hdel_mem u).mp hu
    rw [mem_signedCoextSpace_iff G sig] at hu_sp
    obtain ⟨hw_cycle, hw_none⟩ := hu_sp
    let w : G.cycleMatroid.E → ZMod 2 := fun e ↦
      if h : (some e.val : Option β) ∈ ((signedCoext G sig) ＼ (some '' D)).E then
        u ⟨some e.val, h⟩ else 0
    have hw_D : ∀ e : G.cycleMatroid.E, e.val ∈ D → w e = 0 := fun e heD ↦ by
      have hnot : (some e.val : Option β) ∉ ((signedCoext G sig) ＼ (some '' D)).E := by
        rw [delete_ground]; exact fun h ↦ h.2 ⟨e.val, heD, rfl⟩
      simp only [w, hnot, ↓reduceDIte]
    have hw_E₆ : ∀ i : Fin 6,
        w ⟨e₆ i, he₆_M i⟩ =
          y ⟨i.castSucc, mem_fanoMatroid_dual_ground i.castSucc⟩ := fun i ↦ by
      have hmemN : (some (e₆ i) : Option β) ∈ N.E := heFun_cast i ▸ heFun_mem i.castSucc
      have hmemD : (some (e₆ i) : Option β) ∈ ((signedCoext G sig) ＼ (some '' D)).E :=
        hmemN.1
      simp only [w, hmemD, ↓reduceDIte]
      have h1 := hu_eq ⟨some (e₆ i), hmemN⟩
      have h3 : (⟨some (e₆ i), hmemN⟩ : N.E) = ⟨eFun i.castSucc, heFun_mem i.castSucc⟩ :=
        Subtype.ext (heFun_cast i).symm
      rw [h1, h3, hy_apply i.castSucc]
    have hnone_eq : y ⟨6, mem_fanoMatroid_dual_ground 6⟩ =
        w ⟨e₆ 0, he₆_M 0⟩ + w ⟨e₆ 4, he₆_M 4⟩ := by
      have hmemN : (none : Option β) ∈ N.E := heFun_last ▸ heFun_mem (Fin.last 6)
      have hmemD : (none : Option β) ∈ ((signedCoext G sig) ＼ (some '' D)).E := hmemN.1
      have h1 := hu_eq ⟨none, hmemN⟩
      have h3 : (⟨none, hmemN⟩ : N.E) = ⟨eFun (Fin.last 6), heFun_mem (Fin.last 6)⟩ :=
        Subtype.ext heFun_last.symm
      have h2 : y (eEquiv.symm ⟨none, hmemN⟩) = y ⟨6, mem_fanoMatroid_dual_ground 6⟩ := by
        rw [h3]; exact hy_apply (Fin.last 6)
      rw [← h2, ← h1]
      simpa only [hmemD, ↓reduceDIte] using hw_none.trans (hsig_sum w hw_D)
    rw [mem_cycleMatroid_binaryCycleSpace_iff G] at hw_cycle
    have he_split : ∀ e : G.cycleMatroid.E, w e ≠ 0 → e.val ∈ E₆ ∨ e.val ∈ C := by
      intro e hne
      by_contra hnot
      exact hne (hw_D e ⟨by rw [← Graph.cycleMatroid_ground]; exact e.property, hnot⟩)
    -- Helper: simplify `∑ e, w e * f e` to a 3-element Finset `{e₆ i, e₆ j, e₆ k}`.
    have hsum3 : ∀ {i j k : Fin 6} (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k)
        (g : G.cycleMatroid.E → ZMod 2),
        (∀ e : G.cycleMatroid.E,
          e.val ≠ e₆ i → e.val ≠ e₆ j → e.val ≠ e₆ k → g e = 0) →
        ∑ e : G.cycleMatroid.E, g e =
          g ⟨e₆ i, he₆_M i⟩ + g ⟨e₆ j, he₆_M j⟩ + g ⟨e₆ k, he₆_M k⟩ := by
      intro i j k hij hik hjk g hg
      have h12 :
          (⟨e₆ i, he₆_M i⟩ : G.cycleMatroid.E) ≠ ⟨e₆ j, he₆_M j⟩ := fun h ↦
        hij (he₆_inj (congrArg Subtype.val h))
      have h13 :
          (⟨e₆ i, he₆_M i⟩ : G.cycleMatroid.E) ≠ ⟨e₆ k, he₆_M k⟩ := fun h ↦
        hik (he₆_inj (congrArg Subtype.val h))
      have h23 :
          (⟨e₆ j, he₆_M j⟩ : G.cycleMatroid.E) ≠ ⟨e₆ k, he₆_M k⟩ := fun h ↦
        hjk (he₆_inj (congrArg Subtype.val h))
      have hsub : ({⟨e₆ i, he₆_M i⟩, ⟨e₆ j, he₆_M j⟩, ⟨e₆ k, he₆_M k⟩} :
          Finset G.cycleMatroid.E) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]
      · intro e _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Subtype.ext_iff] at hnot
        exact hg e hnot.1 hnot.2.1 hnot.2.2
    have hz2 : ∀ a b d : ZMod 2, a + b + d = 0 → d = a + b := by decide
    have hC_inc_zero : ∀ {e : β} {z : α}, e ∈ C → (z = cfg.u ∨ z = cfg.v) →
        graphIncVec G e z = 0 := fun {e z} heC hz ↦ by
      have hG' := hC_sub_G' heC
      rw [Graph.edgeSet_deleteVerts] at hG'
      obtain ⟨a, b, hab, ha, hb⟩ := hG'
      rw [graphIncVec_of_isLink hab z]
      have ha' : z ≠ a := fun h ↦ ha (by rcases hz with rfl | rfl <;> simp [← h])
      have hb' : z ≠ b := fun h ↦ hb (by rcases hz with rfl | rfl <;> simp [← h])
      simp [ha', hb']
    -- Vertex `u` equation: `y 1 + y 2 + y 4 = 0`.
    have hEq_u : y ⟨4, mem_fanoMatroid_dual_ground 4⟩ =
        y ⟨1, mem_fanoMatroid_dual_ground 1⟩ + y ⟨2, mem_fanoMatroid_dual_ground 2⟩ := by
      have hsum := hw_cycle cfg.u
      rw [hsum3 (i := 1) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (fun e ↦ w e * graphIncVec G e.val cfg.u) fun e h1 h2 h4 ↦ by
          by_cases hw0 : w e = 0
          · simp [hw0]
          · rcases he_split e hw0 with ⟨i, hi⟩ | heC
            · fin_cases i
              · rw [← hi]; dsimp [e₆]; rw [graphIncVec_of_isLink cfg.hev1 cfg.u]
                simp [cfg.huv_ne, hb₁_uv.1.symm]
              · exact (h1 hi.symm).elim
              · exact (h2 hi.symm).elim
              · rw [← hi]; dsimp [e₆]; rw [graphIncVec_of_isLink heQ_G cfg.u]
                simp [hq₁_uv.1.symm, hq₁'_uv.1.symm]
              · exact (h4 hi.symm).elim
              · rw [← hi]; dsimp [e₆]; rw [graphIncVec_of_isLink cfg.hev2 cfg.u]
                simp [cfg.huv_ne, ha₂_uv.1.symm]
            · rw [hC_inc_zero heC (Or.inl rfl), mul_zero]] at hsum
      rw [hw_E₆ 1, hw_E₆ 2, hw_E₆ 4] at hsum
      dsimp only [e₆] at hsum
      rw [graphIncVec_of_isLink cfg.heu1 cfg.u, graphIncVec_of_isLink cfg.heuv cfg.u,
        graphIncVec_of_isLink cfg.heu2 cfg.u] at hsum
      simp only [↓reduceIte, ha₁_uv.1.symm, cfg.huv_ne, hb₂_uv.1.symm,
        add_zero, mul_one] at hsum
      exact hz2 _ _ _ hsum
    -- Vertex `v` equation: `y 0 + y 2 + y 5 = 0`.
    have hEq_v : y ⟨5, mem_fanoMatroid_dual_ground 5⟩ =
        y ⟨0, mem_fanoMatroid_dual_ground 0⟩ + y ⟨2, mem_fanoMatroid_dual_ground 2⟩ := by
      have hsum := hw_cycle cfg.v
      rw [hsum3 (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (fun e ↦ w e * graphIncVec G e.val cfg.v) fun e h0 h2 h5 ↦ by
          by_cases hw0 : w e = 0
          · simp [hw0]
          · rcases he_split e hw0 with ⟨i, hi⟩ | heC
            · fin_cases i
              · exact (h0 hi.symm).elim
              · rw [← hi]; dsimp [e₆]; rw [graphIncVec_of_isLink cfg.heu1 cfg.v]
                simp [cfg.huv_ne.symm, ha₁_uv.2.symm]
              · exact (h2 hi.symm).elim
              · rw [← hi]; dsimp [e₆]; rw [graphIncVec_of_isLink heQ_G cfg.v]
                simp [hq₁_uv.2.symm, hq₁'_uv.2.symm]
              · rw [← hi]; dsimp [e₆]; rw [graphIncVec_of_isLink cfg.heu2 cfg.v]
                simp [cfg.huv_ne.symm, hb₂_uv.2.symm]
              · exact (h5 hi.symm).elim
            · rw [hC_inc_zero heC (Or.inr rfl), mul_zero]] at hsum
      rw [hw_E₆ 0, hw_E₆ 2, hw_E₆ 5] at hsum
      dsimp only [e₆] at hsum
      rw [graphIncVec_of_isLink cfg.hev1 cfg.v, graphIncVec_of_isLink cfg.heuv cfg.v,
        graphIncVec_of_isLink cfg.hev2 cfg.v] at hsum
      simp only [↓reduceIte, hb₁_uv.2.symm, cfg.huv_ne.symm, ha₂_uv.2.symm,
        add_zero, zero_add, mul_one] at hsum
      exact hz2 _ _ _ hsum
    -- Cut around `P₁.support`: `y 0 + y 1 + y 3 = 0`.
    have hEq_P₁ : y ⟨3, mem_fanoMatroid_dual_ground 3⟩ =
        y ⟨0, mem_fanoMatroid_dual_ground 0⟩ + y ⟨1, mem_fanoMatroid_dual_ground 1⟩ := by
      let S₁ : Finset α := cfg.P₁.support.toFinset
      have hsum : ∑ e : G.cycleMatroid.E, w e * ∑ x ∈ S₁, graphIncVec G e.val x = 0 := by
        have h0 : ∑ x ∈ S₁, ∑ e : G.cycleMatroid.E, w e * graphIncVec G e.val x = 0 :=
          Finset.sum_eq_zero fun x _ ↦ hw_cycle x
        rw [Finset.sum_comm] at h0
        simpa only [← Finset.mul_sum] using h0
      have hu_not_S₁ : cfg.u ∉ S₁ := fun h ↦ (hP₁V cfg.u (List.mem_toFinset.mp h)).1 rfl
      have hv_not_S₁ : cfg.v ∉ S₁ := fun h ↦ (hP₁V cfg.v (List.mem_toFinset.mp h)).2 rfl
      rw [hsum3 (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide)
        (fun e ↦ w e * ∑ x ∈ S₁, graphIncVec G e.val x) fun e h0 h1 h3 ↦ by
          by_cases hw0 : w e = 0
          · simp [hw0]
          · rcases he_split e hw0 with ⟨i, hi⟩ | heC
            · fin_cases i
              · exact (h0 hi.symm).elim
              · exact (h1 hi.symm).elim
              · rw [← hi]; dsimp [e₆]; rw [sum_graphIncVec_mem_set cfg.heuv]
                simp [hu_not_S₁, hv_not_S₁]
              · exact (h3 hi.symm).elim
              · rw [← hi]; dsimp [e₆]; rw [sum_graphIncVec_mem_set cfg.heu2]
                have hb₂_not : cfg.b₂ ∉ S₁ := fun h ↦
                  cfg.hdisj (List.mem_toFinset.mp h) cfg.P₂.end_mem_support
                simp [hu_not_S₁, hb₂_not]
              · rw [← hi]; dsimp [e₆]; rw [sum_graphIncVec_mem_set cfg.hev2]
                have ha₂_not : cfg.a₂ ∉ S₁ := fun h ↦
                  cfg.hdisj (List.mem_toFinset.mp h) cfg.P₂.start_mem_support
                simp [hv_not_S₁, ha₂_not]
            · rcases heC with heP₁ | heP₂ | heQ'
              · obtain ⟨a, b, hab, ha, hb⟩ := walk_edge_endpoints_mem_support cfg.P₁ heP₁
                rw [sum_graphIncVec_mem_set ((G.deleteVerts_isLink _).mp hab).1]
                have ha' : a ∈ S₁ := List.mem_toFinset.mpr ha
                have hb' : b ∈ S₁ := List.mem_toFinset.mpr hb
                simp [ha', hb', show (1 : ZMod 2) + 1 = 0 from rfl]
              · obtain ⟨a, b, hab, ha, hb⟩ := walk_edge_endpoints_mem_support cfg.P₂ heP₂
                rw [sum_graphIncVec_mem_set ((G.deleteVerts_isLink _).mp hab).1]
                have ha' : a ∉ S₁ := fun h ↦ cfg.hdisj (List.mem_toFinset.mp h) ha
                have hb' : b ∉ S₁ := fun h ↦ cfg.hdisj (List.mem_toFinset.mp h) hb
                simp [ha', hb']
              · obtain ⟨a, b, hab, ha, hb⟩ := walk_edge_endpoints_mem_support Q' heQ'
                rw [sum_graphIncVec_mem_set ((G.deleteVerts_isLink _).mp hab).1]
                have ha' : a ∉ S₁ := fun h ↦ hQ'_disj_P₁ a ha (List.mem_toFinset.mp h)
                have hb' : b ∉ S₁ := fun h ↦ hQ'_disj_P₁ b hb (List.mem_toFinset.mp h)
                simp [ha', hb']] at hsum
      rw [hw_E₆ 0, hw_E₆ 1, hw_E₆ 3] at hsum
      dsimp only [e₆] at hsum
      rw [sum_graphIncVec_mem_set cfg.hev1, sum_graphIncVec_mem_set cfg.heu1,
        sum_graphIncVec_mem_set heQ_G] at hsum
      have hb₁_S₁ : cfg.b₁ ∈ S₁ := List.mem_toFinset.mpr cfg.P₁.end_mem_support
      have ha₁_S₁ : cfg.a₁ ∈ S₁ := List.mem_toFinset.mpr cfg.P₁.start_mem_support
      have hq₁_S₁ : cfg.q₁ ∈ S₁ := List.mem_toFinset.mpr cfg.hq₁
      have hq₁'_not : q₁' ∉ S₁ := fun h ↦ hq₁'_not_P₁ (List.mem_toFinset.mp h)
      simp only [hv_not_S₁, hu_not_S₁, hb₁_S₁, ha₁_S₁, hq₁_S₁, hq₁'_not,
        ↓reduceIte, zero_add, add_zero, mul_one] at hsum
      exact hz2 _ _ _ hsum
    rw [hw_E₆ 0, hw_E₆ 4] at hnone_eq
    change y ⟨6, _⟩ = y ⟨0, _⟩ + y ⟨4, _⟩ at hnone_eq
    rw [hEq_u] at hnone_eq
    let c : Fin 3 → ZMod 2 := ![y ⟨0, mem_fanoMatroid_dual_ground 0⟩,
      y ⟨1, mem_fanoMatroid_dual_ground 1⟩, y ⟨2, mem_fanoMatroid_dual_ground 2⟩]
    obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩ := fanoVec_row_eval c
    refine ⟨c, fun ⟨i, _⟩ ↦ ?_⟩
    fin_cases i
    · exact hf0.symm
    · exact hf1.symm
    · exact hf2.symm
    · exact hEq_P₁.trans hf3.symm
    · exact hEq_u.trans hf4.symm
    · exact hEq_v.trans hf5.symm
    · exact (hnone_eq.trans (add_assoc _ _ _).symm).trans hf6.symm

end OddK4MinorFano

/-! ### 2. The Four-Vertex Case (`K₄`) -/

section FourVertCase

variable {α β : Type*}

private lemma mem_switchSet_iff_of_isLink {G : Graph α β} {sig : Set β} {U : Set α}
    {e : β} {a b : α} (hab : G.IsLink e a b) :
    e ∈ switchSet G sig U ↔ (e ∈ sig ↔ (a ∈ U ↔ b ∈ U)) := by
  rw [mem_switchSet_iff, Set.mem_symmDiff]
  have hcut : e ∈ G.edgeCut U ↔ (a ∈ U ↔ b ∉ U) := by
    rw [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨x, y, hxy, hxU, hyU⟩
      rcases hxy.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true hxU hyU
      · exact iff_of_false hyU (not_not.mpr hxU)
    · intro h
      by_cases ha : a ∈ U
      · exact ⟨a, b, hab, ha, h.mp ha⟩
      · exact ⟨b, a, hab.symm, by_contra fun hb ↦ ha (h.mpr hb), ha⟩
  rw [hcut]; tauto

private lemma mem_switchSet_empty_iff {G : Graph α β} {sig : Set β} {e : β} :
    e ∈ switchSet G sig ∅ ↔ e ∈ sig := by
  rw [mem_switchSet_iff, Set.mem_symmDiff]
  have hemp : e ∉ G.edgeCut ∅ := fun h ↦ by
    obtain ⟨_, _, _, ha, _⟩ := Graph.mem_edgeCut_iff.mp h; exact ha
  tauto

private lemma isLooplessThreeConn_of_isThreeConnSimple {G : Graph α β}
    (hG : G.IsThreeConnSimple) : G.IsLooplessThreeConn :=
  ⟨hG.loopless, hG.four_le_ncard_vertexSet, hG.isVertexConnected_three⟩

private lemma adj_of_isThreeConnSimple_ncard_four {G : Graph α β} [Finite V(G)]
    (hG : G.IsThreeConnSimple) (h4 : V(G).ncard = 4) {a b : α}
    (ha : a ∈ V(G)) (hb : b ∈ V(G)) (hab : a ≠ b) : G.Adj a b := by
  let _ := hG.simple; let _ := hG.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hdeg : 3 ≤ G.degree a := hG.three_le_degree ha
  have hex : ∀ e : G.incidenceSet a, ∃ w, G.IsLink e.val a w := fun e ↦ e.property
  choose f hf using hex
  have hbij : Function.Bijective
      (fun e : G.incidenceSet a ↦ (⟨f e, ⟨e.val, hf e⟩⟩ : {w | G.Adj a w})) :=
    ⟨fun e₁ e₂ hEq ↦ by
        have hfw : f e₁ = f e₂ := congrArg Subtype.val hEq
        exact Subtype.ext ((hf e₁).eq (hfw ▸ hf e₂)),
      fun ⟨w, e, haw⟩ ↦ ⟨⟨e, haw.inc_left⟩, Subtype.ext
        (((hf ⟨e, haw.inc_left⟩).right_eq_or_eq haw).resolve_left fun h ↦
          (hf ⟨e, haw.inc_left⟩).ne h.symm)⟩⟩
  have hnc : {w : α | G.Adj a w}.ncard = G.degree a := by
    rw [G.degree_eq_incidenceCount, G.incidenceCount_def, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
  have hsub : {w : α | G.Adj a w} ⊆ V(G) \ {a} := fun w ⟨e, haw⟩ ↦
    ⟨haw.right_mem, haw.ne.symm⟩
  have hEq : {w : α | G.Adj a w} = V(G) \ {a} := Set.eq_of_subset_of_ncard_le hsub (by
    have := Set.ncard_sdiff_singleton_add_one ha hVfin; omega) hVfin.sdiff
  change b ∈ {w : α | G.Adj a w}
  rw [hEq]; exact ⟨hb, hab.symm⟩

/-- Every non-graphic signed coextension of a `3`-connected simple graph on `4` vertices contains
a minor isomorphic to `fanoMatroid✶`. -/
theorem exists_fanoDual_of_four_verts {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hG : G.IsThreeConnSimple) (h4 : V(G).ncard = 4)
    {sig : Set β} (hng : ¬ (signedCoext G sig).IsGraphic) :
    ∃ N, N ≤m signedCoext G sig ∧ N.IsIso fanoMatroid✶ := by
  classical
  let _ := hG.simple; let _ := hG.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G)
  have hEfin : E(G).Finite := Set.toFinite E(G)
  -- Enumerate the 4 distinct vertices `u, v, x, y` of `G`.
  obtain ⟨u, hu⟩ := (Set.ncard_pos hVfin).mp (by omega : 0 < V(G).ncard)
  have hc1 : (V(G) \ {u}).ncard = 3 := by
    have := Set.ncard_sdiff_singleton_add_one hu hVfin; omega
  obtain ⟨v, hv⟩ := (Set.ncard_pos hVfin.sdiff).mp (by omega : 0 < (V(G) \ {u}).ncard)
  have hc2 : ((V(G) \ {u}) \ {v}).ncard = 2 := by
    have := Set.ncard_sdiff_singleton_add_one hv hVfin.sdiff; omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos hVfin.sdiff.sdiff).mp
    (by omega : 0 < ((V(G) \ {u}) \ {v}).ncard)
  obtain ⟨y, hyEq⟩ := Set.ncard_eq_one.mp (show (((V(G) \ {u}) \ {v}) \ {x}).ncard = 1 by
    have := Set.ncard_sdiff_singleton_add_one hx hVfin.sdiff.sdiff; omega)
  have hy : y ∈ ((V(G) \ {u}) \ {v}) \ {x} := hyEq ▸ mem_singleton y
  have huv : u ≠ v := Ne.symm hv.2; have hux : u ≠ x := Ne.symm hx.1.2
  have huy : u ≠ y := Ne.symm hy.1.1.2; have hvx : v ≠ x := Ne.symm hx.2
  have hvy : v ≠ y := Ne.symm hy.1.2; have hxy : x ≠ y := Ne.symm hy.2
  have hVeq : V(G) = {u, v, x, y} := by
    have hsub : ({u, v, x, y} : Set α) ⊆ V(G) :=
      insert_subset hu (insert_subset hv.1
        (insert_subset hx.1.1 (singleton_subset_iff.mpr hy.1.1.1)))
    have hc : ({u, v, x, y} : Set α).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [huv, hux, huy]),
        Set.ncard_insert_of_notMem (by simp [hvx, hvy]), Set.ncard_pair hxy]
    exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hVfin).symm
  -- Extract all 6 edges of `K₄`.
  obtain ⟨euv, heuv⟩ := adj_of_isThreeConnSimple_ncard_four hG h4 hu hv.1 huv
  obtain ⟨eux, heux⟩ := adj_of_isThreeConnSimple_ncard_four hG h4 hu hx.1.1 hux
  obtain ⟨evx, hevx⟩ := adj_of_isThreeConnSimple_ncard_four hG h4 hv.1 hx.1.1 hvx
  obtain ⟨euy, heuy⟩ := adj_of_isThreeConnSimple_ncard_four hG h4 hu hy.1.1.1 huy
  obtain ⟨evy, hevy⟩ := adj_of_isThreeConnSimple_ncard_four hG h4 hv.1 hy.1.1.1 hvy
  obtain ⟨exy, hexy⟩ := adj_of_isThreeConnSimple_ncard_four hG h4 hx.1.1 hy.1.1.1 hxy
  -- Switch on a spanning tree `{euv, eux, exy}` so those 3 edges become even.
  let U : Set α := {w | (w = v ∧ euv ∈ sig) ∨ (w = x ∧ eux ∈ sig) ∨
    (w = y ∧ ((eux ∈ sig) ↔ exy ∉ sig))}
  let sig' := switchSet G sig U
  have hEq_coext : signedCoext G sig' = signedCoext G sig := signedCoext_switchSet G sig U
  have huU : u ∉ U := by simp [U, huv, hux, huy]
  have hvU : v ∈ U ↔ euv ∈ sig := by simp [U, hvx, hvy]
  have hxU : x ∈ U ↔ eux ∈ sig := by simp [U, hvx.symm, hxy]
  have hyU : y ∈ U ↔ ((eux ∈ sig) ↔ exy ∉ sig) := by simp [U, hvy.symm, hxy.symm]
  have heuv_e : euv ∉ sig' := by rw [mem_switchSet_iff_of_isLink heuv]; simp [huU, hvU]
  have heux_e : eux ∉ sig' := by rw [mem_switchSet_iff_of_isLink heux]; simp [huU, hxU]
  have hexy_e : exy ∉ sig' := by
    rw [mem_switchSet_iff_of_isLink hexy, hxU, hyU]; tauto
  -- No single vertex blocks `sig'`, forcing `evx ∈ sig'`, `euy ∈ sig'`, and `evy ∉ sig'`.
  have hnbal : ∀ w ∈ V(G), ¬ IsBalanced (G.deleteVerts {w}) sig' := fun w hw hbal ↦
    hng (hEq_coext ▸ (isGraphic_signedCoext_iff_exists_blocking_vertex
      (isLooplessThreeConn_of_isThreeConnSimple hG) sig').mpr ⟨w, hw, hbal⟩)
  have hbal_of : ∀ (w : α) (W : Set α), W ⊆ V(G.deleteVerts {w}) →
      (∀ e a b, (G.deleteVerts {w}).IsLink e a b → (e ∈ sig' ↔ (a ∈ W ↔ b ∉ W))) →
      IsBalanced (G.deleteVerts {w}) sig' := fun w W hW hlink ↦ by
    have _ : Finite V(G.deleteVerts {w}) :=
      (hVfin.subset Graph.deleteVerts_le.vertexSet_mono).to_subtype
    have _ : Finite E(G.deleteVerts {w}) :=
      (hEfin.subset Graph.deleteVerts_le.edgeSet_mono).to_subtype
    let _ : (G.deleteVerts {w}).Loopless := hG.loopless.anti Graph.deleteVerts_le
    exact (isBalanced_iff_exists_switch_empty (G.deleteVerts {w}) sig').mpr ⟨W, hW, hlink⟩
  have hmemV : ∀ w ∈ V(G), w = u ∨ w = v ∨ w = x ∨ w = y := fun w hw ↦ by
    have : w ∈ ({u, v, x, y} : Set α) := hVeq ▸ hw
    simpa [mem_insert_iff, mem_singleton_iff] using this
  have hevx_o : evx ∈ sig' := by
    by_contra hevx_e
    refine hnbal y hy.1.1.1 (hbal_of y ∅ (empty_subset _) fun e a b hab ↦ ?_)
    obtain ⟨habG, hay, hby⟩ := (G.deleteVerts_isLink {y}).mp hab
    simp only [mem_empty_iff_false, not_false_eq_true, iff_true, iff_false]
    rcases hmemV a habG.left_mem with rfl | rfl | rfl | rfl
    all_goals rcases hmemV b habG.right_mem with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hay rfl).elim | exact (hby rfl).elim | exact (habG.ne rfl).elim
      | exact (habG.eq heuv).symm ▸ heuv_e | exact (habG.eq heuv.symm).symm ▸ heuv_e
      | exact (habG.eq heux).symm ▸ heux_e | exact (habG.eq heux.symm).symm ▸ heux_e
      | exact (habG.eq hevx).symm ▸ hevx_e | exact (habG.eq hevx.symm).symm ▸ hevx_e
  have heuy_o : euy ∈ sig' := by
    by_contra heuy_e
    refine hnbal v hv.1 (hbal_of v ∅ (empty_subset _) fun e a b hab ↦ ?_)
    obtain ⟨habG, hav, hbv⟩ := (G.deleteVerts_isLink {v}).mp hab
    simp only [mem_empty_iff_false, not_false_eq_true, iff_true, iff_false]
    rcases hmemV a habG.left_mem with rfl | rfl | rfl | rfl
    all_goals rcases hmemV b habG.right_mem with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hav rfl).elim | exact (hbv rfl).elim | exact (habG.ne rfl).elim
      | exact (habG.eq heux).symm ▸ heux_e | exact (habG.eq heux.symm).symm ▸ heux_e
      | exact (habG.eq heuy).symm ▸ heuy_e | exact (habG.eq heuy.symm).symm ▸ heuy_e
      | exact (habG.eq hexy).symm ▸ hexy_e | exact (habG.eq hexy.symm).symm ▸ hexy_e
  have hevy_e : evy ∉ sig' := by
    intro hevy_o
    have hv_del : {v} ⊆ V(G.deleteVerts {u}) :=
      singleton_subset_iff.mpr (by rw [Graph.vertexSet_deleteVerts]; exact ⟨hv.1, huv.symm⟩)
    refine hnbal u hu (hbal_of u {v} hv_del fun e a b hab ↦ ?_)
    obtain ⟨habG, hau, hbu⟩ := (G.deleteVerts_isLink {u}).mp hab
    rcases hmemV a habG.left_mem with rfl | rfl | rfl | rfl
    all_goals rcases hmemV b habG.right_mem with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hau rfl).elim | exact (hbu rfl).elim | exact (habG.ne rfl).elim
      | (rw [habG.eq hevx]; simp [hevx_o, hvx.symm])
      | (rw [habG.eq hevx.symm]; simp [hevx_o, hvx.symm])
      | (rw [habG.eq hevy]; simp [hevy_o, hvy.symm])
      | (rw [habG.eq hevy.symm]; simp [hevy_o, hvy.symm])
      | (rw [habG.eq hexy]; simp [hexy_e, hvx.symm, hvy.symm])
      | (rw [habG.eq hexy.symm]; simp [hexy_e, hvx.symm, hvy.symm])
  -- Assemble the `OddK4Config` with `P₁ = .nil`, `P₂ = .nil`, and `Q = [exy]`.
  have hexy' : (G.deleteVerts {u, v}).IsLink exy x y :=
    (G.deleteVerts_isLink {u, v}).mpr ⟨hexy, by simp [hux.symm, hvx.symm],
      by simp [huy.symm, hvy.symm]⟩
  have hnilPath : ∀ z : α,
      (Graph.Walk.nil : (G.deleteVerts {u, v}).Walk z z).IsPath := fun z ↦ by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_nil]; exact List.nodup_singleton z
  let cfg : OddK4Config G sig' :=
    { u := u, v := v, huv_ne := huv, euv := euv, heuv := heuv, heuvEven := heuv_e
      a₁ := x, b₁ := x, a₂ := y, b₂ := y, q₁ := x, q₂ := y
      P₁ := .nil, P₂ := .nil, Q := .cons exy hexy' .nil
      hP₁ := hnilPath x, hP₂ := hnilPath y
      hQ := (Graph.Walk.isPath_cons exy hexy' .nil).mpr ⟨hnilPath y, by simp [hxy]⟩
      hdisj := by simp [List.Disjoint, hxy]
      hq₁ := by simp, hq₂ := by simp
      hQ_int₁ := fun w hw hwx ↦ by
        simp only [Graph.Walk.support_nil, List.mem_singleton]
        exact hwx
      hQ_int₂ := fun w hw hwy ↦ by
        simp only [Graph.Walk.support_nil, List.mem_singleton]
        exact hwy
      hP₁_even := by simp, hP₂_even := by simp
      hQ_even := fun e he ↦ by
        simp only [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        exact he ▸ hexy_e
      eu1 := eux, heu1 := heux, heu1Even := heux_e
      ev1 := evx, hev1 := hevx, hev1Odd := hevx_o
      eu2 := euy, heu2 := heuy, heu2Odd := heuy_o
      ev2 := evy, hev2 := hevy, hev2Even := hevy_e }
  exact hEq_coext ▸ cfg.hasIsoMinor_fanoMatroid_dual

end FourVertCase

/-! ### 3. The Five-or-More-Vertex Case via Contractible Edges -/

section FiveLeVertsCase

variable {α β : Type*}

private lemma contractEdge_map_ne_of_simple {G : Graph α β} (hS : G.Simple)
    {f e : β} {u v a b : α} (hf : G.IsLink f u v) (hef : e ≠ f) (hab : G.IsLink e a b) :
    (by classical exact if a = v then u else a) ≠
      (by classical exact if b = v then u else b) := by
  classical
  let _ := hS; let _ := hS.toLoopless
  intro hEq
  by_cases hav : a = v <;> by_cases hbv : b = v
  · exact hab.ne (hav.trans hbv.symm)
  · simp only [hav, hbv, ↓reduceIte] at hEq; exact hef (hab.eq (hav ▸ hEq ▸ hf.symm))
  · simp only [hav, hbv, ↓reduceIte] at hEq; exact hef (hab.eq (hbv ▸ hEq ▸ hf))
  · simp only [hav, hbv, ↓reduceIte] at hEq; exact hab.ne hEq

private lemma contractEdge_isLink_of_simple {G : Graph α β} (hS : G.Simple)
    {f e : β} {u v a b : α} (hf : G.IsLink f u v) (hef : e ≠ f) (hab : G.IsLink e a b) :
    (contractEdge G f u v).IsLink e
      (by classical exact if a = v then u else a)
      (by classical exact if b = v then u else b) := by
  classical
  let _ := hS; let _ := hS.toLoopless
  have huv : u ≠ v := hf.ne
  let r : α → α := fun x ↦ if x = v then u else x
  have hra_ne_rb : r a ≠ r b := contractEdge_map_ne_of_simple hS hf hef hab
  have hinc_r : ∀ {x y : α}, G.IsLink e x y → r x ≠ r y →
      (contractEdge G f u v).Inc e (r x) := fun {x y} hxy hne ↦ by
    have heH : e ∈ E(G) \ {f} := ⟨hxy.edge_mem, hef⟩
    have h1 : graphIncVec (contractEdge G f u v) e (r x) = 1 := by
      by_cases hrxu : r x = u
      · rw [hrxu, graphIncVec_contractEdge_left G huv heH,
          graphIncVec_of_isLink hxy u, graphIncVec_of_isLink hxy v]
        have hy_not_uv : y ≠ u ∧ y ≠ v :=
          ⟨fun hyu ↦ hne (by rw [hrxu]; simp [r, hyu]),
            fun hyv ↦ hne (by rw [hrxu]; simp [r, hyv])⟩
        have hx_uv : x = u ∨ x = v :=
          if hxv : x = v then Or.inr hxv else Or.inl (by simpa [r, hxv] using hrxu)
        rcases hx_uv with rfl | rfl <;>
          simp [huv, huv.symm, hy_not_uv.1.symm, hy_not_uv.2.symm]
      · have hxv : x ≠ v := fun h ↦ hrxu (by simp [r, h])
        have hxu : x ≠ u := fun h ↦ hrxu (by simp [r, h])
        have hrx : r x = x := by simp [r, hxv]
        rw [hrx, graphIncVec_contractEdge_of_ne G heH hxu hxv,
          graphIncVec_of_isLink hxy x]
        simp [hxy.ne]
    exact (graphIncVec_eq_one_iff.mp h1).1
  obtain ⟨w, hw⟩ := hinc_r hab hra_ne_rb
  rcases (hinc_r hab.symm hra_ne_rb.symm).eq_or_eq_of_isLink hw with hEq | hEq
  · exact (hra_ne_rb hEq.symm).elim
  · change (contractEdge G f u v).IsLink e (r a) (r b); rw [hEq]; exact hw

private lemma contractEdge_isLink_iff_of_simple {G : Graph α β} (hS : G.Simple)
    {f e : β} {u v x y : α} (hf : G.IsLink f u v) :
    (contractEdge G f u v).IsLink e x y ↔
      ∃ a b, G.IsLink e a b ∧ e ≠ f ∧
        x = (by classical exact if a = v then u else a) ∧
        y = (by classical exact if b = v then u else b) := by
  classical
  constructor
  · intro hxy
    have heE : e ∈ E(G) \ {f} := by
      rw [← contractEdge_edgeSet G f u v]; exact hxy.edge_mem
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet heE.1
    have hlink := contractEdge_isLink_of_simple hS hf heE.2 hab
    rcases hxy.eq_and_eq_or_eq_and_eq hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, hab, heE.2, rfl, rfl⟩
    · exact ⟨b, a, hab.symm, heE.2, rfl, rfl⟩
  · rintro ⟨a, b, hab, hef, rfl, rfl⟩
    exact contractEdge_isLink_of_simple hS hf hef hab

private lemma contractEdge_loopless_of_simple {G : Graph α β} (hS : G.Simple)
    {f : β} {u v : α} (hf : G.IsLink f u v) :
    (contractEdge G f u v).Loopless := by
  classical
  refine ⟨fun e x hloop ↦ ?_⟩
  rw [← Graph.isLink_self_iff, contractEdge_isLink_iff_of_simple hS hf] at hloop
  obtain ⟨a, b, hab, hef, hxa, hxb⟩ := hloop
  exact contractEdge_map_ne_of_simple hS hf hef hab (hxa.symm.trans hxb)

private lemma contractEdge_deleteVerts_left {G : Graph α β} (hS : G.Simple)
    {f : β} {u v : α} (hf : G.IsLink f u v) :
    (contractEdge G f u v).deleteVerts {u} = G.deleteVerts {u, v} := by
  classical
  let _ := hS; let _ := hS.toLoopless
  refine Graph.ext ?_ fun e x y ↦ ?_
  · rw [Graph.vertexSet_deleteVerts, contractEdge_vertexSet G hf.left_mem hf.ne,
      Graph.vertexSet_deleteVerts]
    ext z; simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff, not_or]; tauto
  · rw [Graph.deleteVerts_isLink, contractEdge_isLink_iff_of_simple hS hf,
      Graph.deleteVerts_isLink]
    constructor
    · rintro ⟨⟨a, b, hab, _, rfl, rfl⟩, hxu, hyu⟩
      simp only [mem_singleton_iff] at hxu hyu
      have hav : a ≠ v := fun h ↦ hxu (by simp [h])
      have hbv : b ≠ v := fun h ↦ hyu (by simp [h])
      simp only [hav, hbv, ↓reduceIte] at hxu hyu ⊢
      exact ⟨hab, by simp [hxu, hav], by simp [hyu, hbv]⟩
    · rintro ⟨hab, hxuv, hyuv⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxuv hyuv
      have hef : e ≠ f := fun h ↦ hxuv.1 ((hab.left_eq_or_eq (h ▸ hf)).elim id
        fun h' ↦ (hxuv.2 h').elim)
      refine ⟨⟨x, y, hab, hef, by simp [hxuv.2], by simp [hyuv.2]⟩,
        by simp [hxuv.1], by simp [hyuv.1]⟩

private lemma contractEdge_deleteVerts_of_ne {G : Graph α β} (hS : G.Simple)
    {f : β} {u v z : α} (hf : G.IsLink f u v) (hzu : z ≠ u) (hzv : z ≠ v) :
    (contractEdge G f u v).deleteVerts {z} = contractEdge (G.deleteVerts {z}) f u v := by
  classical
  let _ := hS; let _ := hS.toLoopless
  have hf' : (G.deleteVerts {z}).IsLink f u v :=
    (G.deleteVerts_isLink {z}).mpr ⟨hf, hzu.symm, hzv.symm⟩
  have hS' : (G.deleteVerts {z}).Simple := hS.anti Graph.deleteVerts_le
  refine Graph.ext ?_ fun e x y ↦ ?_
  · rw [Graph.vertexSet_deleteVerts, contractEdge_vertexSet G hf.left_mem hf.ne,
      contractEdge_vertexSet (G.deleteVerts {z}) hf'.left_mem hf.ne,
      Graph.vertexSet_deleteVerts]
    ext w; simp only [mem_sdiff, mem_singleton_iff]; tauto
  · rw [Graph.deleteVerts_isLink, contractEdge_isLink_iff_of_simple hS hf,
      contractEdge_isLink_iff_of_simple hS' hf']
    constructor
    · rintro ⟨⟨a, b, hab, hef, rfl, rfl⟩, hxz, hyz⟩
      simp only [mem_singleton_iff] at hxz hyz
      have haz : a ≠ z := fun h ↦ by subst h; exact hxz (by simp [hzv])
      have hbz : b ≠ z := fun h ↦ by subst h; exact hyz (by simp [hzv])
      exact ⟨a, b, (G.deleteVerts_isLink {z}).mpr ⟨hab, haz, hbz⟩, hef, rfl, rfl⟩
    · rintro ⟨a, b, hab', hef, rfl, rfl⟩
      obtain ⟨hab, haz, hbz⟩ := (G.deleteVerts_isLink {z}).mp hab'
      simp only [mem_singleton_iff] at haz hbz ⊢
      refine ⟨⟨a, b, hab, hef, rfl, rfl⟩, ?_, ?_⟩
      · by_cases hav : a = v <;> simp [hav, hzu.symm, haz]
      · by_cases hbv : b = v <;> simp [hbv, hzu.symm, hbz]

private lemma deleteVerts_deleteVerts_eq (H : Graph α β) (S T : Set α) :
    (H.deleteVerts S).deleteVerts T = H.deleteVerts (S ∪ T) := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · simp only [Graph.vertexSet_deleteVerts, sdiff_sdiff]
  · simp only [Graph.deleteVerts_isLink, mem_union, not_or]; tauto

private lemma isLooplessThreeConn_contractEdge {G : Graph α β} [Finite V(G)]
    (hG : G.IsThreeConnSimple) (h5 : 5 ≤ V(G).ncard) {f : β} {u v : α}
    (hf_conn : G.IsContractibleEdge f) (hf : G.IsLink f u v) :
    (contractEdge G f u v).IsLooplessThreeConn := by
  classical
  let _ := hG.simple; let _ := hG.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G)
  let H := contractEdge G f u v
  have hVH : V(H) = V(G) \ {v} := contractEdge_vertexSet G hf.left_mem hf.ne
  have h4 : 4 ≤ V(H).ncard := by
    rw [hVH]; have := Set.ncard_sdiff_singleton_add_one hf.right_mem hVfin; omega
  have hloop : H.Loopless := contractEdge_loopless_of_simple hG.simple hf
  refine ⟨hloop, h4, SimpleGraph.isVertexConnected_def.mpr ⟨?_, fun s t ↦ ?_⟩⟩
  · have : Finite V(H) := (hVH ▸ hVfin.sdiff).to_subtype
    rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]; exact_mod_cast h4
  · change H.IsVertexReachable 3 s t
    rw [Graph.isVertexReachable_iff]
    intro X hX hs ht
    have hs2 : s.val ∈ V(G) \ {v} := by rw [← hVH]; exact s.property
    have ht2 : t.val ∈ V(G) \ {v} := by rw [← hVH]; exact t.property
    have hXle : X.encard ≤ 2 :=
      Order.le_of_lt_add_one (show X.encard < (2 : ℕ∞) + 1 from hX)
    by_cases huX : u ∈ X
    · have hXfin : X.Finite := Set.finite_of_encard_le_coe hXle
      have hXnc : X.ncard ≤ 2 := by
        rw [← Nat.cast_le (α := ℕ∞), hXfin.cast_ncard_eq]; exact hXle
      have hX'_card : (X \ {u}).encard < (2 : ℕ) := by
        have hnc : (X \ {u}).ncard ≤ 1 := by
          have := Set.ncard_sdiff_singleton_add_one huX hXfin; omega
        rw [← hXfin.sdiff.cast_ncard_eq]; exact_mod_cast (by omega : (X \ {u}).ncard < 2)
      have hG'_eq : (G.deleteVerts {u, v}).deleteVerts (X \ {u}) = H.deleteVerts X := by
        rw [← contractEdge_deleteVerts_left hG.simple hf, deleteVerts_deleteVerts_eq,
          union_sdiff_self, union_eq_right.mpr (singleton_subset_iff.mpr huX)]
      have hsG' : s.val ∈ V(G.deleteVerts {u, v}) := by
        rw [Graph.vertexSet_deleteVerts]
        exact ⟨hs2.1, by simp [hs2.2, show s.val ≠ u from fun h ↦ hs (h ▸ huX)]⟩
      have htG' : t.val ∈ V(G.deleteVerts {u, v}) := by
        rw [Graph.vertexSet_deleteVerts]
        exact ⟨ht2.1, by simp [ht2.2, show t.val ≠ u from fun h ↦ ht (h ▸ huX)]⟩
      have hconn2 : (G.deleteVerts {u, v}).IsVertexConnected 2 := hf_conn.2 u v hf
      have hr : (G.deleteVerts {u, v}).IsVertexReachable 2 ⟨s.val, hsG'⟩ ⟨t.val, htG'⟩ :=
        (SimpleGraph.isVertexConnected_def.mp hconn2).2 _ _
      rw [Graph.isVertexReachable_iff] at hr
      rw [← hG'_eq]
      exact hr hX'_card (fun h ↦ hs h.1) (fun h ↦ ht h.1)
    · -- `u ∉ X`: take a walk in `G - (X \ {v})` and project it along `r`.
      let X' : Set α := X \ {v}
      have hX'_lt : X'.encard < (3 : ℕ) :=
        (Set.encard_le_encard sdiff_subset).trans_lt hX
      have hrG : G.IsVertexReachable 3 ⟨s.val, hs2.1⟩ ⟨t.val, ht2.1⟩ :=
        (SimpleGraph.isVertexConnected_def.mp hG.isVertexConnected_three).2 _ _
      rw [Graph.isVertexReachable_iff] at hrG
      have hreach : (G.deleteVerts X').Reachable s.val t.val :=
        hrG hX'_lt (fun h ↦ hs h.1) (fun h ↦ ht h.1)
      obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
      let r : α → α := fun x ↦ if x = v then u else x
      have hr_mem : ∀ x ∈ V(G.deleteVerts X'), r x ∈ V(H.deleteVerts X) := fun x hx ↦ by
        rw [Graph.vertexSet_deleteVerts] at hx ⊢
        rw [hVH]
        by_cases hxv : x = v
        · simp only [r, hxv, ↓reduceIte]
          exact ⟨⟨hf.left_mem, hf.ne⟩, huX⟩
        · simp only [r, hxv, ↓reduceIte]
          exact ⟨⟨hx.1, hxv⟩, fun hxX ↦ hx.2 ⟨hxX, hxv⟩⟩
      have hr_walk : ∀ {a b : α} (q : (G.deleteVerts X').Walk a b),
          a ∈ V(G.deleteVerts X') → (H.deleteVerts X).Reachable (r a) (r b) := by
        intro a b q ha
        induction q with
        | nil => exact Graph.Reachable.refl (hr_mem _ ha)
        | @cons a b c e he q ih =>
          have hbc := ih he.right_mem
          obtain ⟨heG, haX', hbX'⟩ := (G.deleteVerts_isLink X').mp he
          by_cases hef : e = f
          · have hreq : r a = r b := by
              rcases (hef ▸ heG).eq_and_eq_or_eq_and_eq hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [r]
              · simp [r]
            exact hreq ▸ hbc
          · have hlinkH : H.IsLink e (r a) (r b) :=
              contractEdge_isLink_of_simple hG.simple hf hef heG
            have hlinkHX : (H.deleteVerts X).IsLink e (r a) (r b) :=
              (H.deleteVerts_isLink X).mpr ⟨hlinkH,
                (Graph.vertexSet_deleteVerts H X ▸ hr_mem a he.left_mem).2,
                (Graph.vertexSet_deleteVerts H X ▸ hr_mem b he.right_mem).2⟩
            exact hlinkHX.reachable.trans hbc
      have hsv : s.val ≠ v := hs2.2
      have htv : t.val ≠ v := ht2.2
      have hrs : r s.val = s.val := by simp [r, hsv]
      have hrt : r t.val = t.val := by simp [r, htv]
      rw [← hrs, ← hrt]
      exact hr_walk p (by rw [Graph.vertexSet_deleteVerts]; exact ⟨hs2.1, fun h ↦ hs h.1⟩)

private lemma mem_binaryCycleSpace_of_eq {M₁ M₂ : Matroid β} (h : M₁ = M₂)
    {z : M₁.E → ZMod 2}
    (hz : (fun e : M₂.E ↦ z ⟨e.val, h ▸ e.property⟩) ∈ M₂.binaryCycleSpace) :
    z ∈ M₁.binaryCycleSpace := by
  subst h; exact hz

private lemma isBalanced_of_contractEdge_isBalanced {G : Graph α β} [Finite E(G)]
    {sig : Set β} {f : β} {u v : α} (hf : G.IsLink f u v) (huv : u ≠ v) (hf_even : f ∉ sig)
    (hbal : IsBalanced (contractEdge G f u v) sig) : IsBalanced G sig := by
  classical
  let H := contractEdge G f u v
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  let _ : Fintype H.cycleMatroid.E := Fintype.ofFinite _
  rw [isBalanced_iff] at hbal ⊢
  intro w hw
  have hcm : H.cycleMatroid = G.cycleMatroid ／ {f} := contractEdge_cycleMatroid G hf huv
  have hE : H.cycleMatroid.E = (G.cycleMatroid ／ {f}).E := congrArg Matroid.E hcm
  let w' : H.cycleMatroid.E → ZMod 2 := fun e ↦
    w ⟨e.val, (hE ▸ e.property : e.val ∈ (G.cycleMatroid ／ {f}).E).1⟩
  have hw' : w' ∈ H.cycleMatroid.binaryCycleSpace :=
    mem_binaryCycleSpace_of_eq hcm <|
      (mem_contract_binaryCycleSpace_iff (cycleMatroid_isBinary G) {f}).mpr
        ⟨w, hw, fun _ ↦ rfl⟩
  have h0 := hbal w' hw'
  have hfM : f ∈ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact hf.edge_mem
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨f, hfM⟩ : G.cycleMatroid.E))]
  simp only [hf_even, ↓reduceIte, zero_add]
  refine Eq.trans ?_ h0
  refine Finset.sum_bij (fun e he ↦ ⟨e.val, by
      rw [Graph.cycleMatroid_ground, contractEdge_edgeSet]
      exact ⟨by rw [← Graph.cycleMatroid_ground]; exact e.property,
        fun hEq ↦ (Finset.mem_erase.mp he).1 (Subtype.ext hEq)⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun e _ ↦ ⟨⟨e.val, (hE ▸ e.property : e.val ∈ (G.cycleMatroid ／ {f}).E).1⟩,
      Finset.mem_erase.mpr ⟨fun hEq ↦ (hE ▸ e.property : e.val ∈ (G.cycleMatroid ／ {f}).E).2
        (congrArg Subtype.val hEq), Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma isBalanced_of_graph_eq {H₁ H₂ : Graph α β} [Finite E(H₁)] [Finite E(H₂)]
    (h : H₁ = H₂) {sig : Set β} (hbal : IsBalanced H₁ sig) : IsBalanced H₂ sig := by
  subst h; exact hbal

/-- Every minor-minimal non-graphic signed coextension of a `3`-connected simple graph on at least
`5` vertices either contains a minor isomorphic to `fanoMatroid✶` or admits a switching with an
`OddCyclePair`. -/
theorem exists_fanoDual_or_oddCyclePair_of_five_le_verts {α β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hG : G.IsThreeConnSimple) (h5 : 5 ≤ V(G).ncard)
    {sig : Set β} (hng : ¬ (signedCoext G sig).IsGraphic)
    (hmin : ∀ f ∈ E(G), ((signedCoext G sig) ／ {some f}).IsGraphic) :
    (∃ N, N ≤m signedCoext G sig ∧ N.IsIso fanoMatroid✶) ∨
      ∃ sig' : Set β,
        signedCoext G sig' = signedCoext G sig ∧ Nonempty (OddCyclePair G sig') := by
  classical
  let _ := hG.simple; let _ := hG.loopless
  have hVfin : V(G).Finite := Set.toFinite V(G)
  -- Pick a contractible edge `f = uv` and switch at `u` if needed so `f` is even.
  obtain ⟨f, hf_conn⟩ := hG.exists_isContractibleEdge h5
  obtain ⟨u, v, hf⟩ := G.exists_isLink_of_mem_edgeSet hf_conn.1
  have huv : u ≠ v := hf.ne
  let sig₁ : Set β := if f ∈ sig then switchVertex G sig u else sig
  have hEq₁ : signedCoext G sig₁ = signedCoext G sig := by
    by_cases hfs : f ∈ sig
    · simp only [sig₁, hfs, ↓reduceIte]; exact signedCoext_switchVertex G sig u
    · simp only [sig₁, hfs, ↓reduceIte]
  have hf_not₁ : f ∉ sig₁ := by
    by_cases hfs : f ∈ sig
    · simp only [sig₁, hfs, ↓reduceIte, switchVertex_eq_switchSet]
      rw [mem_switchSet_iff_of_isLink hf]; simp [hfs, huv.symm]
    · simpa only [sig₁, hfs, ↓reduceIte] using hfs
  -- Contract `f` into `u`: `H := contractEdge G f u v` is loopless 3-connected & graphic.
  let H := contractEdge G f u v
  have hH_coext : signedCoext H sig₁ = (signedCoext G sig) ／ {some f} := by
    rw [← hEq₁]; exact (signedCoext_contract_some_of_notMem G sig₁ hf huv hf_not₁).symm
  have hH_gr : (signedCoext H sig₁).IsGraphic := hH_coext.symm ▸ hmin f hf.edge_mem
  have hH3 : H.IsLooplessThreeConn := isLooplessThreeConn_contractEdge hG h5 hf_conn hf
  have hVH : V(H) = V(G) \ {v} := contractEdge_vertexSet G hf.left_mem huv
  have : Finite V(H) := (hVH ▸ hVfin.sdiff).to_subtype
  obtain ⟨z, hzH, hz_bal⟩ :=
    (isGraphic_signedCoext_iff_exists_blocking_vertex hH3 sig₁).mp hH_gr
  -- Show the blocking vertex `z` of `H` must be the contracted vertex `u`.
  have hzu : z = u := by
    by_contra hne
    have hzV : z ∈ V(G) \ {v} := by rw [← hVH]; exact hzH
    have hHz_eq : H.deleteVerts {z} = contractEdge (G.deleteVerts {z}) f u v :=
      contractEdge_deleteVerts_of_ne hG.simple hf hne hzV.2
    have hf_z : (G.deleteVerts {z}).IsLink f u v :=
      (G.deleteVerts_isLink {z}).mpr ⟨hf, Ne.symm hne, Ne.symm hzV.2⟩
    have hbal_c : IsBalanced (contractEdge (G.deleteVerts {z}) f u v) sig₁ :=
      isBalanced_of_graph_eq hHz_eq hz_bal
    have hGz_bal : IsBalanced (G.deleteVerts {z}) sig₁ :=
      isBalanced_of_contractEdge_isBalanced hf_z huv hf_not₁ hbal_c
    exact hng (hEq₁ ▸ (isGraphic_signedCoext_iff_exists_blocking_vertex
      (isLooplessThreeConn_of_isThreeConnSimple hG) sig₁).mpr ⟨z, hzV.1, hGz_bal⟩)
  subst z
  -- Thus `G - {u, v}` is balanced for `sig₁`; switch inside `V(G - {u, v})` to make it all-even.
  have hbal_uv : IsBalanced (G.deleteVerts {u, v}) sig₁ :=
    isBalanced_of_graph_eq (contractEdge_deleteVerts_left hG.simple hf) hz_bal
  have _ : Finite V(G.deleteVerts {u, v}) :=
    (hVfin.subset Graph.deleteVerts_le.vertexSet_mono).to_subtype
  let _ : (G.deleteVerts {u, v}).Loopless := hG.loopless.anti Graph.deleteVerts_le
  obtain ⟨U, hUsub, hUlink⟩ :=
    (isBalanced_iff_exists_switch_empty (G.deleteVerts {u, v}) sig₁).mp hbal_uv
  have huU : u ∉ U := fun h ↦ by
    have := hUsub h; rw [Graph.vertexSet_deleteVerts] at this; exact this.2 (Or.inl rfl)
  have hvU : v ∉ U := fun h ↦ by
    have := hUsub h; rw [Graph.vertexSet_deleteVerts] at this; exact this.2 (Or.inr rfl)
  let sig' := switchSet G sig₁ U
  have hEq' : signedCoext G sig' = signedCoext G sig :=
    (signedCoext_switchSet G sig₁ U).trans hEq₁
  have hf_even : f ∉ sig' := by
    rw [mem_switchSet_iff_of_isLink hf]; simp [hf_not₁, huU, hvU]
  have hG'_even : ∀ e ∈ E(G.deleteVerts {u, v}), e ∉ sig' := fun e he ↦ by
    obtain ⟨a, b, hab'⟩ := (G.deleteVerts {u, v}).exists_isLink_of_mem_edgeSet he
    have hab := ((G.deleteVerts_isLink {u, v}).mp hab').1
    rw [mem_switchSet_iff_of_isLink hab, hUlink e a b hab']
    tauto
  -- Helper: no switching of `sig'` can concentrate all odd edges onto a single vertex `w`.
  have hno_block : ∀ (W : Set α) (w : α), w ∈ V(G) →
      (∀ e ∈ E(G), e ∈ switchSet G sig' W → G.Inc e w) → False := by
    intro W w hw hinc
    let sig'' := switchSet G sig' W
    have hbal_w : IsBalanced (G.deleteVerts {w}) sig'' := by
      let _ : Fintype (G.deleteVerts {w}).cycleMatroid.E := Fintype.ofFinite _
      rw [isBalanced_iff]
      intro z _
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have heG' : e.val ∈ E(G.deleteVerts {w}) := by
          rw [← Graph.cycleMatroid_ground]; exact e.property
      have hnot_sig'' : e.val ∉ sig'' := fun hmem ↦ by
        obtain ⟨x, hx⟩ := hinc e.val (Graph.deleteVerts_le.edgeSet_mono heG') hmem
        rw [Graph.edgeSet_deleteVerts] at heG'
        obtain ⟨a, b, hab, haw, hbw⟩ := heG'
        rcases hx.eq_and_eq_or_eq_and_eq hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact haw rfl
        · exact hbw rfl
      simp [hnot_sig'']
    exact hng (hEq' ▸ (signedCoext_switchSet G sig' W) ▸
      (isGraphic_signedCoext_iff_exists_blocking_vertex
        (isLooplessThreeConn_of_isThreeConnSimple hG) sig'').mpr ⟨w, hw, hbal_w⟩)
  -- Classify every edge of `G` relative to `{u, v}` to verify the 6 hypotheses of `SignedLift`.
  let G' := G.deleteVerts {u, v}
  have hVG' : ∀ x, x ∈ V(G') ↔ x ∈ V(G) ∧ x ≠ u ∧ x ≠ v := fun x ↦ by
    simp [G', Graph.vertexSet_deleteVerts]
  let U₀ : Set α := {x ∈ V(G') | ∃ e, G.IsLink e u x ∧ e ∉ sig'}
  let U₁ : Set α := {x ∈ V(G') | ∃ e, G.IsLink e u x ∧ e ∈ sig'}
  let V₀ : Set α := {x ∈ V(G') | ∃ e, G.IsLink e v x ∧ e ∉ sig'}
  let V₁ : Set α := {x ∈ V(G') | ∃ e, G.IsLink e v x ∧ e ∈ sig'}
  have hclass : ∀ {e : β}, e ∈ E(G) →
      e = f ∨ e ∈ E(G') ∨
        (∃ x ∈ V(G'), G.IsLink e u x) ∨ (∃ x ∈ V(G'), G.IsLink e v x) := by
    intro e he
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
    by_cases hau : a = u
    · subst hau
      by_cases hbv : b = v
      · exact Or.inl (hab.eq (hbv ▸ hf))
      · exact Or.inr <| Or.inr <|
          Or.inl ⟨b, (hVG' b).mpr ⟨hab.right_mem, hab.ne.symm, hbv⟩, hab⟩
    · by_cases hav : a = v
      · subst hav
        by_cases hbu : b = u
        · exact Or.inl (hab.eq (hbu ▸ hf.symm))
        · exact Or.inr <| Or.inr <|
            Or.inr ⟨b, (hVG' b).mpr ⟨hab.right_mem, hbu, hab.ne.symm⟩, hab⟩
      · by_cases hbu : b = u
        · subst hbu
          exact Or.inr <| Or.inr <|
            Or.inl ⟨a, (hVG' a).mpr ⟨hab.left_mem, hau, hav⟩, hab.symm⟩
        · by_cases hbv : b = v
          · subst hbv
            exact Or.inr <| Or.inr <|
              Or.inr ⟨a, (hVG' a).mpr ⟨hab.left_mem, hau, hav⟩, hab.symm⟩
          · exact Or.inr <| Or.inl <| ((G.deleteVerts_isLink {u, v}).mpr
              ⟨hab, by simp [hau, hav], by simp [hbu, hbv]⟩).edge_mem
  have hU₁ : U₁.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    refine hno_block ∅ v hf.right_mem fun e he hmem ↦ ?_
    have heS : e ∈ sig' := mem_switchSet_empty_iff.mp hmem
    rcases hclass he with rfl | heG' | ⟨x, hxV, hux⟩ | ⟨x, _, hvx⟩
    · exact (hf_even heS).elim
    · exact (hG'_even e heG' heS).elim
    · exact (Set.notMem_empty x (h ▸ ⟨hxV, e, hux, heS⟩)).elim
    · exact hvx.inc_left
  have hV₁ : V₁.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    refine hno_block ∅ u hf.left_mem fun e he hmem ↦ ?_
    have heS : e ∈ sig' := mem_switchSet_empty_iff.mp hmem
    rcases hclass he with rfl | heG' | ⟨x, _, hux⟩ | ⟨x, hxV, hvx⟩
    · exact (hf_even heS).elim
    · exact (hG'_even e heG' heS).elim
    · exact hux.inc_left
    · exact (Set.notMem_empty x (h ▸ ⟨hxV, e, hvx, heS⟩)).elim
  have hG'_sw : ∀ (W : Set α), W ⊆ {u, v} → ∀ e ∈ E(G'), e ∉ switchSet G sig' W := by
    intro W hW e heG' hmem
    obtain ⟨a, b, hab'⟩ := G'.exists_isLink_of_mem_edgeSet heG'
    obtain ⟨hab, ha, hb⟩ := (G.deleteVerts_isLink {u, v}).mp hab'
    rw [mem_switchSet_iff_of_isLink hab] at hmem
    have haW : a ∉ W := fun h ↦ ha (hW h)
    have hbW : b ∉ W := fun h ↦ hb (hW h)
    exact hG'_even e heG' (hmem.mpr (by simp [haW, hbW]))
  have h1_sing : ∀ (S : Set α), S ⊆ V(G) → S.Nonempty → ¬ 2 ≤ S.ncard →
      ∃ w ∈ V(G), S = {w} := fun S hsub hne hlt ↦ by
    have hpos : 1 ≤ S.ncard := Nat.one_le_iff_ne_zero.mpr
      ((Set.ncard_pos (hVfin.subset hsub)).mpr hne).ne'
    obtain ⟨w, hwEq⟩ := Set.ncard_eq_one.mp (by omega : S.ncard = 1)
    exact ⟨w, hsub (hwEq ▸ mem_singleton w), hwEq⟩
  have hU₀ : U₀.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    refine hno_block {u} v hf.right_mem fun e he hmem ↦ ?_
    rcases hclass he with rfl | heG' | ⟨x, hxV, hux⟩ | ⟨x, _, hvx⟩
    · exact hf.inc_right
    · exact (hG'_sw {u} (singleton_subset_iff.mpr (Or.inl rfl)) e heG' hmem).elim
    · rw [mem_switchSet_iff_of_isLink hux] at hmem
      have hxu : x ≠ u := ((hVG' x).mp hxV).2.1
      have he_not : e ∉ sig' := fun heS ↦ by simp [hxu, heS] at hmem
      exact (Set.notMem_empty x (h ▸ ⟨hxV, e, hux, he_not⟩)).elim
    · exact hvx.inc_left
  have hV₀ : V₀.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    refine hno_block {v} u hf.left_mem fun e he hmem ↦ ?_
    rcases hclass he with rfl | heG' | ⟨x, _, hux⟩ | ⟨x, hxV, hvx⟩
    · exact hf.inc_left
    · exact (hG'_sw {v} (singleton_subset_iff.mpr (Or.inr rfl)) e heG' hmem).elim
    · exact hux.inc_left
    · rw [mem_switchSet_iff_of_isLink hvx] at hmem
      have hxv : x ≠ v := ((hVG' x).mp hxV).2.2
      have he_not : e ∉ sig' := fun heS ↦ by simp [hxv, heS] at hmem
      exact (Set.notMem_empty x (h ▸ ⟨hxV, e, hvx, he_not⟩)).elim
  have hB2 : 2 ≤ (U₁ ∪ V₁).ncard := by
    by_contra hlt
    have hsub : U₁ ∪ V₁ ⊆ V(G) :=
      union_subset (fun x h ↦ ((hVG' x).mp h.1).1) (fun x h ↦ ((hVG' x).mp h.1).1)
    obtain ⟨w, hwV, hwEq⟩ := h1_sing (U₁ ∪ V₁) hsub (hU₁.mono subset_union_left) hlt
    refine hno_block ∅ w hwV fun e he hmem ↦ ?_
    have heS : e ∈ sig' := mem_switchSet_empty_iff.mp hmem
    rcases hclass he with rfl | heG' | ⟨x, hxV, hux⟩ | ⟨x, hxV, hvx⟩
    · exact (hf_even heS).elim
    · exact (hG'_even e heG' heS).elim
    · have hx : x ∈ ({w} : Set α) := hwEq ▸ Or.inl ⟨hxV, e, hux, heS⟩
      exact (mem_singleton_iff.mp hx) ▸ hux.inc_right
    · have hx : x ∈ ({w} : Set α) := hwEq ▸ Or.inr ⟨hxV, e, hvx, heS⟩
      exact (mem_singleton_iff.mp hx) ▸ hvx.inc_right
  have hA2 : 2 ≤ (U₀ ∪ V₀).ncard := by
    by_contra hlt
    have hsub : U₀ ∪ V₀ ⊆ V(G) :=
      union_subset (fun x h ↦ ((hVG' x).mp h.1).1) (fun x h ↦ ((hVG' x).mp h.1).1)
    obtain ⟨w, hwV, hwEq⟩ := h1_sing (U₀ ∪ V₀) hsub (hU₀.mono subset_union_left) hlt
    refine hno_block {u, v} w hwV fun e he hmem ↦ ?_
    rcases hclass he with rfl | heG' | ⟨x, hxV, hux⟩ | ⟨x, hxV, hvx⟩
    · rw [mem_switchSet_iff_of_isLink hf] at hmem
      exact (hf_even (hmem.mpr (by simp))).elim
    · exact (hG'_sw {u, v} subset_rfl e heG' hmem).elim
    · rw [mem_switchSet_iff_of_isLink hux] at hmem
      have hxuv := ((hVG' x).mp hxV).2
      have he_not : e ∉ sig' := fun heS ↦ by simp [hxuv.1, hxuv.2, heS] at hmem
      have hx : x ∈ ({w} : Set α) := hwEq ▸ Or.inl ⟨hxV, e, hux, he_not⟩
      exact (mem_singleton_iff.mp hx) ▸ hux.inc_right
    · rw [mem_switchSet_iff_of_isLink hvx] at hmem
      have hxuv := ((hVG' x).mp hxV).2
      have he_not : e ∉ sig' := fun heS ↦ by simp [hxuv.1, hxuv.2, heS] at hmem
      have hx : x ∈ ({w} : Set α) := hwEq ▸ Or.inr ⟨hxV, e, hvx, he_not⟩
      exact (mem_singleton_iff.mp hx) ▸ hvx.inc_right
  -- Invoke `SignedLift.exists_oddK4Config_or_oddCyclePair`!
  rcases exists_oddK4Config_or_oddCyclePair hG hf_conn hf hf_even hG'_even
      hU₀ hU₁ hV₀ hV₁ hA2 hB2 with hcfg | hpair
  · obtain ⟨cfg⟩ := hcfg
    exact Or.inl (hEq' ▸ cfg.hasIsoMinor_fanoMatroid_dual)
  · exact Or.inr ⟨sig', hEq', hpair⟩

end FiveLeVertsCase

end Matroid
