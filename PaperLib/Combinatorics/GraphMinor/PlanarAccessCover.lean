/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessExhaust

/-!
# Covering Vertices and Edges by Finite 3-Connected Subdivisions

This module builds on `PlanarAccessExhaust` to prove the finite-exhaustion theorems for infinite
locally finite 3-vertex-connected graphs:

1. `exists_base_subdivThreeConn`: every infinite 3-vertex-connected graph contains a finite
   `IsSubdivThreeConn` subgraph (a subdivision of `K₄`).
2. `exists_subdivThreeConn_cover_vertex`: extending any finite `IsSubdivThreeConn` subgraph to
   cover an additional vertex `x : V`.
3. `exists_subdivThreeConn_cover_edge`: extending any finite `IsSubdivThreeConn` subgraph to
   include an additional `G`-edge between two of its vertices.
4. `exists_subdivThreeConn_extend`: extending any finite `IsSubdivThreeConn` subgraph of a locally
   finite 3-vertex-connected graph to cover any prescribed finite set `S : Finset V` and all
   `G`-edges incident to `S`.
-/

@[expose] public section

namespace SimpleGraph

open TauCeti

universe u

section Covering

variable {V : Type u}

/-- Splitting a simple cycle `C : G.Walk a c` closed by `hca : G.Adj c a` at three distinct
vertices `w₀, w₁, w₂ ∈ C.support` yields three internally disjoint simple arcs whose union lies
in `C.support`. -/
lemma exists_three_arc_split [DecidableEq V] {G : SimpleGraph V} {a c : V}
    (C : G.Walk a c) (hC : C.IsPath) (hca : G.Adj c a)
    {w₀ w₁ w₂ : V} (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂)
    (hm0 : w₀ ∈ C.support) (hm1 : w₁ ∈ C.support) (hm2 : w₂ ∈ C.support) :
    ∃ (v₀ v₁ v₂ : V), ({v₀, v₁, v₂} : Finset V) = {w₀, w₁, w₂} ∧
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      ∃ (R01 : G.Walk v₀ v₁) (R12 : G.Walk v₁ v₂) (R20 : G.Walk v₂ v₀),
        R01.IsPath ∧ R12.IsPath ∧ R20.IsPath ∧
        (∀ z ∈ R01.support, z ∈ C.support) ∧
        (∀ z ∈ R12.support, z ∈ C.support) ∧
        (∀ z ∈ R20.support, z ∈ C.support) ∧
        (∀ z ∈ R01.support, z ∈ R12.support → z = v₁) ∧
        (∀ z ∈ R01.support, z ∈ R20.support → z = v₀) ∧
        (∀ z ∈ R12.support, z ∈ R20.support → z = v₂) := by
  have hprefix : ∀ {s t : V} (q : G.Walk s t) {x y : V} (hx : x ∈ q.support)
      (hy : y ∈ (q.takeUntil x hx).support) (hy' : y ∈ q.support),
      (q.takeUntil x hx).takeUntil y hy = q.takeUntil y hy' := by
    intro s t q
    induction q with
    | @nil s =>
      intro x y hx hy hy'
      have hx' : x = s := by simpa using hx
      subst hx'
      have hy'' : y = x := by simpa using hy'
      subst hy''
      rfl
    | @cons s w t hsw q' ih =>
      intro x y hx hy hy'
      by_cases hsx : s = x
      · subst hsx
        simp only [Walk.takeUntil, dite_true, Walk.support_nil, List.mem_singleton] at hy
        subst hy
        simp [Walk.takeUntil]
      · have hx' : x ∈ q'.support := (List.mem_cons.mp hx).resolve_left (Ne.symm hsx)
        have htx : (Walk.cons hsw q').takeUntil x hx =
            Walk.cons hsw (q'.takeUntil x hx') := by simp [Walk.takeUntil, hsx]
        by_cases hsy : s = y
        · subst hsy
          simp [Walk.takeUntil]
        · have hy_in : y ∈ (q'.takeUntil x hx').support := by
            rw [htx, Walk.support_cons, List.mem_cons] at hy
            exact hy.resolve_left (Ne.symm hsy)
          have hy'' : y ∈ q'.support :=
            Walk.support_takeUntil_subset_support q' hx' hy_in
          have hty : (Walk.cons hsw q').takeUntil y hy' =
              Walk.cons hsw (q'.takeUntil y hy'') := by simp [Walk.takeUntil, hsy]
          have hstep : ∀ (r : G.Walk s x) (hr : r = Walk.cons hsw (q'.takeUntil x hx'))
              (hyr : y ∈ r.support),
              r.takeUntil y hyr = Walk.cons hsw ((q'.takeUntil x hx').takeUntil y hy_in) := by
            intro r hr hyr
            subst hr
            simp [Walk.takeUntil, hsy]
          rw [hstep _ htx hy, hty, ih hx' hy_in hy'']
  let T : Finset V := {w₀, w₁, w₂}
  obtain ⟨v₀, hv₀_pre, hv₀T, hfirst0_pre⟩ :=
    exists_first_mem_walk (P := fun z ↦ z ∈ T) (C.takeUntil w₀ hm0) (hC.takeUntil hm0)
      (by simp [T])
  have hv₀ : v₀ ∈ C.support := Walk.support_takeUntil_subset_support C hm0 hv₀_pre
  have hfirst0 : ∀ z ∈ (C.takeUntil v₀ hv₀).support, z ∈ T → z = v₀ := by
    intro z hz hzT
    rw [← hprefix C hm0 hv₀_pre hv₀] at hz
    exact hfirst0_pre z hz hzT
  have hv₀_mem : v₀ ∈ T := hv₀T
  let C₀ : G.Walk a v₀ := C.takeUntil v₀ hv₀
  let Cr₁ : G.Walk v₀ c := C.dropUntil v₀ hv₀
  have hC₀ : C₀.IsPath := hC.takeUntil hv₀
  have hCr₁ : Cr₁.IsPath := hC.dropUntil hv₀
  have hC_spec1 : C₀.append Cr₁ = C := Walk.take_spec C hv₀
  let T₁ : Finset V := T.erase v₀
  have hT₁_sub : ∀ z ∈ T₁, z ∈ Cr₁.support := by
    intro z hz
    have hzne : z ≠ v₀ := (Finset.mem_erase.mp hz).1
    have hzT : z ∈ T := (Finset.mem_erase.mp hz).2
    have hzC : z ∈ C.support := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl <;> assumption
    rw [← hC_spec1, Walk.mem_support_append_iff] at hzC
    rcases hzC with hz0 | hz1
    · exact (hzne (hfirst0 z hz0 hzT)).elim
    · exact hz1
  have hT₁_card : T₁.card = 2 := by
    rw [Finset.card_erase_of_mem hv₀_mem]
    have hT3 : T.card = 3 := by
      simp only [T]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_pair h12]
    omega
  have hT₁_pair : ∃ y₁ y₂ : V, y₁ ≠ y₂ ∧ T₁ = {y₁, y₂} :=
    Finset.card_eq_two.mp hT₁_card
  obtain ⟨y₁, y₂, hy12, hT1_eq⟩ := hT₁_pair
  have hy1_Cr1 : y₁ ∈ Cr₁.support := hT₁_sub y₁ (by simp [hT1_eq])
  have hy2_Cr1 : y₂ ∈ Cr₁.support := hT₁_sub y₂ (by simp [hT1_eq])
  have hord : ∃ (p₁ p₂ : V) (hp₁ : p₁ ∈ Cr₁.support),
      p₁ ≠ p₂ ∧ T₁ = {p₁, p₂} ∧ p₂ ∈ (Cr₁.dropUntil p₁ hp₁).support := by
    have hsp := Walk.take_spec Cr₁ hy1_Cr1
    have hm := hy2_Cr1
    rw [← hsp, Walk.mem_support_append_iff] at hm
    rcases hm with hmL | hmR
    · refine ⟨y₂, y₁, hy2_Cr1, hy12.symm, by rw [hT1_eq, Finset.pair_comm], ?_⟩
      have hsp2 := Walk.take_spec Cr₁ hy2_Cr1
      have h1 := hy1_Cr1
      rw [← hsp2, Walk.mem_support_append_iff] at h1
      rcases h1 with h1L | h1R
      · exfalso
        have heq := hprefix Cr₁ hy1_Cr1 hmL hy2_Cr1
        exact end_notMem_support_takeUntil (Cr₁.takeUntil y₁ hy1_Cr1) (hCr₁.takeUntil hy1_Cr1)
          hmL hy12.symm (heq.symm ▸ h1L)
      · exact h1R
    · exact ⟨y₁, y₂, hy1_Cr1, hy12, hT1_eq, hmR⟩
  obtain ⟨p₁, p₂, hp₁, hp12, hT1_p, hp₂_drop⟩ := hord
  let R01 : G.Walk v₀ p₁ := Cr₁.takeUntil p₁ hp₁
  let Cr₂ : G.Walk p₁ c := Cr₁.dropUntil p₁ hp₁
  let R12 : G.Walk p₁ p₂ := Cr₂.takeUntil p₂ hp₂_drop
  let Ctail : G.Walk p₂ c := Cr₂.dropUntil p₂ hp₂_drop
  let R20 : G.Walk p₂ v₀ := Ctail.append (Walk.cons hca C₀)
  have hR01 : R01.IsPath := hCr₁.takeUntil hp₁
  have hCr₂ : Cr₂.IsPath := hCr₁.dropUntil hp₁
  have hR12 : R12.IsPath := hCr₂.takeUntil hp₂_drop
  have hCtail : Ctail.IsPath := hCr₂.dropUntil hp₂_drop
  have hp1_ne_v0 : v₀ ≠ p₁ := by
    have : p₁ ∈ T₁ := by simp [hT1_p]
    exact (Finset.mem_erase.mp this).1.symm
  have hp2_ne_v0 : v₀ ≠ p₂ := by
    have : p₂ ∈ T₁ := by simp [hT1_p]
    exact (Finset.mem_erase.mp this).1.symm
  have hset_eq : ({v₀, p₁, p₂} : Finset V) = {w₀, w₁, w₂} := by
    have h1 : insert v₀ T₁ = T := Finset.insert_erase hv₀_mem
    rw [hT1_p] at h1
    exact h1
  have hsp_C : C = C₀.append (R01.append (R12.append Ctail)) := by
    have h2 : R12.append Ctail = Cr₂ := Walk.take_spec Cr₂ hp₂_drop
    have h1 : R01.append Cr₂ = Cr₁ := Walk.take_spec Cr₁ hp₁
    rw [h2, h1, hC_spec1]
  have hsplit_dl : ∀ {s t : V} (p : G.Walk s t),
      p.support = p.support.dropLast ++ [t] := by
    intro s t p
    have hne : p.support ≠ [] := Walk.support_ne_nil p
    conv_lhs => rw [← List.dropLast_append_getLast hne, Walk.getLast_support p]
  have hsup_append : ∀ {s t r : V} (p : G.Walk s t) (q : G.Walk t r),
      (p.append q).support = p.support.dropLast ++ q.support := by
    intro s t r p q
    have hq_cons : q.support = t :: q.support.tail := by cases q <;> rfl
    conv_lhs =>
      rw [Walk.support_append, hsplit_dl p, List.append_assoc, List.singleton_append, ← hq_cons]
  have hnd_all : (C₀.support.dropLast ++ (R01.support.dropLast ++
      (R12.support.dropLast ++ Ctail.support))).Nodup := by
    have hnd := hC.support_nodup
    rw [hsp_C, hsup_append, hsup_append, hsup_append] at hnd
    exact hnd
  have hdisj_C0_R01 : ∀ z ∈ C₀.support.dropLast, z ∉ R01.support.dropLast := by
    have h1 := List.nodup_append.mp hnd_all
    exact fun z hz1 hz2 ↦ h1.2.2 z hz1 z (List.mem_append_left _ hz2) rfl
  have hdisj_C0_R12 : ∀ z ∈ C₀.support.dropLast, z ∉ R12.support.dropLast := by
    have h1 := List.nodup_append.mp hnd_all
    exact fun z hz1 hz2 ↦
      h1.2.2 z hz1 z (List.mem_append_right _ (List.mem_append_left _ hz2)) rfl
  have hdisj_C0_tail : ∀ z ∈ C₀.support.dropLast, z ∉ Ctail.support := by
    have h1 := List.nodup_append.mp hnd_all
    exact fun z hz1 hz2 ↦
      h1.2.2 z hz1 z (List.mem_append_right _ (List.mem_append_right _ hz2)) rfl
  have hdisj_R01_R12 : ∀ z ∈ R01.support.dropLast, z ∉ R12.support.dropLast := by
    have h1 := List.nodup_append.mp (List.nodup_append.mp hnd_all).2.1
    exact fun z hz1 hz2 ↦ h1.2.2 z hz1 z (List.mem_append_left _ hz2) rfl
  have hdisj_R01_tail : ∀ z ∈ R01.support.dropLast, z ∉ Ctail.support := by
    have h1 := List.nodup_append.mp (List.nodup_append.mp hnd_all).2.1
    exact fun z hz1 hz2 ↦ h1.2.2 z hz1 z (List.mem_append_right _ hz2) rfl
  have hdisj_R12_tail : ∀ z ∈ R12.support.dropLast, z ∉ Ctail.support := by
    have h1 := List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).2.1).2.1
    exact fun z hz1 hz2 ↦ h1.2.2 z hz1 z hz2 rfl
  have hv0_not_tail : v₀ ∉ Ctail.support :=
    fun hv0t ↦ hdisj_R01_tail v₀ (by
      have hm : v₀ ∈ R01.support := Walk.start_mem_support R01
      rw [hsplit_dl R01, List.mem_append, List.mem_singleton] at hm
      exact hm.resolve_right hp1_ne_v0) hv0t
  have hR20_sup : R20.support = Ctail.support ++ C₀.support := by
    simp only [R20, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hR20 : R20.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [hR20_sup, List.nodup_append]
    refine ⟨hCtail.support_nodup, hC₀.support_nodup, fun z hzt w hw0 heq ↦ ?_⟩
    subst heq
    rw [hsplit_dl C₀, List.mem_append, List.mem_singleton] at hw0
    rcases hw0 with hz0d | hz0v
    · exact hdisj_C0_tail z hz0d hzt
    · rw [hz0v] at hzt; exact hv0_not_tail hzt
  have hR01_sub : ∀ z ∈ R01.support, z ∈ C.support := fun z hz ↦
    Walk.support_dropUntil_subset_support C hv₀ (Walk.support_takeUntil_subset_support Cr₁ hp₁ hz)
  have hR12_sub : ∀ z ∈ R12.support, z ∈ C.support := fun z hz ↦
    Walk.support_dropUntil_subset_support C hv₀
      (Walk.support_dropUntil_subset_support Cr₁ hp₁
        (Walk.support_takeUntil_subset_support Cr₂ hp₂_drop hz))
  have hR20_sub : ∀ z ∈ R20.support, z ∈ C.support := by
    intro z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hzt | hz0
    · exact Walk.support_dropUntil_subset_support C hv₀
        (Walk.support_dropUntil_subset_support Cr₁ hp₁
          (Walk.support_dropUntil_subset_support Cr₂ hp₂_drop hzt))
    · rcases List.mem_cons.mp hz0 with rfl | hz0'
      · exact Walk.end_mem_support C
      · exact Walk.support_takeUntil_subset_support C hv₀ hz0'
  have hR20_mem : ∀ z ∈ R20.support, z ∈ Ctail.support ∨ z ∈ C₀.support := by
    intro z hz
    rw [hR20_sup, List.mem_append] at hz
    exact hz
  refine ⟨v₀, p₁, p₂, hset_eq, hp1_ne_v0, hp2_ne_v0, hp12,
    R01, R12, R20, hR01, hR12, hR20, hR01_sub, hR12_sub, hR20_sub, ?_, ?_, ?_⟩
  · intro z hz1 hz2
    rw [hsplit_dl R01, List.mem_append, List.mem_singleton] at hz1
    rcases hz1 with hz1d | hzp1
    · rw [hsplit_dl R12, List.mem_append, List.mem_singleton] at hz2
      rcases hz2 with hz2d | hzp2
      · exact (hdisj_R01_R12 z hz1d hz2d).elim
      · exact (hdisj_R01_tail p₂ (hzp2 ▸ hz1d) (Walk.start_mem_support Ctail)).elim
    · exact hzp1
  · intro z hz1 hz2
    rcases hR20_mem z hz2 with hzt | hz0
    · rw [hsplit_dl R01, List.mem_append, List.mem_singleton] at hz1
      rcases hz1 with hz1d | hzp1
      · exact (hdisj_R01_tail z hz1d hzt).elim
      · have hp1_dl : p₁ ∈ R12.support.dropLast := by
          have hm : p₁ ∈ R12.support := Walk.start_mem_support R12
          rw [hsplit_dl R12, List.mem_append, List.mem_singleton] at hm
          exact hm.resolve_right hp12
        exact (hdisj_R12_tail p₁ hp1_dl (hzp1 ▸ hzt)).elim
    · rw [hsplit_dl C₀, List.mem_append, List.mem_singleton] at hz0
      rcases hz0 with hz0d | hzv0
      · rw [hsplit_dl R01, List.mem_append, List.mem_singleton] at hz1
        rcases hz1 with hz1d | hzp1
        · exact (hdisj_C0_R01 z hz0d hz1d).elim
        · have hp1_dl : p₁ ∈ R12.support.dropLast := by
            have hm : p₁ ∈ R12.support := Walk.start_mem_support R12
            rw [hsplit_dl R12, List.mem_append, List.mem_singleton] at hm
            exact hm.resolve_right hp12
          exact (hdisj_C0_R12 p₁ (hzp1 ▸ hz0d) hp1_dl).elim
      · exact hzv0
  · intro z hz1 hz2
    rw [hsplit_dl R12, List.mem_append, List.mem_singleton] at hz1
    rcases hz1 with hz1d | hzp2
    · rcases hR20_mem z hz2 with hzt | hz0
      · exact (hdisj_R12_tail z hz1d hzt).elim
      · rw [hsplit_dl C₀, List.mem_append, List.mem_singleton] at hz0
        rcases hz0 with hz0d | hzv0
        · exact (hdisj_C0_R12 z hz0d hz1d).elim
        · have hv0_dl : v₀ ∈ R01.support.dropLast := by
            have hm : v₀ ∈ R01.support := Walk.start_mem_support R01
            rw [hsplit_dl R01, List.mem_append, List.mem_singleton] at hm
            exact hm.resolve_right hp1_ne_v0
          exact (hdisj_R01_R12 v₀ hv0_dl (hzv0 ▸ hz1d)).elim
    · exact hzp2

/-- The complete graph on a 4-element finite set is 3-vertex-connected. -/
lemma isVertexConnected_three_top_of_card_four {W : Finset V} (hcard : W.card = 4) :
    (⊤ : SimpleGraph W).IsVertexConnected 3 := by
  rw [isVertexConnected_three_iff_card]
  refine ⟨by rw [Fintype.card_coe]; omega, fun S hS ↦ ?_⟩
  have hS_le : S.card ≤ 2 := by omega
  have hex : ∃ a : W, a ∉ S := by
    by_contra h
    have hall : ∀ a : W, a ∈ S := fun a ↦ not_not.mp fun ha ↦ h ⟨a, ha⟩
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hSc := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_coe, hcard] at hSc
    omega
  obtain ⟨a, ha⟩ := hex
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨a, ha⟩⟩ }
  by_cases hxy : x = y
  · subst hxy; exact Reachable.refl _
  · exact Adj.reachable (fun h' ↦ hxy (Subtype.ext h'))

/-- Every infinite 3-vertex-connected graph contains a finite `IsSubdivThreeConn` subgraph
(a subdivision of `K₄`). -/
theorem exists_base_subdivThreeConn [Infinite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) :
    ∃ (W : Finset V) (H : SimpleGraph W),
      IsSubdivThreeConn H ∧ H ≤ G.induce (W : Set V) := by
  classical
  have hfirst_step : ∀ {α : Type u} {F : SimpleGraph α} {s t : α},
      F.Walk s t → s ≠ t → ∃ w, F.Adj s w := fun p hne ↦ by
    cases p with
    | nil => exact (hne rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  let a : V := Nonempty.some inferInstance
  obtain ⟨b₀, hb₀⟩ := Infinite.exists_notMem_finset ({a} : Finset V)
  have hb₀a : b₀ ≠ a := by simpa using hb₀
  obtain ⟨p₀⟩ := isVertexReachable_def.mp (h3.isVertexReachable a b₀)
    (by simp : (∅ : Set V).encard < 3) (Set.notMem_empty a) (Set.notMem_empty b₀)
  obtain ⟨⟨b, _⟩, hab_ind⟩ := hfirst_step p₀ (fun h ↦ hb₀a (congrArg Subtype.val h).symm)
  have hab : G.Adj a b := hab_ind
  obtain ⟨c₀, hc₀⟩ := Infinite.exists_notMem_finset ({a, b} : Finset V)
  have hc₀a : c₀ ≠ a := fun h ↦ hc₀ (by simp [h])
  have hc₀b : c₀ ≠ b := fun h ↦ hc₀ (by simp [h])
  have hb_lt3 : ({b} : Set V).encard < 3 := by rw [Set.encard_singleton]; norm_num
  obtain ⟨p₁⟩ := isVertexReachable_def.mp (h3.isVertexReachable a c₀) hb_lt3
    (Set.notMem_singleton_iff.mpr hab.ne) (Set.notMem_singleton_iff.mpr hc₀b)
  obtain ⟨⟨c, hcb⟩, hac_ind⟩ := hfirst_step p₁ (fun h ↦ hc₀a (congrArg Subtype.val h).symm)
  have hac : G.Adj a c := hac_ind
  have hbc_ne : b ≠ c := fun h ↦ hcb (Set.mem_singleton_iff.mpr h.symm)
  have ha_lt3 : ({a} : Set V).encard < 3 := by rw [Set.encard_singleton]; norm_num
  obtain ⟨q_ind⟩ := isVertexReachable_def.mp (h3.isVertexReachable b c) ha_lt3
    (Set.notMem_singleton_iff.mpr hab.ne.symm) (Set.notMem_singleton_iff.mpr hac.ne.symm)
  let q : G.Walk b c := q_ind.toPath.val.map (Embedding.induce ({a} : Set V)ᶜ).toHom
  have hq_path : q.IsPath :=
    q_ind.toPath.property.map (Embedding.induce (G := G) ({a} : Set V)ᶜ).injective
  have ha_nq : a ∉ q.support := by
    intro hm
    have hsup : q.support = q_ind.toPath.val.support.map Subtype.val := Walk.support_map _ _
    obtain ⟨t, _, ht⟩ := List.mem_map.mp (hsup ▸ hm)
    exact t.property (Set.mem_singleton_iff.mpr ht)
  let C : G.Walk a c := Walk.cons hab q
  have hC_path : C.IsPath := Walk.IsPath.cons hq_path ha_nq
  let U : Finset V := C.support.toFinset
  have hU_card : 3 ≤ U.card := by
    have hsub : ({a, b, c} : Finset V) ⊆ U := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [U, List.mem_toFinset]
      rcases hz with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (Walk.start_mem_support q)
      · exact List.mem_cons_of_mem a (Walk.end_mem_support q)
    have hc3 : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
        Finset.card_pair hbc_ne]
    exact hc3 ▸ Finset.card_le_card hsub
  obtain ⟨x, hx_U⟩ := Infinite.exists_notMem_finset U
  obtain ⟨u, P, hu_inj, hu_mem, hP, hPU, hdisj⟩ := h3.exists_fan_infinite hx_U hU_card
  have hu01 : u 0 ≠ u 1 := hu_inj.ne (by decide)
  have hu02 : u 0 ≠ u 2 := hu_inj.ne (by decide)
  have hu12 : u 1 ≠ u 2 := hu_inj.ne (by decide)
  obtain ⟨v₀, v₁, v₂, hvset, hv01, hv02, hv12, R01, R12, R20,
      hR01, hR12, hR20, hR01_C, hR12_C, hR20_C, h01_12, h01_20, h12_20⟩ :=
    exists_three_arc_split C hC_path hac.symm hu01 hu02 hu12
      (List.mem_toFinset.mp (hu_mem 0)) (List.mem_toFinset.mp (hu_mem 1))
      (List.mem_toFinset.mp (hu_mem 2))
  have hex_idx : ∀ v ∈ ({v₀, v₁, v₂} : Finset V), ∃ i : Fin 3, u i = v := by
    intro v hv
    rw [hvset] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hex_idx v₀ (by simp)
  obtain ⟨i₁, hi₁⟩ := hex_idx v₁ (by simp)
  obtain ⟨i₂, hi₂⟩ := hex_idx v₂ (by simp)
  have hi01 : i₀ ≠ i₁ := fun h ↦ hv01 (hi₀.symm.trans (h ▸ hi₁))
  have hi02 : i₀ ≠ i₂ := fun h ↦ hv02 (hi₀.symm.trans (h ▸ hi₂))
  have hi12 : i₁ ≠ i₂ := fun h ↦ hv12 (hi₁.symm.trans (h ▸ hi₂))
  have hcopy_path : ∀ {s t t' : V} (r : G.Walk s t), r.IsPath → (h : t = t') →
      (r.copy rfl h).IsPath := by
    rintro s t _ r hr rfl; exact hr
  let P₀ : G.Walk x v₀ := (P i₀).copy rfl hi₀
  let P₁ : G.Walk x v₁ := (P i₁).copy rfl hi₁
  let P₂ : G.Walk x v₂ := (P i₂).copy rfl hi₂
  have hP₀ : P₀.IsPath := hcopy_path (P i₀) (hP i₀) hi₀
  have hP₁ : P₁.IsPath := hcopy_path (P i₁) (hP i₁) hi₁
  have hP₂ : P₂.IsPath := hcopy_path (P i₂) (hP i₂) hi₂
  have hP0_U : ∀ z ∈ P₀.support, z ∈ U → z = v₀ := fun z hz hU ↦
    (hPU i₀ z (by simpa [P₀] using hz) hU).trans hi₀
  have hP1_U : ∀ z ∈ P₁.support, z ∈ U → z = v₁ := fun z hz hU ↦
    (hPU i₁ z (by simpa [P₁] using hz) hU).trans hi₁
  have hP2_U : ∀ z ∈ P₂.support, z ∈ U → z = v₂ := fun z hz hU ↦
    (hPU i₂ z (by simpa [P₂] using hz) hU).trans hi₂
  have hx_v0 : x ≠ v₀ := fun h ↦ hx_U (h ▸ hi₀ ▸ hu_mem i₀)
  have hx_v1 : x ≠ v₁ := fun h ↦ hx_U (h ▸ hi₁ ▸ hu_mem i₁)
  have hx_v2 : x ≠ v₂ := fun h ↦ hx_U (h ▸ hi₂ ▸ hu_mem i₂)
  -- Build K₄ on W₀ = {x, v₀, v₁, v₂} and subdivide all 6 edges sequentially.
  let W₀ : Finset V := {x, v₀, v₁, v₂}
  have hW₀_card : W₀.card = 4 := by
    simp only [W₀]
    rw [Finset.card_insert_of_notMem (by simp [hx_v0, hx_v1, hx_v2]),
      Finset.card_insert_of_notMem (by simp [hv01, hv02]),
      Finset.card_pair hv12]
  have hH₀ : IsSubdivThreeConn (⊤ : SimpleGraph W₀) :=
    .base (isVertexConnected_three_top_of_card_four hW₀_card)
  let x₀ : W₀ := ⟨x, by simp [W₀]⟩
  let w0 : W₀ := ⟨v₀, by simp [W₀]⟩
  let w1 : W₀ := ⟨v₁, by simp [W₀]⟩
  let w2 : W₀ := ⟨v₂, by simp [W₀]⟩
  have hint_R01 : ∀ z ∈ R01.support, z ∈ W₀ → z = v₀ ∨ z = v₁ := by
    intro z hz hz0
    simp only [W₀, Finset.mem_insert, Finset.mem_singleton] at hz0
    rcases hz0 with hzx | hzv0 | hzv1 | hzv2
    · exact (hx_U (List.mem_toFinset.mpr (hR01_C x (hzx ▸ hz)))).elim
    · exact Or.inl hzv0
    · exact Or.inr hzv1
    · exact (hv12 (h01_12 v₂ (hzv2 ▸ hz) (Walk.end_mem_support R12)).symm).elim
  obtain ⟨W₁, H₁, h01_sub, hmem1, hH₁, hpres1, _, hback1⟩ :=
    exists_subdivEdge_walk hH₀ (a := w0) (b := w1) (fun h' ↦ hv01 (congrArg Subtype.val h'))
      R01 hR01 hint_R01
  have hstep_adj : ∀ {p q : W₀}, p ≠ q → s(p, q) ≠ s(w0, w1) →
      H₁.Adj ⟨p.val, h01_sub p.property⟩ ⟨q.val, h01_sub q.property⟩ :=
          fun {p q} hpq hne ↦ hpres1 p q hpq hne
  have hsne : ∀ {a₁ b₁ a₂ b₂ : W₀}, s(a₁.val, b₁.val) ≠ s(a₂.val, b₂.val) →
      s(a₁, b₁) ≠ s(a₂, b₂) := by
    intro a₁ b₁ a₂ b₂ hne heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hne Sym2.eq_swap
  have h12_adj : H₁.Adj ⟨w1.val, h01_sub w1.property⟩ ⟨w2.val, h01_sub w2.property⟩ :=
    hstep_adj (fun h' ↦ hv12 (congrArg Subtype.val h'))
      (hsne (by simp [w0, w1, w2, hv01.symm, hv02.symm, hv12.symm]))
  have hint_R12 : ∀ z ∈ R12.support, z ∈ W₁ → z = v₁ ∨ z = v₂ := by
    intro z hz hz1
    rw [hmem1] at hz1
    rcases hz1 with hz0 | hzR01
    · simp only [W₀, Finset.mem_insert, Finset.mem_singleton] at hz0
      rcases hz0 with hzx | hzv0 | hzv1 | hzv2
      · exact (hx_U (List.mem_toFinset.mpr (hR12_C x (hzx ▸ hz)))).elim
      · exact (hv01 (h01_12 v₀ (Walk.start_mem_support R01) (hzv0 ▸ hz))).elim
      · exact Or.inl hzv1
      · exact Or.inr hzv2
    · exact Or.inl (h01_12 z hzR01 hz)
  obtain ⟨W₂, H₂, h12_sub, hmem2, hH₂, hpres2, _, hback2⟩ :=
    exists_subdivEdge_walk hH₁ h12_adj R12 hR12 hint_R12
  have h20_adj1 : H₁.Adj ⟨w2.val, h01_sub w2.property⟩ ⟨w0.val, h01_sub w0.property⟩ :=
    hstep_adj (fun h' ↦ hv02.symm (congrArg Subtype.val h'))
      (hsne (by simp [w0, w1, w2, hv02.symm, hv12.symm]))
  have h20_adj2 : H₂.Adj ⟨w2.val, h12_sub (h01_sub w2.property)⟩ ⟨w0.val, h12_sub
      (h01_sub w0.property)⟩ :=
    hpres2 _ _ h20_adj1 (fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hv12 (congrArg Subtype.val h1).symm
      · exact hv01 (congrArg Subtype.val h2))
  have hint_R20 : ∀ z ∈ R20.support, z ∈ W₂ → z = v₂ ∨ z = v₀ := by
    intro z hz hz2
    rw [hmem2, hmem1] at hz2
    rcases hz2 with (hz0 | hzR01) | hzR12
    · simp only [W₀, Finset.mem_insert, Finset.mem_singleton] at hz0
      rcases hz0 with hzx | hzv0 | hzv1 | hzv2
      · exact (hx_U (List.mem_toFinset.mpr (hR20_C x (hzx ▸ hz)))).elim
      · exact Or.inr hzv0
      · exact (hv12 (h12_20 v₁ (Walk.start_mem_support R12) (hzv1 ▸ hz))).elim
      · exact Or.inl hzv2
    · exact Or.inr (h01_20 z hzR01 hz)
    · exact Or.inl (h12_20 z hzR12 hz)
  obtain ⟨W₃, H₃, h23_sub, hmem3, hH₃, hpres3, _, hback3⟩ :=
    exists_subdivEdge_walk hH₂ h20_adj2 R20 hR20 hint_R20
  have hW3_sub_xU : ∀ z ∈ W₃, z = x ∨ z ∈ U := by
    intro z hz
    rw [hmem3, hmem2, hmem1] at hz
    rcases hz with ((hz0 | hz01) | hz12) | hz20
    · simp only [W₀, Finset.mem_insert, Finset.mem_singleton] at hz0
      rcases hz0 with hzx | hzv0 | hzv1 | hzv2
      · exact Or.inl hzx
      · exact Or.inr (hzv0 ▸ List.mem_toFinset.mpr (hR01_C v₀ (Walk.start_mem_support R01)))
      · exact Or.inr (hzv1 ▸ List.mem_toFinset.mpr (hR01_C v₁ (Walk.end_mem_support R01)))
      · exact Or.inr (hzv2 ▸ List.mem_toFinset.mpr (hR12_C v₂ (Walk.end_mem_support R12)))
    · exact Or.inr (List.mem_toFinset.mpr (hR01_C z hz01))
    · exact Or.inr (List.mem_toFinset.mpr (hR12_C z hz12))
    · exact Or.inr (List.mem_toFinset.mpr (hR20_C z hz20))
  have h03_sub : W₀ ⊆ W₃ := h01_sub.trans (h12_sub.trans h23_sub)
  have hlift_x : ∀ (wi : W₀), wi.val ≠ x →
      H₃.Adj ⟨x₀.val, h03_sub x₀.property⟩ ⟨wi.val, h03_sub wi.property⟩ := by
    intro wi hne
    have ha1 : H₁.Adj ⟨x₀.val, h01_sub x₀.property⟩ ⟨wi.val, h01_sub wi.property⟩ :=
      hpres1 x₀ wi (fun h' ↦ hne (congrArg Subtype.val h').symm) (hsne (by
        simp [x₀, w0, w1, hx_v0, hx_v1]))
    have ha2 : H₂.Adj ⟨x₀.val, h12_sub (h01_sub x₀.property)⟩ ⟨wi.val, h12_sub
        (h01_sub wi.property)⟩ :=
      hpres2 _ _ ha1 (fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx_v1 (congrArg Subtype.val h1)
        · exact hx_v2 (congrArg Subtype.val h1))
    exact hpres3 _ _ ha2 (fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hx_v2 (congrArg Subtype.val h1)
      · exact hx_v0 (congrArg Subtype.val h1))
  have hint_P0 : ∀ z ∈ P₀.support, z ∈ W₃ → z = x ∨ z = v₀ := by
    intro z hz hz3
    rcases hW3_sub_xU z hz3 with rfl | hzU
    · exact Or.inl rfl
    · exact Or.inr (hP0_U z hz hzU)
  obtain ⟨W₄, H₄, h34_sub, hmem4, hH₄, hpres4, _, hback4⟩ :=
    exists_subdivEdge_walk hH₃ (hlift_x w0 hx_v0.symm) P₀ hP₀ hint_P0
  have hx1_4 : H₄.Adj ⟨x₀.val, h34_sub (h03_sub x₀.property)⟩ ⟨w1.val, h34_sub
      (h03_sub w1.property)⟩ :=
    hpres4 _ _ (hlift_x w1 hx_v1.symm) (fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hv01 (congrArg Subtype.val h2).symm
      · exact hx_v0 (congrArg Subtype.val h1))
  have hint_P1 : ∀ z ∈ P₁.support, z ∈ W₄ → z = x ∨ z = v₁ := by
    intro z hz hz4
    rw [hmem4] at hz4
    rcases hz4 with hz3 | hzP0
    · rcases hW3_sub_xU z hz3 with rfl | hzU
      · exact Or.inl rfl
      · exact Or.inr (hP1_U z hz hzU)
    · exact Or.inl (hdisj hi01.symm z (by simpa [P₁] using hz) (by simpa [P₀] using hzP0))
  obtain ⟨W₅, H₅, h45_sub, hmem5, hH₅, hpres5, _, hback5⟩ :=
    exists_subdivEdge_walk hH₄ hx1_4 P₁ hP₁ hint_P1
  have hx2_4 : H₄.Adj ⟨x₀.val, h34_sub (h03_sub x₀.property)⟩ ⟨w2.val, h34_sub
      (h03_sub w2.property)⟩ :=
    hpres4 _ _ (hlift_x w2 hx_v2.symm) (fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hv02 (congrArg Subtype.val h2).symm
      · exact hx_v0 (congrArg Subtype.val h1))
  have hx2_5 : H₅.Adj ⟨x₀.val, h45_sub (h34_sub (h03_sub x₀.property))⟩
      ⟨w2.val, h45_sub (h34_sub (h03_sub w2.property))⟩ :=
    hpres5 _ _ hx2_4 (fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hv12 (congrArg Subtype.val h2).symm
      · exact hx_v1 (congrArg Subtype.val h1))
  have hint_P2 : ∀ z ∈ P₂.support, z ∈ W₅ → z = x ∨ z = v₂ := by
    intro z hz hz5
    rw [hmem5, hmem4] at hz5
    rcases hz5 with (hz3 | hzP0) | hzP1
    · rcases hW3_sub_xU z hz3 with rfl | hzU
      · exact Or.inl rfl
      · exact Or.inr (hP2_U z hz hzU)
    · exact Or.inl (hdisj hi02.symm z (by simpa [P₂] using hz) (by simpa [P₀] using hzP0))
    · exact Or.inl (hdisj hi12.symm z (by simpa [P₂] using hz) (by simpa [P₁] using hzP1))
  obtain ⟨W₆, H₆, _, _, hH₆, _, _, hback6⟩ :=
    exists_subdivEdge_walk hH₅ hx2_5 P₂ hP₂ hint_P2
  refine ⟨W₆, H₆, hH₆, fun p q hpq ↦ ?_⟩
  rcases hback6 p q hpq with ⟨hp5, hq5, h5, hne6⟩ | hP2e
  · rcases hback5 ⟨p.val, hp5⟩ ⟨q.val, hq5⟩ h5 with ⟨hp4, hq4, h4, hne5⟩ | hP1e
    · rcases hback4 ⟨p.val, hp4⟩ ⟨q.val, hq4⟩ h4 with ⟨hp3, hq3, h3', hne4⟩ | hP0e
      · rcases hback3 ⟨p.val, hp3⟩ ⟨q.val, hq3⟩ h3' with ⟨hp2, hq2, h2, hne3⟩ | hR20e
        · rcases hback2 ⟨p.val, hp2⟩ ⟨q.val, hq2⟩ h2 with ⟨hp1, hq1, h1, hne2⟩ | hR12e
          · rcases hback1 ⟨p.val, hp1⟩ ⟨q.val, hq1⟩ h1 with ⟨hp0, hq0, h0, hne1⟩ | hR01e
            · exfalso
              have hne : p.val ≠ q.val := fun h ↦ h0 (Subtype.ext h)
              simp only [W₀, Finset.mem_insert, Finset.mem_singleton] at hp0 hq0
              rcases hp0 with hpx | hpv0 | hpv1 | hpv2 <;>
                rcases hq0 with hqx | hqv0 | hqv1 | hqv2
              · exact hne (hpx.trans hqx.symm)
              · exact hne4 (Sym2.eq_iff.mpr (Or.inl ⟨hpx, hqv0⟩))
              · exact hne5 (Sym2.eq_iff.mpr (Or.inl ⟨hpx, hqv1⟩))
              · exact hne6 (Sym2.eq_iff.mpr (Or.inl ⟨hpx, hqv2⟩))
              · exact hne4 (Sym2.eq_iff.mpr (Or.inr ⟨hpv0, hqx⟩))
              · exact hne (hpv0.trans hqv0.symm)
              · exact hne1 (Sym2.eq_iff.mpr (Or.inl ⟨hpv0, hqv1⟩))
              · exact hne3 (Sym2.eq_iff.mpr (Or.inr ⟨hpv0, hqv2⟩))
              · exact hne5 (Sym2.eq_iff.mpr (Or.inr ⟨hpv1, hqx⟩))
              · exact hne1 (Sym2.eq_iff.mpr (Or.inr ⟨hpv1, hqv0⟩))
              · exact hne (hpv1.trans hqv1.symm)
              · exact hne2 (Sym2.eq_iff.mpr (Or.inl ⟨hpv1, hqv2⟩))
              · exact hne6 (Sym2.eq_iff.mpr (Or.inr ⟨hpv2, hqx⟩))
              · exact hne3 (Sym2.eq_iff.mpr (Or.inl ⟨hpv2, hqv0⟩))
              · exact hne2 (Sym2.eq_iff.mpr (Or.inr ⟨hpv2, hqv1⟩))
              · exact hne (hpv2.trans hqv2.symm)
            · change G.Adj p.val q.val; exact Walk.adj_of_mem_edges R01 hR01e
          · change G.Adj p.val q.val; exact Walk.adj_of_mem_edges R12 hR12e
        · change G.Adj p.val q.val; exact Walk.adj_of_mem_edges R20 hR20e
      · change G.Adj p.val q.val; exact Walk.adj_of_mem_edges P₀ hP0e
    · change G.Adj p.val q.val; exact Walk.adj_of_mem_edges P₁ hP1e
  · change G.Adj p.val q.val; exact Walk.adj_of_mem_edges P₂ hP2e

/-- Any finite `IsSubdivThreeConn` subgraph of an infinite 3-vertex-connected graph `G` can be
extended to a finite `IsSubdivThreeConn` subgraph covering a prescribed vertex `x : V`. -/
theorem exists_subdivThreeConn_cover_vertex {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {W : Finset V} {H : SimpleGraph W}
    (h : IsSubdivThreeConn H) (hG : H ≤ G.induce (W : Set V)) (x : V) :
    ∃ (W' : Finset V) (H' : SimpleGraph W'),
      SubgraphExtends H H' ∧ IsSubdivThreeConn H' ∧ H' ≤ G.induce (W' : Set V) ∧ x ∈ W' := by
  classical
  by_cases hxW : x ∈ W
  · exact ⟨W, H, subgraphExtends_refl H, h, hG, hxW⟩
  have hstep : ∀ (n : ℕ) (W : Finset V) (H : SimpleGraph W),
      IsSubdivThreeConn H → H ≤ G.induce (W : Set V) → x ∉ W →
      ∀ (u : Fin 3 → W) (P : ∀ i : Fin 3, G.Walk x (u i).val),
        Function.Injective u →
        (∀ i, (P i).IsPath) →
        (∀ i, ∀ z ∈ (P i).support, z ∈ W → z = (u i).val) →
        (Pairwise fun i j ↦ ∀ z ∈ (P i).support, z ∈ (P j).support → z = x) →
        (∀ (x₀ y₀ : W) (q : H.Walk x₀ y₀),
          ¬ H.HasDegTwo x₀ → ¬ H.HasDegTwo y₀ → q.IsPath →
          (∀ z ∈ q.support, z ≠ x₀ → z ≠ y₀ → H.HasDegTwo z) →
          (∀ i : Fin 3, u i ∈ q.support) → q.length ≤ n) →
        ∃ (W' : Finset V) (H' : SimpleGraph W'),
          SubgraphExtends H H' ∧ IsSubdivThreeConn H' ∧ H' ≤ G.induce (W' : Set V) ∧ x ∈ W' := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro W H h hG hxW u P hu_inj hP hPW hdisj hbound
      by_cases hpair : ∃ i j : Fin 3, i ≠ j ∧ ¬ H.SameBranchPath (u i) (u j)
      · obtain ⟨i, j, hij, hnsbp⟩ := hpair
        let p : G.Walk (u i).val (u j).val := (P i).reverse.append (P j)
        have hp : p.IsPath := isPath_reverse_append_of_inter_eq (P i) (P j) (hP i) (hP j)
          (hdisj hij)
        have hint : ∀ z ∈ p.support, z ∈ W → z = (u i).val ∨ z = (u j).val := by
          intro z hz hzW
          rw [Walk.mem_support_append_iff] at hz
          rcases hz with hz1 | hz2
          · exact Or.inl (hPW i z (List.mem_reverse.mp (Walk.support_reverse (P i) ▸ hz1)) hzW)
          · exact Or.inr (hPW j z hz2 hzW)
        obtain ⟨W', H', hmem', hext', hH', hG', _, _⟩ :=
          exists_attachPath_of_not_sameBranchPath h hG (hu_inj.ne hij) hnsbp p hp hint
        have hxW' : x ∈ W' := (hmem' x).mpr (Or.inr
          ((Walk.mem_support_append_iff _ _).mpr (Or.inr (Walk.start_mem_support (P j)))))
        exact ⟨W', H', hext', hH', hG', hxW'⟩
      · have hall_sbp : ∀ i j : Fin 3, H.SameBranchPath (u i) (u j) := by
          intro i j
          by_cases hij : i = j
          · subst hij; exact sameBranchPath_refl H _
          · by_contra hno; exact hpair ⟨i, j, hij, hno⟩
        by_cases hdeg : ∃ i₀ : Fin 3, H.HasDegTwo (u i₀)
        · obtain ⟨i₀, hdeg0⟩ := hdeg
          obtain ⟨x₀, y₀, q, hx0y0, hx₀, hy₀, hq, hq_int, hu0_q, _⟩ :=
            exists_maximal_branchPath h (sameBranchPath_refl H (u i₀))
          have hu0_x0 : u i₀ ≠ x₀ := fun h' ↦ hx₀ (h' ▸ hdeg0)
          have hu0_y0 : u i₀ ≠ y₀ := fun h' ↦ hy₀ (h' ▸ hdeg0)
          have hall_in_q : ∀ i : Fin 3, u i ∈ q.support := fun i ↦
            mem_support_of_sameBranchPath_internal q hq hx₀ hy₀ hq_int hu0_q hu0_x0 hu0_y0
              (hall_sbp i₀ i)
          have hq_le : q.length ≤ n := hbound x₀ y₀ q hx₀ hy₀ hq hq_int hall_in_q
          have hlen2 : 2 ≤ q.length := by
            cases q with
            | nil => exact (hu0_x0 (by simpa using hu0_q)).elim
            | @cons _ w _ _ q' =>
              cases q' with
              | nil =>
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hu0_q
                rcases hu0_q with rfl | rfl
                · exact (hu0_x0 rfl).elim
                · exact (hu0_y0 rfl).elim
              | cons _ _ => simp
          obtain ⟨a₁, b₁, R, ha₁, ha₁_x₀, ha₁_y₀, hb₁_out, hR_path, hR_int, hnsbp⟩ :=
            exists_branch_chord h3 h hx₀ hy₀ hq hlen2 hq_int
          by_cases hhit : ∃ z ∈ R.support, z ∉ W ∧ ∃ j : Fin 3, z ∈ (P j).support
          · obtain ⟨z₀, hz₀_R, hz₀_nW, j₀, hz₀_Pj0⟩ := hhit
            have hz₀_rev : z₀ ∈ R.reverse.support :=
              Walk.support_reverse R ▸ List.mem_reverse.mpr hz₀_R
            let Rpre : G.Walk b₁.val z₀ := R.reverse.takeUntil z₀ hz₀_rev
            have hRpre_path : Rpre.IsPath := hR_path.reverse.takeUntil hz₀_rev
            obtain ⟨v, hv_pre, ⟨hv_nW, j, hv_Pj⟩, hfirst_v⟩ :=
              exists_first_mem_walk (P := fun z ↦ z ∉ W ∧ ∃ k : Fin 3, z ∈ (P k).support)
                Rpre hRpre_path ⟨hz₀_nW, j₀, hz₀_Pj0⟩
            let R₂ : G.Walk v b₁.val := (Rpre.takeUntil v hv_pre).reverse
            have hR₂_path : R₂.IsPath := (hRpre_path.takeUntil hv_pre).reverse
            have hR₂_sub_pre : ∀ w ∈ R₂.support, w ∈ Rpre.support := fun w hw ↦
              Walk.support_takeUntil_subset_support Rpre hv_pre
                (List.mem_reverse.mp (Walk.support_reverse _ ▸ hw))
            have hR₂_sub_R : ∀ w ∈ R₂.support, w ∈ R.support := fun w hw ↦
              List.mem_reverse.mp (Walk.support_reverse R ▸
                Walk.support_takeUntil_subset_support R.reverse hz₀_rev (hR₂_sub_pre w hw))
            have ha₁_not_R₂ : a₁.val ∉ R₂.support := fun hm ↦
              end_notMem_support_takeUntil R.reverse hR_path.reverse hz₀_rev
                (fun h' ↦ hz₀_nW (h' ▸ a₁.property)) (hR₂_sub_pre a₁.val hm)
            have hR₂_W : ∀ w ∈ R₂.support, w ∈ W → w = b₁.val := fun w hw hwW ↦
              (hR_int w (hR₂_sub_R w hw) hwW).resolve_left (fun h' ↦ ha₁_not_R₂ (h' ▸ hw))
            have hR₂_first : ∀ w ∈ R₂.support, w ∉ W →
                (∃ k : Fin 3, w ∈ (P k).support) → w = v := fun w hw hwW hk ↦
              hfirst_v w (List.mem_reverse.mp (Walk.support_reverse _ ▸ hw)) ⟨hwW, hk⟩
            let Pj_pre : G.Walk x v := (P j).takeUntil v hv_Pj
            have hPj_pre : Pj_pre.IsPath := (hP j).takeUntil hv_Pj
            have hPj_pre_noW : ∀ w ∈ Pj_pre.support, w ∉ W := by
              intro w hw hwW
              have hw_eq : w = (u j).val :=
                hPW j w (Walk.support_takeUntil_subset_support (P j) hv_Pj hw) hwW
              have hw_mem : w ∈ ((P j).takeUntil v hv_Pj).support := hw
              rw [hw_eq] at hw_mem
              exact end_notMem_support_takeUntil (P j) (hP j) hv_Pj
                (fun h' ↦ hv_nW (h' ▸ (u j).property)) hw_mem
            let P_new : G.Walk x b₁.val := Pj_pre.append R₂
            have hP_new_path : P_new.IsPath := by
              have hp0 : (Pj_pre.reverse.reverse.append R₂).IsPath :=
                isPath_reverse_append_of_inter_eq Pj_pre.reverse R₂ hPj_pre.reverse hR₂_path
                  (fun w hw1 hw2 ↦ by
                    have hw1' : w ∈ Pj_pre.support :=
                      List.mem_reverse.mp (Walk.support_reverse Pj_pre ▸ hw1)
                    exact hR₂_first w hw2 (hPj_pre_noW w hw1')
                      ⟨j, Walk.support_takeUntil_subset_support (P j) hv_Pj hw1'⟩)
              simpa [P_new] using hp0
            have hP_new_W : ∀ w ∈ P_new.support, w ∈ W → w = b₁.val := by
              intro w hw hwW
              rw [Walk.mem_support_append_iff] at hw
              rcases hw with hw1 | hw2
              · exact (hPj_pre_noW w hw1 hwW).elim
              · exact hR₂_W w hw2 hwW
            have hP_new_disj : ∀ k : Fin 3, k ≠ j →
                ∀ w ∈ (P k).support, w ∈ P_new.support → w = x := by
              intro k hkj w hwk hwn
              rw [Walk.mem_support_append_iff] at hwn
              rcases hwn with hw1 | hw2
              · exact hdisj hkj w hwk (Walk.support_takeUntil_subset_support (P j) hv_Pj hw1)
              · by_cases hwW : w ∈ W
                · have h1 : w = (u k).val := hPW k w hwk hwW
                  have h2 : w = b₁.val := hR₂_W w hw2 hwW
                  exact (hb₁_out ((Subtype.ext (h2.symm.trans h1)) ▸ hall_in_q k)).elim
                · have hwv : w = v := hR₂_first w hw2 hwW ⟨k, hwk⟩
                  exact hdisj hkj w hwk (hwv ▸ hv_Pj)
            have hex_other : ∃ k₁ k₂ : Fin 3, k₁ ≠ j ∧ k₂ ≠ j ∧ k₁ ≠ k₂ := by
              fin_cases j <;> decide
            obtain ⟨k₁, k₂, hk1j, hk2j, hk12⟩ := hex_other
            have hattach_k : ∀ k : Fin 3, k ≠ j → ¬ H.SameBranchPath (u k) b₁ →
                ∃ (W' : Finset V) (H' : SimpleGraph W'),
                  SubgraphExtends H H' ∧ IsSubdivThreeConn H' ∧
                    H' ≤ G.induce (W' : Set V) ∧ x ∈ W' := by
              intro k hkj hns
              let p : G.Walk (u k).val b₁.val := (P k).reverse.append P_new
              have hp : p.IsPath := isPath_reverse_append_of_inter_eq (P k) P_new (hP k)
                hP_new_path (hP_new_disj k hkj)
              have hint : ∀ z ∈ p.support, z ∈ W → z = (u k).val ∨ z = b₁.val := by
                intro z hz hzW
                rw [Walk.mem_support_append_iff] at hz
                rcases hz with hz1 | hz2
                · exact Or.inl (hPW k z
                    (List.mem_reverse.mp (Walk.support_reverse (P k) ▸ hz1)) hzW)
                · exact Or.inr (hP_new_W z hz2 hzW)
              have hne : u k ≠ b₁ := fun h' ↦ hb₁_out (h' ▸ hall_in_q k)
              obtain ⟨W', H', hmem', hext', hH', hG', _, _⟩ :=
                exists_attachPath_of_not_sameBranchPath h hG hne hns p hp hint
              exact ⟨W', H', hext', hH', hG', (hmem' x).mpr (Or.inr
                ((Walk.mem_support_append_iff _ _).mpr (Or.inr (Walk.start_mem_support P_new))))⟩
            by_cases hs1 : H.SameBranchPath (u k₁) b₁
            · by_cases hs2 : H.SameBranchPath (u k₂) b₁
              · have hndeg_k : ∀ k : Fin 3, H.SameBranchPath (u k) b₁ →
                    ¬ H.HasDegTwo (u k) := by
                  intro k hsk hdk
                  have hkx : u k ≠ x₀ := fun h' ↦ hx₀ (h' ▸ hdk)
                  have hky : u k ≠ y₀ := fun h' ↦ hy₀ (h' ▸ hdk)
                  exact hb₁_out (mem_support_of_sameBranchPath_internal q hq hx₀ hy₀ hq_int
                    (hall_in_q k) hkx hky hsk)
                have hnd1 : ¬ H.HasDegTwo (u k₁) := hndeg_k k₁ hs1
                have hnd2 : ¬ H.HasDegTwo (u k₂) := hndeg_k k₂ hs2
                by_cases hdb : H.HasDegTwo b₁
                · exfalso
                  obtain ⟨x', y', q', hx'y', hx', hy', hq', hq'_int, hb₁_q', _⟩ :=
                    exists_maximal_branchPath h (sameBranchPath_refl H b₁)
                  have hb₁_x' : b₁ ≠ x' := fun h' ↦ hx' (h' ▸ hdb)
                  have hb₁_y' : b₁ ≠ y' := fun h' ↦ hy' (h' ▸ hdb)
                  have hk1_q' : u k₁ ∈ q'.support :=
                    mem_support_of_sameBranchPath_internal q' hq' hx' hy' hq'_int
                      hb₁_q' hb₁_x' hb₁_y' hs1.symm
                  have hk2_q' : u k₂ ∈ q'.support :=
                    mem_support_of_sameBranchPath_internal q' hq' hx' hy' hq'_int
                      hb₁_q' hb₁_x' hb₁_y' hs2.symm
                  have hend_in : ∀ {a₀ b₀ : W} (r : H.Walk a₀ b₀),
                      (∀ z ∈ r.support, z ≠ a₀ → z ≠ b₀ → H.HasDegTwo z) →
                      ∀ w : W, ¬ H.HasDegTwo w → w ∈ r.support → w = a₀ ∨ w = b₀ := by
                    intro a₀ b₀ r hr_int w hw hwm
                    by_cases h1 : w = a₀
                    · exact Or.inl h1
                    · by_cases h2 : w = b₀
                      · exact Or.inr h2
                      · exact (hw (hr_int w hwm h1 h2)).elim
                  have huk12 : u k₁ ≠ u k₂ := hu_inj.ne hk12
                  have hsame_ends : (x' = x₀ ∧ y' = y₀) ∨ (x' = y₀ ∧ y' = x₀) := by
                    rcases hend_in q hq_int (u k₁) hnd1 (hall_in_q k₁) with h1 | h1 <;>
                      rcases hend_in q hq_int (u k₂) hnd2 (hall_in_q k₂) with h2 | h2 <;>
                      rcases hend_in q' hq'_int (u k₁) hnd1 hk1_q' with h3 | h3 <;>
                      rcases hend_in q' hq'_int (u k₂) hnd2 hk2_q' with h4 | h4
                    · exact (huk12 (h1.trans h2.symm)).elim
                    · exact (huk12 (h1.trans h2.symm)).elim
                    · exact (huk12 (h1.trans h2.symm)).elim
                    · exact (huk12 (h1.trans h2.symm)).elim
                    · exact (huk12 (h3.trans h4.symm)).elim
                    · exact Or.inl ⟨h3.symm.trans h1, h4.symm.trans h2⟩
                    · exact Or.inr ⟨h4.symm.trans h2, h3.symm.trans h1⟩
                    · exact (huk12 (h3.trans h4.symm)).elim
                    · exact (huk12 (h3.trans h4.symm)).elim
                    · exact Or.inr ⟨h3.symm.trans h1, h4.symm.trans h2⟩
                    · exact Or.inl ⟨h4.symm.trans h2, h3.symm.trans h1⟩
                    · exact (huk12 (h3.trans h4.symm)).elim
                    · exact (huk12 (h1.trans h2.symm)).elim
                    · exact (huk12 (h1.trans h2.symm)).elim
                    · exact (huk12 (h1.trans h2.symm)).elim
                    · exact (huk12 (h1.trans h2.symm)).elim
                  rcases hsame_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hb₁_out (h.branchPath_eq hx₀ hy₀ hq' hq hq'_int hq_int ▸ hb₁_q')
                  · have hrev := h.branchPath_eq hx₀ hy₀ hq'.reverse hq
                      (fun z hz hzx hzy ↦ hq'_int z
                        (List.mem_reverse.mp (Walk.support_reverse q' ▸ hz)) hzy hzx) hq_int
                    exact hb₁_out (hrev ▸ Walk.support_reverse q' ▸ List.mem_reverse.mpr hb₁_q')
                · let u' : Fin 3 → W := fun idx ↦
                    match idx with
                    | ⟨0, _⟩ => u k₁
                    | ⟨1, _⟩ => u k₂
                    | ⟨2, _⟩ => b₁
                  let P' : ∀ idx : Fin 3, G.Walk x (u' idx).val := fun idx ↦
                    match idx with
                    | ⟨0, _⟩ => P k₁
                    | ⟨1, _⟩ => P k₂
                    | ⟨2, _⟩ => P_new
                  have hu'_inj : Function.Injective u' := by
                    intro a b hab
                    fin_cases a <;> fin_cases b
                    all_goals try rfl
                    · exact (hu_inj.ne hk12 hab).elim
                    · have h' : u k₁ = b₁ := hab
                      exact (hb₁_out (h' ▸ hall_in_q k₁)).elim
                    · exact (hu_inj.ne hk12 hab.symm).elim
                    · have h' : u k₂ = b₁ := hab
                      exact (hb₁_out (h' ▸ hall_in_q k₂)).elim
                    · have h' : u k₁ = b₁ := hab.symm
                      exact (hb₁_out (h' ▸ hall_in_q k₁)).elim
                    · have h' : u k₂ = b₁ := hab.symm
                      exact (hb₁_out (h' ▸ hall_in_q k₂)).elim
                  have hbr' : ∀ idx : Fin 3, ¬ H.HasDegTwo (u' idx) := by
                    intro idx; fin_cases idx
                    · exact hnd1
                    · exact hnd2
                    · exact hdb
                  have hP' : ∀ idx : Fin 3, (P' idx).IsPath := by
                    intro idx; fin_cases idx
                    · exact hP k₁
                    · exact hP k₂
                    · exact hP_new_path
                  have hPW' : ∀ idx : Fin 3, ∀ z ∈ (P' idx).support, z ∈ W → z = (u' idx).val := by
                    intro idx; fin_cases idx
                    · exact hPW k₁
                    · exact hPW k₂
                    · exact hP_new_W
                  have hdisj' : Pairwise fun a b : Fin 3 ↦
                      ∀ z ∈ (P' a).support, z ∈ (P' b).support → z = x := by
                    intro a b hab
                    fin_cases a <;> fin_cases b
                    all_goals try exact (hab rfl).elim
                    · exact hdisj hk12
                    · exact hP_new_disj k₁ hk1j
                    · exact hdisj hk12.symm
                    · exact hP_new_disj k₂ hk2j
                    · exact fun z hz1 hz2 ↦ hP_new_disj k₁ hk1j z hz2 hz1
                    · exact fun z hz1 hz2 ↦ hP_new_disj k₂ hk2j z hz2 hz1
                  obtain ⟨W', H', hxW', hext', hH', hG'⟩ :=
                    exists_attachFanThree h hG hxW hu'_inj hbr' P' hP' hPW' hdisj'
                  exact ⟨W', H', hext', hH', hG', hxW'⟩
              · exact hattach_k k₂ hk2j hs2
            · exact hattach_k k₁ hk1j hs1
          · obtain ⟨W₁, H₁, hsub, hmem1, hpres1, hH₁, hG₁, hlt_split⟩ :=
              attach_branch_chord_splits h hG hx₀ hy₀ hq hq_int ha₁ ha₁_x₀ ha₁_y₀ hb₁_out
                R hR_path hR_int hnsbp
            have hxW₁ : x ∉ W₁ := by
              intro hm
              rcases (hmem1 x).mp hm with hx1 | hxR
              · exact hxW hx1
              · exact hhit ⟨x, hxR, hxW, 0, Walk.start_mem_support (P 0)⟩
            let u₁ : Fin 3 → W₁ := fun i ↦ ⟨(u i).val, hsub (u i).property⟩
            have hu₁_inj : Function.Injective u₁ :=
              fun a b hab ↦ hu_inj (Subtype.ext (by rw [Subtype.ext_iff] at hab; exact hab))
            have hPW₁ : ∀ i : Fin 3, ∀ z ∈ (P i).support, z ∈ W₁ → z = (u₁ i).val := by
              intro i z hz hz1
              rcases (hmem1 z).mp hz1 with hzW | hzR
              · exact hPW i z hz hzW
              · by_cases hzW : z ∈ W
                · exact hPW i z hz hzW
                · exact (hhit ⟨z, hzR, hzW, i, hz⟩).elim
            have hbound₁ : ∀ (x₁ y₁ : W₁) (q₁ : H₁.Walk x₁ y₁),
                ¬ H₁.HasDegTwo x₁ → ¬ H₁.HasDegTwo y₁ → q₁.IsPath →
                (∀ z ∈ q₁.support, z ≠ x₁ → z ≠ y₁ → H₁.HasDegTwo z) →
                (∀ i : Fin 3, u₁ i ∈ q₁.support) → q₁.length ≤ q.length - 1 := by
              intro x₁ y₁ q₁ hx1 hy1 hq1 hq1_int hall1
              have hlt := hlt_split (u 0) (u 1) (hu_inj.ne (by decide))
                (hall_in_q 0) (hall_in_q 1) x₁ y₁ q₁ hx1 hy1 hq1 hq1_int (hall1 0) (hall1 1)
              omega
            obtain ⟨W', H', hext₁, hH', hG', hxW'⟩ :=
              ih (q.length - 1) (by omega) W₁ H₁ hH₁ hG₁ hxW₁ u₁ P hu₁_inj hP hPW₁ hdisj hbound₁
            exact ⟨W', H', SubgraphExtends.trans ⟨hsub, hpres1⟩ hext₁, hH', hG', hxW'⟩
        · have hbr : ∀ i : Fin 3, ¬ H.HasDegTwo (u i) := fun i hi ↦ hdeg ⟨i, hi⟩
          obtain ⟨W', H', hxW', hext', hH', hG'⟩ :=
            exists_attachFanThree h hG hxW hu_inj hbr P hP hPW hdisj
          exact ⟨W', H', hext', hH', hG', hxW'⟩
  have hW3 : 3 ≤ W.card := by
    have h4 := h.four_le_card_branch
    have hle : (Finset.univ.filter fun v : W ↦ 3 ≤ H.degree v).card ≤ Fintype.card W :=
      Finset.card_le_univ _
    rw [Fintype.card_coe] at hle
    omega
  obtain ⟨uV, P, huV_inj, huV_mem, hP, hPW, hdisj⟩ := h3.exists_fan_infinite hxW hW3
  let u : Fin 3 → W := fun i ↦ ⟨uV i, huV_mem i⟩
  have hu_inj : Function.Injective u :=
    fun a b hab ↦ huV_inj (by rw [Subtype.ext_iff] at hab; exact hab)
  have hbound0 : ∀ (x₀ y₀ : W) (q : H.Walk x₀ y₀),
      ¬ H.HasDegTwo x₀ → ¬ H.HasDegTwo y₀ → q.IsPath →
      (∀ z ∈ q.support, z ≠ x₀ → z ≠ y₀ → H.HasDegTwo z) →
      (∀ i : Fin 3, u i ∈ q.support) → q.length ≤ W.card := by
    intro x₀ y₀ q _ _ hq _ _
    have hl : q.support.length ≤ Fintype.card W := hq.support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_coe] at hl
    omega
  exact hstep W.card W H h hG hxW u P hu_inj hP hPW hdisj hbound0

/-- Any finite `IsSubdivThreeConn` subgraph of a 3-vertex-connected graph `G` can be extended to a
finite `IsSubdivThreeConn` subgraph containing a prescribed `G`-edge between two of its
vertices. -/
theorem exists_subdivThreeConn_cover_edge {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {W : Finset V} {H : SimpleGraph W}
    (h : IsSubdivThreeConn H) (hG : H ≤ G.induce (W : Set V))
    {a b : W} (hab : G.Adj a.val b.val) :
    ∃ (W' : Finset V) (H' : SimpleGraph W') (hext : SubgraphExtends H H'),
      IsSubdivThreeConn H' ∧ H' ≤ G.induce (W' : Set V) ∧
      H'.Adj ⟨a.val, hext.1 a.property⟩ ⟨b.val, hext.1 b.property⟩ := by
  classical
  have hstep : ∀ (n : ℕ) (W : Finset V) (H : SimpleGraph W),
      IsSubdivThreeConn H → H ≤ G.induce (W : Set V) →
      ∀ (a b : W), G.Adj a.val b.val →
      (∀ (x₀ y₀ : W) (q : H.Walk x₀ y₀),
        ¬ H.HasDegTwo x₀ → ¬ H.HasDegTwo y₀ → q.IsPath →
        (∀ z ∈ q.support, z ≠ x₀ → z ≠ y₀ → H.HasDegTwo z) →
        a ∈ q.support → b ∈ q.support → q.length ≤ n) →
      ∃ (W' : Finset V) (H' : SimpleGraph W') (hext : SubgraphExtends H H'),
        IsSubdivThreeConn H' ∧ H' ≤ G.induce (W' : Set V) ∧
        H'.Adj ⟨a.val, hext.1 a.property⟩ ⟨b.val, hext.1 b.property⟩ := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro W H h hG a b hab hbound
      by_cases hH_ab : H.Adj a b
      · exact ⟨W, H, subgraphExtends_refl H, h, hG, hH_ab⟩
      · have hab_ne : a ≠ b := fun h' ↦ hab.ne (congrArg Subtype.val h')
        by_cases hsbp : H.SameBranchPath a b
        · obtain ⟨r, hr_path, hr_int⟩ := hsbp
          have hex_c : ∃ c : W, c ∈ r.support ∧ c ≠ a ∧ c ≠ b ∧ H.HasDegTwo c := by
            cases r with
            | nil => exact (hab_ne rfl).elim
            | @cons _ w _ haw r' =>
              cases r' with
              | nil => exact (hH_ab haw).elim
              | @cons _ w₂ _ hww₂ r'' =>
                have hr' := (Walk.cons_isPath_iff haw _).mp hr_path
                have hr'' := (Walk.cons_isPath_iff hww₂ _).mp hr'.1
                have hw_mem : w ∈ (Walk.cons haw (Walk.cons hww₂ r'')).support :=
                  List.mem_cons_of_mem a List.mem_cons_self
                have hwa : w ≠ a := haw.ne.symm
                have hwb : w ≠ b := fun h' ↦ hr''.2 (h' ▸ Walk.end_mem_support r'')
                exact ⟨w, hw_mem, hwa, hwb, hr_int w hw_mem hwa hwb⟩
          obtain ⟨c, hc_r, hca, hcb, hc_deg⟩ := hex_c
          obtain ⟨x₀, y₀, q, _, hx₀, hy₀, hq, hq_int, hc_q, _⟩ :=
            exists_maximal_branchPath h (sameBranchPath_refl H c)
          have hc_x0 : c ≠ x₀ := fun h' ↦ hx₀ (h' ▸ hc_deg)
          have hc_y0 : c ≠ y₀ := fun h' ↦ hy₀ (h' ▸ hc_deg)
          have ha_q : a ∈ q.support :=
            mem_support_of_sameBranchPath_internal q hq hx₀ hy₀ hq_int hc_q hc_x0 hc_y0
              (sameBranchPath_of_mem_support_of_branchPath r hr_path hr_int hc_r
                (Walk.start_mem_support r))
          have hb_q : b ∈ q.support :=
            mem_support_of_sameBranchPath_internal q hq hx₀ hy₀ hq_int hc_q hc_x0 hc_y0
              (sameBranchPath_of_mem_support_of_branchPath r hr_path hr_int hc_r
                (Walk.end_mem_support r))
          have hq_le : q.length ≤ n := hbound x₀ y₀ q hx₀ hy₀ hq hq_int ha_q hb_q
          have hlen2 : 2 ≤ q.length := by
            cases q with
            | nil => exact (hc_x0 (by simpa using hc_q)).elim
            | @cons _ w _ _ q' =>
              cases q' with
              | nil =>
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hc_q
                rcases hc_q with rfl | rfl
                · exact (hc_x0 rfl).elim
                · exact (hc_y0 rfl).elim
              | cons _ _ => simp
          obtain ⟨a₁, b₁, R, ha₁, ha₁_x₀, ha₁_y₀, hb₁_out, hR_path, hR_int, hnsbp⟩ :=
            exists_branch_chord h3 h hx₀ hy₀ hq hlen2 hq_int
          obtain ⟨W₁, H₁, hsub, _, hpres1, hH₁, hG₁, hlt_split⟩ :=
            attach_branch_chord_splits h hG hx₀ hy₀ hq hq_int ha₁ ha₁_x₀ ha₁_y₀ hb₁_out
              R hR_path hR_int hnsbp
          have hbound₁ : ∀ (x₁ y₁ : W₁) (q₁ : H₁.Walk x₁ y₁),
              ¬ H₁.HasDegTwo x₁ → ¬ H₁.HasDegTwo y₁ → q₁.IsPath →
              (∀ z ∈ q₁.support, z ≠ x₁ → z ≠ y₁ → H₁.HasDegTwo z) →
              ⟨a.val, hsub a.property⟩ ∈ q₁.support → ⟨b.val, hsub b.property⟩ ∈ q₁.support →
              q₁.length ≤ q.length - 1 := by
            intro x₁ y₁ q₁ hx1 hy1 hq1 hq1_int ha1 hb1
            have hlt := hlt_split a b hab_ne ha_q hb_q x₁ y₁ q₁ hx1 hy1 hq1 hq1_int ha1 hb1
            omega
          obtain ⟨W', H', hext₁, hH', hG', hadj'⟩ :=
            ih (q.length - 1) (by omega) W₁ H₁ hH₁ hG₁
              ⟨a.val, hsub a.property⟩ ⟨b.val, hsub b.property⟩ hab hbound₁
          exact ⟨W', H', SubgraphExtends.trans ⟨hsub, hpres1⟩ hext₁, hH', hG', hadj'⟩
        · let p : G.Walk a.val b.val := Walk.cons hab Walk.nil
          have hp : p.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne])
          have hint : ∀ z ∈ p.support, z ∈ W → z = a.val ∨ z = b.val := by
            intro z hz _
            simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hz
            exact hz
          obtain ⟨W', H', _, hext', hH', hG', hedges', _⟩ :=
            exists_attachPath_of_not_sameBranchPath h hG hab_ne hsbp p hp hint
          exact ⟨W', H', hext', hH', hG', hedges' _ _ List.mem_cons_self⟩
  have hbound0 : ∀ (x₀ y₀ : W) (q : H.Walk x₀ y₀),
      ¬ H.HasDegTwo x₀ → ¬ H.HasDegTwo y₀ → q.IsPath →
      (∀ z ∈ q.support, z ≠ x₀ → z ≠ y₀ → H.HasDegTwo z) →
      a ∈ q.support → b ∈ q.support → q.length ≤ W.card := by
    intro x₀ y₀ q _ _ hq _ _ _
    have hl : q.support.length ≤ Fintype.card W := hq.support_nodup.length_le_card
    rw [Walk.length_support, Fintype.card_coe] at hl
    omega
  exact hstep W.card W H h hG a b hab hbound0

/-- Any finite `IsSubdivThreeConn` subgraph `(W₀, H₀)` of an infinite locally finite
3-vertex-connected graph `G` can be extended to a finite `IsSubdivThreeConn` subgraph `(W, H)`
covering a prescribed finite vertex set `S` together with all `G`-edges incident to `S`. -/
theorem exists_subdivThreeConn_extend {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {W₀ : Finset V} {H₀ : SimpleGraph W₀}
    (h₀ : IsSubdivThreeConn H₀) (hG₀ : H₀ ≤ G.induce (W₀ : Set V)) (S : Finset V) :
    ∃ (W : Finset V) (H : SimpleGraph W),
      SubgraphExtends H₀ H ∧ IsSubdivThreeConn H ∧ H ≤ G.induce (W : Set V) ∧ S ⊆ W ∧
      ∀ (u : W) (v : V), u.val ∈ S → G.Adj u.val v →
        ∃ hv : v ∈ W, H.Adj u ⟨v, hv⟩ := by
  classical
  let T : Finset V := S ∪ S.biUnion (fun v ↦ G.neighborFinset v)
  have hcover_set : ∀ (A : Finset V),
      ∃ (W₁ : Finset V) (H₁ : SimpleGraph W₁),
        SubgraphExtends H₀ H₁ ∧ IsSubdivThreeConn H₁ ∧ H₁ ≤ G.induce (W₁ : Set V) ∧ A ⊆ W₁ := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨W₀, H₀, subgraphExtends_refl H₀, h₀, hG₀, Finset.empty_subset _⟩
    | @insert x A _ ih =>
      obtain ⟨W₁, H₁, hext₁, hH₁, hG₁, hA⟩ := ih
      obtain ⟨W₂, H₂, hext₂, hH₂, hG₂, hxW₂⟩ :=
        exists_subdivThreeConn_cover_vertex h3 hH₁ hG₁ x
      refine ⟨W₂, H₂, SubgraphExtends.trans hext₁ hext₂, hH₂, hG₂, ?_⟩
      exact Finset.insert_subset hxW₂ (hA.trans hext₂.1)
  obtain ⟨W₁, H₁, hext₁, hH₁, hG₁, hT⟩ := hcover_set T
  let E : Finset (W₁ × W₁) :=
    (Finset.univ.product Finset.univ).filter fun p ↦ G.Adj p.1.val p.2.val
  have hcover_edges : ∀ (F : Finset (W₁ × W₁)),
      (∀ p ∈ F, G.Adj p.1.val p.2.val) →
      ∃ (W : Finset V) (H : SimpleGraph W) (hext : SubgraphExtends H₁ H),
        IsSubdivThreeConn H ∧ H ≤ G.induce (W : Set V) ∧
        ∀ p ∈ F, H.Adj ⟨p.1.val, hext.1 p.1.property⟩ ⟨p.2.val, hext.1 p.2.property⟩ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨W₁, H₁, subgraphExtends_refl H₁, hH₁, hG₁, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    | @insert e F _ ih =>
      intro hF
      obtain ⟨W₂, H₂, hext₂, hH₂, hG₂, hprev⟩ :=
        ih (fun p hp ↦ hF p (Finset.mem_insert_of_mem hp))
      have he_adj : G.Adj e.1.val e.2.val := hF e (Finset.mem_insert_self e F)
      obtain ⟨W₃, H₃, hext₃, hH₃, hG₃, he_H3⟩ :=
        exists_subdivThreeConn_cover_edge h3 hH₂ hG₂
          (a := ⟨e.1.val, hext₂.1 e.1.property⟩) (b := ⟨e.2.val, hext₂.1 e.2.property⟩) he_adj
      refine ⟨W₃, H₃, SubgraphExtends.trans hext₂ hext₃, hH₃, hG₃, fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact he_H3
      · exact hext₃.2 _ _ (hprev p hp')
  obtain ⟨W, H, hext₂, hH, hG, hE_adj⟩ :=
    hcover_edges E (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hext : SubgraphExtends H₀ H := SubgraphExtends.trans hext₁ hext₂
  have hSW₁ : S ⊆ W₁ := Finset.subset_union_left.trans hT
  refine ⟨W, H, hext, hH, hG, hSW₁.trans hext₂.1, fun u v huS huv ↦ ?_⟩
  have huW₁ : u.val ∈ W₁ := hSW₁ huS
  have hvT : v ∈ T := Finset.mem_union_right S
    (Finset.mem_biUnion.mpr ⟨u.val, huS, (mem_neighborFinset G u.val v).mpr huv⟩)
  have hvW₁ : v ∈ W₁ := hT hvT
  have hpE : (⟨u.val, huW₁⟩, ⟨v, hvW₁⟩) ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv⟩
  exact ⟨hext₂.1 hvW₁, hE_adj _ hpE⟩

end Covering

end SimpleGraph
