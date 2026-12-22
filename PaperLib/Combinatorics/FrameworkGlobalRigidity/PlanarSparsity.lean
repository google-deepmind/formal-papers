module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Kuratowski--Wagner Transfer and Combinatorial Planar Sparsity

This module establishes the purely combinatorial graph-minor ingredients for Gluck's sphere
triangulation generic $3$-rigidity theorem without any topological embedding theory:

1. **Kuratowski-to-Wagner planarity transfer
   (`SimpleGraph.isWagnerPlanar_of_not_isTopologicalMinor`)**:
   Every graph excluding $K_5$ and $K_{3,3}$ as topological minors excludes them as graph minors:
   $K_{3,3}$ is $3$-regular (covered by the subcubic minor-topological equivalence), while any
   $K_5$-minor branch set either admits a $4$-star to its four neighbor attachments (assembling a
   $K_5$ topological minor) or splits into two adjacent connected halves each carrying two
   attachments (assembling a $K_{3,3}$ minor).
2. **Combinatorial Euler bound (`SimpleGraph.IsWagnerPlanar.ncard_edgeSet_add_six_le`)**:
   Every finite Wagner-planar graph on $|V| \ge 3$ vertices satisfies $|E_G| + 6 \le 3|V|$.
3. **Contractible-edge existence (`SimpleGraph.IsWagnerPlanar.exists_contractible_edge`)**:
   Every finite maximal Wagner-planar graph on $|V| \ge 5$ vertices has an edge $uv$ with exactly
   two common neighbors whose contraction remains maximal Wagner-planar.

## Main declarations

* `SimpleGraph.isWagnerPlanar_of_not_isTopologicalMinor`
* `SimpleGraph.IsWagnerPlanar.ncard_edgeSet_add_six_le`
* `SimpleGraph.IsWagnerPlanar.exists_contractible_edge`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Kuratowski-to-Wagner planarity transfer -/

section KuratowskiToWagner

variable {V : Type*}

private lemma exists_first_hit [DecidableEq V] {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (P : V → Prop) (h : ∃ x ∈ p.support, P x) :
    ∃ (c : V) (hc : c ∈ p.support), P c ∧ ∀ y ∈ (p.takeUntil c hc).support, P y → y = c := by
  induction p with
  | @nil u =>
    rcases h with ⟨x, hx, hPx⟩
    rw [Walk.mem_support_nil_iff] at hx
    subst hx
    refine ⟨x, Walk.start_mem_support _, hPx, fun y hy _ ↦ ?_⟩
    simpa using hy
  | @cons u v w hadj q ih =>
    by_cases hPu : P u
    · refine ⟨u, Walk.start_mem_support _, hPu, fun y hy _ ↦ ?_⟩
      rw [Walk.takeUntil_first] at hy
      exact Walk.mem_support_nil_iff.mp hy
    · rcases h with ⟨x, hx, hPx⟩
      rw [Walk.support_cons, List.mem_cons] at hx
      have hxq : x ∈ q.support := hx.resolve_left fun hxu ↦ hPu (hxu ▸ hPx)
      obtain ⟨c, hc_q, hPc, hfirst⟩ := ih ⟨x, hxq, hPx⟩
      have huc : u ≠ c := fun huc ↦ hPu (huc ▸ hPc)
      have hc_p : c ∈ (Walk.cons hadj q).support := List.mem_of_mem_tail hc_q
      refine ⟨c, hc_p, hPc, fun y hy hPy ↦ ?_⟩
      rw [Walk.takeUntil_cons hc_q huc hadj, Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy_q
      · exact False.elim (hPu hPy)
      · exact hfirst y hy_q hPy

private lemma reachable_induce_of_walk_support_subset {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S) :
    (G.induce S).Reachable ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩ := by
  induction p with
  | nil => exact .refl _
  | @cons u v w hadj q ih =>
    have hu : u ∈ S := hp u (Walk.start_mem_support _)
    have hv : v ∈ S := hp v (List.mem_cons_of_mem u (Walk.start_mem_support q))
    have hq : ∀ z ∈ q.support, z ∈ S := fun z hz ↦ hp z (List.mem_cons_of_mem u hz)
    have hstep : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    exact hstep.reachable.trans (ih hq)

private lemma mem_support_map_induce {G : SimpleGraph V} {B : Set V}
    {a b : ↥B} (p : (G.induce B).Walk a b) {z : V}
    (hz : z ∈ (p.map (Embedding.induce B).toHom).support) :
    ∃ y : ↥B, y ∈ p.support ∧ y.val = z := by
  rw [Walk.support_map] at hz
  exact List.mem_map.mp hz

private lemma mem_dropLast_support_of_isPath {G : SimpleGraph V} {x y z : V} {q : G.Walk x y}
    (hq : q.IsPath) (hz : z ∈ q.support.dropLast) : z ∈ q.support ∧ z ≠ y := by
  refine ⟨List.mem_of_mem_dropLast hz, fun hzy ↦ ?_⟩
  have hnodup : q.support.Nodup := hq.support_nodup
  have hconcat : q.support.dropLast ++ [y] = q.support := by
    have hlast := Walk.getLast_support q
    have happ := List.dropLast_append_getLast (Walk.support_ne_nil q)
    rwa [hlast] at happ
  rw [← hconcat, List.nodup_append'] at hnodup
  exact hnodup.2.2 hz (hzy ▸ List.mem_singleton.mpr rfl)

private lemma isPath_append_edge_reverse {G : SimpleGraph V} {B₁ B₂ : Set V}
    (hdisj : Disjoint B₁ B₂) {c₁ x₁ c₂ x₂ : V}
    {q₁ : G.Walk c₁ x₁} {q₂ : G.Walk c₂ x₂} (hadj : G.Adj x₁ x₂)
    (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hB₁ : ∀ z ∈ q₁.support, z ∈ B₁) (hB₂ : ∀ z ∈ q₂.support, z ∈ B₂) :
    (q₁.append (Walk.cons hadj q₂.reverse)).IsPath := by
  have hdisj_left := Set.disjoint_left.mp hdisj
  have hrhs_path : (Walk.cons hadj q₂.reverse).IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hq₂.reverse, fun hx₁_mem ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hx₁_mem
    exact hdisj_left (hB₁ x₁ q₁.end_mem_support) (hB₂ x₁ hx₁_mem)
  rw [Walk.isPath_append']
  refine ⟨hq₁.dropLast, hrhs_path, fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨hz₁_supp, hz_ne_x₁⟩ := mem_dropLast_support_of_isPath hq₁ hz₁
  rw [Walk.support_cons, List.mem_cons] at hz₂
  rcases hz₂ with rfl | hz₂_rev
  · exact hz_ne_x₁ rfl
  · rw [Walk.support_reverse, List.mem_reverse] at hz₂_rev
    exact hdisj_left (hB₁ z hz₁_supp) (hB₂ z hz₂_rev)

private lemma exists_center_paths_induce_fin3 {G : SimpleGraph V} {B : Set V}
    (hconn : (G.induce B).Connected) (y : Fin 3 → ↥B) :
    ∃ (c : ↥B) (r : ∀ i : Fin 3, (G.induce B).Walk c (y i)),
      (∀ i, (r i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ z, z ∈ (r i).support → z ∈ (r j).support → z = c := by
  classical
  obtain ⟨w₀₁⟩ := hconn.preconnected (y 0) (y 1)
  let p₀₁ := w₀₁.bypass
  have hp₀₁ : p₀₁.IsPath := w₀₁.bypass_isPath
  obtain ⟨w₂₀⟩ := hconn.preconnected (y 2) (y 0)
  let p₂₀ := w₂₀.bypass
  have hp₂₀ : p₂₀.IsPath := w₂₀.bypass_isPath
  obtain ⟨c₀, hc₀_p₂₀, hc₀_p₀₁, hfirst⟩ :=
    exists_first_hit p₂₀ (fun a ↦ a ∈ p₀₁.support)
      ⟨y 0, Walk.end_mem_support _, Walk.start_mem_support _⟩
  let r : ∀ i : Fin 3, (G.induce B).Walk c₀ (y i)
    | 0 => (p₀₁.takeUntil c₀ hc₀_p₀₁).reverse
    | 1 => p₀₁.dropUntil c₀ hc₀_p₀₁
    | 2 => (p₂₀.takeUntil c₀ hc₀_p₂₀).reverse
  have hr_path : ∀ i : Fin 3, (r i).IsPath
    | 0 => (hp₀₁.takeUntil hc₀_p₀₁).reverse
    | 1 => hp₀₁.dropUntil hc₀_p₀₁
    | 2 => (hp₂₀.takeUntil hc₀_p₂₀).reverse
  have hd01 : ∀ a : ↥B, a ∈ (r 0).support → a ∈ (r 1).support → a = c₀ := by
    intro a ha₀ ha₁
    rw [Walk.support_reverse, List.mem_reverse] at ha₀
    by_contra hne
    have hp_app : ((p₀₁.takeUntil c₀ hc₀_p₀₁).append (p₀₁.dropUntil c₀ hc₀_p₀₁)).IsPath :=
      (p₀₁.take_spec hc₀_p₀₁).symm ▸ hp₀₁
    exact (hp_app.ne_of_mem_support_of_append hne ha₀ ha₁) rfl
  have hd02 : ∀ a : ↥B, a ∈ (r 0).support → a ∈ (r 2).support → a = c₀ := by
    intro a ha₀ ha₂
    rw [Walk.support_reverse, List.mem_reverse] at ha₀ ha₂
    exact hfirst a ha₂ (p₀₁.support_takeUntil_subset_support hc₀_p₀₁ ha₀)
  have hd12 : ∀ a : ↥B, a ∈ (r 1).support → a ∈ (r 2).support → a = c₀ := by
    intro a ha₁ ha₂
    rw [Walk.support_reverse, List.mem_reverse] at ha₂
    exact hfirst a ha₂ (p₀₁.support_dropUntil_subset_support hc₀_p₀₁ ha₁)
  refine ⟨c₀, r, hr_path, fun i j hij a ha₁ ha₂ ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hd01 a ha₁ ha₂
  · exact hd02 a ha₁ ha₂
  · exact hd01 a ha₂ ha₁
  · exact absurd rfl hij
  · exact hd12 a ha₁ ha₂
  · exact hd02 a ha₂ ha₁
  · exact hd12 a ha₂ ha₁
  · exact absurd rfl hij

private lemma exists_star_or_split_fin4 {G : SimpleGraph V} {B : Set V}
    (hconn : (G.induce B).Connected) (y : Fin 4 → V) (hy : ∀ i, y i ∈ B) :
    (∃ (c : V), c ∈ B ∧ ∃ q : ∀ i : Fin 4, G.Walk c (y i),
        (∀ i, (q i).IsPath) ∧
        (∀ i z, z ∈ (q i).support → z ∈ B) ∧
        ∀ i j, i ≠ j → ∀ z, z ∈ (q i).support → z ∈ (q j).support → z = c) ∨
      (∃ (S₁ S₂ : Set V), S₁ ⊆ B ∧ S₂ ⊆ B ∧ Disjoint S₁ S₂ ∧
        (G.induce S₁).Connected ∧ (G.induce S₂).Connected ∧
        (∃ a ∈ S₁, ∃ b ∈ S₂, G.Adj a b) ∧
        ∃ e : Fin 4 ≃ Fin 4,
          y (e 0) ∈ S₁ ∧ y (e 1) ∈ S₁ ∧ y (e 2) ∈ S₂ ∧ y (e 3) ∈ S₂) := by
  classical
  let yB : Fin 4 → ↥B := fun i ↦ ⟨y i, hy i⟩
  obtain ⟨c₁, r, hr_path, hr_disj⟩ :=
    exists_center_paths_induce_fin3 hconn (fun i : Fin 3 ↦ yB i.castSucc)
  obtain ⟨w₃⟩ := hconn.preconnected (yB 3) c₁
  let p₃ := w₃.bypass
  have hp₃ : p₃.IsPath := w₃.bypass_isPath
  let hitPred : ↥B → Prop := fun a ↦ ∃ k : Fin 3, a ∈ (r k).support
  obtain ⟨c₂, hc₂_p₃, ⟨k, hc₂_rk⟩, hfirst⟩ :=
    exists_first_hit p₃ hitPred ⟨c₁, Walk.end_mem_support _, 0, Walk.start_mem_support _⟩
  let q₃ : (G.induce B).Walk (yB 3) c₂ := p₃.takeUntil c₂ hc₂_p₃
  have hq₃_path : q₃.IsPath := hp₃.takeUntil hc₂_p₃
  by_cases hceq : c₂ = c₁
  · left
    let r₄ : ∀ i : Fin 4, (G.induce B).Walk c₁ (yB i) := fun i ↦
      if h : i.val < 3 then
        (r ⟨i.val, h⟩).copy rfl (by simp [yB])
      else
        (q₃.copy (by congr 1; exact Fin.ext (by omega)) hceq).reverse
    have hr₄_path : ∀ i : Fin 4, (r₄ i).IsPath := fun i ↦ by
      dsimp [r₄]
      split_ifs with h
      · simpa using hr_path ⟨i.val, h⟩
      · simpa using hq₃_path.reverse
    have hr₄_mem : ∀ (i : Fin 4) (h : i.val < 3) (a : ↥B),
        a ∈ (r₄ i).support ↔ a ∈ (r ⟨i.val, h⟩).support := fun i h a ↦ by
      simp [r₄, h]
    have hr₄_mem3 : ∀ (a : ↥B), a ∈ (r₄ 3).support ↔ a ∈ q₃.support := fun a ↦ by
      simp [r₄, Walk.support_reverse]
    have hι_inj : Function.Injective (Embedding.induce B (G := G)).toHom := Subtype.val_injective
    refine ⟨c₁.val, c₁.property, fun i ↦ (r₄ i).map (Embedding.induce B).toHom,
      fun i ↦ (hr₄_path i).map hι_inj, fun i z hz ↦ ?_, fun i j hij z hzi hzj ↦ ?_⟩
    · rcases mem_support_map_induce (r₄ i) hz with ⟨a, _, rfl⟩
      exact a.property
    · rcases mem_support_map_induce (r₄ i) hzi with ⟨a₁, ha₁, rfl⟩
      rcases mem_support_map_induce (r₄ j) hzj with ⟨a₂, ha₂, heq⟩
      have ha : a₂ = a₁ := Subtype.ext heq
      subst ha
      suffices a₂ = c₁ from congrArg Subtype.val this
      by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
      · rw [hr₄_mem i hi] at ha₁; rw [hr₄_mem j hj] at ha₂
        exact hr_disj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
          a₂ ha₁ ha₂
      · have hj3 : j = 3 := Fin.ext (by omega)
        subst hj3
        rw [hr₄_mem i hi] at ha₁; rw [hr₄_mem3] at ha₂
        exact (hfirst a₂ ha₂ ⟨⟨i.val, hi⟩, ha₁⟩).trans hceq
      · have hi3 : i = 3 := Fin.ext (by omega)
        subst hi3
        rw [hr₄_mem3] at ha₁; rw [hr₄_mem j hj] at ha₂
        exact (hfirst a₂ ha₁ ⟨⟨j.val, hj⟩, ha₂⟩).trans hceq
      · exact absurd (Fin.ext (by omega)) hij
  · right
    let pre : (G.induce B).Walk c₁ c₂ := (r k).takeUntil c₂ hc₂_rk
    let post : (G.induce B).Walk c₂ (yB k.castSucc) := (r k).dropUntil c₂ hc₂_rk
    have hpre_path : pre.IsPath := (hr_path k).takeUntil hc₂_rk
    have hpre_rev : pre.reverse.IsPath := hpre_path.reverse
    cases hrev : pre.reverse with
    | nil => exact absurd rfl hceq
    | @cons _ a _ hadj_c2a tail =>
      have htail_path_and : tail.IsPath ∧ c₂ ∉ tail.support := by
        rw [← Walk.cons_isPath_iff (h := hadj_c2a), ← hrev]
        exact hpre_rev
      have htail_sub_pre : ∀ z ∈ tail.support, z ∈ pre.support := fun z hz ↦ by
        have h1 : z ∈ pre.reverse.support := by
          rw [hrev, Walk.support_cons]; exact List.mem_cons_of_mem c₂ hz
        rwa [Walk.support_reverse, List.mem_reverse] at h1
      have htail_sub_rk : ∀ z ∈ tail.support, z ∈ (r k).support := fun z hz ↦
        (r k).support_takeUntil_subset_support hc₂_rk (htail_sub_pre z hz)
      have hpost_sub_rk : ∀ z ∈ post.support, z ∈ (r k).support :=
        (r k).support_dropUntil_subset_support hc₂_rk
      have hpre_inter_post : ∀ z, z ∈ pre.support → z ∈ post.support → z = c₂ := by
        intro z hz₁ hz₂
        by_contra hne
        have happ : (pre.append post).IsPath := ((r k).take_spec hc₂_rk).symm ▸ hr_path k
        exact happ.ne_of_mem_support_of_append hne hz₁ hz₂ rfl
      let e : Fin 4 ≃ Fin 4 := Equiv.swap k.castSucc (2 : Fin 4)
      have he2 : e 2 = k.castSucc := Equiv.swap_apply_right _ _
      have he3 : e 3 = 3 :=
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last k).ne' (by decide)
      have he0_lt : (e 0).val < 3 := by
        have hne3 : e 0 ≠ 3 := fun h ↦
          (by decide : (0 : Fin 4) ≠ 3) (e.injective (h.trans he3.symm))
        omega
      have he1_lt : (e 1).val < 3 := by
        have hne3 : e 1 ≠ 3 := fun h ↦
          (by decide : (1 : Fin 4) ≠ 3) (e.injective (h.trans he3.symm))
        omega
      let j₀ : Fin 3 := ⟨(e 0).val, he0_lt⟩
      let j₁ : Fin 3 := ⟨(e 1).val, he1_lt⟩
      have hj₀_cast : j₀.castSucc = e 0 := Fin.ext rfl
      have hj₁_cast : j₁.castSucc = e 1 := Fin.ext rfl
      have hj₀_ne : j₀ ≠ k := fun h ↦ by
        have h1 : e 0 = e 2 := hj₀_cast.symm.trans ((congrArg Fin.castSucc h).trans he2.symm)
        exact (by decide : (0 : Fin 4) ≠ 2) (e.injective h1)
      have hj₁_ne : j₁ ≠ k := fun h ↦ by
        have h1 : e 1 = e 2 := hj₁_cast.symm.trans ((congrArg Fin.castSucc h).trans he2.symm)
        exact (by decide : (1 : Fin 4) ≠ 2) (e.injective h1)
      let T₁ : Set ↥B := {z | z ∈ tail.support ∨ z ∈ (r j₀).support ∨ z ∈ (r j₁).support}
      let T₂ : Set ↥B := {z | z ∈ post.support ∨ z ∈ q₃.support}
      let S₁ : Set V := Subtype.val '' T₁
      let S₂ : Set V := Subtype.val '' T₂
      have hS₁B : S₁ ⊆ B := by rintro _ ⟨z, _, rfl⟩; exact z.property
      have hS₂B : S₂ ⊆ B := by rintro _ ⟨z, _, rfl⟩; exact z.property
      have hdisjT : Disjoint T₁ T₂ := by
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        rcases hz₂ with hzp | hzq
        · rcases hz₁ with hzt | hzj | hzj
          · exact htail_path_and.2 ((hpre_inter_post z (htail_sub_pre z hzt) hzp) ▸ hzt)
          · have hzc1 : z = c₁ := hr_disj j₀ k hj₀_ne z hzj (hpost_sub_rk z hzp)
            subst hzc1
            exact hceq (hpre_inter_post z (Walk.start_mem_support pre) hzp).symm
          · have hzc1 : z = c₁ := hr_disj j₁ k hj₁_ne z hzj (hpost_sub_rk z hzp)
            subst hzc1
            exact hceq (hpre_inter_post z (Walk.start_mem_support pre) hzp).symm
        · have hhit : hitPred z := by
            rcases hz₁ with hzt | hzj | hzj
            · exact ⟨k, htail_sub_rk z hzt⟩
            · exact ⟨j₀, hzj⟩
            · exact ⟨j₁, hzj⟩
          have hzc2 : z = c₂ := hfirst z hzq hhit
          subst hzc2
          rcases hz₁ with hzt | hzj | hzj
          · exact htail_path_and.2 hzt
          · exact hceq (hr_disj j₀ k hj₀_ne z hzj hc₂_rk)
          · exact hceq (hr_disj j₁ k hj₁_ne z hzj hc₂_rk)
      have hdisjS : Disjoint S₁ S₂ := Set.disjoint_image_of_injective Subtype.val_injective hdisjT
      have hmap_reach : ∀ {S : Set V} {T : Set ↥B} (hST : S = Subtype.val '' T)
          {x₁ x₂ : ↥B} (w : (G.induce B).Walk x₁ x₂) (hw : ∀ z ∈ w.support, z ∈ T),
          (G.induce S).Reachable
            ⟨x₁.val, hST ▸ ⟨x₁, hw x₁ w.start_mem_support, rfl⟩⟩
            ⟨x₂.val, hST ▸ ⟨x₂, hw x₂ w.end_mem_support, rfl⟩⟩ := by
        intro S T hST x₁ x₂ w hw
        subst hST
        exact reachable_induce_of_walk_support_subset (w.map (Embedding.induce B).toHom)
          fun v hv ↦ by
            rcases mem_support_map_induce w hv with ⟨z, hz, rfl⟩
            exact ⟨z, hw z hz, rfl⟩
      have hc1_S1 : c₁.val ∈ S₁ := ⟨c₁, Or.inr (Or.inl (Walk.start_mem_support _)), rfl⟩
      have hconn1 : (G.induce S₁).Connected := by
        rw [connected_iff]
        refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ?_, ⟨⟨c₁.val, hc1_S1⟩⟩⟩
        have hto : ∀ {v : V} (hv : v ∈ S₁),
            (G.induce S₁).Reachable ⟨v, hv⟩ ⟨c₁.val, hc1_S1⟩ := by
          rintro _ ⟨z, hz, rfl⟩
          rcases hz with hzt | hzj | hzj
          · exact hmap_reach rfl (tail.dropUntil z hzt) fun w hw ↦
              Or.inl (tail.support_dropUntil_subset_support hzt hw)
          · exact hmap_reach rfl ((r j₀).takeUntil z hzj).reverse fun w hw ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hw
              exact Or.inr (Or.inl ((r j₀).support_takeUntil_subset_support hzj hw))
          · exact hmap_reach rfl ((r j₁).takeUntil z hzj).reverse fun w hw ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hw
              exact Or.inr (Or.inr ((r j₁).support_takeUntil_subset_support hzj hw))
        exact (hto hv₁).trans (hto hv₂).symm
      have hc2_S2 : c₂.val ∈ S₂ := ⟨c₂, Or.inl (Walk.start_mem_support _), rfl⟩
      have hconn2 : (G.induce S₂).Connected := by
        rw [connected_iff]
        refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ?_, ⟨⟨c₂.val, hc2_S2⟩⟩⟩
        have hto : ∀ {v : V} (hv : v ∈ S₂),
            (G.induce S₂).Reachable ⟨v, hv⟩ ⟨c₂.val, hc2_S2⟩ := by
          rintro _ ⟨z, hz, rfl⟩
          rcases hz with hzp | hzq
          · exact hmap_reach rfl (post.takeUntil z hzp).reverse fun w hw ↦ by
              rw [Walk.support_reverse, List.mem_reverse] at hw
              exact Or.inl (post.support_takeUntil_subset_support hzp hw)
          · exact hmap_reach rfl (q₃.dropUntil z hzq) fun w hw ↦
              Or.inr (q₃.support_dropUntil_subset_support hzq hw)
        exact (hto hv₁).trans (hto hv₂).symm
      refine ⟨S₁, S₂, hS₁B, hS₂B, hdisjS, hconn1, hconn2,
        ⟨a.val, ⟨a, Or.inl (Walk.start_mem_support tail), rfl⟩, c₂.val, hc2_S2, hadj_c2a.symm⟩,
        e, ?_, ?_, ?_, ?_⟩
      · exact ⟨yB j₀.castSucc, Or.inr (Or.inl (Walk.end_mem_support (r j₀))),
          by simp [yB, hj₀_cast]⟩
      · exact ⟨yB j₁.castSucc, Or.inr (Or.inr (Walk.end_mem_support (r j₁))),
          by simp [yB, hj₁_cast]⟩
      · exact ⟨yB k.castSucc, Or.inl (Walk.end_mem_support post), by simp [yB, he2]⟩
      · exact ⟨yB 3, Or.inr (Walk.start_mem_support q₃), by simp [yB, he3]⟩

private lemma exists_symmetric_witness_endpoints {W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Set V} (hB : IsMinorModel H G B) :
    ∃ x : ∀ ⦃w u : W⦄, H.Adj w u → V,
      (∀ ⦃w u : W⦄ (h : H.Adj w u), x h ∈ B w) ∧
      ∀ ⦃u v : W⦄ (h : H.Adj u v), G.Adj (x h) (x h.symm) := by
  classical
  have hex_edge : ∀ e : H.edgeSet,
      ∃ x₁ ∈ B (Quot.out e.val).1, ∃ x₂ ∈ B (Quot.out e.val).2, G.Adj x₁ x₂ := fun e ↦ by
    have hmk : s((Quot.out e.val).1, (Quot.out e.val).2) = e.val := Quot.out_eq e.val
    exact hB.exists_adj (by rw [← mem_edgeSet, hmk]; exact e.property)
  let x₁ : H.edgeSet → V := fun e ↦ (hex_edge e).choose
  let x₂ : H.edgeSet → V := fun e ↦ (hex_edge e).choose_spec.2.choose
  let x : ∀ ⦃w u : W⦄, H.Adj w u → V := fun w u h ↦
    if (Quot.out s(w, u)).1 = w then x₁ ⟨s(w, u), H.mem_edgeSet.mpr h⟩
    else x₂ ⟨s(w, u), H.mem_edgeSet.mpr h⟩
  refine ⟨x, fun w u h ↦ ?_, fun u v h ↦ ?_⟩
  · dsimp [x]
    split_ifs with hw
    · exact Eq.mp (congrArg (x₁ ⟨s(w, u), H.mem_edgeSet.mpr h⟩ ∈ B ·) hw)
        (hex_edge ⟨s(w, u), H.mem_edgeSet.mpr h⟩).choose_spec.1
    · have hmk : s((Quot.out s(w, u)).1, (Quot.out s(w, u)).2) = s(w, u) := Quot.out_eq s(w, u)
      have hw₂ : (Quot.out s(w, u)).2 = w :=
        (Sym2.eq_iff.mp hmk).elim (fun h1 ↦ (hw h1.1).elim) And.right
      exact Eq.mp (congrArg (x₂ ⟨s(w, u), H.mem_edgeSet.mpr h⟩ ∈ B ·) hw₂)
        (hex_edge ⟨s(w, u), H.mem_edgeSet.mpr h⟩).choose_spec.2.choose_spec.1
  · have hcomm : s(v, u) = s(u, v) := Sym2.eq_swap
    have he_eq :
        (⟨s(v, u), H.mem_edgeSet.mpr h.symm⟩ : H.edgeSet) = ⟨s(u, v), H.mem_edgeSet.mpr h⟩ :=
      Subtype.ext hcomm
    have hadj₁₂ := (hex_edge ⟨s(u, v), H.mem_edgeSet.mpr h⟩).choose_spec.2.choose_spec.2
    dsimp [x]; rw [he_eq]
    have hmk : s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) := Quot.out_eq s(u, v)
    rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [ite_eq_left h1, ite_eq_right (by rw [hcomm, h1]; exact h.ne)]; exact hadj₁₂
    · rw [ite_eq_right (by rw [h1]; exact h.ne.symm), ite_eq_left (by rw [hcomm]; exact h1)]
      exact hadj₁₂.symm

private lemma isMinor_completeBipartiteGraph_fin3_iff_isTopologicalMinor {G : SimpleGraph V} :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G ↔
      IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  refine isMinor_iff_isTopologicalMinor_of_forall_ncard_neighborSet_le_three
    (fun _ ↦ Set.toFinite _) ?_
  rintro (i | j)
  · refine (Set.ncard_le_ncard (t := Set.range Sum.inr) fun x hx ↦ ?_).trans
      (by rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin])
    rcases x with _ | j
    · simp [mem_neighborSet] at hx
    · exact ⟨j, rfl⟩
  · refine (Set.ncard_le_ncard (t := Set.range Sum.inl) fun x hx ↦ ?_).trans
      (by rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin])
    rcases x with i | _
    · exact ⟨i, rfl⟩
    · simp [mem_neighborSet] at hx

/-- **Kuratowski-to-Wagner transfer**: every simple graph excluding both $K_5$ and $K_{3,3}$ as
topological minors is Wagner-planar (excludes both $K_5$ and $K_{3,3}$ as graph minors). -/
theorem isWagnerPlanar_of_not_isTopologicalMinor {G : SimpleGraph V}
    (h5 : ¬ IsTopologicalMinor (completeGraph (Fin 5)) G)
    (h33 : ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G) :
    G.IsWagnerPlanar := by
  classical
  have h33m : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
    rwa [isMinor_completeBipartiteGraph_fin3_iff_isTopologicalMinor]
  rw [isWagnerPlanar_iff]
  refine ⟨fun h5m ↦ ?_, h33m⟩
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h5m
  obtain ⟨x, hx_mem, hx_adj⟩ := exists_symmetric_witness_endpoints hB
  have hstar_all : ∀ u : Fin 5,
      ∃ (c : V), c ∈ B u ∧
        ∃ q : ∀ v : {v : Fin 5 // v ≠ u}, G.Walk c (x (show (completeGraph (Fin 5)).Adj u v.val
            from v.property.symm)),
          (∀ v, (q v).IsPath) ∧
          (∀ v z, z ∈ (q v).support → z ∈ B u) ∧
          ∀ v₁ v₂, v₁ ≠ v₂ → ∀ z, z ∈ (q v₁).support → z ∈ (q v₂).support → z = c := by
    intro u
    have hcard_ne : Fintype.card {v : Fin 5 // v ≠ u} = 4 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    let σ : Fin 4 ≃ {v : Fin 5 // v ≠ u} := (Fintype.equivFinOfCardEq hcard_ne).symm
    let y : Fin 4 → V :=
        fun i ↦ x (show (completeGraph (Fin 5)).Adj u (σ i).val from (σ i).property.symm)
    have hy : ∀ i : Fin 4, y i ∈ B u := fun i ↦ hx_mem _
    rcases exists_star_or_split_fin4 (hB.connected u) y hy with
      ⟨c, hc, q4, hq4_path, hq4_B, hq4_disj⟩ |
      ⟨S₁, S₂, hS₁B, hS₂B, hdisjS, hconn1, hconn2, ⟨a, haS₁, b, hbS₂, hab⟩, e,
        hy0, hy1, hy2, hy3⟩
    · refine ⟨c, hc, fun v ↦ (q4 (σ.symm v)).copy rfl (by simp [y]),
        fun v ↦ by simpa using hq4_path (σ.symm v),
        fun v z hz ↦ hq4_B (σ.symm v) z (by simpa using hz),
        fun v₁ v₂ hne z hz₁ hz₂ ↦ hq4_disj (σ.symm v₁) (σ.symm v₂) (σ.symm.injective.ne hne) z
          (by simpa using hz₁) (by simpa using hz₂)⟩
    · exfalso
      apply h33m
      let w : Fin 4 → Fin 5 := fun i ↦ (σ (e i)).val
      have hw_ne_u : ∀ i : Fin 4, w i ≠ u := fun i ↦ (σ (e i)).property
      have hw_inj : Function.Injective w := fun i j hij ↦
        e.injective (σ.injective (Subtype.ext hij))
      let M : Fin 3 ⊕ Fin 3 → Set V
        | Sum.inl 0 => S₁
        | Sum.inl 1 => B (w 2)
        | Sum.inl 2 => B (w 3)
        | Sum.inr 0 => S₂
        | Sum.inr 1 => B (w 0)
        | Sum.inr 2 => B (w 1)
      refine (isMinor_iff _ _).mpr ⟨M, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · rintro (i | j)
        · fin_cases i
          · exact ⟨a, haS₁⟩
          · exact hB.nonempty (w 2)
          · exact hB.nonempty (w 3)
        · fin_cases j
          · exact ⟨b, hbS₂⟩
          · exact hB.nonempty (w 0)
          · exact hB.nonempty (w 1)
      · rintro (i | j)
        · fin_cases i
          · exact hconn1
          · exact hB.connected (w 2)
          · exact hB.connected (w 3)
        · fin_cases j
          · exact hconn2
          · exact hB.connected (w 0)
          · exact hB.connected (w 1)
      · intro s t hst
        have hdisj_S1_w : ∀ i : Fin 4, Disjoint S₁ (B (w i)) := fun i ↦
          (hB.disjoint (hw_ne_u i).symm).mono_left hS₁B
        have hdisj_S2_w : ∀ i : Fin 4, Disjoint S₂ (B (w i)) := fun i ↦
          (hB.disjoint (hw_ne_u i).symm).mono_left hS₂B
        rcases s with i | i <;> rcases t with j | j
        · fin_cases i <;> fin_cases j <;> simp only [M]
          · exact absurd rfl hst
          · exact hdisj_S1_w 2
          · exact hdisj_S1_w 3
          · exact (hdisj_S1_w 2).symm
          · exact absurd rfl hst
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact (hdisj_S1_w 3).symm
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact absurd rfl hst
        · fin_cases i <;> fin_cases j <;> simp only [M]
          · exact hdisjS
          · exact hdisj_S1_w 0
          · exact hdisj_S1_w 1
          · exact (hdisj_S2_w 2).symm
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact (hdisj_S2_w 3).symm
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact hB.disjoint (hw_inj.ne (by decide))
        · fin_cases i <;> fin_cases j <;> simp only [M]
          · exact hdisjS.symm
          · exact hdisj_S2_w 2
          · exact hdisj_S2_w 3
          · exact (hdisj_S1_w 0).symm
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact (hdisj_S1_w 1).symm
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact hB.disjoint (hw_inj.ne (by decide))
        · fin_cases i <;> fin_cases j <;> simp only [M]
          · exact absurd rfl hst
          · exact hdisj_S2_w 0
          · exact hdisj_S2_w 1
          · exact (hdisj_S2_w 0).symm
          · exact absurd rfl hst
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact (hdisj_S2_w 1).symm
          · exact hB.disjoint (hw_inj.ne (by decide))
          · exact absurd rfl hst
      · have hpair : ∀ (i j : Fin 3),
            ∃ p ∈ M (Sum.inl i), ∃ q ∈ M (Sum.inr j), G.Adj p q := by
          intro i j
          fin_cases i <;> fin_cases j <;> simp only [M]
          · exact ⟨a, haS₁, b, hbS₂, hab⟩
          · exact ⟨y (e 0), hy0, x (show (completeGraph (Fin 5)).Adj (w 0) u from hw_ne_u 0),
              hx_mem _, hx_adj (show (completeGraph (Fin 5)).Adj u (w 0) from (hw_ne_u 0).symm)⟩
          · exact ⟨y (e 1), hy1, x (show (completeGraph (Fin 5)).Adj (w 1) u from hw_ne_u 1),
              hx_mem _, hx_adj (show (completeGraph (Fin 5)).Adj u (w 1) from (hw_ne_u 1).symm)⟩
          · exact ⟨x (show (completeGraph (Fin 5)).Adj (w 2) u from hw_ne_u 2),
              hx_mem _, y (e 2), hy2,
              (hx_adj (show (completeGraph (Fin 5)).Adj u (w 2) from (hw_ne_u 2).symm)).symm⟩
          · exact hB.exists_adj (hw_inj.ne (by decide))
          · exact hB.exists_adj (hw_inj.ne (by decide))
          · exact ⟨x (show (completeGraph (Fin 5)).Adj (w 3) u from hw_ne_u 3),
              hx_mem _, y (e 3), hy3,
              (hx_adj (show (completeGraph (Fin 5)).Adj u (w 3) from (hw_ne_u 3).symm)).symm⟩
          · exact hB.exists_adj (hw_inj.ne (by decide))
          · exact hB.exists_adj (hw_inj.ne (by decide))
        intro s t hst
        rcases s with i | j <;> rcases t with i' | j'
        · simp at hst
        · exact hpair i j'
        · obtain ⟨p, hp, q, hq, hpq⟩ := hpair i' j
          exact ⟨q, hq, p, hp, hpq.symm⟩
        · simp at hst
  -- Every branch set has a 4-star; assemble a K_5 topological minor.
  apply h5
  let c : Fin 5 → V := fun u ↦ (hstar_all u).choose
  have hc_mem : ∀ u : Fin 5, c u ∈ B u := fun u ↦ (hstar_all u).choose_spec.1
  let q : ∀ (u : Fin 5) (v : {v : Fin 5 // v ≠ u}),
      G.Walk (c u) (x (show (completeGraph (Fin 5)).Adj u v.val from v.property.symm)) :=
    fun u ↦ (hstar_all u).choose_spec.2.choose
  have hq_path : ∀ u v, (q u v).IsPath := fun u ↦ (hstar_all u).choose_spec.2.choose_spec.1
  have hq_B : ∀ u v z, z ∈ (q u v).support → z ∈ B u :=
    fun u ↦ (hstar_all u).choose_spec.2.choose_spec.2.1
  have hq_disj : ∀ u v₁ v₂, v₁ ≠ v₂ → ∀ z, z ∈ (q u v₁).support → z ∈ (q u v₂).support → z = c u :=
    fun u ↦ (hstar_all u).choose_spec.2.choose_spec.2.2
  have hc_inj : Function.Injective c := fun u₁ u₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hc_mem u₁) (heq ▸ hc_mem u₂)
  let P : ∀ ⦃u v : Fin 5⦄, (completeGraph (Fin 5)).Adj u v → G.Walk (c u) (c v) :=
    fun u v h ↦ (q u ⟨v, h.ne.symm⟩).append (Walk.cons (hx_adj h) (q v ⟨u, h.ne⟩).reverse)
  have hP_sub : ∀ ⦃u v : Fin 5⦄ (h : (completeGraph (Fin 5)).Adj u v) {z : V},
      z ∈ (P h).support → (z ∈ (q u ⟨v, h.ne.symm⟩).support ∧ z ∈ B u) ∨
        (z ∈ (q v ⟨u, h.ne⟩).support ∧ z ∈ B v) := fun u v h z hz ↦ by
    dsimp [P] at hz
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hzu | rfl | hzv
    · exact Or.inl ⟨hzu, hq_B u ⟨v, h.ne.symm⟩ z hzu⟩
    · exact Or.inl ⟨(q u ⟨v, h.ne.symm⟩).end_mem_support, hx_mem h⟩
    · exact Or.inr ⟨hzv, hq_B v ⟨u, h.ne⟩ z hzv⟩
  refine (isTopologicalMinor_iff _ _).mpr
    ⟨c, IsTopologicalMinorModel.of_unsymmetrized hc_inj P ?_ ?_ ?_⟩
  · intro u v h
    exact isPath_append_edge_reverse (hB.disjoint h.ne) (hx_adj h)
      (hq_path u ⟨v, h.ne.symm⟩) (hq_path v ⟨u, h.ne⟩)
      (hq_B u ⟨v, h.ne.symm⟩) (hq_B v ⟨u, h.ne⟩)
  · intro u v h w hw
    rcases hP_sub h hw with ⟨_, hBu⟩ | ⟨_, hBv⟩
    · left; by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) (hc_mem w) hBu
    · right; by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) (hc_mem w) hBv
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    have hbranch_eq : ∀ {a b : Fin 5}, z ∈ B a → z ∈ B b → a = b := fun ha hb ↦ by
      by_contra hab; exact Set.disjoint_left.mp (hB.disjoint hab) ha hb
    rcases hP_sub h₁ hz₁ with ⟨hzq₁, hzB₁⟩ | ⟨hzq₁, hzB₁⟩ <;>
    rcases hP_sub h₂ hz₂ with ⟨hzq₂, hzB₂⟩ | ⟨hzq₂, hzB₂⟩
    · obtain rfl := hbranch_eq hzB₁ hzB₂
      have hv_ne : (⟨v₁, h₁.ne.symm⟩ : {v : Fin 5 // v ≠ u₁}) ≠ ⟨v₂, h₂.ne.symm⟩ := fun hv ↦ by
        have hv' : v₁ = v₂ := congrArg Subtype.val hv
        exact hne (hv' ▸ rfl)
      exact ⟨Or.inl (hq_disj u₁ _ _ hv_ne z hzq₁ hzq₂), Or.inl (hq_disj u₁ _ _ hv_ne z hzq₁ hzq₂)⟩
    · obtain rfl := hbranch_eq hzB₁ hzB₂
      have hv_ne : (⟨v₁, h₁.ne.symm⟩ : {v : Fin 5 // v ≠ u₁}) ≠ ⟨u₂, h₂.ne⟩ := fun hv ↦ by
        have hv' : v₁ = u₂ := congrArg Subtype.val hv
        exact hne (hv' ▸ Sym2.eq_swap)
      exact ⟨Or.inl (hq_disj u₁ _ _ hv_ne z hzq₁ hzq₂), Or.inr (hq_disj u₁ _ _ hv_ne z hzq₁ hzq₂)⟩
    · obtain rfl := hbranch_eq hzB₁ hzB₂
      have hu_ne : (⟨u₁, h₁.ne⟩ : {v : Fin 5 // v ≠ v₁}) ≠ ⟨v₂, h₂.ne.symm⟩ := fun hu ↦ by
        have hu' : u₁ = v₂ := congrArg Subtype.val hu
        exact hne (hu' ▸ Sym2.eq_swap)
      exact ⟨Or.inr (hq_disj v₁ _ _ hu_ne z hzq₁ hzq₂), Or.inl (hq_disj v₁ _ _ hu_ne z hzq₁ hzq₂)⟩
    · obtain rfl := hbranch_eq hzB₁ hzB₂
      have hu_ne : (⟨u₁, h₁.ne⟩ : {v : Fin 5 // v ≠ v₁}) ≠ ⟨u₂, h₂.ne⟩ := fun hu ↦ by
        have hu' : u₁ = u₂ := congrArg Subtype.val hu
        exact hne (hu' ▸ rfl)
      exact ⟨Or.inr (hq_disj v₁ _ _ hu_ne z hzq₁ hzq₂), Or.inr (hq_disj v₁ _ _ hu_ne z hzq₁ hzq₂)⟩

end KuratowskiToWagner

/-! ### 2. Combinatorial Euler bound and contractible edge existence -/

section PlanarSparsity

private lemma card_neighborFinset_inter_eq_ncard {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) :
    (G.neighborFinset u ∩ G.neighborFinset v).card =
      (G.neighborSet u ∩ G.neighborSet v).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [mem_neighborSet]

private lemma not_isWagnerPlanar_of_degree_four_or_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (hdeg : G.degree v = 4 ∨ G.degree v = 5)
    (hcommon : ∀ w, G.Adj v w → 3 ≤ (G.neighborSet v ∩ G.neighborSet w).ncard) :
    ¬ G.IsWagnerPlanar := by
  classical
  intro hwag
  let N : Finset V := G.neighborFinset v
  have hv_not_N : v ∉ N := by simp [N]
  have hcommon_fin : ∀ w ∈ N, 3 ≤ (N ∩ G.neighborFinset w).card := fun w hw ↦ by
    rw [card_neighborFinset_inter_eq_ncard]
    exact hcommon w ((G.mem_neighborFinset _ _).mp hw)
  rcases hdeg with hdeg4 | hdeg5
  · have hN4 : N.card = 4 := by simpa [N] using hdeg4
    let S : Finset V := insert v N
    have hS5 : S.card = 5 := by rw [Finset.card_insert_of_notMem hv_not_N, hN4]
    have hS_clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haN
      · exact (G.mem_neighborFinset _ _).mp ((Finset.mem_insert.mp hb).resolve_left hab.symm)
      · rcases Finset.mem_insert.mp hb with rfl | hbN
        · exact ((G.mem_neighborFinset _ _).mp haN).symm
        · have hsub : N ∩ G.neighborFinset a ⊆ N.erase a := fun z hz ↦ by
            have hz' := Finset.mem_inter.mp hz
            exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hz'.2).ne', hz'.1⟩
          have heq : N ∩ G.neighborFinset a = N.erase a :=
            Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_erase_of_mem haN, hN4]; exact hcommon_fin a haN)
          have hb_mem : b ∈ N ∩ G.neighborFinset a := by
            rw [heq]; exact Finset.mem_erase.mpr ⟨hab.symm, hbN⟩
          exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb_mem).2
    let e5 : Fin 5 ≃ S := (finCongr (by rw [Fintype.card_coe, hS5])).symm.trans
      (Fintype.equivFin S).symm
    exact hwag.not_isMinor_completeGraph_fin5 <|
      IsMinor.of_injective_of_adj (Subtype.val_injective.comp e5.injective) fun i j hij ↦
        hS_clique (e5 i).val (e5 i).property (e5 j).val (e5 j).property
          (Subtype.val_injective.ne (e5.injective.ne hij))
  · have hN5 : N.card = 5 := by simpa [N] using hdeg5
    by_cases hcl : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → G.Adj a b
    · let e5 : Fin 5 ≃ N := (finCongr (by rw [Fintype.card_coe, hN5])).symm.trans
        (Fintype.equivFin N).symm
      exact hwag.not_isMinor_completeGraph_fin5 <|
        IsMinor.of_injective_of_adj (Subtype.val_injective.comp e5.injective) fun i j hij ↦
          hcl (e5 i).val (e5 i).property (e5 j).val (e5 j).property
            (Subtype.val_injective.ne (e5.injective.ne hij))
    · push Not at hcl
      obtain ⟨a, haN, b, hbN, hab_ne, hnab⟩ := hcl
      let R : Finset V := (N.erase a).erase b
      have hb_er : b ∈ N.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbN⟩
      have hR3 : R.card = 3 := by
        rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haN, hN5]
      have hR_sub_N : R ⊆ N := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have ha_adj_R : ∀ r ∈ R, G.Adj a r := by
        have hsub : N ∩ G.neighborFinset a ⊆ R := fun z hz ↦ by
          have hz' := Finset.mem_inter.mp hz
          have haz : G.Adj a z := (G.mem_neighborFinset _ _).mp hz'.2
          exact Finset.mem_erase.mpr ⟨fun hzb ↦ hnab (hzb ▸ haz),
            Finset.mem_erase.mpr ⟨haz.ne', hz'.1⟩⟩
        have heq : N ∩ G.neighborFinset a = R :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hR3]; exact hcommon_fin a haN)
        intro r hr
        rw [← heq] at hr
        exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hr).2
      have hb_adj_R : ∀ r ∈ R, G.Adj b r := by
        have hsub : N ∩ G.neighborFinset b ⊆ R := fun z hz ↦ by
          have hz' := Finset.mem_inter.mp hz
          have hbz : G.Adj b z := (G.mem_neighborFinset _ _).mp hz'.2
          exact Finset.mem_erase.mpr ⟨hbz.ne',
            Finset.mem_erase.mpr ⟨fun hza ↦ hnab (hza ▸ hbz.symm), hz'.1⟩⟩
        have heq : N ∩ G.neighborFinset b = R :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hR3]; exact hcommon_fin b hbN)
        intro r hr
        rw [← heq] at hr
        exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hr).2
      have hv_adj_R : ∀ r ∈ R, G.Adj v r := fun r hr ↦ (G.mem_neighborFinset _ _).mp (hR_sub_N hr)
      have hv_ne_a : v ≠ a := fun h ↦ hv_not_N (h ▸ haN)
      have hv_ne_b : v ≠ b := fun h ↦ hv_not_N (h ▸ hbN)
      let eR : Fin 3 ≃ R := (finCongr (by rw [Fintype.card_coe, hR3])).symm.trans
        (Fintype.equivFin R).symm
      let L : Fin 3 → V := ![v, a, b]
      have hL_not_R : ∀ i : Fin 3, L i ∉ R := fun i hi ↦ by
        fin_cases i
        · exact hv_not_N (hR_sub_N hi)
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 rfl
        · exact (Finset.mem_erase.mp hi).1 rfl
      have hL_inj : Function.Injective L := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact absurd hij hv_ne_a | exact absurd hij hv_ne_b |
            exact absurd hij hab_ne | exact absurd hij.symm hv_ne_a |
            exact absurd hij.symm hv_ne_b | exact absurd hij.symm hab_ne
      let f : Fin 3 ⊕ Fin 3 → V := Sum.elim L (fun j ↦ (eR j).val)
      have hf_inj : Function.Injective f := by
        rintro (i₁ | j₁) (i₂ | j₂) h
        · exact congrArg Sum.inl (hL_inj h)
        · change L i₁ = (eR j₂).val at h
          exact False.elim (hL_not_R i₁ (h ▸ (eR j₂).property))
        · change (eR j₁).val = L i₂ at h
          exact False.elim (hL_not_R i₂ (h ▸ (eR j₁).property))
        · exact congrArg Sum.inr (eR.injective (Subtype.ext h))
      have hLR_adj : ∀ (i j : Fin 3), G.Adj (L i) (eR j).val := fun i j ↦ by
        fin_cases i
        · exact hv_adj_R (eR j).val (eR j).property
        · exact ha_adj_R (eR j).val (eR j).property
        · exact hb_adj_R (eR j).val (eR j).property
      exact hwag.not_isMinor_completeBipartiteGraph_fin3 <|
        IsMinor.of_injective_of_adj hf_inj fun s t hst ↦ by
          rcases s with i | j <;> rcases t with i' | j'
          · simp at hst
          · exact hLR_adj i j'
          · exact (hLR_adj i' j).symm
          · simp at hst

private lemma ncard_edgeSet_induce_compl_singleton_add_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeSet.ncard + G.degree v = G.edgeSet.ncard := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset,
    G.card_edgeFinset_induce_compl_singleton v,
    ← G.card_incidenceFinset_eq_degree v, G.edgeFinset_deleteIncidenceSet_eq_sdiff v,
    Finset.card_sdiff_add_card_eq_card (G.incidenceFinset_subset v)]

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
  rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton,
    Finset.card_compl, Finset.card_singleton]

private lemma ncard_edgeSet_add_six_le_aux.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → 3 ≤ n → G.IsWagnerPlanar → G.edgeSet.ncard + 6 ≤ 3 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard h3 hwag
    classical
    by_cases hn4 : n ≤ 4
    · have hle : G.edgeSet.ncard ≤ n.choose 2 := by
        rw [← coe_edgeFinset, Set.ncard_coe_finset, ← hcard]
        exact G.card_edgeFinset_le_card_choose_two
      have hch : n.choose 2 + 6 ≤ 3 * n := by
        rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl <;> decide
      omega
    · by_contra hgt
      have hge : 3 * n - 5 ≤ G.edgeFinset.card := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset]; omega
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hge
      let H : SimpleGraph V := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
      have hHG : H ≤ G := fun a b hab ↦ by
        rw [fromEdgeSet_adj] at hab
        have hmem : s(a, b) ∈ G.edgeFinset := hFsub hab.1
        exact G.mem_edgeSet.mp (G.mem_edgeFinset.mp hmem)
      have hwagH : H.IsWagnerPlanar := hwag.of_isMinor (IsMinor.of_le hHG)
      have hHedgeSet : H.edgeSet = (F : Set (Sym2 V)) := by
        ext e
        simp only [H, edgeSet_fromEdgeSet, Set.mem_sdiff, and_iff_left_iff_imp]
        intro he
        exact G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (hFsub he))
      have hHcard : H.edgeSet.ncard = 3 * n - 5 := by
        rw [hHedgeSet, Set.ncard_coe_finset, hFcard]
      have hmindeg : ∀ v : V, 4 ≤ H.degree v := fun v ↦ by
        have hcardv : Fintype.card ↥({v}ᶜ : Set V) = n - 1 := by
          rw [card_compl_singleton, hcard]
        have hbound := ih (n - 1) (by omega) hcardv (by omega)
          (hwagH.of_isMinor (isMinor_induce H _))
        have hsum := ncard_edgeSet_induce_compl_singleton_add_degree (G := H) v
        omega
      have hmincommon : ∀ u v : V, H.Adj u v →
          3 ≤ (H.neighborSet u ∩ H.neighborSet v).ncard := fun u v hadj ↦ by
        have hcardc : Fintype.card (Quotient (edgeSetoid s(u, v))) = n - 1 := by
          have h1 := hadj.card_quotient_edgeSetoid_add_one
          omega
        have hbound := ih (n - 1) (by omega) hcardc (by omega)
          (hwagH.of_isMinor hadj.isMinor_contractEdge)
        have hcnt := hadj.ncard_edgeSet_eq_ncard_contractEdge_add
        omega
      have hex_deg5 : ∃ v : V, H.degree v ≤ 5 := by
        by_contra! hall
        have hsum : ∑ v : V, H.degree v = 2 * H.edgeSet.ncard := by
          have h := H.sum_degrees_eq_twice_card_edges
          rwa [← Set.ncard_coe_finset, coe_edgeFinset] at h
        have hge6 : 6 * n ≤ ∑ v : V, H.degree v :=
          calc 6 * n = ∑ _ : V, 6 := by simp [hcard, mul_comm]
            _ ≤ ∑ v : V, H.degree v := Finset.sum_le_sum fun v _ ↦ by have := hall v; omega
        omega
      obtain ⟨v, hv5⟩ := hex_deg5
      have hv4 := hmindeg v
      exact not_isWagnerPlanar_of_degree_four_or_five (v := v) (by omega)
        (fun w hw ↦ hmincommon v w hw) hwagH

/-- **Combinatorial Euler bound for Wagner-planar graphs**: every finite Wagner-planar simple graph
on $|V| \ge 3$ vertices satisfies $|E_G| + 6 \le 3|V|$. -/
theorem IsWagnerPlanar.ncard_edgeSet_add_six_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : 3 ≤ Fintype.card V) (hwag : G.IsWagnerPlanar) :
    G.edgeSet.ncard + 6 ≤ 3 * Fintype.card V :=
  ncard_edgeSet_add_six_le_aux (Fintype.card V) rfl hV hwag

/-- **Contractible-edge lemma**: every finite maximal Wagner-planar graph on $|V| \ge 5$ vertices
contains an edge `u ~ v` with exactly two common neighbors `x ≠ y` whose contraction
`G.contractEdge s(u, v)` remains maximal Wagner-planar. -/
theorem IsWagnerPlanar.exists_contractible_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : 5 ≤ Fintype.card V) (hwag : G.IsWagnerPlanar)
    (hedge : G.edgeSet.ncard + 6 = 3 * Fintype.card V) :
    ∃ u v x y : V, G.Adj u v ∧ x ≠ y ∧ G.neighborSet u ∩ G.neighborSet v = {x, y} ∧
      (G.contractEdge s(u, v)).IsWagnerPlanar ∧
      (G.contractEdge s(u, v)).edgeSet.ncard + 6 =
        3 * Nat.card (Quotient (edgeSetoid s(u, v))) := by
  classical
  have hfin : G.edgeFinset.card + 6 = 3 * Fintype.card V := by
    rwa [← G.coe_edgeFinset, Set.ncard_coe_finset] at hedge
  have hex_deg5 : ∃ u : V, G.degree u ≤ 5 := by
    by_contra! hall
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hge6 : 6 * Fintype.card V ≤ ∑ u : V, G.degree u :=
      calc 6 * Fintype.card V = ∑ _ : V, 6 := by simp [mul_comm]
        _ ≤ ∑ u : V, G.degree u := Finset.sum_le_sum fun u _ ↦ by have := hall u; omega
    omega
  obtain ⟨u, hu5⟩ := hex_deg5
  have hu3 : 3 ≤ G.degree u := by
    have hcardu : Fintype.card ↥({u}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton u
    have hbound := (hwag.of_isMinor (isMinor_induce G ({u}ᶜ : Set V))).ncard_edgeSet_add_six_le
      (by omega)
    have hsum := ncard_edgeSet_induce_compl_singleton_add_degree (G := G) u
    omega
  have hex_v : ∃ v : V, G.Adj u v ∧ (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 2 := by
    by_cases hu3eq : G.degree u = 3
    · have hcardN : (G.neighborFinset u).card = 3 := by
        rw [G.card_neighborFinset_eq_degree, hu3eq]
      have hne : (G.neighborFinset u).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have huv : G.Adj u v := (G.mem_neighborFinset _ _).mp hv
      refine ⟨v, huv, ?_⟩
      rw [← card_neighborFinset_inter_eq_ncard]
      have hsub : G.neighborFinset u ∩ G.neighborFinset v ⊆ (G.neighborFinset u).erase v := by
        intro z hz
        have hz' := Finset.mem_inter.mp hz
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hz'.2).ne', hz'.1⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hv]; omega)
    · by_contra! hall
      exact not_isWagnerPlanar_of_degree_four_or_five (v := u) (by omega) (fun w hw ↦ by
        have := hall w hw; omega) hwag
  obtain ⟨v, huv, hcomm_le⟩ := hex_v
  have hwag' : (G.contractEdge s(u, v)).IsWagnerPlanar := hwag.of_isMinor huv.isMinor_contractEdge
  have hcard_q : Fintype.card (Quotient (edgeSetoid s(u, v))) + 1 = Fintype.card V :=
    huv.card_quotient_edgeSetoid_add_one
  have hbound' : (G.contractEdge s(u, v)).edgeSet.ncard + 6 ≤
      3 * Fintype.card (Quotient (edgeSetoid s(u, v))) :=
    hwag'.ncard_edgeSet_add_six_le (by omega)
  have hcnt := huv.ncard_edgeSet_eq_ncard_contractEdge_add
  have hcomm2 : (G.neighborSet u ∩ G.neighborSet v).ncard = 2 := by omega
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp hcomm2
  refine ⟨u, v, x, y, huv, hxy, hset, hwag', ?_⟩
  rw [Nat.card_eq_fintype_card]
  omega

end PlanarSparsity

end SimpleGraph
