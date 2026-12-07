/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TuttePathDef
public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TwoCutSubdivide

import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TwoCutSurgery

/-!
# Two-Cut Inductive Reduction for Circuit-Graph Tutte Paths

This module proves the minimality lemma for subdivided `2`-cuts and assembles the full inductive
reduction (`exists_tuttePath_of_veSep`) whenever a circuit graph `(G, ν, γ, C)` admits a
`(v, e)`-separating `2`-cut `{x, y}`:

* `PaperLib.PlanarHamiltonian.mem_support_of_min_isVESeparatingSet`: if `(x, y, pL, pR, V₂)`
  minimizes `V₂.ncard` among all `(v, e)`-separating sets, then any `C₂''`-Tutte `v'`--`u'` path
  in the subdivided graph `subdivideTwoCutGraph G V₂ x y v` containing `e` and covering `y'` must
  also cover `x'`.
* `PaperLib.PlanarHamiltonian.exists_tuttePath_of_veSep`: combining `twoCutSplit_circuit`,
  `twoCutSubdivide_circuit`, and the two-cut surgeries (`isTuttePath_splice_edge`,
  `isTuttePath_of_avoiding_virtual_edge`, `isTuttePath_of_subdivide_glue`) yields a `C`-Tutte
  `v`--`u` path containing `e` from the induction hypothesis on strictly smaller circuit graphs.

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007.
-/

public section

namespace PaperLib.PlanarHamiltonian

open ChenYuPlanar Set SimpleGraph

section TwoCutReduction

variable {V : Type*}

/-- Transfer `IsTuttePath` along a graph isomorphism that is the identity on vertices. -/
private lemma isTuttePath_of_adj_iff {G H : SimpleGraph V} (hGH : ∀ a b, G.Adj a b ↔ H.Adj a b)
    {C : List V} {u v : V} {p : G.Walk u v} (hp : IsTuttePath G C p) :
    let f : G →g H := ⟨id, fun h ↦ (hGH _ _).mp h⟩
    IsTuttePath H C (p.map f) := by
  intro f
  have hf_supp : ∀ {a b : V} (q : G.Walk a b), (q.map f).support = q.support := fun q ↦ by
    rw [Walk.support_map]; exact List.map_id q.support
  have hcomp : ∀ (S : Set V) (w : V), compOf H S w = compOf G S w := fun S w ↦ by
    ext y
    constructor
    · intro hy
      obtain ⟨q, hq⟩ := mem_compOf_iff.mp hy
      let g : H →g G := ⟨id, fun h ↦ (hGH _ _).mpr h⟩
      refine mem_compOf_iff.mpr ⟨q.map g, fun z hz ↦ ?_⟩
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact hq t ht
    · intro hy
      obtain ⟨q, hq⟩ := mem_compOf_iff.mp hy
      exact mem_compOf_iff.mpr ⟨q.map f, fun z hz ↦ hq z (hf_supp q ▸ hz)⟩
  have hatt : ∀ (S : Set V) (w : V), attachOf H S w = attachOf G S w := fun S w ↦ by
    ext z; simp only [mem_attachOf_iff, hcomp, hGH]
  refine ⟨by rw [Walk.isPath_def, hf_supp]; exact hp.isPath.support_nodup,
    fun w hw ↦ ?_, fun x hxC hx ↦ ?_⟩
  · rw [hf_supp] at hw ⊢; rw [hatt]; exact hp.attach_le_three w hw
  · rw [hf_supp] at hx ⊢; rw [hatt]; exact hp.attach_le_two_of_mem_cycle x hxC hx

/-- Swapping `x` and `y` leaves adjacency in `subdivideTwoCutGraph` unchanged. -/
private lemma subdivideTwoCutGraph_swap_adj {G : SimpleGraph V} {V₂ : Set V} {x y w₀ : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hw0 : w₀ ∉ V₂) (a b : (insert w₀ V₂ : Set V)) :
    (subdivideTwoCutGraph G V₂ x y w₀).Adj a b ↔ (subdivideTwoCutGraph G V₂ y x w₀).Adj a b := by
  rw [subdivideTwoCutGraph_adj_iff G hx2 hy2 hw0, subdivideTwoCutGraph_adj_iff G hy2 hx2 hw0]
  tauto

/-- Lift a walk in `G` staying inside `V₂` to `subdivideTwoCutGraph G V₂ x y v`. -/
private lemma min_veSep_lift_V2 {G : SimpleGraph V} {V₂ : Set V} {x y v : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hv_not2 : v ∉ V₂) {a b : V} (q : G.Walk a b)
    (hq : ∀ s ∈ q.support, s ∈ V₂) :
    ∃ r : (subdivideTwoCutGraph G V₂ x y v).Walk
        ⟨a, Or.inr (hq a q.start_mem_support)⟩ ⟨b, Or.inr (hq b q.end_mem_support)⟩,
      r.support.map Subtype.val = q.support := by
  have hadj_iff := subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2
  induction q with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a1 a2 _ h12 q' ih =>
    have ha1 := hq a1 List.mem_cons_self
    have ha2 := hq a2 (List.mem_cons_of_mem a1 q'.start_mem_support)
    obtain ⟨r', hr'⟩ := ih (fun s hs ↦ hq s (List.mem_cons_of_mem a1 hs))
    exact ⟨Walk.cons ((hadj_iff _ _).mpr (Or.inl ⟨ha1, ha2, h12⟩)) r',
      by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hr']⟩

/-- In a simple path `q`, every vertex of `q.takeUntil c` has index at most `q.support.idxOf c`. -/
private lemma idxOf_le_of_mem_takeUntil [DecidableEq V] {G : SimpleGraph V} {a b c d : V}
    {q : G.Walk a b} (hq : q.IsPath) (hc : c ∈ q.support) (hd : d ∈ (q.takeUntil c hc).support) :
    q.support.idxOf d ≤ q.support.idxOf c := by
  have hq_eq : q.support = (q.takeUntil c hc).support ++ (q.dropUntil c hc).support.tail := by
    rw [← Walk.support_append, q.take_spec hc]
  have hsub_len : (q.takeUntil c hc).support.length - 1 = q.support.idxOf c := by
    rw [hq_eq, List.idxOf_append_of_mem (Walk.end_mem_support _)]
    have hlen_pos : 0 < (q.takeUntil c hc).support.length :=
      List.length_pos_of_ne_nil (Walk.support_ne_nil _)
    have hlast : (q.takeUntil c hc).support.getLast (Walk.support_ne_nil _) = c :=
      Walk.getLast_support _
    have hget :
        (q.takeUntil c hc).support[(q.takeUntil c hc).support.length - 1]'(by omega) = c := by
      rw [← List.getLast_eq_getElem (Walk.support_ne_nil _), hlast]
    have h1 := List.Nodup.idxOf_getElem (hq.takeUntil hc).support_nodup
      ((q.takeUntil c hc).support.length - 1) (by omega)
    rw [hget] at h1
    exact h1.symm
  rw [← hsub_len, hq_eq, List.idxOf_append_of_mem hd]
  have hlt := List.idxOf_lt_length_of_mem hd
  omega

/-- Extract the second attachment `z'` of `K = compOf G₂'' S x'` along `pL.takeUntil u`, proving
`attachOf G₂'' S x' = {v', z'}` and `z'.val ∉ {v, x, y}`. -/
private lemma min_veSep_extract_attach [Finite V] [DecidableEq V] {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {v u : V} {e : Sym2 V} (huC : u ∈ C) {x y : V} {pL pR : G.Walk x y}
    {V₂ : Set V} (hsep : IsVESeparatingSet G C v e x y pL pR V₂)
    (hv_not2 : v ∉ V₂) (hu2 : u ∈ V₂) (huy : u ≠ y)
    {C₂'' : List (insert v V₂ : Set V)} (hC₂''_map : C₂''.map Subtype.val = v :: pL.support)
    {p₂'' : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨v, Or.inl rfl⟩ ⟨u, Or.inr hu2⟩}
    (hp₂'' : IsTuttePath (subdivideTwoCutGraph G V₂ x y v) C₂'' p₂'')
    (hx_not₂ : (⟨x, Or.inr hsep.left_mem_sideTwo⟩ : (insert v V₂ : Set V)) ∉ p₂''.support) :
    let V₂'' : Set V := insert v V₂
    let G₂'' := subdivideTwoCutGraph G V₂ x y v
    let v' : V₂'' := ⟨v, Or.inl rfl⟩
    let x' : V₂'' := ⟨x, Or.inr hsep.left_mem_sideTwo⟩
    let huL : u ∈ pL.support := hsep.mem_pL_of_mem_C_of_mem_V2 hC huC hu2
    ∃ z' : V₂'', z' ∈ attachOf G₂'' {t | t ∈ p₂''.support} x' ∧
      z'.val ∈ (pL.takeUntil u huL).support ∧ z' ≠ v' ∧ z'.val ≠ x ∧ z'.val ≠ y ∧
      attachOf G₂'' {t | t ∈ p₂''.support} x' = {v', z'} := by
  intro V₂'' G₂'' v' x' huL
  have hadj_iff :=
    subdivideTwoCutGraph_adj_iff G hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
  have hx'_C : x' ∈ C₂'' := by
    have hm : x ∈ C₂''.map Subtype.val := hC₂''_map ▸ List.mem_cons_of_mem v pL.start_mem_support
    rw [List.mem_map] at hm; obtain ⟨t, ht, htx⟩ := hm
    obtain rfl : x' = t := Subtype.ext htx.symm; exact ht
  have hA_le2 : (attachOf G₂'' {t | t ∈ p₂''.support} x').ncard ≤ 2 :=
    hp₂''.attach_le_two_of_mem_cycle x' hx'_C hx_not₂
  have hv'_A : v' ∈ attachOf G₂'' {t | t ∈ p₂''.support} x' :=
    mem_attachOf_iff.mpr ⟨p₂''.start_mem_support, x', self_mem_compOf hx_not₂,
      (hadj_iff v' x').mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
  obtain ⟨r_xu, hr_xus⟩ := min_veSep_lift_V2 hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
    (pL.takeUntil u huL) fun s hs ↦
      hsep.left_support_subset s (pL.support_takeUntil_subset_support huL hs)
  have hu'_S : (⟨u, Or.inr hu2⟩ : V₂'') ∈ ({t : V₂'' | t ∈ p₂''.support} : Set V₂'') :=
    p₂''.end_mem_support
  obtain ⟨z', hz'A, hz'r⟩ := exists_mem_attachOf_of_walk hx_not₂ hu'_S r_xu
  have hz_xu : z'.val ∈ (pL.takeUntil u huL).support := hr_xus ▸ List.mem_map.mpr ⟨z', hz'r, rfl⟩
  have hz2 : z'.val ∈ V₂ :=
    hsep.left_support_subset z'.val (pL.support_takeUntil_subset_support huL hz_xu)
  have hzv' : z' ≠ v' := fun hEq ↦ by
    have hzv_val : z'.val = v := congrArg Subtype.val hEq
    exact hv_not2 (hzv_val ▸ hz2)
  have hzx : z'.val ≠ x := fun hEq ↦ by
    obtain rfl : x' = z' := Subtype.ext hEq.symm
    exact hx_not₂ (mem_attachOf_iff.mp hz'A).left
  have hzy : z'.val ≠ y := fun hEq ↦
    notMem_dropUntil_of_mem_takeUntil hsep.isPath_left huL huy.symm (hEq ▸ hz_xu)
      (pL.dropUntil u huL).end_mem_support
  have hsub : ({v', z'} : Set V₂'') ⊆ attachOf G₂'' {t | t ∈ p₂''.support} x' := by
    rintro t (rfl | rfl)
    · exact hv'_A
    · exact hz'A
  have hcard2 : ({v', z'} : Set V₂'').ncard = 2 := Set.ncard_pair hzv'.symm
  exact ⟨z', hz'A, hz_xu, hzv', hzx, hzy,
    (Set.eq_of_subset_of_ncard_le hsub (hcard2 ▸ hA_le2) (Set.toFinite _)).symm⟩

/-- Every vertex of `pL.takeUntil z` strictly before `z` lies in `compOf G₂'' S x'` whenever
`attachOf G₂'' S x' = {v', z'}`. -/
private lemma min_veSep_prefix_in_comp [DecidableEq V] {G : SimpleGraph V} {C : List V}
    {v u : V} {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂) (hv_not2 : v ∉ V₂) (hu2 : u ∈ V₂)
    {p₂'' : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨v, Or.inl rfl⟩ ⟨u, Or.inr hu2⟩}
    (hx_not₂ : (⟨x, Or.inr hsep.left_mem_sideTwo⟩ : (insert v V₂ : Set V)) ∉ p₂''.support)
    {z' : (insert v V₂ : Set V)} (hzL : z'.val ∈ pL.support)
    (hA_eq : attachOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
      ⟨x, Or.inr hsep.left_mem_sideTwo⟩ = {⟨v, Or.inl rfl⟩, z'})
    {w : V} (hw : w ∈ (pL.takeUntil z'.val hzL).support) (hwz : w ≠ z'.val) :
    (⟨w, Or.inr (hsep.left_support_subset w (pL.support_takeUntil_subset_support hzL hw))⟩ :
      (insert v V₂ : Set V)) ∈
      compOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
        ⟨x, Or.inr hsep.left_mem_sideTwo⟩ := by
  let pL_xz := pL.takeUntil z'.val hzL
  have hnotS : ∀ {t : (insert v V₂ : Set V)} (ht : t.val ∈ (pL_xz.takeUntil w hw).support),
      t ∉ ({s : (insert v V₂ : Set V) | s ∈ p₂''.support} : Set (insert v V₂ : Set V)) := by
    intro t ht htS
    obtain ⟨rt, hrts⟩ := min_veSep_lift_V2 hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
      ((pL_xz.takeUntil w hw).takeUntil t.val ht) fun s hs ↦
        hsep.left_support_subset s (pL.support_takeUntil_subset_support hzL
          (pL_xz.support_takeUntil_subset_support hw
            ((pL_xz.takeUntil w hw).support_takeUntil_subset_support ht hs)))
    obtain ⟨a, haA, hart⟩ := exists_mem_attachOf_of_walk hx_not₂ htS (rt.copy rfl (Subtype.ext rfl))
    rw [Walk.support_copy] at hart
    have ha_pre : a.val ∈ (pL_xz.takeUntil w hw).support :=
      (pL_xz.takeUntil w hw).support_takeUntil_subset_support ht
        (hrts ▸ List.mem_map.mpr ⟨a, hart, rfl⟩)
    rw [hA_eq] at haA
    rcases haA with rfl | rfl
    · exact hv_not2 (hsep.left_support_subset v (pL.support_takeUntil_subset_support hzL
        (pL_xz.support_takeUntil_subset_support hw ha_pre)))
    · exact notMem_dropUntil_of_mem_takeUntil (hsep.isPath_left.takeUntil hzL) hw hwz.symm ha_pre
        (pL_xz.dropUntil w hw).end_mem_support
  obtain ⟨rw, hrws⟩ := min_veSep_lift_V2 hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
    (pL_xz.takeUntil w hw) fun s hs ↦
      hsep.left_support_subset s (pL.support_takeUntil_subset_support hzL
        (pL_xz.support_takeUntil_subset_support hw hs))
  exact mem_compOf_iff.mpr ⟨rw, fun t ht ↦ hnotS (hrws ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)⟩

/-- In the minimality proof, `e` must lie in the suffix `pL.dropUntil z` and `pL.dropUntil z` has
support length at least `3`. -/
private lemma min_veSep_suffix_edge_and_len [DecidableEq V] {G : SimpleGraph V} {C : List V}
    {v u : V} {e : Sym2 V} (hu_not_e : u ∉ e) {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂) (hu2 : u ∈ V₂) (huy : u ≠ y)
    {p₂'' : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨v, Or.inl rfl⟩ ⟨u, Or.inr hu2⟩}
    (he_mem₂ : ∃ e' ∈ p₂''.edges, e'.map Subtype.val = e)
    (huL : u ∈ pL.support) {z' : (insert v V₂ : Set V)}
    (hz_xu : z'.val ∈ (pL.takeUntil u huL).support) (hzy : z'.val ≠ y)
    (hpL_xz_inK : ∀ w (hw : w ∈ (pL.takeUntil z'.val
        (pL.support_takeUntil_subset_support huL hz_xu)).support), w ≠ z'.val →
      (⟨w, Or.inr (hsep.left_support_subset w
        (pL.support_takeUntil_subset_support _ hw))⟩ : (insert v V₂ : Set V)) ∈
        compOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
          ⟨x, Or.inr hsep.left_mem_sideTwo⟩) :
    let hzL := pL.support_takeUntil_subset_support huL hz_xu
    e ∈ (pL.dropUntil z'.val hzL).edges ∧ 3 ≤ (pL.dropUntil z'.val hzL).support.length := by
  intro hzL
  let pL_xz := pL.takeUntil z'.val hzL
  let pL_zy := pL.dropUntil z'.val hzL
  have he_pL_zy : e ∈ pL_zy.edges := by
    have he_app : e ∈ (pL_xz.append pL_zy).edges := by
      rw [pL.take_spec hzL]; exact hsep.edge_mem_left
    rw [Walk.edges_append, List.mem_append] at he_app
    refine he_app.resolve_left fun he_xz ↦ ?_
    obtain ⟨e', he'2, he'_eq⟩ := he_mem₂
    refine Sym2.ind (fun a b he'2 he'_eq ↦ ?_) e' he'2 he'_eq
    have he_ab : s(a.val, b.val) ∈ pL_xz.edges := by
      have hmap : Sym2.map Subtype.val s(a, b) = s(a.val, b.val) := rfl
      rw [← hmap, he'_eq]; exact he_xz
    by_cases haz : a.val = z'.val
    · have hb_xz := pL_xz.snd_mem_support_of_mem_edges he_ab
      have hbK := hpL_xz_inK b.val hb_xz
        fun h ↦ (pL_xz.adj_of_mem_edges he_ab).ne (haz.trans h.symm)
      have hb2' := hsep.left_support_subset b.val (pL.support_takeUntil_subset_support hzL hb_xz)
      have hb_eq : (⟨b.val, Or.inr hb2'⟩ : (insert v V₂ : Set V)) = b := Subtype.ext rfl
      exact (notMem_of_mem_compOf hbK).right (hb_eq.symm ▸ p₂''.snd_mem_support_of_mem_edges he'2)
    · have ha_xz := pL_xz.fst_mem_support_of_mem_edges he_ab
      have haK := hpL_xz_inK a.val ha_xz haz
      have ha2' := hsep.left_support_subset a.val (pL.support_takeUntil_subset_support hzL ha_xz)
      have ha_eq : (⟨a.val, Or.inr ha2'⟩ : (insert v V₂ : Set V)) = a := Subtype.ext rfl
      exact (notMem_of_mem_compOf haK).right (ha_eq.symm ▸ p₂''.fst_mem_support_of_mem_edges he'2)
  refine ⟨he_pL_zy, ?_⟩
  by_cases hzu : z'.val = u
  · refine Sym2.ind (fun a b he_ab hu_not ↦ ?_) e he_pL_zy hu_not_e
    have haz : a ≠ z'.val := fun h ↦ hu_not (by rw [← hzu, ← h]; exact Sym2.mem_mk_left a b)
    have hbz : b ≠ z'.val := fun h ↦ hu_not (by rw [← hzu, ← h]; exact Sym2.mem_mk_right a b)
    have hsub : ({z'.val, a, b} : Finset V) ⊆ pL_zy.support.toFinset := fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rw [List.mem_toFinset]
      rcases ht with rfl | rfl | rfl
      · exact pL_zy.start_mem_support
      · exact pL_zy.fst_mem_support_of_mem_edges he_ab
      · exact pL_zy.snd_mem_support_of_mem_edges he_ab
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, haz.symm, hbz.symm, or_self,
          not_false_eq_true]),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_singleton, (pL_zy.adj_of_mem_edges he_ab).ne,
          not_false_eq_true]),
      Finset.card_singleton,
      List.toFinset_card_of_nodup (hsep.isPath_left.dropUntil hzL).support_nodup] at hle
    exact hle
  · have hu_not_xz : u ∉ pL_xz.support := fun hu_xz ↦ by
      have heq := le_antisymm (idxOf_le_of_mem_takeUntil hsep.isPath_left huL hz_xu)
        (idxOf_le_of_mem_takeUntil hsep.isPath_left hzL hu_xz)
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hzL)
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem huL)
      exact hzu (by rw [← h1, ← h2]; congr 1)
    have hu_zy : u ∈ pL_zy.support := by
      have hm : u ∈ (pL_xz.append pL_zy).support := by rw [pL.take_spec hzL]; exact huL
      exact ((Walk.mem_support_append_iff pL_xz pL_zy).mp hm).resolve_left hu_not_xz
    have hsub : ({z'.val, u, y} : Finset V) ⊆ pL_zy.support.toFinset := fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rw [List.mem_toFinset]
      rcases ht with rfl | rfl | rfl
      · exact pL_zy.start_mem_support
      · exact hu_zy
      · exact pL_zy.end_mem_support
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, hzu, hzy, or_self,
          not_false_eq_true]),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_singleton, huy, not_false_eq_true]),
      Finset.card_singleton,
      List.toFinset_card_of_nodup (hsep.isPath_left.dropUntil hzL).support_nodup] at hle
    exact hle

/-- The reduced side `V₂' = V₂ \ Subtype.val '' K` contains `pL.dropUntil z`, meets `pR'` only
at `{z, y}`, and is closed under `G`-adjacency away from `{z, y}`. -/
private lemma min_veSep_reduced_side_props [DecidableEq V] {G : SimpleGraph V} {C : List V}
    {v u : V} {e : Sym2 V} {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂) (hv_not2 : v ∉ V₂) (hu2 : u ∈ V₂)
    {p₂'' : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨v, Or.inl rfl⟩ ⟨u, Or.inr hu2⟩}
    (hx_not₂ : (⟨x, Or.inr hsep.left_mem_sideTwo⟩ : (insert v V₂ : Set V)) ∉ p₂''.support)
    (hy_mem₂ : (⟨y, Or.inr hsep.right_mem_sideTwo⟩ : (insert v V₂ : Set V)) ∈ p₂''.support)
    {z' : (insert v V₂ : Set V)} (hzL : z'.val ∈ pL.support)
    (hz'A : z' ∈ attachOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
      ⟨x, Or.inr hsep.left_mem_sideTwo⟩)
    (hA_eq : attachOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
      ⟨x, Or.inr hsep.left_mem_sideTwo⟩ = {⟨v, Or.inl rfl⟩, z'})
    (hpL_xz_inK : ∀ w (hw : w ∈ (pL.takeUntil z'.val hzL).support), w ≠ z'.val →
      (⟨w, Or.inr (hsep.left_support_subset w
        (pL.support_takeUntil_subset_support hzL hw))⟩ : (insert v V₂ : Set V)) ∈
        compOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
          ⟨x, Or.inr hsep.left_mem_sideTwo⟩) :
    let K := compOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
      ⟨x, Or.inr hsep.left_mem_sideTwo⟩
    let V₂' : Set V := V₂ \ (Subtype.val '' K)
    let pR' : G.Walk z'.val y := (pL.takeUntil z'.val hzL).reverse.append pR
    (∀ w ∈ (pL.dropUntil z'.val hzL).support, w ∈ V₂') ∧
    (∀ w ∈ pR'.support, w ∈ V₂' → w = z'.val ∨ w = y) ∧
    (∀ a ∈ V₂', a ≠ z'.val → a ≠ y → ∀ b : V, G.Adj a b → b ∈ V₂') := by
  intro K V₂' pR'
  have hadj_iff :=
    subdivideTwoCutGraph_adj_iff G hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
  let pL_zy := pL.dropUntil z'.val hzL
  refine ⟨fun w hw ↦ ⟨hsep.left_support_subset w (pL.support_dropUntil_subset_support hzL hw), ?_⟩,
    fun w hw ⟨hw2, hw_notK⟩ ↦ ?_, fun a ⟨ha2, ha_notK⟩ haz hay b hab ↦ ?_⟩
  · rintro ⟨w', hw'K, rfl⟩
    have hwz : w'.val ≠ z'.val := fun hEq ↦ by
      obtain rfl : z' = w' := Subtype.ext hEq.symm
      exact (notMem_of_mem_compOf hw'K).right (mem_attachOf_iff.mp hz'A).left
    obtain ⟨r_wy, hr_wys⟩ := min_veSep_lift_V2 hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
      (pL_zy.dropUntil w'.val hw) fun s hs ↦ hsep.left_support_subset s
        (pL.support_dropUntil_subset_support hzL (pL_zy.support_dropUntil_subset_support hw hs))
    have hy'_S : (⟨y, Or.inr hsep.right_mem_sideTwo⟩ : (insert v V₂ : Set V)) ∈
        ({t : (insert v V₂ : Set V) | t ∈ p₂''.support} : Set (insert v V₂ : Set V)) := hy_mem₂
    obtain ⟨a, haA, har⟩ := exists_mem_attachOf_of_walk (notMem_of_mem_compOf hw'K).right hy'_S
      (r_wy.copy (Subtype.ext rfl) (Subtype.ext rfl))
    rw [attachOf_eq_of_mem_compOf hw'K, hA_eq] at haA
    rw [Walk.support_copy] at har
    have ha_drop : a.val ∈ (pL_zy.dropUntil w'.val hw).support :=
      hr_wys ▸ List.mem_map.mpr ⟨a, har, rfl⟩
    rcases haA with rfl | rfl
    · exact hv_not2 (hsep.left_support_subset v (pL.support_dropUntil_subset_support hzL
        (pL_zy.support_dropUntil_subset_support hw ha_drop)))
    · exact notMem_dropUntil_of_mem_takeUntil (hsep.isPath_left.dropUntil hzL) hw hwz.symm
        (pL_zy.takeUntil w'.val hw).start_mem_support ha_drop
  · rcases (Walk.mem_support_append_iff (pL.takeUntil z'.val hzL).reverse pR).mp hw with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      by_cases hwz : w = z'.val
      · exact Or.inl hwz
      · exact (hw_notK ⟨⟨w, Or.inr hw2⟩, hpL_xz_inK w h1 hwz, rfl⟩).elim
    · rcases hsep.right_support_inter w h2 hw2 with rfl | rfl
      · exact (hw_notK ⟨⟨w, Or.inr hsep.left_mem_sideTwo⟩, self_mem_compOf hx_not₂, rfl⟩).elim
      · exact Or.inr rfl
  · have hax : a ≠ x :=
      fun hEq ↦ ha_notK ⟨⟨x, Or.inr hsep.left_mem_sideTwo⟩, self_mem_compOf hx_not₂, hEq.symm⟩
    have hb2 := hsep.closed_of_ne a ha2 hax hay b hab
    refine ⟨hb2, fun ⟨b', hb'K, hbb'⟩ ↦ ?_⟩
    let a' : (insert v V₂ : Set V) := ⟨a, Or.inr ha2⟩
    have hab'' : (subdivideTwoCutGraph G V₂ x y v).Adj a' b' :=
      (hadj_iff a' b').mpr (Or.inl ⟨ha2, hbb' ▸ hb2, hbb' ▸ hab⟩)
    by_cases ha'S :
        a' ∈ ({t : (insert v V₂ : Set V) | t ∈ p₂''.support} : Set (insert v V₂ : Set V))
    · have ha'A : a' ∈ attachOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
          ⟨x, Or.inr hsep.left_mem_sideTwo⟩ := mem_attachOf_iff.mpr ⟨ha'S, b', hb'K, hab''⟩
      rw [hA_eq] at ha'A
      rcases ha'A with h1 | h2
      · have hav : a = v := congrArg Subtype.val h1
        exact hv_not2 (hav ▸ ha2)
      · exact haz (congrArg Subtype.val h2)
    · exact ha_notK ⟨a', mem_compOf_of_adj hb'K hab''.symm ha'S, rfl⟩

/-- Path, intersection, and edge-partition properties for the shifted boundary pair
`(pL.dropUntil z, (pL.takeUntil z).reverse.append pR)`. -/
private lemma min_veSep_shifted_paths [DecidableEq V] {G : SimpleGraph V} {C : List V}
    {v : V} {e : Sym2 V} {x y z : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂) (hzL : z ∈ pL.support)
    (hzx : z ≠ x) (hzy : z ≠ y) :
    let pL_zy := pL.dropUntil z hzL
    let pR' : G.Walk z y := (pL.takeUntil z hzL).reverse.append pR
    z ∈ C ∧ pR'.IsPath ∧
    (∀ w, w ∈ pL_zy.support → w ∈ pR'.support → w = z ∨ w = y) ∧
    (∀ e' : Sym2 V, e' ∈ cycleEdgeSet C ↔ e' ∈ pL_zy.edges ∨ e' ∈ pR'.edges) ∧
    (∀ e' : Sym2 V, e' ∈ pL_zy.edges → e' ∉ pR'.edges) ∧
    3 ≤ pR'.support.length := by
  intro pL_zy pR'
  have hzC : z ∈ C := by
    have hnot_nil : ¬ pL.Nil := by
      cases hpL0 : pL with | nil => exact (hsep.ne rfl).elim | cons _ _ => intro h; cases h
    obtain ⟨e0, he0, hze0⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnot_nil).mp hzL
    refine Sym2.ind (fun a b he0 hze0 ↦ ?_) e0 he0 hze0
    obtain ⟨haC, hbC⟩ := mem_of_mem_cycleEdgeSet ((hsep.mem_cycleEdgeSet_iff _).mpr (Or.inl he0))
    rcases Sym2.mem_iff.mp hze0 with rfl | rfl
    · exact haC
    · exact hbC
  have hpR'_path : pR'.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hsep.isPath_left.takeUntil hzL).reverse.support_nodup,
      hsep.isPath_right.support_nodup.tail, fun s hs t ht hst ↦ ?_⟩
    subst hst; rw [Walk.support_reverse, List.mem_reverse] at hs
    rcases hsep.inter_support_eq s (pL.support_takeUntil_subset_support hzL hs)
        (List.mem_of_mem_tail ht) with rfl | rfl
    · cases hpRs : pR.support with
      | nil => exact (Walk.support_ne_nil pR hpRs).elim
      | cons h0 t0 =>
        have hh0 : h0 = s := by simpa only [hpRs, List.head_cons] using Walk.head_support pR
        have hnd := hsep.isPath_right.support_nodup
        rw [hpRs, List.nodup_cons] at hnd; rw [hpRs, List.tail_cons] at ht
        exact hnd.left (hh0 ▸ ht)
    · exact notMem_dropUntil_of_mem_takeUntil hsep.isPath_left hzL hzy.symm hs pL_zy.end_mem_support
  refine ⟨hzC, hpR'_path, fun w hw1 hw2 ↦ ?_, fun e' ↦ ?_, fun e' he1 he2 ↦ ?_, ?_⟩
  · rcases (Walk.mem_support_append_iff (pL.takeUntil z hzL).reverse pR).mp hw2 with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      by_cases hwz : w = z; · exact Or.inl hwz
      · exact (notMem_dropUntil_of_mem_takeUntil hsep.isPath_left hzL hwz h1 hw1).elim
    · rcases hsep.inter_support_eq w (pL.support_dropUntil_subset_support hzL hw1) h2 with rfl | rfl
      · exact (notMem_dropUntil_of_mem_takeUntil hsep.isPath_left hzL hzx.symm
          (pL.takeUntil z hzL).start_mem_support hw1).elim
      · exact Or.inr rfl
  · have hspec : (pL.takeUntil z hzL).append pL_zy = pL := pL.take_spec hzL
    have heL : e' ∈ pL.edges ↔ e' ∈ (pL.takeUntil z hzL).edges ∨ e' ∈ pL_zy.edges := by
      have h1 : e' ∈ ((pL.takeUntil z hzL).append pL_zy).edges ↔
          e' ∈ (pL.takeUntil z hzL).edges ∨ e' ∈ pL_zy.edges := by
        rw [Walk.edges_append, List.mem_append]
      rwa [hspec] at h1
    rw [hsep.mem_cycleEdgeSet_iff, heL]
    simp only [pR', Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
    tauto
  · simp only [pR', Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he2
    rcases he2 with h1 | h2
    · have hnd : ((pL.takeUntil z hzL).append pL_zy).edges.Nodup := by
        rw [pL.take_spec hzL]; exact hsep.isPath_left.edges_nodup
      rw [Walk.edges_append, List.nodup_append] at hnd
      exact hnd.right.right e' h1 e' he1 rfl
    · have h1 : e' ∈ ((pL.takeUntil z hzL).append pL_zy).edges := by
        rw [Walk.edges_append, List.mem_append]; exact Or.inr he1
      rw [pL.take_spec hzL] at h1
      exact hsep.disjoint_edges e' h1 h2
  · have hsub : pR.support.toFinset ⊆ pR'.support.toFinset := fun t ht ↦ by
      rw [List.mem_toFinset] at ht ⊢
      exact (Walk.mem_support_append_iff (pL.takeUntil z hzL).reverse pR).mpr (Or.inr ht)
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hsep.isPath_right.support_nodup,
      List.toFinset_card_of_nodup hpR'_path.support_nodup] at hle
    exact hsep.three_le_right_support_length.trans hle

/-- **Subdivided two-cut minimality lemma**: if `(x, y, pL, pR, V₂)` minimizes `V₂.ncard` among
all `(v, e)`-separating sets, `u ∈ C ∩ (V₂ \ {x, y})`, `u ∉ e`, `v ∉ {x, y}`, and `p₂''` is a
`C₂''`-Tutte `v'`--`u'` path in `G₂'' = subdivideTwoCutGraph G V₂ x y v` containing `e` and
covering `y'`, then `x' ∈ p₂''.support`. -/
theorem mem_support_of_min_isVESeparatingSet [Finite V] {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {v u : V} {e : Sym2 V} (huC : u ∈ C) (hu_not_e : u ∉ e)
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂)
    (hmin : ∀ (x' y' : V) (pL' pR' : G.Walk x' y') (V₂' : Set V),
      IsVESeparatingSet G C v e x' y' pL' pR' V₂' → V₂.ncard ≤ V₂'.ncard)
    (hvx : v ≠ x) (hvy : v ≠ y) (hu2 : u ∈ V₂) (_hux : u ≠ x) (huy : u ≠ y)
    {C₂'' : List (insert v V₂ : Set V)}
    (hC₂''_map : C₂''.map Subtype.val = v :: pL.support)
    {p₂'' : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨v, Or.inl rfl⟩ ⟨u, Or.inr hu2⟩}
    (hp₂'' : IsTuttePath (subdivideTwoCutGraph G V₂ x y v) C₂'' p₂'')
    (he_mem₂ : ∃ e' ∈ p₂''.edges, e'.map Subtype.val = e)
    (hy_mem₂ : (⟨y, Or.inr hsep.right_mem_sideTwo⟩ : (insert v V₂ : Set V)) ∈ p₂''.support) :
    (⟨x, Or.inr hsep.left_mem_sideTwo⟩ : (insert v V₂ : Set V)) ∈ p₂''.support := by
  classical
  by_contra hx_not₂
  have hv_not2 : v ∉ V₂ :=
    fun hv2 ↦ (hsep.right_support_inter v hsep.vertex_mem_right hv2).elim hvx hvy
  have huL : u ∈ pL.support := hsep.mem_pL_of_mem_C_of_mem_V2 hC huC hu2
  obtain ⟨z', hz'A, hz_xu, _, hzx, hzy, hA_eq⟩ :=
    min_veSep_extract_attach hC huC hsep hv_not2 hu2 huy hC₂''_map hp₂'' hx_not₂
  have hzL : z'.val ∈ pL.support := pL.support_takeUntil_subset_support huL hz_xu
  have hpL_xz_inK : ∀ w (hw : w ∈ (pL.takeUntil z'.val hzL).support), w ≠ z'.val →
      (⟨w, Or.inr (hsep.left_support_subset w
        (pL.support_takeUntil_subset_support hzL hw))⟩ : (insert v V₂ : Set V)) ∈
        compOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
          ⟨x, Or.inr hsep.left_mem_sideTwo⟩ :=
    fun _ hw hwz ↦ min_veSep_prefix_in_comp hsep hv_not2 hu2 hx_not₂ hzL hA_eq hw hwz
  obtain ⟨he_pL_zy, hpL_zy_len⟩ :=
    min_veSep_suffix_edge_and_len hu_not_e hsep hu2 huy he_mem₂ huL hz_xu hzy hpL_xz_inK
  obtain ⟨hpL'_sub, hpR'_inter, hcut2'⟩ :=
    min_veSep_reduced_side_props hsep hv_not2 hu2 hx_not₂ hy_mem₂ hzL hz'A hA_eq hpL_xz_inK
  obtain ⟨hzC, hpR'_path, hinter', hC_edges', hdisj_edges', hpR'_len⟩ :=
    min_veSep_shifted_paths hsep hzL hzx hzy
  let K := compOf (subdivideTwoCutGraph G V₂ x y v) {t | t ∈ p₂''.support}
    ⟨x, Or.inr hsep.left_mem_sideTwo⟩
  let V₂' : Set V := V₂ \ (Subtype.val '' K)
  have hsep' : IsVESeparatingSet G C v e z'.val y (pL.dropUntil z'.val hzL)
      ((pL.takeUntil z'.val hzL).reverse.append pR) V₂' :=
    ⟨hzy, hzC, hsep.right_mem_cycle, hsep.isPath_left.dropUntil hzL, hpR'_path, hinter', hC_edges',
      hdisj_edges', he_pL_zy,
      (Walk.mem_support_append_iff _ pR).mpr (Or.inr hsep.vertex_mem_right), hpL_zy_len, hpR'_len,
      hpL'_sub, hpR'_inter, hcut2', by
        obtain ⟨w, hw2, hwv⟩ := hsep.exists_notMem_ne; exact ⟨w, fun h ↦ hw2 h.left, hwv⟩⟩
  have hlt : V₂'.ncard < V₂.ncard := Set.ncard_lt_ncard
    (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun hEq ↦
      (hEq.symm ▸ hsep.left_mem_sideTwo).right
        ⟨⟨x, Or.inr hsep.left_mem_sideTwo⟩, self_mem_compOf hx_not₂, rfl⟩⟩) (Set.toFinite _)
  exact absurd (hmin z'.val y _ _ V₂' hsep') (not_le.mpr hlt)

/-- Lift an edge `e ∈ pL.edges` to `cycleEdgeSet C₂` whenever `C₂.map Subtype.val = pL.support`. -/
private lemma exists_edge_cycleEdgeSet_of_map_eq {G : SimpleGraph V} {D : Set V}
    {x y : V} {pL : G.Walk x y} {C₂ : List D} (hC₂_map : C₂.map Subtype.val = pL.support)
    {e : Sym2 V} (heL : e ∈ pL.edges) :
    ∃ e₂ : Sym2 D, e₂ ∈ cycleEdgeSet C₂ ∧ e₂.map Subtype.val = e := by
  refine Sym2.ind (fun a b heL ↦ ?_) e heL
  rw [Walk.edges_eq_zipWith_support, List.mem_iff_getElem] at heL
  obtain ⟨j, hj_zip, hj_eq⟩ := heL
  have hziplen : (List.zipWith (s(·, ·)) pL.support pL.support.tail).length =
      pL.support.length - 1 := by
    rw [List.length_zipWith, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)]
  simp only [List.getElem_zipWith, List.getElem_tail] at hj_eq
  have hlen : C₂.length = pL.support.length := by
    have h := congrArg List.length hC₂_map; simpa only [List.length_map] using h
  have hj : j < C₂.length := by omega
  have hj1 : j + 1 < C₂.length := by omega
  have hget : ∀ (k : ℕ) (hk : k < C₂.length),
      (C₂[k]'hk).val = pL.support[k]'(hlen ▸ hk) := fun k hk ↦ by
    have h1 := congrArg (fun M ↦ M[k]?) hC₂_map
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (hlen ▸ hk), Option.map_some, Option.some.injEq] at h1
    exact h1
  refine ⟨s(C₂[j]'hj, C₂[j + 1]'hj1), ⟨j, hj, by simp only [Nat.mod_eq_of_lt hj1]⟩, ?_⟩
  have hmap : Sym2.map Subtype.val s(C₂[j]'hj, C₂[j + 1]'hj1) =
      s((C₂[j]'hj).val, (C₂[j + 1]'hj1).val) := rfl
  rw [hmap, hget j hj, hget (j + 1) hj1, hj_eq]

/-- A non-trivial walk `a → b` with `a ≠ b` starts with an explicit first edge and tail walk. -/
private lemma exists_first_step_of_ne {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (p : G.Walk a b) : ∃ (w : V) (hstep : G.Adj a w) (q : G.Walk w b), p = Walk.cons hstep q := by
  cases p with
  | nil => exact (hab rfl).elim
  | cons hstep q => exact ⟨_, hstep, q, rfl⟩

/-- Every simple cycle contains at least one edge different from a given unordered pair `e₀`. -/
private lemma exists_cycleEdge_ne {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    (e₀ : Sym2 V) : ∃ e₁ ∈ cycleEdgeSet C, e₁ ≠ e₀ := by
  obtain ⟨hnd, hlen, _⟩ := hC
  let eA := s(C[0]'(by omega), C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)))
  let eB := s(C[1]'(by omega), C[(1 + 1) % C.length]'(Nat.mod_lt _ (by omega)))
  by_cases hA : eA ≠ e₀
  · exact ⟨eA, ⟨0, by omega, rfl⟩, hA⟩
  · push Not at hA
    refine ⟨eB, ⟨1, by omega, rfl⟩, fun hB ↦ ?_⟩
    have heqAB : eA = eB := hA.trans hB.symm
    simp only [eA, eB, Nat.mod_eq_of_lt (by omega : 0 + 1 < C.length),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < C.length)] at heqAB
    rcases Sym2.eq_iff.mp heqAB with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega
    · have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega

universe u

/-- Inductive step when `v = x` and `u ∈ V₂ \ {x, y}`: either splice across `{v, y}` when the
recursive path in `G₂'` uses `s(v, y)` or lift directly when it avoids `s(v, y)`. -/
private lemma exists_tuttePath_of_veSep_v_eq_left {V : Type u} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v u : V} (hvC : v ∈ C) (huC : u ∈ C) (hvu : v ≠ u)
    {e : Sym2 V} {y : V} {pL pR : G.Walk v y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e v y pL pR V₂) (hu2 : u ∈ V₂)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C' : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C' →
      ∀ {v' u' : W}, v' ∈ C' → u' ∈ C' → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C' →
        ∃ p : H.Walk v' u', IsTuttePath H C' p ∧ e' ∈ p.edges) :
    ∃ p : G.Walk v u, IsTuttePath G C p ∧ e ∈ p.edges := by
  let V₁ := twoCutSideOne V₂ v y
  obtain ⟨C₁, _, hCG₁, hC₁_map, _⟩ := twoCutSplit_circuit hCG hsep.ne left_mem_twoCutSideOne
    right_mem_twoCutSideOne hsep.isPath_right hsep.isPath_left
    (fun z hR hL ↦ hsep.inter_support_eq z hL hR)
    (fun e' ↦ by rw [hsep.mem_cycleEdgeSet_iff e', or_comm]) hsep.right_support_subset_sideOne
    hsep.left_support_inter_sideOne hsep.three_le_right_support_length hsep.closed_sideOne_of_ne
  obtain ⟨C₂, _, hCG₂, hC₂_map, _⟩ := twoCutSplit_circuit hCG hsep.ne hsep.left_mem_sideTwo
    hsep.right_mem_sideTwo hsep.isPath_left hsep.isPath_right hsep.inter_support_eq
    hsep.mem_cycleEdgeSet_iff hsep.left_support_subset hsep.right_support_inter
    hsep.three_le_left_support_length hsep.closed_of_ne
  have hC1_sub : ∀ z : V₁, z.val ∈ C → z ∈ C₁ := fun z hzC ↦ by
    have hzR := hsep.mem_pR_of_mem_C_of_mem_sideOne hCG.outer.cycle hzC z.property
    rw [← hC₁_map, List.mem_map] at hzR; obtain ⟨t, ht, htz⟩ := hzR
    obtain rfl : z = t := Subtype.ext htz.symm; exact ht
  have hC2_sub : ∀ z : V₂, z.val ∈ C → z ∈ C₂ := fun z hzC ↦ by
    have hzL := hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hzC z.property
    rw [← hC₂_map, List.mem_map] at hzL; obtain ⟨t, ht, htz⟩ := hzL
    obtain rfl : z = t := Subtype.ext htz.symm; exact ht
  obtain ⟨e0, he0_C2, he0_map⟩ := exists_edge_cycleEdgeSet_of_map_eq hC₂_map hsep.edge_mem_left
  have he0_ne : e0 ≠ s(⟨v, hsep.left_mem_sideTwo⟩, ⟨y, hsep.right_mem_sideTwo⟩) := fun hEq ↦ by
    have h1 : e = s(v, y) := by rw [← he0_map, hEq]; rfl
    exact hsep.notMem_edges_xy_pL (h1 ▸ hsep.edge_mem_left)
  obtain ⟨p₂, hp₂, he0_p2⟩ := ih hsep.card_V2_lt hCG₂ (hC2_sub ⟨v, hsep.left_mem_sideTwo⟩ hvC)
    (hC2_sub ⟨u, hu2⟩ huC) (fun hEq ↦ hvu (congrArg Subtype.val hEq)) he0_C2
  by_cases hxy_p2 : s((⟨v, hsep.left_mem_sideTwo⟩ : V₂), ⟨y, hsep.right_mem_sideTwo⟩) ∈ p₂.edges
  · obtain ⟨e₁, he₁_C1, he₁_ne⟩ := exists_cycleEdge_ne hCG₁.outer.cycle
      s(⟨v, left_mem_twoCutSideOne⟩, ⟨y, right_mem_twoCutSideOne⟩)
    obtain ⟨p₁, hp₁, he₁_p1⟩ := ih hsep.card_sideOne_lt hCG₁
      (hC1_sub ⟨v, left_mem_twoCutSideOne⟩ hvC)
      (hC1_sub ⟨y, right_mem_twoCutSideOne⟩ hsep.right_mem_cycle)
      (fun hEq ↦ hsep.ne (congrArg Subtype.val hEq)) he₁_C1
    obtain ⟨p, hp, -, hp_edges⟩ := isTuttePath_splice_edge hsep.left_mem_sideTwo
      hsep.right_mem_sideTwo left_mem_twoCutSideOne right_mem_twoCutSideOne
      (fun z ↦ (mem_twoCutSideOne_or_mem V₂ v y z).symm)
      (fun _ hz2 hz1 ↦ eq_left_or_eq_right_of_mem_twoCutSideOne hz1 hz2)
      hsep.closed_of_ne hsep.closed_sideOne_of_ne hC2_sub hC1_sub hp₂ hxy_p2 hp₁
      (notMem_edges_endpoints_of_mem_edges_ne hp₁.isPath he₁_p1 he₁_ne)
    exact ⟨p, hp, (hp_edges e).mpr (Or.inl ⟨e0, he0_p2, he0_ne, he0_map⟩)⟩
  · obtain ⟨p, hp, -, hp_edges⟩ := isTuttePath_of_avoiding_virtual_edge hsep.ne
      hsep.left_mem_sideTwo hsep.right_mem_sideTwo (mem_twoCutSideOne_or_mem V₂ v y)
      (fun _ ↦ eq_left_or_eq_right_of_mem_twoCutSideOne) hsep.closed_sideOne_of_ne hsep.closed_of_ne
      (hC2_sub ⟨y, hsep.right_mem_sideTwo⟩ hsep.right_mem_cycle) hC2_sub hp₂ hxy_p2
    exact ⟨p, hp, (hp_edges e).mpr ⟨e0, he0_p2, he0_map⟩⟩

/-- Subdivided gluing step when `p₂''` starts `v' -- x'` (symmetric to `v' -- y'` via
`hsep.swap`). -/
private lemma exists_tuttePath_of_subdivide_start_left {V : Type u} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v u : V} (hvC : v ∈ C) (huC : u ∈ C) {e : Sym2 V}
    (hu_not_e : u ∉ e) {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂)
    (hmin : ∀ (x' y' : V) (pL' pR' : G.Walk x' y') (V₂' : Set V),
      IsVESeparatingSet G C v e x' y' pL' pR' V₂' → V₂.ncard ≤ V₂'.ncard)
    (hvx : v ≠ x) (hvy : v ≠ y) (hv_not2 : v ∉ V₂) (hu2 : u ∈ V₂) (hux : u ≠ x) (huy : u ≠ y)
    {C₁ : List (twoCutSideOne V₂ x y)}
    {γ₁ : ∀ ⦃a b : twoCutSideOne V₂ x y⦄, (addEdge (G.induce (twoCutSideOne V₂ x y))
      ⟨x, left_mem_twoCutSideOne⟩ ⟨y, right_mem_twoCutSideOne⟩).Adj a b →
        _root_.Path (ν a.val) (ν b.val)}
    (hCG₁ : IsCircuitGraph (addEdge (G.induce (twoCutSideOne V₂ x y)) ⟨x, left_mem_twoCutSideOne⟩
      ⟨y, right_mem_twoCutSideOne⟩) (ν ∘ Subtype.val) γ₁ C₁)
    (hxy_C₁ : s((⟨x, left_mem_twoCutSideOne⟩ : twoCutSideOne V₂ x y),
      ⟨y, right_mem_twoCutSideOne⟩) ∈ cycleEdgeSet C₁)
    (hC1_sub : ∀ z : twoCutSideOne V₂ x y, z.val ∈ C → z ∈ C₁)
    {C₂'' : List (insert v V₂ : Set V)} (hC₂''_map : C₂''.map Subtype.val = v :: pL.support)
    (hv'_C : (⟨v, Or.inl rfl⟩ : (insert v V₂ : Set V)) ∈ C₂'')
    (hC2''_sub : ∀ z : V₂, z.val ∈ C → (⟨z.val, Or.inr z.property⟩ : (insert v V₂ : Set V)) ∈ C₂'')
    {p₂'' : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨v, Or.inl rfl⟩ ⟨u, Or.inr hu2⟩}
    (hp₂'' : IsTuttePath (subdivideTwoCutGraph G V₂ x y v) C₂'' p₂'')
    {hvw : (subdivideTwoCutGraph G V₂ x y v).Adj ⟨v, Or.inl rfl⟩ ⟨x, Or.inr hsep.left_mem_sideTwo⟩}
    {q₂ : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨x, Or.inr hsep.left_mem_sideTwo⟩ ⟨u, Or.inr hu2⟩}
    (hp₂_eq : p₂'' = Walk.cons hvw q₂) {e'' : Sym2 (insert v V₂ : Set V)}
    (he''_p2 : e'' ∈ p₂''.edges) (hv'_not_e'' : (⟨v, Or.inl rfl⟩ : (insert v V₂ : Set V)) ∉ e'')
    (he''_map : e''.map Subtype.val = e)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C' : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C' →
      ∀ {v' u' : W}, v' ∈ C' → u' ∈ C' → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C' →
        ∃ p : H.Walk v' u', IsTuttePath H C' p ∧ e' ∈ p.edges) :
    ∃ p : G.Walk v u, IsTuttePath G C p ∧ e ∈ p.edges := by
  let V₁ := twoCutSideOne V₂ x y
  let V₂'' : Set V := insert v V₂
  have hG₂_iff :=
    subdivideTwoCutGraph_swap_adj (G := G) hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
  let f2 : subdivideTwoCutGraph G V₂ x y v →g subdivideTwoCutGraph G V₂ y x v :=
    ⟨id, fun h ↦ (hG₂_iff _ _).mp h⟩
  let C₂''_rev : List V₂'' := ⟨v, Or.inl rfl⟩ :: C₂''.tail.reverse
  have hC₂''_rev_map : C₂''_rev.map Subtype.val = v :: pL.reverse.support := by
    have htail : C₂''.tail.map Subtype.val = pL.support := by
      simpa only [List.map_tail, List.tail_cons] using congrArg List.tail hC₂''_map
    simp only [C₂''_rev, List.map_cons, List.map_reverse, Walk.support_reverse]; rw [htail]
  have hp₂''_sw := isTuttePath_of_adj_iff hG₂_iff (hp₂''.of_cycle_subset fun z hz ↦
    (List.mem_cons.mp hz).elim (· ▸ hv'_C) fun hzt ↦ List.mem_of_mem_tail (List.mem_reverse.mp hzt))
  have hf2_edges : (p₂''.map f2).edges = p₂''.edges := by
    have hmap : Sym2.map (⇑f2) = id := Sym2.map_id
    rw [Walk.edges_map, hmap, List.map_id]
  have hf2_supp : (p₂''.map f2).support = p₂''.support := by
    rw [Walk.support_map]; exact List.map_id p₂''.support
  have hy_mem₂ : (⟨y, Or.inr hsep.right_mem_sideTwo⟩ : V₂'') ∈ p₂''.support := by
    have hm := mem_support_of_min_isVESeparatingSet hCG.outer.cycle huC hu_not_e hsep.swap hmin
      hvy hvx hu2 huy hux hC₂''_rev_map hp₂''_sw ⟨e'', hf2_edges.symm ▸ he''_p2, he''_map⟩
      (by
        rw [hf2_supp, hp₂_eq, Walk.support_cons]
        exact List.mem_cons_of_mem _ q₂.start_mem_support)
    rwa [hf2_supp] at hm
  obtain ⟨p₁'', hp₁'', hxy_p1⟩ := ih hsep.card_sideOne_lt hCG₁
    (hC1_sub ⟨v, hsep.right_support_subset_sideOne v hsep.vertex_mem_right⟩ hvC)
    (hC1_sub ⟨y, right_mem_twoCutSideOne⟩ hsep.right_mem_cycle)
    (fun hEq ↦ hvy (congrArg Subtype.val hEq)) hxy_C₁
  have hG₁_iff : ∀ a b : V₁, (addEdge (G.induce V₁) ⟨x, left_mem_twoCutSideOne⟩
      ⟨y, right_mem_twoCutSideOne⟩).Adj a b ↔ (addEdge (G.induce V₁) ⟨y, right_mem_twoCutSideOne⟩
      ⟨x, left_mem_twoCutSideOne⟩).Adj a b := fun _ _ ↦ by simp only [addEdge_adj, Sym2.eq_swap]
  let f1 : addEdge (G.induce V₁) ⟨x, left_mem_twoCutSideOne⟩ ⟨y, right_mem_twoCutSideOne⟩ →g
      addEdge (G.induce V₁) ⟨y, right_mem_twoCutSideOne⟩ ⟨x, left_mem_twoCutSideOne⟩ :=
    ⟨id, fun h ↦ (hG₁_iff _ _).mp h⟩
  obtain ⟨p, hp, hp_edges⟩ := isTuttePath_of_subdivide_glue right_mem_twoCutSideOne
    left_mem_twoCutSideOne hsep.right_mem_sideTwo hsep.left_mem_sideTwo hv_not2
    (mem_twoCutSideOne_or_mem V₂ x y)
    (fun _ hz1 hz2 ↦ (eq_left_or_eq_right_of_mem_twoCutSideOne hz1 hz2).symm)
    (fun z hz1 hzy hzx ↦ hsep.closed_sideOne_of_ne z hz1 hzx hzy)
    (fun z hz2 hzy hzx ↦ hsep.closed_of_ne z hz2 hzx hzy) hC1_sub hC2''_sub
    (fun a b ↦ (hG₂_iff a b).trans (subdivideTwoCutGraph_adj_iff G hsep.right_mem_sideTwo
      hsep.left_mem_sideTwo hv_not2 a b))
    (isTuttePath_of_adj_iff hG₁_iff hp₁'')
    (by
      have hmap : Sym2.map (⇑f1) = id := Sym2.map_id
      rw [Walk.edges_map, hmap, List.map_id, Sym2.eq_swap]
      exact hxy_p1)
    hp₂'' ⟨hvw, q₂, hp₂_eq⟩ hy_mem₂
  exact ⟨p, hp, he''_map ▸ hp_edges e'' he''_p2 hv'_not_e''⟩

/-- Inductive step when `u ∈ V₂ \ {x, y}` and `v ∉ {x, y}` via `twoCutSubdivide_circuit` and
`mem_support_of_min_isVESeparatingSet`. -/
private lemma exists_tuttePath_of_veSep_subdivide {V : Type u} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v u : V} (hvC : v ∈ C) (huC : u ∈ C) (hvu : v ≠ u)
    {e : Sym2 V} (hu_not_e : u ∉ e) {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂)
    (hmin : ∀ (x' y' : V) (pL' pR' : G.Walk x' y') (V₂' : Set V),
      IsVESeparatingSet G C v e x' y' pL' pR' V₂' → V₂.ncard ≤ V₂'.ncard)
    (hvx : v ≠ x) (hvy : v ≠ y) (hu2 : u ∈ V₂) (hux : u ≠ x) (huy : u ≠ y)
    {C₁ : List (twoCutSideOne V₂ x y)}
    {γ₁ : ∀ ⦃a b : twoCutSideOne V₂ x y⦄, (addEdge (G.induce (twoCutSideOne V₂ x y))
      ⟨x, left_mem_twoCutSideOne⟩ ⟨y, right_mem_twoCutSideOne⟩).Adj a b →
        _root_.Path (ν a.val) (ν b.val)}
    (hCG₁ : IsCircuitGraph (addEdge (G.induce (twoCutSideOne V₂ x y)) ⟨x, left_mem_twoCutSideOne⟩
      ⟨y, right_mem_twoCutSideOne⟩) (ν ∘ Subtype.val) γ₁ C₁)
    (hxy_C₁ : s((⟨x, left_mem_twoCutSideOne⟩ : twoCutSideOne V₂ x y),
      ⟨y, right_mem_twoCutSideOne⟩) ∈ cycleEdgeSet C₁)
    (hC1_sub : ∀ z : twoCutSideOne V₂ x y, z.val ∈ C → z ∈ C₁)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C' : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C' →
      ∀ {v' u' : W}, v' ∈ C' → u' ∈ C' → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C' →
        ∃ p : H.Walk v' u', IsTuttePath H C' p ∧ e' ∈ p.edges) :
    ∃ p : G.Walk v u, IsTuttePath G C p ∧ e ∈ p.edges := by
  have hv_not2 : v ∉ V₂ :=
    fun hv2 ↦ (hsep.right_support_inter v hsep.vertex_mem_right hv2).elim hvx hvy
  obtain ⟨C₂'', _, hCG₂'', hC₂''_map, hpL_in_C₂''⟩ := twoCutSubdivide_circuit hCG hsep hvx hvy
  let V₂'' : Set V := insert v V₂
  have hv'_C : (⟨v, Or.inl rfl⟩ : V₂'') ∈ C₂'' := by
    have hm : v ∈ C₂''.map Subtype.val := hC₂''_map ▸ List.mem_cons_self
    rw [List.mem_map] at hm; obtain ⟨t, ht, htv⟩ := hm
    obtain rfl : (⟨v, Or.inl rfl⟩ : V₂'') = t := Subtype.ext htv.symm; exact ht
  have hC2''_sub : ∀ z : V₂, z.val ∈ C → (⟨z.val, Or.inr z.property⟩ : V₂'') ∈ C₂'' :=
    fun z hzC ↦ by
    have hzL := hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hzC z.property
    have hm : z.val ∈ C₂''.map Subtype.val := hC₂''_map ▸ List.mem_cons_of_mem v hzL
    rw [List.mem_map] at hm; obtain ⟨t, ht, htz⟩ := hm
    obtain rfl : (⟨z.val, Or.inr z.property⟩ : V₂'') = t := Subtype.ext htz.symm; exact ht
  obtain ⟨e'', he''_C, hv'_not_e'', he''_map⟩ :
      ∃ e'' : Sym2 V₂'', e'' ∈ cycleEdgeSet C₂'' ∧ (⟨v, Or.inl rfl⟩ : V₂'') ∉ e'' ∧
        e''.map Subtype.val = e := by
    refine Sym2.ind (fun a b heL ↦ ?_) e hsep.edge_mem_left
    have ha2 := hsep.left_support_subset a (pL.fst_mem_support_of_mem_edges heL)
    have hb2 := hsep.left_support_subset b (pL.snd_mem_support_of_mem_edges heL)
    refine ⟨s(⟨a, Or.inr ha2⟩, ⟨b, Or.inr hb2⟩), hpL_in_C₂'' _ _ heL, fun hv_mem ↦ ?_, rfl⟩
    rcases Sym2.mem_iff.mp hv_mem with h1 | h2
    · have hEq : v = a := congrArg Subtype.val h1; exact hv_not2 (hEq ▸ ha2)
    · have hEq : v = b := congrArg Subtype.val h2; exact hv_not2 (hEq ▸ hb2)
  obtain ⟨p₂'', hp₂'', he''_p2⟩ := ih hsep.card_insert_v_V2_lt hCG₂'' hv'_C
    (hC2''_sub ⟨u, hu2⟩ huC) (fun hEq ↦ hvu (congrArg Subtype.val hEq)) he''_C
  obtain ⟨w, hvw, q₂, hp₂_eq⟩ := exists_first_step_of_ne
    (fun hEq ↦ hvu (congrArg Subtype.val hEq)) p₂''
  have hw_xy : w.val = x ∨ w.val = y := by
    rcases (subdivideTwoCutGraph_adj_iff G hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
      ⟨v, Or.inl rfl⟩ w).mp hvw with ⟨hv2, -, -⟩ | ⟨-, hwx | hwy⟩ | ⟨-, hvx' | hvy'⟩
    · exact (hv_not2 hv2).elim
    · exact Or.inl hwx
    · exact Or.inr hwy
    · exact (hvx hvx').elim
    · exact (hvy hvy').elim
  rcases hw_xy with hwx | hwy
  · obtain rfl : w = ⟨x, Or.inr hsep.left_mem_sideTwo⟩ := Subtype.ext hwx
    exact exists_tuttePath_of_subdivide_start_left hCG hvC huC hu_not_e hsep hmin hvx hvy hv_not2
      hu2 hux huy hCG₁ hxy_C₁ hC1_sub hC₂''_map hv'_C hC2''_sub hp₂'' hp₂_eq he''_p2 hv'_not_e''
      he''_map ih
  · obtain rfl : w = ⟨y, Or.inr hsep.right_mem_sideTwo⟩ := Subtype.ext hwy
    have hx_mem₂ := mem_support_of_min_isVESeparatingSet hCG.outer.cycle huC hu_not_e hsep hmin
      hvx hvy hu2 hux huy hC₂''_map hp₂'' ⟨e'', he''_p2, he''_map⟩
      (by rw [hp₂_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ q₂.start_mem_support)
    obtain ⟨p₁'', hp₁'', hxy_p1⟩ := ih hsep.card_sideOne_lt hCG₁
      (hC1_sub ⟨v, hsep.right_support_subset_sideOne v hsep.vertex_mem_right⟩ hvC)
      (hC1_sub ⟨x, left_mem_twoCutSideOne⟩ hsep.left_mem_cycle)
      (fun hEq ↦ hvx (congrArg Subtype.val hEq)) hxy_C₁
    obtain ⟨p, hp, hp_edges⟩ := isTuttePath_of_subdivide_glue left_mem_twoCutSideOne
      right_mem_twoCutSideOne hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2
      (mem_twoCutSideOne_or_mem V₂ x y) (fun _ ↦ eq_left_or_eq_right_of_mem_twoCutSideOne)
      hsep.closed_sideOne_of_ne hsep.closed_of_ne hC1_sub hC2''_sub
      (subdivideTwoCutGraph_adj_iff G hsep.left_mem_sideTwo hsep.right_mem_sideTwo hv_not2)
      hp₁'' hxy_p1 hp₂'' ⟨hvw, q₂, hp₂_eq⟩ hx_mem₂
    exact ⟨p, hp, he''_map ▸ hp_edges e'' he''_p2 hv'_not_e''⟩

/-- **Inductive two-cut Tutte-path reduction**: given a circuit graph `(G, ν, γ, C)`, distinct
`v, u ∈ C`, outer edge `e ∈ cycleEdgeSet C` with `u ∉ e`, a `(v, e)`-separating set, and the
induction hypothesis for all strictly smaller circuit graphs, there exists a `C`-Tutte `v`--`u`
path containing `e`. -/
theorem exists_tuttePath_of_veSep {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C)
    {v u : V} (hvC : v ∈ C) (huC : u ∈ C) (hvu : v ≠ u)
    {e : Sym2 V} (hu_not_e : u ∉ e)
    (hex_sep : ∃ (x y : V) (pL pR : G.Walk x y) (V₂ : Set V),
      IsVESeparatingSet G C v e x y pL pR V₂)
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C' : List W},
      Nat.card W < Nat.card V → IsCircuitGraph H ν' γ' C' →
      ∀ {v' u' : W}, v' ∈ C' → u' ∈ C' → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C' →
        ∃ p : H.Walk v' u', IsTuttePath H C' p ∧ e' ∈ p.edges) :
    ∃ p : G.Walk v u, IsTuttePath G C p ∧ e ∈ p.edges := by
  classical
  obtain ⟨x, y, pL, pR, V₂, hsep, hmin⟩ := exists_min_isVESeparatingSet hex_sep
  let V₁ := twoCutSideOne V₂ x y
  obtain ⟨C₁, _, hCG₁, hC₁_map, hxy_C₁⟩ := twoCutSplit_circuit hCG hsep.ne left_mem_twoCutSideOne
    right_mem_twoCutSideOne hsep.isPath_right hsep.isPath_left
    (fun z hR hL ↦ hsep.inter_support_eq z hL hR)
    (fun e' ↦ by rw [hsep.mem_cycleEdgeSet_iff e', or_comm]) hsep.right_support_subset_sideOne
    hsep.left_support_inter_sideOne hsep.three_le_right_support_length hsep.closed_sideOne_of_ne
  obtain ⟨C₂, _, hCG₂, hC₂_map, _⟩ := twoCutSplit_circuit hCG hsep.ne hsep.left_mem_sideTwo
    hsep.right_mem_sideTwo hsep.isPath_left hsep.isPath_right hsep.inter_support_eq
    hsep.mem_cycleEdgeSet_iff hsep.left_support_subset hsep.right_support_inter
    hsep.three_le_left_support_length hsep.closed_of_ne
  have hC1_sub : ∀ z : V₁, z.val ∈ C → z ∈ C₁ := fun z hzC ↦ by
    have hzR := hsep.mem_pR_of_mem_C_of_mem_sideOne hCG.outer.cycle hzC z.property
    rw [← hC₁_map, List.mem_map] at hzR; obtain ⟨t, ht, htz⟩ := hzR
    obtain rfl : z = t := Subtype.ext htz.symm; exact ht
  have hC2_sub : ∀ z : V₂, z.val ∈ C → z ∈ C₂ := fun z hzC ↦ by
    have hzL := hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hzC z.property
    rw [← hC₂_map, List.mem_map] at hzL; obtain ⟨t, ht, htz⟩ := hzL
    obtain rfl : z = t := Subtype.ext htz.symm; exact ht
  by_cases hu1 : u ∈ V₁
  · obtain ⟨e₂, he₂_C2, he₂_map⟩ := exists_edge_cycleEdgeSet_of_map_eq hC₂_map hsep.edge_mem_left
    have he₂_ne : e₂ ≠ s(⟨x, hsep.left_mem_sideTwo⟩, ⟨y, hsep.right_mem_sideTwo⟩) := fun hEq ↦ by
      have h1 : e = s(x, y) := by rw [← he₂_map, hEq]; rfl
      exact hsep.notMem_edges_xy_pL (h1 ▸ hsep.edge_mem_left)
    obtain ⟨p₁, hp₁, hxy_p1⟩ := ih hsep.card_sideOne_lt hCG₁
      (hC1_sub ⟨v, hsep.right_support_subset_sideOne v hsep.vertex_mem_right⟩ hvC)
      (hC1_sub ⟨u, hu1⟩ huC) (fun hEq ↦ hvu (congrArg Subtype.val hEq)) hxy_C₁
    obtain ⟨p₂, hp₂, he₂_p2⟩ := ih hsep.card_V2_lt hCG₂
      (hC2_sub ⟨x, hsep.left_mem_sideTwo⟩ hsep.left_mem_cycle)
      (hC2_sub ⟨y, hsep.right_mem_sideTwo⟩ hsep.right_mem_cycle)
      (fun hEq ↦ hsep.ne (congrArg Subtype.val hEq)) he₂_C2
    obtain ⟨p, hp, -, hp_edges⟩ := isTuttePath_splice_edge left_mem_twoCutSideOne
      right_mem_twoCutSideOne hsep.left_mem_sideTwo hsep.right_mem_sideTwo
      (mem_twoCutSideOne_or_mem V₂ x y) (fun _ ↦ eq_left_or_eq_right_of_mem_twoCutSideOne)
      hsep.closed_sideOne_of_ne hsep.closed_of_ne hC1_sub hC2_sub hp₁ hxy_p1 hp₂
      (notMem_edges_endpoints_of_mem_edges_ne hp₂.isPath he₂_p2 he₂_ne)
    exact ⟨p, hp, (hp_edges e).mpr (Or.inr ⟨e₂, he₂_p2, he₂_map⟩)⟩
  · have hu2 : u ∈ V₂ := (mem_twoCutSideOne_or_mem V₂ x y u).resolve_left hu1
    have hux : u ≠ x := fun h ↦ hu1 (h ▸ left_mem_twoCutSideOne)
    have huy : u ≠ y := fun h ↦ hu1 (h ▸ right_mem_twoCutSideOne)
    by_cases hv_xy : v = x ∨ v = y
    · rcases hv_xy with rfl | rfl
      · exact exists_tuttePath_of_veSep_v_eq_left hCG hvC huC hvu hsep hu2 ih
      · exact exists_tuttePath_of_veSep_v_eq_left hCG hvC huC hvu hsep.swap hu2 ih
    · push Not at hv_xy
      exact exists_tuttePath_of_veSep_subdivide hCG hvC huC hvu hu_not_e hsep hmin
        hv_xy.left hv_xy.right hu2 hux huy hCG₁ hxy_C₁ hC1_sub ih

end TwoCutReduction

end PaperLib.PlanarHamiltonian
