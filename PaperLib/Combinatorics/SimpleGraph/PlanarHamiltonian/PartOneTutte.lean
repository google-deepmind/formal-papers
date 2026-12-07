module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TwoCutSubdivide

/-!
# Part 1 of Thomassen's Circuit-Graph Tutte-Path Theorem

This module proves the minimality lemma for Subcase 1.3 and assembles the full Part 1 inductive
step (`exists_tuttePath_of_veSep`), covering all three subcases (1.1, 1.2, 1.3) whenever a
circuit graph admits a `(v, e)`-separating `2`-cut `{x, y}`.
-/

@[expose] public section

namespace PaperLib.PlanarHamiltonian

open ChenYuPlanar Set SimpleGraph

section PartOne

variable {V : Type*}

/-- Transfer `IsTuttePath` along a graph isomorphism that is the identity on vertices. -/
private lemma isTuttePath_of_adj_iff {G H : SimpleGraph V} (hGH : ∀ a b, G.Adj a b ↔ H.Adj a b)
    {C : List V} {u v : V} {p : G.Walk u v} (hp : IsTuttePath G C p) :
    let f : G →g H := ⟨id, fun h ↦ (hGH _ _).mp h⟩
    IsTuttePath H C (p.map f) := by
  intro f
  have hf_supp : ∀ {a b : V} (q : G.Walk a b), (q.map f).support = q.support := fun q ↦ by
    rw [Walk.support_map]; simp [f]
  have hcomp : ∀ (S : Set V) (w : V), compOf H S w = compOf G S w := fun S w ↦ by
    ext y
    constructor
    · rintro ⟨q, hq⟩
      let g : H →g G := ⟨id, fun h ↦ (hGH _ _).mpr h⟩
      refine ⟨q.map g, fun z hz ↦ ?_⟩
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact hq t ht
    · rintro ⟨q, hq⟩
      exact ⟨q.map f, fun z hz ↦ hq z (hf_supp q ▸ hz)⟩
  have hatt : ∀ (S : Set V) (w : V), attachOf H S w = attachOf G S w := fun S w ↦ by
    ext z
    simp only [mem_attachOf_iff, hcomp, hGH]
  refine ⟨by rw [Walk.isPath_def, hf_supp]; exact hp.isPath.support_nodup,
    fun w hw ↦ ?_, fun x hxC hx ↦ ?_⟩
  · rw [hf_supp] at hw ⊢
    rw [hatt]
    exact hp.attach_le_three w hw
  · rw [hf_supp] at hx ⊢
    rw [hatt]
    exact hp.attach_le_two_of_mem_cycle x hxC hx

private lemma subdivideTwoCutGraph_swap_adj {G : SimpleGraph V} {V₂ : Set V} {x y w₀ : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hw0 : w₀ ∉ V₂) (a b : (insert w₀ V₂ : Set V)) :
    (subdivideTwoCutGraph G V₂ x y w₀).Adj a b ↔ (subdivideTwoCutGraph G V₂ y x w₀).Adj a b := by
  rw [subdivideTwoCutGraph_adj_iff G hx2 hy2 hw0, subdivideTwoCutGraph_adj_iff G hy2 hx2 hw0]
  tauto

/-- **Subcase 1.3 minimality lemma**: if `(x, y, pL, pR, V₂)` minimizes `V₂.ncard` among all
`(v, e)`-separating sets, `u ∈ C ∩ (V₂ \ {x, y})`, `u ∉ e`, `v ∉ {x, y}`, and `p₂''` is a
`C₂''`-Tutte `v'`--`u'` path in `G₂'' = subdivideTwoCutGraph G V₂ x y v` containing `e` and
covering `y'`, then `x' ∈ p₂''.support`. -/
theorem mem_support_of_min_isVESeparatingSet [Finite V] {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {v u : V} {e : Sym2 V} (huC : u ∈ C) (hu_not_e : u ∉ e)
    {x y : V} {pL pR : G.Walk x y} {V₂ : Set V}
    (hsep : IsVESeparatingSet G C v e x y pL pR V₂)
    (hmin : ∀ (x' y' : V) (pL' pR' : G.Walk x' y') (V₂' : Set V),
      IsVESeparatingSet G C v e x' y' pL' pR' V₂' → V₂.ncard ≤ V₂'.ncard)
    (hvx : v ≠ x) (hvy : v ≠ y) (hu2 : u ∈ V₂) (hux : u ≠ x) (huy : u ≠ y)
    {C₂'' : List (insert v V₂ : Set V)}
    (hC₂''_map : C₂''.map Subtype.val = v :: pL.support)
    {p₂'' : (subdivideTwoCutGraph G V₂ x y v).Walk ⟨v, Or.inl rfl⟩ ⟨u, Or.inr hu2⟩}
    (hp₂'' : IsTuttePath (subdivideTwoCutGraph G V₂ x y v) C₂'' p₂'')
    (he_mem₂ : ∃ e' ∈ p₂''.edges, e'.map Subtype.val = e)
    (hy_mem₂ : (⟨y, Or.inr hsep.hy2⟩ : (insert v V₂ : Set V)) ∈ p₂''.support) :
    (⟨x, Or.inr hsep.hx2⟩ : (insert v V₂ : Set V)) ∈ p₂''.support := by
  classical
  by_contra hx_not₂
  let V₂'' : Set V := insert v V₂
  let G₂'' : SimpleGraph V₂'' := subdivideTwoCutGraph G V₂ x y v
  have hv_not2 : v ∉ V₂ := fun hv2 ↦ (hsep.hpR_inter v hsep.hv_pR hv2).elim hvx hvy
  have hadj_iff := subdivideTwoCutGraph_adj_iff G hsep.hx2 hsep.hy2 hv_not2
  let v' : V₂'' := ⟨v, Or.inl rfl⟩
  let x' : V₂'' := ⟨x, Or.inr hsep.hx2⟩
  let y' : V₂'' := ⟨y, Or.inr hsep.hy2⟩
  let u' : V₂'' := ⟨u, Or.inr hu2⟩
  let S : Set V₂'' := {t : V₂'' | t ∈ p₂''.support}
  let K : Set V₂'' := compOf G₂'' S x'
  let A : Set V₂'' := attachOf G₂'' S x'
  have hx'_notS : x' ∉ S := hx_not₂
  have hx'_C : x' ∈ C₂'' := by
    have hm : x ∈ C₂''.map Subtype.val :=
      hC₂''_map ▸ List.mem_cons_of_mem v pL.start_mem_support
    rw [List.mem_map] at hm
    obtain ⟨t, ht, htx⟩ := hm
    exact (show x' = t from Subtype.ext htx.symm) ▸ ht
  have hA_le2 : A.ncard ≤ 2 := hp₂''.attach_le_two_of_mem_cycle x' hx'_C hx_not₂
  have hv'_A : v' ∈ A :=
    ⟨p₂''.start_mem_support, x', self_mem_compOf hx'_notS,
      (hadj_iff v' x').mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
  have huL : u ∈ pL.support := hsep.mem_pL_of_mem_C_of_mem_V2 hC huC hu2
  let pL_xu : G.Walk x u := pL.takeUntil u huL
  have lift_pL : ∀ {a b : V} (q : G.Walk a b) (hq : ∀ s ∈ q.support, s ∈ V₂),
      ∃ r : G₂''.Walk ⟨a, Or.inr (hq a q.start_mem_support)⟩
        ⟨b, Or.inr (hq b q.end_mem_support)⟩,
        r.support.map Subtype.val = q.support := by
    intro a b q hq
    induction q with
    | nil => exact ⟨Walk.nil, rfl⟩
    | @cons a1 a2 _ h12 q' ih =>
      have ha1 := hq a1 (by simp)
      have ha2 := hq a2 (by simp)
      obtain ⟨r', hr'⟩ := ih (fun s hs ↦ hq s (List.mem_cons_of_mem a1 hs))
      exact ⟨Walk.cons ((hadj_iff _ _).mpr (Or.inl ⟨ha1, ha2, h12⟩)) r', by simp [hr']⟩
  have hpL_xu_in2 : ∀ s ∈ pL_xu.support, s ∈ V₂ := fun s hs ↦
    hsep.hpL_sub s (pL.support_takeUntil_subset_support huL hs)
  obtain ⟨r_xu, hr_xus⟩ := lift_pL pL_xu hpL_xu_in2
  obtain ⟨z', hz'A, hz'r⟩ := exists_mem_attachOf_of_walk hx'_notS
    (show u' ∈ S from p₂''.end_mem_support) r_xu
  have hz_xu : z'.1 ∈ pL_xu.support := hr_xus ▸ List.mem_map.mpr ⟨z', hz'r, rfl⟩
  have hzL : z'.1 ∈ pL.support := pL.support_takeUntil_subset_support huL hz_xu
  have hz2 : z'.1 ∈ V₂ := hsep.hpL_sub z'.1 hzL
  have hzv' : z' ≠ v' := fun hEq ↦ hv_not2 ((show z'.1 = v from congrArg Subtype.val hEq) ▸ hz2)
  have hzx : z'.1 ≠ x := fun hEq ↦ hx'_notS ((show x' = z' from Subtype.ext hEq.symm) ▸ hz'A.1)
  have hzy : z'.1 ≠ y := fun hEq ↦ by
    have hy_xu : y ∈ (pL.takeUntil u huL).support := by
      have : z'.1 ∈ (pL.takeUntil u huL).support := hz_xu
      rwa [hEq] at this
    exact notMem_dropUntil_of_mem_takeUntil hsep.hpL huL huy.symm hy_xu
      (pL.dropUntil u huL).end_mem_support
  have hA_eq : A = ({v', z'} : Set V₂'') := by
    have hsub : ({v', z'} : Set V₂'') ⊆ A := by
      rintro t (rfl | rfl)
      · exact hv'_A
      · exact hz'A
    have hcard2 : ({v', z'} : Set V₂'').ncard = 2 := Set.ncard_pair hzv'.symm
    exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)).symm
  let z : V := z'.1
  let pL_xz : G.Walk x z := pL.takeUntil z hzL
  let pL_zy : G.Walk z y := pL.dropUntil z hzL
  have hpL_xz_inK : ∀ (w : V) (hw : w ∈ pL_xz.support), w ≠ z →
      (⟨w, Or.inr (hsep.hpL_sub w (pL.support_takeUntil_subset_support hzL hw))⟩ : V₂'') ∈ K := by
    intro w hw hwz
    have hw_notS :
        (⟨w, Or.inr (hsep.hpL_sub w (pL.support_takeUntil_subset_support hzL hw))⟩ : V₂'') ∉ S := by
      intro hwS
      obtain ⟨rw, hrws⟩ := lift_pL (pL_xz.takeUntil w hw) fun s hs ↦
        hsep.hpL_sub s (pL.support_takeUntil_subset_support hzL
          (pL_xz.support_takeUntil_subset_support hw hs))
      obtain ⟨a, haA, harw⟩ := exists_mem_attachOf_of_walk hx'_notS hwS rw
      have ha_pre : a.1 ∈ (pL_xz.takeUntil w hw).support :=
        hrws ▸ List.mem_map.mpr ⟨a, harw, rfl⟩
      have hav : a ≠ v' := fun hEq ↦
        hv_not2 ((show a.1 = v from congrArg Subtype.val hEq) ▸ hsep.hpL_sub a.1
          (pL.support_takeUntil_subset_support hzL
            (pL_xz.support_takeUntil_subset_support hw ha_pre)))
      have haz : a ≠ z' := fun hEq ↦
        notMem_dropUntil_of_mem_takeUntil (hsep.hpL.takeUntil hzL) hw hwz.symm
          ((show a.1 = z from congrArg Subtype.val hEq) ▸ ha_pre)
          (pL_xz.dropUntil w hw).end_mem_support
      change a ∈ A at haA
      rw [hA_eq] at haA
      exact haA.elim hav haz
    obtain ⟨rw, hrws⟩ := lift_pL (pL_xz.takeUntil w hw) fun s hs ↦
      hsep.hpL_sub s (pL.support_takeUntil_subset_support hzL
        (pL_xz.support_takeUntil_subset_support hw hs))
    refine ⟨rw, fun t ht htS ↦ ?_⟩
    have ht_pre : t.1 ∈ (pL_xz.takeUntil w hw).support :=
      hrws ▸ List.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨rt, hrts⟩ := lift_pL ((pL_xz.takeUntil w hw).takeUntil t.1 ht_pre) fun s hs ↦
      hsep.hpL_sub s (pL.support_takeUntil_subset_support hzL
        (pL_xz.support_takeUntil_subset_support hw
          ((pL_xz.takeUntil w hw).support_takeUntil_subset_support ht_pre hs)))
    obtain ⟨a, haA, hart⟩ := exists_mem_attachOf_of_walk hx'_notS htS
      (rt.copy rfl (Subtype.ext rfl))
    rw [Walk.support_copy] at hart
    have ha_pre : a.1 ∈ (pL_xz.takeUntil w hw).support :=
      (pL_xz.takeUntil w hw).support_takeUntil_subset_support ht_pre
        (hrts ▸ List.mem_map.mpr ⟨a, hart, rfl⟩)
    have hav : a ≠ v' := fun hEq ↦
      hv_not2 ((show a.1 = v from congrArg Subtype.val hEq) ▸ hsep.hpL_sub a.1
        (pL.support_takeUntil_subset_support hzL
          (pL_xz.support_takeUntil_subset_support hw ha_pre)))
    have haz : a ≠ z' := fun hEq ↦
      notMem_dropUntil_of_mem_takeUntil (hsep.hpL.takeUntil hzL) hw hwz.symm
        ((show a.1 = z from congrArg Subtype.val hEq) ▸ ha_pre)
        (pL_xz.dropUntil w hw).end_mem_support
    change a ∈ A at haA
    rw [hA_eq] at haA
    exact haA.elim hav haz
  have he_pL_zy : e ∈ pL_zy.edges := by
    have hspec := pL.take_spec hzL
    have he_app : e ∈ (pL_xz.append pL_zy).edges := hspec ▸ hsep.he_pL
    rw [Walk.edges_append, List.mem_append] at he_app
    refine he_app.resolve_left fun he_xz ↦ ?_
    obtain ⟨e', he'2, he'_eq⟩ := he_mem₂
    refine Sym2.ind (fun a b he'2 he'_eq ↦ ?_) e' he'2 he'_eq
    have haS : a ∈ S := p₂''.fst_mem_support_of_mem_edges he'2
    have hbS : b ∈ S := p₂''.snd_mem_support_of_mem_edges he'2
    have he_ab : s(a.1, b.1) ∈ pL_xz.edges := by
      have hmap : Sym2.map Subtype.val s(a, b) = s(a.1, b.1) := rfl
      rw [← hmap, he'_eq]; exact he_xz
    have ha_xz := pL_xz.fst_mem_support_of_mem_edges he_ab
    have hb_xz := pL_xz.snd_mem_support_of_mem_edges he_ab
    have hab_ne : a.1 ≠ b.1 := (pL_xz.adj_of_mem_edges he_ab).ne
    by_cases haz : a.1 = z
    · have hbz : b.1 ≠ z := fun h ↦ hab_ne (haz.trans h.symm)
      have hbK := hpL_xz_inK b.1 hb_xz hbz
      have hb2' := hsep.hpL_sub b.1 (pL.support_takeUntil_subset_support hzL hb_xz)
      have hb_eq : (⟨b.1, Or.inr hb2'⟩ : V₂'') = b := Subtype.ext rfl
      exact (notMem_of_mem_compOf hbK).2 (hb_eq.symm ▸ hbS)
    · have haK := hpL_xz_inK a.1 ha_xz haz
      have ha2' := hsep.hpL_sub a.1 (pL.support_takeUntil_subset_support hzL ha_xz)
      have ha_eq : (⟨a.1, Or.inr ha2'⟩ : V₂'') = a := Subtype.ext rfl
      exact (notMem_of_mem_compOf haK).2 (ha_eq.symm ▸ haS)
  have hpL_zy_len : 3 ≤ pL_zy.support.length := by
    by_cases hzu : z = u
    · refine Sym2.ind (fun a b he_ab hu_not ↦ ?_) e he_pL_zy hu_not_e
      have ha_mem : a ∈ pL_zy.support := pL_zy.fst_mem_support_of_mem_edges he_ab
      have hb_mem : b ∈ pL_zy.support := pL_zy.snd_mem_support_of_mem_edges he_ab
      have hab : a ≠ b := (pL_zy.adj_of_mem_edges he_ab).ne
      have haz : a ≠ z := fun h ↦ hu_not (by simp [h, hzu])
      have hbz : b ≠ z := fun h ↦ hu_not (by simp [h, hzu])
      have hsub : ({z, a, b} : Finset V) ⊆ pL_zy.support.toFinset := fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [List.mem_toFinset]
        rcases ht with rfl | rfl | rfl
        · exact pL_zy.start_mem_support
        · exact ha_mem
        · exact hb_mem
      have hcard3 : ({z, a, b} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [haz.symm, hbz.symm]),
          Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      rw [hcard3, List.toFinset_card_of_nodup (hsep.hpL.dropUntil hzL).support_nodup] at hle
      exact hle
    · have hu_not_xz : u ∉ pL_xz.support := fun hu_xz ↦ by
        have hidx_le : ∀ {a b c d : V} {q : G.Walk a b} (hq : q.IsPath)
            (hc : c ∈ q.support) (hd : d ∈ (q.takeUntil c hc).support),
            q.support.idxOf d ≤ q.support.idxOf c := by
          intro a b c d q hq hc hd
          have hspec' := q.take_spec hc
          have hq_eq : q.support =
              (q.takeUntil c hc).support ++ (q.dropUntil c hc).support.tail := by
            rw [← Walk.support_append, hspec']
          have hsub_len : (q.takeUntil c hc).support.length - 1 = q.support.idxOf c := by
            have hlast : (q.takeUntil c hc).support.getLast (Walk.support_ne_nil _) = c :=
              Walk.getLast_support _
            have hidx_c : q.support.idxOf c = (q.takeUntil c hc).support.idxOf c := by
              rw [hq_eq, List.idxOf_append_of_mem (Walk.end_mem_support _)]
            rw [hidx_c]
            have hlen_pos : 0 < (q.takeUntil c hc).support.length :=
              List.length_pos_of_ne_nil (Walk.support_ne_nil _)
            have hget : (q.takeUntil c hc).support[(q.takeUntil c hc).support.length - 1]'(by
                omega) = c := by
              rw [← List.getLast_eq_getElem (Walk.support_ne_nil _), hlast]
            have h1 := List.Nodup.idxOf_getElem (hq.takeUntil hc).support_nodup
              ((q.takeUntil c hc).support.length - 1) (by omega)
            rw [hget] at h1
            exact h1.symm
          have hidx_d : q.support.idxOf d = (q.takeUntil c hc).support.idxOf d := by
            rw [hq_eq, List.idxOf_append_of_mem hd]
          rw [hidx_d, ← hsub_len]
          have hlt := List.idxOf_lt_length_of_mem hd
          omega
        have h1 := hidx_le hsep.hpL huL hz_xu
        have h2 := hidx_le hsep.hpL hzL hu_xz
        have heq_idx : pL.support.idxOf z = pL.support.idxOf u := le_antisymm h1 h2
        have hget1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hzL)
        have hget2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem huL)
        exact hzu (by change z'.1 = u; rw [← hget1, ← hget2]; congr 1)
      have hu_zy : u ∈ pL_zy.support := by
        have hm : u ∈ (pL_xz.append pL_zy).support := (pL.take_spec hzL).symm ▸ huL
        exact ((Walk.mem_support_append_iff pL_xz pL_zy).mp hm).resolve_left hu_not_xz
      have hsub : ({z, u, y} : Finset V) ⊆ pL_zy.support.toFinset := fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [List.mem_toFinset]
        rcases ht with rfl | rfl | rfl
        · exact pL_zy.start_mem_support
        · exact hu_zy
        · exact pL_zy.end_mem_support
      have hzy' : z ≠ y := hzy
      have hcard3 : ({z, u, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hzu, hzy']),
          Finset.card_insert_of_notMem (by simp [huy]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      rw [hcard3, List.toFinset_card_of_nodup (hsep.hpL.dropUntil hzL).support_nodup] at hle
      exact hle
  let pR' : G.Walk z y := pL_xz.reverse.append pR
  let V₂' : Set V := V₂ \ (Subtype.val '' K)
  have hzC : z ∈ C := by
    have hnot_nil : ¬ pL.Nil := by
      cases hpL0 : pL with
      | nil => exact (hsep.hxy rfl).elim
      | cons _ _ => intro h; cases h
    obtain ⟨e0, he0, hze0⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnot_nil).mp hzL
    refine Sym2.ind (fun a b he0 hze0 ↦ ?_) e0 he0 hze0
    have hm := mem_of_mem_cycleEdgeSet ((hsep.hC_edges _).mpr (Or.inl he0))
    rcases Sym2.mem_iff.mp hze0 with rfl | rfl
    · exact hm.1
    · exact hm.2
  have hpR'_path : pR'.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hsep.hpL.takeUntil hzL).reverse.support_nodup, hsep.hpR.support_nodup.tail,
      fun s hs t ht hst ↦ ?_⟩
    subst hst
    rw [Walk.support_reverse, List.mem_reverse] at hs
    have hsL : s ∈ pL.support := pL.support_takeUntil_subset_support hzL hs
    have hsR : s ∈ pR.support := List.mem_of_mem_tail ht
    rcases hsep.hinter_path s hsL hsR with rfl | rfl
    · cases hpRs : pR.support with
      | nil => exact (Walk.support_ne_nil pR hpRs).elim
      | cons h0 t0 =>
        have hh0 : h0 = s := by simpa [hpRs] using Walk.head_support pR
        have hnd := hsep.hpR.support_nodup
        rw [hpRs, List.nodup_cons] at hnd
        rw [hpRs, List.tail_cons] at ht
        exact hnd.1 (hh0 ▸ ht)
    · exact notMem_dropUntil_of_mem_takeUntil hsep.hpL hzL hzy.symm hs pL_zy.end_mem_support
  have hinter' : ∀ w, w ∈ pL_zy.support → w ∈ pR'.support → w = z ∨ w = y := by
    intro w hw1 hw2
    rcases (Walk.mem_support_append_iff pL_xz.reverse pR).mp hw2 with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      by_cases hwz : w = z
      · exact Or.inl hwz
      · exact (notMem_dropUntil_of_mem_takeUntil hsep.hpL hzL hwz h1 hw1).elim
    · rcases hsep.hinter_path w (pL.support_dropUntil_subset_support hzL hw1) h2 with rfl | rfl
      · exact (notMem_dropUntil_of_mem_takeUntil hsep.hpL hzL hzx.symm
          pL_xz.start_mem_support hw1).elim
      · exact Or.inr rfl
  have hC_edges' : ∀ e' : Sym2 V, e' ∈ cycleEdgeSet C ↔ e' ∈ pL_zy.edges ∨ e' ∈ pR'.edges :=
    fun e' ↦ by
      rw [hsep.hC_edges, ← pL.take_spec hzL, Walk.edges_append, List.mem_append]
      simp only [pR', Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
      tauto
  have hdisj_edges' : ∀ e' : Sym2 V, e' ∈ pL_zy.edges → e' ∉ pR'.edges := fun e' he1 he2 ↦ by
    simp only [pR', Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he2
    rcases he2 with h1 | h2
    · have hnd : (pL_xz.append pL_zy).edges.Nodup := (pL.take_spec hzL).symm ▸ hsep.hpL.edges_nodup
      rw [Walk.edges_append, List.nodup_append] at hnd
      exact hnd.2.2 e' h1 e' he1 rfl
    · exact hsep.hdisj_edges e' (by
        rw [← pL.take_spec hzL, Walk.edges_append, List.mem_append]; exact Or.inr he1) h2
  have hpL'_sub : ∀ w ∈ pL_zy.support, w ∈ V₂' := by
    intro w hw
    have hw2 : w ∈ V₂ := hsep.hpL_sub w (pL.support_dropUntil_subset_support hzL hw)
    refine ⟨hw2, ?_⟩
    rintro ⟨w', hw'K, rfl⟩
    have hwz : w'.1 ≠ z := fun hEq ↦
      (notMem_of_mem_compOf hw'K).2 ((show z' = w' from Subtype.ext hEq.symm) ▸ hz'A.1)
    obtain ⟨r_wy, hr_wys⟩ := lift_pL (pL_zy.dropUntil w'.1 hw) fun s hs ↦
      hsep.hpL_sub s (pL.support_dropUntil_subset_support hzL
        (pL_zy.support_dropUntil_subset_support hw hs))
    have hw'_notS : w' ∉ S := (notMem_of_mem_compOf hw'K).2
    obtain ⟨a, haA, har⟩ := exists_mem_attachOf_of_walk hw'_notS (show y' ∈ S from hy_mem₂)
      (r_wy.copy (Subtype.ext rfl) (Subtype.ext rfl))
    rw [attachOf_eq_of_mem_compOf hw'K] at haA
    change a ∈ A at haA
    rw [hA_eq] at haA
    rw [Walk.support_copy] at har
    have ha_drop : a.1 ∈ (pL_zy.dropUntil w'.1 hw).support :=
      hr_wys ▸ List.mem_map.mpr ⟨a, har, rfl⟩
    rcases haA with rfl | rfl
    · exact hv_not2 (hsep.hpL_sub v (pL.support_dropUntil_subset_support hzL
        (pL_zy.support_dropUntil_subset_support hw ha_drop)))
    · exact notMem_dropUntil_of_mem_takeUntil (hsep.hpL.dropUntil hzL) hw hwz.symm
        (pL_zy.takeUntil w'.1 hw).start_mem_support ha_drop
  have hpR'_inter : ∀ w ∈ pR'.support, w ∈ V₂' → w = z ∨ w = y := by
    intro w hw ⟨hw2, hw_notK⟩
    rcases (Walk.mem_support_append_iff pL_xz.reverse pR).mp hw with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      by_cases hwz : w = z
      · exact Or.inl hwz
      · exact (hw_notK ⟨⟨w, Or.inr hw2⟩, hpL_xz_inK w h1 hwz, rfl⟩).elim
    · rcases hsep.hpR_inter w h2 hw2 with rfl | rfl
      · exact (hw_notK ⟨x', self_mem_compOf hx'_notS, rfl⟩).elim
      · exact Or.inr rfl
  have hcut2' : ∀ a ∈ V₂', a ≠ z → a ≠ y → ∀ b : V, G.Adj a b → b ∈ V₂' := by
    intro a ⟨ha2, ha_notK⟩ haz hay b hab
    have hax : a ≠ x := fun hEq ↦ ha_notK ⟨x', self_mem_compOf hx'_notS, hEq.symm⟩
    have hb2 : b ∈ V₂ := hsep.hcut2 a ha2 hax hay b hab
    refine ⟨hb2, ?_⟩
    rintro ⟨b', hb'K, hbb'⟩
    let a' : V₂'' := ⟨a, Or.inr ha2⟩
    have hab'' : G₂''.Adj a' b' := (hadj_iff a' b').mpr (Or.inl ⟨ha2, hbb' ▸ hb2, hbb' ▸ hab⟩)
    by_cases ha'S : a' ∈ S
    · have ha'A : a' ∈ A := ⟨ha'S, b', hb'K, hab''⟩
      rw [hA_eq] at ha'A
      rcases ha'A with h1 | h2
      · exact hv_not2 ((show a = v from congrArg Subtype.val h1) ▸ ha2)
      · exact haz (congrArg Subtype.val h2)
    · exact ha_notK ⟨a', mem_compOf_of_adj hb'K hab''.symm ha'S, rfl⟩
  have hsep' : IsVESeparatingSet G C v e z y pL_zy pR' V₂' :=
    { hxy := hzy
      hxC := hzC
      hyC := hsep.hyC
      hpL := hsep.hpL.dropUntil hzL
      hpR := hpR'_path
      hinter_path := hinter'
      hC_edges := hC_edges'
      hdisj_edges := hdisj_edges'
      he_pL := he_pL_zy
      hv_pR := (Walk.mem_support_append_iff pL_xz.reverse pR).mpr (Or.inr hsep.hv_pR)
      hpL_len := hpL_zy_len
      hpR_len := by
        have hsub : pR.support.toFinset ⊆ pR'.support.toFinset := fun t ht ↦ by
          rw [List.mem_toFinset] at ht ⊢
          exact (Walk.mem_support_append_iff pL_xz.reverse pR).mpr (Or.inr ht)
        have hle := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hsep.hpR.support_nodup,
          List.toFinset_card_of_nodup hpR'_path.support_nodup] at hle
        exact hsep.hpR_len.trans hle
      hpL_sub := hpL'_sub
      hpR_inter := hpR'_inter
      hcut2 := hcut2'
      hV1_extra := by
        obtain ⟨w, hw2, hwv⟩ := hsep.hV1_extra
        exact ⟨w, fun h ↦ hw2 h.1, hwv⟩ }
  have hlt : V₂'.ncard < V₂.ncard := by
    have hss : V₂' ⊂ V₂ :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun hEq ↦ by
        have hx_mem : x ∈ V₂' := hEq.symm ▸ hsep.hx2
        exact hx_mem.2 ⟨x', self_mem_compOf hx'_notS, rfl⟩⟩
    exact Set.ncard_lt_ncard hss (Set.toFinite _)
  exact absurd (hmin z y pL_zy pR' V₂' hsep') (not_le.mpr hlt)

/-- Lift an edge `e ∈ pL.edges` to `cycleEdgeSet C₂` whenever `C₂.map Subtype.val = pL.support`. -/
private lemma exists_edge_cycleEdgeSet_of_map_eq {G : SimpleGraph V} {D : Set V}
    {x y : V} {pL : G.Walk x y} {C₂ : List D} (hC₂_map : C₂.map Subtype.val = pL.support)
    {e : Sym2 V} (heL : e ∈ pL.edges) :
    ∃ e₂ : Sym2 D, e₂ ∈ cycleEdgeSet C₂ ∧ e₂.map Subtype.val = e := by
  refine Sym2.ind (fun a b heL ↦ ?_) e heL
  rw [Walk.edges_eq_zipWith_support, List.mem_iff_getElem] at heL
  obtain ⟨j, hj_zip, hj_eq⟩ := heL
  have hziplen : (List.zipWith (s(·, ·)) pL.support pL.support.tail).length =
      pL.support.length - 1 := by simp
  simp only [List.getElem_zipWith, List.getElem_tail] at hj_eq
  have hlen : C₂.length = pL.support.length := by
    have := congrArg List.length hC₂_map; simpa using this
  have hj : j < C₂.length := by omega
  have hj1 : j + 1 < C₂.length := by omega
  have hget : ∀ (k : ℕ) (hk : k < C₂.length),
      (C₂[k]'hk).1 = pL.support[k]'(hlen ▸ hk) := fun k hk ↦ by
    have h1 := congrArg (fun M ↦ M[k]?) hC₂_map
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (hlen ▸ hk), Option.map_some, Option.some.injEq] at h1
    exact h1
  let a' : D := C₂[j]'hj
  let b' : D := C₂[j + 1]'hj1
  have hmod : (j + 1) % C₂.length = j + 1 := Nat.mod_eq_of_lt hj1
  refine ⟨s(a', b'), ⟨j, hj, by simp only [hmod, a', b']⟩, ?_⟩
  change s(a'.1, b'.1) = s(a, b)
  rw [hget j hj, hget (j + 1) hj1, hj_eq]

private lemma exists_first_step_of_ne {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (p : G.Walk a b) : ∃ (w : V) (hstep : G.Adj a w) (q : G.Walk w b), p = Walk.cons hstep q := by
  cases p with
  | nil => exact (hab rfl).elim
  | cons hstep q => exact ⟨_, hstep, q, rfl⟩

universe u

/-- **Complete Part 1 Reduction**: given a circuit graph `(G, ν, γ, C)`, distinct `v, u ∈ C`,
outer edge `e ∈ cycleEdgeSet C` with `u ∉ e`, a `(v, e)`-separating set, and the induction
hypothesis for all strictly smaller circuit graphs, there exists a `C`-Tutte `v`--`u` path
containing `e`. -/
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
  let V₁ : Set V := hsep.sideOne
  have hx1 : x ∈ V₁ := hsep.hx1
  have hy1 : y ∈ V₁ := hsep.hy1
  have hx2 : x ∈ V₂ := hsep.hx2
  have hy2 : y ∈ V₂ := hsep.hy2
  let x₁ : V₁ := ⟨x, hx1⟩
  let y₁ : V₁ := ⟨y, hy1⟩
  let x₂ : V₂ := ⟨x, hx2⟩
  let y₂ : V₂ := ⟨y, hy2⟩
  obtain ⟨C₁, γ₁, hCG₁, hC₁_map, hxy_C₁⟩ :=
    twoCutSplit_circuit hCG hsep.hxy hx1 hy1 hsep.hpR hsep.hpL
      (fun z hzR hzL ↦ hsep.hinter_path z hzL hzR)
      (fun e' ↦ by rw [hsep.hC_edges e', or_comm])
      hsep.hpR_sub1 hsep.hpL_inter1 hsep.hpR_len hsep.hcut1
  obtain ⟨C₂, γ₂, hCG₂, hC₂_map, _⟩ :=
    twoCutSplit_circuit hCG hsep.hxy hx2 hy2 hsep.hpL hsep.hpR
      hsep.hinter_path hsep.hC_edges hsep.hpL_sub hsep.hpR_inter hsep.hpL_len hsep.hcut2
  have hC1_sub : ∀ z : V₁, z.1 ∈ C → z ∈ C₁ := fun z hzC ↦ by
    have hzR : z.1 ∈ pR.support := hsep.mem_pR_of_mem_C_of_mem_sideOne hCG.outer.cycle hzC z.2
    rw [← hC₁_map, List.mem_map] at hzR
    obtain ⟨t, ht, htz⟩ := hzR
    exact (show z = t from Subtype.ext htz.symm) ▸ ht
  have hC2_sub : ∀ z : V₂, z.1 ∈ C → z ∈ C₂ := fun z hzC ↦ by
    have hzL : z.1 ∈ pL.support := hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hzC z.2
    rw [← hC₂_map, List.mem_map] at hzL
    obtain ⟨t, ht, htz⟩ := hzL
    exact (show z = t from Subtype.ext htz.symm) ▸ ht
  obtain ⟨e₂, he₂_C2, he₂_map⟩ := exists_edge_cycleEdgeSet_of_map_eq hC₂_map hsep.he_pL
  have he₂_ne_xy : e₂ ≠ s(x₂, y₂) := fun hEq ↦ by
    have h1 : e = s(x, y) := by rw [← he₂_map, hEq]; rfl
    exact hsep.notMem_edges_xy_pL (h1 ▸ hsep.he_pL)
  by_cases hu1 : u ∈ V₁
  · -- Subcase 1.1: `u ∈ V₁`.
    let v₁ : V₁ := ⟨v, hsep.hpR_sub1 v hsep.hv_pR⟩
    let u₁ : V₁ := ⟨u, hu1⟩
    obtain ⟨p₁, hp₁, hxy_p1⟩ := ih hsep.card_sideOne_lt hCG₁ (hC1_sub v₁ hvC) (hC1_sub u₁ huC)
      (fun hEq ↦ hvu (congrArg Subtype.val hEq)) hxy_C₁
    obtain ⟨p₂, hp₂, he₂_p2⟩ := ih hsep.card_V2_lt hCG₂ (hC2_sub x₂ hsep.hxC) (hC2_sub y₂ hsep.hyC)
      (fun hEq ↦ hsep.hxy (congrArg Subtype.val hEq)) he₂_C2
    have hxy_not2 : s(x₂, y₂) ∉ p₂.edges :=
      notMem_edges_endpoints_of_mem_edges_ne hp₂.isPath he₂_p2 he₂_ne_xy
    obtain ⟨p, hp, -, hp_edges⟩ :=
      isTuttePath_splice_edge hx1 hy1 hx2 hy2 hsep.hcov (fun _ ↦ hsep.hinter) hsep.hcut1 hsep.hcut2
        hC1_sub hC2_sub hp₁ hxy_p1 hp₂ hxy_not2
    exact ⟨p, hp, (hp_edges e).mpr (Or.inr ⟨e₂, he₂_p2, he₂_map⟩)⟩
  · have hu2 : u ∈ V₂ := (hsep.hcov u).resolve_left hu1
    have hux : u ≠ x := fun h ↦ hu1 (h ▸ hx1)
    have huy : u ≠ y := fun h ↦ hu1 (h ▸ hy1)
    by_cases hv_xy : v = x ∨ v = y
    · -- Subcase 1.2: `v ∈ {x, y}`.
      have hsub12 : ∀ {x0 y0 : V} {pL0 pR0 : G.Walk x0 y0}
          (hsep0 : IsVESeparatingSet G C v e x0 y0 pL0 pR0 V₂) (_ : v = x0),
          ∃ p : G.Walk v u, IsTuttePath G C p ∧ e ∈ p.edges := by
        intro x0 y0 pL0 pR0 hsep0 hvx0
        subst hvx0
        let V₁0 : Set V := hsep0.sideOne
        have hx01 : v ∈ V₁0 := hsep0.hx1
        have hy01 : y0 ∈ V₁0 := hsep0.hy1
        have hx02 : v ∈ V₂ := hsep0.hx2
        have hy02 : y0 ∈ V₂ := hsep0.hy2
        obtain ⟨C₁0, γ₁0, hCG₁0, hC₁0_map, _⟩ :=
          twoCutSplit_circuit hCG hsep0.hxy hx01 hy01 hsep0.hpR hsep0.hpL
            (fun z hzR hzL ↦ hsep0.hinter_path z hzL hzR)
            (fun e' ↦ by rw [hsep0.hC_edges e', or_comm])
            hsep0.hpR_sub1 hsep0.hpL_inter1 hsep0.hpR_len hsep0.hcut1
        obtain ⟨C₂0, γ₂0, hCG₂0, hC₂0_map, _⟩ :=
          twoCutSplit_circuit hCG hsep0.hxy hx02 hy02 hsep0.hpL hsep0.hpR
            hsep0.hinter_path hsep0.hC_edges hsep0.hpL_sub hsep0.hpR_inter hsep0.hpL_len hsep0.hcut2
        have hC10_sub : ∀ z : V₁0, z.1 ∈ C → z ∈ C₁0 := fun z hzC ↦ by
          have hzR := hsep0.mem_pR_of_mem_C_of_mem_sideOne hCG.outer.cycle hzC z.2
          rw [← hC₁0_map, List.mem_map] at hzR
          obtain ⟨t, ht, htz⟩ := hzR
          exact (show z = t from Subtype.ext htz.symm) ▸ ht
        have hC20_sub : ∀ z : V₂, z.1 ∈ C → z ∈ C₂0 := fun z hzC ↦ by
          have hzL := hsep0.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hzC z.2
          rw [← hC₂0_map, List.mem_map] at hzL
          obtain ⟨t, ht, htz⟩ := hzL
          exact (show z = t from Subtype.ext htz.symm) ▸ ht
        obtain ⟨e0, he0_C2, he0_map⟩ := exists_edge_cycleEdgeSet_of_map_eq hC₂0_map hsep0.he_pL
        have he0_ne_xy : e0 ≠ s(⟨v, hx02⟩, ⟨y0, hy02⟩) := fun hEq ↦ by
          have h1 : e = s(v, y0) := by rw [← he0_map, hEq]; rfl
          exact hsep0.notMem_edges_xy_pL (h1 ▸ hsep0.he_pL)
        obtain ⟨p₂, hp₂, he0_p2⟩ := ih hsep0.card_V2_lt hCG₂0
          (hC20_sub ⟨v, hx02⟩ hvC) (hC20_sub ⟨u, hu2⟩ huC)
          (fun hEq ↦ hvu (congrArg Subtype.val hEq)) he0_C2
        by_cases hxy_p2 : s((⟨v, hx02⟩ : V₂), ⟨y0, hy02⟩) ∈ p₂.edges
        · have hlen1 : 3 ≤ C₁0.length := hCG₁0.outer.cycle.2.1
          have hex_e1 : ∃ e₁ ∈ cycleEdgeSet C₁0, e₁ ≠ s(⟨v, hx01⟩, ⟨y0, hy01⟩) := by
            let eA := s(C₁0[0]'(by omega), C₁0[(0 + 1) % C₁0.length]'(Nat.mod_lt _ (by omega)))
            let eB := s(C₁0[1]'(by omega), C₁0[(1 + 1) % C₁0.length]'(Nat.mod_lt _ (by omega)))
            by_cases hA : eA ≠ s(⟨v, hx01⟩, ⟨y0, hy01⟩)
            · exact ⟨eA, ⟨0, by omega, rfl⟩, hA⟩
            · push Not at hA
              refine ⟨eB, ⟨1, by omega, rfl⟩, fun hB ↦ ?_⟩
              have heqAB : eA = eB := hA.trans hB.symm
              have hmod0 : (0 + 1) % C₁0.length = 1 := Nat.mod_eq_of_lt (by omega)
              have hmod1 : (1 + 1) % C₁0.length = 2 := Nat.mod_eq_of_lt (by omega)
              simp only [eA, eB, hmod0, hmod1] at heqAB
              have hinj := List.nodup_iff_injective_getElem.mp hCG₁0.outer.cycle.1
              rcases Sym2.eq_iff.mp heqAB with ⟨h1, -⟩ | ⟨h1, -⟩
              · have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h1)
                simp at this
              · have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h1)
                simp at this
          obtain ⟨e₁, he₁_C1, he₁_ne⟩ := hex_e1
          obtain ⟨p₁, hp₁, he₁_p1⟩ := ih hsep0.card_sideOne_lt hCG₁0
            (hC10_sub ⟨v, hx01⟩ hvC) (hC10_sub ⟨y0, hy01⟩ hsep0.hyC)
            (fun hEq ↦ hsep0.hxy (congrArg Subtype.val hEq)) he₁_C1
          have hxy_not1 : s((⟨v, hx01⟩ : V₁0), ⟨y0, hy01⟩) ∉ p₁.edges :=
            notMem_edges_endpoints_of_mem_edges_ne hp₁.isPath he₁_p1 he₁_ne
          obtain ⟨p, hp, -, hp_edges⟩ :=
            isTuttePath_splice_edge hx02 hy02 hx01 hy01 (fun z ↦ (hsep0.hcov z).symm)
              (fun z hz2 hz1 ↦ hsep0.hinter hz1 hz2) hsep0.hcut2 hsep0.hcut1
              hC20_sub hC10_sub hp₂ hxy_p2 hp₁ hxy_not1
          exact ⟨p, hp, (hp_edges e).mpr (Or.inl ⟨e0, he0_p2, he0_ne_xy, he0_map⟩)⟩
        · obtain ⟨p, hp, -, hp_edges⟩ :=
            isTuttePath_of_avoiding_virtual_edge hsep0.hxy hx02 hy02 hsep0.hcov
              (fun _ ↦ hsep0.hinter) hsep0.hcut1 hsep0.hcut2
              (hC20_sub ⟨y0, hy02⟩ hsep0.hyC) hC20_sub hp₂ hxy_p2
          exact ⟨p, hp, (hp_edges e).mpr ⟨e0, he0_p2, he0_map⟩⟩
      rcases hv_xy with hvx | hvy
      · exact hsub12 hsep hvx
      · exact hsub12 hsep.swap hvy
    · -- Subcase 1.3: `u ∈ V₂ \ {x, y}` and `v ∉ {x, y}`.
      push Not at hv_xy
      obtain ⟨hvx, hvy⟩ := hv_xy
      have hv_not2 : v ∉ V₂ := fun hv2 ↦ (hsep.hpR_inter v hsep.hv_pR hv2).elim hvx hvy
      obtain ⟨C₂'', γ₂'', hCG₂'', hC₂''_map, hpL_in_C₂''⟩ :=
        twoCutSubdivide_circuit hCG hsep hvx hvy
      let V₂'' : Set V := insert v V₂
      let G₂'' : SimpleGraph V₂'' := subdivideTwoCutGraph G V₂ x y v
      let v' : V₂'' := ⟨v, Or.inl rfl⟩
      let u' : V₂'' := ⟨u, Or.inr hu2⟩
      have hv'_C : v' ∈ C₂'' := by
        have hm : v ∈ C₂''.map Subtype.val := hC₂''_map ▸ List.mem_cons_self
        rw [List.mem_map] at hm; obtain ⟨t, ht, htv⟩ := hm
        exact (show v' = t from Subtype.ext htv.symm) ▸ ht
      have hu'_C : u' ∈ C₂'' := by
        have huL : u ∈ pL.support := hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle huC hu2
        have hm : u ∈ C₂''.map Subtype.val := hC₂''_map ▸ List.mem_cons_of_mem v huL
        rw [List.mem_map] at hm; obtain ⟨t, ht, htu⟩ := hm
        exact (show u' = t from Subtype.ext htu.symm) ▸ ht
      have hex_e'' : ∃ e'' : Sym2 V₂'', e'' ∈ cycleEdgeSet C₂'' ∧ v' ∉ e'' ∧
          e''.map Subtype.val = e := by
        refine Sym2.ind (fun a b heL ↦ ?_) e hsep.he_pL
        have ha2 : a ∈ V₂ := hsep.hpL_sub a (pL.fst_mem_support_of_mem_edges heL)
        have hb2 : b ∈ V₂ := hsep.hpL_sub b (pL.snd_mem_support_of_mem_edges heL)
        let a' : V₂'' := ⟨a, Or.inr ha2⟩
        let b' : V₂'' := ⟨b, Or.inr hb2⟩
        refine ⟨s(a', b'), hpL_in_C₂'' a' b' heL, fun hv_mem ↦ ?_, rfl⟩
        rcases Sym2.mem_iff.mp hv_mem with h1 | h2
        · have hEq : v = a := congrArg Subtype.val h1
          exact hv_not2 (hEq ▸ ha2)
        · have hEq : v = b := congrArg Subtype.val h2
          exact hv_not2 (hEq ▸ hb2)
      obtain ⟨e'', he''_C, hv'_not_e'', he''_map⟩ := hex_e''
      obtain ⟨p₂'', hp₂'', he''_p2⟩ := ih hsep.card_insert_v_V2_lt hCG₂'' hv'_C hu'_C
        (fun hEq ↦ hvu (congrArg Subtype.val hEq)) he''_C
      have hv'u' : v' ≠ u' := fun hEq ↦ hvu (congrArg Subtype.val hEq)
      obtain ⟨w, hvw, q₂, hp₂_eq⟩ := exists_first_step_of_ne hv'u' p₂''
      have hw_xy : w.1 = x ∨ w.1 = y := by
        rcases (subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2 v' w).mp hvw with
            ⟨hv2, -, -⟩ | ⟨-, hwx | hwy⟩ | ⟨-, hvx' | hvy'⟩
        · exact (hv_not2 hv2).elim
        · exact Or.inl hwx
        · exact Or.inr hwy
        · exact (hvx hvx').elim
        · exact (hvy hvy').elim
      have hC2''_sub : ∀ z : V₂, z.1 ∈ C → (⟨z.1, Or.inr z.2⟩ : V₂'') ∈ C₂'' := fun z hzC ↦ by
        have hzL := hsep.mem_pL_of_mem_C_of_mem_V2 hCG.outer.cycle hzC z.2
        have hm : z.1 ∈ C₂''.map Subtype.val := hC₂''_map ▸ List.mem_cons_of_mem v hzL
        rw [List.mem_map] at hm; obtain ⟨t, ht, htz⟩ := hm
        exact (show (⟨z.1, Or.inr z.2⟩ : V₂'') = t from Subtype.ext htz.symm) ▸ ht
      rcases hw_xy with hwx | hwy
      · -- `p₂''` starts `v' - x'`: transfer via `hsep.swap` (same vertex set `V₂''`).
        have hw_eq : w = ⟨x, Or.inr hx2⟩ := Subtype.ext hwx
        subst hw_eq
        let G₂''_sw : SimpleGraph V₂'' := subdivideTwoCutGraph G V₂ y x v
        have hG₂_iff : ∀ a b : V₂'', G₂''.Adj a b ↔ G₂''_sw.Adj a b :=
          subdivideTwoCutGraph_swap_adj hx2 hy2 hv_not2
        let f2 : G₂'' →g G₂''_sw := ⟨id, fun h ↦ (hG₂_iff _ _).mp h⟩
        let C₂''_rev : List V₂'' := v' :: C₂''.tail.reverse
        have hC₂''_rev_map : C₂''_rev.map Subtype.val = v :: pL.reverse.support := by
          have htail : C₂''.tail.map Subtype.val = pL.support := by
            have h1 := congrArg List.tail hC₂''_map
            simpa only [List.map_tail, List.tail_cons] using h1
          simp only [C₂''_rev, List.map_cons, List.map_reverse, Walk.support_reverse, v']
          rw [htail]
        have hC₂''_mem : ∀ z : V₂'', z ∈ C₂''_rev → z ∈ C₂'' := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact hv'_C
          · exact List.mem_of_mem_tail (List.mem_reverse.mp hzt)
        have hp₂''_sw : IsTuttePath G₂''_sw C₂''_rev (p₂''.map f2) :=
          isTuttePath_of_adj_iff hG₂_iff (hp₂''.of_cycle_mem_iff hC₂''_mem)
        have hf2_edges : (p₂''.map f2).edges = p₂''.edges := by
          rw [Walk.edges_map]; simp [f2]
        have hf2_supp : (p₂''.map f2).support = p₂''.support := by
          rw [Walk.support_map]; simp [f2]
        have hx_mem₂ : (⟨x, Or.inr hx2⟩ : V₂'') ∈ (p₂''.map f2).support := by
          rw [hf2_supp, hp₂_eq]; simp
        have hy_mem₂ : (⟨y, Or.inr hy2⟩ : V₂'') ∈ p₂''.support := by
          have hm := mem_support_of_min_isVESeparatingSet hCG.outer.cycle huC hu_not_e hsep.swap
            hmin hvy hvx hu2 huy hux hC₂''_rev_map hp₂''_sw
            ⟨e'', hf2_edges.symm ▸ he''_p2, he''_map⟩ hx_mem₂
          rwa [hf2_supp] at hm
        let v₁ : V₁ := ⟨v, hsep.hpR_sub1 v hsep.hv_pR⟩
        obtain ⟨p₁'', hp₁'', hxy_p1⟩ := ih hsep.card_sideOne_lt hCG₁
          (hC1_sub v₁ hvC) (hC1_sub y₁ hsep.hyC)
          (fun hEq ↦ hvy (congrArg Subtype.val hEq)) hxy_C₁
        have hG₁_iff : ∀ a b : V₁,
            (addEdge (G.induce V₁) x₁ y₁).Adj a b ↔ (addEdge (G.induce V₁) y₁ x₁).Adj a b :=
          fun a b ↦ by simp only [addEdge_adj, Sym2.eq_swap]
        let f1 : addEdge (G.induce V₁) x₁ y₁ →g addEdge (G.induce V₁) y₁ x₁ :=
          ⟨id, fun h ↦ (hG₁_iff _ _).mp h⟩
        have hp₁''_sw : IsTuttePath (addEdge (G.induce V₁) y₁ x₁) C₁ (p₁''.map f1) :=
          isTuttePath_of_adj_iff hG₁_iff hp₁''
        have hxy_p1_sw : s(y₁, x₁) ∈ (p₁''.map f1).edges := by
          rw [Walk.edges_map]; simpa [f1, Sym2.eq_swap] using hxy_p1
        obtain ⟨p, hp, hp_edges⟩ :=
          isTuttePath_of_subdivide_glue hy1 hx1 hy2 hx2 hv_not2 hsep.hcov
            (fun z hz1 hz2 ↦ (hsep.hinter hz1 hz2).symm)
            (fun z hz1 hzy hzx ↦ hsep.hcut1 z hz1 hzx hzy)
            (fun z hz2 hzy hzx ↦ hsep.hcut2 z hz2 hzx hzy)
            hC1_sub hC2''_sub
            (fun a b ↦ (hG₂_iff a b).trans (subdivideTwoCutGraph_adj_iff G hy2 hx2 hv_not2 a b))
            hp₁''_sw hxy_p1_sw hp₂'' ⟨hvw, q₂, hp₂_eq⟩ hy_mem₂
        exact ⟨p, hp, he''_map ▸ hp_edges e'' he''_p2 hv'_not_e''⟩
      · -- `p₂''` starts `v' - y'`: minimality directly gives `x' ∈ p₂''.support`.
        have hw_eq : w = ⟨y, Or.inr hy2⟩ := Subtype.ext hwy
        subst hw_eq
        have hy_mem₂ : (⟨y, Or.inr hy2⟩ : V₂'') ∈ p₂''.support := by rw [hp₂_eq]; simp
        have hx_mem₂ : (⟨x, Or.inr hx2⟩ : V₂'') ∈ p₂''.support :=
          mem_support_of_min_isVESeparatingSet hCG.outer.cycle huC hu_not_e hsep hmin
            hvx hvy hu2 hux huy hC₂''_map hp₂'' ⟨e'', he''_p2, he''_map⟩ hy_mem₂
        let v₁ : V₁ := ⟨v, hsep.hpR_sub1 v hsep.hv_pR⟩
        obtain ⟨p₁'', hp₁'', hxy_p1⟩ := ih hsep.card_sideOne_lt hCG₁
          (hC1_sub v₁ hvC) (hC1_sub x₁ hsep.hxC)
          (fun hEq ↦ hvx (congrArg Subtype.val hEq)) hxy_C₁
        obtain ⟨p, hp, hp_edges⟩ :=
          isTuttePath_of_subdivide_glue hx1 hy1 hx2 hy2 hv_not2 hsep.hcov (fun _ ↦ hsep.hinter)
            hsep.hcut1 hsep.hcut2 hC1_sub hC2''_sub
            (subdivideTwoCutGraph_adj_iff G hx2 hy2 hv_not2)
            hp₁'' hxy_p1 hp₂'' ⟨hvw, q₂, hp₂_eq⟩ hx_mem₂
        exact ⟨p, hp, he''_map ▸ hp_edges e'' he''_p2 hv'_not_e''⟩

end PartOne

end PaperLib.PlanarHamiltonian
