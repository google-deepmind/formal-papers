module

public import PaperLib.Combinatorics.StructuralDecomposition.CyPlanarContract

import PaperLib.Topology.Path.Arc
import TauCeti.Topology.Path.Arc

/-!
# Arc-Collapse + Outer-Vertex Surgery (`modContractGraph`)

This module establishes outer-cycle planar drawing preservation under the Chen--Yu Legendre
contraction surgery `modContractGraph`: deleting the outer pocket `L₀` of a $2$-connected block `B`,
collapsing the complementary boundary arc into `star` via `arcCollapse`, adding the interior chord
`atPt -- star` along `diameterPath`, and placing a degree-$2$ outer vertex `zL` on the upper
semicircle.
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Metric Real Set SimpleGraph TauCeti
open scoped unitInterval

section ArcContraction

variable {V : Type*}

/-- Vertex type for `modContractGraph G B a_t S_R`: outside vertices `out x` (`x ∉ B`),
the pinned boundary vertex `atPt`, the contracted vertex `star`, and the new outer vertex `zL`. -/
inductive ModVertex (V : Type*) (B : Set V)
  | out (x : {w : V // w ∉ B})
  | atPt
  | star
  | zL

/-- Modified contraction graph `((G - L₀) / S_R) + z_L` used in the Chen--Yu Legendre step. -/
def modContractGraph (G : SimpleGraph V) (B : Set V) (a_t : V) (S_R : Set V) :
    SimpleGraph (ModVertex V B) where
  Adj a b := match a, b with
    | .out x, .out y => G.Adj x.val y.val
    | .out x, .atPt => G.Adj x.val a_t
    | .atPt, .out y => G.Adj a_t y.val
    | .out x, .star => ∃ r ∈ S_R, G.Adj x.val r
    | .star, .out y => ∃ r ∈ S_R, G.Adj r y.val
    | .atPt, .star => True
    | .star, .atPt => True
    | .atPt, .zL => True
    | .zL, .atPt => True
    | .star, .zL => True
    | .zL, .star => True
    | _, _ => False
  symm := ⟨fun a b hab ↦ by
    cases a <;> cases b <;> try exact hab
    · exact hab.symm
    · exact hab.symm
    · obtain ⟨r, hr, h⟩ := hab; exact ⟨r, hr, h.symm⟩
    · exact hab.symm
    · obtain ⟨r, hr, h⟩ := hab; exact ⟨r, hr, h.symm⟩⟩
  loopless := ⟨fun a ha ↦ by
    cases a
    · exact G.loopless.irrefl _ ha
    · exact ha
    · exact ha
    · exact ha⟩

@[simp]
lemma modContractGraph_adj_out_out {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V}
    {x y : {w : V // w ∉ B}} :
    (modContractGraph G B a_t S_R).Adj (.out x) (.out y) ↔ G.Adj x.val y.val := Iff.rfl

@[simp]
lemma modContractGraph_adj_out_atPt {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V}
    {x : {w : V // w ∉ B}} :
    (modContractGraph G B a_t S_R).Adj (.out x) .atPt ↔ G.Adj x.val a_t := Iff.rfl

@[simp]
lemma modContractGraph_adj_atPt_out {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V}
    {y : {w : V // w ∉ B}} :
    (modContractGraph G B a_t S_R).Adj .atPt (.out y) ↔ G.Adj a_t y.val := Iff.rfl

@[simp]
lemma modContractGraph_adj_out_star {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V}
    {x : {w : V // w ∉ B}} :
    (modContractGraph G B a_t S_R).Adj (.out x) .star ↔ ∃ r ∈ S_R, G.Adj x.val r := Iff.rfl

@[simp]
lemma modContractGraph_adj_star_out {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V}
    {y : {w : V // w ∉ B}} :
    (modContractGraph G B a_t S_R).Adj .star (.out y) ↔ ∃ r ∈ S_R, G.Adj r y.val := Iff.rfl

@[simp]
lemma modContractGraph_adj_atPt_star {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V} :
    (modContractGraph G B a_t S_R).Adj .atPt .star := trivial

@[simp]
lemma modContractGraph_adj_atPt_zL {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V} :
    (modContractGraph G B a_t S_R).Adj .atPt .zL := trivial

@[simp]
lemma modContractGraph_adj_zL_star {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V} :
    (modContractGraph G B a_t S_R).Adj .zL .star := trivial

@[simp]
lemma modContractGraph_not_adj_out_zL {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V}
    {x : {w : V // w ∉ B}} :
    ¬ (modContractGraph G B a_t S_R).Adj (.out x) .zL := id

private lemma exists_subarc_pBot {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : G.IsPlanarDrawing ν γ) {B : Set V} {C_B : List B}
    {a_t v : V} (hav : a_t ≠ v) {pTop pBot : G.Walk a_t v}
    (hpBot : pBot.IsPath)
    (hCB_inter : ∀ x, x ∈ pTop.support → x ∈ pBot.support → x = a_t ∨ x = v)
    (hCB_edges : ∀ e : Sym2 V,
      e ∈ cycleEdgeSet (C_B.map Subtype.val) ↔ e ∈ pTop.edges ∨ e ∈ pBot.edges)
    (hCB_disjE : ∀ e, e ∈ pTop.edges → e ∉ pBot.edges) :
    ∃ (pStart : ℂ) (γ_arc : _root_.Path pStart (ν v)),
      Injective γ_arc ∧
      range γ_arc ⊆ cycleCurve ν γ (C_B.map Subtype.val) ∧
      ν a_t ∉ range γ_arc ∧
      (∀ w ∈ pBot.support, w ≠ a_t → ν w ∈ range γ_arc) ∧
      range γ_arc ∩ range (walkPath γ pTop) = {ν v} := by
  cases pBot with
  | nil => exact (hav rfl).elim
  | @cons _ r₁ _ har q =>
    cases q with
    | nil =>
      have hav_notTop : s(a_t, v) ∉ pTop.edges := fun hmem ↦
        hCB_disjE _ hmem (by simp)
      let tHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩
      let halfMap : I → I := fun t ↦
        ⟨(1 + (t : ℝ)) / 2, by linarith [t.property.1], by linarith [t.property.2]⟩
      have hhalf_cont : Continuous halfMap := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      let γ_arc : _root_.Path (γ har tHalf) (ν v) := {
        toFun := fun t ↦ γ har (halfMap t)
        continuous_toFun := (γ har).continuous.comp hhalf_cont
        source' := by
          have h0 : halfMap 0 = tHalf := by
            apply Subtype.ext; change (1 + (0 : ℝ)) / 2 = 1 / 2; norm_num
          rw [h0]
        target' := by
          have h1 : halfMap 1 = 1 := by apply Subtype.ext; change (1 + (1 : ℝ)) / 2 = 1; norm_num
          rw [h1, (γ har).target] }
      refine ⟨γ har tHalf, γ_arc, ?_, ?_, ?_, ?_, ?_⟩
      · intro s t hst
        have hEq := hD.injective_arc har hst
        have hval : (1 + (s : ℝ)) / 2 = (1 + (t : ℝ)) / 2 := congrArg Subtype.val hEq
        exact Subtype.ext (by linarith)
      · rintro _ ⟨t, rfl⟩
        rw [mem_cycleCurve_iff]
        exact ⟨a_t, v, har, (hCB_edges _).mpr (Or.inr (by simp)), mem_range_self _⟩
      · rintro ⟨t, ht⟩
        have h0 : halfMap t = 0 := hD.injective_arc har (ht.trans (γ har).source.symm)
        have hval : (1 + (t : ℝ)) / 2 = 0 := congrArg Subtype.val h0
        linarith [t.property.1]
      · intro w hw hwa
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · exact (hwa rfl).elim
        · exact γ_arc.target_mem_range
      · refine Subset.antisymm ?_ (singleton_subset_iff.mpr
          ⟨γ_arc.target_mem_range, (walkPath γ pTop).target_mem_range⟩)
        rintro z ⟨⟨t, rfl⟩, hzTop⟩
        rw [mem_singleton_iff]
        by_cases ht1 : t = 1
        · rw [ht1, γ_arc.target]
        · exfalso
          have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h ↦ ht1 (Subtype.ext h))
          have hioo : halfMap t ∈ Ioo (0 : I) 1 := by
            constructor
            · exact Subtype.mk_lt_mk.mpr (by linarith [t.property.1])
            · exact Subtype.mk_lt_mk.mpr (by linarith)
          rw [mem_range_walkPath_iff_edges hD] at hzTop
          rcases hzTop with hEq | ⟨u, w, huw, heTop, s, hs⟩
          · exact hD.vertex_notMem_image_Ioo har a_t
              ⟨halfMap t, hioo, show γ har (halfMap t) = ν a_t from hEq⟩
          · have hne : s(a_t, v) ≠ s(u, w) := fun heq ↦ hav_notTop (heq ▸ heTop)
            rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.property with
              rfl | rfl | hs_ioo
            · rw [(γ huw).source] at hs
              exact hD.vertex_notMem_image_Ioo har u ⟨halfMap t, hioo, hs.symm⟩
            · rw [(γ huw).target] at hs
              exact hD.vertex_notMem_image_Ioo har w ⟨halfMap t, hioo, hs.symm⟩
            · exact disjoint_left.mp (hD.disjoint_image_Ioo har huw hne)
                ⟨halfMap t, hioo, rfl⟩ ⟨s, hs_ioo, hs⟩
    | cons hrq q' =>
      let q₀ : G.Walk r₁ v := Walk.cons hrq q'
      have hq₀ : q₀.IsPath := hpBot.of_cons
      have ha_not_q₀ : a_t ∉ q₀.support := (Walk.cons_isPath_iff har q₀).mp hpBot |>.2
      have hr₁_ne_v : r₁ ≠ v := by
        intro hEq
        have hnodup := hq₀.support_nodup
        simp only [q₀, Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 (hEq ▸ Walk.end_mem_support q')
      refine ⟨ν r₁, walkPath γ q₀, hD.injective_walkPath hq₀ hr₁_ne_v, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rw [cycleCurve_eq_range_union hD hav hCB_edges]
        right
        rw [walkPath_cons_cons, _root_.Path.trans_range]
        exact Or.inr hz
      · intro hmem
        rw [mem_range_walkPath_iff_edges hD] at hmem
        rcases hmem with hEq | ⟨u, w, huw, heq, s, hs⟩
        · exact ha_not_q₀ (hD.injective_vertex hEq ▸ Walk.start_mem_support q₀)
        · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.property with
            rfl | rfl | hs_ioo
          · rw [(γ huw).source] at hs
            exact ha_not_q₀ (hD.injective_vertex hs.symm ▸ Walk.fst_mem_support_of_mem_edges q₀ heq)
          · rw [(γ huw).target] at hs
            exact ha_not_q₀ (hD.injective_vertex hs.symm ▸ Walk.snd_mem_support_of_mem_edges q₀ heq)
          · exact hD.vertex_notMem_image_Ioo huw a_t ⟨s, hs_ioo, hs⟩
      · intro w hw hwa
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact (hwa rfl).elim
        · exact vertex_mem_range_walkPath hD q₀ hw'
      · refine Subset.antisymm ?_ (singleton_subset_iff.mpr
          ⟨(walkPath γ q₀).target_mem_range, (walkPath γ pTop).target_mem_range⟩)
        rintro z ⟨hz_q₀, hz_top⟩
        have hz_bot : z ∈ range (walkPath γ (Walk.cons har q₀)) := by
          rw [walkPath_cons_cons, _root_.Path.trans_range]; exact Or.inr hz_q₀
        have hinter : z ∈ ({ν a_t, ν v} : Set ℂ) :=
          range_walkPath_inter_eq_pair hD hav hCB_inter hCB_disjE ▸ ⟨hz_top, hz_bot⟩
        rcases hinter with rfl | rfl
        · exfalso
          rw [mem_range_walkPath_iff_edges hD] at hz_q₀
          rcases hz_q₀ with hEq | ⟨u, w, huw, heq, s, hs⟩
          · exact ha_not_q₀ (hD.injective_vertex hEq ▸ Walk.start_mem_support q₀)
          · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) s.property with
              rfl | rfl | hs_ioo
            · rw [(γ huw).source] at hs
              exact ha_not_q₀
                (hD.injective_vertex hs.symm ▸ Walk.fst_mem_support_of_mem_edges q₀ heq)
            · rw [(γ huw).target] at hs
              exact ha_not_q₀
                (hD.injective_vertex hs.symm ▸ Walk.snd_mem_support_of_mem_edges q₀ heq)
            · exact hD.vertex_notMem_image_Ioo huw a_t ⟨s, hs_ioo, hs⟩
        · exact mem_singleton _

/-- **Arc-collapse + outer-vertex outer-cycle preservation**: given a $2$-connected subgraph `B`
whose outer cycle `C_B` leaves `V \ B` in `jordanOutside C_B` and decomposes into `pTop` (matching
the outer-cycle suffix `C_in` from `a_t` to `v`) and `pBot`, collapsing `S_R` to `star`, pinning
`a_t` to `atPt`, adding the chord `atPt -- star`, and adding a degree-$2$ outer vertex `zL`
preserves `IsOuterCycleDrawing` on `modContractGraph G B a_t S_R` with outer cycle
`C_out' ++ [.atPt, .zL, .star]`. -/
theorem contractArcAddOuterVertex_outerCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {B : Set V} {C_B : List B}
    (hB_ocd : IsOuterCycleDrawing (G.induce B) (ν ∘ Subtype.val) (fun _ _ huv ↦ γ huv) C_B)
    (h_out : ∀ x : V, x ∉ B → ν x ∈ jordanOutside (cycleCurve ν γ (C_B.map Subtype.val)))
    {C_out C_in : List V} (hC_eq : C = C_out ++ C_in)
    (hCout_ne : C_out ≠ []) (hCin_ne : C_in ≠ [])
    (hCout_out : ∀ x ∈ C_out, x ∉ B) (hCin_in : ∀ x ∈ C_in, x ∈ B)
    {a_t v : V} (ha_t : C_in.head hCin_ne = a_t) (hv : C_in.getLast hCin_ne = v)
    (hav : a_t ≠ v) {pTop pBot : G.Walk a_t v} (hpTop : pTop.IsPath) (hpBot : pBot.IsPath)
    (hpTop_supp : pTop.support = C_in)
    (hCB_inter : ∀ x, x ∈ pTop.support → x ∈ pBot.support → x = a_t ∨ x = v)
    (hCB_edges : ∀ e : Sym2 V,
      e ∈ cycleEdgeSet (C_B.map Subtype.val) ↔ e ∈ pTop.edges ∨ e ∈ pBot.edges)
    (hCB_disjE : ∀ e, e ∈ pTop.edges → e ∉ pBot.edges)
    {S_R : Set V} (hv_SR : v ∈ S_R)
    (hSR_adj : ∀ x ∉ B, ∀ r ∈ S_R, G.Adj x r → r ∈ pBot.support ∧ r ≠ a_t) :
    ∃ (ν' : ModVertex V B → ℂ)
      (γ' : ∀ ⦃a b : ModVertex V B⦄,
        (modContractGraph G B a_t S_R).Adj a b → _root_.Path (ν' a) (ν' b))
      (C' : List (ModVertex V B)),
      IsOuterCycleDrawing (modContractGraph G B a_t S_R) ν' γ' C' ∧
      C' = (C_out.attach.map fun ⟨w, hw⟩ ↦ ModVertex.out ⟨w, hCout_out w hw⟩) ++
        [.atPt, .zL, .star] := by
  classical
  have hCB_G : IsSimpleCycle G (C_B.map Subtype.val) :=
    isSimpleCycle_map_val_of_induce hB_ocd.cycle
  have hJCB : IsJordanCurve (cycleCurve ν γ (C_B.map Subtype.val)) :=
    IsPlanarDrawing.isJordanCurve_cycleCurve h.drawing hCB_G
  obtain ⟨pStart, γ_arc, hγ_inj, hγ_sub, ha_not_arc, hpBot_arc, harc_inter⟩ :=
    exists_subarc_pBot h.drawing hav hpBot hCB_inter hCB_edges hCB_disjE
  have ha_CB : ν a_t ∈ cycleCurve ν γ (C_B.map Subtype.val) := by
    rw [cycleCurve_eq_range_union h.drawing hav hCB_edges]
    exact Or.inl (walkPath γ pTop).source_mem_range
  obtain ⟨e, he_sph, he_ball, he_arc, -, hev, hea_t⟩ :=
    exists_planeHomeomorph_arc_eq_std (α := π / 4) hJCB hγ_inj hγ_sub ha_CB ha_not_arc
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  let f : ℂ → ℂ := arcCollapse ∘ e
  have hA_eq : e ⁻¹' stdArc (π / 4) = range γ_arc := by
    ext z; simp only [mem_preimage]
    constructor
    · intro hz
      rw [← he_arc] at hz
      obtain ⟨w, hw, hweq⟩ := hz
      exact e.injective hweq ▸ hw
    · intro hz; exact he_arc ▸ mem_image_of_mem e hz
  have hQ : IsQuotientCollapse f (range γ_arc) 1 :=
    hA_eq ▸ isQuotientCollapse_comp_homeomorph isQuotientCollapse_arcCollapse e
  have hfa_t : f (ν a_t) = -1 := by
    change arcCollapse (e (ν a_t)) = -1
    rw [hea_t, arcCollapse_neg_one]
  have hf_arc : ∀ z ∈ range γ_arc, f z = 1 := fun z hz ↦ hQ.maps_base z hz
  have hfv : f (ν v) = 1 := hf_arc (ν v) γ_arc.target_mem_range
  have hf_r : ∀ {r : V}, r ∈ pBot.support → r ≠ a_t → f (ν r) = 1 := fun {r} hr hne ↦
    hf_arc (ν r) (hpBot_arc r hr hne)
  have hat_in_B : a_t ∈ B := hCin_in a_t (ha_t ▸ List.head_mem hCin_ne)
  have hv_in_B : v ∈ B := hCin_in v (hv ▸ List.getLast_mem hCin_ne)
  have hpBot_in_B : ∀ r ∈ pBot.support, r ∈ B := fun r hr ↦ by
    have hmem_CB : ν r ∈ cycleCurve ν γ (C_B.map Subtype.val) := by
      rw [cycleCurve_eq_range_union h.drawing hav hCB_edges]
      exact Or.inr (vertex_mem_range_walkPath h.drawing pBot hr)
    have hr_CB := (IsPlanarDrawing.mem_cycleCurve_vertex_iff h.drawing hCB_G).mp hmem_CB
    rw [List.mem_map] at hr_CB
    obtain ⟨b, -, rfl⟩ := hr_CB
    exact b.property
  have hnorm_gt_one_of_out : ∀ {z : ℂ},
      z ∈ jordanOutside (cycleCurve ν γ (C_B.map Subtype.val)) → 1 < ‖f z‖ := fun {z} hz ↦ by
    have hnot : e z ∉ closedBall (0 : ℂ) 1 := fun hmem ↦ by
      rw [← he_ball] at hmem
      obtain ⟨w, hw, hweq⟩ := hmem
      exact mem_jordanOutside_iff.mp hz (e.injective hweq ▸ hw)
    rw [mem_closedBall_zero_iff, not_le] at hnot
    simpa [f, norm_arcCollapse] using hnot
  have hnot_arc_of_out : ∀ {z : ℂ},
      z ∈ jordanOutside (cycleCurve ν γ (C_B.map Subtype.val)) → z ∉ range γ_arc := fun hz hmem ↦
    mem_jordanOutside_iff.mp hz (subset_filledHull (hγ_sub hmem))
  have hupper_eq : f '' range (walkPath γ pTop) =
      range upperSemicircleLeft ∪ range upperSemicircleRight := by
    let α : _root_.Path (-1 : ℂ) (Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)) :=
      ((walkPath γ pTop).map e.continuous).cast hea_t.symm hev.symm
    have hα_inj : Injective α := e.injective.comp (h.drawing.injective_walkPath hpTop hav)
    have hα_sub : range α ⊆ sphere (0 : ℂ) 1 := by
      change range ((walkPath γ pTop).map e.continuous) ⊆ sphere 0 1
      rw [range_map_eq, ← he_sph]
      exact image_mono (by
        rw [cycleCurve_eq_range_union h.drawing hav hCB_edges]; exact subset_union_left)
    have hα_disj : Disjoint (α '' Ioo (0 : I) 1) (stdArc (π / 4)) := by
      rw [Set.disjoint_left]
      rintro w ⟨t, ht, rfl⟩ hw_arc
      rw [← he_arc] at hw_arc
      obtain ⟨z, hz_arc, hzeq⟩ := hw_arc
      have hwt : walkPath γ pTop t = z := e.injective hzeq.symm
      have hinter : z ∈ ({ν v} : Set ℂ) :=
        harc_inter ▸ ⟨hz_arc, hwt ▸ mem_range_self t⟩
      have ht1 : t = 1 := h.drawing.injective_walkPath hpTop hav
        (hwt.trans (hinter.trans (walkPath γ pTop).target.symm))
      exact ne_of_lt ht.2 ht1
    have hα_range : e '' range (walkPath γ pTop) =
        {z ∈ sphere (0 : ℂ) 1 | π / 4 ≤ Complex.arg z} := by
      have h1 := image_upperArc_of_path hα_inj hα_sub hα_disj
      rwa [show range α = e '' range (walkPath γ pTop) from range_map_eq e.continuous] at h1
    change (arcCollapse ∘ e) '' range (walkPath γ pTop) = _
    rw [image_comp, hα_range, arcCollapse_image_upperArc, range_upperSemicircleLeft_union_right]
  let u₀ : V := C_out.head hCout_ne
  let u₁ : V := C_out.getLast hCout_ne
  have hC_len : C.length = C_out.length + C_in.length := by simp [hC_eq]
  have hCout_pos : 0 < C_out.length := List.length_pos_of_ne_nil hCout_ne
  have hCin_len : 2 ≤ C_in.length := by
    rw [← hpTop_supp, Walk.length_support]
    cases pTop with
    | nil => exact (hav rfl).elim
    | cons _ _ => simp
  have hu₀_adj_v : G.Adj u₀ v := by
    have hidx : C.length - 1 < C.length := by omega
    have hadj := h.cycle.2.2 (C.length - 1) hidx
    have hmod : (C.length - 1 + 1) % C.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod] at hadj
    have hC0 : C[0]'(by omega) = u₀ := by
      dsimp only [u₀]
      rw [List.head_eq_getElem_zero hCout_ne]
      simp [hC_eq, List.getElem_append_left hCout_pos]
    have hClast : C[C.length - 1]'hidx = v := by
      have hCne : C ≠ [] := by rw [hC_eq]; simp [hCin_ne]
      rw [← List.getLast_eq_getElem hCne]
      simp only [hC_eq, List.getLast_append_of_ne_nil _ hCin_ne, hv]
    rw [hC0, hClast] at hadj
    exact hadj.symm
  have hu₁_adj_at : G.Adj u₁ a_t := by
    have hidx : C_out.length - 1 < C.length := by omega
    have hadj := h.cycle.2.2 (C_out.length - 1) hidx
    have hmod : (C_out.length - 1 + 1) % C.length = C_out.length := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hmod] at hadj
    have h1 : C[C_out.length - 1]'hidx = u₁ := by
      dsimp only [u₁]
      rw [List.getLast_eq_getElem hCout_ne]
      simp [hC_eq, List.getElem_append_left (by omega : C_out.length - 1 < C_out.length)]
    have h2 : C[C_out.length]'(by omega) = a_t := by
      rw [← ha_t, List.head_eq_getElem_zero hCin_ne]
      simp [hC_eq, List.getElem_append_right (le_refl C_out.length)]
    rwa [h1, h2] at hadj
  let wit : ∀ (x : {w : V // w ∉ B}), (∃ r ∈ S_R, G.Adj x.val r) →
      {r : V // r ∈ S_R ∧ G.Adj x.val r} := fun x hx ↦
    if h0 : x.val = u₀ then ⟨v, hv_SR, h0 ▸ hu₀_adj_v⟩
    else ⟨Classical.choose hx, Classical.choose_spec hx⟩
  let ν' : ModVertex V B → ℂ := fun a ↦
    match a with
    | .out x => f (ν x.val)
    | .atPt => -1
    | .star => 1
    | .zL => Complex.I
  let γ' : ∀ ⦃a b : ModVertex V B⦄,
      (modContractGraph G B a_t S_R).Adj a b → _root_.Path (ν' a) (ν' b) := fun a b hab ↦
    match a, b with
    | .out x, .out y => (γ hab).map hQ.continuous
    | .out x, .atPt => ((γ hab).map hQ.continuous).cast rfl hfa_t.symm
    | .atPt, .out y => (((γ hab.symm).map hQ.continuous).cast rfl hfa_t.symm).symm
    | .out x, .star =>
      let w := wit x hab
      let hmem := hSR_adj x.val x.property w.val w.property.1 w.property.2
      ((γ w.property.2).map hQ.continuous).cast rfl (hf_r hmem.1 hmem.2).symm
    | .star, .out y =>
      let w := wit y hab.symm
      let hmem := hSR_adj y.val y.property w.val w.property.1 w.property.2
      (((γ w.property.2).map hQ.continuous).cast rfl (hf_r hmem.1 hmem.2).symm).symm
    | .atPt, .star => diameterPath
    | .star, .atPt => diameterPath.symm
    | .atPt, .zL => upperSemicircleLeft
    | .zL, .atPt => upperSemicircleLeft.symm
    | .zL, .star => upperSemicircleRight
    | .star, .zL => upperSemicircleRight.symm
    | .out _, .zL => False.elim hab
    | .zL, .out _ => False.elim hab
    | .atPt, .atPt => False.elim hab
    | .star, .star => False.elim hab
    | .zL, .zL => False.elim hab
  have hI_ne_one : Complex.I ≠ (1 : ℂ) := fun hEq ↦ by
    have him := congrArg Complex.im hEq
    simp at him
  have hnorm_at : ‖(-1 : ℂ)‖ = 1 := by simp
  have hnorm_star : ‖(1 : ℂ)‖ = 1 := by simp
  have hnorm_zL : ‖(Complex.I : ℂ)‖ = 1 := by simp
  have hleft_norm : ∀ z ∈ range upperSemicircleLeft, ‖z‖ = 1 := fun z hz ↦ by
    have hmem : z ∈ range upperSemicircleLeft ∪ range upperSemicircleRight := Or.inl hz
    rw [range_upperSemicircleLeft_union_right] at hmem
    exact mem_sphere_zero_iff_norm.mp hmem.1
  have hright_norm : ∀ z ∈ range upperSemicircleRight, ‖z‖ = 1 := fun z hz ↦ by
    have hmem : z ∈ range upperSemicircleLeft ∪ range upperSemicircleRight := Or.inr hz
    rw [range_upperSemicircleLeft_union_right] at hmem
    exact mem_sphere_zero_iff_norm.mp hmem.1
  have hdiam_lt : ∀ z ∈ diameterPath '' Ioo (0 : I) 1, ‖z‖ < 1 := fun z hz ↦
    mem_ball_zero_iff.mp (diameterPath_image_Ioo_subset_ball hz)
  have hleft_ioo_ne : ∀ z ∈ upperSemicircleLeft '' Ioo (0 : I) 1,
      z ≠ -1 ∧ z ≠ Complex.I ∧ z ≠ 1 := fun z ⟨t, ht, htz⟩ ↦ by
    refine ⟨fun h1 ↦ ne_of_gt ht.1 (injective_upperSemicircleLeft
        (htz.trans (h1.trans upperSemicircleLeft.source.symm))),
      fun hI ↦ ne_of_lt ht.2 (injective_upperSemicircleLeft
        (htz.trans (hI.trans upperSemicircleLeft.target.symm))),
      fun h1 ↦ ?_⟩
    have hinter : (1 : ℂ) ∈ range upperSemicircleLeft ∩ range upperSemicircleRight :=
      ⟨⟨t, htz.trans h1⟩, upperSemicircleRight.target_mem_range⟩
    rw [range_upperSemicircleLeft_inter_right] at hinter
    exact hI_ne_one hinter.symm
  have hright_ioo_ne : ∀ z ∈ upperSemicircleRight '' Ioo (0 : I) 1,
      z ≠ -1 ∧ z ≠ Complex.I ∧ z ≠ 1 := fun z ⟨t, ht, htz⟩ ↦ by
    refine ⟨fun hneg ↦ ?_,
      fun hI ↦ ne_of_gt ht.1 (injective_upperSemicircleRight
        (htz.trans (hI.trans upperSemicircleRight.source.symm))),
      fun h1 ↦ ne_of_lt ht.2 (injective_upperSemicircleRight
        (htz.trans (h1.trans upperSemicircleRight.target.symm)))⟩
    have hinter : (-1 : ℂ) ∈ range upperSemicircleLeft ∩ range upperSemicircleRight :=
      ⟨upperSemicircleLeft.source_mem_range, ⟨t, htz.trans hneg⟩⟩
    rw [range_upperSemicircleLeft_inter_right] at hinter
    have him : (-1 : ℂ).im = Complex.I.im := congrArg Complex.im hinter
    simp at him
  have hinj_out_at : ∀ {x : {w : V // w ∉ B}} (hxa : G.Adj x.val a_t),
      Injective (((γ hxa).map hQ.continuous).cast rfl hfa_t.symm) := fun {x} hxa ↦
    hQ.injective_path_map_of_subset_compl (h.drawing.injective_arc hxa) fun z ⟨t, htz⟩ ↦ by
      rw [← htz]
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b :=
          1) t.property with rfl | rfl | ht
      · rw [(γ hxa).source]; exact hnot_arc_of_out (h_out x.val x.property)
      · rw [(γ hxa).target]; exact ha_not_arc
      · exact hnot_arc_of_out
          (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out hxa x.property ⟨t, ht,
              rfl⟩)
  have hinj_out_star : ∀ {x : {w : V // w ∉ B}} {r : V} (hxr : G.Adj x.val r)
      (hr_pBot : r ∈ pBot.support) (hr_ne : r ≠ a_t),
      Injective (((γ hxr).map hQ.continuous).cast rfl (hf_r hr_pBot hr_ne).symm) :=
    fun {x r} hxr hr_pBot hr_ne ↦
      hQ.injective_path_map_of_target_mem (h.drawing.injective_arc hxr)
        (hnot_arc_of_out (h_out x.val x.property)) (hpBot_arc r hr_pBot hr_ne)
        (fun z hz ↦ hnot_arc_of_out
          (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out hxr x.property hz))
  have hdraw' : (modContractGraph G B a_t S_R).IsPlanarDrawing ν' γ' := by
    rw [isPlanarDrawing_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b hEq
      cases a with
      | out x =>
        have hxgt : 1 < ‖f (ν x.val)‖ := hnorm_gt_one_of_out (h_out x.val x.property)
        cases b with
        | out y =>
          have hxy := hQ.injOn_compl (hnot_arc_of_out (h_out x.val x.property))
            (hnot_arc_of_out (h_out y.val y.property)) hEq
          exact congrArg ModVertex.out (Subtype.ext (h.drawing.injective_vertex hxy))
        | atPt => exfalso; change f (ν x.val) = -1 at hEq; rw [hEq, hnorm_at] at hxgt; linarith
        | star => exfalso; change f (ν x.val) = 1 at hEq; rw [hEq, hnorm_star] at hxgt; linarith
        | zL => exfalso; change f (ν x.val) = Complex.I at hEq; rw [hEq, hnorm_zL] at hxgt; linarith
      | atPt =>
        cases b with
        | out y =>
          exfalso
          have hygt := hnorm_gt_one_of_out (h_out y.val y.property)
          change -1 = f (ν y.val) at hEq; rw [← hEq, hnorm_at] at hygt; linarith
        | atPt => rfl
        | star => exfalso; change (-1 : ℂ) = 1 at hEq; norm_num at hEq
        | zL =>
          exfalso
          have him : (-1 : ℂ).im = Complex.I.im := congrArg Complex.im hEq
          simp at him
      | star =>
        cases b with
        | out y =>
          exfalso
          have hygt := hnorm_gt_one_of_out (h_out y.val y.property)
          change 1 = f (ν y.val) at hEq; rw [← hEq, hnorm_star] at hygt; linarith
        | atPt => exfalso; change (1 : ℂ) = -1 at hEq; norm_num at hEq
        | star => rfl
        | zL => exfalso; exact hI_ne_one hEq.symm
      | zL =>
        cases b with
        | out y =>
          exfalso
          have hygt := hnorm_gt_one_of_out (h_out y.val y.property)
          change Complex.I = f (ν y.val) at hEq; rw [← hEq, hnorm_zL] at hygt; linarith
        | atPt =>
          exfalso
          have him : Complex.I.im = (-1 : ℂ).im := congrArg Complex.im hEq
          simp at him
        | star => exfalso; exact hI_ne_one hEq
        | zL => rfl
    · intro a b hab
      cases a with
      | out x =>
        cases b with
        | out y =>
          exact hQ.injective_path_map_of_subset_compl (h.drawing.injective_arc hab)
            (fun z hz ↦ hnot_arc_of_out
              (edge_range_subset_jordanOutside_of_notMem h.drawing hCB_G h_out hab x.property
                  y.property hz))
        | atPt => exact hinj_out_at hab
        | star =>
          let w := wit x hab
          exact hinj_out_star w.property.2
              (hSR_adj x.val x.property w.val w.property.1 w.property.2).1
            (hSR_adj x.val x.property w.val w.property.1 w.property.2).2
        | zL => exact False.elim hab
      | atPt =>
        cases b with
        | out y => exact _root_.Path.injective_symm_iff.mpr (hinj_out_at hab.symm)
        | atPt => exact False.elim hab
        | star => exact injective_diameterPath
        | zL => exact injective_upperSemicircleLeft
      | star =>
        cases b with
        | out y =>
          let w := wit y hab.symm
          exact _root_.Path.injective_symm_iff.mpr
            (hinj_out_star w.property.2 (hSR_adj y.val y.property w.val w.property.1 w.property.2).1
              (hSR_adj y.val y.property w.val w.property.1 w.property.2).2)
        | atPt => exact _root_.Path.injective_symm_iff.mpr injective_diameterPath
        | star => exact False.elim hab
        | zL => exact _root_.Path.injective_symm_iff.mpr injective_upperSemicircleRight
      | zL =>
        cases b with
        | out _ => exact False.elim hab
        | atPt => exact _root_.Path.injective_symm_iff.mpr injective_upperSemicircleLeft
        | star => exact injective_upperSemicircleRight
        | zL => exact False.elim hab
    · intro a b hab
      cases a <;> cases b <;> try exact False.elim hab
      · change range ((γ hab.symm).map hQ.continuous) = range ((γ hab).map hQ.continuous)
        rw [range_map_eq, range_map_eq, h.drawing.range_symm hab]
      · exact _root_.Path.symm_range _
      · exact _root_.Path.symm_range _
      · exact (_root_.Path.symm_range _).symm
      · exact _root_.Path.symm_range _
      · exact _root_.Path.symm_range _
      · exact (_root_.Path.symm_range _).symm
      · exact (_root_.Path.symm_range _).symm
      · exact (_root_.Path.symm_range _).symm
      · exact (_root_.Path.symm_range _).symm
      · exact _root_.Path.symm_range _
    · intro a b hab c
      have hout_aux : ∀ {p q : V} (hpq : G.Adj p q) (hp : p ∉ B),
          ν' c ∉ f '' (γ hpq '' Ioo (0 : I) 1) := fun hpq hp ⟨z, hz_ioo, hz_eq⟩ ↦ by
        have hz_out := edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out hpq hp hz_ioo
        have hgt := hnorm_gt_one_of_out hz_out
        cases c with
        | out r =>
          have hrz : z = ν r.val := hQ.injOn_compl (hnot_arc_of_out hz_out)
            (hnot_arc_of_out (h_out r.val r.property)) hz_eq
          exact h.drawing.vertex_notMem_image_Ioo hpq r.val (hrz ▸ hz_ioo)
        | atPt => change f z = -1 at hz_eq; rw [hz_eq, hnorm_at] at hgt; linarith
        | star => change f z = 1 at hz_eq; rw [hz_eq, hnorm_star] at hgt; linarith
        | zL => change f z = Complex.I at hz_eq; rw [hz_eq, hnorm_zL] at hgt; linarith
      have hdiam_aux : ν' c ∉ diameterPath '' Ioo (0 : I) 1 := fun hmem ↦ by
        have hlt := hdiam_lt _ hmem
        cases c with
        | out r => linarith [hnorm_gt_one_of_out (h_out r.val r.property)]
        | atPt => change ‖(-1 : ℂ)‖ < 1 at hlt; rw [hnorm_at] at hlt; linarith
        | star => change ‖(1 : ℂ)‖ < 1 at hlt; rw [hnorm_star] at hlt; linarith
        | zL => change ‖(Complex.I : ℂ)‖ < 1 at hlt; rw [hnorm_zL] at hlt; linarith
      have hleft_aux : ν' c ∉ upperSemicircleLeft '' Ioo (0 : I) 1 := fun hmem ↦ by
        cases c with
        | out r =>
          linarith [hnorm_gt_one_of_out (h_out r.val r.property),
            hleft_norm _ (image_subset_range _ _ hmem)]
        | atPt => exact (hleft_ioo_ne _ hmem).1 rfl
        | star => exact (hleft_ioo_ne _ hmem).2.2 rfl
        | zL => exact (hleft_ioo_ne _ hmem).2.1 rfl
      have hright_aux : ν' c ∉ upperSemicircleRight '' Ioo (0 : I) 1 := fun hmem ↦ by
        cases c with
        | out r =>
          linarith [hnorm_gt_one_of_out (h_out r.val r.property),
            hright_norm _ (image_subset_range _ _ hmem)]
        | atPt => exact (hright_ioo_ne _ hmem).1 rfl
        | star => exact (hright_ioo_ne _ hmem).2.2 rfl
        | zL => exact (hright_ioo_ne _ hmem).2.1 rfl
      cases a with
      | out x =>
        cases b with
        | out y =>
          rw [show γ' hab '' Ioo (0 : I) 1 = f '' (γ hab '' Ioo (0 : I) 1) from
            image_Ioo_map_eq hQ.continuous]
          exact hout_aux hab x.property
        | atPt =>
          rw [show γ' hab '' Ioo (0 : I) 1 = f '' (γ hab '' Ioo (0 : I) 1) from
            image_Ioo_map_eq hQ.continuous]
          exact hout_aux hab x.property
        | star =>
          rw [show γ' hab '' Ioo (0 : I) 1 = f '' (γ (wit x hab).property.2 '' Ioo (0 : I) 1) from
            image_Ioo_map_eq hQ.continuous]
          exact hout_aux (wit x hab).property.2 x.property
        | zL => exact False.elim hab
      | atPt =>
        cases b with
        | out y =>
          have hioo : γ' hab '' Ioo (0 : I) 1 = f '' (γ hab.symm '' Ioo (0 : I) 1) := by
            change (((γ hab.symm).map hQ.continuous).cast _ _).symm '' Ioo (0 : I) 1 = _
            rw [image_Ioo_symm_eq (hinj_out_at hab.symm)]
            exact image_Ioo_map_eq hQ.continuous
          rw [hioo]
          exact hout_aux hab.symm y.property
        | atPt => exact False.elim hab
        | star => exact hdiam_aux
        | zL => exact hleft_aux
      | star =>
        cases b with
        | out y =>
          let w := wit y hab.symm
          let hmem := hSR_adj y.val y.property w.val w.property.1 w.property.2
          have hioo : γ' hab '' Ioo (0 : I) 1 = f '' (γ w.property.2 '' Ioo (0 : I) 1) := by
            change (((γ w.property.2).map hQ.continuous).cast _ _).symm '' Ioo (0 : I) 1 = _
            rw [image_Ioo_symm_eq (hinj_out_star w.property.2 hmem.1 hmem.2)]
            exact image_Ioo_map_eq hQ.continuous
          rw [hioo]
          exact hout_aux w.property.2 y.property
        | atPt =>
          change ν' c ∉ diameterPath.symm '' Ioo (0 : I) 1
          rw [image_Ioo_symm_eq injective_diameterPath]; exact hdiam_aux
        | star => exact False.elim hab
        | zL =>
          change ν' c ∉ upperSemicircleRight.symm '' Ioo (0 : I) 1
          rw [image_Ioo_symm_eq injective_upperSemicircleRight]; exact hright_aux
      | zL =>
        cases b with
        | out _ => exact False.elim hab
        | atPt =>
          change ν' c ∉ upperSemicircleLeft.symm '' Ioo (0 : I) 1
          rw [image_Ioo_symm_eq injective_upperSemicircleLeft]; exact hleft_aux
        | star => exact hright_aux
        | zL => exact False.elim hab
    · intro a b c d hab hcd hne
      let outVal : ModVertex V B → Option V := fun u ↦
        match u with
        | .out x => some x.val
        | _ => none
      have houtVal_inj : ∀ {u w : ModVertex V B} {x : V},
          outVal u = some x → outVal w = some x → u = w := fun {u w x} hu hw ↦ by
        cases u <;> cases w <;> simp only [outVal, reduceCtorEq, Option.some.injEq] at hu hw
        exact congrArg ModVertex.out (Subtype.ext (hu.trans hw.symm))
      have hdisj_out_out : ∀ {p₁ q₁ p₂ q₂ : V} (h1 : G.Adj p₁ q₁) (h2 : G.Adj p₂ q₂)
          (hp1 : p₁ ∉ B) (hp2 : p₂ ∉ B) (hne' : s(p₁, q₁) ≠ s(p₂, q₂)),
          Disjoint (f '' (γ h1 '' Ioo (0 : I) 1)) (f '' (γ h2 '' Ioo (0 : I) 1)) :=
        fun h1 h2 hp1 hp2 hne' ↦ disjoint_left.mpr fun z ⟨z₁, hz₁, heq₁⟩ ⟨z₂, hz₂, heq₂⟩ ↦ by
          have ho1 := edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out h1 hp1 hz₁
          have ho2 := edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out h2 hp2 hz₂
          have h12 : z₁ = z₂ :=
            hQ.injOn_compl (hnot_arc_of_out ho1) (hnot_arc_of_out ho2) (heq₁.trans heq₂.symm)
          exact disjoint_left.mp (h.drawing.disjoint_image_Ioo h1 h2 hne') hz₁ (h12 ▸ hz₂)
      have hout_norm_gt : ∀ {p q : V} (hpq : G.Adj p q) (hp : p ∉ B) {z : ℂ},
          z ∈ f '' (γ hpq '' Ioo (0 : I) 1) → 1 < ‖z‖ := fun hpq hp z ⟨w, hw, hweq⟩ ↦
        hweq ▸ hnorm_gt_one_of_out
          (edge_Ioo_subset_jordanOutside_of_notMem h.drawing hCB_G h_out hpq hp hw)
      have hdisj_left_right :
          Disjoint (upperSemicircleLeft '' Ioo (0 : I) 1)
            (upperSemicircleRight '' Ioo (0 : I) 1) :=
        disjoint_left.mpr fun z hz1 hz2 ↦ by
          have hinter : z ∈ range upperSemicircleLeft ∩ range upperSemicircleRight :=
            ⟨image_subset_range _ _ hz1, image_subset_range _ _ hz2⟩
          rw [range_upperSemicircleLeft_inter_right] at hinter
          exact (hleft_ioo_ne z hz1).2.1 hinter
      have hdisj_diam_left :
          Disjoint (diameterPath '' Ioo (0 : I) 1) (upperSemicircleLeft '' Ioo (0 : I) 1) :=
        disjoint_left.mpr fun z hz1 hz2 ↦
          by linarith [hdiam_lt z hz1, hleft_norm z (image_subset_range _ _ hz2)]
      have hdisj_diam_right :
          Disjoint (diameterPath '' Ioo (0 : I) 1) (upperSemicircleRight '' Ioo (0 : I) 1) :=
        disjoint_left.mpr fun z hz1 hz2 ↦
          by linarith [hdiam_lt z hz1, hright_norm z (image_subset_range _ _ hz2)]
      have hclassify : ∀ ⦃u w : ModVertex V B⦄ (huw : (modContractGraph G B a_t S_R).Adj u w),
          (∃ (p q : V) (hpq : G.Adj p q), p ∉ B ∧
            γ' huw '' Ioo (0 : I) 1 = f '' (γ hpq '' Ioo (0 : I) 1) ∧
            ((outVal u = some p ∧ outVal w = some q ∧ q ∉ B) ∨
             (outVal u = some p ∧ w = .atPt ∧ q = a_t) ∨
             (u = .atPt ∧ outVal w = some p ∧ q = a_t) ∨
             (outVal u = some p ∧ w = .star ∧ q ∈ B ∧ q ≠ a_t) ∨
             (u = .star ∧ outVal w = some p ∧ q ∈ B ∧ q ≠ a_t))) ∨
          (γ' huw '' Ioo (0 : I) 1 = diameterPath '' Ioo (0 : I) 1 ∧
            s(u, w) = s(.atPt, .star)) ∨
          (γ' huw '' Ioo (0 : I) 1 = upperSemicircleLeft '' Ioo (0 : I) 1 ∧
            s(u, w) = s(.atPt, .zL)) ∨
          (γ' huw '' Ioo (0 : I) 1 = upperSemicircleRight '' Ioo (0 : I) 1 ∧
            s(u, w) = s(.zL, .star)) := by
        intro u w huw
        cases u with
        | out x =>
          cases w with
          | out y =>
            exact Or.inl ⟨x.val, y.val, huw, x.property, image_Ioo_map_eq hQ.continuous,
              Or.inl ⟨rfl, rfl, y.property⟩⟩
          | atPt =>
            exact Or.inl ⟨x.val, a_t, huw, x.property, image_Ioo_map_eq hQ.continuous,
              Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
          | star =>
            let r := wit x huw
            let hmem := hSR_adj x.val x.property r.val r.property.1 r.property.2
            exact Or.inl ⟨x.val, r.val, r.property.2, x.property, image_Ioo_map_eq hQ.continuous,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hpBot_in_B r.val hmem.1, hmem.2⟩)))⟩
          | zL => exact False.elim huw
        | atPt =>
          cases w with
          | out y =>
            refine Or.inl ⟨y.val, a_t, huw.symm, y.property, ?_, Or.inr (Or.inr
                (Or.inl ⟨rfl, rfl, rfl⟩))⟩
            change (((γ huw.symm).map hQ.continuous).cast _ _).symm '' Ioo (0 : I) 1 = _
            rw [image_Ioo_symm_eq (hinj_out_at huw.symm)]
            exact image_Ioo_map_eq hQ.continuous
          | atPt => exact False.elim huw
          | star => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          | zL => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        | star =>
          cases w with
          | out y =>
            let r := wit y huw.symm
            let hmem := hSR_adj y.val y.property r.val r.property.1 r.property.2
            refine Or.inl ⟨y.val, r.val, r.property.2, y.property, ?_,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hpBot_in_B r.val hmem.1, hmem.2⟩)))⟩
            change (((γ r.property.2).map hQ.continuous).cast _ _).symm '' Ioo (0 : I) 1 = _
            rw [image_Ioo_symm_eq (hinj_out_star r.property.2 hmem.1 hmem.2)]
            exact image_Ioo_map_eq hQ.continuous
          | atPt =>
            refine Or.inr (Or.inl ⟨?_, Sym2.eq_swap⟩)
            exact image_Ioo_symm_eq injective_diameterPath
          | star => exact False.elim huw
          | zL =>
            refine Or.inr (Or.inr (Or.inr ⟨?_, Sym2.eq_swap⟩))
            exact image_Ioo_symm_eq injective_upperSemicircleRight
        | zL =>
          cases w with
          | out _ => exact False.elim huw
          | atPt =>
            refine Or.inr (Or.inr (Or.inl ⟨?_, Sym2.eq_swap⟩))
            exact image_Ioo_symm_eq injective_upperSemicircleLeft
          | star => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          | zL => exact False.elim huw
      rcases hclassify hab with ⟨p₁, q₁, h1, hp1, hioo1, hc1⟩ | ⟨hioo1, he1⟩ |
          ⟨hioo1, he1⟩ | ⟨hioo1, he1⟩ <;>
        rcases hclassify hcd with ⟨p₂, q₂, h2, hp2, hioo2, hc2⟩ | ⟨hioo2, he2⟩ |
            ⟨hioo2, he2⟩ | ⟨hioo2, he2⟩
      · rw [hioo1, hioo2]
        refine hdisj_out_out h1 h2 hp1 hp2 fun heq ↦ hne ?_
        rcases hc1 with ⟨ha1, hb1, hq1⟩ | ⟨ha1, rfl, rfl⟩ | ⟨rfl, hb1, rfl⟩ |
            ⟨ha1, rfl, hq1B, hq1ne⟩ | ⟨rfl, hb1, hq1B, hq1ne⟩ <;>
          rcases hc2 with ⟨hc2', hd2, hq2⟩ | ⟨hc2', rfl, rfl⟩ | ⟨rfl, hd2, rfl⟩ |
              ⟨hc2', rfl, hq2B, hq2ne⟩ | ⟨rfl, hd2, hq2B, hq2ne⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [houtVal_inj ha1 hc2', houtVal_inj hb1 hd2]
          · rw [houtVal_inj ha1 hd2, houtVal_inj hb1 hc2', Sym2.eq_swap]
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq1 (hq ▸ hat_in_B)
          · exact hp1 (hp ▸ hat_in_B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq1 (hq ▸ hat_in_B)
          · exact hp1 (hp ▸ hat_in_B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq1 (hq ▸ hq2B)
          · exact hp1 (hp ▸ hq2B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq1 (hq ▸ hq2B)
          · exact hp1 (hp ▸ hq2B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨-, hq⟩
          · exact hq2 (hq ▸ hat_in_B)
          · exact hp2 (hq ▸ hat_in_B)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
          · rw [houtVal_inj ha1 hc2']
          · exact (hp1 (hp ▸ hat_in_B)).elim
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
          · rw [houtVal_inj ha1 hd2, Sym2.eq_swap]
          · exact (hp1 (hp ▸ hat_in_B)).elim
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq2ne hq.symm
          · exact hp1 (hp ▸ hq2B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq2ne hq.symm
          · exact hp1 (hp ▸ hq2B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨-, hq⟩
          · exact hq2 (hq ▸ hat_in_B)
          · exact hp2 (hq ▸ hat_in_B)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
          · rw [houtVal_inj hb1 hc2', Sym2.eq_swap]
          · exact (hp1 (hp ▸ hat_in_B)).elim
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
          · rw [houtVal_inj hb1 hd2]
          · exact (hp1 (hp ▸ hat_in_B)).elim
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq2ne hq.symm
          · exact hp1 (hp ▸ hq2B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq2ne hq.symm
          · exact hp1 (hp ▸ hq2B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨-, hq⟩
          · exact hq2 (hq ▸ hq1B)
          · exact hp2 (hq ▸ hq1B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq1ne hq
          · exact hp1 (hp ▸ hat_in_B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq1ne hq
          · exact hp1 (hp ▸ hat_in_B)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
          · rw [houtVal_inj ha1 hc2']
          · exact (hp1 (hp ▸ hq2B)).elim
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
          · rw [houtVal_inj ha1 hd2, Sym2.eq_swap]
          · exact (hp1 (hp ▸ hq2B)).elim
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨-, hq⟩
          · exact hq2 (hq ▸ hq1B)
          · exact hp2 (hq ▸ hq1B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq1ne hq
          · exact hp1 (hp ▸ hat_in_B)
        · exfalso; rcases Sym2.eq_iff.mp heq with ⟨-, hq⟩ | ⟨hp, -⟩
          · exact hq1ne hq
          · exact hp1 (hp ▸ hat_in_B)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
          · rw [houtVal_inj hb1 hc2', Sym2.eq_swap]
          · exact (hp1 (hp ▸ hq2B)).elim
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨hp, -⟩
          · rw [houtVal_inj hb1 hd2]
          · exact (hp1 (hp ▸ hq2B)).elim
      · rw [hioo1, hioo2]
        exact disjoint_left.mpr fun z hz1 hz2 ↦ by
          linarith [hout_norm_gt h1 hp1 hz1, hdiam_lt z hz2]
      · rw [hioo1, hioo2]
        exact disjoint_left.mpr fun z hz1 hz2 ↦ by
          linarith [hout_norm_gt h1 hp1 hz1, hleft_norm z (image_subset_range _ _ hz2)]
      · rw [hioo1, hioo2]
        exact disjoint_left.mpr fun z hz1 hz2 ↦ by
          linarith [hout_norm_gt h1 hp1 hz1, hright_norm z (image_subset_range _ _ hz2)]
      · rw [hioo1, hioo2]
        exact disjoint_left.mpr fun z hz1 hz2 ↦ by
          linarith [hout_norm_gt h2 hp2 hz2, hdiam_lt z hz1]
      · exact (hne (he1.trans he2.symm)).elim
      · rw [hioo1, hioo2]; exact hdisj_diam_left
      · rw [hioo1, hioo2]; exact hdisj_diam_right
      · rw [hioo1, hioo2]
        exact disjoint_left.mpr fun z hz1 hz2 ↦ by
          linarith [hout_norm_gt h2 hp2 hz2, hleft_norm z (image_subset_range _ _ hz1)]
      · rw [hioo1, hioo2]; exact hdisj_diam_left.symm
      · exact (hne (he1.trans he2.symm)).elim
      · rw [hioo1, hioo2]; exact hdisj_left_right
      · rw [hioo1, hioo2]
        exact disjoint_left.mpr fun z hz1 hz2 ↦ by
          linarith [hout_norm_gt h2 hp2 hz2, hright_norm z (image_subset_range _ _ hz1)]
      · rw [hioo1, hioo2]; exact hdisj_diam_right.symm
      · rw [hioo1, hioo2]; exact hdisj_left_right.symm
      · exact (hne (he1.trans he2.symm)).elim
  -- Build the outer cycle `C' = C_out' ++ [.atPt, .zL, .star]`.
  let C_out' : List (ModVertex V B) :=
    C_out.attach.map fun ⟨w, hw⟩ ↦ ModVertex.out ⟨w, hCout_out w hw⟩
  let C' : List (ModVertex V B) := C_out' ++ [.atPt, .zL, .star]
  have hCout'_len : C_out'.length = C_out.length := by simp [C_out']
  have hC'_len : C'.length = C_out.length + 3 := by simp [C', C_out']
  have hC'_get_out : ∀ (i : ℕ) (hi : i < C_out.length),
      C'[i]'(by omega) = ModVertex.out ⟨C_out[i]'hi, hCout_out _ (List.getElem_mem hi)⟩ :=
    fun i hi ↦ by simp [C', C_out', List.getElem_append_left (hCout'_len ▸ hi)]
  have hC'_get_at : C'[C_out.length]'(by omega) = .atPt := by
    simp [C', hCout'_len]
  have hC'_get_zL : C'[C_out.length + 1]'(by omega) = .zL := by
    simp [C', hCout'_len, List.getElem_append_right (by omega : C_out'.length ≤ C_out.length + 1)]
  have hC'_get_star : C'[C_out.length + 2]'(by omega) = .star := by
    simp [C', hCout'_len, List.getElem_append_right (by omega : C_out'.length ≤ C_out.length + 2)]
  have hC'_cyc : IsSimpleCycle (modContractGraph G B a_t S_R) C' := by
    refine ⟨?_, by omega, fun i hi ↦ ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, by simp, fun a ha b hb ↦ ?_⟩
      · have hnodup : C_out.Nodup := (List.nodup_append.mp (hC_eq ▸ h.cycle.1)).1
        refine List.Nodup.of_map (fun u : ModVertex V B ↦
          match u with | .out x => some x.val | _ => none) ?_
        have hmap : C_out'.map (fun u : ModVertex V B ↦
            match u with | .out x => some x.val | _ => none) = C_out.map some := by
          simp [C_out', Function.comp_def]
        rw [hmap]
        exact hnodup.map (Option.some_injective V)
      · simp only [C_out', List.mem_map] at ha
        obtain ⟨_, -, rfl⟩ := ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> simp
    · by_cases hi_star : i = C_out.length + 2
      · subst hi_star
        have hmod : (C_out.length + 2 + 1) % C'.length = 0 := by rw [← hC'_len, Nat.mod_self]
        simp only [hmod, hC'_get_star, hC'_get_out 0 hCout_pos, modContractGraph_adj_star_out]
        refine ⟨v, hv_SR, ?_⟩
        rw [← List.head_eq_getElem_zero hCout_ne]
        exact hu₀_adj_v.symm
      · by_cases hi_zL : i = C_out.length + 1
        · subst hi_zL
          have hmod : (C_out.length + 1 + 1) % C'.length = C_out.length + 2 :=
            Nat.mod_eq_of_lt (by omega)
          simp only [hmod, hC'_get_zL, hC'_get_star, modContractGraph_adj_zL_star]
        · by_cases hi_at : i = C_out.length
          · subst hi_at
            have hmod : (C_out.length + 1) % C'.length = C_out.length + 1 :=
              Nat.mod_eq_of_lt (by omega)
            simp only [hmod, hC'_get_at, hC'_get_zL, modContractGraph_adj_atPt_zL]
          · by_cases hi_penult : i = C_out.length - 1
            · subst hi_penult
              have hmod : (C_out.length - 1 + 1) % C'.length = C_out.length := by
                rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
              simp only [hmod, hC'_get_out (C_out.length - 1) (by omega), hC'_get_at,
                modContractGraph_adj_out_atPt]
              rw [← List.getLast_eq_getElem hCout_ne]
              exact hu₁_adj_at
            · have hi1 : i + 1 < C_out.length := by omega
              have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod, hC'_get_out i (by omega), hC'_get_out (i + 1) hi1,
                modContractGraph_adj_out_out]
              have hC_adj := h.cycle.2.2 i (by omega)
              have hC_mod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hC_mod] at hC_adj
              simpa only [hC_eq, List.getElem_append_left (by omega : i < C_out.length),
                List.getElem_append_left hi1] using hC_adj
  -- Verify `pTop.edges` matches the internal edges of `C_in` in `cycleEdgeSet C`.
  have hpTop_edge_mem_C : ∀ {x y : V}, s(x, y) ∈ pTop.edges → s(x, y) ∈ cycleEdgeSet C :=
    fun {x y} he ↦ by
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp he
      have hlen_e : pTop.edges.length = C_in.length - 1 := by
        have hsup := pTop.length_support
        rw [hpTop_supp] at hsup
        rw [Walk.length_edges]; omega
      simp only [pTop.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail,
        hpTop_supp] at hjeq
      refine ⟨C_out.length + j, by omega, ?_⟩
      have hmodC : (C_out.length + j + 1) % C.length = C_out.length + (j + 1) :=
        Nat.mod_eq_of_lt (by omega)
      simp only [hmodC]
      have h1 : C[C_out.length + j]'(by omega) = C_in[j]'(by omega) := by
        simp [hC_eq, List.getElem_append_right (by omega : C_out.length ≤ C_out.length + j)]
      have h2 : C[C_out.length + (j + 1)]'(by omega) = C_in[j + 1]'(by omega) := by
        simp [hC_eq, List.getElem_append_right (by omega : C_out.length ≤ C_out.length + (j + 1))]
      rw [h1, h2, hjeq]
  have hreq : ∀ {x x' y : V} (hx : x = x') (hadj : G.Adj x y) (hadj' : G.Adj x' y),
      range (γ hadj) = range (γ hadj') := fun hx hadj hadj' ↦ by subst hx; rfl
  -- Verify `cycleCurve ν' γ' C' = f '' cycleCurve ν γ C`.
  have hcurve_eq : cycleCurve ν' γ' C' = f '' cycleCurve ν γ C := by
    ext z
    simp only [mem_cycleCurve_iff, mem_image]
    constructor
    · rintro ⟨a, b, hab, ⟨i, hi, heq⟩, hz⟩
      by_cases hi_star : i = C_out.length + 2
      · subst hi_star
        have hmod : (C_out.length + 2 + 1) % C'.length = 0 := by rw [← hC'_len, Nat.mod_self]
        simp only [hmod, hC'_get_star, hC'_get_out 0 hCout_pos] at heq
        let u₀' : {w : V // w ∉ B} := ⟨C_out[0]'hCout_pos, hCout_out _ (List.getElem_mem _)⟩
        have hu₀'_val : u₀'.val = u₀ := (List.head_eq_getElem_zero hCout_ne).symm
        have hu₀'_adj : G.Adj u₀'.val v := by rw [hu₀'_val]; exact hu₀_adj_v
        have hrange : range (γ' hab) = f '' range (γ hu₀_adj_v) := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · change range ((((γ (wit u₀' hab.symm).property.2).map hQ.continuous).cast _ _).symm) = _
            rw [_root_.Path.symm_range]
            have hw : wit u₀' hab.symm = ⟨v, hv_SR, hu₀'_adj⟩ := by
              simp only [wit, hu₀'_val, ↓reduceDIte]
            rw [hw]
            change range ((γ hu₀'_adj).map hQ.continuous) = _
            rw [range_map_eq, hreq hu₀'_val hu₀'_adj hu₀_adj_v]
          · change range (((γ (wit u₀' hab).property.2).map hQ.continuous).cast _ _) = _
            have hw : wit u₀' hab = ⟨v, hv_SR, hu₀'_adj⟩ := by
              simp only [wit, hu₀'_val, ↓reduceDIte]
            rw [hw]
            change range ((γ hu₀'_adj).map hQ.continuous) = _
            rw [range_map_eq, hreq hu₀'_val hu₀'_adj hu₀_adj_v]
        rw [hrange] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        refine ⟨w, ?_, rfl⟩
        refine ⟨u₀, v, hu₀_adj_v, ⟨C.length - 1, by omega, ?_⟩, hw⟩
        have hmodC : (C.length - 1 + 1) % C.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [hmodC]
        have hC0 : C[0]'(by omega) = u₀ := by
          dsimp only [u₀]; rw [List.head_eq_getElem_zero hCout_ne]
          simp [hC_eq, List.getElem_append_left hCout_pos]
        have hClast : C[C.length - 1]'(by omega) = v := by
          have hCne : C ≠ [] := by rw [hC_eq]; simp [hCin_ne]
          rw [← List.getLast_eq_getElem hCne]
          simp only [hC_eq, List.getLast_append_of_ne_nil _ hCin_ne, hv]
        rw [hC0, hClast, Sym2.eq_swap]
      · by_cases hi_zL : i = C_out.length + 1
        · subst hi_zL
          have hmod : (C_out.length + 1 + 1) % C'.length = C_out.length + 2 :=
            Nat.mod_eq_of_lt (by omega)
          simp only [hmod, hC'_get_zL, hC'_get_star] at heq
          have hz_right : z ∈ range upperSemicircleRight := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz
            · change z ∈ range upperSemicircleRight.symm at hz
              rwa [_root_.Path.symm_range] at hz
          have hz_top : z ∈ f '' range (walkPath γ pTop) := by
            rw [hupper_eq]; exact Or.inr hz_right
          obtain ⟨w, hw, rfl⟩ := hz_top
          refine ⟨w, ?_, rfl⟩
          rw [mem_range_walkPath_iff_edges h.drawing] at hw
          rcases hw with rfl | ⟨x, y, hxy, heTop, hwr⟩
          · exact mem_cycleCurve_iff.mp (h.cycle.vertex_mem_cycleCurve (by
              rw [hC_eq]; exact List.mem_append_right _ (ha_t ▸ List.head_mem hCin_ne)))
          · exact ⟨x, y, hxy, hpTop_edge_mem_C heTop, hwr⟩
        · by_cases hi_at : i = C_out.length
          · subst hi_at
            have hmod : (C_out.length + 1) % C'.length = C_out.length + 1 :=
              Nat.mod_eq_of_lt (by omega)
            simp only [hmod, hC'_get_at, hC'_get_zL] at heq
            have hz_left : z ∈ range upperSemicircleLeft := by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz
              · change z ∈ range upperSemicircleLeft.symm at hz
                rwa [_root_.Path.symm_range] at hz
            have hz_top : z ∈ f '' range (walkPath γ pTop) := by
              rw [hupper_eq]; exact Or.inl hz_left
            obtain ⟨w, hw, rfl⟩ := hz_top
            refine ⟨w, ?_, rfl⟩
            rw [mem_range_walkPath_iff_edges h.drawing] at hw
            rcases hw with rfl | ⟨x, y, hxy, heTop, hwr⟩
            · exact mem_cycleCurve_iff.mp (h.cycle.vertex_mem_cycleCurve (by
                rw [hC_eq]; exact List.mem_append_right _ (ha_t ▸ List.head_mem hCin_ne)))
            · exact ⟨x, y, hxy, hpTop_edge_mem_C heTop, hwr⟩
          · by_cases hi_penult : i = C_out.length - 1
            · subst hi_penult
              have hmod : (C_out.length - 1 + 1) % C'.length = C_out.length := by
                rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
              simp only [hmod, hC'_get_out (C_out.length - 1) (by omega), hC'_get_at] at heq
              let u₁' : {w : V // w ∉ B} :=
                ⟨C_out[C_out.length - 1]'(by omega), hCout_out _ (List.getElem_mem _)⟩
              have hu₁'_val : u₁'.val = u₁ := (List.getLast_eq_getElem hCout_ne).symm
              have hrange : range (γ' hab) = f '' range (γ hu₁_adj_at) := by
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · change range (((γ hab).map hQ.continuous).cast _ _) = _
                  change range ((γ hab).map hQ.continuous) = _
                  rw [range_map_eq, hreq hu₁'_val hab hu₁_adj_at]
                · change range ((((γ hab.symm).map hQ.continuous).cast _ _).symm) = _
                  rw [_root_.Path.symm_range]
                  change range ((γ hab.symm).map hQ.continuous) = _
                  rw [range_map_eq, hreq hu₁'_val hab.symm hu₁_adj_at]
              rw [hrange] at hz
              obtain ⟨w, hw, rfl⟩ := hz
              refine ⟨w, ?_, rfl⟩
              refine ⟨u₁, a_t, hu₁_adj_at, ⟨C_out.length - 1, by omega, ?_⟩, hw⟩
              have hmodC : (C_out.length - 1 + 1) % C.length = C_out.length := by
                rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
              simp only [hmodC]
              have h1 : C[C_out.length - 1]'(by omega) = u₁ := by
                dsimp only [u₁]; rw [List.getLast_eq_getElem hCout_ne]
                simp [hC_eq, List.getElem_append_left (by omega : C_out.length - 1 < C_out.length)]
              have h2 : C[C_out.length]'(by omega) = a_t := by
                rw [← ha_t, List.head_eq_getElem_zero hCin_ne]
                simp [hC_eq, List.getElem_append_right (le_refl C_out.length)]
              rw [h1, h2]
            · have hi1 : i + 1 < C_out.length := by omega
              have hmod : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod, hC'_get_out i (by omega), hC'_get_out (i + 1) hi1] at heq
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · change z ∈ range ((γ hab).map hQ.continuous) at hz
                rw [range_map_eq] at hz
                obtain ⟨w, hw, rfl⟩ := hz
                refine ⟨w, ?_, rfl⟩
                refine ⟨C_out[i]'(by omega), C_out[i + 1]'hi1, hab, ⟨i, by omega, ?_⟩, hw⟩
                have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hmodC]
                simp only [hC_eq, List.getElem_append_left (by omega : i < C_out.length),
                  List.getElem_append_left hi1]
              · change z ∈ range ((γ hab).map hQ.continuous) at hz
                rw [range_map_eq] at hz
                obtain ⟨w, hw, rfl⟩ := hz
                refine ⟨w, ?_, rfl⟩
                refine ⟨C_out[i + 1]'hi1, C_out[i]'(by omega), hab, ⟨i, by omega, ?_⟩, hw⟩
                have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
                simp only [hmodC]
                simp only [hC_eq, List.getElem_append_left (by omega : i < C_out.length),
                  List.getElem_append_left hi1, Sym2.eq_swap]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, b, hab, ⟨i, hi, heq⟩, hw_range⟩ := hw
      by_cases hi_out : i + 1 < C_out.length
      · have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmodC] at heq
        simp only [hC_eq, List.getElem_append_left (by omega : i < C_out.length),
          List.getElem_append_left hi_out] at heq
        let p1 : {w : V // w ∉ B} := ⟨C_out[i]'(by omega), hCout_out _ (List.getElem_mem _)⟩
        let p2 : {w : V // w ∉ B} := ⟨C_out[i + 1]'hi_out, hCout_out _ (List.getElem_mem _)⟩
        have hp_adj : G.Adj p1.val p2.val := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        refine ⟨.out p1, .out p2, hp_adj, ⟨i, by omega, ?_⟩, ?_⟩
        · have hmod' : (i + 1) % C'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod', hC'_get_out i (by omega), hC'_get_out (i + 1) hi_out]
          rfl
        · change f w ∈ range ((γ hp_adj).map hQ.continuous)
          rw [range_map_eq]
          refine ⟨w, ?_, rfl⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw_range
          · rwa [h.drawing.range_symm] at hw_range
      · by_cases hi_penult : i = C_out.length - 1
        · subst hi_penult
          have hmodC : (C_out.length - 1 + 1) % C.length = C_out.length := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [hmodC] at heq
          have h1 : C[C_out.length - 1]'(by omega) = u₁ := by
            dsimp only [u₁]; rw [List.getLast_eq_getElem hCout_ne]
            simp [hC_eq, List.getElem_append_left (by omega : C_out.length - 1 < C_out.length)]
          have h2 : C[C_out.length]'(by omega) = a_t := by
            rw [← ha_t, List.head_eq_getElem_zero hCin_ne]
            simp [hC_eq, List.getElem_append_right (le_refl C_out.length)]
          rw [h1, h2] at heq
          let u₁' : {w : V // w ∉ B} :=
            ⟨C_out[C_out.length - 1]'(by omega), hCout_out _ (List.getElem_mem _)⟩
          have hu₁'_val : u₁'.val = u₁ := (List.getLast_eq_getElem hCout_ne).symm
          have hadj' : (modContractGraph G B a_t S_R).Adj (.out u₁') .atPt := by
            change G.Adj u₁'.val a_t; rw [hu₁'_val]; exact hu₁_adj_at
          refine ⟨.out u₁', .atPt, hadj', ⟨C_out.length - 1, by omega, ?_⟩, ?_⟩
          · have hmod' : (C_out.length - 1 + 1) % C'.length = C_out.length := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
            simp only [hmod', hC'_get_out (C_out.length - 1) (by omega), hC'_get_at]
            rfl
          · change f w ∈ range (((γ hadj').map hQ.continuous).cast _ _)
            change f w ∈ range ((γ hadj').map hQ.continuous)
            rw [range_map_eq]
            refine ⟨w, ?_, rfl⟩
            have hwm : w ∈ range (γ hu₁_adj_at) := by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hw_range
              · rwa [h.drawing.range_symm] at hw_range
            rwa [hreq hu₁'_val hadj' hu₁_adj_at]
        · by_cases hi_last : i = C.length - 1
          · subst hi_last
            have hmodC : (C.length - 1 + 1) % C.length = 0 := by
              rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            simp only [hmodC] at heq
            have hC0 : C[0]'(by omega) = u₀ := by
              dsimp only [u₀]; rw [List.head_eq_getElem_zero hCout_ne]
              simp [hC_eq, List.getElem_append_left hCout_pos]
            have hClast : C[C.length - 1]'(by omega) = v := by
              have hCne : C ≠ [] := by rw [hC_eq]; simp [hCin_ne]
              rw [← List.getLast_eq_getElem hCne]
              simp only [hC_eq, List.getLast_append_of_ne_nil _ hCin_ne, hv]
            rw [hC0, hClast] at heq
            let u₀' : {w : V // w ∉ B} := ⟨C_out[0]'hCout_pos, hCout_out _ (List.getElem_mem _)⟩
            have hu₀'_val : u₀'.val = u₀ := (List.head_eq_getElem_zero hCout_ne).symm
            have hu₀'_adj : G.Adj u₀'.val v := by rw [hu₀'_val]; exact hu₀_adj_v
            have hadj' : (modContractGraph G B a_t S_R).Adj .star (.out u₀') :=
              ⟨v, hv_SR, hu₀'_adj.symm⟩
            refine ⟨.star, .out u₀', hadj', ⟨C_out.length + 2, by omega, ?_⟩, ?_⟩
            · have hmod' : (C_out.length + 2 + 1) % C'.length = 0 := by
                rw [← hC'_len, Nat.mod_self]
              simp only [hmod', hC'_get_star, hC'_get_out 0 hCout_pos]
              rfl
            · change f w ∈ range ((((γ
                (wit u₀' hadj'.symm).property.2).map hQ.continuous).cast _ _).symm)
              rw [_root_.Path.symm_range]
              have hw' : wit u₀' hadj'.symm = ⟨v, hv_SR, hu₀'_adj⟩ := by
                simp only [wit, hu₀'_val, ↓reduceDIte]
              rw [hw']
              change f w ∈ range ((γ hu₀'_adj).map hQ.continuous)
              rw [range_map_eq]
              refine ⟨w, ?_, rfl⟩
              have hwm : w ∈ range (γ hu₀_adj_v) := by
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rwa [h.drawing.range_symm] at hw_range
                · exact hw_range
              rwa [hreq hu₀'_val hu₀'_adj hu₀_adj_v]
          · -- Internal edge of `C_in`: in `pTop.edges`, mapped to the upper semicircles.
            have hi_ge : C_out.length ≤ i := by omega
            have hi1_lt : i + 1 < C.length := by omega
            have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi1_lt
            simp only [hmodC] at heq
            let j : ℕ := i - C_out.length
            have hj_lt : j + 1 < C_in.length := by omega
            have h1 : C[i]'hi = C_in[j]'(by omega) := by
              simp [hC_eq, j, List.getElem_append_right hi_ge]
            have h2 : C[i + 1]'hi1_lt = C_in[j + 1]'hj_lt := by
              have hsub : i + 1 - C_out.length = j + 1 := by omega
              simp [hC_eq, List.getElem_append_right (by omega : C_out.length ≤ i + 1), hsub]
            rw [h1, h2] at heq
            have hlen_e : pTop.edges.length = C_in.length - 1 := by
              have hsup := pTop.length_support
              rw [hpTop_supp] at hsup
              rw [Walk.length_edges]; omega
            have hj_e : j < pTop.edges.length := by omega
            have he_pTop : s(a, b) ∈ pTop.edges := by
              have hmem := List.getElem_mem hj_e
              have hzeq : pTop.edges[j]'hj_e = s(C_in[j]'(by omega), C_in[j + 1]'hj_lt) := by
                simp only [pTop.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail,
                  hpTop_supp]
              rwa [hzeq, ← heq] at hmem
            have hw_top : w ∈ range (walkPath γ pTop) :=
              (mem_range_walkPath_iff_edges h.drawing pTop).mpr
                (Or.inr ⟨a, b, hab, he_pTop, hw_range⟩)
            have hfw_semi : f w ∈ range upperSemicircleLeft ∪ range upperSemicircleRight := by
              rw [← hupper_eq]; exact mem_image_of_mem f hw_top
            rcases hfw_semi with hleft | hright
            · refine ⟨.atPt, .zL, trivial, ⟨C_out.length, by omega, ?_⟩, hleft⟩
              have hmod' : (C_out.length + 1) % C'.length = C_out.length + 1 :=
                Nat.mod_eq_of_lt (by omega)
              simp only [hmod', hC'_get_at, hC'_get_zL]
            · refine ⟨.zL, .star, trivial, ⟨C_out.length + 1, by omega, ?_⟩, hright⟩
              have hmod' : (C_out.length + 1 + 1) % C'.length = C_out.length + 2 :=
                Nat.mod_eq_of_lt (by omega)
              simp only [hmod', hC'_get_zL, hC'_get_star]
  have hJC' : IsJordanCurve (f '' cycleCurve ν γ C) :=
    hcurve_eq ▸ IsPlanarDrawing.isJordanCurve_cycleCurve hdraw' hC'_cyc
  have hA_sub : range γ_arc ⊆ filledHull (cycleCurve ν γ C) :=
    Subset.trans hγ_sub (Subset.trans subset_filledHull (filledHull_subcycle_subset h))
  have hfh_eq : filledHull (cycleCurve ν' γ' C') = f '' filledHull (cycleCurve ν γ C) := by
    rw [hcurve_eq]
    exact (hQ.image_filledHull h.isJordanCurve hA_sub hJC').symm
  have hball_sub : closedBall (0 : ℂ) 1 ⊆ f '' filledHull (cycleCurve ν γ C) := by
    change closedBall (0 : ℂ) 1 ⊆ (arcCollapse ∘ e) '' filledHull (cycleCurve ν γ C)
    rw [image_comp, ← arcCollapse_image_closedBall, ← he_ball]
    exact image_mono (image_mono (filledHull_subcycle_subset h))
  refine ⟨ν', γ', C', ⟨hdraw', hC'_cyc, fun a ↦ ?_, fun a b hab ↦ ?_⟩, rfl⟩
  · rw [hfh_eq]
    cases a with
    | out x => exact ⟨ν x.val, h.vertex_mem_filledHull x.val, rfl⟩
    | atPt => exact ⟨ν a_t, h.vertex_mem_filledHull a_t, hfa_t⟩
    | star => exact ⟨ν v, h.vertex_mem_filledHull v, hfv⟩
    | zL => exact hball_sub (mem_closedBall_zero_iff.mpr hnorm_zL.le)
  · rw [hfh_eq]
    have hleft_sub : range upperSemicircleLeft ⊆ f '' filledHull (cycleCurve ν γ C) :=
      fun z hz ↦ hball_sub (mem_closedBall_zero_iff.mpr (hleft_norm z hz).le)
    have hright_sub : range upperSemicircleRight ⊆ f '' filledHull (cycleCurve ν γ C) :=
      fun z hz ↦ hball_sub (mem_closedBall_zero_iff.mpr (hright_norm z hz).le)
    have hdiam_sub : range diameterPath ⊆ f '' filledHull (cycleCurve ν γ C) := by
      rintro _ ⟨t, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with
        rfl | rfl | ht
      · rw [diameterPath.source]
        exact hball_sub (mem_closedBall_zero_iff.mpr (by simp))
      · rw [diameterPath.target]
        exact hball_sub (mem_closedBall_zero_iff.mpr (by simp))
      · exact hball_sub (Metric.ball_subset_closedBall
          (diameterPath_image_Ioo_subset_ball ⟨t, ht, rfl⟩))
    cases a with
    | out x =>
      cases b with
      | out y =>
        change range ((γ hab).map hQ.continuous) ⊆ _
        rw [range_map_eq]; exact image_mono (h.edge_subset_filledHull hab)
      | atPt =>
        change range (((γ hab).map hQ.continuous).cast _ _) ⊆ _
        change range ((γ hab).map hQ.continuous) ⊆ _
        rw [range_map_eq]; exact image_mono (h.edge_subset_filledHull hab)
      | star =>
        let w := wit x hab
        change range (((γ w.property.2).map hQ.continuous).cast _ _) ⊆ _
        change range ((γ w.property.2).map hQ.continuous) ⊆ _
        rw [range_map_eq]; exact image_mono (h.edge_subset_filledHull w.property.2)
      | zL => exact False.elim hab
    | atPt =>
      cases b with
      | out y =>
        change range ((((γ hab.symm).map hQ.continuous).cast _ _).symm) ⊆ _
        rw [_root_.Path.symm_range]
        change range ((γ hab.symm).map hQ.continuous) ⊆ _
        rw [range_map_eq]; exact image_mono (h.edge_subset_filledHull hab.symm)
      | atPt => exact False.elim hab
      | star => exact hdiam_sub
      | zL => exact hleft_sub
    | star =>
      cases b with
      | out y =>
        let w := wit y hab.symm
        change range ((((γ w.property.2).map hQ.continuous).cast _ _).symm) ⊆ _
        rw [_root_.Path.symm_range]
        change range ((γ w.property.2).map hQ.continuous) ⊆ _
        rw [range_map_eq]; exact image_mono (h.edge_subset_filledHull w.property.2)
      | atPt =>
        change range diameterPath.symm ⊆ _
        rw [_root_.Path.symm_range]; exact hdiam_sub
      | star => exact False.elim hab
      | zL =>
        change range upperSemicircleRight.symm ⊆ _
        rw [_root_.Path.symm_range]; exact hright_sub
    | zL =>
      cases b with
      | out _ => exact False.elim hab
      | atPt =>
        change range upperSemicircleLeft.symm ⊆ _
        rw [_root_.Path.symm_range]; exact hleft_sub
      | star => exact hright_sub
      | zL => exact False.elim hab

end ArcContraction

end ChenYuPlanar
