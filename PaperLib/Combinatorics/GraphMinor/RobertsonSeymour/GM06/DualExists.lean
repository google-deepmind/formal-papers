/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.DualExistsPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.EdgeChart
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.Euler
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.S3Main
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialBasics
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialChord
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ArcTools
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ArcInPath

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.DualExists`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM06.DualExistsPart1`.
-/

public section
namespace PaperLib.GraphMinor.GM06
open Set Function Topology Metric unitInterval Complex PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM11
universe u
variable {S : Type u} [TopologicalSpace S]

/-- Every connected proper drawing `G` on a closed disc space `S` has a disc dual drawing
`G_dual : Drawing S` satisfying `IsDiscDualDrawing G G_dual`. -/
theorem exists_isDiscDualDrawing (hS : IsClosedDiscSpace S) {G : Drawing S}
    (hProper : G.IsProper) (hConn : IsGraphConnected G.toGraph) :
    ∃ G_dual : Drawing S, IsDiscDualDrawing G G_dual := by
  classical
  by_cases hE_emp : G.E = ∅
  · exact exists_isDiscDualDrawing_of_edges_empty hS hProper hConn hE_emp
  have hT2 : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : CompactSpace S := compactSpace_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have hbd_cl : IsClosed (bd S) := isClosed_bd_of_isClosedDiscSpace hS
  obtain ⟨h, g, hh, hinj, hg, hmem, hgl, hgr, _, _, hball_iff⟩ := exists_disc_complex_chart hS
  obtain ⟨W, hW_fin, hW_uniq, hW_in_R, hW_bd⟩ :=
    exists_dual_vertices_of_connected hS hProper hConn
  have hR_fin : G.R.Finite := disc_finite_R hS G hProper
  have : Finite G.R := hR_fin.to_subtype
  have : Finite G.E := G.finite_edges.to_subtype
  let _ : Fintype G.R := Fintype.ofFinite G.R
  let _ : Fintype G.E := Fintype.ofFinite G.E
  choose w_of hw_of_mem hw_of_uniq using fun r : G.R => hW_uniq r.val r.property
  have hw_in : ∀ r : G.R, w_of r ∈ r.val := fun r => (hw_of_mem r).1
  have hw_W : ∀ r : G.R, w_of r ∈ W := fun r => (hw_of_mem r).2
  have hW_disj_U : Disjoint W G.U := by
    refine disjoint_left.mpr fun w hw hwU => ?_
    obtain ⟨r, hr, hwr⟩ := hW_in_R w hw
    exact region_subset hr hwr hwU
  -- Step 1: Uniform radius `δ > 0` for `discBall h (w_of r) δ ⊆ r.1` and interior centers `c_of r`.
  obtain ⟨δ, hδ_pos, _, hδ_sub⟩ :=
    exists_uniform_discBall_radius hS hProper hh hinj w_of hw_in
  have hc_exists : ∀ r : G.R, ∃ c : S, c ∈ discOpenBall h (w_of r) δ \ bd S := by
    intro r
    exact open_sdiff_bd_nonempty hS (isOpen_discOpenBall hh (w_of r) δ)
      ⟨w_of r, mem_discOpenBall_self h (w_of r) hδ_pos⟩
  choose c_of hc_of using hc_exists
  -- Step 2: Parameterize each edge `e : G.E` and choose pairwise disjoint edge charts `φ_e`.
  choose γ_e hγ_cont hγ_0 hγ_1 hγ_inj hγ_img _ _ using
    fun e : G.E => exists_edge_param_isLink G e.property
  let tLeft : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let tMid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let tRight : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have htMid_Ioo : tMid ∈ Ioo (0 : I) 1 := ⟨by change (0 : ℝ) < 1 / 2; norm_num,
      by change (1 / 2 : ℝ) < 1; norm_num⟩
  have htLeft_lt : tLeft < tMid := by change (1 / 4 : ℝ) < 1 / 2; norm_num
  have htMid_lt : tMid < tRight := by change (1 / 2 : ℝ) < 3 / 4; norm_num
  let m_of : G.E → S := fun e => γ_e e tMid
  have hm_mem_e : ∀ e : G.E, m_of e ∈ e.val :=
    fun e => hγ_img e ▸ mem_image_of_mem (γ_e e) htMid_Ioo
  have hm_mem_U : ∀ e : G.E, m_of e ∈ G.U :=
    fun e => (e.property.2.1 (hm_mem_e e)).1
  have hm_not_bd : ∀ e : G.E, m_of e ∉ bd S :=
    fun e hbd => (e.property.2.1 (hm_mem_e e)).2 (hProper ⟨hbd, hm_mem_U e⟩)
  have hm_not_W : ∀ e : G.E, m_of e ∉ W :=
    fun e hmW => disjoint_left.mp hW_disj_U hmW (hm_mem_U e)
  have hm_inj : Function.Injective m_of := by
    intro e₁ e₂ heq
    by_contra hne
    have hdisj := disjoint_edges_of_ne G e₁.property e₂.property (Subtype.coe_ne_coe.mpr hne)
    exact disjoint_left.mp hdisj (hm_mem_e e₁) (heq ▸ hm_mem_e e₂)
  let Voro : G.E → Set S := fun e =>
    ⋂ e' ∈ Finset.univ.erase e, {x : S | dist (h x) (h (m_of e)) < dist (h x) (h (m_of e'))}
  have hVoro_open : ∀ e : G.E, IsOpen (Voro e) := by
    intro e
    exact isOpen_biInter_finset fun e' _ =>
      isOpen_lt (hh.dist continuous_const) (hh.dist continuous_const)
  have hm_Voro : ∀ e : G.E, m_of e ∈ Voro e := by
    intro e
    simp only [Voro, mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true]
    intro e' hne
    change dist (h (m_of e)) (h (m_of e)) < dist (h (m_of e)) (h (m_of e'))
    rw [dist_self, dist_pos]
    exact hinj.ne (hm_inj.ne hne.symm)
  have hVoro_disj : ∀ e₁ e₂ : G.E, e₁ ≠ e₂ → Disjoint (Voro e₁) (Voro e₂) := by
    intro e₁ e₂ hne
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    have h1 : dist (h x) (h (m_of e₁)) < dist (h x) (h (m_of e₂)) := by
      have := mem_iInter₂.mp hx1 e₂ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩)
      exact this
    have h2 : dist (h x) (h (m_of e₂)) < dist (h x) (h (m_of e₁)) := by
      have := mem_iInter₂.mp hx2 e₁ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e₁⟩)
      exact this
    exact lt_irrefl _ (h1.trans h2)
  let D_union : Set S := ⋃ r : G.R, discBall h (w_of r) δ
  have hD_union_cl : IsClosed D_union :=
    isClosed_iUnion_of_finite fun r => isClosed_discBall hh (w_of r) δ
  have hD_union_disj_U : Disjoint D_union G.U := by
    refine disjoint_left.mpr ?_
    rintro x ⟨_, ⟨r, rfl⟩, hxr⟩ hxU
    exact region_subset r.property (hδ_sub r hxr) hxU
  let O_of : G.E → Set S := fun e =>
    Voro e ∩ (G.V ∪ (G.U \ e.val) ∪ D_union ∪ bd S)ᶜ
  have hO_open : ∀ e : G.E, IsOpen (O_of e) := by
    intro e
    refine (hVoro_open e).inter ?_
    exact (((G.finite_V.isClosed.union
        (isClosed_U_sdiff_edge G e.property)).union hD_union_cl).union
      hbd_cl).isOpen_compl
  have hm_O : ∀ e : G.E, m_of e ∈ O_of e := by
    intro e
    refine ⟨hm_Voro e, ?_⟩
    rintro (((hmV | hm_sdiff) | hmD) | hmbd)
    · exact (e.property.2.1 (hm_mem_e e)).2 hmV
    · exact hm_sdiff.2 (hm_mem_e e)
    · exact disjoint_left.mp hD_union_disj_U hmD (hm_mem_U e)
    · exact hm_not_bd e hmbd
  have hchart_exists : ∀ e : G.E,
      ∃ (φ : ℂ → S) (a b : I), ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
        tLeft < a ∧ a < tMid ∧ tMid < b ∧ b < tRight ∧ φ 0 = m_of e ∧
        φ '' closedBall (0 : ℂ) 1 ⊆ O_of e \ bd S ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ G.U ↔ z.im = 0) ∧
        φ '' {z | z ∈ ball (0 : ℂ) 1 ∧ z.im = 0} = γ_e e '' Ioo a b := by
    intro e
    obtain ⟨φ, a, b, hφc, hφi, ha1, ha2, hb1, hb2, hφ0, hφ_sub, hφU, hφ_real, _, _⟩ :=
      disc_exists_edge_chart hS G hProper e.property (hγ_cont e) (hγ_0 e) (hγ_1 e) (hγ_inj e)
        (hγ_img e) htMid_Ioo htLeft_lt htMid_lt (hO_open e) (hm_O e)
    exact ⟨φ, a, b, hφc, hφi, ha1, ha2, hb1, hb2, hφ0, hφ_sub, hφU, hφ_real⟩
  choose φ_e a_e b_e hφc hφi ha1 ha2 hb1 hb2 hφ0 hφ_sub hφU hφ_real using hchart_exists
  -- Step 3: Define half-edge stubs `stub (e, sgn)` and their incident regions `r_of (e, sgn)`.
  let Half := G.E × Bool
  let stub : Half → I → S := fun a t => φ_e a.1 (zStub a.2 t)
  let Stub : Half → Set S := fun a => range (stub a)
  have hstub_arc : ∀ a : Half, IsArcMap (stub a) :=
    fun a => isArcMap_stub (hφc a.1) (hφi a.1) a.2
  have hstub_0 : ∀ a : Half, stub a 0 = m_of a.1 := by
    intro a; simp [stub, zStub_zero, hφ0]
  have hstub_mem_O : ∀ a : Half, ∀ t : I, stub a t ∈ O_of a.1 \ bd S :=
    fun a t => hφ_sub a.1 ⟨zStub a.2 t, zStub_mem_closedBall_one a.2 t, rfl⟩
  have hstub_U_iff : ∀ a : Half, ∀ t : I, stub a t ∈ G.U ↔ t = 0 := by
    intro a t
    rw [hφU a.1 (zStub a.2 t) (zStub_mem_closedBall_one a.2 t), zStub_im_eq_zero_iff]
  have hStub_U : ∀ a : Half, Stub a ∩ G.U = {m_of a.1} := by
    intro a
    ext x
    simp only [Stub, mem_inter_iff, mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, hxU⟩
      rw [(hstub_U_iff a t).mp hxU, hstub_0]
    · rintro rfl
      exact ⟨⟨0, hstub_0 a⟩, hm_mem_U a.1⟩
  have hStub_bd : ∀ a : Half, Stub a ∩ bd S = ∅ := by
    intro a
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨t, rfl⟩, hbd⟩
    exact (hstub_mem_O a t).2 hbd
  have hStub_D : ∀ (a : Half) (r : G.R), Disjoint (Stub a) (discBall h (w_of r) δ) := by
    intro a r
    refine disjoint_left.mpr ?_
    rintro _ ⟨t, rfl⟩ hball
    have hO := (hstub_mem_O a t).1
    exact hO.2 (Or.inl (Or.inr ⟨_, ⟨r, rfl⟩, hball⟩))
  have hStub_inter : ∀ a b : Half, b ≠ a → Stub a ∩ Stub b = if a.1 =
      b.1 then {m_of a.1} else ∅ := by
    intro a b hne
    by_cases he : a.1 = b.1
    · rw [ite_eq_left he]
      rcases a with ⟨e, sgn₁⟩
      rcases b with ⟨e₂, sgn₂⟩
      dsimp at he
      subst e₂
      have hsgn : sgn₁ ≠ sgn₂ := fun h => hne (Prod.ext rfl h.symm)
      cases sgn₁ <;> cases sgn₂
      · exact False.elim (hsgn rfl)
      · rw [inter_comm, stub_inter_stub_opposite (hφi e), hφ0]
      · rw [stub_inter_stub_opposite (hφi e), hφ0]
      · exact False.elim (hsgn rfl)
    · rw [ite_eq_right he, eq_empty_iff_forall_notMem]
      rintro x ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
      have hx1 : stub a s ∈ Voro a.1 := (hstub_mem_O a s).1.1
      have hx2 : stub a s ∈ Voro b.1 := hst ▸ (hstub_mem_O b t).1.1
      exact disjoint_left.mp (hVoro_disj a.1 b.1 he) hx1 hx2
  -- Region `r_of a` containing `stub a '' Ioc 0 1`.
  have hr_exists : ∀ a : Half, ∃ r : G.R, ∀ t : I, (0 : I) < t → stub a t ∈ r.val \ bd S := by
    intro a
    have h1_not_U : stub a 1 ∉ G.U := by
      rw [hstub_U_iff]; exact one_ne_zero
    obtain ⟨r, hr, h1_r⟩ := exists_region_of_notMem h1_not_U
    refine ⟨⟨r, hr⟩, fun t ht => ⟨?_, (hstub_mem_O a t).2⟩⟩
    have hIoc_sub : stub a '' Ioc 0 1 ⊆ univ \ G.U := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨mem_univ _, fun hsU => hs.1.ne' ((hstub_U_iff a s).mp hsU)⟩
    have hIoc_conn : IsPreconnected (stub a '' Ioc 0 1) :=
      isPreconnected_Ioc.image (stub a) (hstub_arc a).1.continuousOn
    have hIoc_r : stub a '' Ioc 0 1 ⊆ r :=
      subset_region hr hIoc_conn (disjoint_left.mpr fun z hz => (hIoc_sub hz).2)
        ⟨1, right_mem_Ioc.mpr zero_lt_one, rfl⟩ h1_r
    exact hIoc_r ⟨t, ⟨ht, unitInterval.le_one t⟩, rfl⟩
  choose r_of hr_of using hr_exists
  -- Step 4: Inductively upgrade `Stub a` to truncated spokes `T a` for `a ∈ F`.
  have h_ind : ∀ F : Finset Half,
      ∃ (T A_far : Half → Set S) (y : Half → S) (u₀ : Half → I),
        (∀ a ∉ F, T a = Stub a) ∧
        (∀ a ∈ F,
          IsLineWithEnds (T a) (m_of a.1) (y a) ∧
          y a ∈ discSphere h (w_of (r_of a)) δ ∧
          T a ∩ discBall h (w_of (r_of a)) δ = {y a} ∧
          (0 : I) < u₀ a ∧
          IsClosed (A_far a) ∧
          m_of a.1 ∉ A_far a ∧
          T a = stub a '' Icc 0 (u₀ a) ∪ A_far a) ∧
        (∀ a : Half,
          IsLine (T a) ∧
          T a \ {m_of a.1} ⊆ (r_of a).val \ bd S ∧
          T a ∩ G.U = {m_of a.1} ∧
          T a ∩ bd S = ∅ ∧
          (∀ r : G.R, r ≠ r_of a → Disjoint (T a) (discBall h (w_of r) δ)) ∧
          (∀ r : G.R, Disjoint (T a) (discOpenBall h (w_of r) δ)) ∧
          (∀ b : Half, b ≠ a → T a ∩ T b = if a.1 = b.1 then {m_of a.1} else ∅)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨Stub, fun _ => ∅, fun a => stub a 1, fun _ => 1,
        fun _ _ => rfl, fun _ ha => False.elim (Finset.notMem_empty _ ha), fun a => ?_⟩
      refine ⟨IsLineWithEnds.isLine (IsArcMap.isLineWithEnds (hstub_arc a)), ?_, hStub_U a,
        hStub_bd a, fun r _ => hStub_D a r,
        fun r => (hStub_D a r).mono_right (discOpenBall_subset_discBall h (w_of r) δ),
        fun b hne => hStub_inter a b hne⟩
      rintro _ ⟨⟨t, rfl⟩, hne⟩
      have ht_pos : (0 : I) < t :=
        lt_of_le_of_ne (unitInterval.nonneg t) (fun heq => hne (heq ▸ hstub_0 a))
      exact hr_of a t ht_pos
    | insert a₀ F ha₀_not_F ih =>
      obtain ⟨T, A_far, y, u₀, hT_out, hT_in, hT_all⟩ := ih
      have hT_a₀ : T a₀ = Stub a₀ := hT_out a₀ ha₀_not_F
      let E₀ : Finset Half := Finset.univ.erase a₀
      let r₀ : G.R := r_of a₀
      let Ω : Set S := (r₀.val \ bd S) \ ⋃ b ∈ E₀, T b
      have hΩ_open : IsOpen Ω := by
        refine ((region_isOpen r₀.property).sdiff hbd_cl).sdiff ?_
        exact E₀.finite_toSet.isClosed_biUnion fun b _ => isClosed_of_isLine (hT_all b).1
      have hΩ_bd : Disjoint Ω (bd S) := disjoint_left.mpr fun _ hx => hx.1.2
      have h0_not_Ω : stub a₀ 0 ∉ Ω := by
        rw [hstub_0]
        intro hm
        exact region_subset r₀.property hm.1.1 (hm_mem_U a₀.1)
      have hstub_Ω : range (stub a₀) \ {stub a₀ 0} ⊆ Ω := by
        rw [hstub_0]
        rintro x ⟨hx_stub, hx_ne⟩
        have hx_T : x ∈ T a₀ \ {m_of a₀.1} := ⟨hT_a₀.symm ▸ hx_stub, hx_ne⟩
        refine ⟨(hT_all a₀).2.1 hx_T, ?_⟩
        intro hx_union
        obtain ⟨b, hbE₀, hxb⟩ := mem_iUnion₂.mp hx_union
        have hba : b ≠ a₀ := (Finset.mem_erase.mp hbE₀).1
        have hinter : x ∈ T a₀ ∩ T b := ⟨hx_T.1, hxb⟩
        rw [(hT_all a₀).2.2.2.2.2.2 b hba] at hinter
        split_ifs at hinter with heq
        · exact hx_ne hinter
        · exact hinter
      have hc₀_Ω : c_of r₀ ∈ Ω := by
        have hc_in : c_of r₀ ∈ discOpenBall h (w_of r₀) δ \ bd S := hc_of r₀
        refine ⟨⟨hδ_sub r₀ (discOpenBall_subset_discBall h (w_of r₀) δ hc_in.1), hc_in.2⟩, ?_⟩
        intro hx_union
        obtain ⟨b, _, hxb⟩ := mem_iUnion₂.mp hx_union
        exact disjoint_left.mp ((hT_all b).2.2.2.2.2.1 r₀) hxb hc_in.1
      have h1_Ω : stub a₀ 1 ∈ Ω := by
        apply hstub_Ω
        refine ⟨⟨1, rfl⟩, fun heq => ?_⟩
        exact one_ne_zero ((hstub_arc a₀).2 heq)
      have hconn_Ω : c_of r₀ ∈ connectedComponentIn Ω (stub a₀ 1) := by
        refine connectedComponentIn_sdiff_biUnion_arcs hS E₀ T (fun b => m_of b.1)
          (fun b _ => (hT_all b).1)
          (fun b _ => by rw [(hT_all b).2.2.1])
          (fun b _ => by rw [(hT_all b).2.2.2.1]; exact empty_subset _)
          (fun b _ c _ hne => by
            rw [(hT_all b).2.2.2.2.2.2 c hne]
            split_ifs <;> simp)
          r₀.property h1_Ω hc₀_Ω
      obtain ⟨T_new, A_new, y_new, u_new, hTn_line, hyn_sph, hTn_Ω, hTn_ball,
          hun_pos, hAn_cl, hm_not_An, hTn_eq⟩ :=
        exists_truncated_spoke_of_connected hS hh hΩ_open hΩ_bd (hstub_arc a₀)
          h0_not_Ω hstub_Ω (hStub_D a₀ r₀) (hc_of r₀).1 hconn_Ω
      rw [hstub_0] at hTn_line hTn_Ω hm_not_An
      let T' : Half → Set S := fun a => if a = a₀ then T_new else T a
      let A' : Half → Set S := fun a => if a = a₀ then A_new else A_far a
      let y' : Half → S := fun a => if a = a₀ then y_new else y a
      let u' : Half → I := fun a => if a = a₀ then u_new else u₀ a
      have hTn_0 : m_of a₀.1 ∈ T_new := IsLineWithEnds.left_mem hTn_line
      have hTn_U : T_new ∩ G.U = {m_of a₀.1} := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hxT, hxU⟩
          by_contra hne
          exact region_subset r₀.property (hTn_Ω ⟨hxT, hne⟩).1.1 hxU
        · rintro rfl
          exact ⟨hTn_0, hm_mem_U a₀.1⟩
      have hTn_bd : T_new ∩ bd S = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hxT, hxbd⟩
        by_cases hxm : x = m_of a₀.1
        · exact hm_not_bd a₀.1 (hxm ▸ hxbd)
        · exact (hTn_Ω ⟨hxT, hxm⟩).1.2 hxbd
      have hTn_D_other : ∀ r : G.R, r ≠ r₀ → Disjoint T_new (discBall h (w_of r) δ) := by
        intro r hne
        refine disjoint_left.mpr fun x hxT hxD => ?_
        by_cases hxm : x = m_of a₀.1
        · exact region_subset r.property (hδ_sub r hxD) (hxm ▸ hm_mem_U a₀.1)
        · have hx_r₀ : x ∈ r₀.val := (hTn_Ω ⟨hxT, hxm⟩).1.1
          have hx_r : x ∈ r.val := hδ_sub r hxD
          exact hne (Subtype.ext (region_eq_of_mem r.property r₀.property hx_r hx_r₀))
      have hTn_openBall : ∀ r : G.R, Disjoint T_new (discOpenBall h (w_of r) δ) := by
        intro r
        by_cases hr : r = r₀
        · subst r
          refine disjoint_left.mpr fun x hxT hxB => ?_
          have hx_mem : x ∈ T_new ∩ discBall h (w_of r₀) δ :=
            ⟨hxT, discOpenBall_subset_discBall h (w_of r₀) δ hxB⟩
          rw [hTn_ball, mem_singleton_iff] at hx_mem
          subst hx_mem
          exact ne_of_lt (show dist _ _ < δ from hxB) hyn_sph.1
        · exact (hTn_D_other r hr).mono_right (discOpenBall_subset_discBall h (w_of r) δ)
      have hTn_inter : ∀ b : Half, b ≠ a₀ →
          T_new ∩ T b = if a₀.1 = b.1 then {m_of a₀.1} else ∅ := by
        intro b hba
        have hbE₀ : b ∈ E₀ := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
        ext x
        simp only [mem_inter_iff]
        constructor
        · rintro ⟨hxTn, hxTb⟩
          have hxm : x = m_of a₀.1 := by
            by_contra hne
            exact (hTn_Ω ⟨hxTn, hne⟩).2 (mem_iUnion₂.mpr ⟨b, hbE₀, hxTb⟩)
          subst hxm
          have hm_in_b : m_of a₀.1 ∈ T b ∩ G.U := ⟨hxTb, hm_mem_U a₀.1⟩
          rw [(hT_all b).2.2.1, mem_singleton_iff] at hm_in_b
          have heq := hm_inj hm_in_b
          rw [ite_eq_left heq, mem_singleton_iff]
        · intro hx
          split_ifs at hx with heq
          · rw [mem_singleton_iff] at hx
            subst hx
            have hm_b : m_of b.1 ∈ T b := by
              have : m_of b.1 ∈ T b ∩ G.U := by rw [(hT_all b).2.2.1]; rfl
              exact this.1
            exact ⟨hTn_0, heq ▸ hm_b⟩
          · exact False.elim hx
      refine ⟨T', A', y', u', ?_, ?_, ?_⟩
      · intro a ha
        have ha_ne : a ≠ a₀ := fun h => ha (h ▸ Finset.mem_insert_self a₀ F)
        have ha_not_F : a ∉ F := fun h => ha (Finset.mem_insert_of_mem h)
        dsimp [T']
        rw [ite_eq_right ha_ne, hT_out a ha_not_F]
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haF
        · simp only [T', A', y', u', ↓reduceIte]
          exact ⟨hTn_line, hyn_sph, hTn_ball, hun_pos, hAn_cl, hm_not_An, hTn_eq⟩
        · have ha_ne : a ≠ a₀ := fun h => ha₀_not_F (h ▸ haF)
          simp only [T', A', y', u', ha_ne, ↓reduceIte]
          exact hT_in a haF
      · intro a
        by_cases ha : a = a₀
        · subst a
          have hT'_a₀ : T' a₀ = T_new := by simp [T']
          rw [hT'_a₀]
          refine ⟨IsLineWithEnds.isLine hTn_line,
            fun z hz => (hTn_Ω hz).1,
            hTn_U,
            hTn_bd,
            fun r hr => hTn_D_other r hr,
            fun r => hTn_openBall r,
            fun b hba => ?_⟩
          have hT'_b : T' b = T b := by simp [T', hba]
          rw [hT'_b]
          exact hTn_inter b hba
        · have hT'_a : T' a = T a := by simp [T', ha]
          rw [hT'_a]
          refine ⟨(hT_all a).1, (hT_all a).2.1, (hT_all a).2.2.1, (hT_all a).2.2.2.1,
            (hT_all a).2.2.2.2.1, (hT_all a).2.2.2.2.2.1, fun b hba => ?_⟩
          by_cases hb : b = a₀
          · subst b
            have hT'_a₀ : T' a₀ = T_new := by simp [T']
            rw [hT'_a₀, inter_comm, hTn_inter a (show a ≠ a₀ from ha)]
            by_cases heq : a₀.1 = a.1
            · simp [heq]
            · have heq' : a.1 ≠ a₀.1 := Ne.symm heq
              simp [heq, heq']
          · have hT'_b : T' b = T b := by simp [T', hb]
            rw [hT'_b]
            exact (hT_all a).2.2.2.2.2.2 b hba
  obtain ⟨T, A_far, y, u₀, _, hT_in, hT_all⟩ := h_ind Finset.univ
  have hT_props : ∀ a : Half,
      IsLineWithEnds (T a) (m_of a.1) (y a) ∧
      y a ∈ discSphere h (w_of (r_of a)) δ ∧
      T a ∩ discBall h (w_of (r_of a)) δ = {y a} ∧
      (0 : I) < u₀ a ∧
      IsClosed (A_far a) ∧
      m_of a.1 ∉ A_far a ∧
      T a = stub a '' Icc 0 (u₀ a) ∪ A_far a :=
    fun a => hT_in a (Finset.mem_univ a)
  have hy_inj : Function.Injective y := by
    intro a b hab
    by_contra hne
    have hya : y a ∈ T a \ {m_of a.1} := by
      refine ⟨IsLineWithEnds.right_mem (hT_props a).1, fun heq => ?_⟩
      exact disjoint_left.mp hD_union_disj_U
        ⟨_, ⟨r_of a, rfl⟩, discSphere_subset_discBall h (w_of (r_of a)) δ (hT_props a).2.1⟩
        (heq ▸ hm_mem_U a.1)
    have hyb : y a ∈ T b := hab ▸ IsLineWithEnds.right_mem (hT_props b).1
    have hinter : y a ∈ T a ∩ T b := ⟨hya.1, hyb⟩
    rw [(hT_all a).2.2.2.2.2.2 b (Ne.symm hne)] at hinter
    split_ifs at hinter with heq
    · exact hya.2 hinter
    · exact hinter
  -- Step 5: Attach radial segments `R_seg a` in `discBall h (w_of (r_of a)) δ` to form `H e sgn`.
  let R_seg : Half → Set S := fun a => range (radMap h g (w_of (r_of a)) (y a))
  let H : G.E → Bool → Set S := fun e sgn => T (e, sgn) ∪ R_seg (e, sgn)
  let w_end : G.E → Bool → S := fun e sgn => w_of (r_of (e, sgn))
  have hy_ne_w : ∀ a : Half, y a ≠ w_of (r_of a) := by
    intro a heq
    have h1 := (hT_props a).2.1.1
    change dist (h (y a)) (h (w_of (r_of a))) = δ at h1
    rw [heq, dist_self] at h1
    exact hδ_pos.ne h1
  have hR_line : ∀ a : Half, IsLineWithEnds (R_seg a) (y a) (w_of (r_of a)) :=
    fun a => isLineWithEnds_range_radMap hinj hg hmem hgl hgr (hy_ne_w a)
  have hR_sub_D : ∀ a : Half, R_seg a ⊆ discBall h (w_of (r_of a)) δ :=
    fun a => range_radMap_subset_discBall hmem hgr (hT_props a).2.1
  have hTR_inter : ∀ a : Half, T a ∩ R_seg a = {y a} := by
    intro a
    refine Subset.antisymm ?_ ?_
    · intro x ⟨hxT, hxR⟩
      have hxD : x ∈ T a ∩ discBall h (w_of (r_of a)) δ := ⟨hxT, hR_sub_D a hxR⟩
      rwa [(hT_props a).2.2.1] at hxD
    · rintro x rfl
      exact ⟨IsLineWithEnds.right_mem (hT_props a).1, IsLineWithEnds.left_mem (hR_line a)⟩
  have hH_line : ∀ e sgn, IsLineWithEnds (H e sgn) (m_of e) (w_end e sgn) :=
    fun e sgn => Surface.IsLineWithEnds.union
      (hT_props (e, sgn)).1 (hR_line (e, sgn)) (hTR_inter (e, sgn))
  have hH_sub_r : ∀ a : Half, H a.1 a.2 \ {m_of a.1} ⊆ (r_of a).val := by
    rintro a x ⟨hxT | hxR, hne⟩
    · exact ((hT_all a).2.1 ⟨hxT, hne⟩).1
    · exact hδ_sub (r_of a) (hR_sub_D a hxR)
  have hH_U : ∀ e sgn, H e sgn ∩ G.U = {m_of e} := by
    intro e sgn
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxH, hxU⟩
      by_contra hne
      exact region_subset (r_of (e, sgn)).property (hH_sub_r (e, sgn) ⟨hxH, hne⟩) hxU
    · rintro rfl
      exact ⟨Or.inl (IsLineWithEnds.left_mem (hT_props (e, sgn)).1), hm_mem_U e⟩
  have hH_bd : ∀ e sgn, H e sgn ∩ bd S ⊆ {w_end e sgn} := by
    rintro e sgn x ⟨hxT | hxR, hxbd⟩
    · have : x ∈ T (e, sgn) ∩ bd S := ⟨hxT, hxbd⟩
      rw [(hT_all (e, sgn)).2.2.2.1] at this
      exact False.elim this
    · obtain ⟨t, rfl⟩ := hxR
      by_cases ht0 : t = 0
      · subst ht0
        rw [radMap_zero hgl]
        rfl
      · have ht_pos : (0 : I) < t := unitInterval.pos_iff_ne_zero.mpr ht0
        exact False.elim
          (radMap_notMem_bd hmem hgr hball_iff _ (hT_props (e, sgn)).2.1.2 ht_pos hxbd)
  have hH_W : ∀ e sgn, H e sgn ∩ W = {w_end e sgn} := by
    intro e sgn
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxH, hxW⟩
      have hne : x ≠ m_of e := fun h => hm_not_W e (h ▸ hxW)
      have hxr : x ∈ (r_of (e, sgn)).val := hH_sub_r (e, sgn) ⟨hxH, hne⟩
      exact hw_of_uniq (r_of (e, sgn)) x ⟨hxr, hxW⟩
    · rintro rfl
      exact ⟨Or.inr (IsLineWithEnds.right_mem (hR_line (e, sgn))), hw_W (r_of (e, sgn))⟩
  have hTR_disj_other : ∀ a b : Half, a ≠ b → Disjoint (T a) (R_seg b) := by
    intro a b hne
    by_cases hr : r_of a = r_of b
    · refine disjoint_left.mpr fun x hxT hxR => ?_
      have hxD : x ∈ T a ∩ discBall h (w_of (r_of a)) δ :=
        ⟨hxT, hr ▸ hR_sub_D b hxR⟩
      rw [(hT_props a).2.2.1, mem_singleton_iff] at hxD
      subst hxD
      have hy_in : y a ∈ R_seg b ∩ discSphere h (w_of (r_of b)) δ :=
        ⟨hxR, hr ▸ (hT_props a).2.1⟩
      rw [range_radMap_inter_discSphere hmem hgl hgr hδ_pos (hT_props b).2.1,
        mem_singleton_iff] at hy_in
      exact hne (hy_inj hy_in)
    · exact ((hT_all a).2.2.2.2.1 (r_of b) (Ne.symm hr)).mono_right (hR_sub_D b)
  have hRR_inter_other : ∀ a b : Half, a ≠ b →
      R_seg a ∩ R_seg b = if r_of a = r_of b then {w_of (r_of a)} else ∅ := by
    intro a b hne
    by_cases hr : r_of a = r_of b
    · rw [ite_eq_left hr]
      dsimp [R_seg]
      have hyb : dist (h (y b)) (h (w_of (r_of a))) = δ := hr ▸ (hT_props b).2.1.1
      rw [← hr]
      exact range_radMap_inter_eq_singleton hinj hmem hgl hgr hδ_pos
        (hT_props a).2.1.1 hyb (hy_inj.ne hne)
    · rw [ite_eq_right hr, eq_empty_iff_forall_notMem]
      rintro x ⟨hxa, hxb⟩
      have hx_ra : x ∈ (r_of a).val := hδ_sub (r_of a) (hR_sub_D a hxa)
      have hx_rb : x ∈ (r_of b).val := hδ_sub (r_of b) (hR_sub_D b hxb)
      exact hr (Subtype.ext (region_eq_of_mem (r_of a).property (r_of b).property hx_ra hx_rb))
  have hne_ft : ∀ e : G.E, (e, false) ≠ (e, true) :=
    fun _ h => Bool.false_ne_true (congrArg Prod.snd h)
  have hne_tf : ∀ e : G.E, (e, true) ≠ (e, false) :=
    fun _ h => Bool.false_ne_true (congrArg Prod.snd h).symm
  have hH_opp : ∀ e : G.E, H e true ∩ H e false ⊆ {m_of e, w_end e true} := by
    rintro e x ⟨hx1 | hx1, hx2 | hx2⟩
    · have hinter : x ∈ T (e, true) ∩ T (e, false) := ⟨hx1, hx2⟩
      rw [(hT_all (e, true)).2.2.2.2.2.2 (e, false) (hne_ft e)] at hinter
      simp only [↓reduceIte, mem_singleton_iff] at hinter
      exact Or.inl hinter
    · exact False.elim (disjoint_left.mp (hTR_disj_other (e, true) (e, false) (hne_tf e)) hx1 hx2)
    · exact False.elim (disjoint_left.mp (hTR_disj_other (e, false) (e, true) (hne_ft e)) hx2 hx1)
    · have hinter : x ∈ R_seg (e, true) ∩ R_seg (e, false) := ⟨hx1, hx2⟩
      rw [hRR_inter_other (e, true) (e, false) (hne_tf e)] at hinter
      split_ifs at hinter with hr
      · exact Or.inr hinter
      · exact False.elim hinter
  have hH_opp_ne : ∀ e : G.E, w_end e true ≠ w_end e false → H e true ∩ H e false = {m_of e} := by
    intro e hne
    have hr : r_of (e, true) ≠ r_of (e, false) := fun h => hne (congrArg w_of h)
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx1 | hx1, hx2 | hx2⟩
      · have hinter : x ∈ T (e, true) ∩ T (e, false) := ⟨hx1, hx2⟩
        rw [(hT_all (e, true)).2.2.2.2.2.2 (e, false) (hne_ft e)] at hinter
        simpa using hinter
      · exact False.elim (disjoint_left.mp (hTR_disj_other (e, true) (e, false) (hne_tf e)) hx1 hx2)
      · exact False.elim (disjoint_left.mp (hTR_disj_other (e, false) (e, true) (hne_ft e)) hx2 hx1)
      · have hinter : x ∈ R_seg (e, true) ∩ R_seg (e, false) := ⟨hx1, hx2⟩
        rw [hRR_inter_other (e, true) (e, false) (hne_tf e), ite_eq_right hr] at hinter
        exact False.elim hinter
    · rintro rfl
      exact ⟨Or.inl (IsLineWithEnds.left_mem (hT_props (e, true)).1),
        Or.inl (IsLineWithEnds.left_mem (hT_props (e, false)).1)⟩
  have hH_disj : ∀ e₁ e₂ sgn₁ sgn₂, e₁ ≠ e₂ → H e₁ sgn₁ ∩ H e₂ sgn₂ ⊆ W := by
    rintro e₁ e₂ sgn₁ sgn₂ hne x ⟨hx1 | hx1, hx2 | hx2⟩
    · have hinter : x ∈ T (e₁, sgn₁) ∩ T (e₂, sgn₂) := ⟨hx1, hx2⟩
      have hne_pair : (e₂, sgn₂) ≠ (e₁, sgn₁) := fun h => hne (congrArg Prod.fst h).symm
      rw [(hT_all (e₁, sgn₁)).2.2.2.2.2.2 (e₂, sgn₂) hne_pair,
        ite_eq_right hne] at hinter
      exact False.elim hinter
    · have hne_pair : (e₁, sgn₁) ≠ (e₂, sgn₂) := fun h => hne (congrArg Prod.fst h)
      exact False.elim
        (disjoint_left.mp (hTR_disj_other (e₁, sgn₁) (e₂, sgn₂) hne_pair) hx1 hx2)
    · have hne_pair : (e₂, sgn₂) ≠ (e₁, sgn₁) := fun h => hne (congrArg Prod.fst h).symm
      exact False.elim
        (disjoint_left.mp (hTR_disj_other (e₂, sgn₂) (e₁, sgn₁) hne_pair) hx2 hx1)
    · have hinter : x ∈ R_seg (e₁, sgn₁) ∩ R_seg (e₂, sgn₂) := ⟨hx1, hx2⟩
      have hne_pair : (e₁, sgn₁) ≠ (e₂, sgn₂) := fun h => hne (congrArg Prod.fst h)
      rw [hRR_inter_other (e₁, sgn₁) (e₂, sgn₂) hne_pair] at hinter
      split_ifs at hinter with hr
      · rw [mem_singleton_iff] at hinter
        exact hinter ▸ hw_W (r_of (e₁, sgn₁))
      · exact False.elim hinter
  -- Step 6: Obtain `G_dual` and `edgeEquiv` from `exists_dual_drawing_of_spokes`.
  obtain ⟨G_dual, edgeEquiv, hGd_V, hGd_U, hedge_eq, hedge_link⟩ :=
    exists_dual_drawing_of_spokes hW_fin m_of w_end H hm_not_W
      (fun e sgn => hw_W (r_of (e, sgn))) hH_line hH_W hH_opp hH_opp_ne hH_disj
  have hGd_prop : G_dual.IsProper := by
    rintro x ⟨hxbd, hxU⟩
    rw [hGd_V]
    rw [hGd_U] at hxU
    rcases hxU with hxW | ⟨_, ⟨e, rfl⟩, hxH | hxH⟩
    · exact hxW
    · have : x ∈ H e true ∩ bd S := ⟨hxH, hxbd⟩
      rw [mem_singleton_iff.mp (hH_bd e true this)]
      exact hw_W (r_of (e, true))
    · have : x ∈ H e false ∩ bd S := ⟨hxH, hxbd⟩
      rw [mem_singleton_iff.mp (hH_bd e false this)]
      exact hw_W (r_of (e, false))
  have hK_U : ∀ e : G.E, (H e true ∪ H e false) ∩ G.U = {m_of e} := by
    intro e
    rw [union_inter_distrib_right, hH_U e true, hH_U e false, union_self]
  have hedge_inter_U : ∀ e : G.E, (edgeEquiv e).val ∩ G.U = {m_of e} := by
    intro e
    rw [hedge_eq e]
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hxK, _⟩, hxU⟩
      have : x ∈ (H e true ∪ H e false) ∩ G.U := ⟨hxK, hxU⟩
      rwa [hK_U e, mem_singleton_iff] at this
    · rintro rfl
      exact ⟨⟨Or.inl (IsLineWithEnds.left_mem (hH_line e true)), hm_not_W e⟩, hm_mem_U e⟩
  have hedge_inter_e : ∀ e : G.E, (edgeEquiv e).val ∩ e.val = {m_of e} := by
    intro e
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxe', hxe⟩
      have : x ∈ (edgeEquiv e).val ∩ G.U := ⟨hxe', (e.property.2.1 hxe).1⟩
      rwa [hedge_inter_U e, mem_singleton_iff] at this
    · rintro rfl
      have : m_of e ∈ (edgeEquiv e).val ∩ G.U := by rw [hedge_inter_U e]; rfl
      exact ⟨this.1, hm_mem_e e⟩
  have he_inter_GdU : ∀ e : G.E, e.val ∩ G_dual.U = {m_of e} := by
    intro e
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxe, hxU⟩
      have hxGU : x ∈ G.U := (e.property.2.1 hxe).1
      rw [hGd_U] at hxU
      rcases hxU with hxW | ⟨_, ⟨e', rfl⟩, hxK⟩
      · exact False.elim (disjoint_left.mp hW_disj_U hxW hxGU)
      · have : x ∈ (H e' true ∪ H e' false) ∩ G.U := ⟨hxK, hxGU⟩
        rw [hK_U e', mem_singleton_iff] at this
        subst this
        have he'_eq : e' = e := by
          by_contra hne
          exact disjoint_left.mp (disjoint_edges_of_ne G e'.property e.property
              (Subtype.coe_ne_coe.mpr hne))
            (hm_mem_e e') hxe
        rw [he'_eq]
    · rintro rfl
      have : m_of e ∈ (edgeEquiv e).val ∩ e.val := by rw [hedge_inter_e e]; rfl
      exact ⟨this.2, (edgeEquiv e).property.2.1 this.1 |>.1⟩
  -- Step 7: Prove Clause 2 (`(r' ∩ e.1).Nonempty`) using `disc_edge_subset_closure_of_incident`.
  have hedge_clause2 : ∀ e : G.E, ∀ r' ∈ G_dual.R,
      G_dual.EdgeRegionIncident (edgeEquiv e).val r' → (r' ∩ e.val).Nonempty := by
    intro e r' hr' hinc
    have he'_sub : (edgeEquiv e).val ⊆ closure r' :=
      disc_edge_subset_closure_of_incident hS hGd_prop (edgeEquiv e).property hr' hinc.2.2
    have hm_in_e' : m_of e ∈ (edgeEquiv e).val := by
      have : m_of e ∈ (edgeEquiv e).val ∩ e.val := by rw [hedge_inter_e e]; rfl
      exact this.1
    have hm_cl : m_of e ∈ closure r' := he'_sub hm_in_e'
    let B_bad : Set S :=
      A_far (e, true) ∪ A_far (e, false) ∪ D_union ∪ W ∪
        ⋃ e' ∈ Finset.univ.erase e, (H e' true ∪ H e' false)
    have hB_bad_cl : IsClosed B_bad := by
      refine (((( (hT_props (e, true)).2.2.2.2.1.union (hT_props (e, false)).2.2.2.2.1 ).union
        hD_union_cl).union hW_fin.isClosed).union ?_)
      exact (Finset.univ.erase e).finite_toSet.isClosed_biUnion fun e' _ =>
        (isClosed_of_isLine (IsLineWithEnds.isLine (hH_line e' true))).union
          (isClosed_of_isLine (IsLineWithEnds.isLine (hH_line e' false)))
    have hm_not_bad : m_of e ∉ B_bad := by
      rintro ((((hmA1 | hmA2) | hmD) | hmW) | hm_other)
      · exact (hT_props (e, true)).2.2.2.2.2.1 hmA1
      · exact (hT_props (e, false)).2.2.2.2.2.1 hmA2
      · exact disjoint_left.mp hD_union_disj_U hmD (hm_mem_U e)
      · exact hm_not_W e hmW
      · obtain ⟨e', he', hmK'⟩ := mem_iUnion₂.mp hm_other
        have hne : e' ≠ e := (Finset.mem_erase.mp he').1
        have : m_of e ∈ (H e' true ∪ H e' false) ∩ G.U := ⟨hmK', hm_mem_U e⟩
        rw [hK_U e', mem_singleton_iff] at this
        exact hne (hm_inj this).symm
    let ρ : ℝ := min ((u₀ (e, true) : ℝ) / 2) ((u₀ (e, false) : ℝ) / 2)
    have hρ_pos : 0 < ρ := by
      have h1 : (0 : ℝ) < u₀ (e, true) := (hT_props (e, true)).2.2.2.1
      have h2 : (0 : ℝ) < u₀ (e, false) := (hT_props (e, false)).2.2.2.1
      exact lt_min (half_pos h1) (half_pos h2)
    have hρ_le_one : ρ ≤ 1 := by
      have h1 : (u₀ (e, true) : ℝ) ≤ 1 := (u₀ (e, true)).property.2
      exact le_trans (min_le_left _ _) (by linarith)
    -- Choose `ε_e > 0` (`ε_e ≤ ρ`) so that `φ_e e '' ball (0 : ℂ) ε_e ⊆ B_badᶜ`.
    have hpre_open : IsOpen (ball (0 : ℂ) 1 ∩ φ_e e ⁻¹' B_badᶜ) :=
      ((hφc e).mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hB_bad_cl.isOpen_compl
    have h0_pre : (0 : ℂ) ∈ ball (0 : ℂ) 1 ∩ φ_e e ⁻¹' B_badᶜ :=
      ⟨mem_ball_self zero_lt_one, by change φ_e e 0 ∉ B_bad; rwa [hφ0 e]⟩
    obtain ⟨δ_e, hδ_e_pos, hδ_e_ball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
    let ε_e : ℝ := min ρ (δ_e / 2)
    have hε_pos : 0 < ε_e := lt_min hρ_pos (half_pos hδ_e_pos)
    have hε_le_ρ : ε_e ≤ ρ := min_le_left _ _
    have hε_le_one : ε_e ≤ 1 := le_trans hε_le_ρ hρ_le_one
    have hε_not_bad : ∀ w ∈ ball (0 : ℂ) ε_e, φ_e e w ∉ B_bad := by
      intro w hw
      have hw_δ : w ∈ ball (0 : ℂ) δ_e :=
        ball_subset_ball (le_trans (min_le_right _ _) (half_lt_self hδ_e_pos).le) hw
      exact (hδ_e_ball hw_δ).2
    have hGdU_iff_re_zero : ∀ w ∈ ball (0 : ℂ) ε_e, φ_e e w ∈ G_dual.U ↔ w.re = 0 := by
      intro w hw_ball
      have hw_cl1 : w ∈ closedBall (0 : ℂ) 1 :=
        ball_subset_closedBall (ball_subset_ball hε_le_one hw_ball)
      have hw_not_bad : φ_e e w ∉ B_bad := hε_not_bad w hw_ball
      constructor
      · intro hw_GdU
        rw [hGd_U] at hw_GdU
        rcases hw_GdU with hwW | ⟨_, ⟨e', rfl⟩, hwK⟩
        · exact False.elim (hw_not_bad (Or.inl (Or.inr hwW)))
        · by_cases he' : e' = e
          · subst e'
            rcases hwK with (hwT | hwR) | (hwT | hwR)
            · rw [(hT_props (e, true)).2.2.2.2.2.2] at hwT
              rcases hwT with ⟨t, _, htw⟩ | hwA
              · have hzw := hφi e (zStub_mem_closedBall_one true t) hw_cl1 htw
                rw [← hzw, zStub_re]
              · exact False.elim (hw_not_bad (Or.inl (Or.inl (Or.inl (Or.inl hwA)))))
            · exact False.elim (hw_not_bad (Or.inl (Or.inl (Or.inr
                ⟨_, ⟨r_of (e, true), rfl⟩, hR_sub_D (e, true) hwR⟩))))
            · rw [(hT_props (e, false)).2.2.2.2.2.2] at hwT
              rcases hwT with ⟨t, _, htw⟩ | hwA
              · have hzw := hφi e (zStub_mem_closedBall_one false t) hw_cl1 htw
                rw [← hzw, zStub_re]
              · exact False.elim (hw_not_bad (Or.inl (Or.inl (Or.inl (Or.inr hwA)))))
            · exact False.elim (hw_not_bad (Or.inl (Or.inl (Or.inr
                ⟨_, ⟨r_of (e, false), rfl⟩, hR_sub_D (e, false) hwR⟩))))
          · exact False.elim (hw_not_bad (Or.inr (mem_iUnion₂.mpr
              ⟨e', Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩, hwK⟩)))
      · intro hw_re
        have hw_norm : ‖w‖ < ε_e := mem_ball_zero_iff.mp hw_ball
        have him_abs : |w.im| < ε_e := (abs_im_le_norm w).trans_lt hw_norm
        rw [hGd_U]
        right
        refine ⟨_, ⟨e, rfl⟩, ?_⟩
        rcases le_or_gt 0 w.im with him_nonneg | him_neg
        · left
          left
          rw [(hT_props (e, true)).2.2.2.2.2.2]
          left
          have ht_le_u : 2 * w.im ≤ (u₀ (e, true) : ℝ) := by
            have h1 : w.im < (u₀ (e, true) : ℝ) / 2 :=
              lt_of_lt_of_le (by rwa [abs_of_nonneg him_nonneg] at him_abs)
                (le_trans hε_le_ρ (min_le_left _ _))
            linarith
          let t : I := ⟨2 * w.im, by linarith, le_trans ht_le_u (u₀ (e, true)).property.2⟩
          refine ⟨t, ⟨unitInterval.nonneg t, ht_le_u⟩, ?_⟩
          dsimp [stub]
          congr 1
          apply Complex.ext
          · rw [zStub_re, hw_re]
          · simp [zStub_im, t]
        · right
          left
          rw [(hT_props (e, false)).2.2.2.2.2.2]
          left
          have ht_le_u : -2 * w.im ≤ (u₀ (e, false) : ℝ) := by
            have h1 : -w.im < (u₀ (e, false) : ℝ) / 2 :=
              lt_of_lt_of_le (by rwa [abs_of_neg him_neg] at him_abs)
                (le_trans hε_le_ρ (min_le_right _ _))
            linarith
          let t : I := ⟨-2 * w.im, by linarith, le_trans ht_le_u (u₀ (e, false)).property.2⟩
          refine ⟨t, ⟨unitInterval.nonneg t, ht_le_u⟩, ?_⟩
          dsimp [stub]
          congr 1
          apply Complex.ext
          · rw [zStub_re, hw_re]
          · simp [zStub_im, t]
    have hO_ball_open : IsOpen (φ_e e '' ball (0 : ℂ) ε_e) :=
      isOpen_image_ball_of_disc hS (hφc e) (hφi e) hε_le_one
    obtain ⟨x, ⟨z, hz_ball, rfl⟩, hxr'⟩ :=
      _root_.mem_closure_iff.mp hm_cl (φ_e e '' ball (0 : ℂ) ε_e) hO_ball_open
        ⟨0, mem_ball_self hε_pos, hφ0 e⟩
    have hx_not_GdU : φ_e e z ∉ G_dual.U := region_subset hr' hxr'
    have hz_re_ne : z.re ≠ 0 := fun h => hx_not_GdU ((hGdU_iff_re_zero z hz_ball).mpr h)
    let q_real : ℝ := if 0 < z.re then ε_e / 2 else -ε_e / 2
    let q : ℂ := (q_real : ℂ)
    have hq_ball : q ∈ ball (0 : ℂ) ε_e := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
      dsimp [q_real]
      split_ifs
      · rw [abs_of_pos (half_pos hε_pos)]
        linarith
      · have hneg_div : -ε_e / 2 = -(ε_e / 2) := neg_div _ _
        rw [hneg_div, abs_neg, abs_of_pos (half_pos hε_pos)]
        linarith
    have hq_ball1 : q ∈ ball (0 : ℂ) 1 := ball_subset_ball hε_le_one hq_ball
    have hq_im : q.im = 0 := ofReal_im q_real
    have hq_mem_e : φ_e e q ∈ e.val := by
      have hmem_real : φ_e e q ∈ φ_e e '' {w | w ∈ ball (0 : ℂ) 1 ∧ w.im = 0} :=
        ⟨q, ⟨hq_ball1, hq_im⟩, rfl⟩
      rw [hφ_real e] at hmem_real
      obtain ⟨t, ht, hqt⟩ := hmem_real
      have ht_Ioo : t ∈ Ioo (0 : I) 1 :=
        ⟨lt_trans (by change (0 : ℝ) < 1 / 4; norm_num) (lt_trans (ha1 e) ht.1),
         lt_trans ht.2 (lt_trans (hb2 e) (by change (3 / 4 : ℝ) < 1; norm_num))⟩
      rw [← hqt, ← hγ_img e]
      exact mem_image_of_mem (γ_e e) ht_Ioo
    let seg : I → S := fun t => φ_e e ((1 - (t : ℝ)) • z + (t : ℝ) • q)
    have hseg_ball : ∀ t : I, (1 - (t : ℝ)) • z + (t : ℝ) • q ∈ ball (0 : ℂ) ε_e :=
      fun t => convex_ball (0 : ℂ) ε_e hz_ball hq_ball
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    have hseg_cl1 : ∀ t : I, (1 - (t : ℝ)) • z + (t : ℝ) • q ∈ closedBall (0 : ℂ) 1 :=
      fun t => ball_subset_closedBall (ball_subset_ball hε_le_one (hseg_ball t))
    have hseg_cont : Continuous seg := (hφc e).comp_continuous (by fun_prop) hseg_cl1
    have hseg_disj : Disjoint (range seg) G_dual.U := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨t, rfl⟩ hU
      have hre0 : ((1 - (t : ℝ)) • z + (t : ℝ) • q).re = 0 :=
        (hGdU_iff_re_zero _ (hseg_ball t)).mp hU
      simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, q] at hre0
      have ht0 := t.property.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
      rcases lt_or_gt_of_ne hz_re_ne with hneg | hpos
      · have hq_neg : q_real = -ε_e / 2 := ite_eq_right (not_lt.mpr hneg.le)
        rw [hq_neg] at hre0
        have h1 : (1 - (t : ℝ)) * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht1 hneg.le
        have h2 : (t : ℝ) * (-ε_e / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
        have h3 : (t : ℝ) * (-ε_e / 2) = 0 := by linarith
        have ht_zero : (t : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right (by linarith)
        rw [ht_zero] at hre0
        linarith
      · have hq_pos : q_real = ε_e / 2 := ite_eq_left hpos
        rw [hq_pos] at hre0
        have h1 : 0 ≤ (1 - (t : ℝ)) * z.re := mul_nonneg ht1 hpos.le
        have h2 : 0 ≤ (t : ℝ) * (ε_e / 2) := mul_nonneg ht0 (by linarith)
        have h3 : (t : ℝ) * (ε_e / 2) = 0 := by linarith
        have ht_zero : (t : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right (by linarith)
        rw [ht_zero] at hre0
        linarith
    have hseg_sub : range seg ⊆ r' :=
      subset_region hr' (isPreconnected_range hseg_cont) hseg_disj ⟨0, by simp [seg]⟩ hxr'
    exact ⟨φ_e e q, hseg_sub ⟨1, by simp [seg]⟩, hq_mem_e⟩
  -- Step 8: Prove `IsLink` equivalence for `(edgeEquiv e).1` and assemble `IsDiscDualDrawing G
  -- G_dual`.
  have hw_of_inj : Function.Injective w_of := by
    intro r₁ r₂ heq
    have hwr₁ : w_of r₁ ∈ r₁.val := hw_in r₁
    have hwr₂ : w_of r₁ ∈ r₂.val := heq ▸ hw_in r₂
    exact Subtype.ext (region_eq_of_mem r₁.property r₂.property hwr₁ hwr₂)
  have hm_cl_r : ∀ a : Half, m_of a.1 ∈ closure (r_of a).val := by
    intro a
    have h0_mem : stub a 0 ∈ stub a '' closure (Ioc (0 : I) 1) :=
      ⟨0, by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hsub_r : stub a '' Ioc (0 : I) 1 ⊆ (r_of a).val := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hr_of a t ht.1).1
    rw [← hstub_0 a]
    exact closure_mono hsub_r (image_closure_subset_closure_image (hstub_arc a).1 h0_mem)
  have hinc_r_of : ∀ a : Half, G.EdgeRegionIncident a.1.val (r_of a).val :=
    fun a => ⟨a.1.property, (r_of a).property, m_of a.1, hm_mem_e a.1, hm_cl_r a⟩
  have hall_inc_r : ∀ (e : G.E) (r : Set S), r ∈ G.R →
      G.EdgeRegionIncident e.val r → r = (r_of (e, true)).val ∨ r = (r_of (e, false)).val := by
    intro e r hr hinc
    have he_sub : e.val ⊆ closure r :=
      disc_edge_subset_closure_of_incident hS hProper e.property hr hinc.2.2
    have hm_cl : m_of e ∈ closure r := he_sub (hm_mem_e e)
    have hO_open1 : IsOpen (φ_e e '' ball (0 : ℂ) 1) :=
      isOpen_image_ball_of_disc hS (hφc e) (hφi e) le_rfl
    obtain ⟨x, ⟨z, hz_ball, rfl⟩, hxr⟩ :=
      _root_.mem_closure_iff.mp hm_cl (φ_e e '' ball (0 : ℂ) 1) hO_open1
        ⟨0, mem_ball_self zero_lt_one, hφ0 e⟩
    have hz_cl1 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz_ball
    have hx_not_U : φ_e e z ∉ G.U := region_subset hr hxr
    have hz_im_ne : z.im ≠ 0 := fun h => hx_not_U ((hφU e z hz_cl1).mpr h)
    let sgn : Bool := decide (0 < z.im)
    let p : ℂ := zStub sgn 1
    have hp_ball : p ∈ ball (0 : ℂ) 1 := zStub_mem_ball_one sgn 1
    let seg_r : I → S := fun t => φ_e e ((1 - (t : ℝ)) • z + (t : ℝ) • p)
    have hseg_r_ball : ∀ t : I, (1 - (t : ℝ)) • z + (t : ℝ) • p ∈ ball (0 : ℂ) 1 :=
      fun t => convex_ball (0 : ℂ) 1 hz_ball hp_ball
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    have hseg_r_cl1 : ∀ t : I, (1 - (t : ℝ)) • z + (t : ℝ) • p ∈ closedBall (0 : ℂ) 1 :=
      fun t => ball_subset_closedBall (hseg_r_ball t)
    have hseg_r_cont : Continuous seg_r := (hφc e).comp_continuous (by fun_prop) hseg_r_cl1
    have hseg_r_disj : Disjoint (range seg_r) G.U := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨t, rfl⟩ hU
      have him0 : ((1 - (t : ℝ)) • z + (t : ℝ) • p).im = 0 :=
        (hφU e _ (hseg_r_cl1 t)).mp hU
      simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at him0
      have ht0 := t.property.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
      rcases lt_or_gt_of_ne hz_im_ne with hneg | hpos
      · have hsgn_f : sgn = false := decide_eq_false (not_lt.mpr hneg.le)
        have hp_im : p.im = -1 / 2 := by
          dsimp [p]
          rw [zStub_im, hsgn_f]
          simp
        rw [hp_im] at him0
        have h1 : (1 - (t : ℝ)) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht1 hneg.le
        have h2 : (t : ℝ) * (-1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by norm_num)
        have h3 : (t : ℝ) * (-1 / 2) = 0 := by linarith
        have ht_zero : (t : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right (by norm_num)
        rw [ht_zero] at him0
        linarith
      · have hsgn_t : sgn = true := decide_eq_true hpos
        have hp_im : p.im = 1 / 2 := by
          dsimp [p]
          rw [zStub_im, hsgn_t]
          simp
        rw [hp_im] at him0
        have h1 : 0 ≤ (1 - (t : ℝ)) * z.im := mul_nonneg ht1 hpos.le
        have h2 : 0 ≤ (t : ℝ) * (1 / 2) := mul_nonneg ht0 (by norm_num)
        have h3 : (t : ℝ) * (1 / 2) = 0 := by linarith
        have ht_zero : (t : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right (by norm_num)
        rw [ht_zero] at him0
        linarith
    have hseg_r_sub : range seg_r ⊆ r :=
      subset_region hr (isPreconnected_range hseg_r_cont) hseg_r_disj ⟨0, by simp [seg_r]⟩ hxr
    have h1_in_r : stub (e, sgn) 1 ∈ r := hseg_r_sub ⟨1, by simp [seg_r, stub, p]⟩
    have h1_in_rof : stub (e, sgn) 1 ∈ (r_of (e, sgn)).val := (hr_of (e, sgn) 1 zero_lt_one).1
    have hr_eq : r = (r_of (e, sgn)).val :=
        region_eq_of_mem hr (r_of (e, sgn)).property h1_in_r h1_in_rof
    rcases Bool.dichotomy sgn with hsgn | hsgn
    · rw [hsgn] at hr_eq
      exact Or.inr hr_eq
    · rw [hsgn] at hr_eq
      exact Or.inl hr_eq
  have hedge_link_iff : ∀ (e : G.E) (r₁ : Set S), r₁ ∈ G.R → ∀ (r₂ : Set S), r₂ ∈ G.R →
      ∀ w₁ ∈ r₁ ∩ G_dual.V, ∀ w₂ ∈ r₂ ∩ G_dual.V,
        G_dual.toGraph.IsLink (edgeEquiv e).val w₁ w₂ ↔
          G.EdgeRegionIncident e.val r₁ ∧ G.EdgeRegionIncident e.val r₂ ∧
          ∀ r ∈ G.R, G.EdgeRegionIncident e.val r → r = r₁ ∨ r = r₂ := by
    intro e r₁ hr₁ r₂ hr₂ w₁ hw₁ w₂ hw₂
    have hw₁_eq : w₁ = w_of ⟨r₁, hr₁⟩ :=
      hw_of_uniq ⟨r₁, hr₁⟩ w₁ ⟨hw₁.1, hGd_V ▸ hw₁.2⟩
    have hw₂_eq : w₂ = w_of ⟨r₂, hr₂⟩ :=
      hw_of_uniq ⟨r₂, hr₂⟩ w₂ ⟨hw₂.1, hGd_V ▸ hw₂.2⟩
    have hlink_e := hedge_link e
    let rt := r_of (e, true)
    let rf := r_of (e, false)
    constructor
    · intro hlink'
      have hpair : ({w₁, w₂} : Set S) = {w_of rt, w_of rf} :=
        hlink'.2.2.2.symm.trans hlink_e.2.2.2
      have hw₁_mem : w₁ = w_of rt ∨ w₁ = w_of rf := by
        have : w₁ ∈ ({w₁, w₂} : Set S) := mem_insert w₁ {w₂}
        rwa [hpair, mem_insert_iff, mem_singleton_iff] at this
      have hw₂_mem : w₂ = w_of rt ∨ w₂ = w_of rf := by
        have : w₂ ∈ ({w₁, w₂} : Set S) := mem_insert_of_mem w₁ (mem_singleton w₂)
        rwa [hpair, mem_insert_iff, mem_singleton_iff] at this
      have hrt_mem : w_of rt = w₁ ∨ w_of rt = w₂ := by
        have : w_of rt ∈ ({w_of rt, w_of rf} : Set S) := mem_insert (w_of rt) {w_of rf}
        rwa [← hpair, mem_insert_iff, mem_singleton_iff] at this
      have hrf_mem : w_of rf = w₁ ∨ w_of rf = w₂ := by
        have : w_of rf ∈ ({w_of rt, w_of rf} : Set S) :=
          mem_insert_of_mem (w_of rt) (mem_singleton (w_of rf))
        rwa [← hpair, mem_insert_iff, mem_singleton_iff] at this
      have hr₁_mem : r₁ = rt.val ∨ r₁ = rf.val := by
        rcases hw₁_mem with h1 | h1
        · exact Or.inl (congrArg Subtype.val (hw_of_inj (hw₁_eq.symm.trans h1)))
        · exact Or.inr (congrArg Subtype.val (hw_of_inj (hw₁_eq.symm.trans h1)))
      have hr₂_mem : r₂ = rt.val ∨ r₂ = rf.val := by
        rcases hw₂_mem with h2 | h2
        · exact Or.inl (congrArg Subtype.val (hw_of_inj (hw₂_eq.symm.trans h2)))
        · exact Or.inr (congrArg Subtype.val (hw_of_inj (hw₂_eq.symm.trans h2)))
      have hrt_12 : rt.val = r₁ ∨ rt.val = r₂ := by
        rcases hrt_mem with ht | ht
        · exact Or.inl (congrArg Subtype.val (hw_of_inj (ht.trans hw₁_eq)))
        · exact Or.inr (congrArg Subtype.val (hw_of_inj (ht.trans hw₂_eq)))
      have hrf_12 : rf.val = r₁ ∨ rf.val = r₂ := by
        rcases hrf_mem with hf | hf
        · exact Or.inl (congrArg Subtype.val (hw_of_inj (hf.trans hw₁_eq)))
        · exact Or.inr (congrArg Subtype.val (hw_of_inj (hf.trans hw₂_eq)))
      refine ⟨?_, ?_, fun r hr hinc => ?_⟩
      · rcases hr₁_mem with rfl | rfl
        · exact hinc_r_of (e, true)
        · exact hinc_r_of (e, false)
      · rcases hr₂_mem with rfl | rfl
        · exact hinc_r_of (e, true)
        · exact hinc_r_of (e, false)
      · rcases hall_inc_r e r hr hinc with rfl | rfl
        · exact hrt_12
        · exact hrf_12
    · rintro ⟨hinc1, hinc2, hall⟩
      have hw₁_tf : w₁ = w_of rt ∨ w₁ = w_of rf := by
        rcases hall_inc_r e r₁ hr₁ hinc1 with heq | heq
        · exact Or.inl (hw₁_eq.trans (congrArg w_of (Subtype.ext heq)))
        · exact Or.inr (hw₁_eq.trans (congrArg w_of (Subtype.ext heq)))
      have hw₂_tf : w₂ = w_of rt ∨ w₂ = w_of rf := by
        rcases hall_inc_r e r₂ hr₂ hinc2 with heq | heq
        · exact Or.inl (hw₂_eq.trans (congrArg w_of (Subtype.ext heq)))
        · exact Or.inr (hw₂_eq.trans (congrArg w_of (Subtype.ext heq)))
      have hrt_12 : w_of rt = w₁ ∨ w_of rt = w₂ := by
        rcases hall rt.val rt.property (hinc_r_of (e, true)) with heq | heq
        · exact Or.inl ((congrArg w_of (Subtype.ext heq)).trans hw₁_eq.symm)
        · exact Or.inr ((congrArg w_of (Subtype.ext heq)).trans hw₂_eq.symm)
      have hrf_12 : w_of rf = w₁ ∨ w_of rf = w₂ := by
        rcases hall rf.val rf.property (hinc_r_of (e, false)) with heq | heq
        · exact Or.inl ((congrArg w_of (Subtype.ext heq)).trans hw₁_eq.symm)
        · exact Or.inr ((congrArg w_of (Subtype.ext heq)).trans hw₂_eq.symm)
      refine ⟨(edgeEquiv e).property, hw₁.2, hw₂.2, ?_⟩
      rw [hlink_e.2.2.2]
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact hrt_12
        · exact hrf_12
      · rintro (rfl | rfl)
        · exact hw₁_tf
        · exact hw₂_tf
  have hedge_4 : ∀ e : G.E,
      ((edgeEquiv e).val ∩ G.U = (edgeEquiv e).val ∩ e.val) ∧
      (e.val ∩ G_dual.U = e.val ∩ (edgeEquiv e).val) ∧
      ((edgeEquiv e).val ∩ e.val).ncard = 1 ∧
      (∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident (edgeEquiv e).val r' →
          (r' ∩ e.val).Nonempty) := by
    intro e
    refine ⟨?_, ?_, ?_, hedge_clause2 e⟩
    · rw [hedge_inter_U e, hedge_inter_e e]
    · rw [he_inter_GdU e, inter_comm e.val, hedge_inter_e e]
    · rw [hedge_inter_e e, ncard_singleton]
  have hDual_V_uniq : ∀ r ∈ G.R, ∃! w, w ∈ r ∧ w ∈ G_dual.V := by
    rwa [hGd_V]
  have hDual_V_in_R : ∀ w ∈ G_dual.V, ∃ r ∈ G.R, w ∈ r := by
    rwa [hGd_V]
  have hDual_bd : IsDualPointSet (bd S) (G.V ∩ bd S) (G_dual.V ∩ bd S) := by
    rwa [hGd_V]
  have hV_inj : ∀ v₁ ∈ G.V, ∀ v₂ ∈ G.V,
      connectedComponentIn (univ \ G_dual.U) v₁ = connectedComponentIn (univ \ G_dual.U) v₂ →
        v₁ = v₂ :=
    dual_region_injective_on_V hS hProper hConn hGd_prop hDual_V_uniq hDual_V_in_R
      hDual_bd edgeEquiv hedge_4
  refine ⟨G_dual, hProper, hGd_prop, hDual_V_uniq, hDual_V_in_R, hDual_bd, hV_inj,
    ⟨edgeEquiv, fun e => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := hedge_4 e
  exact ⟨h1, h2, h3, h4, hedge_link_iff e⟩

/-- **Graph Minors VI, (3.6)** (pages 121–122):
Let $\Gamma$ be a drawing in a closed disc $\Delta$, let $U$ be a dual point set for
$(\operatorname{bd}(\Delta), V(\Gamma) \cap \operatorname{bd}(\Delta))$, and let $\mathcal{D}$ be a
division of $V(\Gamma) \cap \operatorname{bd}(\Delta)$. Then $\mathcal{D}$ is feasible if and only
if $\mathcal{D}$ is cross-free and every $xy$-chain has non-negative redundancy, for all
$x, y \in U \cup (V(\Gamma) \cap \operatorname{bd}(\Delta))$. -/
theorem theorem_3_6_proof : Statement36 := by
  intro S _ G Δ U hS hProper hΔ hΔ_eq hU
  exact isFeasible_iff_of_exists_isDiscDualDrawing hS
    (fun _ hP' hC' => exists_isDiscDualDrawing hS hP' hC')
    G Δ hProper hΔ hΔ_eq hU

end PaperLib.GraphMinor.GM06
