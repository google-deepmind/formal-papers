module

public import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap

/-!
# Near-Triangulations and Outer-Face Reductions for Planar Maps

Provides the combinatorial near-triangulation machinery used in Thomassen's `5`-choosability proof:

* `SimpleGraph.onOuter`: predicate for a vertex lying on the outer face of a `PlanarMap`.
* `SimpleGraph.exists_nearTriangulation`: every `2`-connected finite planar map embeds as a
  spanning subgraph of a `2`-connected near-triangulation preserving the outer-face cycle.
* `SimpleGraph.chordSplit_onOuter_iff₁`, `SimpleGraph.chordSplit_onOuter_iff₂`: characterization
  of outer-face vertices in both pieces of a `PlanarMap.ChordSplit`.
* `SimpleGraph.deleteVertex_outer_isVertexConnected_two`, `SimpleGraph.deleteVertex_outer_char`:
  deleting the outer-cycle predecessor of the precolored edge in a chordless near-triangulation
  preserves `2`-connectivity and all remaining interior triangles, and merges precisely its
  neighbors into the new outer face.
-/

@[expose] public section

namespace SimpleGraph

open Equiv Equiv.Perm

/-! ### 1. Outer-Face Vertices and Interior Triangulation -/

section NearTriangulation

variable {V : Type*}

/-- A vertex lies on the outer face of `M` determined by `d_out` if some dart of that face starts
at `v`. -/
def onOuter {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (v : V) : Prop :=
  ∃ d : G.Dart, M.SameFace d_out d ∧ d.fst = v

/-- Characterizes `onOuter` via existence of a dart on the outer face starting at `v`. -/
theorem onOuter_iff {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) (v : V) :
    onOuter M d_out v ↔ ∃ d : G.Dart, M.SameFace d_out d ∧ d.fst = v := Iff.rfl

/-- Changing the reference dart within the same face preserves `onOuter`. -/
theorem onOuter_congr_sameFace {G : SimpleGraph V} {M : PlanarMap G}
    {d₁ d₂ : G.Dart} (h : M.SameFace d₁ d₂) (v : V) :
    onOuter M d₁ v ↔ onOuter M d₂ v :=
  ⟨fun ⟨d, hd, hfst⟩ ↦ ⟨d, h.symm.trans hd, hfst⟩,
   fun ⟨d, hd, hfst⟩ ↦ ⟨d, h.trans hd, hfst⟩⟩

/-- The tail of the reference outer-face dart lies on the outer face. -/
theorem onOuter_fst {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) :
    onOuter M d_out d_out.fst :=
  ⟨d_out, M.sameFace_refl d_out, rfl⟩

/-- The head of the reference outer-face dart lies on the outer face. -/
theorem onOuter_snd {G : SimpleGraph V} (M : PlanarMap G) (d_out : G.Dart) :
    onOuter M d_out d_out.snd :=
  ⟨M.facePerm d_out, ⟨1, by simp⟩, M.facePerm_fst d_out⟩

/-- Adding edges to a `2`-vertex-connected graph preserves `2`-vertex-connectivity. -/
theorem isVertexConnected_two_of_le [Finite V] {G H : SimpleGraph V}
    (hle : G ≤ H) (hG : G.IsVertexConnected 2) : H.IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  rw [isVertexConnected_two_iff_card] at hG ⊢
  refine ⟨hG.1, fun w ↦ ?_⟩
  have hconn := hG.2 w
  rw [connected_iff]
  refine ⟨fun a b ↦ ?_, hconn.nonempty⟩
  obtain ⟨p⟩ := hconn.preconnected a b
  have hmap : ∀ {x y : ({w}ᶜ : Set V)},
      (G.induce ({w}ᶜ : Set V)).Walk x y → (H.induce ({w}ᶜ : Set V)).Reachable x y := by
    intro x y q
    induction q with
    | nil => exact .refl _
    | @cons x₁ x₂ _ h12 _ ih =>
      have hadj : (H.induce ({w}ᶜ : Set V)).Adj x₁ x₂ := hle h12
      exact hadj.reachable.trans ih
  exact hmap p

/-- Every `2`-connected finite planar map embeds as a spanning subgraph of a `2`-connected
near-triangulation with the same outer-face dart and outer-face vertex set. -/
theorem exists_nearTriangulation [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart) :
    ∃ (H : SimpleGraph V) (MH : PlanarMap H) (d_outH : H.Dart),
      G ≤ H ∧ H.IsVertexConnected 2 ∧
      d_outH.fst = d_out.fst ∧ d_outH.snd = d_out.snd ∧
      (∀ v : V, onOuter MH d_outH v ↔ onOuter M d_out v) ∧
      (∀ d : H.Dart, ¬ MH.SameFace d d_outH → (MH.facePerm ^ 3) d = d) := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ (k : ℕ) (G : SimpleGraph V),
      Fintype.card (Sym2 V) - G.edgeFinset.card = k →
      G.IsVertexConnected 2 →
      ∀ (M : PlanarMap G) (d_out : G.Dart),
      ∃ (H : SimpleGraph V) (MH : PlanarMap H) (d_outH : H.Dart),
        G ≤ H ∧ H.IsVertexConnected 2 ∧
        d_outH.fst = d_out.fst ∧ d_outH.snd = d_out.snd ∧
        (∀ v : V, onOuter MH d_outH v ↔ onOuter M d_out v) ∧
        (∀ d : H.Dart, ¬ MH.SameFace d d_outH → (MH.facePerm ^ 3) d = d) from
    h (Fintype.card (Sym2 V) - G.edgeFinset.card) G rfl h2 M d_out
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hk h2 M d_out
    by_cases htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d
    · exact ⟨G, M, d_out, le_rfl, h2, rfl, rfl, fun _ ↦ Iff.rfl, htri⟩
    · push Not at htri
      obtain ⟨d₀, hnot0, hne3⟩ := htri
      obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₀
      have hm4 : 4 ≤ m := by
        by_contra hlt
        have hm_eq : m = 3 := by omega
        subst hm_eq
        exact hne3 hper
      let d₁ := M.facePerm d₀
      let d₂ := (M.facePerm ^ 2) d₀
      let d₃ := (M.facePerm ^ 3) d₀
      have hne02 : d₀.fst ≠ d₂.fst := fun heq ↦ by
        have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ :=
          hc_inj (by simpa [d₂] using heq)
        have : (0 : ℕ) = 2 := congrArg Fin.val hEq
        omega
      have hne13 : d₁.fst ≠ d₃.fst := fun heq ↦ by
        have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ :=
          hc_inj (by simpa [d₁, d₃] using heq)
        have : (1 : ℕ) = 3 := congrArg Fin.val hEq
        omega
      have hpair : ∃ a b : G.Dart, M.SameFace a b ∧ a.fst ≠ b.fst ∧ ¬ G.Adj a.fst b.fst ∧
          ¬ M.SameFace d_out a := by
        by_cases h02 : G.Adj d₀.fst d₂.fst
        · have hn13 : ¬ G.Adj d₁.fst d₃.fst := M.not_adj_of_face_quad h2 hne3 h02
          refine ⟨d₁, d₃, ⟨2, ?_⟩, hne13, hn13, fun hs ↦ hnot0 ?_⟩
          · dsimp only [d₁, d₃]
            rw [zpow_ofNat, ← Perm.mul_apply, ← pow_succ]
          · have h01 : M.SameFace d₀ d₁ := ⟨1, by simp [d₁]⟩
            exact h01.trans hs.symm
        · exact ⟨d₀, d₂, ⟨2, rfl⟩, hne02, h02, fun hs ↦ hnot0 hs.symm⟩
      obtain ⟨a, b, hface, hne, hnadj, hnot⟩ := hpair
      let G₁ := addEdgeGraph G a.fst b.fst
      let M₁ := M.addChord hface hne hnadj
      let e := dartEquivAddEdge G hne hnadj
      let d_out₁ : G₁.Dart := e (Sum.inl d_out)
      have hle₁ : G ≤ G₁ := le_addEdgeGraph G a.fst b.fst
      have h2₁ : G₁.IsVertexConnected 2 := isVertexConnected_two_of_le hle₁ h2
      have hcard_lt : G.edgeFinset.card < G₁.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [mem_edgeFinset] at hx ⊢
          exact edgeSet_mono hle₁ hx
        · intro heq
          have hmem₁ : s(a.fst, b.fst) ∈ G₁.edgeFinset := by
            rw [mem_edgeFinset, mem_edgeSet]
            exact addEdgeGraph_adj_of_ne G hne
          rw [← heq, mem_edgeFinset, mem_edgeSet] at hmem₁
          exact hnadj hmem₁
      have hle_univ : G₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      have hk₁ : Fintype.card (Sym2 V) - G₁.edgeFinset.card < k := by omega
      obtain ⟨H, MH, d_outH, hle₂, h2H, hfstH, hsndH, houterH, htriH⟩ :=
        ih (Fintype.card (Sym2 V) - G₁.edgeFinset.card) hk₁ G₁ rfl h2₁ M₁ d_out₁
      have houter₁ : ∀ v : V, onOuter M₁ d_out₁ v ↔ onOuter M d_out v := by
        intro v
        constructor
        · rintro ⟨d, hd, rfl⟩
          obtain ⟨n, rfl⟩ := hd.exists_nat_pow_eq
          refine ⟨(M.facePerm ^ n) d_out, ⟨(n : ℤ), by rw [zpow_natCast]⟩, ?_⟩
          have hpow := M.addChord_pow_facePerm_of_not_sameFace hface hne hnadj hnot n
          dsimp only [M₁, d_out₁, e]
          rw [hpow, dartEquivAddEdge_inl]
        · rintro ⟨d, hd, rfl⟩
          refine ⟨e (Sum.inl d), ?_, ?_⟩
          · exact (M.addChord_sameFace_of_not_sameFace hface hne hnadj hnot).mpr hd
          · dsimp only [e]; rw [dartEquivAddEdge_inl]
      refine ⟨H, MH, d_outH, hle₁.trans hle₂, h2H, ?_, ?_,
        fun v ↦ (houterH v).trans (houter₁ v), htriH⟩
      · rw [hfstH]; dsimp only [d_out₁, e]; rw [dartEquivAddEdge_inl]
      · rw [hsndH]; dsimp only [d_out₁, e]; rw [dartEquivAddEdge_inl]

end NearTriangulation

/-! ### 2. Structural Helpers for Chord Splits and Boundary Vertex Deletion -/

section ThomassenHelpers

variable {V : Type*}

/-- In a `ChordSplit` along a chord `e` of the outer face containing `b_u`, the outer-face vertices
of the first piece `cs.M₁` are precisely the original outer-face vertices lying in `cs.V₁`. -/
theorem chordSplit_onOuter_iff₁ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hface : M.SameFace b_u b_w) (hu : b_u.fst = e.fst) (hw : b_w.fst = e.snd)
    (cs : M.ChordSplit b_u b_w e) (v : cs.V₁) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    onOuter cs.M₁ e₁ v ↔ onOuter M b_u v.val := by
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  intro e₁
  have hbu_lift : ∃ d_bu : (G.induce cs.V₁).Dart,
      dartIncl G cs.V₁ d_bu = b_u ∧ cs.M₁.SameFace d_bu e₁ := by
    rcases cs.outer_mem_or b_u (M.sameFace_refl b_u) with h1 | ⟨d₂, hd₂, _⟩
    · exact h1
    · exfalso
      have hsnd : b_u.snd = d₂.snd.val := congrArg (fun d : G.Dart ↦ d.snd) hd₂.symm
      exact cs.bu_snd_mem.2 (hsnd ▸ d₂.snd.property)
  obtain ⟨d_bu, hd_bu_eq, hd_bu_sf⟩ := hbu_lift
  have hd_bu_fst : d_bu.fst = ⟨e.fst, cs.e_fst_mem₁⟩ := by
    apply Subtype.ext
    change (dartIncl G cs.V₁ d_bu).fst = e.fst
    rw [hd_bu_eq, hu]
  constructor
  · rintro ⟨d, hsf, rfl⟩
    obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
    have hinv : ∀ k : ℕ, (cs.M₁.facePerm ^ k) e₁ = e₁ ∨
        M.SameFace (dartIncl G cs.V₁ ((cs.M₁.facePerm ^ k) e₁)) b_u := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        set dk := (cs.M₁.facePerm ^ k) e₁
        have hdk_sf : cs.M₁.SameFace e₁ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
        set dk1 := cs.M₁.facePerm dk
        have hdk1_sf : cs.M₁.SameFace e₁ dk1 :=
          ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
        rw [pow_succ', Perm.mul_apply]
        change dk1 = e₁ ∨ M.SameFace (dartIncl G cs.V₁ dk1) b_u
        rcases ih with hEq | hsf_k
        · right
          have hfst_eq : dk1.fst = d_bu.fst := by
            rw [hd_bu_fst]
            change (cs.M₁.facePerm dk).fst = _
            rw [cs.M₁.facePerm_fst, hEq]
          have hdk1_eq : dk1 = d_bu :=
            cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bu_eq]
          exact M.sameFace_refl b_u
        · set d₀ := dartIncl G cs.V₁ dk
          set d₀' := M.facePerm d₀
          have hd₀'_sf : M.SameFace d₀' b_u :=
            (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
          have hfst_d₀' : d₀'.fst = dk1.fst.val := by
            dsimp only [d₀', d₀, dk1]
            rw [M.facePerm_fst, cs.M₁.facePerm_fst]; rfl
          rcases cs.outer_mem_or d₀' hd₀'_sf with
              ⟨d₁', hd₁'_eq, hd₁'_sf⟩ | ⟨d₂', hd₂'_eq, _⟩
          · right
            have hfst_eq : dk1.fst = d₁'.fst := by
              apply Subtype.ext
              rw [← hfst_d₀', ← hd₁'_eq]; rfl
            have hdk1_eq : dk1 = d₁' := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
              (hdk1_sf.symm.trans hd₁'_sf.symm) hfst_eq
            rw [hdk1_eq, hd₁'_eq]
            exact hd₀'_sf
          · have hmem₂ : dk1.fst.val ∈ cs.V₂ := by
              rw [← hfst_d₀', ← hd₂'_eq]; exact d₂'.fst.property
            have hinter : dk1.fst.val ∈ cs.V₁ ∩ cs.V₂ := ⟨dk1.fst.property, hmem₂⟩
            rw [cs.inter_eq] at hinter
            rcases hinter with hfst_ef | hfst_es
            · right
              have hfst_eq : dk1.fst = d_bu.fst := by
                rw [hd_bu_fst]; exact Subtype.ext hfst_ef
              have hdk1_eq : dk1 = d_bu := cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
                (hdk1_sf.symm.trans hd_bu_sf.symm) hfst_eq
              rw [hdk1_eq, hd_bu_eq]
              exact M.sameFace_refl b_u
            · left
              have hfst_eq : dk1.fst = e₁.fst := Subtype.ext hfst_es
              exact cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ hdk1_sf.symm hfst_eq
    rcases hinv n with hEq | hsfM
    · rw [hEq]
      exact ⟨b_w, hface, hw⟩
    · exact ⟨dartIncl G cs.V₁ ((cs.M₁.facePerm ^ n) e₁), hsfM.symm, rfl⟩
  · rintro ⟨d₀, hsf, hfst⟩
    rcases cs.outer_mem_or d₀ hsf.symm with
        ⟨d₁, hd₁_eq, hd₁_sf⟩ | ⟨d₂, hd₂_eq, _⟩
    · refine ⟨d₁, hd₁_sf.symm, ?_⟩
      apply Subtype.ext
      change (dartIncl G cs.V₁ d₁).fst = v.val
      rw [hd₁_eq, hfst]
    · have hmem₂ : v.val ∈ cs.V₂ := by
        rw [← hfst, ← hd₂_eq]; exact d₂.fst.property
      have hinter : v.val ∈ cs.V₁ ∩ cs.V₂ := ⟨v.property, hmem₂⟩
      rw [cs.inter_eq] at hinter
      rcases hinter with hv_ef | hv_es
      · refine ⟨cs.M₁.facePerm e₁, ⟨1, by simp⟩, ?_⟩
        rw [cs.M₁.facePerm_fst]
        exact Subtype.ext hv_ef.symm
      · exact ⟨e₁, cs.M₁.sameFace_refl e₁, Subtype.ext hv_es.symm⟩

/-- Symmetric outer-face characterization for the second piece `cs.M₂` of a `ChordSplit`. -/
theorem chordSplit_onOuter_iff₂ [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hface : M.SameFace b_u b_w) (hu : b_u.fst = e.fst) (hw : b_w.fst = e.snd)
    (cs : M.ChordSplit b_u b_w e) (v : cs.V₂) :
    let e₂ : (G.induce cs.V₂).Dart :=
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
    onOuter cs.M₂ e₂ v ↔ onOuter M b_u v.val := by
  let _ : Finite (G.induce cs.V₂).Dart := cs.M₂.finite_dart
  intro e₂
  have hbw_lift : ∃ d_bw : (G.induce cs.V₂).Dart,
      dartIncl G cs.V₂ d_bw = b_w ∧ cs.M₂.SameFace d_bw e₂ := by
    rcases cs.outer_mem_or b_w hface.symm with ⟨d₁, hd₁, _⟩ | h2
    · exfalso
      have hsnd : b_w.snd = d₁.snd.val := congrArg (fun d : G.Dart ↦ d.snd) hd₁.symm
      exact cs.bw_snd_mem.2 (hsnd ▸ d₁.snd.property)
    · exact h2
  obtain ⟨d_bw, hd_bw_eq, hd_bw_sf⟩ := hbw_lift
  have hd_bw_fst : d_bw.fst = ⟨e.snd, cs.e_snd_mem₂⟩ := by
    apply Subtype.ext
    change (dartIncl G cs.V₂ d_bw).fst = e.snd
    rw [hd_bw_eq, hw]
  constructor
  · rintro ⟨d, hsf, rfl⟩
    obtain ⟨n, rfl⟩ := hsf.exists_nat_pow_eq
    have hinv : ∀ k : ℕ, (cs.M₂.facePerm ^ k) e₂ = e₂ ∨
        M.SameFace (dartIncl G cs.V₂ ((cs.M₂.facePerm ^ k) e₂)) b_u := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ih =>
        set dk := (cs.M₂.facePerm ^ k) e₂
        have hdk_sf : cs.M₂.SameFace e₂ dk := ⟨(k : ℤ), by rw [zpow_natCast]⟩
        set dk1 := cs.M₂.facePerm dk
        have hdk1_sf : cs.M₂.SameFace e₂ dk1 :=
          ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
        rw [pow_succ', Perm.mul_apply]
        change dk1 = e₂ ∨ M.SameFace (dartIncl G cs.V₂ dk1) b_u
        rcases ih with hEq | hsf_k
        · right
          have hfst_eq : dk1.fst = d_bw.fst := by
            rw [hd_bw_fst]
            change (cs.M₂.facePerm dk).fst = _
            rw [cs.M₂.facePerm_fst, hEq]
          have hdk1_eq : dk1 = d_bw :=
            cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
          rw [hdk1_eq, hd_bw_eq]
          exact hface.symm
        · set d₀ := dartIncl G cs.V₂ dk
          set d₀' := M.facePerm d₀
          have hd₀'_sf : M.SameFace d₀' b_u :=
            (M.sameFace_symm ⟨1, by simp [d₀']⟩).trans hsf_k
          have hfst_d₀' : d₀'.fst = dk1.fst.val := by
            dsimp only [d₀', d₀, dk1]
            rw [M.facePerm_fst, cs.M₂.facePerm_fst]; rfl
          rcases cs.outer_mem_or d₀' hd₀'_sf with
              ⟨d₁', hd₁'_eq, _⟩ | ⟨d₂', hd₂'_eq, hd₂'_sf⟩
          · have hmem₁ : dk1.fst.val ∈ cs.V₁ := by
              rw [← hfst_d₀', ← hd₁'_eq]; exact d₁'.fst.property
            have hinter : dk1.fst.val ∈ cs.V₁ ∩ cs.V₂ := ⟨hmem₁, dk1.fst.property⟩
            rw [cs.inter_eq] at hinter
            rcases hinter with hfst_ef | hfst_es
            · left
              have hfst_eq : dk1.fst = e₂.fst := Subtype.ext hfst_ef
              exact cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hdk1_sf.symm hfst_eq
            · right
              have hfst_eq : dk1.fst = d_bw.fst := by
                rw [hd_bw_fst]; exact Subtype.ext hfst_es
              have hdk1_eq : dk1 = d_bw := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
                (hdk1_sf.symm.trans hd_bw_sf.symm) hfst_eq
              rw [hdk1_eq, hd_bw_eq]
              exact hface.symm
          · right
            have hfst_eq : dk1.fst = d₂'.fst := by
              apply Subtype.ext
              rw [← hfst_d₀', ← hd₂'_eq]; rfl
            have hdk1_eq : dk1 = d₂' := cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
              (hdk1_sf.symm.trans hd₂'_sf.symm) hfst_eq
            rw [hdk1_eq, hd₂'_eq]
            exact hd₀'_sf
    rcases hinv n with hEq | hsfM
    · rw [hEq]
      exact ⟨b_u, M.sameFace_refl b_u, hu⟩
    · exact ⟨dartIncl G cs.V₂ ((cs.M₂.facePerm ^ n) e₂), hsfM.symm, rfl⟩
  · rintro ⟨d₀, hsf, hfst⟩
    rcases cs.outer_mem_or d₀ hsf.symm with
        ⟨d₁, hd₁_eq, _⟩ | ⟨d₂, hd₂_eq, hd₂_sf⟩
    · have hmem₁ : v.val ∈ cs.V₁ := by
        rw [← hfst, ← hd₁_eq]; exact d₁.fst.property
      have hinter : v.val ∈ cs.V₁ ∩ cs.V₂ := ⟨hmem₁, v.property⟩
      rw [cs.inter_eq] at hinter
      rcases hinter with hv_ef | hv_es
      · exact ⟨e₂, cs.M₂.sameFace_refl e₂, Subtype.ext hv_ef.symm⟩
      · refine ⟨cs.M₂.facePerm e₂, ⟨1, by simp⟩, ?_⟩
        rw [cs.M₂.facePerm_fst]
        exact Subtype.ext hv_es.symm
    · refine ⟨d₂, hd₂_sf.symm, ?_⟩
      apply Subtype.ext
      change (dartIncl G cs.V₂ d₂).fst = v.val
      rw [hd₂_eq, hfst]

/-- In a `2`-connected near-triangulation with `≥ 4` vertices and no outer-face chord, deleting
the predecessor `v₂` of `d_out.fst` along the outer cycle leaves a `2`-connected graph. -/
theorem deleteVertex_outer_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hcard4 : 4 ≤ Nat.card V)
    (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d)
    (hnochord : ∀ a b : G.Dart, M.SameFace d_out a → M.SameFace d_out b →
      ∀ e : G.Dart, e.fst = a.fst → e.snd = b.fst →
        M.SameFace d_out e ∨ M.SameFace d_out e.symm) :
    (G.induce ({(M.facePerm⁻¹ d_out).fst}ᶜ : Set V)).IsVertexConnected 2 := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Finite G.Dart := M.finite_dart
  obtain ⟨m, hm3, hper, _, hc_inj, hc_adj, hsame⟩ := M.exists_faceCycle_enum h2 d_out
  let c : Fin m → V := fun i ↦ ((M.facePerm ^ i.val) d_out).fst
  let d_prev := (M.facePerm ^ (m - 1)) d_out
  have hd_prev_eq : d_prev = M.facePerm⁻¹ d_out := by
    apply M.facePerm.injective
    rw [show M.facePerm (M.facePerm⁻¹ d_out) = d_out by simp]
    dsimp only [d_prev]
    rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]
    exact hper
  rw [← hd_prev_eq]
  let v₂ := d_prev.fst
  let d_prev2 := (M.facePerm ^ (m - 2)) d_out
  have hfp_prev2 : M.facePerm d_prev2 = d_prev := by
    dsimp only [d_prev2, d_prev]
    rw [← Perm.mul_apply, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have hfp_prev : M.facePerm d_prev = d_out := by
    rw [hd_prev_eq, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  let v₁ := d_out.fst
  let v₃ := d_prev2.fst
  have hv₁_eq : d_prev.snd = v₁ := by
    rw [← M.facePerm_fst d_prev, hfp_prev]
  have hv₂_eq_snd : d_prev2.snd = v₂ := by
    rw [← M.facePerm_fst d_prev2, hfp_prev2]
  have hrot_dprev2 : M.rot d_prev2.symm = d_prev := by
    have hf : M.facePerm d_prev2 = M.rot d_prev2.symm := by
      rw [PlanarMap.facePerm_def, Perm.mul_apply]; rfl
    rw [← hf, hfp_prev2]
  have hv₁_ne_v₃ : v₁ ≠ v₃ := fun heq ↦ by
    have hEq : (⟨0, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
      hc_inj (by simpa [v₁, v₃, d_prev2] using heq)
    have : (0 : ℕ) = m - 2 := congrArg Fin.val hEq
    omega
  let deg := Function.minimalPeriod M.rot d_prev
  have hper_pt : d_prev ∈ Function.periodicPts M.rot := M.rot.injective.mem_periodicPts d_prev
  have hdeg_pos : 0 < deg := Function.minimalPeriod_pos_of_mem_periodicPts hper_pt
  have hrot_per : (M.rot ^ deg) d_prev = d_prev := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hrot_inj : ∀ i j : ℕ, i < deg → j < deg →
      (M.rot ^ i) d_prev = (M.rot ^ j) d_prev → i = j := by
    intro i j hi hj heq
    have hmem : ∀ a b : ℕ, a < b → b < deg →
        (M.rot ^ a) d_prev = (M.rot ^ b) d_prev → False := by
      intro a b hab hbd hEq
      have hba : (M.rot ^ (b - a)) d_prev = d_prev := by
        apply (M.rot ^ a).injective
        rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
        exact hEq.symm
      have hper_ba : Function.IsPeriodicPt M.rot (b - a) d_prev := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hba
      have hle : deg ≤ b - a := hper_ba.minimalPeriod_le (by omega)
      omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hmem i j hlt hj heq).elim
    · rfl
    · exact (hmem j i hgt hi heq.symm).elim
  have hdeg_ge2 : 2 ≤ deg := by
    by_contra hlt
    have hd1 : deg = 1 := by omega
    have hfix : M.rot d_prev = d_prev := by simpa [hd1] using hrot_per
    have hEq : d_prev2.symm = d_prev := M.rot.injective (hrot_dprev2.trans hfix.symm)
    have : v₃ = v₁ := by
      calc v₃ = d_prev2.symm.snd := rfl
        _ = d_prev.snd := congrArg (fun d : G.Dart ↦ d.snd) hEq
        _ = v₁ := hv₁_eq
    exact hv₁_ne_v₃ this.symm
  have hrot_last : (M.rot ^ (deg - 1)) d_prev = d_prev2.symm := by
    apply M.rot.injective
    rw [← Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hrot_per, hrot_dprev2]
  have hrot_fst : ∀ k : ℕ, ((M.rot ^ k) d_prev).fst = v₂ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
  have hnbr_idx : ∀ u : V, G.Adj v₂ u →
      ∃ i : ℕ, i < deg ∧ ((M.rot ^ i) d_prev).snd = u := by
    intro u hadj
    let e : G.Dart := ⟨(v₂, u), hadj⟩
    have hsc : M.rot.SameCycle d_prev e := M.sameCycle_of_fst_eq d_prev e rfl
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hmod : ∀ q r : ℕ, (M.rot ^ (deg * q + r)) d_prev = (M.rot ^ r) d_prev := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show deg * (q + 1) + r = deg + (deg * q + r) by ring, pow_add, Perm.mul_apply, ih]
        rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hrot_per]
    refine ⟨n % deg, Nat.mod_lt n hdeg_pos, ?_⟩
    have hdiv := hmod (n / deg) (n % deg)
    rw [Nat.div_add_mod] at hdiv
    rw [← hdiv, hn]
  have hrot_adj : ∀ i : ℕ, i + 1 < deg →
      G.Adj ((M.rot ^ i) d_prev).snd ((M.rot ^ (i + 1)) d_prev).snd := by
    intro i hi
    set ei := (M.rot ^ i) d_prev
    have hnot_out : ¬ M.SameFace ei.symm d_out := by
      intro hsf
      have hfp_sf : M.SameFace d_out (M.facePerm ei.symm) :=
        hsf.symm.trans ⟨1, by simp⟩
      have hfp_fst : (M.facePerm ei.symm).fst = d_prev.fst := by
        rw [M.facePerm_fst]; exact hrot_fst i
      have hfp_eq : M.facePerm ei.symm = d_prev :=
        M.eq_of_sameFace_of_fst_eq h2
          (hfp_sf.symm.trans ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩) hfp_fst
      have hei_symm : ei.symm = d_prev2 := M.facePerm.injective (hfp_eq.trans hfp_prev2.symm)
      have hei : ei = d_prev2.symm := by rw [← hei_symm]; rfl
      have hEq := hrot_inj i (deg - 1) (by omega) (by omega) (hei.trans hrot_last.symm)
      omega
    have htri_ei := htri ei.symm hnot_out
    have hfp1 : M.facePerm ei.symm = (M.rot ^ (i + 1)) d_prev := by
      rw [PlanarMap.facePerm_def, Perm.mul_apply, pow_succ', Perm.mul_apply]
      change M.rot ei.symm.symm = M.rot ei
      rfl
    set f := M.facePerm ((M.rot ^ (i + 1)) d_prev)
    have hf_fst : f.fst = ((M.rot ^ (i + 1)) d_prev).snd := M.facePerm_fst _
    have hf_snd : f.snd = ei.snd := by
      rw [← M.facePerm_fst f]
      have h3 : M.facePerm f = (M.facePerm ^ 3) ei.symm := by
        dsimp only [f]
        rw [← hfp1, show (M.facePerm ^ 3) ei.symm =
          M.facePerm (M.facePerm (M.facePerm ei.symm)) by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Perm.mul_apply,
            Perm.mul_apply]]
      rw [h3, htri_ei]; rfl
    exact (hf_fst ▸ hf_snd ▸ f.adj).symm
  have hrot_snd_inj : ∀ i j : ℕ, i < deg → j < deg →
      ((M.rot ^ i) d_prev).snd = ((M.rot ^ j) d_prev).snd → i = j := by
    intro i j hi hj hsnd
    apply hrot_inj i j hi hj
    apply Dart.ext; apply Prod.ext
    · rw [hrot_fst i, hrot_fst j]
    · exact hsnd
  have hrot_not_outer : ∀ i : ℕ, 0 < i → i + 1 < deg →
      ¬ onOuter M d_out ((M.rot ^ i) d_prev).snd := by
    intro i hi0 hi1 ⟨b, hb_sf, hb_fst⟩
    have hdprev_sf : M.SameFace d_out d_prev := ⟨((m - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    rcases hnochord d_prev b hdprev_sf hb_sf ((M.rot ^ i) d_prev) (hrot_fst i) hb_fst.symm with
      hs1 | hs2
    · have hEq := M.eq_of_sameFace_of_fst_eq h2 (hdprev_sf.symm.trans hs1) (hrot_fst i).symm
      have hi0' := hrot_inj 0 i (by omega) (by omega) hEq
      omega
    · have hfp_sf : M.SameFace d_out (M.facePerm ((M.rot ^ i) d_prev).symm) :=
        hs2.trans ⟨1, by simp⟩
      have hfp_fst : (M.facePerm ((M.rot ^ i) d_prev).symm).fst = d_prev.fst := by
        rw [M.facePerm_fst]; exact hrot_fst i
      have hfp_eq : M.facePerm ((M.rot ^ i) d_prev).symm = d_prev :=
        M.eq_of_sameFace_of_fst_eq h2 (hfp_sf.symm.trans hdprev_sf) hfp_fst
      have hei : (M.rot ^ i) d_prev = d_prev2.symm := by
        have hs : ((M.rot ^ i) d_prev).symm = d_prev2 :=
          M.facePerm.injective (hfp_eq.trans hfp_prev2.symm)
        rw [← hs]; rfl
      have hEq := hrot_inj i (deg - 1) (by omega) (by omega) (hei.trans hrot_last.symm)
      omega
  rw [isVertexConnected_two_iff_card]
  have hcard_compl : 3 ≤ Fintype.card ({v₂}ᶜ : Set V) := by
    have hV : 4 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
    have h1 : Fintype.card ({v₂}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [Fintype.card_of_subtype (Finset.univ.erase v₂) (by simp),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  refine ⟨hcard_compl, fun z ↦ ?_⟩
  let S : Set ({v₂}ᶜ : Set V) := {z}ᶜ
  have hz_ne_v₂ : z.val ≠ v₂ := z.property
  let liftS : ∀ w : V, w ≠ v₂ → w ≠ z.val → S := fun w hw1 hw2 ↦
    ⟨⟨w, hw1⟩, fun h ↦ hw2 (congrArg Subtype.val h)⟩
  have hpath_nbr : ∀ i j : ℕ, i ≤ j → j < deg →
      (∀ t : ℕ, i ≤ t → t ≤ j → ((M.rot ^ t) d_prev).snd ≠ z.val) →
      ∀ (hi_v : ((M.rot ^ i) d_prev).snd ≠ v₂) (hi_z : ((M.rot ^ i) d_prev).snd ≠ z.val)
        (hj_v : ((M.rot ^ j) d_prev).snd ≠ v₂) (hj_z : ((M.rot ^ j) d_prev).snd ≠ z.val),
      ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
        (liftS _ hi_v hi_z) (liftS _ hj_v hj_z) := by
    intro i j hij hjg havoid hi_v hi_z hj_v hj_z
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact .refl _
    | succ j ih =>
      by_cases hEq : i = j + 1
      · subst hEq; exact .refl _
      · have hj_v' : ((M.rot ^ j) d_prev).snd ≠ v₂ := by
          have h := ((M.rot ^ j) d_prev).adj.ne'
          rwa [hrot_fst j] at h
        have hj_z' : ((M.rot ^ j) d_prev).snd ≠ z.val := havoid j (by omega) (by omega)
        have hstep : ((G.induce ({v₂}ᶜ : Set V)).induce S).Adj
            (liftS _ hj_v' hj_z') (liftS _ hj_v hj_z) := hrot_adj j (by omega)
        exact (ih (by omega) (by omega) (fun t ht1 ht2 ↦ havoid t ht1 (by omega))
          hj_v' hj_z').trans hstep.reachable
  have hpath_out : ¬ onOuter M d_out z.val →
      ∀ (h1v : v₁ ≠ v₂) (h1z : v₁ ≠ z.val) (h3v : v₃ ≠ v₂) (h3z : v₃ ≠ z.val),
      ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
        (liftS v₁ h1v h1z) (liftS v₃ h3v h3z) := by
    intro hz_not h1v h1z h3v h3z
    have hseg : ∀ (k : ℕ) (hk : k ≤ m - 2),
        ∀ (hkv : c ⟨k, by omega⟩ ≠ v₂) (hkz : c ⟨k, by omega⟩ ≠ z.val),
        ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
          (liftS v₁ h1v h1z) (liftS (c ⟨k, by omega⟩) hkv hkz) := by
      intro k hk hkv hkz
      induction k with
      | zero => exact .refl _
      | succ k ih =>
        have hkv' : c ⟨k, by omega⟩ ≠ v₂ := fun heq ↦ by
          have hEq : (⟨k, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := hc_inj heq
          have : k = m - 1 := congrArg Fin.val hEq
          omega
        have hkz' : c ⟨k, by omega⟩ ≠ z.val := fun heq ↦
          hz_not ⟨(M.facePerm ^ k) d_out, ⟨(k : ℤ), by rw [zpow_natCast]⟩, heq⟩
        have hstep : ((G.induce ({v₂}ᶜ : Set V)).induce S).Adj
            (liftS (c ⟨k, by omega⟩) hkv' hkz') (liftS (c ⟨k + 1, by omega⟩) hkv hkz) := by
          have ha := hc_adj ⟨k, by omega⟩
          simpa [c, Nat.mod_eq_of_lt (show k + 1 < m by omega)] using ha
        exact (ih (by omega) hkv' hkz').trans hstep.reachable
    exact hseg (m - 2) le_rfl h3v h3z
  have hnbr_reach : ∀ (u w : V) (hu : G.Adj v₂ u) (hw : G.Adj v₂ w)
      (hu1 : u ≠ v₂) (hu2 : u ≠ z.val) (hw1 : w ≠ v₂) (hw2 : w ≠ z.val),
      ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
        (liftS u hu1 hu2) (liftS w hw1 hw2) := by
    intro u w hu hw hu1 hu2 hw1 hw2
    obtain ⟨iu, hiu, rfl⟩ := hnbr_idx u hu
    obtain ⟨iw, hiw, rfl⟩ := hnbr_idx w hw
    by_cases hz_nbr : ∃ iz : ℕ, 0 < iz ∧ iz + 1 < deg ∧ ((M.rot ^ iz) d_prev).snd = z.val
    · obtain ⟨iz, hiz0, hiz1, hiz_eq⟩ := hz_nbr
      have hz_not_out : ¬ onOuter M d_out z.val := hiz_eq ▸ hrot_not_outer iz hiz0 hiz1
      have h0v : ((M.rot ^ 0) d_prev).snd ≠ v₂ := by simpa [hv₁_eq] using d_prev.adj.ne'
      have h0z : ((M.rot ^ 0) d_prev).snd ≠ z.val := fun h ↦ by
        rw [pow_zero, Perm.one_apply, hv₁_eq] at h
        exact hz_not_out (h ▸ onOuter_fst M d_out)
      have hlv : ((M.rot ^ (deg - 1)) d_prev).snd ≠ v₂ := by
        rw [hrot_last]
        exact hv₂_eq_snd ▸ d_prev2.adj.ne
      have hlz : ((M.rot ^ (deg - 1)) d_prev).snd ≠ z.val := fun h ↦ by
        rw [hrot_last] at h
        exact hz_not_out ⟨d_prev2, ⟨((m - 2 : ℕ) : ℤ), by rw [zpow_natCast]⟩, h⟩
      have h0l : ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
          (liftS ((M.rot ^ 0) d_prev).snd h0v h0z)
          (liftS ((M.rot ^ (deg - 1)) d_prev).snd hlv hlz) := by
        have h1 : ((M.rot ^ 0) d_prev).snd = v₁ := hv₁_eq
        have h3 : ((M.rot ^ (deg - 1)) d_prev).snd = v₃ := by rw [hrot_last]; rfl
        have hr := hpath_out hz_not_out (h1 ▸ h0v) (h1 ▸ h0z) (h3 ▸ hlv) (h3 ▸ hlz)
        convert hr using 1 <;> (apply Subtype.ext; apply Subtype.ext; assumption)
      have hto0 : ∀ (i : ℕ) (hi : i < deg)
          (hiv : ((M.rot ^ i) d_prev).snd ≠ v₂) (hiz : ((M.rot ^ i) d_prev).snd ≠ z.val),
          ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
            (liftS _ hiv hiz) (liftS ((M.rot ^ 0) d_prev).snd h0v h0z) := by
        intro i hi hiv hiz
        have hine : i ≠ iz := fun h ↦ hiz (h ▸ hiz_eq)
        rcases lt_or_gt_of_ne hine with hlt | hgt
        · exact (hpath_nbr 0 i (by omega) hi
            (fun t _ ht2 heq ↦ by
              have := hrot_snd_inj t iz (by omega) (by omega) (heq.trans hiz_eq.symm)
              omega)
            h0v h0z hiv hiz).symm
        · exact (hpath_nbr i (deg - 1) (by omega) (by omega)
            (fun t ht1 _ heq ↦ by
              have := hrot_snd_inj t iz (by omega) (by omega) (heq.trans hiz_eq.symm)
              omega)
            hiv hiz hlv hlz).trans h0l.symm
      exact (hto0 iu hiu hu1 hu2).trans (hto0 iw hiw hw1 hw2).symm
    · push Not at hz_nbr
      have havoid_pair : ∀ (a b : ℕ), a ≤ b → b < deg →
          ((M.rot ^ a) d_prev).snd ≠ z.val → ((M.rot ^ b) d_prev).snd ≠ z.val →
          ∀ t : ℕ, a ≤ t → t ≤ b → ((M.rot ^ t) d_prev).snd ≠ z.val := by
        intro a b hab hb ha hb_z t ht1 ht2
        by_cases ht0 : t = 0
        · have : a = 0 := by omega
          subst ht0; subst this; exact ha
        · by_cases htl : t = deg - 1
          · have : b = deg - 1 := by omega
            subst htl; subst this; exact hb_z
          · exact hz_nbr t (by omega) (by omega)
      rcases le_total iu iw with hle | hle
      · exact hpath_nbr iu iw hle hiw (havoid_pair iu iw hle hiw hu2 hw2) hu1 hu2 hw1 hw2
      · exact (hpath_nbr iw iu hle hiu
          (havoid_pair iw iu hle hiu hw2 hu2) hw1 hw2 hu1 hu2).symm
  have hnonempty : Nonempty S := by
    have hlt : 1 < Fintype.card ({v₂}ᶜ : Set V) := by omega
    have hcardS : 0 < Fintype.card S := by
      have h1 : Fintype.card S = Fintype.card ({v₂}ᶜ : Set V) - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp [S]),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    exact Fintype.card_pos_iff.mp hcardS
  rw [connected_iff]
  refine ⟨fun a b ↦ ?_, hnonempty⟩
  have hconn_z := ((isVertexConnected_two_iff_card G).mp h2).2 z.val
  have ha_z : a.val.val ∈ ({z.val}ᶜ : Set V) := fun h ↦ a.property (Subtype.ext h)
  have hb_z : b.val.val ∈ ({z.val}ᶜ : Set V) := fun h ↦ b.property (Subtype.ext h)
  obtain ⟨p⟩ := hconn_z.preconnected ⟨a.val.val, ha_z⟩ ⟨b.val.val, hb_z⟩
  have hwalk : ∀ (len : ℕ) {x y : ({z.val}ᶜ : Set V)}
      (q : (G.induce ({z.val}ᶜ : Set V)).Walk x y), q.length = len →
      ∀ (hx : x.val ≠ v₂) (hy : y.val ≠ v₂),
      ((G.induce ({v₂}ᶜ : Set V)).induce S).Reachable
        (liftS x.val hx x.property) (liftS y.val hy y.property) := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro x y q hlen hx hy
      cases q with
      | nil => exact .refl _
      | @cons _ w _ hxw q' =>
        by_cases hwv : w.val = v₂
        · cases q' with
          | nil => exact (hy hwv).elim
          | @cons _ w' _ hww' q'' =>
            have hw'v : w'.val ≠ v₂ := by
              rw [← hwv]; exact (show G.Adj w.val w'.val from hww').ne'
            have h1 : G.Adj v₂ x.val := by rw [← hwv]; exact hxw.symm
            have h2' : G.Adj v₂ w'.val := by rw [← hwv]; exact hww'
            have hdetour := hnbr_reach x.val w'.val h1 h2' hx x.property hw'v w'.property
            have hrest := ih q''.length (by simp [← hlen]) q'' rfl hw'v hy
            exact hdetour.trans hrest
        · have hstep : ((G.induce ({v₂}ᶜ : Set V)).induce S).Adj
              (liftS x.val hx x.property) (liftS w.val hwv w.property) := hxw
          have hrest := ih q'.length (by simp [← hlen]) q' rfl hwv hy
          exact hstep.reachable.trans hrest
  exact hwalk p.length p rfl a.val.property b.val.property

/-- Deleting `v₂ := (M.facePerm⁻¹ d_out).fst` from a `2`-connected near-triangulation `M` turns
precisely `M`'s outer vertices and neighbors of `v₂` into the new outer face, while preserving
all remaining interior faces as triangles. -/
theorem deleteVertex_outer_char [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart)
    (htri : ∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) :
    let d_prev := M.facePerm⁻¹ d_out
    let v₂ := d_prev.fst
    let M' := M.deleteVertex h2 v₂
    let hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := d_prev) rfl
    let d_out' := dartLiftCompl v₂ (M.facePerm d_prev) hdisj.1 hdisj.2
    d_out'.fst.val = d_out.fst ∧ d_out'.snd.val = d_out.snd ∧
    (∀ u : ({v₂}ᶜ : Set V),
      onOuter M' d_out' u ↔ onOuter M d_out u.val ∨ G.Adj v₂ u.val) ∧
    (∀ d : (G.induce ({v₂}ᶜ : Set V)).Dart,
      ¬ M'.SameFace d d_out' → (M'.facePerm ^ 3) d = d) := by
  let _ : Finite G.Dart := M.finite_dart
  intro d_prev v₂ M' hdisj d_out'
  have hfp_prev : M.facePerm d_prev = d_out := Equiv.apply_symm_apply M.facePerm d_out
  have hsf_prev : M.SameFace d_out d_prev :=
    M.sameFace_symm ⟨1, by rw [zpow_one]; exact hfp_prev⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (M.facePerm d_prev).fst = d_out.fst; rw [hfp_prev]
  · change (M.facePerm d_prev).snd = d_out.snd; rw [hfp_prev]
  · intro u
    constructor
    · rintro ⟨d, hsf, rfl⟩
      obtain ⟨e', he'_fst, hde'⟩ :=
        (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mp hsf
      by_cases hout : M.SameFace e' d_out
      · left
        exact ⟨dartInclCompl v₂ d, hout.symm.trans hde'.symm, rfl⟩
      · right
        have htri_e' := htri e' hout
        obtain ⟨k, hk⟩ := hde'.symm.exists_nat_pow_eq
        have hmod : ∀ q r : ℕ, (M.facePerm ^ (3 * q + r)) e' = (M.facePerm ^ r) e' := by
          intro q r
          induction q with
          | zero => simp
          | succ q ih =>
            rw [show 3 * (q + 1) + r = 3 + (3 * q + r) by ring, pow_add, Perm.mul_apply, ih]
            rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, htri_e']
        have hdiv := hmod (k / 3) (k % 3)
        rw [Nat.div_add_mod, hk] at hdiv
        have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2_
        · rw [h0, pow_zero, Perm.one_apply] at hdiv
          have hfst : d.fst.val = v₂ := by
            change (dartInclCompl v₂ d).fst = v₂; rw [hdiv, he'_fst]
          exact (d.fst.property hfst).elim
        · rw [h1, pow_one] at hdiv
          have hfst : d.fst.val = e'.snd := by
            change (dartInclCompl v₂ d).fst = e'.snd; rw [hdiv, M.facePerm_fst]
          rw [hfst]
          change G.Adj d_prev.fst e'.snd
          rw [← he'_fst]; exact e'.adj
        · rw [h2_] at hdiv
          have hsnd : d.snd.val = v₂ := by
            change (dartInclCompl v₂ d).snd = v₂
            rw [hdiv, ← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', htri_e', he'_fst]
          exact (d.snd.property hsnd).elim
    · rintro (⟨d₀, hsf₀, hfst₀⟩ | hadj)
      · by_cases hsnd_v₂ : d₀.snd = v₂
        · have hadj' : G.Adj v₂ u.val := by
            have h := d₀.adj.symm
            rwa [hsnd_v₂, hfst₀] at h
          let e' : G.Dart := ⟨(v₂, u.val), hadj'⟩
          have hdisj' := M.facePerm_disjoint_of_fst_eq h2 (e := e') rfl
          let d := dartLiftCompl v₂ (M.facePerm e') hdisj'.1 hdisj'.2
          refine ⟨d, ?_, ?_⟩
          · refine (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mpr ⟨e', rfl, ?_⟩
            change M.SameFace (M.facePerm e') e'
            exact M.sameFace_symm ⟨1, by simp⟩
          · apply Subtype.ext
            change (M.facePerm e').fst = u.val
            rw [M.facePerm_fst]
        · let d := dartLiftCompl v₂ d₀ (hfst₀.symm ▸ u.property) hsnd_v₂
          refine ⟨d, ?_, Subtype.ext hfst₀⟩
          refine (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mpr ⟨d_prev, rfl, ?_⟩
          change M.SameFace d₀ d_prev
          exact hsf₀.symm.trans hsf_prev
      · let e' : G.Dart := ⟨(v₂, u.val), hadj⟩
        have hdisj' := M.facePerm_disjoint_of_fst_eq h2 (e := e') rfl
        let d := dartLiftCompl v₂ (M.facePerm e') hdisj'.1 hdisj'.2
        refine ⟨d, ?_, ?_⟩
        · refine (M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mpr ⟨e', rfl, ?_⟩
          change M.SameFace (M.facePerm e') e'
          exact M.sameFace_symm ⟨1, by simp⟩
        · apply Subtype.ext
          change (M.facePerm e').fst = u.val
          rw [M.facePerm_fst]
  · intro d hnot
    have hnonV : ∀ e' : G.Dart, M.SameFace (dartInclCompl v₂ d) e' → e'.fst ≠ v₂ := by
      intro e' hsf he'
      exact hnot
        ((M.deleteVertex_mem_merged_iff h2 (e := d_prev) rfl d).mpr ⟨e', he', hsf⟩).symm
    have hnot_out : ¬ M.SameFace (dartInclCompl v₂ d) d_out := fun hsf ↦
      hnonV d_prev (hsf.trans hsf_prev) rfl
    apply dartInclCompl_injective v₂
    rw [M.deleteVertex_pow_facePerm_of_not_incident h2 hnonV 3]
    exact htri (dartInclCompl v₂ d) hnot_out

end ThomassenHelpers

end SimpleGraph
