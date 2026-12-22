/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.CutComplex

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Combinatorial Surface Cutting and Disc Capping Along Disjoint Simple Cycles

This module completes the combinatorial surface-cutting and disc-capping theorem for a closed
2-cell surface embedding `Φ : G.SurfaceEmbedding` and a finite family of pairwise vertex-disjoint
homologically independent simple cycles `cyc : ∀ i, G.Walk (base i) (base i)`.

Building on the cut-and-cap polygonal complex `CycleCut.capComplex` from
`PaperLib.Combinatorics.SurfaceEmbedding.CutComplex`, we establish:

1. **Connectedness (`CycleCut.cutGraph_connected`)**: homological independence of `cyc` in `Φ`
   implies that the cut one-skeleton `K.cutGraph` is connected, upgrading `K.capComplex` to a
   closed `TauCeti.SurfaceModel`.
2. **Boundary-component count (`CycleCut.card_le_natCard_BComp`,
   `CycleCut.two_mul_card_eq_natCard_BComp`)**: the number `b = Nat.card K.BComp` of boundary
   circles satisfies `Fintype.card ι ≤ b` in general and `2 * Fintype.card ι = b` whenever
   `Φ.IsOrientable`.
3. **Capped surface model (`exists_capped_model_of_isHomologicallyIndependent`)**: packaging the
   closed `TauCeti.SurfaceModel` `S_cap` with `S_cap.eulerChar = Φ.eulerChar + b`.

## Main declarations

* `SimpleGraph.SurfaceEmbedding.CycleCut.cutGraph_connected`.
* `SimpleGraph.SurfaceEmbedding.CycleCut.card_le_natCard_BComp`,
  `SimpleGraph.SurfaceEmbedding.CycleCut.two_mul_card_eq_natCard_BComp`.
* `SimpleGraph.SurfaceEmbedding.exists_capped_model_of_isHomologicallyIndependent`.
-/

public section

universe u w

namespace SimpleGraph.SurfaceEmbedding

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

namespace CycleCut

variable {V : Type u} {G : SimpleGraph V} {Φ : G.SurfaceEmbedding.{u, w}}
variable {ι : Type*} [Fintype ι] {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
variable (K : CycleCut Φ base cyc)

/-! ### Connectedness of the Cut One-Skeleton Under Homological Independence -/

/-- When the cut cycle family is homologically independent in `Φ`, the cut graph `K.cutGraph` is
connected. -/
theorem cutGraph_connected (hhom : Φ.IsHomologicallyIndependent base cyc) :
    K.cutGraph.Connected := by
  classical
  let S := Φ.toSurfaceModel
  let _ : Quiver K.cutGraph.V := K.cutGraph.toQuiver
  obtain ⟨⟨v₀⟩, hpreG⟩ := G.toSerreGraph.connected_iff.mp Φ.connected
  let u₀ : K.cutGraph.V := if h : v₀ ∈ K.cv then .inr (⟨v₀, h⟩, true) else .inl ⟨v₀, h⟩
  refine K.cutGraph.connected_iff.mpr
    ⟨⟨u₀⟩, K.cutGraph.preconnected_of_forall_nonempty_path u₀ ?_⟩
  let C : Set K.cutGraph.V := {u | Nonempty (K.cutGraph.Path u₀ u)}
  have hC_edge : ∀ e : K.cutGraph.E, K.cutGraph.src e ∈ C ↔ K.cutGraph.tgt e ∈ C := fun e ↦
    ⟨fun ⟨p⟩ ↦ ⟨p.comp (K.cutGraph.dart e).toPath⟩,
     fun ⟨p⟩ ↦
       have hrev : Quiver.Hom (K.cutGraph.tgt e) (K.cutGraph.src e) :=
         ⟨K.cutGraph.rev e, rfl, K.cutGraph.tgt_rev e⟩
       ⟨p.comp hrev.toPath⟩⟩
  have hC_face : ∀ (f : Φ.Face) (k₁ k₂ : Fin (Φ.sides f)),
      K.vOfCorner ⟨f, k₁⟩ ∈ C ↔ K.vOfCorner ⟨f, k₂⟩ ∈ C := by
    intro f k₁ k₂
    have hstep : ∀ (m : ℕ) (k : Fin (Φ.sides f)),
        K.vOfCorner ⟨f, k⟩ ∈ C ↔ K.vOfCorner ⟨f, ((finRotate (Φ.sides f)) ^ m) k⟩ ∈ C := by
      intro m; induction m with
      | zero => intro k; simp
      | succ m ih =>
        intro k; rw [pow_succ', Equiv.Perm.mul_apply]; refine (ih k).trans ?_
        have h := hC_edge (K.liftOut ⟨f, ((finRotate (Φ.sides f)) ^ m) k⟩)
        rwa [K.liftOut_src, K.liftOut_tgt, Φ.toSurfaceModel.nextCorner_def] at h
    have hn : 0 < Φ.sides f := Φ.sides_pos f
    have h1 : ∀ (m : ℕ) (x : Fin (Φ.sides f)),
        (((finRotate (Φ.sides f)) ^ m) x : ℕ) = (x.val + m) % Φ.sides f := by
      intro m; induction m with
      | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
      | succ m ih =>
        intro x; rw [pow_succ', Equiv.Perm.mul_apply]
        have _ : NeZero (Φ.sides f) := ⟨hn.ne'⟩
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ih x,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hrot : ((finRotate (Φ.sides f)) ^ ((Φ.sides f - k₁.val) + k₂.val)) k₁ = k₂ := by
      ext; rw [h1, show k₁.val + (Φ.sides f - k₁.val + k₂.val) = Φ.sides f + k₂.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt k₂.isLt]
    rw [← hrot]; exact hstep _ k₁
  let Ψ : Set Φ.Face := {f | K.vOfCorner ⟨f, ⟨0, Φ.sides_pos f⟩⟩ ∈ C}
  have hc_Ψ_iff : ∀ c : S.Corner, (c.1 : Φ.Face) ∈ Ψ ↔ K.vOfCorner c ∈ C := fun ⟨f, k⟩ ↦
    hC_face f ⟨0, Φ.sides_pos f⟩ k
  have hsum_sub_CE : Φ.faceSumEdges Ψ ⊆ K.ce := by
    intro e he
    by_contra hnotCE
    obtain ⟨_, c₁, c₂, h1, h2, hΨ1, hΨ2⟩ := (Φ.mem_faceSumEdges_iff_exists_corners).mp he
    have hnot1 : (S.outgoing c₁).edge ∉ K.ce := h1.symm ▸ hnotCE
    have hnot2 : (S.outgoing c₂).edge ∉ K.ce := h2.symm ▸ hnotCE
    have hC1 : K.vOfCorner c₁ ∈ C := (hc_Ψ_iff c₁).mp hΨ1
    have hC2 : K.vOfCorner c₂ ∉ C := fun h ↦ hΨ2 ((hc_Ψ_iff c₂).mpr h)
    have hpair : s((S.outgoing c₁).fst, (S.outgoing c₁).snd) =
        s((S.outgoing c₂).fst, (S.outgoing c₂).snd) := h1.trans h2.symm
    rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hd_eq : (S.outgoing c₁ : G.Dart) = S.outgoing c₂ := Dart.ext _ _ (Prod.ext ha hb)
      have hlift_eq : K.liftOut c₁ = K.liftOut c₂ := by
        rw [K.liftOut_of_notMem hnot1, K.liftOut_of_notMem hnot2]
        exact congrArg Sum.inl (Subtype.ext hd_eq)
      have hv_eq : K.vOfCorner c₁ = K.vOfCorner c₂ :=
        (K.liftOut_src c₁).symm.trans ((congrArg K.cutGraph.src hlift_eq).trans (K.liftOut_src c₂))
      exact hC2 (hv_eq ▸ hC1)
    · have hd_eq : (S.outgoing c₁ : G.Dart) = (S.outgoing c₂ : G.Dart).symm :=
        Dart.ext _ _ (Prod.ext ha hb)
      have hlift_eq : K.liftOut c₁ = K.cutGraph.rev (K.liftOut c₂) := by
        rw [K.liftOut_of_notMem hnot1, K.liftOut_of_notMem hnot2]
        exact congrArg Sum.inl (Subtype.ext hd_eq)
      have h1' : K.cutGraph.src (K.liftOut c₁) ∈ C := (K.liftOut_src c₁).symm ▸ hC1
      rw [hlift_eq] at h1'
      have h2' : K.cutGraph.src (K.liftOut c₂) ∈ C := (hC_edge (K.liftOut c₂)).mpr h1'
      exact hC2 ((K.liftOut_src c₂) ▸ h2')
  have hcycle_const : ∀ (i : ι) (e₁ e₂ : Sym2 V),
      e₁ ∈ (cyc i).edges → e₂ ∈ (cyc i).edges →
      (e₁ ∈ Φ.faceSumEdges Ψ ↔ e₂ ∈ Φ.faceSumEdges Ψ) := by
    have hedge_vert_iff : ∀ (i : ι) (e : Sym2 V) (he : e ∈ (cyc i).edges) (v : V) (hv : v ∈ e),
        let hvCV : v ∈ K.cv :=
          mem_cycleFamilyVertices_iff.mpr ⟨i, trivial, (cyc i).mem_support_of_mem_edges he hv⟩
        e ∈ Φ.faceSumEdges Ψ ↔
          ¬ ((.inr (⟨v, hvCV⟩, false) : K.cutGraph.V) ∈ C ↔
            (.inr (⟨v, hvCV⟩, true) : K.cutGraph.V) ∈ C) := by
      intro i e he v hv hvCV
      have heG : e ∈ G.edgeSet := Walk.edges_subset_edgeSet (cyc i) he
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      have hadj : G.Adj v w := G.mem_edgeSet.mp heG
      let d : G.Dart := ⟨(v, w), hadj⟩
      have hd_CE : d.edge ∈ K.ce := mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, he⟩
      have hex_side : ∀ s : Bool, ∃ c : S.Corner,
          (S.outgoing c).edge = s(v, w) ∧
          ((c.1 : Φ.Face) ∈ Ψ ↔ (.inr (⟨v, hvCV⟩, s) : K.cutGraph.V) ∈ C) := by
        intro s
        have hcard1 : Nat.card {e' : (S.vertexLink v).E //
            (S.vertexLink v).src e' = ⟨d, rfl⟩ ∧ K.side ⟨v, hvCV⟩ e'.1 = s} = 1 := by
          rcases K.germ_eq_or ⟨v, hvCV⟩ d rfl hd_CE with hA | hB
          · have hEq : (⟨d, rfl⟩ : (S.vertexLink v).V) = K.germA ⟨v, hvCV⟩ := Subtype.ext hA
            rw [hEq]; exact K.card_germA_side ⟨v, hvCV⟩ s
          · have hEq : (⟨d, rfl⟩ : (S.vertexLink v).V) = K.germB ⟨v, hvCV⟩ := Subtype.ext hB
            rw [hEq]; exact K.card_germB_side ⟨v, hvCV⟩ s
        obtain ⟨⟨⟨⟨c, hc⟩, false | true⟩, hsrc, hside⟩, _⟩ :=
          Nat.card_eq_one_iff_exists.mp hcard1
        · refine ⟨S.prevCorner c, ?_, ?_⟩
          · have h1 : (S.incoming c : G.Dart).symm = d :=
              (S.vertexLink_src_false ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc)
            let di : G.Dart := S.incoming c
            have hinc : (S.outgoing (S.prevCorner c) : G.Dart) = di :=
              (S.incoming_eq_outgoing_prevCorner c).symm
            rw [hinc, ← di.edge_symm]
            exact congrArg Dart.edge h1
          · rw [S.prevCorner_fst, hc_Ψ_iff c, K.vOfCorner_of_mem (v := ⟨v, hvCV⟩) hc, hside]
        · refine ⟨c, ?_, ?_⟩
          · have h1 : S.outgoing c = d :=
              (S.vertexLink_src_true ⟨c, hc⟩).symm.trans (congrArg Subtype.val hsrc)
            exact congrArg Dart.edge h1
          · rw [hc_Ψ_iff c, K.vOfCorner_of_mem (v := ⟨v, hvCV⟩) hc, hside]
      obtain ⟨cF, hcF_e, hcF_iff⟩ := hex_side false
      obtain ⟨cT, hcT_e, hcT_iff⟩ := hex_side true
      have hall_c : ∀ c : S.Corner, (S.outgoing c).edge = s(v, w) →
          ((c.1 : Φ.Face) ∈ Ψ ↔ (.inr (⟨v, hvCV⟩, false) : K.cutGraph.V) ∈ C) ∨
          ((c.1 : Φ.Face) ∈ Ψ ↔ (.inr (⟨v, hvCV⟩, true) : K.cutGraph.V) ∈ C) := by
        intro c hc
        have hpair : s((S.outgoing c).fst, (S.outgoing c).snd) = s(v, w) := hc
        rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hcv : S.cornerVertex c = v := (S.src_outgoing c).symm.trans h1
          rw [hc_Ψ_iff c, K.vOfCorner_of_mem (v := ⟨v, hvCV⟩) hcv]
          cases K.side ⟨v, hvCV⟩ ⟨c, hcv⟩
          · exact .inl Iff.rfl
          · exact .inr Iff.rfl
        · have hnc : S.cornerVertex (S.nextCorner c) = v := (S.tgt_outgoing c).symm.trans h2
          rw [← S.nextCorner_fst c, hc_Ψ_iff (S.nextCorner c),
            K.vOfCorner_of_mem (v := ⟨v, hvCV⟩) hnc]
          cases K.side ⟨v, hvCV⟩ ⟨S.nextCorner c, hnc⟩
          · exact .inl Iff.rfl
          · exact .inr Iff.rfl
      rw [Φ.mem_faceSumEdges_iff_exists_corners]
      constructor
      · rintro ⟨_, c₁, c₂, h1, h2, hΨ1, hΨ2⟩ hsame
        rcases hall_c c₁ h1 with ha | ha <;> rcases hall_c c₂ h2 with hb | hb
        · exact hΨ2 (hb.mpr (ha.mp hΨ1))
        · exact hΨ2 (hb.mpr (hsame.mp (ha.mp hΨ1)))
        · exact hΨ2 (hb.mpr (hsame.mpr (ha.mp hΨ1)))
        · exact hΨ2 (hb.mpr (ha.mp hΨ1))
      · intro hdiff
        refine ⟨heG, ?_⟩
        by_cases hF : (.inr (⟨v, hvCV⟩, false) : K.cutGraph.V) ∈ C
        · have hT : (.inr (⟨v, hvCV⟩, true) : K.cutGraph.V) ∉ C :=
            fun h ↦ hdiff ⟨fun _ ↦ h, fun _ ↦ hF⟩
          exact ⟨cF, cT, hcF_e, hcT_e, hcF_iff.mpr hF, mt hcT_iff.mp hT⟩
        · have hT : (.inr (⟨v, hvCV⟩, true) : K.cutGraph.V) ∈ C := by
            by_contra hT; exact hdiff ⟨fun h ↦ (hF h).elim, fun h ↦ (hT h).elim⟩
          exact ⟨cT, cF, hcT_e, hcF_e, hcT_iff.mpr hT, mt hcF_iff.mp hF⟩
    intro i e₁ e₂ he₁ he₂
    have hlen_d : (cyc i).darts.length = (cyc i).length := Walk.length_darts (cyc i)
    have hlen_pos : 0 < (cyc i).length := by have := (K.isCycle i).three_le_length; omega
    have hstep_m : ∀ (m : ℕ) (hm : m < (cyc i).length),
        ((cyc i).darts[0]'(by omega)).edge ∈ Φ.faceSumEdges Ψ ↔
          ((cyc i).darts[m]'(by omega)).edge ∈ Φ.faceSumEdges Ψ := by
      intro m
      induction m with
      | zero => intro _; exact Iff.rfl
      | succ m ih =>
        intro hm
        refine (ih (by omega)).trans ?_
        set w := (cyc i).getVert (m + 1)
        have hw1 : w ∈ ((cyc i).darts[m]'(by omega)).edge := by
          have hsnd : ((cyc i).darts[m]'(by omega)).snd = w :=
            congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert m (by omega))
          rw [← hsnd]; exact Sym2.mem_mk_right _ _
        have hw2 : w ∈ ((cyc i).darts[m + 1]'(by omega)).edge := by
          have hfst : ((cyc i).darts[m + 1]'(by omega)).fst = w :=
            congrArg (fun d : G.Dart ↦ d.fst) (Walk.darts_getElem_eq_getVert (m + 1) (by omega))
          rw [← hfst]; exact Sym2.mem_mk_left _ _
        have hm1 : ((cyc i).darts[m]'(by omega)).edge ∈ (cyc i).edges := by
          rw [Walk.edges, List.mem_map]; exact ⟨_, List.getElem_mem _, rfl⟩
        have hm2 : ((cyc i).darts[m + 1]'(by omega)).edge ∈ (cyc i).edges := by
          rw [Walk.edges, List.mem_map]; exact ⟨_, List.getElem_mem _, rfl⟩
        exact (hedge_vert_iff i _ hm1 w hw1).trans (hedge_vert_iff i _ hm2 w hw2).symm
    rw [Walk.edges, List.mem_map] at he₁ he₂
    obtain ⟨d₁', hd₁', rfl⟩ := he₁
    obtain ⟨d₂', hd₂', rfl⟩ := he₂
    obtain ⟨m₁, hm₁, rfl⟩ := List.mem_iff_getElem.mp hd₁'
    obtain ⟨m₂, hm₂, rfl⟩ := List.mem_iff_getElem.mp hd₂'
    exact (hstep_m m₁ (by omega)).symm.trans (hstep_m m₂ (by omega))
  let S_sep : Set ι := {i : ι | ∃ e ∈ (cyc i).edges, e ∈ Φ.faceSumEdges Ψ}
  have hsum_eq : Φ.faceSumEdges Ψ = cycleFamilyEdges base cyc S_sep := by
    ext e
    constructor
    · intro he
      obtain ⟨i, _, hi⟩ := mem_cycleFamilyEdges_iff.mp (hsum_sub_CE he)
      exact mem_cycleFamilyEdges_iff.mpr ⟨i, ⟨e, hi, he⟩, hi⟩
    · intro he
      obtain ⟨i, ⟨e', he'i, he'sum⟩, hei⟩ := mem_cycleFamilyEdges_iff.mp he
      exact (hcycle_const i e' e he'i hei).mp he'sum
  have hS_empty : S_sep = ∅ := by
    by_contra hne
    exact (Φ.isHomologicallyIndependent_iff base cyc).mp hhom S_sep
      ((Φ.isSurfaceSeparating_iff base cyc S_sep).mpr
        ⟨Set.ne_empty_iff_nonempty.mp hne, Ψ, hsum_eq⟩)
  have hsum_empty : Φ.faceSumEdges Ψ = ∅ := by rw [hsum_eq, hS_empty, cycleFamilyEdges_empty]
  have hsame_Ψ_edge : ∀ c₁ c₂ : S.Corner,
      (S.outgoing c₁).edge = (S.outgoing c₂).edge →
        ((c₁.1 : Φ.Face) ∈ Ψ ↔ (c₂.1 : Φ.Face) ∈ Ψ) := by
    intro c₁ c₂ heq
    constructor <;> intro hmem
    · by_contra hnot
      have h := (Φ.mem_faceSumEdges_iff_exists_corners).mpr
        ⟨(S.outgoing c₁).edge_mem, c₁, c₂, rfl, heq.symm, hmem, hnot⟩
      rw [hsum_empty] at h; exact h
    · by_contra hnot
      have h := (Φ.mem_faceSumEdges_iff_exists_corners).mpr
        ⟨(S.outgoing c₁).edge_mem, c₂, c₁, heq.symm, rfl, hmem, hnot⟩
      rw [hsum_empty] at h; exact h
  have hsame_Ψ_vert : ∀ (v : V) (c₁ c₂ : S.Corner),
      S.cornerVertex c₁ = v → S.cornerVertex c₂ = v →
      ((c₁.1 : Φ.Face) ∈ Ψ ↔ (c₂.1 : Φ.Face) ∈ Ψ) := by
    intro v c₁ c₂ hc₁ hc₂
    obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
    obtain ⟨-, hpre⟩ := (S.vertexLink v).connected_iff.mp hconn
    obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp hpre
      ⟨S.outgoing c₁, (S.src_outgoing c₁).trans hc₁⟩
      ⟨S.outgoing c₂, (S.src_outgoing c₂).trans hc₂⟩
    have hlink : ∀ {x y : (S.vertexLink v).V} (q : (S.vertexLink v).Path x y)
        (cx cy : S.Corner), (S.outgoing cx).edge = (x.val : G.Dart).edge →
        (S.outgoing cy).edge = (y.val : G.Dart).edge →
        ((cx.1 : Φ.Face) ∈ Ψ ↔ (cy.1 : Φ.Face) ∈ Ψ) := by
      intro x y q
      induction q with
      | nil => intro cx cy hx hy; exact hsame_Ψ_edge cx cy (hx.trans hy.symm)
      | @cons m n q d ih =>
        intro cx cy hx hy
        obtain ⟨⟨⟨k, hk⟩, b0⟩, hsrc, htgt⟩ := d
        cases b0
        · have hsrc' : (S.incoming k : G.Dart).symm = m.val :=
            (S.vertexLink_src_false ⟨k, hk⟩).symm.trans (congrArg Subtype.val hsrc)
          have htgt' : (S.outgoing k : G.Dart) = n.val :=
            (S.vertexLink_src_true ⟨k, hk⟩).symm.trans (congrArg Subtype.val htgt)
          have hm : (S.outgoing (S.prevCorner k)).edge = (m.val : G.Dart).edge := by
            let di : G.Dart := S.incoming k
            have hinc : (S.outgoing (S.prevCorner k) : G.Dart) = di :=
              (S.incoming_eq_outgoing_prevCorner k).symm
            rw [hinc, ← di.edge_symm]; exact congrArg Dart.edge hsrc'
          have h1 := ih cx (S.prevCorner k) hx hm
          rw [S.prevCorner_fst] at h1
          exact h1.trans (hsame_Ψ_edge k cy ((congrArg Dart.edge htgt').trans hy.symm))
        · have hsrc' : (S.outgoing k : G.Dart) = m.val :=
            (S.vertexLink_src_true ⟨k, hk⟩).symm.trans (congrArg Subtype.val hsrc)
          have htgt' : (S.incoming k : G.Dart).symm = n.val :=
            (S.vertexLink_src_false ⟨k, hk⟩).symm.trans (congrArg Subtype.val htgt)
          have hn : (S.outgoing (S.prevCorner k)).edge = (n.val : G.Dart).edge := by
            let di : G.Dart := S.incoming k
            have hinc : (S.outgoing (S.prevCorner k) : G.Dart) = di :=
              (S.incoming_eq_outgoing_prevCorner k).symm
            rw [hinc, ← di.edge_symm]; exact congrArg Dart.edge htgt'
          have h2 := hsame_Ψ_edge (S.prevCorner k) cy (hn.trans hy.symm)
          rw [S.prevCorner_fst] at h2
          exact (ih cx k hx (congrArg Dart.edge hsrc')).trans h2
    exact hlink p c₁ c₂ rfl rfl
  have hsame_Ψ_all : ∀ c₁ c₂ : S.Corner, (c₁.1 : Φ.Face) ∈ Ψ ↔ (c₂.1 : Φ.Face) ∈ Ψ := by
    intro c₁ c₂
    obtain ⟨p⟩ := G.toSerreGraph.preconnected_iff.mp hpreG (S.cornerVertex c₁) (S.cornerVertex c₂)
    have hwalk : ∀ {a b : V} (q : G.toSerreGraph.Path a b) (ca cb : S.Corner),
        S.cornerVertex ca = a → S.cornerVertex cb = b →
        ((ca.1 : Φ.Face) ∈ Ψ ↔ (cb.1 : Φ.Face) ∈ Ψ) := by
      intro a b q
      induction q with
      | nil => intro ca cb ha hb; exact hsame_Ψ_vert a ca cb ha hb
      | @cons x y q d ih =>
        intro ca cb ha hb
        obtain ⟨cd, hcd | hcd⟩ := S.exists_outgoing_eq d.val
        · have hcd_x : S.cornerVertex cd = x := (S.src_outgoing cd).symm.trans (hcd ▸ d.property.1)
          have hcdn_y : S.cornerVertex (S.nextCorner cd) = y :=
            (S.tgt_outgoing cd).symm.trans (hcd ▸ d.property.2)
          have h1 := ih ca cd ha hcd_x
          have h2 := hsame_Ψ_vert y (S.nextCorner cd) cb hcdn_y hb
          rw [S.nextCorner_fst] at h2
          exact h1.trans h2
        · have hcd_y : S.cornerVertex cd = y := by
            rw [← S.src_outgoing, hcd]; exact d.property.2
          have hcdn_x : S.cornerVertex (S.nextCorner cd) = x := by
            rw [← S.tgt_outgoing, hcd]; exact d.property.1
          have h1 := ih ca (S.nextCorner cd) ha hcdn_x
          rw [S.nextCorner_fst] at h1
          exact h1.trans (hsame_Ψ_vert y cd cb hcd_y hb)
    exact hwalk p c₁ c₂ rfl rfl
  have hex_corner_at : ∀ u : K.cutGraph.V, ∃ c : S.Corner, K.vOfCorner c = u := by
    rintro (⟨v, hv⟩ | ⟨v, s⟩)
    · obtain ⟨-, hconn, -⟩ := (S.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
      obtain ⟨⟨⟨d, hd⟩⟩, -⟩ := (S.vertexLink v).connected_iff.mp hconn
      obtain ⟨c, hc | hc⟩ := S.exists_outgoing_eq d
      · have hcv : S.cornerVertex c = v := (S.src_outgoing c).symm.trans (hc ▸ hd)
        exact ⟨c,
          (K.vOfCorner_of_notMem (hcv.symm ▸ hv)).trans (congrArg Sum.inl (Subtype.ext hcv))⟩
      · have hcv : S.cornerVertex (S.nextCorner c) = v := (S.tgt_outgoing c).symm.trans (hc ▸ hd)
        exact ⟨S.nextCorner c,
          (K.vOfCorner_of_notMem (hcv.symm ▸ hv)).trans (congrArg Sum.inl (Subtype.ext hcv))⟩
    · obtain ⟨⟨e, _, hside⟩, _⟩ := Nat.card_eq_one_iff_exists.mp (K.card_germA_side v s)
      exact ⟨e.1.val, (K.vOfCorner_of_mem e.1.property).trans (by rw [hside])⟩
  obtain ⟨c₀, hc₀⟩ := hex_corner_at u₀
  have hc₀_Ψ : (c₀.1 : Φ.Face) ∈ Ψ := (hc_Ψ_iff c₀).mpr (hc₀.symm ▸ ⟨.nil⟩)
  intro u
  obtain ⟨cu, hcu⟩ := hex_corner_at u
  exact hcu ▸ (hc_Ψ_iff cu).mp ((hsame_Ψ_all c₀ cu).mp hc₀_Ψ)

/-! ### Orientable Boundary-Component Count -/

private theorem bDart_orient_helpers
    (hori : Φ.IsOrientable) :
    ∃ (isPos : K.BDart → Bool) (cycDir : K.BDart → Bool),
      (∀ d : K.BDart, isPos (K.bRev d) = !(isPos d)) ∧
      (∀ d : K.BDart, isPos (K.bPartner d) = !(isPos d)) ∧
      (∀ d : K.BDart, cycDir (K.bRev d) = !(cycDir d)) ∧
      (∀ d : K.BDart, cycDir (K.bPartner d) = !(cycDir d)) ∧
      (∀ d : K.BDart, cycDir d = true ↔ K.bDartVal d ∈ (cyc (K.cycOfB d)).darts) ∧
      (∀ x y : K.BDart, K.bDartVal x = K.bDartVal y → isPos x = isPos y → x = y) ∧
      (∀ i : ι, ∃ d₁ d₂ : K.BDart, K.cycOfB d₁ = i ∧ K.cycOfB d₂ = i ∧
        isPos d₁ = true ∧ isPos d₂ = true ∧ cycDir d₂ = !(cycDir d₁)) := by
  classical
  let S := Φ.toSurfaceModel
  have _ : Finite G.Dart := Φ.finite_dart
  obtain ⟨σ, hσ⟩ := (PolygonalComplex.isOrientable_iff S.toPolygonalComplex).mp
    (Φ.isOrientable_iff.mp hori)
  have horiSide_eq : ∀ c : S.Corner,
      (S.orientedSide σ c : G.Dart) =
        cond (σ c.1) (S.outgoing c : G.Dart) (S.outgoing c : G.Dart).symm := by
    intro c; cases h : σ c.1
    · rw [S.orientedSide_of_eq_false h]; rfl
    · rw [S.orientedSide_of_eq_true h]; rfl
  let isPos : K.BDart → Bool := fun d ↦ (d.2 != σ d.1.val.1)
  have hisPos_rev : ∀ d : K.BDart, isPos (K.bRev d) = !(isPos d) := by
    rintro ⟨c, b⟩; rw [K.bRev_def]; dsimp only [isPos]; cases b <;> cases σ c.val.1 <;> rfl
  have hpos_cond : ∀ (c : K.CutCorner) (b : Bool),
      K.bDartVal (c, b) = cond (isPos (c, b)) (S.orientedSide σ c.val : G.Dart)
        (S.orientedSide σ c.val : G.Dart).symm := by
    intro ⟨c, hc⟩ b; dsimp only [isPos]; rw [horiSide_eq]
    let dout : G.Dart := S.outgoing c
    cases σ c.1 <;> cases b
    · exact (Dart.symm_symm dout).symm
    · rfl
    · rfl
    · rfl
  have hisPos_partner : ∀ d : K.BDart, isPos (K.bPartner d) = !(isPos d) := by
    intro d
    set u := K.bSrc d with hu_def
    rcases u with ⟨v, s⟩
    let L := S.vertexLink v.val
    have _ : Finite L.E :=
      inferInstanceAs (Finite ({c : S.Corner // S.cornerVertex c = v.val} × Bool))
    have _ : Finite L.V := inferInstanceAs (Finite {e : G.Dart // e.fst = v.val})
    have _ : Fintype L.E := Fintype.ofFinite L.E
    have _ : Fintype L.V := Fintype.ofFinite L.V
    let linkPos : L.E → Bool :=
        fun e ↦ match e.2 with | true => σ e.1.val.1 | false => !(σ e.1.val.1)
    have hlinkPos_rev : ∀ e : L.E, linkPos (L.rev e) = !(linkPos e) := by
      rintro ⟨k, false | true⟩
      · change σ k.val.1 = !(!σ k.val.1); exact (Bool.not_not _).symm
      · rfl
    have hlinkPos_opp :
        ∀ e₁ e₂ : L.E, e₁ ≠ e₂ → L.src e₁ = L.src e₂ → linkPos e₁ = !(linkPos e₂) := by
      intro e₁ e₂ hne hsrc
      let cOf : L.E → S.Corner := fun e ↦
        match e.2 with | true => e.1.val | false => S.prevCorner e.1.val
      have hcOf_eq : ∀ e : L.E,
          ((L.src e).val : G.Dart) = cond (linkPos e) (S.orientedSide σ (cOf e))
            (S.graph.rev (S.orientedSide σ (cOf e))) := by
        rintro ⟨⟨c, hc⟩, false | true⟩
        · dsimp only [linkPos, cOf]
          have h1 : ((L.src (⟨c, hc⟩, false)).val : G.Dart) =
              (S.outgoing (S.prevCorner c) : G.Dart).symm :=
            (S.vertexLink_src_false ⟨c, hc⟩).trans
              (congrArg Dart.symm (S.incoming_eq_outgoing_prevCorner c))
          rw [h1]
          have hos := horiSide_eq (S.prevCorner c)
          rw [S.prevCorner_fst] at hos
          let dp : G.Dart := S.outgoing (S.prevCorner c)
          cases h : σ c.1
          · change dp.symm = S.orientedSide σ (S.prevCorner c); rw [hos, h]; rfl
          · change dp.symm = (S.orientedSide σ (S.prevCorner c) : G.Dart).symm; rw [hos, h]; rfl
        · dsimp only [linkPos, cOf]
          have h1 : ((L.src (⟨c, hc⟩, true)).val : G.Dart) = S.outgoing c :=
            S.vertexLink_src_true ⟨c, hc⟩
          rw [h1]
          have hos := horiSide_eq c
          let dc : G.Dart := S.outgoing c
          cases h : σ c.1
          · change dc = (S.orientedSide σ c : G.Dart).symm
            rw [hos, h]; exact (Dart.symm_symm dc).symm
          · change dc = S.orientedSide σ c; rw [hos, h]; rfl
      have hcOf_ne : cOf e₁ ≠ cOf e₂ := by
        intro hEq
        rcases e₁ with ⟨⟨c₁, hc₁⟩, false | true⟩ <;> rcases e₂ with ⟨⟨c₂, hc₂⟩, false | true⟩
        · have hc : c₁ = c₂ := by
            have := congrArg S.nextCorner (hEq : S.prevCorner c₁ = S.prevCorner c₂)
            rwa [S.nextCorner_prevCorner, S.nextCorner_prevCorner] at this
          subst hc; exact hne rfl
        · have h1 : (S.incoming c₁ : G.Dart).symm = S.outgoing c₂ :=
            (S.vertexLink_src_false ⟨c₁, hc₁⟩).symm.trans
              ((congrArg Subtype.val hsrc).trans (S.vertexLink_src_true ⟨c₂, hc₂⟩))
          have hp : (S.incoming c₁ : G.Dart) = S.outgoing c₂ :=
            (S.incoming_eq_outgoing_prevCorner c₁).trans (congrArg S.outgoing hEq)
          exact (S.outgoing c₂ : G.Dart).symm_ne ((congrArg Dart.symm hp).symm.trans h1)
        · have h1 : (S.outgoing c₁ : G.Dart) = (S.incoming c₂ : G.Dart).symm :=
            (S.vertexLink_src_true ⟨c₁, hc₁⟩).symm.trans
              ((congrArg Subtype.val hsrc).trans (S.vertexLink_src_false ⟨c₂, hc₂⟩))
          have hp : (S.incoming c₂ : G.Dart) = S.outgoing c₁ :=
            (S.incoming_eq_outgoing_prevCorner c₂).trans (congrArg S.outgoing hEq.symm)
          exact (S.outgoing c₁ : G.Dart).symm_ne ((congrArg Dart.symm hp).symm.trans h1.symm)
        · subst hEq; exact hne rfl
      have hcOf_geom : S.graph.toGeomEdge (S.outgoing (cOf e₁)) =
          S.graph.toGeomEdge (S.outgoing (cOf e₂)) := by
        have h1 : ∀ e : L.E, S.graph.toGeomEdge (L.src e).val =
            S.graph.toGeomEdge (S.outgoing (cOf e)) := by
          rintro ⟨⟨c, hc⟩, false | true⟩
          · have hs : (L.src (⟨c, hc⟩, false)).val = S.graph.rev (S.outgoing (S.prevCorner c)) :=
              (S.vertexLink_src_false ⟨c, hc⟩).trans
                (congrArg S.graph.rev (S.incoming_eq_outgoing_prevCorner c))
            rw [hs, S.graph.toGeomEdge_rev]
          · rw [S.vertexLink_src_true ⟨c, hc⟩]
        rw [← h1 e₁, ← h1 e₂, hsrc]
      have hori_opp := hσ (cOf e₁) (cOf e₂) hcOf_ne hcOf_geom
      have heq_src : ((L.src e₁).val : G.Dart) = (L.src e₂).val := congrArg Subtype.val hsrc
      rw [hcOf_eq e₁, hcOf_eq e₂, hori_opp] at heq_src
      cases h1 : linkPos e₁ <;> cases h2 : linkPos e₂
      · rw [h1, h2] at heq_src; exact (S.graph.rev_ne _ heq_src).elim
      · rfl
      · rfl
      · rw [h1, h2] at heq_src; exact (S.graph.rev_ne _ heq_src.symm).elim
    have hbdry_linkPos_opp : ∀ e₁ e₂ : L.E,
        L.src e₁ = K.germA v → K.side v e₁.1 = s →
        L.src e₂ = K.germB v → K.side v e₂.1 = s →
        linkPos e₁ = !(linkPos e₂) := by
      intro e₁ e₂ h1_src h1_s h2_src h2_s
      let S_darts : Finset L.E := Finset.univ.filter fun e ↦ K.side v e.1 = s
      have hhalf : 2 * (S_darts.filter fun e ↦ linkPos e = true).card = S_darts.card := by
        have hbij : (S_darts.filter fun e ↦ linkPos e = true).card =
            (S_darts.filter fun e ↦ linkPos e = false).card :=
          Finset.card_bij (fun e _ ↦ L.rev e)
            (fun e he ↦ by
              rw [Finset.mem_filter] at he ⊢
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he.1).2⟩, ?_⟩
              rw [hlinkPos_rev, he.2]; rfl)
            (fun _ _ _ _ h ↦ L.rev_injective h)
            (fun e he ↦ ⟨L.rev e, by
              rw [Finset.mem_filter] at he ⊢
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he.1).2⟩, ?_⟩
              rw [hlinkPos_rev, he.2]; rfl, L.rev_rev e⟩)
        have hsum := Finset.card_filter_add_card_filter_not (s := S_darts)
          (fun e ↦ linkPos e = true)
        have hnot : S_darts.filter (fun e ↦ ¬ linkPos e = true) =
            S_darts.filter (fun e ↦ linkPos e = false) := by ext e; simp
        rw [hnot, ← hbij] at hsum; omega
      have hpair_filter : ∀ {a b : L.E}, a ≠ b → linkPos a = !(linkPos b) →
          (({a, b} : Finset L.E).filter fun e ↦ linkPos e = true).card = 1 := by
        intro a b hab hopp
        cases ha : linkPos a
        · have hb : linkPos b = true := by
            rw [ha] at hopp; cases hb' : linkPos b
            · rw [hb'] at hopp; exact Bool.noConfusion hopp
            · rfl
          have hset : (({a, b} : Finset L.E).filter fun e ↦ linkPos e = true) = {b} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, ht⟩ ↦ h.resolve_left
                (fun r ↦ by rw [r, ha] at ht; exact Bool.noConfusion ht),
              fun r ↦ ⟨.inr r, r ▸ hb⟩⟩
          rw [hset, Finset.card_singleton]
        · have hb : linkPos b = false := by
            rw [ha] at hopp; cases hb' : linkPos b
            · rfl
            · rw [hb'] at hopp; exact Bool.noConfusion hopp
          have hset : (({a, b} : Finset L.E).filter fun e ↦ linkPos e = true) = {a} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, ht⟩ ↦ h.resolve_right
                (fun r ↦ by rw [r, hb] at ht; exact Bool.noConfusion ht),
              fun r ↦ ⟨.inl r, r ▸ ha⟩⟩
          rw [hset, Finset.card_singleton]
      have hfib_int : ∀ x : L.V, x ≠ K.germA v → x ≠ K.germB v →
          2 * ((S_darts.filter fun e ↦ L.src e = x).filter fun e ↦ linkPos e = true).card =
            (S_darts.filter fun e ↦ L.src e = x).card := by
        intro x hxa hxb
        by_cases hemp : (S_darts.filter fun e ↦ L.src e = x) = ∅
        · rw [hemp, Finset.filter_empty, Finset.card_empty, mul_zero]
        · obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
          obtain ⟨he₀S, he₀x⟩ := Finset.mem_filter.mp he₀
          have he₀_side : K.side v e₀.1 = s := (Finset.mem_filter.mp he₀S).2
          obtain ⟨e₀', ⟨hne', hx'⟩, huniq'⟩ :=
            existsUnique_linkPartner S Φ.toSurfaceModel_isClosed v.val e₀
          have he₀'_side : K.side v e₀'.1 = s :=
            (K.side_eq_of_ne_germs v x hxa hxb e₀' e₀ (hx'.trans he₀x) he₀x).trans he₀_side
          have hF_eq : S_darts.filter (fun e ↦ L.src e = x) = {e₀, e₀'} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, S_darts,
              Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, hex⟩ ↦
                if h : e = e₀ then .inl h else .inr (huniq' e ⟨h, hex.trans he₀x.symm⟩),
              fun h ↦ h.elim (fun r ↦ ⟨r ▸ he₀_side, r ▸ he₀x⟩)
                (fun r ↦ ⟨r ▸ he₀'_side, r ▸ (hx'.trans he₀x)⟩)⟩
          rw [hF_eq, Finset.card_pair hne'.symm,
            hpair_filter hne'.symm (hlinkPos_opp e₀ e₀' hne'.symm hx'.symm)]
      have hfib_A : S_darts.filter (fun e ↦ L.src e = K.germA v) = {e₁} := by
        have hsub : Subsingleton {e : L.E // L.src e = K.germA v ∧ K.side v e.1 = s} :=
          (Nat.card_eq_one_iff_exists.mp (K.card_germA_side v s)).elim fun a ha ↦
            ⟨fun p q ↦ (ha p).trans (ha q).symm⟩
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton, S_darts, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hs, hsrc⟩ ↦ congrArg Subtype.val (Subsingleton.elim
            (⟨e, hsrc, hs⟩ : {e : L.E // L.src e = K.germA v ∧ K.side v e.1 = s})
            ⟨e₁, h1_src, h1_s⟩),
          fun r ↦ ⟨r ▸ h1_s, r ▸ h1_src⟩⟩
      have hfib_B : S_darts.filter (fun e ↦ L.src e = K.germB v) = {e₂} := by
        have hsub : Subsingleton {e : L.E // L.src e = K.germB v ∧ K.side v e.1 = s} :=
          (Nat.card_eq_one_iff_exists.mp (K.card_germB_side v s)).elim fun a ha ↦
            ⟨fun p q ↦ (ha p).trans (ha q).symm⟩
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton, S_darts, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hs, hsrc⟩ ↦ congrArg Subtype.val (Subsingleton.elim
            (⟨e, hsrc, hs⟩ : {e : L.E // L.src e = K.germB v ∧ K.side v e.1 = s})
            ⟨e₂, h2_src, h2_s⟩),
          fun r ↦ ⟨r ▸ h2_s, r ▸ h2_src⟩⟩
      have hsum_all : S_darts.card = ∑ x : L.V, (S_darts.filter fun e ↦ L.src e = x).card := by
        simp only [Finset.card_eq_sum_ones]
        rw [← Finset.sum_fiberwise_of_maps_to (g := L.src) (fun _ _ ↦ Finset.mem_univ _)]
      have hsum_true : (S_darts.filter fun e ↦ linkPos e = true).card =
          ∑ x : L.V,
            ((S_darts.filter fun e ↦ L.src e = x).filter fun e ↦ linkPos e = true).card := by
        simp only [Finset.card_eq_sum_ones]
        rw [← Finset.sum_fiberwise_of_maps_to (g := L.src) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e; simp only [Finset.mem_filter]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩,
          fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
      let Rset : Finset L.V := Finset.univ.filter fun x : L.V ↦ x ≠ K.germA v ∧ x ≠ K.germB v
      have hsplit : ∀ f : L.V → ℕ,
          ∑ x : L.V, f x = (f (K.germA v) + f (K.germB v)) + ∑ x ∈ Rset, f x := by
        intro f
        have hpair : ({K.germA v, K.germB v} : Finset L.V) ∪ Rset = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Rset,
            Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        have hdisjAB : Disjoint ({K.germA v, K.germB v} : Finset L.V) Rset := by
          rw [Finset.disjoint_left]; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton, Rset, Finset.mem_filter,
            Finset.mem_univ, true_and] at hx ⊢
          tauto
        calc ∑ x : L.V, f x
            = ∑ x ∈ ({K.germA v, K.germB v} : Finset L.V) ∪ Rset, f x := by rw [hpair]
          _ = (f (K.germA v) + f (K.germB v)) + ∑ x ∈ Rset, f x := by
              rw [Finset.sum_union hdisjAB, Finset.sum_pair (K.germA_ne_germB v)]
      rw [hsum_true, hsum_all, Finset.mul_sum,
        hsplit (fun x ↦ 2 * ((S_darts.filter fun e ↦ L.src e = x).filter
          fun e ↦ linkPos e = true).card),
        hsplit (fun x ↦ (S_darts.filter fun e ↦ L.src e = x).card)] at hhalf
      have hint_eq : ∑ x ∈ Rset,
            2 * ((S_darts.filter fun e ↦ L.src e = x).filter fun e ↦ linkPos e = true).card =
          ∑ x ∈ Rset, (S_darts.filter fun e ↦ L.src e = x).card :=
        Finset.sum_congr rfl fun x hx ↦
          hfib_int x (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2
      rw [hint_eq, hfib_A, hfib_B, Finset.card_singleton, Finset.card_singleton] at hhalf
      have hsing : ∀ a : L.E,
          (({a} : Finset L.E).filter fun e ↦ linkPos e = true).card =
            cond (linkPos a) 1 0 := by
        intro a; cases ha : linkPos a
        · have h0 : (({a} : Finset L.E).filter fun e ↦ linkPos e = true) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]; rintro rfl; rw [ha]; decide
          rw [h0, Finset.card_empty]; rfl
        · have h1 : (({a} : Finset L.E).filter fun e ↦ linkPos e = true) = {a} := by
            ext e; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; exact ha
          rw [h1, Finset.card_singleton]; rfl
      rw [hsing e₁, hsing e₂] at hhalf
      cases h1 : linkPos e₁ <;> cases h2 : linkPos e₂
      · rw [h1, h2] at hhalf; dsimp only [cond] at hhalf; omega
      · rfl
      · rfl
      · rw [h1, h2] at hhalf; dsimp only [cond] at hhalf; omega
    let e₁ : L.E := K.bDartToLink d hu_def.symm
    let e₂ : L.E := K.bDartToLink (K.bPartner d) ((K.bSrc_bPartner d).trans hu_def.symm)
    have hlink_isPos : ∀ (x : K.BDart) (hx : K.bSrc x = (v, s)),
        linkPos (K.bDartToLink x hx) = isPos x := by
      rintro ⟨c, b⟩ hx
      dsimp only [linkPos, isPos]
      have hsnd := K.bDartToLink_snd (c, b) hx
      have hface := K.bDartToLink_corner_face (c, b) hx
      rcases hlink : K.bDartToLink (c, b) hx with ⟨k, false | true⟩
      · have hb : b = true := by rw [hlink] at hsnd; cases b <;> cases hsnd; rfl
        have hf : k.val.1 = c.val.1 := by rwa [hlink] at hface
        subst hb; rw [hf]; cases σ c.val.1 <;> rfl
      · have hb : b = false := by rw [hlink] at hsnd; cases b <;> cases hsnd; rfl
        have hf : k.val.1 = c.val.1 := by rwa [hlink] at hface
        subst hb; rw [hf]; cases σ c.val.1 <;> rfl
    have hsrc_ne : L.src e₁ ≠ L.src e₂ := fun hEq ↦
      K.bPartner_ne d (K.bDart_eq_of_bDartVal_eq ((K.bSrc_bPartner d).trans hu_def.symm)
        hu_def.symm (((K.bDartToLink_src (K.bPartner d) _).symm.trans
          ((congrArg Subtype.val hEq.symm).trans (K.bDartToLink_src d _)))))
    have hCE1 : ((L.src e₁).val : G.Dart).edge ∈ K.ce := by
      rw [K.bDartToLink_src d hu_def.symm]; exact K.bDartVal_edge_mem d
    have hCE2 : ((L.src e₂).val : G.Dart).edge ∈ K.ce := by
      rw [K.bDartToLink_src (K.bPartner d) _]; exact K.bDartVal_edge_mem (K.bPartner d)
    rcases K.germ_eq_or v (L.src e₁).val (L.src e₁).property hCE1 with hA1 | hB1 <;>
      rcases K.germ_eq_or v (L.src e₂).val (L.src e₂).property hCE2 with hA2 | hB2
    · exact (hsrc_ne (Subtype.ext (hA1.trans hA2.symm))).elim
    · rw [← hlink_isPos (K.bPartner d) _, ← hlink_isPos d hu_def.symm]
      rw [hbdry_linkPos_opp e₁ e₂ (Subtype.ext hA1) (K.bDartToLink_side d _)
        (Subtype.ext hB2) (K.bDartToLink_side (K.bPartner d) _), Bool.not_not]
    · rw [← hlink_isPos (K.bPartner d) _, ← hlink_isPos d hu_def.symm]
      exact hbdry_linkPos_opp e₂ e₁ (Subtype.ext hA2) (K.bDartToLink_side (K.bPartner d) _)
        (Subtype.ext hB1) (K.bDartToLink_side d _)
    · exact (hsrc_ne (Subtype.ext (hB1.trans hB2.symm))).elim
  let cycDir : K.BDart → Bool := fun d ↦ decide (K.bDartVal d ∈ (cyc (K.cycOfB d)).darts)
  have hnot_both_darts : ∀ (i : ι) (x : G.Dart),
      ¬ (x ∈ (cyc i).darts ∧ x.symm ∈ (cyc i).darts) := by
    rintro i x ⟨h1, h2⟩
    have hnodup := (K.isCycle i).edges_nodup
    rw [Walk.edges] at hnodup
    obtain ⟨j₁, hj₁, hgj₁⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨j₂, hj₂, hgj₂⟩ := List.mem_iff_getElem.mp h2
    have hne_j : j₁ ≠ j₂ := fun hEq ↦ by subst hEq; exact x.symm_ne (hgj₂.symm.trans hgj₁)
    have hmap_eq : ((cyc i).darts.map Dart.edge)[j₁]'(by simpa using hj₁) =
        ((cyc i).darts.map Dart.edge)[j₂]'(by simpa using hj₂) := by
      simp only [List.getElem_map, hgj₁, hgj₂, Dart.edge_symm]
    exact hne_j ((List.Nodup.getElem_inj_iff hnodup).mp hmap_eq)
  have hcycDir_rev : ∀ d : K.BDart, cycDir (K.bRev d) = !(cycDir d) := by
    intro d
    have hmem := K.cycOfB_bDartVal_mem d
    dsimp only [cycDir]
    rw [K.cycOfB_bRev, K.bDartVal_bRev]
    have hor : K.bDartVal d ∈ (cyc (K.cycOfB d)).darts ∨
        (K.bDartVal d).symm ∈ (cyc (K.cycOfB d)).darts := by
      rw [Walk.edges, List.mem_map] at hmem
      obtain ⟨x, hx, hxe⟩ := hmem
      rcases Sym2.eq_iff.mp hxe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ((Dart.ext _ _ (Prod.ext h1 h2)) ▸ hx)
      · have hxs : x = (K.bDartVal d).symm := Dart.ext _ _ (Prod.ext h1 h2)
        exact .inr (hxs ▸ hx)
    by_cases h1 : K.bDartVal d ∈ (cyc (K.cycOfB d)).darts
    · have h2 : (K.bDartVal d).symm ∉ (cyc (K.cycOfB d)).darts :=
        fun h ↦ hnot_both_darts _ _ ⟨h1, h⟩
      rw [decide_eq_true h1, decide_eq_false h2]; rfl
    · have h2 : (K.bDartVal d).symm ∈ (cyc (K.cycOfB d)).darts := hor.resolve_left h1
      rw [decide_eq_false h1, decide_eq_true h2]; rfl
  have hcycDir_partner : ∀ d : K.BDart, cycDir (K.bPartner d) = !(cycDir d) := by
    intro d
    set i := K.cycOfB d
    have hi_p : K.cycOfB (K.bPartner d) = i := K.cycOfB_bPartner d
    have hval_ne : K.bDartVal (K.bPartner d) ≠ K.bDartVal d := fun h ↦
      K.bPartner_ne d (K.bDart_eq_of_bDartVal_eq (K.bSrc_bPartner d) rfl h)
    have hmem1 : (K.bDartVal d).edge ∈ (cyc i).edges := K.cycOfB_bDartVal_mem d
    have hmem2 : (K.bDartVal (K.bPartner d)).edge ∈ (cyc i).edges :=
      hi_p ▸ K.cycOfB_bDartVal_mem (K.bPartner d)
    have hv_supp : (K.bSrc d).1.val ∈ (cyc i).support :=
      K.bDartVal_fst d ▸ Walk.fst_mem_support_of_mem_edges (cyc i) hmem1
    obtain ⟨g₁, g₂, _, _, _, hg₁_d, hg₂_d, _, _, hgall⟩ :=
      exists_unique_cycle_germs (K.isCycle i) hv_supp
    have h1 := hgall (K.bDartVal d) (K.bDartVal_fst d) hmem1
    have h2 := hgall (K.bDartVal (K.bPartner d))
      ((K.bDartVal_fst (K.bPartner d)).trans
        (congrArg (fun p : K.BVert ↦ p.1.val) (K.bSrc_bPartner d))) hmem2
    have hg₂_not : g₂ ∉ (cyc i).darts := fun h ↦ hnot_both_darts i g₂ ⟨h, hg₂_d⟩
    dsimp only [cycDir]; rw [hi_p]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hval_ne (h2.trans h1.symm)).elim
    · rw [h1, h2, decide_eq_true hg₁_d, decide_eq_false hg₂_not]; rfl
    · rw [h1, h2, decide_eq_false hg₂_not, decide_eq_true hg₁_d]; rfl
    · exact (hval_ne (h2.trans h1.symm)).elim
  have hbDart_inj : ∀ x y : K.BDart, K.bDartVal x = K.bDartVal y → isPos x = isPos y → x = y := by
    rintro ⟨⟨c₁, hc₁⟩, b₁⟩ ⟨⟨c₂, hc₂⟩, b₂⟩ hval hpos
    have hc_eq : c₁ = c₂ := by
      by_contra hne
      have hgeom : S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) := by
        have he1 : S.graph.toGeomEdge (K.bDartVal (⟨c₁, hc₁⟩, b₁)) =
            S.graph.toGeomEdge (S.outgoing c₁) := by
          cases b₁
          · rfl
          · exact S.graph.toGeomEdge_rev (S.outgoing c₁)
        have he2 : S.graph.toGeomEdge (K.bDartVal (⟨c₂, hc₂⟩, b₂)) =
            S.graph.toGeomEdge (S.outgoing c₂) := by
          cases b₂
          · rfl
          · exact S.graph.toGeomEdge_rev (S.outgoing c₂)
        rw [← he1, ← he2, hval]
      have hopp := hσ c₁ c₂ hne hgeom
      have hv1 := hpos_cond ⟨c₁, hc₁⟩ b₁
      have hv2 := hpos_cond ⟨c₂, hc₂⟩ b₂
      rw [hval, hpos, hv2, hopp] at hv1
      let ds₁ : G.Dart := S.orientedSide σ c₁
      cases hp2 : isPos (⟨c₂, hc₂⟩, b₂)
      · rw [hp2] at hv1
        have hv1' : ds₁.symm.symm = ds₁.symm := hv1
        exact ds₁.symm_ne (hv1'.symm.trans (Dart.symm_symm ds₁))
      · rw [hp2] at hv1
        have hv1' : ds₁.symm = ds₁ := hv1
        exact ds₁.symm_ne hv1'
    subst hc_eq
    cases b₁ <;> cases b₂
    · rfl
    · exact ((S.outgoing c₁ : G.Dart).symm_ne hval.symm).elim
    · exact ((S.outgoing c₁ : G.Dart).symm_ne hval).elim
    · rfl
  have hex_pair : ∀ i : ι, ∃ d₁ d₂ : K.BDart, K.cycOfB d₁ = i ∧ K.cycOfB d₂ = i ∧
      isPos d₁ = true ∧ isPos d₂ = true ∧ cycDir d₂ = !(cycDir d₁) := by
    intro i
    have hlen : 0 < (cyc i).edges.length := by
      rw [Walk.length_edges]; have := (K.isCycle i).three_le_length; omega
    let e := (cyc i).edges[0]'hlen
    have he_mem : e ∈ (cyc i).edges := List.getElem_mem hlen
    have heG : e ∈ G.edgeSet := Walk.edges_subset_edgeSet (cyc i) he_mem
    have hcard2 := Φ.natCard_corners_edge_eq_two heG
    let P := {c : S.Corner // (S.outgoing c).edge = e}
    have _ : Fintype P := Fintype.ofFinite P
    have hP2 : Fintype.card P = 2 := (Nat.card_eq_fintype_card (α := P)).symm.trans hcard2
    obtain ⟨c₁, c₂, hneP⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card P)
    have hc_ne : c₁.val ≠ c₂.val := fun h ↦ hneP (Subtype.ext h)
    have hgeom : S.graph.toGeomEdge (S.outgoing c₁.val) =
        S.graph.toGeomEdge (S.outgoing c₂.val) := by
      rw [S.graph.toGeomEdge_eq_toGeomEdge_iff]
      let dc₁ : G.Dart := S.outgoing c₁.val
      let dc₂ : G.Dart := S.outgoing c₂.val
      have hpair : s(dc₁.fst, dc₁.snd) = s(dc₂.fst, dc₂.snd) := c₁.property.trans c₂.property.symm
      rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (Dart.ext dc₂ dc₁ (Prod.ext h1.symm h2.symm))
      · exact .inr (Dart.ext dc₂ dc₁.symm (Prod.ext h2.symm h1.symm))
    have hopp := hσ c₁.val c₂.val hc_ne hgeom
    let d₁ : K.BDart :=
      (⟨c₁.val, mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, c₁.property.symm ▸ he_mem⟩⟩, !(σ
          c₁.val.1))
    let d₂ : K.BDart :=
      (⟨c₂.val, mem_cycleFamilyEdges_iff.mpr ⟨i, trivial, c₂.property.symm ▸ he_mem⟩⟩, !(σ
          c₂.val.1))
    have hd₁_pos : isPos d₁ = true := by dsimp only [isPos, d₁]; cases σ c₁.val.1 <;> rfl
    have hd₂_pos : isPos d₂ = true := by dsimp only [isPos, d₂]; cases σ c₂.val.1 <;> rfl
    have hd₁_val : K.bDartVal d₁ = S.orientedSide σ c₁.val := by
      have := hpos_cond d₁.1 d₁.2; rwa [hd₁_pos] at this
    have hd₂_val : K.bDartVal d₂ = (K.bDartVal d₁).symm := by
      have h2 := hpos_cond d₂.1 d₂.2; rw [hd₂_pos] at h2; rw [h2, hopp, hd₁_val]; rfl
    have hd₁_i : K.cycOfB d₁ = i := K.cycOfB_eq_of_mem (c₁.property.symm ▸ he_mem)
    have hd₂_i : K.cycOfB d₂ = i := K.cycOfB_eq_of_mem (c₂.property.symm ▸ he_mem)
    have hdir_opp : cycDir d₂ = !(cycDir d₁) := by
      have h := hcycDir_rev d₁
      dsimp only [cycDir] at h ⊢
      rw [K.cycOfB_bRev, K.bDartVal_bRev] at h
      rw [hd₂_i, hd₁_i, hd₂_val]
      rw [hd₁_i] at h
      exact h
    exact ⟨d₁, d₂, hd₁_i, hd₂_i, hd₁_pos, hd₂_pos, hdir_opp⟩
  exact ⟨isPos, cycDir, hisPos_rev, hisPos_partner, hcycDir_rev, hcycDir_partner,
    fun d ↦ decide_eq_true_iff, hbDart_inj, hex_pair⟩

/-- When `Φ` is orientable, every cut cycle is two-sided, giving exactly `2 * Fintype.card ι`
boundary components. -/
theorem two_mul_card_eq_natCard_BComp (hori : Φ.IsOrientable) :
    2 * Fintype.card ι = Nat.card K.BComp := by
  classical
  obtain ⟨isPos, cycDir, hisPos_rev, hisPos_partner, hcycDir_rev, hcycDir_partner,
    hcycDir_iff, hbDart_inj, hex_pair⟩ := K.bDart_orient_helpers hori
  let agreeOrient : K.BDart → Bool := fun d ↦ (isPos d == cycDir d)
  have hagree_rev : ∀ d, agreeOrient (K.bRev d) = agreeOrient d := fun d ↦ by
    dsimp only [agreeOrient]; rw [hisPos_rev, hcycDir_rev]
    cases isPos d <;> cases cycDir d <;> rfl
  have hagree_partner : ∀ d, agreeOrient (K.bPartner d) = agreeOrient d := fun d ↦ by
    dsimp only [agreeOrient]; rw [hisPos_partner, hcycDir_partner]
    cases isPos d <;> cases cycDir d <;> rfl
  have hagree_step : ∀ d, agreeOrient (K.bStep d) = agreeOrient d := fun d ↦
    (hagree_partner (K.bRev d)).trans (hagree_rev d)
  have hagree_zpow : ∀ (k : ℤ) (d : K.BDart), agreeOrient ((K.bStep ^ k) d) = agreeOrient d := by
    intro k
    induction k using Int.induction_on with
    | zero => intro d; rfl
    | succ m ih =>
      intro d
      rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply,
        hagree_step, ih]
    | pred m ih =>
      intro d
      rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by omega, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply]
      have hinv : agreeOrient (K.bStep⁻¹ ((K.bStep ^ (-(m : ℤ))) d)) =
          agreeOrient ((K.bStep ^ (-(m : ℤ))) d) := by
        rw [← hagree_step (K.bStep⁻¹ _)]
        have : K.bStep (K.bStep⁻¹ ((K.bStep ^ (-(m : ℤ))) d)) = (K.bStep ^ (-(m : ℤ))) d := by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        rw [this]
      exact hinv.trans (ih d)
  let compOrient : K.BComp → ι × Bool := Quotient.lift (fun d ↦ (K.cycOfB d, agreeOrient d)) (by
    intro d₁ d₂ hrel
    rcases (hrel : K.bCompSetoid.r d₁ d₂) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← hk, K.cycOfB_bStep_zpow, hagree_zpow]
    · rw [← hk, K.cycOfB_bStep_zpow, hagree_zpow, K.cycOfB_bRev, hagree_rev])
  have hbij : Function.Bijective compOrient := by
    constructor
    · intro q₁ q₂ hEq
      obtain ⟨d₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨d₂, rfl⟩ := Quotient.exists_rep q₂
      have hi : K.cycOfB d₁ = K.cycOfB d₂ := congrArg Prod.fst hEq
      have hag : agreeOrient d₁ = agreeOrient d₂ := congrArg Prod.snd hEq
      have hstep_idx : ∀ (i : ι) (x : K.BDart) (hx_i : K.cycOfB x = i)
          (m : ℕ) (hm : m < (cyc i).length),
          K.bDartVal x = (cyc i).darts[m]'(by rw [Walk.length_darts]; exact hm) →
          K.bDartVal (K.bStep x) =
            (cyc i).darts[(m + 1) % (cyc i).length]'(by
              rw [Walk.length_darts]
              exact Nat.mod_lt _ (by have := (K.isCycle i).three_le_length; omega)) := by
        intro i x hx_i m hm hval
        have hlen3 := (K.isCycle i).three_le_length
        have hlen_d : (cyc i).darts.length = (cyc i).length := Walk.length_darts (cyc i)
        have hdir_x : cycDir x = true :=
          (hcycDir_iff x).mpr (hx_i ▸ hval ▸ List.getElem_mem _)
        have hdir_sx : cycDir (K.bStep x) = true := by
          rw [bStep_apply, hcycDir_partner, hcycDir_rev, Bool.not_not]; exact hdir_x
        have hfst_sx : (K.bDartVal (K.bStep x)).fst = (cyc i).getVert (m + 1) := by
          have h1 : (K.bDartVal (K.bStep x)).fst = (K.bDartVal (K.bRev x)).fst := by
            rw [K.bDartVal_fst, K.bDartVal_fst, bStep_apply, K.bSrc_bPartner]
          rw [h1, K.bDartVal_bRev, Dart.fst_symm, hval]
          exact congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert m (by omega))
        have hmem_sx : K.bDartVal (K.bStep x) ∈ (cyc i).darts :=
          (K.cycOfB_bStep x).trans hx_i ▸ (hcycDir_iff (K.bStep x)).mp hdir_sx
        obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hmem_sx
        have hk_p : k < (cyc i).length := by omega
        have hfst_k : (cyc i).getVert k = (cyc i).getVert (m + 1) := by
          have h1 := congrArg (fun d : G.Dart ↦ d.fst) (Walk.darts_getElem_eq_getVert k hk)
          exact h1.symm.trans ((congrArg (fun d : G.Dart ↦ d.fst) hgk).trans hfst_sx)
        have hgetVert_inj : ∀ {a b : ℕ} (ha : a < (cyc i).length) (hb : b < (cyc i).length),
            (cyc i).getVert a = (cyc i).getVert b → a = b := by
          intro a b ha hb hgv
          have hnodup := (K.isCycle i).nodup_dropLast_support
          have hdl : (cyc i).support.dropLast.length = (cyc i).length := by
            rw [List.length_dropLast, Walk.length_support]; omega
          have h1 : (cyc i).support.dropLast[a]'(by omega) =
              (cyc i).support.dropLast[b]'(by omega) := by
            rw [List.getElem_dropLast, List.getElem_dropLast,
              ← Walk.getVert_eq_support_getElem (cyc i) (by omega),
              ← Walk.getVert_eq_support_getElem (cyc i) (by omega)]
            exact hgv
          exact (List.Nodup.getElem_inj_iff hnodup).mp h1
        have hk_eq : k = (m + 1) % (cyc i).length := by
          by_cases hlast : m + 1 = (cyc i).length
          · rw [hlast, Nat.mod_self]; apply hgetVert_inj hk_p (by omega)
            rw [hfst_k, hlast, Walk.getVert_length, Walk.getVert_zero]
          · rw [Nat.mod_eq_of_lt (by omega)]; exact hgetVert_inj hk_p (by omega) hfst_k
        rw [← hgk]; congr 1
      let x₁ : K.BDart := cond (cycDir d₁) d₁ (K.bRev d₁)
      let x₂ : K.BDart := cond (cycDir d₂) d₂ (K.bRev d₂)
      have hx_props : ∀ d : K.BDart, let x := cond (cycDir d) d (K.bRev d)
          Quotient.mk K.bCompSetoid x = Quotient.mk K.bCompSetoid d ∧
          cycDir x = true ∧ K.cycOfB x = K.cycOfB d ∧ agreeOrient x = agreeOrient d := fun d ↦ by
        dsimp only; cases hd : cycDir d
        · exact ⟨(Quotient.sound (Or.inr (Equiv.Perm.SameCycle.refl _ _))).symm,
            by dsimp only [cond]; rw [hcycDir_rev, hd]; rfl, K.cycOfB_bRev d, hagree_rev d⟩
        · exact ⟨rfl, hd, rfl, rfl⟩
      obtain ⟨hx₁_rel, hx₁_dir, hx₁_i_eq, hx₁_ag_eq⟩ := hx_props d₁
      obtain ⟨hx₂_rel, hx₂_dir, hx₂_i_eq, hx₂_ag_eq⟩ := hx_props d₂
      have hx_i : K.cycOfB x₁ = K.cycOfB x₂ := hx₁_i_eq.trans (hi.trans hx₂_i_eq.symm)
      have hx_ag : agreeOrient x₁ = agreeOrient x₂ := hx₁_ag_eq.trans (hag.trans hx₂_ag_eq.symm)
      set i := K.cycOfB x₁
      have hx₁_mem : K.bDartVal x₁ ∈ (cyc i).darts := (hcycDir_iff x₁).mp hx₁_dir
      have hx₂_mem : K.bDartVal x₂ ∈ (cyc i).darts := hx_i.symm ▸ (hcycDir_iff x₂).mp hx₂_dir
      obtain ⟨m₁, hm₁, hgm₁⟩ := List.mem_iff_getElem.mp hx₁_mem
      obtain ⟨m₂, hm₂, hgm₂⟩ := List.mem_iff_getElem.mp hx₂_mem
      have hlen_d : (cyc i).darts.length = (cyc i).length := Walk.length_darts (cyc i)
      have hlen3 := (K.isCycle i).three_le_length
      have hpow_idx : ∀ t : ℕ, K.bDartVal ((K.bStep ^ t) x₁) =
          (cyc i).darts[(m₁ + t) % (cyc i).length]'(by
            rw [hlen_d]; exact Nat.mod_lt _ (by omega)) := by
        intro t; induction t with
        | zero =>
          simp only [pow_zero, Equiv.Perm.one_apply, add_zero,
            Nat.mod_eq_of_lt (by omega : m₁ < (cyc i).length)]; exact hgm₁.symm
        | succ t ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          have hki : K.cycOfB ((K.bStep ^ t) x₁) = i := by
            rw [← zpow_natCast]; exact K.cycOfB_bStep_zpow t x₁
          rw [hstep_idx i ((K.bStep ^ t) x₁) hki _ (Nat.mod_lt _ (by omega)) ih]; congr 1
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      let stepCnt : ℕ := (cyc i).length - m₁ + m₂
      let x₁' : K.BDart := (K.bStep ^ stepCnt) x₁
      have hx₁'_val : K.bDartVal x₁' = K.bDartVal x₂ := by
        rw [hpow_idx stepCnt, ← hgm₂]; congr 1
        rw [show m₁ + ((cyc i).length - m₁ + m₂) = (cyc i).length + m₂ by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hx₁'_pos : isPos x₁' = isPos x₂ := by
        have hi' : K.cycOfB x₁' = i := by
          dsimp only [x₁']; rw [← zpow_natCast]; exact K.cycOfB_bStep_zpow stepCnt x₁
        have hdir : cycDir x₁' = true :=
          (hcycDir_iff x₁').mpr (hi'.symm ▸ hx₁'_val.symm ▸ hx₂_mem)
        have hag' : agreeOrient x₁' = agreeOrient x₂ := by
          have h0 : agreeOrient x₁' = agreeOrient x₁ := by
            dsimp only [x₁']; rw [← zpow_natCast]; exact hagree_zpow stepCnt x₁
          exact h0.trans hx_ag
        dsimp only [agreeOrient] at hag'; rw [hdir, hx₂_dir] at hag'
        cases hp1 : isPos x₁' <;> cases hp2 : isPos x₂ <;>
          first | rfl | (rw [hp1, hp2] at hag'; exact Bool.noConfusion hag')
      rw [← hx₁_rel, ← hx₂_rel]
      exact Quotient.sound
        (Or.inl ⟨(stepCnt : ℤ), by rw [zpow_natCast]; exact hbDart_inj _ _ hx₁'_val hx₁'_pos⟩)
    · rintro ⟨i, t⟩
      obtain ⟨d₁, d₂, hd₁_i, hd₂_i, hd₁_pos, hd₂_pos, hdir_opp⟩ := hex_pair i
      have hag_opp : agreeOrient d₂ = !(agreeOrient d₁) := by
        dsimp only [agreeOrient]; rw [hd₁_pos, hd₂_pos, hdir_opp]; cases cycDir d₁ <;> rfl
      by_cases ht : agreeOrient d₁ = t
      · exact ⟨(Quotient.mk K.bCompSetoid d₁ : K.BComp), Prod.ext hd₁_i ht⟩
      · have ht₂ : agreeOrient d₂ = t := by
          rw [hag_opp]; cases h1 : agreeOrient d₁ <;> cases t <;> first | rfl | exact (ht h1).elim
        exact ⟨(Quotient.mk K.bCompSetoid d₂ : K.BComp), Prod.ext hd₂_i ht₂⟩
  have hcard_eq : Nat.card K.BComp = Nat.card (ι × Bool) :=
    Nat.card_congr (Equiv.ofBijective compOrient hbij)
  rw [hcard_eq, Nat.card_prod, Nat.card_eq_fintype_card (α := ι),
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

end CycleCut

/-! ### Main Cut-and-Cap Theorem -/

/-- **Combinatorial surface cutting and disc capping**: cutting a closed 2-cell surface embedding
`Φ` along a finite family of pairwise vertex-disjoint homologically independent simple cycles `cyc`
and pasting a polygonal disc onto each of the `b` resulting boundary circles yields a closed
`TauCeti.SurfaceModel` `S_cap` with `S_cap.eulerChar = Φ.eulerChar + b`, `Fintype.card ι ≤ b`, and
`2 * Fintype.card ι = b` whenever `Φ.IsOrientable`. -/
theorem exists_capped_model_of_isHomologicallyIndependent
    {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})
    {ι : Type*} [Fintype ι] {base : ι → V} {cyc : ∀ i, G.Walk (base i) (base i)}
    (hcyc : ∀ i, (cyc i).IsCycle)
    (hdisj : Pairwise fun i j ↦ Disjoint {v | v ∈ (cyc i).support} {v | v ∈ (cyc j).support})
    (hhom : Φ.IsHomologicallyIndependent base cyc) :
    ∃ (b : ℕ) (S_cap : SurfaceModel.{u, max u w, w}), S_cap.IsClosed ∧
      S_cap.eulerChar = Φ.eulerChar + (b : ℤ) ∧ Fintype.card ι ≤ b ∧
      (Φ.IsOrientable → 2 * Fintype.card ι = b) := by
  let K : CycleCut Φ base cyc := CycleCut.build Φ hcyc hdisj
  let S_cap : SurfaceModel.{u, max u w, w} :=
    { toPolygonalComplex := K.capComplex
      finite_face := inferInstance
      connected := K.cutGraph_connected hhom
      hasSurfaceLink := K.capComplex_hasSurfaceLink }
  exact ⟨Nat.card K.BComp, S_cap,
    isClosed_iff_forall_sideCount_eq_two.mpr K.capComplex_sideCount_eq_two,
    K.capComplex_eulerChar, K.card_le_natCard_BComp, K.two_mul_card_eq_natCard_BComp⟩

end SimpleGraph.SurfaceEmbedding
