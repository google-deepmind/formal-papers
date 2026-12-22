module

public import PaperLib.GroupTheory.Braid.SurfaceBraid.DiskBoundary

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.InnerProductSpace.Hemisphere

/-!
# Essential Disk Embeddings on Non-Spherical Surfaces

This module proves, under standard Lean axioms, that every connected topological $2$-manifold with
boundary not homeomorphic to $S^2$ admits an interior essential closed-disk embedding:

- `Topology.exists_essentialDiskEmbedding`: if `M` is a connected topological $2$-manifold with
  boundary and `IsEmpty (M ≃ₜ CompactTwoSphere)`, there exists a topological embedding
  `e : CompactClosedDisk2 → M` with `IsEssentialSubsurface e` and
  `Set.range e ⊆ (manifoldBoundary2 M)ᶜ`.

## Main declarations

- `Topology.exists_essentialDiskEmbedding`

## References

* R. M. de A. Cruz, *Intermediate subgroups of braid groups are not bi-orderable*,
  arXiv:2510.24947 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Metric Set TopologicalSpace
open scoped RealInnerProductSpace

namespace Topology

/-- **Existence of an essential interior closed-disk embedding**: for any connected topological
$2$-manifold with boundary `M` that is not homeomorphic to `CompactTwoSphere`, there exists a
topological embedding `e : CompactClosedDisk2 → M` whose image lies entirely in the manifold
interior `(manifoldBoundary2 M)ᶜ` and has no closed-disk complementary components in `M`. -/
theorem exists_essentialDiskEmbedding {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    (hM : TopologicalSpace.IsSurfaceWithBoundary M)
    (hne : IsEmpty (M ≃ₜ CompactTwoSphere)) :
    ∃ e : CompactClosedDisk2 → M,
      IsEssentialSubsurface e ∧ Set.range e ⊆ (TopologicalSpace.manifoldBoundary2 M)ᶜ := by
  have _ : T2Space M := hM.t2Space
  obtain ⟨ψ, hψ_emb, hψ_int⟩ := exists_collared_ball_two_interior hM
  let e : CompactClosedDisk2 → M := fun z ↦
    ψ ⟨z.val, mem_ball_zero_iff.mpr (lt_of_le_of_lt
        (mem_closedBall_zero_iff.mp z.property) one_lt_two)⟩
  have he_cont : Continuous e :=
    hψ_emb.continuous.comp (Continuous.subtype_mk continuous_subtypeVal _)
  have he_inj : Function.Injective e := fun z₁ z₂ h ↦ by
    have := hψ_emb.injective h
    exact Subtype.ext (congrArg (fun u : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ↦ u.val) this)
  have _ : CompactSpace CompactClosedDisk2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have he_emb : IsEmbedding e := (he_cont.isClosedEmbedding he_inj).isEmbedding
  have he_int : Set.range e ⊆ (TopologicalSpace.manifoldBoundary2 M)ᶜ := by
    rintro y ⟨z, rfl⟩
    exact hψ_int ⟨_, rfl⟩
  have he_ess : HasNoDiskComplementComponent M (Set.range e) := by
    let U : Set M := ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ‖w.val‖ < 1}
    let A : Set M := Set.range e
    have hcl_eq : closure (Aᶜ : Set M) = Uᶜ := closure_compl_collared_disk ψ hψ_emb
    intro x
    refine ⟨fun φ ↦ ?_⟩
    let B : Set M := Subtype.val '' connectedComponent x
    have hB_closed_sub : IsClosed (connectedComponent x) := isClosed_connectedComponent
    have hcl_closed : IsClosed (closure (Aᶜ : Set M)) := isClosed_closure
    have hB_closed : IsClosed B :=
      hcl_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hB_closed_sub
    have hB_sub_Uc : B ⊆ Uᶜ := by
      rintro y ⟨u, _, rfl⟩
      rw [← hcl_eq]
      exact u.property
    have hB_conn : IsConnected B :=
      isConnected_connectedComponent.image Subtype.val continuous_subtypeVal.continuousOn
    have hB_ne : B.Nonempty := ⟨x.val, x, mem_connectedComponent, rfl⟩
    let xUc : ↥(Uᶜ : Set M) := ⟨x.val, hcl_eq ▸ x.property⟩
    have hcomp_open : IsOpen (connectedComponent xUc) :=
      isOpen_connectedComponent_of_compl_open_ball hM ψ hψ_emb xUc
    let eClUc : ↥(closure (Aᶜ : Set M)) ≃ₜ ↥(Uᶜ : Set M) := Homeomorph.setCongr hcl_eq
    have hcomp_eq : eClUc '' connectedComponent x = connectedComponent xUc := by
      refine Subset.antisymm ?_ ?_
      · exact (isConnected_connectedComponent.image eClUc
          eClUc.continuous.continuousOn).isPreconnected.subset_connectedComponent
          ⟨x, mem_connectedComponent, rfl⟩
      · have h2 : eClUc.symm '' connectedComponent xUc ⊆ connectedComponent x :=
          (isConnected_connectedComponent.image eClUc.symm
            eClUc.symm.continuous.continuousOn).isPreconnected.subset_connectedComponent
            ⟨xUc, mem_connectedComponent, rfl⟩
        intro z hz
        exact ⟨eClUc.symm z, h2 ⟨z, hz, rfl⟩, eClUc.apply_symm_apply z⟩
    have hcomp_open_cl : IsOpen (connectedComponent x) := by
      have : connectedComponent x = eClUc ⁻¹' connectedComponent xUc := by
        rw [← hcomp_eq, eClUc.preimage_image]
      rw [this]
      exact hcomp_open.preimage eClUc.continuous
    have hB_open_Uc : IsOpen (Subtype.val ⁻¹' B : Set ↥(Uᶜ : Set M)) := by
      have : (Subtype.val ⁻¹' B : Set ↥(Uᶜ : Set M)) = connectedComponent xUc := by
        ext z
        simp only [Set.mem_preimage, B, Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨w₀, hw₀, hw_cc, hzw⟩
          rw [← hcomp_eq]
          exact ⟨⟨w₀, hw₀⟩, hw_cc, Subtype.ext hzw⟩
        · intro hz
          rw [← hcomp_eq] at hz
          obtain ⟨u, hu_cc, hu_eq⟩ := hz
          exact ⟨u.val, u.property, hu_cc, congrArg Subtype.val hu_eq⟩
      rw [this]
      exact hcomp_open
    have hB_open_Ac : IsOpen (B ∩ Aᶜ : Set M) := by
      obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hB_open_Uc
      have hA_closed : IsClosed A := (isCompact_range he_cont).isClosed
      have h_eq : B ∩ Aᶜ = W ∩ Aᶜ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨hyB, hyAc⟩
          have hyUc : y ∈ Uᶜ := hB_sub_Uc hyB
          have : (⟨y, hyUc⟩ : ↥(Uᶜ : Set M)) ∈ (Subtype.val ⁻¹' B : Set ↥(Uᶜ : Set M)) := hyB
          rw [← hW_eq] at this
          exact ⟨this, hyAc⟩
        · rintro ⟨hyW, hyAc⟩
          have hyUc : y ∈ Uᶜ := fun hyU ↦ hyAc (by
            obtain ⟨w, hw, rfl⟩ := hyU
            exact ⟨⟨w.val, mem_closedBall_zero_iff.mpr hw.le⟩, rfl⟩)
          have : (⟨y, hyUc⟩ : ↥(Uᶜ : Set M)) ∈ (Subtype.val ⁻¹' W : Set ↥(Uᶜ : Set M)) := hyW
          rw [hW_eq] at this
          exact ⟨this, hyAc⟩
      rw [h_eq]
      exact hW_open.inter hA_closed.isOpen_compl
    let eB_sub : ↥(connectedComponent x) ≃ₜ B :=
      ((Topology.IsInducing.subtypeVal.isEmbedding.comp
        Topology.IsInducing.subtypeVal.isEmbedding).codRestrict B
        fun u ↦ ⟨u.val, u.property, rfl⟩).toHomeomorphOfSurjective
        (f := fun u : ↥(connectedComponent x) ↦ (⟨u.val.val, u, u.property, rfl⟩ : B))
        fun ⟨_, u, hu, rfl⟩ ↦ ⟨⟨u, hu⟩, rfl⟩
    let eB_disk : B ≃ₜ CompactClosedDisk2 := eB_sub.symm.trans φ
    let bdB : Set M := Subtype.val '' TopologicalSpace.manifoldBoundary2 B
    have hbdB_sub : bdB ⊆ (B ∩ (A \ U)) ∪ (B ∩ TopologicalSpace.manifoldBoundary2 M) := by
      classical
      intro y hy
      by_cases hyA : y ∈ A
      · left
        have hyB : y ∈ B := by
          obtain ⟨z, _, rfl⟩ := hy
          exact z.property
        exact ⟨hyB, hyA, fun hyU ↦ hB_sub_Uc hyB hyU⟩
      · right
        obtain ⟨z, hz_bd, rfl⟩ := hy
        refine ⟨z.property, ?_⟩
        by_contra hy_int
        have _ : IsTopologicalSurface ↥((TopologicalSpace.manifoldBoundary2 M)ᶜ : Set M) :=
          hM.isTopologicalSurface_compl_manifoldBoundary2
        obtain ⟨φ₀, hφ₀⟩ := IsTopologicalSurface.exists_openPartialHomeomorph
          (⟨z.val, hy_int⟩ : ↥((TopologicalSpace.manifoldBoundary2 M)ᶜ : Set M))
        let O_int : Set M := Subtype.val '' φ₀.source
        have hO_open : IsOpen O_int :=
          hM.isOpen_compl_manifoldBoundary2.isOpenEmbedding_subtypeVal.isOpenMap _ φ₀.open_source
        let S₀ : Set M := (B ∩ Aᶜ) ∩ O_int
        have hS₀_open : IsOpen S₀ := hB_open_Ac.inter hO_open
        have hz_S₀ : z.val ∈ S₀ := ⟨⟨z.property, hyA⟩, ⟨z.val, hy_int⟩, hφ₀, rfl⟩
        let S_B : Set B := Subtype.val ⁻¹' S₀
        have hS_B_open : IsOpen S_B := hS₀_open.preimage continuous_subtypeVal
        let T_B : Set (ℝ × ℝ) :=
          φ₀ '' ((Subtype.val : ↥((TopologicalSpace.manifoldBoundary2 M)ᶜ : Set M) → M) ⁻¹' S₀)
        have hT_B_open : IsOpen T_B := by
          let U_int : Set ↥((TopologicalSpace.manifoldBoundary2 M)ᶜ : Set M) :=
            Subtype.val ⁻¹' S₀
          have hU_int_open : IsOpen U_int := hS₀_open.preimage continuous_subtypeVal
          have hU_sub : U_int ⊆ φ₀.source := by
            rintro w ⟨_, ⟨w', hw', hww'⟩⟩
            rwa [Subtype.ext hww'.symm]
          exact φ₀.isOpen_image_of_subset_source hU_int_open hU_sub
        let fwdB : B → ℝ × ℝ := fun b ↦
          if hb : b.val ∈ (TopologicalSpace.manifoldBoundary2 M)ᶜ then φ₀ ⟨b.val, hb⟩ else (0, 0)
        let invB : ℝ × ℝ → B := fun p ↦
          if hp : p ∈ T_B then
            ⟨(φ₀.symm p).val, by
              obtain ⟨w, hw, hwp⟩ := hp
              have hw_src : w ∈ φ₀.source := by
                obtain ⟨_, ⟨w', hw', hww'⟩⟩ := hw
                rwa [Subtype.ext hww'.symm]
              have heq : φ₀.symm p = w := by rw [← hwp]; exact φ₀.left_inv hw_src
              rw [heq]
              exact hw.1.1⟩
          else z
        have hfwdB_eq : ∀ b : B, ∀ hb : b.val ∈ (TopologicalSpace.manifoldBoundary2 M)ᶜ,
            fwdB b = φ₀ ⟨b.val, hb⟩ := fun b hb ↦ by
          dsimp only [fwdB]
          split_ifs
          rfl
        have hinvB_eq : ∀ p : ℝ × ℝ, ∀ hp : p ∈ T_B,
            (invB p).val = (φ₀.symm p).val := fun p hp ↦ by
          simp [invB, hp]
        let ψ_plane : OpenPartialHomeomorph B (ℝ × ℝ) :=
          { toFun := fwdB
            invFun := invB
            source := S_B
            target := T_B
            map_source' := fun b hb ↦ by
              obtain ⟨hB_mem, ⟨w, hw_src, hwb⟩⟩ := hb
              have hb_int : b.val ∈ (TopologicalSpace.manifoldBoundary2 M)ᶜ := by
                rw [← hwb]; exact w.property
              rw [hfwdB_eq b hb_int]
              exact ⟨⟨b.val, hb_int⟩, ⟨hB_mem, ⟨w, hw_src, hwb⟩⟩, rfl⟩
            map_target' := fun p hp ↦ by
              obtain ⟨w, hw, hwp⟩ := hp
              have hw_src : w ∈ φ₀.source := by
                obtain ⟨_, ⟨w', hw', hww'⟩⟩ := hw
                rwa [Subtype.ext hww'.symm]
              have heq : φ₀.symm p = w := by rw [← hwp]; exact φ₀.left_inv hw_src
              change (invB p).val ∈ S₀
              rw [hinvB_eq p ⟨w, hw, hwp⟩, heq]
              exact hw
            left_inv' := fun b hb ↦ by
              obtain ⟨hB_mem, ⟨w, hw_src, hwb⟩⟩ := hb
              have hb_int : b.val ∈ (TopologicalSpace.manifoldBoundary2 M)ᶜ := by
                rw [← hwb]; exact w.property
              have hbw :
                  (⟨b.val, hb_int⟩ : ↥((TopologicalSpace.manifoldBoundary2 M)ᶜ : Set M)) = w :=
                Subtype.ext hwb.symm
              have hmem_T : fwdB b ∈ T_B := by
                rw [hfwdB_eq b hb_int]
                exact ⟨⟨b.val, hb_int⟩, ⟨hB_mem, ⟨w, hw_src, hwb⟩⟩, rfl⟩
              apply Subtype.ext
              rw [hinvB_eq _ hmem_T, hfwdB_eq b hb_int]
              exact congrArg Subtype.val (φ₀.left_inv (hbw ▸ hw_src))
            right_inv' := fun p hp ↦ by
              obtain ⟨w, hw, hwp⟩ := hp
              have hw_src : w ∈ φ₀.source := by
                obtain ⟨_, ⟨w', hw', hww'⟩⟩ := hw
                rwa [Subtype.ext hww'.symm]
              have heq : φ₀.symm p = w := by rw [← hwp]; exact φ₀.left_inv hw_src
              have hmem_int : (invB p).val ∈ (TopologicalSpace.manifoldBoundary2 M)ᶜ := by
                rw [hinvB_eq p ⟨w, hw, hwp⟩, heq]
                exact w.property
              have hinv_eq : (⟨(invB p).val, hmem_int⟩ :
                  ↥((TopologicalSpace.manifoldBoundary2 M)ᶜ : Set M)) = φ₀.symm p :=
                Subtype.ext (hinvB_eq p ⟨w, hw, hwp⟩)
              rw [hfwdB_eq (invB p) hmem_int, hinv_eq]
              have hp_tgt : p ∈ φ₀.target := by
                rw [← hwp]; exact φ₀.map_source hw_src
              exact φ₀.right_inv hp_tgt
            open_source := hS_B_open
            open_target := hT_B_open
            continuousOn_toFun := by
              rw [continuousOn_iff_continuous_domRestrict]
              let g : S_B → ℝ × ℝ := fun b ↦ φ₀ ⟨b.val.val, by
                obtain ⟨_, ⟨w, _, hwb⟩⟩ := b.property
                rw [← hwb]; exact w.property⟩
              have hg_cont : Continuous g :=
                φ₀.continuousOn_toFun.comp_continuous
                  (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _)
                  fun b ↦ by
                    obtain ⟨_, ⟨w, hw_src, hwb⟩⟩ := b.property
                    have heq : (⟨b.val.val, by rw [← hwb]; exact w.property⟩ :
                        ↥((TopologicalSpace.manifoldBoundary2 M)ᶜ : Set M)) = w :=
                      Subtype.ext hwb.symm
                    rwa [heq]
              refine hg_cont.congr fun b ↦ ?_
              obtain ⟨_, ⟨w, _, hwb⟩⟩ := b.property
              have hb_int : b.val.val ∈ (TopologicalSpace.manifoldBoundary2 M)ᶜ := by
                rw [← hwb]; exact w.property
              exact (hfwdB_eq b.val hb_int).symm
            continuousOn_invFun := by
              rw [continuousOn_iff_continuous_domRestrict]
              let hinv : T_B → ↥((TopologicalSpace.manifoldBoundary2 M)ᶜ : Set M) :=
                fun p ↦ φ₀.symm p.val
              have hh_cont : Continuous hinv :=
                φ₀.continuousOn_symm.comp_continuous continuous_subtypeVal fun ⟨p, hp⟩ ↦ by
                  have hp' : p ∈ T_B := hp
                  obtain ⟨w, hw, hwp⟩ := hp'
                  have hw_src : w ∈ φ₀.source := by
                    obtain ⟨_, ⟨w', hw', hww'⟩⟩ := hw
                    rwa [Subtype.ext hww'.symm]
                  have htgt : p ∈ φ₀.target := by
                    change φ₀ w = p at hwp
                    rw [← hwp]
                    exact φ₀.map_source hw_src
                  exact htgt
              refine Continuous.subtype_mk
                ((continuous_subtypeVal.comp hh_cont).congr fun ⟨p, hp⟩ ↦ ?_) _
              exact (hinvB_eq p hp).symm }
        exact TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart ψ_plane hz_S₀ hz_bd
    have hbdB_conn : IsConnected bdB := by
      have : bdB = (fun z : ↥(TopologicalSpace.manifoldBoundary2 CompactClosedDisk2) ↦
          (eB_disk.symm z.val : M)) '' Set.univ := by
        ext y
        simp only [bdB, Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
        constructor
        · rintro ⟨z, hz, hz_bd, rfl⟩
          have hmem : eB_disk ⟨z, hz⟩ ∈ TopologicalSpace.manifoldBoundary2 CompactClosedDisk2 :=
            (eB_disk.mem_manifoldBoundary2_iff ⟨z, hz⟩).mpr hz_bd
          refine ⟨(eB_disk ⟨z, hz⟩).val, (eB_disk ⟨z, hz⟩).property, ?_, ?_⟩
          · rw [manifoldBoundary2_compactClosedDisk2] at hmem ⊢
            exact hmem
          · simp
        · rintro ⟨w, hw, hw_bd, rfl⟩
          refine ⟨(eB_disk.symm ⟨w, hw⟩).val, (eB_disk.symm ⟨w, hw⟩).property, ?_, rfl⟩
          refine (eB_disk.mem_manifoldBoundary2_iff (eB_disk.symm ⟨w, hw⟩)).mp ?_
          simpa [manifoldBoundary2_compactClosedDisk2] using hw_bd
      rw [this]
      have _ : ConnectedSpace ↥(TopologicalSpace.manifoldBoundary2 CompactClosedDisk2) :=
        isConnected_iff_connectedSpace.mp isConnected_manifoldBoundary2_compactClosedDisk2
      exact isConnected_univ.image _
        (continuous_subtypeVal.comp
          (eB_disk.symm.continuous.comp continuous_subtypeVal)).continuousOn
    have hB_AU_ne : (B ∩ (A \ U)).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hB_sub_Ac : B ⊆ Aᶜ := fun y hyB hyA ↦
        Set.eq_empty_iff_forall_notMem.mp h_empty y ⟨hyB, hyA, fun hyU ↦ hB_sub_Uc hyB hyU⟩
      have hB_open_M : IsOpen B := by
        have : B = B ∩ Aᶜ := (Set.inter_eq_left.mpr hB_sub_Ac).symm
        rw [this]
        exact hB_open_Ac
      have hB_univ : B = Set.univ :=
        IsClopen.eq_univ ⟨hB_closed, hB_open_M⟩ hB_ne
      let w0 : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := ⟨0, mem_ball_zero_iff.mpr (by norm_num)⟩
      have h0_U : ψ w0 ∈ U := ⟨w0, by simp [w0], rfl⟩
      have h0_B : ψ w0 ∈ B := hB_univ ▸ Set.mem_univ _
      exact hB_sub_Uc h0_B h0_U
    let collar : Set M := ψ '' {w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | 1 ≤ ‖w.val‖}
    have hcollar_sub_Uc : collar ⊆ Uᶜ := by
      rintro y ⟨w, hw, rfl⟩ ⟨w', hw', hww'⟩
      have heq : w' = w := hψ_emb.injective hww'
      have hw1 : (1 : ℝ) ≤ ‖w.val‖ := hw
      have hwlt : ‖w'.val‖ < 1 := hw'
      rw [heq] at hwlt
      linarith
    have hcollar_sub_B : collar ⊆ B := by
      obtain ⟨y₀, hy₀B, hy₀A, hy₀Uc⟩ := hB_AU_ne
      obtain ⟨z₀, rfl⟩ := hy₀A
      have hz₀_eq1 : ‖z₀.val‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp z₀.property)
            (le_of_not_gt fun hlt ↦ hy₀Uc ?_)
        exact ⟨⟨z₀.val, mem_ball_zero_iff.mpr (lt_trans hlt one_lt_two)⟩, hlt, rfl⟩
      let w₀ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
        ⟨z₀.val, mem_ball_zero_iff.mpr (by rw [hz₀_eq1]; norm_num)⟩
      have hw₀_col : ψ w₀ ∈ collar := ⟨w₀, by change 1 ≤ ‖z₀.val‖; rw [hz₀_eq1], rfl⟩
      have hcollar_conn : IsConnected collar := connected_annulus_collar ψ hψ_emb
      let colUc : Set ↥(Uᶜ : Set M) := Subtype.val ⁻¹' collar
      have hcolUc_conn : IsPreconnected colUc := by
        let g : collar → ↥(Uᶜ : Set M) := fun u ↦ ⟨u.val, hcollar_sub_Uc u.property⟩
        have hg_cont : Continuous g := Continuous.subtype_mk continuous_subtypeVal _
        have _ : ConnectedSpace collar := isConnected_iff_connectedSpace.mp hcollar_conn
        have himg : Set.range g = colUc := by
          ext u
          simp only [Set.mem_range, colUc, Set.mem_preimage, Subtype.exists]
          exact ⟨fun ⟨a, ha, ha_eq⟩ ↦ ha_eq ▸ ha, fun hu ↦ ⟨u.val, hu, Subtype.ext rfl⟩⟩
        rw [← himg]
        exact (isConnected_range hg_cont).isPreconnected
      have hy₀_mem_cc : (⟨e z₀, hB_sub_Uc hy₀B⟩ : ↥(Uᶜ : Set M)) ∈ connectedComponent xUc := by
        have : (⟨e z₀, hB_sub_Uc hy₀B⟩ : ↥(Uᶜ : Set M)) ∈
            (Subtype.val ⁻¹' B : Set ↥(Uᶜ : Set M)) := hy₀B
        have h_eq : (Subtype.val ⁻¹' B : Set ↥(Uᶜ : Set M)) = connectedComponent xUc := by
          ext z
          simp only [Set.mem_preimage, B, Set.mem_image, Subtype.exists]
          constructor
          · rintro ⟨a₀, ha₀, ha_cc, hza⟩
            rw [← hcomp_eq]
            exact ⟨⟨a₀, ha₀⟩, ha_cc, Subtype.ext hza⟩
          · intro hz
            rw [← hcomp_eq] at hz
            obtain ⟨u, hu_cc, hu_eq⟩ := hz
            exact ⟨u.val, u.property, hu_cc, congrArg Subtype.val hu_eq⟩
        rwa [← h_eq]
      have hsub_cc : colUc ⊆ connectedComponent xUc := by
        have hcol_sub : colUc ⊆ connectedComponent (⟨e z₀, hB_sub_Uc hy₀B⟩ : ↥(Uᶜ : Set M)) :=
          hcolUc_conn.subset_connectedComponent hw₀_col
        rwa [← connectedComponent_eq hy₀_mem_cc] at hcol_sub
      intro y hy
      have hy_uc : (⟨y, hcollar_sub_Uc hy⟩ : ↥(Uᶜ : Set M)) ∈ connectedComponent xUc :=
        hsub_cc hy
      rw [← hcomp_eq] at hy_uc
      obtain ⟨u, hu_cc, hu_eq⟩ := hy_uc
      exact ⟨u, hu_cc, congrArg Subtype.val hu_eq⟩
    have hAU_sub_bdB : A \ U ⊆ bdB := by
      classical
      rintro y ⟨⟨z, rfl⟩, hyUc⟩
      have hz_eq1 : ‖z.val‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.mp z.property) (le_of_not_gt fun hlt ↦ hyUc ?_)
        exact ⟨⟨z.val, mem_ball_zero_iff.mpr (lt_trans hlt one_lt_two)⟩, hlt, rfl⟩
      let w : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
        ⟨z.val, mem_ball_zero_iff.mpr (by rw [hz_eq1]; norm_num)⟩
      have hyB : ψ w ∈ B := hcollar_sub_B ⟨w, by change 1 ≤ ‖z.val‖; rw [hz_eq1], rfl⟩
      let w0D : CompactClosedDisk2 := ⟨z.val, z.property⟩
      let u₀ := diskBoundaryUnitOrtho w0D
      have hu₀_norm : ‖u₀‖ ^ 2 = 1 := diskBoundaryUnitOrtho_norm_sq hz_eq1
      have hw_norm : ‖z.val‖ ^ 2 = 1 := by rw [hz_eq1, one_pow]
      have hu₀_inner : ⟪u₀, z.val⟫ = 0 := diskBoundaryUnitOrtho_inner_self w0D
      let P_ball : Set (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
        {v | |⟪v.val, u₀⟫| < 1 / 4 ∧ 0 < ⟪v.val, z.val⟫ ∧ ⟪v.val, z.val⟫ < 3 / 2}
      have hP_ball_open : IsOpen P_ball := by
        have h1 : IsOpen {v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | |⟪v.val, u₀⟫| < 1 / 4} :=
          isOpen_lt ((continuous_inner.comp
            (continuous_subtypeVal.prodMk continuous_const)).abs) continuous_const
        have h2 : IsOpen {v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | 0 < ⟪v.val, z.val⟫} :=
          isOpen_lt continuous_const (continuous_inner.comp
            (continuous_subtypeVal.prodMk continuous_const))
        have h3 : IsOpen {v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 | ⟪v.val, z.val⟫ < 3 / 2} :=
          isOpen_lt (continuous_inner.comp
            (continuous_subtypeVal.prodMk continuous_const)) continuous_const
        exact h1.inter (h2.inter h3)
      let P_B : Set B := Subtype.val ⁻¹' (ψ '' P_ball)
      have hP_B_open : IsOpen P_B :=
        (hψ_emb.isOpenMap _ hP_ball_open).preimage continuous_subtypeVal
      let T_half : Set (ℝ × Set.Ici (0 : ℝ)) :=
        {q | |q.1| < 1 / 4 ∧ Real.sqrt (1 - q.1 ^ 2) + q.2.val < 3 / 2}
      have hT_half_open : IsOpen T_half :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt
            ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))).add
              (continuous_subtypeVal.comp continuous_snd))
            continuous_const)
      let fwdB : B → ℝ × Set.Ici (0 : ℝ) := fun b ↦
        if hb : b.val ∈ ψ '' P_ball then
          let v := hb.choose
          (⟪v.val, u₀⟫, ⟨max 0 (⟪v.val, z.val⟫ - Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2)), le_max_left _ _⟩)
        else (0, ⟨0, le_rfl⟩)
      let invB : ℝ × Set.Ici (0 : ℝ) → B := fun q ↦
        if hq : q ∈ T_half then
          let v_raw : EuclideanSpace ℝ (Fin 2) :=
            q.1 • u₀ + (Real.sqrt (1 - q.1 ^ 2) + q.2.val) • z.val
          let hv_ball : v_raw ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
            rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by norm_num),
              diskBoundary_norm_sq_ortho (z₀ := w0D) hz_eq1]
            have hq1 : q.1 ^ 2 < 1 / 16 := by nlinarith [sq_abs q.1, abs_nonneg q.1, hq.1]
            have hnonneg : 0 ≤ Real.sqrt (1 - q.1 ^ 2) + q.2.val :=
              add_nonneg (Real.sqrt_nonneg _) q.2.property
            have hbd : (Real.sqrt (1 - q.1 ^ 2) + q.2.val) ^ 2 < 9 / 4 := by nlinarith [hq.2]
            linarith
          let hv_ge1 : 1 ≤ ‖v_raw‖ := by
            have hq1 : q.1 ^ 2 < 1 / 16 := by nlinarith [sq_abs q.1, abs_nonneg q.1, hq.1]
            have hrt : Real.sqrt (1 - q.1 ^ 2) ^ 2 = 1 - q.1 ^ 2 := Real.sq_sqrt (by linarith)
            have hsq : 1 ≤ ‖v_raw‖ ^ 2 := by
              rw [diskBoundary_norm_sq_ortho (z₀ := w0D) hz_eq1]
              have hq2 : 0 ≤ q.2.val := q.2.property
              nlinarith [Real.sqrt_nonneg (1 - q.1 ^ 2)]
            nlinarith [norm_nonneg v_raw]
          ⟨ψ ⟨v_raw, hv_ball⟩, hcollar_sub_B ⟨⟨v_raw, hv_ball⟩, hv_ge1, rfl⟩⟩
        else ⟨ψ w, hyB⟩
      have hinvB_eq : ∀ q (hq : q ∈ T_half),
          (invB q).val = ψ ⟨q.1 • u₀ + (Real.sqrt (1 - q.1 ^ 2) + q.2.val) • z.val, by
            rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by norm_num),
              diskBoundary_norm_sq_ortho (z₀ := w0D) hz_eq1]
            have hq1 : q.1 ^ 2 < 1 / 16 := by nlinarith [sq_abs q.1, abs_nonneg q.1, hq.1]
            have hnonneg : 0 ≤ Real.sqrt (1 - q.1 ^ 2) + q.2.val :=
              add_nonneg (Real.sqrt_nonneg _) q.2.property
            have hbd : (Real.sqrt (1 - q.1 ^ 2) + q.2.val) ^ 2 < 9 / 4 := by nlinarith [hq.2]
            linarith⟩ := fun q hq ↦ by
        simp [invB, hq]
      have hfwd_eq : ∀ (b : B) (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2),
          v ∈ P_ball → ψ v = b.val →
          fwdB b = (⟪v.val, u₀⟫,
            ⟨max 0 (⟪v.val, z.val⟫ - Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2)), le_max_left _ _⟩) := by
        intro b v hv hvb
        dsimp only [fwdB]
        split_ifs with h
        · have heqv : h.choose = v := hψ_emb.injective (h.choose_spec.2.trans hvb.symm)
          rw [heqv]
        · exact absurd ⟨v, hv, hvb⟩ h
      have hb_ge1 : ∀ (b : B) (v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2),
          ψ v = b.val → 1 ≤ ‖v.val‖ := fun b v hvb ↦ by
        by_contra hlt
        push Not at hlt
        exact hB_sub_Uc b.property ⟨v, hlt, hvb⟩
      let ψ_half : OpenPartialHomeomorph B (ℝ × Set.Ici (0 : ℝ)) :=
        { toFun := fwdB
          invFun := invB
          source := P_B
          target := T_half
          map_source' := fun b hb ↦ by
            obtain ⟨v, hvP, hvb⟩ := hb
            rw [hfwd_eq b v hvP hvb]
            have hv_ge : 1 ≤ ‖v.val‖ := hb_ge1 b v hvb
            have hv_sq : 1 ≤ ⟪v.val, u₀⟫ ^ 2 + ⟪v.val, z.val⟫ ^ 2 := by
              have hdec := diskBoundary_ortho_decomp (z₀ := w0D) hz_eq1 v.val
              rw [← diskBoundary_norm_sq_ortho (z₀ := w0D) hz_eq1, ← hdec]
              exact one_le_pow₀ hv_ge
            have hrt : Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) ≤ ⟪v.val, z.val⟫ := by
              rw [Real.sqrt_le_iff]
              exact ⟨hvP.2.1.le, by linarith⟩
            refine ⟨hvP.1, ?_⟩
            change Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) + max 0 _ < 3 / 2
            rw [max_eq_right (sub_nonneg.mpr hrt)]
            linarith [hvP.2.2]
          map_target' := fun q hq ↦ by
            let v_raw : EuclideanSpace ℝ (Fin 2) :=
              q.1 • u₀ + (Real.sqrt (1 - q.1 ^ 2) + q.2.val) • z.val
            have h1 : ⟪v_raw, u₀⟫ = q.1 := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_self_eq_norm_sq, hu₀_norm, real_inner_comm, hu₀_inner]
              ring
            have h2 : ⟪v_raw, z.val⟫ = Real.sqrt (1 - q.1 ^ 2) + q.2.val := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                hu₀_inner, real_inner_self_eq_norm_sq, hw_norm]
              ring
            have hq1 : q.1 ^ 2 < 1 / 16 := by nlinarith [sq_abs q.1, abs_nonneg q.1, hq.1]
            have hrt : 0 < Real.sqrt (1 - q.1 ^ 2) := Real.sqrt_pos.mpr (by linarith)
            refine ⟨⟨v_raw, _⟩, ⟨by simpa [h1] using hq.1, ?_, ?_⟩, (hinvB_eq q hq).symm⟩
            · change 0 < ⟪v_raw, z.val⟫
              rw [h2]
              have hq2 : 0 ≤ q.2.val := q.2.property
              linarith
            · change ⟪v_raw, z.val⟫ < 3 / 2
              rw [h2]; exact hq.2
          left_inv' := fun b hb ↦ by
            obtain ⟨v, hvP, hvb⟩ := hb
            rw [hfwd_eq b v hvP hvb]
            have hv_ge : 1 ≤ ‖v.val‖ := hb_ge1 b v hvb
            have hv_sq : 1 ≤ ⟪v.val, u₀⟫ ^ 2 + ⟪v.val, z.val⟫ ^ 2 := by
              have hdec := diskBoundary_ortho_decomp (z₀ := w0D) hz_eq1 v.val
              rw [← diskBoundary_norm_sq_ortho (z₀ := w0D) hz_eq1, ← hdec]
              exact one_le_pow₀ hv_ge
            have hrt : Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) ≤ ⟪v.val, z.val⟫ := by
              rw [Real.sqrt_le_iff]
              exact ⟨hvP.2.1.le, by linarith⟩
            have hT : (⟪v.val, u₀⟫,
                ⟨max 0 (⟪v.val, z.val⟫ - Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2)), le_max_left _ _⟩) ∈
                T_half := by
              refine ⟨hvP.1, ?_⟩
              change Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) + max 0 _ < 3 / 2
              rw [max_eq_right (sub_nonneg.mpr hrt)]
              linarith [hvP.2.2]
            apply Subtype.ext
            rw [hinvB_eq _ hT, ← hvb]
            refine congrArg ψ (Subtype.ext ?_)
            change ⟪v.val, u₀⟫ • u₀ + (Real.sqrt (1 - ⟪v.val, u₀⟫ ^ 2) + max 0 _) • z.val = v.val
            rw [max_eq_right (sub_nonneg.mpr hrt), add_sub_cancel]
            exact (diskBoundary_ortho_decomp (z₀ := w0D) hz_eq1 v.val).symm
          right_inv' := fun q hq ↦ by
            let v_raw : EuclideanSpace ℝ (Fin 2) :=
              q.1 • u₀ + (Real.sqrt (1 - q.1 ^ 2) + q.2.val) • z.val
            have h1 : ⟪v_raw, u₀⟫ = q.1 := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_self_eq_norm_sq, hu₀_norm, real_inner_comm, hu₀_inner]
              ring
            have h2 : ⟪v_raw, z.val⟫ = Real.sqrt (1 - q.1 ^ 2) + q.2.val := by
              rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                hu₀_inner, real_inner_self_eq_norm_sq, hw_norm]
              ring
            have hq1 : q.1 ^ 2 < 1 / 16 := by nlinarith [sq_abs q.1, abs_nonneg q.1, hq.1]
            have hrt : 0 < Real.sqrt (1 - q.1 ^ 2) := Real.sqrt_pos.mpr (by linarith)
            have hv_ball : v_raw ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
              rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by norm_num),
                diskBoundary_norm_sq_ortho (z₀ := w0D) hz_eq1]
              have hnonneg : 0 ≤ Real.sqrt (1 - q.1 ^ 2) + q.2.val :=
                add_nonneg (Real.sqrt_nonneg _) q.2.property
              have hbd : (Real.sqrt (1 - q.1 ^ 2) + q.2.val) ^ 2 < 9 / 4 := by nlinarith [hq.2]
              linarith
            have hvP : (⟨v_raw, hv_ball⟩ : ball (0 : EuclideanSpace ℝ (Fin 2)) 2) ∈ P_ball := by
              refine ⟨by simpa [h1] using hq.1, ?_, ?_⟩
              · change 0 < ⟪v_raw, z.val⟫
                rw [h2]
                have hq2 : 0 ≤ q.2.val := q.2.property
                linarith
              · change ⟪v_raw, z.val⟫ < 3 / 2
                rw [h2]; exact hq.2
            change fwdB (invB q) = q
            rw [hfwd_eq (invB q) ⟨v_raw, hv_ball⟩ hvP (hinvB_eq q hq).symm]
            refine Prod.ext h1 (Subtype.ext ?_)
            change max 0 (⟪v_raw, z.val⟫ - Real.sqrt (1 - ⟪v_raw, u₀⟫ ^ 2)) = q.2.val
            rw [h1, h2, add_sub_cancel_left, max_eq_right q.2.property]
          open_source := hP_B_open
          open_target := hT_half_open
          continuousOn_toFun := by
            rw [continuousOn_iff_continuous_domRestrict]
            have _ : Nonempty (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := ⟨w⟩
            let eψ := hψ_emb.toOpenPartialHomeomorph
            have hsub_rng : ∀ b : P_B, b.val.val ∈ Set.range ψ := fun b ↦ by
              obtain ⟨v, _, hvb⟩ := b.property
              exact ⟨v, hvb⟩
            let vmap : P_B → ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun b ↦
              eψ.symm b.val.val
            have hvmap_cont : Continuous vmap :=
              eψ.continuousOn_symm.comp_continuous
                (continuous_subtypeVal.comp continuous_subtypeVal) fun b ↦ by
                  simpa [eψ] using hsub_rng b
            have hvmap_eq : ∀ b : P_B, ψ (vmap b) = b.val.val := fun b ↦ by
              simpa [eψ, vmap] using eψ.right_inv (by simpa [eψ] using hsub_rng b)
            let g : P_B → ℝ × Set.Ici (0 : ℝ) := fun b ↦
              (⟪(vmap b).val, u₀⟫,
                ⟨max 0 (⟪(vmap b).val, z.val⟫ - Real.sqrt (1 - ⟪(vmap b).val, u₀⟫ ^ 2)),
                  le_max_left _ _⟩)
            have hg_cont : Continuous g :=
              (continuous_inner.comp
                ((continuous_subtypeVal.comp hvmap_cont).prodMk continuous_const)).prodMk
                (Continuous.subtype_mk (continuous_const.max
                  ((continuous_inner.comp
                    ((continuous_subtypeVal.comp hvmap_cont).prodMk continuous_const)).sub
                    (Real.continuous_sqrt.comp (continuous_const.sub
                      ((continuous_inner.comp
                        ((continuous_subtypeVal.comp hvmap_cont).prodMk continuous_const)).pow
                        2))))) _)
            refine hg_cont.congr fun b ↦ ?_
            obtain ⟨v, hvP, hvb⟩ := b.property
            have hv_eq : vmap b = v := hψ_emb.injective ((hvmap_eq b).trans hvb.symm)
            rw [Set.domRestrict_apply, hfwd_eq b.val v hvP hvb]
            simp [g, hv_eq]
          continuousOn_invFun := by
            rw [continuousOn_iff_continuous_domRestrict]
            let inv0 : T_half → EuclideanSpace ℝ (Fin 2) := fun q ↦
              q.val.1 • u₀ + (Real.sqrt (1 - q.val.1 ^ 2) + q.val.2.val) • z.val
            have hinv0_cont : Continuous inv0 :=
              ((continuous_fst.comp continuous_subtypeVal).smul continuous_const).add
                (((Real.continuous_sqrt.comp (continuous_const.sub
                  ((continuous_fst.comp continuous_subtypeVal).pow 2))).add
                  (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))).smul
                  continuous_const)
            have hcont_M : Continuous (fun q : T_half ↦
                ψ ⟨inv0 q, by
                  rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _),
                    Real.sqrt_lt' (by norm_num),
                    diskBoundary_norm_sq_ortho (z₀ := w0D) hz_eq1]
                  have hq1 : q.val.1 ^ 2 < 1 / 16 :=
                    by nlinarith [sq_abs q.val.1, abs_nonneg q.val.1, q.property.1]
                  have hnonneg : 0 ≤ Real.sqrt (1 - q.val.1 ^ 2) + q.val.2.val :=
                    add_nonneg (Real.sqrt_nonneg _) q.val.2.property
                  have hbd : (Real.sqrt (1 - q.val.1 ^ 2) + q.val.2.val) ^ 2 < 9 / 4 :=
                    by nlinarith [q.property.2]
                  linarith⟩) :=
              hψ_emb.continuous.comp (Continuous.subtype_mk hinv0_cont _)
            refine Continuous.subtype_mk (hcont_M.congr fun ⟨q, hq⟩ ↦ ?_) _
            exact (hinvB_eq q hq).symm }
      have hw_P : (⟨ψ w, hyB⟩ : B) ∈ ψ_half.source := by
        refine ⟨w, ⟨?_, ?_, ?_⟩, rfl⟩
        · rw [real_inner_comm, hu₀_inner, abs_zero]; norm_num
        · rw [real_inner_self_eq_norm_sq, hw_norm]; norm_num
        · rw [real_inner_self_eq_norm_sq, hw_norm]; norm_num
      have hbd_val : (ψ_half ⟨ψ w, hyB⟩).2.val = 0 := by
        rw [show ψ_half ⟨ψ w, hyB⟩ = fwdB ⟨ψ w, hyB⟩ from rfl,
          hfwd_eq ⟨ψ w, hyB⟩ w ⟨by rw [real_inner_comm, hu₀_inner, abs_zero]; norm_num,
            by rw [real_inner_self_eq_norm_sq, hw_norm]; norm_num,
            by rw [real_inner_self_eq_norm_sq, hw_norm]; norm_num⟩ rfl]
        change max 0 (⟪w.val, z.val⟫ - Real.sqrt (1 - ⟪w.val, u₀⟫ ^ 2)) = 0
        have hwz : (w.val : EuclideanSpace ℝ (Fin 2)) = z.val := rfl
        have hzu : ⟪z.val, u₀⟫ = 0 := by rw [real_inner_comm, hu₀_inner]
        rw [hwz, hzu, real_inner_self_eq_norm_sq, hw_norm]
        simp
      exact ⟨⟨ψ w, hyB⟩,
        (TopologicalSpace.mem_manifoldBoundary2_iff _).mpr ⟨ψ_half, hw_P, hbd_val⟩, rfl⟩
    have hbdB_disj_bdM : Disjoint bdB (TopologicalSpace.manifoldBoundary2 M) := by
      let C₁ : Set M := A \ U
      let C₂ : Set M := TopologicalSpace.manifoldBoundary2 M
      have hC₁_eq :
          C₁ = e '' {z : CompactClosedDisk2 | ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
        ext y
        simp only [C₁, A, Set.mem_sdiff, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨z, rfl⟩, hyU⟩
          have hz1 : ‖z.val‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp z.property)
            (le_of_not_gt fun hlt ↦ hyU ⟨⟨z.val, mem_ball_zero_iff.mpr (lt_trans hlt one_lt_two)⟩,
              hlt, rfl⟩)
          exact ⟨z, hz1, rfl⟩
        · rintro ⟨z, hz1, rfl⟩
          refine ⟨⟨z, rfl⟩, fun ⟨w, hw, hwe⟩ ↦ ?_⟩
          have hwe' : ψ w = ψ ⟨z.val, mem_ball_zero_iff.mpr
              (lt_of_le_of_lt (mem_closedBall_zero_iff.mp z.property) one_lt_two)⟩ := hwe
          have := congrArg (fun u : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ↦ ‖u.val‖)
            (hψ_emb.injective hwe')
          change ‖w.val‖ = ‖z.val‖ at this
          have hwlt : ‖w.val‖ < 1 := hw
          linarith
      have hC₁_closed : IsClosed C₁ := by
        rw [hC₁_eq]
        exact ((isClosed_eq (continuous_norm.comp continuous_subtypeVal)
          continuous_const).isCompact.image he_cont).isClosed
      have hC₂_closed : IsClosed C₂ := hM.isClosed_manifoldBoundary2
      have hC₁₂_disj : Disjoint C₁ C₂ :=
        Set.disjoint_left.mpr fun y hy1 hy2 ↦ he_int hy1.1 hy2
      have hbdB_ne1 : (bdB ∩ C₁).Nonempty := by
        obtain ⟨y₀, hy₀B, hy₀C1⟩ := hB_AU_ne
        exact ⟨y₀, hAU_sub_bdB hy₀C1, hy₀C1⟩
      have hbdB_sub' : bdB ⊆ C₁ ∪ C₂ := fun y hy ↦ (hbdB_sub hy).imp (fun h ↦ h.2) (fun h ↦ h.2)
      have hbdB_sub_C1 : bdB ⊆ C₁ := by
        have h_clopen : IsClopen (Subtype.val ⁻¹' C₁ : Set bdB) := by
          refine ⟨hC₁_closed.preimage continuous_subtypeVal, ?_⟩
          have : (Subtype.val ⁻¹' C₁ : Set bdB) = (Subtype.val ⁻¹' C₂ : Set bdB)ᶜ := by
            ext ⟨y, hy⟩
            simp only [Set.mem_preimage, Set.mem_compl_iff]
            exact ⟨fun h1 h2 ↦ Set.disjoint_left.mp hC₁₂_disj h1 h2,
              fun h2 ↦ (hbdB_sub' hy).resolve_right h2⟩
          rw [this]
          exact (hC₂_closed.preimage continuous_subtypeVal).isOpen_compl
        have _ : ConnectedSpace bdB := isConnected_iff_connectedSpace.mp hbdB_conn
        have h_ne : (Subtype.val ⁻¹' C₁ : Set bdB).Nonempty := by
          obtain ⟨y₀, hy₀bd, hy₀C1⟩ := hbdB_ne1
          exact ⟨⟨y₀, hy₀bd⟩, hy₀C1⟩
        have h_univ : (Subtype.val ⁻¹' C₁ : Set bdB) = Set.univ :=
          IsClopen.eq_univ h_clopen h_ne
        intro y hy
        have : (⟨y, hy⟩ : bdB) ∈ (Subtype.val ⁻¹' C₁ : Set bdB) := h_univ ▸ Set.mem_univ _
        exact this
      exact Set.disjoint_left.mpr fun y hy1 hy2 ↦
        Set.disjoint_left.mp hC₁₂_disj (hbdB_sub_C1 hy1) hy2
    have hB_disj_bdM : Disjoint B (TopologicalSpace.manifoldBoundary2 M) := by
      classical
      rw [Set.disjoint_left]
      intro y hyB hy_bdM
      have hyAc : y ∈ Aᶜ := fun hyA ↦ he_int hyA hy_bdM
      obtain ⟨χ_bd, hyχ_bd, hχ_0⟩ := (TopologicalSpace.mem_manifoldBoundary2_iff y).mp hy_bdM
      let S₀ : Set M := (B ∩ Aᶜ) ∩ χ_bd.source
      have hS₀_open : IsOpen S₀ := hB_open_Ac.inter χ_bd.open_source
      let S_B : Set B := Subtype.val ⁻¹' S₀
      have hS_B_open : IsOpen S_B := hS₀_open.preimage continuous_subtypeVal
      let T_B : Set (ℝ × Set.Ici (0 : ℝ)) := χ_bd '' S₀
      have hT_B_open : IsOpen T_B :=
        χ_bd.isOpen_image_of_subset_source hS₀_open Set.inter_subset_right
      let invB : ℝ × Set.Ici (0 : ℝ) → B := fun q ↦
        if hq : q ∈ T_B then
          ⟨χ_bd.symm q, by
            obtain ⟨w, hw, hwq⟩ := hq
            have heq : χ_bd.symm q = w := by rw [← hwq]; exact χ_bd.left_inv hw.2
            rw [heq]
            exact hw.1.1⟩
        else ⟨y, hyB⟩
      have hinvB_eq : ∀ q : ℝ × Set.Ici (0 : ℝ), ∀ hq : q ∈ T_B,
          (invB q).val = χ_bd.symm q := fun q hq ↦ by
        simp [invB, hq]
      let ψ_halfM : OpenPartialHomeomorph B (ℝ × Set.Ici (0 : ℝ)) :=
        { toFun := fun b ↦ χ_bd b.val
          invFun := invB
          source := S_B
          target := T_B
          map_source' := fun b hb ↦ ⟨b.val, hb, rfl⟩
          map_target' := fun q hq ↦ by
            obtain ⟨w, hw, hwq⟩ := hq
            have heq : χ_bd.symm q = w := by rw [← hwq]; exact χ_bd.left_inv hw.2
            change (invB q).val ∈ S₀
            rw [hinvB_eq q ⟨w, hw, hwq⟩, heq]
            exact hw
          left_inv' := fun b hb ↦ by
            have hmem : χ_bd b.val ∈ T_B := ⟨b.val, hb, rfl⟩
            apply Subtype.ext
            rw [hinvB_eq _ hmem]
            exact χ_bd.left_inv hb.2
          right_inv' := fun q hq ↦ by
            obtain ⟨w, hw, hwq⟩ := hq
            rw [hinvB_eq q ⟨w, hw, hwq⟩]
            exact χ_bd.right_inv (hwq ▸ χ_bd.map_source hw.2)
          open_source := hS_B_open
          open_target := hT_B_open
          continuousOn_toFun := χ_bd.continuousOn_toFun.comp continuous_subtypeVal.continuousOn
            fun b hb ↦ hb.2
          continuousOn_invFun := by
            rw [continuousOn_iff_continuous_domRestrict]
            have hh : Continuous fun q : T_B ↦ χ_bd.symm q.val :=
              χ_bd.continuousOn_symm.comp_continuous continuous_subtypeVal fun ⟨q, hq⟩ ↦ by
                have hq' : q ∈ T_B := hq
                obtain ⟨w, hw, hwq⟩ := hq'
                have hsrc : w ∈ χ_bd.source := hw.2
                change q ∈ χ_bd.target
                rw [← hwq]
                exact χ_bd.map_source hsrc
            refine Continuous.subtype_mk (hh.congr fun ⟨q, hq⟩ ↦ ?_) _
            exact (hinvB_eq q hq).symm }
      have hy_bdB : y ∈ bdB :=
        ⟨⟨y, hyB⟩, (TopologicalSpace.mem_manifoldBoundary2_iff (⟨y, hyB⟩ : B)).mpr
          ⟨ψ_halfM, ⟨⟨hyB, hyAc⟩, hyχ_bd⟩, hχ_0⟩, rfl⟩
      exact Set.disjoint_left.mp hbdB_disj_bdM hy_bdB hy_bdM
    have hbdB_eq_AU : bdB = A \ U := by
      refine Subset.antisymm (fun y hy ↦ ?_) hAU_sub_bdB
      rcases hbdB_sub hy with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact False.elim (Set.disjoint_left.mp hbdB_disj_bdM hy h2)
    have hAB_inter : A ∩ B = A \ U := by
      ext y
      constructor
      · rintro ⟨hyA, hyB⟩
        exact ⟨hyA, fun hyU ↦ hB_sub_Uc hyB hyU⟩
      · rintro hyAU
        refine ⟨hyAU.1, ?_⟩
        have hy_bdB := hAU_sub_bdB hyAU
        obtain ⟨z, _, rfl⟩ := hy_bdB
        exact z.property
    have hA_closed : IsClosed A := (isCompact_range he_cont).isClosed
    have hAB_univ : A ∪ B = Set.univ := by
      have hAB_closed : IsClosed (A ∪ B) := hA_closed.union hB_closed
      have hAB_open : IsOpen (A ∪ B) := by
        have h_eq : A ∪ B = Set.range ψ ∪ (B ∩ Aᶜ) := by
          ext y
          simp only [Set.mem_union, Set.mem_range, Set.mem_inter_iff, Set.mem_compl_iff]
          constructor
          · rintro (hyA | hyB)
            · obtain ⟨z, rfl⟩ := hyA
              left
              exact ⟨⟨z.val, mem_ball_zero_iff.mpr
                (lt_of_le_of_lt (mem_closedBall_zero_iff.mp z.property) one_lt_two)⟩, rfl⟩
            · by_cases hyA : y ∈ A
              · obtain ⟨z, rfl⟩ := hyA
                left
                exact ⟨⟨z.val, mem_ball_zero_iff.mpr
                  (lt_of_le_of_lt (mem_closedBall_zero_iff.mp z.property) one_lt_two)⟩, rfl⟩
              · right; exact ⟨hyB, hyA⟩
          · rintro (⟨w, rfl⟩ | ⟨hyB, _⟩)
            · by_cases hw : ‖w.val‖ ≤ 1
              · left; exact ⟨⟨w.val, mem_closedBall_zero_iff.mpr hw⟩, rfl⟩
              · push Not at hw
                right; exact hcollar_sub_B ⟨w, hw.le, rfl⟩
            · right; exact hyB
        rw [h_eq]
        exact hψ_emb.isOpen_range.union hB_open_Ac
      exact IsClopen.eq_univ ⟨hAB_closed, hAB_open⟩
        ⟨e ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩, Or.inl ⟨_, rfl⟩⟩
    let eA_disk : CompactClosedDisk2 ≃ₜ A :=
      (he_emb.codRestrict A fun z ↦ ⟨z, rfl⟩).toHomeomorphOfSurjective
        (f := fun z ↦ ⟨e z, z, rfl⟩) fun ⟨_, z, rfl⟩ ↦ ⟨z, rfl⟩
    have hAe : ∀ y : A, (y : M) ∈ B ↔ ‖(eA_disk.symm y : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      intro ⟨y, hyA⟩
      have he_eq : e (eA_disk.symm ⟨y, hyA⟩) = y :=
        congrArg Subtype.val (eA_disk.apply_symm_apply ⟨y, hyA⟩)
      constructor
      · intro hyB
        have hyAU : y ∈ A \ U := by rw [← hAB_inter]; exact ⟨hyA, hyB⟩
        refine le_antisymm (mem_closedBall_zero_iff.mp (eA_disk.symm ⟨y, hyA⟩).property)
          (le_of_not_gt fun hlt ↦ hyAU.2 ?_)
        exact ⟨⟨(eA_disk.symm ⟨y, hyA⟩).val, mem_ball_zero_iff.mpr (lt_trans hlt one_lt_two)⟩,
          hlt, he_eq⟩
      · intro hnorm1
        have hy_notU : y ∉ U := by
          rintro ⟨w, hw, hwy⟩
          have hwe' : ψ w = ψ ⟨(eA_disk.symm ⟨y, hyA⟩).val, mem_ball_zero_iff.mpr
              (lt_of_le_of_lt (mem_closedBall_zero_iff.mp (eA_disk.symm ⟨y, hyA⟩).property)
                one_lt_two)⟩ := hwy.trans he_eq.symm
          have hnorm := congrArg (fun v : ball (0 : EuclideanSpace ℝ (Fin 2)) 2 ↦ ‖v.val‖)
            (hψ_emb.injective hwe')
          change ‖w.val‖ = ‖(eA_disk.symm ⟨y, hyA⟩ : EuclideanSpace ℝ (Fin 2))‖ at hnorm
          have hwlt : ‖w.val‖ < 1 := hw
          linarith
        have hyAU : y ∈ A \ U := ⟨hyA, hy_notU⟩
        rw [← hAB_inter] at hyAU
        exact hyAU.2
    have hBe : ∀ y : B, (y : M) ∈ A ↔ ‖(eB_disk y : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      intro ⟨y, hyB⟩
      constructor
      · intro hyA
        have hyAU : y ∈ A \ U := by rw [← hAB_inter]; exact ⟨hyA, hyB⟩
        obtain ⟨b, hb_bd, hby⟩ := hbdB_eq_AU ▸ hyAU
        have hb_eq : b = ⟨y, hyB⟩ := Subtype.ext hby
        rw [hb_eq] at hb_bd
        have hmem := (eB_disk.mem_manifoldBoundary2_iff ⟨y, hyB⟩).mpr hb_bd
        rw [manifoldBoundary2_compactClosedDisk2] at hmem
        exact hmem
      · intro hnorm1
        have hmem : eB_disk ⟨y, hyB⟩ ∈ TopologicalSpace.manifoldBoundary2 CompactClosedDisk2 := by
          rw [manifoldBoundary2_compactClosedDisk2]
          exact hnorm1
        have hb_bd : (⟨y, hyB⟩ : B) ∈ TopologicalSpace.manifoldBoundary2 B :=
          (eB_disk.mem_manifoldBoundary2_iff ⟨y, hyB⟩).mp hmem
        have hy_bdB : y ∈ bdB := ⟨⟨y, hyB⟩, hb_bd, rfl⟩
        exact (hbdB_eq_AU ▸ hy_bdB).1
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 := by
      rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    obtain ⟨hS2⟩ := TauCeti.nonempty_homeomorph_sphere_of_union_closedBall
      (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 2)) hfin
      hA_closed hB_closed hAB_univ eA_disk.symm eB_disk hAe hBe
    exact hne.false hS2
  exact ⟨e, ⟨isSurfaceWithBoundary_compactClosedDisk2, connectedSpace_compactClosedDisk2,
    hM, he_emb, he_ess⟩, he_int⟩

end Topology

end
