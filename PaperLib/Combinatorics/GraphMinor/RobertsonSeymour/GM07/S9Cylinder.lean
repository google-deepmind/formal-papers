/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S9CylinderPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S9DiscSphere
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S7
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S8
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.CuffForest
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscsInSurface
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S2ChordGap
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S3SubspaceArcs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S3NormalPuncturedPaths
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S3BoundaryLinked
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S3CandidateExistence
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S3Alpha
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S3NearPlanarCircle
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S3LoopCuffClassification
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S3ThetaSurrounding

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S9Cylinder`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S9CylinderPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Topology Function Graph PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11
    PaperLib.GraphMinor.GM12
universe u

/-- **Graph Minors VII, (9.3), Claim 2** (page 245):
"*Claim 2. As a drawing in $\Sigma'$, $G$ satisfies $\alpha(G) \ge r$.*" -/
theorem lemma_9_3_claim_2 {S Z : Type u} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace Z] [T2Space Z] [ConnectedSpace Z]
    (hCS_Z : IsClosedSurface Z) (hSphZ : IsSphere Z) {j : S → Z} (hj : IsClosedEmbedding j)
    (G : Drawing S) {F₁ F₂ barI₁ barI₂ : Set S} {u v z : S} {r m : ℕ}
    (hDisj : Disjoint F₁ F₂)
    (hbarI₁_norm : G.IsNormal barI₁) (hbarI₂_norm : G.IsNormal barI₂)
    (hbarI₁_ends : IsLineWithEnds barI₁ u z) (hbarI₂_ends : IsLineWithEnds barI₂ z v)
    (hu : u ∈ barI₁ ∩ F₂) (hbarI₁_disj : Disjoint barI₁ F₁)
    (hv : v ∈ barI₂ ∩ F₁) (hbarI₂_disj : Disjoint barI₂ F₂)
    (h2r : 2 * r ≤ m)
    (hbarI₁_ncard : (G.V ∩ barI₁).ncard = r) (hbarI₂_ncard : (G.V ∩ barI₂).ncard = m - r)
    (hmin : ∀ F : Set S, G.IsNormal F → IsLine F → (F ∩ F₁).Nonempty → (F ∩ F₂).Nonempty →
      m ≤ (G.V ∩ F).ncard)
    {D₁ D₂ D₃ E₁ E₂ E₁' E₂' : Set Z}
    (hD₁ : IsClosedDisc D₁) (hD₂ : IsClosedDisc D₂) (hD₃ : IsClosedDisc D₃)
    (hP_disj : Pairwise (fun i k : Fin 3 => Disjoint (![D₁, D₂, D₃] i) (![D₁, D₂, D₃] k)))
    (havoid : ∀ i : Fin 3, (embedDrawing hj G).U ∩ ![D₁, D₂, D₃] i =
      (embedDrawing hj G).V ∩ discBd (![D₁, D₂, D₃] i))
    (hrange_eq : range j = discComplement ![D₁, D₂])
    (hE₁ : IsClosedDisc E₁) (hbE₁ : discBd E₁ = j '' F₁)
    (hE₂ : IsClosedDisc E₂) (hbE₂ : discBd E₂ = j '' F₂)
    (hE₁' : IsClosedDisc E₁') (hbE₁' : discBd E₁' = j '' F₁) (hE₁'_compl : E₁' = (discInt E₁)ᶜ)
    (hE₂' : IsClosedDisc E₂') (hE₂'_compl : E₂' = (discInt E₂)ᶜ)
    (hD₁_in_E₂ : D₁ ⊆ discInt E₂) (hE₂_in_E₁ : E₂ ⊆ discInt E₁)
    (hD₂_in_E₁' : D₂ ⊆ discInt E₁') (hE₁'_in_E₂' : E₁' ⊆ discInt E₂')
    (hbarI₁_in_E₁ : j '' barI₁ ⊆ discInt E₁) (hbarI₂_in_E₂' : j '' barI₂ ⊆ discInt E₂')
    (hjz_D₃ : j z ∈ discInt D₃)
    (hk12 : r ≤ maxDisjointPaths G F₁ F₂) :
    let P : Fin 3 → Set Z := ![D₁, D₂, D₃]
    let hP : ∀ i, IsClosedDisc (P i) := fun i => by
      fin_cases i
      · exact hD₁
      · exact hD₂
      · exact hD₃
    r ≤ alpha (drawingInSubspace (embedDrawing hj G) (discComplement P)
      (drawing_support_subset_discComplement hCS_Z (embedDrawing hj G) P hP hP_disj havoid)) := by
  classical
  intro P hP
  have hmanZ : ∀ x : Z, IsManifoldPoint x := fun x => (hCS_Z.2.2 x).isManifoldPoint
  let Γ := embedDrawing hj G
  let C_sub := discComplement P
  let S' : Type u := ↥C_sub
  have hS' : IsSurface S' := discComplement_isSurface hCS_Z P hP hP_disj
  have : T2Space S' := hS'.2.1
  have : ConnectedSpace S' := Subtype.connectedSpace (discComplement_isConnected hCS_Z P hP hP_disj)
  have hUC_G := drawing_support_subset_discComplement hCS_Z Γ P hP hP_disj havoid
  let G'_draw := drawingInSubspace Γ C_sub hUC_G
  have hcuffs_eq := discComplement_cuffs_eq hCS_Z P hP hP_disj
  have hcuffs_ne : (cuffs S').Nonempty := by
    rw [hcuffs_eq]
    exact ⟨_, 0, rfl⟩
  have hbd_ne : bd S' ≠ ∅ := by
    rw [← sUnion_cuffs]
    obtain ⟨C₀, hC₀⟩ := hcuffs_ne
    obtain ⟨x₀, hx₀⟩ := isOArc_nonempty (cuff_isOArc hS' hC₀)
    exact ne_empty_iff_nonempty.mpr ⟨x₀, C₀, hC₀, hx₀⟩
  have hnsS' : ¬ IsSphere S' := not_isSphere_of_bd_ne_empty hbd_ne
  have hex_cand : ∃ X', IsAlphaCandidate G'_draw X' :=
    exists_alphaCandidate_of_two_prescribed_cuffs hCS_Z Γ P hP hP_disj
      (Or.inr (by simp)) havoid (by decide : (0 : Fin 3) ≠ 1)
  have h51 : GM07Theorem51Statement.{u} := fun M _ hM _ X hX_solid hX_ne =>
    @theorem_5_1_proof M _ hM _ X hX_solid hX_ne
  have hP₂ : ∀ i : Fin 2, IsClosedDisc (![D₁, D₂] i) := fun i => by
    fin_cases i
    · exact hD₁
    · exact hD₂
  have hP₂_disj : Pairwise (fun i k : Fin 2 => Disjoint (![D₁, D₂] i) (![D₁, D₂] k)) :=
      fun i k hik => by
    fin_cases i <;> fin_cases k
    · exact (hik rfl).elim
    · exact hP_disj (by decide : (0 : Fin 3) ≠ 1)
    · exact hP_disj (by decide : (1 : Fin 3) ≠ 0)
    · exact (hik rfl).elim
  have hC_sub_range : C_sub ⊆ range j := by
    rw [hrange_eq]
    intro w hw
    rw [mem_discComplement_iff hCS_Z P hP hP_disj] at hw
    rw [mem_discComplement_iff hCS_Z ![D₁, D₂] hP₂ hP₂_disj]
    intro i
    fin_cases i
    · exact hw 0
    · exact hw 1
  apply alpha_ge_of_schismatic_counts G'_draw hex_cand (exists_schismatic_of_isAlphaCandidate hS'
      hnsS' G'_draw)
  intro X' hX'_sch hX'_norm
  -- Step 1: Extract two O-arcs B₁, B₂ ⊆ X' surrounding distinct cuffs of S'
  have hex_two_cuffs : ∃ (B₁ B₂ : Set S') (K₁ K₂ : Set S'),
      B₁ ⊆ X' ∧ B₂ ⊆ X' ∧ IsOArc B₁ ∧ IsOArc B₂ ∧
      SurroundsCuff B₁ K₁ ∧ SurroundsCuff B₂ K₂ ∧ K₁ ≠ K₂ := by
    rcases hX'_sch.1 with hO | hX1 | hX2 | hX3
    · exfalso
      have hval_oarc : IsOArc ((Subtype.val : S' → Z) '' X') := by
        obtain ⟨φ⟩ := hO
        exact ⟨φ.trans (IsEmbedding.subtypeVal.homeomorphImage X')⟩
      obtain ⟨M₁, M₂, -, hM₁, hM₂, hbM₁, hbM₂, hcupM, hcapM, -, -⟩ :=
        sphere_disc Z hSphZ _ hval_oarc
      have hdisj_idx : ∀ k : Fin 3, ¬ (P k ⊆ M₁ ∧ P k ⊆ M₂) := by
        intro k ⟨hk1, hk2⟩
        obtain ⟨q, hq⟩ := (hP k).nonempty_discInt
        have hq_cap : q ∈ M₁ ∩ M₂ := ⟨hk1 hq.1, hk2 hq.1⟩
        rw [hcapM] at hq_cap
        obtain ⟨y, _, rfl⟩ := hq_cap
        exact hq.2 (discComplement_inter_disc_subset_boundary hCS_Z P hP k ⟨y.property, hq.1⟩)
      have hone_M : (∀ i k : Fin 3, P i ⊆ M₁ → P k ⊆ M₁ → i = k) ∨
          (∀ i k : Fin 3, P i ⊆ M₂ → P k ⊆ M₂ → i = k) := by
        by_contra hnot
        push Not at hnot
        obtain ⟨⟨i₁, k₁, hi₁, hk₁, hne₁⟩, ⟨i₂, k₂, hi₂, hk₂, hne₂⟩⟩ := hnot
        have hcard₁ : 2 ≤ (Finset.univ.filter (fun i : Fin 3 => P i ⊆ M₁)).card :=
          Finset.one_lt_card.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩,
            k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁⟩, hne₁⟩
        have hcard₂ : 2 ≤ (Finset.univ.filter (fun i : Fin 3 => P i ⊆ M₂)).card :=
          Finset.one_lt_card.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂⟩,
            k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂⟩, hne₂⟩
        have hdisj_fin : Disjoint (Finset.univ.filter (fun i : Fin 3 => P i ⊆ M₁))
            (Finset.univ.filter (fun i : Fin 3 => P i ⊆ M₂)) := by
          rw [Finset.disjoint_left]
          intro k hkM₁ hkM₂
          exact hdisj_idx k ⟨(Finset.mem_filter.mp hkM₁).2, (Finset.mem_filter.mp hkM₂).2⟩
        have hle3 : (Finset.univ.filter (fun i : Fin 3 => P i ⊆ M₁) ∪
            Finset.univ.filter (fun i : Fin 3 => P i ⊆ M₂)).card ≤ Fintype.card (Fin 3) :=
          Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj_fin, Fintype.card_fin] at hle3
        omega
      rcases hone_M with hone₁ | hone₂
      · exact hX'_sch.2.1 (isNearPlanar_of_bounds_disc_including_at_most_one hCS_Z P hP hP_disj
          hM₁ hbM₁ hone₁)
      · exact hX'_sch.2.1 (isNearPlanar_of_bounds_disc_including_at_most_one hCS_Z P hP hP_disj
          hM₂ hbM₂ hone₂)
    · obtain ⟨B₁, B₂, P_line, a, b, hB₁, hB₂, hdisB, hP_line, ha, hb, hPB₁, hPB₂, rfl⟩ := hX1
      obtain ⟨K₁, K₂, hs₁, hs₂, hneK⟩ :=
        surrounding_cuffs_of_schismatic_x1 hS' hcuffs_ne hB₁ hB₂ hdisB hP_line ha hb hPB₁ hPB₂
            hX'_sch
      exact ⟨B₁, B₂, K₁, K₂, subset_union_left.trans subset_union_left,
        subset_union_right.trans subset_union_left, hB₁, hB₂, hs₁, hs₂, hneK⟩
    · obtain ⟨B₁, B₂, a, hB₁, hB₂, hcapB, rfl⟩ := hX2
      obtain ⟨K₁, K₂, hs₁, hs₂, hneK⟩ :=
        surrounding_cuffs_of_schismatic_x2 hS' hcuffs_ne hB₁ hB₂ hcapB hX'_sch
      exact ⟨B₁, B₂, K₁, K₂, subset_union_left, subset_union_right, hB₁, hB₂, hs₁, hs₂, hneK⟩
    · obtain ⟨P₁, P₂, P₃, a, b, hab, hP₁, hP₂, hP₃, h12, h13, h23, rfl⟩ := hX3
      obtain ⟨K₁, K₂, _, hs₁, hs₂, _, hne12, _, _⟩ :=
        surrounding_pairs_of_schismatic_theta hS' hcuffs_ne hab hP₁ hP₂ hP₃ h12 h13 h23 hX'_sch
      exact ⟨P₁ ∪ P₂, P₁ ∪ P₃, K₁, K₂, subset_union_left,
        union_subset (subset_union_left.trans subset_union_left) subset_union_right,
        isOArc_union_of_lines_inter_eq_ends hP₁ hP₂ h12,
        isOArc_union_of_lines_inter_eq_ends hP₁ hP₃ h13, hs₁, hs₂, hne12⟩
  obtain ⟨B₁, B₂, K₁, K₂, hB₁_sub, hB₂_sub, hB₁_oarc, hB₂_oarc, hs₁, hs₂, hK₁K₂_ne⟩ := hex_two_cuffs
  have hK₁_mem : K₁ ∈ cuffs S' := hs₁.1
  have hK₂_mem : K₂ ∈ cuffs S' := hs₂.1
  rw [hcuffs_eq] at hK₁_mem hK₂_mem
  obtain ⟨i₁, rfl⟩ := hK₁_mem
  obtain ⟨i₂, rfl⟩ := hK₂_mem
  have hi₁i₂_ne : i₁ ≠ i₂ := by
    rintro rfl
    exact hK₁K₂_ne rfl
  -- Step 2: Pull X' back to S as X := unliftEdge j C_sub X'
  let X : Set S := unliftEdge j C_sub X'
  have hX'_val_range : (Subtype.val : S' → Z) '' X' ⊆ range j :=
    (image_subset_iff.mpr fun y _ => y.property).trans hC_sub_range
  have hjX_eq : j '' X = (Subtype.val : S' → Z) '' X' :=
    image_unliftEdge_of_subset hX'_val_range
  obtain ⟨hX'_sol, hX'_conn⟩ := hX'_sch.isSolid_and_isConnected hS'
  have hX'_arc : IsArcConnected X' := theorem_11_4_proof hS' hX'_conn hX'_sol.1
  have hX_arc : IsArcConnected X := by
    intro a ⟨a', ha', hja⟩ b ⟨b', hb', hjb⟩ hab
    have ha'b' : a' ≠ b' := fun h =>
      hab (hj.injective (hja.symm.trans ((congrArg Subtype.val h).trans hjb)))
    obtain ⟨R', hR'_sub, fR, hfR0, hfR1⟩ := hX'_arc a' ha' b' hb' ha'b'
    let R : Set S := unliftEdge j C_sub R'
    have hR_sub : R ⊆ X := fun x ⟨y, hy, hyx⟩ => ⟨y, hR'_sub hy, hyx⟩
    have hR'_range : (Subtype.val : S' → Z) '' R' ⊆ range j :=
      (image_mono hR'_sub).trans hX'_val_range
    let eR : R' ≃ₜ R := unliftEdgeHomeomorph hj.isEmbedding hR'_range
    have hjeR : ∀ y : R', j (eR y).val = y.val.val := fun y =>
      congrArg Subtype.val ((hj.isEmbedding.homeomorphImage R).apply_symm_apply
        ⟨y.val.val, (image_unliftEdge_of_subset hR'_range).symm ▸ ⟨y.val, y.property, rfl⟩⟩)
    let φ : unitInterval ≃ₜ R := fR.trans eR
    have hφ0 : (φ 0).val = a := hj.injective (by
      change j (eR (fR 0)).val = j a
      rw [hjeR, hfR0, hja])
    have hφ1 : (φ 1).val = b := hj.injective (by
      change j (eR (fR 1)).val = j b
      rw [hjeR, hfR1, hjb])
    exact ⟨R, hR_sub, φ, hφ0, hφ1⟩
  have hX_pre : IsPreconnected X := by
    let e := unliftEdgeHomeomorph hj.isEmbedding hX'_val_range
    have himg : (Subtype.val ∘ e) '' univ = X := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact (e y).property
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
    have : ConnectedSpace X' := Subtype.connectedSpace hX'_conn
    rw [← himg]
    exact isPreconnected_univ.image _ (continuous_subtypeVal.comp e.continuous).continuousOn
  have hX_norm : G.IsNormal X :=
    drawingInSubspace_embedDrawing_isNormal_unliftEdge hj G C_sub hUC_G hX'_norm
  have hVX_eq : (X' ∩ G'_draw.V).ncard = (G.V ∩ X).ncard := by
    rw [inter_comm, drawingInSubspace_embedDrawing_V_inter_unliftEdge_ncard hj G C_sub hUC_G X']
  rw [hVX_eq]
  have hmeets_E := meets_F₁_or_F₂_of_meets_E hj hE₁ hbE₁ hE₂ hbE₂ hE₁' hE₁'_compl hE₂' hE₂'_compl
    hE₂_in_E₁ hE₁'_in_E₂' hbarI₁_in_E₁ hbarI₂_in_E₂' hX_pre
  -- Step 3: For each surrounding circle B_m, obtain the disc D_m in Z
  obtain ⟨D_B₁, hDB₁, hbdB₁, honeB₁⟩ :=
    surrounding_bounds_disc_including_exactly_one hCS_Z P hP hP_disj i₁ hB₁_oarc hs₁
  obtain ⟨D_B₂, hDB₂, hbdB₂, honeB₂⟩ :=
    surrounding_bounds_disc_including_exactly_one hCS_Z P hP hP_disj i₂ hB₂_oarc hs₂
  have hbdB₁_sub : discBd D_B₁ ⊆ C_sub := by rw [hbdB₁]; rintro _ ⟨y, _, rfl⟩; exact y.property
  have hbdB₂_sub : discBd D_B₂ ⊆ C_sub := by rw [hbdB₂]; rintro _ ⟨y, _, rfl⟩; exact y.property
  have hDB₁_K := discBd_meets_K₁_or_K₂ hCS_Z hSphZ hj hbarI₁_ends hbarI₂_ends hu hv
    hD₁ hD₂ hD₃ hE₂ hbE₂ hE₁' hbE₁' hD₁_in_E₂ hD₂_in_E₁' hjz_D₃ hDB₁ hbdB₁_sub
  have hDB₂_K := discBd_meets_K₁_or_K₂ hCS_Z hSphZ hj hbarI₁_ends hbarI₂_ends hu hv
    hD₁ hD₂ hD₃ hE₂ hbE₂ hE₁' hbE₁' hD₁_in_E₂ hD₂_in_E₁' hjz_D₃ hDB₂ hbdB₂_sub
  have hX_meets_K₁ : (j '' X ∩ (E₂ ∪ j '' barI₁)).Nonempty := by
    rw [hjX_eq]
    have h02 : (i₁ = 0 ∨ i₁ = 2) ∨ (i₂ = 0 ∨ i₂ = 2) := by
      fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hi₁i₂_ne rfl).elim | decide
    rcases h02 with hi₁ | hi₂
    · have hne : (discBd D_B₁ ∩ (E₂ ∪ j '' barI₁)).Nonempty := by
        apply hDB₁_K.1
        rcases hi₁ with rfl | rfl
        · exact Or.inl ⟨(honeB₁ 0).mpr rfl, fun h =>
              by have := (honeB₁ 2).mp h; revert this; decide⟩
        · exact Or.inr ⟨fun h => by have := (honeB₁ 0).mp h; revert this; decide,
              (honeB₁ 2).mpr rfl⟩
      rw [hbdB₁] at hne
      exact hne.mono (inter_subset_inter_left _ (image_mono hB₁_sub))
    · have hne : (discBd D_B₂ ∩ (E₂ ∪ j '' barI₁)).Nonempty := by
        apply hDB₂_K.1
        rcases hi₂ with rfl | rfl
        · exact Or.inl ⟨(honeB₂ 0).mpr rfl, fun h =>
              by have := (honeB₂ 2).mp h; revert this; decide⟩
        · exact Or.inr ⟨fun h => by have := (honeB₂ 0).mp h; revert this; decide,
              (honeB₂ 2).mpr rfl⟩
      rw [hbdB₂] at hne
      exact hne.mono (inter_subset_inter_left _ (image_mono hB₂_sub))
  have hX_meets_K₂ : (j '' X ∩ (E₁' ∪ j '' barI₂)).Nonempty := by
    rw [hjX_eq]
    have h12 : (i₁ = 1 ∨ i₁ = 2) ∨ (i₂ = 1 ∨ i₂ = 2) := by
      fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hi₁i₂_ne rfl).elim | decide
    rcases h12 with hi₁ | hi₂
    · have hne : (discBd D_B₁ ∩ (E₁' ∪ j '' barI₂)).Nonempty := by
        apply hDB₁_K.2
        rcases hi₁ with rfl | rfl
        · exact Or.inl ⟨(honeB₁ 1).mpr rfl, fun h =>
              by have := (honeB₁ 2).mp h; revert this; decide⟩
        · exact Or.inr ⟨fun h => by have := (honeB₁ 1).mp h; revert this; decide,
              (honeB₁ 2).mpr rfl⟩
      rw [hbdB₁] at hne
      exact hne.mono (inter_subset_inter_left _ (image_mono hB₁_sub))
    · have hne : (discBd D_B₂ ∩ (E₁' ∪ j '' barI₂)).Nonempty := by
        apply hDB₂_K.2
        rcases hi₂ with rfl | rfl
        · exact Or.inl ⟨(honeB₂ 1).mpr rfl, fun h =>
              by have := (honeB₂ 2).mp h; revert this; decide⟩
        · exact Or.inr ⟨fun h => by have := (honeB₂ 1).mp h; revert this; decide,
              (honeB₂ 2).mpr rfl⟩
      rw [hbdB₂] at hne
      exact hne.mono (inter_subset_inter_left _ (image_mono hB₂_sub))
  -- Step 4: Case split on whether j '' X meets E₁' or E₂
  by_cases hXE₁' : (j '' X ∩ E₁').Nonempty
  · exact ncard_ge_of_arcConnected_meets G hDisj hbarI₁_norm hbarI₂_norm
      hbarI₁_ends hbarI₂_ends hu hbarI₁_disj hv hbarI₂_disj h2r hbarI₁_ncard hbarI₂_ncard hmin
      hX_norm hX_arc (Or.inl (hmeets_E.1 ⟨hXE₁', hX_meets_K₁⟩))
  · by_cases hXE₂ : (j '' X ∩ E₂).Nonempty
    · exact ncard_ge_of_arcConnected_meets G hDisj hbarI₁_norm hbarI₂_norm
        hbarI₁_ends hbarI₂_ends hu hbarI₁_disj hv hbarI₂_disj h2r hbarI₁_ncard hbarI₂_ncard hmin
        hX_norm hX_arc (Or.inr (hmeets_E.2 ⟨hXE₂, hX_meets_K₂⟩))
    · -- Neither E₁' nor E₂ meets j '' X; take the circle B₀ ⊆ X' surrounding P 0 or P 1
      have hex_B₀ : ∃ (B₀ : Set S') (D₀ : Set Z) (i₀ : Fin 3),
          B₀ ⊆ X' ∧ IsClosedDisc D₀ ∧ discBd D₀ = (Subtype.val : S' → Z) '' B₀ ∧
          (∀ k, P k ⊆ D₀ ↔ k = i₀) ∧ (i₀ = 0 ∨ i₀ = 1) := by
        have h01 : (i₁ = 0 ∨ i₁ = 1) ∨ (i₂ = 0 ∨ i₂ = 1) := by
          fin_cases i₁ <;> fin_cases i₂ <;> first | exact (hi₁i₂_ne rfl).elim | decide
        rcases h01 with hi₁ | hi₂
        · exact ⟨B₁, D_B₁, i₁, hB₁_sub, hDB₁, hbdB₁, honeB₁, hi₁⟩
        · exact ⟨B₂, D_B₂, i₂, hB₂_sub, hDB₂, hbdB₂, honeB₂, hi₂⟩
      obtain ⟨B₀, D₀, i₀, hB₀_sub, hD₀, hbdD₀, honeD₀, hi₀⟩ := hex_B₀
      let A : Set S := unliftEdge j C_sub B₀
      have hA_sub_X : A ⊆ X := fun x ⟨y, hy, hyx⟩ => ⟨y, hB₀_sub hy, hyx⟩
      have hA_norm : G.IsNormal A := fun x hx => hX_norm ⟨hA_sub_X hx.1, hx.2⟩
      have hB₀_val_range : (Subtype.val : S' → Z) '' B₀ ⊆ range j :=
        (image_mono hB₀_sub).trans hX'_val_range
      have hjA_eq : j '' A = discBd D₀ := by
        rw [hbdD₀, image_unliftEdge_of_subset hB₀_val_range]
      have hbdD₀_disj_E₁' : Disjoint E₁' (discBd D₀) := by
        rw [← hjA_eq, disjoint_left]
        intro w hwE₁' hwA
        exact hXE₁' ⟨w, image_mono hA_sub_X hwA, hwE₁'⟩
      have hbdD₀_disj_E₂ : Disjoint E₂ (discBd D₀) := by
        rw [← hjA_eq, disjoint_left]
        intro w hwE₂ hwA
        exact hXE₂ ⟨w, image_mono hA_sub_X hwA, hwE₂⟩
      obtain ⟨D₀', hD₀', _, hD₀'_compl, _⟩ := exists_compl_disc_in_sphere hSphZ hD₀
      have hcov_S : (j ⁻¹' D₀) ∪ (j ⁻¹' D₀') = univ ∧ (j ⁻¹' D₀') ∪ (j ⁻¹' D₀) = univ := by
        have h1 : (j ⁻¹' D₀) ∪ (j ⁻¹' D₀') = univ := by
          ext x
          simp only [mem_union, mem_preimage, hD₀'_compl, mem_compl_iff, discInt, mem_sdiff,
              not_and, not_not, mem_univ, iff_true]
          by_cases hx : j x ∈ D₀
          · exact Or.inl hx
          · exact Or.inr fun h => (hx h).elim
        exact ⟨h1, union_comm (j ⁻¹' D₀) (j ⁻¹' D₀') ▸ h1⟩
      have hinter_S : (j ⁻¹' D₀) ∩ (j ⁻¹' D₀') ⊆ A ∧ (j ⁻¹' D₀') ∩ (j ⁻¹' D₀) ⊆ A := by
        have h1 : (j ⁻¹' D₀) ∩ (j ⁻¹' D₀') ⊆ A := by
          intro x ⟨hxD₀, hxD₀'⟩
          rw [mem_preimage, hD₀'_compl, mem_compl_iff, discInt, mem_sdiff, not_and, not_not]
              at hxD₀'
          have hjx_A : j x ∈ j '' A := hjA_eq ▸ hxD₀' hxD₀
          obtain ⟨x', hx'A, hx'_eq⟩ := hjx_A
          exact hj.injective hx'_eq ▸ hx'A
        exact ⟨h1, inter_comm (j ⁻¹' D₀) (j ⁻¹' D₀') ▸ h1⟩
      obtain ⟨p₁, hp₁⟩ := hD₁.nonempty_discInt
      obtain ⟨p₂, hp₂⟩ := hD₂.nonempty_discInt
      have hp₁_E₂ : p₁ ∈ E₂ := (hD₁_in_E₂ hp₁.1).1
      have hp₂_E₁' : p₂ ∈ E₁' := (hD₂_in_E₁' hp₂.1).1
      have hVA_le : (G.V ∩ A).ncard ≤ (G.V ∩ X).ncard :=
        Set.ncard_le_ncard (inter_subset_inter_right G.V hA_sub_X) (G.finite_V.inter_of_left X)
      rcases hi₀ with rfl | rfl
      · -- i₀ = 0: D₁ ⊆ D₀ and ¬ D₂ ⊆ D₀
        have hp₁_D₀ : p₁ ∈ D₀ := (honeD₀ 0).mpr rfl hp₁.1
        have hD₂_not : ¬ D₂ ⊆ D₀ := fun h => by have := (honeD₀ 1).mp h; revert this; decide
        have hE₂_in_D₀ : E₂ ⊆ discInt D₀ := by
          rcases hD₀.side hmanZ hE₂.isPreconnected hbdD₀_disj_E₂ with hin | hout
          · exact hin
          · exact (disjoint_left.mp hout hp₁_E₂ hp₁_D₀).elim
        have hE₁'_in_D₀' : E₁' ⊆ D₀' := by
          rcases hD₀.side hmanZ hE₁'.isPreconnected hbdD₀_disj_E₁' with hin | hout
          · exfalso
            apply hD₂_not
            intro w hwD₂
            exact (hin (hD₂_in_E₁' hwD₂).1).1
          · rw [hD₀'_compl]
            intro w hwE₁' hwD₀
            exact disjoint_left.mp hout hwE₁' hwD₀.1
        have hF₁_in_D₀' : F₁ ⊆ j ⁻¹' D₀' := fun x hx =>
          hE₁'_in_D₀' (Surface.discBd_subset E₁' (hbE₁'.symm ▸ mem_image_of_mem j hx))
        have hF₂_in_D₀ : F₂ ⊆ j ⁻¹' D₀ := fun x hx =>
          (hE₂_in_D₀ (Surface.discBd_subset E₂ (hbE₂.symm ▸ mem_image_of_mem j hx))).1
        have hk_le := maxDisjointPaths_le_of_closed_cover G hA_norm
          (hD₀'.isClosed.preimage hj.continuous) (hD₀.isClosed.preimage hj.continuous)
          hcov_S.2 hinter_S.2 hF₁_in_D₀' hF₂_in_D₀
        exact (hk12.trans hk_le).trans hVA_le
      · -- i₀ = 1: D₂ ⊆ D₀ and ¬ D₁ ⊆ D₀
        have hp₂_D₀ : p₂ ∈ D₀ := (honeD₀ 1).mpr rfl hp₂.1
        have hD₁_not : ¬ D₁ ⊆ D₀ := fun h => by have := (honeD₀ 0).mp h; revert this; decide
        have hE₁'_in_D₀ : E₁' ⊆ discInt D₀ := by
          rcases hD₀.side hmanZ hE₁'.isPreconnected hbdD₀_disj_E₁' with hin | hout
          · exact hin
          · exact (disjoint_left.mp hout hp₂_E₁' hp₂_D₀).elim
        have hE₂_in_D₀' : E₂ ⊆ D₀' := by
          rcases hD₀.side hmanZ hE₂.isPreconnected hbdD₀_disj_E₂ with hin | hout
          · exfalso
            apply hD₁_not
            intro w hwD₁
            exact (hin (hD₁_in_E₂ hwD₁).1).1
          · rw [hD₀'_compl]
            intro w hwE₂ hwD₀
            exact disjoint_left.mp hout hwE₂ hwD₀.1
        have hF₁_in_D₀ : F₁ ⊆ j ⁻¹' D₀ := fun x hx =>
          (hE₁'_in_D₀ (Surface.discBd_subset E₁' (hbE₁'.symm ▸ mem_image_of_mem j hx))).1
        have hF₂_in_D₀' : F₂ ⊆ j ⁻¹' D₀' := fun x hx =>
          hE₂_in_D₀' (Surface.discBd_subset E₂ (hbE₂.symm ▸ mem_image_of_mem j hx))
        have hk_le := maxDisjointPaths_le_of_closed_cover G hA_norm
          (hD₀.isClosed.preimage hj.continuous) (hD₀'.isClosed.preimage hj.continuous)
          hcov_S.1 hinter_S.1 hF₁_in_D₀ hF₂_in_D₀'
        exact (hk12.trans hk_le).trans hVA_le

end PaperLib.GraphMinor.GM07
