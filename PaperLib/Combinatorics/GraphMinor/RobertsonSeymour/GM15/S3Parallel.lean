/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3ParallelPart2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Crosscap
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S9a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Collar
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77

/-!
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Parallel`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3ParallelPart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology Metric
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM12 GM14
open scoped unitInterval
universe u v w
section Theorem34

/-- The proof of Graph Minors XV, (3.4), pages 122–123, in a chart of $\bar\Lambda$ in which the
paths $P_1, \dots, P_{k-1}$ are the vertical chords at `parallelX k j`. The chart `g` maps the unit
circle onto $bd(\Lambda)$ by `p_circ`, with $v_i$ at the angle `parallelModelAngle k i`.
`theorem_3_4_proof` (`GraphMinor/GM15/Section3Given.lean`) moves any paths across $\Lambda$ onto
these chords and then applies this. -/
theorem theorem_3_4_of_chart {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u}
    {β : Type v} (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ k : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (Λ : Set S) (v : Fin (2 * k) → S) (i_k i_last : Fin (2 * k))
    (hSpan : IsSigmaSpan G H η θ_star θ T_star T) (hd : HasTangleMetric H θ T d)
    (hΛ : Λ ∈ H.R) (hOArc : IsOArc (subBd Λ)) (hk : 3 ≤ k)
    (hNodup_v : (List.ofFn v).Nodup) (hv_mem : ∀ i : Fin (2 * k), v i ∈ H.V ∩ subBd Λ)
    (hFree_v : IsFreeSet H.toHypergraph T θ (range v))
    (hik : i_k.val = k - 1) (hilast : i_last.val = 2 * k - 1)
    (p_circ : Circle ≃ₜ ↥(subBd Λ))
    (hp_circ_v : ∀ i : Fin (2 * k), (p_circ (Circle.exp (parallelModelAngle k i.val))).val = v i)
    {h : S → ℂ} {g : ℂ → S} (c : IsChart (closure Λ) h g)
    (hg_circ : ∀ w : Circle, g w = (p_circ w).val)
    (H' : Drawing S) (η' : SpanEmbedding H' G) (P' : Fin (k - 1) → Drawing S)
    (hH'_U : H'.U = H.U ∪ ⋃ j : Fin (k - 1), g '' vertChord (parallelX k j))
    (hH'_V : H'.V = H.V ∪ ⋃ j : Fin (k - 1), (P' j).V)
    (hH'_E : H'.E = H.E ∪ ⋃ j : Fin (k - 1), (P' j).E)
    (hSub_H : H.IsSubdrawing H')
    (hP' : ∀ j : Fin (k - 1), (P' j).U = g '' vertChord (parallelX k j) ∧
      (P' j).IsPathBetween (v ⟨j.val, by omega⟩) (v ⟨2 * k - 2 - j.val, by omega⟩) ∧
      (P' j).IsSubdrawing H' ∧ v ⟨j.val, by omega⟩ ∈ (P' j).V ∧
      v ⟨2 * k - 2 - j.val, by omega⟩ ∈ (P' j).V)
    (hP'_disj : Pairwise (fun i j => Disjoint (P' i).U (P' j).U))
    (hvm_H : ∀ x ∈ H.V, η'.vMap x = η.vMap x) (hem_H : ∀ e ∈ H.E, η'.eMap e = η.eMap e) :
    ∃ (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d' : Set S → Set S → ℕ) (r₁ r₂ : Set S),
      IsSigmaSpan G H' η' θ_star θ T_star T' ∧
      HasTangleMetric H' θ T' d' ∧
      r₁ ∈ H'.R ∧ r₂ ∈ H'.R ∧ r₁ ⊆ Λ ∧ r₂ ⊆ Λ ∧
      H'.interSet (univ \ Λ) = H ∧
      H'.U \ Λ = H.U ∧
      T' = GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ ∧
      (∀ x ∈ H.A, ∀ y ∈ H.A, d x y ≤ d' x y) ∧
      IsOArc (subBd r₁) ∧ IsOArc (subBd r₂) ∧
      (H'.interSet (subBd r₁)).IsCircuit ∧ (H'.interSet (subBd r₂)).IsCircuit ∧
      v i_k ∈ subBd r₁ ∧ v i_last ∈ subBd r₂ ∧
      (∀ w₁ w₂ w₃ w₄ : S,
        w₁ ∈ H.V ∩ subBd Λ → w₂ ∈ H.V ∩ subBd Λ →
        w₃ ∈ H.V ∩ subBd Λ → w₄ ∈ H.V ∩ subBd Λ →
        (List.ofFn (fun j : Fin (k - 1) => v ⟨j.val, by omega⟩) ++ [w₁, w₂, w₃, w₄] ++
          List.ofFn (fun j : Fin k => v ⟨k + j.val, by omega⟩)).Nodup →
        GM12.IsListedInOrderOn (subBd Λ)
          (List.ofFn (fun j : Fin (k - 1) => v ⟨j.val, by omega⟩) ++ [w₁, w₂, w₃, w₄] ++
            List.ofFn (fun j : Fin k => v ⟨k + j.val, by omega⟩)) →
        w₁ ∈ (H'.interSet (subBd r₁)).V ∧ w₂ ∈ (H'.interSet (subBd r₁)).V ∧
        w₃ ∈ (H'.interSet (subBd r₁)).V ∧ w₄ ∈ (H'.interSet (subBd r₁)).V ∧
        OccurInCircuitOrder (H'.interSet (subBd r₁)) w₁ w₂ w₃ w₄) ∧
      (∀ u₁ u₂ u₃ u₄ : S,
        u₁ ∈ H.V ∩ subBd Λ → u₂ ∈ H.V ∩ subBd Λ →
        u₃ ∈ H.V ∩ subBd Λ → u₄ ∈ H.V ∩ subBd Λ →
        (List.ofFn (fun j : Fin (2 * k - 1) => v ⟨j.val, by omega⟩) ++ [u₁, u₂, u₃, u₄]).Nodup →
        GM12.IsListedInOrderOn (subBd Λ)
          (List.ofFn (fun j : Fin (2 * k - 1) => v ⟨j.val, by omega⟩) ++ [u₁, u₂, u₃, u₄]) →
        u₁ ∈ (H'.interSet (subBd r₂)).V ∧ u₂ ∈ (H'.interSet (subBd r₂)).V ∧
        u₃ ∈ (H'.interSet (subBd r₂)).V ∧ u₄ ∈ (H'.interSet (subBd r₂)).V ∧
        OccurInCircuitOrder (H'.interSet (subBd r₂)) u₁ u₂ u₃ u₄) ∧
      2 * k - 6 ≤ d' r₁ r₂ ∧ 2 * k - 8 ≤ d' {v i_k} {v i_last} := by
  classical
  have hS : IsClosedSurface S :=
    ⟨hSpan.isSurface.1, hSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hSpan.isConnected
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hRigid_H : IsRigid H := hSpan.isRigid
  have hResp_H : IsRespectfulDrawingTangle H θ T := hSpan.isRespectful
  have hT : IsTangle H.toHypergraph θ T := hResp_H.2.1
  -- The `2k` vertices are distinct and free, so `2k ≤ θ`.
  have h2k_le : 2 * k ≤ θ := by
    have hinj : Function.Injective v := List.nodup_ofFn.mp hNodup_v
    have hcard := hFree_v.2.1
    rwa [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  have hθ : 3 ≤ θ := by omega
  have hk1 : 1 ≤ k := by omega
  have hΛ_open : IsOpen Λ := GM11.region_isOpen hΛ
  have hΛ_disc : IsOpenDisc Λ := hResp_H.1.2 Λ hΛ
  obtain ⟨hout, hCD, hdiscBd, _, _⟩ :=
    isClosedDisc_closure_of_region_tangle hS hResp_H hθ hΛ hOArc
  have hsubBd_eq_sdiff : subBd Λ = closure Λ \ Λ := by
    rw [subBd_eq_frontier, hΛ_open.frontier_eq]
  obtain ⟨_, hU_bdΛ, _⟩ := interSet_subBd_isCircuit_and_U_eq hS hΛ hOArc
  have hsubBd_sub_HU : subBd Λ ⊆ H.U := by
    have hcl : IsClosed (subBd Λ) := isClosed_closure.inter isClosed_closure
    rw [← hU_bdΛ, (H.interSet (subBd Λ)).U_eq,
      interSet_V_of_isClosed H hcl, interSet_E]
    exact union_subset (inter_subset_left.trans H.V_subset_U)
      (iUnion₂_subset fun e he => H.closure_subset_U he.1)
  have hHU_compl : H.U ⊆ univ \ Λ :=
    fun x hxU => ⟨mem_univ x, fun hxΛ => GM11.region_subset hΛ hxΛ hxU⟩
  let a : Fin (k - 1) → S := fun j => v ⟨j.val, by omega⟩
  let b : Fin (k - 1) → S := fun j => v ⟨2 * k - 2 - j.val, by omega⟩
  have hg_a : ∀ j : Fin (k - 1), g ⟨parallelX k j, parallelY k j⟩ = a j := fun j => by
    rw [← circle_exp_parallelModelAngle_top j, hg_circ, hp_circ_v ⟨j.val, by omega⟩]
  have hg_b : ∀ j : Fin (k - 1), g ⟨parallelX k j, -parallelY k j⟩ = b j := fun j => by
    rw [← circle_exp_parallelModelAngle_bot j, hg_circ, hp_circ_v ⟨2 * k - 2 - j.val, by omega⟩]
  have hik_eq : i_k = ⟨k - 1, by omega⟩ := Fin.ext hik
  have hilast_eq : i_last = ⟨2 * k - 1, by omega⟩ := Fin.ext hilast
  have hg_ik : g ⟨-1, 0⟩ = v i_k := by
    rw [← circle_exp_parallelModelAngle_k_sub_one hk1, hg_circ, hik_eq,
      hp_circ_v ⟨k - 1, by omega⟩]
  have hg_ilast : g ⟨1, 0⟩ = v i_last := by
    rw [← circle_exp_parallelModelAngle_two_k_sub_one hk1, hg_circ, hilast_eq,
      hp_circ_v ⟨2 * k - 1, by omega⟩]
  -- Step 2: Vertical chord lines `L j` and glued span `(H', η')`.
  let L : Fin (k - 1) → Set S := fun j => g '' vertChord (parallelX k j)
  replace hP' : ∀ j : Fin (k - 1), (P' j).U = L j ∧ (P' j).IsPathBetween (a j) (b j) ∧
      (P' j).IsSubdrawing H' ∧ a j ∈ (P' j).V ∧ b j ∈ (P' j).V := hP'
  replace hH'_U : H'.U = H.U ∪ ⋃ j : Fin (k - 1), L j := hH'_U
  have hL_props : ∀ j : Fin (k - 1),
      IsLineWithEnds (L j) (a j) (b j) ∧
      L j ⊆ closure Λ ∧
      L j ∩ discBd (closure Λ) = {a j, b j} := by
    intro j
    obtain ⟨h1, h2, h3⟩ :=
      isLineWithEnds_image_vertChord c (parallelX_sq_add_parallelY_sq j) (parallelY_pos j)
    rw [hg_a j, hg_b j] at h1 h3
    exact ⟨h1, h2, h3⟩
  have hL_line : ∀ j : Fin (k - 1), IsLineWithEnds (L j) (a j) (b j) :=
    fun j => (hL_props j).1
  have hL_sub_cl : ∀ j : Fin (k - 1), L j ⊆ closure Λ :=
    fun j => (hL_props j).2.1
  have hL_inter_discBd : ∀ j : Fin (k - 1), L j ∩ discBd (closure Λ) = {a j, b j} :=
    fun j => (hL_props j).2.2
  have hL_inter_subBd : ∀ j : Fin (k - 1), L j ∩ subBd Λ = {a j, b j} := by
    intro j
    rw [← hdiscBd]
    exact hL_inter_discBd j
  have hL_disj : Pairwise (fun j₁ j₂ => Disjoint (L j₁) (L j₂)) := by
    intro j₁ j₂ hj
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, h_eq⟩
    exact Set.disjoint_left.mp
      (vertChord_disjoint ((strictAnti_parallelX hk1).injective.ne hj))
      hz₁ (c.injOn hz₁.1 hz₂.1 h_eq.symm ▸ hz₂)
  have ha_mem : ∀ j : Fin (k - 1), a j ∈ H.V ∩ subBd Λ := fun j => hv_mem ⟨j.val, by omega⟩
  have hb_mem : ∀ j : Fin (k - 1), b j ∈ H.V ∩ subBd Λ := fun j =>
      hv_mem ⟨2 * k - 2 - j.val, by omega⟩
  have ha_V : ∀ j : Fin (k - 1), a j ∈ H.V := fun j => (ha_mem j).1
  have hb_V : ∀ j : Fin (k - 1), b j ∈ H.V := fun j => (hb_mem j).1
  have hcl_inter_compl : closure Λ ∩ (univ \ Λ) = subBd Λ := by
    rw [hsubBd_eq_sdiff]
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_univ, true_and]
  have hL_inter_compl : ∀ j : Fin (k - 1), L j ∩ (univ \ Λ) = {a j, b j} := by
    intro j
    have h1 : L j ∩ (univ \ Λ) = L j ∩ (closure Λ ∩ (univ \ Λ)) := by
      ext x
      exact ⟨fun ⟨hxL, hxC⟩ => ⟨hxL, hL_sub_cl j hxL, hxC⟩, fun ⟨hxL, _, hxC⟩ => ⟨hxL, hxC⟩⟩
    rw [h1, hcl_inter_compl, hL_inter_subBd j]
  have hL_inter_HU : ∀ j : Fin (k - 1), L j ∩ H.U = {a j, b j} := by
    intro j
    refine Subset.antisymm ?_ ?_
    · exact (inter_subset_inter_right _ hHU_compl).trans (hL_inter_compl j).subset
    · rw [← hL_inter_subBd j]
      exact inter_subset_inter_right _ hsubBd_sub_HU
  -- Step 3: Base drawing restriction `H'.interSet (univ \ Λ) = H` and `H'.U \ Λ = H.U`.
  obtain ⟨hU_compl, hV_compl, hInter_compl⟩ :=
    glued_interSet_base_eq (isClosed_univ.sdiff hΛ_open) ha_V hb_V hHU_compl
      hL_inter_compl hH'_U hH'_V hH'_E hP'
  have hH'U_sdiff_Λ : H'.U \ Λ = H.U := by
    rw [← hU_compl]
    ext x
    simp
  -- Step 4: Prove `IsRigid H'` via `theorem_3_2_proof` on the single-region split `(univ \ Λ,
  -- closure Λ)`.
  have hSplit_Λ : GM12.IsCappedSplit (fun _ : Fin 1 => subBd Λ) (univ \ Λ) (closure Λ)
      (Subtype.val : ↥(univ \ Λ) → S) (fun _ : Fin 1 => Λ) :=
    isCappedSplit_single_region hS hΛ hΛ_disc hOArc hCD hdiscBd hout
  have hCap_Λ : GM12.IsCappedDrawing (Subtype.val : ↥(univ \ Λ) → S) H' H := by
    refine ⟨?_, ?_⟩
    · rw [Subtype.image_preimage_coe, Set.inter_comm, hU_compl]
    · rw [Subtype.image_preimage_coe, Set.inter_comm, hV_compl]
  have hSplit_inter_eq : (univ \ Λ) ∩ closure Λ = subBd Λ := by
    rw [hSplit_Λ.inter, iUnion_const]
  have hInterU_Λ : (univ \ Λ) ∩ closure Λ ⊆ H'.U := by
    rw [hSplit_inter_eq]
    exact hsubBd_sub_HU.trans (isSubdrawing_U_subset hSub_H)
  have hX_sub_Λ : range v ⊆ H'.V ∩ ((univ \ Λ) ∩ closure Λ) := by
    rw [hSplit_inter_eq]
    rintro _ ⟨i, rfl⟩
    exact ⟨hSub_H.1 (hv_mem i).1, (hv_mem i).2⟩
  have hP₂_U : closure Λ ∩ H'.U ⊆ discBd (closure Λ) ∪ ⋃ j : Fin (k - 1), (P' j).U := by
    rw [hH'_U, inter_union_distrib_left]
    refine union_subset ?_ ?_
    · have h1 : closure Λ ∩ H.U ⊆ discBd (closure Λ) := by
        rw [hdiscBd, ← hcl_inter_compl]
        exact inter_subset_inter_right _ hHU_compl
      exact h1.trans subset_union_left
    · refine (inter_subset_right.trans ?_).trans subset_union_right
      refine iUnion_mono fun j => ?_
      rw [(hP' j).1]
  have hRigid_H' : IsRigid H' := by
    refine theorem_3_2_proof (fun _ : Fin 1 => subBd Λ) (univ \ Λ) (closure Λ)
      (Subtype.val : ↥(univ \ Λ) → S) (fun _ : Fin 1 => Λ) H' H (range v)
      hSplit_Λ hCap_Λ hInterU_Λ hX_sub_Λ
      (fun _ _ _ i j _ _ => Subsingleton.elim i j) ?_ ?_ ?_
    · intro F hF hFU hFV
      have hX_coe : Subtype.val '' (Subtype.val ⁻¹' range v : Set ↥(univ \ Λ)) = range v := by
        rw [Subtype.image_preimage_coe]
        refine inter_eq_right.mpr ?_
        rintro _ ⟨i, rfl⟩
        exact hHU_compl (H.V_subset_U (hv_mem i).1)
      rw [hX_coe]
      exact theorem_3_3_claim_3 hS hRigid_H hT hθ hFree_v hF hFU hFV
    · intro F hF_P₂ hF hFU hFV
      exact dial_of_oArc_in_striped_disc hS hCD Subset.rfl hP₂_U
        (fun j => (hP' j).1 ▸ hL_sub_cl j)
        (fun j => (hP' j).1 ▸ hL_line j)
        (fun j => (hP' j).2.2.1)
        (fun j => (hP' j).1 ▸ hL_inter_discBd j)
        hP'_disj hF_P₂ hF hFU hFV
    · intro F u₀ v₀ P_bd hF_P₂ _ _ hF_line hF_U hP_sub_inter hP_path hPX_card
      have hcl_inter : IsClosed ((univ \ Λ) ∩ closure Λ) :=
        (isClosed_univ.sdiff hΛ_open).inter isClosed_closure
      have hP_sub_H' : P_bd.IsSubdrawing H' := by
        refine ⟨hP_sub_inter.1.trans ?_, hP_sub_inter.2.trans ?_⟩
        · rw [interSet_V_of_isClosed H' hcl_inter]
          exact inter_subset_left
        · rw [interSet_E H']
          exact fun _ he => he.1
      have hPU_inter : P_bd.U ⊆ (univ \ Λ) ∩ closure Λ := by
        refine (isSubdrawing_U_subset hP_sub_inter).trans ?_
        rw [(H'.interSet ((univ \ Λ) ∩ closure Λ)).U_eq,
          interSet_V_of_isClosed H' hcl_inter, interSet_E]
        exact union_subset inter_subset_right
          (iUnion₂_subset fun e he => hcl_inter.closure_subset_iff.mpr he.2)
      have hPU_bd : P_bd.U ⊆ discBd (closure Λ) := by
        rw [hdiscBd, ← hSplit_inter_eq]
        exact hPU_inter
      have hPU_D : P_bd.U ⊆ closure Λ := hPU_bd.trans (Surface.discBd_subset (closure Λ))
      obtain ⟨ψ_F, hψ_F0, hψ_F1⟩ := id hF_line
      have huv₀ : u₀ ≠ v₀ := fun heq => zero_ne_one
        (ψ_F.injective (Subtype.ext (hψ_F0.trans (heq.trans hψ_F1.symm))))
      have hNo_both₀ := no_both_ends_in_bd_path c hk
        (fun i => hSub_H.1 (hv_mem i).1) hg_ik hg_ilast hg_a hg_b
        hP_sub_H' hPU_bd hP_path huv₀ hPX_card
      have hNo_both : ∀ j : Fin (k - 1), ¬ (a j ∈ P_bd.V ∧ b j ∈ P_bd.V) := by
        intro j
        rw [← hg_a j, ← hg_b j]
        exact hNo_both₀ j
      exact openDisc_of_chord_in_striped_disc hS hCD Subset.rfl hP₂_U
        (fun j => (hP' j).1 ▸ hL_line j)
        (fun j => (hP' j).2.2.1)
        (fun j => ⟨(hP' j).2.2.2.1, (hP' j).2.2.2.2⟩)
        (fun j => (hP' j).1 ▸ hL_inter_discBd j)
        hPU_D hF_P₂ hPU_bd hF_line hF_U hP_sub_H' hP_path hNo_both
  -- Step 5: `IsSigmaSpan G H' η' θ_star θ T_star T'` and metric `d'`.
  have hH'_U_ne : H'.U.Nonempty :=
    ⟨v ⟨0, by omega⟩, H'.V_subset_U (hSub_H.1 (hv_mem ⟨0, by omega⟩).1)⟩
  have h2Cell_H' : (PaintingOrDrawing.drawing H').IsTwoCell :=
    isTwoCell_of_isRigid hS hRigid_H' hH'_U_ne
  let T' := GM10.inducedTangle H'.toHypergraph H.toHypergraph T θ
  obtain ⟨hT'_eq, hT'_tangle, hCtrl_T'⟩ :=
    inducedTangle_eq_and_isControlling_of_isSubdrawing hSub_H hvm_H hem_H (by omega)
      hSpan.isControlling
  have hResp_T' : (PaintingOrDrawing.drawing H').IsRespectful θ T' := by
    dsimp [T']
    rw [hT'_eq]
    exact isRespectful_inducedBySubgraph' hSub_H hResp_H.2.2
  have hRDT' : IsRespectfulDrawingTangle H' θ T' := ⟨h2Cell_H', hT'_tangle, hResp_T'⟩
  have hSpan' : IsSigmaSpan G H' η' θ_star θ T_star T' :=
    { isSurface := hSpan.isSurface
      isConnected := hSpan.isConnected
      bd_empty := hSpan.bd_empty
      isRigid := hRigid_H'
      isRespectful := hRDT'
      isControlling := hCtrl_T' }
  obtain ⟨K', hK'⟩ := GM11.exists_radialDrawing hS hRDT'.1
  obtain ⟨ins', hins'⟩ := exists_derivedSlope hRDT' hK'.2.1
  let d' : Set S → Set S → ℕ := fun x y =>
    if x ∈ H'.A ∧ y ∈ H'.A then tangleMetric H' K' ins' θ x y else d x y
  have hd' : HasTangleMetric H' θ T' d' :=
    ⟨hRDT', K', ins', hK', hins', fun x hx y hy => by
      dsimp [d']
      rw [ite_eq_left ⟨hx, hy⟩]⟩
  have hd_le_d' : ∀ x ∈ H.A, ∀ y ∈ H.A, d x y ≤ d' x y := by
    intro x hx y hy
    by_cases hxy : x ∈ H'.A ∧ y ∈ H'.A
    · exact (PaperLib.GraphMinor.GM12.gm15_theorem_7_7.{w} H' H θ θ T' T d' d hS hConn hd' hSub_H
          hResp_H.1 le_rfl hd).2
        rfl hT'_eq x hxy.1 y hxy.2 x hx y hy Subset.rfl Subset.rfl
    · dsimp [d']
      rw [ite_eq_right hxy]
  -- Step 6: Cap regions `r₁, r₂ ⊆ Λ` and their boundary circuits.
  let j_last : Fin (k - 1) := ⟨k - 2, by omega⟩
  let j_first : Fin (k - 1) := ⟨0, by omega⟩
  let x_last : ℝ := parallelX k j_last
  let x_first : ℝ := parallelX k j_first
  obtain ⟨hx_last_lo, hx_last_hi⟩ := parallelX_mem_Ioo j_last
  obtain ⟨hx_first_lo, hx_first_hi⟩ := parallelX_mem_Ioo j_first
  let r₁ : Set S := g '' leftOpenCap x_last
  let r₂ : Set S := g '' rightOpenCap x_first
  have hg_ball : g '' ball (0 : ℂ) 1 = Λ := isChart_g_ball_eq_region c hΛ_open hdiscBd
  have hleft_sub_ball : leftOpenCap x_last ⊆ ball (0 : ℂ) 1 := fun _ hz => hz.1
  have hright_sub_ball : rightOpenCap x_first ⊆ ball (0 : ℂ) 1 := fun _ hz => hz.1
  have hr₁_sub_Λ : r₁ ⊆ Λ := hg_ball ▸ image_mono hleft_sub_ball
  have hr₂_sub_Λ : r₂ ⊆ Λ := hg_ball ▸ image_mono hright_sub_ball
  have hr₁_open : IsOpen r₁ :=
    isChart_isOpen_image_of_subset_ball c hΛ_open hdiscBd (isOpen_leftOpenCap x_last)
      hleft_sub_ball
  have hr₂_open : IsOpen r₂ :=
    isChart_isOpen_image_of_subset_ball c hΛ_open hdiscBd (isOpen_rightOpenCap x_first)
      hright_sub_ball
  have hr₁_ne : r₁.Nonempty := (leftOpenCap_nonempty hx_last_lo hx_last_hi).image g
  have hr₂_ne : r₂.Nonempty := (rightOpenCap_nonempty hx_first_lo hx_first_hi).image g
  have hr₁_conn : IsPreconnected r₁ :=
    (convex_leftOpenCap x_last).isPreconnected.image g
      (c.gc.mono (hleft_sub_ball.trans ball_subset_closedBall))
  have hr₂_conn : IsPreconnected r₂ :=
    (convex_rightOpenCap x_first).isPreconnected.image g
      (c.gc.mono (hright_sub_ball.trans ball_subset_closedBall))
  have hr₁_bd : subBd r₁ = g '' leftSphereArc x_last ∪ L j_last := by
    rw [isChart_subBd_image_of_isOpen_subset_ball c hΛ_open hdiscBd
        (isOpen_leftOpenCap x_last) hleft_sub_ball,
      closure_leftOpenCap hx_last_lo hx_last_hi,
      leftClosedCap_sdiff_leftOpenCap, image_union]
  have hr₂_bd : subBd r₂ = g '' rightSphereArc x_first ∪ L j_first := by
    rw [isChart_subBd_image_of_isOpen_subset_ball c hΛ_open hdiscBd
        (isOpen_rightOpenCap x_first) hright_sub_ball,
      closure_rightOpenCap hx_first_lo hx_first_hi,
      rightClosedCap_sdiff_rightOpenCap, image_union]
  have hLj_sub_H'U : ∀ j : Fin (k - 1), L j ⊆ H'.U := fun j => by
    rw [hH'_U]
    exact (subset_iUnion L j).trans subset_union_right
  have hr₁_bd_U : subBd r₁ ⊆ H'.U := by
    rw [hr₁_bd]
    refine union_subset ?_ (hLj_sub_H'U j_last)
    calc g '' leftSphereArc x_last
        ⊆ g '' sphere (0 : ℂ) 1 := image_mono (leftSphereArc_subset_sphere x_last)
      _ = discBd (closure Λ) := c.g_sphere
      _ = subBd Λ := hdiscBd
      _ ⊆ H.U := hsubBd_sub_HU
      _ ⊆ H'.U := isSubdrawing_U_subset hSub_H
  have hr₂_bd_U : subBd r₂ ⊆ H'.U := by
    rw [hr₂_bd]
    refine union_subset ?_ (hLj_sub_H'U j_first)
    calc g '' rightSphereArc x_first
        ⊆ g '' sphere (0 : ℂ) 1 := image_mono (rightSphereArc_subset_sphere x_first)
      _ = discBd (closure Λ) := c.g_sphere
      _ = subBd Λ := hdiscBd
      _ ⊆ H.U := hsubBd_sub_HU
      _ ⊆ H'.U := isSubdrawing_U_subset hSub_H
  have hr₁_disj : Disjoint r₁ H'.U := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ hxU
    rw [hH'_U] at hxU
    rcases hxU with hxH | hxL
    · exact (hHU_compl hxH).2 (hr₁_sub_Λ ⟨z, hz, rfl⟩)
    · obtain ⟨j, ⟨w, hw, hgw⟩⟩ := mem_iUnion.mp hxL
      have hzw : z = w :=
        c.injOn (ball_subset_closedBall hz.1) hw.1 hgw.symm
      subst hzw
      have hj_le : j ≤ j_last := Fin.le_def.mpr (by dsimp [j_last]; omega)
      have hx_le : x_last ≤ parallelX k j := (strictAnti_parallelX hk1).antitone hj_le
      have hre_lt : z.re < x_last := hz.2
      have hre_eq : z.re = parallelX k j := hw.2
      linarith
  have hr₂_disj : Disjoint r₂ H'.U := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ hxU
    rw [hH'_U] at hxU
    rcases hxU with hxH | hxL
    · exact (hHU_compl hxH).2 (hr₂_sub_Λ ⟨z, hz, rfl⟩)
    · obtain ⟨j, ⟨w, hw, hgw⟩⟩ := mem_iUnion.mp hxL
      have hzw : z = w :=
        c.injOn (ball_subset_closedBall hz.1) hw.1 hgw.symm
      subst hzw
      have hj_ge : j_first ≤ j := Fin.le_def.mpr (Nat.zero_le _)
      have hx_ge : parallelX k j ≤ x_first := (strictAnti_parallelX hk1).antitone hj_ge
      have hre_gt : x_first < z.re := hz.2
      have hre_eq : z.re = parallelX k j := hw.2
      linarith
  have hr₁_R : r₁ ∈ H'.R :=
    mem_R_of_isOpen_isPreconnected hS hr₁_open hr₁_ne hr₁_conn hr₁_disj hr₁_bd_U
  have hr₂_R : r₂ ∈ H'.R :=
    mem_R_of_isOpen_isPreconnected hS hr₂_open hr₂_ne hr₂_conn hr₂_disj hr₂_bd_U
  obtain ⟨hOArc_r₁, hOrd_r₁⟩ :=
    occurInCircuitOrder_leftCap c hk p_circ hp_circ_v hg_circ hSub_H hr₁_bd
  obtain ⟨hOArc_r₂, hOrd_r₂⟩ :=
    occurInCircuitOrder_rightCap c hk p_circ hp_circ_v hg_circ hSub_H hr₂_bd
  obtain ⟨hCirc_r₁, hU_r₁, _⟩ := interSet_subBd_isCircuit_and_U_eq hS hr₁_R hOArc_r₁
  obtain ⟨hCirc_r₂, hU_r₂, _⟩ := interSet_subBd_isCircuit_and_U_eq hS hr₂_R hOArc_r₂
  have hv_ik_r₁ : v i_k ∈ subBd r₁ := by
    rw [hr₁_bd, ← hg_ik]
    refine Or.inl ⟨⟨-1, 0⟩, ⟨?_, hx_last_lo.le⟩, rfl⟩
    rw [mem_sphere_unit_iff]; norm_num
  have hv_ilast_r₂ : v i_last ∈ subBd r₂ := by
    rw [hr₂_bd, ← hg_ilast]
    refine Or.inl ⟨⟨1, 0⟩, ⟨?_, hx_first_hi.le⟩, rfl⟩
    rw [mem_sphere_unit_iff]; norm_num
  -- Step 7: Pinched subdisc `Δ`, `GM12Theorem61Statement`, and metric bounds.
  obtain ⟨hΔ_disc, _, hΔ_subBd, hΔ_oArc, hchord_sub_Δ,
    _, hΔ_inter_compl₀, hcompl_sub_cl_compl, hchord_inter_compl₀⟩ :=
    exists_pinched_vert_disc hS c hCD hOArc hΛ_open hdiscBd hout hk
  let Ψ := pinchVertHomeo k hk
  let Δ : Set S := g '' (Ψ '' closedBall (0 : ℂ) 1)
  let F_Δ : Set S := subBd Δ
  have hΔ_inter_compl : Δ ∩ (univ \ Λ) = ⋃ j : Fin (k - 1), {a j, b j} := by
    refine hΔ_inter_compl₀.trans (iUnion_congr fun j => ?_)
    rw [hg_a j, hg_b j]
  have hchord_inter_compl : ∀ j : Fin (k - 1),
      L j ∩ closure (univ \ Δ) = {a j, b j} := by
    intro j
    exact (hchord_inter_compl₀ j).trans (by rw [hg_a j, hg_b j])
  obtain ⟨_, _, hInter_cl_compl⟩ :=
    glued_interSet_base_eq isClosed_closure ha_V hb_V
      (hHU_compl.trans hcompl_sub_cl_compl) hchord_inter_compl
      hH'_U hH'_V hH'_E hP'
  have hHU_inter_Δ : H.U ∩ Δ ⊆ ⋃ j : Fin (k - 1), {a j, b j} := by
    rw [Set.inter_comm, ← hΔ_inter_compl]
    exact inter_subset_inter_right _ hHU_compl
  obtain ⟨hP'_sub_Δ, hInter_Δ_U⟩ :=
    glued_interSet_paths_eq hΔ_disc.isClosed hchord_sub_Δ hHU_inter_Δ hH'_V hH'_E hP'
  have hab_sub_FΔ : range a ∪ range b ⊆ F_Δ := by
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · have hmem : a j ∈ L j ∩ closure (univ \ Δ) :=
        hchord_inter_compl j ▸ Or.inl rfl
      exact ⟨subset_closure (hchord_sub_Δ j hmem.1), hmem.2⟩
    · have hmem : b j ∈ L j ∩ closure (univ \ Δ) :=
        hchord_inter_compl j ▸ Or.inr rfl
      exact ⟨subset_closure (hchord_sub_Δ j hmem.1), hmem.2⟩
  have hFΔ_sub_Δ : F_Δ ⊆ Δ := fun _ hx => hΔ_disc.isClosed.closure_subset hx.1
  have hFΔ_sub_cl_compl : F_Δ ⊆ closure (univ \ Δ) := fun _ hx => hx.2
  have hNorm_and_V_FΔ : H'.IsNormal F_Δ ∧ H'.V ∩ F_Δ = range a ∪ range b := by
    refine glued_isNormal_and_V_inter (X_C := range a ∪ range b) ?_ ?_ ?_ hH'_U hH'_V
    · rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ha_V j
      · exact hb_V j
    · refine Subset.antisymm ?_ ?_
      · intro x ⟨hxU, hxF⟩
        have hx_u : x ∈ ⋃ j : Fin (k - 1), {a j, b j} := hHU_inter_Δ ⟨hxU, hFΔ_sub_Δ hxF⟩
        obtain ⟨j, rfl | rfl⟩ := mem_iUnion.mp hx_u
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨H.V_subset_U (ha_V j), hab_sub_FΔ (Or.inl ⟨j, rfl⟩)⟩
        · exact ⟨H.V_subset_U (hb_V j), hab_sub_FΔ (Or.inr ⟨j, rfl⟩)⟩
    · rintro x ⟨hxL, hxF⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxL
      have hx_pair : x ∈ ({a j, b j} : Set S) :=
        hchord_inter_compl j ▸ ⟨hxj, hFΔ_sub_cl_compl hxF⟩
      rcases hx_pair with rfl | rfl
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
  obtain ⟨hNodup_ab, hOrder_ab⟩ :=
    isListedInOrderOn_pinched_bd c hk p_circ hp_circ_v hg_circ hΔ_subBd
  have hex_e_path : ∀ j : Fin (k - 1), ∃ e, e ∈ (P' j).E := by
    intro j
    obtain ⟨ψ_j, hψ_j0, hψ_j1⟩ := hL_line j
    have hab_ne : a j ≠ b j := fun heq => zero_ne_one
      (ψ_j.injective (Subtype.ext (hψ_j0.trans (heq.trans hψ_j1.symm))))
    have h_walk_edge : ∀ {u w : S} (W : GraphWalk (P' j).toGraph u w), u ≠ w → ∃ e, e ∈ W.edges :=
        by
      intro u w W hne
      cases W with
      | nil => exact (hne rfl).elim
      | cons _ _ => exact ⟨_, List.mem_cons_self⟩
    obtain ⟨W, _, _, hWE⟩ := (hP' j).2.1
    obtain ⟨e, heW⟩ := h_walk_edge W hab_ne
    exact ⟨e, hWE ▸ heW⟩
  choose e_path he_path using hex_e_path
  have hFree_FΔ : IsFreeSet (H'.interSet (closure (univ \ Δ))).toHypergraph T θ
      (F_Δ ∩ (H'.interSet (closure (univ \ Δ))).V) := by
    rw [hInter_cl_compl]
    have hsub_v : F_Δ ∩ H.V ⊆ range v := by
      intro x ⟨hxF, hxHV⟩
      have hx_ab : x ∈ range a ∪ range b :=
        hNorm_and_V_FΔ.2 ▸ ⟨hSub_H.1 hxHV, hxF⟩
      rcases hx_ab with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨⟨j.val, by omega⟩, rfl⟩
      · exact ⟨⟨2 * k - 2 - j.val, by omega⟩, rfl⟩
    have hcard_le : (F_Δ ∩ H.V).ncard ≤ θ :=
      le_trans (Set.ncard_le_ncard hsub_v (Set.finite_range v)) hFree_v.2.1
    have hFree_trunc := theorem_3_3_claim_2 hT hFree_v hsub_v hcard_le
    exact ⟨hFree_trunc.1, hFree_trunc.2.1,
      fun A B hAB hXA => hFree_trunc.2.2 ⟨hAB, hT.order_lt hAB⟩ hXA⟩
  have hdist_61 : 2 * (k - 1) ≤ d' (e_path j_first) (e_path j_last) :=
    PaperLib.GraphMinor.GM12.theorem_6_1_proof.{w} H' F_Δ Δ (k - 1) θ T d' a b P' e_path j_first
        j_last
      hS hConn (by omega) (by omega)
      h2Cell_H' hΔ_oArc hNorm_and_V_FΔ.1 hΔ_disc rfl
      hNodup_ab hOrder_ab (by rw [Set.inter_comm]; exact hNorm_and_V_FΔ.2.symm)
      (fun j => ⟨(hP' j).2.1, hP'_sub_Δ j⟩)
      hP'_disj hInter_Δ_U he_path
      (hInter_cl_compl.symm ▸ hResp_H.1)
      (hInter_cl_compl.symm ▸ hResp_H)
      (by rw [hInter_cl_compl, ← hT'_eq]; exact hd')
      hFree_FΔ rfl rfl
  have he₁_sub_r₂ : e_path j_first ⊆ closure r₂ := by
    intro x hx
    have hxL : x ∈ L j_first := (hP' j_first).1 ▸ ((he_path j_first).2.1 hx).1
    have hx_bd : x ∈ subBd r₂ := hr₂_bd ▸ Or.inr hxL
    exact hx_bd.1
  have he₂_sub_r₁ : e_path j_last ⊆ closure r₁ := by
    intro x hx
    have hxL : x ∈ L j_last := (hP' j_last).1 ▸ ((he_path j_last).2.1 hx).1
    have hx_bd : x ∈ subBd r₁ := hr₁_bd ▸ Or.inr hxL
    exact hx_bd.1
  obtain ⟨hd'_r₁_r₂, hd'_vk_vlast⟩ :=
    tangleMetric_bounds_of_parallel_paths hS hd' hr₁_R hr₂_R
      ((hP' j_first).2.2.1.2 (he_path j_first))
      ((hP' j_last).2.2.1.2 (he_path j_last))
      he₁_sub_r₂ he₂_sub_r₁
      (hSub_H.1 (hv_mem i_k).1) (hSub_H.1 (hv_mem i_last).1)
      hv_ik_r₁.1 hv_ilast_r₂.1 hdist_61
  refine ⟨T', d', r₁, r₂,
    hSpan', hd', hr₁_R, hr₂_R, hr₁_sub_Λ, hr₂_sub_Λ,
    hInter_compl, hH'U_sdiff_Λ, rfl, hd_le_d',
    hOArc_r₁, hOArc_r₂, hCirc_r₁, hCirc_r₂, hv_ik_r₁, hv_ilast_r₂,
    fun w₁ w₂ w₃ w₄ hw₁ hw₂ hw₃ hw₄ _ hOrd_w => hOrd_r₁ hU_r₁ w₁ w₂ w₃ w₄ hw₁ hw₂ hw₃ hw₄ hOrd_w,
    fun u₁ u₂ u₃ u₄ hu₁ hu₂ hu₃ hu₄ _ hOrd_u => hOrd_r₂ hU_r₂ u₁ u₂ u₃ u₄ hu₁ hu₂ hu₃ hu₄ hOrd_u,
    hd'_r₁_r₂, hd'_vk_vlast⟩

end Theorem34

end PaperLib.GraphMinor.GM15
