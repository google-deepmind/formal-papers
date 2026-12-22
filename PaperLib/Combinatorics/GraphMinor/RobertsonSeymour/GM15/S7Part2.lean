/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S7Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S5
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Parallel
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Given
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S4b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S12
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.OArcCircuit
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S81
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S7b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CircleMove
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Bridge
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S5Final
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.Bridge
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S3Crosscap

/-!
Part 2 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S7`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S7Part1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w
variable {α : Type u} {β : Type v}

/-- **Graph Minors XV, (7.5)** (pages 138–139):
For `1 ≤ i ≤ k`, there is a `(3β + 3)`-zone `Λ_i` around `r_i` and a closed disc `Δ_i ⊆ Σ` with
`bd(Δ_i)` `α₀`-normal satisfying `(i)`–`(v)` of `(7.5)`.
Proved from Claim `(1)` (`theorem_7_5_claim_1`), `(4.6)` (`theorem_4_6_proof`), and Graph Minors
XIV,
`(9.6)` (`GM14Theorem96Statement`). -/
theorem theorem_7_5_proof
     :
    GM15Theorem75Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ' lam π beta μ k T_star T d r η₀ S₀ α₀_disc α₀_pt
    hFlat hMetric hμ1 hπ2 hπ3 hbeta_eq hθ'_beta h16beta h6beta
    hr_inj hr_eye hr_dist hη₀_v hη₀_e hThree hLocal hArr₀ hCompat₀
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  obtain ⟨_, _, _, hd_symm, hd_tri, _⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  have hπ1 : π ≠ 1 := by omega
  have hbeta_ge : 2 * π + 8 ≤ beta := by omega
  have hbeta_even : Even beta := ⟨π + 4, by omega⟩
  have hex : ∀ i : Fin k,
      Nonempty (Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt i) := by
    intro i
    let B_J : Set (Graph α β) :=
      {B : Graph α β | IsBridge G η.imageGraph B ∧
        (V(B) ∩ (η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r i)))).Nonempty}
    let B_rem : Set (Graph α β) :=
      {B : Graph α β | IsBridge G η.imageGraph B ∧
        Disjoint V(B) (⋃ j : Fin k, η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r j)))}
    let J := eyeBridgeUnion G H η d θ' μ (r i)
    let G₀ := section7G0 G H η d θ' μ r
    let G_i := subgraphUnion G G₀ J
    have hDisj_B : Disjoint B_J B_rem := by
      refine Set.disjoint_left.mpr fun B hBJ hBrem => ?_
      obtain ⟨x, hxB, hxZ⟩ := hBJ.2
      exact Set.disjoint_left.mp hBrem.2 hxB (mem_iUnion.mpr ⟨i, hxZ⟩)
    have hDist_J : ∀ v ∈ H.V, η.vMap v ∈ V(J) → d (r i) {v} < beta := by
      intro v hvH hvJ
      have hle := theorem_7_5_claim_1 hFlat hMetric hμ1 hr_eye i hvH hvJ
      omega
    have hriA : r i ∈ H.A := Or.inr (hr_eye i).1
    obtain ⟨Λ, Δ, T₁, d₁, η_Λ, soc_Λ, soc_star,
        hZone, hClear, hDisc_Δ, hNorm_bd, hΛ_sub_Δ,
        hDist_Δ, hSub_int, hCirc_compl, hRigid_Λ,
        hη_Λ_v, hη_Λ_e, hsoc_Λ_G, hsoc_Λ_bar, hsoc_Λ_nat,
        hsoc_star_G, hsoc_star_Ω, hDich⟩ :=
      PaperLib.GraphMinor.GM14.gm14_theorem_9_6.{u, v, w} G G_i G₀ J B_J B_rem H η η₀ θ π beta T d
          (r i) S₀ α₀_disc α₀_pt
        hS hConn hFlat.isSpan.isControlling.isTangle_star.finite_V
        hFlat.isSpan.isControlling.isTangle_star.finite_E
        hFlat.isSpan.isRigid hMetric hriA
        hπ1 hπ3 hbeta_ge hbeta_even h16beta
        (fun _ hB => hB.1) (fun _ hB => hB.1) hDisj_B
        rfl rfl rfl hη₀_v hη₀_e hDist_J hThree hLocal hArr₀ hCompat₀
    have hJ₀_le : remainingBridgeUnion G H η d θ' μ r ≤ G :=
      subgraphSUnion_le (fun _ hB => hB.1.2.1)
    have hPair_le : ∀ Q ∈ ({η.imageGraph, remainingBridgeUnion G H η d θ' μ r} : Set (Graph α β)),
        Q ≤ G := by
      rintro Q (rfl | rfl)
      · exact η.imageGraph_le
      · exact hJ₀_le
    have hG₀_le : G₀ ≤ G := subgraphSUnion_le hPair_le
    have hJ_le : J ≤ G := subgraphSUnion_le (fun _ hB => hB.1.2.1)
    have hsoc_Λ_le : soc_Λ.G ≤ G := by
      rw [hsoc_Λ_G]
      exact subgraphUnion_le hG₀_le hJ_le
    have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
    let H' := clearedSubdrawing H Λ
    let lam₁ := 3 * beta + 3
    let θ₁ := θ - (4 * lam₁ + 2)
    have hθ₁_eq : θ - 4 * lam₁ - 2 = θ₁ := by omega
    obtain ⟨hΛR, hatom'⟩ := clearedSubdrawing_mem_R_and_atom hZone
    have hSubH' : H'.IsSubdrawing H := clearedSubdrawing_isSubdrawing H Λ
    have h2cell' : (PaintingOrDrawing.drawing H').IsTwoCell :=
      clearedSubdrawing_isTwoCell hMetric.1.1 hZone
    obtain ⟨hV_H', hE_H'⟩ := clearedSubdrawing_V_and_E hZone
    have hM₁ : HasTangleMetric H' θ₁ T₁ d₁ := hθ₁_eq ▸ hClear.hasMetric
    have hComp₁ : IsLambdaCompression H H' θ (4 * lam₁ + 2) T T₁ d d₁ := by
      refine ⟨by omega, hMetric, hM₁, fun σ₁ σ₂ => ?_⟩
      obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
      obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
      obtain ⟨a₁', ha₁', hσ₁'⟩ := exists_atom_of_point H' σ₁
      obtain ⟨a₂', ha₂', hσ₂'⟩ := exists_atom_of_point H' σ₂
      rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂, pointDist_eq_of_mem_atom ha₁' ha₂' hσ₁' hσ₂']
      have hsub₁ := atom_subset_of_isSubdrawing hSubH' ha₁ ha₁' hσ₁ hσ₁'
      have hsub₂ := atom_subset_of_isSubdrawing hSubH' ha₂ ha₂' hσ₂ hσ₂'
      have hle := (hClear.dist_bounds a₁ ha₁ a₂ ha₂ a₁' ha₁' a₂' ha₂' hsub₁ hsub₂).1
      omega
    have hAtoms : ∀ a ∈ H.A, lam₁ < d (r i) a → a ∈ H'.A := by
      intro a ha hlt
      have hnot_sub : ¬ a ⊆ closure Λ := fun hsub => by
        have := hZone.dist_le a ha hsub
        omega
      obtain ⟨σ, hσa, hσ_not_cl⟩ := Set.not_subset.mp hnot_sub
      have hσ_not_Λ : σ ∉ Λ := fun h => hσ_not_cl (subset_closure h)
      obtain ⟨a', ha', hσa'⟩ := exists_atom_of_point H' σ
      have ha'_ne : a' ≠ Λ := fun hEq => hσ_not_Λ (hEq ▸ hσa')
      have ha'H : a' ∈ H.A := hatom' a' ha' ha'_ne
      exact atom_eq_of_mem ha ha'H hσa hσa' ▸ ha'
    have hV_rearr : ∀ v ∈ H.V, lam₁ < d (r i) {v} →
        v ∈ H'.V ∧ η_Λ.vMap v = η.vMap v := by
      intro v hv hlt
      have hv' : v ∈ H'.V :=
        vertex_mem_V_of_mem_A hS hv (hAtoms {v} (Or.inl (Or.inl ⟨v, hv, rfl⟩)) hlt)
      exact ⟨hv', hη_Λ_v v hv'⟩
    have hE_rearr : ∀ e ∈ H.E, lam₁ < d (r i) e →
        e ∈ H'.E ∧ η_Λ.eMap e = η.eMap e := by
      intro e he hlt
      have he' : e ∈ H'.E :=
        edge_mem_E_of_mem_A hS he (hAtoms e (Or.inl (Or.inr he)) hlt)
      exact ⟨he', hη_Λ_e e he'⟩
    have hRearr : IsRearrangedWithin G H H' η η_Λ
        θ_star θ lam₁ T_star T T₁ d d₁ (r i) :=
      theorem_4_6_proof G H H' η η_Λ
        θ_star θ lam₁ T_star T T₁ d d₁ (r i)
        hFlat.isSpan hMetric hriA (by omega) (by omega) hRigid_Λ h2cell'
        hAtoms hV_rearr hE_rearr hComp₁
    have hbd_disj : subBd Λ ⊆ univ \ Λ := by
      intro x hx
      have hcl : IsClosed (univ \ Λ) := isClosed_univ.sdiff hZone.isOpenDisc.1
      exact hcl.closure_eq ▸ hx.2
    have hcl_bd : IsClosed (subBd Λ) := isClosed_closure.inter isClosed_closure
    have hInter_eq : H'.interSet (subBd Λ) = H.interSet (subBd Λ) := by
      refine Drawing.ext_of_V_E ?_ ?_
      · rw [interSet_V_of_isClosed H' hcl_bd, interSet_V_of_isClosed H hcl_bd, hV_H']
        ext x
        simp only [mem_inter_iff, mem_sdiff]
        exact ⟨fun ⟨⟨hxV, _⟩, hxbd⟩ => ⟨hxV, hxbd⟩,
          fun ⟨hxV, hxbd⟩ => ⟨⟨hxV, (hbd_disj hxbd).2⟩, hxbd⟩⟩
      · rw [interSet_E, interSet_E, hE_H']
        ext e
        simp only [mem_ofPred_eq]
        exact ⟨fun ⟨⟨heE, _⟩, hebd⟩ => ⟨heE, hebd⟩,
          fun ⟨heE, hebd⟩ => ⟨⟨heE, hebd.trans hbd_disj⟩, hebd⟩⟩
    have hCirc_bd : (H'.interSet (subBd Λ)).IsCircuit := by
      rw [hInter_eq]
      obtain ⟨C_bd, hC_bd, hCH_bd, hCU_bd⟩ :=
        exists_circuit_of_oArc hZone.isOArc_bd hZone.bd_subset_U
      have hEq_C : H.interSet (subBd Λ) = C_bd := by
        refine Drawing.ext_of_V_E ?_ ?_
        · rw [interSet_V_of_isClosed H hcl_bd]
          ext x
          simp only [mem_inter_iff]
          refine ⟨fun ⟨hxV, hxbd⟩ => ?_, fun hxC => ⟨hCH_bd.1 hxC, hCU_bd ▸ C_bd.V_subset_U hxC⟩⟩
          by_contra hxnot
          obtain ⟨e, heC, hxe⟩ := C_bd.exists_edge_of_mem (hCU_bd.symm ▸ hxbd) hxnot
          exact ((hCH_bd.2 heC).2.1 hxe).2 hxV
        · rw [interSet_E]
          ext e
          simp only [mem_ofPred_eq]
          refine ⟨fun ⟨heH, hebd⟩ => ?_,
            fun heC => ⟨hCH_bd.2 heC, hCU_bd ▸ subset_closure.trans (C_bd.closure_subset_U heC)⟩⟩
          obtain ⟨x, hxe⟩ := heH.1
          have hxnotV : x ∉ C_bd.V := fun hxC => (heH.2.1 hxe).2 (hCH_bd.1 hxC)
          obtain ⟨f, hfC, hxf⟩ := C_bd.exists_edge_of_mem (hCU_bd.symm ▸ hebd hxe) hxnotV
          have hef : e = f :=
            atom_eq_of_mem (Or.inl (Or.inr heH)) (Or.inl (Or.inr (hCH_bd.2 hfC))) hxe hxf
          exact hef ▸ hfC
      exact hEq_C ▸ hC_bd
    have hBridge_V : ∀ v ∈ H.V, η.vMap v ∈ V(J) → v ∈ Δ := by
      intro v hvH hvJ
      have hlt : d (r i) {v} < beta := hDist_J v hvH hvJ
      have hvA : ({v} : Set S) ∈ H.A := Or.inl (Or.inl ⟨v, hvH, rfl⟩)
      exact (hSub_int {v} hvA hlt (mem_singleton v)).1
    exact ⟨{
      Λ := Λ
      Δ := Δ
      T₁ := T₁
      d₁ := d₁
      η_Λ := η_Λ
      soc_Λ := soc_Λ
      soc_star := soc_star
      isZone := hZone
      isCleared := hClear
      isRearranged := hRearr
      isCircuit_bd := hCirc_bd
      mem_R_cleared := hΛR
      isClosedDisc_Δ := hDisc_Δ
      isNormal_bd := hNorm_bd
      soc_Λ_le := hsoc_Λ_le
      soc_Λ_G := hsoc_Λ_G
      vMap_eq := hη_Λ_v
      eMap_eq := hη_Λ_e
      soc_Λ_bar := hsoc_Λ_bar
      soc_Λ_natural := hsoc_Λ_nat
      soc_star_G := hsoc_star_G
      soc_star_Ω := hsoc_star_Ω
      Λ_subset_Δ := hΛ_sub_Δ
      bridge_V_subset_Δ := hBridge_V
      dist_le_of_inter_Δ := hDist_Δ
      subset_interior_Δ_of_dist_lt := hSub_int
      hasCircuit_compl_Δ := hCirc_compl
      isRigid_cleared := hRigid_Λ
      dichotomy := hDich.imp_right (fun hno P_set hCrook hEq =>
          hno P_set hCrook (le_of_eq hEq.symm))
    }⟩
  let D : ∀ i : Fin k, Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt
      i :=
    fun i => Classical.choice (hex i)
  refine ⟨D, fun i j hij => Set.disjoint_left.mpr fun σ hσi hσj => ?_⟩
  obtain ⟨x, hxA, hσx⟩ := exists_atom_of_point H σ
  have hdi : d (r i) x ≤ 3 * beta + 6 := (D i).dist_le_of_inter_Δ x hxA ⟨σ, hσx, hσi⟩
  have hdj : d (r j) x ≤ 3 * beta + 6 := (D j).dist_le_of_inter_Δ x hxA ⟨σ, hσx, hσj⟩
  have hriA : r i ∈ H.A := Or.inr (hr_eye i).1
  have hrjA : r j ∈ H.A := Or.inr (hr_eye j).1
  have htri := hd_tri (r i) hriA x hxA (r j) hrjA
  have hsym := hd_symm x hxA (r j) hrjA
  have hd_ij := hr_dist i j hij
  omega

/-- Statement of Graph Minors XV, (7.6) (page 139):
"$G^*_1, \dots, G^*_k$ *are mutually disjoint." -/
def GM15Theorem76Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' lam π beta μ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (η₀ : SpanEmbedding H (section7G0 G H η d θ' μ r))
    (S₀ : Set (Society α β)) (α₀_disc : Society α β → Set S) (α₀_pt : α → S)
    (D : ∀ i : Fin k, Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt i),
    IsFlatSpan G H η θ_star θ lam μ T_star T →
    HasTangleMetric H θ T d →
    1 ≤ μ → 2 * (θ' + 12 * μ + 14) + μ ≤ θ →
    Injective r →
    (∀ i : Fin k, IsDrawingEye G H η θ T (r i)) →
    (∀ i j : Fin k, i ≠ j → d (r i) (r j) = θ) →
    (∀ v ∈ H.V, η₀.vMap v = η.vMap v) →
    IsThreeSegregation (section7G0 G H η d θ' μ r) S₀ →
    IsSurfaceArrangement S₀ α₀_disc α₀_pt →
    IsCompatibleWith (section7G0 G H η d θ' μ r) H η₀ S₀ α₀_disc α₀_pt →
    Pairwise (fun i j : Fin k => Disjoint (D i).Δ (D j).Δ) →
    Pairwise (fun i j : Fin k => Disjoint V((D i).soc_star.G) V((D j).soc_star.G))

/-- **Graph Minors XV, (7.6)** (page 139):
`G_1*, ..., G_k*` are mutually disjoint.
Proved from `(7.2)` (`theorem_7_2_proof`) and `(7.5)` (`Section75EyeData`). -/
theorem theorem_7_6_proof : GM15Theorem76Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ' lam π beta μ k T_star T d r η₀ S₀ α₀_disc α₀_pt D
    hFlat hMetric hμ1 hθ_bound hr_inj hr_eye hr_dist hη₀_v hThree hArr₀ hCompat₀ hDisj_Δ
    i j hij
  refine Set.disjoint_left.mpr fun v' hv'i hv'j => ?_
  let G₀ := section7G0 G H η d θ' μ r
  have hmem_star : ∀ m : Fin k, v' ∈ V((D m).soc_star.G) →
      v' ∈ V(eyeBridgeUnion G H η d θ' μ (r m)) ∨
      v' ∈ V(arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt (D m).Δ) := by
    intro m hvm
    rw [(D m).soc_star_G, vertexSet_subgraphUnion] at hvm
    exact hvm
  have hmem_pullback_Δ : ∀ m : Fin k,
      v' ∈ V(arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt (D m).Δ) →
      (∃ A ∈ S₀, α₀_disc A ⊆ (D m).Δ ∧ v' ∈ V(A.G)) ∨
      (v' ∈ segregationVertices S₀ ∧ α₀_pt v' ∈ (D m).Δ) := by
    intro m hvm
    rw [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce] at hvm
    rcases hvm.1 with hA | hseg
    · obtain ⟨A, ⟨hA_mem, hA_sub⟩, hv'A⟩ := mem_iUnion₂.mp hA
      exact Or.inl ⟨A, hA_mem, hA_sub, hv'A⟩
    · exact Or.inr hseg
  -- Case 1: `v' ∈ V(η.imageGraph)`.
  by_cases hv'_im : v' ∈ V(η.imageGraph)
  · obtain ⟨u, huH, rfl⟩ := η.bijOn_v.surjOn hv'_im
    have hu_in_Δ : ∀ m : Fin k, η.vMap u ∈ V((D m).soc_star.G) → u ∈ (D m).Δ := by
      intro m hvm
      rcases hmem_star m hvm with hvJ | hvP
      · exact (D m).bridge_V_subset_Δ u huH hvJ
      · rcases hmem_pullback_Δ m hvP with ⟨A, hA_mem, hA_sub, hvA⟩ | ⟨hv_seg, hpt⟩
        · rw [← hη₀_v u huH] at hvA
          exact hA_sub ((hCompat₀.inter_V_iff A hA_mem u huH).mpr hvA)
        · rw [← hη₀_v u huH] at hv_seg hpt
          rwa [hCompat₀.pt_eq u huH hv_seg] at hpt
    exact Set.disjoint_left.mp (hDisj_Δ hij) (hu_in_Δ i hv'i) (hu_in_Δ j hv'j)
  -- Case 2: `v' ∉ V(η.imageGraph)`.
  · have hnot_J : ∀ m₁ m₂ : Fin k, m₁ ≠ m₂ →
        v' ∈ V((D m₂).soc_star.G) → v' ∉ V(eyeBridgeUnion G H η d θ' μ (r m₁)) := by
      intro m₁ m₂ hm₁₂ hvm₂ hvm₁
      rcases hmem_star m₂ hvm₂ with hvJ₂ | hvP₂
      · exact hv'_im ((theorem_7_2_proof G H η θ_star θ θ' lam μ k T_star T d r
          hFlat hMetric hμ1 hθ_bound hr_inj hr_eye hr_dist m₁ m₂ hm₁₂).2.2 ⟨hvm₁, hvJ₂⟩)
      · have hv'G₀ : v' ∈ V(G₀) := by
          rw [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce] at hvP₂
          exact hvP₂.2
        have hv'J₀ : v' ∈ V(remainingBridgeUnion G H η d θ' μ r) := by
          change v' ∈ V(section7G0 G H η d θ' μ r) at hv'G₀
          rw [section7G0, vertexSet_subgraphSUnion] at hv'G₀
          obtain ⟨Q, hQ, hv'Q⟩ := mem_iUnion₂.mp hv'G₀
          rcases hQ with rfl | rfl
          · exact False.elim (hv'_im hv'Q)
          · exact hv'Q
        simp only [eyeBridgeUnion, remainingBridgeUnion, vertexSet_subgraphSUnion, mem_iUnion]
          at hvm₁ hv'J₀
        obtain ⟨B₁, ⟨hB₁, z₁, hz₁B₁, u₁, ⟨hu₁H, hu₁Z₁⟩, rfl⟩, hv'B₁⟩ := hvm₁
        obtain ⟨B₀, ⟨hB₀, hB₀_disj⟩, hv'B₀⟩ := hv'J₀
        have hB_comp : ∀ {B : Graph α β},
            IsBridge G η.imageGraph B → v' ∈ V(B) →
            ∃ C ∈ graphComponents (deleteVertices G V(η.imageGraph)),
              v' ∈ V(C) ∧
              V(B) = V(C) ∪ {w ∈ V(η.imageGraph) | ∃ e ∈ E(G), ∃ x ∈ V(C), G.IsLink e x w} := by
          intro B hB hv'B
          rcases hB.2.2 with ⟨e, _, w₁, hw₁, w₂, hw₂, _, hVB, _⟩ | ⟨C, hC, hVB, _⟩
          · rw [hVB] at hv'B
            rcases hv'B with rfl | rfl
            · exact False.elim (hv'_im hw₁)
            · exact False.elim (hv'_im hw₂)
          · have hv'C : v' ∈ V(C) := by
              rw [hVB] at hv'B
              rcases hv'B with hv'C | ⟨hv'H, _⟩
              · exact hv'C
              · exact False.elim (hv'_im hv'H)
            exact ⟨C, hC, hv'C, hVB⟩
        obtain ⟨C₁, hC₁, hv'C₁, hVB₁⟩ := hB_comp hB₁ hv'B₁
        obtain ⟨C₀, hC₀, hv'C₀, hVB₀⟩ := hB_comp hB₀ hv'B₀
        have hC_eq : C₁ = C₀ := isGraphComponent_eq_of_mem_inter hC₁ hC₀ ⟨v', hv'C₁, hv'C₀⟩
        have hVB_eq : V(B₁) = V(B₀) := by rw [hVB₁, hVB₀, hC_eq]
        have hz₁B₀ : η.vMap u₁ ∈ V(B₀) := hVB_eq ▸ hz₁B₁
        exact Set.disjoint_left.mp hB₀_disj hz₁B₀
          (mem_iUnion.mpr ⟨m₁, u₁, ⟨hu₁H, hu₁Z₁⟩, rfl⟩)
    have hv'Pi : v' ∈ V(arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt (D i).Δ) :=
      (hmem_star i hv'i).resolve_left (hnot_J i j hij hv'j)
    have hv'Pj : v' ∈ V(arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt (D j).Δ) :=
      (hmem_star j hv'j).resolve_left (hnot_J j i hij.symm hv'i)
    have hseg_in_bar : ∀ {A : Society α β}, A ∈ S₀ → v' ∈ V(A.G) →
        v' ∈ segregationVertices S₀ → v' ∈ A.Ω.bar := by
      intro A hA hv'A hv'seg
      obtain ⟨A', hA', hv'A'_bar⟩ := mem_iUnion₂.mp hv'seg
      by_cases hAA' : A = A'
      · subst hAA'; exact hv'A'_bar
      · exact (hThree.1.vertex_inter_subset A hA A' hA' hAA' ⟨hv'A, A'.bar_subset hv'A'_bar⟩).1
    by_cases hv'_seg : v' ∈ segregationVertices S₀
    · have hpt_in_Δ : ∀ m : Fin k,
          v' ∈ V(arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt (D m).Δ) →
          α₀_pt v' ∈ (D m).Δ := by
        intro m hvm
        rcases hmem_pullback_Δ m hvm with ⟨A, hA_mem, hA_sub, hv'A⟩ | ⟨_, hpt⟩
        · have hv'_bar : v' ∈ A.Ω.bar := hseg_in_bar hA_mem hv'A hv'_seg
          have hpt_bd : α₀_pt v' ∈ subBd (α₀_disc A) := (hArr₀.isClosedDisc A hA_mem).2 v' hv'_bar
          have hpt_A : α₀_pt v' ∈ α₀_disc A :=
            (hArr₀.isClosedDisc A hA_mem).1.isClosed.closure_subset_iff.mpr Subset.rfl hpt_bd.1
          exact hA_sub hpt_A
        · exact hpt
      exact Set.disjoint_left.mp (hDisj_Δ hij) (hpt_in_Δ i hv'Pi) (hpt_in_Δ j hv'Pj)
    · rcases hmem_pullback_Δ i hv'Pi with ⟨A, hA_mem, hA_sub, hv'A⟩ | ⟨hseg, _⟩
      · rcases hmem_pullback_Δ j hv'Pj with ⟨A', hA'_mem, hA'_sub, hv'A'⟩ | ⟨hseg, _⟩
        · have hAA'_ne : A ≠ A' := by
            intro hEq
            subst hEq
            obtain ⟨φ_A⟩ := (hArr₀.isClosedDisc A hA_mem).1
            have hx₀ : (φ_A ⟨0, by simp [ClosedUnitDisc]⟩).val ∈ α₀_disc A :=
              (φ_A ⟨0, by simp [ClosedUnitDisc]⟩).property
            exact Set.disjoint_left.mp (hDisj_Δ hij) (hA_sub hx₀) (hA'_sub hx₀)
          have hv'_bar : v' ∈ A.Ω.bar :=
            (hThree.1.vertex_inter_subset A hA_mem A' hA'_mem hAA'_ne ⟨hv'A, hv'A'⟩).1
          exact hv'_seg (mem_iUnion₂.mpr ⟨A, hA_mem, hv'_bar⟩)
        · exact hv'_seg hseg
      · exact hv'_seg hseg

/-- Every point of `EuclideanPlane` is an interior point (`IsInteriorPoint`). -/
private theorem isInteriorPoint_euclideanPlane (x : EuclideanPlane) : IsInteriorPoint x := by
  let U : Set EuclideanPlane := (fun y : EuclideanPlane => y + x) '' OpenUnitDisc
  have hHomeo := (Homeomorph.addRight x).image OpenUnitDisc
  have hOpen_ball : IsOpen OpenUnitDisc := Metric.isOpen_ball
  have hOpen_U : IsOpen U := (Homeomorph.addRight x).isOpenMap OpenUnitDisc hOpen_ball
  have hxU : x ∈ U := ⟨0, by simp [OpenUnitDisc], by simp⟩
  exact ⟨U, hOpen_U, hxU, ⟨hHomeo.symm⟩⟩

/-- For any closed disc `D` in `EuclideanPlane`, `frontier D = discBd D`. -/
private theorem isClosedDisc_frontier_eq_discBd_euclideanPlane {D : Set EuclideanPlane}
    (hD : IsClosedDisc D) : frontier D = discBd D := by
  have hman : ∀ x : EuclideanPlane, IsManifoldPoint x :=
    fun x => (isInteriorPoint_euclideanPlane x).isManifoldPoint
  have hcl : IsClosed D := hD.isCompact.isClosed
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  obtain ⟨u1, -⟩ := c.union_ball
  have hO := c.isOpen_image_ball hman
  have hsub : g '' Metric.ball 0 1 ⊆ D := fun x hx => u1 ▸ Or.inl hx
  apply subset_antisymm
  · intro x hx
    have hxD : x ∈ D := hcl.frontier_subset hx
    rw [← u1] at hxD
    rcases hxD with h' | h'
    · exact absurd (interior_maximal hsub hO h') hx.2
    · exact h'
  · intro x hx
    have hxD : x ∈ D := Surface.discBd_subset _ hx
    refine ⟨subset_closure hxD, fun hint => ?_⟩
    obtain ⟨U, hU, hxU, ⟨f⟩⟩ := isInteriorPoint_euclideanPlane x
    classical
    let G : ℂ → EuclideanPlane := fun w =>
      if hw : complexPlane w ∈ OpenUnitDisc then (f.symm ⟨_, hw⟩).val else x
    let M : Set ℂ := complexPlane ⁻¹' OpenUnitDisc
    have hMo : IsOpen M := Metric.isOpen_ball.preimage complexPlane.continuous
    have hG : ∀ w (hw : w ∈ M), G w = (f.symm ⟨_, hw⟩).val := fun w hw => by
      have hw' : complexPlane w ∈ OpenUnitDisc := hw
      simp only [G, hw', dite_true]
    have hGc : ContinuousOn G M := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : M.domRestrict G = fun w : M => (f.symm ⟨complexPlane w.val, w.property⟩).val :=
        funext fun w => hG w.val w.property
      rw [this]
      refine continuous_subtypeVal.comp (f.symm.continuous.comp ?_)
      exact Continuous.subtype_mk (complexPlane.continuous.comp continuous_subtypeVal) _
    have hGi : InjOn G M := by
      intro a ha b hb hab
      rw [hG a ha, hG b hb] at hab
      have h₁ := f.symm.injective (Subtype.ext hab)
      exact complexPlane.injective (congrArg Subtype.val h₁)
    let B : Set ℂ := M ∩ G ⁻¹' interior D
    have hBo : IsOpen B := hGc.isOpen_inter_preimage hMo isOpen_interior
    have hBD : MapsTo G B D := fun w hw => interior_subset hw.2
    have hHc : ContinuousOn (h ∘ G) B := c.hc.comp (hGc.mono inter_subset_left) hBD
    have hHi : InjOn (h ∘ G) B := by
      intro a ha b hb hab
      apply hGi ha.1 hb.1
      have := congrArg g hab
      simpa [c.gh (hBD ha), c.gh (hBD hb)] using this
    have hOpen := isOpen_image_of_injOn hBo hHc hHi
    set w₀ : ℂ := complexPlane.symm (f ⟨x, hxU⟩).val with hw₀
    have hw₀M : w₀ ∈ M := by
      change complexPlane w₀ ∈ OpenUnitDisc
      rw [hw₀, LinearIsometryEquiv.apply_symm_apply]
      exact (f ⟨x, hxU⟩).property
    have hGw : G w₀ = x := by
      rw [hG w₀ hw₀M]
      have : (⟨complexPlane w₀, hw₀M⟩ : OpenUnitDisc) = f ⟨x, hxU⟩ := by
        apply Subtype.ext
        change complexPlane w₀ = _
        rw [hw₀, LinearIsometryEquiv.apply_symm_apply]
      rw [this, f.symm_apply_apply]
    have hw₀B : w₀ ∈ B := ⟨hw₀M, show G w₀ ∈ interior D from hGw ▸ hint⟩
    have hball : h x ∈ interior (Metric.closedBall (0 : ℂ) 1) := by
      refine mem_interior.mpr ⟨_, ?_, hOpen, ⟨w₀, hw₀B, by simp [hGw]⟩⟩
      rintro _ ⟨w, hw, rfl⟩
      exact c.hm (hBD hw)
    rw [interior_closedBall _ one_ne_zero] at hball
    have hsph : h x ∈ Metric.sphere (0 : ℂ) 1 := c.bd ▸ mem_image_of_mem h hx
    rw [Metric.mem_ball, Metric.mem_sphere.mp hsph] at hball
    exact lt_irrefl _ hball

/-- For any closed disc `D` in `EuclideanPlane`, `subBd D = discBd D`. -/
private theorem isClosedDisc_subBd_eq_discBd_euclideanPlane {D : Set EuclideanPlane}
    (hD : IsClosedDisc D) : subBd D = discBd D := by
  rw [GM11.subBd_eq_frontier, isClosedDisc_frontier_eq_discBd_euclideanPlane hD]

/-- Given two closed discs `D₁` and `D₂` and a homeomorphism `e_bd : discBd D₁ ≃ₜ discBd D₂`,
there exist mutually-inverse continuous maps `f : S₁ → S₂` and `f' : S₂ → S₁` between `D₁` and `D₂`
extending `e_bd`. -/
private theorem exists_disc_extension_of_bd_homeo
    {S₁ : Type*} {S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂]
    {D₁ : Set S₁} {D₂ : Set S₂} (hD₁ : IsClosedDisc D₁) (hD₂ : IsClosedDisc D₂)
    (e_bd : discBd D₁ ≃ₜ discBd D₂) :
    ∃ (f : S₁ → S₂) (f' : S₂ → S₁),
      MapsTo f D₁ D₂ ∧ MapsTo f' D₂ D₁ ∧
      ContinuousOn f D₁ ∧ ContinuousOn f' D₂ ∧
      LeftInvOn f' f D₁ ∧ LeftInvOn f f' D₂ ∧
      ∀ x : discBd D₁, f x.val = (e_bd x).val := by
  obtain ⟨h₁, g₁, c₁⟩ := hD₁.exists_isChart
  obtain ⟨h₂, g₂, c₂⟩ := hD₂.exists_isChart
  have hsub₁ := Surface.discBd_subset D₁
  have hsub₂ := Surface.discBd_subset D₂
  have hs_sub : Metric.sphere (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 :=
      Metric.sphere_subset_closedBall
  obtain ⟨e₁', he₁'⟩ := exists_homeomorph_image (c₁.hc.mono hsub₁)
    (by rw [c₁.bd]; exact c₁.gc.mono hs_sub) (c₁.gh.mono hsub₁)
  let e₁ : discBd D₁ ≃ₜ Metric.sphere (0 : ℂ) 1 := e₁'.trans (Homeomorph.setCongr c₁.bd)
  have he₁ : ∀ x : discBd D₁, (e₁ x).val = h₁ x.val := fun x => he₁' x
  obtain ⟨e₂', he₂'⟩ := exists_homeomorph_image (c₂.hc.mono hsub₂)
    (by rw [c₂.bd]; exact c₂.gc.mono hs_sub) (c₂.gh.mono hsub₂)
  let e₂ : discBd D₂ ≃ₜ Metric.sphere (0 : ℂ) 1 := e₂'.trans (Homeomorph.setCongr c₂.bd)
  have he₂ : ∀ x : discBd D₂, (e₂ x).val = h₂ x.val := fun x => he₂' x
  let e_sph : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 := (e₁.symm.trans e_bd).trans e₂
  obtain ⟨h₀, k₀, m, hh₀⟩ := exists_bdMatch e_sph
  obtain ⟨ψ, χ, m', hψ⟩ := exists_bdMatch_closedInner oArc_sphere oArc_sphere m
  rw [closedInner_sphere] at m'
  obtain ⟨m_maps₁, m_maps₂, m_left, m_right, m_cont₁, m_cont₂⟩ := m'
  let f : S₁ → S₂ := g₂ ∘ ψ ∘ h₁
  let f' : S₂ → S₁ := g₁ ∘ χ ∘ h₂
  refine ⟨f, f', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact c₂.gm (m_maps₁ (c₁.hm hx))
  · intro y hy
    exact c₁.gm (m_maps₂ (c₂.hm hy))
  · exact c₂.gc.comp (m_cont₁.comp c₁.hc c₁.hm) (m_maps₁.comp c₁.hm)
  · exact c₁.gc.comp (m_cont₂.comp c₂.hc c₂.hm) (m_maps₂.comp c₂.hm)
  · intro x hx
    dsimp only [f, f', Function.comp_apply]
    rw [c₂.hg (m_maps₁ (c₁.hm hx)), m_left (c₁.hm hx), c₁.gh hx]
  · intro y hy
    dsimp only [f, f', Function.comp_apply]
    rw [c₁.hg (m_maps₂ (c₂.hm hy)), m_right (c₂.hm hy), c₂.gh hy]
  · intro x
    dsimp only [f, Function.comp_apply]
    have hx_sph : h₁ x.val ∈ Metric.sphere (0 : ℂ) 1 := c₁.bd ▸ mem_image_of_mem h₁ x.property
    have he₁_x : (⟨h₁ x.val, hx_sph⟩ : Metric.sphere (0 : ℂ) 1) = e₁ x := Subtype.ext (he₁ x).symm
    rw [hψ hx_sph, hh₀ ⟨h₁ x.val, hx_sph⟩, he₁_x]
    simp only [e_sph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [he₂ (e_bd x), c₂.gh (hsub₂ (e_bd x).property)]

/-- Given `AgreesWithOArcHomeo ν Ω C φ`, `InjOn ν Ω.bar`, and a nonempty `Ω`-clockwise list `L`,
there is a strictly increasing sequence `t : ℕ → ℝ` with `t i < t 0 + 2π` and
`(φ (Circle.exp (t i))).1 = ν (L[i])` for all `i < L.length`. -/
private theorem exists_angles_of_isClockwiseSeq
    {S : Type*} [TopologicalSpace S] {α : Type*}
    {ν : α → S} {Ω : CyclicPerm α} {C : Set S} {φ : Circle ≃ₜ C} {L : List α}
    (hA : AgreesWithOArcHomeo ν Ω C φ) (hinj : InjOn ν Ω.bar)
    (hcw : Ω.IsClockwiseSeq L) (hlen : 1 ≤ L.length) :
    ∃ t : ℕ → ℝ,
      StrictMono t ∧
      (∀ i < L.length, t i < t 0 + 2 * Real.pi) ∧
      ∀ (i : ℕ) (hi : i < L.length), (φ (Circle.exp (t i))).val = ν (L[i]'hi) := by
  classical
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  let pt : ℝ → S := fun t => (φ (Circle.exp t)).val
  have hpt_eq_iff : ∀ t₁ t₂ : ℝ, pt t₁ = pt t₂ ↔ ∃ m : ℤ, t₁ = t₂ + m * (2 * Real.pi) := by
    intro t₁ t₂
    constructor
    · intro h
      have h1 : φ (Circle.exp t₁) = φ (Circle.exp t₂) := Subtype.ext h
      exact Circle.exp_eq_exp.mp (φ.injective h1)
    · rintro ⟨m, rfl⟩
      have h2 : Circle.exp (t₂ + m * (2 * Real.pi)) = Circle.exp t₂ :=
        Circle.exp_eq_exp.mpr ⟨m, rfl⟩
      simp [pt, h2]
  have hpt_inj : ∀ t₀ : ℝ, InjOn pt (Ico t₀ (t₀ + 2 * Real.pi)) := by
    intro t₀ t₁ ht₁ t₂ ht₂ h
    obtain ⟨m, rfl⟩ := (hpt_eq_iff t₁ t₂).mp h
    have hm0 : m = 0 := by
      by_contra hm
      rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have : (m : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hm_le hpi.le
        linarith [ht₁.1, ht₂.2]
      · have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hgt
        have : 1 * (2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hm_ge hpi.le
        linarith [ht₁.2, ht₂.1]
    simp [hm0]
  by_cases hlen3 : 3 ≤ L.length
  · have h012 : Ω.IsClockwise3 (L[0]'(by omega)) (L[1]'(by omega)) (L[2]'(by omega)) :=
      (Ω.mem_interval_of_lt hcw (by omega) (by omega) hlen3).2
    obtain ⟨t₀, t₁, t₂, ht01, ht12, ht20, hpt0, hpt1, hpt2⟩ :=
      hA.2 (L[0]'(by omega)) (L[1]'(by omega)) (L[2]'(by omega)) h012
    have hshift3 : ∀ v₁ v₂ : α, Ω.IsClockwise3 (L[0]'(by omega)) v₁ v₂ →
        ∃ u₁ u₂ : ℝ, t₀ < u₁ ∧ u₁ < u₂ ∧ u₂ < t₀ + 2 * Real.pi ∧
          pt u₁ = ν v₁ ∧ pt u₂ = ν v₂ := by
      intro v₁ v₂ hcw3
      obtain ⟨s₀, s₁, s₂, hs01, hs12, hs20, hs₀, hs₁, hs₂⟩ := hA.2 (L[0]'(by omega)) v₁ v₂ hcw3
      obtain ⟨m, hm⟩ := (hpt_eq_iff t₀ s₀).mp (hpt0.trans hs₀.symm)
      refine ⟨s₁ + m * (2 * Real.pi), s₂ + m * (2 * Real.pi), by linarith, by linarith, by linarith,
        ?_, ?_⟩
      · exact ((hpt_eq_iff _ s₁).mpr ⟨m, rfl⟩).trans hs₁
      · exact ((hpt_eq_iff _ s₂).mpr ⟨m, rfl⟩).trans hs₂
    have hex : ∀ (i : ℕ) (hi : i < L.length),
        ∃ u ∈ Ico t₀ (t₀ + 2 * Real.pi), pt u = ν (L[i]'hi) ∧ (0 < i → t₀ < u) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · exact ⟨t₀, ⟨le_rfl, by linarith⟩, hpt0, fun h => (Nat.lt_irrefl 0 h).elim⟩
      · by_cases hi1 : i = 1
        · subst hi1
          exact ⟨t₁, ⟨le_of_lt ht01, by linarith⟩, hpt1, fun _ => ht01⟩
        · have hcw_i : Ω.IsClockwise3 (L[0]'(by omega)) (L[1]'(by omega)) (L[i]'hi) :=
            (Ω.mem_interval_of_lt hcw (by omega) (by omega) hi).2
          obtain ⟨u₁, u₂, hu01, hu12, hu20, _, hu₂⟩ := hshift3 (L[1]'(by omega)) (L[i]'hi) hcw_i
          exact ⟨u₂, ⟨le_of_lt (hu01.trans hu12), hu20⟩, hu₂, fun _ => hu01.trans hu12⟩
    let t : ℕ → ℝ := fun i =>
      if hi : i < L.length then Classical.choose (hex i hi) else t₀ + 2 * Real.pi + i
    have ht_spec : ∀ (i : ℕ) (hi : i < L.length),
        t i ∈ Ico t₀ (t₀ + 2 * Real.pi) ∧ pt (t i) = ν (L[i]'hi) ∧ (0 < i → t₀ < t i) := by
      intro i hi
      have h_eq : t i = Classical.choose (hex i hi) := by
        dsimp only [t]; split_ifs; rfl
      rw [h_eq]
      exact Classical.choose_spec (hex i hi)
    have ht0_eq : t 0 = t₀ := by
      obtain ⟨ht0_mem, ht0_pt, _⟩ := ht_spec 0 (by omega)
      exact hpt_inj t₀ ht0_mem ⟨le_rfl, by linarith⟩ (ht0_pt.trans hpt0.symm)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j < L.length
      · have hi : i < L.length := hij.trans hj
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · rw [ht0_eq]
          exact (ht_spec j hj).2.2 hij
        · have hcw_ij : Ω.IsClockwise3 (L[0]'(by omega)) (L[i]'hi) (L[j]'hj) :=
            (Ω.mem_interval_of_lt hcw hi_pos hij hj).2
          obtain ⟨u₁, u₂, hu01, hu12, hu20, hu₁, hu₂⟩ := hshift3 (L[i]'hi) (L[j]'hj) hcw_ij
          have hti : t i = u₁ :=
            hpt_inj t₀ (ht_spec i hi).1 ⟨le_of_lt hu01, hu12.trans hu20⟩
              ((ht_spec i hi).2.1.trans hu₁.symm)
          have htj : t j = u₂ :=
            hpt_inj t₀ (ht_spec j hj).1 ⟨le_of_lt (hu01.trans hu12), hu20⟩
              ((ht_spec j hj).2.1.trans hu₂.symm)
          linarith
      · by_cases hi : i < L.length
        · have hti := (ht_spec i hi).1.2
          have htj : t j = t₀ + 2 * Real.pi + j := by dsimp only [t]; split_ifs; rfl
          have hj_nonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith
        · have hti : t i = t₀ + 2 * Real.pi + i := by dsimp only [t]; split_ifs; rfl
          have htj : t j = t₀ + 2 * Real.pi + j := by dsimp only [t]; split_ifs; rfl
          have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
          linarith
    · intro i hi
      rw [ht0_eq]
      exact (ht_spec i hi).1.2
    · intro i hi
      simpa [pt] using (ht_spec i hi).2.1
  · have hmem0 : L[0]'hlen ∈ Ω.bar := hcw.2.1 _ (List.getElem_mem hlen)
    obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (φ.symm ⟨ν (L[0]'hlen), hA.1 _ hmem0⟩)
    have hpt0 : (φ (Circle.exp θ₀)).val = ν (L[0]'hlen) := by
      rw [hθ₀, φ.apply_symm_apply]
    rcases ( by omega : L.length = 1 ∨ L.length = 2 ) with hlen1 | hlen2
    · refine ⟨fun i => θ₀ + i, ?_, ?_, ?_⟩
      · intro i j hij
        have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        linarith
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp [hpi]
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using hpt0
    · have h1_lt : 1 < L.length := by omega
      have hmem1 : L[1]'h1_lt ∈ Ω.bar := hcw.2.1 _ (List.getElem_mem h1_lt)
      obtain ⟨θ₁', hθ₁'⟩ := Circle.exp_surjective (φ.symm ⟨ν (L[1]'h1_lt), hA.1 _ hmem1⟩)
      obtain ⟨θ₁, hθ₁_mem, hθ₁_exp⟩ := Circle.periodic_exp.exists_mem_Ico hpi θ₁' θ₀
      have hpt1 : (φ (Circle.exp θ₁)).val = ν (L[1]'h1_lt) := by
        rw [← hθ₁_exp, hθ₁', φ.apply_symm_apply]
      have hne01 : L[0]'hlen ≠ L[1]'h1_lt := by
        intro heq
        have := (List.Nodup.getElem_inj_iff hcw.1).mp heq
        omega
      have hθ0_lt_θ1 : θ₀ < θ₁ := by
        rcases eq_or_lt_of_le hθ₁_mem.1 with rfl | hlt
        · exfalso
          exact hne01 (hinj hmem0 hmem1 (hpt0.symm.trans hpt1))
        · exact hlt
      let t : ℕ → ℝ := fun i =>
        if i = 0 then θ₀ else if i = 1 then θ₁ else θ₀ + 2 * Real.pi + i
      refine ⟨t, ?_, ?_, ?_⟩
      · intro i j hij
        dsimp only [t]
        by_cases hj : j < 2
        · have hi0 : i = 0 := by omega
          have hj1 : j = 1 := by omega
          subst hi0; subst hj1
          simpa using hθ0_lt_θ1
        · by_cases hi : i < 2
          · have hj_nonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · simp only [↓reduceIte, show j ≠ 0 by omega, show j ≠ 1 by omega]
              linarith
            · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show j ≠ 0 by omega, show j ≠
                  1 by omega]
              linarith [hθ₁_mem.2]
          · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show j ≠ 0 by omega,
              show j ≠ 1 by omega, ↓reduceIte]
            have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
            linarith
      · intro i hi
        dsimp only [t]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp [hpi]
        · simpa using hθ₁_mem.2
      · intro i hi
        dsimp only [t]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simpa using hpt0
        · simpa using hpt1

/-- Given `AgreesWithOArcHomeo ν₁ Ω C₁ φ₁` and `AgreesWithOArcHomeo ν₂ Ω C₂ φ₂` with
`InjOn ν₁ Ω.bar` and `InjOn ν₂ Ω.bar`, there is a homeomorphism `e_bd : C₁ ≃ₜ C₂` mapping
`ν₁ v` to `ν₂ v` for every `v ∈ Ω.bar`. -/
private theorem exists_bd_homeo_of_agreesWithOArcHomeo
    {S₁ : Type*} {S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂] {α : Type*}
    {ν₁ : α → S₁} {ν₂ : α → S₂} {Ω : CyclicPerm α} {C₁ : Set S₁} {C₂ : Set S₂}
    {φ₁ : Circle ≃ₜ C₁} {φ₂ : Circle ≃ₜ C₂}
    (hA₁ : AgreesWithOArcHomeo ν₁ Ω C₁ φ₁) (hA₂ : AgreesWithOArcHomeo ν₂ Ω C₂ φ₂)
    (hinj₁ : InjOn ν₁ Ω.bar) (hinj₂ : InjOn ν₂ Ω.bar) :
    ∃ e_bd : C₁ ≃ₜ C₂, ∀ v (hv : v ∈ Ω.bar), (e_bd ⟨ν₁ v, hA₁.1 v hv⟩).val = ν₂ v := by
  rcases Ω.bar.eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
  · refine ⟨φ₁.symm.trans φ₂, fun v hv => ?_⟩
    rw [hemp] at hv
    exact hv.elim
  · obtain ⟨L, hL_len, hL_set, _, hcw⟩ := Ω.exists_isClockwiseSeq_of_subset_bar Subset.rfl hw₀
    have hlen_pos : 1 ≤ L.length := by
      have hw₀L : w₀ ∈ L := by
        have : w₀ ∈ {v | v ∈ L} := hL_set.symm ▸ hw₀
        exact this
      exact List.length_pos_of_mem hw₀L
    obtain ⟨t₁, ht₁_mono, ht₁_bd, ht₁_pt⟩ := exists_angles_of_isClockwiseSeq hA₁ hinj₁ hcw hlen_pos
    obtain ⟨t₂, ht₂_mono, ht₂_bd, ht₂_pt⟩ := exists_angles_of_isClockwiseSeq hA₂ hinj₂ hcw hlen_pos
    obtain ⟨h_circ, hh_circ⟩ :=
      exists_circle_homeo_matching_angles L.length hlen_pos t₁ t₂ ht₁_mono ht₂_mono ht₁_bd ht₂_bd
    refine ⟨φ₁.symm.trans (h_circ.trans φ₂), fun v hv => ?_⟩
    have hvL : v ∈ L := by
      have : v ∈ {x | x ∈ L} := hL_set.symm ▸ hv
      exact this
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvL
    have hφ₁_eq : (⟨ν₁ (L[i]'hi), hA₁.1 _ hv⟩ : C₁) = φ₁ (Circle.exp (t₁ i)) :=
      Subtype.ext (ht₁_pt i hi).symm
    simp only [Homeomorph.trans_apply]
    rw [hφ₁_eq, φ₁.symm_apply_apply, hh_circ i hi, ht₂_pt i hi]

/-- Transporting a disc arrangement `IsDiscArrangement` in `EuclideanPlane` to a closed disc `Δ_S`
in a surface `S` matching a given natural order on `subBd Δ_S`. -/
theorem exists_surface_disc_arrangement_of_isDiscArrangement
    {S : Type w} [TopologicalSpace S] (hS : IsClosedSurface S) {α : Type u} {β : Type v}
    (S_soc : Society α β) {m : ℕ} (A₀ : Society α β) (A : Fin m → Society α β)
    (Δ_E α₀_E : Set EuclideanPlane) (α_disc_E : Fin m → Set EuclideanPlane)
    (α_pt_E : α → EuclideanPlane)
    (hBar : S_soc.Ω.bar ⊆ segregationVertices (insert A₀ (range A)))
    (hArr : IsDiscArrangement S_soc A₀ A Δ_E α₀_E α_disc_E α_pt_E)
    (Δ_S : Set S) (hΔ_S : IsClosedDisc Δ_S)
    (α₀_pt : α → S) (hinj_S : InjOn α₀_pt S_soc.Ω.bar)
    (hNat_S : IsNaturalOrderFrom α₀_pt S_soc.Ω (subBd Δ_S)) :
    let S_seg := insert A₀ (range A)
    ∃ (α_disc_S : Society α β → Set S) (α_pt_S : α → S),
      (∀ v ∈ S_soc.Ω.bar, α_pt_S v = α₀_pt v) ∧
      (∀ v ∈ segregationVertices S_seg, α_pt_S v ∈ Δ_S) ∧
      (∀ v ∈ segregationVertices S_seg, v ∉ S_soc.Ω.bar → α_pt_S v ∈ Δ_S \ subBd Δ_S) ∧
      InjOn α_pt_S (segregationVertices S_seg) ∧
      (∀ B ∈ S_seg, IsClosedDisc (α_disc_S B) ∧ α_disc_S B ⊆ Δ_S ∧
        ∀ x ∈ B.Ω.bar, α_pt_S x ∈ subBd (α_disc_S B)) ∧
      (∀ B ∈ S_seg, IsNaturalOrderFrom α_pt_S B.Ω (subBd (α_disc_S B))) ∧
      (∀ B ∈ S_seg, α_disc_S B ∩ subBd Δ_S ⊆ α_pt_S '' (B.Ω.bar ∩ S_soc.Ω.bar)) ∧
      (∀ B₁ ∈ S_seg, ∀ B₂ ∈ S_seg, B₁ ≠ B₂ →
        α_disc_S B₁ ∩ α_disc_S B₂ ⊆ α_pt_S '' (B₁.Ω.bar ∩ B₂.Ω.bar)) := by
  classical
  intro S_seg
  have hseg_eq : segregationVertices S_seg = A₀.Ω.bar ∪ ⋃ j : Fin m, (A j).Ω.bar := by
    ext v
    simp only [segregationVertices, S_seg, mem_iUnion, mem_insert_iff, mem_range, mem_union]
    constructor
    · rintro ⟨B, rfl | ⟨j, rfl⟩, hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨j, hv⟩
    · rintro (hv | ⟨j, hv⟩)
      · exact ⟨A₀, Or.inl rfl, hv⟩
      · exact ⟨A j, Or.inr ⟨j, rfl⟩, hv⟩
  have hinj_E_seg : InjOn α_pt_E (segregationVertices S_seg) := hseg_eq ▸ hArr.injOn_pts
  obtain ⟨φ_E, _, hA_E⟩ := hArr.bd_outer
  obtain ⟨_, φ_S, hA_S⟩ := hNat_S
  obtain ⟨e_subBd, he_subBd⟩ :=
    exists_bd_homeo_of_agreesWithOArcHomeo hA_E hA_S (hinj_E_seg.mono hBar) hinj_S
  have hbd_E : subBd Δ_E = discBd Δ_E :=
    isClosedDisc_subBd_eq_discBd_euclideanPlane hArr.isClosedDisc_Δ
  have hbd_S : subBd Δ_S = discBd Δ_S := IsClosedDisc.subBd_eq_discBd hS hΔ_S
  let e_bd : discBd Δ_E ≃ₜ discBd Δ_S :=
    (Homeomorph.setCongr hbd_E.symm).trans (e_subBd.trans (Homeomorph.setCongr hbd_S))
  obtain ⟨f, f', hf_maps, hf'_maps, hf_cont, hf'_cont, hf_left, hf_right, hf_bd⟩ :=
    exists_disc_extension_of_bd_homeo hArr.isClosedDisc_Δ hΔ_S e_bd
  have hf_subBd : ∀ x (hx : x ∈ subBd Δ_E), f x = (e_subBd ⟨x, hx⟩).val := by
    intro x hx
    have hx' : x ∈ discBd Δ_E := hbd_E ▸ hx
    have h := hf_bd ⟨x, hx'⟩
    exact h
  have hf_mem_subBd_iff : ∀ x ∈ Δ_E, f x ∈ subBd Δ_S ↔ x ∈ subBd Δ_E := by
    intro x hx
    constructor
    · intro hfx
      have hfx' : f x ∈ discBd Δ_S := hbd_S ▸ hfx
      let x₀ : discBd Δ_E := e_bd.symm ⟨f x, hfx'⟩
      have hx₀_eq : f x₀.val = f x := by
        rw [hf_bd x₀, e_bd.apply_symm_apply]
      have hx_eq : x₀.val = x := hf_left.injOn (Surface.discBd_subset Δ_E x₀.property) hx hx₀_eq
      rw [← hx_eq, hbd_E]
      exact x₀.property
    · intro hx_bd
      rw [hf_subBd x hx_bd]
      exact (e_subBd ⟨x, hx_bd⟩).property
  let disc_E : Society α β → Set EuclideanPlane := fun B =>
    if B = A₀ then α₀_E
    else if h : ∃ j : Fin m, A j = B then α_disc_E (Classical.choose h)
    else ∅
  have hdisc_E_zero : disc_E A₀ = α₀_E := by simp [disc_E]
  have hdisc_E_ne : ∀ {B : Society α β}, B ∈ S_seg → B ≠ A₀ →
      ∃ j : Fin m, A j = B ∧ disc_E B = α_disc_E j := by
    intro B hB hne
    have hex : ∃ j : Fin m, A j = B := by
      rcases hB with rfl | ⟨j, rfl⟩
      · exact (hne rfl).elim
      · exact ⟨j, rfl⟩
    refine ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
    simp [disc_E, hne, hex]
  have hdisc_E_closed : ∀ B ∈ S_seg, IsClosedDisc (disc_E B) ∧ disc_E B ⊆ Δ_E := by
    intro B hB
    by_cases h0 : B = A₀
    · subst h0; rw [hdisc_E_zero]; exact hArr.isClosedDisc_zero
    · obtain ⟨j, _, hj_disc⟩ := hdisc_E_ne hB h0
      rw [hj_disc]; exact hArr.isClosedDisc_succ j
  have hdisc_E_bd : ∀ B ∈ S_seg, ∃ φ : Circle ≃ₜ subBd (disc_E B),
      AgreesWithOArcHomeo α_pt_E B.Ω (subBd (disc_E B)) φ := by
    intro B hB
    by_cases h0 : B = A₀
    · subst h0; rw [hdisc_E_zero]; obtain ⟨φ, _, hφ⟩ := hArr.bd_zero; exact ⟨φ, hφ⟩
    · obtain ⟨j, rfl, hj_disc⟩ := hdisc_E_ne hB h0
      rw [hj_disc]; obtain ⟨φ, _, hφ⟩ := hArr.bd_succ j; exact ⟨φ, hφ⟩
  have hdisc_E_inter_bd : ∀ B ∈ S_seg,
      disc_E B ∩ subBd Δ_E ⊆ α_pt_E '' (B.Ω.bar ∩ S_soc.Ω.bar) := by
    intro B hB
    by_cases h0 : B = A₀
    · subst h0; rw [hdisc_E_zero]; exact hArr.inter_bd_zero
    · obtain ⟨j, rfl, hj_disc⟩ := hdisc_E_ne hB h0
      rw [hj_disc]; exact hArr.inter_bd_succ j
  have hdisc_E_inter : ∀ B₁ ∈ S_seg, ∀ B₂ ∈ S_seg, B₁ ≠ B₂ →
      disc_E B₁ ∩ disc_E B₂ ⊆ α_pt_E '' (B₁.Ω.bar ∩ B₂.Ω.bar) := by
    intro B₁ hB₁ B₂ hB₂ hne
    by_cases h10 : B₁ = A₀
    · subst h10
      obtain ⟨j, rfl, hj_disc⟩ := hdisc_E_ne hB₂ hne.symm
      rw [hdisc_E_zero, hj_disc]
      exact hArr.inter_zero j
    · obtain ⟨i, hAi, hi_disc⟩ := hdisc_E_ne hB₁ h10
      by_cases h20 : B₂ = A₀
      · subst h20
        rw [hi_disc, hdisc_E_zero, ← hAi, Set.inter_comm, Set.inter_comm (A i).Ω.bar]
        exact hArr.inter_zero i
      · obtain ⟨j, hAj, hj_disc⟩ := hdisc_E_ne hB₂ h20
        have hij : i ≠ j := fun heq => hne (hAi.symm.trans (congrArg A heq |>.trans hAj))
        rw [hi_disc, hj_disc, ← hAi, ← hAj]
        exact hArr.inter_succ i j hij
  have hpt_E_mem : ∀ v ∈ segregationVertices S_seg, α_pt_E v ∈ Δ_E := by
    intro v hv
    rcases mem_iUnion₂.mp hv with ⟨B, hB, hvB⟩
    obtain ⟨φ_B, hA_B⟩ := hdisc_E_bd B hB
    have hsub : subBd (disc_E B) ⊆ disc_E B := by
      rw [isClosedDisc_subBd_eq_discBd_euclideanPlane (hdisc_E_closed B hB).1]
      exact Surface.discBd_subset (disc_E B)
    exact (hdisc_E_closed B hB).2 (hsub (hA_B.1 v hvB))
  let α_disc_S : Society α β → Set S := fun B => f '' disc_E B
  let α_pt_S : α → S := fun v => f (α_pt_E v)
  have hB_img : ∀ B ∈ S_seg,
      IsClosedDisc (α_disc_S B) ∧ subBd (α_disc_S B) = f '' subBd (disc_E B) := by
    intro B hB
    obtain ⟨hB_disc, hB_sub⟩ := hdisc_E_closed B hB
    have hf'_B : ContinuousOn f' (f '' disc_E B) :=
      hf'_cont.mono (image_subset_iff.mpr fun x hx => hf_maps (hB_sub hx))
    obtain ⟨himg_disc, himg_bd⟩ :=
      hB_disc.image (hf_cont.mono hB_sub) hf'_B (hf_left.mono hB_sub)
    refine ⟨himg_disc, ?_⟩
    rw [IsClosedDisc.subBd_eq_discBd hS himg_disc, himg_bd,
      isClosedDisc_subBd_eq_discBd_euclideanPlane hB_disc]
  refine ⟨α_disc_S, α_pt_S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    dsimp only [α_pt_S]
    rw [hf_subBd (α_pt_E v) (hA_E.1 v hv), he_subBd v hv]
  · intro v hv
    exact hf_maps (hpt_E_mem v hv)
  · intro v hv hv_not
    refine ⟨hf_maps (hpt_E_mem v hv), fun hbd => ?_⟩
    have hx_bd : α_pt_E v ∈ subBd Δ_E := (hf_mem_subBd_iff (α_pt_E v) (hpt_E_mem v hv)).mp hbd
    rcases mem_iUnion₂.mp hv with ⟨B, hB, hvB⟩
    obtain ⟨φ_B, hA_B⟩ := hdisc_E_bd B hB
    have hsub : subBd (disc_E B) ⊆ disc_E B := by
      rw [isClosedDisc_subBd_eq_discBd_euclideanPlane (hdisc_E_closed B hB).1]
      exact Surface.discBd_subset (disc_E B)
    have hmem_inter : α_pt_E v ∈ disc_E B ∩ subBd Δ_E := ⟨hsub (hA_B.1 v hvB), hx_bd⟩
    obtain ⟨w, ⟨hwB, hwS⟩, hw_eq⟩ := hdisc_E_inter_bd B hB hmem_inter
    have hw_seg : w ∈ segregationVertices S_seg := mem_biUnion hB hwB
    have hvw : w = v := hinj_E_seg hw_seg hv hw_eq
    exact hv_not (hvw ▸ hwS)
  · intro u hu v hv huv
    exact hinj_E_seg hu hv (hf_left.injOn (hpt_E_mem u hu) (hpt_E_mem v hv) huv)
  · intro B hB
    obtain ⟨hdisc_B, hbd_B⟩ := hB_img B hB
    refine ⟨hdisc_B, image_subset_iff.mpr fun x hx => hf_maps ((hdisc_E_closed B hB).2 hx), ?_⟩
    intro x hx
    obtain ⟨φ_B, hA_B⟩ := hdisc_E_bd B hB
    rw [hbd_B]
    exact mem_image_of_mem f (hA_B.1 x hx)
  · intro B hB
    obtain ⟨hdisc_B, hbd_B⟩ := hB_img B hB
    obtain ⟨φ_B, hA_B⟩ := hdisc_E_bd B hB
    have hsub_B : subBd (disc_E B) ⊆ Δ_E := by
      rw [isClosedDisc_subBd_eq_discBd_euclideanPlane (hdisc_E_closed B hB).1]
      exact (Surface.discBd_subset (disc_E B)).trans (hdisc_E_closed B hB).2
    have hf'_bdB : ContinuousOn f' (f '' subBd (disc_E B)) :=
      hf'_cont.mono (image_subset_iff.mpr fun x hx => hf_maps (hsub_B hx))
    obtain ⟨e_B, he_B⟩ := exists_homeomorph_image (hf_cont.mono hsub_B) hf'_bdB
        (hf_left.mono hsub_B)
    let φ_B_S : Circle ≃ₜ subBd (α_disc_S B) :=
      φ_B.trans (e_B.trans (Homeomorph.setCongr hbd_B.symm))
    refine ⟨⟨φ_B_S⟩, φ_B_S, ?_, ?_⟩
    · intro v hv
      rw [hbd_B]
      exact mem_image_of_mem f (hA_B.1 v hv)
    · intro v₁ v₂ v₃ hcw3
      obtain ⟨t₁, t₂, t₃, ht12, ht23, ht31, h1, h2, h3⟩ := hA_B.2 v₁ v₂ v₃ hcw3
      refine ⟨t₁, t₂, t₃, ht12, ht23, ht31, ?_, ?_, ?_⟩
      · exact (he_B (φ_B (Circle.exp t₁))).trans (congrArg f h1)
      · exact (he_B (φ_B (Circle.exp t₂))).trans (congrArg f h2)
      · exact (he_B (φ_B (Circle.exp t₃))).trans (congrArg f h3)
  · rintro B hB _ ⟨⟨x, hxB, rfl⟩, hy_bd⟩
    have hx_Δ : x ∈ Δ_E := (hdisc_E_closed B hB).2 hxB
    have hx_bd : x ∈ subBd Δ_E := (hf_mem_subBd_iff x hx_Δ).mp hy_bd
    obtain ⟨v, hv, hxv⟩ := hdisc_E_inter_bd B hB ⟨hxB, hx_bd⟩
    exact ⟨v, hv, congrArg f hxv⟩
  · rintro B₁ hB₁ B₂ hB₂ hne _ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx_eq⟩⟩
    have hx12 : x₁ = x₂ :=
      hf_left.injOn ((hdisc_E_closed B₁ hB₁).2 hx₁) ((hdisc_E_closed B₂ hB₂).2 hx₂) hx_eq.symm
    subst hx12
    obtain ⟨v, hv, hxv⟩ := hdisc_E_inter B₁ hB₁ B₂ hB₂ hne ⟨hx₁, hx₂⟩
    exact ⟨v, hv, congrArg f hxv⟩

/-- If `subBd Δ` is `α₀`-normal for a surface arrangement `(S₀, α₀_disc, α₀_pt)` on a closed
surface `S`, and `A ∈ S₀` satisfies `¬ α₀_disc A ⊆ Δ`, then `α₀_disc A ∩ Δ ⊆ subBd Δ` and
`α₀_disc A ∩ Δ ⊆ α₀_pt '' A.Ω.bar`. -/
theorem inter_disc_subset_subBd_of_not_subset
    {S : Type w} [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S) {α : Type u} {β : Type v}
    {S₀ : Set (Society α β)} {α₀_disc : Society α β → Set S} {α₀_pt : α → S}
    (hArr : IsSurfaceArrangement S₀ α₀_disc α₀_pt)
    {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (hNorm : IsArrangementNormal S₀ α₀_disc α₀_pt (subBd Δ))
    {A : Society α β} (hA : A ∈ S₀) (hnot_sub : ¬ α₀_disc A ⊆ Δ) :
    α₀_disc A ∩ Δ ⊆ subBd Δ ∧ α₀_disc A ∩ Δ ⊆ α₀_pt '' A.Ω.bar := by
  let D := α₀_disc A
  obtain ⟨hD, hD_bd⟩ := hArr.isClosedDisc A hA
  have hfr_D : frontier D = subBd D := (GM11.subBd_eq_frontier D).symm
  have hfr_Δ : frontier Δ = subBd Δ := (GM11.subBd_eq_frontier Δ).symm
  have hdis_fr : Disjoint (D \ frontier D) (frontier Δ) := by
    rw [hfr_D, hfr_Δ, Set.disjoint_left]
    rintro x ⟨hxD, hx_not_bd⟩ hx_bdΔ
    obtain ⟨v, hv, rfl⟩ := hNorm A hA ⟨hx_bdΔ, hxD⟩
    exact hx_not_bd (hD_bd v hv)
  have hdis_Δ : Disjoint (D \ frontier D) Δ := by
    refine (GM14.subset_or_disjoint_of_frontier hΔ.isClosed
      (GM14.IsClosedDisc.isPreconnected_diff_frontier hS hD) hdis_fr).resolve_left ?_
    intro hsub
    exact hnot_sub ((GM14.IsClosedDisc.subset_closure_diff_frontier hS hD).trans
      (hΔ.isClosed.closure_subset_iff.mpr hsub))
  have hD_compl : D ⊆ closure Δᶜ :=
    (GM14.IsClosedDisc.subset_closure_diff_frontier hS hD).trans
      (closure_mono (Set.disjoint_left.mp hdis_Δ))
  have hsub_bd : D ∩ Δ ⊆ subBd Δ := by
    rintro x ⟨hxD, hxΔ⟩
    rw [← hfr_Δ, frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hxΔ, hD_compl hxD⟩
  refine ⟨hsub_bd, fun x hx => hNorm A hA ⟨hsub_bd hx, hx.1⟩⟩

/-- For any component `C` of `deleteVertices G V(H_sub)`, the subgraph `B` formed by `C` and its
attachment edges to `V(H_sub)` is a bridge (`IsBridge G H_sub B`). -/
private theorem isBridge_of_component {α : Type u} {β : Type v}
    {G H_sub C : Graph α β} (hH : H_sub ≤ G)
    (hC : C ∈ graphComponents (deleteVertices G V(H_sub))) :
    let V_B := V(C) ∪ {v ∈ V(H_sub) | ∃ e ∈ E(G), ∃ u ∈ V(C), G.IsLink e u v}
    let E_B := E(C) ∪ {e ∈ E(G) | ∃ u ∈ V(C), ∃ v ∈ V(H_sub), G.IsLink e u v}
    let B := (G.induce V_B).restrict E_B
    IsBridge G H_sub B ∧ V(B) = V_B ∧ E(B) = E_B := by
  intro V_B E_B B
  have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
  have hdel_G : deleteVertices G V(H_sub) ≤ G := deleteVertices_le G V(H_sub)
  have hC_G : C ≤ G := hC_del.trans hdel_G
  have hVB_sub : V_B ⊆ V(G) := by
    rintro v (hvC | ⟨hvH, _⟩)
    · exact hC_G.vertexSet_mono hvC
    · exact hH.vertexSet_mono hvH
  have hB_le : B ≤ G := restrict_le.trans (G.induce_le hVB_sub)
  have hVB_eq : V(B) = V_B := by
    simp [B]
  have hEB_eq : E(B) = E_B := by
    ext e
    simp only [B, edgeSet_restrict, mem_inter_iff, Graph.edgeSet_induce]
    refine ⟨fun h => h.2, fun he => ⟨?_, he⟩⟩
    rcases he with heC | ⟨heG, u, huC, v, hvH, hlink⟩
    · obtain ⟨x, y, hxy⟩ := C.exists_isLink_of_mem_edgeSet heC
      exact ⟨x, y, hxy.mono hC_G, Or.inl hxy.left_mem, Or.inl hxy.right_mem⟩
    · exact ⟨u, v, hlink, Or.inl huC, Or.inr ⟨hvH, e, heG, u, huC, hlink⟩⟩
  refine ⟨⟨hH, hB_le, Or.inr ⟨C, hC, hVB_eq, hEB_eq⟩⟩, hVB_eq, hEB_eq⟩

/-- Every vertex of `G` outside `V(H_sub)` belongs to a bridge of `H_sub` in `G`. -/
theorem exists_bridge_of_mem_vertexSet {α : Type u} {β : Type v}
    {G H_sub : Graph α β} (hH : H_sub ≤ G) {v : α} (hvG : v ∈ V(G)) (hvH : v ∉ V(H_sub)) :
    ∃ B : Graph α β, IsBridge G H_sub B ∧ v ∈ V(B) := by
  have hv_del : v ∈ V(deleteVertices G V(H_sub)) := ⟨hvG, hvH⟩
  obtain ⟨C, hC, hvC⟩ := exists_graphComponent_of_mem hv_del
  obtain ⟨hB, hVB, _⟩ := isBridge_of_component hH hC
  exact ⟨_, hB, hVB ▸ Or.inl hvC⟩

/-- Every edge of `G` outside `E(H_sub)` belongs to a bridge of `H_sub` in `G`. -/
theorem exists_bridge_of_mem_edgeSet {α : Type u} {β : Type v}
    {G H_sub : Graph α β} (hH : H_sub ≤ G) {e : β} (heG : e ∈ E(G)) (heH : e ∉ E(H_sub)) :
    ∃ B : Graph α β, IsBridge G H_sub B ∧ e ∈ E(B) := by
  obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
  by_cases huH : u ∈ V(H_sub)
  · by_cases hvH : v ∈ V(H_sub)
    · let B := (G.induce {u, v}).restrict {e}
      have hsub : ({u, v} : Set α) ⊆ V(G) := by
        rintro x (rfl | rfl)
        · exact hlink.left_mem
        · exact hlink.right_mem
      have hB_le : B ≤ G := restrict_le.trans (G.induce_le hsub)
      have hVB : V(B) = {u, v} := by simp [B]
      have hEB : E(B) = {e} := by
        ext e'
        simp only [B, edgeSet_restrict, mem_inter_iff, Graph.edgeSet_induce, mem_singleton_iff]
        refine ⟨fun h => h.2, ?_⟩
        rintro rfl
        exact ⟨⟨u, v, hlink, Or.inl rfl, Or.inr rfl⟩, rfl⟩
      exact ⟨B, ⟨hH, hB_le, Or.inl ⟨e, ⟨heG, heH⟩, u, huH, v, hvH, hlink, hVB, hEB⟩⟩,
        hEB ▸ mem_singleton e⟩
    · have hv_del : v ∈ V(deleteVertices G V(H_sub)) := ⟨hlink.right_mem, hvH⟩
      obtain ⟨C, hC, hvC⟩ := exists_graphComponent_of_mem hv_del
      obtain ⟨hB, _, hEB⟩ := isBridge_of_component hH hC
      refine ⟨_, hB, hEB.symm ▸ Or.inr ⟨heG, v, hvC, u, huH, hlink.symm⟩⟩
  · have hu_del : u ∈ V(deleteVertices G V(H_sub)) := ⟨hlink.left_mem, huH⟩
    obtain ⟨C, hC, huC⟩ := exists_graphComponent_of_mem hu_del
    obtain ⟨hB, _, hEB⟩ := isBridge_of_component hH hC
    by_cases hvH : v ∈ V(H_sub)
    · exact ⟨_, hB, hEB.symm ▸ Or.inr ⟨heG, u, huC, v, hvH, hlink⟩⟩
    · have hlink_del : (deleteVertices G V(H_sub)).IsLink e u v :=
        (deleteVertices_isLink G V(H_sub)).mpr ⟨hlink, huH, hvH⟩
      have hvC : v ∈ V(C) := (mem_graphComponent_iff_of_isLink hC hlink_del).mp huC
      have heC : e ∈ E(C) :=
        (isClosedSubgraph_of_isGraphComponent hC).closed ⟨v, hlink_del⟩ huC
      exact ⟨_, hB, hEB.symm ▸ Or.inl heC⟩

/-- Every bridge `B` of `H_sub` in `G` is edge-disjoint from `H_sub`. -/
theorem isBridge_disjoint_edgeSet {α : Type u} {β : Type v}
    {G H_sub B : Graph α β} (hB : IsBridge G H_sub B) :
    Disjoint E(B) E(H_sub) := by
  refine Set.disjoint_left.mpr fun e heB heH => ?_
  obtain ⟨x, y, hxy_H⟩ := H_sub.exists_isLink_of_mem_edgeSet heH
  have hxy_G : G.IsLink e x y := hxy_H.mono hB.1
  rcases hB.2.2 with ⟨e₀, he₀, u, _, v, _, _, _, hEB⟩ | ⟨C, hC, _, hEB⟩
  · rw [hEB, mem_singleton_iff] at heB
    subst heB
    exact he₀.2 heH
  · have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
    rw [hEB] at heB
    rcases heB with heC | ⟨_, u, huC, v, _, huv⟩
    · obtain ⟨u, v, huv_C⟩ := C.exists_isLink_of_mem_edgeSet heC
      have huv_G : G.IsLink e u v := huv_C.mono (hC_del.trans (deleteVertices_le G V(H_sub)))
      have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huv_C.left_mem).2
      rcases huv_G.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu_not_H hxy_H.left_mem
      · exact hu_not_H hxy_H.right_mem
    · have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huC).2
      rcases huv.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu_not_H hxy_H.left_mem
      · exact hu_not_H hxy_H.right_mem

/-- Two bridges `B₁, B₂` of `H_sub` in `G` that share a vertex outside `V(H_sub)` or share an edge
have the same vertex set `V(B₁) = V(B₂)`. -/
private theorem isBridge_vertexSet_eq_of_inter {α : Type u} {β : Type v}
    {G H_sub B₁ B₂ : Graph α β} (hB₁ : IsBridge G H_sub B₁) (hB₂ : IsBridge G H_sub B₂) :
    (∀ v ∈ V(B₁) ∩ V(B₂), v ∉ V(H_sub) → V(B₁) = V(B₂)) ∧
    (∀ e ∈ E(B₁) ∩ E(B₂), V(B₁) = V(B₂)) := by
  have hcomp_of_vertex : ∀ {B : Graph α β} {v : α},
      IsBridge G H_sub B → v ∈ V(B) → v ∉ V(H_sub) →
      ∃ C ∈ graphComponents (deleteVertices G V(H_sub)),
        v ∈ V(C) ∧
        V(B) = V(C) ∪ {w ∈ V(H_sub) | ∃ e ∈ E(G), ∃ x ∈ V(C), G.IsLink e x w} := by
    intro B v hB hvB hv_not_H
    rcases hB.2.2 with ⟨e, _, w₁, hw₁, w₂, hw₂, _, hVB, _⟩ | ⟨C, hC, hVB, _⟩
    · rw [hVB] at hvB
      rcases hvB with rfl | rfl
      · exact (hv_not_H hw₁).elim
      · exact (hv_not_H hw₂).elim
    · rw [hVB] at hvB
      rcases hvB with hvC | ⟨hvH, _⟩
      · exact ⟨C, hC, hvC, hVB⟩
      · exact (hv_not_H hvH).elim
  have hV_eq_of_vertex : ∀ v ∈ V(B₁) ∩ V(B₂), v ∉ V(H_sub) → V(B₁) = V(B₂) := by
    rintro v ⟨hv₁, hv₂⟩ hv_not_H
    obtain ⟨C₁, hC₁, hvC₁, hVB₁⟩ := hcomp_of_vertex hB₁ hv₁ hv_not_H
    obtain ⟨C₂, hC₂, hvC₂, hVB₂⟩ := hcomp_of_vertex hB₂ hv₂ hv_not_H
    have hC_eq : C₁ = C₂ := isGraphComponent_eq_of_mem_inter hC₁ hC₂ ⟨v, hvC₁, hvC₂⟩
    rw [hVB₁, hVB₂, hC_eq]
  refine ⟨hV_eq_of_vertex, ?_⟩
  rintro e ⟨he₁, he₂⟩
  obtain ⟨x, y, hxy₁⟩ := B₁.exists_isLink_of_mem_edgeSet he₁
  have hxy_G : G.IsLink e x y := hxy₁.mono hB₁.2.1
  have hxy₂ : B₂.IsLink e x y := (hB₂.2.1.isLink_iff he₂).mpr hxy_G
  by_cases hxH : x ∈ V(H_sub)
  · by_cases hyH : y ∈ V(H_sub)
    · have h_ends : ∀ {B : Graph α β}, IsBridge G H_sub B → e ∈ E(B) → V(B) = {x, y} := by
        intro B hB heB
        rcases hB.2.2 with ⟨e₀, _, u, _, v, _, huv, hVB, hEB⟩ | ⟨C, hC, _, hEB⟩
        · rw [hEB, mem_singleton_iff] at heB
          subst heB
          rw [hVB]
          rcases huv.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Set.pair_comm u v
        · have hC_del : C ≤ deleteVertices G V(H_sub) := hC.1
          rw [hEB] at heB
          rcases heB with heC | ⟨_, u, huC, v, _, huv⟩
          · obtain ⟨u, v, huv_C⟩ := C.exists_isLink_of_mem_edgeSet heC
            have huv_G : G.IsLink e u v := huv_C.mono (hC_del.trans (deleteVertices_le G V(H_sub)))
            have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huv_C.left_mem).2
            rcases huv_G.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hu_not_H hxH).elim
            · exact (hu_not_H hyH).elim
          · have hu_not_H : u ∉ V(H_sub) := (hC_del.vertexSet_mono huC).2
            rcases huv.eq_and_eq_or_eq_and_eq hxy_G with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hu_not_H hxH).elim
            · exact (hu_not_H hyH).elim
      rw [h_ends hB₁ he₁, h_ends hB₂ he₂]
    · exact hV_eq_of_vertex y ⟨hxy₁.right_mem, hxy₂.right_mem⟩ hyH
  · exact hV_eq_of_vertex x ⟨hxy₁.left_mem, hxy₂.left_mem⟩ hxH

/-- Claim (1) in the proof of Graph Minors XV, (7.7) (pages 139–140):
"For* $1 \le i \le k$, *if* $(A, \Omega) \in \mathcal{S}'$ *then* $E(G_i^* \cap A) =
\emptyset$ *and* $V(G_i^* \cap A) \subseteq \bar{\Omega}_i^*$." -/
theorem theorem_7_7_claim_1
    {S : Type w} [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S) {α : Type u} {β : Type v}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ θ' π beta μ k : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {r : Fin k → Set S}
    {η₀ : SpanEmbedding H (section7G0 G H η d θ' μ r)}
    {S₀ : Set (Society α β)} {α₀_disc : Society α β → Set S} {α₀_pt : α → S}
    {i : Fin k}
    (D_i : Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt i)
    (hη₀_v : ∀ v ∈ H.V, η₀.vMap v = η.vMap v)
    (hThree : IsThreeSegregation (section7G0 G H η d θ' μ r) S₀)
    (hArr₀ : IsSurfaceArrangement S₀ α₀_disc α₀_pt)
    (hCompat₀ : IsCompatibleWith (section7G0 G H η d θ' μ r) H η₀ S₀ α₀_disc α₀_pt)
    {A : Society α β} (hA : A ∈ S₀) (hA_not : ¬ α₀_disc A ⊆ D_i.Δ) :
    Disjoint E(D_i.soc_star.G) E(A.G) ∧
    V(D_i.soc_star.G) ∩ V(A.G) ⊆ D_i.soc_star.Ω.bar := by
  let G₀ := section7G0 G H η d θ' μ r
  let J_i := eyeBridgeUnion G H η d θ' μ (r i)
  let P_i := arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt D_i.Δ
  have hA_le : A.G ≤ G₀ := hThree.1.le A hA
  have hJ_le : J_i ≤ G := subgraphSUnion_le (fun _ hB => hB.1.2.1)
  have hJ₀_le : remainingBridgeUnion G H η d θ' μ r ≤ G :=
    subgraphSUnion_le (fun _ hB => hB.1.2.1)
  have hPair_le : ∀ Q ∈ ({η.imageGraph, remainingBridgeUnion G H η d θ' μ r} : Set (Graph α β)),
      Q ≤ G := by
    rintro Q (rfl | rfl)
    · exact η.imageGraph_le
    · exact hJ₀_le
  have hG₀_le : G₀ ≤ G := subgraphSUnion_le hPair_le
  have hP_le : P_i ≤ G₀ := restrict_le.trans (G₀.induce_le inter_subset_right)
  have hseg_in_bar : ∀ {v' : α}, v' ∈ V(A.G) → v' ∈ segregationVertices S₀ → v' ∈ A.Ω.bar := by
    intro v' hv'A hv'seg
    obtain ⟨A', hA', hv'A'_bar⟩ := mem_iUnion₂.mp hv'seg
    by_cases hAA' : A = A'
    · subst hAA'; exact hv'A'_bar
    · exact (hThree.1.vertex_inter_subset A hA A' hA' hAA' ⟨hv'A, A'.bar_subset hv'A'_bar⟩).1
  obtain ⟨hinter_subBd, _⟩ :=
    inter_disc_subset_subBd_of_not_subset hS hArr₀ D_i.isClosedDisc_Δ D_i.isNormal_bd hA hA_not
  refine ⟨?_, ?_⟩
  · rw [D_i.soc_star_G, edgeSet_subgraphUnion hJ_le (hP_le.trans hG₀_le)]
    refine Set.disjoint_left.mpr ?_
    rintro e (heJ | heP) heA
    · have he_G₀ : e ∈ E(G₀) := hA_le.edgeSet_mono heA
      change e ∈ E(subgraphSUnion G {η.imageGraph, remainingBridgeUnion G H η d θ' μ r}) at he_G₀
      rw [edgeSet_subgraphSUnion hPair_le] at he_G₀
      change e ∈ E(eyeBridgeUnion G H η d θ' μ (r i)) at heJ
      rw [eyeBridgeUnion, edgeSet_subgraphSUnion (fun _
        (hB : _ ∈ {B : Graph α β | IsBridge G η.imageGraph B ∧
          (V(B) ∩ (η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r i)))).Nonempty}) =>
        hB.1.2.1)] at heJ
      obtain ⟨B₁, ⟨hB₁, z₁, hz₁B₁, u₁, ⟨hu₁H, hu₁Z₁⟩, rfl⟩, heB₁⟩ := mem_iUnion₂.mp heJ
      obtain ⟨Q, hQ, heQ⟩ := mem_iUnion₂.mp he_G₀
      rcases hQ with rfl | rfl
      · exact Set.disjoint_left.mp (isBridge_disjoint_edgeSet hB₁) heB₁ heQ
      · rw [remainingBridgeUnion, edgeSet_subgraphSUnion (fun _
          (hB : _ ∈ {B : Graph α β | IsBridge G η.imageGraph B ∧
            Disjoint V(B) (⋃ i : Fin k,
              η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r i)))}) => hB.1.2.1)] at heQ
        obtain ⟨B₀, ⟨hB₀, hB₀_disj⟩, heB₀⟩ := mem_iUnion₂.mp heQ
        have hVB_eq : V(B₁) = V(B₀) :=
          (isBridge_vertexSet_eq_of_inter hB₁ hB₀).2 e ⟨heB₁, heB₀⟩
        exact Set.disjoint_left.mp hB₀_disj (hVB_eq ▸ hz₁B₁)
          (mem_iUnion.mpr ⟨i, u₁, ⟨hu₁H, hu₁Z₁⟩, rfl⟩)
    · change e ∈ E(arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt D_i.Δ) at heP
      rw [arrangementPullbackGraph, edgeSet_restrict] at heP
      obtain ⟨A', ⟨hA'_S₀, hA'_sub⟩, heA'⟩ := mem_iUnion₂.mp heP.2
      have hAA'_ne : A ≠ A' := fun hEq => hA_not (hEq ▸ hA'_sub)
      exact Set.disjoint_left.mp (hThree.1.edge_disjoint A hA A' hA'_S₀ hAA'_ne) heA heA'
  · rintro x ⟨hx_star, hxA⟩
    rw [D_i.soc_star_G, vertexSet_subgraphUnion] at hx_star
    have hx_seg_and_Δ : x ∈ segregationVertices S₀ ∧ α₀_pt x ∈ D_i.Δ := by
      rcases hx_star with hxJ | hxP
      · have hx_G₀ : x ∈ V(G₀) := hA_le.vertexSet_mono hxA
        have hx_im : x ∈ V(η.imageGraph) := by
          by_contra hx_not_im
          change x ∈ V(subgraphSUnion G {η.imageGraph, remainingBridgeUnion G H η d θ' μ r})
              at hx_G₀
          rw [vertexSet_subgraphSUnion] at hx_G₀
          obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp hx_G₀
          have hxJ₀ : x ∈ V(remainingBridgeUnion G H η d θ' μ r) := by
            rcases hQ with rfl | rfl
            · exact (hx_not_im hxQ).elim
            · exact hxQ
          change x ∈ V(eyeBridgeUnion G H η d θ' μ (r i)) at hxJ
          rw [eyeBridgeUnion, vertexSet_subgraphSUnion] at hxJ
          rw [remainingBridgeUnion, vertexSet_subgraphSUnion] at hxJ₀
          obtain ⟨B₁, ⟨hB₁, z₁, hz₁B₁, u₁, ⟨hu₁H, hu₁Z₁⟩, rfl⟩, hxB₁⟩ := mem_iUnion₂.mp hxJ
          obtain ⟨B₀, ⟨hB₀, hB₀_disj⟩, hxB₀⟩ := mem_iUnion₂.mp hxJ₀
          have hVB_eq : V(B₁) = V(B₀) :=
            (isBridge_vertexSet_eq_of_inter hB₁ hB₀).1 x ⟨hxB₁, hxB₀⟩ hx_not_im
          exact Set.disjoint_left.mp hB₀_disj (hVB_eq ▸ hz₁B₁)
            (mem_iUnion.mpr ⟨i, u₁, ⟨hu₁H, hu₁Z₁⟩, rfl⟩)
        obtain ⟨u, huH, rfl⟩ := η.bijOn_v.surjOn hx_im
        have hu_Δ : u ∈ D_i.Δ := D_i.bridge_V_subset_Δ u huH hxJ
        have hu_A : u ∈ α₀_disc A := by
          rw [hCompat₀.inter_V_iff A hA u huH, hη₀_v u huH]
          exact hxA
        obtain ⟨w, hw_bar, hwu⟩ :=
          (inter_disc_subset_subBd_of_not_subset hS hArr₀ D_i.isClosedDisc_Δ
            D_i.isNormal_bd hA hA_not).2 ⟨hu_A, hu_Δ⟩
        have hu_bdA : u ∈ subBd (α₀_disc A) := hwu ▸ (hArr₀.isClosedDisc A hA).2 w hw_bar
        have hu_mem : u ∈ {v ∈ H.V | η₀.vMap v ∈ A.Ω.bar} := by
          rw [← hCompat₀.bd_inter_eq A hA]
          exact ⟨H.V_subset_U huH, hu_bdA⟩
        have hx_bar : η.vMap u ∈ A.Ω.bar := hη₀_v u huH ▸ hu_mem.2
        have hx_seg : η.vMap u ∈ segregationVertices S₀ := mem_biUnion hA hx_bar
        have hpt_eq : α₀_pt (η.vMap u) = u := by
          rw [← hη₀_v u huH]
          exact hCompat₀.pt_eq u huH (hη₀_v u huH ▸ hx_seg)
        exact ⟨hx_seg, hpt_eq.symm ▸ hu_Δ⟩
      · change x ∈ V(arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt D_i.Δ) at hxP
        rw [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce] at hxP
        rcases hxP.1 with hx_union | hx_seg_Δ
        · obtain ⟨A', ⟨hA'_S₀, hA'_sub⟩, hxA'⟩ := mem_iUnion₂.mp hx_union
          have hAA'_ne : A ≠ A' := fun hEq => hA_not (hEq ▸ hA'_sub)
          have hx_bars := hThree.1.vertex_inter_subset A hA A' hA'_S₀ hAA'_ne ⟨hxA, hxA'⟩
          have hx_bdA' : α₀_pt x ∈ subBd (α₀_disc A') :=
              (hArr₀.isClosedDisc A' hA'_S₀).2 x hx_bars.2
          have hx_discA' : α₀_pt x ∈ α₀_disc A' :=
            (hArr₀.isClosedDisc A' hA'_S₀).1.isClosed.closure_subset_iff.mpr Subset.rfl hx_bdA'.1
          exact ⟨mem_biUnion hA hx_bars.1, hA'_sub hx_discA'⟩
        · exact hx_seg_Δ
    have hx_bar : x ∈ A.Ω.bar := hseg_in_bar hxA hx_seg_and_Δ.1
    have hx_bdA : α₀_pt x ∈ subBd (α₀_disc A) := (hArr₀.isClosedDisc A hA).2 x hx_bar
    have hx_discA : α₀_pt x ∈ α₀_disc A :=
      (hArr₀.isClosedDisc A hA).1.isClosed.closure_subset_iff.mpr Subset.rfl hx_bdA.1
    have hx_bdΔ : α₀_pt x ∈ subBd D_i.Δ := hinter_subBd ⟨hx_discA, hx_seg_and_Δ.2⟩
    rw [D_i.soc_star_Ω.1]
    exact ⟨hx_seg_and_Δ.1, hx_bdΔ⟩

/-- If each `F i` (`i : Fin k`) has `ncard ≤ 1`, then `(⋃ i : Fin k, F i).ncard ≤ k`. -/
theorem ncard_iUnion_le_of_ncard_le_one {γ : Type*} :
    ∀ (k : ℕ) (F : Fin k → Set γ), (∀ i, (F i).ncard ≤ 1) → (⋃ i : Fin k, F i).ncard ≤ k
  | 0, F, _ => by simp
  | k + 1, F, hle => by
    have hunion : (⋃ i : Fin (k + 1), F i) = F 0 ∪ ⋃ i : Fin k, F i.succ := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hx⟩
        exact Fin.cases (fun h0 => Or.inl h0) (fun j hj => Or.inr ⟨j, hj⟩) i hx
      · rintro (hx | ⟨j, hx⟩)
        · exact ⟨0, hx⟩
        · exact ⟨j.succ, hx⟩
    rw [hunion]
    have h1 : (F 0 ∪ ⋃ i : Fin k, F i.succ).ncard ≤ (F 0).ncard + (⋃ i : Fin k, F i.succ).ncard :=
      ncard_union_le _ _
    have h2 : (F 0).ncard ≤ 1 := hle 0
    have h3 : (⋃ i : Fin k, F i.succ).ncard ≤ k :=
      ncard_iUnion_le_of_ncard_le_one k (fun i => F i.succ) (fun i => hle i.succ)
    omega

/-- Pullback of a hypergraph separation `(A, B)` of `G` along `η : SpanEmbedding H G`. -/
theorem exists_restrictedSeparation_of_isSeparation
    {S : Type w} [TopologicalSpace S] {α : Type u} {β : Type v}
    {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite)
    (H : Drawing S) (η : SpanEmbedding H G) {A B : Hypergraph α β}
    (hsep : (Hypergraph.ofGraph G hV hE).IsSeparation A B) :
    ∃ A_H B_H : Hypergraph S (Set S),
      IsRestrictedSeparation H G η A B A_H B_H ∧
      A_H.vertexSet = {v ∈ H.V | η.vMap v ∈ A.vertexSet} ∧
      A_H.edgeSet = {e ∈ H.E | η.eMap e ∈ A.edgeSet} ∧
      B_H.vertexSet = {v ∈ H.V | η.vMap v ∈ B.vertexSet} ∧
      B_H.edgeSet = {e ∈ H.E | η.eMap e ∈ B.edgeSet} ∧
      separationOrder A_H B_H ≤ separationOrder A B := by
  let mkSub (X : Hypergraph α β) (hX : X ≤ Hypergraph.ofGraph G hV hE) : Hypergraph S (Set S) :=
    { vertexSet := {v ∈ H.V | η.vMap v ∈ X.vertexSet}
      edgeSet := {e ∈ H.E | η.eMap e ∈ X.edgeSet}
      incSet := Hypergraph.incOf fun e v => H.toHypergraph.Inc e v ∧ e ∈ H.E ∧ η.eMap e ∈ X.edgeSet
      vertex_mem_of_inc := fun e v h => by
        refine ⟨h.1.2.1, ?_⟩
        obtain ⟨w, hlink_im⟩ := (η.inc_iff e h.2.1 v h.1.2.1).mpr h.1.2.2
        have hlink_G : G.IsLink (η.eMap e) (η.vMap v) w :=
          (η.imageGraph_le.isLink_iff (η.bijOn_e.mapsTo h.2.1)).mp hlink_im
        have hinc_G : (Hypergraph.ofGraph G hV hE).Inc (η.eMap e) (η.vMap v) := ⟨w, hlink_G⟩
        have hv_ends : η.vMap v ∈ X.ends (η.eMap e) := by
          rw [← hX.ends_eq (η.eMap e) h.2.2]
          exact hinc_G
        exact X.vertex_mem_of_inc hv_ends
      edge_mem_of_inc := fun _ _ h => h.2
      vertexSet_finite := H.finite_V.subset fun _ h => h.1
      edgeSet_finite := H.finite_edges.subset fun _ h => h.1 }
  have hmk_le : ∀ (X : Hypergraph α β) (hX : X ≤ Hypergraph.ofGraph G hV hE),
      mkSub X hX ≤ H.toHypergraph := by
    intro X hX
    refine ⟨fun _ h => h.1, fun _ h => h.1, fun e he => ?_⟩
    ext v
    change H.toHypergraph.Inc e v ↔ H.toHypergraph.Inc e v ∧ e ∈ H.E ∧ η.eMap e ∈ X.edgeSet
    exact ⟨fun h => ⟨h, he.1, he.2⟩, fun h => h.1⟩
  let A_H := mkSub A hsep.left_le
  let B_H := mkSub B hsep.right_le
  have hAl : A_H ≤ H.toHypergraph := hmk_le A hsep.left_le
  have hBl : B_H ≤ H.toHypergraph := hmk_le B hsep.right_le
  have hRestr : IsRestrictedSeparation H G η A B A_H B_H := by
    refine ⟨(isSeparation_iff_of_le hAl hBl).mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · ext v
      change (v ∈ H.V ∧ η.vMap v ∈ A.vertexSet ∨ v ∈ H.V ∧ η.vMap v ∈ B.vertexSet) ↔ v ∈ H.V
      refine ⟨by rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv, fun hv => ?_⟩
      have hvG : η.vMap v ∈ A.vertexSet ∪ B.vertexSet := by
        rw [hsep.vertexSet_union]
        exact η.imageGraph_le.vertexSet_mono (η.bijOn_v.mapsTo hv)
      rcases hvG with hvA | hvB
      · exact Or.inl ⟨hv, hvA⟩
      · exact Or.inr ⟨hv, hvB⟩
    · ext e
      change (e ∈ H.E ∧ η.eMap e ∈ A.edgeSet ∨ e ∈ H.E ∧ η.eMap e ∈ B.edgeSet) ↔ e ∈ H.E
      refine ⟨by rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he, fun he => ?_⟩
      have heG : η.eMap e ∈ A.edgeSet ∪ B.edgeSet := by
        rw [hsep.edgeSet_union]
        exact η.imageGraph_le.edgeSet_mono (η.bijOn_e.mapsTo he)
      rcases heG with heA | heB
      · exact Or.inl ⟨he, heA⟩
      · exact Or.inr ⟨he, heB⟩
    · ext e
      change ((e ∈ H.E ∧ η.eMap e ∈ A.edgeSet) ∧ (e ∈ H.E ∧ η.eMap e ∈ B.edgeSet)) ↔
        e ∈ (∅ : Set (Set S))
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, heA⟩, ⟨_, heB⟩⟩
      exact hsep.notMem_edgeSet_right heA heB
    · ext x
      refine ⟨by rintro ⟨v, ⟨hvH, hvA⟩, rfl⟩; exact ⟨hvA, η.bijOn_v.mapsTo hvH⟩, ?_⟩
      rintro ⟨hxA, hxIm⟩
      obtain ⟨v, hvH, rfl⟩ := η.bijOn_v.surjOn hxIm
      exact ⟨v, ⟨hvH, hxA⟩, rfl⟩
    · ext f
      refine ⟨by rintro ⟨e, ⟨heH, heA⟩, rfl⟩; exact ⟨heA, η.bijOn_e.mapsTo heH⟩, ?_⟩
      rintro ⟨hfA, hfIm⟩
      obtain ⟨e, heH, rfl⟩ := η.bijOn_e.surjOn hfIm
      exact ⟨e, ⟨heH, hfA⟩, rfl⟩
    · ext x
      refine ⟨by rintro ⟨v, ⟨hvH, hvB⟩, rfl⟩; exact ⟨hvB, η.bijOn_v.mapsTo hvH⟩, ?_⟩
      rintro ⟨hxB, hxIm⟩
      obtain ⟨v, hvH, rfl⟩ := η.bijOn_v.surjOn hxIm
      exact ⟨v, ⟨hvH, hxB⟩, rfl⟩
    · ext f
      refine ⟨by rintro ⟨e, ⟨heH, heB⟩, rfl⟩; exact ⟨heB, η.bijOn_e.mapsTo heH⟩, ?_⟩
      rintro ⟨hfB, hfIm⟩
      obtain ⟨e, heH, rfl⟩ := η.bijOn_e.surjOn hfIm
      exact ⟨e, ⟨heH, hfB⟩, rfl⟩
  have hord : separationOrder A_H B_H ≤ separationOrder A B := by
    have hsub_img : η.vMap '' (A_H ∩ B_H).vertexSet ⊆ (A ∩ B).vertexSet := by
      rintro x ⟨v, ⟨hvA, hvB⟩, rfl⟩
      exact ⟨hvA.2, hvB.2⟩
    have hinj : InjOn η.vMap (A_H ∩ B_H).vertexSet :=
      η.bijOn_v.injOn.mono fun v ⟨hvA, _⟩ => hvA.1
    calc separationOrder A_H B_H
      _ = (η.vMap '' (A_H ∩ B_H).vertexSet).ncard := hinj.ncard_image.symm
      _ ≤ separationOrder A B := Set.ncard_le_ncard hsub_img (A ∩ B).vertexSet_finite
  exact ⟨A_H, B_H, hRestr, rfl, rfl, rfl, rfl, hord⟩

end PaperLib.GraphMinor.GM15
end
