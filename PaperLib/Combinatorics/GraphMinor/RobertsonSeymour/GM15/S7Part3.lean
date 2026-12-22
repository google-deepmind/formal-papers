/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S7Part2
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
Part 3 of the 4 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S7`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S7Part2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w
variable {α : Type u} {β : Type v}

/-- For any member `A ∈ S_seg` of a graph segregation `S_seg` of `G₀`, there is a complementary
subgraph `B ≤ G₀` such that `(A.G, B)` is a separation of `G₀` with `V(A.G) ∩ V(B) = A.Ω.bar`. -/
private theorem exists_graphSeparation_of_mem_segregation {α : Type u} {β : Type v}
    {G₀ : Graph α β} {S_seg : Set (Society α β)} (hSeg : IsGraphSegregation G₀ S_seg)
    {A : Society α β} (hA : A ∈ S_seg) :
    ∃ B : Graph α β, IsGraphSeparation G₀ A.G B ∧ V(A.G) ∩ V(B) = A.Ω.bar := by
  have hA_le : A.G ≤ G₀ := hSeg.le A hA
  let V_B := (V(G₀) \ V(A.G)) ∪ A.Ω.bar
  let E_B := E(G₀) \ E(A.G)
  let B := (G₀.induce V_B).restrict E_B
  have hVB_sub : V_B ⊆ V(G₀) := by
    rintro v (⟨hvG₀, _⟩ | hv_bar)
    · exact hvG₀
    · exact hA_le.vertexSet_mono (A.bar_subset hv_bar)
  have hB_le : B ≤ G₀ := restrict_le.trans (G₀.induce_le hVB_sub)
  have hVB_eq : V(B) = V_B := by simp [B]
  have hEB_eq : E(B) = E_B := by
    ext e
    simp only [B, edgeSet_restrict, mem_inter_iff, Graph.edgeSet_induce]
    refine ⟨fun h => h.2, fun ⟨heG₀, he_not_A⟩ => ⟨?_, ⟨heG₀, he_not_A⟩⟩⟩
    have he_union : e ∈ E(subgraphSUnion G₀ ((fun S' : Society α β => S'.G) '' S_seg)) := by
      rw [hSeg.union_eq]
      exact heG₀
    rw [edgeSet_subgraphSUnion (by rintro _ ⟨S', hS', rfl⟩; exact hSeg.le S' hS')] at he_union
    obtain ⟨_, ⟨A', hA', rfl⟩, heA'⟩ := mem_iUnion₂.mp he_union
    have hAA'_ne : A ≠ A' := fun hEq => he_not_A (hEq ▸ heA')
    obtain ⟨x, y, hxy_A'⟩ := A'.G.exists_isLink_of_mem_edgeSet heA'
    have hxy_G₀ : G₀.IsLink e x y := hxy_A'.mono (hSeg.le A' hA')
    have hmem_VB : ∀ z ∈ V(A'.G), z ∈ V_B := by
      intro z hzA'
      by_cases hzA : z ∈ V(A.G)
      · exact Or.inr (hSeg.vertex_inter_subset A hA A' hA' hAA'_ne ⟨hzA, hzA'⟩).1
      · exact Or.inl ⟨(hSeg.le A' hA').vertexSet_mono hzA', hzA⟩
    exact ⟨x, y, hxy_G₀, hmem_VB x hxy_A'.left_mem, hmem_VB y hxy_A'.right_mem⟩
  refine ⟨B, ⟨hA_le, hB_le, ?_, ?_, ?_⟩, ?_⟩
  · ext v
    rw [mem_union, hVB_eq]
    refine ⟨by
      rintro (hvA | hvB)
      · exact hA_le.vertexSet_mono hvA
      · exact hVB_sub hvB, fun hvG₀ => ?_⟩
    by_cases hvA : v ∈ V(A.G)
    · exact Or.inl hvA
    · exact Or.inr (Or.inl ⟨hvG₀, hvA⟩)
  · ext e
    rw [mem_union, hEB_eq]
    refine ⟨by
      rintro (heA | ⟨heG₀, _⟩)
      · exact hA_le.edgeSet_mono heA
      · exact heG₀, fun heG₀ => ?_⟩
    by_cases heA : e ∈ E(A.G)
    · exact Or.inl heA
    · exact Or.inr ⟨heG₀, heA⟩
  · rw [hEB_eq]
    exact disjoint_sdiff_self_right
  · ext v
    rw [mem_inter_iff, hVB_eq]
    constructor
    · rintro ⟨hvA, ⟨_, hv_not_A⟩ | hv_bar⟩
      · exact (hv_not_A hvA).elim
      · exact hv_bar
    · intro hv_bar
      exact ⟨A.bar_subset hv_bar, Or.inr hv_bar⟩


/-- Statement of Graph Minors XV, (7.7) (page 139):
"If there is no crooked transaction of cardinality* $\pi$ *in* $(G_i^*, \Omega_i^*)$ *for* $1
\le i \le k$, *then (S3) holds." -/
def GM15Theorem77Statement : Prop :=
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
    1 ≤ μ → 2 ≤ π → π ≠ 3 → beta = 2 * π + 8 →
    θ' + 13 * μ + 14 ≤ beta → 100 * beta ≤ θ →
    Injective r →
    (∀ i : Fin k, IsDrawingEye G H η θ T (r i)) →
    (∀ i j : Fin k, i ≠ j → d (r i) (r j) = θ) →
    (∀ v ∈ H.V, η₀.vMap v = η.vMap v) →
    (∀ e ∈ H.E, η₀.eMap e = η.eMap e) →
    IsThreeSegregation (section7G0 G H η d θ' μ r) S₀ →
    IsTangleLocal (section7G0 G H η d θ' μ r) H η₀ T S₀ →
    IsSurfaceArrangement S₀ α₀_disc α₀_pt →
    IsCompatibleWith (section7G0 G H η d θ' μ r) H η₀ S₀ α₀_disc α₀_pt →
    Pairwise (fun i j : Fin k => Disjoint (D i).Δ (D j).Δ) →
    (∀ i : Fin k, ∀ P_set : Set (Graph α β),
      (D i).soc_star.IsCrookedTransaction P_set → P_set.ncard ≠ π) →
    Section7S3 S G T_star (3 * π + 9) k

/-- **Graph Minors XV, (7.7)** (pages 139–142):
If there is no crooked transaction of cardinality `π` in `(G_i*, Ω_i*)` for `1 ≤ i ≤ k`, then
`(S3)` holds.
Proved from `(2.1)` (`theorem_2_1_proof`), `(6.1)` (`theorem_6_1_proof`), `(7.6)`
(`theorem_7_6_proof`), and Graph
Minors XIV, `(7.3)` (`gm14_theorem_7_3`). -/
theorem theorem_7_7_proof
     :
    GM15Theorem77Statement.{u, v, w} := by
  classical
  intro S _ _ α β G H η θ_star θ θ' lam π beta μ k T_star T d r η₀ S₀ α₀_disc α₀_pt D
    hFlat hMetric hμ1 hπ2 hπ3 hbeta_eq hbeta_ge hθ_ge hr_inj hr_eye hr_dist hη₀_v hη₀_e
    hThree hLocal hArr₀ hCompat₀ hDisj_Δ hno_crooked
  have hS : IsClosedSurface S :=
    ⟨hFlat.isSpan.isSurface.1, hFlat.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hFlat.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hFlat.isSpan.isConnected
  have hθ_bound : 2 * (θ' + 12 * μ + 14) + μ ≤ θ := by omega
  have hDisj_star : Pairwise (fun i j : Fin k => Disjoint V((D i).soc_star.G)
      V((D j).soc_star.G)) :=
    theorem_7_6_proof G H η θ_star θ θ' lam π beta μ k T_star T d r η₀ S₀ α₀_disc α₀_pt D
      hFlat hMetric hμ1 hθ_bound hr_inj hr_eye hr_dist hη₀_v hThree hArr₀ hCompat₀ hDisj_Δ
  let G₀ := section7G0 G H η d θ' μ r
  have hJ₀_le : remainingBridgeUnion G H η d θ' μ r ≤ G :=
    subgraphSUnion_le (fun _ hB => hB.1.2.1)
  have hPair_le : ∀ Q ∈ ({η.imageGraph, remainingBridgeUnion G H η d θ' μ r} : Set (Graph α β)),
      Q ≤ G := by
    rintro Q (rfl | rfl)
    · exact η.imageGraph_le
    · exact hJ₀_le
  have hG₀_le : G₀ ≤ G := subgraphSUnion_le hPair_le
  have hJi_le : ∀ i : Fin k, eyeBridgeUnion G H η d θ' μ (r i) ≤ G :=
    fun _ => subgraphSUnion_le (fun _ hB => hB.1.2.1)
  have hPi_le : ∀ i : Fin k, arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt (D i).Δ ≤ G :=
    fun _ => (restrict_le.trans (G₀.induce_le inter_subset_right)).trans hG₀_le
  have hstar_le : ∀ i : Fin k, (D i).soc_star.G ≤ G := by
    intro i
    rw [(D i).soc_star_G]
    exact subgraphUnion_le (hJi_le i) (hPi_le i)
  -- For each `i : Fin k`, apply (6.1) (`theorem_6_1_proof`) and transport to `(D i).Δ`.
  have hex_i : ∀ i : Fin k,
      ∃ (S_seg_i : Set (Society α β)) (α_disc_i : Society α β → Set S) (α_pt_i : α → S),
        IsSegregationOfType (D i).soc_star.G (3 * π + 9) 1 S_seg_i ∧
        (D i).soc_star.Ω.bar ⊆ segregationVertices S_seg_i ∧
        (∀ v ∈ (D i).soc_star.Ω.bar, α_pt_i v = α₀_pt v) ∧
        (∀ v ∈ segregationVertices S_seg_i, α_pt_i v ∈ (D i).Δ) ∧
        (∀ v ∈ segregationVertices S_seg_i, v ∉ (D i).soc_star.Ω.bar →
          α_pt_i v ∈ (D i).Δ \ subBd (D i).Δ) ∧
        InjOn α_pt_i (segregationVertices S_seg_i) ∧
        (∀ B ∈ S_seg_i, IsClosedDisc (α_disc_i B) ∧ α_disc_i B ⊆ (D i).Δ ∧
          ∀ x ∈ B.Ω.bar, α_pt_i x ∈ subBd (α_disc_i B)) ∧
        (∀ B ∈ S_seg_i, IsNaturalOrderFrom α_pt_i B.Ω (subBd (α_disc_i B))) ∧
        (∀ B ∈ S_seg_i, α_disc_i B ∩ subBd (D i).Δ ⊆ α_pt_i '' (B.Ω.bar ∩ (D i).soc_star.Ω.bar)) ∧
        (∀ B₁ ∈ S_seg_i, ∀ B₂ ∈ S_seg_i, B₁ ≠ B₂ →
          α_disc_i B₁ ∩ α_disc_i B₂ ⊆ α_pt_i '' (B₁.Ω.bar ∩ B₂.Ω.bar)) := by
    intro i
    obtain ⟨S_seg_i, m, A₀_i, A_i, Δ_E, α₀_E, α_disc_E, α_pt_E,
        hS_eq, hType_i, hBar_i, hDiscArr_i⟩ :=
      theorem_6_1_proof (D i).soc_star π hπ2 hπ3 (hno_crooked i)
    subst hS_eq
    have hinj_bar_i : InjOn α₀_pt (D i).soc_star.Ω.bar :=
      hArr₀.injOn_pts.mono (fun v hv => ((D i).soc_star_Ω.1 ▸ hv).1)
    obtain ⟨α_disc_S, α_pt_S, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      exists_surface_disc_arrangement_of_isDiscArrangement hS (D i).soc_star A₀_i A_i
        Δ_E α₀_E α_disc_E α_pt_E hBar_i hDiscArr_i (D i).Δ (D i).isClosedDisc_Δ
        α₀_pt hinj_bar_i (D i).soc_star_Ω.2
    exact ⟨insert A₀_i (range A_i), α_disc_S, α_pt_S, hType_i, hBar_i,
      h1, h2, h3, h4, h5, h6, h7, h8⟩
  choose S_seg α_disc_i α_pt_i hType_i hBar_i hpt_i_eq_0 hpt_i_mem_Δ hpt_i_mem_int
    hinj_i hdisc_i_closed hnat_i hinter_bd_i hinter_discs_i using hex_i
  have hseg_i_sub_V : ∀ i : Fin k, segregationVertices (S_seg i) ⊆ V((D i).soc_star.G) := by
    intro i v hv
    rcases mem_iUnion₂.mp hv with ⟨B, hB, hvB⟩
    exact ((hType_i i).isSegregation.le B hB).vertexSet_mono (B.bar_subset hvB)
  -- Define `S'`, `S_seg' i`, and `S_final`.
  let S' : Set (Society α β) := {A ∈ S₀ | ∀ i : Fin k, ¬ α₀_disc A ⊆ (D i).Δ}
  let S_seg' : Fin k → Set (Society α β) := fun i =>
    {B ∈ S_seg i | V(B.G).Nonempty ∧ B ∉ S'}
  let S_final : Set (Society α β) := S' ∪ ⋃ i : Fin k, S_seg' i
  have hDisj_S'_seg' : ∀ i : Fin k, Disjoint S' (S_seg' i) :=
    fun i => Set.disjoint_left.mpr fun _ hS' hseg' => hseg'.2.2 hS'
  have hDisj_seg' : Pairwise (fun i j : Fin k => Disjoint (S_seg' i) (S_seg' j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun B hBi hBj => ?_
    obtain ⟨v, hv⟩ := hBi.2.1
    exact Set.disjoint_left.mp (hDisj_star hij)
      (((hType_i i).isSegregation.le B hBi.1).vertexSet_mono hv)
      (((hType_i j).isSegregation.le B hBj.1).vertexSet_mono hv)
  -- Claim (2): `S_final` is a graph segregation of `G`.
  have hFin_final : S_final.Finite :=
    (hThree.1.finite.subset fun _ (h : _ ∈ S') => h.1).union
      (finite_iUnion fun i => (hType_i i).isSegregation.finite.subset fun _
          (h : _ ∈ S_seg' i) => h.1)
  have hLe_final : ∀ B ∈ S_final, B.G ≤ G := by
    rintro B (hB_S' | hB_i)
    · exact (hThree.1.le B hB_S'.1).trans hG₀_le
    · obtain ⟨i, hBi⟩ := mem_iUnion.mp hB_i
      exact ((hType_i i).isSegregation.le B hBi.1).trans (hstar_le i)
  have hCover_star_V : ∀ (i : Fin k) {v : α}, v ∈ V((D i).soc_star.G) →
      ∃ B ∈ S_final, v ∈ V(B.G) := by
    intro i v hv
    have hv_u : v ∈ V(subgraphSUnion (D i).soc_star.G ((fun B : Society α β => B.G) '' S_seg i)) :=
        by
      rw [(hType_i i).isSegregation.union_eq]; exact hv
    rw [vertexSet_subgraphSUnion] at hv_u
    obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := mem_iUnion₂.mp hv_u
    by_cases hB_S' : B ∈ S'
    · exact ⟨B, Or.inl hB_S', hvB⟩
    · exact ⟨B, Or.inr (mem_iUnion.mpr ⟨i, hB, ⟨v, hvB⟩, hB_S'⟩), hvB⟩
  have hCover_star_E : ∀ (i : Fin k) {e : β}, e ∈ E((D i).soc_star.G) →
      ∃ B ∈ S_final, e ∈ E(B.G) := by
    intro i e he
    have he_u : e ∈ E(subgraphSUnion (D i).soc_star.G ((fun B : Society α β => B.G) '' S_seg i)) :=
        by
      rw [(hType_i i).isSegregation.union_eq]; exact he
    rw [edgeSet_subgraphSUnion (by rintro _ ⟨B, hB, rfl⟩; exact
        (hType_i i).isSegregation.le B hB)] at he_u
    obtain ⟨_, ⟨B, hB, rfl⟩, heB⟩ := mem_iUnion₂.mp he_u
    obtain ⟨x, _, hxy⟩ := B.G.exists_isLink_of_mem_edgeSet heB
    by_cases hB_S' : B ∈ S'
    · exact ⟨B, Or.inl hB_S', heB⟩
    · exact ⟨B, Or.inr (mem_iUnion.mpr ⟨i, hB, ⟨x, hxy.left_mem⟩, hB_S'⟩), heB⟩
  have hClaim2 : IsGraphSegregation G S_final := by
    refine ⟨hFin_final, hLe_final, ?_, ?_, ?_⟩
    · have hU_le : subgraphSUnion G ((fun B : Society α β => B.G) '' S_final) ≤ G :=
        subgraphSUnion_le (by rintro _ ⟨B, hB, rfl⟩; exact hLe_final B hB)
      refine (Compatible.of_le_le hU_le le_rfl).ext ?_ ?_
      · ext v
        rw [vertexSet_subgraphSUnion]
        refine ⟨fun h => hU_le.vertexSet_mono (vertexSet_subgraphSUnion _ _ ▸ h), fun hvG => ?_⟩
        by_cases hex_i_v : ∃ i : Fin k, v ∈ V((D i).soc_star.G)
        · obtain ⟨i, hvi⟩ := hex_i_v
          obtain ⟨B, hB_fin, hvB⟩ := hCover_star_V i hvi
          exact mem_iUnion₂.mpr ⟨B.G, ⟨B, hB_fin, rfl⟩, hvB⟩
        · push Not at hex_i_v
          have hvG₀ : v ∈ V(G₀) := by
            by_cases hv_im : v ∈ V(η.imageGraph)
            · exact (le_subgraphSUnion hPair_le (Or.inl rfl)).vertexSet_mono hv_im
            · obtain ⟨B, hB, hvB⟩ := exists_bridge_of_mem_vertexSet η.imageGraph_le hvG hv_im
              have hB_disj : Disjoint V(B) (⋃ i : Fin k,
                  η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r i))) := by
                refine Set.disjoint_left.mpr fun z hzB hz_u => ?_
                obtain ⟨i, hz_i⟩ := mem_iUnion.mp hz_u
                have hv_Ji : v ∈ V(eyeBridgeUnion G H η d θ' μ (r i)) := by
                  rw [eyeBridgeUnion, vertexSet_subgraphSUnion]
                  exact mem_iUnion₂.mpr ⟨B, ⟨hB, z, hzB, hz_i⟩, hvB⟩
                have hv_star : v ∈ V((D i).soc_star.G) := by
                  rw [(D i).soc_star_G, vertexSet_subgraphUnion]
                  exact Or.inl hv_Ji
                exact hex_i_v i hv_star
              have hv_J₀ : v ∈ V(remainingBridgeUnion G H η d θ' μ r) := by
                rw [remainingBridgeUnion, vertexSet_subgraphSUnion]
                exact mem_iUnion₂.mpr ⟨B, ⟨hB, hB_disj⟩, hvB⟩
              exact (le_subgraphSUnion hPair_le (Or.inr rfl)).vertexSet_mono hv_J₀
          have hv_u : v ∈ V(subgraphSUnion G₀ ((fun A : Society α β => A.G) '' S₀)) := by
            rw [hThree.1.union_eq]; exact hvG₀
          rw [vertexSet_subgraphSUnion] at hv_u
          obtain ⟨_, ⟨A, hA_S₀, rfl⟩, hvA⟩ := mem_iUnion₂.mp hv_u
          have hA_S' : A ∈ S' := by
            refine ⟨hA_S₀, fun i hsub => hex_i_v i ?_⟩
            rw [(D i).soc_star_G, vertexSet_subgraphUnion]
            refine Or.inr ?_
            rw [arrangementPullbackGraph, vertexSet_restrict, vertexSet_induce]
            exact ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA_S₀, hsub⟩, hvA⟩), hvG₀⟩
          exact mem_iUnion₂.mpr ⟨A.G, ⟨A, Or.inl hA_S', rfl⟩, hvA⟩
      · ext e
        rw [edgeSet_subgraphSUnion (by rintro _ ⟨B, hB, rfl⟩; exact hLe_final B hB)]
        refine ⟨fun h => ?_, fun heG => ?_⟩
        · obtain ⟨_, ⟨B, hB, rfl⟩, heB⟩ := mem_iUnion₂.mp h
          exact (hLe_final B hB).edgeSet_mono heB
        · by_cases hex_i_e : ∃ i : Fin k, e ∈ E((D i).soc_star.G)
          · obtain ⟨i, hei⟩ := hex_i_e
            obtain ⟨B, hB_fin, heB⟩ := hCover_star_E i hei
            exact mem_iUnion₂.mpr ⟨B.G, ⟨B, hB_fin, rfl⟩, heB⟩
          · push Not at hex_i_e
            have heG₀ : e ∈ E(G₀) := by
              by_cases he_im : e ∈ E(η.imageGraph)
              · exact (le_subgraphSUnion hPair_le (Or.inl rfl)).edgeSet_mono he_im
              · obtain ⟨B, hB, heB⟩ := exists_bridge_of_mem_edgeSet η.imageGraph_le heG he_im
                have hB_disj : Disjoint V(B) (⋃ i : Fin k,
                    η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r i))) := by
                  refine Set.disjoint_left.mpr fun z hzB hz_u => ?_
                  obtain ⟨i, hz_i⟩ := mem_iUnion.mp hz_u
                  have he_Ji : e ∈ E(eyeBridgeUnion G H η d θ' μ (r i)) := by
                    rw [eyeBridgeUnion, edgeSet_subgraphSUnion (fun _
                      (hB' : _ ∈ {B : Graph α β | IsBridge G η.imageGraph B ∧
                        (V(B) ∩ (η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r i)))).Nonempty}) =>
                      hB'.1.2.1)]
                    exact mem_iUnion₂.mpr ⟨B, ⟨hB, z, hzB, hz_i⟩, heB⟩
                  have he_star : e ∈ E((D i).soc_star.G) := by
                    rw [(D i).soc_star_G, edgeSet_subgraphUnion (hJi_le i) (hPi_le i)]
                    exact Or.inl he_Ji
                  exact hex_i_e i he_star
                have he_J₀ : e ∈ E(remainingBridgeUnion G H η d θ' μ r) := by
                  rw [remainingBridgeUnion, edgeSet_subgraphSUnion (fun _
                    (hB' : _ ∈ {B : Graph α β | IsBridge G η.imageGraph B ∧
                      Disjoint V(B) (⋃ i : Fin k,
                        η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r i)))}) => hB'.1.2.1)]
                  exact mem_iUnion₂.mpr ⟨B, ⟨hB, hB_disj⟩, heB⟩
                exact (le_subgraphSUnion hPair_le (Or.inr rfl)).edgeSet_mono he_J₀
            have he_u : e ∈ E(subgraphSUnion G₀ ((fun A : Society α β => A.G) '' S₀)) := by
              rw [hThree.1.union_eq]; exact heG₀
            rw [edgeSet_subgraphSUnion (by rintro _ ⟨A, hA, rfl⟩; exact hThree.1.le A hA)] at he_u
            obtain ⟨_, ⟨A, hA_S₀, rfl⟩, heA⟩ := mem_iUnion₂.mp he_u
            have hA_S' : A ∈ S' := by
              refine ⟨hA_S₀, fun i hsub => hex_i_e i ?_⟩
              rw [(D i).soc_star_G, edgeSet_subgraphUnion (hJi_le i) (hPi_le i)]
              refine Or.inr ?_
              rw [arrangementPullbackGraph, edgeSet_restrict]
              obtain ⟨x, y, hxy_A⟩ := A.G.exists_isLink_of_mem_edgeSet heA
              have hxy_G₀ : G₀.IsLink e x y := hxy_A.mono (hThree.1.le A hA_S₀)
              refine ⟨⟨x, y, hxy_G₀, ?_, ?_⟩, mem_iUnion₂.mpr ⟨A, ⟨hA_S₀, hsub⟩, heA⟩⟩
              · exact ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA_S₀, hsub⟩, hxy_A.left_mem⟩), hxy_G₀.left_mem⟩
              · exact ⟨Or.inl (mem_iUnion₂.mpr ⟨A, ⟨hA_S₀, hsub⟩, hxy_A.right_mem⟩),
                    hxy_G₀.right_mem⟩
            exact mem_iUnion₂.mpr ⟨A.G, ⟨A, Or.inl hA_S', rfl⟩, heA⟩
    · have hV_inter_S'_seg : ∀ (i : Fin k) {A B : Society α β},
          A ∈ S' → B ∈ S_seg i → V(A.G) ∩ V(B.G) ⊆ A.Ω.bar ∩ B.Ω.bar := by
        intro i A B hA_S' hB_i v ⟨hvA, hvB⟩
        have hv_star : v ∈ V((D i).soc_star.G) :=
            ((hType_i i).isSegregation.le B hB_i).vertexSet_mono hvB
        have hv_bar_star : v ∈ (D i).soc_star.Ω.bar :=
          (theorem_7_7_claim_1 hS (D i) hη₀_v hThree hArr₀ hCompat₀ hA_S'.1 (hA_S'.2 i)).2
            ⟨hv_star, hvA⟩
        have hv_seg₀ : v ∈ segregationVertices S₀ := ((D i).soc_star_Ω.1 ▸ hv_bar_star).1
        have hv_seg_i : v ∈ segregationVertices (S_seg i) := hBar_i i hv_bar_star
        have hv_barA : v ∈ A.Ω.bar := by
          obtain ⟨A', hA', hvA'⟩ := mem_iUnion₂.mp hv_seg₀
          by_cases hAA' : A = A'
          · subst hAA'; exact hvA'
          · exact (hThree.1.vertex_inter_subset A hA_S'.1 A' hA' hAA' ⟨hvA, A'.bar_subset hvA'⟩).1
        have hv_barB : v ∈ B.Ω.bar := by
          obtain ⟨B', hB', hvB'⟩ := mem_iUnion₂.mp hv_seg_i
          by_cases hBB' : B = B'
          · subst hBB'; exact hvB'
          · exact ((hType_i i).isSegregation.vertex_inter_subset B hB_i B' hB' hBB' ⟨hvB,
              B'.bar_subset hvB'⟩).1
        exact ⟨hv_barA, hv_barB⟩
      rintro B₁ (hB₁_S' | hB₁_i) B₂ (hB₂_S' | hB₂_j) hne
      · exact hThree.1.vertex_inter_subset B₁ hB₁_S'.1 B₂ hB₂_S'.1 hne
      · obtain ⟨j, hB₂_j⟩ := mem_iUnion.mp hB₂_j
        exact hV_inter_S'_seg j hB₁_S' hB₂_j.1
      · obtain ⟨i, hB₁_i⟩ := mem_iUnion.mp hB₁_i
        intro v ⟨hv1, hv2⟩
        have h := hV_inter_S'_seg i hB₂_S' hB₁_i.1 ⟨hv2, hv1⟩
        exact ⟨h.2, h.1⟩
      · obtain ⟨i, hB₁_i⟩ := mem_iUnion.mp hB₁_i
        obtain ⟨j, hB₂_j⟩ := mem_iUnion.mp hB₂_j
        by_cases hij : i = j
        · subst hij
          exact (hType_i i).isSegregation.vertex_inter_subset B₁ hB₁_i.1 B₂ hB₂_j.1 hne
        · intro v ⟨hv1, hv2⟩
          exact False.elim (Set.disjoint_left.mp (hDisj_star hij)
            (((hType_i i).isSegregation.le B₁ hB₁_i.1).vertexSet_mono hv1)
            (((hType_i j).isSegregation.le B₂ hB₂_j.1).vertexSet_mono hv2))
    · rintro B₁ (hB₁_S' | hB₁_i) B₂ (hB₂_S' | hB₂_j) hne
      · exact hThree.1.edge_disjoint B₁ hB₁_S'.1 B₂ hB₂_S'.1 hne
      · obtain ⟨j, hB₂_j⟩ := mem_iUnion.mp hB₂_j
        have hdisj :=
          (theorem_7_7_claim_1 hS (D j) hη₀_v hThree hArr₀ hCompat₀ hB₁_S'.1 (hB₁_S'.2 j)).1
        exact hdisj.symm.mono_right ((hType_i j).isSegregation.le B₂ hB₂_j.1).edgeSet_mono
      · obtain ⟨i, hB₁_i⟩ := mem_iUnion.mp hB₁_i
        have hdisj :=
          (theorem_7_7_claim_1 hS (D i) hη₀_v hThree hArr₀ hCompat₀ hB₂_S'.1 (hB₂_S'.2 i)).1
        exact hdisj.mono_left ((hType_i i).isSegregation.le B₁ hB₁_i.1).edgeSet_mono
      · obtain ⟨i, hB₁_i⟩ := mem_iUnion.mp hB₁_i
        obtain ⟨j, hB₂_j⟩ := mem_iUnion.mp hB₂_j
        by_cases hij : i = j
        · subst hij
          exact (hType_i i).isSegregation.edge_disjoint B₁ hB₁_i.1 B₂ hB₂_j.1 hne
        · refine Set.disjoint_left.mpr fun e he1 he2 => ?_
          obtain ⟨x, _, hxy₁⟩ := B₁.G.exists_isLink_of_mem_edgeSet he1
          have hxy₂ : B₂.G.IsLink e x _ :=
            (((hType_i j).isSegregation.le B₂ hB₂_j.1).trans (hstar_le j)).isLink_iff he2 |>.mpr
              (hxy₁.mono (((hType_i i).isSegregation.le B₁ hB₁_i.1).trans (hstar_le i)))
          exact Set.disjoint_left.mp (hDisj_star hij)
            (((hType_i i).isSegregation.le B₁ hB₁_i.1).vertexSet_mono hxy₁.left_mem)
            (((hType_i j).isSegregation.le B₂ hB₂_j.1).vertexSet_mono hxy₂.left_mem)
  -- Claim (3): `S_final` is of type `(3 * π + 9, k)`.
  have hClaim3 : IsSegregationOfType G (3 * π + 9) k S_final := by
    refine ⟨hClaim2, ?_, ?_⟩
    · let F : Fin k → Set (Society α β) := fun i => {B ∈ S_seg i | 3 < B.Ω.bar.ncard}
      have hsub : {B ∈ S_final | 3 < B.Ω.bar.ncard} ⊆ ⋃ i : Fin k, F i := by
        rintro B ⟨hB_S' | hB_i, hgt⟩
        · exact False.elim (not_lt_of_ge (hThree.2 B hB_S'.1) hgt)
        · obtain ⟨i, hBi⟩ := mem_iUnion.mp hB_i
          exact mem_iUnion.mpr ⟨i, hBi.1, hgt⟩
      have hfin_u : (⋃ i : Fin k, F i).Finite :=
        finite_iUnion fun i => (hType_i i).isSegregation.finite.subset fun _ h => h.1
      exact (ncard_le_ncard hsub hfin_u).trans
        (ncard_iUnion_le_of_ncard_le_one k F (fun i => (hType_i i).vortex_count_le))
    · rintro B (hB_S' | hB_i) hgt
      · exact False.elim (not_lt_of_ge (hThree.2 B hB_S'.1) hgt)
      · obtain ⟨i, hBi⟩ := mem_iUnion.mp hB_i
        exact (hType_i i).is_p_vortex hBi.1 hgt
  -- Claim (4): `S_final` is `T_star`-central.
  have hClaim4 : IsCentralSegregation G T_star S_final := by
    have hT_star := hFlat.isSpan.isControlling.isTangle_star
    have hθ_le_star := hFlat.isSpan.isControlling.theta_le
    refine theorem_2_1_proof G θ_star (3 * π + 9) k T_star S_final hT_star
      (by omega) (by omega) hClaim3 ?_
    rintro A_soc hA_soc A_star B_star hAB_star hord_le ⟨hB_sub_V, hB_sub_E⟩
    have hsep_star := hT_star.isTangle.isSeparation hAB_star
    obtain ⟨A_star_H, B_star_H, hRestr, hA_star_V, hA_star_E, hB_star_V, hB_star_E, hord_H_le⟩ :=
      exists_restrictedSeparation_of_isSeparation hT_star.finite_V hT_star.finite_E H η hsep_star
    have hAB_star_T : (A_star_H, B_star_H) ∈ T :=
      (hFlat.isSpan.isControlling.controls hsep_star (by omega) hRestr).mp hAB_star
    rcases hA_soc with hA_S' | hA_i
    · obtain ⟨B_G₀, hsep_G₀, hbar_G₀⟩ :=
        exists_graphSeparation_of_mem_segregation hThree.1 hA_S'.1
      obtain ⟨A_H, B_H, hsep_H, hAH_V, hBH_V, hAH_E, hBH_E, hAH_T⟩ :=
        hLocal A_soc hA_S'.1 B_G₀ hsep_G₀ hbar_G₀
      have hB_sub_AH_V : B_star_H.vertexSet ⊆ A_H.vertexSet := by
        intro v hv
        rw [hB_star_V] at hv
        rw [hAH_V]
        exact ⟨hv.1, hη₀_v v hv.1 ▸ hB_sub_V hv.2⟩
      have hB_sub_AH_E : B_star_H.edgeSet ⊆ A_H.edgeSet := by
        intro e he
        rw [hB_star_E] at he
        rw [hAH_E]
        exact ⟨he.1, hη₀_e e he.1 ▸ hB_sub_E he.2⟩
      have hcov : A_star_H ∪ A_H ∪ A_H = H.toHypergraph := by
        rw [GM10.union_assoc, GM10.union_self]
        apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq
          (union_le hRestr.1.left_le hsep_H.left_le) le_rfl
        · ext v
          refine ⟨fun h => (union_le hRestr.1.left_le hsep_H.left_le).vertexSet_subset h,
            fun hv => ?_⟩
          rw [← hRestr.1.vertexSet_union] at hv
          exact hv.imp_right fun h => hB_sub_AH_V h
        · ext e
          refine ⟨fun h => (union_le hRestr.1.left_le hsep_H.left_le).edgeSet_subset h,
            fun he => ?_⟩
          rw [← hRestr.1.edgeSet_union] at he
          exact he.imp_right fun h => hB_sub_AH_E h
      exact hFlat.isSpan.isControlling.isTangle_H.axiom2 hAB_star_T hAH_T hAH_T hcov
    · obtain ⟨i, hAi⟩ := mem_iUnion.mp hA_i
      have hAi_le_star : A_soc.G ≤ (D i).soc_star.G := (hType_i i).isSegregation.le A_soc hAi.1
      have hB_sub_star_E : B_star.edgeSet ⊆ E((D i).soc_star.G) :=
        hB_sub_E.trans hAi_le_star.edgeSet_mono
      have hE_ne : H.E.Nonempty :=
        edges_nonempty_of_tangle hS hFlat.isSpan.isRespectful (by omega)
      have hri_A : r i ∈ H.A := Or.inr (hr_eye i).1
      have hB_ne_ri : B_star_H.edgeSet ≠ {r i} := by
        intro hEq
        have hri_E : r i ∈ H.E := by
          have : r i ∈ B_star_H.edgeSet := hEq ▸ mem_singleton (r i)
          rw [hB_star_E] at this
          exact this.1
        obtain ⟨x, hx_ri⟩ := hri_E.1
        obtain ⟨y, hy_compl, hy_eq⟩ := (hr_eye i).1
        have hx_compl : x ∈ Set.univ \ H.U :=
          connectedComponentIn_subset (Set.univ \ H.U) y (hy_eq.symm ▸ hx_ri)
        exact hx_compl.2 (hri_E.2.1 hx_ri).1
      obtain ⟨e₀, he₀_B, hd_ge⟩ :=
        gm14_theorem_7_3 H θ T d A_star_H B_star_H (r i) hS hConn hE_ne hMetric hri_A
          hAB_star_T hB_ne_ri
      rw [hB_star_E] at he₀_B
      obtain ⟨he₀_H, he₀_Bstar⟩ := he₀_B
      have he₀_star : η.eMap e₀ ∈ E((D i).soc_star.G) := hB_sub_star_E he₀_Bstar
      rw [(D i).soc_star_G, edgeSet_subgraphUnion (hJi_le i) (hPi_le i)] at he₀_star
      have he₀_P : η.eMap e₀ ∈ E(arrangementPullbackGraph G₀ S₀ α₀_disc α₀_pt (D i).Δ) := by
        rcases he₀_star with he₀_J | he₀_P
        · rw [eyeBridgeUnion, edgeSet_subgraphSUnion (fun _
            (hB : _ ∈ {B : Graph α β | IsBridge G η.imageGraph B ∧
              (V(B) ∩ (η.vMap '' (H.V ∩ eyeAtomZone H d θ' μ (r i)))).Nonempty}) =>
            hB.1.2.1)] at he₀_J
          obtain ⟨B, ⟨hB, _⟩, he₀_B⟩ := mem_iUnion₂.mp he₀_J
          exact False.elim (Set.disjoint_left.mp (isBridge_disjoint_edgeSet hB)
            he₀_B (η.bijOn_e.mapsTo he₀_H))
        · exact he₀_P
      rw [arrangementPullbackGraph, edgeSet_restrict] at he₀_P
      obtain ⟨A', ⟨hA'_S₀, hA'_sub⟩, he₀_A'⟩ := mem_iUnion₂.mp he₀_P.2
      rw [← hη₀_e e₀ he₀_H] at he₀_A'
      have he₀_sub_Δ : e₀ ⊆ (D i).Δ :=
        ((hCompat₀.inter_E_iff A' hA'_S₀ e₀ he₀_H).mpr he₀_A').trans hA'_sub
      obtain ⟨u, hu_cl, _⟩ := edge_closure_inter_V_nonempty he₀_H
      obtain ⟨σ, hσ_e₀⟩ := closure_nonempty_iff.mp ⟨u, hu_cl⟩
      have hd_le : d (r i) e₀ ≤ 3 * beta + 6 :=
        (D i).dist_le_of_inter_Δ e₀ (Or.inl (Or.inr he₀_H)) ⟨σ, hσ_e₀, he₀_sub_Δ hσ_e₀⟩
      omega
  -- Define `α_disc` and `α_pt` and prove Claims (5)–(9).
  let α_disc : Society α β → Set S := fun B =>
    if h : ∃ i : Fin k, B ∈ S_seg' i then α_disc_i (Classical.choose h) B else α₀_disc B
  let α_pt : α → S := fun v =>
    if h : ∃ i : Fin k, v ∈ segregationVertices (S_seg i) then α_pt_i (Classical.choose h) v
    else α₀_pt v
  have hα_disc_S' : ∀ {B : Society α β}, B ∈ S' → α_disc B = α₀_disc B := by
    intro B hB
    have hnot : ¬ ∃ i : Fin k, B ∈ S_seg' i := by
      rintro ⟨i, hBi⟩
      exact Set.disjoint_left.mp (hDisj_S'_seg' i) hB hBi
    simp [α_disc, hnot]
  have hα_disc_seg' : ∀ (i : Fin k) {B : Society α β}, B ∈ S_seg' i → α_disc B = α_disc_i i B := by
    intro i B hBi
    have hex : ∃ j : Fin k, B ∈ S_seg' j := ⟨i, hBi⟩
    have hij : Classical.choose hex = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hDisj_seg' hne) (Classical.choose_spec hex) hBi
    simp [α_disc, hex, hij]
  -- Claim (5): For `i : Fin k`, if `v ∈ segregationVertices (S_seg i)` then `α_pt v = α_pt_i i v`.
  have hClaim5 : ∀ (i : Fin k) {v : α}, v ∈ segregationVertices (S_seg i) →
      α_pt v = α_pt_i i v := by
    intro i v hvi
    have hex : ∃ j : Fin k, v ∈ segregationVertices (S_seg j) := ⟨i, hvi⟩
    have hij : Classical.choose hex = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hDisj_star hne)
        (hseg_i_sub_V _ (Classical.choose_spec hex)) (hseg_i_sub_V i hvi)
    simp [α_pt, hex, hij]
  have hα_pt_S' : ∀ {v : α}, v ∈ segregationVertices S' → α_pt v = α₀_pt v := by
    intro v hv_S'
    by_cases hex : ∃ i : Fin k, v ∈ segregationVertices (S_seg i)
    · obtain ⟨i, hvi⟩ := hex
      rw [hClaim5 i hvi]
      obtain ⟨A, hA_S', hvA⟩ := mem_iUnion₂.mp hv_S'
      have hv_bar_star : v ∈ (D i).soc_star.Ω.bar :=
        (theorem_7_7_claim_1 hS (D i) hη₀_v hThree hArr₀ hCompat₀ hA_S'.1 (hA_S'.2 i)).2
          ⟨hseg_i_sub_V i hvi, A.bar_subset hvA⟩
      exact hpt_i_eq_0 i v hv_bar_star
    · simp [α_pt, hex]
  -- Claims (6)–(9): `(S_final, α_disc, α_pt)` is a surface arrangement in `S`.
  have hArr_final : IsSurfaceArrangement S_final α_disc α_pt := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Claim (6): `IsClosedDisc (α_disc B)` and `∀ x ∈ B.Ω.bar, α_pt x ∈ subBd (α_disc B)`.
      rintro B (hB_S' | hB_i)
      · rw [hα_disc_S' hB_S']
        refine ⟨(hArr₀.isClosedDisc B hB_S'.1).1, fun x hx => ?_⟩
        rw [hα_pt_S' (mem_biUnion hB_S' hx)]
        exact (hArr₀.isClosedDisc B hB_S'.1).2 x hx
      · obtain ⟨i, hBi⟩ := mem_iUnion.mp hB_i
        rw [hα_disc_seg' i hBi]
        refine ⟨(hdisc_i_closed i B hBi.1).1, fun x hx => ?_⟩
        rw [hClaim5 i (mem_biUnion hBi.1 hx)]
        exact (hdisc_i_closed i B hBi.1).2.2 x hx
    · -- Claim (7): Intersection of two discs `α_disc B₁ ∩ α_disc B₂` for `B₁ ≠ B₂`.
      have hinter_seg_S' : ∀ (i : Fin k) {B A : Society α β},
          B ∈ S_seg' i → A ∈ S' →
          α_disc B ∩ α_disc A ⊆ α_pt '' (B.Ω.bar ∩ A.Ω.bar) := by
        intro i B A hBi hA_S' x ⟨hxB, hxA⟩
        rw [hα_disc_seg' i hBi] at hxB
        rw [hα_disc_S' hA_S'] at hxA
        have hx_Δ : x ∈ (D i).Δ := (hdisc_i_closed i B hBi.1).2.1 hxB
        have hx_bdΔ : x ∈ subBd (D i).Δ :=
          (inter_disc_subset_subBd_of_not_subset hS hArr₀ (D i).isClosedDisc_Δ
            (D i).isNormal_bd hA_S'.1 (hA_S'.2 i)).1 ⟨hxA, hx_Δ⟩
        obtain ⟨v, hvA_bar, rfl⟩ := (D i).isNormal_bd A hA_S'.1 ⟨hx_bdΔ, hxA⟩
        obtain ⟨w, ⟨hwB_bar, hw_star_bar⟩, hw_eq⟩ := hinter_bd_i i B hBi.1 ⟨hxB, hx_bdΔ⟩
        have hw_eq_0 : α₀_pt w = α₀_pt v := by
          rw [← hpt_i_eq_0 i w hw_star_bar, hw_eq]
        have hv_seg₀ : v ∈ segregationVertices S₀ := mem_biUnion hA_S'.1 hvA_bar
        have hw_seg₀ : w ∈ segregationVertices S₀ := ((D i).soc_star_Ω.1 ▸ hw_star_bar).1
        have hvw : w = v := hArr₀.injOn_pts hw_seg₀ hv_seg₀ hw_eq_0
        subst hvw
        refine ⟨w, ⟨hwB_bar, hvA_bar⟩, ?_⟩
        exact hα_pt_S' (mem_biUnion hA_S' hvA_bar)
      rintro B₁ (hB₁_S' | hB₁_i) B₂ (hB₂_S' | hB₂_j) hne
      · rw [hα_disc_S' hB₁_S', hα_disc_S' hB₂_S']
        intro x hx
        obtain ⟨v, hv, rfl⟩ := hArr₀.inter_discs B₁ hB₁_S'.1 B₂ hB₂_S'.1 hne hx
        exact ⟨v, hv, hα_pt_S' (mem_biUnion hB₁_S' hv.1)⟩
      · obtain ⟨j, hB₂_j⟩ := mem_iUnion.mp hB₂_j
        rw [Set.inter_comm, Set.inter_comm B₁.Ω.bar]
        exact hinter_seg_S' j hB₂_j hB₁_S'
      · obtain ⟨i, hB₁_i⟩ := mem_iUnion.mp hB₁_i
        exact hinter_seg_S' i hB₁_i hB₂_S'
      · obtain ⟨i, hB₁_i⟩ := mem_iUnion.mp hB₁_i
        obtain ⟨j, hB₂_j⟩ := mem_iUnion.mp hB₂_j
        rw [hα_disc_seg' i hB₁_i, hα_disc_seg' j hB₂_j]
        by_cases hij : i = j
        · subst hij
          intro x hx
          obtain ⟨v, hv, rfl⟩ := hinter_discs_i i B₁ hB₁_i.1 B₂ hB₂_j.1 hne hx
          exact ⟨v, hv, hClaim5 i (mem_biUnion hB₁_i.1 hv.1)⟩
        · rintro x ⟨hx1, hx2⟩
          exact False.elim (Set.disjoint_left.mp (hDisj_Δ hij)
            ((hdisc_i_closed i B₁ hB₁_i.1).2.1 hx1)
            ((hdisc_i_closed j B₂ hB₂_j.1).2.1 hx2))
    · -- Intersection with `bd S = ∅`.
      intro B _
      rw [hFlat.isSpan.bd_empty, inter_empty]
      exact empty_subset _
    · -- Claim (8): `InjOn α_pt (segregationVertices S_final)`.
      have hseg_final_cases : ∀ {v : α}, v ∈ segregationVertices S_final →
          v ∈ segregationVertices S' ∨ ∃ i : Fin k, v ∈ segregationVertices (S_seg i) := by
        intro v hv
        rcases mem_iUnion₂.mp hv with ⟨B, hB_S' | hB_i, hvB⟩
        · exact Or.inl (mem_biUnion hB_S' hvB)
        · obtain ⟨i, hBi⟩ := mem_iUnion.mp hB_i
          exact Or.inr ⟨i, mem_biUnion hBi.1 hvB⟩
      have hinj_seg_S' : ∀ (i : Fin k) {u v : α},
          u ∈ segregationVertices (S_seg i) → v ∈ segregationVertices S' →
          α_pt u = α_pt v → u = v := by
        intro i u v hu_i hv_S' huv
        by_cases hv_i : v ∈ segregationVertices (S_seg i)
        · rw [hClaim5 i hu_i, hClaim5 i hv_i] at huv
          exact hinj_i i hu_i hv_i huv
        · exfalso
          have hv_not_bar_star : v ∉ (D i).soc_star.Ω.bar :=
            fun hbar => hv_i (hBar_i i hbar)
          obtain ⟨A, hA_S', hvA_bar⟩ := mem_iUnion₂.mp hv_S'
          have hv_seg₀ : v ∈ segregationVertices S₀ := mem_biUnion hA_S'.1 hvA_bar
          have hv_not_bdΔ : α₀_pt v ∉ subBd (D i).Δ := by
            intro hbd
            apply hv_not_bar_star
            rw [(D i).soc_star_Ω.1]
            exact ⟨hv_seg₀, hbd⟩
          have hv_bdA : α₀_pt v ∈ subBd (α₀_disc A) := (hArr₀.isClosedDisc A hA_S'.1).2 v hvA_bar
          have hv_discA : α₀_pt v ∈ α₀_disc A :=
            (hArr₀.isClosedDisc A hA_S'.1).1.isClosed.closure_subset_iff.mpr Subset.rfl hv_bdA.1
          have hv_not_Δ : α₀_pt v ∉ (D i).Δ := fun hΔ =>
            hv_not_bdΔ ((inter_disc_subset_subBd_of_not_subset hS hArr₀ (D i).isClosedDisc_Δ
              (D i).isNormal_bd hA_S'.1 (hA_S'.2 i)).1 ⟨hv_discA, hΔ⟩)
          rw [hClaim5 i hu_i, hα_pt_S' hv_S'] at huv
          exact hv_not_Δ (huv ▸ hpt_i_mem_Δ i u hu_i)
      intro u hu v hv huv
      rcases hseg_final_cases hu with hu_S' | ⟨i, hu_i⟩ <;>
        rcases hseg_final_cases hv with hv_S' | ⟨j, hv_j⟩
      · rw [hα_pt_S' hu_S', hα_pt_S' hv_S'] at huv
        have hsub : segregationVertices S' ⊆ segregationVertices S₀ :=
          biUnion_mono (fun _ h => h.1) (fun _ _ => Subset.rfl)
        exact hArr₀.injOn_pts (hsub hu_S') (hsub hv_S') huv
      · exact (hinj_seg_S' j hv_j hu_S' huv.symm).symm
      · exact hinj_seg_S' i hu_i hv_S' huv
      · rw [hClaim5 i hu_i, hClaim5 j hv_j] at huv
        by_cases hij : i = j
        · subst hij
          exact hinj_i i hu_i hv_j huv
        · exfalso
          exact Set.disjoint_left.mp (hDisj_Δ hij)
            (hpt_i_mem_Δ i u hu_i) (huv ▸ hpt_i_mem_Δ j v hv_j)
    · -- Claim (9): `IsNaturalOrderFrom α_pt B.Ω (subBd (α_disc B))` for all `B ∈ S_final`.
      have hnat_congr : ∀ {ν₁ ν₂ : α → S} {Ω : CyclicPerm α} {F : Set S},
          (∀ v ∈ Ω.bar, ν₁ v = ν₂ v) → IsNaturalOrderFrom ν₁ Ω F → IsNaturalOrderFrom ν₂ Ω F := by
        intro ν₁ ν₂ Ω F heq ⟨hOArc, φ, hmem, hcw3⟩
        refine ⟨hOArc, φ, fun v hv => heq v hv ▸ hmem v hv, fun v₁ v₂ v₃ hcw => ?_⟩
        obtain ⟨t₁, t₂, t₃, h12, h23, h31, h1, h2, h3⟩ := hcw3 v₁ v₂ v₃ hcw
        have hv1 : v₁ ∈ Ω.bar := hcw.2.1 v₁ (by simp)
        have hv2 : v₂ ∈ Ω.bar := hcw.2.1 v₂ (by simp)
        have hv3 : v₃ ∈ Ω.bar := hcw.2.1 v₃ (by simp)
        exact ⟨t₁, t₂, t₃, h12, h23, h31, h1.trans (heq v₁ hv1),
          h2.trans (heq v₂ hv2), h3.trans (heq v₃ hv3)⟩
      rintro B (hB_S' | hB_i)
      · rw [hα_disc_S' hB_S']
        exact hnat_congr (fun v hv => (hα_pt_S' (mem_biUnion hB_S' hv)).symm)
          (hArr₀.natural_order B hB_S'.1)
      · obtain ⟨i, hBi⟩ := mem_iUnion.mp hB_i
        rw [hα_disc_seg' i hBi]
        exact hnat_congr (fun v hv => (hClaim5 i (mem_biUnion hBi.1 hv)).symm)
          (hnat_i i B hBi.1)
  exact ⟨S_final, α_disc, α_pt, hClaim4, hClaim3, hArr_final⟩

/-- Statement of Graph Minors XV, (7.8) (page 142):
"There is a transaction $\mathscr{P}$ in $(G_0 \cup J_1, \Omega_1)$ such that $V(\mathscr{P})$ is
free with respect to the $(12\beta + 14)$-compression of $\mathscr{T}$ in $H \cap (\Sigma -
\Lambda_1)$, each $P \in \mathscr{P}$ meets $H \cap (\Sigma - \Lambda_1)$ precisely in the ends of
$P$, and one of the following holds:
(i) $|\mathscr{P}| = \phi$ and $\mathscr{P}$ is a crosscap transaction
(ii) $|\mathscr{P}| = \tau_1$ and $\mathscr{P}$ is a leap transaction
(iii) $|\mathscr{P}| = \tau_2$ and $\mathscr{P}$ is a doublecross transaction." -/
def GM15Theorem78Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' π beta μ φ τ₁ τ₂ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (S₀ : Set (Society α β)) (α₀_disc : Society α β → Set S) (α₀_pt : α → S)
    (i : Fin k)
    (D_i : Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt i)
    (P_star : Set (Graph α β)),
    2 ≤ φ → 3 ≤ τ₁ → 4 ≤ τ₂ →
    (φ - 1) * (2 * τ₁ + τ₂ - 7) ≤ π →
    D_i.soc_star.IsCrookedTransaction P_star → P_star.ncard = π →
    ∃ (P : Set (Graph α β)) (X : Set S),
      D_i.soc_Λ.IsTransaction P ∧
      (∀ P₀ ∈ P, ∀ a b : α,
        D_i.soc_Λ.IsOmegaPathWithEnds P₀ a b →
        IsHPathWithEnds G D_i.η_Λ.imageGraph P₀ a b) ∧
      X ⊆ (clearedSubdrawing H D_i.Λ).V ∩ subBd D_i.Λ ∧
      D_i.soc_Λ.transactionEnds P = D_i.η_Λ.vMap '' X ∧
      IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁ (θ - 4 * (3 * beta + 3) - 2) X ∧
      ((P.ncard = φ ∧ D_i.soc_Λ.IsCrosscapTransaction P) ∨
       (P.ncard = τ₁ ∧ D_i.soc_Λ.IsLeapTransaction P) ∨
       (P.ncard = τ₂ ∧ D_i.soc_Λ.IsDoublecrossTransaction P))

/-- **Graph Minors XV, (7.8)** (page 142):
If `(G_i*, Ω_i*)` has a crooked transaction of cardinality `π`, then `(G₀ ∪ J_i, Ω_i)` has a
transaction `P` whose ends are free with respect to `T₁` in `H ∩ (Σ - Λ_i)`, each member of `P`
meets `H ∩ (Σ - Λ_i)` precisely in its ends, and `P` is either a crosscap transaction of size `φ`, a
leap transaction of size `τ₁`, or a doublecross transaction of size `τ₂`.
Proved from `(7.5)` (`Section75EyeData.dichotomy`), `(6.2)` (`theorem_6_2_proof`), and Graph Minors
X,
`(12.2)` (`GM10.IsFreeSet.subset`). -/
theorem theorem_7_8_proof :
    GM15Theorem78Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ' π beta μ φ τ₁ τ₂ k T_star T d r S₀ α₀_disc α₀_pt
    i D_i P_star hφ2 hτ₁3 hτ₂4 hπ_ge hCrook_star hCard_star
  have hDich := D_i.dichotomy.resolve_right (fun hno => hno P_star hCrook_star hCard_star)
  rcases hDich with ⟨P', X', hCrook', hCard', hPaths', hX'_sub, hEnds', hFree'⟩
  have h62 := theorem_6_2_proof D_i.soc_Λ φ τ₁ τ₂ P' hφ2 hτ₁3 hτ₂4 hCrook'
    (hπ_ge.trans hCard')
  rcases h62 with ⟨P, hPP', hCases⟩
  let X : Set S := {x ∈ X' | D_i.η_Λ.vMap x ∈ D_i.soc_Λ.transactionEnds P}
  have hXX' : X ⊆ X' := sep_subset _ _
  have hT₁ : IsTangle (clearedSubdrawing H D_i.Λ).toHypergraph
      (θ - 4 * (3 * beta + 3) - 2) D_i.T₁ :=
    D_i.isCleared.hasMetric.1.2.1
  have hFreeX : IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁
      (θ - 4 * (3 * beta + 3) - 2) X :=
    hFree'.subset hT₁ hXX'
  have hTransP : D_i.soc_Λ.IsTransaction P := by
    rcases hCrook'.1 with ⟨A, B, hDisj, hFence, hAB⟩
    refine ⟨A, B, ⟨?_, ?_⟩, hFence, fun P₀ hP₀ => hAB P₀ (hPP' hP₀)⟩
    · intro P₀ hP₀
      exact hDisj.1 P₀ (hPP' hP₀)
    · intro P₁ hP₁ P₂ hP₂ hne
      exact hDisj.2 (hPP' hP₁) (hPP' hP₂) hne
  have hEndsP : D_i.soc_Λ.transactionEnds P = D_i.η_Λ.vMap '' X := by
    ext v
    constructor
    · intro hv
      have hv' : v ∈ D_i.soc_Λ.transactionEnds P' := by
        rcases hv with ⟨P₀, hP₀, b, hPath⟩
        exact ⟨P₀, hPP' hP₀, b, hPath⟩
      rw [hEnds'] at hv'
      rcases hv' with ⟨x, hxX', rfl⟩
      exact ⟨x, ⟨hxX', hv⟩, rfl⟩
    · rintro ⟨x, ⟨_, hv⟩, rfl⟩
      exact hv
  exact ⟨P, X, hTransP, fun P₀ hP₀ => hPaths' P₀ (hPP' hP₀),
    hXX'.trans hX'_sub, hEndsP, hFreeX, hCases⟩

/-- If `Ω` is a natural order from `F` via `ν : α → S` (`IsNaturalOrderFrom ν Ω F`) and `L` is an
`Ω`-clockwise sequence of length `≥ 3`, then `L.map ν` is listed in order on `F`
(`GM12.IsListedInOrderOn F (L.map ν)`). -/
theorem isListedInOrderOn_of_isClockwiseSeq
    {S : Type w} [TopologicalSpace S] {α : Type u}
    {ν : α → S} {Ω : CyclicPerm α} {F : Set S} {L : List α}
    (hNat : IsNaturalOrderFrom ν Ω F)
    (hcw : Ω.IsClockwiseSeq L) (hlen : 3 ≤ L.length) :
    GM12.IsListedInOrderOn F (L.map ν) := by
  classical
  obtain ⟨_, φ, _, hAgree3⟩ := hNat
  have hpi : 0 < 2 * Real.pi := by positivity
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
  have h012 : Ω.IsClockwise3 (L[0]'(by omega)) (L[1]'(by omega)) (L[2]'(by omega)) :=
    (Ω.mem_interval_of_lt hcw (by omega) (by omega) hlen).2
  obtain ⟨t₀, t₁, t₂, ht01, ht12, ht20, hpt0, hpt1, hpt2⟩ :=
    hAgree3 (L[0]'(by omega)) (L[1]'(by omega)) (L[2]'(by omega)) h012
  have hshift3 : ∀ v₁ v₂ : α, Ω.IsClockwise3 (L[0]'(by omega)) v₁ v₂ →
      ∃ u₁ u₂ : ℝ, t₀ < u₁ ∧ u₁ < u₂ ∧ u₂ < t₀ + 2 * Real.pi ∧
        pt u₁ = ν v₁ ∧ pt u₂ = ν v₂ := by
    intro v₁ v₂ hcw3
    obtain ⟨s₀, s₁, s₂, hs01, hs12, hs20, hs₀, hs₁, hs₂⟩ := hAgree3 (L[0]'(by omega)) v₁ v₂ hcw3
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
  refine ⟨φ, t, ?_, ?_, ?_⟩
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
    rw [List.length_map] at hi
    rw [ht0_eq]
    exact (ht_spec i hi).1.2
  · intro i hi
    have hi' : i < L.length := by simpa using hi
    simpa [pt] using (ht_spec i hi').2.1

/-- Statement of Graph Minors XV, (7.9) (page 143):
"If $\mathscr{P}$ is a crosscap transaction of cardinality $\phi$ then (S2) is true." -/
def GM15Theorem79Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' π beta μ φ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (S₀ : Set (Society α β)) (α₀_disc : Society α β → Set S) (α₀_pt : α → S)
    (i : Fin k)
    (D_i : Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt i)
    (P : Set (Graph α β)) (X : Set S),
    3 ≤ φ → φ ≤ θ - 4 * (3 * beta + 3) - 2 →
    D_i.soc_Λ.IsTransaction P →
    (∀ P₀ ∈ P, ∀ a b : α,
      D_i.soc_Λ.IsOmegaPathWithEnds P₀ a b →
      IsHPathWithEnds G D_i.η_Λ.imageGraph P₀ a b) →
    X ⊆ (clearedSubdrawing H D_i.Λ).V ∩ subBd D_i.Λ →
    D_i.soc_Λ.transactionEnds P = D_i.η_Λ.vMap '' X →
    IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁ (θ - 4 * (3 * beta + 3) - 2) X →
    P.ncard = φ → D_i.soc_Λ.IsCrosscapTransaction P →
    Section7S2 S G θ_star T_star φ

/-- Graph Minors XV, (7.9), page 143: use the established (3.3) in the transaction argument. -/
theorem theorem_7_9_proof : GM15Theorem79Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ' π beta μ φ k T_star T d r S₀ α₀_disc α₀_pt i D_i P X
    hφ3 hφ_le hTransP hPathsP hX_sub hEndsP hFreeX hCardφ hCross
  rcases hCross with ⟨A_f, B_f, _, p, _, P_idx, a_idx, b_idx, hP_inj, hP_range, hEnds_idx, hcw⟩
  have hp_eq : p = φ := by
    rw [← hCardφ, ← hP_range, Set.ncard_range_of_injective hP_inj, Nat.card_fin]
  subst p
  let a' : Fin φ → α := a_idx ∘ Fin.rev
  let b' : Fin φ → α := b_idx ∘ Fin.rev
  let P' : Fin φ → Graph α β := P_idx ∘ Fin.rev
  have hrev_ofFn : ∀ (f : Fin φ → α), (List.ofFn f).reverse = List.ofFn (f ∘ Fin.rev) := by
    intro f
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.length_ofFn] at hj2
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Function.comp_apply]
    congr 1
    ext
    simp [Fin.rev]
    omega
  have hcw' : D_i.soc_Λ.Ω.IsClockwiseSeq (List.ofFn a' ++ List.ofFn b') := by
    rwa [← hrev_ofFn a_idx, ← hrev_ofFn b_idx]
  obtain ⟨inv_v, hinv_v, hNat⟩ := D_i.soc_Λ_natural
  have hinv_mem_X : ∀ x ∈ D_i.soc_Λ.transactionEnds P,
      inv_v x ∈ X ∧ D_i.η_Λ.vMap (inv_v x) = x := by
    intro x hx
    have hx_img : x ∈ D_i.η_Λ.vMap '' X := hEndsP ▸ hx
    obtain ⟨y, hyX, hyx⟩ := hx_img
    rcases hx with ⟨P₀, hP₀, z, hPath⟩
    obtain ⟨hinv_mem, hinv_eq⟩ := hinv_v x hPath.2.2.1
    have hy_eq : inv_v x = y :=
      D_i.η_Λ.bijOn_v.injOn hinv_mem.1 (hX_sub hyX).1 (hinv_eq.trans hyx.symm)
    exact ⟨hy_eq ▸ hyX, hinv_eq⟩
  let a_S : Fin φ → S := inv_v ∘ a'
  let b_S : Fin φ → S := inv_v ∘ b'
  have ha'_ends : ∀ j : Fin φ, a' j ∈ D_i.soc_Λ.transactionEnds P := by
    intro j
    exact ⟨P' j, hP_range ▸ mem_range_self (Fin.rev j), b' j, (hEnds_idx (Fin.rev j)).2.2⟩
  have hb'_ends : ∀ j : Fin φ, b' j ∈ D_i.soc_Λ.transactionEnds P := by
    intro j
    have hP_j := (hEnds_idx (Fin.rev j)).2.2
    exact ⟨P' j, hP_range ▸ mem_range_self (Fin.rev j), a' j,
      ⟨hP_j.1.symm, hP_j.2.1.symm, hP_j.2.2.2, hP_j.2.2.1⟩⟩
  have hmap_eq : (List.ofFn a' ++ List.ofFn b').map inv_v = List.ofFn a_S ++ List.ofFn b_S := by
    simp [List.map_ofFn, a_S, b_S, Function.comp_def]
  have hNodup_S : (List.ofFn a_S ++ List.ofFn b_S).Nodup := by
    rw [← hmap_eq]
    refine hcw'.1.map_on ?_
    intro x hx y hy hxy
    have hx_bar := hcw'.2.1 x hx
    have hy_bar := hcw'.2.1 y hy
    rw [← (hinv_v x hx_bar).2, ← (hinv_v y hy_bar).2, hxy]
  have hOrder_S : GM12.IsListedInOrderOn (subBd D_i.Λ) (List.ofFn a_S ++ List.ofFn b_S) := by
    rw [← hmap_eq]
    exact isListedInOrderOn_of_isClockwiseSeq hNat hcw' (by simp; omega)
  have h_ab_mem : ∀ j : Fin φ,
      a_S j ∈ (clearedSubdrawing H D_i.Λ).V ∩ subBd D_i.Λ ∧
      b_S j ∈ (clearedSubdrawing H D_i.Λ).V ∩ subBd D_i.Λ :=
    fun j => ⟨hX_sub (hinv_mem_X (a' j) (ha'_ends j)).1, hX_sub (hinv_mem_X (b' j) (hb'_ends j)).1⟩
  have h_paths : ∀ j : Fin φ,
      IsHPathWithEnds G D_i.η_Λ.imageGraph (P' j) (D_i.η_Λ.vMap (a_S j)) (D_i.η_Λ.vMap (b_S j)) :=
          by
    intro j
    dsimp only [a_S, b_S, Function.comp_apply]
    rw [(hinv_mem_X (a' j) (ha'_ends j)).2, (hinv_mem_X (b' j) (hb'_ends j)).2]
    exact hPathsP (P' j) (hP_range ▸ mem_range_self (Fin.rev j)) (a' j) (b' j)
      (hEnds_idx (Fin.rev j)).2.2
  have h_disj : Pairwise (fun j₁ j₂ => Disjoint V(P' j₁) V(P' j₂)) := by
    intro j₁ j₂ hj
    rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
    exact hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _)
      (fun hEq => hj (Fin.rev_injective (hP_inj hEq)))
  have h_free : IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁
      (θ - 4 * (3 * beta + 3) - 2) (range a_S ∪ range b_S) := by
    refine hFreeX.subset D_i.isCleared.hasMetric.1.2.1 ?_
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact (hinv_mem_X (a' j) (ha'_ends j)).1
    · exact (hinv_mem_X (b' j) (hb'_ends j)).1
  have hSpan_Λ : IsSigmaSpan G (clearedSubdrawing H D_i.Λ) D_i.η_Λ θ_star
      (θ - 4 * (3 * beta + 3) - 2) T_star D_i.T₁ := by
    have hEq : θ - 4 * (3 * beta + 3) - 2 = θ - (4 * (3 * beta + 3) + 2) := by omega
    exact hEq ▸ D_i.isRearranged.isSpan'
  exact PaperLib.GraphMinor.GM15.theorem_3_3_proof.{u, v, w} G (clearedSubdrawing H D_i.Λ) D_i.η_Λ
      θ_star (θ - 4 * (3 * beta + 3) - 2) φ
    T_star D_i.T₁ D_i.Λ P' a_S b_S hSpan_Λ D_i.mem_R_cleared D_i.isZone.isOArc_bd
    D_i.isCircuit_bd hφ3 hφ_le hNodup_S hOrder_S h_ab_mem h_paths h_disj h_free

/-- **Graph Minors XV, (7.9)** (page 143):
"If $\mathscr{P}$ is a crosscap transaction of cardinality $\phi$ then (S2) is true.*
*Proof.* This is immediate from (3.3)." -/
theorem Section7.theorem_7_9_proof
     :
    GM15Theorem79Statement.{u, v, w} := by
  have h33 : GM15Theorem33Statement.{u, v, w} := theorem_3_3_proof
  intro S _ _ α β G H η θ_star θ θ' π beta μ φ k T_star T d r S₀ α₀_disc α₀_pt i D_i P X
  exact _root_.PaperLib.GraphMinor.GM15.theorem_7_9_proof
    G H η θ_star θ θ' π beta μ φ k T_star T d r S₀ α₀_disc α₀_pt i D_i P X

/-- Extending `clearedSubdrawing H D_i.Λ` inside `D_i.Λ` as in `(3.4)` preserves the rearrangement
within `3 * beta + 3` of `r i` (`IsRearrangedWithin`). -/
theorem isRearrangedWithin_of_cleared_extension
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {G : Graph α β} {H H' : Drawing S} {η : SpanEmbedding H G} {η' : SpanEmbedding H' G}
    {θ_star θ θ' π beta μ k : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' : Set S → Set S → ℕ} {r : Fin k → Set S}
    {S₀ : Set (Society α β)} {α₀_disc : Society α β → Set S} {α₀_pt : α → S}
    {i : Fin k}
    (D_i : Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt i)
    (hSpan' : IsSigmaSpan G H' η' θ_star (θ - (4 * (3 * beta + 3) + 2)) T_star T')
    (hM' : HasTangleMetric H' (θ - (4 * (3 * beta + 3) + 2)) T' d')
    (hU_diff : H'.U \ D_i.Λ = (clearedSubdrawing H D_i.Λ).U)
    (hSub : (clearedSubdrawing H D_i.Λ).IsSubdrawing H')
    (hvMap : ∀ x ∈ (clearedSubdrawing H D_i.Λ).V, η'.vMap x = D_i.η_Λ.vMap x)
    (heMap : ∀ e ∈ (clearedSubdrawing H D_i.Λ).E, η'.eMap e = D_i.η_Λ.eMap e)
    (hInd : T' = GM10.inducedTangle H'.toHypergraph (clearedSubdrawing H D_i.Λ).toHypergraph
      D_i.T₁ (θ - (4 * (3 * beta + 3) + 2)))
    (hθ₁_ge : 2 ≤ θ - (4 * (3 * beta + 3) + 2)) :
    IsRearrangedWithin G H H' η η' θ_star θ (3 * beta + 3) T_star T T' d d' (r i) := by
  let H₁ := clearedSubdrawing H D_i.Λ
  let lam₁ := 3 * beta + 3
  let θ₁ := θ - (4 * lam₁ + 2)
  have hS : IsClosedSurface S :=
    ⟨D_i.isRearranged.isSpan.isSurface.1, D_i.isRearranged.isSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp D_i.isRearranged.isSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := D_i.isRearranged.isSpan.isConnected
  have hM₁ : HasTangleMetric H₁ θ₁ D_i.T₁ D_i.d₁ := D_i.isRearranged.isCompression.hasMetric'
  have hSubHyp : H₁.toHypergraph ≤ H'.toHypergraph := by
    refine ⟨hSub.1, hSub.2, fun e he₁ => ?_⟩
    ext v
    change (e ∈ H'.E ∧ v ∈ H'.V ∧ v ∈ closure e) ↔ (e ∈ H₁.E ∧ v ∈ H₁.V ∧ v ∈ closure e)
    constructor
    · rintro ⟨_, hv', hve⟩
      have hv_in : v ∈ closure e ∩ H'.V := ⟨hve, hv'⟩
      rw [← hSub.closure_inter_V he₁] at hv_in
      exact ⟨he₁, hv_in.2, hve⟩
    · rintro ⟨_, hv₁, hve⟩
      exact ⟨hSub.2 he₁, hSub.1 hv₁, hve⟩
  have hIndBySub : T' = GM12.inducedBySubgraph H'.toHypergraph H₁.toHypergraph θ₁ D_i.T₁ := by
    rw [hInd]
    ext ⟨A, B⟩
    constructor
    · rintro ⟨hsep, hord, ⟨C, D⟩, hCD, hCE⟩
      obtain ⟨hsep₁, hle₁⟩ := isSeparation_inter_subhypergraph hSubHyp hsep
      exact ⟨hsep, hord, GM10.theorem_2_9_proof hM₁.1.2.1 hCD hsep₁ (lt_of_le_of_lt hle₁ hord)
        (Or.inr (Or.inr ⟨hθ₁_ge, subset_of_eq hCE.symm⟩))⟩
    · rintro ⟨hsep, hord, hmem₁⟩
      exact ⟨hsep, hord, (A ∩ H₁.toHypergraph, B ∩ H₁.toHypergraph), hmem₁, rfl⟩
  have h77_ii := (PaperLib.GraphMinor.GM12.gm15_theorem_7_7.{w} H' H₁ θ₁ θ₁ T' D_i.T₁ d' D_i.d₁ hS
      hConn hM' hSub hM₁.1.1 le_rfl hM₁).2
    rfl hIndBySub
  refine ⟨D_i.isRearranged.z_mem, D_i.isRearranged.isSpan, hSpan', ?_, ?_, ?_, ?_⟩
  · intro a ha hlt
    have ha₁ : a ∈ H₁.A := D_i.isRearranged.atom_mem a ha hlt
    have ha_ne_Λ : a ≠ D_i.Λ := by
      intro hEq
      have hle := D_i.isZone.dist_le a ha (hEq ▸ subset_closure)
      omega
    rcases ha₁ with (⟨v, hv₁, rfl⟩ | he₁) | hr₁
    · exact Or.inl (Or.inl ⟨v, hSub.1 hv₁, rfl⟩)
    · exact Or.inl (Or.inr (hSub.2 he₁))
    · refine Or.inr ?_
      obtain ⟨x, hx⟩ := (hM₁.1.1.2 a hr₁).isPathConnected.nonempty
      have hx_not_Λ : x ∉ D_i.Λ := fun hxΛ =>
        ha_ne_Λ (region_eq_of_mem hr₁ D_i.mem_R_cleared hx hxΛ)
      have hx_not_U₁ : x ∉ H₁.U := region_subset hr₁ hx
      have hx_not_U' : x ∉ H'.U := fun hxU' => hx_not_U₁ (hU_diff ▸ ⟨hxU', hx_not_Λ⟩)
      refine (mem_R_iff H').mpr ⟨x, hx_not_U', subset_antisymm ?_ ?_⟩
      · refine (region_isPreconnected hr₁).subset_connectedComponentIn hx ?_
        intro y hy
        have hy_not_Λ : y ∉ D_i.Λ := fun hyΛ =>
          ha_ne_Λ (region_eq_of_mem hr₁ D_i.mem_R_cleared hy hyΛ)
        have hy_not_U₁ : y ∉ H₁.U := region_subset hr₁ hy
        exact ⟨mem_univ y, fun hyU' => hy_not_U₁ (hU_diff ▸ ⟨hyU', hy_not_Λ⟩)⟩
      · have hr_eq : connectedComponentIn (univ \ H₁.U) x = a := by
          obtain ⟨z₀, _, hz₀_eq⟩ := (mem_R_iff H₁).mp hr₁
          have hx_z₀ : x ∈ connectedComponentIn (univ \ H₁.U) z₀ := hz₀_eq ▸ hx
          exact (connectedComponentIn_eq hx_z₀).symm.trans hz₀_eq.symm
        rw [← hr_eq]
        refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn ⟨mem_univ x, hx_not_U'⟩) ?_
        exact (connectedComponentIn_subset _ _).trans fun y hy =>
          ⟨mem_univ y, fun hyU₁ => hy.2 (hSub.U_subset hyU₁)⟩
  · intro v hv hlt
    obtain ⟨hv₁, hv_eq⟩ := D_i.isRearranged.vMap_eq v hv hlt
    exact ⟨hSub.1 hv₁, (hvMap v hv₁).trans hv_eq⟩
  · intro e he hlt
    obtain ⟨he₁, he_eq⟩ := D_i.isRearranged.eMap_eq e he hlt
    exact ⟨hSub.2 he₁, (heMap e he₁).trans he_eq⟩
  · refine ⟨D_i.isRearranged.isCompression.lam_lt, D_i.isRearranged.isCompression.hasMetric, hM',
      fun σ₁ σ₂ => ?_⟩
    obtain ⟨a₁', ha₁', hσ₁'⟩ := exists_atom_of_point H' σ₁
    obtain ⟨a₂', ha₂', hσ₂'⟩ := exists_atom_of_point H' σ₂
    obtain ⟨a₁₁, ha₁₁, hσ₁₁⟩ := exists_atom_of_point H₁ σ₁
    obtain ⟨a₂₁, ha₂₁, hσ₂₁⟩ := exists_atom_of_point H₁ σ₂
    have hsub₁ := atom_subset_of_isSubdrawing hSub ha₁' ha₁₁ hσ₁' hσ₁₁
    have hsub₂ := atom_subset_of_isSubdrawing hSub ha₂' ha₂₁ hσ₂' hσ₂₁
    have hle_1_prime := h77_ii a₁' ha₁' a₂' ha₂' a₁₁ ha₁₁ a₂₁ ha₂₁ hsub₁ hsub₂
    have hle_H_1 := D_i.isRearranged.isCompression.dist_le σ₁ σ₂
    rw [pointDist_eq_of_mem_atom (d := D_i.d₁) ha₁₁ ha₂₁ hσ₁₁ hσ₂₁] at hle_H_1
    rw [pointDist_eq_of_mem_atom (d := d') ha₁' ha₂' hσ₁' hσ₂']
    omega

/-- Statement of Graph Minors XV, (7.10) (page 143):
"{P}$ is not a leap transaction of cardinality $\tau_1$." -/
def GM15Theorem710Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' lam π beta μ τ₁ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (S₀ : Set (Society α β)) (α₀_disc : Society α β → Set S) (α₀_pt : α → S)
    (i : Fin k)
    (D_i : Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt i)
    (P : Set (Graph α β)) (X : Set S),
    IsFlatSpan G H η θ_star θ lam μ T_star T →
    12 ≤ μ → Even μ → τ₁ = 4 + μ / 2 → 3 * beta + 3 ≤ lam →
    2 * τ₁ < θ - 4 * (3 * beta + 3) - 2 →
    D_i.soc_Λ.IsTransaction P →
    (∀ P₀ ∈ P, ∀ a b : α,
      D_i.soc_Λ.IsOmegaPathWithEnds P₀ a b →
      IsHPathWithEnds G D_i.η_Λ.imageGraph P₀ a b) →
    X ⊆ (clearedSubdrawing H D_i.Λ).V ∩ subBd D_i.Λ →
    D_i.soc_Λ.transactionEnds P = D_i.η_Λ.vMap '' X →
    IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁ (θ - 4 * (3 * beta + 3) - 2) X →
    P.ncard = τ₁ → ¬ D_i.soc_Λ.IsLeapTransaction P

/-- Graph Minors XV, (7.10), page 143: use the established (3.4) in the transaction argument. -/
theorem theorem_7_10_proof : GM15Theorem710Statement.{u, v, w} := by
  intro S _ _ α β G H η θ_star θ θ' lam π beta μ τ₁ k T_star T d r
    S₀ α₀_disc α₀_pt i D_i P X
    hFlat hμ12 hμ_even hτ₁_eq hlam_ge h2τ₁_lt hTransP hPathsP hX_sub hEndsP hFreeX hCardτ₁ hLeap
  rcases hLeap with ⟨A_f, B_f, _, p, hp3, P_idx, a_idx, b_idx, hP_inj, hP_range, hEnds_idx, hcw⟩
  have hp_eq : p = τ₁ := by
    rw [← hCardτ₁, ← hP_range, Set.ncard_range_of_injective hP_inj, Nat.card_fin]
  subst p
  let v_α : Fin (2 * τ₁) → α := fun m =>
    if hm1 : m.val < τ₁ then a_idx ⟨τ₁ - 1 - m.val, by omega⟩
    else if hm2 : m.val < 2 * τ₁ - 1 then b_idx ⟨m.val - τ₁ + 1, by omega⟩
    else b_idx ⟨0, by omega⟩
  have hofFn_v_α : List.ofFn v_α =
      (List.ofFn a_idx).reverse ++
        List.ofFn (fun j : Fin (τ₁ - 1) => b_idx ⟨j.val + 1, by omega⟩) ++
        [b_idx ⟨0, by omega⟩] := by
    apply List.ext_getElem (by simp; omega)
    intro m hm1 hm2
    simp only [List.length_ofFn] at hm1
    simp only [List.getElem_ofFn, v_α]
    split_ifs with h1 h2
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_reverse, List.length_ofFn, List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp
  have hcw' : D_i.soc_Λ.Ω.IsClockwiseSeq (List.ofFn v_α) := by rwa [hofFn_v_α]
  obtain ⟨inv_v, hinv_v, hNat⟩ := D_i.soc_Λ_natural
  have hinv_mem_X : ∀ x ∈ D_i.soc_Λ.transactionEnds P,
      inv_v x ∈ X ∧ D_i.η_Λ.vMap (inv_v x) = x := by
    intro x hx
    have hx_img : x ∈ D_i.η_Λ.vMap '' X := hEndsP ▸ hx
    obtain ⟨y, hyX, hyx⟩ := hx_img
    rcases hx with ⟨P₀, hP₀, z, hPath⟩
    obtain ⟨hinv_mem, hinv_eq⟩ := hinv_v x hPath.2.2.1
    have hy_eq : inv_v x = y :=
      D_i.η_Λ.bijOn_v.injOn hinv_mem.1 (hX_sub hyX).1 (hinv_eq.trans hyx.symm)
    exact ⟨hy_eq ▸ hyX, hinv_eq⟩
  have hv_α_ends : ∀ m : Fin (2 * τ₁), v_α m ∈ D_i.soc_Λ.transactionEnds P := by
    intro m
    dsimp only [v_α]
    split_ifs with h1 h2
    · let idx : Fin τ₁ := ⟨τ₁ - 1 - m.val, by omega⟩
      exact ⟨P_idx idx, hP_range ▸ mem_range_self idx, b_idx idx, (hEnds_idx idx).2.2⟩
    · let idx : Fin τ₁ := ⟨m.val - τ₁ + 1, by omega⟩
      have hP_idx := (hEnds_idx idx).2.2
      exact ⟨P_idx idx, hP_range ▸ mem_range_self idx, a_idx idx,
        ⟨hP_idx.1.symm, hP_idx.2.1.symm, hP_idx.2.2.2, hP_idx.2.2.1⟩⟩
    · let idx : Fin τ₁ := ⟨0, by omega⟩
      have hP_idx := (hEnds_idx idx).2.2
      exact ⟨P_idx idx, hP_range ▸ mem_range_self idx, a_idx idx,
        ⟨hP_idx.1.symm, hP_idx.2.1.symm, hP_idx.2.2.2, hP_idx.2.2.1⟩⟩
  let v_S : Fin (2 * τ₁) → S := inv_v ∘ v_α
  have hmap_eq : (List.ofFn v_α).map inv_v = List.ofFn v_S := by
    simp [List.map_ofFn, v_S, Function.comp_def]
  have hNodup_v : (List.ofFn v_S).Nodup := by
    rw [← hmap_eq]
    refine hcw'.1.map_on ?_
    intro x hx y hy hxy
    rw [← (hinv_v x (hcw'.2.1 x hx)).2, ← (hinv_v y (hcw'.2.1 y hy)).2, hxy]
  have hOrder_v : GM12.IsListedInOrderOn (subBd D_i.Λ) (List.ofFn v_S) := by
    rw [← hmap_eq]
    exact isListedInOrderOn_of_isClockwiseSeq hNat hcw' (by simp; omega)
  have hv_mem : ∀ m : Fin (2 * τ₁), v_S m ∈ (clearedSubdrawing H D_i.Λ).V ∩ subBd D_i.Λ :=
    fun m => hX_sub (hinv_mem_X (v_α m) (hv_α_ends m)).1
  have hv_free : IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁
      (θ - 4 * (3 * beta + 3) - 2) (range v_S) := by
    refine hFreeX.subset D_i.isCleared.hasMetric.1.2.1 ?_
    rintro _ ⟨m, rfl⟩
    exact (hinv_mem_X (v_α m) (hv_α_ends m)).1
  let P_sub : Fin (τ₁ - 1) → Graph α β := fun j => P_idx ⟨τ₁ - 1 - j.val, by omega⟩
  have hP_sub_paths : ∀ j : Fin (τ₁ - 1), ∃ i₁ i₂ : Fin (2 * τ₁),
      i₁.val = j.val ∧ i₂.val = 2 * τ₁ - 2 - j.val ∧
      IsHPathWithEnds G D_i.η_Λ.imageGraph (P_sub j)
        (D_i.η_Λ.vMap (v_S i₁)) (D_i.η_Λ.vMap (v_S i₂)) := by
    intro j
    let i₁ : Fin (2 * τ₁) := ⟨j.val, by omega⟩
    let i₂ : Fin (2 * τ₁) := ⟨2 * τ₁ - 2 - j.val, by omega⟩
    refine ⟨i₁, i₂, rfl, rfl, ?_⟩
    rw [show D_i.η_Λ.vMap (v_S i₁) = v_α i₁ from (hinv_mem_X (v_α i₁) (hv_α_ends i₁)).2,
      show D_i.η_Λ.vMap (v_S i₂) = v_α i₂ from (hinv_mem_X (v_α i₂) (hv_α_ends i₂)).2]
    have hi₁_eq : v_α i₁ = a_idx ⟨τ₁ - 1 - j.val, by omega⟩ := by
      dsimp only [v_α, i₁]
      split_ifs with h1 h2 <;> try omega
      rfl
    have hi₂_eq : v_α i₂ = b_idx ⟨τ₁ - 1 - j.val, by omega⟩ := by
      dsimp only [v_α, i₂]
      split_ifs with h1 h2 <;> try omega
      congr 1; ext; dsimp; omega
    rw [hi₁_eq, hi₂_eq]
    exact hPathsP (P_sub j) (hP_range ▸ mem_range_self _) _ _ (hEnds_idx _).2.2
  have hP_sub_disj : Pairwise (fun j₁ j₂ => Disjoint V(P_sub j₁) V(P_sub j₂)) := by
    intro j₁ j₂ hj
    rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
    refine hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _) (fun hEq => hj ?_)
    have hidx := congrArg Fin.val (hP_inj hEq)
    dsimp only at hidx
    ext
    omega
  let i_k : Fin (2 * τ₁) := ⟨τ₁ - 1, by omega⟩
  let i_last : Fin (2 * τ₁) := ⟨2 * τ₁ - 1, by omega⟩
  have hEq_θ₁ : θ - 4 * (3 * beta + 3) - 2 = θ - (4 * (3 * beta + 3) + 2) := by omega
  have hSpan_Λ : IsSigmaSpan G (clearedSubdrawing H D_i.Λ) D_i.η_Λ θ_star
      (θ - 4 * (3 * beta + 3) - 2) T_star D_i.T₁ := hEq_θ₁ ▸ D_i.isRearranged.isSpan'
  have hM_Λ : HasTangleMetric (clearedSubdrawing H D_i.Λ)
      (θ - 4 * (3 * beta + 3) - 2) D_i.T₁ D_i.d₁ :=
    hEq_θ₁ ▸ D_i.isRearranged.isCompression.hasMetric'
  obtain ⟨H', η', T', d', r₁, r₂, hSpan', hM', _, _, _, _, _, hU_diff, hSub, hvMap, heMap,
      hImg, hInd, _, _, _, _, _, _, _, _, _, _, hdist_v⟩ :=
    PaperLib.GraphMinor.GM15.theorem_3_4_drawn.{u, v, w} G (clearedSubdrawing H D_i.Λ) D_i.η_Λ
        θ_star (θ - 4 * (3 * beta + 3) - 2) τ₁
      T_star D_i.T₁ D_i.d₁ D_i.Λ v_S P_sub i_k i_last
      hSpan_Λ hM_Λ D_i.mem_R_cleared D_i.isZone.isOArc_bd D_i.isCircuit_bd
      hp3 hNodup_v hOrder_v hv_mem hv_free hP_sub_paths hP_sub_disj rfl rfl
  rw [hEq_θ₁] at hSpan' hM' hInd
  have hRearr' : IsRearrangedWithin G H H' η η' θ_star θ (3 * beta + 3) T_star T T' d d' (r i) :=
    isRearrangedWithin_of_cleared_extension D_i hSpan' hM' hU_diff hSub hvMap heMap hInd
      (by omega)
  -- `P_last = P_idx ⟨0, _⟩` is an `η'(H')`-path in `G` with ends `η'(v_S i_k)` and `η'(v_S
  -- i_last)`.
  let P_last := P_idx ⟨0, by omega⟩
  have hP_last_H₁ : IsHPathWithEnds G D_i.η_Λ.imageGraph P_last
      (D_i.η_Λ.vMap (v_S i_k)) (D_i.η_Λ.vMap (v_S i_last)) := by
    rw [show D_i.η_Λ.vMap (v_S i_k) = v_α i_k from (hinv_mem_X (v_α i_k) (hv_α_ends i_k)).2,
      show D_i.η_Λ.vMap (v_S i_last) = v_α i_last from (hinv_mem_X (v_α i_last)
          (hv_α_ends i_last)).2]
    have hik_eq : v_α i_k = a_idx ⟨0, by omega⟩ := by
      dsimp only [v_α, i_k]
      split_ifs with h1 h2 <;> try omega
      congr 1; ext; dsimp; omega
    have hil_eq : v_α i_last = b_idx ⟨0, by omega⟩ := by
      dsimp only [v_α, i_last]
      split_ifs with h1 h2 <;> try omega
      rfl
    rw [hik_eq, hil_eq]
    exact hPathsP P_last (hP_range ▸ mem_range_self _) _ _ (hEnds_idx ⟨0, by omega⟩).2.2
  have hDisj_last_sub : ∀ j : Fin (τ₁ - 1), Disjoint V(P_last) V(P_sub j) := by
    intro j
    rcases hTransP with ⟨_, _, ⟨_, hDisjP⟩, _, _⟩
    refine hDisjP (hP_range ▸ mem_range_self _) (hP_range ▸ mem_range_self _) (fun hEq => ?_)
    have hidx := congrArg Fin.val (hP_inj hEq)
    dsimp only at hidx
    omega
  have hv_k_eq : η'.vMap (v_S i_k) = D_i.η_Λ.vMap (v_S i_k) := hvMap _ (hv_mem i_k).1
  have hv_last_eq : η'.vMap (v_S i_last) = D_i.η_Λ.vMap (v_S i_last) := hvMap _ (hv_mem i_last).1
  have hP_last_H' : IsHPathWithEnds G η'.imageGraph P_last
      (η'.vMap (v_S i_k)) (η'.vMap (v_S i_last)) := by
    rw [hv_k_eq, hv_last_eq]
    refine ⟨η'.imageGraph_le, hP_last_H₁.2.1, hP_last_H₁.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [hImg, vertexSet_subgraphUnion]
      exact Or.inl hP_last_H₁.2.2.2.1
    · rw [hImg, vertexSet_subgraphUnion]
      exact Or.inl hP_last_H₁.2.2.2.2.1
    · rw [hImg, vertexSet_subgraphUnion, inter_union_distrib_left, hP_last_H₁.2.2.2.2.2.1]
      have hEmp : V(P_last) ∩ V(subgraphSUnion G (range P_sub)) = ∅ := by
        rw [vertexSet_subgraphSUnion]
        ext x
        simp only [mem_inter_iff, mem_iUnion, mem_empty_iff_false, iff_false,
          not_and, not_exists]
        rintro hx Q ⟨j, rfl⟩ hxj
        exact Set.disjoint_left.mp (hDisj_last_sub j) hx hxj
      rw [hEmp, union_empty]
    · have hSub_le_mem : ∀ Q ∈ range P_sub, Q ≤ G := by
        rintro _ ⟨j, rfl⟩
        exact (hP_sub_paths j).choose_spec.choose_spec.2.2.2.1.le
      have hSub_le : subgraphSUnion G (range P_sub) ≤ G := subgraphSUnion_le hSub_le_mem
      rw [hImg, edgeSet_subgraphUnion D_i.η_Λ.imageGraph_le hSub_le, disjoint_union_right]
      refine ⟨hP_last_H₁.2.2.2.2.2.2, ?_⟩
      rw [edgeSet_subgraphSUnion hSub_le_mem]
      refine Set.disjoint_left.mpr fun e heL heSub => ?_
      simp only [mem_iUnion] at heSub
      obtain ⟨_, ⟨j, rfl⟩, hej⟩ := heSub
      obtain ⟨u, w, hlinkL⟩ := exists_isLink_of_mem_edgeSet heL
      obtain ⟨u', w', hlinkj⟩ := exists_isLink_of_mem_edgeSet hej
      have hlinkG_L : G.IsLink e u w := hlinkL.mono hP_last_H₁.2.1.le
      have hlinkG_j : G.IsLink e u' w' :=
        hlinkj.mono (hP_sub_paths j).choose_spec.choose_spec.2.2.2.1.le
      have hu_eq : u = u' ∨ u = w' := G.eq_or_eq_of_isLink_of_isLink hlinkG_L hlinkG_j
      rcases hu_eq with rfl | rfl
      · exact Set.disjoint_left.mp (hDisj_last_sub j) hlinkL.left_mem hlinkj.left_mem
      · exact Set.disjoint_left.mp (hDisj_last_sub j) hlinkL.left_mem hlinkj.right_mem
  have hStep' : IsMuSteppedSpan G H' η' d' μ := by
    have hμ_eq : 2 * τ₁ - 8 = μ := by
      rcases hμ_even with ⟨m, rfl⟩
      omega
    exact ⟨P_last, v_S i_k, v_S i_last, hSub.1 (hv_mem i_k).1, hSub.1 (hv_mem i_last).1,
      hP_last_H', hμ_eq ▸ hdist_v⟩
  have hord := hFlat.order_ge
  have hFlat_beta : IsFlatSpan G H η θ_star θ (3 * beta + 3) μ T_star (GM10.truncation T θ) :=
    theorem_5_1_proof G H η θ_star θ θ lam (3 * beta + 3) μ μ T_star T
      hFlat hlam_ge le_rfl (by omega) le_rfl (by omega) (fun _ => by omega) (by omega)
  have hTrunc_eq : GM10.truncation T θ = T := by
    ext ⟨A, B⟩
    exact ⟨fun h => h.1, fun h => ⟨h, hFlat.isSpan.isControlling.isTangle_H.order_lt h⟩⟩
  rw [hTrunc_eq] at hFlat_beta
  exact hFlat_beta.no_stepped_rearrangement hRearr' hStep'

/-- **Graph Minors XV, (7.10)** (page 143):
"{P}$ is not a leap transaction of cardinality $\tau_1$."
Proved from `(3.4)` (`theorem_3_4_proof`) and `(5.1)` (`theorem_5_1_proof`). -/
theorem Section7.theorem_7_10_proof
     :
    GM15Theorem710Statement.{u, v, w} := by
  have h34 : GM15Theorem34Statement.{u, v, w} := theorem_3_4_proof
  intro S _ _ α β G H η θ_star θ θ' lam π beta μ τ₁ k T_star T d r S₀ α₀_disc α₀_pt i D_i P X
  exact _root_.PaperLib.GraphMinor.GM15.theorem_7_10_proof
    G H η θ_star θ θ' lam π beta μ τ₁ k T_star T d r S₀ α₀_disc α₀_pt i D_i P X

/-- Statement of Graph Minors XV, (7.11) (page 143):
"If $\mathscr{P}$ is a doublecross transaction of cardinality $\tau_2$ then (S1) holds."
(In Claim `(1)` on page 143, `(3.4)` is applied with `k - 1 = τ₂ - 4` paths, that is, `k = τ₂ - 3`,
which yields `d'(s₁, s₂) ≥ 2k - 6 = 2(τ₂ - 3) - 6 = 2τ₂ - 12` rather than `2τ₂ - 6`; accordingly we
take `τ₂ = 6 + θ' / 2` rather than `3 + θ' / 2`. See the correction to the proof of (7.11) in
`corrections/GM15.md`.) -/
def GM15Theorem711Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ θ' lam lam' π beta μ τ₂ k : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (r : Fin k → Set S)
    (S₀ : Set (Society α β)) (α₀_disc : Society α β → Set S) (α₀_pt : α → S)
    (i : Fin k)
    (D_i : Section75EyeData G H η θ_star θ θ' π beta μ T_star T d r S₀ α₀_disc α₀_pt i)
    (P : Set (Graph α β)) (X : Set S),
    IsFlatSpan G H η θ_star θ lam μ T_star T →
    HasTangleMetric H θ T d →
    2 ≤ μ → 4 ≤ lam' → 4 * lam' + μ + 2 ≤ θ' → Even θ' → τ₂ = 6 + θ' / 2 →
    6 * (3 * beta + 3) + 5 * lam' + 3 * μ + 4 ≤ lam →
    θ' + 13 * μ + 14 ≤ beta →
    100 * beta ≤ θ →
    Injective r →
    (∀ j : Fin k, IsDrawingEye G H η θ T (r j)) →
    (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → d (r j₁) (r j₂) = θ) →
    D_i.soc_Λ.IsTransaction P →
    (∀ P₀ ∈ P, ∀ a b : α,
      D_i.soc_Λ.IsOmegaPathWithEnds P₀ a b →
      IsHPathWithEnds G D_i.η_Λ.imageGraph P₀ a b) →
    X ⊆ (clearedSubdrawing H D_i.Λ).V ∩ subBd D_i.Λ →
    D_i.soc_Λ.transactionEnds P = D_i.η_Λ.vMap '' X →
    IsFreeSet (clearedSubdrawing H D_i.Λ).toHypergraph D_i.T₁ (θ - 4 * (3 * beta + 3) - 2) X →
    P.ncard = τ₂ → D_i.soc_Λ.IsDoublecrossTransaction P →
    Section7S1 S G θ_star T_star k μ lam' θ'

/-- Any order-preserving sublist of a list in order on `F` is also in order on `F`. -/
theorem isListedInOrderOn_of_strictMono
    {S : Type w} [TopologicalSpace S] {F : Set S} {n m : ℕ}
    {w : Fin n → S} {f : Fin m → Fin n}
    (hm : 0 < m) (hf : StrictMono f)
    (hOrder : GM12.IsListedInOrderOn F (List.ofFn w)) :
    GM12.IsListedInOrderOn F (List.ofFn (w ∘ f)) := by
  rcases hOrder with ⟨φ, t, ht_mono, ht_lt, ht_eq⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  let t' : ℕ → ℝ := fun i =>
    if hi : i < m then t (f ⟨i, hi⟩).val else t 0 + 2 * Real.pi + i
  have ht'0 : t' 0 = t (f ⟨0, hm⟩).val := by dsimp only [t']; split_ifs; rfl
  have ht0_le : t 0 ≤ t (f ⟨0, hm⟩).val := ht_mono.monotone (Nat.zero_le _)
  refine ⟨φ, t', ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j < m
    · have hi : i < m := hij.trans hj
      have hi_eq : t' i = t (f ⟨i, hi⟩).val := by dsimp only [t']; split_ifs; rfl
      have hj_eq : t' j = t (f ⟨j, hj⟩).val := by dsimp only [t']; split_ifs; rfl
      rw [hi_eq, hj_eq]
      exact ht_mono (hf hij)
    · by_cases hi : i < m
      · have hi_eq : t' i = t (f ⟨i, hi⟩).val := by dsimp only [t']; split_ifs; rfl
        have hj_eq : t' j = t 0 + 2 * Real.pi + j := by dsimp only [t']; split_ifs; rfl
        have hlt := ht_lt (f ⟨i, hi⟩).val (by simp)
        have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      · have hi_eq : t' i = t 0 + 2 * Real.pi + i := by dsimp only [t']; split_ifs; rfl
        have hj_eq : t' j = t 0 + 2 * Real.pi + j := by dsimp only [t']; split_ifs; rfl
        have hij_cast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        linarith
  · intro i hi
    rw [List.length_ofFn] at hi
    have hi_eq : t' i = t (f ⟨i, hi⟩).val := by dsimp only [t']; split_ifs; rfl
    have hlt := ht_lt (f ⟨i, hi⟩).val (by simp)
    linarith
  · intro i hi
    have hi' : i < m := by simpa using hi
    have hi_eq : t' i = t (f ⟨i, hi'⟩).val := by dsimp only [t']; split_ifs; rfl
    rw [hi_eq]
    have h := ht_eq (f ⟨i, hi'⟩).val (by simp)
    simpa using h

end PaperLib.GraphMinor.GM15
end
