/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Cited
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S12
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.CitedResults
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialExists
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialFacts
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S1b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S4
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S711Cited
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S3
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Epstein
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S710
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM12.S77

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.S4Part1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14
universe u v w

/-- If `G' ≤ G` and `T'` is a tangle of order `θ` in `G'`, then `inducedBySubgraph G G' θ T'` is a
tangle of order `θ` in `G` (Graph Minors XII, Section 4, page 248). -/
theorem isTangle_inducedBySubgraph {α β : Type*} {G G' : Hypergraph α β} {θ : ℕ}
    {T' : Set (Hypergraph α β × Hypergraph α β)}
    (hSub : G' ≤ G) (hT' : IsTangle G' θ T') :
    IsTangle G θ (GM12.inducedBySubgraph G G' θ T') where
  one_le := hT'.one_le
  isSeparation _ _ h := h.1
  order_lt _ _ h := h.2.1
  axiom1 {A B} hsep hord := by
    obtain ⟨hsep', hle⟩ := isSeparation_inter_subhypergraph hSub hsep
    have hord' : separationOrder (A ∩ G') (B ∩ G') < θ := lt_of_le_of_lt hle hord
    rcases hT'.axiom1 hsep' hord' with h1 | h2
    · exact Or.inl ⟨hsep, hord, h1⟩
    · exact Or.inr ⟨hsep.symm, by rwa [separationOrder_comm], h2⟩
  axiom2 {A₁ B₁ A₂ B₂ A₃ B₃} h1 h2 h3 hcov := by
    apply hT'.axiom2 h1.2.2 h2.2.2 h3.2.2
    have hle1 : A₁ ∩ G' ≤ G' := inter_le_right h1.1.left_le hSub
    have hle2 : A₂ ∩ G' ≤ G' := inter_le_right h2.1.left_le hSub
    have hle3 : A₃ ∩ G' ≤ G' := inter_le_right h3.1.left_le hSub
    have hleU : (A₁ ∩ G') ∪ (A₂ ∩ G') ∪ (A₃ ∩ G') ≤ G' :=
      union_le (union_le hle1 hle2) hle3
    refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq hleU le_rfl ?_ ?_
    · ext x
      change (x ∈ (A₁.vertexSet ∩ G'.vertexSet) ∪ (A₂.vertexSet ∩ G'.vertexSet) ∪
        (A₃.vertexSet ∩ G'.vertexSet)) ↔ x ∈ G'.vertexSet
      have hV : A₁.vertexSet ∪ A₂.vertexSet ∪ A₃.vertexSet = G.vertexSet :=
        congrArg Hypergraph.vertexSet hcov
      constructor
      · rintro ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩) <;> exact hx
      · intro hx
        have hxG : x ∈ A₁.vertexSet ∪ A₂.vertexSet ∪ A₃.vertexSet :=
          hV.symm ▸ hSub.vertexSet_subset hx
        rcases hxG with (hx1 | hx2) | hx3
        · exact Or.inl (Or.inl ⟨hx1, hx⟩)
        · exact Or.inl (Or.inr ⟨hx2, hx⟩)
        · exact Or.inr ⟨hx3, hx⟩
    · ext e
      change (e ∈ (A₁.edgeSet ∩ G'.edgeSet) ∪ (A₂.edgeSet ∩ G'.edgeSet) ∪
        (A₃.edgeSet ∩ G'.edgeSet)) ↔ e ∈ G'.edgeSet
      have hE : A₁.edgeSet ∪ A₂.edgeSet ∪ A₃.edgeSet = G.edgeSet :=
        congrArg Hypergraph.edgeSet hcov
      constructor
      · rintro ((⟨_, he⟩ | ⟨_, he⟩) | ⟨_, he⟩) <;> exact he
      · intro he
        have heG : e ∈ A₁.edgeSet ∪ A₂.edgeSet ∪ A₃.edgeSet :=
          hE.symm ▸ hSub.edgeSet_subset he
        rcases heG with (he1 | he2) | he3
        · exact Or.inl (Or.inl ⟨he1, he⟩)
        · exact Or.inl (Or.inr ⟨he2, he⟩)
        · exact Or.inr ⟨he3, he⟩
  axiom3 {A B} hAB hV := by
    apply hT'.axiom3 hAB.2.2
    change A.vertexSet ∩ G'.vertexSet = G'.vertexSet
    rw [hV, Set.inter_eq_right.mpr hSub.vertexSet_subset]

/-- For a closed set `D ⊆ Σ`, `(PaintingOrDrawing.drawing H').inter D ≤ H'.toHypergraph`. -/
@[nolint unusedArguments] private theorem drawing_inter_le {S : Type w} [TopologicalSpace S]
    [T2Space S]
    (H' : Drawing S) {D : Set S} (hD : IsClosed D) :
    (PaintingOrDrawing.drawing H').inter D ≤ H'.toHypergraph := by
  refine ⟨inter_subset_left, fun _ h => h.1, fun e he => ?_⟩
  ext v
  change (e ∈ H'.E ∧ v ∈ H'.V ∧ v ∈ closure e) ↔
    (e ∈ H'.E ∧ v ∈ H'.V ∧ v ∈ closure e) ∧ e ⊆ D ∧ v ∈ D
  exact ⟨fun h => ⟨h, he.2, hD.closure_subset_iff.mpr he.2 h.2.2⟩, fun h => h.1⟩

/-- If `H₀` is a subdrawing of `H'` and `T₀` is a respectful tangle of order `θ'` in `H₀`, then
`inducedBySubgraph H'.toHypergraph H₀.toHypergraph θ' T₀` is respectful in `H'`. -/
private theorem isRespectful_inducedBySubgraph {S : Type w} [TopologicalSpace S] [T2Space S]
    {H₀ H' : Drawing S} {θ' : ℕ}
    {T₀ : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hSub : H₀.IsSubdrawing H')
    (hResp₀ : (PaintingOrDrawing.drawing H₀).IsRespectful θ' T₀) :
    (PaintingOrDrawing.drawing H').IsRespectful θ'
      (GM12.inducedBySubgraph H'.toHypergraph H₀.toHypergraph θ' T₀) := by
  refine ⟨hResp₀.1, fun F hF hNorm' hcard' => ?_⟩
  have hNorm₀ : (PaintingOrDrawing.drawing H₀).IsNormal F :=
    fun x ⟨hxF, hxU⟩ => by
      have hxU' : x ∈ H₀.U := hxU
      rcases H₀.U_eq ▸ hxU' with hxV | hxE
      · exact hxV
      · obtain ⟨e, he₀, hxe⟩ := mem_iUnion₂.mp hxE
        by_cases hxV₀ : x ∈ H₀.V
        · exact hxV₀
        · have hxe_in : x ∈ e := by rw [← H₀.closure_diff_V he₀]; exact ⟨hxe, hxV₀⟩
          have he' : e ∈ H'.E := hSub.2 he₀
          have hxV' : x ∈ H'.V := hNorm' ⟨hxF, (he'.2.1 hxe_in).1⟩
          exact False.elim ((he'.2.1 hxe_in).2 hxV')
  have hcard₀ : (F ∩ H₀.V).ncard < θ' :=
    lt_of_le_of_lt
      (Set.ncard_le_ncard (inter_subset_inter_right F hSub.1)
          (H'.finite_V.subset inter_subset_right))
      hcard'
  obtain ⟨Δ, hΔ, hbd, hmem₀⟩ := hResp₀.2 F hF hNorm₀ hcard₀
  refine ⟨Δ, hΔ, hbd, ?_, ?_, ?_⟩
  · have hAl : (PaintingOrDrawing.drawing H').inter Δ ≤ H'.toHypergraph :=
      drawing_inter_le H' hΔ.isClosed
    have hBl : (PaintingOrDrawing.drawing H').interOutside Δ ≤ H'.toHypergraph :=
      drawing_inter_le H' isClosed_closure
    refine (isSeparation_iff_of_le hAl hBl).mpr ⟨?_, ?_, ?_⟩
    · ext x
      change (x ∈ H'.V ∩ Δ ∨ x ∈ H'.V ∩ closure (univ \ Δ)) ↔ x ∈ H'.V
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hxΔ : x ∈ Δ
        · exact Or.inl ⟨hx, hxΔ⟩
        · exact Or.inr ⟨hx, subset_closure ⟨mem_univ x, hxΔ⟩⟩
    · ext e
      change (e ∈ {e ∈ H'.E | e ⊆ Δ} ∨ e ∈ {e ∈ H'.E | e ⊆ closure (univ \ Δ)}) ↔ e ∈ H'.E
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        obtain ⟨x, hxe⟩ := he.1
        have he_pre : IsPreconnected e :=
          (GM14.PaintingOrDrawing.edge_props (Γ := PaintingOrDrawing.drawing H') he).1
        have hdisF : Disjoint e (frontier Δ) := by
          rw [GM11.subBd_eq_frontier' Δ, hbd]
          exact disjoint_left.mpr fun y hye hyF =>
            (he.2.1 hye).2 (hNorm' ⟨hyF, (he.2.1 hye).1⟩)
        by_cases hxΔ : x ∈ Δ
        · exact Or.inl ⟨he, GM14.subset_of_disjoint_frontier
            he_pre hΔ.isClosed hdisF hxe hxΔ⟩
        · have hdisF' : Disjoint e (frontier (closure (univ \ Δ))) := by
            refine Disjoint.mono_right ?_ hdisF
            intro y hy
            have hy1 : y ∈ frontier (univ \ Δ) := frontier_closure_subset hy
            rwa [← compl_eq_univ_sdiff, frontier_compl] at hy1
          exact Or.inr ⟨he, GM14.subset_of_disjoint_frontier
            he_pre isClosed_closure hdisF' hxe (subset_closure ⟨mem_univ x, hxΔ⟩)⟩
    · ext e
      change (e ∈ {e ∈ H'.E | e ⊆ Δ} ∧ e ∈ {e ∈ H'.E | e ⊆ closure (univ \ Δ)}) ↔ e ∈
          (∅ : Set (Set S))
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨⟨he, heΔ⟩, ⟨_, heOut⟩⟩
      obtain ⟨x, hxe⟩ := he.1
      have hxF : x ∈ F := by
        rw [← hbd, GM11.subBd_eq_frontier]
        rw [frontier_eq_closure_inter_closure, compl_eq_univ_sdiff]
        exact ⟨subset_closure (heΔ hxe), heOut hxe⟩
      exact (he.2.1 hxe).2 (hNorm' ⟨hxF, (he.2.1 hxe).1⟩)
  · have hsub : (((PaintingOrDrawing.drawing H').inter Δ) ∩
        ((PaintingOrDrawing.drawing H').interOutside Δ)).vertexSet ⊆ F ∩ H'.V := by
      rintro x ⟨⟨hxV, hxΔ⟩, ⟨_, hxOut⟩⟩
      refine ⟨?_, hxV⟩
      rw [← hbd, GM11.subBd_eq_frontier, frontier_eq_closure_inter_closure, compl_eq_univ_sdiff]
      exact ⟨subset_closure hxΔ, hxOut⟩
    exact lt_of_le_of_lt (Set.ncard_le_ncard hsub (H'.finite_V.subset inter_subset_right)) hcard'
  · have hSubHyp : H₀.toHypergraph ≤ H'.toHypergraph := by
      refine ⟨hSub.1, hSub.2, fun e he₀ => ?_⟩
      ext v
      change (e ∈ H'.E ∧ v ∈ H'.V ∧ v ∈ closure e) ↔ (e ∈ H₀.E ∧ v ∈ H₀.V ∧ v ∈ closure e)
      constructor
      · rintro ⟨_, hv', hve⟩
        refine ⟨he₀, ?_, hve⟩
        have hv_in : v ∈ closure e ∩ H'.V := ⟨hve, hv'⟩
        rw [← hSub.closure_inter_V he₀] at hv_in
        exact hv_in.2
      · rintro ⟨_, hv₀, hve⟩
        exact ⟨hSub.2 he₀, hSub.1 hv₀, hve⟩
    have h1 : (PaintingOrDrawing.drawing H').inter Δ ∩ H₀.toHypergraph =
        (PaintingOrDrawing.drawing H₀).inter Δ := by
      refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
        (inter_le_right (drawing_inter_le H' hΔ.isClosed) hSubHyp)
        (drawing_inter_le H₀ hΔ.isClosed) ?_ ?_
      · change (H'.V ∩ Δ) ∩ H₀.V = H₀.V ∩ Δ
        ext x
        exact ⟨fun ⟨⟨_, hxΔ⟩, hx₀⟩ => ⟨hx₀, hxΔ⟩, fun ⟨hx₀, hxΔ⟩ => ⟨⟨hSub.1 hx₀, hxΔ⟩, hx₀⟩⟩
      · change {e ∈ H'.E | e ⊆ Δ} ∩ H₀.E = {e ∈ H₀.E | e ⊆ Δ}
        ext e
        exact ⟨fun ⟨⟨_, heΔ⟩, he₀⟩ => ⟨he₀, heΔ⟩, fun ⟨he₀, heΔ⟩ => ⟨⟨hSub.2 he₀, heΔ⟩, he₀⟩⟩
    have h2 : (PaintingOrDrawing.drawing H').interOutside Δ ∩ H₀.toHypergraph =
        (PaintingOrDrawing.drawing H₀).interOutside Δ := by
      refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
        (inter_le_right (drawing_inter_le H' isClosed_closure) hSubHyp)
        (drawing_inter_le H₀ isClosed_closure) ?_ ?_
      · change (H'.V ∩ closure (univ \ Δ)) ∩ H₀.V = H₀.V ∩ closure (univ \ Δ)
        ext x
        exact ⟨fun ⟨⟨_, hxΔ⟩, hx₀⟩ => ⟨hx₀, hxΔ⟩, fun ⟨hx₀, hxΔ⟩ => ⟨⟨hSub.1 hx₀, hxΔ⟩, hx₀⟩⟩
      · change {e ∈ H'.E | e ⊆ closure (univ \ Δ)} ∩ H₀.E = {e ∈ H₀.E | e ⊆ closure (univ \ Δ)}
        ext e
        exact ⟨fun ⟨⟨_, heΔ⟩, he₀⟩ => ⟨he₀, heΔ⟩, fun ⟨he₀, heΔ⟩ => ⟨⟨hSub.2 he₀, heΔ⟩, he₀⟩⟩
    rwa [h1, h2]

/-- For `H₀ = H.span ∅ E'` with `H₀.IsSubdrawing H'` and `IsTangle H₀.toHypergraph θ' T₀`, the
edge-based `GM10.inducedTangle` coincides with `GM12.inducedBySubgraph`. -/
theorem inducedTangle_eq_inducedBySubgraph_of_span_empty
    {S : Type w} [TopologicalSpace S] [T2Space S]
    {H H₀ H' : Drawing S} {E' : Set (Set S)} {θ' : ℕ}
    {T₀ : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hH₀ : H₀ = H.span ∅ E') (hSub : H₀.IsSubdrawing H')
    (hT₀ : IsTangle H₀.toHypergraph θ' T₀) :
    GM10.inducedTangle H'.toHypergraph H₀.toHypergraph T₀ θ' =
      GM12.inducedBySubgraph H'.toHypergraph H₀.toHypergraph θ' T₀ := by
  have hSubHyp : H₀.toHypergraph ≤ H'.toHypergraph := by
    refine ⟨hSub.1, hSub.2, fun e he₀ => ?_⟩
    ext v
    change (e ∈ H'.E ∧ v ∈ H'.V ∧ v ∈ closure e) ↔ (e ∈ H₀.E ∧ v ∈ H₀.V ∧ v ∈ closure e)
    constructor
    · rintro ⟨_, hv', hve⟩
      refine ⟨he₀, ?_, hve⟩
      have hv_in : v ∈ closure e ∩ H'.V := ⟨hve, hv'⟩
      rw [← hSub.closure_inter_V he₀] at hv_in
      exact hv_in.2
    · rintro ⟨_, hv₀, hve⟩
      exact ⟨hSub.2 he₀, hSub.1 hv₀, hve⟩
  ext ⟨A, B⟩
  constructor
  · rintro ⟨hsep, hord, ⟨C, D⟩, hCD, hCE⟩
    change H'.toHypergraph.IsSeparation A B at hsep
    change separationOrder A B < θ' at hord
    change C.edgeSet = A.edgeSet ∩ H₀.E at hCE
    refine ⟨hsep, hord, ?_⟩
    obtain ⟨hsep₀, hle₀⟩ := isSeparation_inter_subhypergraph hSubHyp hsep
    have hord₀ : separationOrder (A ∩ H₀.toHypergraph) (B ∩ H₀.toHypergraph) < θ' :=
      lt_of_le_of_lt hle₀ hord
    by_cases hθ2 : 2 ≤ θ'
    · exact GM10.theorem_2_9_proof hT₀ hCD hsep₀ hord₀
        (Or.inr (Or.inr ⟨hθ2, subset_of_eq hCE.symm⟩))
    · refine GM10.theorem_2_9_proof hT₀ hCD hsep₀ hord₀ (Or.inr (Or.inl ?_))
      rintro v ⟨hvA, hv₀⟩
      have hv_span : v ∈ (H.span ∅ E').V := hH₀ ▸ hv₀
      rcases hv_span with ⟨h, _⟩ | hv_edges
      · exact False.elim h
      · obtain ⟨e, he_mem, hve_cl, hvH⟩ := mem_iUnion₂.mp hv_edges
        have he₀ : e ∈ H₀.E := by rw [hH₀, H.span_E]; exact he_mem
        have he' : e ∈ H'.E := hSub.2 he₀
        have hinc' : H'.toHypergraph.Inc e v := ⟨he', hSub.1 hv₀, hve_cl⟩
        have he_not_B : e ∉ B.edgeSet := by
          intro heB
          have hvB_ends : v ∈ B.ends e := by
            rw [← hsep.right_le.ends_eq e heB]
            exact hinc'
          have hvB : v ∈ B.vertexSet := B.vertex_mem_of_inc hvB_ends
          have hmem_inter : v ∈ (A ∩ B).vertexSet := ⟨hvA, hvB⟩
          have hpos : 0 < separationOrder A B :=
            (Set.ncard_pos ((H'.finite_V.subset hsep.left_le.vertexSet_subset).subset
              Set.inter_subset_left)).mpr ⟨v, hmem_inter⟩
          have := hT₀.one_le
          omega
        have heA : e ∈ A.edgeSet := by
          have he_union : e ∈ A.edgeSet ∪ B.edgeSet := hsep.edgeSet_union.symm ▸ he'
          exact he_union.resolve_right he_not_B
        have heC : e ∈ C.edgeSet := by
          rw [hCE]
          exact ⟨heA, he₀⟩
        have hinc₀ : H₀.toHypergraph.Inc e v := ⟨he₀, hv₀, hve_cl⟩
        have hvC_ends : v ∈ C.ends e := by
          rw [← (hT₀.isSeparation hCD).left_le.ends_eq e heC]
          exact hinc₀
        exact C.vertex_mem_of_inc hvC_ends
  · rintro ⟨hsep, hord, hmem₀⟩
    exact ⟨hsep, hord, (A ∩ H₀.toHypergraph, B ∩ H₀.toHypergraph), hmem₀, rfl⟩

/-- Statement of Graph Minors XV, (4.5) (page 126):
"Let $\mathcal{T}$ be a respectful tangle of order $\theta$ in a 2-cell drawing $H$ in a surface
$\Sigma$. Let $z \in A(H)$, let $\lambda \ge 2$ be an integer with $\theta > 4\lambda + 2$, and let
$H'$ be a 2-cell drawing in $\Sigma$ such that $a \in A(H')$ for every $a \in A(H)$ with
$d(z, a) > \lambda$. Then
(i) there is a unique $(4\lambda + 2)$-compression $\mathcal{T}'$ of $\mathcal{T}$ in $H'$
(ii) $H - z^\lambda \subseteq H'$, and $\mathcal{T}'$ is the tangle induced in $H'$ from the unique
$(4\lambda + 2)$-compression of $\mathcal{T}$ in $H - z^\lambda$
(iii) if $H' \subseteq H$ then $(A \cap H', B \cap H') \in \mathcal{T}'$ for every
$(A, B) \in \mathcal{T}$ of order $< \theta - 4\lambda - 2$." -/
def GM15Theorem45Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S]
    (H H' : Drawing S) (θ lam : ℕ)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (z : Set S),
    IsClosedSurface S → ConnectedSpace S →
    HasTangleMetric H θ T d → z ∈ H.A →
    2 ≤ lam → 4 * lam + 2 < θ →
    (PaintingOrDrawing.drawing H').IsTwoCell →
    (∀ a ∈ H.A, lam < d z a → a ∈ H'.A) →
    (deleteAtomNeighborhood H d z lam).IsSubdrawing H' ∧
    ∃ (T₀ T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d₀ d' : Set S → Set S → ℕ),
      IsLambdaCompression H (deleteAtomNeighborhood H d z lam) θ (4 * lam + 2) T T₀ d d₀ ∧
      IsLambdaCompression H H' θ (4 * lam + 2) T T' d d' ∧
      T' = GM10.inducedTangle H'.toHypergraph (deleteAtomNeighborhood H d z lam).toHypergraph
        T₀ (θ - (4 * lam + 2)) ∧
      (∀ (T'' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
          (d'' : Set S → Set S → ℕ),
        IsLambdaCompression H H' θ (4 * lam + 2) T T'' d d'' → T'' = T')

/-- **Graph Minors XV, (4.5)** (page 126):
Existence and uniqueness of the `(4λ + 2)`-compression `T'` of `T` in `H'`, with `H - z^λ ⊆ H'` and
`T'` induced in `H'` from the `(4λ + 2)`-compression `T₀` of `T` in `H - z^λ`.
Proved from `(4.1)`, `(4.3)`, Graph Minors XII, `(7.7)`, `(7.10)`, and `(7.11)`. -/
theorem theorem_4_5_proof
     :
    GM15Theorem45Statement.{w} := by
  intro S _ _ H H' θ lam T d z hS hConn hMetric hz hlam hθ h2cell' hAtoms
  let H₀ := deleteAtomNeighborhood H d z lam
  have hE_ne : H.E.Nonempty := by
    by_contra hE
    have hV_le := ncard_V_le_one_of_E_empty hS hMetric.1.1 (Set.not_nonempty_iff_eq_empty.mp hE)
    have hord_le : θ ≤ H.V.ncard := hMetric.1.2.1.order_le_ncard_vertexSet
    omega
  have hH₀_eq : H₀ = H.span ∅ {e ∈ H.E | lam < d z e} := by
    change deleteAtomNeighborhood H d z lam = _
    rw [deleteAtomNeighborhood, ite_eq_right_iff.mpr fun h => False.elim (hE_ne.ne_empty h)]
  have hSubH₀H : H₀.IsSubdrawing H := by
    rw [hH₀_eq]
    exact H.span_isSubdrawing _ _
  have h2cell₀ : (PaintingOrDrawing.drawing H₀).IsTwoCell :=
    theorem_4_3_proof H θ lam T d z hS hConn hMetric
      hE_ne hz (by omega) (fun _ => hlam)
  have hSubH₀H' : H₀.IsSubdrawing H' := by
    refine ⟨?_, ?_⟩
    · intro v hv₀
      rw [hH₀_eq] at hv₀
      rcases hv₀ with ⟨h, _⟩ | hv_edges
      · exact False.elim h
      · obtain ⟨e, ⟨⟨heH, hlt⟩, _⟩, hve_cl, hvH⟩ := mem_iUnion₂.mp hv_edges
        have he' : e ∈ H'.E :=
          edge_mem_E_of_mem_A hS heH (hAtoms e (Or.inl (Or.inr heH)) hlt)
        have hv_not_e : v ∉ e := fun hve => (heH.2.1 hve).2 hvH
        have hcl' : closure e \ H'.V = e := H'.closure_diff_V he'
        by_contra hv'
        exact hv_not_e (hcl' ▸ ⟨hve_cl, hv'⟩)
    · intro e he₀
      rw [hH₀_eq, H.span_E] at he₀
      exact edge_mem_E_of_mem_A hS he₀.1.1 (hAtoms e (Or.inl (Or.inr he₀.1.1)) he₀.1.2)
  have hEdist₀ : ∀ e ∈ H.E \ H₀.E, d z e ≤ lam := by
    rintro e ⟨heH, henot⟩
    rw [hH₀_eq, H.span_E] at henot
    have : ¬ lam < d z e := fun hlt => henot ⟨⟨heH, hlt⟩, heH⟩
    omega
  obtain ⟨T₀, d₀, ⟨hM₀, hMem₀, hDist₀⟩, _⟩ :=
    PaperLib.GraphMinor.GM12.gm14_theorem_7_10.{w} S hS hConn H H₀ θ lam T d z (by omega) hMetric hz
        hSubH₀H h2cell₀ hEdist₀ (fun _ => hlam)
  have hSubEq : θ - 4 * lam - 2 = θ - (4 * lam + 2) := by omega
  rw [hSubEq] at hM₀ hMem₀
  have hComp₀ : IsLambdaCompression H H₀ θ (4 * lam + 2) T T₀ d d₀ := by
    refine ⟨hθ, hMetric, hM₀, fun σ₁ σ₂ => ?_⟩
    obtain ⟨a₁, ha₁, hσ₁⟩ := exists_atom_of_point H σ₁
    obtain ⟨a₂, ha₂, hσ₂⟩ := exists_atom_of_point H σ₂
    obtain ⟨a₁', ha₁', hσ₁'⟩ := exists_atom_of_point H₀ σ₁
    obtain ⟨a₂', ha₂', hσ₂'⟩ := exists_atom_of_point H₀ σ₂
    rw [pointDist_eq_of_mem_atom ha₁ ha₂ hσ₁ hσ₂, pointDist_eq_of_mem_atom ha₁' ha₂' hσ₁' hσ₂']
    have hsub₁ := atom_subset_of_isSubdrawing hSubH₀H ha₁ ha₁' hσ₁ hσ₁'
    have hsub₂ := atom_subset_of_isSubdrawing hSubH₀H ha₂ ha₂' hσ₂ hσ₂'
    have hle := (hDist₀ a₁ ha₁ a₂ ha₂ a₁' ha₁' a₂' ha₂' hsub₁ hsub₂).1
    omega
  let θ' := θ - (4 * lam + 2)
  let T' := GM12.inducedBySubgraph H'.toHypergraph H₀.toHypergraph θ' T₀
  have hSubHyp : H₀.toHypergraph ≤ H'.toHypergraph := by
    refine ⟨hSubH₀H'.1, hSubH₀H'.2, fun e he₀ => ?_⟩
    ext v
    change (e ∈ H'.E ∧ v ∈ H'.V ∧ v ∈ closure e) ↔ (e ∈ H₀.E ∧ v ∈ H₀.V ∧ v ∈ closure e)
    constructor
    · rintro ⟨_, hv', hve⟩
      refine ⟨he₀, ?_, hve⟩
      have hv_in : v ∈ closure e ∩ H'.V := ⟨hve, hv'⟩
      rw [← hSubH₀H'.closure_inter_V he₀] at hv_in
      exact hv_in.2
    · rintro ⟨_, hv₀, hve⟩
      exact ⟨hSubH₀H'.2 he₀, hSubH₀H'.1 hv₀, hve⟩
  have hT' : IsTangle H'.toHypergraph θ' T' :=
    isTangle_inducedBySubgraph hSubHyp hM₀.1.2.1
  have hResp' : (PaintingOrDrawing.drawing H').IsRespectful θ' T' :=
    isRespectful_inducedBySubgraph hSubH₀H' hM₀.1.2.2
  have hRDT' : IsRespectfulDrawingTangle H' θ' T' :=
    ⟨h2cell', hT', hResp'⟩
  obtain ⟨d', hM'⟩ := exists_hasTangleMetric hS hRDT'
  have hComp_of_metric : ∀ d'_any : Set S → Set S → ℕ,
      HasTangleMetric H' θ' T' d'_any →
      IsLambdaCompression H H' θ (4 * lam + 2) T T' d d'_any := by
    intro d'_any hM'_any
    have h77_ii := (PaperLib.GraphMinor.GM12.gm15_theorem_7_7.{w} H' H₀ θ' θ' T' T₀ d'_any d₀ hS
        hConn hM'_any hSubH₀H' h2cell₀ le_rfl hM₀).2
      rfl rfl
    refine ⟨hθ, hMetric, hM'_any, fun σ₁ σ₂ => ?_⟩
    obtain ⟨a₁', ha₁', hσ₁'⟩ := exists_atom_of_point H' σ₁
    obtain ⟨a₂', ha₂', hσ₂'⟩ := exists_atom_of_point H' σ₂
    obtain ⟨a₁₀, ha₁₀, hσ₁₀⟩ := exists_atom_of_point H₀ σ₁
    obtain ⟨a₂₀, ha₂₀, hσ₂₀⟩ := exists_atom_of_point H₀ σ₂
    have hsub₁ := atom_subset_of_isSubdrawing hSubH₀H' ha₁' ha₁₀ hσ₁' hσ₁₀
    have hsub₂ := atom_subset_of_isSubdrawing hSubH₀H' ha₂' ha₂₀ hσ₂' hσ₂₀
    have hle_0_any := h77_ii a₁' ha₁' a₂' ha₂' a₁₀ ha₁₀ a₂₀ ha₂₀ hsub₁ hsub₂
    have hle_H_0 := hComp₀.dist_le σ₁ σ₂
    rw [pointDist_eq_of_mem_atom (d := d₀) ha₁₀ ha₂₀ hσ₁₀ hσ₂₀] at hle_H_0
    rw [pointDist_eq_of_mem_atom (d := d'_any) ha₁' ha₂' hσ₁' hσ₂']
    omega
  have hComp' : IsLambdaCompression H H' θ (4 * lam + 2) T T' d d' := hComp_of_metric d' hM'
  have hIndEq : T' = GM10.inducedTangle H'.toHypergraph H₀.toHypergraph T₀ θ' :=
    (inducedTangle_eq_inducedBySubgraph_of_span_empty hH₀_eq hSubH₀H' hM₀.1.2.1).symm
  refine ⟨hSubH₀H', T₀, T', d₀, d', hComp₀, hComp', hIndEq, fun T'' d'' hComp'' => ?_⟩
  obtain ⟨K'', ins'', hK'', hins'', hd''⟩ := hComp''.hasMetric'.2
  obtain ⟨ins'_K'', hins'_K''⟩ := exists_derivedSlope hRDT' hK''.2.1
  let d'_K'' := tangleMetric H' K'' ins'_K'' θ'
  have hM'_K'' : HasTangleMetric H' θ' T' d'_K'' :=
    ⟨hRDT', K'', ins'_K'', hK'', hins'_K'', fun _ _ _ _ => rfl⟩
  have hComp'_K'' := hComp_of_metric d'_K'' hM'_K''
  have hsub1 : T'' ⊆ T' :=
    (theorem_4_1_proof H H' H' K'' K'' θ (4 * lam + 2) (4 * lam + 2) T T'' T' d d'' d'_K''
      ins'' ins'_K'' hS hComp'' hComp'_K'' hK'' hins'' hd'' hK'' hins'_K'' (fun _ _ _ _ => rfl)).2
      rfl rfl le_rfl
  have hsub2 : T' ⊆ T'' :=
    (theorem_4_1_proof H H' H' K'' K'' θ (4 * lam + 2) (4 * lam + 2) T T' T'' d d'_K'' d''
      ins'_K'' ins'' hS hComp'_K'' hComp'' hK'' hins'_K'' (fun _ _ _ _ => rfl) hK'' hins'' hd'').2
      rfl rfl le_rfl
  exact Set.Subset.antisymm hsub1 hsub2

/-- Pullback of a subhypergraph `A ≤ Hypergraph.ofGraph G` along `η : SpanEmbedding H G`. -/
private def restrictSubhypergraph {S : Type w} [TopologicalSpace S] {α : Type u} {β : Type v}
    {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite)
    (H : Drawing S) (η : SpanEmbedding H G) (A : Hypergraph α β)
    (hA : A ≤ Hypergraph.ofGraph G hV hE) : Hypergraph S (Set S) where
  vertexSet := {v ∈ H.V | η.vMap v ∈ A.vertexSet}
  edgeSet := {e ∈ H.E | η.eMap e ∈ A.edgeSet}
  incSet := Hypergraph.incOf fun e v ↦ H.toHypergraph.Inc e v ∧ e ∈ H.E ∧ η.eMap e ∈ A.edgeSet
  vertex_mem_of_inc e v h := by
    refine ⟨h.1.2.1, ?_⟩
    have hinc_im : η.imageGraph.Inc (η.eMap e) (η.vMap v) :=
      (η.inc_iff e h.2.1 v h.1.2.1).mpr h.1.2.2
    obtain ⟨w, hlink_im⟩ := hinc_im
    have hlink_G : G.IsLink (η.eMap e) (η.vMap v) w :=
      (η.imageGraph_le.isLink_iff (η.bijOn_e.mapsTo h.2.1)).mp hlink_im
    have hinc_G : (Hypergraph.ofGraph G hV hE).Inc (η.eMap e) (η.vMap v) := ⟨w, hlink_G⟩
    have hv_ends : η.vMap v ∈ A.ends (η.eMap e) := by
      rw [← hA.ends_eq (η.eMap e) h.2.2]
      exact hinc_G
    exact A.vertex_mem_of_inc hv_ends
  edge_mem_of_inc _ _ h := h.2
  vertexSet_finite := H.finite_V.subset fun _ h => h.1
  edgeSet_finite := H.finite_edges.subset fun _ h => h.1

private theorem restrictSubhypergraph_le {S : Type w} [TopologicalSpace S] {α : Type u} {β : Type v}
    {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite)
    (H : Drawing S) (η : SpanEmbedding H G) (A : Hypergraph α β)
    (hA : A ≤ Hypergraph.ofGraph G hV hE) :
    restrictSubhypergraph hV hE H η A hA ≤ H.toHypergraph := by
  refine ⟨fun _ h => h.1, fun _ h => h.1, fun e he => ?_⟩
  ext v
  change H.toHypergraph.Inc e v ↔ H.toHypergraph.Inc e v ∧ e ∈ H.E ∧ η.eMap e ∈ A.edgeSet
  exact ⟨fun h => ⟨h, he.1, he.2⟩, fun h => h.1⟩

private theorem isRestrictedSeparation_restrictSubhypergraph
    {S : Type w} [TopologicalSpace S] {α : Type u} {β : Type v}
    {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite)
    (H : Drawing S) (η : SpanEmbedding H G) {A B : Hypergraph α β}
    (hsep : (Hypergraph.ofGraph G hV hE).IsSeparation A B) :
    IsRestrictedSeparation H G η A B
      (restrictSubhypergraph hV hE H η A hsep.left_le)
      (restrictSubhypergraph hV hE H η B hsep.right_le) := by
  have hAl := restrictSubhypergraph_le hV hE H η A hsep.left_le
  have hBl := restrictSubhypergraph_le hV hE H η B hsep.right_le
  refine ⟨(isSeparation_iff_of_le hAl hBl).mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext v
    change (v ∈ H.V ∧ η.vMap v ∈ A.vertexSet ∨ v ∈ H.V ∧ η.vMap v ∈ B.vertexSet) ↔ v ∈ H.V
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hvG : η.vMap v ∈ A.vertexSet ∪ B.vertexSet := by
        rw [hsep.vertexSet_union]
        exact η.imageGraph_le.vertexSet_mono (η.bijOn_v.mapsTo hv)
      rcases hvG with hvA | hvB
      · exact Or.inl ⟨hv, hvA⟩
      · exact Or.inr ⟨hv, hvB⟩
  · ext e
    change (e ∈ H.E ∧ η.eMap e ∈ A.edgeSet ∨ e ∈ H.E ∧ η.eMap e ∈ B.edgeSet) ↔ e ∈ H.E
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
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
    constructor
    · rintro ⟨v, ⟨hvH, hvA⟩, rfl⟩
      exact ⟨hvA, η.bijOn_v.mapsTo hvH⟩
    · rintro ⟨hxA, hxIm⟩
      obtain ⟨v, hvH, rfl⟩ := η.bijOn_v.surjOn hxIm
      exact ⟨v, ⟨hvH, hxA⟩, rfl⟩
  · ext f
    constructor
    · rintro ⟨e, ⟨heH, heA⟩, rfl⟩
      exact ⟨heA, η.bijOn_e.mapsTo heH⟩
    · rintro ⟨hfA, hfIm⟩
      obtain ⟨e, heH, rfl⟩ := η.bijOn_e.surjOn hfIm
      exact ⟨e, ⟨heH, hfA⟩, rfl⟩
  · ext x
    constructor
    · rintro ⟨v, ⟨hvH, hvB⟩, rfl⟩
      exact ⟨hvB, η.bijOn_v.mapsTo hvH⟩
    · rintro ⟨hxB, hxIm⟩
      obtain ⟨v, hvH, rfl⟩ := η.bijOn_v.surjOn hxIm
      exact ⟨v, ⟨hvH, hxB⟩, rfl⟩
  · ext f
    constructor
    · rintro ⟨e, ⟨heH, heB⟩, rfl⟩
      exact ⟨heB, η.bijOn_e.mapsTo heH⟩
    · rintro ⟨hfB, hfIm⟩
      obtain ⟨e, heH, rfl⟩ := η.bijOn_e.surjOn hfIm
      exact ⟨e, ⟨heH, hfB⟩, rfl⟩

private theorem restrictedSeparation_props {S : Type w} [TopologicalSpace S] {α : Type u}
    {β : Type v}
    {G : Graph α β}
    {H : Drawing S} {η : SpanEmbedding H G}
    {A B : Hypergraph α β} {A_H B_H : Hypergraph S (Set S)}
    (hRestr : IsRestrictedSeparation H G η A B A_H B_H) :
    (∀ e ∈ H.E, e ∈ A_H.edgeSet ↔ η.eMap e ∈ A.edgeSet) ∧
    separationOrder A_H B_H ≤ separationOrder A B ∧
    IsRestrictedSeparation H G η B A B_H A_H := by
  refine ⟨fun e heH => ⟨fun heA => ?_, fun heA => ?_⟩, ?_,
    ⟨hRestr.1.symm, hRestr.2.2.2.1, hRestr.2.2.2.2, hRestr.2.1, hRestr.2.2.1⟩⟩
  · have hmem : η.eMap e ∈ η.eMap '' A_H.edgeSet := ⟨e, heA, rfl⟩
    rw [hRestr.2.2.1] at hmem
    exact hmem.1
  · have hmem : η.eMap e ∈ A.edgeSet ∩ E(η.imageGraph) := ⟨heA, η.bijOn_e.mapsTo heH⟩
    rw [← hRestr.2.2.1] at hmem
    obtain ⟨e', he'A, heq⟩ := hmem
    have he'H : e' ∈ H.E := hRestr.1.left_le.edgeSet_subset he'A
    have : e' = e := η.bijOn_e.injOn he'H heH heq
    exact this ▸ he'A
  · have hsub_img : η.vMap '' (A_H ∩ B_H).vertexSet ⊆ (A ∩ B).vertexSet := by
      rintro x ⟨v, ⟨hvA, hvB⟩, rfl⟩
      have h1 : η.vMap v ∈ η.vMap '' A_H.vertexSet := ⟨v, hvA, rfl⟩
      have h2 : η.vMap v ∈ η.vMap '' B_H.vertexSet := ⟨v, hvB, rfl⟩
      rw [hRestr.2.1] at h1
      rw [hRestr.2.2.2.1] at h2
      exact ⟨h1.1, h2.1⟩
    have hinj : InjOn η.vMap (A_H ∩ B_H).vertexSet :=
      η.bijOn_v.injOn.mono fun v ⟨hvA, _⟩ => hRestr.1.left_le.vertexSet_subset hvA
    calc separationOrder A_H B_H
      _ = (η.vMap '' (A_H ∩ B_H).vertexSet).ncard := (hinj.ncard_image).symm
      _ ≤ separationOrder A B := Set.ncard_le_ncard hsub_img (A ∩ B).vertexSet_finite

/-- Statement of Graph Minors XV, (4.6) (page 126):
"Let $\mathcal{T}, \theta, H, \Sigma, z, \lambda, H', \mathcal{T}'$ be as in (4.5). Let
$\mathcal{T}^*$ be a tangle in a graph $G$, and let $H, \eta, \mathcal{T}$ be a $\Sigma$-span in $G$
with respect to $\mathcal{T}^*$. Let $H'$ be rigid, and let $\eta'$ be an isomorphism from $H'$ to a
subgraph of $G$, such that $\eta'(x) = \eta(x)$ for every vertex or edge $x$ of $H$ with
$d(z, x) > \lambda$. Then $H', \eta', \mathcal{T}'$ is a $\Sigma$-span of order
$\theta - 4\lambda - 2$, obtained from $H, \eta, \mathcal{T}$ by rearranging within $\lambda$ of
$z$." -/
def GM15Theorem46Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S] {α : Type u} {β : Type v}
    (G : Graph α β) (H H' : Drawing S) (η : SpanEmbedding H G) (η' : SpanEmbedding H' G)
    (θ_star θ lam : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d d' : Set S → Set S → ℕ) (z : Set S),
    IsSigmaSpan G H η θ_star θ T_star T →
    HasTangleMetric H θ T d →
    z ∈ H.A → 2 ≤ lam → 4 * lam + 2 < θ →
    IsRigid H' → (PaintingOrDrawing.drawing H').IsTwoCell →
    (∀ a ∈ H.A, lam < d z a → a ∈ H'.A) →
    (∀ v ∈ H.V, lam < d z {v} → v ∈ H'.V ∧ η'.vMap v = η.vMap v) →
    (∀ e ∈ H.E, lam < d z e → e ∈ H'.E ∧ η'.eMap e = η.eMap e) →
    IsLambdaCompression H H' θ (4 * lam + 2) T T' d d' →
    IsRearrangedWithin G H H' η η' θ_star θ lam T_star T T' d d' z

/-- **Graph Minors XV, (4.6)** (page 126):
If `H, η, T` is a `Σ`-span in `G` with respect to `T*`, `H'` is a rigid 2-cell drawing containing
all atoms `a ∈ A(H)` with `d(z, a) > λ`, `η'` agrees with `η` on vertices and edges with distance
`> λ` from `z`, and `T'` is a `(4λ + 2)`-compression of `T` in `H'`, then `H', η', T'` is a `Σ`-span
obtained from `H, η, T` by rearranging within `λ` of `z`.
Proved from `(4.5)` and Graph Minors XII, `(7.7)`, `(7.10)`, and `(7.11)`. -/
theorem theorem_4_6_proof
     :
    GM15Theorem46Statement.{u, v, w} := by
  intro S _ _ α β G H H' η η' θ_star θ lam T_star T T' d d' z
    hSpan hMetric hz hlam hθ hRigid' h2cell' hAtoms hV hE hComp
  have hS : IsClosedSurface S :=
    ⟨hSpan.isSurface.1, hSpan.isSurface.2.1, fun x =>
      by_contra fun hx => Set.eq_empty_iff_forall_notMem.mp hSpan.bd_empty x hx⟩
  have hConn : ConnectedSpace S := hSpan.isConnected
  let H₀ := deleteAtomNeighborhood H d z lam
  have hE_ne : H.E.Nonempty := by
    by_contra hE_emp
    have hV_le := ncard_V_le_one_of_E_empty hS hMetric.1.1 (Set.not_nonempty_iff_eq_empty.mp hE_emp)
    have hord_le : θ ≤ H.V.ncard := hMetric.1.2.1.order_le_ncard_vertexSet
    omega
  have hH₀_eq : H₀ = H.span ∅ {e ∈ H.E | lam < d z e} := by
    change deleteAtomNeighborhood H d z lam = _
    rw [deleteAtomNeighborhood, ite_eq_right_iff.mpr fun h => False.elim (hE_ne.ne_empty h)]
  have hSubH₀H : H₀.IsSubdrawing H := hH₀_eq ▸ H.span_isSubdrawing _ _
  have h2cell₀ : (PaintingOrDrawing.drawing H₀).IsTwoCell :=
    theorem_4_3_proof H θ lam T d z hS hConn hMetric
      hE_ne hz (by omega) (fun _ => hlam)
  have hEdist₀ : ∀ e ∈ H.E \ H₀.E, d z e ≤ lam := by
    rintro e ⟨heH, henot⟩
    rw [hH₀_eq, H.span_E] at henot
    have : ¬ lam < d z e := fun hlt => henot ⟨⟨heH, hlt⟩, heH⟩
    omega
  obtain ⟨T₀_710, d₀_710, ⟨hM₀_710, hMem₀_710, hDist₀_710⟩, hUniq₀_710⟩ :=
    PaperLib.GraphMinor.GM12.gm14_theorem_7_10.{w} S hS hConn H H₀ θ lam T d z (by omega) hMetric hz
        hSubH₀H h2cell₀ hEdist₀ (fun _ => hlam)
  have hSubEq : θ - 4 * lam - 2 = θ - (4 * lam + 2) := by omega
  rw [hSubEq] at hM₀_710 hMem₀_710 hUniq₀_710
  obtain ⟨hSubH₀H', T₀, T'_45, d₀, d'_45, hComp₀, hComp'_45, hIndEq, hUniq'⟩ :=
    theorem_4_5_proof H H' θ lam T d z hS hConn hMetric hz hlam hθ h2cell' hAtoms
  have hT₀_eq : T₀ = T₀_710 := by
    refine hUniq₀_710 T₀ d₀ hComp₀.hasMetric' (fun a ha b hb a' ha' b' hb' hsub₁ hsub₂ => ?_)
    obtain ⟨σ₁, hσ₁⟩ := atom_nonempty ha
    obtain ⟨σ₂, hσ₂⟩ := atom_nonempty hb
    have hle := hComp₀.dist_le σ₁ σ₂
    rw [pointDist_eq_of_mem_atom ha hb hσ₁ hσ₂,
      pointDist_eq_of_mem_atom ha' hb' (hsub₁ hσ₁) (hsub₂ hσ₂)] at hle
    omega
  subst hT₀_eq
  have hT'_eq : T' = T'_45 := hUniq' T' d' hComp
  subst hT'_eq
  let θ' := θ - (4 * lam + 2)
  have hV_star := hSpan.isControlling.isTangle_star.finite_V
  have hE_star := hSpan.isControlling.isTangle_star.finite_E
  have hForward : ∀ ⦃A B : Hypergraph α β⦄,
      (Hypergraph.ofGraph G hV_star hE_star).IsSeparation A B →
      separationOrder A B < θ' →
      ∀ ⦃A_H' B_H' : Hypergraph S (Set S)⦄,
        IsRestrictedSeparation H' G η' A B A_H' B_H' →
        (A, B) ∈ T_star → (A_H', B_H') ∈ T' := by
    intro A B hsepAB hordAB A_H' B_H' hRestr' hAB_star
    let A_H := restrictSubhypergraph hV_star hE_star H η A hsepAB.left_le
    let B_H := restrictSubhypergraph hV_star hE_star H η B hsepAB.right_le
    have hRestrH := isRestrictedSeparation_restrictSubhypergraph hV_star hE_star H η hsepAB
    obtain ⟨he_iff_H, hord_H, _⟩ := restrictedSeparation_props hRestrH
    obtain ⟨he_iff_H', hord_H', _⟩ := restrictedSeparation_props hRestr'
    have hAH_in_T : (A_H, B_H) ∈ T :=
      (hSpan.isControlling.controls hsepAB (by omega) hRestrH).mp hAB_star
    have hAH₀_in_T₀ : (A_H ∩ H₀.toHypergraph, B_H ∩ H₀.toHypergraph) ∈ T₀ :=
      hMem₀_710 A_H B_H hAH_in_T (lt_of_le_of_lt hord_H hordAB)
    rw [hIndEq]
    refine ⟨hRestr'.1, lt_of_le_of_lt hord_H' hordAB,
      (A_H ∩ H₀.toHypergraph, B_H ∩ H₀.toHypergraph), hAH₀_in_T₀, ?_⟩
    ext e
    change e ∈ A_H.edgeSet ∩ H₀.E ↔ e ∈ A_H'.edgeSet ∩ H₀.E
    refine and_congr_left fun he₀ => ?_
    have he₀' : e ∈ (H.span ∅ {e ∈ H.E | lam < d z e}).E := hH₀_eq ▸ he₀
    rw [H.span_E] at he₀'
    have heH : e ∈ H.E := he₀'.1.1
    have hlt : lam < d z e := he₀'.1.2
    obtain ⟨heH', heMap_eq⟩ := hE e heH hlt
    rw [he_iff_H e heH, he_iff_H' e heH', heMap_eq]
  refine ⟨hz, hSpan, ⟨hSpan.isSurface, hSpan.isConnected, hSpan.bd_empty, hRigid',
    hComp.hasMetric'.1, ⟨by have := hSpan.isControlling.theta_le; omega,
      hSpan.isControlling.isTangle_star, hComp.hasMetric'.1.2.1, ?_⟩⟩,
    hAtoms, hV, hE, hComp⟩
  intro A B hsepAB hordAB A_H' B_H' hRestr'
  refine ⟨hForward hsepAB hordAB hRestr', fun hAB' => ?_⟩
  by_contra hnot
  have hord_star : separationOrder A B < θ_star := by
    have := hSpan.isControlling.theta_le
    omega
  have hBA_star : (B, A) ∈ T_star :=
    (hSpan.isControlling.isTangle_star.isTangle.axiom1 hsepAB hord_star).resolve_left hnot
  have hRestr'_symm := (restrictedSeparation_props hRestr').2.2
  have hBA' : (B_H', A_H') ∈ T' :=
    hForward hsepAB.symm (by rwa [separationOrder_comm]) hRestr'_symm hBA_star
  exact GM10.theorem_2_1_proof hComp.hasMetric'.1.2.1 hAB' hBA'

/-- Every walk in a graph contains a simple walk with the same ends and a subset of vertices. -/
private theorem exists_simple_subwalk {α β : Type*} {G : Graph α β} {u v : α}
    (W : GraphWalk G u v) :
    ∃ W' : GraphWalk G u v, W'.IsSimple ∧ ∀ w ∈ W'.support, w ∈ W.support := by
  induction W with
  | nil h =>
    exact ⟨.nil h, List.nodup_singleton _, fun _ hw => hw⟩
  | @cons u' w' v' e' h r ih =>
    obtain ⟨r', hr'_sim, hr'_sub⟩ := ih
    by_cases hu : u' ∈ r'.support
    · obtain ⟨W₁, W₂, h_eq⟩ := r'.exists_append_of_mem hu
      have hnodup : (W₁.support ++ W₂.support.tail).Nodup := by
        rw [← W₁.support_append W₂, ← h_eq]
        exact hr'_sim
      obtain ⟨_, htail, hdisj⟩ := List.nodup_append.mp hnodup
      have hu_not_tail : u' ∉ W₂.support.tail :=
        fun hmem => hdisj u' W₁.end_mem_support u' hmem rfl
      have hW₂_sim : W₂.IsSimple := by
        unfold GraphWalk.IsSimple
        rw [W₂.support_eq_cons]
        exact List.nodup_cons.mpr ⟨hu_not_tail, htail⟩
      refine ⟨W₂, hW₂_sim, fun w hw => List.mem_cons_of_mem _ (hr'_sub w ?_)⟩
      rw [h_eq, W₁.mem_support_append W₂]
      exact Or.inr hw
    · refine ⟨.cons h r', List.nodup_cons.mpr ⟨hu, hr'_sim⟩, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hr'_sub w hw)

/-- Statement of Graph Minors XV, (4.7) (page 127):
"Let $\mathcal{T}$ be a respectful tangle of order $\theta$ in a 2-cell drawing $H$ in a surface
$\Sigma$. Let $z \in A(H)$, let $\lambda \ge 2$ be an integer, and let $X \subseteq V(H)$ be free
with respect to $\mathcal{T}$. Suppose that $d(z, v) > 2|X| + 5\lambda + 2$ for all $v \in X$. Now
let $H'$ be a 2-cell drawing in $\Sigma$ such that $a \in A(H')$ for every $a \in A(H)$ with
$d(z, a) > \lambda$; and let $\mathcal{T}'$ be a $(4\lambda + 2)$-compression of $\mathcal{T}$ in
$H'$. Then $X$ is free with respect to $\mathcal{T}'$." -/
def GM15Theorem47Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S]
    (H H' : Drawing S) (θ lam : ℕ)
    (T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d d' : Set S → Set S → ℕ) (z : Set S) (X : Set S),
    IsClosedSurface S → ConnectedSpace S →
    HasTangleMetric H θ T d → z ∈ H.A → 2 ≤ lam →
    IsFreeSet H.toHypergraph T θ X →
    (∀ v ∈ X, 2 * X.ncard + 5 * lam + 2 < d z {v}) →
    (PaintingOrDrawing.drawing H').IsTwoCell →
    (∀ a ∈ H.A, lam < d z a → a ∈ H'.A) →
    IsLambdaCompression H H' θ (4 * lam + 2) T T' d d' →
    IsFreeSet H'.toHypergraph T' (θ - (4 * lam + 2)) X

/-- **Graph Minors XV, (4.7)** (pages 127–128):
Preservation of a free set `X ⊆ V(H)` with `d(z, v) > 2|X| + 5λ + 2` for all `v ∈ X` under a
`(4λ + 2)`-compression `T'` of `T` in `H'`.
Proved from `(4.4)`, `(4.5)`, Graph Minors XI, `(9.1)`, and Graph Minors XII, `(4.1)`,
`(7.7)`, `(7.10)`, and `(7.11)`. -/
theorem theorem_4_7_proof
     :
    GM15Theorem47Statement.{w} := by
  intro S _ _ H H' θ lam T T' d d' z X
    hS hConn hMetric hz hlam hFree hDistX h2cell' hAtoms hComp
  let θ' := θ - (4 * lam + 2)
  have hθ : 4 * lam + 2 < θ := hComp.lam_lt
  obtain ⟨_, hd_refl, hd_le_θ, hd_symm, hd_tri, hd_inc⟩ := gm11_theorem_9_1 H θ T d hS hConn hMetric
  obtain ⟨_, hd'_refl, hd'_le_θ', hd'_symm, hd'_tri, hd'_inc⟩ :=
    gm11_theorem_9_1 H' θ' T' d' hS hConn hComp.hasMetric'
  by_cases hXne : X.Nonempty
  · obtain ⟨v₀, hv₀X⟩ := hXne
    have hv₀H : v₀ ∈ H.V := hFree.1 hv₀X
    have hv₀_le_θ : d z {v₀} ≤ θ := hd_le_θ z hz {v₀} (Or.inl (Or.inl ⟨v₀, hv₀H, rfl⟩))
    have hv₀_gt := hDistX v₀ hv₀X
    have hX_pos : 0 < X.ncard := (Set.ncard_pos (H.finite_V.subset hFree.1)).mpr ⟨v₀, hv₀X⟩
    have hX_le_θ' : X.ncard ≤ θ' := by omega
    have hX_sub_H' : X ⊆ H'.V := by
      intro v hvX
      have hvH : v ∈ H.V := hFree.1 hvX
      have hlt : lam < d z {v} := by have := hDistX v hvX; omega
      exact vertex_mem_V_of_mem_A hS hvH (hAtoms {v} (Or.inl (Or.inl ⟨v, hvH, rfl⟩)) hlt)
    let H₀ := deleteAtomNeighborhood H d z lam
    have hE_ne : H.E.Nonempty := by
      by_contra hE_emp
      have hV_le := ncard_V_le_one_of_E_empty hS hMetric.1.1
          (Set.not_nonempty_iff_eq_empty.mp hE_emp)
      have hord_le : θ ≤ H.V.ncard := hMetric.1.2.1.order_le_ncard_vertexSet
      omega
    have hH₀_eq : H₀ = H.span ∅ {e ∈ H.E | lam < d z e} := by
      change deleteAtomNeighborhood H d z lam = _
      rw [deleteAtomNeighborhood, ite_eq_right_iff.mpr fun h => False.elim (hE_ne.ne_empty h)]
    have hSubH₀H : H₀.IsSubdrawing H := hH₀_eq ▸ H.span_isSubdrawing _ _
    have h2cell₀ : (PaintingOrDrawing.drawing H₀).IsTwoCell :=
      theorem_4_3_proof H θ lam T d z hS hConn hMetric
        hE_ne hz (by omega) (fun _ => hlam)
    have hEdist₀ : ∀ e ∈ H.E \ H₀.E, d z e ≤ lam := by
      rintro e ⟨heH, henot⟩
      rw [hH₀_eq, H.span_E] at henot
      have : ¬ lam < d z e := fun hlt => henot ⟨⟨heH, hlt⟩, heH⟩
      omega
    obtain ⟨T₀_710, d₀_710, ⟨hM₀_710, hMem₀_710, _⟩, hUniq₀_710⟩ :=
      PaperLib.GraphMinor.GM12.gm14_theorem_7_10.{w} S hS hConn H H₀ θ lam T d z (by omega) hMetric
          hz hSubH₀H h2cell₀ hEdist₀ (fun _ => hlam)
    have hSubEq : θ - 4 * lam - 2 = θ - (4 * lam + 2) := by omega
    rw [hSubEq] at hM₀_710 hMem₀_710 hUniq₀_710
    obtain ⟨hSubH₀H', T₀, T'_45, d₀, d'_45, hComp₀, _, hIndEq, hUniq'⟩ :=
      theorem_4_5_proof H H' θ lam T d z hS hConn hMetric hz hlam hθ h2cell' hAtoms
    have hT₀_eq : T₀ = T₀_710 := by
      refine hUniq₀_710 T₀ d₀ hComp₀.hasMetric' (fun a ha b hb a' ha' b' hb' hsub₁ hsub₂ => ?_)
      obtain ⟨σ₁, hσ₁⟩ := atom_nonempty ha
      obtain ⟨σ₂, hσ₂⟩ := atom_nonempty hb
      have hle := hComp₀.dist_le σ₁ σ₂
      rw [pointDist_eq_of_mem_atom ha hb hσ₁ hσ₂,
        pointDist_eq_of_mem_atom ha' hb' (hsub₁ hσ₁) (hsub₂ hσ₂)] at hle
      omega
    subst hT₀_eq
    have hT'_eq : T' = T'_45 := hUniq' T' d' hComp
    subst hT'_eq
    have hT' : IsTangle H'.toHypergraph θ' T' := hComp.hasMetric'.1.2.1
    have hMain : ∀ n : ℕ, ∀ A B : Hypergraph S (Set S),
        A.vertexSet.ncard = n → (A, B) ∈ T' →
        (X ∩ A.vertexSet).ncard ≤ separationOrder A B := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro A B hn hAB
        have hsepAB : H'.toHypergraph.IsSeparation A B := hT'.isSeparation hAB
        have hordAB : separationOrder A B < θ' := hT'.order_lt hAB
        have hfinA_V : A.vertexSet.Finite := H'.finite_V.subset hsepAB.left_le.vertexSet_subset
        by_contra hgt
        have hlt_ord : separationOrder A B < (X ∩ A.vertexSet).ncard := Nat.lt_of_not_le hgt
        have hXA_ne : (X ∩ A.vertexSet).Nonempty :=
          (Set.ncard_pos (hfinA_V.subset inter_subset_right)).mp (by omega)
        obtain ⟨v, hvX, hvA⟩ := hXA_ne
        have hvH' : v ∈ H'.V := hsepAB.left_le.vertexSet_subset hvA
        let V₁ : Set S :=
          {u ∈ A.vertexSet | ∃ W : GraphWalk H'.toGraph u v,
            (∀ w ∈ W.support, w ∈ A.vertexSet) ∧ (∀ e ∈ W.edges, e ∈ A.edgeSet)}
        let E₁ : Set (Set S) := {e ∈ A.edgeSet | ∃ w ∈ V₁, H'.toHypergraph.Inc e w}
        let V₂ : Set S := A.vertexSet \ V₁
        let E₂ : Set (Set S) := A.edgeSet \ E₁
        have hvV₁ : v ∈ V₁ :=
          ⟨hvA, .nil hvH',
            fun w hw => (List.mem_singleton.mp hw) ▸ hvA,
            fun _ he => False.elim (List.not_mem_nil he)⟩
        have hEndsE₁ : ∀ e ∈ E₁, ∀ u, H'.toHypergraph.Inc e u → u ∈ V₁ := by
          rintro e ⟨heA, w, ⟨hwA, Ww, hWw_V, hWw_E⟩, he_w⟩ u he_u
          have huA : u ∈ A.vertexSet := by
            have : u ∈ A.ends e := by rw [← hsepAB.left_le.ends_eq e heA]; exact he_u
            exact A.vertex_mem_of_inc this
          by_cases huw : u = w
          · exact huw ▸ ⟨hwA, Ww, hWw_V, hWw_E⟩
          · have he' : e ∈ H'.E := he_u.1
            have hpair_eq : closure e ∩ H'.V = {u, w} := by
              rcases H'.edge_cond e he' with ⟨a, b, _, hcl, _⟩ | ⟨a, hcl, _⟩
              · have hu_ab : u = a ∨ u = b := by
                  have : u ∈ ({a, b} : Set S) := hcl ▸ ⟨he_u.2.2, he_u.2.1⟩
                  simpa using this
                have hw_ab : w = a ∨ w = b := by
                  have : w ∈ ({a, b} : Set S) := hcl ▸ ⟨he_w.2.2, he_w.2.1⟩
                  simpa using this
                rw [hcl]
                rcases hu_ab with rfl | rfl <;> rcases hw_ab with rfl | rfl
                · exact False.elim (huw rfl)
                · rfl
                · exact Set.pair_comm _ _
                · exact False.elim (huw rfl)
              · have hu_a : u = a := by
                  have : u ∈ ({a} : Set S) := hcl ▸ ⟨he_u.2.2, he_u.2.1⟩
                  simpa using this
                have hw_a : w = a := by
                  have : w ∈ ({a} : Set S) := hcl ▸ ⟨he_w.2.2, he_w.2.1⟩
                  simpa using this
                exact False.elim (huw (hu_a.trans hw_a.symm))
            have hlink : H'.toGraph.IsLink e u w := ⟨he', he_u.2.1, he_w.2.1, hpair_eq⟩
            refine ⟨huA, .cons hlink Ww, fun x hx => ?_, fun f hf => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact huA
              · exact hWw_V x hx
            · rcases List.mem_cons.mp hf with rfl | hf
              · exact heA
              · exact hWw_E f hf
        -- Claim (1): every vertex of `A` belongs to `V₁` (`A` is connected).
        have hV₁_eq : A.vertexSet = V₁ := by
          apply Set.Subset.antisymm _ (fun _ (h : _ ∈ V₁) => h.1)
          intro u₀ hu₀A
          by_contra hu₀_not
          have hu₀V₂ : u₀ ∈ V₂ := ⟨hu₀A, hu₀_not⟩
          let A₁ : Hypergraph S (Set S) :=
            { vertexSet := V₁
              edgeSet := E₁
              incSet := Hypergraph.incOf fun e u ↦ H'.toHypergraph.Inc e u ∧ e ∈ E₁
              vertex_mem_of_inc e u h := hEndsE₁ e h.2 u h.1
              edge_mem_of_inc _ _ h := h.2
              vertexSet_finite := hfinA_V.subset fun _ h => h.1
              edgeSet_finite := (H'.finite_edges.subset hsepAB.left_le.edgeSet_subset).subset
                fun _ h => h.1 }
          let A₂ : Hypergraph S (Set S) :=
            { vertexSet := V₂
              edgeSet := E₂
              incSet := Hypergraph.incOf fun e u ↦ H'.toHypergraph.Inc e u ∧ e ∈ E₂
              vertex_mem_of_inc e u h := by
                have huA : u ∈ A.vertexSet := by
                  have : u ∈ A.ends e := by rw [← hsepAB.left_le.ends_eq e h.2.1]; exact h.1
                  exact A.vertex_mem_of_inc this
                exact ⟨huA, fun huV₁ => h.2.2 ⟨h.2.1, u, huV₁, h.1⟩⟩
              edge_mem_of_inc _ _ h := h.2
              vertexSet_finite := hfinA_V.subset sdiff_subset
              edgeSet_finite := (H'.finite_edges.subset hsepAB.left_le.edgeSet_subset).subset
                sdiff_subset }
          have hA₁_le : A₁ ≤ H'.toHypergraph := by
            refine ⟨fun u h => hsepAB.left_le.vertexSet_subset h.1,
              fun e h => hsepAB.left_le.edgeSet_subset h.1, fun e he => ?_⟩
            ext u
            exact ⟨fun h => ⟨h, he⟩, fun h => h.1⟩
          have hA₂_le : A₂ ≤ H'.toHypergraph := by
            refine ⟨fun u h => hsepAB.left_le.vertexSet_subset h.1,
              fun e h => hsepAB.left_le.edgeSet_subset h.1, fun e he => ?_⟩
            ext u
            exact ⟨fun h => ⟨h, he⟩, fun h => h.1⟩
          have hsep₁ : H'.toHypergraph.IsSeparation A₁ (A₂ ∪ B) := by
            refine (isSeparation_iff_of_le hA₁_le (union_le hA₂_le hsepAB.right_le)).mpr
                ⟨?_, ?_, ?_⟩
            · ext x
              change (x ∈ V₁ ∨ x ∈ V₂ ∨ x ∈ B.vertexSet) ↔ x ∈ H'.V
              constructor
              · rintro (hx | hx | hx)
                · exact hsepAB.left_le.vertexSet_subset hx.1
                · exact hsepAB.left_le.vertexSet_subset hx.1
                · exact hsepAB.right_le.vertexSet_subset hx
              · intro hx
                have hx_u : x ∈ A.vertexSet ∪ B.vertexSet := hsepAB.vertexSet_union.symm ▸ hx
                rcases hx_u with hxA | hxB
                · by_cases hxV₁ : x ∈ V₁
                  · exact Or.inl hxV₁
                  · exact Or.inr (Or.inl ⟨hxA, hxV₁⟩)
                · exact Or.inr (Or.inr hxB)
            · ext e
              change (e ∈ E₁ ∨ e ∈ E₂ ∨ e ∈ B.edgeSet) ↔ e ∈ H'.E
              constructor
              · rintro (he | he | he)
                · exact hsepAB.left_le.edgeSet_subset he.1
                · exact hsepAB.left_le.edgeSet_subset he.1
                · exact hsepAB.right_le.edgeSet_subset he
              · intro he
                have he_u : e ∈ A.edgeSet ∪ B.edgeSet := hsepAB.edgeSet_union.symm ▸ he
                rcases he_u with heA | heB
                · by_cases heE₁ : e ∈ E₁
                  · exact Or.inl heE₁
                  · exact Or.inr (Or.inl ⟨heA, heE₁⟩)
                · exact Or.inr (Or.inr heB)
            · ext e
              change (e ∈ E₁ ∧ (e ∈ E₂ ∨ e ∈ B.edgeSet)) ↔ e ∈ (∅ : Set (Set S))
              simp only [mem_empty_iff_false, iff_false]
              rintro ⟨he₁, he₂ | heB⟩
              · exact he₂.2 he₁
              · exact hsepAB.notMem_edgeSet_right he₁.1 heB
          have hsep₂ : H'.toHypergraph.IsSeparation A₂ (A₁ ∪ B) := by
            refine (isSeparation_iff_of_le hA₂_le (union_le hA₁_le hsepAB.right_le)).mpr
                ⟨?_, ?_, ?_⟩
            · ext x
              change (x ∈ V₂ ∨ x ∈ V₁ ∨ x ∈ B.vertexSet) ↔ x ∈ H'.V
              constructor
              · rintro (hx | hx | hx)
                · exact hsepAB.left_le.vertexSet_subset hx.1
                · exact hsepAB.left_le.vertexSet_subset hx.1
                · exact hsepAB.right_le.vertexSet_subset hx
              · intro hx
                have hx_u : x ∈ A.vertexSet ∪ B.vertexSet := hsepAB.vertexSet_union.symm ▸ hx
                rcases hx_u with hxA | hxB
                · by_cases hxV₁ : x ∈ V₁
                  · exact Or.inr (Or.inl hxV₁)
                  · exact Or.inl ⟨hxA, hxV₁⟩
                · exact Or.inr (Or.inr hxB)
            · ext e
              change (e ∈ E₂ ∨ e ∈ E₁ ∨ e ∈ B.edgeSet) ↔ e ∈ H'.E
              constructor
              · rintro (he | he | he)
                · exact hsepAB.left_le.edgeSet_subset he.1
                · exact hsepAB.left_le.edgeSet_subset he.1
                · exact hsepAB.right_le.edgeSet_subset he
              · intro he
                have he_u : e ∈ A.edgeSet ∪ B.edgeSet := hsepAB.edgeSet_union.symm ▸ he
                rcases he_u with heA | heB
                · by_cases heE₁ : e ∈ E₁
                  · exact Or.inr (Or.inl heE₁)
                  · exact Or.inl ⟨heA, heE₁⟩
                · exact Or.inr (Or.inr heB)
            · ext e
              change (e ∈ E₂ ∧ (e ∈ E₁ ∨ e ∈ B.edgeSet)) ↔ e ∈ (∅ : Set (Set S))
              simp only [mem_empty_iff_false, iff_false]
              rintro ⟨he₂, he₁ | heB⟩
              · exact he₂.2 he₁
              · exact hsepAB.notMem_edgeSet_right he₂.1 heB
          have hinter₁ : (A₁ ∩ (A₂ ∪ B)).vertexSet = V₁ ∩ B.vertexSet := by
            ext x
            change (x ∈ V₁ ∧ (x ∈ V₂ ∨ x ∈ B.vertexSet)) ↔ x ∈ V₁ ∩ B.vertexSet
            exact ⟨fun ⟨hx₁, hx₂⟩ => ⟨hx₁, hx₂.resolve_left fun h => h.2 hx₁⟩,
              fun ⟨hx₁, hxB⟩ => ⟨hx₁, Or.inr hxB⟩⟩
          have hinter₂ : (A₂ ∩ (A₁ ∪ B)).vertexSet = V₂ ∩ B.vertexSet := by
            ext x
            change (x ∈ V₂ ∧ (x ∈ V₁ ∨ x ∈ B.vertexSet)) ↔ x ∈ V₂ ∩ B.vertexSet
            exact ⟨fun ⟨hx₂, hx₁⟩ => ⟨hx₂, hx₁.resolve_left fun h => hx₂.2 h⟩,
              fun ⟨hx₂, hxB⟩ => ⟨hx₂, Or.inr hxB⟩⟩
          have hord_sum : separationOrder A₁ (A₂ ∪ B) + separationOrder A₂ (A₁ ∪ B) =
              separationOrder A B := by
            change (A₁ ∩ (A₂ ∪ B)).vertexSet.ncard + (A₂ ∩ (A₁ ∪ B)).vertexSet.ncard =
              (A ∩ B).vertexSet.ncard
            have hdisj : Disjoint (V₁ ∩ B.vertexSet) (V₂ ∩ B.vertexSet) :=
              Set.disjoint_left.mpr fun x ⟨hx₁, _⟩ ⟨hx₂, _⟩ => hx₂.2 hx₁
            have hfin₁ : (V₁ ∩ B.vertexSet).Finite :=
              (hfinA_V.sep _).subset inter_subset_left
            have hfin₂ : (V₂ ∩ B.vertexSet).Finite :=
              (hfinA_V.subset sdiff_subset).subset inter_subset_left
            rw [hinter₁, hinter₂, ← Set.ncard_union_eq hdisj hfin₁ hfin₂]
            congr 1
            ext x
            exact ⟨by rintro (⟨hx, hxB⟩ | ⟨hx, hxB⟩) <;> exact ⟨hx.1, hxB⟩,
              fun ⟨hxA, hxB⟩ => by
                by_cases hx₁ : x ∈ V₁
                · exact Or.inl ⟨hx₁, hxB⟩
                · exact Or.inr ⟨⟨hxA, hx₁⟩, hxB⟩⟩
          have hmem₁ : (A₁, A₂ ∪ B) ∈ T' :=
            GM10.theorem_2_9_proof hT' hAB hsep₁ (by omega) (Or.inr (Or.inl fun _ h => h.1))
          have hmem₂ : (A₂, A₁ ∪ B) ∈ T' :=
            GM10.theorem_2_9_proof hT' hAB hsep₂ (by omega) (Or.inr (Or.inl sdiff_subset))
          have hV_sum : V₁.ncard + V₂.ncard = n := by
            have hdisj : Disjoint V₁ V₂ :=
              Set.disjoint_left.mpr fun x hx₁ hx₂ => hx₂.2 hx₁
            rw [← hn, ← Set.ncard_union_eq hdisj
              (hfinA_V.subset fun _ h => h.1)
              (hfinA_V.subset sdiff_subset)]
            congr 1
            ext x
            exact ⟨by rintro (hx | hx) <;> exact hx.1,
              fun hx => by
                by_cases hx₁ : x ∈ V₁
                · exact Or.inl hx₁
                · exact Or.inr ⟨hx, hx₁⟩⟩
          have hV₁_pos : 0 < V₁.ncard :=
            (Set.ncard_pos (hfinA_V.sep _)).mpr ⟨v, hvV₁⟩
          have hV₂_pos : 0 < V₂.ncard :=
            (Set.ncard_pos (hfinA_V.subset sdiff_subset)).mpr ⟨u₀, hu₀V₂⟩
          have hle₁ := ih V₁.ncard (by omega) A₁ (A₂ ∪ B) rfl hmem₁
          have hle₂ := ih V₂.ncard (by omega) A₂ (A₁ ∪ B) rfl hmem₂
          have hX_sum : (X ∩ A₁.vertexSet).ncard + (X ∩ A₂.vertexSet).ncard =
              (X ∩ A.vertexSet).ncard := by
            change (X ∩ V₁).ncard + (X ∩ V₂).ncard = (X ∩ A.vertexSet).ncard
            have hdisj : Disjoint (X ∩ V₁) (X ∩ V₂) :=
              Set.disjoint_left.mpr fun x ⟨_, hx₁⟩ ⟨_, hx₂⟩ => hx₂.2 hx₁
            have hfin₁ : (X ∩ V₁).Finite :=
              (hfinA_V.sep _).subset inter_subset_right
            have hfin₂ : (X ∩ V₂).Finite :=
              (hfinA_V.subset sdiff_subset).subset inter_subset_right
            rw [← Set.ncard_union_eq hdisj hfin₁ hfin₂]
            congr 1
            ext x
            exact ⟨by rintro (⟨hxX, hx⟩ | ⟨hxX, hx⟩) <;> exact ⟨hxX, hx.1⟩,
              fun ⟨hxX, hxA⟩ => by
                by_cases hx₁ : x ∈ V₁
                · exact Or.inl ⟨hxX, hx₁⟩
                · exact Or.inr ⟨hxX, ⟨hxA, hx₁⟩⟩⟩
          omega
        -- Claim (2): for every `u ∈ V(A)`, `d' {u} {v} ≤ 2 * separationOrder A B`.
        have hClaim2 : ∀ u ∈ A.vertexSet, d' {u} {v} ≤ 2 * separationOrder A B := by
          intro u huA
          have huH' : u ∈ H'.V := hsepAB.left_le.vertexSet_subset huA
          by_cases huv : u = v
          · subst huv
            rw [hd'_refl {u} (Or.inl (Or.inl ⟨u, huH', rfl⟩))]
            omega
          · obtain ⟨_, ⟨W, hW_V, _⟩⟩ : u ∈ V₁ := hV₁_eq ▸ huA
            obtain ⟨W', hW'_sim, hW'_sub⟩ := exists_simple_subwalk W
            let P := walkDrawing H' W'
            have hP_path : P.IsPathBetween u v := GM11.walkDrawing_isPathBetween H' hW'_sim
            have hP_sub : P.IsSubdrawing H' := GM11.walkDrawing_isSubdrawing H' W'
            have hP_V : P.V ⊆ A.vertexSet := by
              rw [GM11.walkDrawing_V]
              exact fun x hx => hW_V x (hW'_sub x hx)
            exact GM12.theorem_4_1_proof H' P θ' T' d' A B u v hS hConn hComp.hasMetric' huH' hvH'
              hP_path hP_sub hAB hP_V
        have hord_lt_X : separationOrder A B < X.ncard :=
          lt_of_lt_of_le hlt_ord
            (Set.ncard_le_ncard inter_subset_left (H.finite_V.subset hFree.1))
        -- Claim (3): every `u ∈ V(A)` is in `V(H)` with `d z {u} > lam + 2`, and every edge of `H'`
        -- incident with `u` is in `H₀.E`.
        have hClaim3_V : ∀ u ∈ A.vertexSet, u ∈ H.V ∧ lam + 2 < d z {u} := by
          intro u huA
          have huH' : u ∈ H'.V := hsepAB.left_le.vertexSet_subset huA
          have hvH : v ∈ H.V := hFree.1 hvX
          have hd'_uv := hClaim2 u huA
          obtain ⟨au, hau, hu_au⟩ := exists_atom_of_point H u
          have hcomp_uv := hComp.dist_le u v
          rw [pointDist_eq_of_mem_atom (d := d) hau (Or.inl (Or.inl ⟨v, hvH, rfl⟩)) hu_au
              (Set.mem_singleton v),
            pointDist_eq_of_mem_atom (d := d') (Or.inl (Or.inl ⟨u, huH', rfl⟩))
              (Or.inl (Or.inl ⟨v, hvH', rfl⟩))
              (Set.mem_singleton u) (Set.mem_singleton v)] at hcomp_uv
          dsimp at hcomp_uv
          have htri_z := hd_tri z hz au hau {v} (Or.inl (Or.inl ⟨v, hvH, rfl⟩))
          have hzv := hDistX v hvX
          have hlt_au : lam + 2 < d z au := by omega
          have hau_H' : au ∈ H'.A := hAtoms au hau (by omega)
          have hau_eq : au = {u} :=
            atom_eq_of_mem hau_H' (Or.inl (Or.inl ⟨u, huH', rfl⟩)) hu_au (Set.mem_singleton u)
          rw [hau_eq] at hau hlt_au
          exact ⟨vertex_mem_V_of_mem_A hS huH' hau, hlt_au⟩
        have hClaim3_E : ∀ u ∈ A.vertexSet, ∀ e ∈ H'.E, u ∈ closure e → e ∈ H₀.E := by
          intro u huA e he' hue
          have huH' : u ∈ H'.V := hsepAB.left_le.vertexSet_subset huA
          have hvH : v ∈ H.V := hFree.1 hvX
          have hd'_uv := hClaim2 u huA
          have hd'_ue : d' {u} e ≤ 2 := hd'_inc.2 u huH' e he' hue
          have hd'_ev : d' e {v} ≤ 2 * X.ncard := by
            have h1 := hd'_tri e (Or.inl (Or.inr he')) {u} (Or.inl (Or.inl ⟨u, huH', rfl⟩))
              {v} (Or.inl (Or.inl ⟨v, hvH', rfl⟩))
            have h2 := hd'_symm {u} (Or.inl (Or.inl ⟨u, huH', rfl⟩)) e (Or.inl (Or.inr he'))
            omega
          obtain ⟨σ, hσe⟩ := atom_nonempty (Or.inl (Or.inr he') : e ∈ H'.A)
          obtain ⟨aσ, haσ, hσ_aσ⟩ := exists_atom_of_point H σ
          have hcomp_σv := hComp.dist_le σ v
          rw [pointDist_eq_of_mem_atom (d := d) haσ (Or.inl (Or.inl ⟨v, hvH, rfl⟩)) hσ_aσ
              (Set.mem_singleton v),
            pointDist_eq_of_mem_atom (d := d') (Or.inl (Or.inr he'))
              (Or.inl (Or.inl ⟨v, hvH', rfl⟩))
              hσe (Set.mem_singleton v)] at hcomp_σv
          dsimp at hcomp_σv
          have htri_z := hd_tri z hz aσ haσ {v} (Or.inl (Or.inl ⟨v, hvH, rfl⟩))
          have hzv := hDistX v hvX
          have hlt_aσ : lam < d z aσ := by omega
          have haσ_H' : aσ ∈ H'.A := hAtoms aσ haσ hlt_aσ
          have haσ_eq : aσ = e :=
            atom_eq_of_mem haσ_H' (Or.inl (Or.inr he')) hσ_aσ hσe
          rw [haσ_eq] at haσ hlt_aσ
          have heH : e ∈ H.E := edge_mem_E_of_mem_A hS he' haσ
          rw [hH₀_eq, H.span_E]
          exact ⟨⟨heH, hlt_aσ⟩, heH⟩
        -- Claim (4): for all `u ∈ V(A)`, every edge of `H` incident with `u` is in `H₀.E`.
        have hClaim4 : ∀ u ∈ A.vertexSet, ∀ e ∈ H.E, u ∈ closure e → e ∈ H₀.E := by
          intro u huA e heH hue
          obtain ⟨huH, hlt_u⟩ := hClaim3_V u huA
          have hd_ue : d {u} e ≤ 2 := hd_inc.2 u huH e heH hue
          have htri := hd_tri z hz e (Or.inl (Or.inr heH)) {u} (Or.inl (Or.inl ⟨u, huH, rfl⟩))
          have hsym := hd_symm {u} (Or.inl (Or.inl ⟨u, huH, rfl⟩)) e (Or.inl (Or.inr heH))
          rw [hH₀_eq, H.span_E]
          exact ⟨⟨heH, by omega⟩, heH⟩
        -- Construct `(A, C)` in `H` such that `A ∩ C = A ∩ B` and `C ∩ H₀ = B ∩ H₀`.
        have hA_le_H : A ≤ H.toHypergraph := by
          refine ⟨fun u huA => (hClaim3_V u huA).1,
            fun e heA => ?_, fun e heA => ?_⟩
          · obtain ⟨u, hu_inc⟩ : (A.ends e).Nonempty := by
              have he' : e ∈ H'.E := hsepAB.left_le.edgeSet_subset heA
              obtain ⟨u, hue, huV'⟩ := edge_closure_inter_V_nonempty he'
              refine ⟨u, ?_⟩
              rw [← hsepAB.left_le.ends_eq e heA]
              exact ⟨he', huV', hue⟩
            have huA : u ∈ A.vertexSet := A.vertex_mem_of_inc hu_inc
            have hinc' : H'.toHypergraph.Inc e u := by
              change u ∈ H'.toHypergraph.ends e
              rw [hsepAB.left_le.ends_eq e heA]
              exact hu_inc
            exact hSubH₀H.2 (hClaim3_E u huA e hinc'.1 hinc'.2.2)
          · ext u
            change (e ∈ H.E ∧ u ∈ H.V ∧ u ∈ closure e) ↔ u ∈ A.ends e
            rw [← hsepAB.left_le.ends_eq e heA]
            change (e ∈ H.E ∧ u ∈ H.V ∧ u ∈ closure e) ↔ (e ∈ H'.E ∧ u ∈ H'.V ∧ u ∈ closure e)
            constructor
            · rintro ⟨heH, huH, hue⟩
              have he' : e ∈ H'.E := hsepAB.left_le.edgeSet_subset heA
              have hu_in : u ∈ closure e ∩ H.V := ⟨hue, huH⟩
              obtain ⟨w, hw_inc⟩ : (A.ends e).Nonempty := by
                obtain ⟨w, hwe, hwV'⟩ := edge_closure_inter_V_nonempty he'
                refine ⟨w, ?_⟩
                rw [← hsepAB.left_le.ends_eq e heA]
                exact ⟨he', hwV', hwe⟩
              have hwA : w ∈ A.vertexSet := A.vertex_mem_of_inc hw_inc
              have hinc' : H'.toHypergraph.Inc e w := by
                change w ∈ H'.toHypergraph.ends e
                rw [hsepAB.left_le.ends_eq e heA]
                exact hw_inc
              have he₀ : e ∈ H₀.E := hClaim3_E w hwA e hinc'.1 hinc'.2.2
              rw [← hSubH₀H.closure_inter_V he₀, hSubH₀H'.closure_inter_V he₀] at hu_in
              exact ⟨he', hu_in.2, hue⟩
            · rintro ⟨he', hu', hue⟩
              have huA : u ∈ A.vertexSet := by
                have : u ∈ A.ends e := by
                  rw [← hsepAB.left_le.ends_eq e heA]
                  exact ⟨he', hu', hue⟩
                exact A.vertex_mem_of_inc this
              exact ⟨hSubH₀H.2 (hClaim3_E u huA e he' hue), (hClaim3_V u huA).1, hue⟩
        let C : Hypergraph S (Set S) :=
          { vertexSet := (H.V \ A.vertexSet) ∪ (A.vertexSet ∩ B.vertexSet)
            edgeSet := H.E \ A.edgeSet
            incSet := Hypergraph.incOf fun e u ↦ H.toHypergraph.Inc e u ∧ e ∈ H.E \ A.edgeSet
            vertex_mem_of_inc e u h := by
              by_cases huA : u ∈ A.vertexSet
              · refine Or.inr ⟨huA, ?_⟩
                have he₀ : e ∈ H₀.E := hClaim4 u huA e h.1.1 h.1.2.2
                have he' : e ∈ H'.E := hSubH₀H'.2 he₀
                have he_u : e ∈ A.edgeSet ∪ B.edgeSet := hsepAB.edgeSet_union.symm ▸ he'
                have heB : e ∈ B.edgeSet := he_u.resolve_left h.2.2
                have hinc' : H'.toHypergraph.Inc e u :=
                  ⟨he', hsepAB.left_le.vertexSet_subset huA, h.1.2.2⟩
                have huB_ends : u ∈ B.ends e := by
                  rw [← hsepAB.right_le.ends_eq e heB]
                  exact hinc'
                exact B.vertex_mem_of_inc huB_ends
              · exact Or.inl ⟨h.1.2.1, huA⟩
            edge_mem_of_inc _ _ h := h.2
            vertexSet_finite := H.finite_V.subset
              (union_subset sdiff_subset (inter_subset_left.trans hA_le_H.vertexSet_subset))
            edgeSet_finite := H.finite_edges.subset sdiff_subset }
        have hC_le_H : C ≤ H.toHypergraph := by
          refine ⟨union_subset sdiff_subset (inter_subset_left.trans hA_le_H.vertexSet_subset),
            sdiff_subset, fun e heC => ?_⟩
          ext u
          exact ⟨fun h => ⟨h, heC⟩, fun h => h.1⟩
        have hsepAC : H.toHypergraph.IsSeparation A C := by
          refine (isSeparation_iff_of_le hA_le_H hC_le_H).mpr ⟨?_, ?_, ?_⟩
          · ext x
            change (x ∈ A.vertexSet ∨ x ∈ (H.V \ A.vertexSet) ∪ (A.vertexSet ∩ B.vertexSet)) ↔
              x ∈ H.V
            constructor
            · rintro (hxA | ⟨hxH, _⟩ | ⟨hxA, _⟩)
              · exact hA_le_H.vertexSet_subset hxA
              · exact hxH
              · exact hA_le_H.vertexSet_subset hxA
            · intro hxH
              by_cases hxA : x ∈ A.vertexSet
              · exact Or.inl hxA
              · exact Or.inr (Or.inl ⟨hxH, hxA⟩)
          · ext e
            change (e ∈ A.edgeSet ∨ e ∈ H.E \ A.edgeSet) ↔ e ∈ H.E
            constructor
            · rintro (heA | ⟨heH, _⟩)
              · exact hA_le_H.edgeSet_subset heA
              · exact heH
            · intro heH
              by_cases heA : e ∈ A.edgeSet
              · exact Or.inl heA
              · exact Or.inr ⟨heH, heA⟩
          · ext e
            change (e ∈ A.edgeSet ∧ e ∈ H.E \ A.edgeSet) ↔ e ∈ (∅ : Set (Set S))
            simp only [mem_sdiff, mem_empty_iff_false, iff_false]
            exact fun ⟨heA, _, henot⟩ => henot heA
        have hinterAC : (A ∩ C).vertexSet = (A ∩ B).vertexSet := by
          ext x
          change (x ∈ A.vertexSet ∧ (x ∈ H.V \ A.vertexSet ∨ x ∈ A.vertexSet ∧ x ∈ B.vertexSet)) ↔
            x ∈ A.vertexSet ∧ x ∈ B.vertexSet
          exact ⟨fun ⟨hxA, h⟩ => ⟨hxA, (h.resolve_left fun h' => h'.2 hxA).2⟩,
            fun ⟨hxA, hxB⟩ => ⟨hxA, Or.inr ⟨hxA, hxB⟩⟩⟩
        have hordAC_eq : separationOrder A C = separationOrder A B :=
          congrArg Set.ncard hinterAC
        have hordAC_lt : separationOrder A C < θ' := hordAC_eq.symm ▸ hordAB
        have hAC_in_T : (A, C) ∈ T := by
          rcases hMetric.1.2.1.axiom1 hsepAC (by omega) with hAC | hCA
          · exact hAC
          · have hCA₀ : (C ∩ H₀.toHypergraph, A ∩ H₀.toHypergraph) ∈ T₀ :=
              hMem₀_710 C A hCA (by rwa [separationOrder_comm])
            have hBA_in_T' : (B, A) ∈ T' := by
              rw [hIndEq]
              refine ⟨hsepAB.symm, by rwa [separationOrder_comm],
                (C ∩ H₀.toHypergraph, A ∩ H₀.toHypergraph), hCA₀, ?_⟩
              ext e
              change e ∈ (H.E \ A.edgeSet) ∩ H₀.E ↔ e ∈ B.edgeSet ∩ H₀.E
              refine and_congr_left fun he₀ => ?_
              have heH : e ∈ H.E := hSubH₀H.2 he₀
              have he' : e ∈ H'.E := hSubH₀H'.2 he₀
              have he_u : e ∈ A.edgeSet ∪ B.edgeSet := hsepAB.edgeSet_union.symm ▸ he'
              constructor
              · rintro ⟨_, henotA⟩
                exact he_u.resolve_left henotA
              · intro heB
                exact ⟨heH, fun heA => hsepAB.notMem_edgeSet_right heA heB⟩
            exact False.elim (GM10.theorem_2_1_proof hT' hAB hBA_in_T')
        have hFreeXA : IsFreeSet H.toHypergraph T θ (X ∩ A.vertexSet) :=
          GM14.freeSet_subset hMetric.1.2.1 hFree inter_subset_left
        have hle_ord := hFreeXA.2.2 hAC_in_T inter_subset_right
        omega
    refine ⟨hX_sub_H', hX_le_θ', fun A B hAB hXsub => ?_⟩
    have hXA : X ∩ A.vertexSet = X := Set.inter_eq_left.mpr hXsub
    have hle := hMain A.vertexSet.ncard A B rfl hAB
    rwa [hXA] at hle
  · have hX_emp : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hXne
    subst hX_emp
    exact ⟨empty_subset _, by simp, fun _ _ _ _ => by simp⟩

end PaperLib.GraphMinor.GM15
