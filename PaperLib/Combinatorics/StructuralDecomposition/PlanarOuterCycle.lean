module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycle
public import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut

import PaperLib.Topology.Path.Arc

/-!
# Outer-Cycle Planar Drawings, Existence, and Subgraph Boundaries

This module defines outer-cycle planar drawings (`IsOuterCycleDrawing`), proves the combinatorial
four-point alternating-path crossing obstruction (`exists_mem_support_of_alternating`), proves
that every finite $2$-vertex-connected planar drawing admits an outer cycle
(`exists_isOuterCycleDrawing`), and develops outer-boundary preservation lemmas for subgraphs
(blocks, walks avoiding a cycle, and inherited outer-cycle vertices and edges).
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Set SimpleGraph TauCeti
open scoped unitInterval

section OuterCycle

variable {V : Type*}

/-- A planar drawing `(ν, γ)` of `G` with outer boundary cycle `C`: `C` is a simple cycle of `G`
and every vertex and edge trace of `G` lies in `filledHull (cycleCurve ν γ C)`. -/
structure IsOuterCycleDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (C : List V) : Prop where
  drawing : G.IsPlanarDrawing ν γ
  cycle : IsSimpleCycle G C
  vertex_mem_filledHull : ∀ x : V, ν x ∈ filledHull (cycleCurve ν γ C)
  edge_subset_filledHull : ∀ ⦃u v : V⦄ (h : G.Adj u v),
    range (γ h) ⊆ filledHull (cycleCurve ν γ C)

lemma IsOuterCycleDrawing.isJordanCurve {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) : IsJordanCurve (cycleCurve ν γ C) :=
  IsPlanarDrawing.isJordanCurve_cycleCurve h.drawing h.cycle

lemma IsOuterCycleDrawing.rotate {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) (k : ℕ) : IsOuterCycleDrawing G ν γ (C.rotate k) where
  drawing := h.drawing
  cycle := h.cycle.rotate k
  vertex_mem_filledHull x := by rw [cycleCurve_rotate]; exact h.vertex_mem_filledHull x
  edge_subset_filledHull _ _ huv := by rw [cycleCurve_rotate]; exact h.edge_subset_filledHull huv

lemma IsOuterCycleDrawing.reverse {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) : IsOuterCycleDrawing G ν γ C.reverse where
  drawing := h.drawing
  cycle := h.cycle.reverse
  vertex_mem_filledHull x := by rw [cycleCurve_reverse]; exact h.vertex_mem_filledHull x
  edge_subset_filledHull _ _ huv := by rw [cycleCurve_reverse]; exact h.edge_subset_filledHull huv

lemma IsOuterCycleDrawing.map_homeomorph {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) (e : ℂ ≃ₜ ℂ) :
    IsOuterCycleDrawing G (e ∘ ν) (fun _ _ huv ↦ (γ huv).map e.continuous) C where
  drawing := h.drawing.map_homeomorph e
  cycle := h.cycle
  vertex_mem_filledHull x := by
    rw [cycleCurve_map_homeomorph, ← image_filledHull_homeomorph]
    exact mem_image_of_mem e (h.vertex_mem_filledHull x)
  edge_subset_filledHull u v huv := by
    rw [cycleCurve_map_homeomorph, ← image_filledHull_homeomorph]
    rintro _ ⟨t, rfl⟩
    exact mem_image_of_mem e (h.edge_subset_filledHull huv (mem_range_self t))

lemma IsOuterCycleDrawing.walkPath_range_subset_filledHull {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {u v : V} (p : G.Walk u v) :
    range (walkPath γ p) ⊆ filledHull (cycleCurve ν γ C) := by
  intro z hz
  rw [mem_range_walkPath_iff_edges h.drawing] at hz
  rcases hz with rfl | ⟨a, b, hab, _, hzab⟩
  · exact h.vertex_mem_filledHull u
  · exact h.edge_subset_filledHull hab hzab

lemma IsOuterCycleDrawing.vertex_mem_jordanInside_of_notMem {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {x : V} (hx : x ∉ C) :
    ν x ∈ jordanInside (cycleCurve ν γ C) :=
  mem_jordanInside_iff.mpr
    ⟨h.vertex_mem_filledHull x,
      mt (IsPlanarDrawing.mem_cycleCurve_vertex_iff h.drawing h.cycle).mp hx⟩

lemma IsOuterCycleDrawing.edge_image_Ioo_subset_jordanInside {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {u v : V} (huv : G.Adj u v) (he : s(u, v) ∉ cycleEdgeSet C) :
    γ huv '' Ioo (0 : I) 1 ⊆ jordanInside (cycleCurve ν γ C) := fun _ hz ↦
  mem_jordanInside_iff.mpr
    ⟨h.edge_subset_filledHull huv (image_subset_range _ _ hz),
      disjoint_left.mp (IsPlanarDrawing.disjoint_image_Ioo_cycleCurve h.drawing huv he) hz⟩

lemma IsOuterCycleDrawing.mono_same_cycle {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) (hCH : IsSimpleCycle H C) :
    IsOuterCycleDrawing H ν (fun _ _ huv ↦ γ (hle huv)) C := by
  have hcurve : cycleCurve ν (fun _ _ huv ↦ γ (hle huv)) C = cycleCurve ν γ C := by
    ext z
    simp only [mem_cycleCurve_iff]
    constructor
    · rintro ⟨u, v, huv, he, hz⟩; exact ⟨u, v, hle huv, he, hz⟩
    · rintro ⟨u, v, huv, he, hz⟩; exact ⟨u, v, hCH.adj_of_mem_cycleEdgeSet he, he, hz⟩
  refine ⟨h.drawing.mono hle, hCH, fun x ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [hcurve]; exact h.vertex_mem_filledHull x
  · rw [hcurve]; exact h.edge_subset_filledHull (hle huv)

end OuterCycle

/-! ### 2. Combinatorial four-point alternating-path crossing obstruction -/

section Crossing

variable {V : Type*}

/-- If the planar traces of two walks `p, q` in a planar drawing intersect, then `p` and `q` share
a vertex in their supports. -/
theorem IsPlanarDrawing.exists_mem_support_of_range_walkPath_inter_nonempty
    {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {u₁ v₁ u₂ v₂ : V} {p : G.Walk u₁ v₁} {q : G.Walk u₂ v₂}
    (hne : (range (walkPath γ p) ∩ range (walkPath γ q)).Nonempty) :
    ∃ x : V, x ∈ p.support ∧ x ∈ q.support := by
  obtain ⟨z, hzp, hzq⟩ := hne
  rw [mem_range_walkPath_iff_edges hD] at hzp hzq
  rcases hzp with rfl | ⟨a₁, b₁, h₁, he₁, hz₁⟩
  · rcases hzq with hEq | ⟨a₂, b₂, h₂, he₂, hz₂⟩
    · have hu := hD.injective_vertex hEq
      exact ⟨u₁, p.start_mem_support, hu ▸ q.start_mem_support⟩
    · by_cases h1 : u₁ = a₂
      · exact ⟨u₁, p.start_mem_support, h1 ▸ q.fst_mem_support_of_mem_edges he₂⟩
      · by_cases h2 : u₁ = b₂
        · exact ⟨u₁, p.start_mem_support, h2 ▸ q.snd_mem_support_of_mem_edges he₂⟩
        · exact (hD.vertex_notMem_range h₂ h1 h2 hz₂).elim
  · rcases hzq with rfl | ⟨a₂, b₂, h₂, he₂, hz₂⟩
    · by_cases h1 : u₂ = a₁
      · exact ⟨u₂, h1 ▸ p.fst_mem_support_of_mem_edges he₁, q.start_mem_support⟩
      · by_cases h2 : u₂ = b₁
        · exact ⟨u₂, h2 ▸ p.snd_mem_support_of_mem_edges he₁, q.start_mem_support⟩
        · exact (hD.vertex_notMem_range h₁ h1 h2 hz₁).elim
    · by_cases hEqE : s(a₁, b₁) = s(a₂, b₂)
      · rcases Sym2.eq_iff.mp hEqE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a₁, p.fst_mem_support_of_mem_edges he₁, q.fst_mem_support_of_mem_edges he₂⟩
        · exact ⟨a₁, p.fst_mem_support_of_mem_edges he₁, q.snd_mem_support_of_mem_edges he₂⟩
      · obtain ⟨rfl | rfl, hEq | hEq⟩ :=
          hD.endpoints_of_mem_inter_range h₁ h₂ hEqE hz₁ hz₂
        · have h := hD.injective_vertex hEq
          exact ⟨a₁, p.fst_mem_support_of_mem_edges he₁, h ▸ q.fst_mem_support_of_mem_edges he₂⟩
        · have h := hD.injective_vertex hEq
          exact ⟨a₁, p.fst_mem_support_of_mem_edges he₁, h ▸ q.snd_mem_support_of_mem_edges he₂⟩
        · have h := hD.injective_vertex hEq
          exact ⟨b₁, p.snd_mem_support_of_mem_edges he₁, h ▸ q.fst_mem_support_of_mem_edges he₂⟩
        · have h := hD.injective_vertex hEq
          exact ⟨b₁, p.snd_mem_support_of_mem_edges he₁, h ▸ q.snd_mem_support_of_mem_edges he₂⟩

/-- **Planar alternating-path crossing theorem**: in an outer-cycle drawing `IsOuterCycleDrawing`
with outer cycle `C`, any walk from `C[i]` to `C[k]` and any walk from `C[j]` to `C[l]` with
`i < j < k < l < C.length` must share a vertex. -/
theorem IsOuterCycleDrawing.exists_mem_support_of_alternating {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C : List V}
    (h : IsOuterCycleDrawing G ν γ C) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < C.length)
    (p : G.Walk (C[i]'(by omega)) (C[k]'(by omega)))
    (q : G.Walk (C[j]'(by omega)) (C[l]'hl)) :
    ∃ x : V, x ∈ p.support ∧ x ∈ q.support := by
  have hsep := IsPlanarDrawing.curveSeparates_cycleCurve h.drawing h.cycle hij hjk hkl hl
  have hne := h.isJordanCurve.range_inter_nonempty_of_curveSeparates_filledHull hsep
    (h.walkPath_range_subset_filledHull p) (h.walkPath_range_subset_filledHull q)
  exact IsPlanarDrawing.exists_mem_support_of_range_walkPath_inter_nonempty h.drawing hne

end Crossing

/-! ### 3. Existence of an outer cycle for every finite 2-connected planar drawing -/

section Existence

variable {V : Type*}

private lemma exists_cycle_bigger_filledHull {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C : List V} (hC : IsSimpleCycle G C) {a b : V} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    {R : G.Walk a b} (hR : R.IsPath)
    (hR_int : ∀ x ∈ R.support, x ≠ a → x ≠ b → x ∉ C)
    (hR_edge : ∀ e ∈ R.edges, e ∉ cycleEdgeSet C)
    (hnotIn : ¬ walkPath γ R '' Ioo (0 : I) 1 ⊆ jordanInside (cycleCurve ν γ C)) :
    ∃ C' : List V, IsSimpleCycle G C' ∧
      filledHull (cycleCurve ν γ C) ⊆ filledHull (cycleCurve ν γ C') ∧
      range (walkPath γ R) ⊆ filledHull (cycleCurve ν γ C') := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hV₁₂, hcovV, hcovE, hE₁₂⟩ := hC.split_at ha hb hab
  have hV₁R : ∀ x ∈ P₁.support, x ∈ R.support → x = a ∨ x = b := fun x hx1 hxR ↦ by
    by_contra hnot
    push Not at hnot
    exact hR_int x hxR hnot.1 hnot.2 ((hcovV x).mpr (Or.inl hx1))
  have hVR₂ : ∀ x ∈ R.support, x ∈ P₂.support → x = a ∨ x = b := fun x hxR hx2 ↦ by
    by_contra hnot
    push Not at hnot
    exact hR_int x hxR hnot.1 hnot.2 ((hcovV x).mpr (Or.inr hx2))
  have hE₁R : ∀ e ∈ P₁.edges, e ∉ R.edges := fun e he1 heR ↦
    hR_edge e heR ((hcovE e).mpr (Or.inl he1))
  have hER₂ : ∀ e ∈ R.edges, e ∉ P₂.edges := fun e heR he2 ↦
    hR_edge e heR ((hcovE e).mpr (Or.inr he2))
  have htriad : IsThetaTriad (walkPath γ P₁) (walkPath γ R) (walkPath γ P₂) :=
    IsPlanarDrawing.isThetaTriad_of_paths hD hab hP₁ hR hP₂ hV₁R hVR₂ hV₁₂ hE₁R hER₂ hE₁₂
  have hC_eq : cycleCurve ν γ C = range (walkPath γ P₁) ∪ range (walkPath γ P₂) :=
    cycleCurve_eq_range_union hD hab hcovE
  rcases htriad.crosscut_trichotomy with hcrossR | hcross₂ | hcross₁
  · rw [← hC_eq, ← jordanInside_def] at hcrossR
    exact (hnotIn hcrossR).elim
  · obtain ⟨C', hC', -, hcovE'⟩ := IsSimpleCycle.of_two_paths hab hP₁ hR hV₁R hE₁R
    have hC'_eq : cycleCurve ν γ C' = range (walkPath γ P₁) ∪ range (walkPath γ R) :=
      cycleCurve_eq_range_union hD hab hcovE'
    have hfh := htriad.filledHull_thetaSet_eq_of_crosscut_left_mid hcross₂
    refine ⟨C', hC', ?_, ?_⟩
    · rw [hC_eq, hC'_eq, ← hfh]
      exact filledHull_mono (union_subset (range_left_subset_thetaSet _ _ _)
        (range_right_subset_thetaSet _ _ _))
    · rw [hC'_eq]
      exact subset_union_right.trans subset_filledHull
  · obtain ⟨C', hC', -, hcovE'⟩ := IsSimpleCycle.of_two_paths hab hR hP₂ hVR₂ hER₂
    have hC'_eq : cycleCurve ν γ C' = range (walkPath γ R) ∪ range (walkPath γ P₂) :=
      cycleCurve_eq_range_union hD hab hcovE'
    have hfh := htriad.filledHull_thetaSet_eq_of_crosscut_mid_right hcross₁
    refine ⟨C', hC', ?_, ?_⟩
    · rw [hC_eq, hC'_eq, ← hfh]
      exact filledHull_mono (union_subset (range_left_subset_thetaSet _ _ _)
        (range_right_subset_thetaSet _ _ _))
    · rw [hC'_eq]
      exact subset_union_left.trans subset_filledHull

private lemma mem_closure_image_Ioo_endpoints {a b : ℂ} (γ : _root_.Path a b) :
    a ∈ closure (γ '' Ioo (0 : I) 1) ∧ b ∈ closure (γ '' Ioo (0 : I) 1) := by
  have hcl : closure (Ioo (0 : I) 1) = univ := by
    refine eq_univ_iff_forall.mpr fun t ↦ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · let s : I := ⟨(t : ℝ) + δ / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
      refine ⟨s, ⟨Subtype.mk_lt_mk.mpr (show (0 : ℝ) < (t : ℝ) + δ / 2 by linarith [t.property.1]),
        Subtype.mk_lt_mk.mpr (show (t : ℝ) + δ / 2 < 1 by linarith)⟩, ?_⟩
      change dist (t : ℝ) ((t : ℝ) + δ / 2) < ε
      rw [Real.dist_eq]
      have hsub : (t : ℝ) - ((t : ℝ) + δ / 2) = -(δ / 2) := by ring
      rw [hsub, abs_neg, abs_of_pos (half_pos hδ_pos)]
      linarith
    · push Not at ht
      let s : I := ⟨(t : ℝ) - δ / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
      refine ⟨s, ⟨Subtype.mk_lt_mk.mpr (show (0 : ℝ) < (t : ℝ) - δ / 2 by linarith),
        Subtype.mk_lt_mk.mpr (show (t : ℝ) - δ / 2 < 1 by linarith [t.property.2])⟩, ?_⟩
      change dist (t : ℝ) ((t : ℝ) - δ / 2) < ε
      rw [Real.dist_eq]
      have hsub : (t : ℝ) - ((t : ℝ) - δ / 2) = δ / 2 := by ring
      rw [hsub, abs_of_pos (half_pos hδ_pos)]
      linarith
  have hsub := image_closure_subset_closure_image γ.continuous (s := Ioo (0 : I) 1)
  rw [hcl, image_univ] at hsub
  exact ⟨hsub γ.source_mem_range, hsub γ.target_mem_range⟩

/-- Every finite $2$-vertex-connected planar drawing admits an outer cycle enclosing the entire
graph. -/
theorem exists_isOuterCycleDrawing [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (h2 : G.IsVertexConnected 2) (hD : G.IsPlanarDrawing ν γ) :
    ∃ C : List V, IsOuterCycleDrawing G ν γ C := by
  classical
  let encV : List V → Set V := fun C ↦ {x | ν x ∈ filledHull (cycleCurve ν γ C)}
  let encE : List V → Set (Sym2 V) := fun C ↦
    {e | ∃ (u v : V) (h : G.Adj u v), e = s(u, v) ∧ range (γ h) ⊆ filledHull (cycleCurve ν γ C)}
  let score : List V → ℕ := fun C ↦ (encV C).ncard + (encE C).ncard
  let N : ℕ := Nat.card V + Nat.card (Sym2 V)
  have hscore_le : ∀ C : List V, score C ≤ N := fun C ↦ by
    have h1 : (encV C).ncard ≤ Nat.card V := by
      simpa only [ncard_univ] using ncard_le_ncard (subset_univ (encV C)) (toFinite univ)
    have h2' : (encE C).ncard ≤ Nat.card (Sym2 V) := by
      simpa only [ncard_univ] using ncard_le_ncard (subset_univ (encE C)) (toFinite univ)
    exact Nat.add_le_add h1 h2'
  let S : Finset ℕ :=
    (Finset.range (N + 1)).filter (fun m ↦ ∃ C : List V, IsSimpleCycle G C ∧ score C = m)
  obtain ⟨C₀, hC₀⟩ := exists_isSimpleCycle_of_isVertexConnected_two h2
  have hS_ne : S.Nonempty :=
    ⟨score C₀, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le C₀)), C₀, hC₀, rfl⟩⟩
  let M : ℕ := S.max' hS_ne
  have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨C, hC, hC_score⟩ := (Finset.mem_filter.mp hM_mem).2
  have hmax : ∀ C' : List V, IsSimpleCycle G C' → score C' ≤ score C := fun C' hC' ↦ by
    rw [hC_score]
    exact Finset.le_max' S (score C')
      (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le C')), C', hC', rfl⟩)
  have hallV : ∀ x : V, ν x ∈ filledHull (cycleCurve ν γ C) := by
    intro x
    by_contra hx_out
    have hxC : x ∉ C.toFinset := fun hxmem ↦
      hx_out (subset_filledHull (hC.vertex_mem_cycleCurve (List.mem_toFinset.mp hxmem)))
    have hU_card : 2 ≤ C.toFinset.card := by
      rw [List.toFinset_card_of_nodup hC.1]; have := hC.2.1; omega
    obtain ⟨u₀, u₁, R, hu₀, hu₁, hu₀₁, hR, hxR, hR_int⟩ :=
      h2.exists_open_ear_through hxC hU_card
    have hu₀C : u₀ ∈ C := List.mem_toFinset.mp hu₀
    have hu₁C : u₁ ∈ C := List.mem_toFinset.mp hu₁
    have hR_intC : ∀ y ∈ R.support, y ≠ u₀ → y ≠ u₁ → y ∉ C := fun y hy hy0 hy1 hyC ↦
      hR_int y hy hy0 hy1 (List.mem_toFinset.mpr hyC)
    have hxu₀ : x ≠ u₀ := fun h ↦ hxC (h ▸ hu₀)
    have hxu₁ : x ≠ u₁ := fun h ↦ hxC (h ▸ hu₁)
    have hR_edge : ∀ e ∈ R.edges, e ∉ cycleEdgeSet C := by
      intro e he heC
      refine Sym2.ind (fun a b he heC ↦ ?_) e he heC
      have haC : a ∈ C := (mem_of_mem_cycleEdgeSet heC).1
      have hbC : b ∈ C := (mem_of_mem_cycleEdgeSet heC).2
      have ha_end : a = u₀ ∨ a = u₁ := by
        by_contra hnot; push Not at hnot
        exact hR_intC a (R.fst_mem_support_of_mem_edges he) hnot.1 hnot.2 haC
      have hb_end : b = u₀ ∨ b = u₁ := by
        by_contra hnot; push Not at hnot
        exact hR_intC b (R.snd_mem_support_of_mem_edges he) hnot.1 hnot.2 hbC
      have hab : a ≠ b := (R.edges_subset_edgeSet he).ne
      cases R with
      | nil => exact (hu₀₁ rfl).elim
      | @cons _ w1 _ hstep q =>
        cases q with
        | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hxR
          rcases hxR with rfl | rfl
          · exact hxu₀ rfl
          · exact hxu₁ rfl
        | @cons _ w2 _ hstep2 q2 =>
          have hnd := hR.support_nodup
          rw [Walk.edges_cons, List.mem_cons] at he
          rcases he with hEq | he_tail
          · have hw1_ne : w1 ≠ u₀ := hstep.ne'
            have hw1_end : w1 = u₀ ∨ w1 = u₁ := by
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hb_end
              · exact ha_end
            have hw1_u1 : w1 = u₁ := hw1_end.resolve_left hw1_ne
            rw [Walk.support_cons, List.nodup_cons] at hnd
            have hnd2 := hnd.2
            rw [Walk.support_cons, List.nodup_cons] at hnd2
            exact hnd2.1 (hw1_u1 ▸ q2.end_mem_support)
          · have ha_mem : a ∈ (Walk.cons hstep2 q2).support :=
              (Walk.cons hstep2 q2).fst_mem_support_of_mem_edges he_tail
            have hb_mem : b ∈ (Walk.cons hstep2 q2).support :=
              (Walk.cons hstep2 q2).snd_mem_support_of_mem_edges he_tail
            have hu0_not : u₀ ∉ (Walk.cons hstep2 q2).support := by
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1
            have ha1 : a = u₁ := ha_end.resolve_left (fun h ↦ hu0_not (h ▸ ha_mem))
            have hb1 : b = u₁ := hb_end.resolve_left (fun h ↦ hu0_not (h ▸ hb_mem))
            exact hab (ha1.trans hb1.symm)
    have hnotIn : ¬ walkPath γ R '' Ioo (0 : I) 1 ⊆ jordanInside (cycleCurve ν γ C) := by
      intro hsub
      have hx_ioo : ν x ∈ walkPath γ R '' Ioo (0 : I) 1 :=
        (hD.mem_walkPath_image_Ioo_iff hR hu₀₁).mpr (Or.inl ⟨x, hxR, hxu₀, hxu₁, rfl⟩)
      exact hx_out (mem_jordanInside_iff.mp (hsub hx_ioo)).1
    obtain ⟨C', hC', hfh_sub, hR_sub⟩ :=
      exists_cycle_bigger_filledHull hD hC hu₀C hu₁C hu₀₁ hR hR_intC hR_edge hnotIn
    have hV_sub : encV C ⊆ encV C' := fun y hy ↦ hfh_sub hy
    have hE_sub : encE C ⊆ encE C' := by
      rintro e ⟨u, v, huv, rfl, hsub⟩
      exact ⟨u, v, huv, rfl, hsub.trans hfh_sub⟩
    have hx_in' : x ∈ encV C' := hR_sub (vertex_mem_range_walkPath hD R hxR)
    have hV_lt : (encV C).ncard < (encV C').ncard :=
      ncard_lt_ncard
        (ssubset_iff_subset_ne.mpr ⟨hV_sub, fun hEq ↦ hx_out (show x ∈ encV C from hEq ▸ hx_in')⟩)
        (toFinite _)
    have hE_le : (encE C).ncard ≤ (encE C').ncard := ncard_le_ncard hE_sub (toFinite _)
    have hlt : score C < score C' := Nat.add_lt_add_of_lt_of_le hV_lt hE_le
    exact absurd (hmax C' hC') (not_le.mpr hlt)
  refine ⟨C, hD, hC, hallV, fun u v huv ↦ ?_⟩
  by_contra hnotSub
  have he_notC : s(u, v) ∉ cycleEdgeSet C := fun heC ↦
    hnotSub ((edge_range_subset_cycleCurve huv heC).trans subset_filledHull)
  have hJC : IsJordanCurve (cycleCurve ν γ C) := IsPlanarDrawing.isJordanCurve_cycleCurve hD hC
  have hdisj : Disjoint (γ huv '' Ioo (0 : I) 1) (cycleCurve ν γ C) :=
    IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hD huv he_notC
  have hconn : IsConnected (γ huv '' Ioo (0 : I) 1) :=
    (isConnected_Ioo (by norm_num : (0 : I) < 1)).image _ (γ huv).continuous.continuousOn
  have hout_pt : ∃ z ∈ γ huv '' Ioo (0 : I) 1, z ∈ jordanOutside (cycleCurve ν γ C) := by
    rw [not_subset] at hnotSub
    obtain ⟨z, ⟨t, rfl⟩, hz_out⟩ := hnotSub
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
    · rw [(γ huv).source] at hz_out; exact (hz_out (hallV u)).elim
    · rw [(γ huv).target] at hz_out; exact (hz_out (hallV v)).elim
    · exact ⟨γ huv t, ⟨t, ht, rfl⟩, mem_jordanOutside_iff.mpr hz_out⟩
  have hioo_out : γ huv '' Ioo (0 : I) 1 ⊆ jordanOutside (cycleCurve ν γ C) := by
    rcases hJC.subset_jordanInside_or_jordanOutside hconn.isPreconnected hdisj with hin | hout
    · obtain ⟨z, hz, hz_out⟩ := hout_pt
      exact (mem_jordanOutside_iff.mp hz_out (mem_jordanInside_iff.mp (hin hz)).1).elim
    · exact hout
  have hcl_sub : closure (γ huv '' Ioo (0 : I) 1) ⊆
      cycleCurve ν γ C ∪ jordanOutside (cycleCurve ν γ C) := by
    rw [← hJC.closure_jordanOutside_eq_union]
    exact closure_mono hioo_out
  obtain ⟨hu_cl, hv_cl⟩ := mem_closure_image_Ioo_endpoints (γ huv)
  have huC : u ∈ C := by
    rw [← IsPlanarDrawing.mem_cycleCurve_vertex_iff hD hC]
    rcases hcl_sub hu_cl with h | h
    · exact h
    · exact (mem_jordanOutside_iff.mp h (hallV u)).elim
  have hvC : v ∈ C := by
    rw [← IsPlanarDrawing.mem_cycleCurve_vertex_iff hD hC]
    rcases hcl_sub hv_cl with h | h
    · exact h
    · exact (mem_jordanOutside_iff.mp h (hallV v)).elim
  let R : G.Walk u v := Walk.cons huv Walk.nil
  have hR_path : R.IsPath := by
    rw [Walk.isPath_def]; simp [R, huv.ne]
  have hR_int : ∀ x ∈ R.support, x ≠ u → x ≠ v → x ∉ C := by
    intro x hx hxu hxv
    simp only [R, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact (hxu rfl).elim
    · exact (hxv rfl).elim
  have hR_edge : ∀ e ∈ R.edges, e ∉ cycleEdgeSet C := by
    intro e he
    simp only [R, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    exact he ▸ he_notC
  have hnotIn : ¬ walkPath γ R '' Ioo (0 : I) 1 ⊆ jordanInside (cycleCurve ν γ C) := by
    intro hsub
    obtain ⟨z, hz, hz_out⟩ := hout_pt
    have hzR : z ∈ walkPath γ R '' Ioo (0 : I) 1 := by simpa [R, walkPath_cons_nil] using hz
    exact mem_jordanOutside_iff.mp hz_out (mem_jordanInside_iff.mp (hsub hzR)).1
  obtain ⟨C', hC', hfh_sub, hR_sub⟩ :=
    exists_cycle_bigger_filledHull hD hC huC hvC huv.ne hR_path hR_int hR_edge hnotIn
  have hV_le : (encV C).ncard ≤ (encV C').ncard :=
    ncard_le_ncard (fun y hy ↦ hfh_sub hy) (toFinite _)
  have hE_sub : encE C ⊆ encE C' := by
    rintro e ⟨a, b, hab, rfl, hsub⟩
    exact ⟨a, b, hab, rfl, hsub.trans hfh_sub⟩
  have he_in' : s(u, v) ∈ encE C' := by
    refine ⟨u, v, huv, rfl, ?_⟩
    simpa [R, walkPath_cons_nil] using hR_sub
  have he_not_in : s(u, v) ∉ encE C := by
    rintro ⟨a, b, hab, hEq, hsub⟩
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnotSub hsub
    · exact hnotSub (by rwa [hD.range_symm huv] at hsub)
  have hE_lt : (encE C).ncard < (encE C').ncard :=
    ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hE_sub, fun hEq ↦ he_not_in (hEq ▸ he_in')⟩)
      (toFinite _)
  have hlt : score C < score C' := Nat.add_lt_add_of_le_of_lt hV_le hE_lt
  exact absurd (hmax C' hC') (not_le.mpr hlt)

end Existence

/-! ### 4. Subgraph outer-boundary preservation -/

section SubgraphBoundary

variable {V : Type*}

/-- Any simple cycle `C'` in an outer-cycle drawing `(G, ν, γ, C)` has its filled hull enclosed in
`filledHull (cycleCurve ν γ C)`, and its Jordan inside is disjoint from `cycleCurve ν γ C`. -/
theorem IsOuterCycleDrawing.disjoint_jordanInside_parentCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C C' : List V}
    (h : IsOuterCycleDrawing G ν γ C) (hC' : IsSimpleCycle G C') :
    Disjoint (jordanInside (cycleCurve ν γ C')) (cycleCurve ν γ C) := by
  have hC'_sub : cycleCurve ν γ C' ⊆ filledHull (cycleCurve ν γ C) := by
    intro z hz
    rw [mem_cycleCurve_iff] at hz
    obtain ⟨u, v, huv, _, hzuv⟩ := hz
    exact h.edge_subset_filledHull huv hzuv
  have hfh_sub : filledHull (cycleCurve ν γ C') ⊆ filledHull (cycleCurve ν γ C) :=
    subset_filledHull_iff.mp hC'_sub
  have hsub : jordanInside (cycleCurve ν γ C') ⊆ jordanInside (cycleCurve ν γ C) := by
    rw [← h.isJordanCurve.interior_closure_jordanInside, h.isJordanCurve.closure_jordanInside]
    exact interior_maximal ((jordanInside_subset_filledHull _).trans hfh_sub)
      (IsPlanarDrawing.isJordanCurve_cycleCurve h.drawing hC').isOpen_jordanInside
  exact (disjoint_jordanInside_self _).mono_left hsub

/-- A vertex on the outer cycle `C` never lies in the Jordan inside of any simple cycle `C'` of
`G`. -/
lemma IsOuterCycleDrawing.notMem_jordanInside_of_mem_parentCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C C' : List V}
    (h : IsOuterCycleDrawing G ν γ C) (hC' : IsSimpleCycle G C') {a : V} (ha : a ∈ C) :
    ν a ∉ jordanInside (cycleCurve ν γ C') := fun hin ↦
  disjoint_left.mp (h.disjoint_jordanInside_parentCycle hC') hin (h.cycle.vertex_mem_cycleCurve ha)

/-- A vertex on the outer cycle `C` that is not on `C'` lies in `jordanOutside (cycleCurve C')`. -/
lemma IsOuterCycleDrawing.mem_jordanOutside_of_mem_parentCycle_of_notMem {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C C' : List V}
    (h : IsOuterCycleDrawing G ν γ C) (hC' : IsSimpleCycle G C') {a : V} (ha : a ∈ C)
    (ha' : a ∉ C') : ν a ∈ jordanOutside (cycleCurve ν γ C') := by
  rw [mem_jordanOutside_iff]
  intro hfh
  have hnotC' : ν a ∉ cycleCurve ν γ C' :=
    mt (IsPlanarDrawing.mem_cycleCurve_vertex_iff h.drawing hC').mp ha'
  exact h.notMem_jordanInside_of_mem_parentCycle hC' ha (mem_jordanInside_iff.mpr ⟨hfh, hnotC'⟩)

/-- A vertex on the outer cycle `C` that lies in `filledHull (cycleCurve C')` must lie on `C'`. -/
lemma IsOuterCycleDrawing.mem_cycle_of_mem_parentCycle_of_mem_filledHull {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C C' : List V}
    (h : IsOuterCycleDrawing G ν γ C) (hC' : IsSimpleCycle G C') {a : V} (ha : a ∈ C)
    (hfh : ν a ∈ filledHull (cycleCurve ν γ C')) : a ∈ C' := by
  by_contra ha'
  exact mem_jordanOutside_iff.mp
    (h.mem_jordanOutside_of_mem_parentCycle_of_notMem hC' ha ha') hfh

/-- An edge of the outer cycle `C` whose trace lies in `filledHull (cycleCurve C')` must belong to
`cycleEdgeSet C'`. -/
theorem IsOuterCycleDrawing.edge_mem_cycle_of_mem_parentCycle {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {C C' : List V}
    (h : IsOuterCycleDrawing G ν γ C) (hC' : IsSimpleCycle G C')
    {u v : V} (huv : G.Adj u v) (heC : s(u, v) ∈ cycleEdgeSet C)
    (hsub : range (γ huv) ⊆ filledHull (cycleCurve ν γ C')) :
    s(u, v) ∈ cycleEdgeSet C' := by
  by_contra heC'
  let m : I := ⟨1 / 2, by norm_num⟩
  have hm : m ∈ Ioo (0 : I) 1 :=
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
  have hmin : γ huv m ∈ jordanInside (cycleCurve ν γ C') :=
    mem_jordanInside_iff.mpr
      ⟨hsub (mem_range_self m),
        disjoint_left.mp (IsPlanarDrawing.disjoint_image_Ioo_cycleCurve h.drawing huv heC')
          ⟨m, hm, rfl⟩⟩
  exact disjoint_left.mp (h.disjoint_jordanInside_parentCycle hC') hmin
    (edge_range_subset_cycleCurve huv heC (mem_range_self m))

/-- A walk starting in `jordanOutside (cycleCurve C')` and avoiding all vertices of `C'` ends in
`jordanOutside (cycleCurve C')`. -/
theorem IsPlanarDrawing.mem_jordanOutside_of_walk_avoiding {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C' : List V} (hC' : IsSimpleCycle G C') {a y : V} (p : G.Walk a y)
    (ha_out : ν a ∈ jordanOutside (cycleCurve ν γ C')) (havoid : ∀ x ∈ p.support, x ∉ C') :
    ν y ∈ jordanOutside (cycleCurve ν γ C') := by
  have hJC' := IsPlanarDrawing.isJordanCurve_cycleCurve hD hC'
  have hdisj : Disjoint (range (walkPath γ p)) (cycleCurve ν γ C') := by
    refine disjoint_left.mpr fun z hzp hzC' ↦ ?_
    rw [mem_range_walkPath_iff_edges hD] at hzp
    rcases hzp with rfl | ⟨u, v, huv, he, hzuv⟩
    · exact mem_jordanOutside_iff.mp ha_out (subset_filledHull hzC')
    · have hu_not : u ∉ C' := havoid u (p.fst_mem_support_of_mem_edges he)
      have hv_not : v ∉ C' := havoid v (p.snd_mem_support_of_mem_edges he)
      have he_not : s(u, v) ∉ cycleEdgeSet C' := fun hmem ↦
        hu_not (mem_of_mem_cycleEdgeSet hmem).1
      obtain ⟨t, rfl⟩ := hzuv
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b :=
          1) t.property with rfl | rfl | ht
      · rw [(γ huv).source] at hzC'
        exact hu_not ((IsPlanarDrawing.mem_cycleCurve_vertex_iff hD hC').mp hzC')
      · rw [(γ huv).target] at hzC'
        exact hv_not ((IsPlanarDrawing.mem_cycleCurve_vertex_iff hD hC').mp hzC')
      · exact disjoint_left.mp (IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hD huv he_not)
          ⟨t, ht, rfl⟩ hzC'
  have hconn : IsPreconnected (range (walkPath γ p)) :=
    isPreconnected_range (walkPath γ p).continuous
  rcases hJC'.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
  · exact (mem_jordanOutside_iff.mp ha_out
      (mem_jordanInside_iff.mp (hin (walkPath γ p).source_mem_range)).1).elim
  · exact hout (walkPath γ p).target_mem_range

/-- If `x` lies in `filledHull (cycleCurve C')` and is adjacent to `y` in
`jordanOutside (cycleCurve C')`, then `x ∈ C'`. -/
theorem IsPlanarDrawing.mem_cycle_of_adj_jordanOutside {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsPlanarDrawing ν γ)
    {C' : List V} (hC' : IsSimpleCycle G C') {x y : V} (hxy : G.Adj x y)
    (hx_fh : ν x ∈ filledHull (cycleCurve ν γ C'))
    (hy_out : ν y ∈ jordanOutside (cycleCurve ν γ C')) : x ∈ C' := by
  have hJC' := IsPlanarDrawing.isJordanCurve_cycleCurve hD hC'
  have hy_not : y ∉ C' := fun hyC' ↦
    mem_jordanOutside_iff.mp hy_out (subset_filledHull (hC'.vertex_mem_cycleCurve hyC'))
  have he_not : s(x, y) ∉ cycleEdgeSet C' := fun hmem ↦ hy_not (mem_of_mem_cycleEdgeSet hmem).2
  have hdisj := IsPlanarDrawing.disjoint_image_Ioo_cycleCurve hD hxy he_not
  have hconn : IsPreconnected (γ hxy '' Ioo (0 : I) 1) :=
    (isConnected_Ioo (by norm_num : (0 : I) < 1)).isPreconnected.image _
      (γ hxy).continuous.continuousOn
  have hioo_out : γ hxy '' Ioo (0 : I) 1 ⊆ jordanOutside (cycleCurve ν γ C') := by
    rcases hJC'.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
    · have hy_cl : ν y ∈ filledHull (cycleCurve ν γ C') := by
        rw [← hJC'.closure_jordanInside]
        exact closure_mono hin (mem_closure_image_Ioo_endpoints (γ hxy)).2
      exact (mem_jordanOutside_iff.mp hy_out hy_cl).elim
    · exact hout
  have hx_cl : ν x ∈ cycleCurve ν γ C' ∪ jordanOutside (cycleCurve ν γ C') := by
    rw [← hJC'.closure_jordanOutside_eq_union]
    exact closure_mono hioo_out (mem_closure_image_Ioo_endpoints (γ hxy)).1
  rw [← IsPlanarDrawing.mem_cycleCurve_vertex_iff hD hC']
  exact hx_cl.resolve_right (fun hout ↦ mem_jordanOutside_iff.mp hout hx_fh)

end SubgraphBoundary

end ChenYuPlanar
