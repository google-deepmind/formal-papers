/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.PlanarNests
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawingPart2
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscGrow

/-!
# The Nest-and-Paths Uncrossing Argument (Graph Minors III, Theorem (4.1))

This file formalizes the uncrossing argument from the proof of **Graph Minors III, Theorem (4.1)**
(pages 59–61), which is used both in **Graph Minors IX, (10.1)** (page 64: *"The proof of (10.1) is
very similar to the proof of [2, Theorem (4.1)], and we omit it."*) and in **Graph Minors XIV,
(9.5), Claim (3)** (page 46: *"By [1, theorem (4.1)], or rather by the proof of that theorem, we
deduce from (1) and (2) that (3)..."*).

Following the proof of Graph Minors III, (4.1) step by step:
1. **Circuit splitting and joining (`IsGraphCircuit.exists_two_paths`,
   `isGraphCircuit_subgraphUnion`)**: any circuit `C` and distinct vertices `v, v' ∈ V(C)` decompose
   `C` into two edge-disjoint paths `Q₁, Q₂` between `v` and `v'` with `V(Q₁) ∩ V(Q₂) = {v, v'}` and
   `Q₁ ∪ Q₂ = C`; conversely, two internally vertex-disjoint and edge-disjoint paths between `v` and
   `v'` form a circuit.
2. **Walk and path intersection decomposition (`path_inter_isPath_or_exists_shorter_subpath`,
   `exists_detour_of_inter_not_path`)**:
   - If a path `P` starts at `a ∈ V(C)` and `C ∩ P` is not a path, then taking the first edge
     `e ∈ E(P) \ E(C)` (whose left endpoint lies in `V(C)`) yields a shorter subpath `P' ≤ P` from
     `V(C)` to the other end of `P` that avoids `e`.
   - More generally, if `(V(C) ∩ V(P)).Nonempty` and `C ∩ P` is not a path, then there is a detour
     subpath `P_sub ≤ P` between distinct vertices `v, v' ∈ V(C) ∩ V(P)` with
     `V(P_sub) ∩ V(C) = {v, v'}`, `Disjoint E(P_sub) E(C)`, and a first edge `e ∈ E(P_sub)` incident
     with `v ∈ V(C)`.
3. **Edge-count minimization (`totalUnionEdges`, `exists_min_totalUnionEdges`)**: among all valid
   pairs `(C, P)` of an `s`-nest `C` and a family `P` of `r` vertex-disjoint paths, choose `(C, P)`
   minimizing `|E(C₁ ∪ ⋯ ∪ C_s ∪ P₁ ∪ ⋯ ∪ P_r)|` (Condition `(1)`).
4. **Boundary shortening move (`totalUnionEdges_lt_of_replace_subpath`)**: replacing `P_i` by a
   subpath `P'_i ≤ P_i` omitting an edge `e ∈ E(P_i)` incident with `V(C_j)` and not in `E(C_j)`
   strictly decreases `totalUnionEdges C P`.
5. **Outer detour move (`totalUnionEdges_lt_of_replace_circuit`)**: replacing `C_j` by
   `P_sub ∪ Q₁` when `P_sub ≤ P_i` is an outer detour between `v, v' ∈ V(C_j)` and `Q₂` has an edge
   `e₀` not in `⋃_k E(P_k)` strictly decreases `totalUnionEdges C P`, establishing Property `(2)`
   (`subpath_to_outer_no_edges_outside`).
6. **Inner detour move (`reroute_path_along_arc`, `disjoint_other_paths_of_no_escape_from_arc`,
   `totalUnionEdges_lt_of_reroute_path`)**: when `P_sub ≤ P_i` is an inner detour between
   `v, v' ∈ V(C_j)` and no path inside `C_j` avoiding `V(P_sub)` connects `V(Q_k)` to the
   inner/outer
   target, Property `(2)` implies `Disjoint V(Q_k) V(P_{i'})` for all `i' ≠ i`; rerouting `P_i`
   through `Q_k` without `E(P_sub)` preserves pairwise vertex-disjointness of `P` and omits the
   first
   edge `e₁ ∈ E(P_sub)` (which lies in no `E(C_m)`), strictly decreasing `totalUnionEdges C P`.
7. **Master uncrossing theorem (`nest_uncrossing`, `theorem_10_1`)**: combining these steps proves
   that at a minimum-edge configuration `(C, P)`, every intersection `P_i ∩ C_j` is a path.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM09

open Set Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
open PlanarNests (exists_first_hit_split not_isLink_self_of_mem_edges_of_isSimple)

universe u v

variable {α : Type u} {β : Type v}

/-! ## 1. Circuit Splitting and Joining on `Graph α β` -/

/-- Two internally disjoint and edge-disjoint paths in `G` with the same distinct ends `a, b` form a
circuit `subgraphUnion G P Q` in `G`. -/
theorem isGraphCircuit_subgraphUnion {G P Q : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) (hQ : IsGraphPathWithEnds G Q a b) (hab : a ≠ b)
    (hV : V(P) ∩ V(Q) = {a, b}) (hE : Disjoint E(P) E(Q)) :
    IsGraphCircuit G (subgraphUnion G P Q) := by
  obtain ⟨hPG, W₁, hW₁, hV₁, hE₁⟩ := hP
  obtain ⟨hQG, W₂, hW₂, hV₂, hE₂⟩ := hQ
  have hl := le_subgraphUnion_left hPG hQG
  have hr := le_subgraphUnion_right hPG hQG
  obtain ⟨X₁, hs₁, he₁⟩ := exists_walk_up_of_le hl W₁
  obtain ⟨X₂, hs₂, he₂⟩ := exists_walk_up_of_le hr W₂.reverse
  have hX₁ : X₁.IsSimple := by unfold GraphWalk.IsSimple; rw [hs₁]; exact hW₁
  have hX₂ : X₂.IsSimple := by unfold GraphWalk.IsSimple; rw [hs₂]; exact hW₂.reverse
  have hmem₂ : ∀ x, x ∈ X₂.support ↔ x ∈ W₂.support := by
    intro x
    rw [hs₂, GraphWalk.support_reverse, List.mem_reverse]
  have hmemE₂ : ∀ e, e ∈ X₂.edges ↔ e ∈ W₂.edges := by
    intro e
    rw [he₂, GraphWalk.edges_reverse, List.mem_reverse]
  have hsc := GraphWalk.isSimpleClosed_append hX₁ hX₂ (fun x hx₁ hx₂ => by
      have h₁ : x ∈ V(P) := by rw [hV₁, mem_ofPred_eq]; rwa [hs₁] at hx₁
      have h₂ : x ∈ V(Q) := by rw [hV₂, mem_ofPred_eq]; exact (hmem₂ x).mp hx₂
      have : x ∈ V(P) ∩ V(Q) := ⟨h₁, h₂⟩
      rwa [hV] at this)
    (fun e he₁' he₂' => by
      have h₁ : e ∈ E(P) := by rw [hE₁, mem_ofPred_eq]; rwa [he₁] at he₁'
      have h₂ : e ∈ E(Q) := by rw [hE₂, mem_ofPred_eq]; exact (hmemE₂ e).mp he₂'
      exact disjoint_left.mp hE h₁ h₂)
  refine ⟨subgraphUnion_le hPG hQG, a, X₁.append X₂, hsc, ?_, ?_, ?_⟩
  · rw [GraphWalk.length_append]
    have : X₁.length ≠ 0 := fun h => hab (GraphWalk.eq_of_length_eq_zero h)
    omega
  · rw [vertexSet_subgraphUnion, hV₁, hV₂]
    ext x
    simp only [mem_union, mem_ofPred_eq, GraphWalk.mem_support_append, hmem₂, hs₁]
  · rw [edgeSet_subgraphUnion hPG hQG, hE₁, hE₂]
    ext e
    simp only [mem_union, mem_ofPred_eq, GraphWalk.edges_append, List.mem_append, hmemE₂, he₁]

/-- Any circuit `C` in `G` and any two distinct vertices `a, b ∈ V(C)` decompose `C` into two
edge-disjoint paths `Q₁, Q₂` between `a` and `b` with `V(Q₁) ∩ V(Q₂) = {a, b}`, nonempty edge
sets, and `subgraphUnion G Q₁ Q₂ = C`. -/
theorem IsGraphCircuit.exists_two_paths {G C : Graph α β} (hC : IsGraphCircuit G C)
    {a b : α} (ha : a ∈ V(C)) (hb : b ∈ V(C)) (hab : a ≠ b) :
    ∃ Q₁ Q₂ : Graph α β,
      Q₁ ≤ C ∧ Q₂ ≤ C ∧
      IsGraphPathWithEnds G Q₁ a b ∧ IsGraphPathWithEnds G Q₂ a b ∧
      E(Q₁).Nonempty ∧ E(Q₂).Nonempty ∧
      V(Q₁) ∩ V(Q₂) = {a, b} ∧ Disjoint E(Q₁) E(Q₂) ∧
      subgraphUnion G Q₁ Q₂ = C := by
  obtain ⟨hCG, u, W, ⟨hnd, hed⟩, -, hV, hE⟩ := hC
  rw [hV] at ha hb
  obtain ⟨W₁, W₂, rfl⟩ := W.exists_append_of_mem ha
  set Rot := W₂.append W₁ with hRot
  have hmemRot : ∀ x, x ∈ Rot.support ↔ x ∈ (W₁.append W₂).support := by
    intro x
    rw [hRot, GraphWalk.mem_support_append, GraphWalk.mem_support_append, or_comm]
  have hmemE : ∀ e, e ∈ Rot.edges ↔ e ∈ (W₁.append W₂).edges := by
    intro e
    rw [hRot, GraphWalk.edges_append, GraphWalk.edges_append, List.mem_append, List.mem_append,
      or_comm]
  have htail : Rot.support.tail.Nodup := by
    have h1 : (W₁.append W₂).support.tail = W₁.support.tail ++ W₂.support.tail := by
      rw [GraphWalk.support_append, W₁.support_eq_cons]; simp
    have h2 : Rot.support.tail = W₂.support.tail ++ W₁.support.tail := by
      rw [hRot, GraphWalk.support_append, W₂.support_eq_cons]; simp
    rw [h2]
    rw [h1] at hnd
    exact (List.perm_append_comm.nodup_iff).mp hnd
  have hedRot : Rot.edges.Nodup := by
    rw [hRot, GraphWalk.edges_append]
    rw [GraphWalk.edges_append] at hed
    exact (List.perm_append_comm.nodup_iff).mp hed
  obtain ⟨R₁, R₂, hR⟩ := Rot.exists_append_of_mem ((hmemRot b).mpr hb)
  have htail' : (R₁.support.tail ++ R₂.support.tail).Nodup := by
    have : Rot.support.tail = R₁.support.tail ++ R₂.support.tail := by
      rw [hR, GraphWalk.support_append, R₁.support_eq_cons]; simp
    rwa [this] at htail
  have hdisjT := List.nodup_append.mp htail'
  have hbt₁ : b ∈ R₁.support.tail := by
    have h := R₁.end_mem_support
    rw [R₁.support_eq_cons] at h
    exact (List.mem_cons.mp h).resolve_left hab.symm
  have hat₂ : a ∈ R₂.support.tail := by
    have h := R₂.end_mem_support
    rw [R₂.support_eq_cons] at h
    exact (List.mem_cons.mp h).resolve_left hab
  have hS₁ : R₁.IsSimple := by
    unfold GraphWalk.IsSimple
    rw [R₁.support_eq_cons]
    exact List.nodup_cons.mpr ⟨fun h => hdisjT.2.2 a h a hat₂ rfl, hdisjT.1⟩
  have hS₂ : R₂.IsSimple := by
    unfold GraphWalk.IsSimple
    rw [R₂.support_eq_cons]
    exact List.nodup_cons.mpr ⟨fun h => hdisjT.2.2 b hbt₁ b h rfl, hdisjT.2.1⟩
  have hedR : (R₁.edges ++ R₂.edges).Nodup := by
    rw [hR, GraphWalk.edges_append] at hedRot
    exact hedRot
  have hedD := List.nodup_append.mp hedR
  let Q₁ := walkSubgraph R₁
  let Q₂ := walkSubgraph R₂.reverse
  have hQ₁C : Q₁ ≤ C := walkSubgraph_le R₁
  have hQ₂C : Q₂ ≤ C := walkSubgraph_le R₂.reverse
  have hQ₁_path : IsGraphPathWithEnds G Q₁ a b :=
    (isGraphPathWithEnds_walkSubgraph hS₁).mono hCG
  have hQ₂_path : IsGraphPathWithEnds G Q₂ a b :=
    (isGraphPathWithEnds_walkSubgraph hS₂.reverse).mono hCG
  have hE_ne : ∀ {x y : α} (R : GraphWalk C x y), x ≠ y → E(walkSubgraph R).Nonempty := by
    intro x y R hxy
    have hne : R.edges ≠ [] := by
      intro h
      have : R.length = 0 := by simp [GraphWalk.length, h]
      exact hxy (GraphWalk.eq_of_length_eq_zero this)
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨e, by rw [edgeSet_walkSubgraph]; exact he⟩
  refine ⟨Q₁, Q₂, hQ₁C, hQ₂C, hQ₁_path, hQ₂_path, hE_ne R₁ hab, hE_ne R₂.reverse hab, ?_, ?_, ?_⟩
  · rw [vertexSet_walkSubgraph, vertexSet_walkSubgraph]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_reverse, List.mem_reverse,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [R₁.support_eq_cons] at h₁
      rw [R₂.support_eq_cons] at h₂
      rcases List.mem_cons.mp h₁ with h₁ | h₁
      · exact Or.inl h₁
      · rcases List.mem_cons.mp h₂ with h₂ | h₂
        · exact Or.inr h₂
        · exact (hdisjT.2.2 x h₁ x h₂ rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨R₁.start_mem_support, R₂.end_mem_support⟩
      · exact ⟨R₁.end_mem_support, R₂.start_mem_support⟩
  · rw [edgeSet_walkSubgraph, edgeSet_walkSubgraph]
    refine disjoint_left.mpr fun e he₁ he₂ => ?_
    simp only [mem_ofPred_eq, GraphWalk.edges_reverse, List.mem_reverse] at he₁ he₂
    exact hedD.2.2 e he₁ e he₂ rfl
  · refine (Compatible.of_le_le (subgraphUnion_le (hQ₁C.trans hCG) (hQ₂C.trans hCG)) hCG).ext ?_ ?_
    · rw [vertexSet_subgraphUnion, vertexSet_walkSubgraph, vertexSet_walkSubgraph, hV]
      ext x
      simp only [mem_union, mem_ofPred_eq, GraphWalk.support_reverse, List.mem_reverse]
      rw [← hmemRot x, hR, GraphWalk.mem_support_append]
    · rw [edgeSet_subgraphUnion (hQ₁C.trans hCG) (hQ₂C.trans hCG), edgeSet_walkSubgraph,
        edgeSet_walkSubgraph, hE]
      ext e
      simp only [mem_union, mem_ofPred_eq, GraphWalk.edges_reverse, List.mem_reverse]
      rw [← hmemE e, hR, GraphWalk.edges_append, List.mem_append]

/-! ## 2. Combinatorial Structure of `C ∩ P`: Prefix Paths, Shorter Subpaths, and Detours -/

/-- If `C, D ≤ G` are vertex-disjoint subgraphs of `G`, then their edge sets are disjoint. -/
theorem disjoint_edgeSet_of_disjoint_vertexSet {G C D : Graph α β}
    (hC : C ≤ G) (hD : D ≤ G) (hV : Disjoint V(C) V(D)) :
    Disjoint E(C) E(D) := by
  refine disjoint_left.mpr fun e heC heD => ?_
  obtain ⟨x, y, hxyC⟩ := C.exists_isLink_of_mem_edgeSet heC
  have hxyG : G.IsLink e x y := hxyC.mono hC
  have hxyD : D.IsLink e x y := (hD.isLink_iff heD).mpr hxyG
  exact disjoint_left.mp hV hxyC.left_mem hxyD.left_mem

/-- If `e` is an edge of `G` with an endpoint `u ∈ V(C j)`, `e ∉ E(C j)`, and `C` is a pairwise
vertex-disjoint family of subgraphs of `G`, then `e ∉ E(C m)` for all `m`. -/
theorem not_mem_edgeSet_of_endpoint_mem_disjoint_family {s : ℕ} {G : Graph α β}
    {C : Fin s → Graph α β} (hCG : ∀ m, C m ≤ G)
    (hC_disj : Pairwise (fun m₁ m₂ => Disjoint V(C m₁) V(C m₂)))
    {j : Fin s} {e : β} {u w : α} (hl : G.IsLink e u w)
    (hu : u ∈ V(C j)) (he_not : e ∉ E(C j)) :
    ∀ m : Fin s, e ∉ E(C m) := by
  intro m hm
  by_cases hmj : m = j
  · exact he_not (hmj ▸ hm)
  · have hCm_link : (C m).IsLink e u w := ((hCG m).isLink_iff hm).mpr hl
    exact disjoint_left.mp (hC_disj hmj) hCm_link.left_mem hu

/-- Along a simple walk `W` in `G` starting at `a ∈ V(C)` (where `C ≤ G`), either:
1. `subgraphInter G C (walkSubgraph W)` is a path in `G` from `a` to some `u ∈ V(C)`, or
2. there is a first edge `e ∈ W.edges \ E(C)` whose left endpoint `u` lies in `V(C)` and after
   which `W` visits `V(C)` again at some vertex `v ∈ V(C)`, yielding a simple subwalk `W'` from `v`
   to `b` that does not use `e`. -/
theorem walk_inter_isPath_or_exists_shorter_subwalk {G C : Graph α β} (hCG : C ≤ G)
    {a b : α} (W : GraphWalk G a b) (hW : W.IsSimple) (ha : a ∈ V(C)) :
    (∃ u ∈ V(C), IsGraphPathWithEnds G (subgraphInter G C (walkSubgraph W)) a u) ∨
      (∃ u ∈ V(C), ∃ w : α, ∃ e ∈ W.edges, G.IsLink e u w ∧ e ∉ E(C) ∧
        ∃ v ∈ V(C), ∃ W' : GraphWalk G v b, W'.IsSimple ∧
          (∀ x ∈ W'.support, x ∈ W.support) ∧
          (∀ f ∈ W'.edges, f ∈ W.edges) ∧ e ∉ W'.edges) := by
  induction W with
  | @nil a haG =>
    left
    refine ⟨a, ha, ?_⟩
    have heq : subgraphInter G C (walkSubgraph (GraphWalk.nil haG)) =
        walkSubgraph (GraphWalk.nil haG) := by
      refine (Compatible.of_le_le (subgraphInter_le hCG) (walkSubgraph_le _)).ext ?_ ?_
      · rw [vertexSet_subgraphInter, vertexSet_walkSubgraph]
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_nil, List.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩
      · rw [edgeSet_subgraphInter hCG (walkSubgraph_le _), edgeSet_walkSubgraph]
        simp
    rw [heq]
    exact isGraphPathWithEnds_walkSubgraph (List.nodup_singleton a)
  | @cons a w b e hl r ih =>
    have ha_not_r : a ∉ r.support := (List.nodup_cons.mp hW).1
    have hr_simple : r.IsSimple := (List.nodup_cons.mp hW).2
    have he_not_r : e ∉ r.edges := fun he_in =>
      ha_not_r (r.left_mem_support_of_mem_edges he_in hl)
    by_cases heC : e ∈ E(C)
    · have hlC : C.IsLink e a w := (hCG.isLink_iff heC).mpr hl
      have hwC : w ∈ V(C) := hlC.right_mem
      rcases ih hr_simple hwC with ⟨u, huC, hpath_r⟩ |
        ⟨u, huC, w', e', he'r, hl', he'C, v, hvC, W', hW's, hW'V, hW'E, he'W'⟩
      · left
        refine ⟨u, huC, ?_⟩
        obtain ⟨hsub_r, W_r, hW_r_s, hV_r, hE_r⟩ := hpath_r
        obtain ⟨W_r_G, hs_r, he_r⟩ := exists_walk_up_of_le hsub_r W_r
        have ha_not_Wr : a ∉ W_r_G.support := by
          intro ha_in
          rw [hs_r] at ha_in
          have ha_mem : a ∈ V(subgraphInter G C (walkSubgraph r)) := by
            rw [hV_r]; exact ha_in
          rw [vertexSet_subgraphInter, vertexSet_walkSubgraph] at ha_mem
          exact ha_not_r ha_mem.2
        have hW_cons_s : (GraphWalk.cons hl W_r_G).IsSimple :=
          List.nodup_cons.mpr ⟨ha_not_Wr, by rw [hs_r]; exact hW_r_s⟩
        have heq : subgraphInter G C (walkSubgraph (GraphWalk.cons hl r)) =
            walkSubgraph (GraphWalk.cons hl W_r_G) := by
          refine (Compatible.of_le_le (subgraphInter_le hCG) (walkSubgraph_le _)).ext ?_ ?_
          · rw [vertexSet_subgraphInter, vertexSet_walkSubgraph, vertexSet_walkSubgraph]
            ext x
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons]
            constructor
            · rintro ⟨hxC, rfl | hxr⟩
              · exact Or.inl rfl
              · right
                rw [hs_r]
                have hx_in : x ∈ V(subgraphInter G C (walkSubgraph r)) := by
                  rw [vertexSet_subgraphInter, vertexSet_walkSubgraph]
                  exact ⟨hxC, hxr⟩
                rwa [hV_r] at hx_in
            · rintro (rfl | hxWr)
              · exact ⟨ha, Or.inl rfl⟩
              · rw [hs_r] at hxWr
                have hx_in : x ∈ V(subgraphInter G C (walkSubgraph r)) := by
                  rw [hV_r]; exact hxWr
                rw [vertexSet_subgraphInter, vertexSet_walkSubgraph] at hx_in
                exact ⟨hx_in.1, Or.inr hx_in.2⟩
          · rw [edgeSet_subgraphInter hCG (walkSubgraph_le _), edgeSet_walkSubgraph,
              edgeSet_walkSubgraph]
            ext f
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.edges_cons, List.mem_cons]
            constructor
            · rintro ⟨hfC, rfl | hfr⟩
              · exact Or.inl rfl
              · right
                rw [he_r]
                have hf_in : f ∈ E(subgraphInter G C (walkSubgraph r)) := by
                  rw [edgeSet_subgraphInter hCG (walkSubgraph_le r), edgeSet_walkSubgraph]
                  exact ⟨hfC, hfr⟩
                rwa [hE_r] at hf_in
            · rintro (rfl | hfWr)
              · exact ⟨heC, Or.inl rfl⟩
              · rw [he_r] at hfWr
                have hf_in : f ∈ E(subgraphInter G C (walkSubgraph r)) := by
                  rw [hE_r]; exact hfWr
                rw [edgeSet_subgraphInter hCG (walkSubgraph_le r), edgeSet_walkSubgraph] at hf_in
                exact ⟨hf_in.1, Or.inr hf_in.2⟩
        rw [heq]
        exact isGraphPathWithEnds_walkSubgraph hW_cons_s
      · right
        exact ⟨u, huC, w', e', List.mem_cons_of_mem e he'r, hl', he'C, v, hvC, W', hW's,
          fun x hx => List.mem_cons_of_mem a (hW'V x hx),
          fun f hf => List.mem_cons_of_mem e (hW'E f hf), he'W'⟩
    · by_cases hhit : ∃ v ∈ r.support, v ∈ V(C)
      · right
        obtain ⟨v, hvr, hvC⟩ := hhit
        obtain ⟨r₁, r₂, hsplit⟩ := r.exists_append_of_mem hvr
        have hr₂_s : r₂.IsSimple := (isSimple_of_append (hsplit ▸ hr_simple)).2
        have hr₂_V : ∀ x ∈ r₂.support, x ∈ r.support := fun x hx => by
          rw [hsplit, GraphWalk.mem_support_append]
          exact Or.inr hx
        have hr₂_E : ∀ f ∈ r₂.edges, f ∈ r.edges := fun f hf => by
          rw [hsplit, GraphWalk.edges_append, List.mem_append]
          exact Or.inr hf
        refine ⟨a, ha, w, e, List.mem_cons_self, hl, heC, v, hvC, r₂, hr₂_s,
          fun x hx => List.mem_cons_of_mem a (hr₂_V x hx),
          fun f hf => List.mem_cons_of_mem e (hr₂_E f hf),
          fun he_in => he_not_r (hr₂_E e he_in)⟩
      · left
        have hhit' : ∀ x ∈ r.support, x ∉ V(C) := fun x hx hxC => hhit ⟨x, hx, hxC⟩
        refine ⟨a, ha, ?_⟩
        have haG : a ∈ V(G) := hl.left_mem
        have heq : subgraphInter G C (walkSubgraph (GraphWalk.cons hl r)) =
            walkSubgraph (GraphWalk.nil haG) := by
          refine (Compatible.of_le_le (subgraphInter_le hCG) (walkSubgraph_le _)).ext ?_ ?_
          · rw [vertexSet_subgraphInter, vertexSet_walkSubgraph, vertexSet_walkSubgraph]
            ext x
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons,
              GraphWalk.support_nil, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨hxC, rfl | hxr⟩
              · rfl
              · exact (hhit' x hxr hxC).elim
            · rintro rfl
              exact ⟨ha, Or.inl rfl⟩
          · rw [edgeSet_subgraphInter hCG (walkSubgraph_le _), edgeSet_walkSubgraph,
              edgeSet_walkSubgraph]
            ext f
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.edges_cons, List.mem_cons,
              GraphWalk.edges_nil, List.not_mem_nil, iff_false, not_and]
            rintro hfC (rfl | hfr)
            · exact heC hfC
            · obtain ⟨x, y, hxyC⟩ := C.exists_isLink_of_mem_edgeSet hfC
              have hxyG : G.IsLink f x y := hxyC.mono hCG
              have hx_r : x ∈ r.support := r.left_mem_support_of_mem_edges hfr hxyG
              exact hhit' x hx_r hxyC.left_mem
        rw [heq]
        exact isGraphPathWithEnds_walkSubgraph (List.nodup_singleton a)

/-- Path version of `walk_inter_isPath_or_exists_shorter_subwalk` (Graph Minors III, (4.1),
paragraph 2, page 60): if `P` is a path in `G` from `a ∈ V(C)` to `b` and `C ∩ P` is not a path,
then taking the first edge `e` of `P` not in `C` yields a subpath `P' ≤ P` from some `v ∈ V(C)` to
`b` not using `e`, where `e` has an endpoint `u ∈ V(C)`. -/
theorem path_inter_isPath_or_exists_shorter_subpath {G C P : Graph α β} (hCG : C ≤ G)
    {a b : α} (hP : IsGraphPathWithEnds G P a b) (ha : a ∈ V(C)) :
    (∃ u ∈ V(C), IsGraphPathWithEnds G (subgraphInter G C P) a u) ∨
      (∃ u ∈ V(C), ∃ w : α, ∃ e ∈ E(P), G.IsLink e u w ∧ e ∉ E(C) ∧
        ∃ v ∈ V(C), ∃ P' : Graph α β, P' ≤ P ∧ IsGraphPathWithEnds G P' v b ∧ e ∉ E(P')) := by
  obtain ⟨hPG, W, hW, hVP, hEP⟩ := hP
  obtain ⟨WG, hsG, heG⟩ := exists_walk_up_of_le hPG W
  have hWG_s : WG.IsSimple := by unfold GraphWalk.IsSimple; rw [hsG]; exact hW
  have hP_eq : P = walkSubgraph WG := by
    refine (Compatible.of_le_le hPG (walkSubgraph_le WG)).ext ?_ ?_
    · rw [hVP, vertexSet_walkSubgraph, hsG]
    · rw [hEP, edgeSet_walkSubgraph, heG]
  rcases walk_inter_isPath_or_exists_shorter_subwalk hCG WG hWG_s ha with
    ⟨u, huC, hpath⟩ | ⟨u, huC, w, e, heWG, hl, heC, v, hvC, W', hW's, hW'V, hW'E, heW'⟩
  · left
    exact ⟨u, huC, hP_eq.symm ▸ hpath⟩
  · right
    have heP : e ∈ E(P) := by rw [hEP, ← heG]; exact heWG
    let P' := walkSubgraph W'
    have hP'P : P' ≤ P := by
      rw [hP_eq, (Compatible.of_le_le (walkSubgraph_le W') (walkSubgraph_le WG)).le_iff,
        vertexSet_walkSubgraph, vertexSet_walkSubgraph, edgeSet_walkSubgraph, edgeSet_walkSubgraph]
      exact ⟨hW'V, hW'E⟩
    exact ⟨u, huC, w, e, heP, hl, heC, v, hvC, P', hP'P,
      isGraphPathWithEnds_walkSubgraph hW's, by rw [edgeSet_walkSubgraph]; exact heW'⟩

/-- If a path `P` in `G` meets `V(C)` (where `C ≤ G`), then either `subgraphInter G C P` is a path
in `G`, or there are distinct vertices `v, v' ∈ V(C) ∩ V(P)` and a detour subpath `P_sub ≤ P`
between `v` and `v'` such that `V(P_sub) ∩ V(C) = {v, v'}`, `Disjoint E(P_sub) E(C)`, and there is
an edge `e ∈ E(P_sub)` incident with `v`. -/
theorem isGraphPath_inter_or_exists_detour {G C P : Graph α β} (hCG : C ≤ G)
    {a b : α} (hP : IsGraphPathWithEnds G P a b) (hne : (V(C) ∩ V(P)).Nonempty) :
    IsGraphPath G (subgraphInter G C P) ∨
      ∃ v ∈ V(C) ∩ V(P), ∃ v' ∈ V(C) ∩ V(P), v ≠ v' ∧
        ∃ P_sub : Graph α β, P_sub ≤ P ∧ IsGraphPathWithEnds G P_sub v v' ∧
          V(P_sub) ∩ V(C) = {v, v'} ∧ Disjoint E(P_sub) E(C) ∧
          ∃ e ∈ E(P_sub), ∃ w : α, G.IsLink e v w := by
  obtain ⟨hPG, W, hW, hVP, hEP⟩ := hP
  obtain ⟨WG, hsG, heG⟩ := exists_walk_up_of_le hPG W
  have hWG_s : WG.IsSimple := by change WG.support.Nodup; rw [hsG]; exact hW
  have hP_eq : P = walkSubgraph WG := by
    refine (Compatible.of_le_le hPG (walkSubgraph_le WG)).ext ?_ ?_
    · rw [hVP, vertexSet_walkSubgraph, hsG]
    · rw [hEP, edgeSet_walkSubgraph, heG]
  have hne_W : ∃ x ∈ WG.support, x ∈ V(C) := by
    obtain ⟨x, hxC, hxP⟩ := hne
    rw [hVP, ← hsG] at hxP
    exact ⟨x, hxP, hxC⟩
  obtain ⟨v₀, hv₀C, W₁, W₂, hsplit, hW₁_first⟩ := exists_first_hit_split WG hne_W
  have hsp12 := isSimple_of_append (hsplit ▸ hWG_s)
  have hW₁_no_edge : ∀ f ∈ W₁.edges, f ∉ E(C) := by
    intro f hf hfC
    obtain ⟨x, y, hxyC⟩ := C.exists_isLink_of_mem_edgeSet hfC
    have hxyG : G.IsLink f x y := hxyC.mono hCG
    have hx_supp : x ∈ W₁.support := W₁.left_mem_support_of_mem_edges hf hxyG
    have hy_supp : y ∈ W₁.support := W₁.left_mem_support_of_mem_edges hf hxyG.symm
    have hxv₀ : x = v₀ := hW₁_first x hx_supp hxyC.left_mem
    have hyv₀ : y = v₀ := hW₁_first y hy_supp hxyC.right_mem
    subst hxv₀ hyv₀
    exact not_isLink_self_of_mem_edges_of_isSimple W₁ hsp12.1 hf hxyG
  have hinter_eq : subgraphInter G C P = subgraphInter G C (walkSubgraph W₂) := by
    rw [hP_eq, hsplit]
    refine (Compatible.of_le_le (subgraphInter_le hCG) (subgraphInter_le hCG)).ext ?_ ?_
    · rw [vertexSet_subgraphInter, vertexSet_subgraphInter, vertexSet_walkSubgraph,
        vertexSet_walkSubgraph]
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.mem_support_append]
      constructor
      · rintro ⟨hxC, hx₁ | hx₂⟩
        · rw [hW₁_first x hx₁ hxC]
          exact ⟨hv₀C, W₂.start_mem_support⟩
        · exact ⟨hxC, hx₂⟩
      · rintro ⟨hxC, hx₂⟩
        exact ⟨hxC, Or.inr hx₂⟩
    · rw [edgeSet_subgraphInter hCG (walkSubgraph_le _),
        edgeSet_subgraphInter hCG (walkSubgraph_le _), edgeSet_walkSubgraph, edgeSet_walkSubgraph]
      ext f
      simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.edges_append, List.mem_append]
      constructor
      · rintro ⟨hfC, hf₁ | hf₂⟩
        · exact (hW₁_no_edge f hf₁ hfC).elim
        · exact ⟨hfC, hf₂⟩
      · rintro ⟨hfC, hf₂⟩
        exact ⟨hfC, Or.inr hf₂⟩
  -- Now walk along `W₂` starting at `v₀ ∈ V(C)` until the first edge not in `E(C)` after which
  -- `W₂` hits `V(C)` again.
  suffices hW₂_claim :
      (∃ u ∈ V(C), IsGraphPathWithEnds G (subgraphInter G C (walkSubgraph W₂)) v₀ u) ∨
        ∃ v ∈ V(C), v ∈ W₂.support ∧ ∃ v' ∈ V(C), v' ∈ W₂.support ∧ v ≠ v' ∧
          ∃ P_sub : Graph α β, P_sub ≤ walkSubgraph W₂ ∧ IsGraphPathWithEnds G P_sub v v' ∧
            V(P_sub) ∩ V(C) = {v, v'} ∧ Disjoint E(P_sub) E(C) ∧
            ∃ e ∈ E(P_sub), ∃ w : α, G.IsLink e v w by
    rcases hW₂_claim with ⟨u, _, hpath⟩ |
      ⟨v, hvC, hvW₂, v', hv'C, hv'W₂, hvv', P_sub, hP_sub_W₂, hP_sub_path, hVC, hEC, hex_e⟩
    · left
      exact ⟨v₀, u, hinter_eq ▸ hpath⟩
    · right
      have hvP : v ∈ V(P) := by
        rw [hVP]
        change v ∈ W.support
        rw [← hsG, hsplit, GraphWalk.mem_support_append]
        exact Or.inr hvW₂
      have hv'P : v' ∈ V(P) := by
        rw [hVP]
        change v' ∈ W.support
        rw [← hsG, hsplit, GraphWalk.mem_support_append]
        exact Or.inr hv'W₂
      have hW₂_le_P : walkSubgraph W₂ ≤ P := by
        rw [hP_eq, hsplit,
          (Compatible.of_le_le (walkSubgraph_le W₂) (walkSubgraph_le (W₁.append W₂))).le_iff,
          vertexSet_walkSubgraph, vertexSet_walkSubgraph,
          edgeSet_walkSubgraph, edgeSet_walkSubgraph]
        refine ⟨fun x hx => ?_, fun e he => ?_⟩
        · change x ∈ (W₁.append W₂).support
          rw [GraphWalk.mem_support_append]
          exact Or.inr hx
        · change e ∈ (W₁.append W₂).edges
          rw [GraphWalk.edges_append, List.mem_append]
          exact Or.inr he
      exact ⟨v, ⟨hvC, hvP⟩, v', ⟨hv'C, hv'P⟩, hvv', P_sub, hP_sub_W₂.trans hW₂_le_P,
        hP_sub_path, hVC, hEC, hex_e⟩
  have hW₂s := hsp12.2
  clear * - hCG hv₀C hW₂s
  induction W₂ with
  | @nil a haG =>
    left
    refine ⟨a, hv₀C, ?_⟩
    have heq : subgraphInter G C (walkSubgraph (GraphWalk.nil haG)) =
        walkSubgraph (GraphWalk.nil haG) := by
      refine (Compatible.of_le_le (subgraphInter_le hCG) (walkSubgraph_le _)).ext ?_ ?_
      · rw [vertexSet_subgraphInter, vertexSet_walkSubgraph]
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_nil, List.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hv₀C, h⟩⟩
      · rw [edgeSet_subgraphInter hCG (walkSubgraph_le _), edgeSet_walkSubgraph]
        simp
    rw [heq]
    exact isGraphPathWithEnds_walkSubgraph (List.nodup_singleton a)
  | @cons a w b e hl r ih =>
    have ha_not_r : a ∉ r.support := (List.nodup_cons.mp hW₂s).1
    have hr_s : r.IsSimple := (List.nodup_cons.mp hW₂s).2
    by_cases heC : e ∈ E(C)
    · have hlC : C.IsLink e a w := (hCG.isLink_iff heC).mpr hl
      have hwC : w ∈ V(C) := hlC.right_mem
      rcases ih hwC hr_s with ⟨u, huC, hpath_r⟩ |
        ⟨v, hvC, hvr, v', hv'C, hv'r, hvv', P_sub, hP_sub_r, hP_sub_path, hVC, hEC, hex_e⟩
      · left
        refine ⟨u, huC, ?_⟩
        obtain ⟨hsub_r, W_r, hW_r_s, hV_r, hE_r⟩ := hpath_r
        obtain ⟨W_r_G, hs_r, he_r⟩ := exists_walk_up_of_le hsub_r W_r
        have ha_not_Wr : a ∉ W_r_G.support := by
          intro ha_in
          rw [hs_r] at ha_in
          have ha_mem : a ∈ V(subgraphInter G C (walkSubgraph r)) := by
            rw [hV_r]; exact ha_in
          rw [vertexSet_subgraphInter, vertexSet_walkSubgraph] at ha_mem
          exact ha_not_r ha_mem.2
        have hW_cons_s : (GraphWalk.cons hl W_r_G).IsSimple :=
          List.nodup_cons.mpr ⟨ha_not_Wr, by rw [hs_r]; exact hW_r_s⟩
        have heq : subgraphInter G C (walkSubgraph (GraphWalk.cons hl r)) =
            walkSubgraph (GraphWalk.cons hl W_r_G) := by
          refine (Compatible.of_le_le (subgraphInter_le hCG) (walkSubgraph_le _)).ext ?_ ?_
          · rw [vertexSet_subgraphInter, vertexSet_walkSubgraph, vertexSet_walkSubgraph]
            ext x
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons]
            constructor
            · rintro ⟨hxC, rfl | hxr⟩
              · exact Or.inl rfl
              · right
                rw [hs_r]
                have hx_in : x ∈ V(subgraphInter G C (walkSubgraph r)) := by
                  rw [vertexSet_subgraphInter, vertexSet_walkSubgraph]
                  exact ⟨hxC, hxr⟩
                rwa [hV_r] at hx_in
            · rintro (rfl | hxWr)
              · exact ⟨hv₀C, Or.inl rfl⟩
              · rw [hs_r] at hxWr
                have hx_in : x ∈ V(subgraphInter G C (walkSubgraph r)) := by
                  rw [hV_r]; exact hxWr
                rw [vertexSet_subgraphInter, vertexSet_walkSubgraph] at hx_in
                exact ⟨hx_in.1, Or.inr hx_in.2⟩
          · rw [edgeSet_subgraphInter hCG (walkSubgraph_le _), edgeSet_walkSubgraph,
              edgeSet_walkSubgraph]
            ext f
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.edges_cons, List.mem_cons]
            constructor
            · rintro ⟨hfC, rfl | hfr⟩
              · exact Or.inl rfl
              · right
                rw [he_r]
                have hf_in : f ∈ E(subgraphInter G C (walkSubgraph r)) := by
                  rw [edgeSet_subgraphInter hCG (walkSubgraph_le r), edgeSet_walkSubgraph]
                  exact ⟨hfC, hfr⟩
                rwa [hE_r] at hf_in
            · rintro (rfl | hfWr)
              · exact ⟨heC, Or.inl rfl⟩
              · rw [he_r] at hfWr
                have hf_in : f ∈ E(subgraphInter G C (walkSubgraph r)) := by
                  rw [hE_r]; exact hfWr
                rw [edgeSet_subgraphInter hCG (walkSubgraph_le r), edgeSet_walkSubgraph] at hf_in
                exact ⟨hf_in.1, Or.inr hf_in.2⟩
        rw [heq]
        exact isGraphPathWithEnds_walkSubgraph hW_cons_s
      · right
        have hr_le : walkSubgraph r ≤ walkSubgraph (GraphWalk.cons hl r) := by
          rw [(Compatible.of_le_le (walkSubgraph_le r) (walkSubgraph_le _)).le_iff,
            vertexSet_walkSubgraph, vertexSet_walkSubgraph,
            edgeSet_walkSubgraph, edgeSet_walkSubgraph]
          exact ⟨fun x hx => List.mem_cons_of_mem a hx, fun f hf => List.mem_cons_of_mem e hf⟩
        exact ⟨v, hvC, List.mem_cons_of_mem a hvr, v', hv'C, List.mem_cons_of_mem a hv'r,
          hvv', P_sub, hP_sub_r.trans hr_le, hP_sub_path, hVC, hEC, hex_e⟩
    · by_cases hhit : ∃ x ∈ r.support, x ∈ V(C)
      · right
        obtain ⟨v', hv'C, r₁, r₂, hsplit_r, hr₁_first⟩ := exists_first_hit_split r hhit
        have hr₁_s : r₁.IsSimple := (isSimple_of_append (hsplit_r ▸ hr_s)).1
        have ha_not_r₁ : a ∉ r₁.support := fun ha_in =>
          ha_not_r (hsplit_r ▸ (GraphWalk.mem_support_append r₁ r₂).mpr (Or.inl ha_in))
        have hcons_r₁_s : (GraphWalk.cons hl r₁).IsSimple :=
          List.nodup_cons.mpr ⟨ha_not_r₁, hr₁_s⟩
        have hav' : a ≠ v' := fun h => ha_not_r₁ (h ▸ r₁.end_mem_support)
        have hv'_r : v' ∈ r.support :=
          hsplit_r ▸ (GraphWalk.mem_support_append r₁ r₂).mpr (Or.inl r₁.end_mem_support)
        let P_sub := walkSubgraph (GraphWalk.cons hl r₁)
        have hP_sub_le : P_sub ≤ walkSubgraph (GraphWalk.cons hl r) := by
          rw [(Compatible.of_le_le (walkSubgraph_le _) (walkSubgraph_le _)).le_iff,
            vertexSet_walkSubgraph, vertexSet_walkSubgraph,
            edgeSet_walkSubgraph, edgeSet_walkSubgraph]
          refine ⟨fun x hx => ?_, fun f hf => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx₁
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a
                (hsplit_r ▸ (GraphWalk.mem_support_append r₁ r₂).mpr (Or.inl hx₁))
          · rcases List.mem_cons.mp hf with rfl | hf₁
            · exact List.mem_cons_self
            · refine List.mem_cons_of_mem e ?_
              rw [hsplit_r, GraphWalk.edges_append, List.mem_append]
              exact Or.inl hf₁
        have hr₁_no_edge : ∀ f ∈ r₁.edges, f ∉ E(C) := by
          intro f hf₁ hfC
          obtain ⟨x, y, hxyC⟩ := C.exists_isLink_of_mem_edgeSet hfC
          have hxyG : G.IsLink f x y := hxyC.mono hCG
          have hx_s : x ∈ r₁.support := r₁.left_mem_support_of_mem_edges hf₁ hxyG
          have hy_s : y ∈ r₁.support := r₁.left_mem_support_of_mem_edges hf₁ hxyG.symm
          have hxv' : x = v' := hr₁_first x hx_s hxyC.left_mem
          have hyv' : y = v' := hr₁_first y hy_s hxyC.right_mem
          subst hxv' hyv'
          exact not_isLink_self_of_mem_edges_of_isSimple r₁ hr₁_s hf₁ hxyG
        refine ⟨a, hv₀C, List.mem_cons_self, v', hv'C, List.mem_cons_of_mem a hv'_r, hav',
          P_sub, hP_sub_le, isGraphPathWithEnds_walkSubgraph hcons_r₁_s, ?_, ?_,
          ⟨e, by rw [edgeSet_walkSubgraph]; exact List.mem_cons_self, w, hl⟩⟩
        · rw [vertexSet_walkSubgraph]
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons,
            mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨rfl | hx₁, hxC⟩
            · exact Or.inl rfl
            · exact Or.inr (hr₁_first x hx₁ hxC)
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hv₀C⟩
            · exact ⟨Or.inr r₁.end_mem_support, hv'C⟩
        · rw [edgeSet_walkSubgraph]
          refine disjoint_left.mpr fun f hf hfC => ?_
          rcases List.mem_cons.mp hf with rfl | hf₁
          · exact heC hfC
          · exact hr₁_no_edge f hf₁ hfC
      · left
        have hhit' : ∀ x ∈ r.support, x ∉ V(C) := fun x hx hxC => hhit ⟨x, hx, hxC⟩
        refine ⟨a, hv₀C, ?_⟩
        have haG : a ∈ V(G) := hl.left_mem
        have heq : subgraphInter G C (walkSubgraph (GraphWalk.cons hl r)) =
            walkSubgraph (GraphWalk.nil haG) := by
          refine (Compatible.of_le_le (subgraphInter_le hCG) (walkSubgraph_le _)).ext ?_ ?_
          · rw [vertexSet_subgraphInter, vertexSet_walkSubgraph, vertexSet_walkSubgraph]
            ext x
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_cons, List.mem_cons,
              GraphWalk.support_nil, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨hxC, rfl | hxr⟩
              · rfl
              · exact (hhit' x hxr hxC).elim
            · rintro rfl
              exact ⟨hv₀C, Or.inl rfl⟩
          · rw [edgeSet_subgraphInter hCG (walkSubgraph_le _), edgeSet_walkSubgraph,
              edgeSet_walkSubgraph]
            ext f
            simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.edges_cons, List.mem_cons,
              GraphWalk.edges_nil, List.not_mem_nil, iff_false, not_and]
            rintro hfC (rfl | hfr)
            · exact heC hfC
            · obtain ⟨x, y, hxyC⟩ := C.exists_isLink_of_mem_edgeSet hfC
              have hxyG : G.IsLink f x y := hxyC.mono hCG
              have hx_r : x ∈ r.support := r.left_mem_support_of_mem_edges hfr hxyG
              exact hhit' x hx_r hxyC.left_mem
        rw [heq]
        exact isGraphPathWithEnds_walkSubgraph (List.nodup_singleton a)

/-! ## 3. Rerouting a Path Along a Circuit Arc -/

/-- If `P` is a path in `G` from `a` to `b`, `W_sub` is a contiguous subwalk of `P` between `v` and
`v'`, and `Q` is a path in `G` between `v` and `v'`, then `(P \ E(W_sub)) ∪ Q` contains a path `P'`
in `G` from `a` to `b` with `V(P') ⊆ V(P) ∪ V(Q)` and `E(P') ⊆ (E(P) \ E(P_sub)) ∪ E(Q)`. -/
theorem reroute_path_along_arc {G P P_sub Q : Graph α β} {a b v v' : α}
    (_hP : IsGraphPathWithEnds G P a b)
    (_hP_sub : P_sub ≤ P)
    (hP_decomp : ∃ P₁ P₂ : Graph α β,
      P₁ ≤ P ∧ P₂ ≤ P ∧
      IsGraphPathWithEnds G P₁ a v ∧ IsGraphPathWithEnds G P₂ v' b ∧
      Disjoint E(P₁) E(P_sub) ∧ Disjoint E(P₂) E(P_sub))
    (hQ : IsGraphPathWithEnds G Q v v') :
    ∃ P' : Graph α β,
      IsGraphPathWithEnds G P' a b ∧
      V(P') ⊆ V(P) ∪ V(Q) ∧
      E(P') ⊆ (E(P) \ E(P_sub)) ∪ E(Q) := by
  obtain ⟨P₁, P₂, hP₁P, hP₂P, hP₁, hP₂, hdisj₁, hdisj₂⟩ := hP_decomp
  obtain ⟨hP₁G, W₁, _, hV₁, hE₁⟩ := hP₁
  obtain ⟨hQG, WQ, _, hVQ, hEQ⟩ := hQ
  obtain ⟨hP₂G, W₂, _, hV₂, hE₂⟩ := hP₂
  obtain ⟨W₁G, hs₁, he₁⟩ := exists_walk_up_of_le hP₁G W₁
  obtain ⟨WQG, hsQ, heQ⟩ := exists_walk_up_of_le hQG WQ
  obtain ⟨W₂G, hs₂, he₂⟩ := exists_walk_up_of_le hP₂G W₂
  let W_all := W₁G.append (WQG.append W₂G)
  obtain ⟨P', hP'_path, hP'V, hP'E⟩ := exists_isGraphPathWithEnds_of_walk W_all
  refine ⟨P', hP'_path, ?_, ?_⟩
  · refine hP'V.trans fun x hx => ?_
    simp only [W_all, mem_ofPred_eq, GraphWalk.mem_support_append, hs₁, hsQ, hs₂] at hx
    rcases hx with hx₁ | hxQ | hx₂
    · exact Or.inl (hP₁P.vertexSet_mono (by rw [hV₁]; exact hx₁))
    · exact Or.inr (by rw [hVQ]; exact hxQ)
    · exact Or.inl (hP₂P.vertexSet_mono (by rw [hV₂]; exact hx₂))
  · refine hP'E.trans fun e he => ?_
    simp only [W_all, mem_ofPred_eq, GraphWalk.edges_append, List.mem_append,
      he₁, heQ, he₂] at he
    rcases he with he₁' | heQ' | he₂'
    · have heP₁ : e ∈ E(P₁) := by rw [hE₁]; exact he₁'
      exact Or.inl ⟨hP₁P.edgeSet_mono heP₁, disjoint_left.mp hdisj₁ heP₁⟩
    · exact Or.inr (by rw [hEQ]; exact heQ')
    · have heP₂ : e ∈ E(P₂) := by rw [hE₂]; exact he₂'
      exact Or.inl ⟨hP₂P.edgeSet_mono heP₂, disjoint_left.mp hdisj₂ heP₂⟩

/-! ## 4. Total Union Edge Count and the Three Strict-Decrease Moves of GM03 (4.1) -/

/-- The set of all edges in `C₁ ∪ ⋯ ∪ C_s ∪ P₁ ∪ ⋯ ∪ P_r`. -/
def totalUnionEdgeSet {s r : ℕ} (C : Fin s → Graph α β) (P : Fin r → Graph α β) : Set β :=
  (⋃ j : Fin s, E(C j)) ∪ (⋃ i : Fin r, E(P i))

/-- The total number of edges `|E(C₁ ∪ ⋯ ∪ C_s ∪ P₁ ∪ ⋯ ∪ P_r)|` minimized in `(1)` of the proof of
Graph Minors III, (4.1) (page 60). -/
noncomputable def totalUnionEdges {s r : ℕ} (C : Fin s → Graph α β) (P : Fin r → Graph α β) : ℕ :=
  (totalUnionEdgeSet C P).ncard

theorem totalUnionEdgeSet_subset_edgeSet {s r : ℕ} {G : Graph α β}
    {C : Fin s → Graph α β} {P : Fin r → Graph α β}
    (hCG : ∀ j, C j ≤ G) (hPG : ∀ i, P i ≤ G) :
    totalUnionEdgeSet C P ⊆ E(G) :=
  union_subset (iUnion_subset fun j => (hCG j).edgeSet_mono)
    (iUnion_subset fun i => (hPG i).edgeSet_mono)

theorem totalUnionEdgeSet_finite {s r : ℕ} {G : Graph α β} (hfin : E(G).Finite)
    {C : Fin s → Graph α β} {P : Fin r → Graph α β}
    (hCG : ∀ j, C j ≤ G) (hPG : ∀ i, P i ≤ G) :
    (totalUnionEdgeSet C P).Finite :=
  hfin.subset (totalUnionEdgeSet_subset_edgeSet hCG hPG)

/-- Condition `(1)` of the proof of Graph Minors III, (4.1) (page 60):
"Choose $C_1, \dots, C_s, P_1, \dots, P_r$ with $$ |E(C_1 \cup \cdots \cup C_s \cup P_1 \cup
\cdots \cup P_r)| \text{ minimum.}" -/
theorem exists_min_totalUnionEdges {s r : ℕ}
    (IsValidPair : (Fin s → Graph α β) → (Fin r → Graph α β) → Prop)
    (hex : ∃ C₀ P₀, IsValidPair C₀ P₀) :
    ∃ C P, IsValidPair C P ∧
      ∀ C' P', IsValidPair C' P' → totalUnionEdges C P ≤ totalUnionEdges C' P' := by
  classical
  obtain ⟨C₀, P₀, h₀⟩ := hex
  have hne : {n : ℕ | ∃ C P, IsValidPair C P ∧ totalUnionEdges C P = n}.Nonempty :=
    ⟨totalUnionEdges C₀ P₀, C₀, P₀, h₀, rfl⟩
  obtain ⟨C, P, hCP, hmin⟩ := Nat.sInf_mem hne
  refine ⟨C, P, hCP, fun C' P' h' => ?_⟩
  rw [hmin]
  exact Nat.sInf_le ⟨C', P', h', rfl⟩

/-- **Move 1 (Boundary shortening move, GM03 (4.1) paragraph 2, page 60)**:
Replacing `P i` by a subpath `P'_i ≤ P i` that omits an edge `e ∈ E(P i)` not lying in any `E(C j)`
strictly decreases `totalUnionEdges C P`. -/
theorem totalUnionEdges_lt_of_replace_subpath {s r : ℕ} [DecidableEq (Fin r)] {G : Graph α β}
    (hfin : E(G).Finite)
    {C : Fin s → Graph α β} {P : Fin r → Graph α β}
    (hCG : ∀ j, C j ≤ G) (hPG : ∀ k, P k ≤ G)
    (hP_disj : Pairwise (fun k₁ k₂ => Disjoint V(P k₁) V(P k₂)))
    {i : Fin r} {P'_i : Graph α β} (hP'_le : P'_i ≤ P i)
    {e : β} (he_Pi : e ∈ E(P i)) (he_not_P' : e ∉ E(P'_i))
    (he_not_C : ∀ j : Fin s, e ∉ E(C j)) :
    totalUnionEdges C (Function.update P i P'_i) < totalUnionEdges C P := by
  have hsub : totalUnionEdgeSet C (Function.update P i P'_i) ⊆ totalUnionEdgeSet C P := by
    rintro f (hfC | hfP)
    · exact Or.inl hfC
    · obtain ⟨k, hfk⟩ := mem_iUnion.mp hfP
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self] at hfk
        exact Or.inr (mem_iUnion.mpr ⟨k, hP'_le.edgeSet_mono hfk⟩)
      · rw [Function.update_of_ne hki] at hfk
        exact Or.inr (mem_iUnion.mpr ⟨k, hfk⟩)
  have he_in : e ∈ totalUnionEdgeSet C P :=
    Or.inr (mem_iUnion.mpr ⟨i, he_Pi⟩)
  have he_not_in : e ∉ totalUnionEdgeSet C (Function.update P i P'_i) := by
    rintro (heC | heP)
    · obtain ⟨j, hej⟩ := mem_iUnion.mp heC
      exact he_not_C j hej
    · obtain ⟨k, hek⟩ := mem_iUnion.mp heP
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self] at hek
        exact he_not_P' hek
      · rw [Function.update_of_ne hki] at hek
        have hdisjE := disjoint_edgeSet_of_disjoint_vertexSet (hPG i) (hPG k)
            (hP_disj (Ne.symm hki))
        exact disjoint_left.mp hdisjE he_Pi hek
  exact Set.ncard_lt_ncard ⟨hsub, fun h => he_not_in (h he_in)⟩
    (totalUnionEdgeSet_finite hfin hCG hPG)

/-- **Move 2 (Outer detour move, GM03 (4.1) paragraph 4, page 60)**:
If `P_sub ≤ P i` and `C j = Q₁ ∪ Q₂` where `Q₁, Q₂ ≤ C j` are edge-disjoint and `Q₂` contains an
edge `e₀` not in any `E(P k)`, then replacing `C j` by `subgraphUnion G P_sub Q₁` strictly decreases
`totalUnionEdges C P`. -/
theorem totalUnionEdges_lt_of_replace_circuit {s r : ℕ} [DecidableEq (Fin s)] {G : Graph α β}
    (hfin : E(G).Finite)
    {C : Fin s → Graph α β} {P : Fin r → Graph α β}
    (hCG : ∀ m, C m ≤ G) (hPG : ∀ k, P k ≤ G)
    (hC_disj : Pairwise (fun m₁ m₂ => Disjoint V(C m₁) V(C m₂)))
    {j : Fin s} {i : Fin r} {P_sub Q₁ Q₂ : Graph α β}
    (hP_sub : P_sub ≤ P i) (hQ₁ : Q₁ ≤ C j) (hQ₂ : Q₂ ≤ C j)
    (hQ_disj : Disjoint E(Q₁) E(Q₂))
    {e₀ : β} (he₀_Q₂ : e₀ ∈ E(Q₂)) (he₀_not_P : ∀ k : Fin r, e₀ ∉ E(P k)) :
    totalUnionEdges (Function.update C j (subgraphUnion G P_sub Q₁)) P <
      totalUnionEdges C P := by
  have hP_sub_G : P_sub ≤ G := hP_sub.trans (hPG i)
  have hQ₁_G : Q₁ ≤ G := hQ₁.trans (hCG j)
  have he₀_Cj : e₀ ∈ E(C j) := hQ₂.edgeSet_mono he₀_Q₂
  have hsub : totalUnionEdgeSet (Function.update C j (subgraphUnion G P_sub Q₁)) P ⊆
      totalUnionEdgeSet C P := by
    rintro f (hfC | hfP)
    · obtain ⟨m, hfm⟩ := mem_iUnion.mp hfC
      by_cases hmj : m = j
      · subst hmj
        rw [Function.update_self, edgeSet_subgraphUnion hP_sub_G hQ₁_G] at hfm
        rcases hfm with hfm_P | hfm_Q₁
        · exact Or.inr (mem_iUnion.mpr ⟨i, hP_sub.edgeSet_mono hfm_P⟩)
        · exact Or.inl (mem_iUnion.mpr ⟨m, hQ₁.edgeSet_mono hfm_Q₁⟩)
      · rw [Function.update_of_ne hmj] at hfm
        exact Or.inl (mem_iUnion.mpr ⟨m, hfm⟩)
    · exact Or.inr hfP
  have he₀_in : e₀ ∈ totalUnionEdgeSet C P :=
    Or.inl (mem_iUnion.mpr ⟨j, he₀_Cj⟩)
  have he₀_not_in :
      e₀ ∉ totalUnionEdgeSet (Function.update C j (subgraphUnion G P_sub Q₁)) P := by
    rintro (heC | heP)
    · obtain ⟨m, hem⟩ := mem_iUnion.mp heC
      by_cases hmj : m = j
      · subst hmj
        rw [Function.update_self, edgeSet_subgraphUnion hP_sub_G hQ₁_G] at hem
        rcases hem with hem_P | hem_Q₁
        · exact he₀_not_P i (hP_sub.edgeSet_mono hem_P)
        · exact disjoint_left.mp hQ_disj hem_Q₁ he₀_Q₂
      · rw [Function.update_of_ne hmj] at hem
        have hdisjE := disjoint_edgeSet_of_disjoint_vertexSet (hCG j) (hCG m)
            (hC_disj (Ne.symm hmj))
        exact disjoint_left.mp hdisjE he₀_Cj hem
    · obtain ⟨k, hek⟩ := mem_iUnion.mp heP
      exact he₀_not_P k hek
  exact Set.ncard_lt_ncard ⟨hsub, fun h => he₀_not_in (h he₀_in)⟩
    (totalUnionEdgeSet_finite hfin hCG hPG)

/-- **Deduction from Property `(2)` (GM03 (4.1) paragraph 6, pages 60–61)**:
Suppose Property `(2)` holds at `j`: for every `i'` and every `v ∈ V(C j) ∩ V(P i')`, there is a
subpath `R ≤ P i'` from `v` to the target `Z` satisfying `InsidePred R`. If `Q_k ≤ C j` has the
property that no path `R` in `G` from `V(Q_k)` to `Z` avoiding `V(P_sub)` (where `P_sub ≤ P i`)
satisfies `InsidePred R`, then `V(Q_k)` is disjoint from `V(P i')` for every `i' ≠ i`. -/
theorem disjoint_other_paths_of_no_escape_from_arc {r : ℕ} {G C_j Q_k P_sub : Graph α β}
    {P : Fin r → Graph α β} {Z : Set α} {InsidePred : Graph α β → Prop}
    (hQ_k : Q_k ≤ C_j)
    {i : Fin r} (hP_sub : P_sub ≤ P i)
    (hP_disj : Pairwise (fun k₁ k₂ => Disjoint V(P k₁) V(P k₂)))
    (hProp2 : ∀ (i' : Fin r) (v : α), v ∈ V(C_j) ∩ V(P i') →
      ∃ z ∈ Z, ∃ R : Graph α β, R ≤ P i' ∧ IsGraphPathWithEnds G R v z ∧ InsidePred R)
    (hNoEscape : ¬ ∃ v ∈ V(Q_k), ∃ z ∈ Z, ∃ R : Graph α β,
      IsGraphPathWithEnds G R v z ∧ Disjoint V(R) V(P_sub) ∧ InsidePred R) :
    ∀ i' : Fin r, i' ≠ i → Disjoint V(Q_k) V(P i') := by
  intro i' hi'
  refine disjoint_left.mpr fun v hvQ hvPi' => ?_
  have hvCj : v ∈ V(C_j) := hQ_k.vertexSet_mono hvQ
  obtain ⟨z, hzZ, R, hR_le, hR_path, hR_in⟩ := hProp2 i' v ⟨hvCj, hvPi'⟩
  have hdisj_R : Disjoint V(R) V(P_sub) :=
    disjoint_of_subset hR_le.vertexSet_mono hP_sub.vertexSet_mono (hP_disj hi')
  exact hNoEscape ⟨v, hvQ, z, hzZ, R, hR_path, hdisj_R, hR_in⟩

/-- **Move 3 (Inner detour move, GM03 (4.1) paragraph 6, page 61)**:
If `P_sub ≤ P i`, `Q_k ≤ C j`, and `P'_i` is a rerouted path with `V(P'_i) ⊆ V(P i) ∪ V(Q_k)` and
`E(P'_i) ⊆ (E(P i) \ E(P_sub)) ∪ E(Q_k)`, where `V(Q_k)` is disjoint from `V(P i')` for all
`i' ≠ i`, and `e₁ ∈ E(P_sub)` lies in no `E(C m)`, then `Function.update P i P'_i` is pairwise
vertex-disjoint and strictly decreases `totalUnionEdges C P`. -/
theorem totalUnionEdges_lt_of_reroute_path {s r : ℕ} [DecidableEq (Fin r)] {G : Graph α β}
    (hfin : E(G).Finite)
    {C : Fin s → Graph α β} {P : Fin r → Graph α β}
    (hCG : ∀ m, C m ≤ G) (hPG : ∀ k, P k ≤ G)
    (hP_disj : Pairwise (fun k₁ k₂ => Disjoint V(P k₁) V(P k₂)))
    {j : Fin s} {i : Fin r} {P_sub Q_k P'_i : Graph α β}
    (hP_sub : P_sub ≤ P i) (hQ_k : Q_k ≤ C j)
    (hP'_V : V(P'_i) ⊆ V(P i) ∪ V(Q_k))
    (hP'_E : E(P'_i) ⊆ (E(P i) \ E(P_sub)) ∪ E(Q_k))
    (hQ_disj_other : ∀ i' : Fin r, i' ≠ i → Disjoint V(Q_k) V(P i'))
    {e₁ : β} (he₁_sub : e₁ ∈ E(P_sub)) (he₁_not_C : ∀ m : Fin s, e₁ ∉ E(C m)) :
    Pairwise (fun k₁ k₂ => Disjoint V(Function.update P i P'_i k₁) V(Function.update P i P'_i k₂)) ∧
      totalUnionEdges C (Function.update P i P'_i) < totalUnionEdges C P := by
  refine ⟨?_, ?_⟩
  · intro k₁ k₂ hk₁₂
    by_cases hk₁ : k₁ = i
    · subst hk₁
      have hk₂ : k₂ ≠ k₁ := hk₁₂.symm
      rw [Function.update_self, Function.update_of_ne hk₂]
      exact disjoint_of_subset_left hP'_V
        (disjoint_union_left.mpr ⟨hP_disj hk₁₂, hQ_disj_other k₂ hk₂⟩)
    · by_cases hk₂ : k₂ = i
      · subst hk₂
        rw [Function.update_of_ne hk₁, Function.update_self]
        exact disjoint_of_subset_right hP'_V
          (disjoint_union_right.mpr ⟨hP_disj hk₁₂, (hQ_disj_other k₁ hk₁).symm⟩)
      · rw [Function.update_of_ne hk₁, Function.update_of_ne hk₂]
        exact hP_disj hk₁₂
  · have he₁_Pi : e₁ ∈ E(P i) := hP_sub.edgeSet_mono he₁_sub
    have hsub : totalUnionEdgeSet C (Function.update P i P'_i) ⊆ totalUnionEdgeSet C P := by
      rintro f (hfC | hfP)
      · exact Or.inl hfC
      · obtain ⟨k, hfk⟩ := mem_iUnion.mp hfP
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self] at hfk
          rcases hP'_E hfk with ⟨hfPi, _⟩ | hfQ
          · exact Or.inr (mem_iUnion.mpr ⟨k, hfPi⟩)
          · exact Or.inl (mem_iUnion.mpr ⟨j, hQ_k.edgeSet_mono hfQ⟩)
        · rw [Function.update_of_ne hki] at hfk
          exact Or.inr (mem_iUnion.mpr ⟨k, hfk⟩)
    have he₁_in : e₁ ∈ totalUnionEdgeSet C P :=
      Or.inr (mem_iUnion.mpr ⟨i, he₁_Pi⟩)
    have he₁_not_in : e₁ ∉ totalUnionEdgeSet C (Function.update P i P'_i) := by
      rintro (heC | heP)
      · obtain ⟨m, hem⟩ := mem_iUnion.mp heC
        exact he₁_not_C m hem
      · obtain ⟨k, hek⟩ := mem_iUnion.mp heP
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self] at hek
          rcases hP'_E hek with ⟨_, he_not_sub⟩ | heQ
          · exact he_not_sub he₁_sub
          · exact he₁_not_C j (hQ_k.edgeSet_mono heQ)
        · rw [Function.update_of_ne hki] at hek
          have hdisjE := disjoint_edgeSet_of_disjoint_vertexSet (hPG i) (hPG k)
            (hP_disj (Ne.symm hki))
          exact disjoint_left.mp hdisjE he₁_Pi hek
    exact Set.ncard_lt_ncard ⟨hsub, fun h => he₁_not_in (h he₁_in)⟩
      (totalUnionEdgeSet_finite hfin hCG hPG)

/-- If `W₀` and `W` are simple walks in `G` with the same endpoints `a, b` and `W.edges ⊆ W₀.edges`,
then `W.support = W₀.support` and `W.edges = W₀.edges`. -/
theorem eq_of_isSimple_subwalk_edges {G : Graph α β} {a b : α}
    (W₀ W : GraphWalk G a b) (hW₀ : W₀.IsSimple) (hW : W.IsSimple)
    (hedges : ∀ e ∈ W.edges, e ∈ W₀.edges) :
    W.support = W₀.support ∧ W.edges = W₀.edges := by
  induction W₀ with
  | @nil a ha =>
    cases W with
    | nil _ => exact ⟨rfl, rfl⟩
    | @cons _ w _ e hl r =>
      exact (List.not_mem_nil (hedges e List.mem_cons_self)).elim
  | @cons a y b e₀ hl₀ r₀ ih =>
    have ha_not_r₀ : a ∉ r₀.support := (List.nodup_cons.mp hW₀).1
    have hr₀ : r₀.IsSimple := (List.nodup_cons.mp hW₀).2
    have hab : a ≠ b := fun h => ha_not_r₀ (h ▸ r₀.end_mem_support)
    cases W with
    | nil _ => exact (hab rfl).elim
    | @cons _ w _ e hl r =>
      have ha_not_r : a ∉ r.support := (List.nodup_cons.mp hW).1
      have hr : r.IsSimple := (List.nodup_cons.mp hW).2
      have he_mem : e ∈ (GraphWalk.cons hl₀ r₀).edges := hedges e List.mem_cons_self
      have he₀_mem : e₀ ∈ (GraphWalk.cons hl₀ r₀).edges := List.mem_cons_self
      have he_eq : e = e₀ :=
        unique_inc_first hW₀ he_mem he₀_mem ⟨w, hl⟩ ⟨y, hl₀⟩
      subst he_eq
      have hwy : w = y := by
        rcases hl.right_eq_or_eq hl₀ with rfl | rfl
        · exact (ha_not_r r.start_mem_support).elim
        · rfl
      subst hwy
      have hr_edges : ∀ f ∈ r.edges, f ∈ r₀.edges := by
        intro f hf
        have hf_mem := hedges f (List.mem_cons_of_mem _ hf)
        rcases List.mem_cons.mp hf_mem with rfl | hf_r₀
        · exact (ha_not_r (r.left_mem_support_of_mem_edges hf hl₀)).elim
        · exact hf_r₀
      obtain ⟨hsupp, hed⟩ := ih r hr₀ hr hr_edges
      exact ⟨congrArg (List.cons a) hsupp, congrArg (List.cons e) hed⟩

/-- If `W₁.append W₂` is a simple walk in `G` and `W` is a simple walk in `G` between `x, y ∈
W₂.support`
with `W.edges ⊆ (W₁.append W₂).edges`, then `W.edges ⊆ W₂.edges`. -/
theorem edges_subset_right_of_append {G : Graph α β} {a u b x y : α}
    (W₁ : GraphWalk G a u) (W₂ : GraphWalk G u b)
    (hW₁₂ : (W₁.append W₂).IsSimple)
    (W : GraphWalk G x y) (hW : W.IsSimple)
    (hx : x ∈ W₂.support) (hy : y ∈ W₂.support)
    (hedges : ∀ e ∈ W.edges, e ∈ (W₁.append W₂).edges) :
    ∀ e ∈ W.edges, e ∈ W₂.edges := by
  induction W₁ with
  | nil _ => exact hedges
  | @cons a w u e₀ hl₀ r₁ ih =>
    have hcons : ((GraphWalk.cons hl₀ r₁).append W₂) = GraphWalk.cons hl₀ (r₁.append W₂) := rfl
    rw [hcons] at hW₁₂ hedges
    have ha_not : a ∉ (r₁.append W₂).support := (List.nodup_cons.mp hW₁₂).1
    have hr₁₂ : (r₁.append W₂).IsSimple := (List.nodup_cons.mp hW₁₂).2
    have hx_r₁₂ : x ∈ (r₁.append W₂).support :=
      (GraphWalk.mem_support_append r₁ W₂).mpr (Or.inr hx)
    have hy_r₁₂ : y ∈ (r₁.append W₂).support :=
      (GraphWalk.mem_support_append r₁ W₂).mpr (Or.inr hy)
    have hxa : x ≠ a := fun h => ha_not (h ▸ hx_r₁₂)
    have hya : y ≠ a := fun h => ha_not (h ▸ hy_r₁₂)
    have he₀_not_W : e₀ ∉ W.edges := by
      intro he₀W
      have haW : a ∈ W.support := W.left_mem_support_of_mem_edges he₀W hl₀
      obtain ⟨W_l, W_r, hsplit⟩ := W.exists_append_of_mem haW
      have hnd_E : (W_l.edges ++ W_r.edges).Nodup := by
        have h1 : W.edges.Nodup := hW.edges_nodup
        rwa [hsplit, GraphWalk.edges_append] at h1
      have hd_E := List.nodup_append.mp hnd_E
      have hex_l : ∃ e₁ ∈ W_l.edges, G.Inc e₁ a := by
        have hrev : W_l.reverse.edges = W_l.edges.reverse := GraphWalk.edges_reverse W_l
        cases hWl_rev : W_l.reverse with
        | nil _ =>
          have hmem : x ∈ (W_l.reverse).support := by
            rw [GraphWalk.support_reverse, List.mem_reverse]
            exact W_l.start_mem_support
          rw [hWl_rev] at hmem
          exact (hxa (List.mem_singleton.mp hmem)).elim
        | @cons _ z _ e₁ hl₁ r_l =>
          refine ⟨e₁, ?_, z, hl₁⟩
          have : e₁ ∈ W_l.reverse.edges := by rw [hWl_rev]; exact List.mem_cons_self
          rwa [hrev, List.mem_reverse] at this
      have hex_r : ∃ e₂ ∈ W_r.edges, G.Inc e₂ a := by
        cases W_r with
        | nil _ => exact (hya rfl).elim
        | @cons _ z _ e₂ hl₂ r_r => exact ⟨e₂, List.mem_cons_self, z, hl₂⟩
      obtain ⟨e₁, he₁, hinc₁⟩ := hex_l
      obtain ⟨e₂, he₂, hinc₂⟩ := hex_r
      have he₁_in : e₁ ∈ (GraphWalk.cons hl₀ (r₁.append W₂)).edges :=
        hedges e₁ (by rw [hsplit, GraphWalk.edges_append, List.mem_append]; exact Or.inl he₁)
      have he₂_in : e₂ ∈ (GraphWalk.cons hl₀ (r₁.append W₂)).edges :=
        hedges e₂ (by rw [hsplit, GraphWalk.edges_append, List.mem_append]; exact Or.inr he₂)
      have he₁_eq : e₁ = e₀ :=
        unique_inc_first hW₁₂ he₁_in List.mem_cons_self hinc₁ ⟨w, hl₀⟩
      have he₂_eq : e₂ = e₀ :=
        unique_inc_first hW₁₂ he₂_in List.mem_cons_self hinc₂ ⟨w, hl₀⟩
      exact hd_E.2.2 e₀ (he₁_eq ▸ he₁) e₀ (he₂_eq ▸ he₂) rfl
    refine ih W₂ hr₁₂ hx hy (fun e he => ?_)
    rcases List.mem_cons.mp (hedges e he) with rfl | he'
    · exact (he₀_not_W he).elim
    · exact he'

theorem isSimple_reverse_append {G : Graph α β} {a u b : α}
    (W₁ : GraphWalk G a u) (W₂ : GraphWalk G u b)
    (hW₁₂ : (W₁.append W₂).IsSimple) :
    (W₂.reverse.append W₁.reverse).IsSimple := by
  have hsp := isSimple_of_append hW₁₂
  have hnd : (W₁.support ++ W₂.support.tail).Nodup := by
    have h' : (W₁.append W₂).support.Nodup := hW₁₂
    rwa [GraphWalk.support_append] at h'
  have hd := List.nodup_append.mp hnd
  unfold GraphWalk.IsSimple
  rw [GraphWalk.support_append]
  have h1 : W₂.reverse.support.Nodup := hsp.2.reverse
  have h2 : W₁.reverse.support.Nodup := hsp.1.reverse
  refine List.nodup_append.mpr ⟨h1, h2.tail, fun z hz₂ z' hz₁ hzz' => ?_⟩
  subst hzz'
  rw [GraphWalk.support_reverse, List.mem_reverse] at hz₂
  have hz₁_full : z ∈ W₁.reverse.support := by
    rw [W₁.reverse.support_eq_cons]
    exact List.mem_cons_of_mem _ hz₁
  have hz₁_mem : z ∈ W₁.support := by
    rwa [GraphWalk.support_reverse, List.mem_reverse] at hz₁_full
  rw [W₂.support_eq_cons] at hz₂
  rcases List.mem_cons.mp hz₂ with rfl | hz₂_tail
  · rw [W₁.reverse.support_eq_cons] at h2
    exact (List.nodup_cons.mp h2).1 hz₁
  · exact hd.2.2 z hz₁_mem z hz₂_tail rfl

/-- If `W₁.append W₂` is a simple walk in `G` and `W` is a simple walk in `G` between `x, y ∈
W₁.support`
with `W.edges ⊆ (W₁.append W₂).edges`, then `W.edges ⊆ W₁.edges`. -/
theorem edges_subset_left_of_append {G : Graph α β} {a u b x y : α}
    (W₁ : GraphWalk G a u) (W₂ : GraphWalk G u b)
    (hW₁₂ : (W₁.append W₂).IsSimple)
    (W : GraphWalk G x y) (hW : W.IsSimple)
    (hx : x ∈ W₁.support) (hy : y ∈ W₁.support)
    (hedges : ∀ e ∈ W.edges, e ∈ (W₁.append W₂).edges) :
    ∀ e ∈ W.edges, e ∈ W₁.edges := by
  have hrev := edges_subset_right_of_append W₂.reverse W₁.reverse
    (isSimple_reverse_append W₁ W₂ hW₁₂) W hW
    (by rw [GraphWalk.support_reverse, List.mem_reverse]; exact hx)
    (by rw [GraphWalk.support_reverse, List.mem_reverse]; exact hy)
    (fun e he => by
      have he' := hedges e he
      rw [GraphWalk.edges_append, List.mem_append] at he' ⊢
      rcases he' with h | h
      · exact Or.inr (by rw [GraphWalk.edges_reverse, List.mem_reverse]; exact h)
      · exact Or.inl (by rw [GraphWalk.edges_reverse, List.mem_reverse]; exact h))
  intro e he
  have he' := hrev e he
  rwa [GraphWalk.edges_reverse, List.mem_reverse] at he'

/-- Two subpaths `Q₁, Q₂ ≤ P` of a path `P` in `G` with the same ends `v, v'` are equal. -/
theorem eq_of_isGraphPathWithEnds_le {G P Q₁ Q₂ : Graph α β} {a b v v' : α}
    (hP : IsGraphPathWithEnds G P a b)
    (hQ₁ : IsGraphPathWithEnds G Q₁ v v') (hQ₁_le : Q₁ ≤ P)
    (hQ₂ : IsGraphPathWithEnds G Q₂ v v') (hQ₂_le : Q₂ ≤ P) :
    Q₁ = Q₂ := by
  suffices h_eq_walk : ∀ {x y : α} (WP : GraphWalk G x y), WP.IsSimple →
      ∀ {Q : Graph α β}, IsGraphPathWithEnds G Q v v' →
        V(Q) ⊆ {z | z ∈ WP.support} → E(Q) ⊆ {e | e ∈ WP.edges} →
      ∀ {Q' : Graph α β}, IsGraphPathWithEnds G Q' v v' →
        V(Q') ⊆ {z | z ∈ WP.support} → E(Q') ⊆ {e | e ∈ WP.edges} →
      Q = Q' by
    rcases hP with ⟨hPG, W, hW, hVP, hEP⟩
    obtain ⟨WG, hsG, heG⟩ := exists_walk_up_of_le hPG W
    have hWG : WG.IsSimple := by unfold GraphWalk.IsSimple; rw [hsG]; exact hW
    refine h_eq_walk WG hWG hQ₁ ?_ ?_ hQ₂ ?_ ?_
    · intro z hz
      have hzP : z ∈ V(P) := hQ₁_le.vertexSet_mono hz
      rw [hVP] at hzP
      change z ∈ WG.support
      rwa [hsG]
    · intro e he
      have heP : e ∈ E(P) := hQ₁_le.edgeSet_mono he
      rw [hEP] at heP
      change e ∈ WG.edges
      rwa [heG]
    · intro z hz
      have hzP : z ∈ V(P) := hQ₂_le.vertexSet_mono hz
      rw [hVP] at hzP
      change z ∈ WG.support
      rwa [hsG]
    · intro e he
      have heP : e ∈ E(P) := hQ₂_le.edgeSet_mono he
      rw [hEP] at heP
      change e ∈ WG.edges
      rwa [heG]
  intro x y WP hWP Q hQ hVQ hEQ Q' hQ' hVQ' hEQ'
  have hv_WP : v ∈ WP.support := hVQ hQ.left_mem
  have hv'_WP : v' ∈ WP.support := hVQ hQ.right_mem
  obtain ⟨W₁, W₂, rfl⟩ := WP.exists_append_of_mem hv_WP
  rcases (GraphWalk.mem_support_append W₁ W₂).mp hv'_WP with hv'_1 | hv'_2
  · obtain ⟨A₁, A₂, hA⟩ := W₁.exists_append_of_mem hv'_1
    subst hA
    have hsp1 := isSimple_of_append hWP
    have hsp2 := isSimple_of_append hsp1.1
    have hA₂_rev : A₂.reverse.IsSimple := hsp2.2.reverse
    have hsub_A₂ : ∀ {R : Graph α β}, IsGraphPathWithEnds G R v v' →
        E(R) ⊆ {e | e ∈ ((A₁.append A₂).append W₂).edges} → R = walkSubgraph A₂.reverse := by
      intro R hR hER
      rcases hR with ⟨hRG, WR, hWR, hVR, hER_eq⟩
      obtain ⟨WRG, hsR, heR⟩ := exists_walk_up_of_le hRG WR
      have hWRG : WRG.IsSimple := by unfold GraphWalk.IsSimple; rw [hsR]; exact hWR
      have hed1 : ∀ e ∈ WRG.reverse.edges, e ∈ ((A₁.append A₂).append W₂).edges := by
        intro e he
        rw [GraphWalk.edges_reverse, List.mem_reverse, heR] at he
        exact hER (by rw [hER_eq]; exact he)
      have hed2 := edges_subset_left_of_append (A₁.append A₂) W₂ hWP
        WRG.reverse hWRG.reverse
        ((GraphWalk.mem_support_append A₁ A₂).mpr (Or.inr A₂.start_mem_support))
        ((GraphWalk.mem_support_append A₁ A₂).mpr (Or.inr A₂.end_mem_support)) hed1
      have hed3 := edges_subset_right_of_append A₁ A₂ hsp1.1
        WRG.reverse hWRG.reverse A₂.start_mem_support A₂.end_mem_support hed2
      have hed4 : ∀ e ∈ WRG.edges, e ∈ A₂.reverse.edges := by
        intro e he
        rw [GraphWalk.edges_reverse, List.mem_reverse]
        exact hed3 e (by rw [GraphWalk.edges_reverse, List.mem_reverse]; exact he)
      obtain ⟨hsupp_eq, hed_eq⟩ := eq_of_isSimple_subwalk_edges A₂.reverse WRG hA₂_rev hWRG hed4
      refine (Compatible.of_le_le hRG (walkSubgraph_le A₂.reverse)).ext ?_ ?_
      · rw [hVR, vertexSet_walkSubgraph, ← hsR, hsupp_eq]
      · rw [hER_eq, edgeSet_walkSubgraph, ← heR, hed_eq]
    exact (hsub_A₂ hQ hEQ).trans (hsub_A₂ hQ' hEQ').symm
  · obtain ⟨B₁, B₂, hB⟩ := W₂.exists_append_of_mem hv'_2
    subst hB
    have hsp1 := isSimple_of_append hWP
    have hsp2 := isSimple_of_append hsp1.2
    have hB₁_s : B₁.IsSimple := hsp2.1
    have hsub_B₁ : ∀ {R : Graph α β}, IsGraphPathWithEnds G R v v' →
        E(R) ⊆ {e | e ∈ (W₁.append (B₁.append B₂)).edges} → R = walkSubgraph B₁ := by
      intro R hR hER
      rcases hR with ⟨hRG, WR, hWR, hVR, hER_eq⟩
      obtain ⟨WRG, hsR, heR⟩ := exists_walk_up_of_le hRG WR
      have hWRG : WRG.IsSimple := by unfold GraphWalk.IsSimple; rw [hsR]; exact hWR
      have hed1 : ∀ e ∈ WRG.edges, e ∈ (W₁.append (B₁.append B₂)).edges := by
        intro e he
        exact hER (by rw [hER_eq, ← heR]; exact he)
      have hed2 := edges_subset_right_of_append W₁ (B₁.append B₂) hWP WRG hWRG
        ((GraphWalk.mem_support_append B₁ B₂).mpr (Or.inl B₁.start_mem_support))
        ((GraphWalk.mem_support_append B₁ B₂).mpr (Or.inl B₁.end_mem_support)) hed1
      have hed3 := edges_subset_left_of_append B₁ B₂ hsp1.2 WRG hWRG
        B₁.start_mem_support B₁.end_mem_support hed2
      obtain ⟨hsupp_eq, hed_eq⟩ := eq_of_isSimple_subwalk_edges B₁ WRG hB₁_s hWRG hed3
      refine (Compatible.of_le_le hRG (walkSubgraph_le B₁)).ext ?_ ?_
      · rw [hVR, vertexSet_walkSubgraph, ← hsR, hsupp_eq]
      · rw [hER_eq, edgeSet_walkSubgraph, ← heR, hed_eq]
    exact (hsub_B₁ hQ hEQ).trans (hsub_B₁ hQ' hEQ').symm

/-- If `P` is a family of pairwise vertex-disjoint paths in `G`, `P_sub ≤ P i` is a subpath between
`v ≠ v'`, and `Q` is a path in `G` between `v` and `v'` edge-disjoint from `P_sub`, then `Q` has an
edge not in `⋃ k, E(P k)`. -/
theorem exists_edge_not_mem_iUnion_of_path {G : Graph α β} {r : ℕ}
    {P : Fin r → Graph α β} (hP_le : ∀ k, P k ≤ G)
    (hP_disj : Pairwise (fun i₁ i₂ => Disjoint V(P i₁) V(P i₂)))
    {i : Fin r} {P_sub Q : Graph α β} {a b v v' : α}
    (hP_i : IsGraphPathWithEnds G (P i) a b)
    (hP_sub : IsGraphPathWithEnds G P_sub v v') (hP_sub_le : P_sub ≤ P i)
    (hQ : IsGraphPathWithEnds G Q v v') (hvne : v ≠ v')
    (hdisj_E : Disjoint E(P_sub) E(Q)) :
    ∃ e₀ ∈ E(Q), e₀ ∉ ⋃ k, E(P k) := by
  by_contra hall
  push Not at hall
  have hQ_copy := hQ
  rcases hQ with ⟨hQG, W, hW_simple, hVQ, hEQ⟩
  obtain ⟨WG, hsG, heG⟩ := exists_walk_up_of_le hQG W
  have hwalk : ∀ {x y : α} (W₀ : GraphWalk G x y),
      x ∈ V(P i) → (∀ e ∈ W₀.edges, e ∈ ⋃ k, E(P k)) →
      (∀ z ∈ W₀.support, z ∈ V(P i)) ∧ (∀ e ∈ W₀.edges, e ∈ E(P i)) := by
    intro x y W₀ hx hedges
    induction W₀ with
    | nil _ =>
      refine ⟨fun z hz => ?_, fun e he => by simp [GraphWalk.edges] at he⟩
      rcases List.mem_singleton.mp hz with rfl
      exact hx
    | @cons u w y e hl r ih =>
      have he_mem : e ∈ ⋃ k, E(P k) := hedges e (List.mem_cons_self ..)
      obtain ⟨k, hek⟩ := mem_iUnion.mp he_mem
      obtain ⟨x₁, x₂, hx_link⟩ := (P k).exists_isLink_of_mem_edgeSet hek
      have hx_linkG : G.IsLink e x₁ x₂ := hx_link.mono (hP_le k)
      have hu_Pk : u ∈ V(P k) := by
        rcases hl.left_eq_or_eq hx_linkG with rfl | rfl
        · exact hx_link.left_mem
        · exact hx_link.right_mem
      have hki : k = i := by
        by_contra hne
        exact disjoint_left.mp (hP_disj hne) hu_Pk hx
      subst hki
      have hw_Pi : w ∈ V(P k) := by
        rcases hl.right_eq_or_eq hx_linkG with rfl | rfl
        · exact hx_link.left_mem
        · exact hx_link.right_mem
      obtain ⟨ih_V, ih_E⟩ := ih hw_Pi (fun f hf => hedges f (List.mem_cons_of_mem _ hf))
      refine ⟨fun z hz => ?_, fun f hf => ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact ih_V z hz
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact hek
        · exact ih_E f hf
  have hv_Pi : v ∈ V(P i) := hP_sub_le.vertexSet_mono hP_sub.left_mem
  obtain ⟨hV_sub, hE_sub⟩ := hwalk WG hv_Pi (fun e he => hall e (by rw [hEQ, ← heG]; exact he))
  have hQ_le : Q ≤ P i := by
    rw [(Compatible.of_le_le hQG (hP_le i)).le_iff]
    exact ⟨fun z hz => hV_sub z (by rw [hsG]; rwa [hVQ] at hz),
      fun e he => hE_sub e (by rw [heG]; rwa [hEQ] at he)⟩
  have hQ_eq : Q = P_sub :=
    eq_of_isGraphPathWithEnds_le hP_i hQ_copy hQ_le hP_sub hP_sub_le
  obtain ⟨e₁, he₁, -⟩ := IsGraphPathWithEnds.exists_inc_left_of_ne hQ_copy hvne
  exact disjoint_left.mp hdisj_E (hQ_eq ▸ he₁) he₁

/-- Given a path `P` from `x` to `y` and a subpath `P_sub ≤ P` between `v` and `v'`, `P` decomposes
into `P₁`, `P_sub`, and `P₂` (in one of the two orientations of `{v, v'}`). -/
theorem exists_decomp_of_isGraphPathWithEnds_le {G P P_sub : Graph α β} {x y v v' : α}
    (hP : IsGraphPathWithEnds G P x y) (hP_sub : IsGraphPathWithEnds G P_sub v v')
    (hP_sub_le : P_sub ≤ P) :
    (∃ P₁ P₂ : Graph α β, P₁ ≤ P ∧ P₂ ≤ P ∧
      IsGraphPathWithEnds G P₁ x v ∧ IsGraphPathWithEnds G P₂ v' y ∧
      V(P₁) ∩ V(P_sub) = {v} ∧ Disjoint E(P₁) E(P_sub) ∧ Disjoint E(P₂) E(P_sub)) ∨
    (∃ P₁ P₂ : Graph α β, P₁ ≤ P ∧ P₂ ≤ P ∧
      IsGraphPathWithEnds G P₁ x v' ∧ IsGraphPathWithEnds G P₂ v y ∧
      V(P₁) ∩ V(P_sub) = {v'} ∧ Disjoint E(P₁) E(P_sub) ∧ Disjoint E(P₂) E(P_sub)) := by
  have hvP : v ∈ V(P) := hP_sub_le.vertexSet_mono hP_sub.left_mem
  have hv'P : v' ∈ V(P) := hP_sub_le.vertexSet_mono hP_sub.right_mem
  obtain ⟨A, B, hAP, hBP, hA, hB, hAB_union, hAB_inter, hAB_disjE⟩ := hP.exists_split_at hvP
  have hAG : IsGraphPathWithEnds G A x v := hA.mono hP.le
  have hBG : IsGraphPathWithEnds G B v y := hB.mono hP.le
  have hv'AB : v' ∈ V(A) ∪ V(B) := by
    rw [← vertexSet_subgraphUnion P A B, hAB_union]
    exact hv'P
  rcases hv'AB with hv'A | hv'B
  · right
    obtain ⟨A₁, A₂, hA₁A, hA₂A, hA₁, hA₂, _, hA_inter, hA_disjE⟩ := hAG.exists_split_at hv'A
    have hA₁G : IsGraphPathWithEnds G A₁ x v' := hA₁.mono hAG.le
    have hA₂G : IsGraphPathWithEnds G A₂ v' v := hA₂.mono hAG.le
    have hP_sub_eq : P_sub = A₂ :=
      eq_of_isGraphPathWithEnds_le hP hP_sub hP_sub_le hA₂G.symm (hA₂A.trans hAP)
    refine ⟨A₁, B, hA₁A.trans hAP, hBP, hA₁G, hBG, ?_, ?_, ?_⟩
    · rw [hP_sub_eq, hA_inter]
    · rw [hP_sub_eq]; exact hA_disjE
    · rw [hP_sub_eq]
      exact disjoint_of_subset_right hA₂A.edgeSet_mono hAB_disjE.symm
  · left
    obtain ⟨B₁, B₂, hB₁B, hB₂B, hB₁, hB₂, _, hB_inter, hB_disjE⟩ := hBG.exists_split_at hv'B
    have hB₁G : IsGraphPathWithEnds G B₁ v v' := hB₁.mono hBG.le
    have hB₂G : IsGraphPathWithEnds G B₂ v' y := hB₂.mono hBG.le
    have hP_sub_eq : P_sub = B₁ :=
      eq_of_isGraphPathWithEnds_le hP hP_sub hP_sub_le hB₁G (hB₁B.trans hBP)
    refine ⟨A, B₂, hAP, hB₂B.trans hBP, hAG, hB₂G, ?_, ?_, ?_⟩
    · apply subset_antisymm
      · intro u ⟨huA, huP_sub⟩
        have huB : u ∈ V(B) := hB₁B.vertexSet_mono (hP_sub_eq ▸ huP_sub)
        have huAB : u ∈ V(A) ∩ V(B) := ⟨huA, huB⟩
        rwa [hAB_inter] at huAB
      · rintro u rfl
        exact ⟨hAG.right_mem, hP_sub.left_mem⟩
    · rw [hP_sub_eq]
      exact disjoint_of_subset_right hB₁B.edgeSet_mono hAB_disjE
    · rw [hP_sub_eq]; exact hB_disjE.symm

/-- Given a path `P` from `x` to `y` and a subpath `P_sub ≤ P` between `v` and `v'`, there is a
prefix subpath `R₁ ≤ P` from `x` to `v₁ ∈ {v, v'}` that meets `P_sub` only at `v₁`. -/
theorem exists_prefix_disjoint_subpath {G P P_sub : Graph α β} {x y v v' : α}
    (hP : IsGraphPathWithEnds G P x y) (hP_sub : IsGraphPathWithEnds G P_sub v v')
    (hP_sub_le : P_sub ≤ P) :
    ∃ v₁ : α, (v₁ = v ∨ v₁ = v') ∧ ∃ R₁ : Graph α β,
      R₁ ≤ P ∧ IsGraphPathWithEnds G R₁ x v₁ ∧ V(R₁) ∩ V(P_sub) = {v₁} := by
  rcases exists_decomp_of_isGraphPathWithEnds_le hP hP_sub hP_sub_le with
    ⟨P₁, _, hP₁P, _, hP₁, _, hinter, _, _⟩ | ⟨P₁, _, hP₁P, _, hP₁, _, hinter, _, _⟩
  · exact ⟨v, Or.inl rfl, P₁, hP₁P, hP₁, hinter⟩
  · exact ⟨v', Or.inr rfl, P₁, hP₁P, hP₁, hinter⟩

/-- If `P ∩ C` is a path, `P_sub ≤ P` has ends `v, v' ∉ V(C)`, and a prefix `R₁ ≤ P` from `x` to
`v₁ ∈ {v, v'}` with `V(R₁) ∩ V(P_sub) = {v₁}` meets `V(C)`, then `Disjoint V(P_sub) V(C)`. -/
theorem disjoint_detour_of_isGraphPath_inter {G P P_sub R₁ C : Graph α β} {x y v v' v₁ : α}
    (hCG : C ≤ G)
    (hP : IsGraphPathWithEnds G P x y) (hP_sub : IsGraphPathWithEnds G P_sub v v')
    (hP_sub_le : P_sub ≤ P) (hv₁ : v₁ = v ∨ v₁ = v')
    (hR₁_le : R₁ ≤ P) (hR₁ : IsGraphPathWithEnds G R₁ x v₁)
    (hR₁_inter : V(R₁) ∩ V(P_sub) = {v₁})
    (hv_not : v ∉ V(C)) (hv'_not : v' ∉ V(C))
    (hinter : IsGraphPath G (subgraphInter G P C))
    (hR₁_meet : (V(R₁) ∩ V(C)).Nonempty) :
    Disjoint V(P_sub) V(C) := by
  by_contra hnd
  obtain ⟨w₂, hw₂P_sub, hw₂C⟩ := not_disjoint_iff.mp hnd
  obtain ⟨w₁, hw₁R₁, hw₁C⟩ := hR₁_meet
  obtain ⟨S₁, hS₁_le, _, hS₁⟩ := hR₁.exists_subpath hw₁R₁ hR₁.right_mem
  have hv₁_mem_P_sub : v₁ ∈ V(P_sub) := by
    rcases hv₁ with rfl | rfl
    · exact hP_sub.left_mem
    · exact hP_sub.right_mem
  have hP_sub_v₁ : ∃ v₂ : α, IsGraphPathWithEnds G P_sub v₁ v₂ := by
    rcases hv₁ with rfl | rfl
    · exact ⟨v', hP_sub⟩
    · exact ⟨v, hP_sub.symm⟩
  obtain ⟨v₂, hP_sub'⟩ := hP_sub_v₁
  obtain ⟨S₂, hS₂_le, _, hS₂⟩ := hP_sub'.exists_subpath hv₁_mem_P_sub hw₂P_sub
  have hS_V_inter : V(S₁) ∩ V(S₂) = {v₁} := by
    apply subset_antisymm
    · intro u ⟨hu₁, hu₂⟩
      have hu : u ∈ V(R₁) ∩ V(P_sub) := ⟨hS₁_le.vertexSet_mono hu₁, hS₂_le.vertexSet_mono hu₂⟩
      rwa [hR₁_inter] at hu
    · rintro u rfl
      exact ⟨hS₁.right_mem, hS₂.left_mem⟩
  have hS : IsGraphPathWithEnds G (subgraphUnion G S₁ S₂) w₁ w₂ :=
    hS₁.subgraphUnion hS₂ hS_V_inter
  have hS_le : subgraphUnion G S₁ S₂ ≤ P :=
    (subgraphUnion_le_iff hS₁.le hS₂.le hP.le).mpr ⟨hS₁_le.trans hR₁_le, hS₂_le.trans hP_sub_le⟩
  have hw₁_inter : w₁ ∈ V(subgraphInter G P C) := by
    rw [vertexSet_subgraphInter]
    exact ⟨hR₁_le.vertexSet_mono hw₁R₁, hw₁C⟩
  have hw₂_inter : w₂ ∈ V(subgraphInter G P C) := by
    rw [vertexSet_subgraphInter]
    exact ⟨hP_sub_le.vertexSet_mono hw₂P_sub, hw₂C⟩
  rcases hinter with ⟨p₀, q₀, hp₀q₀⟩
  obtain ⟨S', hS'_le, _, hS'⟩ := hp₀q₀.exists_subpath hw₁_inter hw₂_inter
  have hS'_le_P : S' ≤ P := hS'_le.trans (subgraphInter_le_left hP.le hCG)
  have hS_eq : subgraphUnion G S₁ S₂ = S' :=
    eq_of_isGraphPathWithEnds_le hP hS hS_le hS' hS'_le_P
  have hv₁_in_S' : v₁ ∈ V(S') := by
    rw [← hS_eq, vertexSet_subgraphUnion]
    exact Or.inl hS₁.right_mem
  have hv₁_in_inter : v₁ ∈ V(subgraphInter G P C) := hS'_le.vertexSet_mono hv₁_in_S'
  rw [vertexSet_subgraphInter] at hv₁_in_inter
  rcases hv₁ with rfl | rfl
  · exact hv_not hv₁_in_inter.2
  · exact hv'_not hv₁_in_inter.2

end PaperLib.GraphMinor.GM09
end
