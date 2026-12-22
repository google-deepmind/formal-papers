/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.NestUncrossingPart2
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.PlanarNests
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscGrow

/-!
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.NestUncrossing`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.NestUncrossingPart2`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
open PlanarNests (exists_first_hit_split not_isLink_self_of_mem_edges_of_isSimple)
universe u v
variable {α : Type u} {β : Type v}
open Topology Metric

private theorem theorem_10_1_step {N : Neighborhood α β} (P_pres : Presentation N) {s : ℕ}
    {X : Set α} (hX_sub : X ⊆ N.Ω.bar)
    (C : Fin s → Graph α β) (P : Fin X.ncard → Graph α β)
    (hC_nest : N.IsNest P_pres C)
    (hP_valid : (∀ i, IsFromToPath N.G (P i) X N.Ω₀.bar) ∧
      Pairwise (fun i₁ i₂ => Disjoint V(P i₁) V(P i₂)))
    (j : Fin s) (i : Fin X.ncard)
    (hafter : ∀ (j' : Fin s), j < j' → ∀ i' : Fin X.ncard,
      IsGraphPath N.G (subgraphInter N.G (P i') (C j')))
    (hnot_path : ¬ IsGraphPath N.G (subgraphInter N.G (P i) (C j))) :
    ∃ (C' : Fin s → Graph α β) (P' : Fin X.ncard → Graph α β),
      N.IsNest P_pres C' ∧
      ((∀ i, IsFromToPath N.G (P' i) X N.Ω₀.bar) ∧
        Pairwise (fun i₁ i₂ => Disjoint V(P' i₁) V(P' i₂))) ∧
      totalUnionEdges C' P' < totalUnionEdges C P := by
  obtain ⟨hC_circ, hC_disj, D, hD_disc, hD_bounds, hD_mono⟩ := hC_nest
  obtain ⟨hP_path, hP_disj⟩ := hP_valid
  by_cases h_outer : ∃ (i' : Fin X.ncard) (v v' : α) (P_sub : Graph α β)
      (hP_sub : IsGraphPathWithEnds N.G P_sub v v'),
      P_sub ≤ P i' ∧ v ≠ v' ∧ V(P_sub) ∩ V(C j) = {v, v'} ∧ Disjoint E(P_sub) E(C j) ∧
      graphDrawingSubgraphU P_pres.Γ P_sub ∩ D j =
        {(P_pres.Γ.iso.vertexEquiv ⟨v, hP_sub.le.vertexSet_mono hP_sub.left_mem⟩).val,
         (P_pres.Γ.iso.vertexEquiv ⟨v', hP_sub.le.vertexSet_mono hP_sub.right_mem⟩).val}
  · obtain ⟨i', v, v', P_sub, hP_sub, hP_sub_le, hvv', hVC, hEC, houter⟩ := h_outer
    obtain ⟨C', hC'_nest, hlt⟩ :=
      move2_outer_detour P_pres hX_sub hC_circ hC_disj hD_disc hD_bounds hD_mono hP_path hP_disj
        hafter hP_sub_le hP_sub hvv' hVC hEC houter
    exact ⟨C', P, hC'_nest, ⟨hP_path, hP_disj⟩, hlt⟩
  · have hdetour_in : ∀ {k : Fin X.ncard} {u u' : α} {P_sub : Graph α β},
        P_sub ≤ P k → IsGraphPathWithEnds N.G P_sub u u' → u ≠ u' →
        V(P_sub) ∩ V(C j) = {u, u'} → Disjoint E(P_sub) E(C j) →
        graphDrawingSubgraphU P_pres.Γ P_sub ⊆ D j := by
      intro k u u' P_sub hP_sub_le hP_sub huu' hVC hEC
      obtain ⟨_, _, _, h_or⟩ :=
        detour_dichotomy P_pres.Γ (hC_circ j).1 (hD_disc j).1 (hD_disc j).2 hP_sub huu' hVC hEC
      rcases h_or with houter | hinner
      · exact (h_outer ⟨k, u, u', P_sub, hP_sub, hP_sub_le, huu', hVC, hEC, houter⟩).elim
      · exact hinner
    obtain ⟨x_i, y_i, hPi_ft, hx_i_eq, hy_i_eq⟩ := hP_path i
    have hx_i : x_i ∈ X := by
      have : x_i ∈ V(P i) ∩ X := by rw [hx_i_eq]; exact mem_singleton x_i
      exact this.2
    have hy_i : y_i ∈ N.Ω₀.bar := by
      have : y_i ∈ V(P i) ∩ N.Ω₀.bar := by rw [hy_i_eq]; exact mem_singleton y_i
      exact this.2
    obtain ⟨hΔ₀_disc, hpy_i_Δ₀⟩ := isClosedDisc_Δ₀_and_mem_of_mem_bar₀ P_pres hy_i
    have hpy_i_Dj :
        (P_pres.Γ.iso.vertexEquiv ⟨y_i, hPi_ft.le.vertexSet_mono hPi_ft.right_mem⟩).val ∈ D j :=
      (hD_bounds j).1 hpy_i_Δ₀
    have hne_inter : (V(C j) ∩ V(P i)).Nonempty := by
      rw [inter_comm]
      exact nonempty_inter_of_path_from_bar_to_disc P_pres (hC_circ j).1 (hD_disc j).1
        (hD_bounds j).2 (hD_disc j).2 hPi_ft (hX_sub hx_i) hpy_i_Dj
    rcases isGraphPath_inter_or_exists_detour (hC_circ j).1 hPi_ft hne_inter with
      hpath | ⟨v, ⟨hvC, _⟩, v', ⟨hv'C, _⟩, hvv', P_sub, hP_sub_le, hP_sub, hVC, hEC,
        e₁, he₁_sub, w₁, hl₁⟩
    · exfalso
      rw [subgraphInter_comm (hC_circ j).1 hPi_ft.le] at hpath
      exact hnot_path hpath
    · obtain ⟨hline_P, hst_ne, hbd_inter, _⟩ :=
        detour_dichotomy P_pres.Γ (hC_circ j).1 (hD_disc j).1 (hD_disc j).2 hP_sub hvv' hVC hEC
      have hP_sub_Dj : graphDrawingSubgraphU P_pres.Γ P_sub ⊆ D j :=
        hdetour_in hP_sub_le hP_sub hvv' hVC hEC
      obtain ⟨Q₁, Q₂, hQ₁C, hQ₂C, hQ₁, hQ₂, _, _, _, hline₁, hline₂, hQ_inter_U, hQ_union_U⟩ :=
        circuit_two_arcs_drawing P_pres.Γ (hC_circ j) (hD_disc j).1 (hD_disc j).2 hvC hv'C hvv'
      have hΔ₀_disj_L : Disjoint (discInt P_pres.Δ₀) (graphDrawingSubgraphU P_pres.Γ P_sub) := by
        rw [← interior_eq_discInt_plane hΔ₀_disc, disjoint_left]
        intro x hx_int hxP
        exact ((P_pres.U_subset (graphDrawingSubgraphU_subset_U P_pres.Γ P_sub hxP)).2 hx_int).elim
      rcases inner_chord_separates_from_core (hD_disc j).1 hΔ₀_disc (hD_bounds j).1
          hline₁ hline₂ hline_P hst_ne hQ_inter_U hQ_union_U hP_sub_Dj hbd_inter hΔ₀_disj_L with
        hno₁ | hno₂
      · obtain ⟨P', hP'_valid, hlt⟩ :=
          move3_reroute_with_arc P_pres hC_circ hC_disj hD_disc hD_bounds hP_path hP_disj
            hdetour_in hvC hP_sub_le hP_sub hEC he₁_sub hl₁ hQ₁C hQ₁ hno₁
        exact ⟨C, P', ⟨hC_circ, hC_disj, D, hD_disc, hD_bounds, hD_mono⟩, hP'_valid, hlt⟩
      · obtain ⟨P', hP'_valid, hlt⟩ :=
          move3_reroute_with_arc P_pres hC_circ hC_disj hD_disc hD_bounds hP_path hP_disj
            hdetour_in hvC hP_sub_le hP_sub hEC he₁_sub hl₁ hQ₂C hQ₂ hno₂
        exact ⟨C, P', ⟨hC_circ, hC_disj, D, hD_disc, hD_bounds, hD_mono⟩, hP'_valid, hlt⟩

/-! ## 6. Master Uncrossing Theorem (GM03 (4.1) / GM09 (10.1) / GM14 (9.5)) -/

/-- **Master Uncrossing Theorem (Proof of Graph Minors III, Theorem (4.1), pages 60–61)**:
Given any notion `IsValidNest C` of an `s`-nest of circuits in `G` and `IsValidPaths C P` of `r`
vertex-disjoint paths in `G` such that:
- there exists at least one valid pair `(C₀, P₀)`, and
- whenever `(C, P)` is a valid pair for which `subgraphInter G (P i) (C j)` is not a path in `G` for
  some `i, j`, selecting the smallest index `j` where `subgraphInter G (P i) (C j)` fails to be a
  path for some `i` allows either Move 1 (boundary shortening), Move 2 (outer detour replacement of
  `C_j`), or Move 3 (inner detour rerouting of `P_i` using Property `(2)`), producing a valid pair
  `(C', P')` with strictly fewer edges in the union `totalUnionEdges C' P' < totalUnionEdges C P`,
there exists a valid pair `(C, P)` such that `subgraphInter G (P i) (C j)` is a path in `G` for all
`i : Fin r` and `j : Fin s`. -/
theorem nest_uncrossing {s r : ℕ} (G : Graph α β)
    (IsValidNest : (Fin s → Graph α β) → Prop)
    (IsValidPaths : (Fin s → Graph α β) → (Fin r → Graph α β) → Prop)
    (hex : ∃ C₀ P₀, IsValidNest C₀ ∧ IsValidPaths C₀ P₀)
    (hstep : ∀ C P, IsValidNest C → IsValidPaths C P →
      (∀ (j : Fin s) (i : Fin r),
        (∀ (j' : Fin s), j' < j → ∀ i' : Fin r, IsGraphPath G (subgraphInter G (P i') (C j'))) →
        ¬ IsGraphPath G (subgraphInter G (P i) (C j)) →
        ∃ C' P', IsValidNest C' ∧ IsValidPaths C' P' ∧
          totalUnionEdges C' P' < totalUnionEdges C P)) :
    ∃ C P, IsValidNest C ∧ IsValidPaths C P ∧
      ∀ (i : Fin r) (j : Fin s), IsGraphPath G (subgraphInter G (P i) (C j)) := by
  classical
  obtain ⟨C, P, ⟨hC, hP⟩, hmin⟩ :=
    exists_min_totalUnionEdges (fun C P => IsValidNest C ∧ IsValidPaths C P) hex
  refine ⟨C, P, hC, hP, ?_⟩
  by_contra hnot_all
  push Not at hnot_all
  have hex_j : ∃ n : ℕ, ∃ (hn : n < s) (i : Fin r),
      ¬ IsGraphPath G (subgraphInter G (P i) (C ⟨n, hn⟩)) := by
    obtain ⟨i, j, hij⟩ := hnot_all
    exact ⟨j.val, j.isLt, i, hij⟩
  let n₀ := Nat.find hex_j
  obtain ⟨hn₀, i₀, hi₀⟩ := Nat.find_spec hex_j
  let j₀ : Fin s := ⟨n₀, hn₀⟩
  have hprev : ∀ (j' : Fin s), j' < j₀ → ∀ i' : Fin r,
      IsGraphPath G (subgraphInter G (P i') (C j')) := by
    intro j' hj' i'
    by_contra hnot'
    exact Nat.find_min hex_j hj' ⟨j'.isLt, i', hnot'⟩
  obtain ⟨C', P', hC', hP', hlt⟩ := hstep C P hC hP j₀ i₀ hprev hi₀
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (hmin C' P' ⟨hC', hP'⟩))

/-- Dual-index version of `nest_uncrossing` selecting the **largest** circuit index `j : Fin s`
where `subgraphInter G (P i) (C j)` fails to be a path (used when `C (s - 1)` is the outermost
circuit and `C 0` is the innermost circuit, as in `Neighborhood.IsNest`). -/
theorem nest_uncrossing_of_gt {s r : ℕ} (G : Graph α β)
    (IsValidNest : (Fin s → Graph α β) → Prop)
    (IsValidPaths : (Fin s → Graph α β) → (Fin r → Graph α β) → Prop)
    (hex : ∃ C₀ P₀, IsValidNest C₀ ∧ IsValidPaths C₀ P₀)
    (hstep : ∀ C P, IsValidNest C → IsValidPaths C P →
      (∀ (j : Fin s) (i : Fin r),
        (∀ (j' : Fin s), j < j' → ∀ i' : Fin r, IsGraphPath G (subgraphInter G (P i') (C j'))) →
        ¬ IsGraphPath G (subgraphInter G (P i) (C j)) →
        ∃ C' P', IsValidNest C' ∧ IsValidPaths C' P' ∧
          totalUnionEdges C' P' < totalUnionEdges C P)) :
    ∃ C P, IsValidNest C ∧ IsValidPaths C P ∧
      ∀ (i : Fin r) (j : Fin s), IsGraphPath G (subgraphInter G (P i) (C j)) := by
  classical
  obtain ⟨C, P, ⟨hC, hP⟩, hmin⟩ :=
    exists_min_totalUnionEdges (fun C P => IsValidNest C ∧ IsValidPaths C P) hex
  refine ⟨C, P, hC, hP, ?_⟩
  by_contra hnot_all
  push Not at hnot_all
  have hex_k : ∃ k : ℕ, ∃ (hk : k < s) (i : Fin r),
      ¬ IsGraphPath G (subgraphInter G (P i) (C ⟨s - 1 - k, by omega⟩)) := by
    obtain ⟨i, j, hij⟩ := hnot_all
    refine ⟨s - 1 - j.val, by omega, i, ?_⟩
    have hj_eq : (⟨s - 1 - (s - 1 - j.val), by omega⟩ : Fin s) = j :=
      Fin.ext (by dsimp; omega)
    rwa [hj_eq]
  let k₀ := Nat.find hex_k
  obtain ⟨hk₀, i₀, hi₀⟩ := Nat.find_spec hex_k
  let j₀ : Fin s := ⟨s - 1 - k₀, by omega⟩
  have hafter : ∀ (j' : Fin s), j₀ < j' → ∀ i' : Fin r,
      IsGraphPath G (subgraphInter G (P i') (C j')) := by
    intro j' hj' i'
    by_contra hnot'
    have hj'_lt : s - 1 - j'.val < k₀ := by
      change s - 1 - k₀ < j'.val at hj'
      omega
    have hj'_eq : (⟨s - 1 - (s - 1 - j'.val), by omega⟩ : Fin s) = j' :=
      Fin.ext (by dsimp; omega)
    exact Nat.find_min hex_k hj'_lt ⟨by omega, i', hj'_eq.symm ▸ hnot'⟩
  obtain ⟨C', P', hC', hP', hlt⟩ := hstep C P hC hP j₀ i₀ hafter hi₀
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (hmin C' P' ⟨hC', hP'⟩))

/-- **Graph Minors IX, (10.1)** (page 64):
"Let $(G, \Omega, \Omega_0)$ be a rural neighborhood and let $(\Sigma, \Gamma, \Delta, \Delta_0)$ be
a presentation with an $s$-nest. Let $X \subseteq \bar{\Omega}$ be weakly-linked, with $|X| = r$.
Then we may choose an $s$-nest $(C_1, \dots, C_s)$ and disjoint paths $P_1, \dots, P_r$ of $G$ each
with one end in $X$ and the other in $\bar{\Omega}_0$, such that for $1 \le i \le r$ and
$1 \le j \le s$, $P_i \cap C_j$ is a path." -/
theorem theorem_10_1_proof {N : Neighborhood α β} (P_pres : Presentation N) {s : ℕ}
    (h_nest : ∃ C₀ : Fin s → Graph α β, N.IsNest P_pres C₀)
    {X : Set α} (hX : N.IsWeaklyLinked X) :
    ∃ (C : Fin s → Graph α β) (P : Fin X.ncard → Graph α β),
      N.IsNest P_pres C ∧
      (∀ i, IsFromToPath N.G (P i) X N.Ω₀.bar) ∧
      Pairwise (fun i₁ i₂ => Disjoint V(P i₁) V(P i₂)) ∧
      ∀ (i : Fin X.ncard) (j : Fin s), IsGraphPath N.G (subgraphInter N.G (P i) (C j)) := by
  obtain ⟨C₀, hC₀⟩ := h_nest
  obtain ⟨hX_sub, P₀, hP₀_path, hP₀_disj⟩ := hX
  obtain ⟨C, P, hC, ⟨hP_path, hP_disj⟩, hinter⟩ :=
    nest_uncrossing_of_gt N.G (N.IsNest P_pres)
      (fun _ P => (∀ i, IsFromToPath N.G (P i) X N.Ω₀.bar) ∧
        Pairwise (fun i₁ i₂ => Disjoint V(P i₁) V(P i₂)))
      ⟨C₀, P₀, hC₀, hP₀_path, hP₀_disj⟩
      (theorem_10_1_step P_pres hX_sub)
  exact ⟨C, P, hC, hP_path, hP_disj, hinter⟩

export Neighborhood (IsNest HasBreadthGe IsWeaklyLinked IsLinked)

end PaperLib.GraphMinor.GM09
