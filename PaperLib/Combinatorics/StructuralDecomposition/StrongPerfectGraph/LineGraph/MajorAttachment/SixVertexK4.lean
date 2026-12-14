/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A six-vertex subdivision of `K₄`

This file shows that, when the junction of the major attachment argument is the branch end `b₃`, `J`
is `K₄` and `H` has exactly six vertices. Its four branch-vertices form a four-cycle and the other
two edges of `K₄` are each subdivided once.

## Main results

* `six_vertex_k4`: the fourth outcome when the branch ends form a four-cycle

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A vertex outside the branch vertices has no third neighbour. -/
private theorem neighbor_of_not_branch {W : Type*} [Finite W] {H : SimpleGraph W}
    {x a b w : W} (hx : x ∉ branchVertices H) (hab : a ≠ b)
    (ha : H.Adj x a) (hb : H.Adj x b) (hw : H.Adj x w) : w = a ∨ w = b := by
  by_contra hn
  push Not at hn
  apply hx
  rw [mem_branchVertices_iff]
  have hs : ({a, b, w} : Set W) ⊆ H.neighborSet x := by
    intro y hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have hc : ({a, b, w} : Set W).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨a, b, w, hab, hn.1.symm, hn.2.symm, rfl⟩
  have hle := Set.ncard_le_ncard hs (Set.toFinite _)
  omega

/-- If the six distinct vertices `b, b₁, b₂, b₃, u, z` contain all old vertices of a subdivision and
their neighbourhoods stay inside the set, then `H` has exactly six vertices. -/
private theorem card_six_of_closed_six_vertices {m n : ℕ} {J : SimpleGraph (Fin m)}
    {H : SimpleGraph (Fin n)} {ι : Fin m → Fin n} {T : Fin m → Fin m → List (Fin n)}
    (htrack : ∀ u v : Fin m, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hcover : ∀ w : Fin n, (∃ u : Fin m, w = ι u) ∨
      ∃ u v : Fin m, J.Adj u v ∧ w ∈ trackInterior (T u v))
    {b b₁ b₂ b₃ u z : Fin n} (hnd : [b, b₁, b₂, b₃, u, z].Nodup)
    (h01 : H.Adj b b₁) (h02 : H.Adj b b₂) (h13 : H.Adj b₁ b₃) (h23 : H.Adj b₂ b₃)
    (h1u : H.Adj b₁ u) (h2u : H.Adj b₂ u) (h0z : H.Adj b z) (h3z : H.Adj b₃ z)
    (hd0 : (H.neighborSet b).ncard = 3) (hd1 : (H.neighborSet b₁).ncard = 3)
    (hd2 : (H.neighborSet b₂).ncard = 3) (hd3 : (H.neighborSet b₃).ncard = 3)
    (huV : u ∉ branchVertices H) (hzV : z ∉ branchVertices H)
    (hold : ∀ j, ι j ∈ ({x | x ∈ [b, b₁, b₂, b₃, u, z]} : Set (Fin n))) :
    Fintype.card (Fin n) = 6 := by
  classical
  have hne := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.nodup_nil, and_true] at hne
  let S : Set (Fin n) := {x | x ∈ [b, b₁, b₂, b₃, u, z]}
  have hclosed : ∀ a ∈ S, ∀ c, H.Adj a c → c ∈ S := by
    intro a ha c hac
    have ha' : a = b ∨ a = b₁ ∨ a = b₂ ∨ a = b₃ ∨ a = u ∨ a = z := by simpa [S] using ha
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases neighbor_of_degree_three hd0 (by omega) (by omega) (by omega) h01 h02 h0z hac with
        rfl | rfl | rfl <;> simp [S]
    · rcases neighbor_of_degree_three hd1 (by omega) (by omega) (by omega) h01.symm h13 h1u hac with
        rfl | rfl | rfl <;> simp [S]
    · rcases neighbor_of_degree_three hd2 (by omega) (by omega) (by omega) h02.symm h23 h2u hac with
        rfl | rfl | rfl <;> simp [S]
    · rcases neighbor_of_degree_three hd3 (by omega) (by omega) (by omega)
        h13.symm h23.symm h3z hac with rfl | rfl | rfl <;> simp [S]
    · rcases neighbor_of_not_branch huV (by omega) h1u.symm h2u.symm hac with
        rfl | rfl <;> simp [S]
    · rcases neighbor_of_not_branch hzV (by omega) h0z.symm h3z.symm hac with
        rfl | rfl <;> simp [S]
  have hwhole : ∀ x, x ∈ S := fun x => by
    rcases hcover x with ⟨j, rfl⟩ | ⟨p, q, hpq, hx⟩
    · exact hold j
    · have ht := htrack p q hpq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_track_of_mem_trackInterior hx)
      have hiS : ∀ i (hi : i < (T p q).length), (T p q)[i]'hi ∈ S := fun i => by
        induction i with
        | zero => intro hi; rw [track_head ht hi]; exact hold p
        | succ i ih => intro hi; exact hclosed _ (ih (by omega)) _ (ht.adj i hi)
      exact hiS i hi
  have heq : Finset.univ = [b, b₁, b₂, b₃, u, z].toFinset := by
    ext x; simp only [Finset.mem_univ, List.mem_toFinset, true_iff]; exact hwhole x
  have hc := congrArg Finset.card heq
  rw [Finset.card_univ, List.toFinset_card_of_nodup hnd] at hc
  exact hc

/-- The fourth outcome of the major attachment theorem when `v = b₃`, so that `B₃` has length 2
and both its edges belong to `X`. The four branch vertices form a four-cycle, and its two missing
edges are each subdivided once. -/
theorem six_vertex_k4
    {m n : ℕ} (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (H : SimpleGraph (Fin n)) (hsub : IsSubdivision J H)
    {b b₁ b₂ b₃ u z : Fin n}
    (hnd : [b, b₁, b₂, b₃, u, z].Nodup)
    (hB : IsBranch H [b, z, b₃])
    (h01 : H.Adj b b₁) (h02 : H.Adj b b₂)
    (h13 : H.Adj b₁ b₃) (h23 : H.Adj b₂ b₃)
    (h1u : H.Adj b₁ u) (h2u : H.Adj b₂ u)
    (h0z : H.Adj b z) (h3z : H.Adj b₃ z)
    (hd0 : (H.neighborSet b).ncard = 3)
    (hd1 : (H.neighborSet b₁).ncard = 3)
    (hd2 : (H.neighborSet b₂).ncard = 3)
    (hd3 : (H.neighborSet b₃).ncard = 3) :
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ Fintype.card (Fin n) = 6 := by
  classical
  have hne := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or,
    List.nodup_nil, and_true] at hne
  have hbV : b ∈ branchVertices H := by rw [mem_branchVertices_iff]; omega
  have hb₁V : b₁ ∈ branchVertices H := by rw [mem_branchVertices_iff]; omega
  have hb₂V : b₂ ∈ branchVertices H := by rw [mem_branchVertices_iff]; omega
  have hb₃V : b₃ ∈ branchVertices H := by rw [mem_branchVertices_iff]; omega
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hJdeg := three_le_degree_of_three_connected J hJ
  have hbrange := branchVertices_subset_range htrack hrev hdisj hcover hedges
  have hrange := range_subset_branchVertices hι htrack hlen hdisj hnew hJdeg
  obtain ⟨j₀, hj₀⟩ := hbrange hbV
  obtain ⟨j₁, hj₁⟩ := hbrange hb₁V
  obtain ⟨j₂, hj₂⟩ := hbrange hb₂V
  obtain ⟨j₃, hj₃⟩ := hbrange hb₃V
  have hfrom : IsTrackFrom H [b, z, b₃] b b₃ := ⟨hB.1, rfl, rfl⟩
  have hJ03 := original_adj_of_branch_ends hι htrack hlen hrev hdisj hnew hcover hedges
    hJdeg hB hfrom (by simp [trackLength]) hj₀.symm hj₃.symm
  have lift_adj {p q : Fin m} (h : H.Adj (ι p) (ι q)) : J.Adj p q :=
    original_adj_of_subdivision_adj hι htrack hnew hedges h
  have hJ01 : J.Adj j₀ j₁ := lift_adj (by simpa [hj₀, hj₁] using h01)
  have hJ02 : J.Adj j₀ j₂ := lift_adj (by simpa [hj₀, hj₂] using h02)
  have hJ13 : J.Adj j₁ j₃ := lift_adj (by simpa [hj₁, hj₃] using h13)
  have hJ23 : J.Adj j₂ j₃ := lift_adj (by simpa [hj₂, hj₃] using h23)
  have hj12 : j₁ ≠ j₂ := by
    intro h
    have hh := congrArg ι h
    simp only [hj₁, hj₂] at hh
    tauto
  have deg {j : Fin m} (h : (H.neighborSet (ι j)).ncard = 3) :
      (J.neighborSet j).ncard = 3 := by
    have := original_degree_le_subdivision_degree hι htrack hlen hdisj hnew j
    have := hJdeg j
    omega
  have hall := four_vertices_of_two_degree_three hJ hJ03 hJ01 hJ02
    hJ13.symm hJ23.symm hj12 (deg (by simpa [hj₀] using hd0))
      (deg (by simpa [hj₃] using hd3))
  have hJ12 : J.Adj j₁ j₂ := by
    by_contra hn
    have hs : J.neighborSet j₁ ⊆ ({j₀, j₃} : Set (Fin m)) := by
      intro x hx
      rcases hall x with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact False.elim (J.irrefl hx)
      · exact False.elim (hn hx)
    have hc := Set.ncard_le_ncard hs (Set.toFinite _)
    rw [Set.ncard_pair hJ03.ne] at hc
    have := hJdeg j₁
    omega
  have hiso := iso_top_of_four_vertices hJ03.ne hJ01.ne hJ02.ne hJ13.ne.symm
    hJ23.ne.symm hj12 hall hJ03 hJ01 hJ02 hJ13.symm hJ23.symm hJ12
  have hBV : ∀ x ∈ branchVertices H, x = b ∨ x = b₃ ∨ x = b₁ ∨ x = b₂ := by
    intro x hx
    obtain ⟨j, rfl⟩ := hbrange hx
    rcases hall j with rfl | rfl | rfl | rfl
    · exact Or.inl hj₀
    · exact Or.inr (Or.inl hj₃)
    · exact Or.inr (Or.inr (Or.inl hj₁))
    · exact Or.inr (Or.inr (Or.inr hj₂))
  have huV : u ∉ branchVertices H := by
    intro hu
    have := hBV u hu
    omega
  have hzV : z ∉ branchVertices H := hB.2.1 z (by simp [trackInterior])
  have hold : ∀ j, ι j ∈ ({x | x ∈ [b, b₁, b₂, b₃, u, z]} : Set (Fin n)) := fun j => by
    have := hBV (ι j) (hrange ⟨j, rfl⟩)
    simpa using (show ι j = b ∨ ι j = b₁ ∨ ι j = b₂ ∨ ι j = b₃ ∨ ι j = u ∨ ι j = z by tauto)
  exact ⟨hiso, card_six_of_closed_six_vertices htrack hcover hnd h01 h02 h13 h23 h1u h2u h0z h3z
    hd0 hd1 hd2 hd3 huV hzV hold⟩

end PaperLib.PerfectGraph
