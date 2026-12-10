/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.CompleteExtraEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.TrackRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Triads and the choice of three branches

This file sets up the local configuration used by the major attachment theorem. It defines triads,
the branch-vertex `b` with three incident edges and the three branches through them, and the choice
of a complete edge at each far end. It also proves that these choices exist.

## Main definitions

* `Triad`: a branch-vertex meeting at most one `Y`-complete edge
* `BranchChoice`: the choice of a branch-vertex, three edges at it and the three branches through
  them
* `ChosenOutside`: an edge of `X` at a branch end, chosen off the branch when possible
* `BranchEndEdgeChoice`: the choice of one such edge at each of the three branch ends

## Main results

* `exists_branchChoice`: the branch configuration exists
* `triad_facts`: a triad has degree three and meets one edge of each kind
* `exists_branchEndEdgeChoice`: the edges at the branch ends exist

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A branch-vertex `v` of `H` is a triad if at most one edge of `H` at `v` has a `Y`-complete image
in `G`. -/
@[expose] def Triad {V : Type*} (G : SimpleGraph V) {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V) (v : Fin n) : Prop :=
  v ∈ branchVertices H ∧ (incidentEdges H v ∩ completeEdges G H K φ Y).Subsingleton

/-- The configuration at a branch-vertex `b`: three distinct edges `e₁, e₂, e₃` at `b`, where `e₁`
is complete to `Y \ {y₁}` but not to `y₁` and `e₂` is complete to `Y \ {y₂}` but not to `y₂`,
together with the branch `Bᵢ` of `H` through `eᵢ` and its other end `bᵢ`. -/
@[expose]
def BranchChoice {V : Type*} (G : SimpleGraph V) {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V) (y₁ y₂ : V)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n) : Prop :=
  -- `b` is a branch-vertex of `H` with at least two edges not in `X`.
  b ∈ branchVertices H ∧
  (∃ g₁ ∈ incidentEdges H b, ∃ g₂ ∈ incidentEdges H b, g₁ ≠ g₂ ∧
    g₁ ∉ completeEdges G H K φ Y ∧ g₂ ∉ completeEdges G H K φ Y) ∧
  -- For `i = 1, 2`, the edge `eᵢ ∈ Xᵢ` is at `b`.
  e₁ ∈ incidentEdges H b ∧ e₁ ∈ extraEdges G H K φ Y y₁ ∧
  e₂ ∈ incidentEdges H b ∧ e₂ ∈ extraEdges G H K φ Y y₂ ∧
  -- `e₃` is a third edge at `b`.
  e₃ ∈ incidentEdges H b ∧ e₃ ≠ e₁ ∧ e₃ ≠ e₂ ∧
  -- `Bᵢ` is the branch of `H` containing `eᵢ`, and `bᵢ` is its other end.
  IsBranch H B₁ ∧ e₁ ∈ trackEdges B₁ ∧ IsTrackFrom H B₁ b b₁ ∧
  IsBranch H B₂ ∧ e₂ ∈ trackEdges B₂ ∧ IsTrackFrom H B₂ b b₂ ∧
  IsBranch H B₃ ∧ e₃ ∈ trackEdges B₃ ∧ IsTrackFrom H B₃ b b₃

/-- The edge `f` is a `Y`-complete edge at the end `v` of the branch `B`, and it lies outside `B`
whenever some `Y`-complete edge at `v` does. -/
@[expose]
def ChosenOutside {V : Type*} (G : SimpleGraph V) {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V)
    (B : List (Fin n)) (v : Fin n) (f : Sym2 (Fin n)) : Prop :=
  f ∈ completeEdges G H K φ Y ∧ f ∈ incidentEdges H v ∧
    ((∃ g ∈ completeEdges G H K φ Y, g ∈ incidentEdges H v ∧ g ∉ trackEdges B) →
      f ∉ trackEdges B)

/-- For each of the three branches `Bᵢ`, a `Y`-complete edge `fᵢ` at its far end `bᵢ`, chosen
outside `Bᵢ` when possible. -/
@[expose]
def BranchEndEdgeChoice {V : Type*} (G : SimpleGraph V) {n : ℕ} (H : SimpleGraph (Fin n)) (K :
    Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V)
    (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n) (f₁ f₂ f₃ : Sym2 (Fin n)) : Prop :=
  ChosenOutside G H K φ Y B₁ b₁ f₁ ∧
  ChosenOutside G H K φ Y B₂ b₂ f₂ ∧
  ChosenOutside G H K φ Y B₃ b₃ f₃

/-- Every edge incident to a branch-vertex `b` of a subdivision of a 3-connected graph lies on a
branch of `H` starting at `b`. -/
private theorem exists_branch_of_incident_edge {m n : ℕ} {J : SimpleGraph (Fin m)}
    (hJ : IsKConnected J 3) {H : SimpleGraph (Fin n)} (hsub : IsSubdivision J H)
    {b : Fin n} (hb : b ∈ branchVertices H) {e : Sym2 (Fin n)} (he : e ∈ incidentEdges H b) :
    ∃ (B : List (Fin n)) (b' : Fin n),
      IsBranch H B ∧ e ∈ trackEdges B ∧ IsTrackFrom H B b b' := by
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdegJ := three_le_degree_of_three_connected J hJ
  have hbv₁ := range_subset_branchVertices hι htrack hlen hdisj hnew hdegJ
  have hbv₂ := branchVertices_subset_range htrack hrev hdisj hcover hedges
  have hTint : ∀ u v : Fin m, J.Adj u v → ∀ w ∈ trackInterior (T u v),
      w ∉ branchVertices H := fun u v huv w hw hbw => hnew u v huv w hw (hbv₂ hbw)
  have hTbranch : ∀ u v : Fin m, J.Adj u v → IsBranch H (T u v) := fun u v huv =>
    isBranch_of_ends_branch (htrack u v huv) (fun h => huv.ne (hι h)) (hTint u v huv)
      (hbv₁ ⟨u, rfl⟩) (hbv₁ ⟨v, rfl⟩)
  have heE : e ∈ H.edgeSet := he.1
  rw [hedges] at heE
  simp only [Set.mem_iUnion] at heE
  obtain ⟨u, v, huv, heT⟩ := heE
  have hbT : b ∈ T u v := endpoints_mem_of_mem_trackEdges heT he.2
  have hbnotint : b ∉ trackInterior (T u v) := fun hbint => hTint u v huv b hbint hb
  rcases mem_ends_of_mem (htrack u v huv).head?_eq (htrack u v huv).getLast?_eq hbT hbnotint
    with hbU | hbV
  · exact ⟨T u v, ι v, hTbranch u v huv, heT, hbU ▸ htrack u v huv⟩
  · refine ⟨T v u, ι u, hTbranch v u huv.symm, ?_, hbV ▸ htrack v u huv.symm⟩
    rw [hrev u v huv, trackEdges_reverse]
    exact heT

/-- If the `Y`-complete edges do not saturate `L(H)`, but those of every smaller anticonnected
subset of `Y` do, then a configuration as in `BranchChoice` exists. -/
theorem exists_branchChoice
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hnotsat : ¬ SaturatesLineGraph H (completeEdges G H K φ Y))
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂) :
    ∃ (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n),
      BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ := by
  have := Fintype.ofFinite V
  classical
  set X := completeEdges G H K φ Y
  set X₁ := extraEdges G H K φ Y y₁
  set X₂ := extraEdges G H K φ Y y₂
  obtain ⟨-, -, -, -, -, hX₁X₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have hex : ∃ b ∈ branchVertices H, (incidentEdges H b \ X).Nontrivial := by
    by_contra hc
    apply hnotsat
    intro b hb
    rw [← Set.not_nontrivial_iff]
    exact fun hnt => hc ⟨b, hb, hnt⟩
  obtain ⟨b, hb, g₁, ⟨hg₁inc, hg₁X⟩, g₂, ⟨hg₂inc, hg₂X⟩, hg₁g₂⟩ := hex
  have hextra : ∀ (S : Set (Sym2 (Fin n))),
      SaturatesLineGraph H (X ∪ S) → ∃ e ∈ incidentEdges H b, e ∈ S := fun S hsat => by
    by_cases hg₁S : g₁ ∈ S
    · exact ⟨g₁, hg₁inc, hg₁S⟩
    · refine ⟨g₂, hg₂inc, by_contra fun hg₂S => hg₁g₂ (hsat b hb
        ⟨hg₁inc, fun h => h.elim hg₁X hg₁S⟩ ⟨hg₂inc, fun h => h.elim hg₂X hg₂S⟩)⟩
  obtain ⟨e₁, he₁inc, he₁X₁⟩ := hextra X₁ hsat₁
  obtain ⟨e₂, he₂inc, he₂X₂⟩ := hextra X₂ hsat₂
  have hinc3 : 3 ≤ (incidentEdges H b).ncard := by
    rw [incidentEdges_ncard]; exact mem_branchVertices_iff.mp hb
  have hnsub : ¬ incidentEdges H b ⊆ ({e₁, e₂} : Set (Sym2 (Fin n))) := fun hsub₁₂ => by
    have hle := Set.ncard_le_ncard hsub₁₂ (Set.toFinite _)
    have hpairs : ({e₁, e₂} : Set (Sym2 (Fin n))).ncard ≤ 2 := by
      simpa using Set.ncard_insert_le e₁ ({e₂} : Set (Sym2 (Fin n)))
    omega
  obtain ⟨e₃, he₃inc, he₃not⟩ := Set.not_subset.mp hnsub
  have he₃e₁ : e₃ ≠ e₁ := fun heq => he₃not (by simp [heq])
  have he₃e₂ : e₃ ≠ e₂ := fun heq => he₃not (by simp [heq])
  obtain ⟨B₁, b₁, hB₁, he₁B₁, hfrom₁⟩ := exists_branch_of_incident_edge hJ hsub.1 hb he₁inc
  obtain ⟨B₂, b₂, hB₂, he₂B₂, hfrom₂⟩ := exists_branch_of_incident_edge hJ hsub.1 hb he₂inc
  obtain ⟨B₃, b₃, hB₃, he₃B₃, hfrom₃⟩ := exists_branch_of_incident_edge hJ hsub.1 hb he₃inc
  exact ⟨b, e₁, e₂, e₃, B₁, B₂, B₃, b₁, b₂, b₃, hb,
    ⟨g₁, hg₁inc, g₂, hg₂inc, hg₁g₂, hg₁X, hg₂X⟩,
    he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc, he₃e₁, he₃e₂,
    hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩

/-- If three pairs each satisfy `Lᵢ ∨ Rᵢ` on at least one side and no two `Lᵢ` hold together, then
some `Rᵢ` holds. -/
private theorem or_right_of_pairwise_not_left {L₁ L₂ L₃ R₁ R₂ R₃ : Prop}
    (h12 : ¬ (L₁ ∧ L₂)) (h13 : ¬ (L₁ ∧ L₃)) (h23 : ¬ (L₂ ∧ L₃))
    (p12 : (L₁ ∨ R₁) ∨ (L₂ ∨ R₂)) (p13 : (L₁ ∨ R₁) ∨ (L₃ ∨ R₃)) (p23 : (L₂ ∨ R₂) ∨ (L₃ ∨ R₃)) :
    R₁ ∨ R₂ ∨ R₃ := by
  by_contra h
  push Not at h
  rcases p12 with (l1 | r1) | (l2 | r2)
  · rcases p23 with (l2 | r2) | (l3 | r3)
    · exact h12 ⟨l1, l2⟩
    · exact h.2.1 r2
    · exact h13 ⟨l1, l3⟩
    · exact h.2.2 r3
  · exact h.1 r1
  · rcases p13 with (l1 | r1) | (l3 | r3)
    · exact h12 ⟨l1, l2⟩
    · exact h.1 r1
    · exact h23 ⟨l2, l3⟩
    · exact h.2.2 r3
  · exact h.2.1 r2

/-- If three slots satisfy pairwise `(Xᵢ ∨ Aᵢ)` and `(Xᵢ ∨ Bᵢ)` disjunctions and `Aᵢ, Bᵢ` are
mutually exclusive at each slot, then some `Xᵢ` holds. -/
private theorem or_left_of_disjoint_pairs {X₁ X₂ X₃ A₁ A₂ A₃ B₁ B₂ B₃ : Prop}
    (h1 : ¬ (A₁ ∧ B₁)) (h2 : ¬ (A₂ ∧ B₂)) (h3 : ¬ (A₃ ∧ B₃))
    (a12 : (X₁ ∨ A₁) ∨ (X₂ ∨ A₂)) (a13 : (X₁ ∨ A₁) ∨ (X₃ ∨ A₃)) (a23 : (X₂ ∨ A₂) ∨ (X₃ ∨ A₃))
    (b12 : (X₁ ∨ B₁) ∨ (X₂ ∨ B₂)) (b13 : (X₁ ∨ B₁) ∨ (X₃ ∨ B₃)) (b23 : (X₂ ∨ B₂) ∨ (X₃ ∨ B₃)) :
    X₁ ∨ X₂ ∨ X₃ := by
  by_contra h
  push Not at h
  have ha12 : A₁ ∨ A₂ := a12.imp (fun p => p.resolve_left h.1) (fun p => p.resolve_left h.2.1)
  have ha13 : A₁ ∨ A₃ := a13.imp (fun p => p.resolve_left h.1) (fun p => p.resolve_left h.2.2)
  have ha23 : A₂ ∨ A₃ := a23.imp (fun p => p.resolve_left h.2.1) (fun p => p.resolve_left h.2.2)
  have hb12 : B₁ ∨ B₂ := b12.imp (fun p => p.resolve_left h.1) (fun p => p.resolve_left h.2.1)
  have hb13 : B₁ ∨ B₃ := b13.imp (fun p => p.resolve_left h.1) (fun p => p.resolve_left h.2.2)
  have hb23 : B₂ ∨ B₃ := b23.imp (fun p => p.resolve_left h.2.1) (fun p => p.resolve_left h.2.2)
  rcases ha12 with a1 | a2
  · rcases ha23 with a2 | a3
    · exact hb12.elim (fun b1 => h1 ⟨a1, b1⟩) (fun b2 => h2 ⟨a2, b2⟩)
    · exact hb13.elim (fun b1 => h1 ⟨a1, b1⟩) (fun b3 => h3 ⟨a3, b3⟩)
  · rcases ha13 with a1 | a3
    · exact hb12.elim (fun b1 => h1 ⟨a1, b1⟩) (fun b2 => h2 ⟨a2, b2⟩)
    · exact hb23.elim (fun b2 => h2 ⟨a2, b2⟩) (fun b3 => h3 ⟨a3, b3⟩)

/-- A triad meets at least one `Y`-complete edge, one edge of `X₁`, and one edge of `X₂`. -/
private theorem exists_three_kinds_at_triad
    {V : Type*} {G : SimpleGraph V}
    {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {Y : Set V}
    {y₁ y₂ : V} {v : Fin n} (hvbranch : v ∈ branchVertices H)
    (htriad : (incidentEdges H v ∩ completeEdges G H K φ Y).Subsingleton)
    (hdAB : Disjoint (extraEdges G H K φ Y y₁) (extraEdges G H K φ Y y₂))
    (hsatA : SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₁))
    (hsatB : SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₂)) :
    (∃ e ∈ incidentEdges H v, e ∈ completeEdges G H K φ Y) ∧
    (∃ e ∈ incidentEdges H v, e ∈ extraEdges G H K φ Y y₁) ∧
    (∃ e ∈ incidentEdges H v, e ∈ extraEdges G H K φ Y y₂) := by
  classical
  have hdegree : 3 ≤ (H.neighborSet v).ncard := mem_branchVertices_iff.mp hvbranch
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (H.neighborSet v).ncard ≠ 0)
  obtain ⟨b, c, hb, hc, hbc⟩ := exists_two_mem (two_le_ncard_diff (a := a) hdegree)
  have hab : a ≠ b := fun h => hb.2 (by simp [h])
  have hac : a ≠ c := fun h => hc.2 (by simp [h])
  replace hb : b ∈ H.neighborSet v := hb.1
  replace hc : c ∈ H.neighborSet v := hc.1
  have hea : s(v, a) ∈ incidentEdges H v := ⟨H.mem_edgeSet.mpr ha, by simp⟩
  have heb : s(v, b) ∈ incidentEdges H v := ⟨H.mem_edgeSet.mpr hb, by simp⟩
  have hec : s(v, c) ∈ incidentEdges H v := ⟨H.mem_edgeSet.mpr hc, by simp⟩
  have sym2_ne : ∀ {x y : Fin n}, v ≠ x → x ≠ y → s(v, x) ≠ s(v, y) := fun hvx hxy h => by
    rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hxy h2
    · exact hvx h2.symm
  have heab : s(v, a) ≠ s(v, b) := sym2_ne ha.ne hab
  have heac : s(v, a) ≠ s(v, c) := sym2_ne ha.ne hac
  have hebc : s(v, b) ≠ s(v, c) := sym2_ne hb.ne hbc
  have hsat_pair : ∀ {S : Set (Sym2 (Fin n))}, SaturatesLineGraph H (completeEdges G H K φ Y ∪ S) →
      ∀ {e f : Sym2 (Fin n)}, e ∈ incidentEdges H v → f ∈ incidentEdges H v → e ≠ f →
        (e ∈ completeEdges G H K φ Y ∨ e ∈ S) ∨ (f ∈ completeEdges G H K φ Y ∨ f ∈ S) := by
    intro S hsat e f he hf hef
    by_contra h
    simp only [not_or] at h
    exact hef (hsat v hvbranch ⟨he, by simpa only [Set.mem_union, not_or] using h.1⟩
      ⟨hf, by simpa only [Set.mem_union, not_or] using h.2⟩)
  have hAab := hsat_pair hsatA hea heb heab
  have hAac := hsat_pair hsatA hea hec heac
  have hAbc := hsat_pair hsatA heb hec hebc
  have hBab := hsat_pair hsatB hea heb heab
  have hBac := hsat_pair hsatB hea hec heac
  have hBbc := hsat_pair hsatB heb hec hebc
  have hXab : ¬ (s(v, a) ∈ completeEdges G H K φ Y ∧ s(v, b) ∈ completeEdges G H K φ Y) :=
    fun ⟨h1, h2⟩ => heab (htriad ⟨hea, h1⟩ ⟨heb, h2⟩)
  have hXac : ¬ (s(v, a) ∈ completeEdges G H K φ Y ∧ s(v, c) ∈ completeEdges G H K φ Y) :=
    fun ⟨h1, h2⟩ => heac (htriad ⟨hea, h1⟩ ⟨hec, h2⟩)
  have hXbc : ¬ (s(v, b) ∈ completeEdges G H K φ Y ∧ s(v, c) ∈ completeEdges G H K φ Y) :=
    fun ⟨h1, h2⟩ => hebc (htriad ⟨heb, h1⟩ ⟨hec, h2⟩)
  have hABa : ¬ (s(v, a) ∈ extraEdges G H K φ Y y₁ ∧ s(v, a) ∈ extraEdges G H K φ Y y₂) :=
    fun ⟨h1, h2⟩ => Set.disjoint_left.mp hdAB h1 h2
  have hABb : ¬ (s(v, b) ∈ extraEdges G H K φ Y y₁ ∧ s(v, b) ∈ extraEdges G H K φ Y y₂) :=
    fun ⟨h1, h2⟩ => Set.disjoint_left.mp hdAB h1 h2
  have hABc : ¬ (s(v, c) ∈ extraEdges G H K φ Y y₁ ∧ s(v, c) ∈ extraEdges G H K φ Y y₂) :=
    fun ⟨h1, h2⟩ => Set.disjoint_left.mp hdAB h1 h2
  have hX := or_left_of_disjoint_pairs hABa hABb hABc hAab hAac hAbc hBab hBac hBbc
  have hA := or_right_of_pairwise_not_left hXab hXac hXbc hAab hAac hAbc
  have hB := or_right_of_pairwise_not_left hXab hXac hXbc hBab hBac hBbc
  refine ⟨?_, ?_, ?_⟩
  · rcases hX with h | h | h
    · exact ⟨s(v, a), hea, h⟩
    · exact ⟨s(v, b), heb, h⟩
    · exact ⟨s(v, c), hec, h⟩
  · rcases hA with h | h | h
    · exact ⟨s(v, a), hea, h⟩
    · exact ⟨s(v, b), heb, h⟩
    · exact ⟨s(v, c), hec, h⟩
  · rcases hB with h | h | h
    · exact ⟨s(v, a), hea, h⟩
    · exact ⟨s(v, b), heb, h⟩
    · exact ⟨s(v, c), hec, h⟩

/-- Every triad has degree three in `H`. Of its three edges, one is `Y`-complete, one is complete to
`Y \ {y₁}` but not to `y₁`, and one is complete to `Y \ {y₂}` but not to `y₂`. -/
theorem triad_facts
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (v : Fin n) (hv : Triad G H K φ Y v) :
    (H.neighborSet v).ncard = 3 ∧
    (∃! e : Sym2 (Fin n), e ∈ incidentEdges H v ∧ e ∈ completeEdges G H K φ Y) ∧
    (∃! e : Sym2 (Fin n), e ∈ incidentEdges H v ∧ e ∈ extraEdges G H K φ Y y₁) ∧
    (∃! e : Sym2 (Fin n), e ∈ incidentEdges H v ∧ e ∈ extraEdges G H K φ Y y₂) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hvbranch, htriad⟩ := hv
  obtain ⟨-, -, -, hdXA, hdXB, hdAB, hsatA, hsatB⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  obtain ⟨⟨eX, heXD, heX⟩, ⟨eA, heAD, heA⟩, ⟨eB, heBD, heB⟩⟩ :=
    exists_three_kinds_at_triad hvbranch htriad hdAB hsatA hsatB
  have heXA : eX ≠ eA := fun h => Set.disjoint_left.mp hdXA heX (h ▸ heA)
  have heXB : eX ≠ eB := fun h => Set.disjoint_left.mp hdXB heX (h ▸ heB)
  have heAB : eA ≠ eB := fun h => Set.disjoint_left.mp hdAB heA (h ▸ heB)
  have heBnotUA : eB ∉ completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₁ := by
    simp only [Set.mem_union, not_or]
    exact ⟨Set.disjoint_right.mp hdXB heB, Set.disjoint_right.mp hdAB heB⟩
  have heAnotUB : eA ∉ completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₂ := by
    simp only [Set.mem_union, not_or]
    exact ⟨Set.disjoint_right.mp hdXA heA, Set.disjoint_left.mp hdAB heA⟩
  have hcover : ∀ e ∈ incidentEdges H v, e = eX ∨ e = eA ∨ e = eB := by
    intro e he
    by_cases heAeq : e = eA
    · exact Or.inr (Or.inl heAeq)
    by_cases heBeq : e = eB
    · exact Or.inr (Or.inr heBeq)
    have heUA : e ∈ completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₁ :=
      by_contra fun h => heBeq (hsatA v hvbranch ⟨he, h⟩ ⟨heBD, heBnotUA⟩)
    have heUB : e ∈ completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₂ :=
      by_contra fun h => heAeq (hsatB v hvbranch ⟨he, h⟩ ⟨heAD, heAnotUB⟩)
    rcases heUA with heXcur | heAcur
    · exact Or.inl (htriad ⟨he, heXcur⟩ ⟨heXD, heX⟩)
    · rcases heUB with heXcur | heBcur
      · exact Or.inl (htriad ⟨he, heXcur⟩ ⟨heXD, heX⟩)
      · exact False.elim (Set.disjoint_left.mp hdAB heAcur heBcur)
  have hincident : incidentEdges H v = {eX, eA, eB} := by
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨hcover e, fun h => ?_⟩
    rcases h with rfl | rfl | rfl
    · exact heXD
    · exact heAD
    · exact heBD
  have hincard : (incidentEdges H v).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨eX, eA, eB, heXA, heXB, heAB, hincident⟩
  have hcard : (H.neighborSet v).ncard = 3 := by
    have hequiv : (incidentEdges H v).ncard = (H.neighborSet v).ncard :=
      Nat.card_congr (H.incidenceSetEquivNeighborSet v)
    omega
  refine ⟨hcard, ⟨eX, ⟨heXD, heX⟩, fun e he => htriad ⟨he.1, he.2⟩ ⟨heXD, heX⟩⟩,
    ⟨eA, ⟨heAD, heA⟩, fun e he => ?_⟩, ⟨eB, ⟨heBD, heB⟩, fun e he => ?_⟩⟩
  · have hmem : e ∈ ({eX, eA, eB} : Set (Sym2 (Fin n))) := hincident ▸ he.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact False.elim (Set.disjoint_left.mp hdXA heX he.2)
    · rfl
    · exact False.elim (Set.disjoint_left.mp hdAB he.2 heB)
  · have hmem : e ∈ ({eX, eA, eB} : Set (Sym2 (Fin n))) := hincident ▸ he.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact False.elim (Set.disjoint_left.mp hdXB heX he.2)
    · exact False.elim (Set.disjoint_left.mp hdAB heA he.2)
    · rfl

/-- Edges as in `BranchEndEdgeChoice` exist, because every branch-vertex meets at least one
`Y`-complete edge. -/
theorem exists_branchEndEdgeChoice
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃) :
    ∃ f₁ f₂ f₃ : Sym2 (Fin n), BranchEndEdgeChoice G H K φ Y B₁ B₂ B₃ b₁ b₂ b₃ f₁ f₂ f₃ := by
  have := Fintype.ofFinite V
  classical
  rcases hbc with ⟨hb, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc, he₃e₁, he₃e₂,
    hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩
  have edge_forces_length : ∀ {B : List (Fin n)} {e : Sym2 (Fin n)},
      e ∈ trackEdges B → 1 ≤ trackLength B := by
    intro B e he
    obtain ⟨i, hi, rfl⟩ := he
    simp only [trackLength]
    omega
  have hlen₁ : 1 ≤ trackLength B₁ := edge_forces_length he₁B₁
  have hlen₂ : 1 ≤ trackLength B₂ := edge_forces_length he₂B₂
  have hlen₃ : 1 ≤ trackLength B₃ := edge_forces_length he₃B₃
  have hb₁v : b₁ ∈ branchVertices H :=
    (branchEnds_mem_branchVertices
      J hJ H hsub.1 B₁ b b₁ hB₁ hfrom₁ hlen₁).2
  have hb₂v : b₂ ∈ branchVertices H :=
    (branchEnds_mem_branchVertices
      J hJ H hsub.1 B₂ b b₂ hB₂ hfrom₂ hlen₂).2
  have hb₃v : b₃ ∈ branchVertices H :=
    (branchEnds_mem_branchVertices
      J hJ H hsub.1 B₃ b b₃ hB₃ hfrom₃ hlen₃).2
  have complete_incident : ∀ v : Fin n, v ∈ branchVertices H →
      ∃ e : Sym2 (Fin n), e ∈ incidentEdges H v ∧ e ∈ completeEdges G H K φ Y := by
    intro v hv
    by_cases htri : (incidentEdges H v ∩ completeEdges G H K φ Y).Subsingleton
    · obtain ⟨-, hX, -, -⟩ :=
        triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy v ⟨hv, htri⟩
      obtain ⟨e, he, -⟩ := hX
      exact ⟨e, he.1, he.2⟩
    · have hne : (incidentEdges H v ∩ completeEdges G H K φ Y).Nonempty := by
        by_contra hempty
        apply htri
        intro e he f hf
        exact False.elim (hempty ⟨e, he⟩)
      obtain ⟨e, he⟩ := hne
      exact ⟨e, he.1, he.2⟩
  have chooseOutside : ∀ (B : List (Fin n)) (v : Fin n), v ∈ branchVertices H →
      ∃ f : Sym2 (Fin n), ChosenOutside G H K φ Y B v f := by
    intro B v hv
    obtain ⟨f, hfinc, hfX⟩ := complete_incident v hv
    by_cases hout : ∃ g ∈ completeEdges G H K φ Y,
        g ∈ incidentEdges H v ∧ g ∉ trackEdges B
    · obtain ⟨g, hgX, hginc, hgout⟩ := hout
      exact ⟨g, hgX, hginc, fun _ => hgout⟩
    · exact ⟨f, hfX, hfinc, fun hex => False.elim (hout hex)⟩
  obtain ⟨f₁, hf₁⟩ := chooseOutside B₁ b₁ hb₁v
  obtain ⟨f₂, hf₂⟩ := chooseOutside B₂ b₂ hb₂v
  obtain ⟨f₃, hf₃⟩ := chooseOutside B₃ b₃ hb₃v
  exact ⟨f₁, f₂, f₃, hf₁, hf₂, hf₃⟩

end PaperLib.PerfectGraph
