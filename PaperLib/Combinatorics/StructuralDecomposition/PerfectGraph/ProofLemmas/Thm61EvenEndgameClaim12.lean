/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61EvenEndgameClaim12Part1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Tracks
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61Conclusion
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61EvenClaims
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61BranchChoice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61EvenEndgameHelpers
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm61EvenEndgameComplementAppearance
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.BipartiteClosedWalkEven

/-!
Part 2 of the 2 files that make up the module `Thm61EvenEndgameClaim12`
(under `PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas`),
which is split to keep each file short. It continues `Thm61EvenEndgameClaim12Part1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.Thm61EvenEndgameClaim12
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Tracks PaperLib.PerfectGraph.Types.Tracks.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Overshadowed PaperLib.PerfectGraph.Types.Overshadowed.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm61Setup
open PaperLib.PerfectGraph.ProofLemmas.Thm61Conclusion
open PaperLib.PerfectGraph.ProofLemmas.Thm61EvenClaims
open PaperLib.PerfectGraph.ProofLemmas.Thm61BranchChoice
open PaperLib.PerfectGraph.ProofLemmas.Thm61Claim1Helpers
open PaperLib.PerfectGraph.ProofLemmas.Thm61EvenEndgameHelpers
open PaperLib.PerfectGraph.ProofLemmas.Thm84RungEndDictionary

/-- The degree-two terminal branch of printed claim (12), including the complement
overshadowed-appearance construction. -/
theorem claim12_degree_two_conclusion
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ x : V, x ∈ Q ↔ x ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q))
    (h8 : Claim8 G H K φ Y y₁ y₂) (h9 : Claim9 G H K φ Y y₁ y₂)
    (h10 : Claim10 G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ d₁ d₂ : Sym2 (Fin n)) (u v : Fin n)
    (hf₁X : f₁ ∈ completeEdges G H K φ Y) (hf₁b : b₁ ∈ f₁)
    (hf₁e : ¬ MeetEdges f₁ e₃)
    (hf₂X : f₂ ∈ completeEdges G H K φ Y) (hf₂b : b₂ ∈ f₂)
    (hf₂e : ¬ MeetEdges f₂ e₃)
    (hf₁ne : f₁ ≠ s(b₁, b₂)) (hf₂ne : f₂ ≠ s(b₁, b₂))
    (hd₁ : d₁ ∈ incidentEdges H b₁) (hd₁X : d₁ ∈ extraEdges G H K φ Y y₂)
    (hd₂ : d₂ ∈ incidentEdges H b₂) (hd₂X : d₂ ∈ extraEdges G H K φ Y y₁)
    (hf₁eq : f₁ = s(b₁, u)) (hf₂eq : f₂ = s(b₂, u))
    (hd₁eq : d₁ = s(b₁, v)) (hd₂eq : d₂ = s(b₂, v))
    (hu₁ : u ≠ b₁) (hu₂ : u ≠ b₂) (hv₁ : v ≠ b₁) (hv₂ : v ≠ b₂)
    (huv : u ≠ v) (hvdeg : (H.neighborSet v).ncard = 2) :
    Thm61Concl G m J n H K φ Y := by
  have := Fintype.ofFinite V
  classical
  rcases hbc with ⟨hbV, hnon, he₁, he₁X, he₂, he₂X, he₃, he₃ne₁, he₃ne₂,
    hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩
  have hbc' : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ :=
    ⟨hbV, hnon, he₁, he₁X, he₂, he₂X, he₃, he₃ne₁, he₃ne₂,
      hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩
  obtain ⟨hB₁pos, hB₂pos, hB₃pos, -, hb₁V, hb₂V, hb₃V, hbb₁, hbb₂, hbb₃,
      hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc'
  obtain ⟨htri₁, htri₂, hB₁one, hB₂one⟩ :=
    claim12_triads_and_short G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc' f₁ f₂
      hf₁X hf₁b hf₁e hf₂X hf₂b hf₂e hf₁ne hf₂ne
  obtain ⟨hb₁deg, -, -, -⟩ :=
    triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₁ htri₁
  obtain ⟨hb₂deg, -, -, -⟩ :=
    triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₂ htri₂
  have he₁eq : e₁ = s(b, b₁) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₁ hB₁one] at he₁B₁
    exact Set.mem_singleton_iff.mp he₁B₁
  have he₂eq : e₂ = s(b, b₂) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₂ hB₂one] at he₂B₂
    exact Set.mem_singleton_iff.mp he₂B₂
  obtain ⟨hXE, -, -, hXX₁, hXX₂, hX₁X₂, hsat₁, hsat₂⟩ :=
    X_Xi_facts G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have he₃X : e₃ ∈ completeEdges G H K φ Y :=
    other_incident_is_complete φ Y y₁ y₂ hbV he₁ he₁X he₂ he₂X he₃
      he₃ne₁ he₃ne₂ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂
  have hf₁dis : DisjointEdges f₁ e₃ := by
    unfold MeetEdges at hf₁e
    exact Classical.byContradiction hf₁e
  have hf₂dis : DisjointEdges f₂ e₃ := by
    unfold MeetEdges at hf₂e
    exact Classical.byContradiction hf₂e
  have hub : u ≠ b := by
    intro hub
    have heq : f₁ = e₁ := by rw [hf₁eq, hub, he₁eq, Sym2.eq_swap]
    exact (Set.disjoint_left.mp hXX₁ hf₁X) (heq ▸ he₁X)
  have hvb : v ≠ b := by
    intro hvb
    have heq : d₁ = e₁ := by rw [hd₁eq, hvb, he₁eq, Sym2.eq_swap]
    exact (Set.disjoint_left.mp hX₁X₂ he₁X) (by rw [← heq]; exact hd₁X)
  have hbb₁A : H.Adj b b₁ := by
    apply H.mem_edgeSet.mp
    rw [← he₁eq]
    exact he₁.1
  have hbb₂A : H.Adj b b₂ := by
    apply H.mem_edgeSet.mp
    rw [← he₂eq]
    exact he₂.1
  have hb₁uA : H.Adj b₁ u := by
    apply H.mem_edgeSet.mp
    rw [← hf₁eq]
    exact hXE hf₁X
  have hub₂A : H.Adj u b₂ := by
    apply H.mem_edgeSet.mp
    rw [Sym2.eq_swap, ← hf₂eq]
    exact hXE hf₂X
  have hb₁vA : H.Adj b₁ v := by
    apply H.mem_edgeSet.mp
    rw [← hd₁eq]
    exact hd₁.1
  have hvb₂A : H.Adj v b₂ := by
    apply H.mem_edgeSet.mp
    rw [Sym2.eq_swap, ← hd₂eq]
    exact hd₂.1
  obtain ⟨hub₃, hJiso, hdegapp⟩ := claim12_degree_two_structure J hJ H hsub.1
    hB₃ hfrom₃ hB₃pos hbV hb₁V hb₂V hb₃V hbb₁ hbb₂ hbb₃ hb₁b₂
    hb₁b₃ hb₂b₃ hub hu₁ hu₂ hv₁ hv₂ huv hbb₁A hbb₂A hb₁uA hub₂A
    hb₁vA hvb₂A hb₁deg hb₂deg hvdeg
  subst u
  have hsymm : ∀ {a c : Sym2 (Fin n)}, DisjointEdges a c → DisjointEdges c a := by
    intro a c h x hx
    exact h x ⟨hx.2, hx.1⟩
  have hb₁e₃ : b₁ ∉ e₃ := by
    intro h
    exact hf₁dis b₁ ⟨hf₁b, h⟩
  have hb₂e₃ : b₂ ∉ e₃ := by
    intro h
    exact hf₂dis b₂ ⟨hf₂b, h⟩
  have hb₃e₃ : b₃ ∉ e₃ := by
    intro h
    exact hf₁dis b₃ ⟨by rw [hf₁eq]; simp, h⟩
  have hd₁d₂ : d₁ ≠ d₂ := by
    intro h
    exact (Set.disjoint_right.mp hX₁X₂ hd₁X) (h ▸ hd₂X)
  have he₃d₁ne : e₃ ≠ d₁ := by
    intro h
    exact hb₁e₃ (h ▸ hd₁.2)
  have he₃d₂ne : e₃ ≠ d₂ := by
    intro h
    exact hb₂e₃ (h ▸ hd₂.2)
  have hve₃ : v ∉ e₃ := by
    intro hve₃
    have hd₁v : d₁ ∈ incidentEdges H v := ⟨hd₁.1, by rw [hd₁eq]; simp⟩
    have hd₂v : d₂ ∈ incidentEdges H v := ⟨hd₂.1, by rw [hd₂eq]; simp⟩
    have he₃v : e₃ ∈ incidentEdges H v := ⟨he₃.1, hve₃⟩
    have hsubinc : ({d₁, d₂, e₃} : Set (Sym2 (Fin n))) ⊆ incidentEdges H v := by
      intro e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hc : ({d₁, d₂, e₃} : Set (Sym2 (Fin n))).ncard = 3 :=
      Set.ncard_eq_three.mpr
        ⟨d₁, d₂, e₃, hd₁d₂, he₃d₁ne.symm, he₃d₂ne.symm, rfl⟩
    have hle := Set.ncard_le_ncard hsubinc (Set.toFinite _)
    rw [hc, incidentEdges_ncard, hvdeg] at hle
    omega
  have disjoint_pair {a c : Fin n} {e : Sym2 (Fin n)} (ha : a ∉ e) (hc : c ∉ e) :
      DisjointEdges e s(a, c) := by
    intro x hx
    rcases Sym2.mem_iff.mp hx.2 with h | h
    · exact ha (h ▸ hx.1)
    · exact hc (h ▸ hx.1)
  have he₃d₂ : DisjointEdges e₃ d₂ := by rw [hd₂eq]; exact disjoint_pair hb₂e₃ hve₃
  have he₃f₂ : DisjointEdges e₃ f₂ := hsymm hf₂dis
  have he₃f₁ : DisjointEdges e₃ f₁ := hsymm hf₁dis
  have he₃d₁ : DisjointEdges e₃ d₁ := by rw [hd₁eq]; exact disjoint_pair hb₁e₃ hve₃
  have he₃m₁ : MeetEdges e₃ e₁ := by
    unfold MeetEdges DisjointEdges
    push Not
    exact ⟨b, he₃.2, he₁.2⟩
  have he₃m₂ : MeetEdges e₃ e₂ := by
    unfold MeetEdges DisjointEdges
    push Not
    exact ⟨b, he₃.2, he₂.2⟩
  have hB₃two : 2 ≤ trackLength B₃ := by
    by_contra hlt
    have hone : trackLength B₃ = 1 := by omega
    have hset := trackEdges_eq_singleton_of_length_one hfrom₃ hone
    have heq : e₃ = s(b, b₃) := by
      rw [hset] at he₃B₃
      exact Set.mem_singleton_iff.mp he₃B₃
    have hbb₃A : H.Adj b b₃ := by
      apply H.mem_edgeSet.mp
      rw [← heq]
      exact he₃.1
    exact no_triangle_of_bipartite hsub.2 hbb₁A hb₁uA hbb₃A
  have hB₃len : 3 ≤ B₃.length := by simp only [trackLength] at hB₃two; omega
  let g : Sym2 (Fin n) := s(B₃[B₃.length - 2]'(by omega), B₃[B₃.length - 1]'(by omega))
  have hgB : g ∈ trackEdges B₃ := by
    refine ⟨B₃.length - 2, by omega, ?_⟩
    dsimp [g]
    congr 2; omega
  have hgE : g ∈ H.edgeSet := by
    apply H.mem_edgeSet.mpr
    change H.Adj B₃[B₃.length - 2] B₃[B₃.length - 1]
    have hi : B₃.length - 2 + 1 = B₃.length - 1 := by omega
    simpa only [hi] using hfrom₃.1.2.2 (B₃.length - 2) (by omega)
  have hbg : b ∉ g := by
    intro hbg
    have hhead : B₃[0]'(by omega) = b := head_getElem hfrom₃.2.1 (by omega)
    rcases Sym2.mem_iff.mp hbg with h | h
    · rw [← hhead] at h
      have hi := hB₃.1.2.1.getElem_inj_iff.mp h
      omega
    · rw [← hhead] at h
      have hi := hB₃.1.2.1.getElem_inj_iff.mp h
      omega
  have hb₁g : b₁ ∉ g :=
    branch_edge_avoids_other_branchVertex hB₃ hfrom₃ hgB hb₁V hbb₁.symm hb₁b₃
  have hb₂g : b₂ ∉ g :=
    branch_edge_avoids_other_branchVertex hB₃ hfrom₃ hgB hb₂V hbb₂.symm hb₂b₃
  have hgd₁ : g ≠ d₁ := by
    intro h
    exact hb₁g (h ▸ hd₁.2)
  have hgd₂ : g ≠ d₂ := by
    intro h
    exact hb₂g (h ▸ hd₂.2)
  have hvg : v ∉ g := by
    intro hvg
    have hd₁v : d₁ ∈ incidentEdges H v := ⟨hd₁.1, by rw [hd₁eq]; simp⟩
    have hd₂v : d₂ ∈ incidentEdges H v := ⟨hd₂.1, by rw [hd₂eq]; simp⟩
    have hgv : g ∈ incidentEdges H v := ⟨hgE, hvg⟩
    have hsubinc : ({d₁, d₂, g} : Set (Sym2 (Fin n))) ⊆ incidentEdges H v := by
      intro e he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have hc : ({d₁, d₂, g} : Set (Sym2 (Fin n))).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨d₁, d₂, g, hd₁d₂, hgd₁.symm, hgd₂.symm, rfl⟩
    have hle := Set.ncard_le_ncard hsubinc (Set.toFinite _)
    rw [hc, incidentEdges_ncard, hvdeg] at hle
    omega
  have hgd₂dis : DisjointEdges g d₂ := by rw [hd₂eq]; exact disjoint_pair hb₂g hvg
  have hge₁ : DisjointEdges g e₁ := by rw [he₁eq]; exact disjoint_pair hbg hb₁g
  have hge₂ : DisjointEdges g e₂ := by rw [he₂eq]; exact disjoint_pair hbg hb₂g
  have hgd₁dis : DisjointEdges g d₁ := by rw [hd₁eq]; exact disjoint_pair hb₁g hvg
  have hnd : [b, b₁, b₂, b₃, v].Nodup := by
    simp [hbb₁, hbb₂, hbb₃, hb₁b₂, hb₁b₃, hb₂b₃,
      hvb.symm, hv₁.symm, hv₂.symm, huv]
  have hYout : ∀ x ∈ Y, x ∉ K := fun x hx => (hYmajor x hx).1
  have happ :=
    Thm61EvenEndgameComplementAppearance.shortK4ComplementAppearanceOfEdges
      G m J hJiso n H K φ Y Q y₁ y₂ hQ hQY hy hQeven hYout
      b b₁ b₂ b₃ v e₁ e₂ e₃ f₁ f₂ d₁ d₂ g hnd
      he₁.1 he₂.1 he₃.1 (hXE hf₁X) (hXE hf₂X) hd₁.1 hd₂.1 hgE
      he₁eq he₂eq hf₁eq hf₂eq hd₁eq hd₂eq
      he₃d₂ he₃f₂ he₃f₁ he₃d₁ he₃m₁ he₃m₂ he₃ne₁ he₃ne₂
      hd₂X he₁X hf₂X hf₁X he₂X hd₁X he₃X
      hgd₂dis hge₁ hge₂ hgd₁dis
  exact Or.inr (Or.inl ⟨Or.inr hJiso, hdegapp, happ⟩)

end PaperLib.PerfectGraph.ProofLemmas.Thm61EvenEndgameClaim12
