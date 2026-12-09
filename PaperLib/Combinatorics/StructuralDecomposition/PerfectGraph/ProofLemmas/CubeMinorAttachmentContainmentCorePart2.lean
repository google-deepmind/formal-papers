/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainmentCorePart1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.DoubleDiamond
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.RousselRubio
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.CyclicPathConcatenationIsHole
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.CubeMajorCoreContradiction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.FiveHoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SquareConnectedAdjoinByCrossingSquare
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_4

/-!
Part 2 of the 3 files that make up the module `CubeMinorAttachmentContainmentCore`
(under `PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas`),
which is split to keep each file short. It continues `CubeMinorAttachmentContainmentCorePart1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainmentCore
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.DoubleDiamond PaperLib.PerfectGraph.Types.DoubleDiamond.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Prisms PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio PaperLib.PerfectGraph.Types.RousselRubio.SPGT
variable {V : Type*}

/-- The `f₁`-is-`A`-complete half of claim (1). -/
theorem claim_one_odd_Acomp [Finite V]
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hnoC : ∀ c ∈ C, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c (f[i]'hi))
    (hodd : Odd f.length)
    (hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x) : False := by
  have := Fintype.ofFinite V
  classical
  have hcfg_saved : PathConfig G A B C D f a d := hcfg
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube.1
  obtain ⟨hfpath, hk2, hfout, haA, hdD, hadjA, hadjD, huniqA, huniqD,
    hfminor, -, -⟩ := hcfg
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  have hk3 : 3 ≤ f.length := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inr h)
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  have hnoB0 : ∀ b ∈ B, ¬ G.Adj (f[0]'hfpos) b := by
    intro b hbB hfb
    obtain ⟨a', ha'A, hba'⟩ := exists_not_adj_left sAB hbB
    have hf0minor := hfminor (f[0]'hfpos) (List.getElem_mem hfpos)
    have ha'N : a' ∈ G.neighborSet (f[0]'hfpos) ∩ (A ∪ B ∪ C ∪ D) ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using hAcomp a' ha'A hfpos, hmA ha'A⟩,
        Or.inl ha'A⟩
    have hbN : b ∈ G.neighborSet (f[0]'hfpos) ∩ (A ∪ B ∪ C ∪ D) ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using hfb, hmB hbB⟩, Or.inl hbB⟩
    exact hba' (hf0minor.2.2 a' ha'N b hbN).symm
  by_cases hBF : ∃ (i : ℕ) (hi : i < f.length), ∃ b ∈ B, G.Adj (f[i]'hi) b
  · let Q : ℕ → Prop := fun i => ∃ hi : i < f.length, ∃ b ∈ B, G.Adj (f[i]'hi) b
    have hQ : ∃ i, Q i := hBF
    let i₀ : ℕ := Nat.find hQ
    obtain ⟨hi₀, b₀, hb₀B, hb₀⟩ := Nat.find_spec hQ
    have hminB : ∀ (j : ℕ) (hj : j < f.length), j < i₀ →
        ∀ b ∈ B, ¬ G.Adj (f[j]'hj) b := by
      intro j hj hji b hbB hjb
      have hle : i₀ ≤ j := Nat.find_min' hQ ⟨hj, b, hbB, hjb⟩
      omega
    have hi₀pos : 1 ≤ i₀ := by
      by_contra h
      have hi₀zero : i₀ = 0 := by omega
      have hbzero : G.Adj (f[0]'hfpos) b₀ := by
        simpa only [i₀, hi₀zero] using hb₀
      exact hnoB0 b₀ hb₀B hbzero
    by_cases hBcomp : ∀ b ∈ B, G.Adj (f[i₀]'hi₀) b
    · obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left sAB haA
      have ha₂A : a₂ ∈ A := hsq.2.2.1
      have hb₁B : b₁ ∈ B := hsq.2.2.2.1
      have hb₂B : b₂ ∈ B := hsq.2.2.2.2
      obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13, ne23⟩ :=
        CubeMajorCoreContradiction.square_adj hsq
      have hmemtake : ∀ x ∈ f.take (i₀ + 1),
          ∃ (j : ℕ) (hj : j < f.length), j ≤ i₀ ∧ f[j]'hj = x := by
        intro x hx
        obtain ⟨j, hj, hji, hjx⟩ := mem_take_iff.mp hx
        exact ⟨j, hj, by omega, hjx⟩
      have hP₃ : IsPathFrom G (f.take (i₀ + 1)) (f[0]'hfpos) (f[i₀]'hi₀) :=
        isPathFrom_take hfpath hi₀pos hi₀
      have hcross12 : ∀ u ∈ [a, b₁], ∀ v ∈ [a₂, b₂],
          (G.Adj u v ↔ (u = a ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂)) := by
        intro u hu v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => e30.symm⟩
        · exact ⟨fun hadj => absurd hadj n02,
            by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [absurd h ne23, absurd h ne01]⟩
        · exact ⟨fun hadj => absurd hadj n13,
            by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [absurd h ne01.symm, absurd h ne23.symm]⟩
        · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => e12⟩
      have hcross13 : ∀ u ∈ [a, b₁], ∀ v ∈ f.take (i₀ + 1),
          (G.Adj u v ↔ (u = a ∧ v = f[0]'hfpos) ∨
            (u = b₁ ∧ v = f[i₀]'hi₀)) := by
        intro u hu v hv
        obtain ⟨j, hj, hji, rfl⟩ := hmemtake v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with hua | hub
        · subst u
          constructor
          · intro hadj
            have hj0 := huniqA j hj ⟨a, haA, hadj⟩
            exact Or.inl ⟨rfl, (getElem_eq_iff hfnd hj hfpos).mpr hj0⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · rw [h]; exact (hAcomp a haA hfpos).symm
            · exact absurd h ne01
        · subst u
          constructor
          · intro hadj
            have hjnlt : ¬ j < i₀ := fun hlt => hminB j hj hlt b₁ hb₁B hadj.symm
            have hji₀ : j = i₀ := by omega
            exact Or.inr ⟨rfl, (getElem_eq_iff hfnd hj hi₀).mpr hji₀⟩
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact absurd h ne01.symm
            · rw [h]; exact (hBcomp b₁ hb₁B).symm
      have hcross23 : ∀ u ∈ [a₂, b₂], ∀ v ∈ f.take (i₀ + 1),
          (G.Adj u v ↔ (u = a₂ ∧ v = f[0]'hfpos) ∨
            (u = b₂ ∧ v = f[i₀]'hi₀)) := by
        intro u hu v hv
        obtain ⟨j, hj, hji, rfl⟩ := hmemtake v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with hua | hub
        · subst u
          constructor
          · intro hadj
            have hj0 := huniqA j hj ⟨a₂, ha₂A, hadj⟩
            exact Or.inl ⟨rfl, (getElem_eq_iff hfnd hj hfpos).mpr hj0⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · rw [h]; exact (hAcomp a₂ ha₂A hfpos).symm
            · exact absurd h ne23.symm
        · subst u
          constructor
          · intro hadj
            have hjnlt : ¬ j < i₀ := fun hlt => hminB j hj hlt b₂ hb₂B hadj.symm
            have hji₀ : j = i₀ := by omega
            exact Or.inr ⟨rfl, (getElem_eq_iff hfnd hj hi₀).mpr hji₀⟩
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact absurd h ne23
            · rw [h]; exact (hBcomp b₂ hb₂B).symm
      have hprism : FormPrism G ![a, a₂, f[0]'hfpos] ![b₁, b₂, f[i₀]'hi₀]
          [a, b₁] [a₂, b₂] (f.take (i₀ + 1)) := by
        refine formPrism_of_data e30.symm (hAcomp a haA hfpos).symm
          (hAcomp a₂ ha₂A hfpos).symm e12 (hBcomp b₁ hb₁B).symm
          (hBcomp b₂ hb₂B).symm ne01 ne02
          (hfne _ (List.getElem_mem hi₀) a (hmA haA)).symm ne13.symm ne23.symm
          (hfne _ (List.getElem_mem hi₀) a₂ (hmA ha₂A)).symm
          (hfne _ (List.getElem_mem hfpos) b₁ (hmB hb₁B))
          (hfne _ (List.getElem_mem hfpos) b₂ (hmB hb₂B))
          (fun he => by
            have := (getElem_eq_iff hfnd hfpos hi₀).mp he
            omega)
          ⟨PathBasics.isPathList_pair e01, rfl, rfl⟩
          ⟨PathBasics.isPathList_pair e23.symm, rfl, rfl⟩ hP₃ hcross12 hcross13 hcross23
      have hi₀eq : i₀ = 1 := by
        by_contra hne
        have hlong : 1 < pathLength (f.take (i₀ + 1)) := by
          simp only [pathLength, List.length_take]
          omega
        exact hG.2.1 ⟨_, _, _, _, _, hprism, Or.inr (Or.inr hlong)⟩
      have hi1 : 1 < f.length := by omega
      have hf01 : G.Adj (f[0]'hfpos) (f[1]'hi1) := by
        rw [PathBasics.path_adj_iff hfpath hfpos hi1]
        omega
      obtain ⟨c, hcC, hcd⟩ := exists_adj_of_mem_right dCD sCD hdD
      have hf0D : ∀ z ∈ D, ¬ G.Adj (f[0]'hfpos) z := by
        intro z hz hadj
        have hz0 := huniqD 0 hfpos ⟨z, hz, hadj.symm⟩
        omega
      have hf1D : ∀ z ∈ D, ¬ G.Adj (f[1]'hi1) z := by
        intro z hz hadj
        have hz1 := huniqD 1 hi1 ⟨z, hz, hadj.symm⟩
        omega
      have hsquare : IsSquare Gᶜ (C ∪ {f[0]'hfpos}) (D ∪ {f[1]'hi1})
          (f[0]'hfpos) d (f[1]'hi1) c := by
        refine ⟨?_, Or.inr rfl, Or.inl hcC, Or.inl hdD, Or.inr rfl⟩
        apply FiveHoleBasics.isHoleList_four
        · apply FiveHoleBasics.nodup_four
          · exact hfne _ (List.getElem_mem hfpos) d (hmD hdD)
          · intro he
            have := (getElem_eq_iff hfnd hfpos hi1).mp he
            omega
          · exact hfne _ (List.getElem_mem hfpos) c (hmC hcC)
          · exact (hfne _ (List.getElem_mem hi1) d (hmD hdD)).symm
          · intro he
            exact Set.disjoint_left.mp dCD hcC (he ▸ hdD)
          · exact hfne _ (List.getElem_mem hi1) c (hmC hcC)
        · simpa [SimpleGraph.compl_adj] using
            ⟨(hfne _ (List.getElem_mem hfpos) d (hmD hdD)), hf0D d hdD⟩
        · simpa [SimpleGraph.compl_adj] using
            ⟨(hfne _ (List.getElem_mem hi1) d (hmD hdD)).symm,
              fun h => hf1D d hdD h.symm⟩
        · simpa [SimpleGraph.compl_adj] using
            ⟨hfne _ (List.getElem_mem hi1) c (hmC hcC),
              fun h => hnoC c hcC 1 hi1 h.symm⟩
        · simpa [SimpleGraph.compl_adj] using
            ⟨(hfne _ (List.getElem_mem hfpos) c (hmC hcC)).symm,
              hnoC c hcC 0 hfpos⟩
        · simp only [SimpleGraph.compl_adj, not_and, not_not]
          exact fun _ => hf01
        · simp only [SimpleGraph.compl_adj, not_and, not_not]
          exact fun _ => hcd.symm
      have hsCD : SquareConnected Gᶜ (C ∪ {f[0]'hfpos}) (D ∪ {f[1]'hi1}) := by
        apply squareConnected_adjoin_both sCD
          (fun h => hfout _ (List.getElem_mem hfpos) (Or.inl (Or.inr h)))
          (fun h => hfout _ (List.getElem_mem hi1) (Or.inr h))
        · exact ⟨d, f[1]'hi1, c, hsquare, hcC⟩
        · exact ⟨c, d, f[0]'hfpos, isSquare_rev hsquare, hdD⟩
      have hnewcube : IsCube G A B (C ∪ {f[0]'hfpos}) (D ∪ {f[1]'hi1}) := by
        refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, nA, nB, nC.mono Set.subset_union_left,
          nD.mono Set.subset_union_left⟩, ⟨?_, ?_, ?_, ?_⟩, sAB, hsCD⟩
        · exact dAB
        · rw [Set.disjoint_left]
          rintro x hx (hxC | hx0)
          · exact Set.disjoint_left.mp dAC hx hxC
          · rw [Set.mem_singleton_iff] at hx0
            subst x
            exact hfout _ (List.getElem_mem hfpos) (hmA hx)
        · rw [Set.disjoint_left]
          rintro x hx (hxD | hx1)
          · exact Set.disjoint_left.mp dAD hx hxD
          · rw [Set.mem_singleton_iff] at hx1
            subst x
            exact hfout _ (List.getElem_mem hi1) (hmA hx)
        · rw [Set.disjoint_left]
          rintro x hx (hxC | hx0)
          · exact Set.disjoint_left.mp dBC hx hxC
          · rw [Set.mem_singleton_iff] at hx0
            subst x
            exact hfout _ (List.getElem_mem hfpos) (hmB hx)
        · rw [Set.disjoint_left]
          rintro x hx (hxD | hx1)
          · exact Set.disjoint_left.mp dBD hx hxD
          · rw [Set.mem_singleton_iff] at hx1
            subst x
            exact hfout _ (List.getElem_mem hi1) (hmB hx)
        · rw [Set.disjoint_left]
          rintro x (hxC | hx0) (hxD | hx1)
          · exact Set.disjoint_left.mp dCD hxC hxD
          · rw [Set.mem_singleton_iff] at hx1
            subst x
            exact hfout _ (List.getElem_mem hi1) (hmC hxC)
          · rw [Set.mem_singleton_iff] at hx0
            subst x
            exact hfout _ (List.getElem_mem hfpos) (hmD hxD)
          · rw [Set.mem_singleton_iff] at hx0 hx1
            have := (getElem_eq_iff hfnd hfpos hi1).mp (hx0.symm.trans hx1)
            omega
        · rintro x hx y (hyC | hy0)
          · exact cAC x hx y hyC
          · rw [Set.mem_singleton_iff] at hy0
            subst y
            exact (hAcomp x hx hfpos).symm
        · rintro x hx y (hyD | hy1)
          · exact cBD x hx y hyD
          · rw [Set.mem_singleton_iff] at hy1
            subst y
            simpa [hi₀eq] using (hBcomp x hx).symm
        · rintro x hx y (hyD | hy1)
          · exact aAD x hx y hyD
          · rw [Set.mem_singleton_iff] at hy1
            subst y
            intro hadj
            have := huniqA 1 hi1 ⟨x, hx, hadj⟩
            omega
        · rintro x hx y (hyC | hy0)
          · exact aBC x hx y hyC
          · rw [Set.mem_singleton_iff] at hy0
            subst y
            intro hadj
            exact hnoB0 x hx hadj.symm
      obtain ⟨-, -, hCeq, -⟩ := hcube.2 A B (C ∪ {f[0]'hfpos})
        (D ∪ {f[1]'hi1}) hnewcube (le_refl A) (le_refl B)
        Set.subset_union_left Set.subset_union_left
      have hf0C' : f[0]'hfpos ∈ C ∪ {f[0]'hfpos} := Or.inr (by simp)
      have hf0C : f[0]'hfpos ∈ C := by
        rw [hCeq]
        exact hf0C'
      exact hfout _ (List.getElem_mem hfpos) (hmC hf0C)
    · push Not at hBcomp
      obtain ⟨b', hb'B, hb'⟩ := hBcomp
      exact claim_one_odd_Acomp_link hG hcube.1 hcfg_saved hAcomp i₀ hi₀ hi₀pos
        ⟨b₀, hb₀B, hb₀⟩ ⟨b', hb'B, hb'⟩ hminB
  · have hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj b (f[i]'hi) := by
      intro b hb i hi hadj
      exact hBF ⟨i, hi, b, hb, hadj.symm⟩
    exact claim_one_odd_Acomp_noB hG hcube.1 hcfg_saved hk3 hAcomp hnoB

/-- The non-`A`-complete half of claim (1). -/
theorem claim_one_odd_notAcomp [Finite V]
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hnoC : ∀ c ∈ C, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c (f[i]'hi))
    (hodd : Odd f.length)
    (hnotAcomp : ¬ ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube.1
  obtain ⟨hfpath, hk2, hfout, haA, hdD, hadjA, hadjD, huniqA, huniqD,
    hfminor, -, -⟩ := hcfg
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inr h)
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  push Not at hnotAcomp
  obtain ⟨a', ha'A, h0, ha'non⟩ := hnotAcomp
  obtain ⟨a₁, b₁, b₂, a₂, hsq, ha₁P, ha₂P⟩ :=
    exists_square_cross_left sAB {x : V | G.Adj (f[0]'hfpos) x}
      ⟨a, haA, ((hadjA 0 hfpos).mpr rfl).symm⟩ ⟨a', ha'A, ha'non⟩
  have ha₁A : a₁ ∈ A := hsq.2.1
  have ha₂A : a₂ ∈ A := hsq.2.2.1
  have hb₁B : b₁ ∈ B := hsq.2.2.2.1
  have hb₂B : b₂ ∈ B := hsq.2.2.2.2
  obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13, ne23⟩ :=
    CubeMajorCoreContradiction.square_adj hsq
  have hnoa₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj a₂ (f[i]'hi) := by
    intro i hi hadj
    have hi0 := huniqA i hi ⟨a₂, ha₂A, hadj⟩
    subst i
    exact ha₂P hadj.symm
  have hreturn : IsPathFrom G [d, b₂, a₂] d a₂ := by
    refine ⟨isPathList_triple ?_ (cBD b₂ hb₂B d hdD).symm e23
      (fun h => aAD a₂ ha₂A d hdD h.symm), ?_, ?_⟩
    · have hdb : d ≠ b₂ := fun he => Set.disjoint_left.mp dBD hb₂B (he ▸ hdD)
      have hda : d ≠ a₂ := fun he => Set.disjoint_left.mp dAD ha₂A (he ▸ hdD)
      simp [hdb, hda, ne23]
    · rfl
    · rfl
  have hb₂F : ∃ (i : ℕ) (hi : i < f.length), G.Adj b₂ (f[i]'hi) := by
    by_contra hnone
    push Not at hnone
    have hhole : IsHoleList G ([a₁] ++ f ++ [d, b₂, a₂]) := by
      refine isHoleList_three_blocks
        (P₀ := [a₁]) (P₁ := f) (P₂ := [d, b₂, a₂])
        (s₀ := a₁) (t₀ := a₁) (s₁ := f[0]'hfpos)
        (t₁ := f[f.length - 1]'(by omega)) (s₂ := d) (t₂ := a₂)
        ⟨PathBasics.isPathList_singleton G a₁, rfl, rfl⟩
        (isPathFrom_self hfpath hfpos)
        hreturn ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
      · intro x hx hx'
        simp only [List.mem_singleton] at hx
        subst x
        exact hfout _ hx' (hmA ha₁A)
      · intro x hx hmem
        simp only [List.mem_singleton] at hx
        subst x
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · exact Set.disjoint_left.mp dAD ha₁A (h ▸ hdD)
        · exact ne02 h
        · exact ne03 h
      · intro x hx hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h
        · exact hfne x hx d (hmD hdD) h
        · exact hfne x hx b₂ (hmB hb₂B) h
        · exact hfne x hx a₂ (hmA ha₂A) h
      · intro x hx y hy
        simp only [List.mem_singleton] at hx
        subst x
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        constructor
        · intro hadj
          have hi0 := huniqA i hi ⟨a₁, ha₁A, hadj⟩
          exact ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr hi0⟩
        · rintro ⟨-, h⟩
          rw [h]
          exact ha₁P.symm
      · intro x hx y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with hyd | hyb | hya
        · subst y
          constructor
          · intro hadj
            have hiLast := huniqD i hi ⟨d, hdD, hadj.symm⟩
            exact ⟨(getElem_eq_iff hfnd hi (by omega)).mpr hiLast, rfl⟩
          · rintro ⟨h, -⟩
            have hiLast := (getElem_eq_iff hfnd hi (by omega)).mp h
            exact ((hadjD i hi).mpr hiLast).symm
        · subst y
          constructor
          · exact fun hadj => absurd hadj.symm (hnone i hi)
          · rintro ⟨-, h⟩
            exfalso
            exact Set.disjoint_left.mp dBD hb₂B (h ▸ hdD)
        · subst y
          constructor
          · exact fun hadj => absurd hadj.symm (hnoa₂ i hi)
          · rintro ⟨-, h⟩
            exfalso
            exact Set.disjoint_left.mp dAD ha₂A (h ▸ hdD)
      · intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst y
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hxd | hxb | hxa
        · subst x
          constructor
          · intro hadj
            exfalso
            exact aAD a₁ ha₁A d hdD hadj.symm
          · rintro ⟨h, -⟩
            exfalso
            exact Set.disjoint_left.mp dAD ha₂A (h ▸ hdD)
        · subst x
          constructor
          · intro hadj
            exfalso
            exact n02 hadj.symm
          · rintro ⟨h, -⟩
            exfalso
            exact ne23 h
        · subst x
          exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => e30⟩
    have hev := no_odd_hole hG.1.1 hhole
    simp only [List.length_append, List.length_cons, List.length_nil] at hev
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨n, hn⟩ := hev
    omega
  let Q : ℕ → Prop := fun i => ∃ hi : i < f.length, G.Adj b₂ (f[i]'hi)
  have hQ : ∃ i, Q i := hb₂F
  let i₀ : ℕ := Nat.find hQ
  obtain ⟨hi₀, hb₂i⟩ := Nat.find_spec hQ
  have hminb₂ : ∀ (j : ℕ) (hj : j < f.length), j < i₀ → ¬ G.Adj b₂ (f[j]'hj) := by
    intro j hj hji hadj
    have hle : i₀ ≤ j := Nat.find_min' hQ ⟨hj, hadj⟩
    omega
  have hi₀pos : 1 ≤ i₀ := by
    by_contra h
    have hi₀zero : i₀ = 0 := by omega
    have hb₂0 : G.Adj b₂ (f[0]'hfpos) := by
      simpa only [i₀, hi₀zero] using hb₂i
    have hf0minor := hfminor (f[0]'hfpos) (List.getElem_mem hfpos)
    have ha₁N : a₁ ∈ G.neighborSet (f[0]'hfpos) ∩ (A ∪ B ∪ C ∪ D) ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using ha₁P, hmA ha₁A⟩, Or.inl ha₁A⟩
    have hb₂N : b₂ ∈ G.neighborSet (f[0]'hfpos) ∩ (A ∪ B ∪ C ∪ D) ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using hb₂0.symm, hmB hb₂B⟩, Or.inl hb₂B⟩
    exact n02 (hf0minor.2.2 a₁ ha₁N b₂ hb₂N)
  have hmemtake : ∀ x ∈ f.take (i₀ + 1),
      ∃ (j : ℕ) (hj : j < f.length), j ≤ i₀ ∧ f[j]'hj = x := by
    intro x hx
    obtain ⟨j, hj, hji, hjx⟩ := mem_take_iff.mp hx
    exact ⟨j, hj, by omega, hjx⟩
  have hjump : ∀ d' ∈ D, i₀ = f.length - 1 ∧ G.Adj (f[f.length - 1]'(by omega)) d' := by
    intro d' hd'D
    obtain ⟨c', hc'C, hc'd'⟩ := exists_adj_of_mem_right dCD sCD hd'D
    let av : Fin 3 → V := ![a₁, a₂, c']
    let bv : Fin 3 → V := ![b₁, b₂, d']
    let Rv : Fin 3 → List V := ![[a₁, b₁], [a₂, b₂], [c', d']]
    let Kp : Set V := {v : V | v ∈ Rv 0} ∪ {v : V | v ∈ Rv 1} ∪ {v : V | v ∈ Rv 2}
    let Fp : Set V := {v : V | v ∈ f.take (i₀ + 1)}
    have ha₁c' : a₁ ≠ c' := by
      intro h
      exact Set.disjoint_left.mp dAC ha₁A (h ▸ hc'C)
    have ha₁d' : a₁ ≠ d' := by
      intro h
      exact Set.disjoint_left.mp dAD ha₁A (h ▸ hd'D)
    have hb₁c' : b₁ ≠ c' := by
      intro h
      exact Set.disjoint_left.mp dBC hb₁B (h ▸ hc'C)
    have hb₁d' : b₁ ≠ d' := by
      intro h
      exact Set.disjoint_left.mp dBD hb₁B (h ▸ hd'D)
    have ha₂c' : a₂ ≠ c' := by
      intro h
      exact Set.disjoint_left.mp dAC ha₂A (h ▸ hc'C)
    have ha₂d' : a₂ ≠ d' := by
      intro h
      exact Set.disjoint_left.mp dAD ha₂A (h ▸ hd'D)
    have hb₂c' : b₂ ≠ c' := by
      intro h
      exact Set.disjoint_left.mp dBC hb₂B (h ▸ hc'C)
    have hb₂d' : b₂ ≠ d' := by
      intro h
      exact Set.disjoint_left.mp dBD hb₂B (h ▸ hd'D)
    have hc'ne_d' : c' ≠ d' := by
      intro h
      exact Set.disjoint_left.mp dCD hc'C (h ▸ hd'D)
    have hcross12 : ∀ u ∈ [a₁, b₁], ∀ v ∈ [a₂, b₂],
        (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂)) := by
      intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · subst u; subst v; simp [e30.symm]
      · subst u; subst v; simp [n02, ne01, ne23]
      · subst u; subst v; simp [n13, ne01.symm, ne23.symm]
      · subst u; subst v; simp [e12]
    have hcross13 : ∀ u ∈ [a₁, b₁], ∀ v ∈ [c', d'],
        (G.Adj u v ↔ (u = a₁ ∧ v = c') ∨ (u = b₁ ∧ v = d')) := by
      intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · subst u; subst v
        simp [cAC a₁ ha₁A c' hc'C]
      · subst u; subst v
        simp [aAD a₁ ha₁A d' hd'D, ne01, hc'ne_d'.symm]
      · subst u; subst v
        simp [aBC b₁ hb₁B c' hc'C, ne01.symm, hc'ne_d']
      · subst u; subst v
        simp [cBD b₁ hb₁B d' hd'D]
    have hcross23 : ∀ u ∈ [a₂, b₂], ∀ v ∈ [c', d'],
        (G.Adj u v ↔ (u = a₂ ∧ v = c') ∨ (u = b₂ ∧ v = d')) := by
      intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · subst u; subst v
        simp [cAC a₂ ha₂A c' hc'C]
      · subst u; subst v
        simp [aAD a₂ ha₂A d' hd'D, ne23.symm, hc'ne_d'.symm]
      · subst u; subst v
        simp [aBC b₂ hb₂B c' hc'C, ne23, hc'ne_d']
      · subst u; subst v
        simp [cBD b₂ hb₂B d' hd'D]
    have hprism : FormPrism G av bv (Rv 0) (Rv 1) (Rv 2) := by
      exact formPrism_of_data (G := G)
        e30.symm (cAC a₁ ha₁A c' hc'C) (cAC a₂ ha₂A c' hc'C)
        e12 (cBD b₁ hb₁B d' hd'D) (cBD b₂ hb₂B d' hd'D)
        ne01 ne02 ha₁d'
        ne13.symm ne23.symm ha₂d'
        hb₁c'.symm hb₂c'.symm hc'ne_d'
        ⟨PathBasics.isPathList_pair e01, rfl, rfl⟩
        ⟨PathBasics.isPathList_pair e23.symm, rfl, rfl⟩
        ⟨PathBasics.isPathList_pair hc'd', rfl, rfl⟩
        hcross12 hcross13 hcross23
    have hKsub : Kp ⊆ A ∪ B ∪ C ∪ D := by
      intro x hx
      have hx' : ((x = a₁ ∨ x = b₁) ∨ (x = a₂ ∨ x = b₂)) ∨
          (x = c' ∨ x = d') := by
        simpa [Kp, Rv] using hx
      rcases hx' with (hAB | hAB') | hCD
      · rcases hAB with h | h
        · subst x; exact hmA ha₁A
        · subst x; exact hmB hb₁B
      · rcases hAB' with h | h
        · subst x; exact hmA ha₂A
        · subst x; exact hmB hb₂B
      · rcases hCD with h | h
        · subst x; exact hmC hc'C
        · subst x; exact hmD hd'D
    have hFpK : Fp ⊆ Kpᶜ := by
      intro x hx hxK
      exact hfout x (List.take_subset _ _ hx) (hKsub hxK)
    have hFpconn : ConnectedSet G Fp := by
      apply InducedPathExtraction.connectedSet_setOf_mem_of_isPathList
      exact PathBasics.isPathList_take hfpath (by omega)
    have hnoa₂att : a₂ ∉ attachments G Fp Kp := by
      rintro ⟨-, z, hz, haz⟩
      obtain ⟨j, hj, -, rfl⟩ := hmemtake z hz
      exact hnoa₂ j hj haz
    have ha₁att : a₁ ∈ attachments G Fp Kp := by
      refine ⟨?_, f[0]'hfpos, ?_, ha₁P.symm⟩
      · simp [Kp, Rv]
      · exact mem_take_iff.mpr ⟨0, hfpos, by omega, rfl⟩
    have hb₂att : b₂ ∈ attachments G Fp Kp := by
      refine ⟨?_, f[i₀]'hi₀, ?_, hb₂i⟩
      · simp [Kp, Rv]
      · exact mem_take_iff.mpr ⟨i₀, hi₀, by omega, rfl⟩
    have hnonlocal : ¬ LocalForPrism av bv (Rv 0) (Rv 1) (Rv 2)
        (attachments G Fp Kp) := by
      rintro (h | h | h | h | h)
      · have := h hb₂att
        simp [Rv, ne02.symm, ne12.symm] at this
      · have := h ha₁att
        simp [Rv, ne03, ne02] at this
      · have := h ha₁att
        have hA_C : a₁ ≠ c' := fun he => Set.disjoint_left.mp dAC ha₁A (he ▸ hc'C)
        have hA_D : a₁ ≠ d' := fun he => Set.disjoint_left.mp dAD ha₁A (he ▸ hd'D)
        simp [Rv, hA_C, hA_D] at this
      · have := h hb₂att
        have hB_A : b₂ ≠ a₁ := ne02.symm
        have hB_A2 : b₂ ≠ a₂ := ne23
        have hB_C : b₂ ≠ c' := fun he => Set.disjoint_left.mp dBC hb₂B (he ▸ hc'C)
        simp [av, hB_A, hB_A2, hB_C] at this
      · have := h ha₁att
        have hA_B1 : a₁ ≠ b₁ := ne01
        have hA_B2 : a₁ ≠ b₂ := ne02
        have hA_D : a₁ ≠ d' := fun he => Set.disjoint_left.mp dAD ha₁A (he ▸ hd'D)
        simp [bv, hA_B1, hA_B2, hA_D] at this
    have hnomaj : IsEvenPrism G av bv (Rv 0) (Rv 1) (Rv 2) →
        ∀ v ∈ Fp, ¬ MajorForPrism G av bv v := by
      intro _ v hv hmaj
      obtain ⟨j, hj, -, rfl⟩ := hmemtake v hv
      have hsub : (({av 0, av 1, av 2} : Set V) ∩ G.neighborSet (f[j]'hj)) ⊆ {a₁} := by
        intro x hx
        have hxtri : x = a₁ ∨ x = a₂ ∨ x = c' := by simpa [av] using hx.1
        rcases hxtri with h | h | h
        · simp [h]
        · subst x
          exact absurd hx.2 (by
            simpa [SimpleGraph.mem_neighborSet] using fun hadj => hnoa₂ j hj hadj.symm)
        · subst x
          exact absurd hx.2 (by
            simpa [SimpleGraph.mem_neighborSet] using fun hadj => hnoC c' hc'C j hj hadj.symm)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hone : ({a₁} : Set V).ncard = 1 := Set.ncard_singleton a₁
      have htwo : 2 ≤ (({av 0, av 1, av 2} : Set V) ∩
          G.neighborSet (f[j]'hj)).ncard := hmaj.1
      exact (by omega : False)
    have hexR : ∃ v ∈ attachments G Fp Kp, v ∈ Rv 2 := by
      by_contra hnone
      have hprefix : IsPathFrom G (f.take (i₀ + 1))
          (f[0]'hfpos) (f[i₀]'hi₀) := isPathFrom_take hfpath hi₀pos hi₀
      have htakeLen : (f.take (i₀ + 1)).length = i₀ + 1 :=
        List.length_take_of_le (by omega)
      have hnoR : ∀ x ∈ Rv 2, ∀ z ∈ f.take (i₀ + 1), ¬ G.Adj z x := by
        intro x hx z hz hzx
        apply hnone
        refine ⟨x, ⟨?_, z, hz, hzx.symm⟩, hx⟩
        change x ∈ {v : V | v ∈ Rv 0} ∪ {v : V | v ∈ Rv 1} ∪ {v : V | v ∈ Rv 2}
        exact Or.inr hx
      have hhole₂ : IsHoleList G ([a₁] ++ f.take (i₀ + 1) ++ [b₂, a₂]) := by
        refine isHoleList_three_blocks
          (P₀ := [a₁]) (P₁ := f.take (i₀ + 1)) (P₂ := [b₂, a₂])
          (s₀ := a₁) (t₀ := a₁) (s₁ := f[0]'hfpos) (t₁ := f[i₀]'hi₀)
          (s₂ := b₂) (t₂ := a₂)
          ⟨PathBasics.isPathList_singleton G a₁, rfl, rfl⟩ hprefix
          ⟨PathBasics.isPathList_pair e23, rfl, rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro x hx hx'
          simp only [List.mem_singleton] at hx
          subst x
          exact hfout a₁ (List.take_subset _ _ hx') (hmA ha₁A)
        · intro x hx hmem
          simp only [List.mem_singleton] at hx
          subst x
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h
          · exact ne02 h
          · exact ne03 h
        · intro x hx hmem
          apply hfout x (List.take_subset _ _ hx)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact hmB hb₂B
          · exact hmA ha₂A
        · intro x hx y hy
          simp only [List.mem_singleton] at hx
          subst x
          obtain ⟨j, hj, -, rfl⟩ := hmemtake y hy
          constructor
          · intro hadj
            have hj0 := huniqA j hj ⟨a₁, ha₁A, hadj⟩
            exact ⟨rfl, (getElem_eq_iff hfnd hj hfpos).mpr hj0⟩
          · rintro ⟨-, h⟩
            rw [h]
            exact ha₁P.symm
        · intro x hx y hy
          obtain ⟨j, hj, hji, rfl⟩ := hmemtake x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · constructor
            · intro hadj
              have hnlt : ¬ j < i₀ := fun hlt => hminb₂ j hj hlt hadj.symm
              have hji₀ : j = i₀ := by omega
              exact ⟨(getElem_eq_iff hfnd hj hi₀).mpr hji₀, rfl⟩
            · rintro ⟨h, -⟩
              rw [h]
              exact hb₂i.symm
          · constructor
            · exact fun hadj => absurd hadj.symm (hnoa₂ j hj)
            · rintro ⟨-, h⟩
              exact absurd h.symm ne23
        · intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst y
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · constructor
            · exact fun hadj => absurd hadj.symm n02
            · rintro ⟨h, -⟩
              exact absurd h ne23
          · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => e30⟩
        · simp only [List.length_cons, List.length_nil, htakeLen]
          omega
      have hreturn₃ : IsPathFrom G [b₂, d', c'] b₂ c' := by
        refine ⟨isPathList_triple ?_ (cBD b₂ hb₂B d' hd'D) hc'd'.symm
          (aBC b₂ hb₂B c' hc'C), rfl, rfl⟩
        simp [hb₂d', hb₂c', hc'ne_d'.symm]
      have hnoDprefix : ∀ z ∈ f.take (i₀ + 1), ¬ G.Adj z d' :=
        hnoR d' (by simp [Rv])
      have hnoCprefix : ∀ z ∈ f.take (i₀ + 1), ¬ G.Adj z c' :=
        hnoR c' (by simp [Rv])
      have hnoD'a₁ : ¬ G.Adj d' a₁ :=
        fun h => aAD a₁ ha₁A d' hd'D h.symm
      have hc'a₁ : G.Adj c' a₁ := (cAC a₁ ha₁A c' hc'C).symm
      have hhole₃ : IsHoleList G ([a₁] ++ f.take (i₀ + 1) ++ [b₂, d', c']) := by
        refine isHoleList_three_blocks
          (P₀ := [a₁]) (P₁ := f.take (i₀ + 1)) (P₂ := [b₂, d', c'])
          (s₀ := a₁) (t₀ := a₁) (s₁ := f[0]'hfpos) (t₁ := f[i₀]'hi₀)
          (s₂ := b₂) (t₂ := c')
          ⟨PathBasics.isPathList_singleton G a₁, rfl, rfl⟩ hprefix hreturn₃
          ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro x hx hx'
          simp only [List.mem_singleton] at hx
          subst x
          exact hfout a₁ (List.take_subset _ _ hx') (hmA ha₁A)
        · intro x hx hmem
          simp only [List.mem_singleton] at hx
          subst x
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h
          · exact ne02 h
          · exact ha₁d' h
          · exact ha₁c' h
        · intro x hx hmem
          apply hfout x (List.take_subset _ _ hx)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact hmB hb₂B
          · exact hmD hd'D
          · exact hmC hc'C
        · intro x hx y hy
          simp only [List.mem_singleton] at hx
          subst x
          obtain ⟨j, hj, -, rfl⟩ := hmemtake y hy
          constructor
          · intro hadj
            have hj0 := huniqA j hj ⟨a₁, ha₁A, hadj⟩
            exact ⟨rfl, (getElem_eq_iff hfnd hj hfpos).mpr hj0⟩
          · rintro ⟨-, h⟩
            rw [h]
            exact ha₁P.symm
        · intro x hx y hy
          obtain ⟨j, hj, hji, rfl⟩ := hmemtake x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · constructor
            · intro hadj
              have hnlt : ¬ j < i₀ := fun hlt => hminb₂ j hj hlt hadj.symm
              have hji₀ : j = i₀ := by omega
              exact ⟨(getElem_eq_iff hfnd hj hi₀).mpr hji₀, rfl⟩
            · rintro ⟨h, -⟩
              rw [h]
              exact hb₂i.symm
          · constructor
            · exact fun hadj => (hnoDprefix (f[j]'hj) hx hadj).elim
            · rintro ⟨-, h⟩
              exact absurd h.symm hb₂d'
          · constructor
            · exact fun hadj => (hnoCprefix (f[j]'hj) hx hadj).elim
            · rintro ⟨-, h⟩
              exact absurd h.symm hb₂c'
        · intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst y
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · constructor
            · exact fun hadj => absurd hadj.symm n02
            · rintro ⟨h, -⟩
              exact absurd h hb₂c'
          · constructor
            · exact fun hadj => (hnoD'a₁ hadj).elim
            · rintro ⟨h, -⟩
              exact absurd h.symm hc'ne_d'
          · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hc'a₁⟩
        · simp only [List.length_cons, List.length_nil, htakeLen]
          omega
      have heven₂ := no_odd_hole hG.1.1 hhole₂
      have heven₃ := no_odd_hole hG.1.1 hhole₃
      have hlen₂ : ([a₁] ++ f.take (i₀ + 1) ++ [b₂, a₂]).length = i₀ + 4 := by
        simp only [List.length_append, List.length_cons, List.length_nil, htakeLen]
        omega
      have hlen₃ : ([a₁] ++ f.take (i₀ + 1) ++ [b₂, d', c']).length = i₀ + 5 := by
        simp only [List.length_append, List.length_cons, List.length_nil, htakeLen]
        omega
      rw [hlen₂] at heven₂
      rw [hlen₃] at heven₃
      obtain ⟨m, hm⟩ := heven₂
      obtain ⟨n, hn⟩ := heven₃
      omega
    obtain ⟨v, ⟨hvK, z, hz, hvz⟩, hvR⟩ := hexR
    obtain ⟨j, hj, hji, rfl⟩ := hmemtake z hz
    have hvR' : v = c' ∨ v = d' := by simpa [Rv] using hvR
    rcases hvR' with hvc | hvd
    · subst v
      exact absurd hvz (hnoC c' hc'C j hj)
    · subst v
      have hjlast : j = f.length - 1 := huniqD j hj ⟨d', hd'D, hvz⟩
      have hiLast : i₀ = f.length - 1 := by omega
      refine ⟨hiLast, ?_⟩
      simpa [hjlast] using hvz.symm
  have hi₀last : i₀ = f.length - 1 := (hjump d hdD).1
  have hDcomp : ∀ d' ∈ D, G.Adj (f[f.length - 1]'(by omega)) d' :=
    fun d' hd' => (hjump d' hd').2
  obtain ⟨c, hcC, hcd⟩ := exists_adj_of_mem_right dCD sCD hdD
  have hlast : f.length - 1 < f.length := by omega
  have ha₁notf : a₁ ∉ f := by
    intro hmem
    exact hfout a₁ hmem (hmA ha₁A)
  have ha₁other : ∀ x ∈ f, x ≠ f[0]'hfpos → ¬ G.Adj a₁ x := by
    intro x hx hx0 hadj
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
    have hjzero : j = 0 := huniqA j hj ⟨a₁, ha₁A, hjx ▸ hadj⟩
    apply hx0
    exact hjx.symm.trans ((getElem_eq_iff hfnd hj hfpos).mpr hjzero)
  have hP₁ : IsPathFrom G (a₁ :: f) a₁ (f[f.length - 1]'hlast) := by
    exact PathAttach.isPathFrom_cons (isPathFrom_self hfpath hfpos) ha₁P.symm
      ha₁notf ha₁other
  have hP₂ : IsPathFrom G [a₂, b₂] a₂ b₂ :=
    ⟨PathBasics.isPathList_pair e23.symm, rfl, rfl⟩
  have hP₃ : IsPathFrom G [c, d] c d :=
    ⟨PathBasics.isPathList_pair hcd, rfl, rfl⟩
  have hb₂last : G.Adj (f[f.length - 1]'hlast) b₂ := by
    have helem : f[i₀]'hi₀ = f[f.length - 1]'hlast :=
      (getElem_eq_iff hfnd hi₀ hlast).mpr hi₀last
    rw [← helem]
    exact hb₂i.symm
  have hdlast : G.Adj (f[f.length - 1]'hlast) d :=
    ((hadjD (f.length - 1) hlast).mpr rfl).symm
  have hcross12long : ∀ u ∈ a₁ :: f, ∀ v ∈ [a₂, b₂],
      (G.Adj u v ↔
        (u = a₁ ∧ v = a₂) ∨ (u = f[f.length - 1]'hlast ∧ v = b₂)) := by
    intro u hu v hv
    simp only [List.mem_cons] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hu with hua₁ | huf
    · subst u
      rcases hv with hva₂ | hvb₂
      · subst v
        exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => e30.symm⟩
      · subst v
        constructor
        · exact fun hadj => absurd hadj n02
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h ne23
          · exact absurd h (hfne _ (List.getElem_mem hlast) a₁ (hmA ha₁A)).symm
    · obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp huf
      subst u
      rcases hv with hva₂ | hvb₂
      · subst v
        constructor
        · intro hadj
          exact (hnoa₂ j hj hadj.symm).elim
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h (hfne _ (List.getElem_mem hj) a₁ (hmA ha₁A))
          · exact absurd h.symm ne23
      · subst v
        constructor
        · intro hadj
          have hjnotlt : ¬ j < i₀ := fun hji => hminb₂ j hj hji hadj.symm
          have hjeq : j = f.length - 1 := by omega
          exact Or.inr ⟨(getElem_eq_iff hfnd hj hlast).mpr hjeq, rfl⟩
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact absurd h (hfne _ (List.getElem_mem hj) a₁ (hmA ha₁A))
          · rw [h]
            exact hb₂last
  have hcross13long : ∀ u ∈ a₁ :: f, ∀ v ∈ [c, d],
      (G.Adj u v ↔
        (u = a₁ ∧ v = c) ∨ (u = f[f.length - 1]'hlast ∧ v = d)) := by
    intro u hu v hv
    simp only [List.mem_cons] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hu with hua₁ | huf
    · subst u
      rcases hv with hvc | hvd
      · subst v
        exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => cAC a₁ ha₁A c hcC⟩
      · subst v
        constructor
        · exact fun hadj => absurd hadj (aAD a₁ ha₁A d hdD)
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h (fun he => Set.disjoint_left.mp dCD hcC (he ▸ hdD))
          · exact absurd h (hfne _ (List.getElem_mem hlast) a₁ (hmA ha₁A)).symm
    · obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp huf
      subst u
      rcases hv with hvc | hvd
      · subst v
        constructor
        · exact fun hadj => absurd hadj.symm (hnoC c hcC j hj)
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h (hfne _ (List.getElem_mem hj) a₁ (hmA ha₁A))
          · exact absurd h (fun he => Set.disjoint_left.mp dCD hcC (he ▸ hdD))
      · subst v
        constructor
        · intro hadj
          have hjeq : j = f.length - 1 := (hadjD j hj).mp hadj.symm
          exact Or.inr ⟨(getElem_eq_iff hfnd hj hlast).mpr hjeq, rfl⟩
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact absurd h (hfne _ (List.getElem_mem hj) a₁ (hmA ha₁A))
          · rw [h]
            exact hdlast
  have hcross23long : ∀ u ∈ [a₂, b₂], ∀ v ∈ [c, d],
      (G.Adj u v ↔ (u = a₂ ∧ v = c) ∨ (u = b₂ ∧ v = d)) := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with hua₂ | hub₂ <;> rcases hv with hvc | hvd
    · subst u; subst v
      simp [cAC a₂ ha₂A c hcC]
    · subst u; subst v
      have hcdne : c ≠ d := fun he => Set.disjoint_left.mp dCD hcC (he ▸ hdD)
      simp [aAD a₂ ha₂A d hdD, ne23.symm, hcdne.symm]
    · subst u; subst v
      have hcdne : c ≠ d := fun he => Set.disjoint_left.mp dCD hcC (he ▸ hdD)
      simp [aBC b₂ hb₂B c hcC, ne23, hcdne]
    · subst u; subst v
      simp [cBD b₂ hb₂B d hdD]
  have hprism : FormPrism G
      ![a₁, a₂, c] ![f[f.length - 1]'hlast, b₂, d]
      (a₁ :: f) [a₂, b₂] [c, d] := by
    refine formPrism_of_data
      e30.symm (cAC a₁ ha₁A c hcC) (cAC a₂ ha₂A c hcC)
      hb₂last (hDcomp d hdD) (cBD b₂ hb₂B d hdD)
      ?_ ne02 ?_ ?_ ne23.symm ?_ ?_ ?_ ?_
      hP₁ hP₂ hP₃ hcross12long hcross13long hcross23long
    · exact (hfne _ (List.getElem_mem hlast) a₁ (hmA ha₁A)).symm
    · intro he
      exact Set.disjoint_left.mp dAD ha₁A (he ▸ hdD)
    · exact (hfne _ (List.getElem_mem hlast) a₂ (hmA ha₂A)).symm
    · intro he
      exact Set.disjoint_left.mp dAD ha₂A (he ▸ hdD)
    · exact (hfne _ (List.getElem_mem hlast) c (hmC hcC)).symm
    · intro he
      exact Set.disjoint_left.mp dBC hb₂B (he ▸ hcC)
    · intro he
      exact Set.disjoint_left.mp dCD hcC (he ▸ hdD)
  have hlong : 1 < pathLength (a₁ :: f) := by
    simp only [pathLength, List.length_cons]
    omega
  exact hG.2.1 ⟨_, _, _, _, _, hprism, Or.inl hlong⟩

/-- PAPER (printed p. 88), claim (1). -/
theorem claim_one [Finite V]
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hX1 : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ B)
    (hX2 : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) : False := by
  have := Fintype.ofFinite V
  classical
  have hcfg_saved := hcfg
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube.1
  obtain ⟨hfpath, hk2, hfout, haA, hdD, hadjA, hadjD, huniqA, huniqD,
    hfminor, -, -⟩ := hcfg
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inr h)
  have hnoC : ∀ c ∈ C, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c (f[i]'hi) := by
    intro c hcC i hi hadj
    by_cases hilast : i + 1 < f.length
    · have hcatt : c ∈ attachments G {z : V | z ∈ f.dropLast}
          (A ∪ B ∪ C ∪ D) :=
        ⟨hmC hcC, f[i]'hi, getElem_mem_dropLast hi hilast, hadj⟩
      rcases hX1 hcatt with hcA | hcB
      · exact Set.disjoint_left.mp dAC hcA hcC
      · exact Set.disjoint_left.mp dBC hcB hcC
    · have hi1 : 1 ≤ i := by omega
      have hcatt : c ∈ attachments G {z : V | z ∈ f.tail}
          (A ∪ B ∪ C ∪ D) :=
        ⟨hmC hcC, f[i]'hi, getElem_mem_tail hi hi1, hadj⟩
      rcases hX2 hcatt with hcB | hcD
      · exact Set.disjoint_left.mp dBC hcB hcC
      · exact Set.disjoint_left.mp dCD hcC hcD
  rcases Nat.even_or_odd f.length with heven | hodd
  · exact claim_one_even hG hcube.1 hcfg_saved hnoC heven
  · by_cases hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x
    · exact claim_one_odd_Acomp hG hcube hcfg_saved hnoC hodd hAcomp
    · exact claim_one_odd_notAcomp hG hcube hcfg_saved hnoC hodd hAcomp

/-- A square whose two `A`-corners both see the first vertex of `f`, while neither
`B`-corner sees `f`, gives the long prism used at the start of paper claim (2). -/
theorem long_prism_of_square_front
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    {a₁ b₁ b₂ a₂ : V} (hsq : IsSquare G A B a₁ b₁ b₂ a₂)
    (ha₁f : G.Adj (f[0]'(by have := hcfg.len; omega)) a₁)
    (ha₂f : G.Adj (f[0]'(by have := hcfg.len; omega)) a₂)
    (hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj b (f[i]'hi)) : False := by
  have ha₁f_saved : G.Adj (f[0]'(by have := hcfg.len; omega)) a₁ := ha₁f
  have ha₂f_saved : G.Adj (f[0]'(by have := hcfg.len; omega)) a₂ := ha₂f
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  have hfpath := hcfg.path
  have hk2 := hcfg.len
  have hfout := hcfg.outside
  have haA := hcfg.memA
  have hdD := hcfg.memD
  have hadjA := hcfg.adjA
  have hadjD := hcfg.adjD
  have huniqA := hcfg.uniqA
  have huniqD := hcfg.uniqD
  have hfminor := hcfg.minor
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inr h))
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  have ha₁A : a₁ ∈ A := hsq.2.1
  have ha₂A : a₂ ∈ A := hsq.2.2.1
  have hb₁B : b₁ ∈ B := hsq.2.2.2.1
  have hb₂B : b₂ ∈ B := hsq.2.2.2.2
  obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13, ne23⟩ :=
    CubeMajorCoreContradiction.square_adj hsq
  have hP₃ : IsPathFrom G (f ++ [d]) (f[0]'hfpos) d := by
    refine PathGlue.glue_path (isPathFrom_self hfpath hfpos)
      ⟨PathBasics.isPathList_singleton G d, rfl, rfl⟩ ?_ ?_
    · intro x hx hmem
      simp only [List.mem_singleton] at hmem
      exact hfne x hx d (hmD hdD) hmem
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.mem_singleton] at hy
      subst y
      constructor
      · intro hadj
        exact ⟨(getElem_eq_iff hfnd hi (by omega)).mpr ((hadjD i hi).mp hadj.symm), rfl⟩
      · rintro ⟨h, -⟩
        exact ((hadjD i hi).mpr ((getElem_eq_iff hfnd hi (by omega)).mp h)).symm
  have hcross12 : ∀ u ∈ [a₁, b₁], ∀ v ∈ [a₂, b₂],
      (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂)) := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · subst u; subst v; simp [e30.symm]
    · subst u; subst v; simp [n02, ne01, ne23]
    · subst u; subst v; simp [n13, ne01.symm, ne23.symm]
    · subst u; subst v; simp [e12]
  have hcross13 : ∀ u ∈ [a₁, b₁], ∀ v ∈ f ++ [d],
      (G.Adj u v ↔ (u = a₁ ∧ v = f[0]'hfpos) ∨ (u = b₁ ∧ v = d)) := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases List.mem_append.mp hv with hvf | hvd
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvf
      rcases hu with hua | hub
      · subst u
        constructor
        · intro hadj
          have hi0 := huniqA i hi ⟨a₁, ha₁A, hadj⟩
          exact Or.inl ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr hi0⟩
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · rw [h]; exact ha₁f_saved.symm
          · exact absurd h ne01
      · subst u
        constructor
        · intro hadj
          exact (hnoB b₁ hb₁B i hi hadj).elim
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h ne01.symm
          · exact absurd h (hfne _ (List.getElem_mem hi) d (hmD hdD))
    · simp only [List.mem_singleton] at hvd
      subst v
      rcases hu with hua | hub
      · subst u
        constructor
        · intro hadj; exact (aAD a₁ ha₁A d hdD hadj).elim
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h.symm (hfne _ (List.getElem_mem hfpos) d (hmD hdD))
          · exact absurd h ne01
      · subst u
        exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => cBD b₁ hb₁B d hdD⟩
  have hcross23 : ∀ u ∈ [a₂, b₂], ∀ v ∈ f ++ [d],
      (G.Adj u v ↔ (u = a₂ ∧ v = f[0]'hfpos) ∨ (u = b₂ ∧ v = d)) := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases List.mem_append.mp hv with hvf | hvd
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvf
      rcases hu with hua | hub
      · subst u
        constructor
        · intro hadj
          have hi0 := huniqA i hi ⟨a₂, ha₂A, hadj⟩
          exact Or.inl ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr hi0⟩
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · rw [h]; exact ha₂f_saved.symm
          · exact absurd h ne23.symm
      · subst u
        constructor
        · intro hadj
          exact (hnoB b₂ hb₂B i hi hadj).elim
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h ne23
          · exact absurd h (hfne _ (List.getElem_mem hi) d (hmD hdD))
    · simp only [List.mem_singleton] at hvd
      subst v
      rcases hu with hua | hub
      · subst u
        constructor
        · intro hadj; exact (aAD a₂ ha₂A d hdD hadj).elim
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h.symm (hfne _ (List.getElem_mem hfpos) d (hmD hdD))
          · exact absurd h ne23.symm
      · subst u
        exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => cBD b₂ hb₂B d hdD⟩
  have hprism : FormPrism G ![a₁, a₂, f[0]'hfpos] ![b₁, b₂, d]
      [a₁, b₁] [a₂, b₂] (f ++ [d]) := by
    refine formPrism_of_data e30.symm ha₁f_saved.symm ha₂f_saved.symm
      e12 (cBD b₁ hb₁B d hdD) (cBD b₂ hb₂B d hdD)
      ne01 ne02 (by intro h; exact Set.disjoint_left.mp dAD ha₁A (h ▸ hdD))
      ne13.symm ne23.symm (by intro h; exact Set.disjoint_left.mp dAD ha₂A (h ▸ hdD))
      (hfne _ (List.getElem_mem hfpos) b₁ (hmB hb₁B))
      (hfne _ (List.getElem_mem hfpos) b₂ (hmB hb₂B))
      (hfne _ (List.getElem_mem hfpos) d (hmD hdD))
      ⟨PathBasics.isPathList_pair e01, rfl, rfl⟩
      ⟨PathBasics.isPathList_pair e23.symm, rfl, rfl⟩ hP₃
      hcross12 hcross13 hcross23
  have hlong : 1 < pathLength (f ++ [d]) := by
    simp only [pathLength, List.length_append, List.length_cons, List.length_nil]
    omega
  exact hG.2.1 ⟨_, _, _, _, _, hprism, Or.inr (Or.inr hlong)⟩

/-- PAPER (printed p. 89), claim (2). -/
theorem claim_two [Finite V]
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hX1 : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ C)
    (hX2 : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ C ∪ D) : False := by
  have := Fintype.ofFinite V
  classical
  have hcfg_saved := hcfg
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube.1
  obtain ⟨hfpath, hk2, hfout, haA, hdD, hadjA, hadjD, huniqA, huniqD,
    hfminor, -, -⟩ := hcfg
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inr h))
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  have hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj b (f[i]'hi) := by
    intro b hbB i hi hadj
    by_cases hilast : i + 1 < f.length
    · have hbatt : b ∈ attachments G {z : V | z ∈ f.dropLast}
          (A ∪ B ∪ C ∪ D) :=
        ⟨hmB hbB, f[i]'hi, getElem_mem_dropLast hi hilast, hadj⟩
      rcases hX1 hbatt with hbA | hbC
      · exact Set.disjoint_left.mp dAB hbA hbB
      · exact Set.disjoint_left.mp dBC hbB hbC
    · have hi1 : 1 ≤ i := by omega
      have hbatt : b ∈ attachments G {z : V | z ∈ f.tail}
          (A ∪ B ∪ C ∪ D) :=
        ⟨hmB hbB, f[i]'hi, getElem_mem_tail hi hi1, hadj⟩
      rcases hX2 hbatt with hbC | hbD
      · exact Set.disjoint_left.mp dBC hbB hbC
      · exact Set.disjoint_left.mp dBD hbB hbD
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left sAB haA
  have ha₂A : a₂ ∈ A := hsq.2.2.1
  have hb₁B : b₁ ∈ B := hsq.2.2.2.1
  have hb₂B : b₂ ∈ B := hsq.2.2.2.2
  obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13, ne23⟩ :=
    CubeMajorCoreContradiction.square_adj hsq
  have haf : G.Adj (f[0]'hfpos) a := ((hadjA 0 hfpos).mpr rfl).symm
  by_cases ha₂f : G.Adj (f[0]'hfpos) a₂
  · exact long_prism_of_square_front hG hcube.1 hcfg_saved hsq haf ha₂f hnoB
  · have hnoa₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj a₂ (f[i]'hi) := by
      intro i hi hadj
      have hi0 := huniqA i hi ⟨a₂, ha₂A, hadj⟩
      have helem : f[i]'hi = f[0]'hfpos := (getElem_eq_iff hfnd hi hfpos).mpr hi0
      exact ha₂f (helem ▸ hadj.symm)
    have hP₃ : IsPathFrom G (f ++ [d]) (f[0]'hfpos) d := by
      refine PathGlue.glue_path (isPathFrom_self hfpath hfpos)
        ⟨PathBasics.isPathList_singleton G d, rfl, rfl⟩ ?_ ?_
      · intro x hx hmem
        simp only [List.mem_singleton] at hmem
        exact hfne x hx d (hmD hdD) hmem
      · intro x hx y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        simp only [List.mem_singleton] at hy
        subst y
        constructor
        · intro hadj
          exact ⟨(getElem_eq_iff hfnd hi (by omega)).mpr ((hadjD i hi).mp hadj.symm), rfl⟩
        · rintro ⟨h, -⟩
          exact ((hadjD i hi).mpr ((getElem_eq_iff hfnd hi (by omega)).mp h)).symm
    have hlink : VertexLinkedOntoTriangle G a b₁ b₂ d [b₁] [a₂, b₂] (f ++ [d]) := by
      refine ⟨⟨PathBasics.isPathList_singleton G b₁, PathBasics.isPathList_pair e23.symm,
          hP₃.1⟩, ⟨?_, ?_, ?_⟩,
        ⟨Or.inl rfl, Or.inr rfl, Or.inr hP₃.2.2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · intro x hx hmem
        simp only [List.mem_singleton] at hx
        subst x
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h
        · exact ne13 h
        · exact ne12 h
      · intro x hx hmem
        simp only [List.mem_singleton] at hx
        subst x
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hfne _ hmem b₁ (hmB hb₁B) rfl
        · simp only [List.mem_singleton] at hmem
          exact Set.disjoint_left.mp dBD hb₁B (hmem ▸ hdD)
      · intro x hx hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases List.mem_append.mp hmem with hmem | hmem
        · rcases hx with h | h
          · subst x; exact hfne _ hmem a₂ (hmA ha₂A) rfl
          · subst x; exact hfne _ hmem b₂ (hmB hb₂B) rfl
        · have hxd : x = d := by simpa using hmem
          rcases hx with h | h
          · exact Set.disjoint_left.mp dAD ha₂A ((h.symm.trans hxd) ▸ hdD)
          · exact Set.disjoint_left.mp dBD hb₂B ((h.symm.trans hxd) ▸ hdD)
      · intro x hx y hy
        simp only [List.mem_singleton] at hx
        subst x
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with h | h
        · subst y
          simp [n13, ne23.symm]
        · subst y
          exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => e12⟩
      · intro x hx y hy
        simp only [List.mem_singleton] at hx
        subst x
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
          constructor
          · intro hadj; exact (hnoB b₁ hb₁B i hi hadj).elim
          · rintro ⟨-, h⟩
            exact absurd h (hfne _ (List.getElem_mem hi) d (hmD hdD))
        · simp only [List.mem_singleton] at hy
          subst y
          exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => cBD b₁ hb₁B d hdD⟩
      · intro x hx y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
          rcases hx with h | h
          · subst x
            constructor
            · intro hadj; exact (hnoa₂ i hi hadj).elim
            · rintro ⟨-, h⟩
              exact absurd h (hfne _ (List.getElem_mem hi) d (hmD hdD))
          · subst x
            constructor
            · intro hadj; exact (hnoB b₂ hb₂B i hi hadj).elim
            · rintro ⟨-, h⟩
              exact absurd h (hfne _ (List.getElem_mem hi) d (hmD hdD))
        · simp only [List.mem_singleton] at hy
          subst y
          rcases hx with h | h
          · subst x
            constructor
            · intro hadj; exact (aAD a₂ ha₂A d hdD hadj).elim
            · rintro ⟨h, -⟩
              exact absurd h ne23.symm
          · subst x
            exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => cBD b₂ hb₂B d hdD⟩
      · exact ⟨b₁, by simp, e01⟩
      · exact ⟨a₂, by simp, e30.symm⟩
      · exact ⟨f[0]'hfpos, List.mem_append_left _ (List.getElem_mem hfpos),
          (hadjA 0 hfpos).mpr rfl⟩
    have h24 := PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_4 G hG.1.1 a b₁ b₂ d
      ⟨_, _, _, hlink⟩
    rcases h24 with ⟨-, hab₂⟩ | ⟨-, had⟩ | ⟨hab₂, -⟩
    · exact n02 hab₂
    · exact aAD a haA d hdD had
    · exact n02 hab₂

end PaperLib.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainmentCore
end
