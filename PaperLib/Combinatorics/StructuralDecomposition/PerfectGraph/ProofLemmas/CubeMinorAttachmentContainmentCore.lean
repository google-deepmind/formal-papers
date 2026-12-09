/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainmentCorePart2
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
Part 3 of the 3 files that make up the module `CubeMinorAttachmentContainmentCore`
(under `PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas`),
which is split to keep each file short. It continues `CubeMinorAttachmentContainmentCorePart2`.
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

/-- PAPER (printed p. 89), claim (3). -/
theorem claim_three [Finite V]
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hX1sub : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ B)
    (hX2sub : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ C ∪ D) : False := by
  have := Fintype.ofFinite V
  classical
  have hcfg_saved := hcfg
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube.1
  obtain ⟨hfpath, hk2, hfout, haA, hdD, hadjA, hadjD, huniqA, huniqD,
    hfminor, -, -⟩ := hcfg
  have hfpos : 0 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  let K : Set V := A ∪ B ∪ C ∪ D
  let X1 : Set V := attachments G {z : V | z ∈ f.dropLast} K
  let X2 : Set V := attachments G {z : V | z ∈ f.tail} K
  have hX1sub' : X1 ⊆ A ∪ B := by simpa [X1, K] using hX1sub
  have hX2sub' : X2 ⊆ C ∪ D := by simpa [X2, K] using hX2sub
  have hmA : ∀ {u : V}, u ∈ A → u ∈ K := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ K := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ K := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {u : V}, u ∈ D → u ∈ K := fun h => Or.inr h
  have hfne : ∀ z ∈ f, ∀ w, w ∈ K → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  have hABCD : Disjoint (A ∪ B) (C ∪ D) := by
    rw [Set.disjoint_left]
    rintro x (hxA | hxB) (hxC | hxD)
    · exact Set.disjoint_left.mp dAC hxA hxC
    · exact Set.disjoint_left.mp dAD hxA hxD
    · exact Set.disjoint_left.mp dBC hxB hxC
    · exact Set.disjoint_left.mp dBD hxB hxD
  have hXdisj : Disjoint X1 X2 := Set.disjoint_of_subset hX1sub' hX2sub' hABCD
  have hX1index : ∀ x ∈ X1, ∀ (i : ℕ) (hi : i < f.length),
      G.Adj x (f[i]'hi) → i = 0 := by
    intro x hx i hi hadj
    by_contra hi0
    have hi1 : 1 ≤ i := by omega
    have hx2 : x ∈ X2 := by
      exact ⟨hx.1, f[i]'hi, getElem_mem_tail hi hi1, hadj⟩
    exact Set.disjoint_left.mp hXdisj hx hx2
  have hX2index : ∀ x ∈ X2, ∀ (i : ℕ) (hi : i < f.length),
      G.Adj x (f[i]'hi) → i = f.length - 1 := by
    intro x hx i hi hadj
    by_contra hilast
    have hin : i + 1 < f.length := by omega
    have hx1 : x ∈ X1 := by
      exact ⟨hx.1, f[i]'hi, getElem_mem_dropLast hi hin, hadj⟩
    exact Set.disjoint_left.mp hXdisj hx1 hx
  have hX1adj0 : ∀ x ∈ X1, G.Adj x (f[0]'hfpos) := by
    intro x hx
    have hx_saved := hx
    obtain ⟨-, z, hz, hxz⟩ := hx
    obtain ⟨i, hi, hiend, hiz⟩ := mem_dropLast_iff.mp hz
    have hxi : G.Adj x (f[i]'hi) := hiz.symm ▸ hxz
    have hi0 := hX1index x hx_saved i hi hxi
    have helem : f[i]'hi = f[0]'hfpos := (getElem_eq_iff hfnd hi hfpos).mpr hi0
    exact helem ▸ hxi
  have hX2adjlast : ∀ x ∈ X2, G.Adj x (f[f.length - 1]'hlast) := by
    intro x hx
    have hx_saved := hx
    obtain ⟨-, z, hz, hxz⟩ := hx
    obtain ⟨i, hi, hi1, hiz⟩ := mem_tail_iff.mp hz
    have hxi : G.Adj x (f[i]'hi) := hiz.symm ▸ hxz
    have hilast := hX2index x hx_saved i hi hxi
    have helem : f[i]'hi = f[f.length - 1]'hlast :=
      (getElem_eq_iff hfnd hi hlast).mpr hilast
    exact helem ▸ hxi
  have haX1 : a ∈ X1 := by
    exact ⟨hmA haA, f[0]'hfpos, getElem_mem_dropLast hfpos (by omega),
      (hadjA 0 hfpos).mpr rfl⟩
  have hdX2 : d ∈ X2 := by
    exact ⟨hmD hdD, f[f.length - 1]'hlast, getElem_mem_tail hlast (by omega),
      (hadjD (f.length - 1) hlast).mpr rfl⟩
  have hnotX2BD : ¬ X2 ⊆ B ∪ D := by
    intro h
    exact claim_one hG hcube hcfg_saved hX1sub (by simpa [X2, K] using h)
  rw [Set.not_subset] at hnotX2BD
  obtain ⟨c₀, hc₀X2, hc₀not⟩ := hnotX2BD
  have hc₀C : c₀ ∈ C := by
    rcases hX2sub' hc₀X2 with hc | hd
    · exact hc
    · exact absurd (Or.inr hd) hc₀not
  have hnotX1AC : ¬ X1 ⊆ A ∪ C := by
    intro h
    exact claim_two hG hcube hcfg_saved (by simpa [X1, K] using h) hX2sub
  rw [Set.not_subset] at hnotX1AC
  obtain ⟨b₀, hb₀X1, hb₀not⟩ := hnotX1AC
  have hb₀B : b₀ ∈ B := by
    rcases hX1sub' hb₀X1 with ha | hb
    · exact absurd (Or.inl ha) hb₀not
    · exact hb
  have hfirstHole : IsHoleList G ([a] ++ f ++ [c₀]) := by
    refine isHoleList_three_blocks
      (P₀ := [a]) (P₁ := f) (P₂ := [c₀])
      (s₀ := a) (t₀ := a) (s₁ := f[0]'hfpos) (t₁ := f[f.length - 1]'hlast)
      (s₂ := c₀) (t₂ := c₀)
      ⟨PathBasics.isPathList_singleton G a, rfl, rfl⟩
      (isPathFrom_self hfpath hfpos)
      ⟨PathBasics.isPathList_singleton G c₀, rfl, rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_ (by simp; omega)
    · intro x hx hx'
      simp only [List.mem_singleton] at hx
      subst x
      exact hfout _ hx' (show a ∈ A ∪ B ∪ C ∪ D from Or.inl (Or.inl (Or.inl haA)))
    · intro x hx hmem
      have hxa : x = a := by simpa using hx
      have hxc : x = c₀ := by simpa using hmem
      exact Set.disjoint_left.mp dAC haA ((hxa.symm.trans hxc) ▸ hc₀C)
    · intro x hx hmem
      have hxc : x = c₀ := by simpa using hmem
      exact hfne x hx c₀ (hmC hc₀C) hxc
    · intro x hx y hy
      simp only [List.mem_singleton] at hx
      subst x
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      rw [hadjA i hi]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨-, h⟩; exact (getElem_eq_iff hfnd hi hfpos).mp h
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.mem_singleton] at hy
      subst y
      constructor
      · intro hadj
        have hilast := hX2index c₀ hc₀X2 i hi hadj.symm
        exact ⟨(getElem_eq_iff hfnd hi hlast).mpr hilast, rfl⟩
      · rintro ⟨h, -⟩
        rw [h]
        exact (hX2adjlast c₀ hc₀X2).symm
    · intro x hx y hy
      simp only [List.mem_singleton] at hx hy
      subst x; subst y
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => (cAC a haA c₀ hc₀C).symm⟩
  have hfeven : Even f.length := by
    have hev := no_odd_hole hG.1.1 hfirstHole
    simp only [List.length_append, List.length_cons, List.length_nil] at hev
    obtain ⟨n, hn⟩ := hev
    refine ⟨n - 1, ?_⟩
    omega
  have hAout : (A \ X1).Nonempty := by
    obtain ⟨a', ha'A, ha'b₀⟩ := exists_not_adj_left sAB hb₀B
    refine ⟨a', ha'A, ?_⟩
    intro ha'X1
    have hf0minor := hfminor (f[0]'hfpos) (List.getElem_mem hfpos)
    have ha'N : a' ∈ G.neighborSet (f[0]'hfpos) ∩ K ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX1adj0 a' ha'X1).symm, hmA ha'A⟩,
        Or.inl ha'A⟩
    have hbN : b₀ ∈ G.neighborSet (f[0]'hfpos) ∩ K ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX1adj0 b₀ hb₀X1).symm, hmB hb₀B⟩,
        Or.inl hb₀B⟩
    exact ha'b₀ (hf0minor.2.2 a' ha'N b₀ hbN).symm
  have hBout : (B \ X1).Nonempty := by
    obtain ⟨b', hb'B, hab'⟩ := exists_not_adj_right sAB haA
    refine ⟨b', hb'B, ?_⟩
    intro hb'X1
    have hf0minor := hfminor (f[0]'hfpos) (List.getElem_mem hfpos)
    have haN : a ∈ G.neighborSet (f[0]'hfpos) ∩ K ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX1adj0 a haX1).symm, hmA haA⟩,
        Or.inl haA⟩
    have hbN : b' ∈ G.neighborSet (f[0]'hfpos) ∩ K ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX1adj0 b' hb'X1).symm, hmB hb'B⟩,
        Or.inl hb'B⟩
    exact hab' (hf0minor.2.2 a haN b' hbN)
  have hCout : (C \ X2).Nonempty := by
    obtain ⟨c', hc'C, hc'd⟩ := exists_not_adj_of_mem_right sCD hdD
    refine ⟨c', hc'C, ?_⟩
    intro hc'X2
    have hlastminor := hfminor (f[f.length - 1]'hlast) (List.getElem_mem hlast)
    have hcN : c' ∈ G.neighborSet (f[f.length - 1]'hlast) ∩ K ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX2adjlast c' hc'X2).symm, hmC hc'C⟩,
        Or.inr hc'C⟩
    have hdN : d ∈ G.neighborSet (f[f.length - 1]'hlast) ∩ K ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX2adjlast d hdX2).symm, hmD hdD⟩,
        Or.inr hdD⟩
    exact hc'd (hlastminor.2.2 c' hcN d hdN)
  have hDout : (D \ X2).Nonempty := by
    obtain ⟨d', hd'D, hc₀d'⟩ := exists_not_adj_of_mem_left sCD hc₀C
    refine ⟨d', hd'D, ?_⟩
    intro hd'X2
    have hlastminor := hfminor (f[f.length - 1]'hlast) (List.getElem_mem hlast)
    have hcN : c₀ ∈ G.neighborSet (f[f.length - 1]'hlast) ∩ K ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX2adjlast c₀ hc₀X2).symm, hmC hc₀C⟩,
        Or.inr hc₀C⟩
    have hdN : d' ∈ G.neighborSet (f[f.length - 1]'hlast) ∩ K ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX2adjlast d' hd'X2).symm, hmD hd'D⟩,
        Or.inr hd'D⟩
    exact hc₀d' (hlastminor.2.2 c₀ hcN d' hdN)
  obtain ⟨a₁, b₁, b₂, a₂, habsq, ha₁X1, ha₂notX1⟩ :=
    exists_square_cross_left sAB X1 ⟨a, haA, haX1⟩ hAout
  obtain ⟨c₁, d₁, d₂, c₂, hcdsq, hd₁X2, hd₂notX2⟩ :=
    exists_square_cross_right sCD X2 ⟨d, hdD, hdX2⟩ hDout
  have ha₁A : a₁ ∈ A := habsq.2.1
  have ha₂A : a₂ ∈ A := habsq.2.2.1
  have hb₁B : b₁ ∈ B := habsq.2.2.2.1
  have hb₂B : b₂ ∈ B := habsq.2.2.2.2
  have hc₁C : c₁ ∈ C := hcdsq.2.1
  have hc₂C : c₂ ∈ C := hcdsq.2.2.1
  have hd₁D : d₁ ∈ D := hcdsq.2.2.2.1
  have hd₂D : d₂ ∈ D := hcdsq.2.2.2.2
  obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13, ne23⟩ :=
    CubeMajorCoreContradiction.square_adj habsq
  obtain ⟨q01, q12, q23, q30, qn02, qn13, qne01, qne02, qne03, qne12, qne13,
    qne23⟩ := CubeMajorCoreContradiction.square_adj hcdsq
  have ha₁X1' : a₁ ∈ X1 := ha₁X1
  have hd₁X2' : d₁ ∈ X2 := hd₁X2
  have hf0b₂ : ¬ G.Adj (f[0]'hfpos) b₂ := by
    intro hadj
    have hb₂X1 : b₂ ∈ X1 :=
      ⟨hmB hb₂B, f[0]'hfpos, getElem_mem_dropLast hfpos (by omega), hadj.symm⟩
    have hf0minor := hfminor (f[0]'hfpos) (List.getElem_mem hfpos)
    have haN : a₁ ∈ G.neighborSet (f[0]'hfpos) ∩ K ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX1adj0 a₁ ha₁X1').symm, hmA ha₁A⟩,
        Or.inl ha₁A⟩
    have hbN : b₂ ∈ G.neighborSet (f[0]'hfpos) ∩ K ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using hadj, hmB hb₂B⟩, Or.inl hb₂B⟩
    exact n02 (hf0minor.2.2 a₁ haN b₂ hbN)
  have hlastc₁ : ¬ G.Adj (f[f.length - 1]'hlast) c₁ := by
    intro hadj
    have hc₁X2 : c₁ ∈ X2 :=
      ⟨hmC hc₁C, f[f.length - 1]'hlast, getElem_mem_tail hlast (by omega), hadj.symm⟩
    have hlastminor := hfminor (f[f.length - 1]'hlast) (List.getElem_mem hlast)
    have hcN : c₁ ∈ G.neighborSet (f[f.length - 1]'hlast) ∩ K ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using hadj, hmC hc₁C⟩, Or.inr hc₁C⟩
    have hdN : d₁ ∈ G.neighborSet (f[f.length - 1]'hlast) ∩ K ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using (hX2adjlast d₁ hd₁X2').symm, hmD hd₁D⟩,
        Or.inr hd₁D⟩
    exact not_adj_of_compl_adj q01 (hlastminor.2.2 c₁ hcN d₁ hdN)
  have hd₂c₁ : G.Adj d₂ c₁ :=
    (adj_of_not_compl_adj qne02 qn02).symm
  have hreturn : IsPathFrom G [d₁, b₂, d₂, c₁] d₁ c₁ := by
    refine ⟨PathGlue.isPathList_four
      (FiveHoleBasics.nodup_four
        (fun h => Set.disjoint_left.mp dBD hb₂B (h.symm ▸ hd₁D))
        qne12 qne01.symm
        (fun h => Set.disjoint_left.mp dBD hb₂B (h ▸ hd₂D))
        (fun h => Set.disjoint_left.mp dBC hb₂B (h ▸ hc₁C)) qne02.symm)
      (cBD b₂ hb₂B d₁ hd₁D).symm (cBD b₂ hb₂B d₂ hd₂D) hd₂c₁
      (not_adj_of_compl_adj q12)
      (fun h => not_adj_of_compl_adj q01 h.symm)
      (aBC b₂ hb₂B c₁ hc₁C), rfl, rfl⟩
  have hnob₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj (f[i]'hi) b₂ := by
    intro i hi hadj
    by_cases hin : i + 1 < f.length
    · have hbX1 : b₂ ∈ X1 :=
        ⟨hmB hb₂B, f[i]'hi, getElem_mem_dropLast hi hin, hadj.symm⟩
      have hi0 := hX1index b₂ hbX1 i hi hadj.symm
      have helem : f[i]'hi = f[0]'hfpos := (getElem_eq_iff hfnd hi hfpos).mpr hi0
      exact hf0b₂ (helem ▸ hadj)
    · have hi1 : 1 ≤ i := by omega
      have hbX2 : b₂ ∈ X2 :=
        ⟨hmB hb₂B, f[i]'hi, getElem_mem_tail hi hi1, hadj.symm⟩
      rcases hX2sub' hbX2 with hbC | hbD
      · exact Set.disjoint_left.mp dBC hb₂B hbC
      · exact Set.disjoint_left.mp dBD hb₂B hbD
  have hnod₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj (f[i]'hi) d₂ := by
    intro i hi hadj
    by_cases hi0 : i = 0
    · subst i
      have hdX1 : d₂ ∈ X1 :=
        ⟨hmD hd₂D, f[0]'hfpos, getElem_mem_dropLast hfpos (by omega), hadj.symm⟩
      rcases hX1sub' hdX1 with hdA | hdB
      · exact Set.disjoint_left.mp dAD hdA hd₂D
      · exact Set.disjoint_left.mp dBD hdB hd₂D
    · have hi1 : 1 ≤ i := by omega
      exact hd₂notX2 ⟨hmD hd₂D, f[i]'hi, getElem_mem_tail hi hi1, hadj.symm⟩
  have hnoc₁ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj (f[i]'hi) c₁ := by
    intro i hi hadj
    by_cases hin : i + 1 < f.length
    · have hcX1 : c₁ ∈ X1 :=
        ⟨hmC hc₁C, f[i]'hi, getElem_mem_dropLast hi hin, hadj.symm⟩
      rcases hX1sub' hcX1 with hcA | hcB
      · exact Set.disjoint_left.mp dAC hcA hc₁C
      · exact Set.disjoint_left.mp dBC hcB hc₁C
    · have hieq : i = f.length - 1 := by omega
      have helem : f[i]'hi = f[f.length - 1]'hlast :=
        (getElem_eq_iff hfnd hi hlast).mpr hieq
      exact hlastc₁ (helem ▸ hadj)
  have hfinalHole : IsHoleList G ([a₁] ++ f ++ [d₁, b₂, d₂, c₁]) := by
    refine isHoleList_three_blocks
      (P₀ := [a₁]) (P₁ := f) (P₂ := [d₁, b₂, d₂, c₁])
      (s₀ := a₁) (t₀ := a₁) (s₁ := f[0]'hfpos) (t₁ := f[f.length - 1]'hlast)
      (s₂ := d₁) (t₂ := c₁)
      ⟨PathBasics.isPathList_singleton G a₁, rfl, rfl⟩
      (isPathFrom_self hfpath hfpos) hreturn ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    · intro x hx hx'
      simp only [List.mem_singleton] at hx
      subst x
      exact hfout _ hx' (hmA ha₁A)
    · intro x hx hmem
      simp only [List.mem_singleton] at hx
      subst x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h
      · exact Set.disjoint_left.mp dAD ha₁A (h ▸ hd₁D)
      · exact Set.disjoint_left.mp dAB ha₁A (h ▸ hb₂B)
      · exact Set.disjoint_left.mp dAD ha₁A (h ▸ hd₂D)
      · exact Set.disjoint_left.mp dAC ha₁A (h ▸ hc₁C)
    · intro x hx hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h
      · exact hfne x hx d₁ (hmD hd₁D) h
      · exact hfne x hx b₂ (hmB hb₂B) h
      · exact hfne x hx d₂ (hmD hd₂D) h
      · exact hfne x hx c₁ (hmC hc₁C) h
    · intro x hx y hy
      simp only [List.mem_singleton] at hx
      subst x
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      constructor
      · intro hadj
        have hi0 := hX1index a₁ ha₁X1' i hi hadj
        exact ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr hi0⟩
      · rintro ⟨-, h⟩
        rw [h]
        exact hX1adj0 a₁ ha₁X1'
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h | h
      · subst y
        constructor
        · intro hadj
          have hilast := hX2index d₁ hd₁X2' i hi hadj.symm
          exact ⟨(getElem_eq_iff hfnd hi hlast).mpr hilast, rfl⟩
        · rintro ⟨h, -⟩
          rw [h]
          exact (hX2adjlast d₁ hd₁X2').symm
      · subst y
        exact ⟨fun hadj => (hnob₂ i hi hadj).elim,
          by rintro ⟨-, h⟩; exact (Set.disjoint_left.mp dBD hb₂B (h ▸ hd₁D)).elim⟩
      · subst y
        exact ⟨fun hadj => (hnod₂ i hi hadj).elim,
          by rintro ⟨-, h⟩; exact (qne12 h.symm).elim⟩
      · subst y
        exact ⟨fun hadj => (hnoc₁ i hi hadj).elim,
          by rintro ⟨-, h⟩; exact (qne01 h).elim⟩
    · intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst y
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h
      · subst x
        constructor
        · intro hadj; exact (aAD a₁ ha₁A d₁ hd₁D hadj.symm).elim
        · rintro ⟨h, -⟩; exact (qne01 h.symm).elim
      · subst x
        constructor
        · intro hadj; exact (n02 hadj.symm).elim
        · rintro ⟨h, -⟩; exact (Set.disjoint_left.mp dBC hb₂B (h ▸ hc₁C)).elim
      · subst x
        constructor
        · intro hadj; exact (aAD a₁ ha₁A d₂ hd₂D hadj.symm).elim
        · rintro ⟨h, -⟩; exact (qne02 h.symm).elim
      · subst x
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => (cAC a₁ ha₁A c₁ hc₁C).symm⟩
  have hevenFinal := no_odd_hole hG.1.1 hfinalHole
  simp only [List.length_append, List.length_cons, List.length_nil] at hevenFinal
  obtain ⟨m, hm⟩ := hfeven
  obtain ⟨n, hn⟩ := hevenFinal
  omega

/-- PAPER (printed pp. 89--90), claim (4). -/
theorem claim_four [Finite V]
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hX1sub : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ C)
    (hX2sub : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) : False := by
  have := Fintype.ofFinite V
  classical
  have hcfg_saved := hcfg
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube.1
  obtain ⟨hfpath, hk2, hfout, haA, hdD, hadjA, hadjD, huniqA, huniqD,
    hfminor, -, -⟩ := hcfg
  have hfpos : 0 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have hfnd : f.Nodup := hfpath.2.1
  let K : Set V := A ∪ B ∪ C ∪ D
  let X1 : Set V := attachments G {z : V | z ∈ f.dropLast} K
  let X2 : Set V := attachments G {z : V | z ∈ f.tail} K
  have hX1sub' : X1 ⊆ A ∪ C := by simpa [X1, K] using hX1sub
  have hX2sub' : X2 ⊆ B ∪ D := by simpa [X2, K] using hX2sub
  have hmA : ∀ {u : V}, u ∈ A → u ∈ K := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ K := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ K := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {u : V}, u ∈ D → u ∈ K := fun h => Or.inr h
  have hfne : ∀ z ∈ f, ∀ w, w ∈ K → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  have hACBD : Disjoint (A ∪ C) (B ∪ D) := by
    rw [Set.disjoint_left]
    rintro x (hxA | hxC) (hxB | hxD)
    · exact Set.disjoint_left.mp dAB hxA hxB
    · exact Set.disjoint_left.mp dAD hxA hxD
    · exact Set.disjoint_left.mp dBC hxB hxC
    · exact Set.disjoint_left.mp dCD hxC hxD
  have hXdisj : Disjoint X1 X2 := Set.disjoint_of_subset hX1sub' hX2sub' hACBD
  have hX1index : ∀ x ∈ X1, ∀ (i : ℕ) (hi : i < f.length),
      G.Adj x (f[i]'hi) → i = 0 := by
    intro x hx i hi hadj
    by_contra hi0
    have hi1 : 1 ≤ i := by omega
    have hx2 : x ∈ X2 := ⟨hx.1, f[i]'hi, getElem_mem_tail hi hi1, hadj⟩
    exact Set.disjoint_left.mp hXdisj hx hx2
  have hX2index : ∀ x ∈ X2, ∀ (i : ℕ) (hi : i < f.length),
      G.Adj x (f[i]'hi) → i = f.length - 1 := by
    intro x hx i hi hadj
    by_contra hilast
    have hin : i + 1 < f.length := by omega
    have hx1 : x ∈ X1 := ⟨hx.1, f[i]'hi, getElem_mem_dropLast hi hin, hadj⟩
    exact Set.disjoint_left.mp hXdisj hx1 hx
  have hX1adj0 : ∀ x ∈ X1, G.Adj x (f[0]'hfpos) := by
    intro x hx
    have hx_saved := hx
    obtain ⟨-, z, hz, hxz⟩ := hx
    obtain ⟨i, hi, hiend, hiz⟩ := mem_dropLast_iff.mp hz
    have hxi : G.Adj x (f[i]'hi) := hiz.symm ▸ hxz
    have hi0 := hX1index x hx_saved i hi hxi
    exact (getElem_eq_iff hfnd hi hfpos).mpr hi0 ▸ hxi
  have hX2adjlast : ∀ x ∈ X2, G.Adj x (f[f.length - 1]'hlast) := by
    intro x hx
    have hx_saved := hx
    obtain ⟨-, z, hz, hxz⟩ := hx
    obtain ⟨i, hi, hi1, hiz⟩ := mem_tail_iff.mp hz
    have hxi : G.Adj x (f[i]'hi) := hiz.symm ▸ hxz
    have hilast := hX2index x hx_saved i hi hxi
    exact (getElem_eq_iff hfnd hi hlast).mpr hilast ▸ hxi
  have haX1 : a ∈ X1 :=
    ⟨hmA haA, f[0]'hfpos, getElem_mem_dropLast hfpos (by omega),
      (hadjA 0 hfpos).mpr rfl⟩
  have hdX2 : d ∈ X2 :=
    ⟨hmD hdD, f[f.length - 1]'hlast, getElem_mem_tail hlast (by omega),
      (hadjD (f.length - 1) hlast).mpr rfl⟩
  have hnotX1AB : ¬ X1 ⊆ A ∪ B := by
    intro h
    exact claim_one hG hcube hcfg_saved (by simpa [X1, K] using h) hX2sub
  rw [Set.not_subset] at hnotX1AB
  obtain ⟨c₀, hc₀X1, hc₀not⟩ := hnotX1AB
  have hc₀C : c₀ ∈ C := by
    rcases hX1sub' hc₀X1 with ha | hc
    · exact absurd (Or.inl ha) hc₀not
    · exact hc
  have hnotX2CD : ¬ X2 ⊆ C ∪ D := by
    intro h
    exact claim_two hG hcube hcfg_saved hX1sub (by simpa [X2, K] using h)
  rw [Set.not_subset] at hnotX2CD
  obtain ⟨b₀, hb₀X2, hb₀not⟩ := hnotX2CD
  have hb₀B : b₀ ∈ B := by
    rcases hX2sub' hb₀X2 with hb | hd
    · exact hb
    · exact absurd (Or.inr hd) hb₀not
  rcases Nat.even_or_odd f.length with hfeven | hfodd
  · have hnoLeft : ∀ x ∈ A ∪ C, x ∉ X1 →
        ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj x (f[i]'hi) := by
      intro x hxside hxnot i hi hadj
      by_cases hin : i + 1 < f.length
      · exact hxnot ⟨hxside.elim hmA hmC, f[i]'hi, getElem_mem_dropLast hi hin, hadj⟩
      · have hi1 : 1 ≤ i := by omega
        have hx2 : x ∈ X2 :=
          ⟨hxside.elim hmA hmC, f[i]'hi, getElem_mem_tail hi hi1, hadj⟩
        rcases hxside with hxA | hxC <;> rcases hX2sub' hx2 with hxB | hxD
        · exact Set.disjoint_left.mp dAB hxA hxB
        · exact Set.disjoint_left.mp dAD hxA hxD
        · exact Set.disjoint_left.mp dBC hxB hxC
        · exact Set.disjoint_left.mp dCD hxC hxD
    have hnoRight : ∀ x ∈ B ∪ D, x ∉ X2 →
        ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj x (f[i]'hi) := by
      intro x hxside hxnot i hi hadj
      by_cases hi0 : i = 0
      · subst i
        have hx1 : x ∈ X1 :=
          ⟨hxside.elim hmB hmD, f[0]'hfpos, getElem_mem_dropLast hfpos (by omega), hadj⟩
        rcases hxside with hxB | hxD <;> rcases hX1sub' hx1 with hxA | hxC
        · exact Set.disjoint_left.mp dAB hxA hxB
        · exact Set.disjoint_left.mp dBC hxB hxC
        · exact Set.disjoint_left.mp dAD hxA hxD
        · exact Set.disjoint_left.mp dCD hxC hxD
      · have hi1 : 1 ≤ i := by omega
        exact hxnot ⟨hxside.elim hmB hmD, f[i]'hi, getElem_mem_tail hi hi1, hadj⟩
    have even_forbidden : ∀ (p q r : V), p ∈ X1 → q ∈ X2 → r ∈ K →
        (∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj r (f[i]'hi)) →
        G.Adj q r → G.Adj r p → ¬ G.Adj p q → False := by
      intro p q r hp hq hrK hrno hqr hrp hnpq
      have hpq : p ≠ q := fun h => Set.disjoint_left.mp hXdisj hp (h ▸ hq)
      have hpr : p ≠ r := hrp.ne.symm
      have hqrne : q ≠ r := hqr.ne
      have hreturn : IsPathFrom G [q, r] q r :=
        ⟨PathBasics.isPathList_pair hqr, rfl, rfl⟩
      have hhole : IsHoleList G ([p] ++ f ++ [q, r]) := by
        refine isHoleList_three_blocks
          (P₀ := [p]) (P₁ := f) (P₂ := [q, r])
          (s₀ := p) (t₀ := p) (s₁ := f[0]'hfpos) (t₁ := f[f.length - 1]'hlast)
          (s₂ := q) (t₂ := r)
          ⟨PathBasics.isPathList_singleton G p, rfl, rfl⟩
          (isPathFrom_self hfpath hfpos) hreturn ?_ ?_ ?_ ?_ ?_ ?_ (by simp; omega)
        · intro x hx hxf
          simp only [List.mem_singleton] at hx
          subst x; exact hfout _ hxf hp.1
        · intro x hx hmem
          have hxp : x = p := by simpa using hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hxq | hxr
          · exact hpq (hxp.symm.trans hxq)
          · exact hpr (hxp.symm.trans hxr)
        · intro x hxf hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hxq | hxr
          · exact hfne x hxf q hq.1 hxq
          · exact hfne x hxf r hrK hxr
        · intro x hx y hy
          simp only [List.mem_singleton] at hx
          subst x
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
          constructor
          · intro hadj
            exact ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr (hX1index p hp i hi hadj)⟩
          · rintro ⟨-, h⟩; rw [h]; exact hX1adj0 p hp
        · intro x hx y hy
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with hyq | hyr
          · subst y
            constructor
            · intro hadj
              exact ⟨(getElem_eq_iff hfnd hi hlast).mpr
                (hX2index q hq i hi hadj.symm), rfl⟩
            · rintro ⟨h, -⟩; rw [h]; exact (hX2adjlast q hq).symm
          · subst y
            constructor
            · intro hadj; exact (hrno i hi hadj.symm).elim
            · rintro ⟨-, h⟩; exact (hqrne h.symm).elim
        · intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst y
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hxq | hxr
          · subst x
            constructor
            · intro hadj; exact (hnpq hadj.symm).elim
            · rintro ⟨h, -⟩; exact (hqrne h).elim
          · subst x
            exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hrp⟩
      have hev := no_odd_hole hG.1.1 hhole
      simp only [List.length_append, List.length_cons, List.length_nil] at hev
      obtain ⟨m, hm⟩ := hfeven
      obtain ⟨n, hn⟩ := hev
      omega
    have hAin_Bout : Anticomplete G (A ∩ X1) (B \ X2) := by
      rintro x ⟨hxA, hxX⟩ y ⟨hyB, hyout⟩ hxy
      exact even_forbidden x d y hxX hdX2 (hmB hyB)
        (hnoRight y (Or.inl hyB) hyout) (cBD y hyB d hdD).symm hxy.symm
        (aAD x hxA d hdD)
    have hAout_Bin : Anticomplete G (A \ X1) (B ∩ X2) := by
      rintro x ⟨hxA, hxout⟩ y ⟨hyB, hyX⟩ hxy
      exact even_forbidden c₀ y x hc₀X1 hyX (hmA hxA)
        (hnoLeft x (Or.inl hxA) hxout) hxy.symm (cAC x hxA c₀ hc₀C)
        (fun h => aBC y hyB c₀ hc₀C h.symm)
    have hCin_Dout : Anticomplete G (C ∩ X1) (D \ X2) := by
      rintro x ⟨hxC, hxX⟩ y ⟨hyD, hyout⟩ hxy
      exact even_forbidden x b₀ y hxX hb₀X2 (hmD hyD)
        (hnoRight y (Or.inr hyD) hyout) (cBD b₀ hb₀B y hyD) hxy.symm
        (fun h => aBC b₀ hb₀B x hxC h.symm)
    have hCout_Din : Anticomplete G (C \ X1) (D ∩ X2) := by
      rintro x ⟨hxC, hxout⟩ y ⟨hyD, hyX⟩ hxy
      exact even_forbidden a y x haX1 hyX (hmC hxC)
        (hnoLeft x (Or.inr hxC) hxout) hxy.symm (cAC a haA x hxC).symm
        (aAD a haA y hyD)
    obtain ⟨b, hbB, hab⟩ := exists_adj_right sAB haA
    have hbX2 : b ∈ X2 := by
      by_contra hbnot
      exact hAin_Bout a ⟨haA, haX1⟩ b ⟨hbB, hbnot⟩ hab
    obtain ⟨d', hd'D, hc₀d'⟩ := exists_adj_of_mem_left dCD sCD hc₀C
    have hd'X2 : d' ∈ X2 := by
      by_contra hd'not
      exact hCin_Dout c₀ ⟨hc₀C, hc₀X1⟩ d' ⟨hd'D, hd'not⟩ hc₀d'
    have hcross12 : ∀ u ∈ [a, b], ∀ v ∈ [c₀, d'],
        (G.Adj u v ↔ (u = a ∧ v = c₀) ∨ (u = b ∧ v = d')) := by
      intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · subst u; subst v; simp [cAC a haA c₀ hc₀C]
      · subst u; subst v
        have hcdne : c₀ ≠ d' := fun h => Set.disjoint_left.mp dCD hc₀C (h ▸ hd'D)
        simp [aAD a haA d' hd'D, hab.ne, hcdne.symm]
      · subst u; subst v
        have hacne : a ≠ c₀ := fun h => Set.disjoint_left.mp dAC haA (h ▸ hc₀C)
        have hcdne : c₀ ≠ d' := fun h => Set.disjoint_left.mp dCD hc₀C (h ▸ hd'D)
        simp [aBC b hbB c₀ hc₀C, hab.ne.symm, hcdne]
      · subst u; subst v; simp [cBD b hbB d' hd'D]
    have hcross13 : ∀ u ∈ [a, b], ∀ v ∈ f,
        (G.Adj u v ↔ (u = a ∧ v = f[0]'hfpos) ∨
          (u = b ∧ v = f[f.length - 1]'hlast)) := by
      intro u hu v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hua | hub
      · subst u
        constructor
        · intro hadj
          exact Or.inl ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr
            (hX1index a haX1 i hi hadj)⟩
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · rw [h]; exact hX1adj0 a haX1
          · exact absurd h hab.ne
      · subst u
        constructor
        · intro hadj
          exact Or.inr ⟨rfl, (getElem_eq_iff hfnd hi hlast).mpr
            (hX2index b hbX2 i hi hadj)⟩
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h hab.ne.symm
          · rw [h]; exact hX2adjlast b hbX2
    have hcross23 : ∀ u ∈ [c₀, d'], ∀ v ∈ f,
        (G.Adj u v ↔ (u = c₀ ∧ v = f[0]'hfpos) ∨
          (u = d' ∧ v = f[f.length - 1]'hlast)) := by
      intro u hu v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with huc | hud
      · subst u
        constructor
        · intro hadj
          exact Or.inl ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr
            (hX1index c₀ hc₀X1 i hi hadj)⟩
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · rw [h]; exact hX1adj0 c₀ hc₀X1
          · exact absurd h (fun he => Set.disjoint_left.mp dCD hc₀C (he ▸ hd'D))
      · subst u
        constructor
        · intro hadj
          exact Or.inr ⟨rfl, (getElem_eq_iff hfnd hi hlast).mpr
            (hX2index d' hd'X2 i hi hadj)⟩
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h (fun he => Set.disjoint_left.mp dCD hc₀C (he.symm ▸ hd'D))
          · rw [h]; exact hX2adjlast d' hd'X2
    have hprism : FormPrism G ![a, c₀, f[0]'hfpos]
        ![b, d', f[f.length - 1]'hlast] [a, b] [c₀, d'] f := by
      refine formPrism_of_data (cAC a haA c₀ hc₀C) (hX1adj0 a haX1)
        (hX1adj0 c₀ hc₀X1) (cBD b hbB d' hd'D) (hX2adjlast b hbX2)
        (hX2adjlast d' hd'X2)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ⟨PathBasics.isPathList_pair hab, rfl, rfl⟩
        ⟨PathBasics.isPathList_pair hc₀d', rfl, rfl⟩
        (isPathFrom_self hfpath hfpos) hcross12 hcross13 hcross23
      · intro h; exact Set.disjoint_left.mp dAB haA (h ▸ hbB)
      · intro h; exact Set.disjoint_left.mp dAD haA (h ▸ hd'D)
      · exact (hfne _ (List.getElem_mem hlast) a (hmA haA)).symm
      · intro h; exact Set.disjoint_left.mp dBC hbB (h ▸ hc₀C)
      · intro h; exact Set.disjoint_left.mp dCD hc₀C (h ▸ hd'D)
      · exact (hfne _ (List.getElem_mem hlast) c₀ (hmC hc₀C)).symm
      · exact hfne _ (List.getElem_mem hfpos) b (hmB hbB)
      · exact hfne _ (List.getElem_mem hfpos) d' (hmD hd'D)
      · intro h
        have := (getElem_eq_iff hfnd hfpos hlast).mp h
        omega
    have hlen : f.length = 2 := by
      have hle : f.length ≤ 2 := by
        by_contra h
        have hlong : 1 < pathLength f := by simp [pathLength]; omega
        exact hG.2.1 ⟨_, _, _, _, _, hprism, Or.inr (Or.inr hlong)⟩
      omega
    by_cases hCcomp : ∀ c ∈ C, G.Adj (f[0]'hfpos) c
    · have hCX1 : ∀ c ∈ C, c ∈ X1 := by
        intro c hcC
        exact ⟨hmC hcC, f[0]'hfpos, getElem_mem_dropLast hfpos (by omega),
          (hCcomp c hcC).symm⟩
      have hDX2 : ∀ d₀ ∈ D, d₀ ∈ X2 := by
        intro d₀ hd₀D
        obtain ⟨c, hcC, hcd₀⟩ := exists_adj_of_mem_right dCD sCD hd₀D
        by_contra hd₀not
        exact hCin_Dout c ⟨hcC, hCX1 c hcC⟩ d₀ ⟨hd₀D, hd₀not⟩ hcd₀
      have hDcomp : ∀ d₀ ∈ D, G.Adj (f[1]'(by omega)) d₀ := by
        intro d₀ hd₀D
        have hadj := (hX2adjlast d₀ (hDX2 d₀ hd₀D)).symm
        have helem : f[f.length - 1]'hlast = f[1]'(by omega) :=
          (getElem_eq_iff hfnd hlast (by omega)).mpr (by omega)
        exact helem ▸ hadj
      have hf01 : G.Adj (f[0]'hfpos) (f[1]'(by omega)) := by
        rw [PathBasics.path_adj_iff hfpath hfpos (by omega)]
        omega
      have hnoD0 : ∀ d₀ ∈ D, ¬ G.Adj (f[0]'hfpos) d₀ := by
        intro d₀ hd₀D hadj
        have := huniqD 0 hfpos ⟨d₀, hd₀D, hadj.symm⟩
        omega
      have hnoC1 : ∀ c ∈ C, ¬ G.Adj (f[1]'(by omega)) c := by
        intro c hcC hadj
        have hcX2 : c ∈ X2 :=
          ⟨hmC hcC, f[1]'(by omega), getElem_mem_tail (by omega) (by omega), hadj.symm⟩
        rcases hX2sub' hcX2 with hcB | hcD
        · exact Set.disjoint_left.mp dBC hcB hcC
        · exact Set.disjoint_left.mp dCD hcC hcD
      have hf0b : ¬ G.Adj (f[0]'hfpos) b := by
        intro hadj
        have hi := hX2index b hbX2 0 hfpos hadj.symm
        omega
      have hf1a : ¬ G.Adj (f[1]'(by omega)) a := by
        intro hadj
        have hi := hX1index a haX1 1 (by omega) hadj.symm
        omega
      have hf0f1ne : f[0]'hfpos ≠ f[1]'(by omega) := by
        intro he
        have := (getElem_eq_iff hfnd hfpos (by omega)).mp he
        omega
      have hnewSquare : IsSquare G (A ∪ {f[0]'hfpos}) (B ∪ {f[1]'(by omega)})
          (f[0]'hfpos) (f[1]'(by omega)) b a := by
        refine ⟨FiveHoleBasics.isHoleList_four
          (FiveHoleBasics.nodup_four hf0f1ne
            (hfne _ (List.getElem_mem hfpos) b (hmB hbB))
            (hfne _ (List.getElem_mem hfpos) a (hmA haA))
            (hfne _ (List.getElem_mem (show 1 < f.length by omega)) b (hmB hbB))
            (hfne _ (List.getElem_mem (show 1 < f.length by omega)) a (hmA haA))
            (fun he => Set.disjoint_left.mp dAB haA (he.symm ▸ hbB)))
          hf01 (by
            have hadj := (hX2adjlast b hbX2).symm
            have helem : f[f.length - 1]'hlast = f[1]'(by omega) :=
              (getElem_eq_iff hfnd hlast (by omega)).mpr (by omega)
            exact helem ▸ hadj)
          hab.symm (hX1adj0 a haX1)
          hf0b hf1a, Or.inr rfl, Or.inl haA, Or.inr rfl, Or.inl hbB⟩
      have hsAB' : SquareConnected G (A ∪ {f[0]'hfpos}) (B ∪ {f[1]'(by omega)}) := by
        apply squareConnected_adjoin_both sAB
          (fun h => hfout _ (List.getElem_mem hfpos) (show f[0]'hfpos ∈ K from hmA h))
          (fun h => hfout _ (List.getElem_mem (show 1 < f.length by omega))
            (show f[1]'(by omega) ∈ K from hmB h))
        · exact ⟨f[1]'(by omega), b, a, hnewSquare, haA⟩
        · exact ⟨f[0]'hfpos, b, a, hnewSquare, hbB⟩
      have hnewCube : IsCube G (A ∪ {f[0]'hfpos}) (B ∪ {f[1]'(by omega)}) C D := by
        refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, dCD⟩,
          nA.mono Set.subset_union_left, nB.mono Set.subset_union_left, nC, nD⟩,
          ⟨?_, ?_, ?_, ?_⟩, hsAB', sCD⟩
        · rw [Set.disjoint_left]
          rintro x (hxA | hx0) (hxB | hx1)
          · exact Set.disjoint_left.mp dAB hxA hxB
          · rw [Set.mem_singleton_iff] at hx1
            subst x; exact hfout _ (List.getElem_mem (show 1 < f.length by omega)) (hmA hxA)
          · rw [Set.mem_singleton_iff] at hx0
            subst x; exact hfout _ (List.getElem_mem hfpos) (hmB hxB)
          · rw [Set.mem_singleton_iff] at hx0 hx1
            exact hf0f1ne (hx0.symm.trans hx1)
        · rw [Set.disjoint_left]
          rintro x (hxA | hx0) hxC
          · exact Set.disjoint_left.mp dAC hxA hxC
          · rw [Set.mem_singleton_iff] at hx0
            subst x; exact hfout _ (List.getElem_mem hfpos) (hmC hxC)
        · rw [Set.disjoint_left]
          rintro x (hxA | hx0) hxD
          · exact Set.disjoint_left.mp dAD hxA hxD
          · rw [Set.mem_singleton_iff] at hx0
            subst x; exact hfout _ (List.getElem_mem hfpos) (hmD hxD)
        · rw [Set.disjoint_left]
          rintro x (hxB | hx1) hxC
          · exact Set.disjoint_left.mp dBC hxB hxC
          · rw [Set.mem_singleton_iff] at hx1
            subst x; exact hfout _ (List.getElem_mem (show 1 < f.length by omega)) (hmC hxC)
        · rw [Set.disjoint_left]
          rintro x (hxB | hx1) hxD
          · exact Set.disjoint_left.mp dBD hxB hxD
          · rw [Set.mem_singleton_iff] at hx1
            subst x; exact hfout _ (List.getElem_mem (show 1 < f.length by omega)) (hmD hxD)
        · rintro x (hxA | hx0) y hyC
          · exact cAC x hxA y hyC
          · rw [Set.mem_singleton_iff] at hx0
            subst x; exact hCcomp y hyC
        · rintro x (hxB | hx1) y hyD
          · exact cBD x hxB y hyD
          · rw [Set.mem_singleton_iff] at hx1
            subst x; exact hDcomp y hyD
        · rintro x (hxA | hx0) y hyD
          · exact aAD x hxA y hyD
          · rw [Set.mem_singleton_iff] at hx0
            subst x; exact hnoD0 y hyD
        · rintro x (hxB | hx1) y hyC
          · exact aBC x hxB y hyC
          · rw [Set.mem_singleton_iff] at hx1
            subst x; exact hnoC1 y hyC
      obtain ⟨hAeq, -, -, -⟩ := hcube.2 (A ∪ {f[0]'hfpos})
        (B ∪ {f[1]'(by omega)}) C D hnewCube Set.subset_union_left Set.subset_union_left
        (le_refl C) (le_refl D)
      have hf0A' : f[0]'hfpos ∈ A ∪ {f[0]'hfpos} := Or.inr (by simp)
      have hf0A : f[0]'hfpos ∈ A := by rw [hAeq]; exact hf0A'
      exact hfout _ (List.getElem_mem hfpos) (show f[0]'hfpos ∈ K from hmA hf0A)
    · push Not at hCcomp
      obtain ⟨c', hc'C, hc'f0⟩ := hCcomp
      have hc'out : c' ∈ C \ X1 := ⟨hc'C, fun hc'X => hc'f0 (hX1adj0 c' hc'X).symm⟩
      obtain ⟨c₁, d₁, d₂, c₂, hcdsq, hc₁X1, hc₂notX1⟩ :=
        exists_square_cross_left sCD X1 ⟨c₀, hc₀C, hc₀X1⟩ ⟨c', hc'C, hc'out.2⟩
      have hc₁C : c₁ ∈ C := hcdsq.2.1
      have hc₂C : c₂ ∈ C := hcdsq.2.2.1
      have hd₁D : d₁ ∈ D := hcdsq.2.2.2.1
      have hd₂D : d₂ ∈ D := hcdsq.2.2.2.2
      obtain ⟨q01, q12, q23, q30, qn02, qn13, qne01, qne02, qne03, qne12,
        qne13, qne23⟩ := CubeMajorCoreContradiction.square_adj hcdsq
      have hc₁d₂ : G.Adj c₁ d₂ := adj_of_not_compl_adj qne02 qn02
      have hc₂d₁ : G.Adj c₂ d₁ := (adj_of_not_compl_adj qne13 qn13).symm
      have hd₂X2 : d₂ ∈ X2 := by
        by_contra hd₂not
        exact hCin_Dout c₁ ⟨hc₁C, hc₁X1⟩ d₂ ⟨hd₂D, hd₂not⟩ hc₁d₂
      have hd₁notX2 : d₁ ∉ X2 := by
        intro hd₁X2
        exact hCout_Din c₂ ⟨hc₂C, hc₂notX1⟩ d₁ ⟨hd₁D, hd₁X2⟩ hc₂d₁
      by_cases hAcomp : ∀ a₀ ∈ A, G.Adj (f[0]'hfpos) a₀
      · have hAX1 : ∀ a₀ ∈ A, a₀ ∈ X1 := by
          intro a₀ ha₀A
          exact ⟨hmA ha₀A, f[0]'hfpos, getElem_mem_dropLast hfpos (by omega),
            (hAcomp a₀ ha₀A).symm⟩
        have hBX2 : ∀ b₀ ∈ B, b₀ ∈ X2 := by
          intro b₀ hb₀B
          obtain ⟨a₀, ha₀A, hb₀a₀⟩ := exists_adj_left sAB hb₀B
          by_contra hb₀not
          exact hAin_Bout a₀ ⟨ha₀A, hAX1 a₀ ha₀A⟩ b₀ ⟨hb₀B, hb₀not⟩ hb₀a₀.symm
        have hBcomp : ∀ b₀ ∈ B, G.Adj (f[1]'(by omega)) b₀ := by
          intro b₀ hb₀B
          have hadj := (hX2adjlast b₀ (hBX2 b₀ hb₀B)).symm
          have helem : f[f.length - 1]'hlast = f[1]'(by omega) :=
            (getElem_eq_iff hfnd hlast (by omega)).mpr (by omega)
          exact helem ▸ hadj
        have hf01 : G.Adj (f[0]'hfpos) (f[1]'(by omega)) := by
          rw [PathBasics.path_adj_iff hfpath hfpos (by omega)]
          omega
        have hf0d₁ : ¬ G.Adj (f[0]'hfpos) d₁ :=
          fun hadj => hnoRight d₁ (Or.inr hd₁D) hd₁notX2 0 hfpos hadj.symm
        have hf1d₁ : ¬ G.Adj (f[1]'(by omega)) d₁ :=
          fun hadj => hnoRight d₁ (Or.inr hd₁D) hd₁notX2 1 (by omega) hadj.symm
        have hf0c₂ : ¬ G.Adj (f[0]'hfpos) c₂ :=
          fun hadj => hnoLeft c₂ (Or.inr hc₂C) hc₂notX1 0 hfpos hadj.symm
        have hf1c₂ : ¬ G.Adj (f[1]'(by omega)) c₂ :=
          fun hadj => hnoLeft c₂ (Or.inr hc₂C) hc₂notX1 1 (by omega) hadj.symm
        have hf0f1ne : f[0]'hfpos ≠ f[1]'(by omega) := by
          intro he
          have := (getElem_eq_iff hfnd hfpos (by omega)).mp he
          omega
        have hnewAntiSquare : IsSquare Gᶜ (C ∪ {f[0]'hfpos})
            (D ∪ {f[1]'(by omega)}) (f[0]'hfpos) d₁ (f[1]'(by omega)) c₂ := by
          refine ⟨FiveHoleBasics.isHoleList_four
            (FiveHoleBasics.nodup_four
              (hfne _ (List.getElem_mem hfpos) d₁ (hmD hd₁D)) hf0f1ne
              (hfne _ (List.getElem_mem hfpos) c₂ (hmC hc₂C))
              (hfne _ (List.getElem_mem (show 1 < f.length by omega)) d₁ (hmD hd₁D)).symm
              (fun h => Set.disjoint_left.mp dCD hc₂C (h ▸ hd₁D))
              (hfne _ (List.getElem_mem (show 1 < f.length by omega)) c₂ (hmC hc₂C)))
            ?_ ?_ ?_ ?_ ?_ ?_, Or.inr rfl, Or.inl hc₂C, Or.inl hd₁D, Or.inr rfl⟩
          · simpa [SimpleGraph.compl_adj] using
              ⟨hfne _ (List.getElem_mem hfpos) d₁ (hmD hd₁D), hf0d₁⟩
          · simpa [SimpleGraph.compl_adj] using
              ⟨(hfne _ (List.getElem_mem (show 1 < f.length by omega)) d₁ (hmD hd₁D)).symm,
                fun h => hf1d₁ h.symm⟩
          · simpa [SimpleGraph.compl_adj] using
              ⟨hfne _ (List.getElem_mem (show 1 < f.length by omega)) c₂ (hmC hc₂C), hf1c₂⟩
          · simpa [SimpleGraph.compl_adj] using
              ⟨(hfne _ (List.getElem_mem hfpos) c₂ (hmC hc₂C)).symm,
                fun h => hf0c₂ h.symm⟩
          · simp only [SimpleGraph.compl_adj, not_and, not_not]
            exact fun _ => hf01
          · simp only [SimpleGraph.compl_adj, not_and, not_not]
            exact fun _ => hc₂d₁.symm
        have hsCD' : SquareConnected Gᶜ (C ∪ {f[0]'hfpos})
            (D ∪ {f[1]'(by omega)}) := by
          apply squareConnected_adjoin_both sCD
            (fun h => hfout _ (List.getElem_mem hfpos) (show f[0]'hfpos ∈ K from hmC h))
            (fun h => hfout _ (List.getElem_mem (show 1 < f.length by omega))
              (show f[1]'(by omega) ∈ K from hmD h))
          · exact ⟨d₁, f[1]'(by omega), c₂, hnewAntiSquare, hc₂C⟩
          · exact ⟨c₂, d₁, f[0]'hfpos, isSquare_rev hnewAntiSquare, hd₁D⟩
        have hnoA1 : ∀ a₀ ∈ A, ¬ G.Adj a₀ (f[1]'(by omega)) := by
          intro a₀ ha₀A hadj
          have hi := hX1index a₀ (hAX1 a₀ ha₀A) 1 (by omega) hadj
          omega
        have hnoB0 : ∀ b₀ ∈ B, ¬ G.Adj b₀ (f[0]'hfpos) := by
          intro b₀ hb₀B hadj
          have hi := hX2index b₀ (hBX2 b₀ hb₀B) 0 hfpos hadj
          omega
        have hnewCube : IsCube G A B (C ∪ {f[0]'hfpos})
            (D ∪ {f[1]'(by omega)}) := by
          refine ⟨⟨⟨dAB, ?_, ?_, ?_, ?_, ?_⟩, nA, nB,
            nC.mono Set.subset_union_left, nD.mono Set.subset_union_left⟩,
            ⟨?_, ?_, ?_, ?_⟩, sAB, hsCD'⟩
          · rw [Set.disjoint_left]
            rintro x hxA (hxC | hx0)
            · exact Set.disjoint_left.mp dAC hxA hxC
            · rw [Set.mem_singleton_iff] at hx0
              subst x; exact hfout _ (List.getElem_mem hfpos) (hmA hxA)
          · rw [Set.disjoint_left]
            rintro x hxA (hxD | hx1)
            · exact Set.disjoint_left.mp dAD hxA hxD
            · rw [Set.mem_singleton_iff] at hx1
              subst x; exact hfout _ (List.getElem_mem (show 1 < f.length by omega)) (hmA hxA)
          · rw [Set.disjoint_left]
            rintro x hxB (hxC | hx0)
            · exact Set.disjoint_left.mp dBC hxB hxC
            · rw [Set.mem_singleton_iff] at hx0
              subst x; exact hfout _ (List.getElem_mem hfpos) (hmB hxB)
          · rw [Set.disjoint_left]
            rintro x hxB (hxD | hx1)
            · exact Set.disjoint_left.mp dBD hxB hxD
            · rw [Set.mem_singleton_iff] at hx1
              subst x; exact hfout _ (List.getElem_mem (show 1 < f.length by omega)) (hmB hxB)
          · rw [Set.disjoint_left]
            rintro x (hxC | hx0) (hxD | hx1)
            · exact Set.disjoint_left.mp dCD hxC hxD
            · rw [Set.mem_singleton_iff] at hx1
              subst x; exact hfout _ (List.getElem_mem (show 1 < f.length by omega)) (hmC hxC)
            · rw [Set.mem_singleton_iff] at hx0
              subst x; exact hfout _ (List.getElem_mem hfpos) (hmD hxD)
            · rw [Set.mem_singleton_iff] at hx0 hx1
              exact hf0f1ne (hx0.symm.trans hx1)
          · rintro x hxA y (hyC | hy0)
            · exact cAC x hxA y hyC
            · rw [Set.mem_singleton_iff] at hy0
              subst y; exact (hAcomp x hxA).symm
          · rintro x hxB y (hyD | hy1)
            · exact cBD x hxB y hyD
            · rw [Set.mem_singleton_iff] at hy1
              subst y; exact (hBcomp x hxB).symm
          · rintro x hxA y (hyD | hy1)
            · exact aAD x hxA y hyD
            · rw [Set.mem_singleton_iff] at hy1
              subst y; exact hnoA1 x hxA
          · rintro x hxB y (hyC | hy0)
            · exact aBC x hxB y hyC
            · rw [Set.mem_singleton_iff] at hy0
              subst y; exact hnoB0 x hxB
        obtain ⟨-, -, hCeq, -⟩ := hcube.2 A B (C ∪ {f[0]'hfpos})
          (D ∪ {f[1]'(by omega)}) hnewCube (le_refl A) (le_refl B)
          Set.subset_union_left Set.subset_union_left
        have hf0C' : f[0]'hfpos ∈ C ∪ {f[0]'hfpos} := Or.inr (by simp)
        have hf0C : f[0]'hfpos ∈ C := by rw [hCeq]; exact hf0C'
        exact hfout _ (List.getElem_mem hfpos) (show f[0]'hfpos ∈ K from hmC hf0C)
      · push Not at hAcomp
        obtain ⟨a', ha'A, ha'f0⟩ := hAcomp
        have ha'out : a' ∈ A \ X1 :=
          ⟨ha'A, fun ha'X => ha'f0 (hX1adj0 a' ha'X).symm⟩
        obtain ⟨a₁, b₁, b₂, a₂, habsq, ha₁X1, ha₂notX1⟩ :=
          exists_square_cross_left sAB X1 ⟨a, haA, haX1⟩ ⟨a', ha'A, ha'out.2⟩
        have ha₁A : a₁ ∈ A := habsq.2.1
        have ha₂A : a₂ ∈ A := habsq.2.2.1
        have hb₁B : b₁ ∈ B := habsq.2.2.2.1
        have hb₂B : b₂ ∈ B := habsq.2.2.2.2
        obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13,
          ne23⟩ := CubeMajorCoreContradiction.square_adj habsq
        have hb₁X2 : b₁ ∈ X2 := by
          by_contra hb₁not
          exact hAin_Bout a₁ ⟨ha₁A, ha₁X1⟩ b₁ ⟨hb₁B, hb₁not⟩ e01
        have hb₂notX2 : b₂ ∉ X2 := by
          intro hb₂X2
          exact hAout_Bin a₂ ⟨ha₂A, ha₂notX1⟩ b₂ ⟨hb₂B, hb₂X2⟩ e23.symm
        have hnod₁ := hnoRight d₁ (Or.inr hd₁D) hd₁notX2
        have hnob₂ := hnoRight b₂ (Or.inl hb₂B) hb₂notX2
        have hnoc₂ := hnoLeft c₂ (Or.inr hc₂C) hc₂notX1
        have hP₂ : IsPathFrom G [d₂, b₂, d₁, c₂] d₂ c₂ := by
          refine ⟨PathGlue.isPathList_four
            (FiveHoleBasics.nodup_four
              (fun h => Set.disjoint_left.mp dBD hb₂B (h.symm ▸ hd₂D))
              qne12.symm qne23
              (fun h => Set.disjoint_left.mp dBD hb₂B (h ▸ hd₁D))
              (fun h => Set.disjoint_left.mp dBC hb₂B (h ▸ hc₂C)) qne13)
            (cBD b₂ hb₂B d₂ hd₂D).symm (cBD b₂ hb₂B d₁ hd₁D) hc₂d₁.symm
            (fun h => not_adj_of_compl_adj q12 h.symm)
            (not_adj_of_compl_adj q23) (aBC b₂ hb₂B c₂ hc₂C), rfl, rfl⟩
        have hhole : IsHoleList G ([a₁] ++ f ++ [d₂, b₂, d₁, c₂]) := by
          refine isHoleList_three_blocks
            (P₀ := [a₁]) (P₁ := f) (P₂ := [d₂, b₂, d₁, c₂])
            (s₀ := a₁) (t₀ := a₁) (s₁ := f[0]'hfpos) (t₁ := f[f.length - 1]'hlast)
            (s₂ := d₂) (t₂ := c₂)
            ⟨PathBasics.isPathList_singleton G a₁, rfl, rfl⟩
            (isPathFrom_self hfpath hfpos) hP₂ ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
          · intro x hx hxf
            simp only [List.mem_singleton] at hx
            subst x; exact hfout _ hxf (hmA ha₁A)
          · intro x hx hmem
            simp only [List.mem_singleton] at hx
            subst x
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h | h
            · exact Set.disjoint_left.mp dAD ha₁A (h ▸ hd₂D)
            · exact Set.disjoint_left.mp dAB ha₁A (h ▸ hb₂B)
            · exact Set.disjoint_left.mp dAD ha₁A (h ▸ hd₁D)
            · exact Set.disjoint_left.mp dAC ha₁A (h ▸ hc₂C)
          · intro x hxf hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h | h | h
            · exact hfne x hxf d₂ (hmD hd₂D) h
            · exact hfne x hxf b₂ (hmB hb₂B) h
            · exact hfne x hxf d₁ (hmD hd₁D) h
            · exact hfne x hxf c₂ (hmC hc₂C) h
          · intro x hx y hy
            simp only [List.mem_singleton] at hx
            subst x
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
            constructor
            · intro hadj
              exact ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr
                (hX1index a₁ ha₁X1 i hi hadj)⟩
            · rintro ⟨-, h⟩; rw [h]; exact hX1adj0 a₁ ha₁X1
          · intro x hx y hy
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with h | h | h | h
            · subst y
              constructor
              · intro hadj
                exact ⟨(getElem_eq_iff hfnd hi hlast).mpr
                  (hX2index d₂ hd₂X2 i hi hadj.symm), rfl⟩
              · rintro ⟨h, -⟩; rw [h]; exact (hX2adjlast d₂ hd₂X2).symm
            · subst y
              constructor
              · intro hadj; exact (hnob₂ i hi hadj.symm).elim
              · rintro ⟨-, h⟩
                exact (Set.disjoint_left.mp dBD hb₂B (h ▸ hd₂D)).elim
            · subst y
              constructor
              · intro hadj; exact (hnod₁ i hi hadj.symm).elim
              · rintro ⟨-, h⟩; exact (qne12 h).elim
            · subst y
              constructor
              · intro hadj; exact (hnoc₂ i hi hadj.symm).elim
              · rintro ⟨-, h⟩; exact (qne23 h.symm).elim
          · intro x hx y hy
            simp only [List.mem_singleton] at hy
            subst y
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with h | h | h | h
            · subst x
              constructor
              · intro hadj; exact (aAD a₁ ha₁A d₂ hd₂D hadj.symm).elim
              · rintro ⟨h, -⟩; exact (qne23 h).elim
            · subst x
              constructor
              · intro hadj; exact (n02 hadj.symm).elim
              · rintro ⟨h, -⟩
                exact (Set.disjoint_left.mp dBC hb₂B (h ▸ hc₂C)).elim
            · subst x
              constructor
              · intro hadj; exact (aAD a₁ ha₁A d₁ hd₁D hadj.symm).elim
              · rintro ⟨h, -⟩; exact (qne13 h).elim
            · subst x
              exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => (cAC a₁ ha₁A c₂ hc₂C).symm⟩
        have hev := no_odd_hole hG.1.1 hhole
        simp only [List.length_append, List.length_cons, List.length_nil] at hev
        obtain ⟨n, hn⟩ := hev
        omega
  · have hantiX : Anticomplete G X1 X2 := by
      intro x hx y hy hxy
      have hhole : IsHoleList G ([x] ++ f ++ [y]) := by
        refine isHoleList_three_blocks
          (P₀ := [x]) (P₁ := f) (P₂ := [y])
          (s₀ := x) (t₀ := x) (s₁ := f[0]'hfpos) (t₁ := f[f.length - 1]'hlast)
          (s₂ := y) (t₂ := y)
          ⟨PathBasics.isPathList_singleton G x, rfl, rfl⟩
          (isPathFrom_self hfpath hfpos)
          ⟨PathBasics.isPathList_singleton G y, rfl, rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_ (by simp; omega)
        · intro z hz hzf
          simp only [List.mem_singleton] at hz
          subst z
          exact hfout _ hzf hx.1
        · intro z hz hzy
          have hzx : z = x := by simpa using hz
          have hzy' : z = y := by simpa using hzy
          exact Set.disjoint_left.mp hXdisj hx ((hzx.symm.trans hzy') ▸ hy)
        · intro z hzf hzy
          have hzy' : z = y := by simpa using hzy
          exact hfne z hzf y hy.1 hzy'
        · intro z hz w hw
          simp only [List.mem_singleton] at hz
          subst z
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          constructor
          · intro hadj
            exact ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr (hX1index x hx i hi hadj)⟩
          · rintro ⟨-, h⟩
            rw [h]
            exact hX1adj0 x hx
        · intro z hz w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
          simp only [List.mem_singleton] at hw
          subst w
          constructor
          · intro hadj
            exact ⟨(getElem_eq_iff hfnd hi hlast).mpr (hX2index y hy i hi hadj.symm), rfl⟩
          · rintro ⟨h, -⟩
            rw [h]
            exact (hX2adjlast y hy).symm
        · intro z hz w hw
          simp only [List.mem_singleton] at hz hw
          subst z; subst w
          exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hxy.symm⟩
      have hev := no_odd_hole hG.1.1 hhole
      simp only [List.length_append, List.length_cons, List.length_nil] at hev
      obtain ⟨m, hm⟩ := hfodd
      obtain ⟨n, hn⟩ := hev
      omega
    have hAout : (A \ X1).Nonempty := by
      obtain ⟨a', ha'A, hb₀a'⟩ := exists_adj_left sAB hb₀B
      exact ⟨a', ha'A, fun ha'X => hantiX a' ha'X b₀ hb₀X2 hb₀a'.symm⟩
    have hBout : (B \ X2).Nonempty := by
      obtain ⟨b', hb'B, hab'⟩ := exists_adj_right sAB haA
      exact ⟨b', hb'B, fun hb'X => hantiX a haX1 b' hb'X hab'⟩
    have hCout : (C \ X1).Nonempty := by
      obtain ⟨c', hc'C, hc'd⟩ := exists_adj_of_mem_right dCD sCD hdD
      exact ⟨c', hc'C, fun hc'X => hantiX c' hc'X d hdX2 hc'd⟩
    have hDout : (D \ X2).Nonempty := by
      obtain ⟨d', hd'D, hc₀d'⟩ := exists_adj_of_mem_left dCD sCD hc₀C
      exact ⟨d', hd'D, fun hd'X => hantiX c₀ hc₀X1 d' hd'X hc₀d'⟩
    obtain ⟨a₁, b₁, b₂, a₂, habsq, ha₁X1, ha₂notX1⟩ :=
      exists_square_cross_left sAB X1 ⟨a, haA, haX1⟩ hAout
    obtain ⟨c₁, d₁, d₂, c₂, hcdsq, hd₁X2, hd₂notX2⟩ :=
      exists_square_cross_right sCD X2 ⟨d, hdD, hdX2⟩ hDout
    have ha₁A : a₁ ∈ A := habsq.2.1
    have ha₂A : a₂ ∈ A := habsq.2.2.1
    have hb₁B : b₁ ∈ B := habsq.2.2.2.1
    have hb₂B : b₂ ∈ B := habsq.2.2.2.2
    have hc₁C : c₁ ∈ C := hcdsq.2.1
    have hc₂C : c₂ ∈ C := hcdsq.2.2.1
    have hd₁D : d₁ ∈ D := hcdsq.2.2.2.1
    have hd₂D : d₂ ∈ D := hcdsq.2.2.2.2
    obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, ne03, ne12, ne13, ne23⟩ :=
      CubeMajorCoreContradiction.square_adj habsq
    obtain ⟨q01, q12, q23, q30, qn02, qn13, qne01, qne02, qne03, qne12, qne13,
      qne23⟩ := CubeMajorCoreContradiction.square_adj hcdsq
    have hb₁notX2 : b₁ ∉ X2 := fun hb₁X2 => hantiX a₁ ha₁X1 b₁ hb₁X2 e01
    have hc₂d₁ : G.Adj c₂ d₁ := (adj_of_not_compl_adj qne13 qn13).symm
    have hc₂notX1 : c₂ ∉ X1 := fun hc₂X1 => hantiX c₂ hc₂X1 d₁ hd₁X2 hc₂d₁
    have hno_of_notX1_left : ∀ x ∈ A ∪ C, x ∉ X1 →
        ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj x (f[i]'hi) := by
      intro x hxside hxnot i hi hadj
      by_cases hin : i + 1 < f.length
      · exact hxnot ⟨(hxside.elim hmA hmC), f[i]'hi, getElem_mem_dropLast hi hin, hadj⟩
      · have hi1 : 1 ≤ i := by omega
        have hx2 : x ∈ X2 :=
          ⟨(hxside.elim hmA hmC), f[i]'hi, getElem_mem_tail hi hi1, hadj⟩
        rcases hxside with hxA | hxC <;> rcases hX2sub' hx2 with hxB | hxD
        · exact Set.disjoint_left.mp dAB hxA hxB
        · exact Set.disjoint_left.mp dAD hxA hxD
        · exact Set.disjoint_left.mp dBC hxB hxC
        · exact Set.disjoint_left.mp dCD hxC hxD
    have hno_of_notX2_right : ∀ x ∈ B ∪ D, x ∉ X2 →
        ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj x (f[i]'hi) := by
      intro x hxside hxnot i hi hadj
      by_cases hi0 : i = 0
      · subst i
        have hx1 : x ∈ X1 :=
          ⟨(hxside.elim hmB hmD), f[0]'hfpos, getElem_mem_dropLast hfpos (by omega), hadj⟩
        rcases hxside with hxB | hxD <;> rcases hX1sub' hx1 with hxA | hxC
        · exact Set.disjoint_left.mp dAB hxA hxB
        · exact Set.disjoint_left.mp dBC hxB hxC
        · exact Set.disjoint_left.mp dAD hxA hxD
        · exact Set.disjoint_left.mp dCD hxC hxD
      · have hi1 : 1 ≤ i := by omega
        exact hxnot ⟨(hxside.elim hmB hmD), f[i]'hi, getElem_mem_tail hi hi1, hadj⟩
    have hnoa₂ := hno_of_notX1_left a₂ (Or.inl ha₂A) ha₂notX1
    by_cases hb₂X2 : b₂ ∈ X2
    · have hnoc₂ := hno_of_notX1_left c₂ (Or.inr hc₂C) hc₂notX1
      have ha₁notf : a₁ ∉ f := fun hmem => hfout _ hmem (show a₁ ∈ A ∪ B ∪ C ∪ D from hmA ha₁A)
      have ha₁other : ∀ z ∈ f, z ≠ f[0]'hfpos → ¬ G.Adj a₁ z := by
        intro z hz hz0 hadj
        obtain ⟨i, hi, hiz⟩ := List.mem_iff_getElem.mp hz
        have hi0 := hX1index a₁ ha₁X1 i hi (hiz ▸ hadj)
        exact hz0 (hiz.symm.trans ((getElem_eq_iff hfnd hi hfpos).mpr hi0))
      have hP₃ : IsPathFrom G (a₁ :: f) a₁ (f[f.length - 1]'hlast) :=
        PathAttach.isPathFrom_cons (isPathFrom_self hfpath hfpos) (hX1adj0 a₁ ha₁X1)
          ha₁notf ha₁other
      have hcross12 : ∀ u ∈ [a₂, b₂], ∀ v ∈ [c₂, d₁],
          (G.Adj u v ↔ (u = a₂ ∧ v = c₂) ∨ (u = b₂ ∧ v = d₁)) := by
        intro u hu v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · subst u; subst v; simp [cAC a₂ ha₂A c₂ hc₂C]
        · subst u; subst v
          have hcdne : c₂ ≠ d₁ := fun h => Set.disjoint_left.mp dCD hc₂C (h ▸ hd₁D)
          simp [aAD a₂ ha₂A d₁ hd₁D, ne23.symm, hcdne.symm]
        · subst u; subst v
          have hcdne : c₂ ≠ d₁ := fun h => Set.disjoint_left.mp dCD hc₂C (h ▸ hd₁D)
          simp [aBC b₂ hb₂B c₂ hc₂C, ne23, hcdne]
        · subst u; subst v; simp [cBD b₂ hb₂B d₁ hd₁D]
      have hcross13 : ∀ u ∈ [a₂, b₂], ∀ v ∈ a₁ :: f,
          (G.Adj u v ↔ (u = a₂ ∧ v = a₁) ∨
            (u = b₂ ∧ v = f[f.length - 1]'hlast)) := by
        intro u hu v hv
        simp only [List.mem_cons] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hv with hva₁ | hvf
        · subst v
          rcases hu with hua₂ | hub₂
          · subst u; simp [e30]
          · subst u
            constructor
            · intro hadj; exact (n02 hadj.symm).elim
            · intro h
              have h' : a₁ = f[f.length - 1]'hlast := by simpa [ne23] using h
              exact (hfne _ (List.getElem_mem hlast) a₁ (hmA ha₁A) h'.symm).elim
        · obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hvf
          subst v
          rcases hu with hua₂ | hub₂
          · subst u
            constructor
            · intro hadj; exact (hnoa₂ i hi hadj).elim
            · rintro (⟨-, h⟩ | ⟨h, -⟩)
              · exact absurd h (hfne _ (List.getElem_mem hi) a₁ (hmA ha₁A))
              · exact absurd h ne23.symm
          · subst u
            constructor
            · intro hadj
              have hilast := hX2index b₂ hb₂X2 i hi hadj
              exact Or.inr ⟨rfl, (getElem_eq_iff hfnd hi hlast).mpr hilast⟩
            · rintro (⟨h, -⟩ | ⟨-, h⟩)
              · exact absurd h ne23
              · rw [h]
                exact hX2adjlast b₂ hb₂X2
      have hcross23 : ∀ u ∈ [c₂, d₁], ∀ v ∈ a₁ :: f,
          (G.Adj u v ↔ (u = c₂ ∧ v = a₁) ∨
            (u = d₁ ∧ v = f[f.length - 1]'hlast)) := by
        intro u hu v hv
        simp only [List.mem_cons] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hv with hva₁ | hvf
        · subst v
          rcases hu with huc₂ | hud₁
          · subst u; simp [(cAC a₁ ha₁A c₂ hc₂C).symm]
          · subst u
            constructor
            · intro hadj; exact (aAD a₁ ha₁A d₁ hd₁D hadj.symm).elim
            · rintro (⟨h, -⟩ | ⟨-, h⟩)
              · exact (Set.disjoint_left.mp dCD hc₂C (h.symm ▸ hd₁D)).elim
              · exact (hfne _ (List.getElem_mem hlast) a₁ (hmA ha₁A) h.symm).elim
        · obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hvf
          subst v
          rcases hu with huc₂ | hud₁
          · subst u
            constructor
            · intro hadj; exact (hnoc₂ i hi hadj).elim
            · rintro (⟨-, h⟩ | ⟨h, -⟩)
              · exact absurd h (hfne _ (List.getElem_mem hi) a₁ (hmA ha₁A))
              · exact absurd h (fun he => Set.disjoint_left.mp dCD hc₂C (he ▸ hd₁D))
          · subst u
            constructor
            · intro hadj
              have hilast := hX2index d₁ hd₁X2 i hi hadj
              exact Or.inr ⟨rfl, (getElem_eq_iff hfnd hi hlast).mpr hilast⟩
            · rintro (⟨h, -⟩ | ⟨-, h⟩)
              · exact absurd h (fun he => Set.disjoint_left.mp dCD hc₂C (he.symm ▸ hd₁D))
              · rw [h]
                exact hX2adjlast d₁ hd₁X2
      have hprism : FormPrism G ![a₂, c₂, a₁]
          ![b₂, d₁, f[f.length - 1]'hlast] [a₂, b₂] [c₂, d₁] (a₁ :: f) := by
        refine formPrism_of_data
          (cAC a₂ ha₂A c₂ hc₂C) e30 (cAC a₁ ha₁A c₂ hc₂C).symm
          (cBD b₂ hb₂B d₁ hd₁D) (hX2adjlast b₂ hb₂X2)
          (hX2adjlast d₁ hd₁X2)
          ne23.symm ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          ⟨PathBasics.isPathList_pair e23.symm, rfl, rfl⟩
          ⟨PathBasics.isPathList_pair hc₂d₁, rfl, rfl⟩ hP₃
          hcross12 hcross13 hcross23
        · intro h; exact Set.disjoint_left.mp dAD ha₂A (h ▸ hd₁D)
        · exact (hfne _ (List.getElem_mem hlast) a₂ (hmA ha₂A)).symm
        · intro h; exact Set.disjoint_left.mp dBC hb₂B (h.symm ▸ hc₂C)
        · intro h; exact Set.disjoint_left.mp dCD hc₂C (h ▸ hd₁D)
        · exact (hfne _ (List.getElem_mem hlast) c₂ (hmC hc₂C)).symm
        · exact ne02
        · intro h; exact Set.disjoint_left.mp dAD ha₁A (h.symm ▸ hd₁D)
        · exact (hfne _ (List.getElem_mem hlast) a₁ (hmA ha₁A)).symm
      have hlong : 1 < pathLength (a₁ :: f) := by simp [pathLength]; omega
      exact hG.2.1 ⟨_, _, _, _, _, hprism, Or.inr (Or.inr hlong)⟩
    · have hnob₂ := hno_of_notX2_right b₂ (Or.inl hb₂B) hb₂X2
      have hreturn : IsPathFrom G [d₁, b₂, a₂] d₁ a₂ := by
        refine ⟨isPathList_triple ?_ (cBD b₂ hb₂B d₁ hd₁D).symm e23
          (fun h => aAD a₂ ha₂A d₁ hd₁D h.symm), rfl, rfl⟩
        have hd₁b₂ : d₁ ≠ b₂ := fun h => Set.disjoint_left.mp dBD hb₂B (h.symm ▸ hd₁D)
        have hd₁a₂ : d₁ ≠ a₂ := fun h => Set.disjoint_left.mp dAD ha₂A (h.symm ▸ hd₁D)
        simp [hd₁b₂, hd₁a₂, ne23]
      have hhole : IsHoleList G ([a₁] ++ f ++ [d₁, b₂, a₂]) := by
        refine isHoleList_three_blocks
          (P₀ := [a₁]) (P₁ := f) (P₂ := [d₁, b₂, a₂])
          (s₀ := a₁) (t₀ := a₁) (s₁ := f[0]'hfpos) (t₁ := f[f.length - 1]'hlast)
          (s₂ := d₁) (t₂ := a₂)
          ⟨PathBasics.isPathList_singleton G a₁, rfl, rfl⟩
          (isPathFrom_self hfpath hfpos) hreturn ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
        · intro x hx hxf
          simp only [List.mem_singleton] at hx
          subst x; exact hfout _ hxf (hmA ha₁A)
        · intro x hx hmem
          simp only [List.mem_singleton] at hx
          subst x
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h
          · exact Set.disjoint_left.mp dAD ha₁A (h ▸ hd₁D)
          · exact ne02 h
          · exact ne03 h
        · intro x hx hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h
          · exact hfne x hx d₁ (hmD hd₁D) h
          · exact hfne x hx b₂ (hmB hb₂B) h
          · exact hfne x hx a₂ (hmA ha₂A) h
        · intro x hx y hy
          simp only [List.mem_singleton] at hx
          subst x
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
          constructor
          · intro hadj
            exact ⟨rfl, (getElem_eq_iff hfnd hi hfpos).mpr (hX1index a₁ ha₁X1 i hi hadj)⟩
          · rintro ⟨-, h⟩; rw [h]; exact hX1adj0 a₁ ha₁X1
        · intro x hx y hy
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h | h
          · subst y
            constructor
            · intro hadj
              exact ⟨(getElem_eq_iff hfnd hi hlast).mpr
                (hX2index d₁ hd₁X2 i hi hadj.symm), rfl⟩
            · rintro ⟨h, -⟩; rw [h]; exact (hX2adjlast d₁ hd₁X2).symm
          · subst y
            exact ⟨fun hadj => (hnob₂ i hi hadj.symm).elim,
              by rintro ⟨-, h⟩; exact (Set.disjoint_left.mp dBD hb₂B (h ▸ hd₁D)).elim⟩
          · subst y
            exact ⟨fun hadj => (hnoa₂ i hi hadj.symm).elim,
              by rintro ⟨-, h⟩; exact (Set.disjoint_left.mp dAD ha₂A (h ▸ hd₁D)).elim⟩
        · intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst y
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h | h
          · subst x
            constructor
            · intro hadj; exact (aAD a₁ ha₁A d₁ hd₁D hadj.symm).elim
            · rintro ⟨h, -⟩
              exact (Set.disjoint_left.mp dAD (h.symm ▸ ha₂A) hd₁D).elim
          · subst x
            constructor
            · intro hadj; exact (n02 hadj.symm).elim
            · rintro ⟨h, -⟩; exact (ne23 h).elim
          · subst x
            exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => e30⟩
      have hev := no_odd_hole hG.1.1 hhole
      simp only [List.length_append, List.length_cons, List.length_nil] at hev
      obtain ⟨m, hm⟩ := hfodd
      obtain ⟨n, hn⟩ := hev
      omega

/-! ## Minimal-counterexample assembly -/

/-- The first assertion of paper theorem 14.2. -/
theorem cubeMinorAttachmentContainment
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF5 G)
    (A B C D : Set V) (hcube : MaximalCube G A B C D)
    (F : Set V) (hF : F ⊆ (A ∪ B ∪ C ∪ D)ᶜ) (hFconn : ConnectedSet G F)
    (hFminor : ∀ v ∈ F, MinorForCube G A B C D v)
    (X : Set V) (hX : X = attachments G F (A ∪ B ∪ C ∪ D)) :
    X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D := by
  have := Fintype.ofFinite V
  classical
  subst X
  by_contra hlocal
  have hbadF : Bad G A B C D F := ⟨hF, hFconn, hFminor, hlocal⟩
  let P : ℕ → Prop := fun n => ∃ F₀ : Set V, Bad G A B C D F₀ ∧ F₀.ncard = n
  have hP : ∃ n, P n := ⟨F.ncard, F, hbadF, rfl⟩
  let n₀ : ℕ := Nat.find hP
  obtain ⟨F₀, hbad₀, hcard₀⟩ := Nat.find_spec hP
  have hmin : ∀ F' : Set V, F' ⊆ F₀ → F' ≠ F₀ → ¬ Bad G A B C D F' := by
    intro F' hsub hne hbad'
    have hlt : F'.ncard < F₀.ncard :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (Set.toFinite _)
    have hle : n₀ ≤ F'.ncard := Nat.find_min' hP ⟨F', hbad', rfl⟩
    omega
  rcases meets_diagonal hbad₀ with hAD | hBC
  · obtain ⟨⟨a, haX, haA⟩, ⟨d, hdX, hdD⟩⟩ := hAD
    obtain ⟨f, hF₀, hcfg⟩ :=
      exists_pathConfig hcube.1 F₀ hbad₀ hmin a d haX haA hdX hdD
    rcases hcfg.locX1 with hAB | hAC
    · rcases hcfg.locX2 with hBD | hCD
      · exact claim_one hG hcube hcfg hAB hBD
      · exact claim_three hG hcube hcfg hAB hCD
    · rcases hcfg.locX2 with hBD | hCD
      · exact claim_four hG hcube hcfg hAC hBD
      · exact claim_two hG hcube hcfg hAC hCD
  · obtain ⟨⟨b, hbX, hbB⟩, ⟨c, hcX, hcC⟩⟩ := hBC
    have hcube' : MaximalCube G B A D C := maximalCube_swap hcube
    have hbad₀' : Bad G B A D C F₀ := bad_swap hbad₀
    have hmin' : ∀ F' : Set V, F' ⊆ F₀ → F' ≠ F₀ → ¬ Bad G B A D C F' := by
      intro F' hsub hne hbad'
      exact hmin F' hsub hne (bad_swap hbad')
    have hU : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D := union4_swap A B C D
    have hbX' : b ∈ attachments G F₀ (B ∪ A ∪ D ∪ C) := by
      rw [hU]
      exact hbX
    have hcX' : c ∈ attachments G F₀ (B ∪ A ∪ D ∪ C) := by
      rw [hU]
      exact hcX
    obtain ⟨f, hF₀, hcfg⟩ :=
      exists_pathConfig hcube'.1 F₀ hbad₀' hmin' b c hbX' hbB hcX' hcC
    rcases hcfg.locX1 with hBA | hBD
    · rcases hcfg.locX2 with hAC | hDC
      · exact claim_one hG hcube' hcfg hBA hAC
      · exact claim_three hG hcube' hcfg hBA hDC
    · rcases hcfg.locX2 with hAC | hDC
      · exact claim_four hG hcube' hcfg hBD hAC
      · exact claim_two hG hcube' hcfg hBD hDC

end PaperLib.PerfectGraph.ProofLemmas.CubeMinorAttachmentContainmentCore
