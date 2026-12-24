/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorAttachments.PathConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.SquareConnectedAdjoin
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.FiveHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MajorNeighbourhood
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar

/-!
# The first two cases for a minor path

Let `f` be the path of a smallest set with spread attachments to a maximal cube in a graph in `F₅`.
This file rules out the two cases where the attachments of `f` without its last vertex lie in `A ∪
B` and those of `f` without its first vertex lie in `B ∪ D`, and where they lie in `A ∪ C` and `C ∪
D`.

## Main results

* `false_of_pathConfig_ab_bd`: the first case is impossible
* `false_of_pathConfig_ac_cd`: the second case is impossible

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
variable {V : Type*}

/-- Let `f` be a path as in `PathConfig` whose first vertex is complete to `A`, and let `i₀ ≥ 1` be
the least index of a vertex of `f` with a neighbour in `B`. If this vertex is complete to `B`, then
`i₀ = 1`. Otherwise a square of `(A, B)` through `a` and the first `i₀ + 1` vertices of `f` would
form a long prism. -/
private theorem eq_one_of_complete_B {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x)
    {i₀ : ℕ} (hi₀ : i₀ < f.length) (hi₀pos : 0 < i₀)
    (hminB : ∀ (j : ℕ) (hj : j < f.length), j < i₀ → ∀ b ∈ B, ¬ G.Adj (f[j]'hj) b)
    (hBcomp : ∀ b ∈ B, G.Adj (f[i₀]'hi₀) b) : i₀ = 1 := by
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hcfg.path.nodup
  have haA := hcfg.a_mem_A
  have hfne : ∀ (i : ℕ) (hi : i < f.length), ∀ w ∈ A ∪ B ∪ C ∪ D, f[i]'hi ≠ w := by
    rintro i hi w hw h
    exact hcfg.outside _ (List.getElem_mem hi) (h ▸ hw)
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left hcube.squareConnected haA
  have ha₂A : a₂ ∈ A := hsq.a₂_mem
  have hb₁B : b₁ ∈ B := hsq.b₁_mem
  have hb₂B : b₂ ∈ B := hsq.b₂_mem
  obtain ⟨e01, e12, e23, e30, -, -, ne01, ne02, -, -, ne13, ne23⟩ := square_adj hsq
  -- The edges between a pair `[x, y]` with `x ∈ A` and `y ∈ B`, and the first `i₀ + 1` vertices.
  have hcross : ∀ x ∈ A, ∀ y ∈ B, ∀ u ∈ [x, y], ∀ v ∈ f.take (i₀ + 1),
      (G.Adj u v ↔ (u = x ∧ v = f[0]'hfpos) ∨ (u = y ∧ v = f[i₀]'hi₀)) := by
    intro x hx y hy u hu v hv
    have hxy : x ≠ y := fun h => Set.disjoint_left.mp hcube.disjoint_A_B hx (h ▸ hy)
    obtain ⟨j, hj, hji, rfl⟩ := mem_take_iff_exists_getElem.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rw [hfnd.getElem_inj_iff (hi := hj) (hj := hfpos)]
      constructor
      · intro hadj
        exact Or.inl ⟨rfl, hcfg.eq_zero_of_adj_A j hj ⟨_, hx, hadj⟩⟩
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact (hAcomp _ hx hfpos).symm
        · exact absurd h hxy
    · rw [hfnd.getElem_inj_iff (hi := hj) (hj := hi₀)]
      constructor
      · intro hadj
        have hjnlt : ¬ j < i₀ := fun hlt => hminB j hj hlt _ hy hadj.symm
        exact Or.inr ⟨rfl, by omega⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h.symm hxy
        · rw [(hfnd.getElem_inj_iff (hi := hj) (hj := hi₀)).mpr h]
          exact (hBcomp _ hy).symm
  have hprism : FormPrism G ![a, a₂, f[0]'hfpos] ![b₁, b₂, f[i₀]'hi₀]
      [a, b₁] [a₂, b₂] (f.take (i₀ + 1)) :=
    formPrism_of_data e30.symm (hAcomp a haA hfpos).symm
      (hAcomp a₂ ha₂A hfpos).symm e12 (hBcomp b₁ hb₁B).symm
      (hBcomp b₂ hb₂B).symm ne01 ne02
      (hfne _ hi₀ a (Or.inl (Or.inl (Or.inl haA)))).symm ne13.symm ne23.symm
      (hfne _ hi₀ a₂ (Or.inl (Or.inl (Or.inl ha₂A)))).symm
      (hfne _ hfpos b₁ (Or.inl (Or.inl (Or.inr hb₁B))))
      (hfne _ hfpos b₂ (Or.inl (Or.inl (Or.inr hb₂B))))
      (fun he => by
        have := (hfnd.getElem_inj_iff (hi := hfpos) (hj := hi₀)).mp he
        omega)
      ⟨isPathList_pair e01, rfl, rfl⟩
      ⟨isPathList_pair e23.symm, rfl, rfl⟩ (isPathFrom_take_getElem hcfg.path hi₀)
      hsq.adj_iff_sides (hcross a haA b₁ hb₁B) (hcross a₂ ha₂A b₂ hb₂B)
  by_contra hne
  have hlong : 1 < pathLength (f.take (i₀ + 1)) := by
    simp only [pathLength, List.length_take]
    omega
  exact hG.not_isLongPrism ⟨_, _, _, _, _, hprism, Or.inr (Or.inr hlong)⟩

/-- Let `f` be a path as in `PathConfig` with at least three vertices, such that no vertex of `C`
has a neighbour in `f`. Suppose the first vertex of `f` is complete to `A` and has no neighbour in
`B`, and the second vertex of `f` is complete to `B`. Then adding the first vertex of `f` to `C`
and the second to `D` gives a cube. -/
private theorem isCube_insert_first_two {G : SimpleGraph V} {A B C D : Set V}
    (hcube : IsCube G A B C D) {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hk3 : 3 ≤ f.length)
    (hnoC : ∀ c ∈ C, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c (f[i]'hi))
    (hA0 : ∀ x ∈ A, G.Adj (f[0]'(by omega)) x) (hB0 : ∀ b ∈ B, ¬ G.Adj (f[0]'(by omega)) b)
    (hB1 : ∀ b ∈ B, G.Adj (f[1]'(by omega)) b) :
    IsCube G A B (C ∪ {f[0]'(by omega)}) (D ∪ {f[1]'(by omega)}) := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hcfg.path.nodup
  have hdD := hcfg.d_mem_D
  have hfout := hcfg.outside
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
  have hi1 : 1 < f.length := by omega
  have hf01 : G.Adj (f[0]'hfpos) (f[1]'hi1) := by
    rw [hcfg.path.adj_iff hfpos hi1]
    omega
  have hx0 : f[0]'hfpos ∉ A ∪ B ∪ C ∪ D := hfout _ (List.getElem_mem hfpos)
  have hx1 : f[1]'hi1 ∉ A ∪ B ∪ C ∪ D := hfout _ (List.getElem_mem hi1)
  have h01 : f[0]'hfpos ≠ f[1]'hi1 := fun he => by
    have := (hfnd.getElem_inj_iff (hi := hfpos) (hj := hi1)).mp he
    omega
  obtain ⟨c, hcC, hcd⟩ := exists_adj_of_mem_right dCD sCD hdD
  have hf0D : ∀ z ∈ D, ¬ G.Adj (f[0]'hfpos) z := by
    intro z hz hadj
    have hz0 := hcfg.eq_length_sub_one_of_adj_D 0 hfpos ⟨z, hz, hadj.symm⟩
    omega
  have hf1D : ∀ z ∈ D, ¬ G.Adj (f[1]'hi1) z := by
    intro z hz hadj
    have hz1 := hcfg.eq_length_sub_one_of_adj_D 1 hi1 ⟨z, hz, hadj.symm⟩
    omega
  have hsquare : IsSquare Gᶜ (C ∪ {f[0]'hfpos}) (D ∪ {f[1]'hi1})
      (f[0]'hfpos) d (f[1]'hi1) c := by
    refine ⟨?_, Or.inr rfl, Or.inl hcC, Or.inl hdD, Or.inr rfl⟩
    apply isHoleList_four
    · apply nodup_four
      · exact hfne _ (List.getElem_mem hfpos) d (hmD hdD)
      · exact h01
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
    · exact ⟨d, f[1]'hi1, c, hsquare, hcC⟩
    · exact ⟨c, d, f[0]'hfpos, isSquare_rev hsquare, hdD⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, nA, nB, nC.mono Set.subset_union_left,
    nD.mono Set.subset_union_left⟩, ⟨?_, ?_, ?_, ?_⟩, sAB, hsCD⟩
  · exact dAB
  · exact Set.disjoint_union_right.2 ⟨dAC, Set.disjoint_singleton_right.2 fun h => hx0 (hmA h)⟩
  · exact Set.disjoint_union_right.2 ⟨dAD, Set.disjoint_singleton_right.2 fun h => hx1 (hmA h)⟩
  · exact Set.disjoint_union_right.2 ⟨dBC, Set.disjoint_singleton_right.2 fun h => hx0 (hmB h)⟩
  · exact Set.disjoint_union_right.2 ⟨dBD, Set.disjoint_singleton_right.2 fun h => hx1 (hmB h)⟩
  · refine Set.disjoint_union_left.2
      ⟨Set.disjoint_union_right.2 ⟨dCD, ?_⟩, Set.disjoint_union_right.2 ⟨?_, ?_⟩⟩
    · exact Set.disjoint_singleton_right.2 fun h => hx1 (hmC h)
    · exact Set.disjoint_singleton_left.2 fun h => hx0 (hmD h)
    · exact Set.disjoint_singleton.2 h01
  · rintro x hx y (hyC | rfl)
    · exact cAC hx hyC
    · exact (hA0 x hx).symm
  · rintro x hx y (hyD | rfl)
    · exact cBD hx hyD
    · exact (hB1 x hx).symm
  · rintro x hx y (hyD | rfl)
    · exact aAD hx hyD
    · intro hadj
      have := hcfg.eq_zero_of_adj_A 1 hi1 ⟨x, hx, hadj⟩
      omega
  · rintro x hx y (hyC | rfl)
    · exact aBC hx hyC
    · exact fun hadj => hB0 x hx hadj.symm

/-- A path configuration `f` of odd length whose vertices have no neighbour in `C`, and whose
first vertex is complete to `A`, cannot exist in a maximal cube of a graph in `F₅`. -/
private theorem false_of_pathConfig_odd_complete_A
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hnoC : ∀ c ∈ C, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c (f[i]'hi))
    (hodd : Odd f.length)
    (hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x) : False := by
  classical
  have hfpos : 0 < f.length := by have := hcfg.len; omega
  have hk3 : 3 ≤ f.length := by
    obtain ⟨m, hm⟩ := hodd
    have := hcfg.len
    omega
  have hnoB0 : ∀ b ∈ B, ¬ G.Adj (f[0]'hfpos) b := by
    intro b hbB hfb
    obtain ⟨a', ha'A, hba'⟩ := exists_not_adj_left hcube.isCube.squareConnected hbB
    have hf0minor := hcfg.minor (f[0]'hfpos) (List.getElem_mem hfpos)
    have ha'N : a' ∈ G.neighborSet (f[0]'hfpos) ∩ (A ∪ B ∪ C ∪ D) ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using hAcomp a' ha'A hfpos,
        Or.inl (Or.inl (Or.inl ha'A))⟩, Or.inl ha'A⟩
    have hbN : b ∈ G.neighborSet (f[0]'hfpos) ∩ (A ∪ B ∪ C ∪ D) ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using hfb, Or.inl (Or.inl (Or.inr hbB))⟩,
        Or.inl hbB⟩
    exact hba' (hf0minor.2.2 ha'N hbN).symm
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
    have hi₀pos : 0 < i₀ := by
      by_contra h
      have hi₀zero : i₀ = 0 := by omega
      have hbzero : G.Adj (f[0]'hfpos) b₀ := by
        simpa only [i₀, hi₀zero] using hb₀
      exact hnoB0 b₀ hb₀B hbzero
    by_cases hBcomp : ∀ b ∈ B, G.Adj (f[i₀]'hi₀) b
    · -- Then `i₀ = 1`, and the first two vertices of `f` enlarge the maximal cube.
      have hi₀eq : i₀ = 1 :=
        eq_one_of_complete_B hG hcube.isCube hcfg hAcomp hi₀ hi₀pos hminB hBcomp
      have hB1 : ∀ b ∈ B, G.Adj (f[1]'(by omega)) b := by
        intro b hb
        simpa [hi₀eq] using hBcomp b hb
      have hnewcube := isCube_insert_first_two hcube.isCube hcfg hk3 hnoC
        (fun x hx => hAcomp x hx hfpos) hnoB0 hB1
      obtain ⟨-, -, hCeq, -⟩ := hcube.eq_of_subset hnewcube le_rfl le_rfl
        Set.subset_union_left Set.subset_union_left
      have hf0C : f[0]'hfpos ∈ C := by
        rw [hCeq]
        exact Or.inr (Set.mem_singleton _)
      exact hcfg.outside _ (List.getElem_mem hfpos) (Or.inl (Or.inr hf0C))
    · push Not at hBcomp
      obtain ⟨b', hb'B, hb'⟩ := hBcomp
      exact false_of_pathConfig_complete_A_partial_B hG hcube.isCube hcfg hAcomp i₀ hi₀ hi₀pos
        ⟨b₀, hb₀B, hb₀⟩ ⟨b', hb'B, hb'⟩ hminB
  · have hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj b (f[i]'hi) := by
      intro b hb i hi hadj
      exact hBF ⟨i, hi, b, hb, hadj.symm⟩
    exact false_of_pathConfig_complete_A_no_B hG hcube.isCube hcfg hAcomp hnoB

/-- Let `f` be a path as in `PathConfig`, let `a₁ ∈ A` be adjacent to the first vertex of `f`, let
`0 < n < |f|`, and let `Q` be a path in the cube from `s` to `t` that avoids `a₁`. Suppose `t` is
the only vertex of `Q` adjacent to `a₁`, and the only edge between `Q` and the first `n + 1`
vertices of `f` joins the `n`-th vertex of `f` to `s`. Then `a₁`, these vertices of `f` and `Q`, in
this order, form a hole. -/
private theorem isHoleList_cons_take_append {G : SimpleGraph V} {A B C D : Set V}
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d) {a₁ s t : V} {Q : List V}
    {n : ℕ} (hn0 : 0 < n) (hn : n < f.length) (ha₁A : a₁ ∈ A)
    (ha₁f : G.Adj a₁ (f[0]'(by omega))) (hQ : IsPathFrom G Q s t)
    (hQK : ∀ y ∈ Q, y ∈ A ∪ B ∪ C ∪ D) (ha₁Q : a₁ ∉ Q) (hQa₁ : ∀ y ∈ Q, G.Adj y a₁ ↔ y = t)
    (hfQ : ∀ (i : ℕ) (hi : i < f.length), i ≤ n → ∀ y ∈ Q,
      (G.Adj (f[i]'hi) y ↔ i = n ∧ y = s))
    (hlen : 2 ≤ n + Q.length) : IsHoleList G ([a₁] ++ f.take (n + 1) ++ Q) := by
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hcfg.path.nodup
  have hmem : ∀ x ∈ f.take (n + 1), ∃ (i : ℕ) (hi : i < f.length), i ≤ n ∧ f[i]'hi = x := by
    intro x hx
    obtain ⟨i, hi, hin, hix⟩ := mem_take_iff_exists_getElem.mp hx
    exact ⟨i, hi, by omega, hix⟩
  refine isHoleList_three_blocks (s₀ := a₁) (t₀ := a₁) ⟨isPathList_singleton G a₁, rfl, rfl⟩
    (isPathFrom_take_getElem hcfg.path hn) hQ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx hx'
    rw [List.mem_singleton] at hx
    rw [hx] at hx'
    exact hcfg.outside a₁ (List.take_subset _ _ hx') (Or.inl (Or.inl (Or.inl ha₁A)))
  · intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact ha₁Q
  · intro x hx hx'
    exact hcfg.outside x (List.take_subset _ _ hx) (hQK x hx')
  · intro x hx y hy
    rw [List.mem_singleton] at hx
    obtain ⟨i, hi, -, rfl⟩ := hmem y hy
    rw [hx, hfnd.getElem_inj_iff (hi := hi) (hj := hfpos)]
    constructor
    · intro hadj
      exact ⟨rfl, hcfg.eq_zero_of_adj_A i hi ⟨a₁, ha₁A, hadj⟩⟩
    · rintro ⟨-, rfl⟩
      exact ha₁f
  · intro x hx y hy
    obtain ⟨i, hi, hin, rfl⟩ := hmem x hx
    rw [hfQ i hi hin y hy, hfnd.getElem_inj_iff (hi := hi) (hj := hn)]
  · intro x hx y hy
    rw [List.mem_singleton] at hy
    rw [hy, hQa₁ x hx]
    simp
  · simp only [List.length_singleton, List.length_take]
    omega

/-- Let `a₁` be a vertex off the path `f`, adjacent to `x` but not to `y`. If no vertex of `f` is
adjacent to `x`, and only the last vertex of `f` is adjacent to `y`, then the only edges between
`a₁ :: f` and `[x, y]` are `a₁x` and the edge from the last vertex of `f` to `y`. -/
private theorem cross_cons_pair {G : SimpleGraph V} {f : List V} {a₁ x y : V} (hfnd : f.Nodup)
    (hlast : f.length - 1 < f.length) (ha₁f : a₁ ∉ f) (hxy : x ≠ y) (ha₁x : G.Adj a₁ x)
    (ha₁y : ¬ G.Adj a₁ y) (hfx : ∀ (j : ℕ) (hj : j < f.length), ¬ G.Adj (f[j]'hj) x)
    (hfy : ∀ (j : ℕ) (hj : j < f.length), G.Adj (f[j]'hj) y ↔ j = f.length - 1) :
    ∀ u ∈ a₁ :: f, ∀ v ∈ [x, y],
      (G.Adj u v ↔ (u = a₁ ∧ v = x) ∨ (u = f[f.length - 1]'hlast ∧ v = y)) := by
  have ha₁ne : ∀ (j : ℕ) (hj : j < f.length), f[j]'hj ≠ a₁ := fun j hj he =>
    ha₁f (he ▸ List.getElem_mem hj)
  intro u hu v hv
  simp only [List.mem_cons] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hu with hua₁ | huf
  · subst u
    rcases hv with hvx | hvy
    · subst v
      exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => ha₁x⟩
    · subst v
      constructor
      · exact fun hadj => absurd hadj ha₁y
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h hxy.symm
        · exact absurd h.symm (ha₁ne _ hlast)
  · obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp huf
    subst u
    rcases hv with hvx | hvy
    · subst v
      constructor
      · exact fun hadj => (hfx j hj hadj).elim
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h (ha₁ne j hj)
        · exact absurd h hxy
    · subst v
      constructor
      · intro hadj
        exact Or.inr ⟨(hfnd.getElem_inj_iff (hi := hj) (hj := hlast)).mpr ((hfy j hj).mp hadj), rfl⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact absurd h (ha₁ne j hj)
        · rw [h]
          exact (hfy _ hlast).mpr rfl

/-- Let `f` be a path as in `PathConfig` such that no vertex of `C` has a neighbour in `f`, and let
`a₁ b₁ b₂ a₂` be a square of `(A, B)`. Suppose `a₁` is adjacent to the first vertex of `f`, `a₂`
has no neighbour in `f`, and `b₂` is adjacent to the last vertex of `f` and to no other vertex of
`f`. Then `G` is not in `F₅`: for an edge `cd` between `C` and `D`, the path `a₁-f`, the edge
`a₂b₂` and the edge `cd` form a long prism. -/
private theorem false_of_square_back {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hnoC : ∀ c ∈ C, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c (f[i]'hi))
    {a₁ b₁ b₂ a₂ : V} (hsq : IsSquare G A B a₁ b₁ b₂ a₂)
    (ha₁P : G.Adj (f[0]'(by have := hcfg.len; omega)) a₁)
    (hnoa₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj a₂ (f[i]'hi))
    (hb₂f : ∀ (i : ℕ) (hi : i < f.length), G.Adj (f[i]'hi) b₂ ↔ i = f.length - 1) : False := by
  obtain ⟨⟨⟨-, dAC, dAD, dBC, -, dCD⟩, -, -, -, -⟩, ⟨cAC, cBD, aAD, aBC⟩, -, sCD⟩ := hcube
  have hfpath := hcfg.path
  have hk2 := hcfg.len
  have hfout := hcfg.outside
  have hdD := hcfg.d_mem_D
  have hadjD := hcfg.adj_d_iff
  have huniqA := hcfg.eq_zero_of_adj_A
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hfpath.nodup
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inl h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inr h)
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hfout z hz hw
  have ha₁A : a₁ ∈ A := hsq.a₁_mem
  have ha₂A : a₂ ∈ A := hsq.a₂_mem
  have hb₂B : b₂ ∈ B := hsq.b₂_mem
  obtain ⟨-, -, e23, e30, n02, -, -, ne02, -, -, -, ne23⟩ := square_adj hsq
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
    exact hjx.symm.trans ((hfnd.getElem_inj_iff (hi := hj) (hj := hfpos)).mpr hjzero)
  have hP₁ : IsPathFrom G (a₁ :: f) a₁ (f[f.length - 1]'hlast) := by
    exact isPathFrom_cons (isPathFrom_self hfpath hfpos) ha₁P.symm
      ha₁notf ha₁other
  have hP₂ : IsPathFrom G [a₂, b₂] a₂ b₂ :=
    ⟨isPathList_pair e23.symm, rfl, rfl⟩
  have hP₃ : IsPathFrom G [c, d] c d :=
    ⟨isPathList_pair hcd, rfl, rfl⟩
  have hb₂last : G.Adj (f[f.length - 1]'hlast) b₂ := (hb₂f _ hlast).mpr rfl
  have hdlast : G.Adj (f[f.length - 1]'hlast) d :=
    ((hadjD (f.length - 1) hlast).mpr rfl).symm
  have hcdne : c ≠ d := fun he => Set.disjoint_left.mp dCD hcC (he ▸ hdD)
  have hcross12long := cross_cons_pair hfnd hlast ha₁notf ne23.symm e30.symm n02
    (fun j hj hadj => hnoa₂ j hj hadj.symm) hb₂f
  have hcross13long := cross_cons_pair hfnd hlast ha₁notf hcdne (cAC ha₁A hcC) (aAD ha₁A hdD)
    (fun j hj hadj => hnoC c hcC j hj hadj.symm)
    (fun j hj => (G.adj_comm (f[j]'hj) d).trans (hadjD j hj))
  have hcross23long : ∀ u ∈ [a₂, b₂], ∀ v ∈ [c, d],
      (G.Adj u v ↔ (u = a₂ ∧ v = c) ∨ (u = b₂ ∧ v = d)) := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with hua₂ | hub₂ <;> rcases hv with hvc | hvd
    · subst u; subst v
      simp [cAC ha₂A hcC]
    · subst u; subst v
      simp [aAD ha₂A hdD, ne23.symm, hcdne.symm]
    · subst u; subst v
      simp [aBC hb₂B hcC, ne23, hcdne]
    · subst u; subst v
      simp [cBD hb₂B hdD]
  have hprism : FormPrism G
      ![a₁, a₂, c] ![f[f.length - 1]'hlast, b₂, d]
      (a₁ :: f) [a₂, b₂] [c, d] := by
    refine formPrism_of_data
      e30.symm (cAC ha₁A hcC) (cAC ha₂A hcC)
      hb₂last hdlast (cBD hb₂B hdD)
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
  exact hG.not_isLongPrism ⟨_, _, _, _, _, hprism, Or.inl hlong⟩

/-- In the setting of `false_of_pathConfig_odd_not_complete_A`, the vertex `b₂` of the square has
a neighbour in `f`. Otherwise `a₁-f-d-b₂-a₂-a₁` is a hole, and it has odd length since `f` has an
odd number of vertices. -/
private theorem exists_adj_of_odd_pathConfig {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d) (hodd : Odd f.length)
    {a₁ b₁ b₂ a₂ : V} (hsq : IsSquare G A B a₁ b₁ b₂ a₂) (hfpos : 0 < f.length)
    (ha₁f : G.Adj (f[0]'hfpos) a₁)
    (hnoa₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj a₂ (f[i]'hi)) :
    ∃ (i : ℕ) (hi : i < f.length), G.Adj b₂ (f[i]'hi) := by
  obtain ⟨⟨⟨-, -, dAD, -, dBD, -⟩, -, -, -, -⟩, ⟨-, cBD, aAD, -⟩, -, -⟩ := hcube
  have hk2 := hcfg.len
  have hdD := hcfg.d_mem_D
  have ha₁A : a₁ ∈ A := hsq.a₁_mem
  have ha₂A : a₂ ∈ A := hsq.a₂_mem
  have hb₂B : b₂ ∈ B := hsq.b₂_mem
  obtain ⟨-, -, e23, e30, n02, -, -, ne02, ne03, -, -, ne23⟩ := square_adj hsq
  have hda₁ : d ≠ a₁ := fun he => Set.disjoint_left.mp dAD ha₁A (he ▸ hdD)
  have hdb₂ : d ≠ b₂ := fun he => Set.disjoint_left.mp dBD hb₂B (he ▸ hdD)
  have hda₂ : d ≠ a₂ := fun he => Set.disjoint_left.mp dAD ha₂A (he ▸ hdD)
  by_contra hnone
  push Not at hnone
  have hhole : IsHoleList G ([a₁] ++ f.take (f.length - 1 + 1) ++ [d, b₂, a₂]) := by
    refine isHoleList_cons_take_append hcfg (n := f.length - 1) (by omega) (by omega) ha₁A
      ha₁f.symm
      ⟨isPathList_of_two_edges (by simp [hdb₂, hda₂, ne23]) (cBD hb₂B hdD).symm e23
        (fun h => aAD ha₂A hdD h.symm), rfl, rfl⟩ ?_ ?_ ?_ ?_ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl)
      exacts [Or.inr hdD, Or.inl (Or.inl (Or.inr hb₂B)), Or.inl (Or.inl (Or.inl ha₂A))]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hda₁.symm, ne02, ne03⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact iff_of_false (fun h => aAD ha₁A hdD h.symm) hda₂
      · exact iff_of_false (fun h => n02 h.symm) ne23
      · exact iff_of_true e30 rfl
    · intro i hi _ y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · rw [G.adj_comm, hcfg.adj_d_iff i hi]
        simp
      · exact iff_of_false (fun h => hnone i hi h.symm) (fun h => hdb₂ h.2.symm)
      · exact iff_of_false (fun h => hnoa₂ i hi h.symm) (fun h => hda₂ h.2.symm)
  have hev := PaperLib.SimpleGraph.IsBerge.even_of_isHoleList hG.isBerge hhole
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_take] at hev
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨k, hk⟩ := hev
  omega

/-- A step of `false_of_pathConfig_odd_not_complete_A`. Let `a₁-f₀-⋯-f_{i₀}-b₂-a₂-a₁` be a hole,
where `f_{i₀}` is the only neighbour of `b₂` among `f₀, …, f_{i₀}`. Then `i₀` is the last index of
`f`. Otherwise, for a neighbour `c ∈ C` of `d`, `a₁-f₀-⋯-f_{i₀}-b₂-d-c-a₁` is a hole whose length
has the other parity, so one of the two holes is odd. -/
private theorem eq_last_of_isHoleList_take {G : SimpleGraph V} {A B C D : Set V} (hG : InF5 G)
    (hcube : IsCube G A B C D) {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hnoC : ∀ c ∈ C, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c (f[i]'hi)) {i₀ : ℕ}
    (hi₀pos : 0 < i₀) (hi₀ : i₀ < f.length) {a₁ b₂ a₂ : V} (ha₁A : a₁ ∈ A) (hb₂B : b₂ ∈ B)
    (ha₁f : G.Adj (f[0]'(by omega)) a₁) (ne02 : a₁ ≠ b₂) (n02 : ¬ G.Adj a₁ b₂)
    (hb₂take : ∀ (j : ℕ) (hj : j < f.length), j ≤ i₀ → (G.Adj (f[j]'hj) b₂ ↔ j = i₀))
    (hhole₂ : IsHoleList G ([a₁] ++ f.take (i₀ + 1) ++ [b₂, a₂])) : i₀ = f.length - 1 := by
  obtain ⟨⟨⟨-, dAC, dAD, dBC, dBD, dCD⟩, -, -, -, -⟩,
    ⟨cAC, cBD, aAD, aBC⟩, -, sCD⟩ := hcube
  have hdD := hcfg.d_mem_D
  have hda₁ : d ≠ a₁ := fun he => Set.disjoint_left.mp dAD ha₁A (he ▸ hdD)
  have hdb₂ : d ≠ b₂ := fun he => Set.disjoint_left.mp dBD hb₂B (he ▸ hdD)
  by_contra hne
  obtain ⟨c, hcC, hcd⟩ := exists_adj_of_mem_right dCD sCD hdD
  have hcd' : c ≠ d := fun he => Set.disjoint_left.mp dCD hcC (he ▸ hdD)
  have hb₂c : b₂ ≠ c := fun he => Set.disjoint_left.mp dBC hb₂B (he ▸ hcC)
  have hhole₃ : IsHoleList G ([a₁] ++ f.take (i₀ + 1) ++ [b₂, d, c]) := by
    refine isHoleList_cons_take_append hcfg hi₀pos hi₀ ha₁A ha₁f.symm
      ⟨isPathList_of_two_edges (by simp [hdb₂.symm, hb₂c, hcd'.symm]) (cBD hb₂B hdD) hcd.symm
        (aBC hb₂B hcC), rfl, rfl⟩ ?_ ?_ ?_ ?_ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl)
      exacts [Or.inl (Or.inl (Or.inr hb₂B)), Or.inr hdD, Or.inl (Or.inr hcC)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ne02, hda₁.symm, fun he => Set.disjoint_left.mp dAC ha₁A (he ▸ hcC)⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact iff_of_false (fun h => n02 h.symm) hb₂c
      · exact iff_of_false (fun h => aAD ha₁A hdD h.symm) hcd'.symm
      · exact iff_of_true (cAC ha₁A hcC).symm rfl
    · intro i hi hii y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · rw [hb₂take i hi hii]
        simp
      · refine iff_of_false (fun h => ?_) (fun h => hdb₂ h.2)
        have := (hcfg.adj_d_iff i hi).mp h.symm
        omega
      · exact iff_of_false (fun h => hnoC _ hcC i hi h.symm) (fun h => hb₂c h.2.symm)
  have hev₂ := PaperLib.SimpleGraph.IsBerge.even_of_isHoleList hG.isBerge hhole₂
  have hev₃ := PaperLib.SimpleGraph.IsBerge.even_of_isHoleList hG.isBerge hhole₃
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_take]
    at hev₂ hev₃
  obtain ⟨m, hm⟩ := hev₂
  obtain ⟨k, hk⟩ := hev₃
  omega

/-- A path configuration `f` of odd length whose vertices have no neighbour in `C`, and whose
first vertex is not complete to `A`, cannot exist in a maximal cube of a graph in `F₅`. -/
private theorem false_of_pathConfig_odd_not_complete_A
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hnoC : ∀ c ∈ C, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c (f[i]'hi))
    (hodd : Odd f.length)
    (hnotAcomp : ¬ ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x) : False := by
  classical
  obtain ⟨-, -, sAB, -⟩ := hcube.isCube
  have hk2 := hcfg.len
  have hfpos : 0 < f.length := by omega
  have hfnd : f.Nodup := hcfg.path.nodup
  push Not at hnotAcomp
  obtain ⟨a', ha'A, h0, ha'non⟩ := hnotAcomp
  obtain ⟨a₁, b₁, b₂, a₂, hsq, ha₁P, ha₂P⟩ :=
    exists_square_cross_left sAB {x : V | G.Adj (f[0]'hfpos) x}
      ⟨a, hcfg.a_mem_A, ((hcfg.adj_a_iff 0 hfpos).mpr rfl).symm⟩ ⟨a', ha'A, ha'non⟩
  have ha₁f : G.Adj (f[0]'hfpos) a₁ := ha₁P
  have ha₁A : a₁ ∈ A := hsq.a₁_mem
  have ha₂A : a₂ ∈ A := hsq.a₂_mem
  have hb₂B : b₂ ∈ B := hsq.b₂_mem
  obtain ⟨-, -, e23, e30, n02, -, -, ne02, ne03, -, -, ne23⟩ := square_adj hsq
  have hnoa₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj a₂ (f[i]'hi) := by
    intro i hi hadj
    have hi0 := hcfg.eq_zero_of_adj_A i hi ⟨a₂, ha₂A, hadj⟩
    subst i
    exact ha₂P hadj.symm
  -- `b₂` has a neighbour in `f`: otherwise `a₁-f-d-b₂-a₂-a₁` is an odd hole.
  have hb₂F : ∃ (i : ℕ) (hi : i < f.length), G.Adj b₂ (f[i]'hi) :=
    exists_adj_of_odd_pathConfig hG hcube.isCube hcfg hodd hsq hfpos ha₁f hnoa₂
  -- Let `i₀` be the least index of a neighbour of `b₂` in `f`.
  let Q : ℕ → Prop := fun i => ∃ hi : i < f.length, G.Adj b₂ (f[i]'hi)
  have hQ : ∃ i, Q i := hb₂F
  let i₀ : ℕ := Nat.find hQ
  obtain ⟨hi₀, hb₂i⟩ := Nat.find_spec hQ
  have hminb₂ : ∀ (j : ℕ) (hj : j < f.length), j < i₀ → ¬ G.Adj b₂ (f[j]'hj) := by
    intro j hj hji hadj
    have hle : i₀ ≤ j := Nat.find_min' hQ ⟨hj, hadj⟩
    omega
  have hi₀pos : 0 < i₀ := by
    by_contra h
    have hi₀zero : i₀ = 0 := by omega
    have hb₂0 : G.Adj b₂ (f[0]'hfpos) := by
      simpa only [i₀, hi₀zero] using hb₂i
    have hf0minor := hcfg.minor (f[0]'hfpos) (List.getElem_mem hfpos)
    have ha₁N : a₁ ∈ G.neighborSet (f[0]'hfpos) ∩ (A ∪ B ∪ C ∪ D) ∩ (A ∪ C) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using ha₁f, Or.inl (Or.inl (Or.inl ha₁A))⟩,
        Or.inl ha₁A⟩
    have hb₂N : b₂ ∈ G.neighborSet (f[0]'hfpos) ∩ (A ∪ B ∪ C ∪ D) ∩ (B ∪ D) :=
      ⟨⟨by simpa [SimpleGraph.mem_neighborSet] using hb₂0.symm, Or.inl (Or.inl (Or.inr hb₂B))⟩,
        Or.inl hb₂B⟩
    exact n02 (hf0minor.2.2 ha₁N hb₂N)
  have hb₂take : ∀ (j : ℕ) (hj : j < f.length), j ≤ i₀ → (G.Adj (f[j]'hj) b₂ ↔ j = i₀) := by
    intro j hj hji
    constructor
    · intro hadj
      by_contra hne
      exact hminb₂ j hj (by omega) hadj.symm
    · intro h
      rw [(hfnd.getElem_inj_iff (hi := hj) (hj := hi₀)).mpr h]
      exact hb₂i.symm
  -- The hole `a₁-f₀-⋯-f_{i₀}-b₂-a₂-a₁` shows that `i₀` is even.
  have hhole₂ : IsHoleList G ([a₁] ++ f.take (i₀ + 1) ++ [b₂, a₂]) := by
    refine isHoleList_cons_take_append hcfg hi₀pos hi₀ ha₁A ha₁f.symm
      ⟨isPathList_pair e23, rfl, rfl⟩ ?_ ?_ ?_ ?_ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl)
      exacts [Or.inl (Or.inl (Or.inr hb₂B)), Or.inl (Or.inl (Or.inl ha₂A))]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ne02, ne03⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact iff_of_false (fun h => n02 h.symm) ne23
      · exact iff_of_true e30 rfl
    · intro i hi hii y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · rw [hb₂take i hi hii]
        simp
      · exact iff_of_false (fun h => hnoa₂ i hi h.symm) (fun h => ne23 h.2.symm)
  -- If `i₀` is not the last index, then `a₁-f₀-⋯-f_{i₀}-b₂-d-c-a₁` is a hole of odd length.
  have hi₀last : i₀ = f.length - 1 :=
    eq_last_of_isHoleList_take hG hcube.isCube hcfg hnoC hi₀pos hi₀ ha₁A hb₂B ha₁f ne02 n02
      hb₂take hhole₂
  have hb₂f : ∀ (i : ℕ) (hi : i < f.length), G.Adj (f[i]'hi) b₂ ↔ i = f.length - 1 := by
    intro i hi
    rw [← hi₀last]
    exact hb₂take i hi (by omega)
  exact false_of_square_back hG hcube.isCube hcfg hnoC hsq ha₁f hnoa₂ hb₂f

/-- Let `f` be a path with at least two vertices, and let `E ⊆ A ∪ B ∪ C ∪ D`. Suppose the
attachments of `f` without its last vertex lie in a set `S` disjoint from `E`, and those of `f`
without its first vertex lie in a set `T` disjoint from `E`. Then no vertex of `E` has a neighbour
in `f`. -/
private theorem not_adj_of_attachments_subset {G : SimpleGraph V} {A B C D E S T : Set V}
    {f : List V} (hk2 : 2 ≤ f.length) (hE : E ⊆ A ∪ B ∪ C ∪ D)
    (hX1 : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ S)
    (hX2 : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ T)
    (hES : Disjoint E S) (hET : Disjoint E T) :
    ∀ e ∈ E, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj e (f[i]'hi) := by
  intro e he i hi hadj
  by_cases hilast : i + 1 < f.length
  · exact Set.disjoint_left.mp hES he
      (hX1 ⟨hE he, f[i]'hi, getElem_mem_dropLast hi hilast, hadj⟩)
  · exact Set.disjoint_left.mp hET he
      (hX2 ⟨hE he, f[i]'hi, getElem_mem_tail hi (by omega), hadj⟩)

/-- Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `f` be a path as in
`PathConfig`. Then the attachments of `f` without its last vertex do not lie in `A ∪ B` while those
of `f` without its first vertex lie in `B ∪ D`. -/
theorem false_of_pathConfig_ab_bd
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hX1 : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ B)
    (hX2 : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) : False := by
  have hc := hcube.isCube
  have hnoC := not_adj_of_attachments_subset hcfg.len (fun _ h => Or.inl (Or.inr h)) hX1 hX2
    (Set.disjoint_union_right.mpr ⟨hc.disjoint_A_C.symm, hc.disjoint_B_C.symm⟩)
    (Set.disjoint_union_right.mpr ⟨hc.disjoint_B_C.symm, hc.disjoint_C_D⟩)
  rcases Nat.even_or_odd f.length with heven | hodd
  · exact false_of_pathConfig_even hG hc hcfg hnoC heven
  · by_cases hAcomp : ∀ x ∈ A, ∀ (h0 : 0 < f.length), G.Adj (f[0]'h0) x
    · exact false_of_pathConfig_odd_complete_A hG hcube hcfg hnoC hodd hAcomp
    · exact false_of_pathConfig_odd_not_complete_A hG hcube hcfg hnoC hodd hAcomp

/-- Let `f` be a path as in `PathConfig` with no edges between `B` and `f`, and let `a b₁ b₂ a₂` be
a square of `(A, B)` such that `a₂` has no neighbour in `f`. Then the paths `b₁`, `a₂-b₂` and `f-d`
link `a` onto the triangle `b₁ b₂ d`. -/
private theorem vertexLinkedOntoTriangle_of_square {G : SimpleGraph V} {A B C D : Set V}
    (hcube : IsCube G A B C D) {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hnoB : ∀ b ∈ B, ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj b (f[i]'hi))
    {b₁ b₂ a₂ : V} (hsq : IsSquare G A B a b₁ b₂ a₂)
    (hnoa₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj a₂ (f[i]'hi)) :
    VertexLinkedOntoTriangle G a b₁ b₂ d [b₁] [a₂, b₂] (f ++ [d]) := by
  obtain ⟨⟨⟨-, -, dAD, -, dBD, -⟩, -, -, -, -⟩, ⟨-, cBD, aAD, -⟩, -, -⟩ := hcube
  have hfpos : 0 < f.length := by have := hcfg.len; omega
  have hdD := hcfg.d_mem_D
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D :=
    fun h => Or.inl (Or.inl (Or.inr h))
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hfne : ∀ z ∈ f, ∀ w, w ∈ A ∪ B ∪ C ∪ D → z ≠ w := by
    rintro z hz w hw rfl
    exact hcfg.outside z hz hw
  have ha₂A : a₂ ∈ A := hsq.a₂_mem
  have hb₁B : b₁ ∈ B := hsq.b₁_mem
  have hb₂B : b₂ ∈ B := hsq.b₂_mem
  obtain ⟨e01, e12, e23, e30, -, n13, -, -, -, ne12, ne13, ne23⟩ := square_adj hsq
  have hP₃ := hcfg.isPathFrom_append
  refine ⟨⟨isPathList_singleton G b₁, isPathList_pair e23.symm,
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
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => cBD hb₁B hdD⟩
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
        · intro hadj; exact (aAD ha₂A hdD hadj).elim
        · rintro ⟨h, -⟩
          exact absurd h ne23.symm
      · subst x
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => cBD hb₂B hdD⟩
  · exact ⟨b₁, by simp, e01⟩
  · exact ⟨a₂, by simp, e30.symm⟩
  · exact ⟨f[0]'hfpos, List.mem_append_left _ (List.getElem_mem hfpos),
      (hcfg.adj_a_iff 0 hfpos).mpr rfl⟩

/-- Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `f` be a path as in
`PathConfig`. Then the attachments of `f` without its last vertex do not lie in `A ∪ C` while those
of `f` without its first vertex lie in `C ∪ D`. -/
theorem false_of_pathConfig_ac_cd
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hX1 : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ C)
    (hX2 : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ C ∪ D) : False := by
  have hc := hcube.isCube
  have hfpos : 0 < f.length := by have := hcfg.len; omega
  have hnoB := not_adj_of_attachments_subset hcfg.len (fun _ h => Or.inl (Or.inl (Or.inr h)))
    hX1 hX2 (Set.disjoint_union_right.mpr ⟨hc.disjoint_A_B.symm, hc.disjoint_B_C⟩)
    (Set.disjoint_union_right.mpr ⟨hc.disjoint_B_C, hc.disjoint_B_D⟩)
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_of_mem_left hc.squareConnected hcfg.a_mem_A
  have haf : G.Adj (f[0]'hfpos) a := ((hcfg.adj_a_iff 0 hfpos).mpr rfl).symm
  by_cases ha₂f : G.Adj (f[0]'hfpos) a₂
  · exact false_of_pathConfig_square_front hG hc hcfg hsq haf ha₂f hnoB
  · -- Then `a` can be linked onto the triangle `b₁ b₂ d`, so it has two neighbours in it.
    have hnoa₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj a₂ (f[i]'hi) := by
      intro i hi hadj
      have hi0 := hcfg.eq_zero_of_adj_A i hi ⟨a₂, hsq.a₂_mem, hadj⟩
      subst i
      exact ha₂f hadj.symm
    obtain ⟨-, -, -, -, n02, -⟩ := square_adj hsq
    rcases adj_two_of_linked_onto_triangle G hG.isBerge a b₁ b₂ d
      ⟨_, _, _, vertexLinkedOntoTriangle_of_square hc hcfg hnoB hsq hnoa₂⟩ with
      ⟨-, hab₂⟩ | ⟨-, had⟩ | ⟨hab₂, -⟩
    · exact n02 hab₂
    · exact hc.anticomplete_A_D hcfg.a_mem_A hcfg.d_mem_D had
    · exact n02 hab₂

end PaperLib.PerfectGraph
end
