/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.SquareConnectedAdjoin
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.FiveHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MajorNeighbourhood
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorAttachments.TwoCases
import Mathlib.Tactic.TypeStar

/-!
# Proof that minor vertices attach to two sides

This file proves that a connected set of minor vertices outside a maximal cube in a graph in `F₅`
has its attachments in one of `A ∪ B`, `C ∪ D`, `A ∪ C` and `B ∪ D`. It takes a smallest
counterexample, which is a path, and rules out the remaining cases for the attachments of the path
without its first or last vertex.

## Main results

* `minor_attachments_subset_of_maximalCube`: the attachments lie in two sides

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
variable {V : Type*}

/-- The ends of a path `f` outside a set `K`. Here `X1` is the set of attachments in `K` of `f`
without its last vertex, `X2` is the set of attachments of `f` without its first vertex, and these
two sets are disjoint. So every vertex of `X1` sees only the first vertex of `f`, and every vertex
of `X2` sees only the last vertex of `f`. -/
private structure EndAttachments (G : SimpleGraph V) (K : Set V) (f : List V) (X1 X2 : Set V) :
    Prop where
  path : IsPathList G f
  two_le : 2 ≤ f.length
  outside : ∀ z ∈ f, z ∉ K
  disjoint : Disjoint X1 X2
  subset_left : X1 ⊆ K
  subset_right : X2 ⊆ K
  mem_left : ∀ x ∈ K, ∀ (i : ℕ) (hi : i < f.length), i + 1 < f.length →
    G.Adj x (f[i]'hi) → x ∈ X1
  mem_right : ∀ x ∈ K, ∀ (i : ℕ) (hi : i < f.length), 1 ≤ i → G.Adj x (f[i]'hi) → x ∈ X2
  adj_left_iff : ∀ x ∈ X1, ∀ (i : ℕ) (hi : i < f.length), G.Adj x (f[i]'hi) ↔ i = 0
  adj_right_iff : ∀ x ∈ X2, ∀ (i : ℕ) (hi : i < f.length),
    G.Adj x (f[i]'hi) ↔ i = f.length - 1

/-- A path outside `K` with at least two vertices whose two attachment sets are disjoint satisfies
`EndAttachments`. A vertex of the first set has a neighbour in `f` without its last vertex, and it
has no neighbour in `f` without its first vertex, so its only neighbour in `f` is the first vertex.
The second set is symmetric. -/
private theorem endAttachments_of_disjoint {G : SimpleGraph V} {K : Set V} {f : List V}
    (hf : IsPathList G f) (h2 : 2 ≤ f.length) (hout : ∀ z ∈ f, z ∉ K)
    (hdisj : Disjoint (attachments G {z : V | z ∈ f.dropLast} K)
      (attachments G {z : V | z ∈ f.tail} K)) :
    EndAttachments G K f (attachments G {z : V | z ∈ f.dropLast} K)
      (attachments G {z : V | z ∈ f.tail} K) := by
  have hleft : ∀ x ∈ attachments G {z : V | z ∈ f.dropLast} K, ∀ (i : ℕ) (hi : i < f.length),
      G.Adj x (f[i]'hi) → i = 0 := by
    intro x hx i hi hadj
    by_contra hi0
    exact Set.disjoint_left.mp hdisj hx ⟨hx.1, f[i]'hi, getElem_mem_tail hi (by omega), hadj⟩
  have hright : ∀ x ∈ attachments G {z : V | z ∈ f.tail} K, ∀ (i : ℕ) (hi : i < f.length),
      G.Adj x (f[i]'hi) → i = f.length - 1 := by
    intro x hx i hi hadj
    by_contra hilast
    exact Set.disjoint_left.mp hdisj
      ⟨hx.1, f[i]'hi, getElem_mem_dropLast hi (by omega), hadj⟩ hx
  refine ⟨hf, h2, hout, hdisj, fun x hx => hx.1, fun x hx => hx.1,
    fun x hx i hi hin hadj => ⟨hx, f[i]'hi, getElem_mem_dropLast hi hin, hadj⟩,
    fun x hx i hi hi1 hadj => ⟨hx, f[i]'hi, getElem_mem_tail hi hi1, hadj⟩, ?_, ?_⟩
  · intro x hx i hi
    refine ⟨hleft x hx i hi, ?_⟩
    rintro rfl
    obtain ⟨-, z, hz, hxz⟩ := id hx
    obtain ⟨j, hj, -, rfl⟩ := mem_dropLast_iff_exists_getElem.mp hz
    obtain rfl := hleft x hx j hj hxz
    exact hxz
  · intro x hx i hi
    refine ⟨hright x hx i hi, ?_⟩
    rintro rfl
    obtain ⟨-, z, hz, hxz⟩ := id hx
    obtain ⟨j, hj, -, rfl⟩ := mem_tail_iff_exists_getElem.mp hz
    obtain rfl := hright x hx j hj hxz
    exact hxz

namespace EndAttachments

variable {G : SimpleGraph V} {K : Set V} {f : List V} {X1 X2 : Set V}

/-- A vertex of `f` differs from every vertex of `K`. -/
private theorem ne_of_mem (h : EndAttachments G K f X1 X2) {z w : V} (hz : z ∈ f) (hw : w ∈ K) :
    z ≠ w := by
  rintro rfl
  exact h.outside z hz hw

/-- A vertex of `X1` is adjacent to the first vertex of `f`. -/
private theorem adj_head (h : EndAttachments G K f X1 X2) {x : V} (hx : x ∈ X1)
    (hpos : 0 < f.length) : G.Adj x (f[0]'hpos) :=
  (h.adj_left_iff x hx 0 hpos).mpr rfl

/-- A vertex of `X2` is adjacent to the last vertex of `f`. -/
private theorem adj_last (h : EndAttachments G K f X1 X2) {x : V} (hx : x ∈ X2)
    (hlast : f.length - 1 < f.length) : G.Adj x (f[f.length - 1]'hlast) :=
  (h.adj_right_iff x hx _ hlast).mpr rfl

/-- A vertex of `X1` is adjacent to a vertex `v` of `f` exactly when `v` is the first vertex. -/
private theorem adj_iff_eq_head (h : EndAttachments G K f X1 X2) {x : V} (hx : x ∈ X1)
    (hpos : 0 < f.length) {v : V} (hv : v ∈ f) : G.Adj x v ↔ v = f[0]'hpos := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [h.adj_left_iff x hx i hi, List.Nodup.getElem_inj_iff h.path.nodup]

/-- A vertex of `X2` is adjacent to a vertex `v` of `f` exactly when `v` is the last vertex. -/
private theorem adj_iff_eq_last (h : EndAttachments G K f X1 X2) {x : V} (hx : x ∈ X2)
    (hlast : f.length - 1 < f.length) {v : V} (hv : v ∈ f) :
    G.Adj x v ↔ v = f[f.length - 1]'hlast := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [h.adj_right_iff x hx i hi, List.Nodup.getElem_inj_iff h.path.nodup]

/-- A vertex of `K` outside `X1` and `X2` has no neighbour in `f`, since every vertex of `f` lies in
`f` without its last vertex or in `f` without its first vertex. -/
private theorem not_adj (h : EndAttachments G K f X1 X2) {x : V} (hxK : x ∈ K) (h1 : x ∉ X1)
    (h2 : x ∉ X2) (i : ℕ) (hi : i < f.length) : ¬ G.Adj x (f[i]'hi) := by
  intro hadj
  by_cases hin : i + 1 < f.length
  · exact h1 (h.mem_left x hxK i hi hin hadj)
  · exact h2 (h.mem_right x hxK i hi (by have := h.two_le; omega) hadj)

/-- Let `p ∈ X1`, and let `Q` be a path in `K` from `q ∈ X2` to `r` that avoids `p`. Suppose `r` is
the only neighbour of `p` in `Q`, and no vertex of `Q` other than `q` lies in `X1` or `X2`. Then
`p`, then `f`, then `Q` is a hole. -/
private theorem isHoleList (h : EndAttachments G K f X1 X2) {p q r : V} {Q : List V}
    (hp : p ∈ X1) (hQ : IsPathFrom G Q q r) (hQK : ∀ y ∈ Q, y ∈ K) (hpQ : p ∉ Q) (hq : q ∈ X2)
    (hQX : ∀ y ∈ Q, y ≠ q → y ∉ X1 ∧ y ∉ X2) (hQp : ∀ y ∈ Q, G.Adj y p ↔ y = r) :
    IsHoleList G ([p] ++ f ++ Q) := by
  have h2 := h.two_le
  have hfpos : 0 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  refine isHoleList_three_blocks (s₀ := p) (t₀ := p) ⟨isPathList_singleton G p, rfl, rfl⟩
    (isPathFrom_self h.path hfpos) hQ ?_ ?_ (fun x hx hxQ => h.outside x hx (hQK x hxQ))
    ?_ ?_ ?_ (by simp only [List.length_singleton]; omega)
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact fun hxf => h.outside x hxf (h.subset_left hp)
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact hpQ
  · intro x hx y hy
    rw [List.mem_singleton] at hx
    subst hx
    rw [h.adj_iff_eq_head hp hfpos hy]
    simp
  · intro x hx y hy
    rw [G.adj_comm]
    by_cases hyq : y = q
    · subst hyq
      rw [h.adj_iff_eq_last hq hlast hx]
      simp
    · obtain ⟨hy1, hy2⟩ := hQX y hy hyq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact iff_of_false (h.not_adj (hQK y hy) hy1 hy2 i hi) fun h' => hyq h'.2
  · intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    rw [hQp x hx]
    simp

end EndAttachments

/-- A minor vertex for the cube with a neighbour `x ∈ A ∪ C` and a neighbour `y ∈ B ∪ D` has `x`
adjacent to `y`. -/
private theorem adj_of_minorForCube {G : SimpleGraph V} {A B C D : Set V} {v x y : V}
    (hv : MinorForCube G A B C D v) (hx : G.Adj v x) (hxAC : x ∈ A ∪ C) (hy : G.Adj v y)
    (hyBD : y ∈ B ∪ D) : G.Adj x y :=
  hv.2.2
    ⟨⟨hx, hxAC.elim (fun h => Or.inl (Or.inl (Or.inl h))) fun h => Or.inl (Or.inr h)⟩, hxAC⟩
    ⟨⟨hy, hyBD.elim (fun h => Or.inl (Or.inl (Or.inr h))) Or.inr⟩, hyBD⟩

/-- Add an edge `uv` outside a cube to its first two sides, `u` to `A` and `v` to `B`. Suppose `u`
is complete to `C` and anticomplete to `D`, `v` is complete to `D` and anticomplete to `C`, and
`u`, `v`, `b`, `a` is a square for some `a ∈ A` and `b ∈ B`. Then the result is a cube. -/
private theorem isCube_union_AB {G : SimpleGraph V} {A B C D : Set V} (hcube : IsCube G A B C D)
    {u v a b : V} (hu : u ∉ A ∪ B ∪ C ∪ D) (hv : v ∉ A ∪ B ∪ C ∪ D) (huv : u ≠ v)
    (huC : ∀ c ∈ C, G.Adj u c) (hvD : ∀ d ∈ D, G.Adj v d)
    (huD : ∀ d ∈ D, ¬ G.Adj u d) (hvC : ∀ c ∈ C, ¬ G.Adj v c)
    (haA : a ∈ A) (hbB : b ∈ B) (hsq : IsSquare G (A ∪ {u}) (B ∪ {v}) u v b a) :
    IsCube G (A ∪ {u}) (B ∪ {v}) C D := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  have hmA : ∀ {x : V}, x ∈ A → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {x : V}, x ∈ B → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {x : V}, x ∈ C → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {x : V}, x ∈ D → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  refine ⟨⟨⟨(dAB.union_right (Set.disjoint_singleton_right.mpr fun h => hv (hmA h))).union_left
      ((Set.disjoint_singleton_left.mpr fun h => hu (hmB h)).union_right
        (Set.disjoint_singleton.mpr huv)),
    dAC.union_left (Set.disjoint_singleton_left.mpr fun h => hu (hmC h)),
    dAD.union_left (Set.disjoint_singleton_left.mpr fun h => hu (hmD h)),
    dBC.union_left (Set.disjoint_singleton_left.mpr fun h => hv (hmC h)),
    dBD.union_left (Set.disjoint_singleton_left.mpr fun h => hv (hmD h)), dCD⟩,
    nA.mono Set.subset_union_left, nB.mono Set.subset_union_left, nC, nD⟩,
    ⟨?_, ?_, ?_, ?_⟩,
    squareConnected_adjoin_both sAB ⟨v, b, a, hsq, haA⟩ ⟨u, b, a, hsq, hbB⟩, sCD⟩
  · rintro x (hx | rfl) y hy
    · exact cAC hx hy
    · exact huC y hy
  · rintro x (hx | rfl) y hy
    · exact cBD hx hy
    · exact hvD y hy
  · rintro x (hx | rfl) y hy
    · exact aAD hx hy
    · exact huD y hy
  · rintro x (hx | rfl) y hy
    · exact aBC hx hy
    · exact hvC y hy

/-- Add an edge `uv` outside a cube to its last two sides, `u` to `C` and `v` to `D`. Suppose `u` is
complete to `A` and anticomplete to `B`, `v` is complete to `B` and anticomplete to `A`, and
`u`, `d`, `v`, `c` is a square in the complement for some `c ∈ C` and `d ∈ D`. Then the result is a
cube. -/
private theorem isCube_union_CD {G : SimpleGraph V} {A B C D : Set V} (hcube : IsCube G A B C D)
    {u v c d : V} (hu : u ∉ A ∪ B ∪ C ∪ D) (hv : v ∉ A ∪ B ∪ C ∪ D) (huv : u ≠ v)
    (huA : ∀ a ∈ A, G.Adj a u) (hvB : ∀ b ∈ B, G.Adj b v)
    (hvA : ∀ a ∈ A, ¬ G.Adj a v) (huB : ∀ b ∈ B, ¬ G.Adj b u)
    (hcC : c ∈ C) (hdD : d ∈ D) (hsq : IsSquare Gᶜ (C ∪ {u}) (D ∪ {v}) u d v c) :
    IsCube G A B (C ∪ {u}) (D ∪ {v}) := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, nA, nB, nC, nD⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube
  have hmA : ∀ {x : V}, x ∈ A → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {x : V}, x ∈ B → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {x : V}, x ∈ C → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {x : V}, x ∈ D → x ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  refine ⟨⟨⟨dAB, dAC.union_right (Set.disjoint_singleton_right.mpr fun h => hu (hmA h)),
    dAD.union_right (Set.disjoint_singleton_right.mpr fun h => hv (hmA h)),
    dBC.union_right (Set.disjoint_singleton_right.mpr fun h => hu (hmB h)),
    dBD.union_right (Set.disjoint_singleton_right.mpr fun h => hv (hmB h)),
    (dCD.union_right (Set.disjoint_singleton_right.mpr fun h => hv (hmC h))).union_left
      ((Set.disjoint_singleton_left.mpr fun h => hu (hmD h)).union_right
        (Set.disjoint_singleton.mpr huv))⟩,
    nA, nB, nC.mono Set.subset_union_left, nD.mono Set.subset_union_left⟩,
    ⟨?_, ?_, ?_, ?_⟩, sAB,
    squareConnected_adjoin_both sCD ⟨d, v, c, hsq, hcC⟩ ⟨c, d, u, isSquare_rev hsq, hdD⟩⟩
  · rintro x hx y (hy | rfl)
    · exact cAC hx hy
    · exact huA x hx
  · rintro x hx y (hy | rfl)
    · exact cBD hx hy
    · exact hvB x hx
  · rintro x hx y (hy | rfl)
    · exact aAD hx hy
    · exact hvA x hx
  · rintro x hx y (hy | rfl)
    · exact aBC hx hy
    · exact huB x hx

/-- A maximal cube does not grow: if adding `u` to `A` and `v` to `B` gives a cube, then `u ∈ A`. -/
private theorem mem_of_isCube_union_AB {G : SimpleGraph V} {A B C D : Set V}
    (hcube : MaximalCube G A B C D) {u v : V} (h : IsCube G (A ∪ {u}) (B ∪ {v}) C D) : u ∈ A := by
  obtain ⟨hA, -⟩ :=
    hcube.eq_of_subset h Set.subset_union_left Set.subset_union_left le_rfl le_rfl
  rw [hA]
  exact Or.inr rfl

/-- A maximal cube does not grow: if adding `u` to `C` and `v` to `D` gives a cube, then `u ∈ C`. -/
private theorem mem_of_isCube_union_CD {G : SimpleGraph V} {A B C D : Set V}
    (hcube : MaximalCube G A B C D) {u v : V} (h : IsCube G A B (C ∪ {u}) (D ∪ {v})) : u ∈ C := by
  obtain ⟨-, -, hC, -⟩ :=
    hcube.eq_of_subset h le_rfl le_rfl Set.subset_union_left Set.subset_union_left
  rw [hC]
  exact Or.inr rfl

/-- Let `f` have even length, let `a₁ b₁ b₂ a₂` be a square of `(A, B)`, and let `c₁ d₁ d₂ c₂` be a
square of `(C, D)` in the complement. Suppose `a₁ ∈ X1` and `d₁ ∈ X2`, and none of `b₂`, `d₂` and
`c₁` lies in `X1` or `X2`. Then `a₁ f d₁ b₂ d₂ c₁` is a hole of odd length, which is impossible in
a Berge graph. -/
private theorem false_of_squares_hole {G : SimpleGraph V} {A B C D : Set V}
    (hG : PaperLib.SimpleGraph.IsBerge G) (hcube : IsCube G A B C D) {f : List V}
    {X1 X2 : Set V} (hE : EndAttachments G (A ∪ B ∪ C ∪ D) f X1 X2) (hfeven : Even f.length)
    {a₁ b₁ b₂ a₂ c₁ d₁ d₂ c₂ : V} (habsq : IsSquare G A B a₁ b₁ b₂ a₂)
    (hcdsq : IsSquare Gᶜ C D c₁ d₁ d₂ c₂) (ha₁X1 : a₁ ∈ X1) (hd₁X2 : d₁ ∈ X2)
    (hb₂ : b₂ ∉ X1 ∧ b₂ ∉ X2) (hd₂ : d₂ ∉ X1 ∧ d₂ ∉ X2) (hc₁ : c₁ ∉ X1 ∧ c₁ ∉ X2) : False := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, -⟩, -, -, -, -⟩, ⟨cAC, cBD, aAD, aBC⟩, -, -⟩ := hcube
  have ha₁A : a₁ ∈ A := habsq.a₁_mem
  have hb₂B : b₂ ∈ B := habsq.b₂_mem
  have hc₁C : c₁ ∈ C := hcdsq.a₁_mem
  have hd₁D : d₁ ∈ D := hcdsq.b₁_mem
  have hd₂D : d₂ ∈ D := hcdsq.b₂_mem
  obtain ⟨-, -, -, -, n02, -, -, -, -, -, -, -⟩ := square_adj habsq
  obtain ⟨q01, q12, -, -, qn02, -, qne01, qne02, -, qne12, -, -⟩ := square_adj hcdsq
  have hreturn : IsPathFrom G [d₁, b₂, d₂, c₁] d₁ c₁ := by
    refine ⟨isPathList_four
      (nodup_four
        (fun h => Set.disjoint_left.mp dBD hb₂B (h.symm ▸ hd₁D))
        qne12 qne01.symm
        (fun h => Set.disjoint_left.mp dBD hb₂B (h ▸ hd₂D))
        (fun h => Set.disjoint_left.mp dBC hb₂B (h ▸ hc₁C)) qne02.symm)
      (cBD hb₂B hd₁D).symm (cBD hb₂B hd₂D) (adj_of_not_compl_adj qne02 qn02).symm
      (not_adj_of_adj_compl q12)
      (fun h => not_adj_of_adj_compl q01 h.symm)
      (aBC hb₂B hc₁C), rfl, rfl⟩
  have hhole : IsHoleList G ([a₁] ++ f ++ [d₁, b₂, d₂, c₁]) := by
    refine hE.isHoleList ha₁X1 hreturn ?_ ?_ hd₁X2 ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl | rfl)
      exacts [Or.inr hd₁D, Or.inl (Or.inl (Or.inr hb₂B)), Or.inr hd₂D, Or.inl (Or.inr hc₁C)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h)
      · exact Set.disjoint_left.mp dAD ha₁A (h ▸ hd₁D)
      · exact Set.disjoint_left.mp dAB ha₁A (h ▸ hb₂B)
      · exact Set.disjoint_left.mp dAD ha₁A (h ▸ hd₂D)
      · exact Set.disjoint_left.mp dAC ha₁A (h ▸ hc₁C)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl | rfl) hy
      exacts [(hy rfl).elim, hb₂, hd₂, hc₁]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl | rfl)
      · exact iff_of_false (fun h => aAD ha₁A hd₁D h.symm) qne01.symm
      · exact iff_of_false (fun h => n02 h.symm)
          (fun h => Set.disjoint_left.mp dBC hb₂B (h ▸ hc₁C))
      · exact iff_of_false (fun h => aAD ha₁A hd₂D h.symm) fun h => qne02 h.symm
      · exact iff_of_true (cAC ha₁A hc₁C).symm rfl
  have hev := PaperLib.SimpleGraph.IsBerge.even_of_isHoleList hG hhole
  simp only [List.length_append, List.length_cons, List.length_nil] at hev
  obtain ⟨m, hm⟩ := hfeven
  obtain ⟨n, hn⟩ := hev
  omega

/-- For a path configuration `f`, it cannot happen that the attachments in the cube of all vertices
of `f` but the last lie in `A ∪ B` while those of all vertices but the first lie in `C ∪ D`. -/
private theorem false_of_pathConfig_ab_cd
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hX1sub : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ B)
    (hX2sub : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ C ∪ D) : False := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, -⟩, -, -, -, -⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube.1
  set X1 := attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) with hX1
  set X2 := attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) with hX2
  have hABCD : Disjoint (A ∪ B) (C ∪ D) :=
    (dAC.union_right dAD).union_left (dBC.union_right dBD)
  have hE : EndAttachments G (A ∪ B ∪ C ∪ D) f X1 X2 :=
    endAttachments_of_disjoint hcfg.path hcfg.len hcfg.outside
      (Set.disjoint_of_subset hX1sub hX2sub hABCD)
  have h2 := hcfg.len
  have hfpos : 0 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have haA := hcfg.a_mem_A
  have hdD := hcfg.d_mem_D
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hnotX1 : ∀ x ∈ C ∪ D, x ∉ X1 := fun x hx h => Set.disjoint_left.mp hABCD (hX1sub h) hx
  have hnotX2 : ∀ x ∈ A ∪ B, x ∉ X2 := fun x hx h => Set.disjoint_left.mp hABCD hx (hX2sub h)
  have haX1 : a ∈ X1 :=
    hE.mem_left a (hmA haA) 0 hfpos (by omega) ((hcfg.adj_a_iff 0 hfpos).mpr rfl)
  have hdX2 : d ∈ X2 :=
    hE.mem_right d (hmD hdD) _ hlast (by omega) ((hcfg.adj_d_iff _ hlast).mpr rfl)
  -- Some `c₀ ∈ C` lies in `X2`, and some `b₀ ∈ B` lies in `X1`, by
  -- `false_of_pathConfig_ab_bd` and `false_of_pathConfig_ac_cd`.
  obtain ⟨c₀, hc₀X2, hc₀not⟩ := Set.not_subset.mp fun h =>
    false_of_pathConfig_ab_bd hG hcube hcfg hX1sub h
  have hc₀C : c₀ ∈ C := (hX2sub hc₀X2).resolve_right fun hd => hc₀not (Or.inr hd)
  obtain ⟨b₀, hb₀X1, hb₀not⟩ := Set.not_subset.mp fun h =>
    false_of_pathConfig_ac_cd hG hcube hcfg h hX2sub
  have hb₀B : b₀ ∈ B := (hX1sub hb₀X1).resolve_left fun ha => hb₀not (Or.inl ha)
  -- The hole `a f c₀` shows that `f` has even length.
  have hfeven : Even f.length := by
    have hhole := hE.isHoleList haX1 (Q := [c₀]) ⟨isPathList_singleton G c₀, rfl, rfl⟩
      (List.forall_mem_singleton.mpr (hmC hc₀C))
      (fun h => Set.disjoint_left.mp dAC haA (List.mem_singleton.mp h ▸ hc₀C)) hc₀X2
      (List.forall_mem_singleton.mpr fun h => (h rfl).elim)
      (List.forall_mem_singleton.mpr (iff_of_true (cAC haA hc₀C).symm rfl))
    have hev := PaperLib.SimpleGraph.IsBerge.even_of_isHoleList hG.isBerge hhole
    simp only [List.length_append, List.length_cons, List.length_nil] at hev
    obtain ⟨n, hn⟩ := hev
    exact ⟨n - 1, by omega⟩
  -- The first and last vertices of `f` are minor, which gives vertices of `A` and `D` outside
  -- `X1` and `X2`.
  have hf0 := hcfg.minor _ (List.getElem_mem hfpos)
  have hfl := hcfg.minor _ (List.getElem_mem hlast)
  have hX1f0 : ∀ x ∈ X1, G.Adj (f[0]'hfpos) x := fun x hx => (hE.adj_head hx hfpos).symm
  have hX2fl : ∀ x ∈ X2, G.Adj (f[f.length - 1]'hlast) x := fun x hx => (hE.adj_last hx hlast).symm
  have hAout : (A \ X1).Nonempty := by
    obtain ⟨a', ha'A, ha'b₀⟩ := exists_not_adj_left sAB hb₀B
    exact ⟨a', ha'A, fun h => ha'b₀
      (adj_of_minorForCube hf0 (hX1f0 a' h) (Or.inl ha'A) (hX1f0 b₀ hb₀X1) (Or.inl hb₀B)).symm⟩
  have hDout : (D \ X2).Nonempty := by
    obtain ⟨d', hd'D, hc₀d'⟩ := exists_not_adj_of_mem_left sCD hc₀C
    exact ⟨d', hd'D, fun h => hc₀d'
      (adj_of_minorForCube hfl (hX2fl c₀ hc₀X2) (Or.inr hc₀C) (hX2fl d' h) (Or.inr hd'D))⟩
  obtain ⟨a₁, b₁, b₂, a₂, habsq, ha₁X1, -⟩ :=
    exists_square_cross_left sAB X1 ⟨a, haA, haX1⟩ hAout
  obtain ⟨c₁, d₁, d₂, c₂, hcdsq, hd₁X2, hd₂notX2⟩ :=
    exists_square_cross_right sCD X2 ⟨d, hdD, hdX2⟩ hDout
  have ha₁A : a₁ ∈ A := habsq.a₁_mem
  have hb₂B : b₂ ∈ B := habsq.b₂_mem
  have hc₁C : c₁ ∈ C := hcdsq.a₁_mem
  have hd₁D : d₁ ∈ D := hcdsq.b₁_mem
  have hd₂D : d₂ ∈ D := hcdsq.b₂_mem
  obtain ⟨-, -, -, -, n02, -, -, -, -, -, -, -⟩ := square_adj habsq
  obtain ⟨q01, -, -, -, -, -, -, -, -, -, -, -⟩ := square_adj hcdsq
  -- Neither `f₀ b₂` nor `fₗ c₁` is an edge, where `f₀` and `fₗ` are the ends of `f`, since both
  -- ends are minor. Then `a₁ f d₁ b₂ d₂ c₁` is an odd hole.
  have hf0b₂ : ¬ G.Adj (f[0]'hfpos) b₂ := fun hadj =>
    n02 (adj_of_minorForCube hf0 (hX1f0 a₁ ha₁X1) (Or.inl ha₁A) hadj (Or.inl hb₂B))
  have hlastc₁ : ¬ G.Adj (f[f.length - 1]'hlast) c₁ := fun hadj =>
    not_adj_of_adj_compl q01
      (adj_of_minorForCube hfl hadj (Or.inr hc₁C) (hX2fl d₁ hd₁X2) (Or.inr hd₁D))
  exact false_of_squares_hole hG.isBerge hcube.isCube hE hfeven habsq hcdsq ha₁X1 hd₁X2
    ⟨fun h => hf0b₂ (hX1f0 _ h), hnotX2 _ (Or.inr hb₂B)⟩ ⟨hnotX1 _ (Or.inr hd₂D), hd₂notX2⟩
    ⟨hnotX1 _ (Or.inl hc₁C), fun h => hlastc₁ (hX2fl _ h)⟩

/-! ### Attachments in `A ∪ C` and `B ∪ D`: the even case -/

/-- In the even case of `false_of_pathConfig_ac_bd`, the edges `ab` and `c₀d'` and the path `f` form
a prism, so `f` has at most two vertices because `G` has no long prism. Here `a, c₀ ∈ X1` see only
the first vertex of `f` and `b, d' ∈ X2` see only the last one. -/
private theorem length_le_two_of_ac_bd {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : IsCube G A B C D) {f : List V} {X1 X2 : Set V}
    (hE : EndAttachments G (A ∪ B ∪ C ∪ D) f X1 X2) {a b c₀ d' : V}
    (haA : a ∈ A) (hbB : b ∈ B) (hc₀C : c₀ ∈ C) (hd'D : d' ∈ D)
    (haX1 : a ∈ X1) (hc₀X1 : c₀ ∈ X1) (hbX2 : b ∈ X2) (hd'X2 : d' ∈ X2)
    (hab : G.Adj a b) (hc₀d' : G.Adj c₀ d') : f.length ≤ 2 := by
  obtain ⟨⟨⟨-, -, dAD, dBC, -, -⟩, -, -, -, -⟩, ⟨cAC, cBD, aAD, aBC⟩, -, -⟩ := hcube
  have h2 := hE.two_le
  have hfpos : 0 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hcross12 : ∀ u ∈ [a, b], ∀ v ∈ [c₀, d'],
      (G.Adj u v ↔ (u = a ∧ v = c₀) ∨ (u = b ∧ v = d')) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v (rfl | rfl)
    · simp [cAC haA hc₀C]
    · simp [aAD haA hd'D, hab.ne, hc₀d'.ne']
    · simp [aBC hbB hc₀C, hab.ne', hc₀d'.ne]
    · simp [cBD hbB hd'D]
  have hcross13 : ∀ u ∈ [a, b], ∀ v ∈ f,
      (G.Adj u v ↔ (u = a ∧ v = f[0]'hfpos) ∨ (u = b ∧ v = f[f.length - 1]'hlast)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v hv
    · rw [hE.adj_iff_eq_head haX1 hfpos hv]
      simp [hab.ne]
    · rw [hE.adj_iff_eq_last hbX2 hlast hv]
      simp [hab.ne']
  have hcross23 : ∀ u ∈ [c₀, d'], ∀ v ∈ f,
      (G.Adj u v ↔ (u = c₀ ∧ v = f[0]'hfpos) ∨ (u = d' ∧ v = f[f.length - 1]'hlast)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v hv
    · rw [hE.adj_iff_eq_head hc₀X1 hfpos hv]
      simp [hc₀d'.ne]
    · rw [hE.adj_iff_eq_last hd'X2 hlast hv]
      simp [hc₀d'.ne']
  have hprism : FormPrism G ![a, c₀, f[0]'hfpos]
      ![b, d', f[f.length - 1]'hlast] [a, b] [c₀, d'] f := by
    refine formPrism_of_data (cAC haA hc₀C) (hE.adj_head haX1 hfpos)
      (hE.adj_head hc₀X1 hfpos) (cBD hbB hd'D) (hE.adj_last hbX2 hlast)
      (hE.adj_last hd'X2 hlast) hab.ne (fun h => Set.disjoint_left.mp dAD haA (h ▸ hd'D))
      (hE.ne_of_mem (List.getElem_mem hlast) (hmA haA)).symm
      (fun h => Set.disjoint_left.mp dBC hbB (h ▸ hc₀C)) hc₀d'.ne
      (hE.ne_of_mem (List.getElem_mem hlast) (hmC hc₀C)).symm
      (hE.ne_of_mem (List.getElem_mem hfpos) (hmB hbB))
      (hE.ne_of_mem (List.getElem_mem hfpos) (hmD hd'D)) ?_
      ⟨isPathList_pair hab, rfl, rfl⟩ ⟨isPathList_pair hc₀d', rfl, rfl⟩
      (isPathFrom_self hE.path hfpos) hcross12 hcross13 hcross23
    intro h
    have := (List.Nodup.getElem_inj_iff hE.path.nodup).mp h
    omega
  by_contra hlong
  exact hG.not_isLongPrism
    ⟨_, _, _, _, _, hprism, Or.inr (Or.inr (by simp only [pathLength]; omega))⟩

/-- In the even case of `false_of_pathConfig_ac_bd` with `f = f₀ f₁`, suppose `f₀` is complete to
`C`. Then `C ⊆ X1`, so `D ⊆ X2` and `f₁` is complete to `D`. Adding `f₀` to `A` and `f₁` to `B` then
gives a larger cube, which contradicts the maximality of the cube. -/
private theorem false_of_ac_bd_complete_C {G : SimpleGraph V} {A B C D : Set V}
    (hcube : MaximalCube G A B C D) {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    {X1 X2 : Set V} (hE : EndAttachments G (A ∪ B ∪ C ∪ D) f X1 X2) (hX2sub : X2 ⊆ B ∪ D)
    (hfpos : 0 < f.length) (h1 : 1 < f.length) (hlen : f.length = 2) (haX1 : a ∈ X1) {b : V}
    (hbB : b ∈ B) (hbX2 : b ∈ X2) (hab : G.Adj a b)
    (hCin_Dout : G.IsAntiCompleteBetween (C ∩ X1) (D \ X2))
    (hCcomp : ∀ c ∈ C, G.Adj (f[0]'hfpos) c) : False := by
  obtain ⟨⟨⟨-, -, -, dBC, -, dCD⟩, -, -, -, -⟩, -, -, sCD⟩ := hcube.isCube
  have haA := hcfg.a_mem_A
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have hCX1 : ∀ c ∈ C, c ∈ X1 := fun c hcC =>
    hE.mem_left c (hmC hcC) 0 hfpos (by omega) (hCcomp c hcC).symm
  have hDX2 : ∀ d₀ ∈ D, d₀ ∈ X2 := by
    intro d₀ hd₀D
    obtain ⟨c, hcC, hcd₀⟩ := exists_adj_of_mem_right dCD sCD hd₀D
    by_contra hd₀not
    exact hCin_Dout ⟨hcC, hCX1 c hcC⟩ ⟨hd₀D, hd₀not⟩ hcd₀
  have hf1 : ∀ x ∈ X2, G.Adj (f[1]'h1) x := fun x hx =>
    ((hE.adj_right_iff x hx 1 h1).mpr (by omega)).symm
  have hf01 : G.Adj (f[0]'hfpos) (f[1]'h1) := by
    rw [hE.path.adj_iff hfpos h1]
    omega
  have hnoD0 : ∀ d₀ ∈ D, ¬ G.Adj (f[0]'hfpos) d₀ := by
    intro d₀ hd₀D hadj
    have := hcfg.eq_length_sub_one_of_adj_D 0 hfpos ⟨d₀, hd₀D, hadj.symm⟩
    omega
  have hnoC1 : ∀ c ∈ C, ¬ G.Adj (f[1]'h1) c := fun c hcC hadj =>
    (hX2sub (hE.mem_right c (hmC hcC) 1 h1 le_rfl hadj.symm)).elim
      (fun hcB => Set.disjoint_left.mp dBC hcB hcC) fun hcD => Set.disjoint_left.mp dCD hcC hcD
  have hf0b : ¬ G.Adj (f[0]'hfpos) b := fun hadj => by
    have := (hE.adj_right_iff b hbX2 0 hfpos).mp hadj.symm
    omega
  have hf1a : ¬ G.Adj (f[1]'h1) a := fun hadj => by
    have := (hE.adj_left_iff a haX1 1 h1).mp hadj.symm
    omega
  have hnewSquare : IsSquare G (A ∪ {f[0]'hfpos}) (B ∪ {f[1]'h1}) (f[0]'hfpos) (f[1]'h1) b a :=
    ⟨isHoleList_four
      (nodup_four hf01.ne
        (hE.ne_of_mem (List.getElem_mem hfpos) (hmB hbB))
        (hE.ne_of_mem (List.getElem_mem hfpos) (hmA haA))
        (hE.ne_of_mem (List.getElem_mem h1) (hmB hbB))
        (hE.ne_of_mem (List.getElem_mem h1) (hmA haA)) hab.ne')
      hf01 (hf1 b hbX2) hab.symm (hE.adj_head haX1 hfpos) hf0b hf1a,
      Or.inr rfl, Or.inl haA, Or.inr rfl, Or.inl hbB⟩
  exact hE.outside _ (List.getElem_mem hfpos) (hmA (mem_of_isCube_union_AB hcube
    (isCube_union_AB hcube.isCube (hE.outside _ (List.getElem_mem hfpos))
      (hE.outside _ (List.getElem_mem h1)) hf01.ne hCcomp (fun d₀ hd₀ => hf1 d₀ (hDX2 d₀ hd₀))
      hnoD0 hnoC1 haA hbB hnewSquare)))

/-- In the even case of `false_of_pathConfig_ac_bd` with `f = f₀ f₁`, suppose `f₀` is complete to
`A`, and some edge `c₂d₁` with `c₂ ∈ C \ X1` and `d₁ ∈ D \ X2` exists. Then `A ⊆ X1`, so `B ⊆ X2`
and `f₁` is complete to `B`. Adding `f₀` to `C` and `f₁` to `D` then gives a larger cube, which
contradicts the maximality of the cube. -/
private theorem false_of_ac_bd_complete_A {G : SimpleGraph V} {A B C D : Set V}
    (hcube : MaximalCube G A B C D) {f : List V} {X1 X2 : Set V}
    (hE : EndAttachments G (A ∪ B ∪ C ∪ D) f X1 X2) (hX1sub : X1 ⊆ A ∪ C)
    (hX2sub : X2 ⊆ B ∪ D) (hfpos : 0 < f.length) (h1 : 1 < f.length) (hlen : f.length = 2)
    {c₂ d₁ : V} (hc₂C : c₂ ∈ C) (hd₁D : d₁ ∈ D) (hc₂notX1 : c₂ ∉ X1) (hd₁notX2 : d₁ ∉ X2)
    (hc₂d₁ : G.Adj c₂ d₁) (hAin_Bout : G.IsAntiCompleteBetween (A ∩ X1) (B \ X2))
    (hAcomp : ∀ a₀ ∈ A, G.Adj (f[0]'hfpos) a₀) : False := by
  obtain ⟨⟨⟨-, -, dAD, dBC, -, dCD⟩, -, -, -, -⟩, -, sAB, -⟩ := hcube.isCube
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hAX1 : ∀ a₀ ∈ A, a₀ ∈ X1 := fun a₀ ha₀A =>
    hE.mem_left a₀ (hmA ha₀A) 0 hfpos (by omega) (hAcomp a₀ ha₀A).symm
  have hBX2 : ∀ b₀ ∈ B, b₀ ∈ X2 := by
    intro b₀ hb₀B
    obtain ⟨a₀, ha₀A, hb₀a₀⟩ := exists_adj_left sAB hb₀B
    by_contra hb₀not
    exact hAin_Bout ⟨ha₀A, hAX1 a₀ ha₀A⟩ ⟨hb₀B, hb₀not⟩ hb₀a₀.symm
  have hf01 : G.Adj (f[0]'hfpos) (f[1]'h1) := by
    rw [hE.path.adj_iff hfpos h1]
    omega
  have hd₁notX1 : d₁ ∉ X1 := fun h =>
    (hX1sub h).elim (fun hA => Set.disjoint_left.mp dAD hA hd₁D)
      fun hC => Set.disjoint_left.mp dCD hC hd₁D
  have hc₂notX2 : c₂ ∉ X2 := fun h =>
    (hX2sub h).elim (fun hB => Set.disjoint_left.mp dBC hB hc₂C) fun hD =>
      Set.disjoint_left.mp dCD hc₂C hD
  have hnod₁ := hE.not_adj (hmD hd₁D) hd₁notX1 hd₁notX2
  have hnoc₂ := hE.not_adj (hmC hc₂C) hc₂notX1 hc₂notX2
  have hf0ne (x : V) (hx : x ∈ A ∪ B ∪ C ∪ D) : f[0]'hfpos ≠ x :=
    hE.ne_of_mem (List.getElem_mem hfpos) hx
  have hf1ne (x : V) (hx : x ∈ A ∪ B ∪ C ∪ D) : f[1]'h1 ≠ x :=
    hE.ne_of_mem (List.getElem_mem h1) hx
  have hnewAntiSquare : IsSquare Gᶜ (C ∪ {f[0]'hfpos}) (D ∪ {f[1]'h1})
      (f[0]'hfpos) d₁ (f[1]'h1) c₂ := by
    refine ⟨isHoleList_four
      (nodup_four (hf0ne d₁ (hmD hd₁D)) hf01.ne (hf0ne c₂ (hmC hc₂C))
        (hf1ne d₁ (hmD hd₁D)).symm hc₂d₁.ne' (hf1ne c₂ (hmC hc₂C)))
      ?_ ?_ ?_ ?_ ?_ ?_, Or.inr rfl, Or.inl hc₂C, Or.inl hd₁D, Or.inr rfl⟩
    · simpa [SimpleGraph.compl_adj] using
        ⟨hf0ne d₁ (hmD hd₁D), fun h => hnod₁ 0 hfpos h.symm⟩
    · simpa [SimpleGraph.compl_adj] using
        ⟨(hf1ne d₁ (hmD hd₁D)).symm, hnod₁ 1 h1⟩
    · simpa [SimpleGraph.compl_adj] using
        ⟨hf1ne c₂ (hmC hc₂C), fun h => hnoc₂ 1 h1 h.symm⟩
    · simpa [SimpleGraph.compl_adj] using
        ⟨(hf0ne c₂ (hmC hc₂C)).symm, hnoc₂ 0 hfpos⟩
    · simp only [SimpleGraph.compl_adj, not_and, not_not]
      exact fun _ => hf01
    · simp only [SimpleGraph.compl_adj, not_and, not_not]
      exact fun _ => hc₂d₁.symm
  have hnoA1 : ∀ a₀ ∈ A, ¬ G.Adj a₀ (f[1]'h1) := fun a₀ ha₀A hadj => by
    have := (hE.adj_left_iff a₀ (hAX1 a₀ ha₀A) 1 h1).mp hadj
    omega
  have hnoB0 : ∀ b₀ ∈ B, ¬ G.Adj b₀ (f[0]'hfpos) := fun b₀ hb₀B hadj => by
    have := (hE.adj_right_iff b₀ (hBX2 b₀ hb₀B) 0 hfpos).mp hadj
    omega
  exact hE.outside _ (List.getElem_mem hfpos) (hmC (mem_of_isCube_union_CD hcube
    (isCube_union_CD hcube.isCube (hE.outside _ (List.getElem_mem hfpos))
      (hE.outside _ (List.getElem_mem h1)) hf01.ne (fun a₀ ha₀ => (hAcomp a₀ ha₀).symm)
      (fun b₀ hb₀ => (hE.adj_right_iff b₀ (hBX2 b₀ hb₀) 1 h1).mpr (by omega)) hnoA1 hnoB0
      hc₂C hd₁D hnewAntiSquare)))

/-- Let `f` have even length, with end attachments `X1` and `X2`. Let `p ∈ X1`, `q ∈ X2` and `r`
be a vertex with no neighbour in `f`, such that `q-r-p` is an induced path. Then `p-f-q-r-p` is an
odd hole, so `G` is not Berge. -/
private theorem false_of_even_of_induced_path {G : SimpleGraph V} {K : Set V} {f : List V}
    {X1 X2 : Set V} (hG : PaperLib.SimpleGraph.IsBerge G) (hE : EndAttachments G K f X1 X2)
    (hfeven : Even f.length)
    {p q r : V} (hp : p ∈ X1) (hq : q ∈ X2) (hrK : r ∈ K) (hr1 : r ∉ X1) (hr2 : r ∉ X2)
    (hqr : G.Adj q r) (hrp : G.Adj r p) (hnpq : ¬ G.Adj p q) : False := by
  have hhole : IsHoleList G ([p] ++ f ++ [q, r]) := by
    refine hE.isHoleList hp ⟨isPathList_pair hqr, rfl, rfl⟩ ?_ ?_ hq ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl)
      exacts [hE.subset_right hq, hrK]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact Set.disjoint_left.mp hE.disjoint hp (h ▸ hq)
      · exact hr1 (h ▸ hp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl) hyq
      · exact (hyq rfl).elim
      · exact ⟨hr1, hr2⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl)
      · exact iff_of_false (fun h => hnpq h.symm) hqr.ne
      · exact iff_of_true hrp rfl
  have hev := PaperLib.SimpleGraph.IsBerge.even_of_isHoleList hG hhole
  simp only [List.length_append, List.length_cons, List.length_nil] at hev
  obtain ⟨m, hm⟩ := hfeven
  obtain ⟨n, hn⟩ := hev
  omega

/-- The case of `false_of_pathConfig_ac_bd` where `f` has even length. A vertex `p ∈ X1`, a vertex
`q ∈ X2` and a vertex `r` of the cube with no neighbour in `f`, where `q r p` is an induced path,
would give the odd hole `p f q r`. This makes the parts of `A`, `B`, `C` and `D` inside and outside
`X1` and `X2` anticomplete in four ways. Then `f` has two vertices, and the cases of
`false_of_ac_bd_complete_C` and `false_of_ac_bd_complete_A` remain, together with one more case that
gives an odd hole. -/
private theorem false_of_pathConfig_ac_bd_even {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D) {f : List V} {a d : V}
    (hcfg : PathConfig G A B C D f a d) {X1 X2 : Set V}
    (hE : EndAttachments G (A ∪ B ∪ C ∪ D) f X1 X2) (hX1sub : X1 ⊆ A ∪ C) (hX2sub : X2 ⊆ B ∪ D)
    (haX1 : a ∈ X1) (hdX2 : d ∈ X2) {b₀ c₀ : V} (hc₀X1 : c₀ ∈ X1) (hc₀C : c₀ ∈ C)
    (hb₀X2 : b₀ ∈ X2) (hb₀B : b₀ ∈ B) (hfeven : Even f.length) : False := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -, -, -, -⟩,
    ⟨cAC, cBD, aAD, aBC⟩, sAB, sCD⟩ := hcube.1
  have haA := hcfg.a_mem_A
  have hdD := hcfg.d_mem_D
  have h2 := hE.two_le
  have hfpos : 0 < f.length := by omega
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hACBD : Disjoint (A ∪ C) (B ∪ D) :=
    (dAB.union_right dAD).union_left (dBC.symm.union_right dCD)
  have hnotX1 : ∀ x ∈ B ∪ D, x ∉ X1 := fun x hx h => Set.disjoint_left.mp hACBD (hX1sub h) hx
  have hnotX2 : ∀ x ∈ A ∪ C, x ∉ X2 := fun x hx h => Set.disjoint_left.mp hACBD hx (hX2sub h)
  have even_forbidden : ∀ p q r : V, p ∈ X1 → q ∈ X2 → r ∈ A ∪ B ∪ C ∪ D → r ∉ X1 → r ∉ X2 →
      G.Adj q r → G.Adj r p → ¬ G.Adj p q → False := fun _ _ _ hp hq hrK hr1 hr2 hqr hrp hnpq =>
    false_of_even_of_induced_path hG.isBerge hE hfeven hp hq hrK hr1 hr2 hqr hrp hnpq
  have hAin_Bout : G.IsAntiCompleteBetween (A ∩ X1) (B \ X2) := by
    rintro x ⟨hxA, hxX⟩ y ⟨hyB, hyout⟩ hxy
    exact even_forbidden x d y hxX hdX2 (hmB hyB) (hnotX1 y (Or.inl hyB)) hyout
      (cBD hyB hdD).symm hxy.symm (aAD hxA hdD)
  have hAout_Bin : G.IsAntiCompleteBetween (A \ X1) (B ∩ X2) := by
    rintro x ⟨hxA, hxout⟩ y ⟨hyB, hyX⟩ hxy
    exact even_forbidden c₀ y x hc₀X1 hyX (hmA hxA) hxout (hnotX2 x (Or.inl hxA)) hxy.symm
      (cAC hxA hc₀C) (fun h => aBC hyB hc₀C h.symm)
  have hCin_Dout : G.IsAntiCompleteBetween (C ∩ X1) (D \ X2) := by
    rintro x ⟨hxC, hxX⟩ y ⟨hyD, hyout⟩ hxy
    exact even_forbidden x b₀ y hxX hb₀X2 (hmD hyD) (hnotX1 y (Or.inr hyD)) hyout
      (cBD hb₀B hyD) hxy.symm (fun h => aBC hb₀B hxC h.symm)
  have hCout_Din : G.IsAntiCompleteBetween (C \ X1) (D ∩ X2) := by
    rintro x ⟨hxC, hxout⟩ y ⟨hyD, hyX⟩ hxy
    exact even_forbidden a y x haX1 hyX (hmC hxC) hxout (hnotX2 x (Or.inr hxC)) hxy.symm
      (cAC haA hxC).symm (aAD haA hyD)
  -- So `f` has exactly two vertices.
  obtain ⟨b, hbB, hab⟩ := exists_adj_right sAB haA
  have hbX2 : b ∈ X2 := by
    by_contra hbnot
    exact hAin_Bout ⟨haA, haX1⟩ ⟨hbB, hbnot⟩ hab
  obtain ⟨d', hd'D, hc₀d'⟩ := exists_adj_of_mem_left dCD sCD hc₀C
  have hd'X2 : d' ∈ X2 := by
    by_contra hd'not
    exact hCin_Dout ⟨hc₀C, hc₀X1⟩ ⟨hd'D, hd'not⟩ hc₀d'
  have hlen : f.length = 2 := le_antisymm (length_le_two_of_ac_bd hG hcube.isCube hE haA hbB
    hc₀C hd'D haX1 hc₀X1 hbX2 hd'X2 hab hc₀d') h2
  have h1 : 1 < f.length := by omega
  by_cases hCcomp : ∀ c ∈ C, G.Adj (f[0]'hfpos) c
  · exact false_of_ac_bd_complete_C hcube hcfg hE hX2sub hfpos h1 hlen haX1 hbB hbX2 hab
      hCin_Dout hCcomp
  push Not at hCcomp
  obtain ⟨c', hc'C, hc'f0⟩ := hCcomp
  obtain ⟨c₁, d₁, d₂, c₂, hcdsq, hc₁X1, hc₂notX1⟩ :=
    exists_square_cross_left sCD X1 ⟨c₀, hc₀C, hc₀X1⟩
      ⟨c', hc'C, fun hc'X => hc'f0 (hE.adj_head hc'X hfpos).symm⟩
  have hc₁C : c₁ ∈ C := hcdsq.a₁_mem
  have hc₂C : c₂ ∈ C := hcdsq.a₂_mem
  have hd₁D : d₁ ∈ D := hcdsq.b₁_mem
  have hd₂D : d₂ ∈ D := hcdsq.b₂_mem
  obtain ⟨-, q12, q23, -, qn02, qn13, -, qne02, -, qne12, qne13, qne23⟩ := square_adj hcdsq
  have hc₂d₁ : G.Adj c₂ d₁ := (adj_of_not_compl_adj qne13 qn13).symm
  have hd₂X2 : d₂ ∈ X2 := by
    by_contra hd₂not
    exact hCin_Dout ⟨hc₁C, hc₁X1⟩ ⟨hd₂D, hd₂not⟩ (adj_of_not_compl_adj qne02 qn02)
  have hd₁notX2 : d₁ ∉ X2 := fun hd₁X2 => hCout_Din ⟨hc₂C, hc₂notX1⟩ ⟨hd₁D, hd₁X2⟩ hc₂d₁
  by_cases hAcomp : ∀ a₀ ∈ A, G.Adj (f[0]'hfpos) a₀
  · exact false_of_ac_bd_complete_A hcube hE hX1sub hX2sub hfpos h1 hlen hc₂C hd₁D hc₂notX1
      hd₁notX2 hc₂d₁ hAin_Bout hAcomp
  -- Otherwise a square `a₁ b₁ b₂ a₂` crosses `X1`, and `a₁ f d₂ b₂ d₁ c₂` is an odd hole by
  -- `false_of_squares_hole`.
  push Not at hAcomp
  obtain ⟨a', ha'A, ha'f0⟩ := hAcomp
  obtain ⟨a₁, b₁, b₂, a₂, habsq, ha₁X1, ha₂notX1⟩ :=
    exists_square_cross_left sAB X1 ⟨a, haA, haX1⟩
      ⟨a', ha'A, fun ha'X => ha'f0 (hE.adj_head ha'X hfpos).symm⟩
  have ha₂A : a₂ ∈ A := habsq.a₂_mem
  have hb₂B : b₂ ∈ B := habsq.b₂_mem
  obtain ⟨-, -, e23, -, -, -, -, -, -, -, -, -⟩ := square_adj habsq
  have hb₂notX2 : b₂ ∉ X2 := fun hb₂X2 => hAout_Bin ⟨ha₂A, ha₂notX1⟩ ⟨hb₂B, hb₂X2⟩ e23.symm
  exact false_of_squares_hole hG.isBerge hcube.isCube hE hfeven habsq (isSquare_rev hcdsq) ha₁X1
    hd₂X2 ⟨hnotX1 _ (Or.inl hb₂B), hb₂notX2⟩ ⟨hnotX1 _ (Or.inr hd₁D), hd₁notX2⟩
    ⟨hc₂notX1, hnotX2 _ (Or.inr hc₂C)⟩

/-! ### Attachments in `A ∪ C` and `B ∪ D`: the odd case -/

/-- In the odd case of `false_of_pathConfig_ac_bd`, let `a₁ ∈ X1` and `b₂, d₁ ∈ X2`, and suppose
`a₂` and `c₂` have no neighbour in `f`. Then the edges `a₂b₂` and `c₂d₁` and the path `a₁ f` form a
long prism, which is impossible in `F₅`. -/
private theorem false_of_ac_bd_odd_prism {G : SimpleGraph V} {A B C D : Set V} (hG : InF5 G)
    (hcube : IsCube G A B C D) {f : List V} {X1 X2 : Set V}
    (hE : EndAttachments G (A ∪ B ∪ C ∪ D) f X1 X2) {a₁ a₂ b₂ c₂ d₁ : V}
    (ha₁A : a₁ ∈ A) (ha₂A : a₂ ∈ A) (hb₂B : b₂ ∈ B) (hc₂C : c₂ ∈ C) (hd₁D : d₁ ∈ D)
    (ha₁X1 : a₁ ∈ X1) (hb₂X2 : b₂ ∈ X2) (hd₁X2 : d₁ ∈ X2)
    (hnoa₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj a₂ (f[i]'hi))
    (hnoc₂ : ∀ (i : ℕ) (hi : i < f.length), ¬ G.Adj c₂ (f[i]'hi))
    (e30 : G.Adj a₂ a₁) (e23 : G.Adj b₂ a₂) (n02 : ¬ G.Adj a₁ b₂) (hc₂d₁ : G.Adj c₂ d₁) :
    False := by
  obtain ⟨⟨⟨dAB, -, dAD, dBC, -, -⟩, -, -, -, -⟩, ⟨cAC, cBD, aAD, aBC⟩, -, -⟩ := hcube
  have h2 := hE.two_le
  have hfpos : 0 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have ha₁notf : a₁ ∉ f := fun hmem => hE.outside _ hmem (hmA ha₁A)
  have hP₃ : IsPathFrom G (a₁ :: f) a₁ (f[f.length - 1]'hlast) :=
    isPathFrom_cons (isPathFrom_self hE.path hfpos) (hE.adj_head ha₁X1 hfpos) ha₁notf
      fun z hz hz0 hadj => hz0 ((hE.adj_iff_eq_head ha₁X1 hfpos hz).mp hadj)
  have hcross12 : ∀ u ∈ [a₂, b₂], ∀ v ∈ [c₂, d₁],
      (G.Adj u v ↔ (u = a₂ ∧ v = c₂) ∨ (u = b₂ ∧ v = d₁)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v (rfl | rfl)
    · simp [cAC ha₂A hc₂C]
    · simp [aAD ha₂A hd₁D, e23.ne', hc₂d₁.ne']
    · simp [aBC hb₂B hc₂C, e23.ne, hc₂d₁.ne]
    · simp [cBD hb₂B hd₁D]
  have hcross13 : ∀ u ∈ [a₂, b₂], ∀ v ∈ a₁ :: f,
      (G.Adj u v ↔ (u = a₂ ∧ v = a₁) ∨ (u = b₂ ∧ v = f[f.length - 1]'hlast)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v (rfl | hv)
    · simp [e30]
    · refine iff_of_false ?_ ?_
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        exact hnoa₂ i hi
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact ha₁notf hv
        · exact e23.ne' h
    · refine iff_of_false (fun h => n02 h.symm) ?_
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact e23.ne h
      · exact ha₁notf (h ▸ List.getElem_mem hlast)
    · rw [hE.adj_iff_eq_last hb₂X2 hlast hv]
      simp [e23.ne]
  have hcross23 : ∀ u ∈ [c₂, d₁], ∀ v ∈ a₁ :: f,
      (G.Adj u v ↔ (u = c₂ ∧ v = a₁) ∨ (u = d₁ ∧ v = f[f.length - 1]'hlast)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro u (rfl | rfl) v (rfl | hv)
    · simp [(cAC ha₁A hc₂C).symm]
    · refine iff_of_false ?_ ?_
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        exact hnoc₂ i hi
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact ha₁notf hv
        · exact hc₂d₁.ne h
    · refine iff_of_false (fun h => aAD ha₁A hd₁D h.symm) ?_
      rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact hc₂d₁.ne' h
      · exact ha₁notf (h ▸ List.getElem_mem hlast)
    · rw [hE.adj_iff_eq_last hd₁X2 hlast hv]
      simp [hc₂d₁.ne']
  have hprism : FormPrism G ![a₂, c₂, a₁]
      ![b₂, d₁, f[f.length - 1]'hlast] [a₂, b₂] [c₂, d₁] (a₁ :: f) :=
    formPrism_of_data (cAC ha₂A hc₂C) e30 (cAC ha₁A hc₂C).symm
      (cBD hb₂B hd₁D) (hE.adj_last hb₂X2 hlast) (hE.adj_last hd₁X2 hlast) e23.ne'
      (fun h => Set.disjoint_left.mp dAD ha₂A (h ▸ hd₁D))
      (hE.ne_of_mem (List.getElem_mem hlast) (hmA ha₂A)).symm
      (fun h => Set.disjoint_left.mp dBC hb₂B (h ▸ hc₂C)) hc₂d₁.ne
      (hE.ne_of_mem (List.getElem_mem hlast) (hmC hc₂C)).symm
      (fun h => Set.disjoint_left.mp dAB ha₁A (h ▸ hb₂B))
      (fun h => Set.disjoint_left.mp dAD ha₁A (h ▸ hd₁D))
      (hE.ne_of_mem (List.getElem_mem hlast) (hmA ha₁A)).symm
      ⟨isPathList_pair e23.symm, rfl, rfl⟩ ⟨isPathList_pair hc₂d₁, rfl, rfl⟩ hP₃
      hcross12 hcross13 hcross23
  exact hG.not_isLongPrism
    ⟨_, _, _, _, _, hprism, Or.inr (Or.inr (by simp only [pathLength, List.length_cons]; omega))⟩

/-- The case of `false_of_pathConfig_ac_bd` where `f` has odd length. Then `X1` is anticomplete to
`X2`, since an edge `xy` with `x ∈ X1` and `y ∈ X2` would give the odd hole `x f y`. Squares
crossing `X1` in `(A, B)` and `X2` in `(C, D)` then give either a long prism, by
`false_of_ac_bd_odd_prism`, or an odd hole. -/
private theorem false_of_pathConfig_ac_bd_odd {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D) {f : List V} {a d : V}
    (hcfg : PathConfig G A B C D f a d) {X1 X2 : Set V}
    (hE : EndAttachments G (A ∪ B ∪ C ∪ D) f X1 X2) (hX1sub : X1 ⊆ A ∪ C) (hX2sub : X2 ⊆ B ∪ D)
    (haX1 : a ∈ X1) (hdX2 : d ∈ X2) {b₀ c₀ : V} (hc₀X1 : c₀ ∈ X1) (hc₀C : c₀ ∈ C)
    (hb₀X2 : b₀ ∈ X2) (hb₀B : b₀ ∈ B) (hfodd : Odd f.length) : False := by
  obtain ⟨⟨⟨dAB, -, dAD, dBC, dBD, dCD⟩, -, -, -, -⟩, ⟨-, cBD, aAD, -⟩, sAB, sCD⟩ := hcube.1
  have haA := hcfg.a_mem_A
  have hdD := hcfg.d_mem_D
  have hmA : ∀ {u : V}, u ∈ A → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inl h))
  have hmB : ∀ {u : V}, u ∈ B → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inl (Or.inr h))
  have hmC : ∀ {u : V}, u ∈ C → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inl (Or.inr h)
  have hmD : ∀ {u : V}, u ∈ D → u ∈ A ∪ B ∪ C ∪ D := fun h => Or.inr h
  have hACBD : Disjoint (A ∪ C) (B ∪ D) :=
    (dAB.union_right dAD).union_left (dBC.symm.union_right dCD)
  have hnotX1 : ∀ x ∈ B ∪ D, x ∉ X1 := fun x hx h => Set.disjoint_left.mp hACBD (hX1sub h) hx
  have hnotX2 : ∀ x ∈ A ∪ C, x ∉ X2 := fun x hx h => Set.disjoint_left.mp hACBD hx (hX2sub h)
  have hantiX : G.IsAntiCompleteBetween X1 X2 := by
    intro x hx y hy hxy
    have hhole := hE.isHoleList hx (Q := [y]) ⟨isPathList_singleton G y, rfl, rfl⟩
      (List.forall_mem_singleton.mpr (hE.subset_right hy))
      (fun h => Set.disjoint_left.mp hE.disjoint hx (List.mem_singleton.mp h ▸ hy)) hy
      (List.forall_mem_singleton.mpr fun h => (h rfl).elim)
      (List.forall_mem_singleton.mpr (iff_of_true hxy.symm rfl))
    have hev := PaperLib.SimpleGraph.IsBerge.even_of_isHoleList hG.isBerge hhole
    simp only [List.length_append, List.length_cons, List.length_nil] at hev
    obtain ⟨m, hm⟩ := hfodd
    obtain ⟨n, hn⟩ := hev
    omega
  have hAout : (A \ X1).Nonempty := by
    obtain ⟨a', ha'A, hb₀a'⟩ := exists_adj_left sAB hb₀B
    exact ⟨a', ha'A, fun ha'X => hantiX ha'X hb₀X2 hb₀a'.symm⟩
  have hDout : (D \ X2).Nonempty := by
    obtain ⟨d', hd'D, hc₀d'⟩ := exists_adj_of_mem_left dCD sCD hc₀C
    exact ⟨d', hd'D, fun hd'X => hantiX hc₀X1 hd'X hc₀d'⟩
  obtain ⟨a₁, b₁, b₂, a₂, habsq, ha₁X1, ha₂notX1⟩ :=
    exists_square_cross_left sAB X1 ⟨a, haA, haX1⟩ hAout
  obtain ⟨c₁, d₁, d₂, c₂, hcdsq, hd₁X2, -⟩ :=
    exists_square_cross_right sCD X2 ⟨d, hdD, hdX2⟩ hDout
  have ha₁A : a₁ ∈ A := habsq.a₁_mem
  have ha₂A : a₂ ∈ A := habsq.a₂_mem
  have hb₂B : b₂ ∈ B := habsq.b₂_mem
  have hc₂C : c₂ ∈ C := hcdsq.a₂_mem
  have hd₁D : d₁ ∈ D := hcdsq.b₁_mem
  obtain ⟨-, -, e23, e30, n02, -, -, ne02, ne03, -, -, ne23⟩ := square_adj habsq
  obtain ⟨-, -, -, -, -, qn13, -, -, -, -, qne13, -⟩ := square_adj hcdsq
  have hc₂d₁ : G.Adj c₂ d₁ := (adj_of_not_compl_adj qne13 qn13).symm
  have hc₂notX1 : c₂ ∉ X1 := fun hc₂X1 => hantiX hc₂X1 hd₁X2 hc₂d₁
  have hnoa₂ := hE.not_adj (hmA ha₂A) ha₂notX1 (hnotX2 a₂ (Or.inl ha₂A))
  by_cases hb₂X2 : b₂ ∈ X2
  · exact false_of_ac_bd_odd_prism hG hcube.isCube hE ha₁A ha₂A hb₂B hc₂C hd₁D ha₁X1 hb₂X2 hd₁X2
      hnoa₂ (hE.not_adj (hmC hc₂C) hc₂notX1 (hnotX2 c₂ (Or.inr hc₂C))) e30 e23 n02 hc₂d₁
  -- Otherwise `a₁ f d₁ b₂ a₂` is an odd hole.
  have hreturn : IsPathFrom G [d₁, b₂, a₂] d₁ a₂ := by
    refine ⟨isPathList_of_two_edges ?_ (cBD hb₂B hd₁D).symm e23
      (fun h => aAD ha₂A hd₁D h.symm), rfl, rfl⟩
    have hd₁b₂ : d₁ ≠ b₂ := fun h => Set.disjoint_left.mp dBD hb₂B (h.symm ▸ hd₁D)
    have hd₁a₂ : d₁ ≠ a₂ := fun h => Set.disjoint_left.mp dAD ha₂A (h.symm ▸ hd₁D)
    simp [hd₁b₂, hd₁a₂, ne23]
  have hhole : IsHoleList G ([a₁] ++ f ++ [d₁, b₂, a₂]) := by
    refine hE.isHoleList ha₁X1 hreturn ?_ ?_ hd₁X2 ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl)
      exacts [hmD hd₁D, hmB hb₂B, hmA ha₂A]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact Set.disjoint_left.mp dAD ha₁A (h ▸ hd₁D)
      · exact ne02 h
      · exact ne03 h
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl) hy
      · exact (hy rfl).elim
      · exact ⟨hnotX1 _ (Or.inl hb₂B), hb₂X2⟩
      · exact ⟨ha₂notX1, hnotX2 _ (Or.inl ha₂A)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl)
      · exact iff_of_false (fun h => aAD ha₁A hd₁D h.symm)
          fun h => Set.disjoint_left.mp dAD ha₂A (h ▸ hd₁D)
      · exact iff_of_false (fun h => n02 h.symm) ne23
      · exact iff_of_true e30 rfl
  have hev := PaperLib.SimpleGraph.IsBerge.even_of_isHoleList hG.isBerge hhole
  simp only [List.length_append, List.length_cons, List.length_nil] at hev
  obtain ⟨m, hm⟩ := hfodd
  obtain ⟨n, hn⟩ := hev
  omega

/-- For a path configuration `f`, it cannot happen that the attachments in the cube of all vertices
of `f` but the last lie in `A ∪ C` while those of all vertices but the first lie in `B ∪ D`. -/
private theorem false_of_pathConfig_ac_bd
    {G : SimpleGraph V} {A B C D : Set V}
    (hG : InF5 G) (hcube : MaximalCube G A B C D)
    {f : List V} {a d : V} (hcfg : PathConfig G A B C D f a d)
    (hX1sub : attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) ⊆ A ∪ C)
    (hX2sub : attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) : False := by
  obtain ⟨⟨⟨dAB, -, dAD, dBC, -, dCD⟩, -, -, -, -⟩, -, -, -⟩ := hcube.1
  set X1 := attachments G {z : V | z ∈ f.dropLast} (A ∪ B ∪ C ∪ D) with hX1
  set X2 := attachments G {z : V | z ∈ f.tail} (A ∪ B ∪ C ∪ D) with hX2
  have hE : EndAttachments G (A ∪ B ∪ C ∪ D) f X1 X2 :=
    endAttachments_of_disjoint hcfg.path hcfg.len hcfg.outside
      (Set.disjoint_of_subset hX1sub hX2sub
        ((dAB.union_right dAD).union_left (dBC.symm.union_right dCD)))
  have h2 := hcfg.len
  have hfpos : 0 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have haX1 : a ∈ X1 := hE.mem_left a (Or.inl (Or.inl (Or.inl hcfg.a_mem_A))) 0 hfpos (by omega)
    ((hcfg.adj_a_iff 0 hfpos).mpr rfl)
  have hdX2 : d ∈ X2 := hE.mem_right d (Or.inr hcfg.d_mem_D) _ hlast (by omega)
    ((hcfg.adj_d_iff _ hlast).mpr rfl)
  -- Some `c₀ ∈ C` lies in `X1`, and some `b₀ ∈ B` lies in `X2`, by
  -- `false_of_pathConfig_ab_bd` and `false_of_pathConfig_ac_cd`.
  obtain ⟨c₀, hc₀X1, hc₀not⟩ := Set.not_subset.mp fun h =>
    false_of_pathConfig_ab_bd hG hcube hcfg h hX2sub
  have hc₀C : c₀ ∈ C := (hX1sub hc₀X1).resolve_left fun ha => hc₀not (Or.inl ha)
  obtain ⟨b₀, hb₀X2, hb₀not⟩ := Set.not_subset.mp fun h =>
    false_of_pathConfig_ac_cd hG hcube hcfg hX1sub h
  have hb₀B : b₀ ∈ B := (hX2sub hb₀X2).resolve_right fun hd => hb₀not (Or.inr hd)
  rcases Nat.even_or_odd f.length with hfeven | hfodd
  · exact false_of_pathConfig_ac_bd_even hG hcube hcfg hE hX1sub hX2sub haX1 hdX2 hc₀X1 hc₀C hb₀X2
      hb₀B hfeven
  · exact false_of_pathConfig_ac_bd_odd hG hcube hcfg hE hX1sub hX2sub haX1 hdX2 hc₀X1 hc₀C hb₀X2
      hb₀B hfodd

/-! ## Minimal-counterexample assembly -/

/-- Let `G` be in `F₅`, let `(A, B, C, D)` be a maximal cube, and let `F` be a connected set of
minor vertices outside the cube. Then the attachments of `F` in the cube lie in one of `A ∪ B`, `C ∪
D`, `A ∪ C` and `B ∪ D`. -/
theorem minor_attachments_subset_of_maximalCube
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : InF5 G)
    (A B C D : Set V) (hcube : MaximalCube G A B C D)
    (F : Set V) (hF : F ⊆ (A ∪ B ∪ C ∪ D)ᶜ) (hFconn : ConnectedSet G F)
    (hFminor : ∀ v ∈ F, MinorForCube G A B C D v)
    (X : Set V) (hX : X = attachments G F (A ∪ B ∪ C ∪ D)) :
    X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D := by
  classical
  subst X
  by_contra hlocal
  have hbadF : HasSpreadAttachments G A B C D F := ⟨hF, hFconn, hFminor, hlocal⟩
  let P : ℕ → Prop := fun n => ∃ F₀ : Set V, HasSpreadAttachments G A B C D F₀ ∧ F₀.ncard = n
  have hP : ∃ n, P n := ⟨F.ncard, F, hbadF, rfl⟩
  let n₀ : ℕ := Nat.find hP
  obtain ⟨F₀, hbad₀, hcard₀⟩ := Nat.find_spec hP
  have hmin : ∀ F' : Set V, F' ⊆ F₀ → F' ≠ F₀ → ¬ HasSpreadAttachments G A B C D F' := by
    intro F' hsub hne hbad'
    have hlt : F'.ncard < F₀.ncard :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (Set.toFinite _)
    have hle : n₀ ≤ F'.ncard := Nat.find_min' hP ⟨F', hbad', rfl⟩
    omega
  rcases meets_diagonal hbad₀ with hAD | hBC
  · obtain ⟨⟨a, haX, haA⟩, ⟨d, hdX, hdD⟩⟩ := hAD
    obtain ⟨f, hF₀, hcfg⟩ :=
      exists_pathConfig hcube.1 F₀ hbad₀ hmin a d haX haA hdX hdD
    rcases hcfg.attachments_dropLast_subset with hAB | hAC
    · rcases hcfg.attachments_tail_subset with hBD | hCD
      · exact false_of_pathConfig_ab_bd hG hcube hcfg hAB hBD
      · exact false_of_pathConfig_ab_cd hG hcube hcfg hAB hCD
    · rcases hcfg.attachments_tail_subset with hBD | hCD
      · exact false_of_pathConfig_ac_bd hG hcube hcfg hAC hBD
      · exact false_of_pathConfig_ac_cd hG hcube hcfg hAC hCD
  · obtain ⟨⟨b, hbX, hbB⟩, ⟨c, hcX, hcC⟩⟩ := hBC
    have hcube' : MaximalCube G B A D C := maximalCube_swap_pairs hcube
    have hbad₀' : HasSpreadAttachments G B A D C F₀ := hasSpreadAttachments_swap hbad₀
    have hmin' : ∀ F' : Set V, F' ⊆ F₀ → F' ≠ F₀ → ¬ HasSpreadAttachments G B A D C F' := by
      intro F' hsub hne hbad'
      exact hmin F' hsub hne (hasSpreadAttachments_swap hbad')
    have hU : B ∪ A ∪ D ∪ C = A ∪ B ∪ C ∪ D := union4_swap A B C D
    have hbX' : b ∈ attachments G F₀ (B ∪ A ∪ D ∪ C) := by
      rw [hU]
      exact hbX
    have hcX' : c ∈ attachments G F₀ (B ∪ A ∪ D ∪ C) := by
      rw [hU]
      exact hcX
    obtain ⟨f, hF₀, hcfg⟩ :=
      exists_pathConfig hcube'.1 F₀ hbad₀' hmin' b c hbX' hbB hcX' hcC
    rcases hcfg.attachments_dropLast_subset with hBA | hBD
    · rcases hcfg.attachments_tail_subset with hAC | hDC
      · exact false_of_pathConfig_ab_bd hG hcube' hcfg hBA hAC
      · exact false_of_pathConfig_ab_cd hG hcube' hcfg hBA hDC
    · rcases hcfg.attachments_tail_subset with hAC | hDC
      · exact false_of_pathConfig_ac_bd hG hcube' hcfg hBD hAC
      · exact false_of_pathConfig_ac_cd hG hcube' hcfg hBD hDC

end PaperLib.PerfectGraph
