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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleCompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Segment
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two vertices with opposite end attachments

Assume every vertex of `Y` has a neighbour in `F`. Then two nonadjacent vertices `y₁, y₂` of `Y` see
`a` but not `b`, and `b` but not `a`. Neither has a neighbour inside a path from `a` to `b` in `F`.
A minimal connected set and a parity argument then show that `a` and `b` are their only neighbours
in `F`.

## Main definitions

* `GoodConnector`: a connected set used to join the two ends

## Main results

* `exists_opposite_end_pair`: the two vertices
* `not_exists_interior_adj_pair`: no neighbour inside a path
* `minimal_connector_delete`: a minimal connector stays connected
* `force_end_edge`: the parity argument

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Equal list indices give equal elements. -/
private theorem gidx {W : Type*} (L : List W) {i j : ℕ} (h : i = j)
    (hi : i < L.length) (hj : j < L.length) : L[i]'hi = L[j]'hj := by
  subst j
  rfl

/-- A path with distinct endpoints has length at least two. -/
private theorem two_le_length_of_ends_ne {G : SimpleGraph V} {P : List V} {x y : V}
    (hP : IsPathFrom G P x y) (hxy : x ≠ y) : 2 ≤ P.length := by
  have hpos : 0 < P.length := path_length_pos hP.isPathList
  by_contra hlt
  have h1 : P.length = 1 := by omega
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp h1
  have hx : c = x := by simpa using hP.head?_eq
  have hy : c = y := by simpa using hP.getLast?_eq
  exact hxy (hx.symm.trans hy)

/-- In a duplicate-free list, a rotation whose head matches `H[j]` equals `H.rotate j`. -/
private theorem rotate_index_eq {H : List V} (hnd : H.Nodup)
    {i j : ℕ} (hj : j < H.length) {w : V}
    (hhead : (H.rotate i).head? = some w) (hjw : H[j]'hj = w) :
    H.rotate i = H.rotate j := by
  have hpos : 0 < H.length := by omega
  have hmod : i % H.length < H.length := Nat.mod_lt _ hpos
  have hg : (H.rotate i).head? = H[(0 + i) % H.length]? := by
    rw [List.head?_eq_getElem?, List.getElem?_rotate hpos]
  rw [hg, Nat.zero_add, List.getElem?_eq_getElem hmod] at hhead
  have heq : H[i % H.length]'hmod = w := Option.some.inj hhead
  have hij : i % H.length = j := hnd.getElem_inj_iff.mp (heq.trans hjw.symm)
  rw [← List.rotate_mod H i, hij]

/-- Three pairwise adjacent vertices are pairwise distinct. -/
private theorem triangle_ne {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z :=
  ⟨hxy.ne, hxz.ne, hyz.ne⟩

/-- Two distinct vertices of the first triangle have adjacent partners in a reflection. -/
private theorem reflection_pair {G : SimpleGraph V} {a₁ a₂ a₃ b₁ b₂ b₃ u v : V}
    (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃)
    (hu : u ∈ ({a₁, a₂, a₃} : Set V))
    (hv : v ∈ ({a₁, a₂, a₃} : Set V)) (huv : u ≠ v) :
    ∃ bu ∈ ({b₁, b₂, b₃} : Set V), ∃ bv ∈ ({b₁, b₂, b₃} : Set V),
      G.Adj u bu ∧ G.Adj v bv ∧ G.Adj bu bv := by
  obtain ⟨hA, hB, -, hiff⟩ := h
  have hbne : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ := by
    have hpair : ∀ a b : V, ({a, b} : Set V).ncard ≤ 2 := fun a b => by
      simpa using Set.ncard_insert_le a ({b} : Set V)
    have hcard := hB.1
    refine ⟨?_, ?_, ?_⟩ <;> intro he
    · have hs : ({b₁, b₂, b₃} : Set V) = ({b₂, b₃} : Set V) := by ext t; simp [he]
      rw [hs] at hcard; have := hpair b₂ b₃; omega
    · have hs : ({b₁, b₂, b₃} : Set V) = ({b₂, b₃} : Set V) := by ext t; simp [he]
      rw [hs] at hcard; have := hpair b₂ b₃; omega
    · have hs : ({b₁, b₂, b₃} : Set V) = ({b₁, b₃} : Set V) := by ext t; simp [he]
      rw [hs] at hcard; have := hpair b₁ b₃; omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact ⟨b₁, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hbne.1⟩
  · exact ⟨b₁, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hbne.2.1⟩
  · exact ⟨b₂, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) hbne.1.symm⟩
  · exact absurd rfl huv
  · exact ⟨b₂, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hbne.2.2⟩
  · exact ⟨b₃, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).2 (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) hbne.2.1.symm⟩
  · exact ⟨b₃, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hbne.2.2.symm⟩
  · exact absurd rfl huv

/-- The two-vertex bridge `[b₀, a₀]` forms a `Y`-complete segment of the hole `b₀ :: a₀ :: P` when
`a₀, b₀` are `Y`-complete and the endpoints `a, b` of `P` are not. -/
private theorem isSegment_pair_of_bridge_hole {G : SimpleGraph V} {Y : Set V}
    {P : List V} {a b a₀ b₀ : V} (hP : IsPathFrom G P a b) (hP3 : 3 ≤ P.length)
    (hC : IsHoleList G (b₀ :: a₀ :: P))
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y) :
    IsSegment G (b₀ :: a₀ :: P) Y [b₀, a₀] := by
  have htake : ((b₀ :: a₀ :: P).rotate 0).take 2 = [b₀, a₀] := by simp
  rw [← htake]
  have hClen : (b₀ :: a₀ :: P).length = P.length + 2 := by simp
  apply isSegment_of_run hC (k := 0) (L := 2) (by omega) (by omega)
  · intro t ht
    interval_cases t
    · exact ⟨b₀, by simp, hb₀Y⟩
    · exact ⟨a₀, by simp, ha₀Y⟩
  · rintro ⟨d, hdpos, hdY⟩
    rw [Nat.mod_eq_of_lt (by omega)] at hdpos
    have hhead : (b₀ :: a₀ :: P)[2]? = some a := by
      simp only [List.getElem?_cons_succ]; rw [← List.head?_eq_getElem?]; exact hP.head?_eq
    exact haY ((Option.some.inj (hdpos.symm.trans hhead)) ▸ hdY)
  · rintro ⟨d, hdpos, hdY⟩
    simp only [Nat.zero_add] at hdpos
    rw [Nat.mod_eq_of_lt (by omega)] at hdpos
    have hlast : (b₀ :: a₀ :: P)[(b₀ :: a₀ :: P).length - 1]? = some b := by
      rw [← List.getLast?_eq_getElem?, List.getLast?_cons_of_ne_nil (by simp),
        List.getLast?_cons_of_ne_nil hP.ne_nil]
      exact hP.getLast?_eq
    exact hbY ((Option.some.inj (hdpos.symm.trans hlast)) ▸ hdY)

/-- In a Berge graph with no odd wheel, no vertex on `P` in the bridge hole `b₀ :: a₀ :: P` can be
`Y`-complete when `a` and `b` are not `Y`-complete. -/
private theorem no_complete_on_bridge_path [Finite V]
    (G : SimpleGraph V) (hBerge : IsBerge G)
    (hnoOddWheel : ¬ ∃ (C : List V) (Z : Set V), IsOddWheel G C Z)
    (Y : Set V) (hY : AnticonnectedSet G Y)
    (P : List V) (a b a₀ b₀ : V) (hP : IsPathFrom G P a b)
    (hP3 : 3 ≤ P.length) (hC : IsHoleList G (b₀ :: a₀ :: P))
    (hCY : ∀ w ∈ b₀ :: a₀ :: P, w ∉ Y)
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y)
    (ha₀P : ∀ w ∈ P, G.Adj a₀ w ↔ w = a)
    (hb₀P : ∀ w ∈ P, G.Adj b₀ w ↔ w = b) :
    ∀ w ∈ P, ¬ VertexComplete G w Y := by
  classical
  intro z hzP hzY
  have ha₀b₀ : G.Adj a₀ b₀ := ((hC.adj_iff (i := 0)
      (j := 1) (by simp) (by simp)).mpr (by simp)).symm
  have he0 : s(a₀, b₀) ∈ yEdges G Y (b₀ :: a₀ :: P) :=
    ⟨a₀, by simp, b₀, by simp, rfl, ha₀b₀, ha₀Y, hb₀Y⟩
  have h23 := (completeEdge_parity G hBerge Y hY (b₀ :: a₀ :: P) hCY).2 hC
  have hsecond : ∃ e ∈ yEdges G Y (b₀ :: a₀ :: P), e ≠ s(a₀, b₀) := by
    rcases h23 with heven | ⟨u, v, hpair, -, -⟩
    · have hpos : 0 < (yEdges G Y (b₀ :: a₀ :: P)).ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨s(a₀, b₀), he0⟩
      have hneone : (yEdges G Y (b₀ :: a₀ :: P)).ncard ≠ 1 := fun hone => by
        obtain ⟨k, hk⟩ := heven; dsimp only [yEdges] at hone; rw [hone] at hk; omega
      exact Set.exists_ne_of_one_lt_ncard (by omega) s(a₀, b₀)
    · exfalso
      have hma : a₀ ∈ ({u, v} : Set V) := by rw [← hpair]; exact ⟨by simp, ha₀Y⟩
      have hmb : b₀ ∈ ({u, v} : Set V) := by rw [← hpair]; exact ⟨by simp, hb₀Y⟩
      have hmz : z ∈ ({u, v} : Set V) := by rw [← hpair]; exact ⟨by simp [hzP], hzY⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hma hmb hmz
      have hza₀ : z ≠ a₀ := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hC.nodup).2).1
        (he ▸ hzP)
      have hzb₀ : z ≠ b₀ := fun he => (List.nodup_cons.mp hC.nodup).1 (he ▸ by simp [hzP])
      rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl <;>
        rcases hmz with rfl | rfl <;> simp_all
  obtain ⟨_, ⟨u, huC, v, hvC, rfl, huvE⟩, hene⟩ := hsecond
  have hne_end : ∀ p q : V, p ∈ b₀ :: a₀ :: P → q ∈ b₀ :: a₀ :: P →
      EdgeComplete G Y p q → s(p, q) ≠ s(a₀, b₀) → p ≠ a₀ ∧ p ≠ b₀ := by
    intro p q _ hqC hpq hne
    refine ⟨fun he => ?_, fun he => ?_⟩
    · subst p
      rcases (by simpa using hqC : q = b₀ ∨ q = a₀ ∨ q ∈ P) with rfl | rfl | hqP
      · exact hne rfl
      · exact G.irrefl hpq.1
      · exact haY (((ha₀P q hqP).1 hpq.1) ▸ hpq.2.2)
    · subst p
      rcases (by simpa using hqC : q = b₀ ∨ q = a₀ ∨ q ∈ P) with rfl | rfl | hqP
      · exact G.irrefl hpq.1
      · exact hne Sym2.eq_swap
      · exact hbY (((hb₀P q hqP).1 hpq.1) ▸ hpq.2.2)
  obtain ⟨hu_ne_a₀, hu_ne_b₀⟩ := hne_end u v huC hvC huvE hene
  obtain ⟨hv_ne_a₀, hv_ne_b₀⟩ := hne_end v u hvC huC ⟨huvE.1.symm, huvE.2.2, huvE.2.1⟩
    (fun h => hene (Sym2.eq_swap.trans h))
  have hWheel : IsWheel G (b₀ :: a₀ :: P) Y := by
    refine ⟨hC, ?_, ?_, hY, hCY, a₀, b₀, u, v, by simp, by simp, huC, hvC,
      ⟨ha₀b₀, ha₀Y, hb₀Y⟩, huvE, hu_ne_a₀.symm, hv_ne_a₀.symm, hu_ne_b₀.symm, hv_ne_b₀.symm⟩
    · obtain ⟨k, hk⟩ := hBerge.even_of_isHoleList hC
      simp only [holeLength, List.length_cons] at hk ⊢; omega
    · by_contra hnull
      have : Y = ∅ := Set.not_nonempty_iff_eq_empty.mp hnull
      subst Y; exact haY (by simp [VertexComplete])
  exact hnoOddWheel ⟨b₀ :: a₀ :: P, Y, hWheel, [b₀, a₀],
    isSegment_pair_of_bridge_hole hP hP3 hC ha₀Y hb₀Y haY hbY, by simp [pathLength]⟩

/-- No vertex `y ∈ Y` can form a hat over the bridge `a₀-b₀` when every vertex of `Y` sees `F`. -/
private theorem no_hat_on_bridge [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F)
    (a₀ b₀ a b : V) (ha₀Fout : a₀ ∉ F) (hb₀Fout : b₀ ∉ F)
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (ha₀b₀ : G.Adj a₀ b₀)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (C : List V) (haC : a ∈ C) (hbC : b ∈ C)
    (hEvery : ∀ y ∈ Y, ∃ f ∈ F, G.Adj y f)
    (y : V) (hyY : y ∈ Y) (hhat : IsHatForHole G C a₀ b₀ y) : False := by
  classical
  obtain ⟨_, _, _, _, hya₀, hyb₀, hyother⟩ := hhat
  let T : Set V := {a₀, b₀, y}
  have ha₀y : G.Adj a₀ y := hya₀.symm
  have hb₀y : G.Adj b₀ y := hyb₀.symm
  have htri : IsTriangle G T := by
    have hne := triangle_ne ha₀b₀ ha₀y hb₀y
    refine ⟨Set.ncard_eq_three.mpr ⟨a₀, b₀, y, hne.1, hne.2.1, hne.2.2, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact ha₀b₀
    · exact ha₀y
    · exact ha₀b₀.symm
    · exact (huv rfl).elim
    · exact hb₀y
    · exact ha₀y.symm
    · exact hb₀y.symm
    · exact (huv rfl).elim
  have hyFout : y ∉ F := fun hyF => Set.disjoint_left.mp hFY hyF hyY
  have hcatch : Catches G F T := by
    refine ⟨htri, hF, Set.disjoint_left.mpr fun f hfF hfT => ?_, fun v hv => ?_⟩
    · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hfT
      rcases hfT with rfl | rfl | rfl
      · exact ha₀Fout hfF
      · exact hb₀Fout hfF
      · exact hyFout hfF
    · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with hv | hv | hv
      · rw [hv]; exact ⟨a, ha, (by rw [ha₀F]; simp : a ∈ {f ∈ F | G.Adj a₀ f}).2⟩
      · rw [hv]; exact ⟨b, hb, (by rw [hb₀F]; simp : b ∈ {f ∈ F | G.Adj b₀ f}).2⟩
      · rw [hv]; exact hEvery y hyY
  have hyna : ¬ G.Adj y a :=
    hyother a haC (fun he => ha₀Fout (he ▸ ha)) (fun he => hb₀Fout (he ▸ ha))
  have hynb : ¬ G.Adj y b :=
    hyother b hbC (fun he => ha₀Fout (he ▸ hb)) (fun he => hb₀Fout (he ▸ hb))
  have huniqA : ∀ f ∈ F, G.Adj a₀ f → f = a := fun f hf h => by
    rw [← Set.mem_singleton_iff, ← ha₀F]; exact ⟨hf, h⟩
  have huniqB : ∀ f ∈ F, G.Adj b₀ f → f = b := fun f hf h => by
    rw [← Set.mem_singleton_iff, ← hb₀F]; exact ⟨hf, h⟩
  rcases reflection_or_two_neighbours_of_catches G hG T htri F hcatch with
      ⟨r₁, r₂, r₃, s₁, s₂, s₃, hTeq, hsF, hrefl⟩ | ⟨f, hfF, htwo⟩
  · have ha₀R : a₀ ∈ ({r₁, r₂, r₃} : Set V) := by rw [← hTeq]; simp [T]
    have hb₀R : b₀ ∈ ({r₁, r₂, r₃} : Set V) := by rw [← hTeq]; simp [T]
    obtain ⟨sa, hsaS, sb, hsbS, ha₀sa, hb₀sb, hsasb⟩ :=
      reflection_pair hrefl ha₀R hb₀R ha₀b₀.ne
    exact hnab ((huniqA sa (hsF hsaS) ha₀sa) ▸ (huniqB sb (hsF hsbS) hb₀sb) ▸ hsasb)
  · have hle : (G.neighborSet f ∩ T).ncard ≤ 1 := by
      refine (Set.ncard_le_one (Set.toFinite _)).2 fun u ⟨hfu, huT⟩ v ⟨hfv, hvT⟩ => ?_
      simp only [SimpleGraph.mem_neighborSet] at hfu hfv
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at huT hvT
      rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
      · rfl
      · exact absurd ((huniqA f hfF hfu.symm).symm.trans (huniqB f hfF hfv.symm)) hab
      · exact absurd ((huniqA f hfF hfu.symm) ▸ hfv.symm) hyna
      · exact absurd ((huniqA f hfF hfv.symm).symm.trans (huniqB f hfF hfu.symm)) hab
      · rfl
      · exact absurd ((huniqB f hfF hfu.symm) ▸ hfv.symm) hynb
      · exact absurd ((huniqA f hfF hfv.symm) ▸ hfu.symm) hyna
      · exact absurd ((huniqB f hfF hfv.symm) ▸ hfu.symm) hynb
      · rfl
    omega

/-- Deleting the single edge `s(b₀, a₀)` does not affect adjacencies incident to a vertex different
from both `a₀` and `b₀`. -/
private theorem deleteEdges_bridge_adj_iff {G : SimpleGraph V} {a₀ b₀ c w : V}
    (hca : c ≠ a₀) (hcb : c ≠ b₀) :
    (G.deleteEdges {s(b₀, a₀)}).Adj c w ↔ G.Adj c w := by
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff]
  rintro (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact hcb h1
  · exact hca h1

/-- A leap on `b₀ :: a₀ :: P` cannot have the reversed orientation `(a₀, b₀)`. -/
private theorem not_isLeapForHole_reversed_bridge {G : SimpleGraph V} {P : List V}
    {a₀ b₀ x y : V} (hP3 : 3 ≤ P.length) (hC : IsHoleList G (b₀ :: a₀ :: P))
    (hleap : IsLeapForHole G (b₀ :: a₀ :: P) a₀ b₀ x y) : False := by
  obtain ⟨-, i, hhead, hlast, -⟩ := hleap
  have hrot : (b₀ :: a₀ :: P).rotate i = (b₀ :: a₀ :: P).rotate 0 :=
    rotate_index_eq hC.nodup (j := 0) (by simp) hhead (by simp)
  rw [hrot, List.rotate_zero] at hlast
  have hlen : (b₀ :: a₀ :: P).length = P.length + 2 := by simp
  have hlt : (b₀ :: a₀ :: P).length - 1 < (b₀ :: a₀ :: P).length := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt] at hlast
  have ha₀1 : (b₀ :: a₀ :: P)[1]'(by simp) = a₀ := by simp
  have hidx := hC.nodup.getElem_inj_iff.mp ((Option.some.inj hlast).trans ha₀1.symm)
  omega

/-- Read the genuine orientation of a leap on the canonical bridge hole `b₀-a₀-P-b₀`. Its two
vertices attach to the two ends of `P` in opposite orders. -/
private theorem leap_on_bridge_ends
    (G : SimpleGraph V) (P : List V) (a b a₀ b₀ x y : V)
    (hP : IsPathFrom G P a b) (hP3 : 3 ≤ P.length)
    (hC : IsHoleList G (b₀ :: a₀ :: P))
    (hxa₀ : x ≠ a₀) (hxb₀ : x ≠ b₀) (hya₀ : y ≠ a₀) (hyb₀ : y ≠ b₀)
    (hleap : IsLeapForHole G (b₀ :: a₀ :: P) b₀ a₀ x y ∨
      IsLeapForHole G (b₀ :: a₀ :: P) a₀ b₀ x y) :
    ¬ G.Adj x y ∧ G.Adj x a ∧ ¬ G.Adj x b ∧ G.Adj y b ∧ ¬ G.Adj y a ∧
      (∀ w ∈ P, G.Adj x w ↔ w = a) ∧ (∀ w ∈ P, G.Adj y w ↔ w = b) := by
  have hPpos : 0 < P.length := by omega
  have hP0 : P[0]'hPpos = a := getElem_zero_of_head? hP.head?_eq hPpos
  have hPlast : P[P.length - 1]'(by omega) = b := getElem_last_of_getLast? hP.getLast?_eq hPpos
  rcases hleap with hleap | hleap
  · obtain ⟨-, i, hhead, _, -, -, _, hnxy, hAdjX, hAdjY⟩ := hleap
    have hrot : (b₀ :: a₀ :: P).rotate i = (b₀ :: a₀ :: P).rotate 1 :=
      rotate_index_eq hC.nodup (j := 1) (by simp) hhead (by simp)
    have hshape : (b₀ :: a₀ :: P).rotate 1 = a₀ :: (P ++ [b₀]) := by
      rw [List.rotate_cons_succ]; simp
    rw [hrot, hshape] at hAdjX hAdjY
    let R : List V := a₀ :: (P ++ [b₀])
    have hRlen : R.length = P.length + 2 := by simp [R]
    have hRlen' : (a₀ :: (P ++ [b₀])).length = P.length + 2 := hRlen
    have hR1 : R[1]'(by simp [R]) = a := by
      simp only [R, List.getElem_cons_succ]; rw [List.getElem_append_left hPpos, hP0]
    have hRP : P.length < R.length := by rw [hRlen]; omega
    have hRb : R[P.length]'hRP = b := by
      have hi : P.length - 1 < P.length := by omega
      have hj : (P.length - 1) + 1 < R.length := by rw [hRlen]; omega
      calc
        R[P.length]'hRP = R[(P.length - 1) + 1]'hj := gidx R (by omega) _ _
        _ = P[P.length - 1]'hi := by
          simp only [R, List.getElem_cons_succ]; exact List.getElem_append_left hi
        _ = b := hPlast
    have hnxyG : ¬ G.Adj x y := fun h => hnxy ((deleteEdges_bridge_adj_iff hxa₀ hxb₀).2 h)
    have hxa : G.Adj x a := by
      have hd := (hAdjX 1 (by rw [hRlen]; omega)).2 (Or.inr (Or.inl rfl))
      rw [hR1] at hd; exact (deleteEdges_bridge_adj_iff hxa₀ hxb₀).1 hd
    have hxb : ¬ G.Adj x b := fun h => by
      have hi := (hAdjX P.length hRP).1
        (hRb.symm ▸ (deleteEdges_bridge_adj_iff hxa₀ hxb₀).2 h)
      omega
    have hyb : G.Adj y b := by
      have hd := (hAdjY P.length hRP).2 (Or.inr (Or.inl (by rw [hRlen]; omega)))
      rw [hRb] at hd; exact (deleteEdges_bridge_adj_iff hya₀ hyb₀).1 hd
    have hya : ¬ G.Adj y a := fun h => by
      have hi := (hAdjY 1 (by rw [hRlen]; omega)).1
        (hR1.symm ▸ (deleteEdges_bridge_adj_iff hya₀ hyb₀).2 h)
      omega
    have hxP : ∀ w ∈ P, G.Adj x w ↔ w = a := fun w hw => ⟨fun hxw => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hRj : j + 1 < R.length := by rw [hRlen]; omega
      have helem : R[j + 1]'hRj = P[j]'hj := by
        simp only [R, List.getElem_cons_succ]; exact List.getElem_append_left hj
      have hj0 := (hAdjX (j + 1) hRj).1
        (helem.symm ▸ (deleteEdges_bridge_adj_iff hxa₀ hxb₀).2 hxw)
      have : j = 0 := by omega
      subst j; exact hP0, fun h => h ▸ hxa⟩
    have hyP : ∀ w ∈ P, G.Adj y w ↔ w = b := fun w hw => ⟨fun hyw => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      have hRj : j + 1 < R.length := by rw [hRlen]; omega
      have helem : R[j + 1]'hRj = P[j]'hj := by
        simp only [R, List.getElem_cons_succ]; exact List.getElem_append_left hj
      have hjlast := (hAdjY (j + 1) hRj).1
        (helem.symm ▸ (deleteEdges_bridge_adj_iff hya₀ hyb₀).2 hyw)
      exact (gidx P (by omega) hj (by omega)).trans hPlast, fun h => h ▸ hyb⟩
    exact ⟨hnxyG, hxa, hxb, hyb, hya, hxP, hyP⟩
  · exact absurd hleap (not_isLeapForHole_reversed_bridge hP3 hC)

/-- Given a strip path `a-a₀-b₀-b` and a path `P` from `a` to `b` in `F`, closing `P` with `a₀, b₀`
produces a hole `b₀ :: a₀ :: P` disjoint from `Y` with the expected bridge attachments. -/
private theorem bridge_hole_of_path {G : SimpleGraph V} {F Y : Set V}
    (hFY : Disjoint F Y) {a₀ b₀ a b : V} (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a}) (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    {P : List V} (hP : IsPathFrom G P a b) (hPF : ∀ w ∈ P, w ∈ F) :
    a ≠ b ∧ ¬ G.Adj a b ∧ G.Adj a₀ b₀ ∧ 3 ≤ P.length ∧ IsHoleList G (b₀ :: a₀ :: P) ∧
      (∀ w ∈ b₀ :: a₀ :: P, w ∉ Y) ∧
      (∀ w ∈ P, G.Adj a₀ w ↔ w = a) ∧ (∀ w ∈ P, G.Adj b₀ w ↔ w = b) := by
  have haa₀ : G.Adj a a₀ := (hpath.adj_iff (i := 0) (j := 1) (by simp) (by simp)).2 (by simp)
  have ha₀b₀ : G.Adj a₀ b₀ := (hpath.adj_iff (i := 1) (j := 2) (by simp) (by simp)).2 (by simp)
  have hb₀b : G.Adj b₀ b := (hpath.adj_iff (i := 2) (j := 3) (by simp) (by simp)).2 (by simp)
  have hnab : ¬ G.Adj a b := fun hadj => by
    have := (hpath.adj_iff (i := 0) (j := 3) (by simp) (by simp)).1 hadj; simp at this
  have hna₀b : ¬ G.Adj a₀ b := fun hadj => by
    have := (hpath.adj_iff (i := 1) (j := 3) (by simp) (by simp)).1 hadj; simp at this
  have hnb₀a : ¬ G.Adj b₀ a := fun hadj => by
    have := (hpath.adj_iff (i := 0) (j := 2) (by simp) (by simp)).1 hadj.symm; simp at this
  have hab : a ≠ b := isPathFrom_ends_ne ⟨hpath, by simp, by simp⟩ (by simp [pathLength])
  have hP3 : 3 ≤ P.length := three_le_length_of_not_adj hP hab hnab
  have ha₀P : ∀ w ∈ P, G.Adj a₀ w ↔ w = a := fun w hw =>
    ⟨fun hadj => by rw [← Set.mem_singleton_iff, ← ha₀F]; exact ⟨hPF w hw, hadj⟩,
      fun h => h ▸ haa₀.symm⟩
  have hb₀P : ∀ w ∈ P, G.Adj b₀ w ↔ w = b := fun w hw =>
    ⟨fun hadj => by rw [← Set.mem_singleton_iff, ← hb₀F]; exact ⟨hPF w hw, hadj⟩,
      fun h => h ▸ hb₀b⟩
  have hC : IsHoleList G (b₀ :: a₀ :: P) :=
    isHoleList_of_path_add_two_vertices hP (by simp only [pathLength]; omega) haa₀.symm hb₀b ha₀b₀
      (fun hm => ha₀ (Or.inl (hPF a₀ hm))) (fun hm => hb₀ (Or.inl (hPF b₀ hm))) hna₀b hnb₀a
      (fun w hw hadj => (mem_interior_iff_of_pathFrom hP).mp hw |>.2.1
        ((ha₀P w (interior_subset hw)).1 hadj))
      (fun w hw hadj => (mem_interior_iff_of_pathFrom hP).mp hw |>.2.2
        ((hb₀P w (interior_subset hw)).1 hadj))
  have hCY : ∀ w ∈ b₀ :: a₀ :: P, w ∉ Y := fun w hw hwY => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hb₀ (Or.inr hwY)
    · rcases List.mem_cons.mp hw with rfl | hwP
      · exact ha₀ (Or.inr hwY)
      · exact Set.disjoint_left.mp hFY (hPF w hwP) hwY
  exact ⟨hab, hnab, ha₀b₀, hP3, hC, hCY, ha₀P, hb₀P⟩

/-- Let `G` be in `F₇`. Let `F` and `Y` be disjoint, with `F` connected and `Y` anticonnected. Let
`a-a₀-b₀-b` be a path with `a, b ∈ F` and `a₀, b₀` outside `F ∪ Y`, such that `a₀, b₀` are
`Y`-complete, `a, b` are not, and the only neighbours of `a₀` and `b₀` in `F` are `a` and `b`. If
every vertex of `Y` has a neighbour in `F`, then there are nonadjacent `y₁, y₂ ∈ Y` such that `y₁`
sees `a` and not `b`, and `y₂` sees `b` and not `a`. -/
theorem exists_opposite_end_pair [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y) (hF : ConnectedSet G F) (hY : AnticonnectedSet G Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (ha : a ∈ F) (hb : b ∈ F)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (haY : ¬ VertexComplete G a Y) (hbY : ¬ VertexComplete G b Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (hEvery : ∀ y ∈ Y, ∃ f ∈ F, G.Adj y f) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, ¬ G.Adj y₁ y₂ ∧
      G.Adj y₁ a ∧ ¬ G.Adj y₁ b ∧ G.Adj y₂ b ∧ ¬ G.Adj y₂ a := by
  classical
  obtain ⟨P, hP, hPF⟩ := exists_isPathFrom_of_connected hF ha hb
  obtain ⟨hab, hnab, ha₀b₀, hP3, hC, hCY, ha₀P, hb₀P⟩ :=
    bridge_hole_of_path hFY ha₀ hb₀ hpath ha₀F hb₀F hP hPF
  have hnone := no_complete_on_bridge_path G hG.isBerge hG.2.1 Y hY
    P a b a₀ b₀ hP hP3 hC hCY ha₀Y hb₀Y haY hbY ha₀P hb₀P
  have honly : ∀ w ∈ b₀ :: a₀ :: P, VertexComplete G w Y → w = b₀ ∨ w = a₀ := fun w hw hwY => by
    rcases List.mem_cons.mp hw with h | hw
    · exact Or.inl h
    · rcases List.mem_cons.mp hw with h | hwP
      · exact Or.inr h
      · exact (hnone w hwP hwY).elim
  have hlen : 4 < holeLength (b₀ :: a₀ :: P) := by simp only [holeLength, List.length_cons]; omega
  rcases hat_or_leap_of_complete_edge G hG.isBerge Y hY (b₀ :: a₀ :: P) hC hCY hlen b₀ a₀
      (by simp) (by simp) ha₀b₀.symm hb₀Y ha₀Y honly with
      ⟨y, hyY, hhat⟩ | ⟨y₁, hy₁Y, y₂, hy₂Y, hleap⟩
  · exact False.elim (no_hat_on_bridge G hG F Y hFY hF b₀ a₀ b a
      (fun h => hb₀ (Or.inl h)) (fun h => ha₀ (Or.inl h)) hb ha hab.symm
      (fun h => hnab h.symm) ha₀b₀.symm hb₀F ha₀F (b₀ :: a₀ :: P)
      (by simp [mem_of_getLast?_eq_some hP.getLast?_eq])
      (by simp [mem_of_head?_eq_some hP.head?_eq]) hEvery y hyY hhat)
  · obtain ⟨hy₁y₂, hy₁a, hy₁b, hy₂b, hy₂a, -, -⟩ :=
      leap_on_bridge_ends G P a b a₀ b₀ y₁ y₂ hP hP3 hC
        (fun he => ha₀ (Or.inr (he ▸ hy₁Y))) (fun he => hb₀ (Or.inr (he ▸ hy₁Y)))
        (fun he => ha₀ (Or.inr (he ▸ hy₂Y))) (fun he => hb₀ (Or.inr (he ▸ hy₂Y))) hleap
    exact ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁y₂, hy₁a, hy₁b, hy₂b, hy₂a⟩

/-- Two nonadjacent vertices form an anticonnected set. -/
private theorem anticonnectedSet_pair_of_not_adj {G : SimpleGraph V} {y₁ y₂ : V}
    (hy₁y₂ : ¬ G.Adj y₁ y₂) : AnticonnectedSet G ({y₁, y₂} : Set V) := by
  intro u v
  by_cases huv : u = v
  · subst v; exact SimpleGraph.Reachable.refl u
  · refine SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr
      ((SimpleGraph.compl_adj G u v).2 ⟨fun he => huv (Subtype.ext he), ?_⟩))
    have huM := u.2; have hvM := v.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huM hvM
    rcases huM with hu | hu <;> rcases hvM with hv | hv
    · exact absurd (Subtype.ext (hu.trans hv.symm)) huv
    · simpa [hu, hv] using hy₁y₂
    · simpa [hu, hv] using fun h => hy₁y₂ h.symm
    · exact absurd (Subtype.ext (hu.trans hv.symm)) huv

/-- On the bridge hole `b₀ :: a₀ :: P`, an opposite-end nonadjacent pair `y₁, y₂ ∈ Y` has no
neighbour in the interior of `P`. -/
private theorem no_pair_neighbor_in_path_interior [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (Y : Set V)
    (P : List V) (a b a₀ b₀ y₁ y₂ : V)
    (hP : IsPathFrom G P a b) (hP3 : 3 ≤ P.length)
    (hC : IsHoleList G (b₀ :: a₀ :: P))
    (hCY : ∀ w ∈ b₀ :: a₀ :: P, w ∉ Y)
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y) (hy₁y₂ : ¬ G.Adj y₁ y₂)
    (hy₁a : G.Adj y₁ a) (hy₁b : ¬ G.Adj y₁ b)
    (hy₂b : G.Adj y₂ b) (hy₂a : ¬ G.Adj y₂ a)
    (ha₀P : ∀ w ∈ P, G.Adj a₀ w ↔ w = a)
    (hb₀P : ∀ w ∈ P, G.Adj b₀ w ↔ w = b) :
    ¬ ∃ w ∈ interior P, G.Adj y₁ w ∨ G.Adj y₂ w := by
  classical
  intro hinter
  let Z : Set V := {y₁, y₂}
  have hZanti : AnticonnectedSet G Z := anticonnectedSet_pair_of_not_adj hy₁y₂
  have hCZ : ∀ w ∈ b₀ :: a₀ :: P, w ∉ Z := fun w hw hwZ => by
    simp only [Z, Set.mem_insert_iff, Set.mem_singleton_iff] at hwZ
    rcases hwZ with rfl | rfl
    · exact hCY w hw hy₁Y
    · exact hCY w hw hy₂Y
  have ha₀Z : VertexComplete G a₀ Z := fun z hz => by
    simp only [Z, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz]; exact ha₀Y y₁ hy₁Y
    · rw [hz]; exact ha₀Y y₂ hy₂Y
  have hb₀Z : VertexComplete G b₀ Z := fun z hz => by
    simp only [Z, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz
    · rw [hz]; exact hb₀Y y₁ hy₁Y
    · rw [hz]; exact hb₀Y y₂ hy₂Y
  have haZ : ¬ VertexComplete G a Z := fun hc => hy₂a (hc y₂ (by simp [Z])).symm
  have hbZ : ¬ VertexComplete G b Z := fun hc => hy₁b (hc y₁ (by simp [Z])).symm
  have hPnone := no_complete_on_bridge_path G hG.isBerge hG.2.1 Z hZanti
    P a b a₀ b₀ hP hP3 hC hCZ ha₀Z hb₀Z haZ hbZ ha₀P hb₀P
  have honly : ∀ w ∈ b₀ :: a₀ :: P, VertexComplete G w Z → w = b₀ ∨ w = a₀ := fun w hw hwZ => by
    rcases List.mem_cons.mp hw with h | hw
    · exact Or.inl h
    · rcases List.mem_cons.mp hw with h | hwP
      · exact Or.inr h
      · exact (hPnone w hwP hwZ).elim
  have hlen : 4 < holeLength (b₀ :: a₀ :: P) := by simp only [holeLength, List.length_cons]; omega
  have ha₀b₀ : G.Adj a₀ b₀ := ((hC.adj_iff (i := 0) (j := 1) (by simp) (by simp)).2 (by simp)).symm
  rcases hat_or_leap_of_complete_edge G hG.isBerge Z hZanti (b₀ :: a₀ :: P) hC hCZ hlen b₀ a₀
      (by simp) (by simp) ha₀b₀.symm hb₀Z ha₀Z honly with
      ⟨z, hzZ, hhat⟩ | ⟨x, hxZ, y, hyZ, hleap⟩
  · obtain ⟨_, _, _, _, _, _, hzother⟩ := hhat
    have haP : a ∈ P := mem_of_head?_eq_some hP.head?_eq
    have hbP : b ∈ P := mem_of_getLast?_eq_some hP.getLast?_eq
    have ha₀Pout : a₀ ∉ P := (List.nodup_cons.mp (List.nodup_cons.mp hC.nodup).2).1
    have hb₀Pout : b₀ ∉ P := fun h => (List.nodup_cons.mp hC.nodup).1 (by simp [h])
    simp only [Z, Set.mem_insert_iff, Set.mem_singleton_iff] at hzZ
    rcases hzZ with rfl | rfl
    · exact hzother a (by simp [haP]) (fun he => hb₀Pout (he ▸ haP))
        (fun he => ha₀Pout (he ▸ haP)) hy₁a
    · exact hzother b (by simp [hbP]) (fun he => hb₀Pout (he ▸ hbP))
        (fun he => ha₀Pout (he ▸ hbP)) hy₂b
  · obtain ⟨_, hxa, _, _, hya, hxP, hyP⟩ :=
      leap_on_bridge_ends G P a b a₀ b₀ x y hP hP3 hC
        (fun he => hCZ x (by simp [he]) hxZ) (fun he => hCZ x (by simp [he]) hxZ)
        (fun he => hCZ y (by simp [he]) hyZ) (fun he => hCZ y (by simp [he]) hyZ) hleap
    simp only [Z, Set.mem_insert_iff, Set.mem_singleton_iff] at hxZ hyZ
    rcases hxZ with rfl | rfl <;> rcases hyZ with rfl | rfl
    · exact hya hxa
    · obtain ⟨w, hw, hwadj⟩ := hinter
      have hwi := (mem_interior_iff_of_pathFrom hP).mp hw
      rcases hwadj with hwadj | hwadj
      · exact hwi.2.1 ((hxP w hwi.1).1 hwadj)
      · exact hwi.2.2 ((hyP w hwi.1).1 hwadj)
    · exact hy₂a hxa
    · exact hya hxa

/-- Let `G` be in `F₇`, in the setting of the strip lemma. If `y₁, y₂ ∈ Y` are nonadjacent, `y₁`
sees `a` and not `b`, and `y₂` sees `b` and not `a`, then for every path from `a` to `b` inside `F`,
neither `y₁` nor `y₂` has a neighbour in its interior. -/
theorem not_exists_interior_adj_pair [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (F Y : Set V)
    (hFY : Disjoint F Y)
    (a₀ b₀ a b : V) (ha₀ : a₀ ∉ F ∪ Y) (hb₀ : b₀ ∉ F ∪ Y)
    (hpath : IsPathList G [a, a₀, b₀, b])
    (ha₀Y : VertexComplete G a₀ Y) (hb₀Y : VertexComplete G b₀ Y)
    (ha₀F : {f ∈ F | G.Adj a₀ f} = {a})
    (hb₀F : {f ∈ F | G.Adj b₀ f} = {b})
    (y₁ y₂ : V) (hy₁Y : y₁ ∈ Y) (hy₂Y : y₂ ∈ Y)
    (hy₁y₂ : ¬ G.Adj y₁ y₂)
    (hy₁a : G.Adj y₁ a) (hy₁b : ¬ G.Adj y₁ b)
    (hy₂b : G.Adj y₂ b) (hy₂a : ¬ G.Adj y₂ a)
    (P : List V) (hP : IsPathFrom G P a b) (hPF : ∀ w ∈ P, w ∈ F) :
    ¬ ∃ w ∈ interior P, G.Adj y₁ w ∨ G.Adj y₂ w := by
  obtain ⟨_, _, _, hP3, hC, hCY, ha₀P, hb₀P⟩ :=
    bridge_hole_of_path hFY ha₀ hb₀ hpath ha₀F hb₀F hP hPF
  exact no_pair_neighbor_in_path_interior G hG Y P a b a₀ b₀ y₁ y₂
    hP hP3 hC hCY ha₀Y hb₀Y hy₁Y hy₂Y hy₁y₂ hy₁a hy₁b hy₂b hy₂a ha₀P hb₀P

/-- The two connected deletion hypotheses provide a connected set avoiding both
ends, attached to both ends and containing any prescribed third vertex. -/
theorem exists_connector_through
    (G : SimpleGraph V) (F : Set V) (a b x : V)
    (ha : a ∈ F) (hb : b ∈ F) (hx : x ∈ F)
    (hab : a ≠ b) (hax : a ≠ x) (hxb : x ≠ b)
    (hFa : ConnectedSet G (F \ {a})) (hFb : ConnectedSet G (F \ {b})) :
    ∃ S : Set V, S ⊆ F \ {a, b} ∧ ConnectedSet G S ∧ x ∈ S ∧
      (∃ u ∈ S, G.Adj a u) ∧ (∃ v ∈ S, G.Adj b v) := by
  classical
  obtain ⟨Q, hQ, hQsub⟩ :=
    exists_isPathFrom_of_connected hFa ⟨hx, by simpa using hax.symm⟩ ⟨hb, by simpa using hab.symm⟩
  obtain ⟨R, hR, hRsub⟩ :=
    exists_isPathFrom_of_connected hFb ⟨ha, by simpa using hab⟩ ⟨hx, by simpa using hxb⟩
  have hQ2 : 2 ≤ Q.length := two_le_length_of_ends_ne hQ hxb
  have hR2 : 2 ≤ R.length := two_le_length_of_ends_ne hR hax
  have hQdropPath : IsPathList G Q.dropLast := by
    rw [List.dropLast_eq_take]; exact isPathList_take hQ.isPathList (by omega)
  have hRtailPath : IsPathList G R.tail := by
    rw [← List.drop_one]; exact isPathList_drop hR.isPathList (by omega)
  have hQlast : Q.getLast hQ.ne_nil = b := by
    simpa [List.getLast?_eq_some_getLast hQ.ne_nil] using hQ.getLast?_eq
  have hxQD : x ∈ Q.dropLast :=
    (mem_dropLast_iff hQ.nodup hQ.ne_nil).2
      ⟨mem_of_head?_eq_some hQ.head?_eq, by simpa [hQlast] using hxb⟩
  have hxRT : x ∈ R.tail := by
    rcases R with _ | ⟨r, T⟩
    · simp at hR2
    · simp only [List.tail_cons]
      have hra : r = a := by simpa using hR.head?_eq
      rcases List.mem_cons.mp (mem_of_getLast?_eq_some hR.getLast?_eq) with he | hm
      · exact False.elim (hax (hra.symm.trans he.symm))
      · exact hm
  let S : Set V := {w : V | w ∈ Q.dropLast} ∪ {w : V | w ∈ R.tail}
  have hSconn : ConnectedSet G S :=
    connectedSet_union (connectedSet_setOf_mem_of_isPathList hQdropPath)
      (connectedSet_setOf_mem_of_isPathList hRtailPath) (Or.inl ⟨x, hxQD, hxRT⟩)
  have hSsub : S ⊆ F \ {a, b} := by
    rintro w (hw | hw)
    · have hmem := (mem_dropLast_iff hQ.nodup hQ.ne_nil).1 hw
      have hwFa := hQsub w hmem.1
      exact ⟨hwFa.1, by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨by simpa using hwFa.2, by simpa [hQlast] using hmem.2⟩⟩
    · have hwR : w ∈ R := List.mem_of_mem_tail hw
      have hwFb := hRsub w hwR
      have hwa : w ≠ a := by
        rintro rfl
        rcases R with _ | ⟨r, T⟩
        · simp at hR2
        · have hra : r = w := by simpa using hR.head?_eq
          exact (List.nodup_cons.mp hR.nodup).1 (hra ▸ hw)
      exact ⟨hwFb.1, by simp [hwa, hwFb.2]⟩
  have hnextR : R[1]'(by omega) ∈ R.tail := by
    rcases R with _ | ⟨r, T⟩
    · simp at hR2
    · simp only [List.tail_cons, List.getElem_cons_succ]
      exact List.getElem_mem (by rw [List.length_cons] at hR2; omega)
  have haNext : G.Adj a (R[1]'(by omega)) := by
    have hadj := path_adj_succ hR.isPathList (i := 0) (by omega)
    have hR0 : R[0]'(by omega) = a := getElem_zero_of_head? hR.head?_eq (by omega)
    simpa [hR0] using hadj
  let qprev := Q[Q.length - 2]'(by omega)
  have hlast : Q[Q.length - 1]'(by omega) = b :=
    getElem_last_of_getLast? hQ.getLast?_eq (by omega)
  have hqprevne : qprev ≠ b := fun he => by
    have := hQ.nodup.getElem_inj_iff.mp (he.trans hlast.symm); omega
  have hqprevD : qprev ∈ Q.dropLast :=
    (mem_dropLast_iff hQ.nodup hQ.ne_nil).2 ⟨List.getElem_mem _, by simpa [hQlast] using hqprevne⟩
  have hbPrev : G.Adj b qprev := by
    have hadj := path_adj_succ hQ.isPathList (i := Q.length - 2) (by omega)
    have hqlen2 : Q.length - 2 + 1 = Q.length - 1 := by omega
    rw [gidx Q hqlen2 _ (by omega), hlast] at hadj
    exact hadj.symm
  exact ⟨S, hSsub, hSconn, Or.inl hxQD, ⟨R[1]'(by omega), Or.inr hnextR, haNext⟩,
    ⟨qprev, Or.inl hqprevD, hbPrev⟩⟩

/-- A connected set `S` inside `F` that avoids `a` and `b`, has neighbours of both `a` and `b`, and
contains a neighbour of `y₁` or `y₂`. -/
@[expose] def GoodConnector (G : SimpleGraph V) (F : Set V)
    (a b y₁ y₂ : V) (S : Set V) : Prop :=
  S ⊆ F \ {a, b} ∧ ConnectedSet G S ∧
    (∃ u ∈ S, G.Adj a u) ∧ (∃ v ∈ S, G.Adj b v) ∧
    ((∃ w ∈ S, G.Adj y₁ w) ∨ ∃ w ∈ S, G.Adj y₂ w)

/-- When `F₀ = R ∪ K` with `R` a path of length at least one from `x ∉ K` to `k ∈ K` and `K`
connected, deleting `x` leaves a connected set containing a neighbour of `x`. -/
private theorem delete_head_connected_of_path_union {G : SimpleGraph V} {F₀ K : Set V}
    {R : List V} {x k : V}
    (hR : IsPathFrom G R x k) (hR2 : 2 ≤ R.length)
    (hKconn : ConnectedSet G K) (hkK : k ∈ K) (hxK : x ∉ K)
    (hUeq : ({w : V | w ∈ R} ∪ K) = F₀) :
    ConnectedSet G (F₀ \ {x}) ∧ ∃ d ∈ F₀ \ {x}, G.Adj x d := by
  have hRcons : R = x :: R.tail := by
    rcases R with _ | ⟨r, L⟩
    · simp at hR2
    · have hrx : r = x := by simpa using hR.head?_eq
      simp [hrx]
  have hxRT : x ∉ R.tail := by
    have hnd := hR.nodup; rw [hRcons] at hnd; exact (List.nodup_cons.mp hnd).1
  have hRTpath : IsPathList G R.tail := by
    rw [← List.drop_one]; exact isPathList_drop hR.isPathList (by omega)
  have hkRT : k ∈ R.tail := by
    have hkR : k ∈ R := mem_of_getLast?_eq_some hR.getLast?_eq
    rw [hRcons] at hkR
    rcases List.mem_cons.mp hkR with he | hm
    · exact False.elim (hxK (he ▸ hkK))
    · exact hm
  have hDeq : F₀ \ {x} = {w : V | w ∈ R.tail} ∪ K := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq, ← hUeq]
    constructor
    · rintro ⟨hwR | hwK, hwx⟩
      · rw [hRcons] at hwR
        rcases List.mem_cons.mp hwR with rfl | hm
        · exact absurd rfl hwx
        · exact Or.inl hm
      · exact Or.inr hwK
    · rintro (hwR | hwK)
      · exact ⟨Or.inl (by rw [hRcons]; exact List.mem_cons_of_mem x hwR),
          fun he => hxRT (he ▸ hwR)⟩
      · exact ⟨Or.inr hwK, fun he => hxK (he ▸ hwK)⟩
  have hDconn : ConnectedSet G (F₀ \ {x}) := by
    rw [hDeq]
    exact connectedSet_union (connectedSet_setOf_mem_of_isPathList hRTpath) hKconn
      (Or.inl ⟨k, hkRT, hkK⟩)
  have hnextRT : R[1]'(by omega) ∈ R.tail := by
    rcases R with _ | ⟨r, L⟩
    · simp at hR2
    · simp only [List.tail_cons, List.getElem_cons_succ]
      exact List.getElem_mem (by rw [List.length_cons] at hR2; omega)
  have hxD : ∃ d ∈ F₀ \ {x}, G.Adj x d := by
    refine ⟨R[1]'(by omega), by rw [hDeq]; exact Or.inl hnextRT, ?_⟩
    have hadj := path_adj_succ hR.isPathList (i := 0) (by omega)
    have hR0 : R[0]'(by omega) = x := getElem_zero_of_head? hR.head?_eq (by omega)
    simpa [hR0] using hadj
  exact ⟨hDconn, hxD⟩

/-- Let `F₀` be a minimal `GoodConnector`, and let `x` be a vertex of `F₀` adjacent to `y₁` or `y₂`.
If neither `y₁` nor `y₂` has a neighbour inside a path from `a` to `b` in `F`, then `F₀ \ {x}` is
connected, contains neighbours of `x`, `a` and `b`, and has no neighbour of `y₁` or `y₂`. -/
theorem minimal_connector_delete [Finite V]
    (G : SimpleGraph V) (F : Set V) (a b y₁ y₂ : V)
    (haF : a ∈ F) (hbF : b ∈ F) (hab : a ≠ b) (hnab : ¬ G.Adj a b)
    (F₀ : Set V) (hF₀ : GoodConnector G F a b y₁ y₂ F₀)
    (hmin : ∀ S : Set V, GoodConnector G F a b y₁ y₂ S → F₀.ncard ≤ S.ncard)
    (x : V) (hxF₀ : x ∈ F₀) (hxy : G.Adj y₁ x ∨ G.Adj y₂ x)
    (hNo : ∀ (P : List V), IsPathFrom G P a b → (∀ w ∈ P, w ∈ F) →
      ¬ ∃ w ∈ interior P, G.Adj y₁ w ∨ G.Adj y₂ w) :
    ConnectedSet G (F₀ \ {x}) ∧
      (∃ d ∈ F₀ \ {x}, G.Adj x d) ∧
      (∃ u ∈ F₀ \ {x}, G.Adj a u) ∧
      (∃ v ∈ F₀ \ {x}, G.Adj b v) ∧
      VertexAnticomplete G y₁ (F₀ \ {x}) ∧
      VertexAnticomplete G y₂ (F₀ \ {x}) := by
  classical
  rcases hF₀ with ⟨hF₀sub, hF₀conn, haAtt, hbAtt, _⟩
  obtain ⟨P, hP, _, hPint, hKconn, ⟨k, hkK, hak⟩, ⟨l, hlK, hbl⟩⟩ :=
    exists_path_interior_attached hF₀conn hab hnab haAtt hbAtt
  let K : Set V := {w : V | w ∈ interior P}
  have hPF : ∀ w ∈ P, w ∈ F := fun w hw => by
    by_cases hwa : w = a
    · exact hwa ▸ haF
    by_cases hwb : w = b
    · exact hwb ▸ hbF
    exact (hF₀sub (hPint w ((mem_interior_iff_of_pathFrom hP).2 ⟨hw, hwa, hwb⟩))).1
  have hxK : x ∉ K := fun hx => hNo P hP hPF ⟨x, hx, hxy⟩
  obtain ⟨R, hR, hRF₀⟩ := exists_isPathFrom_of_connected hF₀conn hxF₀ (hPint k hkK)
  have hR2 : 2 ≤ R.length := two_le_length_of_ends_ne hR (fun he => hxK (he ▸ hkK))
  let U : Set V := {w : V | w ∈ R} ∪ K
  have hUconn : ConnectedSet G U :=
    connectedSet_union (connectedSet_setOf_mem_of_isPathList hR.isPathList) hKconn
      (Or.inl ⟨k, mem_of_getLast?_eq_some hR.getLast?_eq, hkK⟩)
  have hUsubF₀ : U ⊆ F₀ := fun w hw => hw.elim (hRF₀ w) (hPint w)
  have hxT : x ∈ ({w : V | w ∈ R} : Set V) := mem_of_head?_eq_some hR.head?_eq
  have hUGood : GoodConnector G F a b y₁ y₂ U :=
    ⟨fun _ hw => hF₀sub (hUsubF₀ hw), hUconn, ⟨k, Or.inr hkK, hak⟩, ⟨l, Or.inr hlK, hbl⟩,
      hxy.imp (fun h => ⟨x, Or.inl hxT, h⟩) (fun h => ⟨x, Or.inl hxT, h⟩)⟩
  have hUeq : U = F₀ := Set.eq_of_subset_of_ncard_le hUsubF₀ (hmin U hUGood) (Set.toFinite _)
  obtain ⟨hDconn', hxD⟩ := delete_head_connected_of_path_union hR hR2 hKconn hkK hxK hUeq
  have haD : ∃ u ∈ F₀ \ {x}, G.Adj a u :=
    ⟨k, ⟨hPint k hkK, fun he => hxK (he ▸ hkK)⟩, hak⟩
  have hbD : ∃ v ∈ F₀ \ {x}, G.Adj b v :=
    ⟨l, ⟨hPint l hlK, fun he => hxK (he ▸ hlK)⟩, hbl⟩
  have anti_of (y : V) (hy : y = y₁ ∨ y = y₂) : VertexAnticomplete G y (F₀ \ {x}) := by
    intro w hwD hyw
    have hDGood : GoodConnector G F a b y₁ y₂ (F₀ \ {x}) :=
      ⟨fun _ hz => hF₀sub hz.1, hDconn', haD, hbD,
        hy.elim (fun h => Or.inl ⟨w, hwD, h ▸ hyw⟩) (fun h => Or.inr ⟨w, hwD, h ▸ hyw⟩)⟩
    exact (not_lt_of_ge (hmin (F₀ \ {x}) hDGood))
      (Set.ncard_sdiff_singleton_lt_of_mem hxF₀ (Set.toFinite F₀))
  exact ⟨hDconn', hxD, haD, hbD, anti_of y₁ (Or.inl rfl), anti_of y₂ (Or.inr rfl)⟩

/-- Given an odd path `Q` from `x` to `e` with interior in `D`, if `r, s, d` avoid `Q` and satisfy
the strip adjacency pattern, then `s` must be adjacent to `x` in a Berge graph. -/
private theorem adj_s_x_of_odd_connector_path {G : SimpleGraph V} (hBerge : IsBerge G)
    {D : Set V} {Q : List V} {x e r s d : V}
    (hQ : IsPathFrom G Q x e) (hQint : ∀ w ∈ interior Q, w ∈ D)
    (hQodd : Odd (pathLength Q))
    (hrQ : r ∉ Q) (hsQ : s ∉ Q) (hdQ : d ∉ Q)
    (hrx : G.Adj r x) (hre : ¬ G.Adj r e) (hse : G.Adj s e) (hrs : ¬ G.Adj r s)
    (hrD : VertexAnticomplete G r D) (hsD : VertexAnticomplete G s D)
    (hdr : G.Adj d r) (hds : G.Adj d s) (hdx : ¬ G.Adj d x) (hde : ¬ G.Adj d e)
    (hdD : VertexAnticomplete G d D) : G.Adj s x := by
  by_contra hnsx
  have hrOther : ∀ w ∈ Q, w ≠ x → ¬ G.Adj r w := fun w hwQ hwx => by
    by_cases hwe : w = e
    · exact hwe ▸ hre
    exact hrD w (hQint w ((mem_interior_iff_of_pathFrom hQ).2 ⟨hwQ, hwx, hwe⟩))
  have hRQ : IsPathFrom G (r :: Q) r e := isPathFrom_cons hQ hrx hrQ hrOther
  have hsr : s ≠ r := fun heq => hre (heq ▸ hse)
  have hdRQ : d ∉ r :: Q := fun hm => (List.mem_cons.mp hm).elim hdr.ne hdQ
  have hsRQ : s ∉ r :: Q := fun hm => (List.mem_cons.mp hm).elim hsr hsQ
  have intRQ_Q : ∀ w ∈ interior (r :: Q), w ∈ Q ∧ w ≠ e := fun w hw => by
    have hi := (mem_interior_iff_of_pathFrom hRQ).1 hw
    exact ⟨(List.mem_cons.mp hi.1).resolve_left hi.2.1, hi.2.2⟩
  have hdInt : ∀ w ∈ interior (r :: Q), ¬ G.Adj d w := fun w hw => by
    obtain ⟨hwQ, hwe⟩ := intRQ_Q w hw
    by_cases hwx : w = x
    · exact hwx ▸ hdx
    exact hdD w (hQint w ((mem_interior_iff_of_pathFrom hQ).2 ⟨hwQ, hwx, hwe⟩))
  have hsInt : ∀ w ∈ interior (r :: Q), ¬ G.Adj s w := fun w hw => by
    obtain ⟨hwQ, hwe⟩ := intRQ_Q w hw
    by_cases hwx : w = x
    · exact hwx ▸ hnsx
    exact hsD w (hQint w ((mem_interior_iff_of_pathFrom hQ).2 ⟨hwQ, hwx, hwe⟩))
  have hQlen1 : 1 ≤ pathLength Q := by obtain ⟨k, hk⟩ := hQodd; omega
  have hC₂ : IsHoleList G (s :: d :: r :: Q) :=
    isHoleList_of_path_add_two_vertices hRQ
      (by simp only [pathLength, List.length_cons] at hQlen1 ⊢; omega) hdr hse hds
      hdRQ hsRQ hde (fun hadj => hrs hadj.symm) hdInt hsInt
  have hev := hBerge.even_of_isHoleList hC₂
  rw [holeLength_cons_cons d s hRQ.ne_nil, pathLength_cons,
    length_eq_pathLength_add_one hQ.isPathList] at hev
  obtain ⟨k, hk⟩ := hQodd; obtain ⟨l, hl⟩ := hev; omega

/-- Let `G` be Berge and `D` connected. Suppose `x` and `e` are distinct, both with neighbours in
`D`, and `r, s, c, d` form the given pattern of edges and nonedges with `x`, `e` and
`D`. Then `s` is adjacent to `x` and `x` is adjacent to `e`. This one statement serves both
symmetric cases of the last argument. -/
theorem force_end_edge
    (G : SimpleGraph V) (hBerge : IsBerge G) (D : Set V)
    (x e r s c d : V) (hxe : x ≠ e)
    (hD : ConnectedSet G D)
    (hxD : ∃ w ∈ D, G.Adj x w) (heD : ∃ w ∈ D, G.Adj e w)
    (hrOut : r ∉ D) (hsOut : s ∉ D) (hcOut : c ∉ D) (hdOut : d ∉ D)
    (hreNe : r ≠ e) (hsxNe : s ≠ x)
    (hcxNe : c ≠ x) (hdxNe : d ≠ x) (hdeNe : d ≠ e)
    (hrx : G.Adj r x) (hre : ¬ G.Adj r e) (hse : G.Adj s e)
    (hrs : ¬ G.Adj r s)
    (hrD : VertexAnticomplete G r D) (hsD : VertexAnticomplete G s D)
    (hcr : G.Adj c r) (hce : G.Adj c e) (hcx : ¬ G.Adj c x)
    (hcD : VertexAnticomplete G c D)
    (hdr : G.Adj d r) (hds : G.Adj d s)
    (hdx : ¬ G.Adj d x) (hde : ¬ G.Adj d e)
    (hdD : VertexAnticomplete G d D) :
    G.Adj s x ∧ G.Adj x e := by
  classical
  obtain ⟨Q, hQ, hQint⟩ := exists_path_interior_in hD hxD heD
  have hQ2 : 2 ≤ Q.length := two_le_length_of_ends_ne hQ hxe
  have hQlen1 : 1 ≤ pathLength Q := by simp only [pathLength]; omega
  have not_mem_Q (z : V) (hzx : z ≠ x) (hze : z ≠ e) (hzD : z ∉ D) : z ∉ Q := fun hzQ =>
    hzD (hQint z ((mem_interior_iff_of_pathFrom hQ).2 ⟨hzQ, hzx, hze⟩))
  have hrQ : r ∉ Q := not_mem_Q r hrx.ne hreNe hrOut
  have hsQ : s ∉ Q := not_mem_Q s hsxNe hse.ne hsOut
  have hcQ : c ∉ Q := not_mem_Q c hcxNe hce.ne hcOut
  have hdQ : d ∉ Q := not_mem_Q d hdxNe hdeNe hdOut
  have hC₁ : IsHoleList G (c :: r :: Q) :=
    isHoleList_of_path_add_two_vertices hQ hQlen1 hrx hce hcr.symm hrQ hcQ hre hcx
      (fun w hw => hrD w (hQint w hw)) (fun w hw => hcD w (hQint w hw))
  have hQodd : Odd (pathLength Q) := by
    have hev := hBerge.even_of_isHoleList hC₁
    rw [holeLength_cons_cons r c hQ.ne_nil] at hev
    obtain ⟨k, hk⟩ := hev; exact ⟨k - 2, by omega⟩
  have hsx : G.Adj s x :=
    adj_s_x_of_odd_connector_path hBerge hQ hQint hQodd hrQ hsQ hdQ hrx hre hse hrs hrD hsD
      hdr hds hdx hde hdD
  have hxeAdj : G.Adj x e := by
    by_contra hnxe
    have hshort : ¬ 2 ≤ pathLength Q := fun hlong => by
      have hev := hBerge.even_of_isHoleList
        (isHoleList_of_path_add_vertex hQ hlong hsx hse hsQ (fun w hw => hsD w (hQint w hw)))
      rw [holeLength_cons s hQ.ne_nil] at hev
      obtain ⟨k, hk⟩ := hQodd; obtain ⟨l, hl⟩ := hev; omega
    have hQlen : Q.length = 2 := by rw [length_eq_pathLength_add_one hQ.isPathList]; omega
    have hadj := path_adj_succ hQ.isPathList (i := 0) (by omega)
    have hQ0 : Q[0]'(by omega) = x := getElem_zero_of_head? hQ.head?_eq (by omega)
    have hQ1 : Q[1]'(by omega) = e :=
      (gidx Q (by omega) _ _).trans (getElem_last_of_getLast? hQ.getLast?_eq (by omega))
    rw [hQ0, hQ1] at hadj
    exact hnxe hadj
  exact ⟨hsx, hxeAdj⟩

end PaperLib.PerfectGraph
end
