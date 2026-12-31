/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.MajorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.NewPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.PathParity
import Mathlib.Tactic.TypeStar

/-!
# A path between the two sides of a hyperprism

Let `f` be a path from `s` to `t` outside a hyperprism. We call `f` a link if the only edges from
`f` to the hyperprism join `s` to vertices of `A` and `t` to vertices of `B`, and if both ends see
at least two strips. This file shows that a maximal hyperprism has no link, in a Berge graph with no
nondegenerate appearance of `K₄` and no balanced skew partition.

If `f` has an odd number of vertices, then for every rung either both its ends are seen by `f`, or
none of them. If the number is even, then exactly one of the ends is seen. We say that a rung is of
the first kind if its first vertex is adjacent to `s`, and of the second kind otherwise.

Consider two rungs of the same strip of different kinds. An edge between them that does not join
their first or their last vertices would give a rung that contradicts the parity of `f`. Their first
vertices are adjacent, since otherwise the parity of the longer path that starts with one of these
vertices would be wrong. This uses a rung of the second kind in another strip. So the only edges
between rungs of different kinds join their first and their last vertices.

Now take the rungs of the second kind as one strip, and divide the rungs of the first kind into two
strips. The path `f`, extended by a vertex of `B` if its number of vertices is even, can be added to
the strip of the second kind. If there are no rungs of the second kind in two of the strips, then
`f` is a new rung of the third strip.

## Main definitions

* `IsHyperprismLink`: links of a hyperprism

## Main results

* `HyperprismSetup.not_isHyperprismLink`: a maximal hyperprism has no link

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {S : Fin 3 → Set V} {A B : Set V} {f p q : List V}
  {s t u x y x' y' : V} {i k : Fin 3}

/-- The path `f` from `s` to `t` avoids the strips, the only edges between `f` and the strips join
`s` to `A` and `t` to `B`, and both `s` and `t` have neighbours in at least two strips. -/
structure IsHyperprismLink (G : SimpleGraph V) (S : Fin 3 → Set V) (A B : Set V) (f : List V)
    (s t : V) : Prop where
  /-- The list `f` is a path from `s` to `t`. -/
  isPathFrom : IsPathFrom G f s t
  /-- The path avoids the strips. -/
  notMem : ∀ z ∈ f, ∀ i, z ∉ S i
  /-- An edge from the path to a strip joins `s` to `A` or `t` to `B`. -/
  mem_of_adj : ∀ z ∈ f, ∀ i, ∀ w ∈ S i, G.Adj z w → (z = s ∧ w ∈ A) ∨ (z = t ∧ w ∈ B)
  /-- Outside every strip `s` has a neighbour in `A`. -/
  exists_a : ∀ k, ∃ i ≠ k, ∃ u ∈ S i, u ∈ A ∧ G.Adj s u
  /-- Outside every strip `t` has a neighbour in `B`. -/
  exists_b : ∀ k, ∃ i ≠ k, ∃ v ∈ S i, v ∈ B ∧ G.Adj t v

namespace IsHyperprismLink

/-- The reversed path is a link when `A` and `B` are exchanged. -/
theorem swap (hf : IsHyperprismLink G S A B f s t) : IsHyperprismLink G S B A f.reverse t s where
  isPathFrom := hf.isPathFrom.reverse
  notMem z hz := hf.notMem z (List.mem_reverse.mp hz)
  mem_of_adj z hz i w hw hzw := (hf.mem_of_adj z (List.mem_reverse.mp hz) i w hw hzw).symm
  exists_a := hf.exists_b
  exists_b := hf.exists_a

/-- A neighbour of `s` in `A` sees no other vertex of the link. -/
private theorem seesOnly (hf : IsHyperprismLink G S A B f s t) (hAB : Disjoint A B) (hu : u ∈ S i)
    (huA : u ∈ A) (hsu : G.Adj s u) : SeesOnly G f s u :=
  ⟨fun huf => hf.notMem u huf i hu, fun z hz =>
    ⟨fun huz => (hf.mem_of_adj z hz i u hu huz.symm).elim And.left fun hc =>
      absurd hc.2 (Set.disjoint_left.mp hAB huA), fun he => he ▸ hsu.symm⟩⟩

/-- The only possible edges between a link and a rung join their first and their last vertices. -/
private theorem meetsRungAtEnds (hf : IsHyperprismLink G S A B f s t)
    (hp : IsRung G (S k) A B p x y) : MeetsRungAtEnds G f s t p x y where
  isPathFrom := hf.isPathFrom
  notMem z hz hzp := hf.notMem z hz k (hp.subset hzp)
  adj z hz w hw hzw := (hf.mem_of_adj z hz k w (hp.subset hw) hzw).imp
    (And.imp_right (hp.mem_a_iff hw).mp) (And.imp_right (hp.mem_b_iff hw).mp)

/-- The parity of the link tells whether it sees both ends of a rung or none, or only one of them.
-/
private theorem odd_length_iff (hf : IsHyperprismLink G S A B f s t) (h : IsHyperprism G S A B)
    (hG : IsBerge G) (hp : IsRung G (S k) A B p x y) :
    Odd f.length ↔ (G.Adj s x ↔ G.Adj t y) := by
  refine h.odd_length_iff hG hp (hf.meetsRungAtEnds hp) (Or.inr ?_) (Or.inr ?_)
  · obtain ⟨i, hi, u, hu, huA, hsu⟩ := hf.exists_a k
    exact ⟨i, hi, u, hu, huA, hf.seesOnly h.disjoint_ends hu huA hsu⟩
  · obtain ⟨i, hi, v, hv, hvB, htv⟩ := hf.exists_b k
    exact ⟨i, hi, v, hv, hvB, (hf.swap.seesOnly h.disjoint_ends.symm hv hvB htv).congr
      fun _ => List.mem_reverse.symm⟩

/-! ### Two rungs of different kinds -/

/-- Let `p` and `q` be rungs of the same strip, and let `s` see the first vertex of exactly one of
them. Then every edge between them contains the last vertex of `p` or the first vertex of `q`. -/
private theorem eq_or_eq_of_adj (hf : IsHyperprismLink G S A B f s t) (h : IsHyperprism G S A B)
    (hG : IsBerge G) (hp : IsRung G (S k) A B p x y) (hq : IsRung G (S k) A B q x' y')
    (hne : ¬ (G.Adj s x ↔ G.Adj s x')) {z w : V} (hz : z ∈ p) (hw : w ∈ q) (hzw : G.Adj z w) :
    z = y ∨ w = x' := by
  by_contra! ⟨hzy, hwx⟩
  obtain ⟨l, hl⟩ := hp.exists_of_adj hq (h.ne hp) (h.ne hq) hz hzy hw hwx hzw
  have h1 := hf.odd_length_iff h hG hl
  have h2 := hf.odd_length_iff h hG hq
  tauto

/-- Let `s` see the first vertex of the rung `p`, but not the first vertex of the rung `q` of the
same strip and not all vertices of `A` in the other strips. Then these two first vertices are
adjacent. -/
private theorem adj_first (hf : IsHyperprismLink G S A B f s t) (h : IsHyperprism G S A B)
    (hG : IsBerge G)
    (hp : IsRung G (S k) A B p x y) (hq : IsRung G (S k) A B q x' y') (hx : G.Adj s x)
    (hx' : ¬ G.Adj s x') (hA : ∃ i ≠ k, ∃ u ∈ S i, u ∈ A ∧ ¬ G.Adj s u) : G.Adj x x' := by
  by_contra hxx
  have hxf : x ∉ f := fun hc => hf.notMem x hc k hp.left_mem
  have hst := hf.isPathFrom.ends_mem
  have hxB := Set.disjoint_left.mp h.disjoint_ends hp.a_mem
  -- compare the parity of `f` with the parity of the path `x :: f`
  have h1 := hf.odd_length_iff h hG hq
  have h2 := h.odd_length_iff hG hq ⟨hf.isPathFrom.cons_of_seesOnly
    (hf.seesOnly h.disjoint_ends hp.left_mem hp.a_mem hx), ?_, ?_⟩ (Or.inr ?_) (Or.inr ?_)
  · rw [List.length_cons, Nat.odd_add_one] at h2
    tauto
  · rintro z hz hzq
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx' ((hq.mem_a_iff hzq).mp hp.a_mem ▸ hx)
    · exact hf.notMem z hz k (hq.subset hzq)
  · intro z hz w hw hzw
    rcases List.mem_cons.mp hz with rfl | hz
    · refine absurd ?_ hxx
      exact (hf.eq_or_eq_of_adj h hG hp hq (by tauto) hp.isPathFrom.ends_mem.1 hw
        hzw).elim (fun he => absurd he (h.ne hp)) fun he => he ▸ hzw
    · exact Or.inr (((hf.meetsRungAtEnds hq).adj z hz w hw hzw).resolve_left fun hc =>
        hx' (hc.1 ▸ hc.2 ▸ hzw))
  · obtain ⟨i, hi, u, hu, huA, hsu⟩ := hA
    have hux := (h.adj_iff hi u hu x hp.left_mem).mpr (Or.inl ⟨huA, hp.a_mem⟩)
    have huf : u ∉ f := fun hc => hf.notMem u hc i hu
    refine ⟨i, hi, u, hu, huA, ⟨by simpa [hux.ne] using huf, fun z hz => ?_⟩⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact iff_of_true hux rfl
    · refine iff_of_false (fun huz => ?_) fun he => hxf (he ▸ hz)
      exact (hf.mem_of_adj z hz i u hu huz.symm).elim (fun hc => hsu (hc.1 ▸ huz.symm)) fun hc =>
        Set.disjoint_left.mp h.disjoint_ends huA hc.2
  · obtain ⟨i, hi, v, hv, hvB, htv⟩ := hf.exists_b k
    have hvx : ¬ G.Adj v x := fun hc => h.not_adj hG hp.a_mem hvB hc.symm
    have hvs := hf.swap.seesOnly h.disjoint_ends.symm hv hvB htv
    have hne : v ≠ x := fun he => hxB (he ▸ hvB)
    refine ⟨i, hi, v, hv, hvB, ⟨by simpa [hne] using hvs.notMem, fun z hz => ?_⟩⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact iff_of_false hvx fun he => hxf (he ▸ hst.2)
    · exact hvs.adj_iff z (List.mem_reverse.mpr hz)

/-- Let `p` and `q` be rungs of the same strip, and let `s` see the first vertex of `p` but not the
first vertex of `q`. Suppose that `s` does not see all vertices of `A` in the other strips, and that
`t` does not see all vertices of `B` in the other strips. Then the only edges between `p` and `q`
join their first and their last vertices. -/
private theorem joinedAtEnds (hf : IsHyperprismLink G S A B f s t) (h : IsHyperprism G S A B)
    (hG : IsBerge G) (hA : ∀ k, ∃ i ≠ k, ∃ u ∈ S i, u ∈ A ∧ ¬ G.Adj s u)
    (hB : ∀ k, ∃ i ≠ k, ∃ v ∈ S i, v ∈ B ∧ ¬ G.Adj t v) (hp : IsRung G (S k) A B p x y)
    (hq : IsRung G (S k) A B q x' y') (hx : G.Adj s x) (hx' : ¬ G.Adj s x') :
    JoinedAtEnds G p x y q x' y' := by
  have hyy : G.Adj y y' := by
    have h1 := hf.odd_length_iff h hG hp
    have h2 := hf.odd_length_iff h hG hq
    by_cases hy : G.Adj t y
    · exact hf.swap.adj_first h.swap hG hp.swap hq.swap hy (by tauto) (hB k)
    · exact (hf.swap.adj_first h.swap hG hq.swap hp.swap (by tauto) hy (hB k)).symm
  intro z hz w hw
  refine ⟨fun hzw => ?_, ?_⟩
  · have h1 := hf.eq_or_eq_of_adj h hG hp hq (by tauto) hz hw hzw
    have h2 := hf.eq_or_eq_of_adj h hG hq hp (by tauto) hw hz hzw.symm
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
    exacts [Or.inr ⟨rfl, h2⟩, absurd h2.symm (h.ne hp), absurd h2 (h.ne hq), Or.inl ⟨h2, rfl⟩]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hf.adj_first h hG hp hq hx hx' (hA k), hyy]

/-! ### The new hyperprism -/

variable [Finite V]

/-- Suppose that `s` does not see all vertices of `A` outside any strip, and similarly for `t` and
`B`. Then no path `q` that leaves the hyperprism is joined at its ends to all rungs whose first
vertex is adjacent to `s`. -/
private theorem false_of_path (hf : IsHyperprismLink G S A B f s t)
    (h : IsMaximalHyperprism G S A B)
    (hG : IsBerge G) (hA : ∀ k, ∃ i ≠ k, ∃ u ∈ S i, u ∈ A ∧ ¬ G.Adj s u)
    (hB : ∀ k, ∃ i ≠ k, ∃ v ∈ S i, v ∈ B ∧ ¬ G.Adj t v) {s' t' : V} (hq : IsPathFrom G q s' t')
    (hst : s' ≠ t') (hout : ∃ z ∈ q, ∀ i, z ∉ S i)
    (hnew : ∀ ⦃k p x y⦄, IsRung G (S k) A B p x y → G.Adj s x → JoinedAtEnds G q s' t' p x y) :
    False := by
  classical
  obtain ⟨i, -, u, hu, huA, hsu⟩ := hf.exists_a 0
  obtain ⟨j, hji, u', hu', huA', hsu'⟩ := hf.exists_a i
  refine h.false_of_path (row := fun k x => if G.Adj s x then if k = i then 0 else 1 else 2)
    (r := 2) hq hst hout (fun k hk => ?_) (fun k p x y p' x' y' hp hp' hne => ?_)
    fun k p x y hp hk => ?_
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · obtain ⟨p, y, hp⟩ := h.exists_rung_of_mem_a hu huA
      exact ⟨i, p, u, y, hp, by simp [hsu]⟩
    · obtain ⟨p, y, hp⟩ := h.exists_rung_of_mem_a hu' huA'
      exact ⟨j, p, u', y, hp, by simp [hsu', hji]⟩
  · by_cases hx : G.Adj s x <;> by_cases hx' : G.Adj s x'
    · simp [hx, hx'] at hne
    · exact hf.joinedAtEnds h.toIsHyperprism hG hA hB hp hp' hx hx'
    · exact (hf.joinedAtEnds h.toIsHyperprism hG hA hB hp' hp hx' hx).symm
    · simp [hx, hx'] at hne
  · by_cases hx : G.Adj s x
    · exact hnew hp hx
    · simp [hx] at hk

/-- A link with an odd number of vertices has two different ends. Otherwise its only vertex is major
for an even prism. -/
private theorem ends_ne (hf : IsHyperprismLink G S A B f s t) (h : HyperprismSetup G S A B)
    (hodd : Odd f.length) : s ≠ t := by
  rintro rfl
  have hG := h.isBerge
  obtain ⟨i, -, u, hu, huA, hsu⟩ := hf.exists_a 0
  obtain ⟨j, hji, u', hu', huA', hsu'⟩ := hf.exists_a i
  obtain ⟨p, y, hp⟩ := h.exists_rung_of_mem_a hu huA
  obtain ⟨p', y', hp'⟩ := h.exists_rung_of_mem_a hu' huA'
  obtain ⟨R, a, b, hR⟩ := h.exists_rungs
  have hy := ((hf.odd_length_iff h.toIsHyperprism hG hp).mp hodd).mp hsu
  have hy' := ((hf.odd_length_iff h.toIsHyperprism hG hp').mp hodd).mp hsu'
  have hR' := isRung_update (isRung_update hR hp) hp'
  refine h.not_admitsBalancedSkewPartition (balancedSkewPartition_of_major_evenPrism hG
    h.noNondegenerateK4Appearance (h.isEvenPrism hG hR') (v := s)
    ⟨⟨i, ?_, j, ?_, hji.symm⟩, ⟨i, ?_, j, ?_, hji.symm⟩⟩)
  · simpa [hji.symm] using hsu
  · simpa using hsu'
  · simpa [hji.symm] using hy
  · simpa using hy'

/-- A link with an odd number of vertices sees both ends or no end of every rung. If in two strips
all rungs have both ends seen, then the link is a new rung of the third strip. Otherwise the rungs
with no end seen form a new strip together with the link. -/
private theorem false_of_odd (hf : IsHyperprismLink G S A B f s t) (h : HyperprismSetup G S A B)
    (hodd : Odd f.length) : False := by
  have hs := hf.isPathFrom.ends_mem.1
  have hG := h.isBerge
  have hst := hf.ends_ne h hodd
  have hpar : ∀ {k p x y}, IsRung G (S k) A B p x y → (G.Adj s x ↔ G.Adj t y) := fun hp =>
    (hf.odd_length_iff h.toIsHyperprism hG hp).mp hodd
  have hnew : ∀ ⦃k p x y⦄, IsRung G (S k) A B p x y → G.Adj s x → JoinedAtEnds G f s t p x y := by
    intro k p x y hp hx z hz w hw
    refine ⟨(hf.meetsRungAtEnds hp).adj z hz w hw, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hx, (hpar hp).mp hx]
  by_cases hall : ∃ k, ∀ i ≠ k, ∀ u ∈ S i, u ∈ A → G.Adj s u
  · -- the path is a new rung of the strip `S k`
    obtain ⟨k, hk⟩ := hall
    obtain ⟨R, a, b, hR⟩ := h.exists_rungs
    exact h.false_of_path (row := fun i _ => i) (r := k) hf.isPathFrom hst ⟨s, hs, hf.notMem s hs⟩
      (fun i _ => ⟨i, R i, a i, b i, hR i, rfl⟩) (fun _ _ _ _ _ _ _ _ _ hne => absurd rfl hne)
      fun i p x y hp hi => hnew hp (hk i hi x hp.left_mem hp.a_mem)
  · push Not at hall
    refine hf.false_of_path h.toIsMaximalHyperprism hG hall (fun k => ?_) hf.isPathFrom hst
      ⟨s, hs, hf.notMem s hs⟩ hnew
    obtain ⟨i, hi, u, hu, huA, hsu⟩ := hall k
    obtain ⟨p, y, hp⟩ := h.exists_rung_of_mem_a hu huA
    exact ⟨i, hi, y, hp.right_mem, hp.b_mem, fun hy => hsu ((hpar hp).mpr hy)⟩

/-- A link with an even number of vertices sees exactly one end of every rung. Let `v` be a
neighbour of `t` in `B`. Then the link followed by `v` can be added to the strip of the rungs whose
last vertex is seen. -/
private theorem false_of_not_odd (hf : IsHyperprismLink G S A B f s t)
    (h : IsMaximalHyperprism G S A B) (hG : IsBerge G) (hodd : ¬ Odd f.length) : False := by
  have hs := hf.isPathFrom.ends_mem.1
  have hpar : ∀ {k p x y}, IsRung G (S k) A B p x y → ¬ (G.Adj s x ↔ G.Adj t y) := fun hp =>
    mt (hf.odd_length_iff h.toIsHyperprism hG hp).mpr hodd
  obtain ⟨j, -, v, hv, hvB, htv⟩ := hf.exists_b 0
  have hvf : v ∉ f := fun hc => hf.notMem v hc j hv
  have hA : ∀ k, ∃ i ≠ k, ∃ u ∈ S i, u ∈ A ∧ ¬ G.Adj s u := fun k => by
    obtain ⟨i, hi, y, hy, hyB, hty⟩ := hf.exists_b k
    obtain ⟨p, x, hp⟩ := h.exists_rung_of_mem_b hy hyB
    exact ⟨i, hi, x, hp.left_mem, hp.a_mem, fun hx => hpar hp (iff_of_true hx hty)⟩
  have hB : ∀ k, ∃ i ≠ k, ∃ v ∈ S i, v ∈ B ∧ ¬ G.Adj t v := fun k => by
    obtain ⟨i, hi, x, hx, hxA, hsx⟩ := hf.exists_a k
    obtain ⟨p, y, hp⟩ := h.exists_rung_of_mem_a hx hxA
    exact ⟨i, hi, y, hp.right_mem, hp.b_mem, fun hy => hpar hp (iff_of_true hsx hy)⟩
  have hvt : ∀ z ∈ f, z ≠ t → ¬ G.Adj v z := fun z hz hzt hvz =>
    (hf.mem_of_adj z hz j v hv hvz.symm).elim
      (fun hc => Set.disjoint_right.mp h.disjoint_ends hvB hc.2) fun hc => hzt hc.1
  have hsv : s ≠ v := fun he => hvf (he ▸ hs)
  refine hf.false_of_path h hG hA hB (hf.isPathFrom.concat htv.symm hvf hvt) hsv
    ⟨s, List.mem_append_left _ hs, hf.notMem s hs⟩ fun k p x y hp hx z hz w hw => ?_
  have hy : ¬ G.Adj t y := fun hy => hpar hp (iff_of_true hx hy)
  rcases List.mem_append.mp hz with hz | hz
  · refine ⟨fun hzw => ?_, ?_⟩
    · exact Or.inl (((hf.meetsRungAtEnds hp).adj z hz w hw hzw).resolve_right fun hc =>
        hy (hc.1 ▸ hc.2 ▸ hzw))
    · rintro (⟨rfl, rfl⟩ | ⟨he, -⟩)
      exacts [hx, absurd (he ▸ hz) hvf]
  · obtain rfl := List.mem_singleton.mp hz
    obtain ⟨p', x', hp'⟩ := h.exists_rung_of_mem_b hv hvB
    have hj : JoinedAtEnds G p x y p' x' z := by
      by_cases hkj : k = j
      · subst hkj
        exact hf.joinedAtEnds h.toIsHyperprism hG hA hB hp hp' hx fun hx' =>
          hpar hp' (iff_of_true hx' htv)
      · exact h.joinedAtEnds hkj hp hp'
    rw [G.adj_comm, hj w hw z hp'.isPathFrom.ends_mem.2]
    simp [(h.ne hp').symm, hsv.symm]

end IsHyperprismLink

/-- Let `G` be a Berge graph with no nondegenerate appearance of `K₄` and no balanced skew
partition. Then a maximal hyperprism in `G` has no link. -/
theorem HyperprismSetup.not_isHyperprismLink [Finite V] (h : HyperprismSetup G S A B) :
    ¬ IsHyperprismLink G S A B f s t := fun hf => by
  by_cases hodd : Odd f.length
  exacts [hf.false_of_odd h hodd, hf.false_of_not_odd h.toIsMaximalHyperprism h.isBerge hodd]

/-! ### Examples -/

/-- The graph used in the witness below: the edge `4 5`, where `4` is also adjacent to `0` and `1`,
and `5` to `2` and `3`. -/
private def linkWitness : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x = 4 ∧ (y.val < 2 ∨ y = 5)) ∨ (x = 5 ∧ (y = 2 ∨ y = 3))

private instance : DecidableRel linkWitness.Adj := fun x y => by
  unfold linkWitness; infer_instance

/-- The path `4 5` is a link for the strips `{0, 2}`, `{1, 3}` and `∅`, with `A = {0, 1}` and
`B = {2, 3}`. -/
example : IsHyperprismLink linkWitness (fun i => {v | v.val < 4 ∧ v.val % 2 = i.val})
    {v | v.val < 2} {v | v = 2 ∨ v = 3} [4, 5] 4 5 where
  isPathFrom := isPathFrom_pair (by decide)
  notMem z hz i hi := by
    have h4 : z.val < 4 := hi.1
    rcases List.mem_pair.mp hz with rfl | rfl <;> exact absurd h4 (by decide)
  mem_of_adj z hz i w _ hzw := by
    simp only [Set.mem_ofPred_eq]
    decide +revert
  exists_a k := by
    by_cases hk : k = 0
    exacts [⟨1, by omega, 1, ⟨by decide, rfl⟩, by decide, by decide⟩,
      ⟨0, by omega, 0, ⟨by decide, rfl⟩, by decide, by decide⟩]
  exists_b k := by
    by_cases hk : k = 0
    exacts [⟨1, by omega, 3, ⟨by decide, rfl⟩, Or.inr rfl, by decide⟩,
      ⟨0, by omega, 2, ⟨by decide, rfl⟩, Or.inl rfl, by decide⟩]

end PaperLib.PerfectGraph
