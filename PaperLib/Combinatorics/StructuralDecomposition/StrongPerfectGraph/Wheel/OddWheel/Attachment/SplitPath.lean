/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.Transition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.CompleteEnd
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours

/-!
# Two ends with neighbours of opposite parity

Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `R` be a path from `f` to `g` off the
rim with no `Y`-complete vertex. Suppose the internal vertices of `R` have no rim neighbours, and
every rim neighbour of `f` has wheel parity opposite to every rim neighbour of `g`. This file shows
that every rim neighbour of `f` is adjacent to every rim neighbour of `g`.

If `g` has two rim neighbours, then every rim neighbour `z` of `f` is `Y`-complete: the two arms at
`z` contain no other neighbour of `f`, since otherwise there are two disjoint transitions. If `f`
also has two rim neighbours, then the rim neighbours of the neighbours of `f` are neighbours of `g`
and conversely, which again gives two disjoint transitions. If `z` is the only rim neighbour of `f`,
then the two arms give two side paths. If `f` and `g` have only one rim neighbour each, then the two
rim paths between them are transitions with the same ends.

## Main definitions

* `SplitPath`: the assumptions on the path

## Main results

* `SplitPath.adj_of_adj`: the rim neighbours of the two ends are adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {π : V → ℕ} {R T T' : List V}
  {f g z a b p q x y : V}

/-- This structure collects the hypotheses of one case of statement 16.2. The rim neighbours of `f`
and those of `g` have different colours, and the other vertices of the path `R` have no rim
neighbours. -/
structure SplitPath (G : SimpleGraph V) (C : List V) (Y : Set V) (π : V → ℕ) (R : List V)
    (f g : V) : Prop extends WheelPath G C Y π R f g where
  /-- Only the ends of `R` have rim neighbours. -/
  eq_or_eq : ∀ x ∈ R, ∀ c ∈ C, G.Adj x c → x = f ∨ x = g
  /-- A rim neighbour of `f` and a rim neighbour of `g` have different colours. -/
  colour_ne : ∀ c ∈ C, ∀ d ∈ C, G.Adj f c → G.Adj g d → π c ≠ π d

namespace SplitPath

variable (h : SplitPath G C Y π R f g)
include h

/-- The path can be read in the other direction. -/
private theorem reverse : SplitPath G C Y π R.reverse g f where
  __ := h.toWheelPath.reverse
  eq_or_eq x hx c hc hxc := (h.eq_or_eq x (List.mem_reverse.mp hx) c hc hxc).symm
  colour_ne c hc d hd hgc hfd := (h.colour_ne d hd c hc hfd hgc).symm

/-- No rim vertex is adjacent to both ends of the path. -/
private theorem not_adj_right (hx : x ∈ C) (hfx : G.Adj f x) : ¬ G.Adj g x :=
  fun hgx => h.colour_ne x hx x hx hfx hgx rfl

/-- A rim path whose only neighbour of `f` is its first vertex and whose only neighbour of `g` is
its last vertex is a transition. -/
private theorem transition (hT : IsPathFrom G T x y) (hTC : ∀ v ∈ T, v ∈ C)
    (hTf : ∀ v ∈ T, (G.Adj f v ↔ v = x)) (hTg : ∀ v ∈ T, (G.Adj g v ↔ v = y)) :
    Transition G C R f g T x y := by
  obtain ⟨hx, hy⟩ := hT.ends_mem
  refine Transition.of_adj hT hTC ((hTf x hx).mpr rfl) ((hTg y hy).mpr rfl)
    fun u hu v hv huv => ?_
  rcases h.eq_or_eq u hu v (hTC v hv) huv with rfl | rfl
  exacts [Or.inl ⟨rfl, (hTf v hv).mp huv⟩, Or.inr ⟨rfl, (hTg v hv).mp huv⟩]

/-- A rim path that contains a neighbour of `f` and a neighbour of `g` contains a transition whose
ends have opposite wheel parity. -/
private theorem exists_transition (hT : IsPathList G T) (hTC : ∀ v ∈ T, v ∈ C)
    (hf : ∃ u ∈ T, G.Adj f u) (hg : ∃ v ∈ T, G.Adj g v) :
    ∃ S s t, (∀ v ∈ S, v ∈ T) ∧ Transition G C R f g S s t ∧ π s ≠ π t := by
  obtain ⟨S, s, t, hS, hST, hSf, hSg⟩ :=
    hT.connectedSet_setOf_mem.exists_path_between hf hg
  obtain ⟨hs, ht⟩ := hS.ends_mem
  have hSC : ∀ v ∈ S, v ∈ C := fun v hv => hTC v (hST v hv)
  exact ⟨S, s, t, hST, h.transition hS hSC hSf hSg,
    h.colour_ne s (hSC s hs) t (hSC t ht) ((hSf s hs).mpr rfl) ((hSg t ht).mpr rfl)⟩

/-- Let `z` be a rim neighbour of `f`, and take two arms at `z` with no edges between them and no
common vertex. Then the first arm, extended by `z`, is a transition. Otherwise the arm contains a
neighbour of `f`. So the arm contains a transition, and the other arm, extended by `z`, contains a
disjoint one. -/
private theorem transition_of_arms [Finite V] (hz : IsRimNeighbours G C z a b) (hfz : G.Adj f z)
    (hT : RimArm G C g z a p T) (hT' : RimArm G C g z b q T')
    (hTT : ∀ x ∈ T, ∀ y ∈ T', x ≠ y ∧ ¬ G.Adj x y) : Transition G C R f g (z :: T) z p := by
  obtain ⟨haT, hpT⟩ := hT.isPathFrom.ends_mem
  obtain ⟨hbT, hqT⟩ := hT'.isPathFrom.ends_mem
  have hzT := hT.isPathFrom_cons hz fun hb => (hTT b hb b hbT).1 rfl
  have hzT' := hT'.isPathFrom_cons hz.symm fun ha => (hTT a haT a ha).1 rfl
  have hgz := h.not_adj_right hz.mem hfz
  suffices hfT : ∀ u ∈ T, ¬ G.Adj f u from
    h.transition hzT (List.forall_mem_cons.mpr ⟨hz.mem, hT.subset⟩)
      (List.forall_mem_cons.mpr ⟨by simp [hfz], fun v hv =>
        iff_of_false (hfT v hv) (ne_of_mem_of_not_mem hv hT.notMem)⟩)
      (List.forall_mem_cons.mpr ⟨iff_of_false hgz fun he => hT.notMem (he ▸ hpT), hT.adj_iff⟩)
  intro u hu hfu
  obtain ⟨S, s, t, hST, hS, hne⟩ := h.exists_transition hT.isPathFrom.isPathList hT.subset
    ⟨u, hu, hfu⟩ ⟨p, hpT, hT.adj_last⟩
  obtain ⟨S', s', t', hST', hS', hne'⟩ := h.exists_transition hzT'.isPathList
    (List.forall_mem_cons.mpr ⟨hz.mem, hT'.subset⟩) ⟨z, List.mem_cons_self, hfz⟩
    ⟨q, List.mem_cons_of_mem z hqT, hT'.adj_last⟩
  obtain ⟨hs, ht⟩ := hS.isPathFrom.ends_mem
  obtain ⟨hs', ht'⟩ := hS'.isPathFrom.ends_mem
  obtain rfl := (hT.adj_iff t (hST t ht)).mp (hS.adj_right h.toWheelPath)
  have htz : t' ≠ z := fun he => hgz (he ▸ hS'.adj_right h.toWheelPath)
  refine hS.false_of_disjoint h.toWheelPath hS' hne hne' (fun x hx hx' => ?_)
    (hTT s (hST s hs) t' (List.mem_of_ne_of_mem htz (hST' t' ht'))).2 fun hadj => ?_
  · rcases List.mem_cons.mp (hST' x hx') with rfl | hx'
    exacts [hT.notMem (hST _ hx), (hTT x (hST x hx) x hx').1 rfl]
  · rcases List.mem_cons.mp (hST' s' hs') with rfl | hsT'
    · -- the first arm is a single vertex, so it does not contain a transition
      obtain rfl := (hT.adj_iff_eq hz hzT hpT).mp hadj.symm
      have hsT := hST s hs
      rw [hT.isPathFrom.eq_singleton_of_self, List.mem_singleton] at hsT
      exact hne (congrArg π hsT)
    · exact (hTT t hpT s' hsT').2 hadj

/-- Let `z` be a rim neighbour of `f`, and suppose `g` has two rim neighbours. Then there are two
arms at `z` that give transitions, and `z` is `Y`-complete. -/
private theorem exists_transitions [Finite V] (hz : IsRimNeighbours G C z a b) (hfz : G.Adj f z)
    (hg : {v | v ∈ C ∧ G.Adj g v}.Nontrivial) :
    VertexComplete G z Y ∧ ∃ p q T T', RimArm G C g z a p T ∧ RimArm G C g z b q T' ∧
      Transition G C R f g (z :: T) z p ∧ Transition G C R f g (z :: T') z q := by
  obtain ⟨x, ⟨hx, hgx⟩, y, ⟨hy, hgy⟩, hxy⟩ := hg
  have hgz : ∀ v ∈ C, G.Adj g v → v ≠ z := fun v _ hgv he =>
    h.not_adj_right hz.mem hfz (he ▸ hgv)
  obtain ⟨p, q, T, T', hT, hT', hTT⟩ := hz.exists_arms h.isHoleList ⟨x, hx, hgz x hx hgx, hgx⟩
  obtain ⟨-, hpT⟩ := hT.isPathFrom.ends_mem
  obtain ⟨-, hqT⟩ := hT'.isPathFrom.ends_mem
  have honly : (∀ v ∈ C, v = z ∨ v ∈ T ∨ v ∈ T') → ∀ v ∈ C, G.Adj g v → v = p ∨ v = q :=
    fun hcover v hv hgv => ((hcover v hv).resolve_left (hgz v hv hgv)).imp
      (fun hvT => (hT.adj_iff v hvT).mp hgv) fun hvT => (hT'.adj_iff v hvT).mp hgv
  rcases hTT with ⟨rfl, -, -, hcover⟩ | hTT
  · refine absurd ?_ hxy
    rw [or_self_iff.mp (honly hcover x hx hgx), or_self_iff.mp (honly hcover y hy hgy)]
  -- if `pq` is an edge, then `p` and `q` are the only rim neighbours of `g`
  have hpq : ¬ G.Adj p q := fun hpq => by
    have honly := honly ((hTT p hpT q hqT).2 hpq).2.2
    refine h.toWheelPath.reverse.false_of_adj_pair hT.last_mem hT'.last_mem hpq hT.adj_last
      hT'.adj_last (fun v hv c hc hvc => ?_) ⟨z, hz.mem, hfz⟩
    rcases h.reverse.eq_or_eq v hv c hc hvc with rfl | rfl
    · exact Or.inl ⟨rfl, honly c hc hvc⟩
    · refine Or.inr ⟨rfl, ?_, ?_⟩ <;> rintro rfl
      exacts [h.not_adj_right hc hvc hT.adj_last, h.not_adj_right hc hvc hT'.adj_last]
  have hTT : ∀ x ∈ T, ∀ y ∈ T', x ≠ y ∧ ¬ G.Adj x y := fun x hx y hy => ⟨(hTT x hx y hy).1,
    fun hxy => by obtain ⟨rfl, rfl, -⟩ := (hTT x hx y hy).2 hxy; exact hpq hxy⟩
  have hzT := h.transition_of_arms hz hfz hT hT' hTT
  have hzT' := h.transition_of_arms hz.symm hfz hT' hT
    fun x hx y hy => ⟨(hTT y hy x hx).1.symm, fun hxy => (hTT y hy x hx).2 hxy.symm⟩
  exact ⟨hT.vertexComplete hz h.toWheelPath hT' hzT hzT'
    (h.colour_ne z hz.mem p hT.last_mem hfz hT.adj_last)
    (h.colour_ne z hz.mem q hT'.last_mem hfz hT'.adj_last) fun x hx y hy => (hTT x hx y hy).2,
    p, q, T, T', hT, hT', hzT, hzT'⟩

/-- Suppose `g` has two rim neighbours, and every rim neighbour of `g` is `Y`-complete. Then the rim
neighbours of a rim neighbour `z` of `f` are neighbours of `g`, since a rim neighbour `a` of `z` is
the only `Y`-complete vertex of the arm that starts at `a`. -/
private theorem adj_of_adj_of_vertexComplete [Finite V] (hz : z ∈ C) (ha : a ∈ C)
    (hza : G.Adj z a) (hfz : G.Adj f z) (hg : {v | v ∈ C ∧ G.Adj g v}.Nontrivial)
    (hgY : ∀ v ∈ C, G.Adj g v → VertexComplete G v Y) : G.Adj g a := by
  obtain ⟨b, hzab⟩ := h.isHoleList.exists_isRimNeighbours_of_adj hz ha hza
  obtain ⟨hzY, p, q, T, T', hT, -, hzT, -⟩ := h.exists_transitions hzab hfz hg
  have hgp := hT.adj_last
  exact (hT.vertexComplete_iff hzab h.toWheelPath hzT
    (h.colour_ne z hz p hT.last_mem hfz hgp) hzY p hT.isPathFrom.ends_mem.2).mp
    (hgY p hT.last_mem hgp) ▸ hgp

/-- The case of two rim neighbours at each end. All of them are `Y`-complete, so the neighbours of a
rim neighbour of one end are neighbours of the other end. Take a rim neighbour `u` of `g`, its rim
neighbours `a` and `b`, and the next vertices `a'` and `b'`. Then `aa'` and `bb'` are disjoint
transitions. -/
private theorem false_of_two_of_two [Finite V] (hf : {v | v ∈ C ∧ G.Adj f v}.Nontrivial)
    (hg : {v | v ∈ C ∧ G.Adj g v}.Nontrivial) : False := by
  have hC := h.isHoleList
  have hfY : ∀ z ∈ C, G.Adj f z → VertexComplete G z Y := fun z hz hfz =>
    have ⟨_, _, hzab⟩ := hC.exists_isRimNeighbours hz
    (h.exists_transitions hzab hfz hg).1
  have hgY : ∀ z ∈ C, G.Adj g z → VertexComplete G z Y := fun z hz hgz =>
    have ⟨_, _, hzab⟩ := hC.exists_isRimNeighbours hz
    (h.reverse.exists_transitions hzab hgz hf).1
  obtain ⟨u, hu, hgu⟩ := hg.nonempty
  obtain ⟨a, b, hu'⟩ := hC.exists_isRimNeighbours hu
  have hfa := h.reverse.adj_of_adj_of_vertexComplete hu hu'.left_mem hu'.adj_left hgu hf hfY
  have hfb := h.reverse.adj_of_adj_of_vertexComplete hu hu'.right_mem hu'.adj_right hgu hf hfY
  obtain ⟨a', ha⟩ := hC.exists_isRimNeighbours_of_adj hu'.left_mem hu hu'.adj_left.symm
  obtain ⟨b', hb⟩ := hC.exists_isRimNeighbours_of_adj hu'.right_mem hu hu'.adj_right.symm
  have hga := h.adj_of_adj_of_vertexComplete ha.mem ha.right_mem ha.adj_right hfa hg hgY
  have hgb := h.adj_of_adj_of_vertexComplete hb.mem hb.right_mem hb.adj_right hfb hg hgY
  have hpair : ∀ {a a' : V}, a ∈ C → a' ∈ C → G.Adj a a' → G.Adj f a → G.Adj g a' →
      Transition G C R f g [a, a'] a a' := by
    intro a a' ha ha' haa hfa hga
    refine Transition.of_adj (isPathFrom_pair haa) (by simp [ha, ha']) hfa hga
      fun x hx y hy hxy => ?_
    rcases List.mem_pair.mp hy with rfl | rfl
    · refine Or.inl ⟨(h.eq_or_eq x hx y ha hxy).resolve_right ?_, rfl⟩
      rintro rfl
      exact h.not_adj_right ha hfa hxy
    · refine Or.inr ⟨(h.eq_or_eq x hx y ha' hxy).resolve_left ?_, rfl⟩
      rintro rfl
      exact h.not_adj_right ha' hxy hga
  have hab' : a ≠ b' := fun he => h.not_adj_right ha.mem hfa (he ▸ hgb)
  have hba' : b ≠ a' := fun he => h.not_adj_right hb.mem hfb (he ▸ hga)
  have hab'' : a' ≠ b' := fun he => hC.no_four_cycle h.five_le_length hu ha.mem ha.right_mem
    hb.mem ha.ne hu'.ne hu'.adj_left ha.adj_right (he ▸ hb.adj_right.symm) hb.adj_left
  refine (hpair ha.mem ha.right_mem ha.adj_right hfa hga).false_of_disjoint h.toWheelPath
    (hpair hb.mem hb.right_mem hb.adj_right hfb hgb)
    (h.colour_ne a ha.mem a' ha.right_mem hfa hga)
    (h.colour_ne b hb.mem b' hb.right_mem hfb hgb)
    (by simp [hu'.ne, hab', hba'.symm, hab'']) (fun hadj => ?_) fun hadj => ?_
  · exact (ha.eq_or_eq b' hb.right_mem hadj).elim hb.ne.symm hab''.symm
  · exact (hb.eq_or_eq a' ha.right_mem hadj.symm).elim ha.ne.symm hab''

/-- The case of one rim neighbour `z` of `f` and at least two of `g`. The two arms at `z` give two
side paths. -/
private theorem false_of_one_of_two [Finite V] (hz : z ∈ C) (hfz : G.Adj f z)
    (hf : {v | v ∈ C ∧ G.Adj f v}.Subsingleton) (hg : {v | v ∈ C ∧ G.Adj g v}.Nontrivial)
    (hx : x ∈ C) (hgx : G.Adj g x) (hzx : ¬ G.Adj z x) : False := by
  obtain ⟨a, b, hzab⟩ := h.isHoleList.exists_isRimNeighbours hz
  obtain ⟨hzY, p, q, T, T', hT, hT', hzT, hzT'⟩ := h.exists_transitions hzab hfz hg
  have hne : ∀ {T : List V} {a p : V}, RimArm G C g z a p T → π z ≠ π p := fun hT =>
    h.colour_ne z hz _ hT.last_mem hfz hT.adj_last
  have hzR : ∀ x ∈ R, (G.Adj x z ↔ x = f) := fun x hx => ⟨fun hxz =>
    (h.eq_or_eq x hx z hz hxz).resolve_right fun he => h.not_adj_right hz hfz (he ▸ hxz),
    fun he => he ▸ hfz⟩
  have hE : CompleteEnd G C Y π R f g z :=
    { h.toWheelPath with
      mem := hz
      vertexComplete := hzY
      vertexComplete_of_adj := fun x hx hzx => by
        rcases hzab.eq_or_eq x hx hzx with rfl | rfl
        · exact (hT.vertexComplete_iff hzab h.toWheelPath hzT (hne hT) hzY x
            hT.isPathFrom.ends_mem.1).mpr rfl
        · exact (hT'.vertexComplete_iff hzab.symm h.toWheelPath hzT' (hne hT') hzY x
            hT'.isPathFrom.ends_mem.1).mpr rfl
      adj_iff := hzR
      ne_of_adj := fun x hx c hc hxc => by
        rcases h.eq_or_eq x hx c hc hxc with rfl | rfl
        exacts [Or.inl (hf ⟨hc, hxc⟩ ⟨hz, hfz⟩), Or.inr (h.colour_ne z hz c hc hfz hxc).symm]
      adj_of_adj := fun x hx hxg c hc hxc => by
        obtain rfl := (h.eq_or_eq x hx c hc hxc).resolve_right hxg
        exact Or.inl (hf ⟨hc, hxc⟩ ⟨hz, hfz⟩) }
  exact hE.false_of_sidePaths hzab (hT.sidePath hzab h.toWheelPath hzT (hne hT) hzY)
    (hT'.sidePath hzab.symm h.toWheelPath hzT' (hne hT') hzY)
    ⟨x, hx, hgx, fun he => h.not_adj_right hz hfz (he ▸ hgx), hzx⟩

/-- Every rim neighbour of `f` is adjacent to every rim neighbour of `g`. -/
theorem adj_of_adj [Finite V] (hx : x ∈ C) (hy : y ∈ C) (hfx : G.Adj f x) (hgy : G.Adj g y) :
    G.Adj x y := by
  by_contra hxy
  rcases {v | v ∈ C ∧ G.Adj f v}.subsingleton_or_nontrivial with hf | hf <;>
    rcases {v | v ∈ C ∧ G.Adj g v}.subsingleton_or_nontrivial with hg | hg
  · have hne := h.colour_ne x hx y hy hfx hgy
    obtain ⟨T, hT, hTC⟩ := h.isHoleList.exists_path_of_mem hx hy
    obtain ⟨T', hT', hcover, hmeet, -⟩ :=
      h.isHoleList.exists_complementary_path hT hTC (ne_of_apply_ne π hne) hxy
    have htr : ∀ {T : List V}, IsPathFrom G T x y → (∀ v ∈ T, v ∈ C) →
        Transition G C R f g T x y := fun hT hTC => h.transition hT hTC
      (fun v hv => ⟨fun hfv => hf ⟨hTC v hv, hfv⟩ ⟨hx, hfx⟩, fun he => he ▸ hfx⟩)
      fun v hv => ⟨fun hgv => hg ⟨hTC v hv, hgv⟩ ⟨hy, hgy⟩, fun he => he ▸ hgy⟩
    exact (htr hT hTC).false_of_same_ends h.toWheelPath
      (htr hT' fun v hv => (hcover v).mpr (Or.inr hv)) hne hxy (fun v => (hcover v).mp) hmeet
  · exact h.false_of_one_of_two hx hfx hf hg hy hgy hxy
  · exact h.reverse.false_of_one_of_two hy hgy hg hf hx hfx fun hyx => hxy hyx.symm
  · exact h.false_of_two_of_two hf hg

end SplitPath

end PaperLib.PerfectGraph
