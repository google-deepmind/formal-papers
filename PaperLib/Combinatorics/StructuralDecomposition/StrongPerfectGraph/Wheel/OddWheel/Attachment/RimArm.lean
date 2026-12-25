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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CrossedCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours

/-!
# The two arms of the rim at a vertex

Let `z` be a vertex of the rim of a wheel with rim neighbours `a` and `b`, and let `g` be a vertex
with a rim neighbour other than `z`. Walk along the rim away from `z`, first through `a` and then
through `b`, and stop at the first neighbour of `g`. This gives two paths of the rim, the two arms
at `z`. If `z` is a neighbour of the first vertex of a path that ends at `g`, then an arm extended
by `z` is a candidate for a transition. This file shows what follows when both arms give
transitions.

## Main definitions

* `RimArm`: an arm

## Main results

* `IsRimNeighbours.exists_arms`: the two arms
* `RimArm.vertexComplete`: if both arms give transitions, then `z` is `Y`-complete
* `RimArm.vertexComplete_iff`: the `Y`-complete vertices of an arm at a `Y`-complete vertex
* `WheelPath.false_of_adj_pair`: a path whose first vertex is adjacent to both ends of a rim edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {π : V → ℕ} {R T T' : List V}
  {f g z a b p q : V}

/-- The list `T` is a path of the rim `C` from `a` to `p` that avoids `z`, and `p` is the only
neighbour of `g` on it. -/
structure RimArm (G : SimpleGraph V) (C : List V) (g z a p : V) (T : List V) : Prop where
  /-- The list `T` is a path from `a` to `p`. -/
  isPathFrom : IsPathFrom G T a p
  /-- Every vertex of `T` is on the rim. -/
  subset : ∀ x ∈ T, x ∈ C
  /-- The vertex `z` is not on `T`. -/
  notMem : z ∉ T
  /-- The only neighbour of `g` on `T` is the last vertex. -/
  adj_iff : ∀ x ∈ T, (G.Adj g x ↔ x = p)

/-- Let `z` be a vertex of a hole with neighbours `a` and `b`, and let `g` have a neighbour other
than `z` on the hole. Then there are arms `T` from `a` to `p` and `T'` from `b` to `q`. Either
`p = q` is the only common vertex of the two arms, or the arms are disjoint and the only possible
edge between them is `pq`. In the first case, and if `pq` is an edge, the arms and `z` cover the
hole. -/
theorem IsRimNeighbours.exists_arms (hz : IsRimNeighbours G C z a b) (hC : IsHoleList G C)
    (hg : ∃ x ∈ C, x ≠ z ∧ G.Adj g x) :
    ∃ p q T T', RimArm G C g z a p T ∧ RimArm G C g z b q T' ∧
      ((p = q ∧ T.length + T'.length = C.length ∧ (∀ x ∈ T, x ∈ T' → x = p) ∧
          ∀ x ∈ C, x = z ∨ x ∈ T ∨ x ∈ T') ∨
        ∀ x ∈ T, ∀ y ∈ T', x ≠ y ∧ (G.Adj x y → x = p ∧ y = q ∧
          ∀ x ∈ C, x = z ∨ x ∈ T ∨ x ∈ T')) := by
  obtain ⟨L, hL, hlen, hLC, -⟩ := hz.exists_path_avoiding hC
  obtain ⟨x, hx, hxz, hgx⟩ := hg
  have harm : ∀ {T : List V} {a p : V}, IsPathFrom G T a p → (∀ x ∈ T, x ∈ L) → G.Adj g p →
      (∀ x ∈ T, G.Adj g x → x = p) → RimArm G C g z a p T := fun hT hTL hp h =>
    ⟨hT, fun x hx => ((hLC x).mp (hTL x hx)).1, fun hz => ((hLC z).mp (hTL z hz)).2 rfl,
      fun x hx => ⟨h x hx, fun he => he ▸ hp⟩⟩
  -- the first neighbour `p` of `g` on the path `L` from `a` to `b`
  obtain ⟨A, p, B, rfl, hp, hA⟩ := exists_split_first ⟨x, (hLC x).mpr ⟨hx, hxz⟩, hgx⟩
  obtain ⟨hAp, hpB⟩ := hL.of_append_cons
  have hT : RimArm G C g z a p (A ++ [p]) := harm hAp (by grind) hp (by grind)
  have hnd := hL.nodup
  by_cases hB : ∃ y ∈ B, G.Adj g y
  · -- the last neighbour `q` of `g` comes after `p`
    obtain ⟨M, q, D, rfl, hq, hD⟩ := exists_split_last hB
    have hqD : IsPathFrom G (q :: D) q b := (hpB.of_append_cons (L := p :: M)).2
    refine ⟨p, q, _, _, hT, harm hqD.reverse (by grind) hq (by grind), Or.inr
      fun x hx y hy => ?_⟩
    rw [List.mem_reverse] at hy
    have hpath : IsPathList G (A ++ [p] ++ M ++ q :: D) := by simpa using hL.isPathList
    refine ⟨by grind, fun hxy => ?_⟩
    obtain rfl : M = [] := by_contra fun hM => hpath.not_adj_of_append hM hx hy hxy
    obtain ⟨rfl, rfl⟩ := (IsPathList.adj_iff_of_append (by simpa using hpath) hAp hqD hx hy).mp hxy
    exact ⟨rfl, rfl, by grind⟩
  · push Not at hB
    refine ⟨p, p, _, _, hT, harm hpB.reverse (by grind) hp (by grind), Or.inl
      ⟨rfl, ?_, by grind, by grind⟩⟩
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse] at hlen ⊢
    omega

namespace RimArm

/-- The last vertex of an arm is a neighbour of `g`. -/
theorem adj_last (hT : RimArm G C g z a p T) : G.Adj g p :=
  (hT.adj_iff p hT.isPathFrom.ends_mem.2).mpr rfl

/-- The last vertex of an arm is on the rim. -/
theorem last_mem (hT : RimArm G C g z a p T) : p ∈ C :=
  hT.subset p hT.isPathFrom.ends_mem.2

variable (hT : RimArm G C g z a p T) (hz : IsRimNeighbours G C z a b)
include hT hz

/-- An arm that avoids the other rim neighbour of `z` can be extended by `z`. -/
theorem isPathFrom_cons (hb : b ∉ T) : IsPathFrom G (z :: T) z p :=
  hT.isPathFrom.cons hz.adj_left hT.notMem fun x hx hxa hzx =>
    (hz.eq_or_eq x (hT.subset x hx) hzx).elim hxa fun he => hb (he ▸ hx)

/-- Suppose the vertex `z` is adjacent to `f` and to no other vertex of `R`, and the arm from `a`
avoids `b` and has no neighbour on `R` other than `g`. Then the arm, extended by `z`, is a
transition. -/
theorem transition (hb : b ∉ T) (hfz : G.Adj f z) (hRz : ∀ x ∈ R, G.Adj x z → x = f)
    (hRT : ∀ x ∈ R, ∀ y ∈ T, G.Adj x y → x = g) :
    Transition G C R f g (z :: T) z p := by
  refine Transition.of_adj (hT.isPathFrom_cons hz hb)
    (List.forall_mem_cons.mpr ⟨hz.mem, hT.subset⟩) hfz hT.adj_last fun x hx y hy hxy => ?_
  rcases List.mem_cons.mp hy with rfl | hy
  · exact Or.inl ⟨hRz x hx hxy, rfl⟩
  · obtain rfl := hRT x hx y hy hxy
    exact Or.inr ⟨rfl, (hT.adj_iff y hy).mp hxy⟩

/-- The only neighbour of `z` on an arm that can be extended by `z` is the first vertex. -/
theorem adj_iff_eq (hzT : IsPathFrom G (z :: T) z p) {x : V} (hx : x ∈ T) : G.Adj z x ↔ x = a :=
  ⟨fun hzx => hzT.eq_of_adj_head (List.mem_cons_of_mem _ hx) hzx
    (List.mem_cons_of_mem _ hT.isPathFrom.ends_mem.1) hz.adj_left,
    fun he => he ▸ hz.adj_left⟩

/-- Let `z` be `Y`-complete, and suppose an arm at `z`, extended by `z`, is a transition with ends
of opposite wheel parity. Then its first vertex is the only `Y`-complete vertex of the arm. -/
theorem vertexComplete_iff [Finite V] (h : WheelPath G C Y π R f g)
    (hzT : Transition G C R f g (z :: T) z p) (hzp : π z ≠ π p) (hzY : VertexComplete G z Y) :
    ∀ x ∈ T, (VertexComplete G x Y ↔ x = a) := by
  obtain ⟨e, he, hze, hiff⟩ := hzT.exists_adj_of_vertexComplete h hzp List.mem_cons_self hzY
  obtain rfl := (hT.adj_iff_eq hz hzT.isPathFrom (List.mem_of_ne_of_mem hze.ne' he)).mp hze
  exact fun x hx => (hiff x (List.mem_cons_of_mem _ hx)).trans
    (or_iff_right (ne_of_mem_of_not_mem hx hT.notMem))

/-- Suppose both arms at `z`, extended by `z`, are transitions whose ends have opposite wheel
parity, and there are no edges between the arms. Then `z` is `Y`-complete. Otherwise the two arms
and the path `z-R` form a crossed cycle with no `Y`-complete vertex on `R` or at `z`. -/
theorem vertexComplete [Finite V] (h : WheelPath G C Y π R f g) (hT' : RimArm G C g z b q T')
    (hzT : Transition G C R f g (z :: T) z p) (hzT' : Transition G C R f g (z :: T') z q)
    (hzp : π z ≠ π p) (hzq : π z ≠ π q) (hTT : ∀ x ∈ T, ∀ y ∈ T', ¬ G.Adj x y) :
    VertexComplete G z Y := by
  by_contra hzY
  have hzR : z ∉ R := fun hzR => h.notMem z hzR hz.mem
  have hzg : z ≠ g := (ne_of_mem_of_not_mem h.isPathFrom.ends_mem.2 hzR).symm
  have hP : IsPathFrom G (z :: R) z g := h.isPathFrom.cons_of_seesOnly ⟨hzR,
    fun x hx => by
      simp [G.adj_comm z, hzT.adj_iff x hx z List.mem_cons_self, ne_of_apply_ne π hzp]⟩
  -- each arm is a side of the crossed cycle
  have hside : ∀ {T : List V} {a b p : V}, RimArm G C g z a p T → IsRimNeighbours G C z a b →
      Transition G C R f g (z :: T) z p → π z ≠ π p →
      2 ≤ T.length ∧ JoinedAtEnds G (z :: R) z g T a p ∧
        ∃ c d, {w | w ∈ T ∧ VertexComplete G w Y} = {c, d} ∧ G.Adj c d := by
    intro T a b p hT hz hzT hzp
    refine ⟨hT.isPathFrom.two_le_length_of_ends_ne fun hap => hzY ?_, fun x hx y hy => ?_, ?_⟩
    · exact ((h.ne_iff_edgeComplete hz.mem hz.left_mem hz.adj_left).mp (hap ▸ hzp)).2.1
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp [hT.adj_iff_eq hz hzT.isPathFrom hy, hzg]
      · have hyz : y ≠ z := ne_of_mem_of_not_mem hy hT.notMem
        have hxz : x ≠ z := ne_of_mem_of_not_mem hx hzR
        simp [hzT.adj_iff x hx y (List.mem_cons_of_mem _ hy), hyz, hxz]
    · obtain ⟨c, d, hcd, hadj⟩ := hzT.exists_edge h hzp
      refine ⟨c, d, hcd ▸ Set.ext fun w => and_congr_left fun hwY => ?_, hadj⟩
      exact ⟨List.mem_cons_of_mem _, List.mem_of_ne_of_mem fun he => hzY (he ▸ hwY)⟩
  obtain ⟨h2, hadj, c, d, hcd, hadj₁⟩ := hside hT hz hzT hzp
  obtain ⟨h2', hadj', c', d', hcd', hadj₂⟩ := hside hT' hz.symm hzT' hzq
  obtain ⟨w, hw, hwY⟩ := crossing_path_hits_yComplete h.inF6 ⟨hP, hT.isPathFrom, hT'.isPathFrom,
    hzg, h2, h2', hadj, hadj', hTT⟩ h.isWheel.anticonnected hcd hadj₁ hcd' hadj₂
  rcases List.mem_cons.mp hw with rfl | hw
  exacts [hzY hwY, h.not_vertexComplete w hw hwY]

end RimArm

/-- Let `za` be a rim edge whose ends are both neighbours of `f`. Suppose all other edges between
`R` and the rim join `g` to rim vertices other than `z` and `a`. Then `g` has no rim neighbour.
Otherwise take the two arms at `z`. If they are disjoint, then they give two disjoint transitions
with adjacent first vertices. If they meet, then their lengths have the same parity, so the rim has
odd length. -/
theorem WheelPath.false_of_adj_pair (h : WheelPath G C Y π R f g) (hz : z ∈ C) (ha : a ∈ C)
    (hza : G.Adj z a) (hfz : G.Adj f z) (hfa : G.Adj f a)
    (hR : ∀ x ∈ R, ∀ c ∈ C, G.Adj x c → (x = f ∧ (c = z ∨ c = a)) ∨ (x = g ∧ c ≠ z ∧ c ≠ a))
    (hg : ∃ x ∈ C, G.Adj g x) : False := by
  obtain ⟨b, hzab⟩ := h.isHoleList.exists_isRimNeighbours_of_adj hz ha hza
  have hgR := h.isPathFrom.ends_mem.2
  have hgne : ∀ x ∈ C, G.Adj g x → x ≠ z ∧ x ≠ a := fun x hx hgx =>
    ((hR g hgR x hx hgx).resolve_left fun he => h.ne he.1.symm).2
  obtain ⟨x, hx, hgx⟩ := hg
  obtain ⟨p, q, T, T', hT, hT', hTT⟩ :=
    hzab.exists_arms h.isHoleList ⟨x, hx, (hgne x hx hgx).1, hgx⟩
  have haT := hT.isPathFrom.ends_mem.1
  have hp := hgne p hT.last_mem hT.adj_last
  have hq := hgne q hT'.last_mem hT'.adj_last
  have haT' : a ∉ T' := fun haT' => hTT.elim (fun ⟨_, _, hTT, _⟩ => hp.2 (hTT a haT haT').symm)
    fun hTT => (hTT a haT a haT').1 rfl
  have ht : Transition G C R f g T a p :=
    .of_adj hT.isPathFrom hT.subset hfa hT.adj_last fun x hx y hy hxy => by
      rcases hR x hx y (hT.subset y hy) hxy with ⟨rfl, he⟩ | ⟨rfl, -⟩
      exacts [Or.inl ⟨rfl, he.resolve_left (ne_of_mem_of_not_mem hy hT.notMem)⟩,
        Or.inr ⟨rfl, (hT.adj_iff y hy).mp hxy⟩]
  have ht' : Transition G C R f g (z :: T') z q := hT'.transition hzab.symm haT' hfz
    (fun x hx hxz => by simpa using hR x hx z hz hxz)
    fun x hx y hy hxy => by
      have hyz : y ≠ z := ne_of_mem_of_not_mem hy hT'.notMem
      have hya : y ≠ a := ne_of_mem_of_not_mem hy haT'
      simpa [hyz, hya] using hR x hx y (hT'.subset y hy) hxy
  rcases hTT with ⟨rfl, hlen, -⟩ | hTT
  · have h1 := ht.even_length_add h hp.2.symm
    have h2 := ht'.even_length_add h hp.1.symm
    have h3 := h.inF6.isBerge.even_of_isHoleList h.isHoleList
    rw [List.length_cons, Nat.even_iff] at h2
    rw [Nat.even_iff] at h1 h3
    omega
  · refine ht.false_of_adj h ht' hp.2.symm hq.1.symm (fun x hx hx' => ?_) hza.symm
    rcases List.mem_cons.mp hx' with rfl | hx'
    exacts [hT.notMem hx, (hTT x hx x hx').1 rfl]

/-! ### Example -/

section Example

/-- The graph of the example below: the hole `0, 1, 2, 3` together with the vertex `4`, which is
adjacent to `2`. -/
private def armWitness : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b => (a.val < 4 ∧ b.val = (a.val + 1) % 4) ∨ (a = 4 ∧ b = 2)

private instance : DecidableRel armWitness.Adj := fun a b => by
  unfold armWitness; infer_instance

/-- Walk along the hole away from `0`, first through `1`, up to the first neighbour `2` of `4`. This
gives the arm `1-2`. -/
example : RimArm armWitness [0, 1, 2, 3] 4 0 1 2 [1, 2] where
  isPathFrom := isPathFrom_pair (by decide)
  subset := by decide
  notMem := by decide
  adj_iff := by decide

end Example

end PaperLib.PerfectGraph
