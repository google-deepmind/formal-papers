/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.Planarization

import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# Faces of a planarization

Let `d` be a segment between two transverse crossings. Suppose that on one side of `d` the
two edges through its endpoints lead to the same original vertex. What can the face on the
other side look like?

* `triangle_diverges` rules out a triangle whose third corner is an original vertex or a
  transverse crossing.
* `quad_converges` allows us to ask the same question at the opposite side of a quadrilateral.

These lemmas only require transversality at the crossings in question. In particular we can
apply them successively along a strip of quadrilaterals.

We also prove `mul_orbitCount_le_sum`, which allows us to bound a sum over the darts by
bounding the sum over the boundary of each face separately.

## References

* Compare the wedge-neighbour argument in E. Ackerman, *On topological graphs with at
  most four crossings per edge*, Comput. Geom. 85 (2019), 101574,
  [arXiv:1509.01932v2](https://arxiv.org/abs/1509.01932v2), Observation 2.3.
  Here the common endpoint condition allows independent edges to meet more than once.
-/

public section

open Equiv Function TauCeti

namespace PaperLib.SimpleGraph.Planarization

variable {V D : Type*} (P : Planarization V D)

-- `F` and `B` move forwards and backwards along the boundary of a face.
local notation "F" => P.face
local notation "B" => P.face.symm
local notation "R" => P.rev
local notation "S" => P.strand
local notation "O" => P.Original

/-- A crossing is *transverse* if the two edges alternate in the cyclic order. -/
abbrev Transverse (d : D) : Prop := ¬ O d ∧ S d = P.rot (P.rot d)

/-- A segment is *inner* if neither endpoint is an original vertex. -/
abbrev Inner (d : D) : Prop := ¬ O d ∧ ¬ O (F d)

/-- A segment joining two transverse crossings. -/
abbrev TransverseSide (d : D) : Prop := P.Transverse d ∧ P.Transverse (R d)

/-- The two edges flanking `d` on its face have a common endpoint on this side of `d`.
They need not reach this endpoint in a single step. -/
abbrev Converge (d : D) : Prop := P.tail (B d) = P.tail (R (F d))

/-- Being based at an original vertex is invariant under rotation. -/
theorem original_turn (d : D) : O (P.rot d) ↔ O d := by
  refine ⟨fun h ↦ ?_, P.original_rot d⟩
  by_contra hn
  have ht := P.original_rot _ (P.original_rot _ (P.original_rot _ h))
  rw [P.rot_four d hn] at ht
  exact hn ht

/-- The next dart starts at an original vertex iff the present dart ends at one. -/
theorem original_face (d : D) : O (F d) ↔ O (R d) :=
  P.original_turn (R d)

/-- The predecessor of `d` along its face is obtained by rotating backwards and reversing. -/
theorem rev_back (d : D) : P.rot (R (B d)) = d := P.face.apply_symm_apply d

/-- If a crossing is transverse for one dart, it is transverse for the next dart as well. -/
theorem transverse_turn {d : D} (h : P.Transverse d) : P.Transverse (P.rot d) := by
  have hn := mt (P.original_turn d).mp h.left
  refine ⟨hn, ?_⟩
  rcases P.strand_rot _ hn with he | he | he
  · exact (P.rot_ne d h.left (P.strand.injective (he.trans h.right.symm))).elim
  · exact he
  · rw [P.rot_four d h.left] at he
    have hs := P.strand_strand (P.rot d)
    rw [he, h.right] at hs
    exact (P.rot_ne d h.left (P.rot.injective hs)).elim

private lemma face_rev (d : D) : F (R d) = P.rot d := by
  rw [face, Perm.mul_apply, P.rev_rev]

/-- At a transverse crossing, two successive turns backwards give the preceding dart
on the same strand. We reverse the intermediate dart to change faces. -/
theorem turn_twice {d : D} (h : P.Transverse d) : B (R (B d)) = R (S d) := by
  rw [P.face.symm_apply_eq, P.face_rev, h.right]
  apply P.rot.injective
  rw [P.rev_back, P.rot_four d h.left]

/-- At a transverse crossing, two successive turns forwards give the next dart on
the same strand. We reverse the intermediate dart to change faces. -/
theorem forward_twice {d : D} (h : P.Transverse (R d)) : F (R (F d)) = S (R d) :=
  (P.face_rev (F d)).trans h.right.symm

/-- The dart preceding `S d` on its face is the reverse of the one following `R d`
on its face, provided the crossing at `d` is transverse. -/
theorem prev_strand {d : D} (h : P.Transverse d) : B (S d) = R (F (R d)) := by
  apply P.face.injective
  rw [P.face.apply_symm_apply, P.forward_twice (d := R d) (by rwa [P.rev_rev]), P.rev_rev]

/-- The sides of a triangle converge at the apex if it is an original vertex. -/
theorem converge_of_apex {d : D} (hc : F (F d) = B d) (ho : O (F (F d))) :
    P.Converge d := by
  rw [Converge, ← hc]
  exact P.tail_rot _ ((P.original_face _).mp ho)

/-- The two darts paired at a cut both start at a cut. -/
theorem not_original_strand (d : D) (h : ¬ O d) : ¬ O (S d) :=
  fun hc ↦ h (P.strand.injective hc)

/-- Going backwards through a transverse crossing strictly decreases the depth. -/
theorem depth_step {d : D} (h : P.Transverse d) : P.depth (R (S d)) < P.depth d :=
  P.depth_lt d h.left (fun he ↦ h.left (h.right.trans he))

/-- At a transverse crossing, the next dart in the rotation and the reverse of
the preceding dart on the face lie on the same strand. -/
theorem strand_turn {d : D} (h : P.Transverse d) : S (P.rot d) = R (B d) := by
  apply P.rot.injective
  rw [(P.transverse_turn h).right, P.rot_four d h.left, P.rev_back]

/-- At transverse crossings we can read off convergence on the other side of `d`
from the two darts flanking `d`. -/
private lemma converge_reverse {d : D} (hi : P.TransverseSide d) :
    P.Converge (R d) ↔ P.tail (F d) = P.tail (R (B d)) := by
  obtain ⟨hl, hr⟩ := hi
  have ht := P.tail_strand _ (P.not_original_strand _ (P.transverse_turn hr).left)
  rw [P.strand_strand, P.strand_turn hr, P.rev_rev] at ht
  rw [Converge, ← ht, P.face_rev, ← P.strand_turn hl, P.tail_strand _ (P.transverse_turn hl).left]
  rfl

/-- At an original vertex or a transverse crossing, two distinct consecutive darts
lead to distinct original vertices. -/
theorem distinct_ends {d : D} (hl : P.rot d ≠ d) (ha : ¬ O d → P.Transverse d) :
    P.tail (R d) ≠ P.tail (R (P.rot d)) := by
  by_cases ho : O d
  · intro h
    exact hl (P.simple _ _ ho (P.original_rot d ho) (P.tail_rot d ho).symm h).symm
  · have hn := P.transverse_turn (ha ho)
    have hs := P.transverse_turn hn
    rw [← P.tail_strand d ho, ← P.tail_strand _ hn.left, (ha ho).right, hn.right]
    exact P.tail_ne_rot _ hs.left

/-- The two edges through the apex of a triangle cannot converge on the other side
of its base. Here the base joins transverse crossings and the apex is either an original
vertex or a transverse crossing. -/
theorem triangle_diverges {d : D} (hi : P.TransverseSide d) (ht : F (F (F d)) = d)
    (ha : ¬ O (R (F d)) → P.Transverse (R (F d))) : ¬ P.Converge (R d) := by
  have hb : B d = F (F d) := P.face.symm_apply_eq.mpr ht.symm
  have hrev := hi.right
  -- If the walk doubled back at the apex, following the strand backwards would
  -- take us back to the same dart in one step.
  have hl : P.rot (R (F d)) ≠ R (F d) := by
    intro he
    have he' : F (F d) = R (F d) := he
    have hs := P.rank_lt _ hrev.left
    rw [he', P.forward_twice hrev] at ht
    rw [ht] at hs
    exact lt_irrefl _ hs
  rw [P.converge_reverse hi, hb]
  have h := P.distinct_ends hl ha
  rw [P.rev_rev] at h
  exact h

/-- Convergence across one side of a quadrilateral implies convergence at the
opposite side, since the same two edges flank both sides. -/
theorem quad_converges {d : D} (hi : P.TransverseSide d) (hq : F (F (F (F d))) = d)
    (hc : P.Converge (R d)) : P.Converge (F (F d)) := by
  have hb : B d = F (F (F d)) := P.face.symm_apply_eq.mpr hq.symm
  rw [P.converge_reverse hi, hb] at hc
  rwa [Converge, P.face.symm_apply_apply]

/-!
### Summing over the boundary of a face

We use darts to index the corners. Thus if the boundary walk visits a vertex twice, it
contributes two terms to the sum.
-/

variable [Fintype D] {M : Type*} [AddCommMonoid M]
variable {P} {d e : D}

open Classical in
/-- The darts in the cycle of `P.face` containing `d`. -/
noncomputable abbrev boundary (P : Planarization V D) (d : D) : Finset D :=
  Finset.univ.filter (P.face.SameCycle d)

/-- The sum of `f` over the boundary of the face containing `d`. -/
noncomputable abbrev total (P : Planarization V D) (f : D → M) (d : D) : M :=
  ∑ x ∈ boundary P d, f x

/-- `e` belongs to the boundary through `d` iff the two darts are in the same face cycle. -/
theorem mem_boundary : e ∈ boundary P d ↔ P.face.SameCycle d e := by
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A dart belongs to its own face boundary. -/
theorem boundary_self (P : Planarization V D) (d : D) : d ∈ boundary P d :=
  mem_boundary.mpr (Perm.SameCycle.refl _ _)

/-- Any dart on the boundary determines the same boundary. -/
private lemma boundary_eq (he : e ∈ boundary P d) : boundary P e = boundary P d := by
  have hc := mem_boundary.mp he
  ext x
  rw [mem_boundary, mem_boundary]
  exact ⟨hc.trans, hc.symm.trans⟩

/-- The sum over a face is independent of the choice of initial dart. -/
theorem total_same (f : D → M) (he : e ∈ boundary P d) : total P f e = total P f d :=
  congrArg (fun s : Finset D ↦ ∑ x ∈ s, f x) (boundary_eq he)

/-- The sum over a face can be computed by iterating `P.face` for one period. -/
theorem total_range (f : D → M) (d : D) :
    total P f d = ∑ i ∈ Finset.range (minimalPeriod F d), f ((F ^ i) d) := by
  classical
  exact (P.face.sum_range_minimalPeriod f d).symm

/-- The length of a face is the minimal period of any of its darts under `P.face`. -/
theorem card_boundary (d : D) : (boundary P d).card = minimalPeriod F d := by
  have he : (boundary P d : Set D) = {x | P.face.SameCycle d x} :=
    Set.ext fun _ ↦ mem_boundary
  rw [← Set.ncard_coe_finset, he, Perm.ncard_setOf_sameCycle]

/-- The boundary is closed under the face permutation. -/
theorem mem_next (he : e ∈ boundary P d) : F e ∈ boundary P d :=
  mem_boundary.mpr (mem_boundary.mp he).apply_right

/-- The boundary is closed under the inverse face permutation. -/
theorem mem_prev (he : e ∈ boundary P d) : B e ∈ boundary P d := by
  rw [mem_boundary, Perm.sameCycle_symm_apply_right]
  exact mem_boundary.mp he

/-- Replacing each dart by its successor leaves the sum over the boundary unchanged. -/
theorem total_shift (f : D → M) (d : D) : total P (fun x ↦ f (F x)) d = total P f d := by
  refine Finset.sum_equiv P.face (fun _ ↦ ?_) (fun _ _ ↦ rfl)
  rw [mem_boundary, mem_boundary, Perm.sameCycle_apply_right]

/-- Replacing each dart by its predecessor leaves the sum over the boundary unchanged. -/
theorem total_shift_prev (f : D → M) (d : D) :
    total P (fun x ↦ f (B x)) d = total P f d := by
  rw [← total_shift (P := P) (fun x ↦ f (B x)) d]
  simp only [Equiv.symm_apply_apply]

/-- If the sum of `f` on each face is at least `k`, then the sum over all darts is at
least `k` times the number of faces. -/
theorem mul_orbitCount_le_sum (P : Planarization V D) {A : Type*}
    [NonAssocSemiring A] [Preorder A] [AddLeftMono A] {f : D → A} {k : A}
    (h : ∀ d, k ≤ P.total f d) : k * (orbitCount P.face : A) ≤ ∑ d, f d := by
  let := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid P.face))
  rw [← P.face.sum_quotient_sameCycle_sum_range f, orbitCount_def, Nat.card_eq_fintype_card,
    ← nsmul_eq_mul', ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [← total_range]
  exact h q.out

end PaperLib.SimpleGraph.Planarization
