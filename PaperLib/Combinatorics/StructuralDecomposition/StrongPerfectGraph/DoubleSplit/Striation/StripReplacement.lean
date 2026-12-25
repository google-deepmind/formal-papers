/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.PathCopies
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# Replacing a strip of a striation

Let `(S, T)` be a striation of a Berge graph, and let `F` be a set off it with no neighbours in
strips other than `Sᵢ`. This file shows how to add `F` to the strip `Sᵢ`. Let `U` be a strip on the
union of `Sᵢ` and `F`. Suppose that, on the antistrips, every vertex of an end set of `U` has the
same neighbours as some vertex of the matching end set of `Sᵢ`, and that the new vertices of the
middle set have none. Then `U` is parallel or co-parallel to each antistrip whenever `Sᵢ` is, and
replacing `Sᵢ` by `U` gives a striation. The rungs of `U` are odd, since `U` is parallel or
co-parallel to two antistrips that are complete to each other. This applies when `F` is the vertex
set of a path that copies a vertex of each end set of `Sᵢ`. Then `U` is the union of `Sᵢ` and the
path strip.

## Main results

* `odd_rung_of_two_complete_antistrips`: rungs are odd
* `hasStriationOn_union_of_larger_strip`: replacing a strip or its reverse by a larger one
* `hasStriationOn_union_of_copied_ends`: adding a path that copies both ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V}

/-- Let `G` be Berge, let `U` be a strip, and let `T₁` and `T₂` be antistrips disjoint from `U` and
complete to each other. If `U` is parallel or co-parallel to both, then every rung of `U` has odd
length. -/
theorem odd_rung_of_two_complete_antistrips (hG : IsBerge G) {U T₁ T₂ : StripTriple V}
    (hU : IsStrip G U) (hT₁ : IsAntistrip G T₁) (hT₂ : IsAntistrip G T₂)
    (hcomp : G.IsCompleteBetween T₁.vertices T₂.vertices)
    (hp₁ : ParallelStripAntistrip G U T₁ ∨ CoParallel G U T₁)
    (hp₂ : ParallelStripAntistrip G U T₂ ∨ CoParallel G U T₂) {p : List V} (hp : IsSRung G U p) :
    Odd (pathLength p) := by
  obtain ⟨a, b, hab, -⟩ := hp.exists_ends
  obtain ⟨q₁, hq₁⟩ := hT₁.exists_isSRung
  obtain ⟨q₂, hq₂⟩ := hT₂.exists_isSRung
  obtain ⟨x, hx, hxa⟩ := exists_private_neighbour_on_antirung hp₁ hp (Or.inl hab) hq₁
  obtain ⟨y, hy, hyb⟩ := exists_private_neighbour_on_antirung hp₂ hp (Or.inr hab) hq₂
  have hx' := hq₁.mem_vertices hx
  have hy' := hq₂.mem_vertices hy
  exact odd_pathLength_of_two_attachments hG hab
    (hab.one_le_pathLength_of_ends_ne (hU.ends_ne_of_isSRung hp hab)) (hcomp hx' hy') hxa hyb

/-! ### Replacing a strip by a larger one -/

/-- Let `S` be parallel to `T`, and let `M` contain the vertices of `T`. Suppose every vertex of an
end set of `U` has the same neighbours in `M` as some vertex of the matching end set of `S`, and
every vertex of the middle set of `U` lies in the middle set of `S` or has no neighbour in `M`. Then
`U` is parallel to `T`. -/
private theorem parallel_of_copied_ends {S U T : StripTriple V} {M : Set V}
    (h : ParallelStripAntistrip G S T) (hTM : T.vertices ⊆ M)
    (ha : ∀ v ∈ U.left, ∃ a ∈ S.left, ∀ w ∈ M, G.Adj v w ↔ G.Adj a w)
    (hb : ∀ v ∈ U.right, ∃ b ∈ S.right, ∀ w ∈ M, G.Adj v w ↔ G.Adj b w)
    (hc : ∀ v ∈ U.middle, v ∈ S.middle ∨ VertexAnticomplete G v M) :
    ParallelStripAntistrip G U T where
  complete_left v hv w hw :=
    have ⟨_, haA, h'⟩ := ha v hv
    (h' w (hTM (hw.imp_left Or.inl))).mpr (h.complete_left haA hw)
  complete_right v hv w hw :=
    have ⟨_, hbB, h'⟩ := hb v hv
    (h' w (hTM (hw.imp_left Or.inr))).mpr (h.complete_right hbB hw)
  anticomplete_left x hx v hv hadj := by
    have hxM := hTM (T.left_subset hx)
    rcases hv with hv | hv
    · obtain ⟨b, hbB, h'⟩ := hb v hv
      exact h.anticomplete_left hx (Or.inl hbB) ((h' x hxM).mp hadj.symm).symm
    · exact (hc v hv).elim (fun hv => h.anticomplete_left hx (Or.inr hv) hadj)
        fun hv => hv x hxM hadj.symm
  anticomplete_right y hy v hv hadj := by
    have hyM := hTM (T.right_subset hy)
    rcases hv with hv | hv
    · obtain ⟨a, haA, h'⟩ := ha v hv
      exact h.anticomplete_right hy (Or.inl haA) ((h' y hyM).mp hadj.symm).symm
    · exact (hc v hv).elim (fun hv => h.anticomplete_right hy (Or.inr hv) hadj)
        fun hv => hv y hyM hadj.symm

variable {m n : ℕ} {S : Fin m → StripTriple V} {T : Fin n → StripTriple V} {F : Set V} {i : Fin m}
  {U : StripTriple V}

/-- Let a symmetric relation hold between any two different strips, and between `U` and every strip
other than `Sᵢ`. Then it holds between any two different strips after `Sᵢ` is replaced by `U`. -/
private theorem pairwise_update (R : StripTriple V → StripTriple V → Prop)
    (hR : ∀ X Y, R X Y → R Y X) (hS : ∀ {k l}, k ≠ l → R (S k) (S l))
    (hU : ∀ k, k ≠ i → R U (S k)) {k l : Fin m} (hkl : k ≠ l) :
    R (Function.update S i U k) (Function.update S i U l) := by
  by_cases hki : k = i
  · have hli : l ≠ i := fun h => hkl (hki.trans h.symm)
    rw [hki, Function.update_self, Function.update_of_ne hli]
    exact hU l hli
  · by_cases hli : l = i
    · rw [hli, Function.update_self, Function.update_of_ne hki]
      exact hR _ _ (hU k hki)
    · rw [Function.update_of_ne hki, Function.update_of_ne hli]
      exact hS hkl

/-- If `U` has the vertices of `Sᵢ` and `F`, then after `Sᵢ` is replaced by `U` the striation has
the old vertices and `F`. -/
private theorem striationVertices_update (hUF : U.vertices = (S i).vertices ∪ F) :
    striationVertices (Function.update S i U) T = striationVertices S T ∪ F := by
  have hS : (⋃ k, (Function.update S i U k).vertices) = (⋃ k, (S k).vertices) ∪ F := by
    ext v
    rw [Set.mem_iUnion, Function.exists_update_iff S fun _ U' => v ∈ U'.vertices, hUF]
    constructor
    · rintro ((hv | hv) | ⟨k, -, hv⟩)
      · exact Or.inl (Set.mem_iUnion_of_mem i hv)
      · exact Or.inr hv
      · exact Or.inl (Set.mem_iUnion_of_mem k hv)
    · rintro (hv | hv)
      · obtain ⟨k, hv⟩ := Set.mem_iUnion.mp hv
        by_cases hki : k = i
        · exact Or.inl (Or.inl (by rwa [← hki]))
        · exact Or.inr ⟨k, hki, hv⟩
      · exact Or.inl (Or.inr hv)
  rw [striationVertices, hS, Set.union_right_comm, ← striationVertices]

/-- Let `G` be Berge with a striation `(S, T)`, and let `F` lie off it with no neighbours in strips
other than `Sᵢ`. Let `U` be a strip on the union of `Sᵢ` and `F` that is parallel to every antistrip
that `Sᵢ` is parallel to, and co-parallel to every antistrip that `Sᵢ` is co-parallel to. Then `G`
has a striation on the vertex set of `(S, T)` together with `F`. -/
private theorem hasStriationOn_update_strip (hG : IsBerge G) (hL : IsStriation G S T)
    (hF : F ⊆ (striationVertices S T)ᶜ)
    (hanti : ∀ k, k ≠ i → G.IsAntiCompleteBetween F (S k).vertices)
    (hU : IsStrip G U) (hUF : U.vertices = (S i).vertices ∪ F)
    (hp : ∀ j, ParallelStripAntistrip G (S i) (T j) → ParallelStripAntistrip G U (T j))
    (hc : ∀ j, CoParallel G (S i) (T j) → CoParallel G U (T j)) :
    HasStriationOn G (striationVertices S T ∪ F) := by
  obtain ⟨j₁, j₂, hj⟩ := hL.nontrivial_antistrips
  have hdS : ∀ k, k ≠ i → Disjoint U.vertices (S k).vertices := by
    intro k hki
    rw [hUF]
    exact Set.disjoint_union_left.mpr ⟨hL.disjoint_strips hki.symm, Set.disjoint_left.mpr
      fun _ hv hk => hF hv (strip_subset_striationVertices S T k hk)⟩
  have hdT : ∀ j, Disjoint U.vertices (T j).vertices := by
    intro j
    rw [hUF]
    exact Set.disjoint_union_left.mpr ⟨hL.disjoint_strip_antistrip i j, Set.disjoint_left.mpr
      fun _ hv hj => hF hv (antistrip_subset_striationVertices S T j hj)⟩
  have haS : ∀ k, k ≠ i → G.IsAntiCompleteBetween U.vertices (S k).vertices := by
    intro k hki v hv w hw
    rcases hUF.subset hv with hv | hv
    · exact hL.anticomplete_strips hki.symm hv hw
    · exact hanti k hki hv hw
  have hpc : ∀ j, ParallelStripAntistrip G U (T j) ∨ CoParallel G U (T j) := fun j =>
    (hL.parallel_or_coParallel i j).imp (hp j) (hc j)
  -- the new strips keep the relations of the old ones to the antistrips
  have hup : ∀ j k,
      (ParallelStripAntistrip G (S k) (T j) →
        ParallelStripAntistrip G (Function.update S i U k) (T j)) ∧
      (CoParallel G (S k) (T j) → CoParallel G (Function.update S i U k) (T j)) := fun j =>
    (Function.forall_update_iff (a := i) (b := U) S fun k U' =>
      (ParallelStripAntistrip G (S k) (T j) → ParallelStripAntistrip G U' (T j)) ∧
      (CoParallel G (S k) (T j) → CoParallel G U' (T j))).mpr
      ⟨⟨hp j, hc j⟩, fun _ _ => ⟨id, id⟩⟩
  have htw : ∀ {k l j j'}, IsTwist G (S k) (S l) (T j) (T j') →
      IsTwist G (Function.update S i U k) (Function.update S i U l) (T j) (T j') :=
    fun {k l j j'} h => h.imp (hup j k).1 (hup j' k).1 (hup j l).1 (hup j' l).1
      (hup j k).2 (hup j' k).2 (hup j l).2 (hup j' l).2
  have h : IsStriation G (Function.update S i U) T :=
    { nontrivial_strips := hL.nontrivial_strips
      nontrivial_antistrips := hL.nontrivial_antistrips
      isStrip := (Function.forall_update_iff S fun _ U' => IsStrip G U').mpr
        ⟨hU, fun k _ => hL.isStrip k⟩
      isAntistrip := hL.isAntistrip
      disjoint_strips := pairwise_update (fun X Y => Disjoint X.vertices Y.vertices)
        (fun _ _ h => h.symm) hL.disjoint_strips hdS
      disjoint_strip_antistrip := (Function.forall_update_iff S fun _ U' =>
        ∀ j, Disjoint U'.vertices (T j).vertices).mpr
          ⟨hdT, fun k _ => hL.disjoint_strip_antistrip k⟩
      odd_of_isSRung := (Function.forall_update_iff S fun _ U' =>
        ∀ {p}, IsSRung G U' p → Odd (pathLength p)).mpr
          ⟨odd_rung_of_two_complete_antistrips hG hU (hL.isAntistrip j₁) (hL.isAntistrip j₂)
            (hL.complete_antistrips hj) (hpc j₁) (hpc j₂),
            fun k _ => hL.odd_of_isSRung k⟩
      odd_of_isSRung_compl := hL.odd_of_isSRung_compl
      anticomplete_strips :=
        pairwise_update (fun X Y => G.IsAntiCompleteBetween X.vertices Y.vertices)
          (fun _ _ h => h.symm) hL.anticomplete_strips haS
      complete_antistrips := hL.complete_antistrips
      parallel_or_coParallel := fun k j =>
        (hL.parallel_or_coParallel k j).imp (hup j k).1 (hup j k).2
      exists_isTwist_of_strips := fun hkl =>
        have ⟨j, j', hjj', ht⟩ := hL.exists_isTwist_of_strips hkl
        ⟨j, j', hjj', htw ht⟩
      exists_isTwist_of_antistrips := fun hjj' =>
        have ⟨k, l, hkl, ht⟩ := hL.exists_isTwist_of_antistrips hjj'
        ⟨k, l, hkl, htw ht⟩ }
  exact striationVertices_update hUF ▸ h.hasStriationOn

/-- Let `G` be Berge with a striation `(S, T)`, and let `F` lie off it with no neighbours in strips
other than `Sᵢ`. Let `S₀` be `Sᵢ` or its reverse, and let `U` be a strip on the union of `S₀` and
`F`. Suppose that, on the antistrips, every vertex of an end set of `U` has the same neighbours as
some vertex of the matching end set of `S₀`, and every vertex of the middle set of `U` lies in the
middle set of `S₀` or has no neighbour. Then `G` has a striation on the vertex set of `(S, T)`
together with `F`. -/
theorem hasStriationOn_union_of_larger_strip (hG : IsBerge G) (hL : IsStriation G S T)
    (hF : F ⊆ (striationVertices S T)ᶜ)
    (hanti : ∀ k, k ≠ i → G.IsAntiCompleteBetween F (S k).vertices)
    {S₀ : StripTriple V} (hS₀ : S₀ = S i ∨ S₀ = (S i).reverse) (hU : IsStrip G U)
    (hUF : U.vertices = S₀.vertices ∪ F)
    (ha : ∀ v ∈ U.left, ∃ a ∈ S₀.left, ∀ w ∈ ⋃ j, (T j).vertices, G.Adj v w ↔ G.Adj a w)
    (hb : ∀ v ∈ U.right, ∃ b ∈ S₀.right, ∀ w ∈ ⋃ j, (T j).vertices, G.Adj v w ↔ G.Adj b w)
    (hc : ∀ v ∈ U.middle, v ∈ S₀.middle ∨ VertexAnticomplete G v (⋃ j, (T j).vertices)) :
    HasStriationOn G (striationVertices S T ∪ F) := by
  have hT : ∀ j, (T j).vertices ⊆ ⋃ j, (T j).vertices :=
    Set.subset_iUnion fun j => (T j).vertices
  have hpar : ∀ j, ParallelStripAntistrip G S₀ (T j) → ParallelStripAntistrip G U (T j) :=
    fun j h => parallel_of_copied_ends h (hT j) ha hb hc
  have hcop : ∀ j, CoParallel G S₀ (T j) → CoParallel G U (T j) := fun j h =>
    parallel_of_copied_ends h ((T j).vertices_reverse.subset.trans (hT j)) ha hb hc
  rcases hS₀ with rfl | rfl
  · exact hasStriationOn_update_strip hG hL hF hanti hU hUF hpar hcop
  · refine hasStriationOn_update_strip hG hL hF hanti hU.reverse
      (by simpa using hUF) (fun j h => ?_) fun j h => ?_
    · exact parallel_reverse_left.mpr (hcop j (coParallel_reverse_left.mpr h))
    · exact coParallel_reverse_left.mpr (hpar j (parallel_reverse_left.mpr h))

/-! ### Adding a path to a strip -/

/-- The union of two triples, taken set by set. -/
private def unionStrip (S S' : StripTriple V) : StripTriple V :=
  ⟨S.left ∪ S'.left, S.middle ∪ S'.middle, S.right ∪ S'.right⟩

/-- The vertex set of the union of two triples is the union of their vertex sets. -/
private theorem vertices_unionStrip (S S' : StripTriple V) :
    (unionStrip S S').vertices = S.vertices ∪ S'.vertices := by
  simp only [unionStrip, StripTriple.vertices]
  ac_rfl

/-- The union of two strips with disjoint vertex sets is a strip. -/
private theorem isStrip_unionStrip {S S' : StripTriple V} (hS : IsStrip G S) (hS' : IsStrip G S')
    (hd : Disjoint S.vertices S'.vertices) : IsStrip G (unionStrip S S') where
  disjoint_left_right := Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr
      ⟨hS.disjoint_left_right, hd.mono S.left_subset S'.right_subset⟩,
    Set.disjoint_union_right.mpr
      ⟨hd.symm.mono S'.left_subset S.right_subset, hS'.disjoint_left_right⟩⟩
  disjoint_left_middle := Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr
      ⟨hS.disjoint_left_middle, hd.mono S.left_subset S'.middle_subset⟩,
    Set.disjoint_union_right.mpr
      ⟨hd.symm.mono S'.left_subset S.middle_subset, hS'.disjoint_left_middle⟩⟩
  disjoint_right_middle := Set.disjoint_union_left.mpr
    ⟨Set.disjoint_union_right.mpr
      ⟨hS.disjoint_right_middle, hd.mono S.right_subset S'.middle_subset⟩,
    Set.disjoint_union_right.mpr
      ⟨hd.symm.mono S'.right_subset S.middle_subset, hS'.disjoint_right_middle⟩⟩
  left_nonempty := hS.left_nonempty.mono Set.subset_union_left
  right_nonempty := hS.right_nonempty.mono Set.subset_union_left
  exists_isSRung_mem hv := by
    have hd := Set.disjoint_left.mp hd
    rw [vertices_unionStrip] at hv
    rcases hv with hv | hv
    · obtain ⟨p, hp, hvp⟩ := hS.exists_isSRung_mem hv
      exact ⟨p, hp.of_subset Set.subset_union_left Set.subset_union_left Set.subset_union_left
        (fun v hv h => h.resolve_right fun h => hd hv (S'.left_subset h))
        (fun v hv h => h.resolve_right fun h => hd hv (S'.right_subset h)), hvp⟩
    · obtain ⟨p, hp, hvp⟩ := hS'.exists_isSRung_mem hv
      exact ⟨p, hp.of_subset Set.subset_union_right Set.subset_union_right Set.subset_union_right
        (fun v hv h => h.resolve_left fun h => hd (S.left_subset h) hv)
        (fun v hv h => h.resolve_left fun h => hd (S.right_subset h) hv), hvp⟩

/-- Let `G` be Berge with a striation `(S, T)`, and let `F` lie off it with no neighbours in strips
other than `Sᵢ`. Let `a` lie in the first end set of `Sᵢ`, and let `b` lie in its last end set. If a
path with vertex set `F` copies `a` and `b` on the antistrips, then `G` has a striation on the
vertex set of `(S, T)` together with `F`. -/
theorem hasStriationOn_union_of_copied_ends (hG : IsBerge G) (hL : IsStriation G S T)
    (hF : F ⊆ (striationVertices S T)ᶜ)
    (hanti : ∀ k, k ≠ i → G.IsAntiCompleteBetween F (S k).vertices)
    {R : List V} {r s a b : V} (ha : a ∈ (S i).left) (hb : b ∈ (S i).right)
    (hR : IsPathCopyingEnds G F a b (⋃ j, (T j).vertices) R r s) :
    HasStriationOn G (striationVertices S T ∪ F) := by
  have hrs : r ≠ s := hR.isPathFrom.ends_ne (by obtain ⟨k, hk⟩ := hR.odd; omega)
  have hRF : (pathStrip R r s).vertices = F :=
    hR.isPathFrom.vertices_pathStrip.trans hR.vertices_eq
  refine hasStriationOn_union_of_larger_strip hG hL hF hanti (Or.inl rfl)
    (isStrip_unionStrip (hL.isStrip i) (hR.isPathFrom.isStrip_pathStrip hrs) ?_)
    ((vertices_unionStrip _ _).trans (congrArg _ hRF)) ?_ ?_ ?_
  · exact hRF ▸ Set.disjoint_right.mpr fun v hv hvS =>
      hF hv (strip_subset_striationVertices S T i hvS)
  · rintro v (hv | rfl)
    exacts [⟨v, hv, fun _ _ => Iff.rfl⟩, ⟨a, ha, hR.adj_iff_first⟩]
  · rintro v (hv | rfl)
    exacts [⟨v, hv, fun _ _ => Iff.rfl⟩, ⟨b, hb, hR.adj_iff_last⟩]
  · refine fun v hv => hv.imp_right fun hv => ?_
    obtain ⟨-, hvr, hvs⟩ := hR.isPathFrom.mem_interior_iff.mp hv
    exact hR.not_adj v (hRF.subset (Or.inr hv)) hvr hvs

end PaperLib.PerfectGraph
