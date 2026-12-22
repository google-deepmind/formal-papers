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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.StripReplacement
import Mathlib.Tactic.TypeStar

/-!
# Offspring of an antistrip

Let `T = (X, Z, Y)` be an antistrip, so that every antirung runs from `X` to `Y`. For a set `W`, the
offspring of `T` belonging to `W` is the part of `T` covered by the antirungs whose end in `X` lies
in `W`. This file defines its vertex set and the offspring itself. It also defines the path strip
`({r}, interior of R, {s})` of a path `R` from `r` to `s`. Then it proves basic facts. An antirung
of an offspring is an antirung of `T`. Being parallel or co-parallel is kept when the three sets of
an antistrip shrink, so each offspring keeps the relation of `T` to every strip. The path strip is a
strip, and its vertex set is the vertex set of `R`.

## Main definitions

* `offspringVertices`: the vertices covered by antirungs starting in `W`
* `offspring`: the offspring of an antistrip
* `pathStrip`: the strip of a path

## Main results

* `parallel_or_coParallel_offspring`: offspring keep parallel relations
* `pathStrip_isStrip`: the path strip is a strip

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The union of the vertex sets of all antirungs of `T` whose first vertex lies in `W`. The first
vertex of an antirung is its end in the first set of `T`. -/
@[expose] def offspringVertices (G : SimpleGraph V) (T : Set V × Set V × Set V) (W : Set V) :
    Set V :=
  {v : V | ∃ Q : List V, IsSRung Gᶜ T Q ∧ v ∈ Q ∧ ∃ x, Q.head? = some x ∧ x ∈ W}

/-- The offspring of `T` belonging to `W`: the three sets of `T`, each cut down to
`offspringVertices G T W`. -/
@[expose] def offspring (G : SimpleGraph V) (T : Set V × Set V × Set V) (W : Set V) :
    Set V × Set V × Set V :=
  (offspringVertices G T W ∩ T.1, offspringVertices G T W ∩ T.2.1, offspringVertices G T W ∩ T.2.2)

/-- The path strip of `R`: the triple whose end sets are `{r}` and `{s}` and whose middle set is the
interior of `R`. -/
@[expose] def pathStrip (R : List V) (r s : V) : Set V × Set V × Set V :=
  ({r}, {v : V | v ∈ interior R}, {s})

/-! ### Where a vertex of an antirung can sit -/

/-- A vertex of a `T`-antirung lies in `V(T)`. -/
theorem mem_stripVertices_of_mem_srung {T : Set V × Set V × Set V} {Q : List V}
    (hQ : IsSRung Gᶜ T Q) {v : V} (hv : v ∈ Q) : v ∈ stripVertices T :=
  mem_stripVertices_of_isSRung hQ hv

/-- The offspring vertices of `T` lie in the vertex set of `T`. -/
theorem offspringVertices_subset (T : Set V × Set V × Set V) (W : Set V) :
    offspringVertices G T W ⊆ stripVertices T := by
  rintro v ⟨Q, hQ, hv, -⟩
  exact mem_stripVertices_of_mem_srung hQ hv

/-- The vertex set of `offspring G T W` is `offspringVertices G T W`. -/
theorem stripVertices_offspring (T : Set V × Set V × Set V) (W : Set V) :
    stripVertices (offspring G T W) = offspringVertices G T W := by
  obtain ⟨X, Z, Y⟩ := T
  refine Set.ext (fun v => ⟨?_, ?_⟩)
  · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  · intro hv
    rcases offspringVertices_subset (G := G) (X, Z, Y) W hv with (h | h) | h
    · exact Or.inl (Or.inl ⟨hv, h⟩)
    · exact Or.inl (Or.inr ⟨hv, h⟩)
    · exact Or.inr ⟨hv, h⟩

/-- If a vertex of an antirung of the antistrip `T` lies in the first set of `T`, then it is the
first vertex of the antirung. -/
theorem antirung_head?_eq_of_mem_left {T : Set V × Set V × Set V} (hT : IsAntistrip G T) {Q :
    List V}
    (hQ : IsSRung Gᶜ T Q) {v : V} (hv : v ∈ Q) (hvX : v ∈ T.1) : Q.head? = some v := by
  obtain ⟨X, Z, Y⟩ := T
  obtain ⟨x, y, hpath, hxX, hyY, -, -, hint⟩ := hQ
  by_cases hvx : v = x
  · exact hvx ▸ hpath.2.1
  by_cases hvy : v = y
  · exact absurd (hvy ▸ hyY) (Set.disjoint_left.mp hT.1 hvX)
  · exact absurd (hint v ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hv, hvx, hvy⟩))
      (Set.disjoint_left.mp hT.2.1 hvX)

/-- If a vertex of an antirung of the antistrip `T` lies in the last set of `T`, then it is the last
vertex of the antirung. -/
theorem antirung_getLast?_eq_of_mem_right {T : Set V × Set V × Set V} (hT : IsAntistrip G T) {Q :
    List V}
    (hQ : IsSRung Gᶜ T Q) {v : V} (hv : v ∈ Q) (hvY : v ∈ T.2.2) : Q.getLast? = some v := by
  obtain ⟨X, Z, Y⟩ := T
  obtain ⟨hdXY, -, hdYZ, -⟩ := hT
  obtain ⟨x, y, hpath, hxX, hyY, -, -, hint⟩ := hQ
  by_cases hvy : v = y
  · exact hvy ▸ hpath.2.2
  by_cases hvx : v = x
  · exact absurd hvY (Set.disjoint_left.mp hdXY (hvx ▸ hxX))
  · exact absurd (hint v ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hv, hvx, hvy⟩))
      (Set.disjoint_left.mp hdYZ hvY)

/-- An offspring vertex in the first set of `T` lies in `W`, since it is the first vertex of the
antirung that puts it in the offspring. -/
theorem mem_of_mem_offspringVertices_left {T : Set V × Set V × Set V} (hT : IsAntistrip G T) {W :
    Set V}
    {v : V} (hv : v ∈ offspringVertices G T W) (hvX : v ∈ T.1) : v ∈ W := by
  obtain ⟨Q, hQ, hvQ, x, hx, hxW⟩ := hv
  have h : some v = some x := (antirung_head?_eq_of_mem_left hT hQ hvQ hvX).symm.trans hx
  exact (Option.some.inj h) ▸ hxW

/-! ### Antirungs of an offspring -/

/-- Every vertex of an antirung of an offspring of `T` lies in the offspring's vertex set. -/
private theorem mem_offVerts_of_mem_srung_offspring {T : Set V × Set V × Set V} {W : Set V}
    {Q : List V} (hQ : IsSRung Gᶜ (offspring G T W) Q) {v : V} (hv : v ∈ Q) :
    v ∈ offspringVertices G T W := by
  obtain ⟨a, b, hpath, ha, hb, -, -, hint⟩ := hQ
  by_cases hva : v = a
  · exact hva ▸ ha.1
  by_cases hvb : v = b
  · exact hvb ▸ hb.1
  · exact (hint v ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hv, hva, hvb⟩)).1

/-- An antirung of an offspring of `T` is an antirung of `T`. -/
theorem isSRung_of_isSRung_offspring {T : Set V × Set V × Set V} {W : Set V} {Q : List V}
    (hQ : IsSRung Gᶜ (offspring G T W) Q) : IsSRung Gᶜ T Q := by
  have hmem := fun {v : V} (hv : v ∈ Q) => mem_offVerts_of_mem_srung_offspring hQ hv
  obtain ⟨X, Z, Y⟩ := T
  obtain ⟨a, b, hpath, ha, hb, htail, hlast, hint⟩ := hQ
  refine ⟨a, b, hpath, ha.2, hb.2, ?_, ?_, fun v hv => (hint v hv).2⟩
  · exact fun v hv hvX => htail v hv ⟨hmem (List.mem_of_mem_tail hv), hvX⟩
  · exact fun v hv hvY => hlast v hv ⟨hmem (List.mem_of_mem_dropLast hv), hvY⟩

/-! ### Parallelism is inherited by a sub-antistrip -/

/-- If `S` is parallel to `T`, then `S` is parallel to every triple whose three sets lie in the
three sets of `T`. -/
theorem parallelStripAntistrip_mono {S T T' : Set V × Set V × Set V}
    (hpar : ParallelStripAntistrip G S T)
    (h1 : T'.1 ⊆ T.1) (h2 : T'.2.1 ⊆ T.2.1) (h3 : T'.2.2 ⊆ T.2.2) :
    ParallelStripAntistrip G S T' := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨X, Z, Y⟩ := T
  obtain ⟨X', Z', Y'⟩ := T'
  exact ⟨⟨fun a ha w hw => hpar.1.1 ha (hw.imp (fun h => h1 h) (fun h => h2 h)),
      fun b hb w hw => hpar.1.2 hb (hw.imp (fun h => h3 h) (fun h => h2 h))⟩,
    fun x hx w hw => hpar.2.1 (h1 hx) hw,
    fun y hy w hw => hpar.2.2 (h3 hy) hw⟩

/-- If `S` is co-parallel to `T`, then `S` is co-parallel to every triple whose three sets lie in
the three sets of `T`. -/
theorem coParallel_mono {S T T' : Set V × Set V × Set V}
    (hpar : CoParallel G S T)
    (h1 : T'.1 ⊆ T.1) (h2 : T'.2.1 ⊆ T.2.1) (h3 : T'.2.2 ⊆ T.2.2) :
    CoParallel G S T' := by
  obtain ⟨X, Z, Y⟩ := T
  obtain ⟨X', Z', Y'⟩ := T'
  exact parallelStripAntistrip_mono hpar h3 h2 h1

/-- Each offspring of `T` sits inside `T` componentwise. -/
private theorem offspring_le (T : Set V × Set V × Set V) (W : Set V) :
    (offspring G T W).1 ⊆ T.1 ∧ (offspring G T W).2.1 ⊆ T.2.1 ∧
      (offspring G T W).2.2 ⊆ T.2.2 :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

/-- If `S` is parallel or co-parallel to `T`, then `S` is parallel or co-parallel to every offspring
of `T`. -/
theorem parallel_or_coParallel_offspring {S T : Set V × Set V × Set V} (W : Set V)
    (h : ParallelStripAntistrip G S T ∨ CoParallel G S T) :
    ParallelStripAntistrip G S (offspring G T W) ∨ CoParallel G S (offspring G T W) := by
  obtain ⟨h1, h2, h3⟩ := offspring_le (G := G) T W
  exact h.imp (fun h => parallelStripAntistrip_mono h h1 h2 h3) (fun h =>
      coParallel_mono h h1 h2 h3)

/-! ### The new strip -/

/-- `R` is a rung of the new strip `S₀`. -/
private theorem newStrip_srung {R : List V} {r s : V} (hR : IsPathFrom G R r s) :
    IsSRung G (pathStrip R r s) R :=
  ⟨r, s, hR, rfl, rfl,
    fun _v hv hvr => ne_of_mem_tail_of_isPathFrom hR hv hvr,
    fun _v hv hvs => ne_of_mem_dropLast_of_isPathFrom hR hv hvs,
    fun _ hv => hv⟩

/-- If `R` is a path from `r` to `s ≠ r`, then its path strip is a strip, and `R` is a rung through
each of its vertices. -/
theorem pathStrip_isStrip {R : List V} {r s : V} (hR : IsPathFrom G R r s) (hrs : r ≠ s) :
    IsStrip G (pathStrip R r s) := by
  have hint : ∀ {x : V}, x ∈ interior R ↔ x ∈ R ∧ x ≠ r ∧ x ≠ s :=
    fun {x} => mem_interior_iff_of_pathFrom hR
  refine ⟨?_, ?_, ?_, ⟨r, rfl⟩, ⟨s, rfl⟩, ?_⟩
  · exact Set.disjoint_singleton.mpr hrs
  · exact Set.disjoint_left.mpr (by rintro v rfl hv; exact (hint.mp hv).2.1 rfl)
  · exact Set.disjoint_left.mpr (by rintro v rfl hv; exact (hint.mp hv).2.2 rfl)
  · intro v hv
    refine ⟨R, newStrip_srung hR, ?_⟩
    rcases hv with (hv | hv) | hv
    · exact hv ▸ List.mem_of_mem_head? hR.2.1
    · exact hv ▸ List.mem_of_mem_getLast? hR.2.2
    · exact interior_subset hv

/-- The vertex set of the path strip of `R` is the vertex set of `R`. -/
theorem stripVertices_pathStrip {R : List V} {r s : V} (hR : IsPathFrom G R r s) :
    stripVertices (pathStrip R r s) = {v : V | v ∈ R} := by
  have hint : ∀ {x : V}, x ∈ interior R ↔ x ∈ R ∧ x ≠ r ∧ x ≠ s :=
    fun {x} => mem_interior_iff_of_pathFrom hR
  refine Set.ext (fun v => ⟨?_, ?_⟩)
  · rintro ((hv | hv) | hv)
    · exact hv ▸ List.mem_of_mem_head? hR.2.1
    · exact hv ▸ List.mem_of_mem_getLast? hR.2.2
    · exact interior_subset hv
  · intro hv
    by_cases hvr : v = r
    · exact Or.inl (Or.inl hvr)
    by_cases hvs : v = s
    · exact Or.inl (Or.inr hvs)
    · exact Or.inr (hint.mpr ⟨hv, hvr, hvs⟩)

end PaperLib.PerfectGraph
