/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Data.List.Infix
import Mathlib.Tactic.TypeStar

/-!
# Small explicit subdivisions

To show that one small graph is a subdivision of another one, it is enough to list the
branch-vertices and the tracks. This file states the remaining conditions in a form that `decide`
can check for graphs on a type `Fin n`.

## Main results

* `isSubdivisionWith_of_lists`: the conditions on the lists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The graph `H` is a subdivision of `J` with branch-vertices `ι` and tracks `T` if the lists `T`
satisfy the conditions below. For small graphs on a type `Fin n`, all of them can be checked by
`decide`. -/
theorem isSubdivisionWith_of_lists {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W} (inj : Function.Injective ι)
    (track : ∀ u v, J.Adj u v → (T u v).Nodup ∧ (T u v).IsChain H.Adj ∧
      (T u v).head? = some (ι u) ∧ (T u v).getLast? = some (ι v) ∧ 2 ≤ (T u v).length ∧
      T v u = (T u v).reverse)
    (new : ∀ u v, J.Adj u v → ∀ w ∈ interior (T u v), ∀ x, ι x ≠ w)
    (disj : ∀ u v, J.Adj u v → ∀ u' v', J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ interior (T u v), w ∉ T u' v')
    (cover : ∀ w, (∃ u, w = ι u) ∨ ∃ u v, J.Adj u v ∧ w ∈ interior (T u v))
    (edges : ∀ x y, H.Adj x y → ∃ u v, J.Adj u v ∧ [x, y] <:+: T u v) :
    IsSubdivisionWith J H ι T := by
  have htrack : ∀ u v, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v) := fun u v huv => by
    obtain ⟨hnd, hch, hh, hl, h2, -⟩ := track u v huv
    exact ⟨isTrackList_iff_isChain.mpr ⟨by rintro h; simp [h] at h2, hnd, hch⟩, hh, hl⟩
  have hrev : ∀ u v, J.Adj u v → T v u = (T u v).reverse := fun u v huv => by
    obtain ⟨-, -, -, -, -, h⟩ := track u v huv
    exact h
  refine ⟨⟨inj, htrack, fun u v huv => ?_, hrev, fun u v u' v' huv => disj u v huv u' v',
    fun u v huv w hw ⟨x, hx⟩ => new u v huv w hw x hx⟩, cover, ?_⟩
  · obtain ⟨-, -, -, -, hlen, -⟩ := track u v huv
    simp only [pathLength]
    omega
  · ext e
    induction e with | mk x y
    simp only [SimpleGraph.mem_edgeSet, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨u, v, huv, l, l', h⟩ := edges x y h
      exact ⟨u, v, huv, l.length, by simp [← h], by simp [← h]⟩
    · rintro ⟨u, v, huv, h⟩
      exact (htrack u v huv).isTrackList.trackEdges_subset_edgeSet h

/-! ### Example -/

/-- The path with the edges `01` and `12`. -/
private def pathWitness : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun x y => x.val + 1 = y.val

private instance : DecidableRel pathWitness.Adj := fun x y => by
  unfold pathWitness; infer_instance

/-- The path `0, 1, 2` subdivides a single edge: the ends of the edge go to `0` and `2`, and the
edge becomes the whole path. -/
private theorem isSubdivisionWith_pathWitness : IsSubdivisionWith (⊤ : SimpleGraph (Fin 2))
    pathWitness ![0, 2] fun u _ => if u = 0 then [0, 1, 2] else [2, 1, 0] := by
  apply isSubdivisionWith_of_lists <;> decide

/-- The path `0, 1, 2` is a subdivision of a single edge. -/
example : IsSubdivision (⊤ : SimpleGraph (Fin 2)) pathWitness :=
  ⟨_, _, isSubdivisionWith_pathWitness⟩

/-- The path `0, 1, 2` is a subdivision of a single edge inside the triangle. -/
example : SubdivWitness (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) ![0, 2]
    fun u _ => if u = 0 then [0, 1, 2] else [2, 1, 0] :=
  { isSubdivisionWith_pathWitness.toSubdivWitness with
    track := fun u v h => (isSubdivisionWith_pathWitness.track u v h).mono le_top }

end PaperLib.PerfectGraph
