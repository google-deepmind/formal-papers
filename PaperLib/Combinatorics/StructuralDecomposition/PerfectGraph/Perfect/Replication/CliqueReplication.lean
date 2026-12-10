/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.Replication.Defs
import Mathlib.Tactic.TypeStar

/-!
# Replacing vertices by cliques keeps perfection

Take a perfect graph `K` and sets `A 0, …, A (k-1)` of its vertices. Make a new graph with a copy
`(i, w)` of `w` for each `i` with `w ∈ A i`. Two copies are adjacent if they are copies of the same
vertex or of adjacent vertices. This file shows that the new graph is perfect. It follows from
Lovász's replication lemma applied one vertex at a time.

## Main results

* `isPerfect_replicate_cliques`: the new graph is perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972) 253–267,
  doi:10.1016/0012-365X(72)90006-4
-/

public section

namespace PaperLib.PerfectGraph

private abbrev Occ {W : Type*} (k : ℕ) (A : Fin k → Set W) :=
  {p : Fin k × W // p.2 ∈ A p.1}

private def occGraph {W : Type*} (K : SimpleGraph W) (k : ℕ)
    (A : Fin k → Set W) : SimpleGraph (Occ k A) :=
  { Adj := fun x y ↦ x ≠ y ∧
      (x.1.2 = y.1.2 ∨ K.Adj x.1.2 y.1.2)
    symm := by
      refine ⟨?_⟩
      intro x y h
      exact ⟨h.1.symm, h.2.elim (fun hxy ↦ Or.inl hxy.symm)
        (fun hxy ↦ Or.inr hxy.symm)⟩
    loopless := by
      refine ⟨?_⟩
      intro x h
      exact h.1 rfl }

/-- When the projection `Occ k A → W` is injective, `occGraph K k A` is isomorphic to an induced
subgraph of `K`. -/
private theorem occGraph_iso_induce_of_inj {W : Type*} {K : SimpleGraph W} {k : ℕ}
    {A : Fin k → Set W} (hinj : Function.Injective (fun p : Occ k A ↦ p.1.2)) :
    Nonempty (occGraph K k A ≃g K.induce (Set.range (fun p : Occ k A ↦ p.1.2))) := by
  let π : Occ k A → W := fun p ↦ p.1.2
  let f : Occ k A → {w : W // w ∈ Set.range π} := fun x ↦ ⟨π x, x, rfl⟩
  have hfinj : Function.Injective f := fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have hfsurj : Function.Surjective f := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  refine ⟨{ Equiv.ofBijective f ⟨hfinj, hfsurj⟩ with map_rel_iff' := ?_ }⟩
  intro x y
  constructor
  · intro hadj
    refine ⟨fun hxy => K.irrefl (hxy ▸ hadj), Or.inr hadj⟩
  · rintro ⟨hxy, hs | hadj⟩
    · exact False.elim (hxy (hinj hs))
    · exact hadj

/-- Removing a duplicate copy `x` and replicating its twin `y'` recovers `occGraph K k A`. -/
private theorem occGraph_iso_replicate {W : Type*} {K : SimpleGraph W} {k : ℕ}
    {A : Fin k → Set W} {x y : Occ k A} (hπ : x.1.2 = y.1.2) (hxy : x ≠ y) :
    let A' : Fin k → Set W := fun i ↦ {w | w ∈ A i ∧ (i, w) ≠ x.1}
    let y' : Occ k A' := ⟨y.1, y.2, fun h ↦ hxy (Subtype.ext h.symm)⟩
    Nonempty (replicateVertex (occGraph K k A') y' ≃g occGraph K k A) := by
  classical
  intro A' y'
  let old : Occ k A' → Occ k A := fun z ↦ ⟨z.1, z.2.1⟩
  have hold_inj : Function.Injective old := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : Occ k A => z.1) h)
  have hx_not_old : x ∉ Set.range old := by
    rintro ⟨z, hz⟩
    exact z.2.2 (congrArg (fun q : Occ k A => q.1) hz)
  let f : Occ k A' ⊕ Unit → Occ k A
    | Sum.inl a => old a
    | Sum.inr _ => x
  have hfinj : Function.Injective f := by
    rintro (a | ⟨⟩) (b | ⟨⟩) hab
    · exact congrArg Sum.inl (hold_inj hab)
    · exact False.elim (hx_not_old ⟨a, hab⟩)
    · exact False.elim (hx_not_old ⟨b, hab.symm⟩)
    · rfl
  have hfsurj : Function.Surjective f := by
    intro z
    by_cases hzx : z = x
    · exact ⟨Sum.inr (), hzx.symm⟩
    · exact ⟨Sum.inl ⟨z.1, z.2, fun h ↦ hzx (Subtype.ext h)⟩, rfl⟩
  have holdadj (a b : Occ k A') :
      (occGraph K k A).Adj (old a) (old b) ↔ (occGraph K k A').Adj a b :=
    ⟨fun ⟨hab, h⟩ ↦ ⟨fun eab ↦ hab (congrArg old eab), h⟩,
      fun ⟨hab, h⟩ ↦ ⟨fun eab ↦ hab (hold_inj eab), h⟩⟩
  have hpy : y'.1.2 = x.1.2 := hπ.symm
  have hcross (a : Occ k A') :
      (occGraph K k A).Adj (old a) x ↔
        (replicateVertex (occGraph K k A') y').Adj (Sum.inl a) (Sum.inr ()) := by
    simp only [occGraph, replicateVertex]
    have haold : old a ≠ x := fun h ↦ hx_not_old ⟨a, h⟩
    constructor
    · rintro ⟨-, hs | hadj⟩
      · by_cases hay : a = y'
        · exact Or.inl hay
        · exact Or.inr ⟨hay, Or.inl (hs.trans hpy.symm)⟩
      · by_cases hay : a = y'
        · exact Or.inl hay
        · exact Or.inr ⟨hay, Or.inr (hpy.symm ▸ hadj)⟩
    · intro h
      refine ⟨haold, ?_⟩
      rcases h with rfl | h
      · exact Or.inl hpy
      · rcases h.2 with hs | hadj
        · exact Or.inl (hs.trans hpy)
        · exact Or.inr (hpy ▸ hadj)
  refine ⟨{ Equiv.ofBijective f ⟨hfinj, hfsurj⟩ with map_rel_iff' := ?_ }⟩
  rintro (a | ⟨⟩) (b | ⟨⟩)
  · exact holdadj a b
  · exact hcross a
  · exact ((occGraph K k A).adj_comm _ _).trans (hcross b)
  · simp [f, occGraph, replicateVertex]

private theorem occurrencePerfect
    {W : Type*} [Finite W]
    (K : SimpleGraph W) (k : ℕ)
    (A : Fin k → Set W) (hK : K.IsPerfect) :
    (occGraph K k A).IsPerfect := by
  have := Fintype.ofFinite W
  classical
  by_cases hinj : Function.Injective (fun p : Occ k A ↦ p.1.2)
  · obtain ⟨e⟩ := occGraph_iso_induce_of_inj (K := K) hinj
    exact (SimpleGraph.Iso.isPerfect_iff e.symm).mp (hK.induce _)
  · obtain ⟨x, y, hπ, hxy⟩ := Function.not_injective_iff.mp hinj
    let A' : Fin k → Set W := fun i ↦ {w | w ∈ A i ∧ (i, w) ≠ x.1}
    let old : Occ k A' → Occ k A := fun z ↦ ⟨z.1, z.2.1⟩
    have hold_inj : Function.Injective old := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : Occ k A => z.1) h)
    have hx_not_old : x ∉ Set.range old := by
      rintro ⟨z, hz⟩
      exact z.2.2 (congrArg (fun q : Occ k A => q.1) hz)
    have hsmall : Nat.card (Occ k A') < Nat.card (Occ k A) := by
      simpa only [Nat.card_eq_fintype_card] using
        Fintype.card_lt_of_injective_of_notMem old hold_inj hx_not_old
    let y' : Occ k A' := ⟨y.1, y.2, fun h ↦ hxy (Subtype.ext h.symm)⟩
    have hperf' : (occGraph K k A').IsPerfect := occurrencePerfect K k A' hK
    have hrepl : (replicateVertex (occGraph K k A') y').IsPerfect :=
      isPerfect_replicateVertex hperf' y'
    obtain ⟨e⟩ := occGraph_iso_replicate (K := K) hπ hxy
    exact (SimpleGraph.Iso.isPerfect_iff e).mp hrepl
termination_by Nat.card (Occ k A)
decreasing_by exact hsmall

/-- Let `K` be perfect and let `A i` be sets of vertices for `i < k`. The graph on the pairs `(i,
w)` with `w ∈ A i`, where distinct pairs are adjacent when their second entries are equal or
adjacent in `K`, is perfect. -/
theorem isPerfect_replicate_cliques
    {W : Type*} [Finite W]
    (K : SimpleGraph W) (k : ℕ)
    (A : Fin k → Set W) (hK : K.IsPerfect) :
    let Ω := {p : Fin k × W // p.2 ∈ A p.1}
    let π : Ω → W := fun p ↦ p.1.2
    let KΩ : SimpleGraph Ω :=
      { Adj := fun x y ↦ x ≠ y ∧ (π x = π y ∨ K.Adj (π x) (π y))
        symm := by
          refine ⟨?_⟩
          intro x y h
          exact ⟨h.1.symm, h.2.elim (fun hxy ↦ Or.inl hxy.symm)
            (fun hxy ↦ Or.inr hxy.symm)⟩
        loopless := by
          refine ⟨?_⟩
          intro x h
          exact h.1 rfl }
    KΩ.IsPerfect := by
  classical
  simpa [Occ, occGraph] using occurrencePerfect K k A hK

end PaperLib.PerfectGraph
