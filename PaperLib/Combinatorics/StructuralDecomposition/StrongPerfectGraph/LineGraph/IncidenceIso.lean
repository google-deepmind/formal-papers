/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# An isomorphism onto a line graph from an incidence relation

Let `H` be a graph, and let `K` be a set of vertices of a graph `G`. To identify the line graph of
`H` with the graph induced on `K`, it is enough to say which vertices `w` of `H` are incident with
each `x` in `K`. Each `x` must be incident with exactly the two ends of an edge of `H`, every edge
must occur, and different elements of `K` must have different edges. Then `x` and `y` must be
adjacent in `G` exactly when they are incident with a common vertex of `H`.

## Main results

* `exists_lineGraph_iso_of_incidence`: the isomorphism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `I x w` be a relation between the vertices `x` in a set `K` of `G` and the vertices `w` of
`H`. Suppose that each `x` in `K` is related to exactly the two ends of some edge of `H`, that for
each edge of `H` some `x` in `K` is related to both ends, and that different elements of `K` are
related to different sets. Suppose also that different `x` and `y` in `K` are adjacent exactly when
some `w` is related to both. Then there is an isomorphism `φ` from the line graph of `H` to the
graph induced on `K` such that the ends of an edge `e` are the vertices related to `φ e`. -/
theorem exists_lineGraph_iso_of_incidence {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : Set V} {I : V → W → Prop}
    (hedge : ∀ x ∈ K, ∃ a b, H.Adj a b ∧ ∀ w, (I x w ↔ w = a ∨ w = b))
    (hsurj : ∀ a b, H.Adj a b → ∃ x ∈ K, I x a ∧ I x b)
    (hinj : ∀ x ∈ K, ∀ y ∈ K, (∀ w, I x w ↔ I y w) → x = y)
    (hadj : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (G.Adj x y ↔ ∃ w, I x w ∧ I y w)) :
    ∃ φ : H.lineGraph ≃g G.induce K, ∀ (e : H.edgeSet) (w : W), w ∈ (e : Sym2 W) ↔ I (φ e) w := by
  have hE : ∀ x : K, ∃ e : H.edgeSet, ∀ w, w ∈ (e : Sym2 W) ↔ I x w := fun x => by
    obtain ⟨a, b, hab, h⟩ := hedge x x.property
    exact ⟨⟨s(a, b), hab⟩, fun w => Sym2.mem_iff.trans (h w).symm⟩
  choose E hE using hE
  have hEinj : Function.Injective E := fun x y h =>
    Subtype.ext (hinj x x.property y y.property fun w => by rw [← hE, ← hE, h])
  have hEsurj : Function.Surjective E := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨x, hx, ha, hb⟩ := hsurj a b he
      exact ⟨⟨x, hx⟩, Subtype.ext ((Sym2.mem_and_mem_iff he.ne).mp
        ⟨(hE ⟨x, hx⟩ a).mpr ha, (hE ⟨x, hx⟩ b).mpr hb⟩)⟩
  have hEbij : Function.Bijective E := ⟨hEinj, hEsurj⟩
  let ψ : G.induce K ≃g H.lineGraph := ⟨Equiv.ofBijective E hEbij, fun {x y} => by
    rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, SimpleGraph.lineGraph_adj_iff_exists,
      hEinj.ne_iff]
    simp only [hE]
    exact ⟨fun ⟨hne, h⟩ => (hadj x x.property y y.property (Subtype.coe_ne_coe.mpr hne)).mpr h,
      fun h => ⟨h.ne, (hadj x x.property y y.property (Subtype.coe_ne_coe.mpr h.ne)).mp h⟩⟩⟩
  refine ⟨ψ.symm, fun e w => ?_⟩
  rw [← hE]
  exact iff_of_eq (congrArg (fun f : H.edgeSet => w ∈ (f : Sym2 W)) (ψ.apply_symm_apply e).symm)

end PaperLib.PerfectGraph
