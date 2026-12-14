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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.InactiveEnd
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.TwoTriples
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Orienting the two triples

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Suppose
the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and `c₁-c₂-c₃` of
consecutive rim vertices. Let `T = z-y-⋯-w` be a path from `z` to a rim vertex `w` other than `z,
x₀, x₁`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not `Y`-complete.
Suppose `y` is not adjacent to both `x₀` and `x₁`, and `y` has no rim neighbour outside `{z, x₀,
x₁}`. If `x₀` or `x₁` has no neighbour in the interior of `T`, then the two triples share that end,
and the other end has a neighbour in the interior of `T`.

## Main results

* `orientation_of_anticomplete_end`: the shared end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Let `T = z-y-⋯-w` be a path from `z` to a rim vertex `w`
other than `z, x₀, x₁`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not
`Y`-complete. Suppose `y` is not adjacent to both `x₀` and `x₁`, and `y` has no rim neighbour
outside `{z, x₀, x₁}`. If `x₀` or `x₁` has no neighbour in the interior of `T`, then one of two
cases holds. Either `x₀` has no neighbour there, `x₀ = c₃`, and `x₁` has a neighbour there. Or `x₁`
has no neighbour there, `x₁ = c₁`, and `x₀` has a neighbour there. -/
theorem orientation_of_anticomplete_end [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (C : List V) (Y : Set V) (hw : IsWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k)
    (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y)
    (h1Y : VertexComplete G x₁ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (hexh : ∀ a b : V, a ∈ C → b ∈ C → EdgeComplete G Y a b →
      ({a,b} : Set V) = {x₀,z} ∨ ({a,b} : Set V) = {z,x₁} ∨
      ({a,b} : Set V) = {c₁,c₂} ∨ ({a,b} : Set V) = {c₂,c₃})
    (T R : List V) (y w : V) (hTeq : T = z :: y :: R)
    (hT : IsPathFrom G T z w) (hwC : w ∈ C) (hwz : w ≠ z)
    (havoid : ∀ a ∈ T, a ≠ x₀ ∧ a ≠ x₁)
    (hint : ∀ a ∈ interior T, a ∉ Y ∧ ¬ VertexComplete G a Y)
    (h3 : VertexAnticomplete G y ({a : V | a ∈ C} \ ({z,x₀,x₁} : Set V)))
    (hF : VertexAnticomplete G x₀ {a : V | a ∈ interior T} ∨
      VertexAnticomplete G x₁ {a : V | a ∈ interior T}) :
    (VertexAnticomplete G x₀ {a : V | a ∈ interior T} ∧ x₀ = c₃ ∧
        ∃ a ∈ interior T, G.Adj x₁ a) ∨
      (VertexAnticomplete G x₁ {a : V | a ∈ interior T} ∧ x₁ = c₁ ∧
        ∃ a ∈ interior T, G.Adj x₀ a) := by
  have hzC := (hole_triple hw.isHoleList ⟨k,hpre1⟩).2.1
  obtain ⟨h01, h02, h12, h13⟩ :=
    outer_ne_of_two_triples hw.isHoleList hw.six_le_holeLength hd2 hdn hpre1 hpre2
  have ⟨h01ne, hx₀C, hx₁C, hzx₀, hzx₁, _⟩ := hnb
  have h0z : x₀ ≠ z := hzx₀.ne'
  have h1z : x₁ ≠ z := hzx₁.ne'
  have hleft : VertexAnticomplete G x₀ {a : V | a ∈ interior T} → x₀ = c₃ := by
    intro hanti
    obtain ⟨s, _, hr⟩ := exists_catchingRegion hw hzC hnb hTeq hT hwC hwz havoid hint h3 hanti
    have hsY := vertexComplete_other_neighbour_of_inactive hG hw hzC hnb h0Y hzY h1Y hr
    have ⟨hzs, _, _, _, hx₀s, _⟩ := hr.isRimNeighbours
    have hedge := hexh x₀ s hx₀C hr.s_mem_C ⟨hx₀s, h0Y, hsY⟩
    have hsz : s ≠ z := hzs.symm
    simp only [Set.pair_eq_pair_iff] at hedge
    rcases hedge with (⟨_, he⟩ | ⟨he, _⟩) | (⟨he, _⟩ | ⟨he, _⟩) |
        (⟨he, _⟩ | ⟨he, _⟩) | (⟨he, _⟩ | ⟨he, _⟩)
    · exact (hsz he).elim
    · exact (h0z he).elim
    · exact (h0z he).elim
    · exact (h01ne he).elim
    · exact (h01 he).elim
    · exact (h02 he).elim
    · exact (h02 he).elim
    · exact he
  have hright : VertexAnticomplete G x₁ {a : V | a ∈ interior T} → x₁ = c₁ := by
    intro hanti
    have h3' : VertexAnticomplete G y ({a : V | a ∈ C} \ ({z,x₁,x₀} : Set V)) := by
      have heq : ({z,x₁,x₀} : Set V) = {z,x₀,x₁} := by
        ext a
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rwa [heq]
    have hnb' := isRimNeighbours_symm hnb
    obtain ⟨s, _, hr⟩ := exists_catchingRegion hw hzC hnb' hTeq hT hwC hwz
      (fun a ha => (havoid a ha).symm) hint h3' hanti
    have hsY := vertexComplete_other_neighbour_of_inactive hG hw hzC hnb' h1Y hzY h0Y hr
    have ⟨hzs, _, _, _, hx₁s, _⟩ := hr.isRimNeighbours
    have hedge := hexh x₁ s hx₁C hr.s_mem_C ⟨hx₁s, h1Y, hsY⟩
    have hsz : s ≠ z := hzs.symm
    simp only [Set.pair_eq_pair_iff] at hedge
    rcases hedge with (⟨he, _⟩ | ⟨he, _⟩) | (⟨he, _⟩ | ⟨_, he⟩) |
        (⟨he, _⟩ | ⟨he, _⟩) | (⟨he, _⟩ | ⟨he, _⟩)
    · exact (h01ne he.symm).elim
    · exact (h1z he).elim
    · exact (h1z he).elim
    · exact (hsz he).elim
    · exact he
    · exact (h12 he).elim
    · exact (h12 he).elim
    · exact (h13 he).elim
  have hno := not_both_ends_overlap hw.isHoleList hw.six_le_holeLength hdn hpre1 hpre2
  rcases hF with hF | hF
  · refine Or.inl ⟨hF, hleft hF, ?_⟩
    by_contra hnone
    have hanti : VertexAnticomplete G x₁ {a : V | a ∈ interior T} :=
      fun a ha hadj => hnone ⟨a, ha, hadj⟩
    exact hno ⟨hleft hF, hright hanti⟩
  · refine Or.inr ⟨hF, hright hF, ?_⟩
    by_contra hnone
    have hanti : VertexAnticomplete G x₀ {a : V | a ∈ interior T} :=
      fun a ha hadj => hnone ⟨a, ha, hadj⟩
    exact hno ⟨hleft hanti, hright hF⟩

end PaperLib.PerfectGraph
