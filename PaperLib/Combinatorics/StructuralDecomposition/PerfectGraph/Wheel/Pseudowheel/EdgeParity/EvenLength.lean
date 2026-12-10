/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# The path has even length

Let `P` be a path of length at least four whose ends are its only `X`-complete vertices. Then `P`
has even length, by the result on odd paths with complete ends. This needs only membership in `F₅`.

## Main results

* `even_pathLength_of_ends_only_XComplete`: the path is even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₅` and `X` anticonnected. Let `P` be a path off `X` with at least five vertices
whose only `X`-complete vertices are its ends. Then `P` has even length. -/
theorem even_pathLength_of_ends_only_XComplete [Finite V]
    (G : SimpleGraph V) (hG5 : InF5 G) (X : Set V) (hXa : AnticonnectedSet G X)
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hpX : ∀ w ∈ p, w ∉ X) (hn : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ (w = p₁ ∨ w = pₙ))) :
    Even (pathLength p) := by
  classical
  have := Fintype.ofFinite V
  rcases Nat.even_or_odd (pathLength p) with hev | hodd
  · exact hev
  exfalso
  -- `P` has length `n - 1 ≥ 4`.
  have hplen : pathLength p = p.length - 1 := pathLength.eq_1 p
  have h0lt : 0 < p.length := by omega
  have hnlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpe : p[p.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  -- The two ends of an induced path with `≥ 3` vertices are non-adjacent.
  have hnotadj : ¬ G.Adj p₁ pₙ := by
    rw [← hp0, ← hpe]; exact path_ends_not_adj hp (by omega)
  have hXP : X ⊆ {v : V | v ∈ p}ᶜ := fun x hx hxp => hpX x hxp hx
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpnmem : pₙ ∈ p := mem_of_getLast?_eq_some hlast
  have hc1 : VertexComplete G p₁ X := (hXuniq p₁ hp₁mem).mpr (Or.inl rfl)
  have hc2 : VertexComplete G pₙ X := (hXuniq pₙ hpnmem).mpr (Or.inr rfl)
  rcases complete_edge_or_short_of_odd_path G hG5 p p₁ pₙ ⟨hp, hhead, hlast⟩
      hodd
      X hXP hXa hc1 hc2 with hedge | hthree
  · -- `p₁` or `pₙ`, so `p₁pₙ` would be an edge of `G`.
    obtain ⟨u, hu, v, hv, hadj, hcu, hcv⟩ := hedge
    rcases (hXuniq u hu).mp hcu with rfl | rfl <;>
      rcases (hXuniq v hv).mp hcv with rfl | rfl
    · exact G.irrefl hadj
    · exact hnotadj hadj
    · exact hnotadj hadj.symm
    · exact G.irrefl hadj
  · obtain ⟨h3, -⟩ := hthree
    omega

end PaperLib.PerfectGraph
