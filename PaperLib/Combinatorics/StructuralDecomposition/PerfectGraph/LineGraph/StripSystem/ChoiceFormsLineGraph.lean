/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Gluing.Bipartite
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Gluing.LineGraphIso
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Gluing.Subdivision
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Gluing.Transport
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungParity
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.TypeStar

/-!
# Every choice of rungs forms a line graph

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Choose a
`uv`-rung `R u v` for every edge `uv` of `J`, such that `R v u` is the reverse of `R u v`. This file
shows that the subgraph induced on the vertices of these rungs is the line graph of a bipartite
subdivision `H` of `J`, with `H` on `Fin n` for some `n`. In other words, the choice of rungs forms
`L(H)`. The graph is built by gluing one track for each edge of `J`, as in the files on gluing. It
is bipartite because, around every cycle of `J`, the chosen rungs close into a hole, which is even
since `G` is Berge. The condition that `R v u` is the reverse of `R u v` is needed. Without it, two
different rungs of one strip could both be chosen, and then no such `H` exists.

## Main results

* `exists_formsLineGraph_of_rungs`: every symmetric choice of rungs forms a line graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Let `R u v`
be a `uv`-rung for every edge `uv` of `J`, with `R v u` the reverse of `R u v`. Then for some `n`
there is a graph `H` on `Fin n` such that the choice of rungs `R` forms `L(H)`. -/
theorem exists_formsLineGraph_of_rungs [Finite V] {U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (R : U → U → List V) (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    (hRsymm : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), FormsLineGraph G J S N R H := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  let K : Set V := ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}
  obtain ⟨R₀, hR₀, hcycle₀⟩ :=
    exists_special_rungs hSN
  have hlength_modEq (u v : U) (huv : J.Adj u v) :
      pathLength (R u v) ≡ pathLength (R₀ u v) [MOD 2] := by
    have hp := even_pathLength_iff_of_isUVRung
      G hG J hJ S N hSN u v huv (R u v) (R₀ u v) (hR u v huv) (hR₀ u v huv)
    rw [Nat.even_iff, Nat.even_iff] at hp
    -- unfold the goal: the steps below need this form
    change pathLength (R u v) % 2 = pathLength (R₀ u v) % 2
    omega
  have hcycle (c : List U) (hlen : 3 ≤ c.length) (hnd : c.Nodup)
      (hadj : ∀ p ∈ c.zip (c.rotate 1), J.Adj p.1 p.2) :
      ((c.zip (c.rotate 1)).map (fun p => pathLength (R p.1 p.2))).sum
        ≡ c.length [MOD 2] := by
    apply (Nat.ModEq.listSum_map (l := c.zip (c.rotate 1))
      (f := fun p => pathLength (R p.1 p.2))
      (g := fun p => pathLength (R₀ p.1 p.2)) ?_).trans
    · exact hcycle₀ c hlen hnd hadj
    · intro p hp
      exact hlength_modEq p.1 p.2 (hadj p hp)
  -- What remains is the explicit realization theorem: glue a track of
  -- length `pathLength (R u v) + 1` along every edge of `J`; `hcycle`
  -- makes the glued subdivision bipartite, and the strip axioms identify
  -- its line graph with `G.induce K`.
  have hrealize : ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      IsBipartiteSubdivision J H ∧ Nonempty (H.lineGraph ≃g G.induce K) := by
    obtain ⟨Hs, T, ρ, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges,
      hlength, _horiented, hdict⟩ :=
      exists_glued_subdivision
        G J hJ S N hSN R hR hRsymm
    have hsub : IsSubdivision J Hs :=
      ⟨Sum.inl, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩
    have hTlen : ∀ u v : U, J.Adj u v →
        trackLength (T u v) = pathLength (R u v) + 1 := by
      intro u v huv
      obtain ⟨s, t, hp, -, -⟩ :=
        rung_isPath (hR u v huv)
      have hRpos : 0 < (R u v).length := List.length_pos_of_ne_nil hp.1.1
      have hlen' := hlength u v huv
      unfold trackLength pathLength
      omega
    have hbip : Hs.IsBipartite :=
      glued_isBipartite
        J R Hs Sum.inl T hι htrack hrev hdisj
          hedges hTlen hcycle
    have hdata : GluedData
        J Hs R Sum.inl T ρ :=
      ⟨hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges, hlength, hdict⟩
    have hiso : Nonempty (Hs.lineGraph ≃g G.induce K) := by
      simpa [K] using
        (glued_lineGraph_iso
          G J S N hSN R hR Hs Sum.inl T ρ hdata)
    exact exists_isBipartiteSubdivision_fin_of_iso
      G J K Hs hsub hbip hiso
  obtain ⟨n, H, hsub, hline⟩ := hrealize
  exact ⟨n, H, hR, hsub, by simpa [K] using hline⟩

end PaperLib.PerfectGraph
