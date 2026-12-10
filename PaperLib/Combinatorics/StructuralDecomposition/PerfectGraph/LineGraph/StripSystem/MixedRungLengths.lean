/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.PrescribedRungChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungParity
import Mathlib.Tactic.TypeStar

/-!
# A strip with rungs of mixed length

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. This file states
that if some strip has a rung of length zero and a rung of positive length, then some appearance of
`J` in `G` is overshadowed. The vertex of the zero rung lies in both end sets of the strip `S u v`.
By the result on rung parity, the other rung is even, so it has length at least two. Choose rungs
that form a line graph `L(H)` and use this longer rung on `uv`. Its branch in `H` has odd length at
least three. The vertex of the zero rung is adjacent to the first vertices of all other rungs at `u`
and at `v`, by the axioms of a strip system. So it overshadows the appearance.

## Main results

* `exists_overshadowed_of_mixed_rungs`: an overshadowed appearance

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. If for some
edge `uv` of `J` one `uv`-rung has length zero and another `uv`-rung has positive length, then some
appearance of `J` in `G` is overshadowed. This is statement 8.2 of Chudnovsky, Robertson, Seymour
and Thomas (2006). -/
theorem exists_overshadowed_of_mixed_rungs [Finite V] {U : Type*} [Finite U] (G : SimpleGraph V)
    (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hmixed : ∃ u v : U, J.Adj u v ∧ ∃ R R' : List V,
      IsUVRung G J S N u v R ∧ pathLength R = 0 ∧
      IsUVRung G J S N u v R' ∧ 1 ≤ pathLength R') :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V) (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' φ := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  obtain ⟨u, v, huv, R₀, R₁, hR₀, hR₀len, hR₁, hR₁len⟩ := hmixed
  obtain ⟨-, s, t, hpf, hSsub, hNu, hNv⟩ := id hR₀
  have hne : R₀ ≠ [] := hpf.1.1
  have hst : s = t := by
    have h1 := hpf.2.1
    have h2 := hpf.2.2
    rcases R₀ with _ | ⟨a, l⟩
    · exact absurd rfl hne
    · have hl : l = [] := by
        have hl0 : l.length = 0 := by simpa [pathLength] using hR₀len
        simpa using hl0
      subst hl
      have h3 : some s = some t := by rw [← h1, ← h2]; simp
      simpa using h3
  have hsR : s ∈ R₀ := List.mem_of_mem_head? (by rw [hpf.2.1]; rfl)
  have hyS : s ∈ S u v := hSsub s hsR
  have hyNu : s ∈ N u := (hNu s hsR).mpr rfl
  have hyNv : s ∈ N v := (hNv s hsR).mpr hst
  have hev : Even (pathLength R₁) :=
    (even_pathLength_iff_of_isUVRung G hG J hJ S N hSN u v huv R₀ R₁ hR₀ hR₁).mp (by
        rw [hR₀len]; exact ⟨0, rfl⟩)
  obtain ⟨n, H, R, hForms, hRuv⟩ :=
    exists_formsLineGraph_with_rung G hG J hJ S N hSN u v huv R₁
        hR₁
  obtain ⟨φ, B, b₁, b₂, hB, hBends, hBlen, hd1, hd2, hsub1, hsub2⟩ :=
    exists_branch_of_rung G J hJ S N hSN H R hForms u
        v huv
  have hlenR : pathLength (R u v) = pathLength R₁ := by rw [hRuv]
  have hodd : Odd (trackLength B) := by
    rw [hBlen, hlenR]; exact hev.add_one
  have hge3 : 3 ≤ trackLength B := by
    obtain ⟨k, hk⟩ := hev
    rw [hBlen, hlenR]
    omega
  refine ⟨n, H, _, φ, hForms.2, B, b₁, b₂, hB, hBends, hodd, hge3, s, ?_, ?_⟩
  · -- at `δ_H(u)`: every edge of `δ_H(u)` whose vertex of `G` lies outside the strip `S_{uv}`
    -- lies in `N_u ∩ S_{uw}` for some `w ≠ v`, hence is adjacent to `y ∈ N_u ∩ S_{uv}` by the
    -- fifth axiom of a strip system; and at most one edge of `δ_H(u)` lands inside `S_{uv}`.
    refine Set.Subsingleton.anti hsub1 ?_
    rintro e ⟨heδ, hnadj⟩
    refine ⟨heδ, ?_⟩
    intro hE
    by_contra hnot
    have hx : (↑(φ ⟨e, hE⟩) : V) ∈ N u := hd1 e heδ hE
    have hmem := hSN.subset_iUnion u hx
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨w, hw, hxw⟩ := hmem
    have hwv : v ≠ w := fun h => hnot (by rw [h]; exact hxw)
    have hadj := (hSN.common_end u v w huv hw hwv).1 ⟨hyNu, hyS⟩ ⟨hx, hxw⟩
    exact hnadj ⟨hE, hadj⟩
  · -- at `δ_H(v)`: the same argument with `u` and `v` interchanged, using `S_{vu} = S_{uv}`.
    refine Set.Subsingleton.anti hsub2 ?_
    rintro e ⟨heδ, hnadj⟩
    refine ⟨heδ, ?_⟩
    intro hE
    by_contra hnot
    have hx : (↑(φ ⟨e, hE⟩) : V) ∈ N v := hd2 e heδ hE
    have hmem := hSN.subset_iUnion v hx
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨w, hw, hxw⟩ := hmem
    have hSvu : S v u = S u v := hSN.symm v u huv.symm
    have hwu : u ≠ w := fun h => hnot (by rw [← hSvu, h]; exact hxw)
    have hadj :=
      (hSN.common_end v u w huv.symm hw hwu).1 ⟨hyNv, by rw [hSvu]; exact hyS⟩ ⟨hx, hxw⟩
    exact hnadj ⟨hE, hadj⟩

end PaperLib.PerfectGraph
