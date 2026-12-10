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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.Branches
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A nonlocal pair in the strip system stays nonlocal in the line graph

The proof of the attachment theorem for strip systems often chooses rungs through two given
attachments and then applies the result on paths with nonlocal attachments to the line graph formed
by these rungs. That result needs the attachments to be nonlocal in the line graph. This file shows
that a pair of rung vertices that is not local for the strip system comes from a pair of edges of
`H` that is not local for `L(H)`. A set of edges containing a nonlocal pair is not local either. It
also notes that the vertices of the chosen rungs lie in the strip system.

## Main results

* `exists_nonlocal_preimage_pair`: the pair stays nonlocal
* `attachmentEdges_not_local_of_pair`: a nonlocal pair makes a set nonlocal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Fintype W]

omit [Fintype V] [DecidableEq V] [Fintype U] in
/-- The union of a chosen family of rungs is contained in the strip-system vertex set. -/
theorem rungUnion_subset_stripSystemVertices
    (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (R : U → U → List V)
    (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v)) :
    (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}) ⊆
      stripSystemVertices J S := by
  intro x hx
  simp only [stripSystemVertices, Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨u, v, huv, hxR⟩ := hx
  obtain ⟨-, -, -, -, hsub, -, -⟩ := hR u v huv
  exact ⟨u, v, huv, hsub x hxR⟩

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- If `{e, e'}` is local for `L(H)`, then `{phi e, phi e'}` is local for the strip system. -/
private theorem local_stripSystem_of_local_lineGraph [Finite U] [Finite V] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {H : SimpleGraph W} {R : U → U → List V} (hForms : FormsLineGraph G J S N R H)
    (phi : H.lineGraph ≃g
      G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
    {e e' : Sym2 W} {he : e ∈ H.edgeSet} {he' : e' ∈ H.edgeSet} {x x' : V}
    (hphi : (↑(phi ⟨e, he⟩) : V) = x) (hphi' : (↑(phi ⟨e', he'⟩) : V) = x')
    (hlocal : LocalForLineGraph H ({e, e'} : Set (Sym2 W))) :
    LocalForStripSystem J S N ({x, x'} : Set V) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  rcases hlocal with ⟨w, hwbranch, hsub⟩ | ⟨q, hqbranch, hsub⟩
  · obtain ⟨iota, E, -, hrange, hEedge, hincident, -, hEphi⟩ :=
      exists_rung_end_dictionary_of_iso G J hJ S N hSN H R hForms phi
    obtain ⟨a, ha⟩ : w ∈ Set.range iota := by rw [hrange]; exact hwbranch
    have hmemN : ∀ (f : Sym2 W) (hf : f ∈ H.edgeSet) (y : V),
        (↑(phi ⟨f, hf⟩) : V) = y → f ∈ incidentEdges H w → y ∈ N a := by
      intro f hf y hfy hfw
      rw [← ha, hincident a] at hfw
      obtain ⟨b, hab, hfb⟩ := hfw
      obtain ⟨-, s, t, hp, -, hs, -⟩ := hForms.1 a b hab
      have hsN : s ∈ N a := (hs s (List.mem_of_mem_head? hp.head?_eq)).mpr rfl
      have hedge : (⟨f, hf⟩ : H.edgeSet) = ⟨E a b, hEedge a b hab⟩ := Subtype.ext hfb
      have hys : y = s :=
        hfy.symm.trans (by rw [hedge]; exact hEphi a b hab (hEedge a b hab) s t hp)
      rwa [hys]
    have hxN : x ∈ N a := hmemN e he x hphi (hsub (by simp))
    have hx'N : x' ∈ N a := hmemN e' he' x' hphi' (hsub (by simp))
    refine Or.inl ⟨a, fun z hz => ?_⟩
    rcases hz with rfl | rfl
    · exact hxN
    · exact hx'N
  · obtain ⟨-, B, -, -, -, hBrung, hsurj⟩ :=
      exists_branch_dictionary_of_iso G J hJ S N hSN H R hForms phi
    obtain ⟨a, b, hab, hqB⟩ := hsurj q hqbranch
    have hmemR : ∀ (f : Sym2 W) (hf : f ∈ H.edgeSet) (y : V),
        (↑(phi ⟨f, hf⟩) : V) = y → f ∈ trackEdges q → y ∈ R a b := by
      intro f hf y hfy hfq
      have hyimg : y ∈ {z : V | ∃ (g : Sym2 W) (hg : g ∈ H.edgeSet),
          g ∈ trackEdges (B a b) ∧ z = (↑(phi ⟨g, hg⟩) : V)} :=
        ⟨f, hf, hqB ▸ hfq, hfy.symm⟩
      rwa [hBrung a b hab] at hyimg
    have hxRab : x ∈ R a b := hmemR e he x hphi (hsub (by simp))
    have hx'Rab : x' ∈ R a b := hmemR e' he' x' hphi' (hsub (by simp))
    obtain ⟨-, -, -, -, hRS, -, -⟩ := hForms.1 a b hab
    refine Or.inr ⟨a, b, hab, fun z hz => ?_⟩
    rcases hz with rfl | rfl
    · exact hRS z hxRab
    · exact hRS z hx'Rab

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)` through `phi`. Let `x` lie on `R u v` and `x'` lie on `R u' v'`. If `{x, x'}` is not local
for the strip system, then there are edges `e` and `e'` of `H` with `phi e = x` and `phi e' = x'`
such that `{e, e'}` is not local for `L(H)`. -/
theorem exists_nonlocal_preimage_pair [Finite U] [Finite V] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H)
    (phi : H.lineGraph ≃g
      G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
    (u v u' v' : U) (huv : J.Adj u v) (hu'v' : J.Adj u' v')
    (x x' : V) (hxR : x ∈ R u v) (hx'R : x' ∈ R u' v')
    (hpair : ¬ LocalForStripSystem J S N ({x, x'} : Set V)) :
    ∃ (e e' : Sym2 W) (he : e ∈ H.edgeSet) (he' : e' ∈ H.edgeSet),
      (↑(phi ⟨e, he⟩) : V) = x ∧ (↑(phi ⟨e', he'⟩) : V) = x' ∧
      ¬ LocalForLineGraph H ({e, e'} : Set (Sym2 W)) := by
  let K : Set V := ⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}
  have hxK : x ∈ K := by
    simp only [K, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨u, v, huv, hxR⟩
  have hx'K : x' ∈ K := by
    simp only [K, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨u', v', hu'v', hx'R⟩
  let ee : H.edgeSet := phi.symm ⟨x, hxK⟩
  let ee' : H.edgeSet := phi.symm ⟨x', hx'K⟩
  have hphi : (↑(phi ⟨ee.1, ee.2⟩) : V) = x :=
    congrArg (fun z : ↑K => (z : V)) (phi.apply_symm_apply ⟨x, hxK⟩)
  have hphi' : (↑(phi ⟨ee'.1, ee'.2⟩) : V) = x' :=
    congrArg (fun z : ↑K => (z : V)) (phi.apply_symm_apply ⟨x', hx'K⟩)
  exact ⟨ee.1, ee'.1, ee.2, ee'.2, hphi, hphi', fun hlocal =>
    hpair (local_stripSystem_of_local_lineGraph hJ hSN hForms phi hphi hphi' hlocal)⟩

omit [Fintype V] [DecidableEq V] [Fintype W] in
/-- A non-local pair contained in the attachment-edge set makes that whole set non-local. -/
theorem attachmentEdges_not_local_of_pair
    (G : SimpleGraph V) (H : SimpleGraph W) (K F : Set V)
    (phi : H.lineGraph ≃g G.induce K)
    (e e' : Sym2 W) (he : e ∈ H.edgeSet) (he' : e' ∈ H.edgeSet)
    (heF : (↑(phi ⟨e, he⟩) : V) ∈ attachments G F K)
    (he'F : (↑(phi ⟨e', he'⟩) : V) ∈ attachments G F K)
    (hpair : ¬ LocalForLineGraph H ({e, e'} : Set (Sym2 W))) :
    ¬ LocalForLineGraph H
      {f : Sym2 W | ∃ hf : f ∈ H.edgeSet,
        (↑(phi ⟨f, hf⟩) : V) ∈ attachments G F K} := by
  intro hlocal
  apply hpair
  rcases hlocal with ⟨w, hw, hsub⟩ | ⟨q, hq, hsub⟩
  · exact Or.inl ⟨w, hw, fun f hf => hsub (by
      rcases hf with rfl | rfl
      · exact ⟨he, heF⟩
      · exact ⟨he', he'F⟩)⟩
  · exact Or.inr ⟨q, hq, fun f hf => hsub (by
      rcases hf with rfl | rfl
      · exact ⟨he, heF⟩
      · exact ⟨he', he'F⟩)⟩

end PaperLib.PerfectGraph
