/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.ForkCount
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import Mathlib.Tactic.TypeStar

/-!
# Incidence with branch-vertices read on the rungs

Let a symmetric choice of rungs `R` form `L(H)` through `φ`. This file shows that the
branch-vertices of `H` are the images of an injective map `ι` from the vertices of `J`, such that an
edge `e` of `H` is incident with `ι u` exactly when `φ e` lies in `N u`. As a consequence, if `u`
forks for `R` and `X`, then at least two edges of `H` at `ι u` are sent into `X`.

## Main results

* `incidence_dictionary`: incidence read on the rungs
* `fork_incident_nontrivial`: a forking vertex gives two edges in `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Fintype W]
  {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
  {R : U → U → List V} {r : U → U → V} {H : SimpleGraph W}

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a symmetric choice of rungs `R`
with named ends `r` form `L(H)` through `phi`. Then there is an injective map `ι` from the vertices
of `J` onto the branch-vertices of `H` such that, for every vertex `u` of `J` and every edge `e` of
`H`, the vertex `ι u` lies on `e` exactly when `phi e` lies in `N u`. -/
theorem incidence_dictionary [Finite U] [Finite V] [Finite W] (hJ : IsKConnected J 3)
    (hSN : IsJStripSystem G J S N)
    (hForms : FormsLineGraph G J S N R H) (h : RungEnds G J S N R r)
    (hsym : ∀ u v, J.Adj u v → R v u = (R u v).reverse)
    (phi : H.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x | x ∈ R u v})) :
    ∃ ι : U → W, Function.Injective ι ∧ Set.range ι = branchVertices H ∧
      ∀ u (e : H.edgeSet), ι u ∈ (e : Sym2 W) ↔ (phi e : V) ∈ N u := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨ι, E, hinj, hrange, hEedge, hinc, -, hmap⟩ :=
    exists_rung_end_dictionary_of_iso G J hJ S N hSN H R hForms phi
  have hmap' : ∀ u v (huv : J.Adj u v), (phi ⟨E u v, hEedge u v huv⟩ : V) = r u v :=
    fun u v huv => hmap u v huv _ _ _ (h.path u v huv)
  refine ⟨ι, hinj, hrange, ?_⟩
  intro u e
  constructor
  · intro hue
    have hem : (e : Sym2 W) ∈ incidentEdges H (ι u) := ⟨e.2, hue⟩
    rw [hinc u] at hem
    obtain ⟨v, huv, heq⟩ := hem
    have he : e = ⟨E u v, hEedge u v huv⟩ := Subtype.ext heq
    rw [he, hmap' u v huv]
    exact h.head_N huv
  · intro hxN
    have step : ∀ v, J.Adj u v → (phi e : V) ∈ R u v → ι u ∈ (e : Sym2 W) := by
      intro v huv hx
      have hxhead := (h.first u v huv _ hx).mp hxN
      have heq : e = ⟨E u v, hEedge u v huv⟩ :=
        phi.injective (Subtype.ext (hxhead.trans (hmap' u v huv).symm))
      have heinc : E u v ∈ incidentEdges H (ι u) := by
        rw [hinc u]; exact ⟨v, huv, rfl⟩
      rw [heq]
      exact heinc.2
    have hxK := (phi e).2
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hxK
    obtain ⟨v, w, hvw, hx⟩ := hxK
    by_cases huv : u = v
    · subst v
      exact step w hvw hx
    have huw : u = w := by
      by_contra huw
      have hem : (phi e : V) ∈ S v w ∩ N u := ⟨h.sub v w hvw _ hx, hxN⟩
      rw [strip_inter_N_eq_empty hSN hvw huv huw] at hem
      exact hem
    subst w
    exact step v hvw.symm (by simpa [hsym v u hvw] using hx)

omit [Fintype V] [DecidableEq V] [Fintype U] [Fintype W] in
/-- Two selected rung ends in `X` give two incident `X`-edges at the corresponding
branch vertex. This form uses the incidence dictionary without naming each end-edge. -/
theorem fork_incident_nontrivial (hSN : IsJStripSystem G J S N)
    (h : RungEnds G J S N R r)
    (phi : H.lineGraph ≃g
      G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x | x ∈ R u v}))
    (ι : U → W)
    (hinc : ∀ u (e : H.edgeSet), ι u ∈ (e : Sym2 W) ↔ (phi e : V) ∈ N u)
    {X : Set V} {u : U} (hf : ForkAt J R X u) :
    (incidentEdges H (ι u) ∩
      {e : Sym2 W | ∃ he : e ∈ H.edgeSet, (phi ⟨e, he⟩ : V) ∈ X}).Nontrivial := by
  obtain ⟨v, w, huv, huw, hvw, ⟨s, hs, hsX⟩, ⟨t, ht, htX⟩⟩ := hf
  have hsEq : s = r u v := Option.some_injective _ (hs.symm.trans (h.path u v huv).2.1)
  have htEq : t = r u w := Option.some_injective _ (ht.symm.trans (h.path u w huw).2.1)
  have hsK : s ∈ ⋃ (a : U) (b : U) (_ : J.Adj a b), {x | x ∈ R a b} := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨u, v, huv, hsEq.symm ▸ h.head_mem huv⟩
  have htK : t ∈ ⋃ (a : U) (b : U) (_ : J.Adj a b), {x | x ∈ R a b} := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨u, w, huw, htEq.symm ▸ h.head_mem huw⟩
  let e := phi.symm ⟨s, hsK⟩
  let f := phi.symm ⟨t, htK⟩
  have he : (phi e : V) = s := by simp [e]
  have hf' : (phi f : V) = t := by simp [f]
  refine ⟨e, ⟨⟨e.2, (hinc u e).mpr ?_⟩, e.2, ?_⟩,
    f, ⟨⟨f.2, (hinc u f).mpr ?_⟩, f.2, ?_⟩, ?_⟩
  · rw [he, hsEq]; exact h.head_N huv
  · rwa [he]
  · rw [hf', htEq]; exact h.head_N huw
  · rwa [hf']
  · intro hef
    have heq : e = f := Subtype.ext hef
    have hst : s = t := he.symm.trans ((congrArg (fun e => (phi e : V)) heq).trans hf')
    have hstrips := edge_eq_of_mem_strips hSN huv huw
      (h.head_strip huv) ((hsEq.symm.trans (hst.trans htEq)).symm ▸ h.head_strip huw)
    rcases Sym2.eq_iff.mp hstrips with ⟨-, h⟩ | ⟨-, h⟩
    · exact hvw h
    · exact huv.ne h.symm

end PaperLib.PerfectGraph
