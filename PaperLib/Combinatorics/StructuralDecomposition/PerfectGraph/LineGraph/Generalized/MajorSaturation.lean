/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.MajorSaturationChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.PrescribedRungs
import Mathlib.Tactic.TypeStar

/-!
# Major vertices saturate a strip system

Let `S₀` be the natural strip system of an appearance in a Berge graph with no balanced skew
partition and no overshadowed appearance. Let `Y` be the set of major vertices, `Y'` an
anticomponent of `Y`, and `X` the set of vertices complete to `Y'`. This file shows that `X`
saturates the strip system. It is one step in the proof about generalized line graphs.

## Main results

* `saturatesStripSystem_of_major_anticomponent`: the saturation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Every vertex major for a strip system is major for the line graph of any rung choice that forms
a line graph with a rung-end dictionary. -/
private theorem majorForLineGraph_of_majorForStripSystem
    {V U : Type*} {n : ℕ}
    (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V)
    (H : SimpleGraph (Fin n)) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce
      (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
    (ι : U → Fin n) (E : U → U → Sym2 (Fin n))
    (hRange : Set.range ι = branchVertices H)
    (hEdges : ∀ u v : U, J.Adj u v → E u v ∈ H.edgeSet)
    (hIncident : ∀ u : U,
      incidentEdges H (ι u) = {e : Sym2 (Fin n) | ∃ v : U, J.Adj u v ∧ e = E u v})
    (hEnd : ∀ u v : U, J.Adj u v → ∀ he : E u v ∈ H.edgeSet, ∀ s t : V,
      IsPathFrom G (R u v) s t → (↑(φ ⟨E u v, he⟩) : V) = s)
    {y : V} (hyStrip : MajorForStripSystem G J S N y) :
    MajorForLineGraph G H
      (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}) φ y := by
  have hKSub :
      (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}) ⊆
        stripSystemVertices J S := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    simp only [stripSystemVertices, Set.mem_iUnion]
    rcases hz with ⟨a, b, hab, hzR⟩
    rcases hForms.1 a b hab with ⟨_, s, t, _, hStrip, _, _⟩
    exact ⟨a, b, hab, hStrip z hzR⟩
  refine ⟨fun hyK => hyStrip.1 (hKSub hyK), ?_⟩
  intro b hb e he f hf
  rw [← hRange] at hb
  rcases hb with ⟨u, rfl⟩
  have heIndex := he.1
  have hfIndex := hf.1
  rw [hIncident u] at heIndex hfIndex
  rcases heIndex with ⟨v, huv, rfl⟩
  rcases hfIndex with ⟨w, huw, rfl⟩
  have hbad : ∀ (z : U) (huz : J.Adj u z),
      E u z ∉ {e' : Sym2 (Fin n) | ∃ he' : e' ∈ H.edgeSet, G.Adj y (↑(φ ⟨e', he'⟩) : V)} →
      z ∈ {a : U | J.Adj u a ∧
        ¬ stripSystemNuv S N u a ⊆ G.neighborSet y ∩ stripSystemVertices J S} := by
    intro z huz hnot
    rcases hForms.1 u z huz with ⟨_, s, t, hPath, hStrip, hNu, _⟩
    have hsMem : s ∈ R u z := List.mem_of_mem_head? hPath.head?_eq
    refine ⟨huz, Set.not_subset.mpr ⟨s, ⟨(hNu s hsMem).2 rfl, hStrip s hsMem⟩, ?_⟩⟩
    rintro ⟨hAdj, -⟩
    apply hnot
    refine ⟨hEdges u z huz, ?_⟩
    rw [hEnd u z huz (hEdges u z huz) s t hPath]
    exact hAdj
  have hvw : v = w := hyStrip.2 u (hbad v huv he.2) (hbad w huw hf.2)
  subst w
  rfl

/-- Let `G` be Berge with no balanced skew partition and no overshadowed appearance of `J`, and let
`S₀` be the natural strip system of an appearance `L(H₀)` with vertex set `K₀`. Let `Y` be the set
of major vertices for `S₀`, `Y'` an anticomponent of `Y`, and `X` the set of vertices complete to
`Y'`. Then `X` meets the strip system in a set that saturates it. -/
theorem saturatesStripSystem_of_major_anticomponent
    {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (n₀ : ℕ) (H₀ : SimpleGraph (Fin n₀)) (K₀ : Set V)
    (hH₀ : IsAppearance G J H₀ K₀)
    (R₀ : U → U → List V)
    (hR₀K₀ : ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R₀ u v} = K₀)
    (S : U → U → Set V) (N : U → Set V)
    (hS : IsJStripSystem G J S N)
    (hOldRungs : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R₀ u v))
    (hNoBalancedSkew : ¬ AdmitsBalancedSkewPartition G)
    (hDegenerate : DegenerateAppearance J H₀ →
      Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
        IsJEnlargement J J' ∧ Appears Gᶜ J')
    (hNoOvershadowed :
      (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∨
        Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3))) →
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
          IsAppearance G J H K ∧ IsOvershadowedAppearance G H K φ)
    (Y : Set V)
    (hY : Y = {y : V | MajorForStripSystem G J S N y})
    (YPrime : Set V) (hYPrime : IsAnticomponent G Y YPrime)
    (X : Set V) (hX : X = {x : V | VertexComplete G x YPrime}) :
    SaturatesStripSystem J S N (X ∩ stripSystemVertices J S) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hFormsOld : FormsLineGraph G J S N R₀ H₀ := ⟨hOldRungs, hR₀K₀.symm ▸ hH₀⟩
  have hDegenerate' : DegenerateAppearance J H₀ →
      Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
        IsJEnlargement J J' ∧ Appears Gᶜ J' := fun h =>
    ⟨(hDegenerate h).2.1, (hDegenerate h).2.2⟩
  intro u v hv w hw
  rcases hv with ⟨huv, hv⟩
  rcases hw with ⟨huw, hw⟩
  by_contra hvw
  obtain ⟨x, hxNuv, hx⟩ := Set.not_subset.mp hv
  obtain ⟨x', hx'Nuw, hx'⟩ := Set.not_subset.mp hw
  have hxK : x ∈ stripSystemVertices J S := by
    simp only [stripSystemVertices, Set.mem_iUnion]
    exact ⟨u, v, huv, hxNuv.2⟩
  have hx'K : x' ∈ stripSystemVertices J S := by
    simp only [stripSystemVertices, Set.mem_iUnion]
    exact ⟨u, w, huw, hx'Nuw.2⟩
  have hxNotX : x ∉ X := fun hxX => hx ⟨hxX, hxK⟩
  have hx'NotX : x' ∉ X := fun hx'X => hx' ⟨hx'X, hx'K⟩
  obtain ⟨P, hP, hxP⟩ := hS.exists_rung u v huv x hxNuv.2
  obtain ⟨Q, hQ, hx'Q⟩ := hS.exists_rung u w huw x' hx'Nuw.2
  rcases hP with ⟨_, s, t, hPathP, hPStrip, hPNu, hPNv⟩
  rcases hQ with ⟨_, s', t', hPathQ, hQStrip, hQNu, hQNv⟩
  have hxs : x = s := (hPNu x hxP).1 hxNuv.1
  have hx's' : x' = s' := (hQNu x' hx'Q).1 hx'Nuw.1
  subst s
  subst s'
  obtain ⟨R, hR, hRsymm, hRuv, hRuw⟩ :=
    exists_symmetric_rungs_through_two
      G J S N hS u v w huv huw hvw P Q
      ⟨huv, x, t, hPathP, hPStrip, hPNu, hPNv⟩
      ⟨huw, x', t', hPathQ, hQStrip, hQNu, hQNv⟩
  obtain ⟨n, H, hForms⟩ :=
    exists_formsLineGraph_of_rungs G hG J hJ S N hS R hR hRsymm
  obtain ⟨φ, ι, E, _, hRange, hEdges, hIncident, hEInj, hEnd⟩ :=
    exists_iso_rung_end_dictionary G J hJ S N hS H R hForms
  have hMajor : ∀ y ∈ YPrime,
      MajorForLineGraph G H
        (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}) φ y := by
    intro y hy
    have hyY : y ∈ Y := hYPrime.1 hy
    rw [hY] at hyY
    exact majorForLineGraph_of_majorForStripSystem
      G J S N H R hForms φ ι E hRange hEdges hIncident hEnd hyY
  have hSat := saturatesLineGraph_of_major_anticomponent
    G hG J hJ S N hS n₀ H₀ R₀ hFormsOld hNoBalancedSkew hNoOvershadowed
    hDegenerate' YPrime hYPrime.2.1 X hX n H R hForms φ hMajor
  have hmissing : ∀ (z : U) (huz : J.Adj u z) (a b : V),
      IsPathFrom G (R u z) a b → a ∉ X →
      E u z ∈ incidentEdges H (ι u) \
        {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X} := by
    intro z huz a b hPath haNotX
    refine ⟨by rw [hIncident u]; exact ⟨z, huz, rfl⟩, ?_⟩
    rintro ⟨he, heX⟩
    rw [hEnd u z huz he a b hPath] at heX
    exact haNotX heX
  have hEq : E u v = E u w :=
    hSat (ι u) (hRange ▸ ⟨u, rfl⟩)
      (hmissing v huv x t (hRuv ▸ hPathP) hxNotX)
      (hmissing w huw x' t' (hRuw ▸ hPathQ) hx'NotX)
  exact hvw (hEInj u v w huv huw hEq)

end PaperLib.PerfectGraph
