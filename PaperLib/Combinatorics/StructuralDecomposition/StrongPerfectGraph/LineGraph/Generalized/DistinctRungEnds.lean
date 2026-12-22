/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# A rung with distinct ends excludes `K₃,₃`

Let a choice of rungs `R₀` in a `J`-strip system `(S₀, N₀)` form `L(H₀)`, and let `b₁b₂` be an edge
of `J`. Suppose `R₀ b₁ b₂` is also a rung of a second strip system `(S, N)` whose two end sets on
that strip are disjoint. This file shows that `H₀` is not isomorphic to `K₃,₃`. The reason is that
an appearance through `K₃,₃` has every rung of length zero, while this rung has two distinct ends.
The proof counts. If `H₀` were `K₃,₃`, every vertex would be a branch-vertex, so `H₀` would have at
most as many edges as `J`. The rungs lie in disjoint strips, one nonempty rung per edge of `J`, and
the rung on `b₁b₂` has two vertices. So `L(H₀)` would have more vertices than `H₀` has edges, which
is impossible.

## Main results

* `not_iso_k33_of_disjoint_rung_ends`: `H₀` is not `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Every vertex of `K₃,₃` has exactly three neighbours. -/
private theorem k33_neighborSet_ncard (x : Fin 3 ⊕ Fin 3) :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet x).ncard = 3 := by
  have hr : (Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)).ncard = 3 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ]
    simp
  have hl : (Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)).ncard = 3 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ]
    simp
  cases x with
  | inl i =>
    have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inl i)
        = Set.range (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3) := by
      ext y
      cases y <;> simp [SimpleGraph.mem_neighborSet, _root_.completeBipartiteGraph_adj]
    rw [h, hr]
  | inr i =>
    have h : (completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (Sum.inr i)
        = Set.range (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3) := by
      ext y
      cases y <;> simp [SimpleGraph.mem_neighborSet, _root_.completeBipartiteGraph_adj]
    rw [h, hl]

/-- If `H₀` is a subdivision of `J` and is isomorphic to `K₃,₃`, then `H₀` has at most as many
edges as `J`. -/
private theorem card_edgeSet_le_of_subdivision_k33 {U W : Type*} [Finite W]
    {J : SimpleGraph U} {H₀ : SimpleGraph W}
    [Fintype ↥J.edgeSet] [Fintype ↥H₀.edgeSet]
    (hsub : IsSubdivision J H₀) (φ : H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :
    Fintype.card ↥H₀.edgeSet ≤ Fintype.card ↥J.edgeSet := by
  classical
  obtain ⟨ι, T, -, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩ := hsub
  have hdeg : ∀ w : W, 3 ≤ (H₀.neighborSet w).ncard := by
    intro w
    have h1 := neighborSet_image_of_iso φ w
    have h2 : ((completeBipartiteGraph (Fin 3) (Fin 3)).neighborSet (φ w)).ncard = 3 :=
      k33_neighborSet_ncard _
    rw [h1, Set.ncard_image_of_injective _ (EquivLike.injective φ)] at h2
    omega
  have hrange : ∀ w : W, w ∈ Set.range ι := fun w =>
    branchVertices_subset_range htrack hrev hdisjint hcover hedges
      (mem_branchVertices_iff.mpr (hdeg w))
  have htlen : ∀ u v : U, J.Adj u v → (T u v).length = 2 := by
    intro u v huv
    have h1 : 2 ≤ (T u v).length := by have := hlen u v huv; simp only [pathLength] at this; omega
    by_contra hne
    exact hnew u v huv _ (getElem_succ_mem_interior _ 0 (by omega)) (hrange _)
  have hmapedge : ∀ e ∈ J.edgeSet, Sym2.map ι e ∈ H₀.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : J.Adj u v := he
      have h2 := htlen u v huv
      have hadj : H₀.Adj ((T u v)[0]'(by omega)) ((T u v)[1]'(by omega)) :=
        (htrack u v huv).adj 0 (by omega)
      rw [track_head (htrack u v huv) (by omega), track_last (htrack u v huv) h2] at hadj
      simpa only [Sym2.map_mk, SimpleGraph.mem_edgeSet] using hadj
  refine Fintype.card_le_of_surjective
    (fun e => (⟨Sym2.map ι e.val, hmapedge e.val e.property⟩ : ↥H₀.edgeSet)) ?_
  rintro ⟨f, hf⟩
  rw [hedges] at hf
  simp only [Set.mem_iUnion] at hf
  obtain ⟨u, v, huv, i, hi, rfl⟩ := hf
  have h2 := htlen u v huv
  obtain rfl : i = 0 := by omega
  refine ⟨⟨s(u, v), J.mem_edgeSet.mpr huv⟩, Subtype.ext ?_⟩
  dsimp only
  rw [Sym2.map_mk, track_head (htrack u v huv) (by omega), track_last (htrack u v huv) h2]

/-- Let `(S₀, N₀)` be a `J`-strip system in `G`, and let a choice of rungs `R₀` form `L(H₀)`. Let
`b₁b₂` be an edge of `J` such that `R₀ b₁ b₂` is a `b₁b₂`-rung of another pair `(S, N)` for which `N
b₁ ∩ S b₁ b₂` and `N b₂ ∩ S b₁ b₂` are disjoint. Then `H₀` is not isomorphic to `K₃,₃`. -/
theorem not_iso_k33_of_disjoint_rung_ends
    {V U W : Type*} [Finite V] [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V)
    (S₀ : U → U → Set V) (N₀ : U → Set V) (R₀ : U → U → List V)
    (H₀ : SimpleGraph W) (hS₀ : IsJStripSystem G J S₀ N₀)
    (hForms : FormsLineGraph G J S₀ N₀ R₀ H₀)
    (b₁ b₂ : U) (hb₁b₂ : J.Adj b₁ b₂)
    (hOldRung : IsUVRung G J S N b₁ b₂ (R₀ b₁ b₂))
    (hEndsDisjoint : Disjoint (N b₁ ∩ S b₁ b₂) (N b₂ ∩ S b₁ b₂)) :
    ¬ Nonempty (H₀ ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  rintro ⟨φ⟩
  obtain ⟨hrungs₀, hsubdiv, ⟨ψ⟩⟩ := hForms
  set Kset : Set V := ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R₀ u v} with hKset
  have hKmem : ∀ x : V, x ∈ Kset ↔ ∃ u v : U, J.Adj u v ∧ x ∈ R₀ u v := fun x => by
    rw [hKset]; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; tauto
  have : Fintype ↥Kset := Fintype.ofFinite _
  have : Fintype ↥J.edgeSet := Fintype.ofFinite _
  have : Fintype ↥H₀.edgeSet := Fintype.ofFinite _
  have hle : Fintype.card ↥H₀.edgeSet ≤ Fintype.card ↥J.edgeSet :=
    card_edgeSet_le_of_subdivision_k33 hsubdiv.1 φ
  have hex : ∀ z : ↥Kset, ∃ p : U × U, J.Adj p.1 p.2 ∧ (z : V) ∈ R₀ p.1 p.2 := fun z => by
    obtain ⟨u, v, huv, hmem⟩ := (hKmem (z : V)).mp z.property; exact ⟨(u, v), huv, hmem⟩
  choose fpair hfadj hfmem using hex
  have hkey : ∀ (z : ↥Kset) (u v : U), J.Adj u v → (z : V) ∈ S₀ u v →
      s((fpair z).1, (fpair z).2) = s(u, v) := fun z u v huv hzS =>
    edge_eq_of_mem_strips hS₀ (hfadj z) huv
      (rung_subset_strip (hrungs₀ _ _ (hfadj z)) _ (hfmem z)) hzS
  set σ : ↥Kset → ↥J.edgeSet :=
    fun z => ⟨s((fpair z).1, (fpair z).2), (SimpleGraph.mem_edgeSet _).mpr (hfadj z)⟩ with hσ
  have hσsurj : Function.Surjective σ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : J.Adj u v := he
      obtain ⟨x, hxR, hxS, -, -⟩ := exists_rung_head (hrungs₀ u v huv)
      have hxK : x ∈ Kset := (hKmem x).mpr ⟨u, v, huv, hxR⟩
      exact ⟨⟨x, hxK⟩, Subtype.ext (hkey ⟨x, hxK⟩ u v huv hxS)⟩
  obtain ⟨x₁, hx₁R, hx₁S, hx₁N, -⟩ := exists_rung_head hOldRung
  obtain ⟨x₂, hx₂R, hx₂S, hx₂N, -⟩ := exists_rung_last hOldRung
  have hx₁₂ : x₁ ≠ x₂ := fun he =>
    (Set.disjoint_left.mp hEndsDisjoint ⟨hx₁N, hx₁S⟩) ⟨he ▸ hx₂N, he ▸ hx₂S⟩
  have hx₁K : x₁ ∈ Kset := (hKmem x₁).mpr ⟨b₁, b₂, hb₁b₂, hx₁R⟩
  have hx₂K : x₂ ∈ Kset := (hKmem x₂).mpr ⟨b₁, b₂, hb₁b₂, hx₂R⟩
  have hx₁S₀ : x₁ ∈ S₀ b₁ b₂ := rung_subset_strip (hrungs₀ b₁ b₂ hb₁b₂) _ hx₁R
  have hx₂S₀ : x₂ ∈ S₀ b₁ b₂ := rung_subset_strip (hrungs₀ b₁ b₂ hb₁b₂) _ hx₂R
  have hσnotinj : ¬ Function.Injective σ := fun hinj => by
    have heq2 : σ ⟨x₁, hx₁K⟩ = σ ⟨x₂, hx₂K⟩ := Subtype.ext <| by
      dsimp only [σ]
      rw [hkey ⟨x₁, hx₁K⟩ b₁ b₂ hb₁b₂ hx₁S₀, hkey ⟨x₂, hx₂K⟩ b₁ b₂ hb₁b₂ hx₂S₀]
    exact hx₁₂ (congrArg Subtype.val (hinj heq2))
  have hlt : Fintype.card ↥J.edgeSet < Fintype.card ↥Kset :=
    Fintype.card_lt_of_surjective_not_injective σ hσsurj hσnotinj
  have heq : Fintype.card ↥H₀.edgeSet = Fintype.card ↥Kset := Fintype.card_congr ψ.toEquiv
  omega

end PaperLib.PerfectGraph
