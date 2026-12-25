/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Balanced
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.SingleVertexBlock
import Mathlib.Tactic.TypeStar

/-!
# Loose skew partitions

If a Berge graph has a loose skew partition, then it admits a balanced skew partition. By taking
complements we may assume that some vertex `b` of `B` has no neighbour in some component `A₁` of
`A`. Let `B₁` be the anticomponent of `B` with `b ∈ B₁`. Among all skew partitions of this kind with
the same `b`, choose one with `B₁` maximal, and then with `B` minimal. If no component of `A` and no
anticomponent of `B` has only one vertex, then moving a single vertex between `A` and `B` keeps a
skew partition. So the extremal choice gives two facts. Every vertex of `B \ B₁` has a neighbour in
`A₁`, and a vertex of `A` that is complete to some other anticomponent of `B` is `B₁`-complete.
These facts let us show that the skew partition is balanced, starting from the pair `(A₁, B \ B₁)`.

## Main results

* `balancedSkewPartition_of_loose`: a loose skew partition gives a balanced one

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Let `(Bᶜ, B)` be a skew partition of a Berge graph, let `A₁` be a component of `Bᶜ` and `B₁` an
anticomponent of `B`, and let some `b ∈ B₁` have no neighbour in `A₁`. Suppose every vertex of
`B \ B₁` has a neighbour in `A₁`, and every vertex outside `B` that is complete to an anticomponent
of `B` other than `B₁` is `B₁`-complete. Then `(Bᶜ, B)` is balanced. -/
private theorem balanced_of_extremal (hG : IsBerge G) {A₁ B₁ B : Set V} {b : V}
    (hB : ¬ AnticonnectedSet G B) (hA₁ : IsComponent G Bᶜ A₁) (hB₁ : IsAnticomponent G B B₁)
    (hb : b ∈ B₁) (hbA₁ : VertexAnticomplete G b A₁) (hsee : ∀ v ∈ B \ B₁, ∃ a ∈ A₁, G.Adj v a)
    (hcomp : ∀ v ∉ B, ∀ B₂, IsAnticomponent G B B₂ → B₂ ≠ B₁ → VertexComplete G v B₂ →
      VertexComplete G v B₁) : IsBalanced G Bᶜ B := by
  have hB₁c := hB₁.complete_sdiff
  have hA₁a := hA₁.anticomplete_sdiff
  -- the pair `(A₁, B \ B₁)` is balanced because of `b`, and the other components follow
  have h₁ : IsBalanced G A₁ (B \ B₁) := balanced_of_complete_anticomplete_vertex G hG A₁ _ b
    (fun _ hx => hB₁c hb hx) hbA₁
  have h₂ : IsBalanced G (Bᶜ \ A₁) (B \ B₁) := (balanced_transfer G hG A₁ _ h₁ (Bᶜ \ A₁)
    fun x hx h => h.elim hx.2 fun h => hx.1 h.1).1 hA₁.connectedSet hsee hA₁a
  have h₃ : IsBalanced G Bᶜ (B \ B₁) := by
    simpa only [Set.union_sdiff_cancel hA₁.subset] using balanced_union_left hA₁a h₁ h₂
  -- use another anticomponent `B₂` to replace `B \ B₁` by `B₁`
  obtain ⟨B₂, hB₂, hne⟩ := exists_isComponent_ne hB B₁
  have hB₂B₁ : B₂ ⊆ B \ B₁ := fun x hx =>
    ⟨hB₂.subset hx, Set.disjoint_left.mp (hB₂.disjoint hB₁ hne) hx⟩
  have h₄ : IsBalanced G Bᶜ B₁ := IsBalanced.of_not_vertexComplete ((balanced_transfer G hG
    {v | v ∈ Bᶜ ∧ ¬ VertexComplete G v B₁} B₂ (h₃.mono (fun _ hx => hx.1) hB₂B₁) B₁
    fun x hx h => h.elim (fun h => h.1 (hB₁.subset hx)) fun h => (hB₂B₁ h).2 hx).2 hB₂.connectedSet
    (fun v hv h => hv.2 (hcomp v hv.1 B₂ hB₂ hne h)) fun x hx y hy => (hB₁c hy (hB₂B₁ hx)).symm)
  simpa only [Set.union_sdiff_cancel hB₁.subset] using balanced_union_right hB₁c h₄ h₃

/-- Let `G` be Berge with a skew partition `(A, B)`. If some `b ∈ B` has no neighbour in some
component of `A`, then `G` admits a balanced skew partition. -/
private theorem balancedSkewPartition_of_anticomplete_component (hG : IsBerge G) {A B C : Set V}
    (hAB : IsSkewPartition G A B) {b : V} (hb : b ∈ B) (hC : IsComponent G A C)
    (hbC : VertexAnticomplete G b C) : AdmitsBalancedSkewPartition G := by
  by_contra hcon
  let P : Set V → Set V → Prop := fun B₁ B => b ∈ B₁ ∧ IsSkewPartition G Bᶜ B ∧
    IsAnticomponent G B B₁ ∧ ∃ A₁, IsComponent G Bᶜ A₁ ∧ VertexAnticomplete G b A₁
  obtain ⟨B₀, hB₀, hbB₀⟩ := exists_isComponent_mem Gᶜ B hb
  obtain rfl : A = Bᶜ := hAB.isCompl.eq_compl
  obtain ⟨B₁, -, ⟨B', hB'⟩, hmax⟩ := exists_maximal_ge_of_wellFoundedGT (fun B₁ => ∃ B, P B₁ B) B₀
    ⟨B, hbB₀, hAB, hB₀, C, hC, hbC⟩
  obtain ⟨B, -, ⟨hbB₁, hAB, hB₁, A₁, hA₁, hbA₁⟩, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT (P B₁) B' hB'
  -- by statement 4.1, components and anticomponents have at least two vertices
  have hntA : ∀ C, IsComponent G Bᶜ C → C.Nontrivial := fun C hC => Set.not_subsingleton_iff.mp
    fun h => h.eq_empty_or_singleton.elim
      (nonempty_of_isComponent (nonempty_of_not_connected hAB.not_connectedSet) hC).ne_empty
      fun ⟨a, ha⟩ => hcon (balancedSkewPartition_of_singleton_part G hG _ B hAB
        (Or.inl ⟨C, hC, a, ha⟩))
  have hntB : ∀ C, IsAnticomponent G B C → C.Nontrivial := fun C hC => Set.not_subsingleton_iff.mp
    fun h => h.eq_empty_or_singleton.elim
      (nonempty_of_isComponent (nonempty_of_not_connected hAB.not_anticonnectedSet) hC).ne_empty
      fun ⟨a, ha⟩ => hcon (balancedSkewPartition_of_singleton_part G hG _ B hAB
        (Or.inr ⟨C, hC, a, ha⟩))
  refine hcon ⟨Bᶜ, B, hAB,
    balanced_of_extremal hG hAB.not_anticonnectedSet hA₁ hB₁ hbB₁ hbA₁ ?_ ?_⟩
  · -- otherwise move `v` out of `B`, which contradicts the choice of `B`
    rintro v ⟨hv, hvB₁⟩
    by_contra! h
    obtain ⟨B₂, hB₂, hvB₂⟩ := exists_isComponent_mem Gᶜ B hv
    obtain ⟨w, hw, hwv⟩ := (hntB B₂ hB₂).exists_ne v
    have hwB₁ : w ∉ B₁ := Set.disjoint_left.mp
      (hB₂.disjoint hB₁ fun h => hvB₁ (h ▸ hvB₂)) hw
    have hA₁' : IsComponent G (B \ {v})ᶜ A₁ := by
      rw [show (B \ {v})ᶜ = insert v Bᶜ by ext; simp; tauto]
      exact hA₁.insert (hntA A₁ hA₁).nonempty h
    have hB₁' : IsAnticomponent G (B \ {v}) B₁ :=
      hB₁.of_subset (fun x hx => ⟨hB₁.subset hx, fun h => hvB₁ ((h : x = v) ▸ hx)⟩) Set.sdiff_subset
    exact (hmin (y := B \ {v}) ⟨hbB₁, ⟨isCompl_compl.symm,
      hA₁'.not_connectedSet fun h => hA₁.subset (h ▸ fun h => h.2 rfl : v ∈ A₁) hv,
      hB₁'.not_connectedSet fun h => hwB₁ (h ▸ ⟨hB₂.subset hw, hwv⟩)⟩, hB₁', A₁, hA₁', hbA₁⟩
      Set.sdiff_subset hv).2 rfl
  · -- otherwise move `v` into `B`, which contradicts the choice of `B₁`
    intro v hv B₂ hB₂ hne hvB₂
    by_contra h
    obtain ⟨C, hC, hsub⟩ := ConnectedSet.exists_isComponent_superset (G := Gᶜ) (A := insert v B)
      (AnticonnectedSet.union_singleton hB₁.connectedSet h)
      (Set.union_subset (hB₁.subset.trans (Set.subset_insert v B)) (by simp))
    obtain ⟨z, hz, hzv⟩ := (hntA A₁ hA₁).exists_ne v
    obtain ⟨A₂, hA₂, hA₂ne⟩ := exists_isComponent_ne hAB.not_connectedSet A₁
    obtain ⟨y, hy, hyv⟩ := (hntA A₂ hA₂).exists_ne v
    have hcompl : ∀ x ∉ B, x ≠ v → x ∈ (insert v B)ᶜ := fun x hx hxv h => h.elim hxv hx
    obtain ⟨D, hD, hzD⟩ := exists_isComponent_mem G (insert v B)ᶜ (hcompl z (hA₁.subset hz) hzv)
    have hDA₁ : D ⊆ A₁ := hA₁.subset_of_connectedSet_of_mem hD.connectedSet
      (hD.subset.trans (Set.compl_subset_compl.mpr (Set.subset_insert v B))) hzD hz
    have hyD : y ∉ D := fun h =>
      Set.disjoint_left.mp (hA₂.disjoint hA₁ hA₂ne) hy (hDA₁ h)
    have hB₂' : IsAnticomponent G (insert v B) B₂ :=
      hB₂.insert (hntB B₂ hB₂).nonempty fun x hx h => h.2 (hvB₂ x hx)
    exact hv (hB₁.subset (hmax (y := C) ⟨insert v B, hsub (Or.inl hbB₁), ⟨isCompl_compl.symm,
      hD.not_connectedSet fun h => hyD (h ▸ hcompl y (hA₂.subset hy) hyv),
      hB₂'.not_connectedSet fun h => hv (hB₂.subset (h ▸ Set.mem_insert v B : v ∈ B₂))⟩, hC, D, hD,
      fun x hx => hbA₁ x (hDA₁ hx)⟩ (Set.subset_union_left.trans hsub) (hsub (Or.inr rfl))))

/-- If a Berge graph admits a loose skew partition, then it admits a balanced skew partition. This
is statement 4.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_loose (hG : IsBerge G) {A B : Set V}
    (hAB : IsLooseSkewPartition G A B) : AdmitsBalancedSkewPartition G := by
  obtain ⟨hAB, ⟨b, hb, A', hA', h⟩ | ⟨a, ha, B', hB', h⟩⟩ := hAB
  · exact balancedSkewPartition_of_anticomplete_component hG hAB hb hA' h
  · exact admitsBalancedSkewPartition_compl.mp (balancedSkewPartition_of_anticomplete_component
      hG.compl (isSkewPartition_compl.mpr hAB) ha hB' fun x hx hadj => hadj.2 (h x hx))

end PaperLib.PerfectGraph
