/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.DegenerateAppearances.Reduction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.NotLoose
import Mathlib.Tactic.TypeStar

/-!
# Local and resolving vertices both occur

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and with at least eight vertices. Let `L = (S, T)` be a
maximal striation, and split the vertices off `L` into a set `M` of vertices whose neighbours in
`V(L)` are local and a set `N` of vertices whose neighbours in `V(L)` resolve `L`. Suppose every
vertex of `N` is complete to the strips and no vertex of `M` has a neighbour on an antistrip. This
file treats the case where `M` and `N` are both nonempty. Let `M₁` be a component of `M` and `N₁` an
anticomponent of `N`, with a nonedge between them. By the connected set theorem for striations, the
attachments of `M₁` are local, and since they miss the antistrips they lie in one strip `Sᵢ`. Every
vertex of `Sᵢ` is complete to `N₁`, so `M₁` together with the vertices outside `M₁ ∪ N₁ ∪ V(Sᵢ)`,
against `N₁ ∪ V(Sᵢ)`, is a skew partition. It gives a balanced skew partition.

## Main results

* `attachments_in_one_strip`: the attachments of a component lie in one strip
* `doubleSplitOutcome_of_component_nonedge`: the outcome from a nonedge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a maximal striation. Let `M ∪ N` be
the set of vertices off it, where every vertex of `M` has local neighbours in the striation and no
neighbour on an antistrip. Then the attachments of each component of `M` lie in one strip. -/
theorem attachments_in_one_strip [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {M N : Set V}
    (hG : IsBerge Gx)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gx.induce K'),
      IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gxᶜ.induce K'),
      IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ)
    (hmax : MaximalStriation Gx S T)
    (hpart : M ∪ N = (striationVertices S T)ᶜ)
    (hMloc : ∀ v ∈ M, LocalForStriation Gx S T (Gx.neighborSet v ∩ striationVertices S T))
    (hbal2 : ∀ f ∈ M, ∀ u ∈ (⋃ j : Fin n, stripVertices (T j)), ¬ Gx.Adj f u)
    {M₁ : Set V} (hM₁ : IsComponent Gx M M₁) :
    ∃ i₀ : Fin m, attachments Gx M₁ (striationVertices S T) ⊆ stripVertices (S i₀) := by
  have := Fintype.ofFinite V
  classical
  -- `M₁ ⊆ M ⊆ V(G) \ V(L)`
  have hsub : M₁ ⊆ (striationVertices S T)ᶜ := by
    intro v hv
    have : v ∈ M ∪ N := Set.mem_union_left _ (hM₁.1 hv)
    exact hpart ▸ this
  have hloc : LocalForStriation Gx S T (attachments Gx M₁ (striationVertices S T)) :=
    localForStriation_attachments_of_connected Gx hG hnoenl hnoover hnoovercompl m n S
        T hmax
      M₁ hsub hM₁.2.1 (fun f hf => hMloc f (hM₁.1 hf))
  have hinS : attachments Gx M₁ (striationVertices S T) ⊆ (⋃ i : Fin m, stripVertices (S i)) := by
    rintro v ⟨hvL, f, hf, hadj⟩
    rcases hvL with h | h
    · exact h
    · exact absurd hadj.symm (hbal2 f (hM₁.1 hf) v h)
  by_cases hex : ∃ i : Fin m,
      (attachments Gx M₁ (striationVertices S T) ∩ stripVertices (S i)).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨i₀, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hinS hv)
    have : i = i₀ := hloc.1 i i₀ ⟨v, hv, hi⟩ hi₀
    exact this ▸ hi
  · push Not at hex
    obtain ⟨-, -, -, -, -, -, -, hm2, -⟩ := hmax.1
    refine ⟨⟨0, by omega⟩, fun v hv => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hinS hv)
    have hmem := Set.mem_inter hv hi
    rw [hex i] at hmem
    exact hmem.elim

omit [Fintype V] [DecidableEq V] in
/-- Every strip has a nonempty vertex set. -/
private theorem stripVertices_nonempty {Gy : SimpleGraph V} {S₀ : Set V × Set V × Set V}
    (h : IsStrip Gy S₀) : (stripVertices S₀).Nonempty := by
  obtain ⟨Aa, Cc, Bb⟩ := S₀
  obtain ⟨-, -, -, ⟨a, ha⟩, -⟩ := h
  exact ⟨a, Or.inl (Or.inl ha)⟩

omit [DecidableEq V] [Fintype V] in
/-- A component `M₁` of `M` whose attachments lie in one strip `S i₀` and an anticomponent `N₁` of
`N` (where `N` is complete to all strips) yield a loose skew partition. -/
private theorem admitsLooseSkewPartition_of_strip_attachments [Finite V] {Gx : SimpleGraph V}
    {m n : ℕ} {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {M N M₁ N₁ : Set V} (hL : IsStriation Gx S T)
    (hpart : M ∪ N = (striationVertices S T)ᶜ) (hdisj : Disjoint M N)
    (hbal1 : ∀ f ∈ N, ∀ u ∈ (⋃ i : Fin m, stripVertices (S i)), Gx.Adj f u)
    (hM₁ : IsComponent Gx M M₁) (hM₁ne : M₁.Nonempty)
    (hN₁ : IsAnticomponent Gx N N₁) (hN₁ne : N₁.Nonempty)
    {i₀ : Fin m} (hi₀ : attachments Gx M₁ (striationVertices S T) ⊆ stripVertices (S i₀)) :
    AdmitsLooseSkewPartition Gx := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hSstrip, -, hSdisj_all, -, -, -, -, hm2, -⟩ := hL
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin m, i₁ ≠ i₀ := by
    by_cases h : i₀ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun he => h he.symm⟩
  have hMnotL : ∀ v ∈ M, v ∉ striationVertices S T :=
    fun _ hv => hpart.subset (Set.mem_union_left _ hv)
  have hNnotL : ∀ v ∈ N, v ∉ striationVertices S T :=
    fun _ hv => hpart.subset (Set.mem_union_right _ hv)
  have hcover : ∀ v : V, v ∈ striationVertices S T ∨ v ∈ M ∨ v ∈ N := fun v =>
    if hv : v ∈ striationVertices S T then Or.inl hv else Or.inr (hpart.symm.subset hv)
  have hSsubL : ∀ (i : Fin m), ∀ x ∈ stripVertices (S i), x ∈ striationVertices S T :=
    fun i _ hx => Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hx⟩)
  have hSdisj : Disjoint (stripVertices (S i₁)) (stripVertices (S i₀)) := hSdisj_all i₁ i₀ hi₁
  obtain ⟨w, hw⟩ := stripVertices_nonempty (hSstrip i₁)
  obtain ⟨s₀, hs₀⟩ := stripVertices_nonempty (hSstrip i₀)
  have hScompl : ∀ (i : Fin m), ∀ x ∈ stripVertices (S i), VertexComplete Gx x N₁ :=
    fun i x hx f hf => (hbal1 f (hN₁.1 hf) x (Set.mem_iUnion.mpr ⟨i, hx⟩)).symm
  have hnoattach : ∀ x ∈ stripVertices (S i₁), ∀ y ∈ M₁, ¬ Gx.Adj x y := fun x hx y hy hadj =>
    Set.disjoint_left.mp hSdisj hx (hi₀ ⟨hSsubL i₁ x hx, y, hy, hadj⟩)
  let Cut : Set V :=
    N₁ ∪ (stripVertices (S i₀) ∪
      {x : V | x ∉ M₁ ∧ VertexComplete Gx x N₁ ∧ ∃ y ∈ M₁, Gx.Adj x y})
  have hCutC : ∀ x ∈ Cut, x ∉ N₁ → VertexComplete Gx x N₁ := by
    rintro x (h | h | h) hxN₁
    exacts [absurd h hxN₁, hScompl i₀ x h, h.2.1]
  have hCutsplit : Cut = N₁ ∪ (Cut \ N₁) := (Set.union_sdiff_cancel Set.subset_union_left).symm
  have hCutanti : Gxᶜ.IsAntiCompleteBetween N₁ (Cut \ N₁) := fun x hx y hy hadj =>
    ((SimpleGraph.compl_adj Gx x y).mp hadj).2 ((hCutC y hy.1 hy.2) x hx).symm
  have hs₀Cut : s₀ ∈ Cut \ N₁ :=
    ⟨Or.inr (Or.inl hs₀), fun h => hNnotL s₀ (hN₁.1 h) (hSsubL i₀ s₀ hs₀)⟩
  have hBnotanti : ¬ AnticonnectedSet Gx Cut :=
    not_connectedSet_of_anticomplete_split hCutsplit hN₁ne ⟨s₀, hs₀Cut⟩
      (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha) hCutanti
  have hM₁subA : M₁ ⊆ Cutᶜ := by
    rintro x hx (h | h | h)
    · exact Set.disjoint_left.mp hdisj (hM₁.1 hx) (hN₁.1 h)
    · exact hMnotL x (hM₁.1 hx) (hSsubL i₀ x h)
    · exact h.1 hx
  have hwA : w ∈ Cutᶜ := by
    rintro (h | h | ⟨-, -, y, hy, hadj⟩)
    · exact hNnotL w (hN₁.1 h) (hSsubL i₁ w hw)
    · exact Set.disjoint_left.mp hSdisj hw h
    · exact hnoattach w hw y hy hadj
  have hantiA : Gx.IsAntiCompleteBetween M₁ (Cutᶜ \ M₁) := by
    rintro x hx y ⟨hyCut, hyM₁⟩ hadj
    rcases hcover y with hyL | hyM | hyN
    · exact hyCut (Or.inr (Or.inl (hi₀ ⟨hyL, x, hx, hadj.symm⟩)))
    · obtain ⟨D, hD, hyD⟩ := exists_isComponent_mem Gx M hyM
      exact anticomplete_of_isComponent Gx hM₁ hD (fun he => hyM₁ (he ▸ hyD)) hx hyD hadj
    · by_cases hyN₁ : y ∈ N₁
      · exact hyCut (Or.inl hyN₁)
      · exact hyCut (Or.inr (Or.inr
          ⟨hyM₁, vertexComplete_of_notMem_anticomponent hN₁ hyN hyN₁, x, hx, hadj.symm⟩))
  have hAnotconn : ¬ ConnectedSet Gx Cutᶜ :=
    not_connectedSet_of_anticomplete_split (Set.union_sdiff_cancel hM₁subA).symm hM₁ne
      ⟨w, hwA, fun h => hMnotL w (hM₁.1 h) (hSsubL i₁ w hw)⟩
      (Set.disjoint_left.mpr fun _ ha hb => hb.2 ha) hantiA
  have hskew : IsSkewPartition Gx Cutᶜ Cut :=
    ⟨Set.compl_union_self Cut, disjoint_compl_left, hAnotconn, hBnotanti⟩
  have hN₁anticomp : IsAnticomponent Gx Cut N₁ :=
    isComponent_of_split (isComponent_self hN₁.2.1) hN₁ne hCutsplit hCutanti
  exact ⟨Cutᶜ, Cut, hskew, Or.inr ⟨w, hwA, N₁, hN₁anticomp, hScompl i₁ w hw⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and with at least eight vertices. Let `L = (S, T)` be a
maximal striation, and split the vertices off `L` into a set `M` of vertices whose neighbours in
`V(L)` are local and a set `N` of vertices whose neighbours in `V(L)` resolve `L`. Suppose every
vertex of `N` is complete to the strips and no vertex of `M` has a neighbour on an antistrip. If a
component of `M` and an anticomponent of `N` have a nonedge between them, then `DoubleSplitOutcome`
holds. -/
theorem doubleSplitOutcome_of_component_nonedge [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {M N : Set V}
    (hG : IsBerge Gx)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gx.induce K'),
      IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gxᶜ.induce K'),
      IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ)
    (hmax : MaximalStriation Gx S T)
    (hpart : M ∪ N = (striationVertices S T)ᶜ)
    (hdisj : Disjoint M N)
    (hMloc : ∀ v ∈ M, LocalForStriation Gx S T (Gx.neighborSet v ∩ striationVertices S T))
    (hbal1 : ∀ f ∈ N, ∀ u ∈ (⋃ i : Fin m, stripVertices (S i)), Gx.Adj f u)
    (hbal2 : ∀ f ∈ M, ∀ u ∈ (⋃ j : Fin n, stripVertices (T j)), ¬ Gx.Adj f u)
    {M₁ N₁ : Set V} (hM₁ : IsComponent Gx M M₁) (hN₁ : IsAnticomponent Gx N N₁)
    (hnonedge : ∃ u ∈ M₁, ∃ f ∈ N₁, ¬ Gx.Adj u f) :
    DoubleSplitOutcome Gx := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨u₀, hu₀, f₀, hf₀, -⟩ := hnonedge
  obtain ⟨i₀, hi₀⟩ :=
    attachments_in_one_strip hG hnoenl hnoover hnoovercompl hmax hpart hMloc hbal2 hM₁
  exact Or.inr (Or.inl (balancedSkewPartition_of_loose Gx hG
    (admitsLooseSkewPartition_of_strip_attachments hmax.1 hpart hdisj hbal1
      hM₁ ⟨u₀, hu₀⟩ hN₁ ⟨f₀, hf₀⟩ hi₀)))

end PaperLib.PerfectGraph
