/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.MinimalNonlocalSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Consequences of minimality for an attachment path

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
Let `F` be a minimal connected set outside the hyperprism whose attachments are not local, and let
`x_A ∈ Aᵢ` and `x_B ∈ Bⱼ` with `i ≠ j` be attachments of `F`. Suppose `F` is the vertex set of a
path `f` such that `x_A`, `f` and `x_B` form a path in which `x_A` sees only the first vertex of `f`
and `x_B` sees only the last. Removing the first or last vertex of `f` leaves a proper connected
subset of `F`, which has local attachments by minimality. This file draws the consequences: which
vertices of `f` can see the `A`-sets and `B`-sets, and that no vertex of `f` sees a `C`-set when no
attachment lies there.

## Main results

* `local_attachments_diff_first`: removing the first vertex
* `local_attachments_diff_last`: removing the last vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `x_A`, `f`, `x_B` form a path where `x_A` sees only the first vertex of the nonempty list `f`
and `x_B` only the last, then `f` is a path from some `f₁` to some `fₙ` with `x_A` adjacent to `f₁`
and `x_B` adjacent to `fₙ`. -/
theorem exists_ends_of_attachment_path
    {V : Type*} {G : SimpleGraph V} {f : List V} {xA xB : V}
    (hfne : f ≠ [])
    (hfull : IsPathFrom G (xA :: (f ++ [xB])) xA xB)
    (hleft : ∀ v ∈ f, G.Adj xA v ↔ f.head? = some v)
    (hright : ∀ v ∈ f, G.Adj xB v ↔ f.getLast? = some v) :
    ∃ f₁ fn : V, IsPathFrom G f f₁ fn ∧ G.Adj xA f₁ ∧ G.Adj xB fn := by
  have h3 : 3 ≤ (xA :: (f ++ [xB])).length := by
    have := List.length_pos_of_ne_nil hfne
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  have hint := isPathFrom_interior hfull.1 h3
  have hinterior : interior (xA :: (f ++ [xB])) = f := by
    simp only [interior, List.tail_cons, List.dropLast_concat]
  rw [hinterior] at hint
  let f₁ := (xA :: (f ++ [xB]))[1]'(by omega)
  let fn := (xA :: (f ++ [xB]))[(xA :: (f ++ [xB])).length - 2]'(by omega)
  have hfpath : IsPathFrom G f f₁ fn := hint
  have hf₁mem : f₁ ∈ f := List.mem_of_mem_head? hfpath.2.1
  have hfnmem : fn ∈ f := List.mem_of_mem_getLast? hfpath.2.2
  refine ⟨f₁, fn, hfpath, (hleft f₁ hf₁mem).mpr hfpath.2.1, ?_⟩
  exact (hright fn hfnmem).mpr hfpath.2.2

/-- Any subset of a local set is local for the hyperprism. -/
theorem local_mono
    {V : Type*} {A B C : Fin 3 → Set V} {X Y : Set V}
    (hXY : X ⊆ Y) (hY : LocalForHyperprism A B C Y) : LocalForHyperprism A B C X := by
  rcases hY with h | h | h | h | h
  · exact Or.inl (hXY.trans h)
  · exact Or.inr (Or.inl (hXY.trans h))
  · exact Or.inr (Or.inr (Or.inl (hXY.trans h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hXY.trans h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hXY.trans h))))

/-- If `F` is minimal with nonlocal attachments and is the vertex set of a path `f` from `f₁` with
at least two vertices, then `F` without `f₁` has local attachments. -/
theorem local_attachments_diff_first
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B C : Fin 3 → Set V} {F : Set V}
    (hF : MinimalNonlocalConnectedSet G A B C F) {f : List V} {f₁ fn : V}
    (hf : IsPathFrom G f f₁ fn) (h2 : 2 ≤ f.length)
    (hFeq : F = {z : V | z ∈ f}) :
    LocalForHyperprism A B C (attachments G (F \ {f₁}) (hyperVerts A B C)) := by
  have hfirst : f₁ ∈ F := by rw [hFeq]; exact List.mem_of_mem_head? hf.2.1
  have hproper : F \ {f₁} ≠ F := by
    intro heq
    have : f₁ ∈ F \ {f₁} := heq.symm ▸ hfirst
    exact this.2 rfl
  have hconn : ConnectedSet G (F \ {f₁}) := by
    have htail := isPathList_tail hf.1 h2
    have hc := connectedSet_setOf_mem_of_isPathList htail
    have heq : F \ {f₁} = {z : V | z ∈ f.tail} := by
      ext z
      rw [hFeq]
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact (mem_tail_iff_of_pathFrom hf).symm
    rwa [heq]
  exact hF.local_of_ssubset (fun _ hz => hz.1) hproper hconn

/-- If `F` is minimal with nonlocal attachments and is the vertex set of a path `f` ending at `fₙ`
with at least two vertices, then `F` without `fₙ` has local attachments. -/
theorem local_attachments_diff_last
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B C : Fin 3 → Set V} {F : Set V}
    (hF : MinimalNonlocalConnectedSet G A B C F) {f : List V} {f₁ fn : V}
    (hf : IsPathFrom G f f₁ fn) (h2 : 2 ≤ f.length)
    (hFeq : F = {z : V | z ∈ f}) :
    LocalForHyperprism A B C (attachments G (F \ {fn}) (hyperVerts A B C)) := by
  have hlast : fn ∈ F := by rw [hFeq]; exact List.mem_of_mem_getLast? hf.2.2
  have hproper : F \ {fn} ≠ F := by
    intro heq
    have : fn ∈ F \ {fn} := heq.symm ▸ hlast
    exact this.2 rfl
  have hconn : ConnectedSet G (F \ {fn}) := by
    have hdrop := isPathList_dropLast hf.1 h2
    have hc := connectedSet_setOf_mem_of_isPathList hdrop
    have heq : F \ {fn} = {z : V | z ∈ f.dropLast} := by
      ext z
      rw [hFeq]
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact (mem_dropLast_iff_of_pathFrom hf).symm
    rwa [heq]
  exact hF.local_of_ssubset (fun _ hz => hz.1) hproper hconn

/-- In this setting, if the last vertex `fₙ` of `f` sees `Bⱼ`, then only the first vertex of `f` can
see `Aₖ` for `k ≠ j`. -/
theorem eq_first_of_adj_A
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B C : Fin 3 → Set V} {F : Set V}
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    {f : List V} {f₁ fn b : V} (hf : IsPathFrom G f f₁ fn) (h2 : 2 ≤ f.length)
    (hFeq : F = {z : V | z ∈ f}) {j k : Fin 3} (hkj : k ≠ j)
    (hb : b ∈ B j) (hfnb : G.Adj fn b) :
    ∀ z ∈ f, ∀ a ∈ A k, G.Adj z a → z = f₁ := by
  have hlocal := local_attachments_diff_first hF hf h2 hFeq
  have hfnF : fn ∈ F := by rw [hFeq]; exact List.mem_of_mem_getLast? hf.2.2
  have hne : fn ≠ f₁ := (isPathFrom_ends_ne hf (by
    simp only [pathLength]
    omega)).symm
  intro z hzf a ha hadj
  by_contra hz
  apply not_local_pair hH hkj ha hb
  refine local_mono ?_ hlocal
  intro v hv
  rcases hv with rfl | hv
  · exact ⟨mem_hyperVerts_iff.mpr ⟨k, Or.inl (Or.inl ha)⟩, z,
      ⟨by rw [hFeq]; exact hzf, Set.notMem_singleton_iff.mpr hz⟩, hadj.symm⟩
  · have hvb : v = b := hv
    subst v
    exact ⟨mem_hyperVerts_iff.mpr ⟨j, Or.inl (Or.inr hb)⟩, fn,
      ⟨hfnF, Set.notMem_singleton_iff.mpr hne⟩, hfnb.symm⟩

/-- In this setting, if the first vertex `f₁` of `f` sees `Aᵢ`, then only the last vertex of `f` can
see `Bₖ` for `k ≠ i`. -/
theorem eq_last_of_adj_B
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B C : Fin 3 → Set V} {F : Set V}
    (hH : IsHyperprism G A B C) (hF : MinimalNonlocalConnectedSet G A B C F)
    {f : List V} {f₁ fn a : V} (hf : IsPathFrom G f f₁ fn) (h2 : 2 ≤ f.length)
    (hFeq : F = {z : V | z ∈ f}) {i k : Fin 3} (hik : i ≠ k)
    (ha : a ∈ A i) (hf₁a : G.Adj f₁ a) :
    ∀ z ∈ f, ∀ b ∈ B k, G.Adj z b → z = fn := by
  have hlocal := local_attachments_diff_last hF hf h2 hFeq
  have hf₁F : f₁ ∈ F := by rw [hFeq]; exact List.mem_of_mem_head? hf.2.1
  have hne : f₁ ≠ fn := isPathFrom_ends_ne hf (by
    simp only [pathLength]
    omega)
  intro z hzf b hb hadj
  by_contra hz
  apply not_local_pair hH hik ha hb
  refine local_mono ?_ hlocal
  intro v hv
  rcases hv with rfl | hv
  · exact ⟨mem_hyperVerts_iff.mpr ⟨i, Or.inl (Or.inl ha)⟩, f₁,
      ⟨hf₁F, Set.notMem_singleton_iff.mpr hne⟩, hf₁a.symm⟩
  · have hvb : v = b := hv
    subst v
    exact ⟨mem_hyperVerts_iff.mpr ⟨k, Or.inl (Or.inr hb)⟩, z,
      ⟨by rw [hFeq]; exact hzf, Set.notMem_singleton_iff.mpr hz⟩, hadj.symm⟩

/-- If no attachment of `F` lies in a `C`-set, then no vertex of `f ⊆ F` is adjacent to a vertex of
a `C`-set. -/
theorem not_adj_C_of_attachments_avoid_C
    {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V} {F : Set V}
    {f : List V} (hfF : ∀ z ∈ f, z ∈ F)
    (hNoC : ∀ (m : Fin 3) (c : V),
      c ∈ attachments G F (hyperVerts A B C) → c ∉ C m) :
    ∀ z ∈ f, ∀ (m : Fin 3) (c : V), c ∈ C m → ¬ G.Adj z c := by
  intro z hzf m c hc hadj
  exact hNoC m c ⟨mem_hyperVerts_iff.mpr ⟨m, Or.inr hc⟩, z, hfF z hzf, hadj.symm⟩ hc

end PaperLib.PerfectGraph
