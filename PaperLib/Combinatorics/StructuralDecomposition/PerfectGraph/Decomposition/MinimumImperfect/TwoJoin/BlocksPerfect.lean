/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ShortestPathBetweenSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.TwoJoin.MarkerPalette
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.TwoJoin.MarkerPathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.MinimumImperfect.TwoJoin.PaletteRelabeling
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Perfection across a 2-join

Let `(X₁, X₂)` be a 2-join of a graph with special sets `A₁, B₁ ⊆ X₁` and `A₂, B₂ ⊆ X₂`. Each block
keeps one side and replaces the other side by a shortest path between its two special sets. This
file shows that the graph is perfect if and only if both blocks are perfect. This result of
Cornuéjols and Cunningham is used to show that a minimum imperfect graph has no proper 2-join.

## Main results

* `isPerfect_iff_blocks_isPerfect`: perfection of the graph and of its blocks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. Cornuéjols, W. H. Cunningham, *Compositions for perfect graphs*, Discrete Math. 55 (1985)
  245–254, doi:10.1016/S0012-365X(85)80001-7
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Heredity -/

/-- A one-vertex clique shows a nonempty set has positive clique number. -/
private theorem one_le_cliqueNum_of_mem {W : Type*} [Finite W]
    (K : SimpleGraph W) {Z : Set W} {x : W} (hx : x ∈ Z) :
    1 ≤ (K.induce Z).cliqueNum := by
  have := Fintype.ofFinite W
  classical
  have := card_le_cliqueNum_induce K (K := ({x} : Finset W))
    (by simpa using hx) (by simp)
  simpa using this

/-- The default side colouring, when no palette control is needed. -/
private theorem side_coloring {W : Type*} [Finite W]
    (K : SimpleGraph W) (Y T S : Set W) (hTY : T ⊆ Y) (hTS : T ⊆ S) (n : ℕ)
    (hblock : (K.induce Y).IsPerfect)
    (hn : (K.induce S).cliqueNum ≤ n) :
    Nonempty ((K.induce T).Coloring (Fin n)) := by
  have := Fintype.ofFinite W
  classical
  have : Fintype ↥T := Fintype.ofFinite ↥T
  have hp : (K.induce T).IsPerfect := isPerfect_induce_of_subset K hTY hblock
  have hc : (K.induce T).Colorable ((K.induce T).cliqueNum) :=
    colorable_cliqueNum_of_isPerfect _ hp
  exact hc.mono (le_trans (cliqueNum_induce_mono K hTS) hn)

/-! ### The local attachment clique inequality -/

/-- Two complete-to-each-other attachment cliques on opposite sides combine. -/
private theorem attach_sum_le {V : Type*} [Finite V] (F : SimpleGraph V)
    (X₁ X₂ C₁ C₂ S : Set V) (hsides : Disjoint X₁ X₂)
    (hC₁ : C₁ ⊆ X₁) (hC₂ : C₂ ⊆ X₂)
    (hcomplete : ∀ u ∈ C₁, ∀ v ∈ C₂, F.Adj u v) :
    (F.induce (C₁ ∩ S)).cliqueNum + (F.induce (C₂ ∩ S)).cliqueNum
      ≤ (F.induce S).cliqueNum := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨K₁, hK₁sub, hK₁cl, hK₁card⟩ := exists_clique_card_eq_cliqueNum F (C₁ ∩ S)
  obtain ⟨K₂, hK₂sub, hK₂cl, hK₂card⟩ := exists_clique_card_eq_cliqueNum F (C₂ ∩ S)
  have hmem₁ : ∀ x ∈ K₁, x ∈ C₁ ∧ x ∈ S := fun x hx => hK₁sub (by simpa using hx)
  have hmem₂ : ∀ x ∈ K₂, x ∈ C₂ ∧ x ∈ S := fun x hx => hK₂sub (by simpa using hx)
  have hdisjK : Disjoint K₁ K₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp hsides (hC₁ (hmem₁ x hx1).1) (hC₂ (hmem₂ x hx2).1)
  have hsub : (↑(K₁ ∪ K₂) : Set V) ⊆ S := by
    intro x hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx
    rcases hx with hx | hx
    · exact (hmem₁ x hx).2
    · exact (hmem₂ x hx).2
  have hclique : F.IsClique (↑(K₁ ∪ K₂) : Set V) := by
    intro u hu v hv huv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hK₁cl (by simpa using hu) (by simpa using hv) huv
    · exact hcomplete u (hmem₁ u hu).1 v (hmem₂ v hv).1
    · exact (hcomplete v (hmem₁ v hv).1 u (hmem₂ u hu).1).symm
    · exact hK₂cl (by simpa using hu) (by simpa using hv) huv
  have hle := card_le_cliqueNum_induce F hsub hclique
  rw [Finset.card_union_of_disjoint hdisjK, hK₁card, hK₂card] at hle
  exact hle

/-! ### The clique bound for one marker block -/

/-- A path contains no triangle. -/
private theorem path_no_triangle {V : Type*} {F : SimpleGraph V} {Q : List V}
    (hQ : IsPathList F Q) {x y z : V} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q)
    (hxy : F.Adj x y) (hxz : F.Adj x z) (hyz : F.Adj y z) : False := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
  subst hix
  subst hjy
  subst hkz
  have h1 := (path_adj_iff hQ hi hj).mp hxy
  have h2 := (path_adj_iff hQ hi hk).mp hxz
  have h3 := (path_adj_iff hQ hj hk).mp hyz
  omega

/-- A clique contained in a path `Q` has at most two vertices. -/
private lemma clique_card_le_two_of_path {V : Type*} {F : SimpleGraph V} {Q : List V}
    (hQ : IsPathList F Q) {M : Finset V} (hMQ : ∀ m ∈ M, m ∈ Q) (hMcl : F.IsClique (↑M : Set V)) :
    M.card ≤ 2 := by
  classical
  by_contra hcon
  obtain ⟨u, hu, hucard⟩ := Finset.exists_subset_card_eq (show 3 ≤ M.card by omega)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hucard
  have hxM : x ∈ M := hu (by simp)
  have hyM : y ∈ M := hu (by simp)
  have hzM : z ∈ M := hu (by simp)
  exact path_no_triangle hQ (hMQ x hxM) (hMQ y hyM) (hMQ z hzM)
    (hMcl hxM hyM hxy) (hMcl hxM hzM hxz) (hMcl hyM hzM hyz)

/-- When a clique splits into one marker vertex `m` and a side clique `D ⊆ S`, `1 + D.card ≤ n`. -/
private lemma one_add_card_le_of_single_marker {V : Type*} [Finite V] {F : SimpleGraph V}
    {A B A' B' S : Set V} {n : ℕ} {a' b' m : V} (hab' : a' ≠ b')
    {D : Finset V} (hDcl : F.IsClique (↑D : Set V)) (hDS : ∀ d ∈ D, d ∈ S)
    (hDsub : ∀ d ∈ D, (m = a' ∧ d ∈ A) ∨ (m = b' ∧ d ∈ B))
    (hαsum : (F.induce (A ∩ S)).cliqueNum + (F.induce (A' ∩ S)).cliqueNum ≤ n)
    (hβsum : (F.induce (B ∩ S)).cliqueNum + (F.induce (B' ∩ S)).cliqueNum ≤ n)
    (hα' : 1 ≤ (F.induce (A' ∩ S)).cliqueNum) (hβ' : 1 ≤ (F.induce (B' ∩ S)).cliqueNum) :
    1 + D.card ≤ n := by
  by_cases hDempty : D = ∅
  · rw [hDempty]; simp only [Finset.card_empty, add_zero]; omega
  · obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hDempty
    rcases hDsub d₀ hd₀ with ⟨hma, -⟩ | ⟨hmb, -⟩
    · have hDA : (↑D : Set V) ⊆ A ∩ S := fun d hd => by
        rcases hDsub d hd with ⟨-, hdA⟩ | ⟨hmb, -⟩
        · exact ⟨hdA, hDS d hd⟩
        · exact absurd (hma ▸ hmb : a' = b') hab'
      have := card_le_cliqueNum_induce F hDA hDcl; omega
    · have hDB : (↑D : Set V) ⊆ B ∩ S := fun d hd => by
        rcases hDsub d hd with ⟨hma, -⟩ | ⟨-, hdB⟩
        · exact absurd (hma ▸ hmb : a' = b') hab'
        · exact ⟨hdB, hDS d hd⟩
      have := card_le_cliqueNum_induce F hDB hDcl; omega

/-- The clique number of the block `(X ∩ S) ∪ V(Q)` is at most `n` when both cross-edge types are
active. -/
private theorem block_cliqueNum_le {V : Type*} [Finite V] (F : SimpleGraph V)
    (X Y A B A' B' S : Set V) (n : ℕ)
    (hAB : Disjoint A B)
    (hcross : ∀ u ∈ X, ∀ v ∈ Y, F.Adj u v ↔ (u ∈ A ∧ v ∈ A') ∨ (u ∈ B ∧ v ∈ B'))
    (Q : List V) (a' b' : V)
    (hQ : IsPathFrom F Q a' b') (hQY : ∀ v ∈ Q, v ∈ Y)
    (hAmem : ∀ x ∈ Q, x ∈ A' ↔ x = a') (hBmem : ∀ x ∈ Q, x ∈ B' ↔ x = b')
    (hab' : a' ≠ b')
    (hαsum : (F.induce (A ∩ S)).cliqueNum + (F.induce (A' ∩ S)).cliqueNum ≤ n)
    (hβsum : (F.induce (B ∩ S)).cliqueNum + (F.induce (B' ∩ S)).cliqueNum ≤ n)
    (hα : 1 ≤ (F.induce (A ∩ S)).cliqueNum)
    (hα' : 1 ≤ (F.induce (A' ∩ S)).cliqueNum)
    (hβ' : 1 ≤ (F.induce (B' ∩ S)).cliqueNum)
    (hSn : (F.induce S).cliqueNum ≤ n) :
    (F.induce ((X ∩ S) ∪ {v : V | v ∈ Q})).cliqueNum ≤ n := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨C, hCsub, hCcl, hCcard⟩ :=
    exists_clique_card_eq_cliqueNum F ((X ∩ S) ∪ {v : V | v ∈ Q})
  rw [← hCcard]
  set M : Finset V := C.filter (fun x => x ∈ Q) with hM
  set D : Finset V := C.filter (fun x => ¬ (x ∈ Q)) with hD
  have hsplit : M.card + D.card = C.card := by
    rw [hM, hD]; exact Finset.card_filter_add_card_filter_not _
  have hDmem : ∀ d ∈ D, d ∈ X ∧ d ∈ S ∧ d ∉ Q := fun d hd => by
    rw [hD, Finset.mem_filter] at hd
    rcases hCsub hd.1 with hd' | hd'
    · exact ⟨hd'.1, hd'.2, hd.2⟩
    · exact absurd hd' hd.2
  have hMmem : ∀ m ∈ M, m ∈ C ∧ m ∈ Q := fun m hm => by rw [hM, Finset.mem_filter] at hm; exact hm
  have hDcl : F.IsClique (↑D : Set V) := hCcl.subset fun x hx => (Finset.mem_filter.mp hx).1
  have hM2 : M.card ≤ 2 := clique_card_le_two_of_path hQ.isPathList
    (fun m hm => (hMmem m hm).2) (hCcl.subset fun m hm => (hMmem m hm).1)
  have hlink : ∀ d ∈ D, ∀ m ∈ M, (m = a' ∧ d ∈ A) ∨ (m = b' ∧ d ∈ B) := by
    intro d hd m hm
    obtain ⟨hdX, _, hdQ⟩ := hDmem d hd
    obtain ⟨hmC, hmQ⟩ := hMmem m hm
    have hadj : F.Adj d m := hCcl (Finset.mem_filter.mp hd).1 hmC (fun h => hdQ (h ▸ hmQ))
    rcases (hcross d hdX m (hQY m hmQ)).mp hadj with ⟨hdA, hmA⟩ | ⟨hdB, hmB⟩
    · exact Or.inl ⟨(hAmem m hmQ).mp hmA, hdA⟩
    · exact Or.inr ⟨(hBmem m hmQ).mp hmB, hdB⟩
  have hcases : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hCS : (↑C : Set V) ⊆ S := fun x hx => by
      have hxD : x ∈ D := Finset.mem_filter.mpr ⟨hx, fun hxQ => by
        have : x ∈ M := Finset.mem_filter.mpr ⟨hx, hxQ⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty x this⟩
      exact (hDmem x hxD).2.1
    exact le_trans (card_le_cliqueNum_induce F hCS hCcl) hSn
  · obtain ⟨m, hMeq⟩ := Finset.card_eq_one.mp h1
    have hle := one_add_card_le_of_single_marker hab' hDcl (fun d hd => (hDmem d hd).2.1)
      (fun d hd => hlink d hd m (by rw [hMeq]; simp)) hαsum hβsum hα' hβ'
    omega
  · obtain ⟨m₁, m₂, hm12, hMeq⟩ := Finset.card_eq_two.mp h2
    have hDempty : D = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨d, hd⟩
      rcases hlink d hd m₁ (by rw [hMeq]; simp) with ⟨h1a, hdA⟩ | ⟨h1b, hdB⟩ <;>
        rcases hlink d hd m₂ (by rw [hMeq]; simp) with ⟨h2a, hdA'⟩ | ⟨h2b, hdB'⟩
      · exact hm12 (h1a.trans h2a.symm)
      · exact Set.disjoint_left.mp hAB hdA hdB'
      · exact Set.disjoint_left.mp hAB hdA' hdB
      · exact hm12 (h1b.trans h2b.symm)
    rw [hDempty] at hsplit; simp only [Finset.card_empty, add_zero] at hsplit; omega

/-! ### Gluing the two side colourings -/

private theorem glue_colorings {V : Type*} [Finite V]
    (F : SimpleGraph V) (X₁ X₂ A₁ B₁ A₂ B₂ S : Set V) (n : ℕ)
    (hpartition : X₁ ∪ X₂ = Set.univ)
    (hcross : ∀ u ∈ X₁, ∀ v ∈ X₂,
      F.Adj u v ↔ (u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂))
    (col₁ : (F.induce (X₁ ∩ S)).Coloring (Fin n))
    (col₂ : (F.induce (X₂ ∩ S)).Coloring (Fin n))
    (hA : Disjoint (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ A₁})
                   (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ A₂}))
    (hB : Disjoint (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ B₁})
                   (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ B₂})) :
    (F.induce S).Colorable n := by
  have := Fintype.ofFinite V
  classical
  have hmem : ∀ x : V, x ∉ X₁ → x ∈ X₂ := by
    intro x hx
    have hu : x ∈ X₁ ∪ X₂ := by rw [hpartition]; trivial
    rcases hu with h | h
    · exact absurd h hx
    · exact h
  refine ⟨SimpleGraph.Coloring.mk
    (fun v : ↥S => if h : (v : V) ∈ X₁ then col₁ ⟨(v : V), ⟨h, v.2⟩⟩
      else col₂ ⟨(v : V), ⟨hmem (v : V) h, v.2⟩⟩) ?_⟩
  intro u v huv
  have hadj : F.Adj (u : V) (v : V) := huv
  by_cases hu : (u : V) ∈ X₁ <;> by_cases hv : (v : V) ∈ X₁
  · simp only [dite_eq_left hu, dite_eq_left hv]
    exact col₁.valid hadj
  · simp only [dite_eq_left hu, dite_eq_right hv]
    intro hcol
    rcases (hcross _ hu _ (hmem _ hv)).mp hadj with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
    · exact Set.disjoint_left.mp hA ⟨⟨(u : V), ⟨hu, u.2⟩⟩, huA, rfl⟩
        ⟨⟨(v : V), ⟨hmem _ hv, v.2⟩⟩, hvA, hcol.symm⟩
    · exact Set.disjoint_left.mp hB ⟨⟨(u : V), ⟨hu, u.2⟩⟩, huB, rfl⟩
        ⟨⟨(v : V), ⟨hmem _ hv, v.2⟩⟩, hvB, hcol.symm⟩
  · simp only [dite_eq_right hu, dite_eq_left hv]
    intro hcol
    rcases (hcross _ hv _ (hmem _ hu)).mp hadj.symm with ⟨hvA, huA⟩ | ⟨hvB, huB⟩
    · exact Set.disjoint_left.mp hA ⟨⟨(v : V), ⟨hv, v.2⟩⟩, hvA, rfl⟩
        ⟨⟨(u : V), ⟨hmem _ hu, u.2⟩⟩, huA, hcol⟩
    · exact Set.disjoint_left.mp hB ⟨⟨(v : V), ⟨hv, v.2⟩⟩, hvB, rfl⟩
        ⟨⟨(u : V), ⟨hmem _ hu, u.2⟩⟩, huB, hcol⟩
  · simp only [dite_eq_right hu, dite_eq_right hv]
    exact col₂.valid hadj

/-- Post-composing a colouring with a permutation of the palette. -/
private def recolor {V : Type*} {G : SimpleGraph V} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (c : G.Coloring (Fin n)) : G.Coloring (Fin n) :=
  SimpleGraph.Coloring.mk (fun v => σ (c v)) (by
    intro u v huv h
    exact c.valid huv (σ.injective h))

private theorem recolor_image {V : Type*} {G : SimpleGraph V} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (c : G.Coloring (Fin n)) (T : Set V) :
    (recolor σ c) '' T = Set.image σ (c '' T) := by
  rw [← Set.image_comp]
  rfl

/-- The empty-palette case of the disjointness input to `glue_colorings`. -/
private theorem palette_empty {V : Type*} {F : SimpleGraph V} {n : ℕ} {X S C : Set V}
    (c : (F.induce (X ∩ S)).Coloring (Fin n)) (hC : C ∩ S = ∅) :
    (c '' {v : ↥(X ∩ S) | (v : V) ∈ C}) = ∅ := by
  rw [Set.image_eq_empty]
  rw [Set.eq_empty_iff_forall_notMem]
  rintro v hv
  have : (v : V) ∈ C ∩ S := ⟨hv, v.2.2⟩
  rw [hC] at this
  exact this

/-- In a 2-join, a vertex `p` on the second side that lies in `A'` but not in `B'` is adjacent to
exactly the vertices of `A` on the first side. -/
private theorem adj_iff_of_cross {V : Type*} {F : SimpleGraph V} {X Y A B A' B' : Set V}
    (hcross : ∀ u ∈ X, ∀ v ∈ Y, F.Adj u v ↔ (u ∈ A ∧ v ∈ A') ∨ (u ∈ B ∧ v ∈ B'))
    {p : V} (hpY : p ∈ Y) (hpA : p ∈ A') (hpB : p ∉ B') {x : V} (hx : x ∈ X) :
    F.Adj p x ↔ x ∈ A := by
  rw [F.adj_comm, hcross x hx p hpY]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h
    · exact absurd h hpB
  · exact fun h => Or.inl ⟨h, hpA⟩

/-- Glues two side colourings when the `B`-type cross edges are inactive and the `A`-palettes have
total size at most `ω`. -/
private theorem glue_of_only_A_active {V : Type*} [Finite V] {F : SimpleGraph V}
    {X₁ X₂ A₁ B₁ A₂ B₂ S : Set V} {ω : ℕ} (hpartition : X₁ ∪ X₂ = Set.univ)
    (hcross : ∀ u ∈ X₁, ∀ v ∈ X₂, F.Adj u v ↔ (u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂))
    (col₁ : (F.induce (X₁ ∩ S)).Coloring (Fin ω)) (col₂ : (F.induce (X₂ ∩ S)).Coloring (Fin ω))
    (hPA₁ : (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ A₁}).ncard = (F.induce (A₁ ∩ S)).cliqueNum)
    (hPA₂ : (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ A₂}).ncard = (F.induce (A₂ ∩ S)).cliqueNum)
    (hαsum : (F.induce (A₁ ∩ S)).cliqueNum + (F.induce (A₂ ∩ S)).cliqueNum ≤ ω)
    (hBoff : B₁ ∩ S = ∅ ∨ B₂ ∩ S = ∅) :
    (F.induce S).Colorable ω := by
  obtain ⟨-, -, hrel3, -⟩ := exists_palette_relabeling ω
    (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ A₁}) (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ B₁})
    (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ A₂}) (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ B₂})
    _ _ _ _ hPA₁ rfl hPA₂ rfl
  obtain ⟨σ₁, σ₂, hdA⟩ := hrel3 hαsum
  refine glue_colorings F X₁ X₂ A₁ B₁ A₂ B₂ S ω hpartition hcross
    (recolor σ₁ col₁) (recolor σ₂ col₂) (by rw [recolor_image, recolor_image]; exact hdA) ?_
  rcases hBoff with h | h
  · rw [recolor_image, palette_empty col₁ h]; simp
  · rw [recolor_image (σ := σ₂), palette_empty col₂ h]; simp

/-- The case of `colorable_cliqueNum_of_blocks_isPerfect` where the cross edges of at most one of
the two kinds, `A₁A₂` or `B₁B₂`, can have both ends in `S`. Then only one pair of palettes has to be
made disjoint, so on each side a colouring that controls the size of one palette is enough. -/
private theorem colorable_of_one_active {V : Type*} [Finite V] {F : SimpleGraph V}
    {X₁ X₂ A₁ B₁ A₂ B₂ : Set V} (hpartition : X₁ ∪ X₂ = Set.univ)
    (hcross : ∀ u ∈ X₁, ∀ v ∈ X₂, F.Adj u v ↔ (u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂))
    {Q₁ Q₂ : List V} (hblock₁ : (F.induce (X₁ ∪ {v : V | v ∈ Q₂})).IsPerfect)
    (hblock₂ : (F.induce (X₂ ∪ {v : V | v ∈ Q₁})).IsPerfect) {S : Set V}
    (hαsum : (F.induce (A₁ ∩ S)).cliqueNum + (F.induce (A₂ ∩ S)).cliqueNum ≤
      (F.induce S).cliqueNum)
    (hβsum : (F.induce (B₁ ∩ S)).cliqueNum + (F.induce (B₂ ∩ S)).cliqueNum ≤
      (F.induce S).cliqueNum)
    (hone₁ : ∀ C : Set V, C = A₁ ∨ C = B₁ →
      (F.induce (C ∩ (X₁ ∩ S))).cliqueNum ≤ (F.induce S).cliqueNum →
      (F.induce (X₁ ∩ S)).cliqueNum ≤ (F.induce S).cliqueNum →
      ∃ col : (F.induce (X₁ ∩ S)).Coloring (Fin (F.induce S).cliqueNum),
        (col '' {v : ↥(X₁ ∩ S) | (v : V) ∈ C}).ncard = (F.induce (C ∩ (X₁ ∩ S))).cliqueNum)
    (hone₂ : ∀ C : Set V, C = A₂ ∨ C = B₂ →
      (F.induce (C ∩ (X₂ ∩ S))).cliqueNum ≤ (F.induce S).cliqueNum →
      (F.induce (X₂ ∩ S)).cliqueNum ≤ (F.induce S).cliqueNum →
      ∃ col : (F.induce (X₂ ∩ S)).Coloring (Fin (F.induce S).cliqueNum),
        (col '' {v : ↥(X₂ ∩ S) | (v : V) ∈ C}).ncard = (F.induce (C ∩ (X₂ ∩ S))).cliqueNum)
    (hA₁S : A₁ ∩ (X₁ ∩ S) = A₁ ∩ S) (hB₁S : B₁ ∩ (X₁ ∩ S) = B₁ ∩ S)
    (hA₂S : A₂ ∩ (X₂ ∩ S) = A₂ ∩ S) (hB₂S : B₂ ∩ (X₂ ∩ S) = B₂ ∩ S)
    (hact : ¬ ((1 ≤ (F.induce (A₁ ∩ S)).cliqueNum ∧ 1 ≤ (F.induce (A₂ ∩ S)).cliqueNum) ∧
      (1 ≤ (F.induce (B₁ ∩ S)).cliqueNum ∧ 1 ≤ (F.induce (B₂ ∩ S)).cliqueNum))) :
    (F.induce S).Colorable (F.induce S).cliqueNum := by
  classical
  set ω := (F.induce S).cliqueNum
  have hωS₁ : (F.induce (X₁ ∩ S)).cliqueNum ≤ ω := cliqueNum_induce_mono F Set.inter_subset_right
  have hωS₂ : (F.induce (X₂ ∩ S)).cliqueNum ≤ ω := cliqueNum_induce_mono F Set.inter_subset_right
  have hempty : ∀ {C₁ C₂ : Set V},
      ¬ (1 ≤ (F.induce (C₁ ∩ S)).cliqueNum ∧ 1 ≤ (F.induce (C₂ ∩ S)).cliqueNum) →
      C₁ ∩ S = ∅ ∨ C₂ ∩ S = ∅ := fun h => by
    by_contra hcon; push Not at hcon
    exact h ⟨one_le_cliqueNum_of_mem F hcon.1.some_mem,
      one_le_cliqueNum_of_mem F hcon.2.some_mem⟩
  by_cases hAa : 1 ≤ (F.induce (A₁ ∩ S)).cliqueNum ∧ 1 ≤ (F.induce (A₂ ∩ S)).cliqueNum
  · obtain ⟨col₁, hPA₁⟩ := hone₁ A₁ (Or.inl rfl) (by rw [hA₁S]; omega) hωS₁
    obtain ⟨col₂, hPA₂⟩ := hone₂ A₂ (Or.inl rfl) (by rw [hA₂S]; omega) hωS₂
    exact glue_of_only_A_active hpartition hcross col₁ col₂ (hA₁S ▸ hPA₁) (hA₂S ▸ hPA₂) hαsum
      (hempty fun h => hact ⟨hAa, h⟩)
  · have hAoff := hempty hAa
    by_cases hBa : 1 ≤ (F.induce (B₁ ∩ S)).cliqueNum ∧ 1 ≤ (F.induce (B₂ ∩ S)).cliqueNum
    · obtain ⟨col₁, hPB₁⟩ := hone₁ B₁ (Or.inr rfl) (by rw [hB₁S]; omega) hωS₁
      obtain ⟨col₂, hPB₂⟩ := hone₂ B₂ (Or.inr rfl) (by rw [hB₂S]; omega) hωS₂
      exact glue_of_only_A_active hpartition
        (fun u hu v hv => (hcross u hu v hv).trans or_comm) col₁ col₂
        (hB₁S ▸ hPB₁) (hB₂S ▸ hPB₂) hβsum hAoff
    · have hBoff := hempty hBa
      obtain ⟨col₁⟩ := side_coloring F (X₁ ∪ {v : V | v ∈ Q₂}) (X₁ ∩ S) S
        (fun _ hx => Or.inl hx.1) Set.inter_subset_right ω hblock₁ le_rfl
      obtain ⟨col₂⟩ := side_coloring F (X₂ ∪ {v : V | v ∈ Q₁}) (X₂ ∩ S) S
        (fun _ hx => Or.inl hx.1) Set.inter_subset_right ω hblock₂ le_rfl
      refine glue_colorings F X₁ X₂ A₁ B₁ A₂ B₂ S ω hpartition hcross col₁ col₂ ?_ ?_
      · rcases hAoff with h | h <;> [rw [palette_empty col₁ h]; rw [palette_empty col₂ h]] <;> simp
      · rcases hBoff with h | h <;> [rw [palette_empty col₁ h]; rw [palette_empty col₂ h]] <;> simp

/-- Glues controlled two-palette colourings on the two sides when both cross-edge types are active
and the two shortest marker paths have the same parity. -/
private theorem colorable_of_both_active {V : Type*} [Finite V] {F : SimpleGraph V}
    {X₁ X₂ A₁ B₁ A₂ B₂ S : Set V} {ω : ℕ} {Q₁ Q₂ : List V}
    (hpartition : X₁ ∪ X₂ = Set.univ)
    (hcross : ∀ u ∈ X₁, ∀ v ∈ X₂, F.Adj u v ↔ (u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂))
    (hparity : pathLength Q₁ % 2 = pathLength Q₂ % 2)
    (hαsum : (F.induce (A₁ ∩ S)).cliqueNum + (F.induce (A₂ ∩ S)).cliqueNum ≤ ω)
    (hβsum : (F.induce (B₁ ∩ S)).cliqueNum + (F.induce (B₂ ∩ S)).cliqueNum ≤ ω)
    (col₁ : (F.induce (X₁ ∩ S)).Coloring (Fin ω)) (col₂ : (F.induce (X₂ ∩ S)).Coloring (Fin ω))
    (hPA₁ : (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ A₁}).ncard = (F.induce (A₁ ∩ S)).cliqueNum)
    (hPB₁ : (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ B₁}).ncard = (F.induce (B₁ ∩ S)).cliqueNum)
    (hodd₁ : Odd (pathLength Q₂) →
      ((col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ A₁}) ∩
        (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ B₁})).ncard =
        (F.induce (A₁ ∩ S)).cliqueNum + (F.induce (B₁ ∩ S)).cliqueNum - ω)
    (heven₁ : Even (pathLength Q₂) →
      ((col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ A₁}) ∩
        (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ B₁})).ncard =
        min (F.induce (A₁ ∩ S)).cliqueNum (F.induce (B₁ ∩ S)).cliqueNum)
    (hPA₂ : (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ A₂}).ncard = (F.induce (A₂ ∩ S)).cliqueNum)
    (hPB₂ : (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ B₂}).ncard = (F.induce (B₂ ∩ S)).cliqueNum)
    (hodd₂ : Odd (pathLength Q₁) →
      ((col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ A₂}) ∩
        (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ B₂})).ncard =
        (F.induce (A₂ ∩ S)).cliqueNum + (F.induce (B₂ ∩ S)).cliqueNum - ω)
    (heven₂ : Even (pathLength Q₁) →
      ((col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ A₂}) ∩
        (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ B₂})).ncard =
        min (F.induce (A₂ ∩ S)).cliqueNum (F.induce (B₂ ∩ S)).cliqueNum) :
    (F.induce S).Colorable ω := by
  obtain ⟨hrel1, hrel2, -, -⟩ := exists_palette_relabeling ω
    (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ A₁}) (col₁ '' {v : ↥(X₁ ∩ S) | (v : V) ∈ B₁})
    (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ A₂}) (col₂ '' {v : ↥(X₂ ∩ S) | (v : V) ∈ B₂})
    _ _ _ _ hPA₁ hPB₁ hPA₂ hPB₂
  rcases Nat.even_or_odd (pathLength Q₂) with hev | hod
  · have hev₁ : Even (pathLength Q₁) := by rw [Nat.even_iff] at hev ⊢; omega
    obtain ⟨σ₁, σ₂, hdA, hdB⟩ := hrel2 hαsum hβsum (heven₁ hev) (heven₂ hev₁)
    exact glue_colorings F X₁ X₂ A₁ B₁ A₂ B₂ S ω hpartition hcross
      (recolor σ₁ col₁) (recolor σ₂ col₂) (by rw [recolor_image, recolor_image]; exact hdA)
      (by rw [recolor_image, recolor_image]; exact hdB)
  · have hod₁ : Odd (pathLength Q₁) := by rw [Nat.odd_iff] at hod ⊢; omega
    obtain ⟨σ₁, σ₂, hdA, hdB⟩ := hrel1 hαsum hβsum (hodd₁ hod) (hodd₂ hod₁)
    exact glue_colorings F X₁ X₂ A₁ B₁ A₂ B₂ S ω hpartition hcross
      (recolor σ₁ col₁) (recolor σ₂ col₂) (by rw [recolor_image, recolor_image]; exact hdA)
      (by rw [recolor_image, recolor_image]; exact hdB)

/-- Extracts the controlled-palette colouring interface for one side of a 2-join from a shortest
marker path on the opposite side. -/
private theorem side_palette_interface {V : Type*} [Finite V] {F : SimpleGraph V}
    {X Y A B A' B' S : Set V} (hsides : Disjoint X Y) (hA : A ⊆ X) (hB : B ⊆ X)
    (hAB : Disjoint A B)
    (hcross : ∀ u ∈ X, ∀ v ∈ Y, F.Adj u v ↔ (u ∈ A ∧ v ∈ A') ∨ (u ∈ B ∧ v ∈ B'))
    {Q : List V} {a' b' : V} (ha' : a' ∈ A') (hb' : b' ∈ B')
    (hQ : IsPathFrom F Q a' b') (hQY : ∀ v ∈ Q, v ∈ Y)
    (hab' : a' ≠ b') (hlen : 1 ≤ pathLength Q)
    (hint : ∀ v ∈ interior Q, ¬ (v ∈ A' ∨ v ∈ B'))
    (hAmem : ∀ x ∈ Q, x ∈ A' ↔ x = a') (hBmem : ∀ x ∈ Q, x ∈ B' ↔ x = b')
    (hblock : (F.induce (X ∪ {v : V | v ∈ Q})).IsPerfect) (ω : ℕ) :
    (∀ C : Set V, C = A ∨ C = B →
      (F.induce (C ∩ (X ∩ S))).cliqueNum ≤ ω →
      (F.induce (X ∩ S)).cliqueNum ≤ ω →
      ∃ col : (F.induce (X ∩ S)).Coloring (Fin ω),
        (col '' {v : ↥(X ∩ S) | (v : V) ∈ C}).ncard = (F.induce (C ∩ (X ∩ S))).cliqueNum) ∧
    ((F.induce ((X ∩ S) ∪ {v : V | v ∈ Q})).cliqueNum ≤ ω →
      ∃ col : (F.induce (X ∩ S)).Coloring (Fin ω),
        (col '' {v : ↥(X ∩ S) | (v : V) ∈ A}).ncard = (F.induce (A ∩ (X ∩ S))).cliqueNum ∧
        (col '' {v : ↥(X ∩ S) | (v : V) ∈ B}).ncard = (F.induce (B ∩ (X ∩ S))).cliqueNum ∧
        (Odd (pathLength Q) →
          ((col '' {v : ↥(X ∩ S) | (v : V) ∈ A}) ∩
            (col '' {v : ↥(X ∩ S) | (v : V) ∈ B})).ncard =
            (F.induce (A ∩ (X ∩ S))).cliqueNum + (F.induce (B ∩ (X ∩ S))).cliqueNum - ω) ∧
        (Even (pathLength Q) →
          ((col '' {v : ↥(X ∩ S) | (v : V) ∈ A}) ∩
            (col '' {v : ↥(X ∩ S) | (v : V) ∈ B})).ncard =
            min (F.induce (A ∩ (X ∩ S))).cliqueNum (F.induce (B ∩ (X ∩ S))).cliqueNum)) := by
  have hPX : Disjoint X {v : V | v ∈ Q} :=
    Set.disjoint_left.mpr fun x hx hx2 => Set.disjoint_left.mp hsides hx (hQY x hx2)
  have ha'Q : a' ∈ Q := mem_of_head?_eq_some hQ.head?_eq
  have hb'Q : b' ∈ Q := mem_of_getLast?_eq_some hQ.getLast?_eq
  have hpA : ∀ x ∈ X, F.Adj a' x ↔ x ∈ A := fun x =>
    adj_iff_of_cross hcross (hQY a' ha'Q) ha' (fun h => hab' ((hBmem a' ha'Q).mp h))
  have hpB : ∀ x ∈ X, F.Adj b' x ↔ x ∈ B := fun x =>
    adj_iff_of_cross (fun u hu v hv => (hcross u hu v hv).trans or_comm)
      (hQY b' hb'Q) hb' (fun h => hab' ((hAmem b' hb'Q).mp h).symm)
  have hinternal : ∀ v ∈ interior Q, ∀ x ∈ X, ¬ F.Adj v x := fun v hv x hx hadj => by
    apply hint v hv
    rcases (hcross x hx v (hQY v (interior_subset hv))).mp hadj.symm with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr h]
  exact exists_controlled_palette_colouring F X A B hA hB hAB Q a' b'
    hQ hlen hPX hpA hpB hinternal hblock (X ∩ S) Set.inter_subset_left ω

/-- The colouring half of `isPerfect_iff_blocks_isPerfect`. If both blocks are perfect, then every
induced subgraph `F[S]` can be coloured with as many colours as its clique number. Colour the two
sides of `S` with a palette of size `ω(F[S])`, controlling how the colours of the special sets
overlap, then permute the colours on one side so that the two colourings glue together. -/
private theorem colorable_cliqueNum_of_blocks_isPerfect
    {V : Type*} [Finite V]
    (F : SimpleGraph V)
    (X₁ X₂ A₁ B₁ A₂ B₂ : Set V)
    (hpartition : X₁ ∪ X₂ = Set.univ)
    (hsides : Disjoint X₁ X₂)
    (hA₁ : A₁ ⊆ X₁) (hB₁ : B₁ ⊆ X₁)
    (hA₂ : A₂ ⊆ X₂) (hB₂ : B₂ ⊆ X₂)
    (hAB₁ : Disjoint A₁ B₁) (hAB₂ : Disjoint A₂ B₂)
    (hcross : ∀ u ∈ X₁, ∀ v ∈ X₂,
      F.Adj u v ↔ (u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂))
    (Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ : V)
    (ha₁ : a₁ ∈ A₁) (hb₁ : b₁ ∈ B₁)
    (ha₂ : a₂ ∈ A₂) (hb₂ : b₂ ∈ B₂)
    (hQ₁ : IsPathFrom F Q₁ a₁ b₁)
    (hQ₂ : IsPathFrom F Q₂ a₂ b₂)
    (hQ₁X₁ : ∀ v ∈ Q₁, v ∈ X₁)
    (hQ₂X₂ : ∀ v ∈ Q₂, v ∈ X₂)
    (hmin₁ : ∀ a ∈ A₁, ∀ b ∈ B₁, ∀ p : List V,
      IsPathFrom F p a b → (∀ v ∈ p, v ∈ X₁) →
        pathLength Q₁ ≤ pathLength p)
    (hmin₂ : ∀ a ∈ A₂, ∀ b ∈ B₂, ∀ p : List V,
      IsPathFrom F p a b → (∀ v ∈ p, v ∈ X₂) →
        pathLength Q₂ ≤ pathLength p)
    (hblock₁ : (F.induce (X₁ ∪ {v : V | v ∈ Q₂})).IsPerfect)
    (hblock₂ : (F.induce (X₂ ∪ {v : V | v ∈ Q₁})).IsPerfect) (S : Set V) :
    (F.induce S).Colorable (F.induce S).cliqueNum := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hab₁, hlen₁, hint₁, hAmem₁, hBmem₁⟩ :=
    shortest_path_meets_ends_only F X₁ A₁ B₁ a₁ b₁ Q₁ hAB₁ ha₁ hb₁ hQ₁ hQ₁X₁ hmin₁
  obtain ⟨hab₂, hlen₂, hint₂, hAmem₂, hBmem₂⟩ :=
    shortest_path_meets_ends_only F X₂ A₂ B₂ a₂ b₂ Q₂ hAB₂ ha₂ hb₂ hQ₂ hQ₂X₂ hmin₂
  have hparity := pathLength_mod_two_eq_of_twoJoin
    F X₁ X₂ A₁ B₁ A₂ B₂ hsides hAB₁ hAB₂ hcross
    Q₁ Q₂ a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hQ₁ hQ₂ hQ₁X₁ hQ₂X₂ hmin₁ hmin₂ hblock₁
  have hcross' : ∀ u ∈ X₂, ∀ v ∈ X₁,
      F.Adj u v ↔ (u ∈ A₂ ∧ v ∈ A₁) ∨ (u ∈ B₂ ∧ v ∈ B₁) := fun u hu v hv => by
    rw [SimpleGraph.adj_comm, hcross v hv u hu]; tauto
  set ω := (F.induce S).cliqueNum
  have hαsum : (F.induce (A₁ ∩ S)).cliqueNum + (F.induce (A₂ ∩ S)).cliqueNum ≤ ω :=
    attach_sum_le F X₁ X₂ A₁ A₂ S hsides hA₁ hA₂
      (fun u hu v hv => (hcross u (hA₁ hu) v (hA₂ hv)).mpr (Or.inl ⟨hu, hv⟩))
  have hβsum : (F.induce (B₁ ∩ S)).cliqueNum + (F.induce (B₂ ∩ S)).cliqueNum ≤ ω :=
    attach_sum_le F X₁ X₂ B₁ B₂ S hsides hB₁ hB₂
      (fun u hu v hv => (hcross u (hB₁ hu) v (hB₂ hv)).mpr (Or.inr ⟨hu, hv⟩))
  obtain ⟨hone₁, htwo₁⟩ := side_palette_interface (S := S) hsides hA₁ hB₁ hAB₁ hcross ha₂ hb₂
    hQ₂ hQ₂X₂ hab₂ hlen₂ hint₂ hAmem₂ hBmem₂ hblock₁ ω
  obtain ⟨hone₂, htwo₂⟩ := side_palette_interface (S := S) hsides.symm hA₂ hB₂ hAB₂ hcross' ha₁ hb₁
    hQ₁ hQ₁X₁ hab₁ hlen₁ hint₁ hAmem₁ hBmem₁ hblock₂ ω
  have hA₁S : A₁ ∩ (X₁ ∩ S) = A₁ ∩ S := by rw [← Set.inter_assoc, Set.inter_eq_left.mpr hA₁]
  have hB₁S : B₁ ∩ (X₁ ∩ S) = B₁ ∩ S := by rw [← Set.inter_assoc, Set.inter_eq_left.mpr hB₁]
  have hA₂S : A₂ ∩ (X₂ ∩ S) = A₂ ∩ S := by rw [← Set.inter_assoc, Set.inter_eq_left.mpr hA₂]
  have hB₂S : B₂ ∩ (X₂ ∩ S) = B₂ ∩ S := by rw [← Set.inter_assoc, Set.inter_eq_left.mpr hB₂]
  by_cases hact : (1 ≤ (F.induce (A₁ ∩ S)).cliqueNum ∧ 1 ≤ (F.induce (A₂ ∩ S)).cliqueNum) ∧
      (1 ≤ (F.induce (B₁ ∩ S)).cliqueNum ∧ 1 ≤ (F.induce (B₂ ∩ S)).cliqueNum)
  · obtain ⟨⟨hα₁, hα₂⟩, hβ₁, hβ₂⟩ := hact
    obtain ⟨col₁, hPA₁, hPB₁, hodd₁, heven₁⟩ := htwo₁
      (block_cliqueNum_le F X₁ X₂ A₁ B₁ A₂ B₂ S ω hAB₁ hcross Q₂ a₂ b₂
        hQ₂ hQ₂X₂ hAmem₂ hBmem₂ hab₂ hαsum hβsum hα₁ hα₂ hβ₂ le_rfl)
    obtain ⟨col₂, hPA₂, hPB₂, hodd₂, heven₂⟩ := htwo₂
      (block_cliqueNum_le F X₂ X₁ A₂ B₂ A₁ B₁ S ω hAB₂ hcross' Q₁ a₁ b₁
        hQ₁ hQ₁X₁ hAmem₁ hBmem₁ hab₁ (by omega) (by omega) hα₂ hα₁ hβ₁ le_rfl)
    rw [hA₁S] at hPA₁ hodd₁ heven₁
    rw [hB₁S] at hPB₁ hodd₁ heven₁
    rw [hA₂S] at hPA₂ hodd₂ heven₂
    rw [hB₂S] at hPB₂ hodd₂ heven₂
    exact colorable_of_both_active hpartition hcross hparity hαsum hβsum
      col₁ col₂ hPA₁ hPB₁ hodd₁ heven₁ hPA₂ hPB₂ hodd₂ heven₂
  · exact colorable_of_one_active hpartition hcross hblock₁ hblock₂ hαsum hβsum hone₁ hone₂ hA₁S
      hB₁S hA₂S hB₂S hact

/-- Let `(X₁, X₂)` be a 2-join of a finite graph `F` with special sets `A₁, B₁ ⊆ X₁` and `A₂, B₂ ⊆
X₂`. Let `Q₁` be a shortest path from `A₁` to `B₁` inside `X₁`, and `Q₂` a shortest path from `A₂`
to `B₂` inside `X₂`. Then `F` is perfect if and only if `X₁ ∪ V(Q₂)` and `X₂ ∪ V(Q₁)` both induce
perfect graphs. -/
theorem isPerfect_iff_blocks_isPerfect
    {V : Type*} [Finite V]
    (F : SimpleGraph V)
    (X₁ X₂ A₁ B₁ A₂ B₂ : Set V)
    (hpartition : X₁ ∪ X₂ = Set.univ)
    (hsides : Disjoint X₁ X₂)
    (hA₁ : A₁ ⊆ X₁) (hB₁ : B₁ ⊆ X₁)
    (hA₂ : A₂ ⊆ X₂) (hB₂ : B₂ ⊆ X₂)
    (hAB₁ : Disjoint A₁ B₁) (hAB₂ : Disjoint A₂ B₂)
    (hcross : ∀ u ∈ X₁, ∀ v ∈ X₂,
      F.Adj u v ↔ (u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂))
    (Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ : V)
    (ha₁ : a₁ ∈ A₁) (hb₁ : b₁ ∈ B₁)
    (ha₂ : a₂ ∈ A₂) (hb₂ : b₂ ∈ B₂)
    (hQ₁ : IsPathFrom F Q₁ a₁ b₁)
    (hQ₂ : IsPathFrom F Q₂ a₂ b₂)
    (hQ₁X₁ : ∀ v ∈ Q₁, v ∈ X₁)
    (hQ₂X₂ : ∀ v ∈ Q₂, v ∈ X₂)
    (hmin₁ : ∀ a ∈ A₁, ∀ b ∈ B₁, ∀ p : List V,
      IsPathFrom F p a b → (∀ v ∈ p, v ∈ X₁) →
        pathLength Q₁ ≤ pathLength p)
    (hmin₂ : ∀ a ∈ A₂, ∀ b ∈ B₂, ∀ p : List V,
      IsPathFrom F p a b → (∀ v ∈ p, v ∈ X₂) →
        pathLength Q₂ ≤ pathLength p) :
    F.IsPerfect ↔
      (F.induce (X₁ ∪ {v : V | v ∈ Q₂})).IsPerfect ∧
        (F.induce (X₂ ∪ {v : V | v ∈ Q₁})).IsPerfect := by
  have := Fintype.ofFinite V
  classical
  constructor
  · intro hF
    exact ⟨hF.induce _, hF.induce _⟩
  · rintro ⟨hblock₁, hblock₂⟩ S -
    apply le_antisymm
    · exact SimpleGraph.chromaticNumber_le_iff_colorable.mpr
        (colorable_cliqueNum_of_blocks_isPerfect F X₁ X₂ A₁ B₁ A₂ B₂ hpartition hsides hA₁ hB₁ hA₂
          hB₂ hAB₁ hAB₂ hcross Q₁ Q₂ a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hQ₁ hQ₂ hQ₁X₁ hQ₂X₂ hmin₁ hmin₂
          hblock₁ hblock₂ S)
    · exact SimpleGraph.cliqueNum_le_chromaticNumber

end PaperLib.PerfectGraph
