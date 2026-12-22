/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.TournamentColoring

import PaperLib.Combinatorics.Digraph.Saturation

/-!
# Directed Triangle-Free Digraphs and the Brown–Harary Theorem

This module develops the theory of directed-triangle-free digraphs and proves the Brown–Harary
(1970) directed analogue of Mantel's theorem together with its extremal bipartite sharpness
construction and loop-freeness counterexample. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Directed-triangle-free digraphs (`Digraph.IsDirectedTriangleFree`)**: absence of cyclic
   triangles `Digraph.IsCyclicTriangle` on arbitrary vertex types `V`, distinct-triple and loopless
   all-triple characterizations (`isDirectedTriangleFree_iff_forall`,
   `IsLoopless.isDirectedTriangleFree_iff`), loopless-truncation invariance, small-order automatic
   validity (`Fintype.card V < 3`), closure under spanning subdigraphs, `⊥`, converse
   `Digraph.reverse`, induced subdigraphs, and `Digraph.Iso`, connections to `Digraph.IsAcyclic`
   and transitive tournaments, and the arc-endpoint neighborhood disjointness and degree-sum bound
   `d⁺(u) + d⁻(v) ≤ |V|` whenever `v → u`.
2. **Brown–Harary directed Mantel theorem**: for every finite loopless directed-triangle-free
   digraph `D` on `V`, `2 * D.arcCount ≤ Fintype.card V ^ 2`, equivalently
   `D.arcCount ≤ Fintype.card V ^ 2 / 2` in `ℕ` and `D.arcCount ≤ ⌊|V|² / 2⌋` in `ℤ` and `ℝ`,
   proved by strong induction on `|V|` via bidirected-pair deletion.
3. **Balanced bidirected complete bipartite digraphs and loop-freeness necessity**:
   `Digraph.balancedBidirectedBipartite n` on `Fin n` is loopless, symmetric, and
   directed-triangle-free with exact arc count `n ^ 2 / 2`, attaining the Brown–Harary bound for all
   `n : ℕ`; meanwhile `(⊤ : Digraph (Fin 1))` is directed-triangle-free with `1 > 0` arc, showing
   loop-freeness cannot be dropped.

## Main definitions

* `Digraph.IsDirectedTriangleFree`: predicate that a digraph contains no cyclic triangle.
* `Digraph.balancedBidirectedBipartite`: balanced bidirected complete bipartite digraph on `Fin n`.

## Main results

* `Digraph.isDirectedTriangleFree_iff_not_exists`, `Digraph.isDirectedTriangleFree_iff_forall`,
  `Digraph.IsLoopless.isDirectedTriangleFree_iff`, `Digraph.IsLoopless.not_adj_of_adj_of_adj`,
  `Digraph.isCyclicTriangle_loopless_iff`, `Digraph.isDirectedTriangleFree_loopless_iff`,
  `Digraph.isDirectedTriangleFree_of_card_lt_three`, `Digraph.IsDirectedTriangleFree.anti`,
  `Digraph.isDirectedTriangleFree_bot`, `Digraph.isDirectedTriangleFree_reverse_iff`,
  `Digraph.IsDirectedTriangleFree.reverse`, `Digraph.IsDirectedTriangleFree.induce`,
  `Digraph.Iso.isDirectedTriangleFree_iff`, `Digraph.IsAcyclic.isDirectedTriangleFree`,
  `Digraph.IsTournament.isDirectedTriangleFree_iff_isTrans`,
  `Digraph.IsTournament.isDirectedTriangleFree_iff_isAcyclic`,
  `Digraph.IsLoopless.disjoint_outNeighborSet_inNeighborSet_of_adj`,
  `Digraph.IsLoopless.outDegree_add_inDegree_le_card_of_adj`: characterizations, closure laws,
  and arc-endpoint degree-sum bounds for directed-triangle-free digraphs.
* `Digraph.IsLoopless.two_mul_arcCount_le_sq_of_isDirectedTriangleFree`,
  `Digraph.IsLoopless.arcCount_le_sq_div_two_of_isDirectedTriangleFree`,
  `Digraph.IsLoopless.arcCount_le_floor_sq_div_two_of_isDirectedTriangleFree`,
  `Digraph.IsLoopless.arcCount_real_le_floor_sq_div_two_of_isDirectedTriangleFree`: the
  Brown–Harary directed Mantel theorem in division-free, `ℕ`, `ℤ`, and `ℝ` forms.
* `Digraph.isLoopless_balancedBidirectedBipartite`,
  `Digraph.isSymmetric_balancedBidirectedBipartite`,
  `Digraph.isDirectedTriangleFree_balancedBidirectedBipartite`,
  `Digraph.arcCount_balancedBidirectedBipartite`,
  `Digraph.IsLoopless.arcCount_le_balancedBidirectedBipartite`,
  `Digraph.isDirectedTriangleFree_top_fin_one`, `Digraph.arcCount_top_fin_one_gt`: extremal
  sharpness and necessity of loop-freeness.

## References

* W. G. Brown and F. Harary, *Extremal digraphs*, in *Combinatorial Theory and Its Applications,
  I* (Proc. Colloq., Balatonfüred, 1969), North-Holland, Amsterdam, 1970, pp. 135–198.
* B. Bollobás, *Modern Graph Theory*, Springer, New York, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, New York, 2008,
  `doi:10.1007/978-1-84628-970-5`.
* V. Chvátal and E. Szemerédi, *Short cycles in directed graphs*, J. Combin. Theory Ser. B **35**
  (1983), no. 3, 323–327, `doi:10.1016/0095-8956(83)90059-x`.
* Hong-Jun Ge, Zixiang Xu, *The sharp asymptotic density of zero-sum-free spherical sets*,
  arXiv:2607.05099 (2026) (source licensed under CC BY 4.0).

## Tags

digraph, directed triangle, cyclic triangle, Mantel's theorem, Brown–Harary theorem, extremal
digraph
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Directed-Triangle-Free Digraphs and Closure Properties -/

section Basic
variable {V W : Type*}

/-- A digraph `D` is directed-triangle-free if it contains no cyclic triangle
`u → v → w → u` on three pairwise distinct vertices. -/
@[expose] def IsDirectedTriangleFree (D : Digraph V) : Prop :=
  ¬ ∃ C : Set V, D.IsCyclicTriangle C

/-- Definitional unfolding of `Digraph.IsDirectedTriangleFree`. -/
lemma isDirectedTriangleFree_def (D : Digraph V) :
    D.IsDirectedTriangleFree = ¬ ∃ C : Set V, D.IsCyclicTriangle C := rfl

/-- Characterization of `Digraph.IsDirectedTriangleFree` as nonexistence of a cyclic triangle. -/
@[simp, grind =] theorem isDirectedTriangleFree_iff_not_exists {D : Digraph V} :
    D.IsDirectedTriangleFree ↔ ¬ ∃ C : Set V, D.IsCyclicTriangle C := .rfl

/-- A digraph `D` is directed-triangle-free if and only if no three pairwise distinct vertices
`u, v, w` form a directed `3`-cycle `u → v → w → u`. -/
theorem isDirectedTriangleFree_iff_forall {D : Digraph V} :
    D.IsDirectedTriangleFree ↔
      ∀ ⦃u v w : V⦄, u ≠ v → v ≠ w → u ≠ w → ¬ (D.Adj u v ∧ D.Adj v w ∧ D.Adj w u) := by
  rw [isDirectedTriangleFree_iff_not_exists]
  constructor
  · rintro h u v w huv hvw huw ⟨h1, h2, h3⟩
    exact h ⟨{u, v, w}, isCyclicTriangle_iff.mpr ⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩⟩
  · rintro h ⟨C, hC⟩
    obtain ⟨u, v, w, huv, hvw, huw, -, h1, h2, h3⟩ := isCyclicTriangle_iff.mp hC
    exact h huv hvw huw ⟨h1, h2, h3⟩

/-- In a loopless digraph `D`, directed-triangle-freeness is equivalent to having no (not
necessarily distinct) triple `u, v, w` with `D.Adj u v`, `D.Adj v w`, and `D.Adj w u`. -/
theorem IsLoopless.isDirectedTriangleFree_iff {D : Digraph V} (hloop : D.IsLoopless) :
    D.IsDirectedTriangleFree ↔ ∀ ⦃u v w : V⦄, ¬ (D.Adj u v ∧ D.Adj v w ∧ D.Adj w u) := by
  rw [isDirectedTriangleFree_iff_forall]
  constructor
  · rintro h u v w ⟨h1, h2, h3⟩
    exact h (hloop.ne_of_adj h1) (hloop.ne_of_adj h2) (hloop.ne_of_adj h3).symm ⟨h1, h2, h3⟩
  · intro h _ _ _ _ _ _ hadj
    exact h hadj

/-- In a loopless directed-triangle-free digraph, consecutive arcs `u → v → w` exclude the closing
arc `w → u`. -/
theorem IsLoopless.not_adj_of_adj_of_adj {D : Digraph V} (hloop : D.IsLoopless)
    (htri : D.IsDirectedTriangleFree) {u v w : V} (huv : D.Adj u v) (hvw : D.Adj v w) :
    ¬ D.Adj w u :=
  fun hwu ↦ hloop.isDirectedTriangleFree_iff.mp htri ⟨huv, hvw, hwu⟩

/-- Deleting self-loops preserves and reflects cyclic triangles. -/
theorem isCyclicTriangle_loopless_iff {D : Digraph V} {C : Set V} :
    D.loopless.IsCyclicTriangle C ↔ D.IsCyclicTriangle C := by
  simp only [isCyclicTriangle_iff, loopless_adj]
  exact ⟨fun ⟨u, v, w, huv, hvw, huw, hC, ⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩⟩ ↦
      ⟨u, v, w, huv, hvw, huw, hC, h1, h2, h3⟩,
    fun ⟨u, v, w, huv, hvw, huw, hC, h1, h2, h3⟩ ↦
      ⟨u, v, w, huv, hvw, huw, hC, ⟨h1, huv⟩, ⟨h2, hvw⟩, ⟨h3, huw.symm⟩⟩⟩

/-- Deleting self-loops preserves and reflects directed-triangle-freeness. -/
theorem isDirectedTriangleFree_loopless_iff {D : Digraph V} :
    D.loopless.IsDirectedTriangleFree ↔ D.IsDirectedTriangleFree := by
  simp only [isDirectedTriangleFree_iff_not_exists, isCyclicTriangle_loopless_iff]

/-- Directed-triangle-freeness is downward closed under spanning subdigraph inclusion. -/
theorem IsDirectedTriangleFree.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    (h : D₂.IsDirectedTriangleFree) : D₁.IsDirectedTriangleFree :=
  isDirectedTriangleFree_iff_forall.mpr fun _ _ _ huv hvw huw ⟨h1, h2, h3⟩ ↦
    isDirectedTriangleFree_iff_forall.mp h huv hvw huw ⟨hle h1, hle h2, hle h3⟩

/-- The empty digraph `⊥` is directed-triangle-free. -/
theorem isDirectedTriangleFree_bot : (⊥ : Digraph V).IsDirectedTriangleFree :=
  isDirectedTriangleFree_iff_forall.mpr fun _ _ _ _ _ _ ⟨h1, _, _⟩ ↦ h1

/-- Arc reversal preserves and reflects directed-triangle-freeness. -/
theorem isDirectedTriangleFree_reverse_iff {D : Digraph V} :
    D.reverse.IsDirectedTriangleFree ↔ D.IsDirectedTriangleFree := by
  simp only [isDirectedTriangleFree_iff_not_exists, isCyclicTriangle_reverse_iff]

/-- The converse `D.reverse` of a directed-triangle-free digraph `D` is directed-triangle-free. -/
theorem IsDirectedTriangleFree.reverse {D : Digraph V} (h : D.IsDirectedTriangleFree) :
    D.reverse.IsDirectedTriangleFree :=
  isDirectedTriangleFree_reverse_iff.mpr h

/-- Every induced subdigraph `D.induce S` of a directed-triangle-free digraph `D` is
directed-triangle-free. -/
theorem IsDirectedTriangleFree.induce {D : Digraph V} (h : D.IsDirectedTriangleFree) (S : Set V) :
    (D.induce S).IsDirectedTriangleFree := by
  rw [isDirectedTriangleFree_iff_not_exists]
  rintro ⟨C', hC'⟩
  exact isDirectedTriangleFree_iff_not_exists.mp h
    ⟨Subtype.val '' C', isCyclicTriangle_induce_iff.mp hC'⟩

/-- Digraph isomorphisms preserve and reflect directed-triangle-freeness. -/
theorem Iso.isDirectedTriangleFree_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsDirectedTriangleFree ↔ E.IsDirectedTriangleFree := by
  simp only [isDirectedTriangleFree_iff_not_exists]
  exact ⟨fun h ⟨C, hC⟩ ↦
      h ⟨φ.symm '' C, (Iso.isCyclicTriangle_iff (D := E) (E := D) φ.symm).mpr hC⟩,
    fun h ⟨C, hC⟩ ↦ h ⟨φ '' C, (Iso.isCyclicTriangle_iff φ).mpr hC⟩⟩

/-- Every acyclic digraph is directed-triangle-free. -/
theorem IsAcyclic.isDirectedTriangleFree {D : Digraph V} (h : D.IsAcyclic) :
    D.IsDirectedTriangleFree := by
  rw [isDirectedTriangleFree_iff_forall]
  rintro u _ _ - - - ⟨h1, h2, h3⟩
  exact h.not_transGen_self u (((TransGen.single h1).tail h2).tail h3)

/-- A tournament `D` is directed-triangle-free if and only if its adjacency relation is transitive.
-/
theorem IsTournament.isDirectedTriangleFree_iff_isTrans {D : Digraph V} (hD : D.IsTournament) :
    D.IsDirectedTriangleFree ↔ IsTrans V D.Adj :=
  isDirectedTriangleFree_iff_not_exists.trans hD.isTrans_iff_not_exists_isCyclicTriangle.symm

/-- A tournament `D` is directed-triangle-free if and only if it is acyclic. -/
theorem IsTournament.isDirectedTriangleFree_iff_isAcyclic {D : Digraph V} (hD : D.IsTournament) :
    D.IsDirectedTriangleFree ↔ D.IsAcyclic :=
  isDirectedTriangleFree_iff_not_exists.trans hD.isAcyclic_iff_not_exists_isCyclicTriangle.symm

/-- In a loopless directed-triangle-free digraph `D`, for every arc `v → u`, the out-neighborhood of
`u` is disjoint from the in-neighborhood of `v`. -/
theorem IsLoopless.disjoint_outNeighborSet_inNeighborSet_of_adj {D : Digraph V}
    (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree) {u v : V} (hvu : D.Adj v u) :
    Disjoint (D.outNeighborSet u) (D.inNeighborSet v) :=
  Set.disjoint_left.mpr fun _ huw hwv ↦
    hloop.not_adj_of_adj_of_adj htri hvu
      (mem_outNeighborSet_iff.mp huw) (mem_inNeighborSet_iff.mp hwv)

end Basic

section FiniteBasic
variable {V : Type*} [Fintype V]

/-- Every digraph (even with self-loops) on fewer than `3` vertices is directed-triangle-free. -/
theorem isDirectedTriangleFree_of_card_lt_three (D : Digraph V) (hcard : Fintype.card V < 3) :
    D.IsDirectedTriangleFree := by
  rw [isDirectedTriangleFree_iff_not_exists]
  rintro ⟨C, hC⟩
  have hle : C.ncard ≤ Fintype.card V :=
    (Set.ncard_le_ncard (Set.subset_univ C) (Set.toFinite _)).trans_eq
      (Set.ncard_univ V |>.trans Nat.card_eq_fintype_card)
  have hthree := hC.ncard_eq_three
  omega

/-- In a finite loopless directed-triangle-free digraph `D`, every arc `v → u` satisfies
`D.outDegree u + D.inDegree v ≤ Fintype.card V`. -/
theorem IsLoopless.outDegree_add_inDegree_le_card_of_adj {D : Digraph V} (hloop : D.IsLoopless)
    (htri : D.IsDirectedTriangleFree) {u v : V} (hvu : D.Adj v u) :
    D.outDegree u + D.inDegree v ≤ Fintype.card V := by
  rw [outDegree_eq_ncard, inDegree_eq_ncard,
    ← Set.ncard_union_eq (hloop.disjoint_outNeighborSet_inNeighborSet_of_adj htri hvu)
      (Set.toFinite _) (Set.toFinite _)]
  exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
    (Set.ncard_univ V |>.trans Nat.card_eq_fintype_card)

end FiniteBasic

/-! ### 2. The Brown–Harary Directed Mantel Theorem -/

section DirectedMantel
universe u
variable {V : Type u} [Fintype V]

private lemma arcCount_le_induce_compl_pair_add [DecidableEq V] {D : Digraph V}
    (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree) {u v : V}
    (huv : D.Adj u v) (hvu : D.Adj v u) :
    let R : Set V := ({u, v} : Set V)ᶜ
    D.arcCount ≤ (D.induce R).arcCount + (2 + 2 * Fintype.card R) := by
  classical
  -- Step 1: Partition arcs into those inside `R = {u, v}ᶜ` and those incident to `{u, v}`.
  intro R
  let A : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2
  let Arem : Finset (V × V) := A.filter fun p ↦ p.1 ∈ R ∧ p.2 ∈ R
  let Ainc : Finset (V × V) := A.filter fun p ↦ ¬ (p.1 ∈ R ∧ p.2 ∈ R)
  have hpart : A = Arem ∪ Ainc := (Finset.filter_union_filter_not_eq _ A).symm
  have hdisj : Disjoint Arem Ainc := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hrem_eq : #Arem = (D.induce R).arcCount := by
    rw [arcCount_eq_card_filter]
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1, (mem_filter.mp hp).2.1⟩, ⟨p.2, (mem_filter.mp hp).2.2⟩))
      (fun p hp ↦ by
        have hpA := (mem_filter.mp (mem_filter.mp hp).1).2
        exact mem_filter.mpr ⟨mem_univ _, induce_adj.mpr hpA⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1)
        (congrArg Subtype.val (Prod.mk.inj h).2))
      (fun q hq ↦ ⟨(q.1.val, q.2.val), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        induce_adj.mp (mem_filter.mp hq).2⟩, q.1.property, q.2.property⟩,
        Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩)
  -- Step 2: Cover `Ainc` by `{(u, v), (v, u)}` and two `R`-indexed maps excluding cyclic triangles.
  let f₁ : R → V × V := fun w ↦ if D.Adj u w.val then (u, w.val) else (w.val, v)
  let f₂ : R → V × V := fun w ↦ if D.Adj v w.val then (v, w.val) else (w.val, u)
  have hinc_sub : Ainc ⊆ ({(u, v), (v, u)} : Finset (V × V)) ∪
      (Finset.univ.image f₁ ∪ Finset.univ.image f₂) := by
    rintro ⟨a, b⟩ hp
    have hadj : D.Adj a b := (mem_filter.mp (mem_filter.mp hp).1).2
    have hnotR : ¬ (a ∈ R ∧ b ∈ R) := (mem_filter.mp hp).2
    have hab_ne : a ≠ b := hloop.ne_of_adj hadj
    by_cases haR : a ∈ R
    · have hb_uv : b = u ∨ b = v := by
        by_contra hb; exact hnotR ⟨haR, by simpa [R, not_or] using hb⟩
      rcases hb_uv with rfl | rfl
      · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨⟨a, haR⟩, mem_univ _, ?_⟩))
        have hnva : ¬ D.Adj v a := fun hva ↦ hloop.not_adj_of_adj_of_adj htri huv hva hadj
        simp [f₂, hnva]
      · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨⟨a, haR⟩, mem_univ _, ?_⟩))
        have hnua : ¬ D.Adj u a := fun hua ↦ hloop.not_adj_of_adj_of_adj htri hvu hua hadj
        simp [f₁, hnua]
    · have ha_uv : a = u ∨ a = v := by
        by_contra ha; exact haR (by simpa [R, not_or] using ha)
      by_cases hbR : b ∈ R
      · rcases ha_uv with rfl | rfl
        · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨⟨b, hbR⟩, mem_univ _, ?_⟩))
          simp [f₁, hadj]
        · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨⟨b, hbR⟩, mem_univ _, ?_⟩))
          simp [f₂, hadj]
      · have hb_uv : b = u ∨ b = v := by
          by_contra hb; exact hbR (by simpa [R, not_or] using hb)
        refine mem_union_left _ ?_
        rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
        · exact (hab_ne rfl).elim
        · simp
        · simp
        · exact (hab_ne rfl).elim
  -- Step 3: Bound `#Ainc ≤ 2 + 2 * Fintype.card R` and combine with `#Arem`.
  have hinc_le : #Ainc ≤ 2 + 2 * Fintype.card R := by
    calc
      #Ainc ≤ #(({(u, v), (v, u)} : Finset (V × V)) ∪
          (Finset.univ.image f₁ ∪ Finset.univ.image f₂)) := Finset.card_le_card hinc_sub
      _ ≤ #({(u, v), (v, u)} : Finset (V × V)) +
          #(Finset.univ.image f₁ ∪ Finset.univ.image f₂) := Finset.card_union_le _ _
      _ ≤ 2 + (#(Finset.univ.image f₁) + #(Finset.univ.image f₂)) :=
        Nat.add_le_add (Finset.card_insert_le _ _) (Finset.card_union_le _ _)
      _ ≤ 2 + (Fintype.card R + Fintype.card R) := by
        refine Nat.add_le_add_left (Nat.add_le_add ?_ ?_) 2
        · exact Finset.card_image_le.trans_eq (Finset.card_univ)
        · exact Finset.card_image_le.trans_eq (Finset.card_univ)
      _ = 2 + 2 * Fintype.card R := by omega
  rw [arcCount_eq_card_filter]
  change #A ≤ _
  rw [hpart, Finset.card_union_of_disjoint hdisj, hrem_eq]
  exact Nat.add_le_add_left hinc_le _

/-- **Brown–Harary theorem (division-free form, 1970)**: every finite loopless
directed-triangle-free digraph `D` on `V` satisfies `2 * D.arcCount ≤ Fintype.card V ^ 2`. -/
theorem IsLoopless.two_mul_arcCount_le_sq_of_isDirectedTriangleFree {D : Digraph V}
    (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree) :
    2 * D.arcCount ≤ Fintype.card V ^ 2 := by
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (E : Digraph W),
      Fintype.card W = n → E.IsLoopless → E.IsDirectedTriangleFree → 2 * E.arcCount ≤ n ^ 2 from
    this (Fintype.card V) D rfl hloop htri
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ E hn hEloop hEtri
    classical
    -- Step 1: If `E` is oriented, bound `E.arcCount ≤ n.choose 2`.
    by_cases hOr : E.IsOriented
    · have harc : E.arcCount ≤ n.choose 2 := hn ▸ hOr.arcCount_le_choose_two
      rw [Nat.choose_two_right] at harc
      have hmul : 2 * E.arcCount ≤ n * (n - 1) :=
        (Nat.mul_le_mul_left 2 harc).trans (Nat.mul_div_le (n * (n - 1)) 2)
      exact hmul.trans ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm)
    -- Step 2: Otherwise pick a bidirected pair `{u, v}`, delete it, and apply the IH.
    · rw [isOriented_iff] at hOr
      push Not at hOr
      obtain ⟨u, v, huv, hvu⟩ := hOr
      have hne : u ≠ v := hEloop.ne_of_adj huv
      have hcardUV : Fintype.card ({u, v} : Set W) = 2 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_pair hne]
      have hn2 : 2 ≤ n := by
        rw [← hn, ← hcardUV]
        exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      let R : Set W := ({u, v} : Set W)ᶜ
      have hcardR : Fintype.card R = n - 2 := by
        rw [Fintype.card_compl_set, hn, hcardUV]
      have hdel : E.arcCount ≤ (E.induce R).arcCount + (2 + 2 * (n - 2)) := by
        simpa [R, hcardR] using arcCount_le_induce_compl_pair_add hEloop hEtri huv hvu
      have hih : 2 * (E.induce R).arcCount ≤ (n - 2) ^ 2 :=
        ih (n - 2) (by omega) (E.induce R) hcardR (hEloop.induce R) (hEtri.induce R)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn2
      have hsub : 2 + k - 2 = k := by omega
      rw [hsub] at hdel hih
      calc
        2 * E.arcCount ≤ 2 * ((E.induce R).arcCount + (2 + 2 * k)) := Nat.mul_le_mul_left 2 hdel
        _ = 2 * (E.induce R).arcCount + 2 * (2 + 2 * k) := by ring
        _ ≤ k ^ 2 + 2 * (2 + 2 * k) := by gcongr
        _ = (2 + k) ^ 2 := by ring

/-- **Brown–Harary theorem (`ℕ`-division form)**: every finite loopless directed-triangle-free
digraph `D` on `V` has at most `Fintype.card V ^ 2 / 2` directed arcs. -/
theorem IsLoopless.arcCount_le_sq_div_two_of_isDirectedTriangleFree {D : Digraph V}
    (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree) :
    D.arcCount ≤ Fintype.card V ^ 2 / 2 := by
  have h := hloop.two_mul_arcCount_le_sq_of_isDirectedTriangleFree htri
  omega

/-- **Brown–Harary theorem (`ℤ`-floor form)**: every finite loopless directed-triangle-free digraph
`D` on `V` satisfies `(D.arcCount : ℤ) ≤ ⌊(Fintype.card V : ℝ) ^ 2 / 2⌋`. -/
theorem IsLoopless.arcCount_le_floor_sq_div_two_of_isDirectedTriangleFree {D : Digraph V}
    (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree) :
    (D.arcCount : ℤ) ≤ ⌊(Fintype.card V : ℝ) ^ 2 / 2⌋ := by
  refine Int.le_floor.mpr ?_
  have hR : (2 : ℝ) * (D.arcCount : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast hloop.two_mul_arcCount_le_sq_of_isDirectedTriangleFree htri
  push_cast
  linarith [hR]

/-- **Brown–Harary theorem (`ℝ`-floor form)**: every finite loopless directed-triangle-free
digraph `D` on `V` satisfies `(D.arcCount : ℝ) ≤ (⌊(Fintype.card V : ℝ) ^ 2 / 2⌋ : ℝ)`. -/
theorem IsLoopless.arcCount_real_le_floor_sq_div_two_of_isDirectedTriangleFree {D : Digraph V}
    (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree) :
    (D.arcCount : ℝ) ≤ (⌊(Fintype.card V : ℝ) ^ 2 / 2⌋ : ℝ) := by
  exact_mod_cast hloop.arcCount_le_floor_sq_div_two_of_isDirectedTriangleFree htri

end DirectedMantel

/-! ### 3. Extremal Sharpness and Necessity of Loop-Freeness -/

section Sharpness

/-- The balanced bidirected complete bipartite digraph on `Fin n`, partitioning `Fin n` into
`{u | u.1 < n / 2}` of size `n / 2` and `{u | ¬ u.1 < n / 2}` of size `n - n / 2` and placing
directed arcs in both directions between the two parts. -/
@[expose] def balancedBidirectedBipartite (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.val < n / 2 ↔ ¬ v.val < n / 2

/-- Definitional unfolding of `Digraph.balancedBidirectedBipartite`. -/
lemma balancedBidirectedBipartite_def (n : ℕ) :
    balancedBidirectedBipartite n = ⟨fun u v ↦ u.val < n / 2 ↔ ¬ v.val < n / 2⟩ := rfl

/-- Adjacency in `balancedBidirectedBipartite n` holds iff one endpoint lies below `n / 2` and the
other lies at or above `n / 2`. -/
@[simp, grind =] theorem balancedBidirectedBipartite_adj {n : ℕ} (u v : Fin n) :
    (balancedBidirectedBipartite n).Adj u v ↔ (u.val < n / 2 ↔ ¬ v.val < n / 2) := .rfl

/-- `balancedBidirectedBipartite n` is loopless for every `n : ℕ`. -/
theorem isLoopless_balancedBidirectedBipartite (n : ℕ) :
    (balancedBidirectedBipartite n).IsLoopless :=
  fun _ hv ↦ not_iff_self hv.symm

/-- `balancedBidirectedBipartite n` is symmetric for every `n : ℕ`. -/
theorem isSymmetric_balancedBidirectedBipartite (n : ℕ) :
    (balancedBidirectedBipartite n).IsSymmetric := by
  intro u v huv
  simp only [balancedBidirectedBipartite_adj] at huv ⊢
  tauto

/-- `balancedBidirectedBipartite n` contains no directed triangle for every `n : ℕ`. -/
theorem isDirectedTriangleFree_balancedBidirectedBipartite (n : ℕ) :
    (balancedBidirectedBipartite n).IsDirectedTriangleFree := by
  rw [(isLoopless_balancedBidirectedBipartite n).isDirectedTriangleFree_iff]
  rintro u v w ⟨h1, h2, h3⟩
  simp only [balancedBidirectedBipartite_adj] at h1 h2 h3
  tauto

private lemma card_filter_lt_half (n : ℕ) :
    #{u : Fin n | u.val < n / 2} = n / 2 := by
  refine (Finset.card_bij
    (fun (i : Fin (n / 2)) _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt (Nat.div_le_self n 2)⟩ : Fin n))
    (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    (fun u hu ↦ ⟨⟨u.val, (mem_filter.mp hu).2⟩, mem_univ _, rfl⟩)).symm.trans ?_
  simp

private lemma card_filter_not_lt_half (n : ℕ) :
    #{u : Fin n | ¬ u.val < n / 2} = n - n / 2 := by
  have hunion := Finset.filter_union_filter_not_eq (p := fun u : Fin n ↦ u.val < n / 2) Finset.univ
  have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ u.val < n / 2)
      (Finset.univ.filter fun u : Fin n ↦ ¬ u.val < n / 2) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hcard : #{u : Fin n | u.val < n / 2} + #{u : Fin n | ¬ u.val < n / 2} = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hleft := card_filter_lt_half n
  omega

private lemma two_mul_half_mul_sub_eq_sq_div_two (n : ℕ) :
    2 * ((n / 2) * (n - n / 2)) = n ^ 2 / 2 := by
  set q := n / 2
  rcases Nat.mod_two_eq_zero_or_one n with hr | hr
  · have hn : n = 2 * q := by omega
    have hsub : n - q = q := by omega
    rw [hsub, hn]
    have hsq : (2 * q) ^ 2 = 2 * (2 * (q * q)) := by ring
    rw [hsq, Nat.mul_div_right _ zero_lt_two]
  · have hn : n = 2 * q + 1 := by omega
    have hsub : n - q = q + 1 := by omega
    rw [hsub, hn]
    have hsq : (2 * q + 1) ^ 2 = 1 + 2 * (2 * (q * (q + 1))) := by ring
    rw [hsq, Nat.add_mul_div_left 1 _ zero_lt_two]
    simp

/-- `balancedBidirectedBipartite n` has `n ^ 2 / 2` directed arcs, attaining the Brown–Harary
upper bound for every `n : ℕ`. -/
theorem arcCount_balancedBidirectedBipartite (n : ℕ) :
    (balancedBidirectedBipartite n).arcCount = n ^ 2 / 2 := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  let A : Finset (Fin n) := Finset.univ.filter fun u ↦ u.val < n / 2
  let B : Finset (Fin n) := Finset.univ.filter fun u ↦ ¬ u.val < n / 2
  have houtA : ∀ u ∈ A, (balancedBidirectedBipartite n).outDegree u = n - n / 2 := by
    intro u hu
    have hu' : u.val < n / 2 := (mem_filter.mp hu).2
    rw [outDegree_eq_card_filter]
    have hset :
        (Finset.univ.filter fun v : Fin n ↦ (balancedBidirectedBipartite n).Adj u v) = B := by
      ext v; simp [B, hu']
    rw [hset]; exact card_filter_not_lt_half n
  have houtB : ∀ u ∈ B, (balancedBidirectedBipartite n).outDegree u = n / 2 := by
    intro u hu
    have hu' : ¬ u.val < n / 2 := (mem_filter.mp hu).2
    rw [outDegree_eq_card_filter]
    have hset :
        (Finset.univ.filter fun v : Fin n ↦ (balancedBidirectedBipartite n).Adj u v) = A := by
      ext v; simp [A, hu']
    rw [hset]; exact card_filter_lt_half n
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : A ∪ B = Finset.univ := Finset.filter_union_filter_not_eq _ Finset.univ
  rw [← hunion, Finset.sum_union hdisj,
    Finset.sum_congr rfl houtA, Finset.sum_congr rfl houtB,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hA : #A = n / 2 := card_filter_lt_half n
  have hB : #B = n - n / 2 := card_filter_not_lt_half n
  rw [hA, hB]
  calc
    n / 2 * (n - n / 2) + (n - n / 2) * (n / 2)
        = 2 * ((n / 2) * (n - n / 2)) := by ring
    _ = n ^ 2 / 2 := two_mul_half_mul_sub_eq_sq_div_two n

/-- Every loopless directed-triangle-free digraph on `V` of cardinality `n` has at most as many
arcs as `balancedBidirectedBipartite n`. -/
theorem IsLoopless.arcCount_le_balancedBidirectedBipartite {V : Type*} [Fintype V]
    {D : Digraph V} {n : ℕ} (hloop : D.IsLoopless) (htri : D.IsDirectedTriangleFree)
    (hn : Fintype.card V = n) :
    D.arcCount ≤ (balancedBidirectedBipartite n).arcCount := by
  rw [arcCount_balancedBidirectedBipartite, ← hn]
  exact hloop.arcCount_le_sq_div_two_of_isDirectedTriangleFree htri

/-- **Necessity of loop-freeness (part 1)**: the looped complete digraph `⊤` on `Fin 1` contains no
directed triangle. -/
theorem isDirectedTriangleFree_top_fin_one : (⊤ : Digraph (Fin 1)).IsDirectedTriangleFree :=
  isDirectedTriangleFree_of_card_lt_three ⊤ (by simp)

/-- **Necessity of loop-freeness (part 2)**: the looped complete digraph `⊤` on `Fin 1` strictly
exceeds the Brown–Harary bound `Fintype.card (Fin 1) ^ 2 / 2`. -/
theorem arcCount_top_fin_one_gt :
    Fintype.card (Fin 1) ^ 2 / 2 < (⊤ : Digraph (Fin 1)).arcCount := by
  simp [arcCount_top]

end Sharpness

end Digraph
