/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Unimodular Cycle Bases and Fundamental Cycle Matrices

This module develops orientation-based incidence factorizations of weighted and reduced multigraph
Laplacians, unimodular cycle bases (`Graph.Orientation.IsUnimodularCycleBasis`), and canonical
fundamental cycle matrices associated to spanning trees
(`Graph.Orientation.fundamentalCycleMatrix`) on finite multigraphs (`Graph α β`) under standard
Lean axioms.

## Main declarations

- `Graph.Orientation.incidenceMatrix_mul_diagonal_transpose_eq_weightedLaplacian`,
  `Graph.Orientation.reducedIncidenceMatrix_mul_diagonal_transpose_eq_reducedLaplacian`:
  incidence-matrix factorizations of the weighted and reduced multigraph Laplacians over any
  commutative ring.
- `Graph.Orientation.IsUnimodularCycleBasis`, `Graph.Orientation.isUnimodularCycleBasis_def`,
  `Graph.Orientation.IsUnimodularCycleBasis.forall_equiv`,
  `Graph.Orientation.IsUnimodularCycleBasis.map`: unimodular cycle bases, column-permutation
  invariance of the determinant condition, and preservation under ring homomorphisms.
- `Graph.Orientation.fundamentalCycleMatrix`, `Graph.Orientation.fundamentalCycleMatrix_def`,
  `Graph.Orientation.fundamentalCycleMatrix_apply_cotree`,
  `Graph.Orientation.incidenceMatrix_mul_fundamentalCycleMatrix`: canonical fundamental cycle
  matrix of a spanning tree, cotree identity block, and cycle-space membership.
- `Graph.Orientation.isUnimodularCycleBasis_fundamentalCycleMatrix`,
  `Graph.Orientation.isUnimodularCycleBasis_map_fundamentalCycleMatrix`,
  `Graph.Orientation.exists_isUnimodularCycleBasis_banana`: unimodularity of the fundamental cycle
  matrix over `ℤ` and over any commutative ring `R`, together with a concrete witness on the
  two-edge banana multigraph.

## References

* Michael Borinsky, Mathijs Fraaije, *Tropical sampling from Feynman measures*, arXiv:2504.09613
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Matrix
open scoped Graph

universe u v w

namespace Graph.Orientation

/-! ### 1. Incidence Factorizations of Weighted and Reduced Laplacians -/

section IncidenceLaplacian

variable {α : Type u} {β : Type v} {R : Type w} {G : Graph α β}

private lemma sum_edgeSet_subtype [Fintype E(G)] {M : Type*} [AddCommMonoid M] (f : E(G) → M) :
    (∑ e : E(G), f e) = ∑ e ∈ (Set.toFinite E(G)).toFinset,
      @dite M (e ∈ E(G)) (Classical.propDecidable _) (fun he ↦ f ⟨e, he⟩) (fun _ ↦ 0) := by
  classical
  refine Finset.sum_bij (fun e _ ↦ e.val) (fun e _ ↦
      (Set.toFinite E(G)).mem_toFinset.mpr e.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Set.toFinite E(G)).mem_toFinset.mp hb⟩, Finset.mem_univ _, rfl⟩)
    (fun e _ ↦ by simp [e.property])

/-- For any orientation `o` of a finite-edge multigraph `G`,
`o.incidenceMatrix R * Matrix.diagonal (fun e ↦ c e.1) * (o.incidenceMatrix R)ᵀ` equals the
weighted Laplacian `G.weightedLaplacian c`. -/
theorem incidenceMatrix_mul_diagonal_transpose_eq_weightedLaplacian [Fintype E(G)]
    [DecidableEq β] [CommRing R] (o : G.Orientation) (c : β → R) :
    o.incidenceMatrix R * Matrix.diagonal (fun e : E(G) ↦ c e.val) * (o.incidenceMatrix R)ᵀ =
      G.weightedLaplacian c := by
  classical
  ext x y; rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [sum_edgeSet_subtype]
  by_cases hxy : x = y
  · subst hxy
    rw [weightedLaplacian_apply_self, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G))]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heG := (Set.toFinite E(G)).mem_toFinset.mp he; set e₀ : E(G) := ⟨e, heG⟩
    simp only [heG, ↓reduceDIte]
    split_ifs with hnl
    · have hne : o.tail e₀ ≠ o.head e₀ := fun h ↦
        hnl.not_isLoopAt _ ((o.tail_eq_head_iff_isLoopAt e₀).mp h)
      rcases hnl.inc.eq_or_eq_of_isLink (o.isLink e₀) with htx | hhx
      · rw [← Subtype.ext htx.symm, o.incidenceMatrix_apply_tail_of_ne hne]; ring
      · rw [← Subtype.ext hhx.symm, o.incidenceMatrix_apply_head_of_ne hne]; ring
    · by_cases hinc : G.Inc e x.val
      · have hloop := hinc.isLoopAt_or_isNonloopAt.resolve_right hnl
        rw [o.incidenceMatrix_apply_of_isLoopAt hloop, zero_mul, zero_mul]
      · rw [o.incidenceMatrix_apply_of_not_inc hinc, zero_mul, zero_mul]
  · rw [weightedLaplacian_apply_of_ne _ _ hxy,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heG := (Set.toFinite E(G)).mem_toFinset.mp he; set e₀ : E(G) := ⟨e, heG⟩
    simp only [heG, ↓reduceDIte]
    split_ifs with hlink
    · have hne : o.tail e₀ ≠ o.head e₀ := fun h ↦
        hxy (by
          rcases (o.isLink e₀).eq_and_eq_or_eq_and_eq hlink with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
            exact Subtype.ext (by simp_all [Subtype.ext_iff]))
      rcases (o.isLink e₀).eq_and_eq_or_eq_and_eq hlink with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · rw [Subtype.ext hx.symm, Subtype.ext hy.symm,
          o.incidenceMatrix_apply_tail_of_ne hne, o.incidenceMatrix_apply_head_of_ne hne]; ring
      · rw [Subtype.ext hx.symm, Subtype.ext hy.symm,
          o.incidenceMatrix_apply_head_of_ne hne, o.incidenceMatrix_apply_tail_of_ne hne]; ring
    · rw [neg_zero, o.incidenceMatrix_apply, o.incidenceMatrix_apply]
      have hne1 : ¬(o.tail e₀ = x ∧ o.head e₀ = y) := fun ⟨ht, hh⟩ ↦
        hlink (ht ▸ hh ▸ o.isLink e₀)
      have hne2 : ¬(o.head e₀ = x ∧ o.tail e₀ = y) := fun ⟨hh, ht⟩ ↦
        hlink (hh ▸ ht ▸ (o.isLink e₀).symm)
      split_ifs <;> simp_all [e₀]

/-- The reduced incidence matrix factorization of `G.reducedLaplacian c v₀`. -/
theorem reducedIncidenceMatrix_mul_diagonal_transpose_eq_reducedLaplacian [Fintype E(G)]
    [DecidableEq β] [CommRing R] (o : G.Orientation) (v₀ : V(G)) (c : β → R) :
    o.reducedIncidenceMatrix v₀ R * Matrix.diagonal (fun e : E(G) ↦ c e.val) *
        (o.reducedIncidenceMatrix v₀ R)ᵀ = G.reducedLaplacian c v₀ := by
  ext v w
  rw [reducedLaplacian_apply, ← o.incidenceMatrix_mul_diagonal_transpose_eq_weightedLaplacian c]
  simp only [Matrix.mul_apply, reducedIncidenceMatrix_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply]

end IncidenceLaplacian

/-! ### 2. Unimodular Cycle Bases and Fundamental Cycle Matrices -/

section UnimodularCycleBasis

variable {α : Type u} {β : Type v} {R : Type w} {G : Graph α β}

/-- A matrix `M : Matrix E(G) ι R` is a unimodular cycle basis with respect to orientation `o`
and root `v₀` if `o.reducedIncidenceMatrix v₀ R * M = 0` and augmenting
`o.reducedIncidenceMatrix v₀ R` with `Mᵀ` yields a square matrix whose squared determinant equals
`((o.reducedIncidenceMatrix v₀ R) * (o.reducedIncidenceMatrix v₀ R)ᵀ).det ^ 2`. -/
def IsUnimodularCycleBasis {ι : Type*} [Fintype V(G)] [Fintype E(G)] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] [CommRing R]
    (o : G.Orientation) (v₀ : V(G)) (M : Matrix E(G) ι R) : Prop :=
  o.reducedIncidenceMatrix v₀ R * M = 0 ∧
    ∃ eqv : ({v : V(G) // v ≠ v₀} ⊕ ι) ≃ E(G),
      ((Matrix.fromRows (o.reducedIncidenceMatrix v₀ R) Mᵀ).submatrix id eqv).det ^ 2 =
        (o.reducedIncidenceMatrix v₀ R * (o.reducedIncidenceMatrix v₀ R)ᵀ).det ^ 2

/-- Unfolding characterization of `Graph.Orientation.IsUnimodularCycleBasis`. -/
theorem isUnimodularCycleBasis_def {ι : Type*} [Fintype V(G)] [Fintype E(G)] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] [CommRing R]
    (o : G.Orientation) (v₀ : V(G)) (M : Matrix E(G) ι R) :
    o.IsUnimodularCycleBasis v₀ M ↔
      o.reducedIncidenceMatrix v₀ R * M = 0 ∧
        ∃ eqv : ({v : V(G) // v ≠ v₀} ⊕ ι) ≃ E(G),
          ((Matrix.fromRows (o.reducedIncidenceMatrix v₀ R) Mᵀ).submatrix id eqv).det ^ 2 =
            (o.reducedIncidenceMatrix v₀ R * (o.reducedIncidenceMatrix v₀ R)ᵀ).det ^ 2 := by
  rw [IsUnimodularCycleBasis]

/-- The squared determinant condition in `IsUnimodularCycleBasis` holds for every column
equivalence `eqv : ({v : V(G) // v ≠ v₀} ⊕ ι) ≃ E(G)`. -/
theorem IsUnimodularCycleBasis.forall_equiv {ι : Type*} [Fintype V(G)] [Fintype E(G)] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] [CommRing R] {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι R} (hM : o.IsUnimodularCycleBasis v₀ M)
    (eqv : ({v : V(G) // v ≠ v₀} ⊕ ι) ≃ E(G)) :
    ((Matrix.fromRows (o.reducedIncidenceMatrix v₀ R) Mᵀ).submatrix id eqv).det ^ 2 =
      (o.reducedIncidenceMatrix v₀ R * (o.reducedIncidenceMatrix v₀ R)ᵀ).det ^ 2 := by
  obtain ⟨eqv₀, heqv₀⟩ := hM.2
  let σ : Equiv.Perm ({v : V(G) // v ≠ v₀} ⊕ ι) := eqv.trans eqv₀.symm
  have hsub : (Matrix.fromRows (o.reducedIncidenceMatrix v₀ R) Mᵀ).submatrix id eqv =
      ((Matrix.fromRows (o.reducedIncidenceMatrix v₀ R) Mᵀ).submatrix id eqv₀).submatrix
        id σ := by ext r c; simp [σ]
  rw [hsub, Matrix.det_permute' σ _, mul_pow]
  have hsq : ((Equiv.Perm.sign σ : ℤ) : R) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [hsq, one_mul, heqv₀]

/-- Scalar ring homomorphisms preserve `IsUnimodularCycleBasis`. -/
theorem IsUnimodularCycleBasis.map {ι : Type*} [Fintype V(G)] [Fintype E(G)] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] [CommRing R] {S : Type*} [CommRing S]
    {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι R}
    (hM : o.IsUnimodularCycleBasis v₀ M) (f : R →+* S) :
    o.IsUnimodularCycleBasis v₀ (M.map f) := by
  refine ⟨by rw [← o.map_reducedIncidenceMatrix v₀ f, ← Matrix.map_mul, hM.1]; ext; simp, ?_⟩
  obtain ⟨eqv, heqv⟩ := hM.2; refine ⟨eqv, ?_⟩
  have hmap₁ :
      (Matrix.fromRows (o.reducedIncidenceMatrix v₀ S) (M.map f)ᵀ).submatrix id eqv =
        ((Matrix.fromRows (o.reducedIncidenceMatrix v₀ R) Mᵀ).submatrix id eqv).map f := by
    rw [← o.map_reducedIncidenceMatrix v₀ f, ← Matrix.transpose_map, ← Matrix.fromRows_map,
      Matrix.submatrix_map]
  have hmap₂ : o.reducedIncidenceMatrix v₀ S * (o.reducedIncidenceMatrix v₀ S)ᵀ =
      (o.reducedIncidenceMatrix v₀ R * (o.reducedIncidenceMatrix v₀ R)ᵀ).map f := by
    rw [← o.map_reducedIncidenceMatrix v₀ f, ← Matrix.transpose_map, ← Matrix.map_mul]
  have hdet₁ := congr_arg (· ^ 2) (RingHom.map_det f
    ((Matrix.fromRows (o.reducedIncidenceMatrix v₀ R) Mᵀ).submatrix id eqv))
  have hdet₂ := congr_arg (· ^ 2) (RingHom.map_det f
    (o.reducedIncidenceMatrix v₀ R * (o.reducedIncidenceMatrix v₀ R)ᵀ))
  simp only [RingHom.mapMatrix_apply, ← map_pow] at hdet₁ hdet₂
  rw [hmap₁, hmap₂, ← hdet₁, ← hdet₂, heqv]

private noncomputable def walkChain (o : G.Orientation) {T₀ : Set β} (hT₀ : T₀ ⊆ E(G)) :
    ∀ {x y : α}, (G.restrict T₀).Walk x y → E(G) → ℤ
  | _, _, .nil => fun _ ↦ 0
  | x, _, .cons e h p => fun e' ↦
    let heG : e ∈ E(G) := hT₀ (by rw [restrict_isLink] at h; exact h.1)
    let s : ℤ := @ite ℤ ((o.tail ⟨e, heG⟩).val = x) (Classical.propDecidable _) 1 (-1)
    @ite ℤ (e'.val = e) (Classical.propDecidable _) s 0 + walkChain o hT₀ p e'

private lemma walkChain_eq_walkRec (o : G.Orientation) {T₀ : Set β} (hT₀ : T₀ ⊆ E(G))
    {x y : α} (p : (G.restrict T₀).Walk x y) (e : E(G)) :
    walkChain o hT₀ p e =
      Graph.Walk.rec (motive := fun _ _ _ ↦ ℤ) 0
        (fun {x _ _} e' h _ acc ↦
          let heG : e' ∈ E(G) := hT₀ (by rw [restrict_isLink] at h; exact h.1)
          let s : ℤ := @ite ℤ ((o.tail ⟨e', heG⟩).val = x) (Classical.propDecidable _) 1 (-1)
          @ite ℤ (e.val = e') (Classical.propDecidable _) s 0 + acc) p := by
  induction p with
  | nil => rfl
  | @cons x z y e' h p ih =>
    simp only [walkChain, ih]

private lemma walkChain_eq_zero_of_notMem (o : G.Orientation) {T₀ : Set β} (hT₀ : T₀ ⊆ E(G))
    {x y : α} (p : (G.restrict T₀).Walk x y) {e' : E(G)} (he' : e'.val ∉ T₀) :
    walkChain o hT₀ p e' = 0 := by
  induction p with
  | nil => rfl
  | @cons x z y e h p ih =>
    have hne : e'.val ≠ e := fun heq ↦ he' (heq ▸ (by rw [restrict_isLink] at h; exact h.1))
    simp [walkChain, hne, ih]

private lemma incidenceMatrix_mulVec_walkChain [Fintype E(G)] (o : G.Orientation) {T₀ : Set β}
    (hT₀ : T₀ ⊆ E(G)) {x y : α} (p : (G.restrict T₀).Walk x y) (w : V(G)) :
    (o.incidenceMatrix ℤ *ᵥ walkChain o hT₀ p) w =
      @ite ℤ (w.val = x) (Classical.propDecidable _) 1 0 -
        @ite ℤ (w.val = y) (Classical.propDecidable _) 1 0 := by
  classical
  induction p with
  | nil => simp [walkChain, Matrix.mulVec, dotProduct]
  | @cons x z y e h p ih =>
    have hlink : e ∈ T₀ ∧ G.IsLink e x z := by rwa [restrict_isLink] at h
    set e₀ : E(G) := ⟨e, hT₀ hlink.1⟩
    set s : ℤ := @ite ℤ ((o.tail e₀).val = x) (Classical.propDecidable _) 1 (-1)
    have hstep : o.incidenceMatrix ℤ w e₀ * s =
        @ite ℤ (w.val = x) (Classical.propDecidable _) 1 0 -
          @ite ℤ (w.val = z) (Classical.propDecidable _) 1 0 := by
      by_cases hxz : x = z
      · subst hxz
        rw [o.incidenceMatrix_apply_of_isLoopAt (e := e₀) (x := x) hlink.2, zero_mul, sub_self]
      · rcases (o.isLink e₀).eq_and_eq_or_eq_and_eq hlink.2 with _ | _ <;>
          · rw [o.incidenceMatrix_apply]; simp only [s, Subtype.ext_iff] at *
            split_ifs <;> simp_all
    have hmul : (o.incidenceMatrix ℤ *ᵥ walkChain o hT₀ (Graph.Walk.cons e h p)) w =
        o.incidenceMatrix ℤ w e₀ * s + (o.incidenceMatrix ℤ *ᵥ walkChain o hT₀ p) w := by
      simp only [Matrix.mulVec, dotProduct, walkChain, mul_add]; rw [Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_eq_single e₀ (fun e' _ hne ↦ by
          simp [show e'.val ≠ e from fun heq ↦ hne (Subtype.ext heq)])
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]; simp [e₀, s]
    rw [hmul, hstep, ih]; ring

/-- The canonical fundamental cycle matrix associated to a spanning tree `T₀ ∈ G.spanningTreeSets`
and orientation `o`, indexed by cotree edges `{e : E(G) // e.1 ∉ T₀}`. -/
noncomputable def fundamentalCycleMatrix (o : G.Orientation) {T₀ : Set β}
    (hT₀ : T₀ ∈ G.spanningTreeSets) : Matrix E(G) {e : E(G) // e.val ∉ T₀} ℤ :=
  fun e f ↦
    let hv : (o.head f.val).val ∈ V(G.restrict T₀) := by simp
    let hu : (o.tail f.val).val ∈ V(G.restrict T₀) := by simp
    let p := (hT₀.2.isTree.existsUnique_isPath hv hu).choose
    @ite ℤ (e = f.val) (Classical.propDecidable _) 1 0 + walkChain o hT₀.1 p e

/-- Unfolding characterization of `Graph.Orientation.fundamentalCycleMatrix`. -/
theorem fundamentalCycleMatrix_def (o : G.Orientation) {T₀ : Set β}
    (hT₀ : T₀ ∈ G.spanningTreeSets) :
    o.fundamentalCycleMatrix hT₀ = fun (e : E(G)) (f : {e : E(G) // e.val ∉ T₀}) ↦
      let hv : (o.head f.val).val ∈ V(G.restrict T₀) := by simp
      let hu : (o.tail f.val).val ∈ V(G.restrict T₀) := by simp
      let p := (hT₀.2.isTree.existsUnique_isPath hv hu).choose
      @ite ℤ (e = f.val) (Classical.propDecidable _) 1 0 +
        Graph.Walk.rec (motive := fun _ _ _ ↦ ℤ) 0
          (fun {x _ _} e' h _ acc ↦
            let heG : e' ∈ E(G) := hT₀.1 (by rw [restrict_isLink] at h; exact h.1)
            let s : ℤ := @ite ℤ ((o.tail ⟨e', heG⟩).val = x) (Classical.propDecidable _) 1 (-1)
            @ite ℤ (e.val = e') (Classical.propDecidable _) s 0 + acc) p := by
  ext e f
  dsimp only [fundamentalCycleMatrix]
  rw [walkChain_eq_walkRec]

/-- On any cotree edge `e ∉ T₀`, `fundamentalCycleMatrix` equals the identity block. -/
theorem fundamentalCycleMatrix_apply_cotree [DecidableEq β] (o : G.Orientation) {T₀ : Set β}
    (hT₀ : T₀ ∈ G.spanningTreeSets) {e : E(G)} (he : e.val ∉ T₀)
    (f : {e : E(G) // e.val ∉ T₀}) :
    o.fundamentalCycleMatrix hT₀ e f = if e = f.val then 1 else 0 := by
  classical
  simp only [fundamentalCycleMatrix, walkChain_eq_zero_of_notMem _ _ _ he, add_zero]
  split_ifs <;> simp_all

/-- Every column of `o.fundamentalCycleMatrix hT₀` lies in the kernel of `o.incidenceMatrix ℤ`. -/
theorem incidenceMatrix_mul_fundamentalCycleMatrix [Fintype E(G)] (o : G.Orientation)
    {T₀ : Set β} (hT₀ : T₀ ∈ G.spanningTreeSets) :
    o.incidenceMatrix ℤ * o.fundamentalCycleMatrix hT₀ = 0 := by
  classical
  ext w f; simp only [Matrix.mul_apply, Matrix.zero_apply, fundamentalCycleMatrix]
  set p := (hT₀.2.isTree.existsUnique_isPath
    (show (o.head f.val).val ∈ V(G.restrict T₀) by simp)
    (show (o.tail f.val).val ∈ V(G.restrict T₀) by simp)).choose
  have hsum : ∑ e : E(G), o.incidenceMatrix ℤ w e *
      (@ite ℤ (e = f.val) (Classical.propDecidable _) 1 0 + walkChain o hT₀.1 p e) =
      o.incidenceMatrix ℤ w f.val + (o.incidenceMatrix ℤ *ᵥ walkChain o hT₀.1 p) w := by
    simp only [mul_add, Matrix.mulVec, dotProduct]; rw [Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single f.val (fun _ _ hne ↦ by simp [hne])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]; simp
  rw [hsum, incidenceMatrix_mulVec_walkChain, o.incidenceMatrix_apply]
  simp only [Subtype.ext_iff, @eq_comm _ (o.tail f.val).val w.val, @eq_comm _
      (o.head f.val).val w.val]
  split_ifs <;> ring

/-- The fundamental cycle matrix of any spanning tree is a unimodular cycle basis over `ℤ`. -/
theorem isUnimodularCycleBasis_fundamentalCycleMatrix [Fintype V(G)] [Fintype E(G)]
    [DecidableEq α] [DecidableEq β] (o : G.Orientation) (v₀ : V(G)) {T₀ : Set β}
    (hT₀ : T₀ ∈ G.spanningTreeSets) [Fintype {e : E(G) // e.val ∉ T₀}] :
    o.IsUnimodularCycleBasis v₀ (o.fundamentalCycleMatrix hT₀) := by
  classical
  have hAM : o.reducedIncidenceMatrix v₀ ℤ * o.fundamentalCycleMatrix hT₀ = 0 := by
    ext v f
    simpa [Matrix.mul_apply, o.reducedIncidenceMatrix_apply] using
      congr_fun (congr_fun (o.incidenceMatrix_mul_fundamentalCycleMatrix hT₀) v.val) f
  refine ⟨hAM, ?_⟩
  let T := G.restrict T₀; have hST : T.IsSpanningTree G := hT₀.2; have hTree := hST.isTree
  let _ : Fintype V(T) := ‹Fintype V(G)›
  have _ : Finite E(T) := hTree.finite_edgeSet
  let _ : Fintype E(T) := Fintype.ofFinite E(T)
  let rootT : V(T) := ⟨v₀.val, by simp [T, v₀.property]⟩
  let T₁ := {e : E(G) // e.val ∈ T₀}; let _ : Fintype T₁ := Fintype.ofFinite T₁
  let eT₁ : T₁ ≃ E(T) :=
    { toFun := fun e ↦ ⟨e.val.val, by rw [edgeSet_restrict]; exact ⟨e.val.property, e.property⟩⟩
      invFun := fun e ↦
        have he : e.val ∈ E(G) ∧ e.val ∈ T₀ := by simpa [T, edgeSet_restrict] using e.property
        ⟨⟨e.val, he.1⟩, he.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eV : {v : V(G) // v ≠ v₀} ≃ {v : V(T) // v ≠ rootT} :=
    { toFun := fun v ↦ ⟨⟨v.val.val, by simp [T, v.val.property]⟩, fun h ↦ v.property (Subtype.ext
        (congrArg _ h))⟩
      invFun := fun v ↦
        ⟨⟨v.val.val, by simpa [T] using v.val.property⟩, fun h ↦ v.property (Subtype.ext
            (congrArg _ h))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eT : {v : V(G) // v ≠ v₀} ≃ T₁ := Fintype.equivOfCardEq <| by
    rw [Fintype.card_congr eV, hTree.card_ne_root_eq_card_edgeSet rootT, ← Fintype.card_congr eT₁]
  let eTree : {v : V(T) // v ≠ rootT} ≃ E(T) := eV.symm.trans (eT.trans eT₁)
  have hdetTree :=
    o.det_reducedIncidenceMatrix_eq_one_or_neg_one_of_isSpanningTree (R := ℤ) hST rootT eTree
  let A := o.reducedIncidenceMatrix v₀ ℤ
  let A_T : Matrix {v : V(G) // v ≠ v₀} {v : V(G) // v ≠ v₀} ℤ :=
    A.submatrix id (fun v ↦ (eT v).val)
  have hAT_eq :
      A_T = (((o.restrict hST.le).reducedIncidenceMatrix rootT ℤ).submatrix id eTree).submatrix
        eV eV := by
    ext v w; simp only [A_T, A, Matrix.submatrix_apply, id_eq]
    rw [o.reducedIncidenceMatrix_restrict_apply (R := ℤ) hST.le rootT (eV v) (eTree (eV w))]; rfl
  have hAT_pm : A_T.det = 1 ∨ A_T.det = -1 := by rwa [hAT_eq, Matrix.det_submatrix_equiv_self]
  let ι := {e : E(G) // e.val ∉ T₀}
  let eqv : ({v : V(G) // v ≠ v₀} ⊕ ι) ≃ E(G) :=
    { toFun := Sum.elim (fun v ↦ (eT v).val) Subtype.val
      invFun := fun e ↦ if he : e.val ∈ T₀ then Sum.inl (eT.symm ⟨e, he⟩) else Sum.inr ⟨e, he⟩
      left_inv := fun x ↦ by
        rcases x with v | f <;> dsimp <;> split_ifs with h
        · exact congrArg Sum.inl (eT.symm_apply_apply v)
        · exact absurd (eT v).property h
        · exact absurd h f.property
        · rfl
      right_inv := fun e ↦ by
        dsimp; split_ifs with h
        · exact congrArg Subtype.val (eT.apply_symm_apply ⟨e, h⟩)
        · rfl }
  refine ⟨eqv, ?_⟩
  let M := o.fundamentalCycleMatrix hT₀
  let A_C : Matrix {v : V(G) // v ≠ v₀} ι ℤ := A.submatrix id Subtype.val
  let M_T : Matrix {v : V(G) // v ≠ v₀} ι ℤ := M.submatrix (fun v ↦ (eT v).val) id
  let B := (Matrix.fromRows A Mᵀ).submatrix id eqv
  have hcot : ∀ f g : ι, M g.val f = if g = f then 1 else 0 := fun f g ↦ by
    dsimp only [M]
    rw [o.fundamentalCycleMatrix_apply_cotree hT₀ g.property f]
    simp [Subtype.coe_inj]
  have hB : B = Matrix.fromBlocks A_T A_C M_Tᵀ 1 := by
    ext r c; rcases r with v | f <;> rcases c with w | g <;>
      first | rfl | simp [B, eqv, Matrix.one_apply, hcot, eq_comm]
  have hcols : A.submatrix id eqv = Matrix.fromCols A_T A_C := by
    ext v c; rcases c with w | f <;> rfl
  have hblock_mul : A_T * M_T + A_C = 0 := by
    have hmul := Matrix.submatrix_mul_equiv A M id eqv id
    have hrows : M.submatrix eqv id = Matrix.fromRows M_T (1 : Matrix ι ι ℤ) := by
      ext r f; rcases r with v | g <;> [rfl; simp [eqv, Matrix.one_apply, hcot]]
    rw [hcols, hrows, Matrix.fromCols_mul_fromRows, Matrix.mul_one, hAM] at hmul; exact hmul
  have hAA : A * Aᵀ = A_T * A_Tᵀ + A_C * A_Cᵀ := by
    have h1 := Matrix.submatrix_mul_equiv A Aᵀ id eqv id
    rw [← Matrix.transpose_submatrix, hcols, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows] at h1; exact h1.symm
  have hMA : M_Tᵀ * A_Tᵀ = -A_Cᵀ := by
    rw [← Matrix.transpose_mul, eq_neg_of_add_eq_zero_left hblock_mul, Matrix.transpose_neg]
  have hdet_mul : B.det * A_Tᵀ.det = (A * Aᵀ).det := by
    rw [hB, Matrix.det_fromBlocks_one₂₂, ← Matrix.det_mul, Matrix.sub_mul, Matrix.mul_assoc, hMA,
      Matrix.mul_neg, sub_neg_eq_add, hAA]
  have hsq : A_Tᵀ.det ^ 2 = 1 := by
    rw [Matrix.det_transpose]; rcases hAT_pm with h | h <;> rw [h] <;> simp
  calc B.det ^ 2 = B.det ^ 2 * A_Tᵀ.det ^ 2 := by rw [hsq, mul_one]
    _ = (B.det * A_Tᵀ.det) ^ 2 := by ring
    _ = (A * Aᵀ).det ^ 2 := by rw [hdet_mul]

/-- The integer fundamental cycle matrix cast into any commutative ring `R` is a unimodular cycle
basis. -/
theorem isUnimodularCycleBasis_map_fundamentalCycleMatrix [Fintype V(G)] [Fintype E(G)]
    [DecidableEq α] [DecidableEq β] (o : G.Orientation) (v₀ : V(G)) {T₀ : Set β}
    (hT₀ : T₀ ∈ G.spanningTreeSets) [Fintype {e : E(G) // e.val ∉ T₀}]
    (R : Type w) [CommRing R] :
    o.IsUnimodularCycleBasis v₀ ((o.fundamentalCycleMatrix hT₀).map (Int.castRingHom R)) :=
  (o.isUnimodularCycleBasis_fundamentalCycleMatrix v₀ hT₀).map (Int.castRingHom R)

end UnimodularCycleBasis

/-! ### 3. Concrete Witness -/

section Witnesses

private lemma spanningTreeSets_banana_univ_fin2 :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set Bool)).spanningTreeSets =
      {{false}, {true}} := by
  let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
  have hVcard : V(G).ncard = 2 := by
    rw [show V(G) = {(0 : Fin 2), 1} from by ext x; simp [G]]
    exact Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1)
  ext T; rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
  simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
    cases e <;> [exact Or.inl rfl; exact Or.inr rfl]
  · have htr : ∀ c : Bool, G.restrict {c} = Graph.banana (0 : Fin 2) 1 {c} :=
      fun c ↦ by ext <;> simp [G]
    rcases h with rfl | rfl <;> exact ⟨by simp [G],
      htr _ ▸ componentCount_eq_one_iff.mp (componentCount_banana (singleton_nonempty _)),
      by rw [Set.ncard_singleton, hVcard]⟩

/-- Non-vacuity witness on the 2-edge banana graph: its fundamental cycle matrix provides a
concrete unimodular cycle basis. -/
theorem exists_isUnimodularCycleBasis_banana :
    let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
    ∃ (_ : Fintype V(G)) (_ : Fintype E(G)) (o : G.Orientation) (v₀ : V(G))
      (T₀ : Set Bool) (hT₀ : T₀ ∈ G.spanningTreeSets)
      (_ : Fintype {e : E(G) // e.val ∉ T₀}),
      o.IsUnimodularCycleBasis v₀ (o.fundamentalCycleMatrix hT₀) := by
  classical
  intro G
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  let o : G.Orientation :=
    { tail := fun _ ↦ ⟨0, by simp [G]⟩, head := fun _ ↦ ⟨1, by simp [G]⟩
      isLink := fun e ↦ by simp [G] }
  let T₀ : Set Bool := {false}
  have hT₀ : T₀ ∈ G.spanningTreeSets := by
    rw [spanningTreeSets_banana_univ_fin2]; simp [T₀]
  let _ : Fintype {e : E(G) // e.val ∉ T₀} := Fintype.ofFinite _
  exact ⟨inferInstance, inferInstance, o, ⟨0, by simp [G]⟩, T₀, hT₀, inferInstance,
    o.isUnimodularCycleBasis_fundamentalCycleMatrix ⟨0, by simp [G]⟩ hT₀⟩

end Witnesses

end Graph.Orientation
