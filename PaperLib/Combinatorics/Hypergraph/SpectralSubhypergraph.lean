module

public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor

import PaperLib.Combinatorics.Hypergraph.SpectralDigraph
import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
import Mathlib.Tactic.FinCases

/-!
# Spectral Radius of Subhypergraphs and Connected Components

This module develops spectral-radius decomposition and strict subhypergraph monotonicity for
uniform hypergraphs via Qi's adjacency tensor `H.adjTensor r`
(`PaperLib.Combinatorics.Hypergraph.SpectralTensor`) and Perron–Frobenius theory
(`PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius`):

1. **Uniform adjacency tensor bridge and Perron vectors**: exact evaluation identity
   `TauCeti.UniformHypergraph.eval_adjTensor_eq` relating
   `Hypermatrix.eval (H.toHypergraph.adjTensor r) x` to
   `(r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v`, contraction formula `contract_adjTensor_eq`, and
   existence and strict positivity of the Perron eigenvector on the nonnegative `ℓ_r` unit sphere
   (`TauCeti.UniformHypergraph.exists_perronVector`).
2. **Connected-component spectral radius decomposition**: for `2 ≤ r`, the spectral radius of a
   spanning `r`-uniform hypergraph equals the maximum of the spectral radii of its connected
   components (`Hypergraph.spectralRadius_eq_sup_components`), yielding a nonempty connected
   vertex-induced subhypergraph `H_U` preserving both the spectral radius and Berge-`F`-freeness
   (`TauCeti.UniformHypergraph.exists_connected_component_spectralRadius_eq`).
3. **Strict subhypergraph and embedding monotonicity**: deleting at least one hyperedge from a
   connected `r`-uniform hypergraph (`2 ≤ r`) strictly decreases its spectral radius
   (`TauCeti.UniformHypergraph.spectralRadius_lt_of_ssubset`), and embedding a smaller-order
   `r`-uniform hypergraph into a connected `r`-uniform hypergraph strictly decreases its spectral
   radius (`TauCeti.UniformHypergraph.spectralRadius_lt_of_mapEmb`).
4. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` witnesses on `Fin 2`, `Fin 3`,
   and `Fin 4` demonstrating component decomposition, strict embedding monotonicity in uniformities
   `2` and `3`, and sharpness of the connectedness hypothesis.

## Main declarations

- `Hypergraph.spectralRadius_induce_le`, `Hypergraph.spectralRadius_eq_sup_components`
- `TauCeti.UniformHypergraph.toHypergraph_edgeFinset`,
  `TauCeti.UniformHypergraph.toHypergraph_incEdgeFinset`,
  `TauCeti.UniformHypergraph.eval_adjTensor_eq`,
  `TauCeti.UniformHypergraph.contract_adjTensor_eq`,
  `TauCeti.UniformHypergraph.exists_perronVector`
- `TauCeti.UniformHypergraph.spectralRadius_mapEmb`,
  `TauCeti.UniformHypergraph.isBergeFree_of_mapEmb_edges_subset`,
  `TauCeti.UniformHypergraph.restrictSubtype`,
  `TauCeti.UniformHypergraph.exists_connected_component_spectralRadius_eq`
- `TauCeti.UniformHypergraph.spectralRadius_lt_of_ssubset`,
  `TauCeti.UniformHypergraph.spectralRadius_lt_of_mapEmb`
- `Hypergraph.twoDisjointEdgesTwoFin4`,
  `Hypergraph.edges_twoDisjointEdgesTwoFin4`,
  `Hypergraph.exists_disconnected_spectralRadius_component_witness`,
  `Hypergraph.exists_spectralRadius_strict_mono_and_disconnected_witnesses`

## References

* Lihua Feng, Lu Lu, Tingzeng Wu, *Spectral extremal hypergraphs without long Berge cycles*,
  arXiv:2609.25030 (2026) (source licensed under CC0 1.0).
-/

public section

open scoped Finset

namespace Hypergraph

/-! ### Connected-component spectral radius decomposition -/

section Components

/-- Passing to a vertex-induced subhypergraph `H.induce C` does not increase the adjacency
spectral radius (`2 ≤ r`). -/
theorem spectralRadius_induce_le {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [Nonempty V]
    (H : Hypergraph V) (C : Set V) :
    (H.induce C).spectralRadius r ≤ H.spectralRadius r := by
  rw [spectralRadius_def, spectralRadius_def]
  refine Hypermatrix.spectralRadius_mono hr ((H.induce C).isSymmetric_adjTensor r)
    ((H.induce C).isNonneg_adjTensor r) (H.isSymmetric_adjTensor r) fun m ↦ ?_
  classical
  rw [adjTensor_apply, adjTensor_apply]
  split_ifs with hC hH hH
  · exact le_rfl
  · exact absurd hC.1 hH
  · positivity
  · exact le_rfl

/-- **Connected-component spectral radius decomposition.** For `2 ≤ r`, the adjacency spectral
radius of a spanning `r`-uniform hypergraph `H` on a finite nonempty vertex type `V` equals the
maximum of `(H.induce C).spectralRadius r` over all connected components `C ∈ H.components`. -/
theorem spectralRadius_eq_sup_components {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V]
    [Nonempty V] {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform r) :
    let hfin := H.finite_components (Set.toFinite V(H))
    let hne : hfin.toFinset.Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact (Set.Finite.toFinset_nonempty _).mpr
        ⟨H.componentOf v, H.componentOf_mem_components (hV.symm ▸ Set.mem_univ v)⟩
    H.spectralRadius r = hfin.toFinset.sup' hne (fun C ↦ (H.induce C).spectralRadius r) := by
  classical
  intro hfin hne
  set S : Finset (Set V) := hfin.toFinset
  set M : ℝ := S.sup' hne (fun C ↦ (H.induce C).spectralRadius r)
  refine le_antisymm ?_ (Finset.sup'_le hne _ fun C _ ↦ H.spectralRadius_induce_le hr C)
  have hr1 : 1 ≤ r := by omega
  have hr0 : r ≠ 0 := by omega
  have hU_ind : ∀ C : Set V, (H.induce C).IsUniform r := fun C _ he ↦ hU _ he.1
  have hmemS : ∀ {C : Set V}, C ∈ S ↔ C ∈ H.components := fun {C} ↦ hfin.mem_toFinset
  have hEdgePart : H.edgeFinset = S.biUnion (fun C ↦ (H.induce C).edgeFinset) := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_biUnion, mem_induce_edgeSet_iff, hmemS]
    refine ⟨fun heE ↦ ?_, fun ⟨_, _, heE, _⟩ ↦ heE⟩
    obtain ⟨u, hu⟩ := hU.hasNonemptyEdges hr1 _ heE
    exact ⟨H.componentOf u, H.componentOf_mem_components (hV.symm ▸ Set.mem_univ u), heE,
      H.subset_componentOf_of_mem_edgeSet heE hu⟩
  have hDisj : Set.PairwiseDisjoint (S : Set (Set V)) (fun C ↦ (H.induce C).edgeFinset) := by
    intro C₁ hC₁ C₂ hC₂ hneC
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_edgeFinset, mem_induce_edgeSet_iff] at he₁ he₂
    obtain ⟨u, hu⟩ := hU.hasNonemptyEdges hr1 _ he₁.1
    exact (H.pairwiseDisjoint_components (hmemS.mp hC₁) (hmemS.mp hC₂) hneC).notMem_of_mem_left
      (he₁.2 hu) (he₂.2 hu)
  let x : V → ℝ := Hypermatrix.principalEigenvector hr (H.adjTensor r)
  have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r V :=
    Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr _
  have hx_eval : H.spectralRadius r = Hypermatrix.eval (H.adjTensor r) x :=
    Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
      (H.isSymmetric_adjTensor r) (H.isNonneg_adjTensor r)
  have hcomp_bound : ∀ C ∈ S,
      Hypermatrix.eval ((H.induce C).adjTensor r) x ≤
        M * ∑ v : V, (if v ∈ C then x v else 0) ^ r := by
    intro C hC
    let xC : V → ℝ := fun v ↦ if v ∈ C then x v else 0
    have hxC_nn : xC ∈ Hypermatrix.nonnegOrthant V := fun v ↦ by
      dsimp only [xC]; split_ifs; exacts [hx_sph.1 v, le_rfl]
    have heval_eq : Hypermatrix.eval ((H.induce C).adjTensor r) x =
        Hypermatrix.eval ((H.induce C).adjTensor r) xC := by
      rw [(H.induce C).eval_adjTensor hr1 (hU_ind C) x,
        (H.induce C).eval_adjTensor hr1 (hU_ind C) xC]
      congr 1
      refine Finset.sum_congr rfl fun e he ↦ Finset.prod_congr rfl fun v hv ↦ ?_
      have heC : (e : Set V) ⊆ C := (mem_induce_edgeSet_iff.mp (mem_edgeFinset.mp he)).2
      exact (ite_eq_left (heC hv)).symm
    have hray : Hypermatrix.eval ((H.induce C).adjTensor r) xC ≤
        (H.induce C).spectralRadius r * ∑ v : V, xC v ^ r :=
      Hypermatrix.eval_le_spectralRadius_mul_sum_pow hr
        ((H.induce C).isSymmetric_adjTensor r) ((H.induce C).isNonneg_adjTensor r) hxC_nn
    have hleM : (H.induce C).spectralRadius r ≤ M :=
      Finset.le_sup' (f := fun C ↦ (H.induce C).spectralRadius r) hC
    have hsum_nn : 0 ≤ ∑ v : V, xC v ^ r :=
      Finset.sum_nonneg fun v _ ↦ pow_nonneg (hxC_nn v) r
    exact heval_eq.trans_le (hray.trans (mul_le_mul_of_nonneg_right hleM hsum_nn))
  have hsum_norm : (∑ C ∈ S, ∑ v : V, (if v ∈ C then x v else 0) ^ r) = 1 := by
    rw [Finset.sum_comm]
    have hv_eq : ∀ v : V, (∑ C ∈ S, (if v ∈ C then x v else 0) ^ r) = x v ^ r := by
      intro v
      have hvV : v ∈ V(H) := hV.symm ▸ Set.mem_univ v
      have hCv : H.componentOf v ∈ S := hmemS.mpr (H.componentOf_mem_components hvV)
      rw [Finset.sum_eq_single (H.componentOf v)]
      · rw [ite_eq_left (H.mem_componentOf_self hvV)]
      · intro C hCS hneC
        have hnot : v ∉ C :=
          (H.pairwiseDisjoint_components (hmemS.mp hCS) (hmemS.mp hCv) hneC).notMem_of_mem_right
            (H.mem_componentOf_self hvV)
        rw [ite_eq_right hnot, zero_pow hr0]
      · intro hnot; exact absurd hCv hnot
    simp_rw [hv_eq]
    exact hx_sph.2
  calc H.spectralRadius r
      = Hypermatrix.eval (H.adjTensor r) x := hx_eval
    _ = (r : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v := H.eval_adjTensor hr1 hU x
    _ = (r : ℝ) * ∑ C ∈ S, ∑ e ∈ (H.induce C).edgeFinset, ∏ v ∈ e, x v := by
        rw [hEdgePart, Finset.sum_biUnion hDisj]
    _ = ∑ C ∈ S, Hypermatrix.eval ((H.induce C).adjTensor r) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun C _ ↦
          ((H.induce C).eval_adjTensor hr1 (hU_ind C) x).symm
    _ ≤ ∑ C ∈ S, M * ∑ v : V, (if v ∈ C then x v else 0) ^ r :=
        Finset.sum_le_sum hcomp_bound
    _ = M * ∑ C ∈ S, ∑ v : V, (if v ∈ C then x v else 0) ^ r := (Finset.mul_sum _ _ _).symm
    _ = M := by rw [hsum_norm, mul_one]

end Components

end Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### Adjacency tensor bridge and Perron eigenvectors for finite uniform hypergraphs -/

section AdjacencyAndPerron

variable {r : ℕ} {V : Type*}

/-- The hyperedge finset of `H.toHypergraph` equals `H.edges`. -/
theorem toHypergraph_edgeFinset [Fintype V] (H : UniformHypergraph r V) :
    H.toHypergraph.edgeFinset = H.edges := by
  ext s; simp

/-- The incident-hyperedge finset of `H.toHypergraph` at `v` equals `H.incEdges v`. -/
theorem toHypergraph_incEdgeFinset [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    H.toHypergraph.incEdgeFinset v = H.incEdges v := by
  ext s; simp [and_comm]

/-- For `1 ≤ r`, the degree-`r` homogeneous form of `H.toHypergraph.adjTensor r` on `x : V → ℝ`
equals `r * ∑ e ∈ H.edges, ∏ v ∈ e, x v`. -/
theorem eval_adjTensor_eq {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V]
    (H : UniformHypergraph r V) (x : V → ℝ) :
    Hypermatrix.eval (H.toHypergraph.adjTensor r) x =
      (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v := by
  rw [H.toHypergraph.eval_adjTensor hr H.isUniform_toHypergraph x, H.toHypergraph_edgeFinset]

/-- For `1 ≤ r`, contracting `H.toHypergraph.adjTensor r` with `x : V → ℝ` at vertex `v` equals
`∑ e ∈ H.incEdges v, ∏ u ∈ e.erase v, x u`. -/
theorem contract_adjTensor_eq {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (x : V → ℝ) (v : V) :
    Hypermatrix.contract (H.toHypergraph.adjTensor r) x v =
      ∑ e ∈ H.incEdges v, ∏ u ∈ e.erase v, x u := by
  rw [H.toHypergraph.contract_adjTensor_apply hr H.isUniform_toHypergraph x v,
    H.toHypergraph_incEdgeFinset v]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
  congr 1
  exact Subsingleton.elim _ _

/-- **Perron–Frobenius eigenvector for `r`-uniform hypergraphs (`2 ≤ r`).** Every `r`-uniform
hypergraph `H` on a finite nonempty vertex type `V` admits a unit nonnegative eigenvector
`x ∈ Hypermatrix.unitSphereNonneg r V` achieving `H.toHypergraph.spectralRadius r`, satisfying
`ρ(H) * x v ^ (r - 1) = ∑ e ∈ H.incEdges v, ∏ u ∈ e.erase v, x u` for all `v : V`, and strictly
positive entrywise whenever `H.toHypergraph` is connected. -/
theorem exists_perronVector {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (H : UniformHypergraph r V) :
    ∃ x : V → ℝ,
      x ∈ Hypermatrix.unitSphereNonneg r V ∧
        Hypermatrix.eval (H.toHypergraph.adjTensor r) x = H.toHypergraph.spectralRadius r ∧
        (∀ v : V, H.toHypergraph.spectralRadius r * x v ^ (r - 1) =
          ∑ e ∈ H.incEdges v, ∏ u ∈ e.erase v, x u) ∧
        (H.toHypergraph.IsConnected → ∀ v : V, 0 < x v) := by
  let A : Hypermatrix r V ℝ := H.toHypergraph.adjTensor r
  have hSym : A.IsSymmetric := H.toHypergraph.isSymmetric_adjTensor r
  have hNonneg : A.IsNonneg := H.toHypergraph.isNonneg_adjTensor r
  refine ⟨Hypermatrix.principalEigenvector hr A,
    Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr A,
    (Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr hSym hNonneg).symm,
    fun v ↦ ?_, fun hconn v ↦ ?_⟩
  · have heig := Hypermatrix.isEigenvector_principalEigenvector hr hSym hNonneg
    have hv := congrFun heig.2 v
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hv
    rw [← H.contract_adjTensor_eq (by omega) _ v]
    exact hv.symm
  · have hIrr : Hypermatrix.IsWeaklyIrreducible A :=
      (H.toHypergraph.isWeaklyIrreducible_adjTensor_iff hr H.toHypergraph_vertexSet
        H.isUniform_toHypergraph).mpr hconn
    exact Hypermatrix.principalEigenvector_mem_posOrthant hr hNonneg hIrr v

end AdjacencyAndPerron

/-! ### Embedding spectral-radius invariance and connected-component reduction -/

section ComponentReduction

private lemma spectralRadius_eq_zero_of_edges_empty {r : ℕ} (hr : 1 ≤ r) {V : Type*}
    [Fintype V] {H : UniformHypergraph r V} (hE : H.edges = ∅) :
    H.toHypergraph.spectralRadius r = 0 := by
  rw [Hypergraph.spectralRadius_def, Hypermatrix.spectralRadius_def]
  have hset : {t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ)
      (Hypermatrix.toComplex (H.toHypergraph.adjTensor r)) μ ∧ t = ‖μ‖} ⊆ {0} := by
    rintro t ⟨μ, ⟨z, hz_ne, hz_eq⟩, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz_ne
    have hci := congrFun hz_eq i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simp only [Nat.add_sub_cancel, Hypermatrix.contract_apply_succ, Hypermatrix.toComplex_apply,
      Hypergraph.adjTensor_apply, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hci
    have hzero : ∀ m : Fin k → V, Set.range (Fin.cons i m) ∉ H.toHypergraph.edgeSet := by
      intro m hm
      rw [toHypergraph_edgeSet] at hm
      rcases hm with ⟨f, hf, _⟩
      rw [hE] at hf
      exact Finset.notMem_empty f hf
    simp only [hzero, ↓reduceIte, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero] at hci
    have hμ0 : μ = 0 := (mul_eq_zero.mp hci.symm).resolve_right (pow_ne_zero k hi)
    simp [hμ0]
  refine le_antisymm ?_ (Hypermatrix.spectralRadius_nonneg _)
  by_cases hne : {t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ)
      (Hypermatrix.toComplex (H.toHypergraph.adjTensor r)) μ ∧ t = ‖μ‖}.Nonempty
  · exact csSup_le hne fun t ht ↦ le_of_eq (Set.mem_singleton_iff.mp (hset ht))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Pushing forward an `r`-uniform hypergraph (`2 ≤ r`) along a vertex embedding `f : V' ↪ V`
preserves its adjacency spectral radius. -/
theorem spectralRadius_mapEmb {r : ℕ} (hr : 2 ≤ r) {V' V : Type*} [Fintype V'] [Fintype V]
    (H' : UniformHypergraph r V') (f : V' ↪ V) :
    (map f H').toHypergraph.spectralRadius r = H'.toHypergraph.spectralRadius r := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hr0 : r ≠ 0 := by omega
  by_cases hneV' : Nonempty V'
  · have hneV : Nonempty V := ⟨f hneV'.some⟩
    have heval_eq : ∀ y : V → ℝ,
        Hypermatrix.eval ((map f H').toHypergraph.adjTensor r) y =
          Hypermatrix.eval (H'.toHypergraph.adjTensor r) (fun v' ↦ y (f v')) := by
      intro y
      rw [eval_adjTensor_eq hr1 (map f H') y, eval_adjTensor_eq hr1 H' (fun v' ↦ y (f v')),
        edges_map, Finset.sum_map]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ Finset.prod_map e f y
    refine le_antisymm ?_ ?_
    · let y : V → ℝ :=
        Hypermatrix.principalEigenvector hr ((map f H').toHypergraph.adjTensor r)
      have hy_sph : y ∈ Hypermatrix.unitSphereNonneg r V :=
        Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr _
      have hy_eval : (map f H').toHypergraph.spectralRadius r =
          Hypermatrix.eval ((map f H').toHypergraph.adjTensor r) y :=
        Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
          ((map f H').toHypergraph.isSymmetric_adjTensor r)
          ((map f H').toHypergraph.isNonneg_adjTensor r)
      let x : V' → ℝ := fun v' ↦ y (f v')
      have hx_nn : x ∈ Hypermatrix.nonnegOrthant V' := fun v' ↦ hy_sph.1 (f v')
      have hray : Hypermatrix.eval (H'.toHypergraph.adjTensor r) x ≤
          H'.toHypergraph.spectralRadius r * ∑ v' : V', x v' ^ r :=
        Hypermatrix.eval_le_spectralRadius_mul_sum_pow hr
          (H'.toHypergraph.isSymmetric_adjTensor r) (H'.toHypergraph.isNonneg_adjTensor r)
          hx_nn
      have hsum_le : ∑ v' : V', x v' ^ r ≤ 1 := by
        have hmap : ∑ v' : V', x v' ^ r = ∑ v ∈ Finset.univ.map f, y v ^ r := by
          rw [Finset.sum_map]
        rw [hmap, ← hy_sph.2]
        exact Finset.sum_le_univ_sum_of_nonneg fun v ↦ pow_nonneg (hy_sph.1 v) r
      calc (map f H').toHypergraph.spectralRadius r
          = Hypermatrix.eval ((map f H').toHypergraph.adjTensor r) y := hy_eval
        _ = Hypermatrix.eval (H'.toHypergraph.adjTensor r) x := heval_eq y
        _ ≤ H'.toHypergraph.spectralRadius r * ∑ v' : V', x v' ^ r := hray
        _ ≤ H'.toHypergraph.spectralRadius r * 1 :=
            mul_le_mul_of_nonneg_left hsum_le (Hypermatrix.spectralRadius_nonneg _)
        _ = H'.toHypergraph.spectralRadius r := mul_one _
    · let x : V' → ℝ := Hypermatrix.principalEigenvector hr (H'.toHypergraph.adjTensor r)
      have hx_sph : x ∈ Hypermatrix.unitSphereNonneg r V' :=
        Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr _
      have hx_eval : H'.toHypergraph.spectralRadius r =
          Hypermatrix.eval (H'.toHypergraph.adjTensor r) x :=
        Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
          (H'.toHypergraph.isSymmetric_adjTensor r) (H'.toHypergraph.isNonneg_adjTensor r)
      let y : V → ℝ := fun v ↦ if h : ∃ v' : V', f v' = v then x h.choose else 0
      have hyf : ∀ v' : V', y (f v') = x v' := fun v' ↦ by
        have hex : ∃ u : V', f u = f v' := ⟨v', rfl⟩
        dsimp only [y]
        rw [dite_eq_left hex]
        exact congrArg x (f.injective hex.choose_spec)
      have hy_sph : y ∈ Hypermatrix.unitSphereNonneg r V := by
        refine ⟨fun v ↦ ?_, ?_⟩
        · dsimp only [y]; split_ifs; exacts [hx_sph.1 _, le_rfl]
        · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun v : V ↦ ∃ v' : V', f v' = v)]
          have hzero : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬ ∃ v' : V', f v' = v),
              y v ^ r = 0 := Finset.sum_eq_zero fun v hv ↦ by
            have hnot := (Finset.mem_filter.mp hv).2
            dsimp only [y]
            rw [dite_eq_right hnot, zero_pow hr0]
          have hbij : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ∃ v' : V', f v' = v), y v ^ r =
              ∑ v' : V', x v' ^ r := by
            refine Finset.sum_bij (fun v hv ↦ (Finset.mem_filter.mp hv).2.choose)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun v₁ hv₁ v₂ hv₂ hEq ↦ by
                have h1 := (Finset.mem_filter.mp hv₁).2.choose_spec
                have h2 := (Finset.mem_filter.mp hv₂).2.choose_spec
                rw [← h1, ← h2, hEq])
              (fun v' _ ↦ ⟨f v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v', rfl⟩⟩,
                f.injective (⟨v', rfl⟩ : ∃ u : V', f u = f v').choose_spec⟩)
              (fun v hv ↦ by
                have hex := (Finset.mem_filter.mp hv).2
                dsimp only [y]
                rw [dite_eq_left hex])
          rw [hzero, add_zero, hbij, hx_sph.2]
      calc H'.toHypergraph.spectralRadius r
          = Hypermatrix.eval (H'.toHypergraph.adjTensor r) x := hx_eval
        _ = Hypermatrix.eval (H'.toHypergraph.adjTensor r) (fun v' ↦ y (f v')) := by
            congr 1; exact (funext hyf).symm
        _ = Hypermatrix.eval ((map f H').toHypergraph.adjTensor r) y := (heval_eq y).symm
        _ ≤ (map f H').toHypergraph.spectralRadius r :=
            Hypermatrix.eval_le_spectralRadius hr
              ((map f H').toHypergraph.isSymmetric_adjTensor r)
              ((map f H').toHypergraph.isNonneg_adjTensor r) hy_sph
  · rw [not_nonempty_iff] at hneV'
    have hE' : H'.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have hpos : 0 < #e := by rw [H'.edge_card e he]; omega
      obtain ⟨v'⟩ := Finset.card_pos.mp hpos
      exact hneV'.false v'
    have hEmap : (map f H').edges = ∅ := by rw [edges_map, hE', Finset.map_empty]
    rw [spectralRadius_eq_zero_of_edges_empty hr1 hEmap,
      spectralRadius_eq_zero_of_edges_empty hr1 hE']

/-- If `(map f H').edges ⊆ H.edges` for a vertex embedding `f : V' ↪ V`, then Berge-`F`-freeness
transfers from `H` to `H'`. -/
theorem isBergeFree_of_mapEmb_edges_subset {r : ℕ} {V' V W : Type*}
    {H' : UniformHypergraph r V'} {H : UniformHypergraph r V} {f : V' ↪ V}
    (hsub : (map f H').edges ⊆ H.edges) {F : SimpleGraph W} (hfree : H.IsBergeFree F) :
    H'.IsBergeFree F := by
  rw [isBergeFree_iff] at hfree ⊢
  exact fun hcon ↦ hfree ((hcon.mapEmb f).mono_edges hsub)

/-- Restriction of an `r`-uniform hypergraph `H` on `V` to the subtype of a vertex subset
`U : Finset V`, retaining all hyperedges of `H` contained in `U`. -/
def restrictSubtype {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) : UniformHypergraph r U where
  edges := Finset.univ.filter fun e : Finset U ↦
    e.map (Function.Embedding.subtype (· ∈ U)) ∈ H.edges
  edge_card e he := by
    simpa using H.edge_card _ (Finset.mem_filter.mp he).2

/-- Definitional unfolding of `TauCeti.UniformHypergraph.restrictSubtype`. -/
lemma restrictSubtype_def {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) :
    H.restrictSubtype U =
      ⟨Finset.univ.filter fun e : Finset U ↦
          e.map (Function.Embedding.subtype (· ∈ U)) ∈ H.edges,
        fun e he ↦ by simpa using H.edge_card _ (Finset.mem_filter.mp he).2⟩ := by rfl

/-- Hyperedge finset of `H.restrictSubtype U`. -/
@[grind =]
lemma edges_restrictSubtype {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) :
    (H.restrictSubtype U).edges =
      Finset.univ.filter fun e : Finset U ↦
        e.map (Function.Embedding.subtype (· ∈ U)) ∈ H.edges := by rfl

/-- Membership characterization for `(H.restrictSubtype U).edges`. -/
@[simp, grind =]
lemma mem_restrictSubtype_edges_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {U : Finset V} {e : Finset U} :
    e ∈ (H.restrictSubtype U).edges ↔ e.map (Function.Embedding.subtype (· ∈ U)) ∈ H.edges := by
  simp [edges_restrictSubtype]

/-- Pushing `H.restrictSubtype U` forward along `Function.Embedding.subtype (· ∈ U)` recovers
`H.induce U`. -/
@[simp]
theorem mapEmb_subtype_restrictSubtype {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) :
    map (Function.Embedding.subtype (· ∈ U)) (H.restrictSubtype U) = H.induce U := by
  ext f
  simp only [mem_map_edges, mem_restrictSubtype_edges_iff, mem_induce_edges_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨he, fun v hv ↦ ?_⟩
    rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
    exact u.property
  · rintro ⟨hfH, hfU⟩
    let e : Finset U := U.attach.filter fun u ↦ u.val ∈ f
    have he_map : e.map (Function.Embedding.subtype (· ∈ U)) = f := by
      ext v
      simp only [e, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨_, _, hv, rfl⟩ ↦ hv, fun hv ↦ ⟨v, hfU hv, hv, rfl⟩⟩
    exact ⟨e, he_map.symm ▸ hfH, he_map⟩

/-- Berge-`F`-freeness is preserved by `restrictSubtype`. -/
theorem IsBergeFree.restrictSubtype {r : ℕ} {V W : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {F : SimpleGraph W} (hfree : H.IsBergeFree F) (U : Finset V) :
    (H.restrictSubtype U).IsBergeFree F :=
  isBergeFree_of_mapEmb_edges_subset
    (by rw [mapEmb_subtype_restrictSubtype, edges_induce]; exact Finset.filter_subset _ _) hfree

private lemma spectralRadius_toHypergraph_restrictSubtype_eq {r : ℕ} (hr : 2 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) (U : Finset V) :
    (H.restrictSubtype U).toHypergraph.spectralRadius r =
      (H.toHypergraph.induce (U : Set V)).spectralRadius r := by
  rw [← spectralRadius_mapEmb hr (H.restrictSubtype U) (Function.Embedding.subtype (· ∈ U)),
    mapEmb_subtype_restrictSubtype]
  have hAdj : (H.induce U).toHypergraph.adjTensor r =
      (H.toHypergraph.induce (U : Set V)).adjTensor r := by
    ext m
    have hEdge : Set.range m ∈ (H.induce U).toHypergraph.edgeSet ↔
        Set.range m ∈ (H.toHypergraph.induce (U : Set V)).edgeSet := by
      simp only [toHypergraph_edgeSet, Hypergraph.mem_induce_edgeSet_iff, Set.mem_ofPred_eq,
        mem_induce_edges_iff]
      constructor
      · rintro ⟨f, ⟨hfH, hfU⟩, hm⟩
        exact ⟨⟨f, hfH, hm⟩, hm ▸ hfU⟩
      · rintro ⟨⟨f, hfH, hm⟩, hmU⟩
        exact ⟨f, ⟨hfH, Finset.coe_subset.mp (hm.symm ▸ hmU)⟩, hm⟩
    rw [Hypergraph.adjTensor_apply, Hypergraph.adjTensor_apply]
    congr 1
    exact propext hEdge
  rw [Hypergraph.spectralRadius_def, Hypergraph.spectralRadius_def, hAdj]

private lemma isConnected_toHypergraph_restrictSubtype_of_mem_components {r : ℕ} {V : Type*}
    [DecidableEq V] (H : UniformHypergraph r V) {C : Set V}
    (hC : C ∈ H.toHypergraph.components) {U : Finset V} (hUC : (U : Set V) = C) :
    (H.restrictSubtype U).toHypergraph.IsConnected := by
  have hCne : C.Nonempty := H.toHypergraph.nonempty_of_mem_components hC
  have hUne : U.Nonempty := by rw [← Finset.coe_nonempty, hUC]; exact hCne
  obtain ⟨u₀, hu₀⟩ := hUne
  have hVne : (H.restrictSubtype U).toHypergraph.vertexSet.Nonempty := ⟨⟨u₀, hu₀⟩, by simp⟩
  refine ⟨hVne, fun u _ v _ ↦ ?_⟩
  have huC : u.val ∈ C := hUC ▸ u.property
  have hvC : v.val ∈ C := hUC ▸ v.property
  rcases (Hypergraph.mem_components_iff.mp hC) with ⟨w₀, hw₀, rfl⟩
  have huv : H.toHypergraph.VertReachable u.val v.val :=
    (Hypergraph.mem_componentOf_iff.mp huC).symm.trans (Hypergraph.mem_componentOf_iff.mp hvC)
  have hlift : ∀ {a b : V}, Relation.ReflTransGen H.toHypergraph.Adj a b → ∀ haU : a ∈ U,
      ∃ hbU : b ∈ U,
        Relation.ReflTransGen (H.restrictSubtype U).toHypergraph.Adj ⟨a, haU⟩ ⟨b, hbU⟩ := by
    intro a b hab
    induction hab with
    | refl => exact fun haU ↦ ⟨haU, .refl⟩
    | @tail c b _ hadj ih =>
      intro haU
      obtain ⟨hcU, hpath⟩ := ih haU
      rcases hadj with ⟨hcb, e, heE, hce, hbe⟩
      have hcComp : H.toHypergraph.componentOf c = H.toHypergraph.componentOf w₀ :=
        H.toHypergraph.componentOf_eq_of_mem_components hC (hUC ▸ hcU)
      have heComp : e ⊆ H.toHypergraph.componentOf w₀ :=
        hcComp ▸ H.toHypergraph.subset_componentOf_of_mem_edgeSet heE hce
      have hbU : b ∈ U := by rw [← Finset.mem_coe, hUC]; exact heComp hbe
      rw [toHypergraph_edgeSet] at heE
      rcases heE with ⟨e₀, he₀H, rfl⟩
      have he₀U : e₀ ⊆ U := by
        intro z hz
        rw [← Finset.mem_coe, hUC]
        exact heComp hz
      let eU : Finset U := U.attach.filter fun z ↦ z.val ∈ e₀
      have heU_map : eU.map (Function.Embedding.subtype (· ∈ U)) = e₀ := by
        ext z
        simp only [eU, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hz, rfl⟩ ↦ hz, fun hz ↦ ⟨z, he₀U hz, hz, rfl⟩⟩
      have heU_mem : (eU : Set U) ∈ (H.restrictSubtype U).toHypergraph.edgeSet :=
        coe_mem_toHypergraph_edgeSet.mpr
          (mem_restrictSubtype_edges_iff.mpr (heU_map.symm ▸ he₀H))
      have hadjU : (H.restrictSubtype U).toHypergraph.Adj ⟨c, hcU⟩ ⟨b, hbU⟩ :=
        ⟨fun h ↦ hcb (congrArg Subtype.val h), (eU : Set U), heU_mem,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hce⟩),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hbe⟩)⟩
      exact ⟨hbU, hpath.tail hadjU⟩
  obtain ⟨hvU, hpath⟩ := hlift huv.2.2 u.property
  refine ⟨by simp, by simp, ?_⟩
  rwa [show (⟨v.val, hvU⟩ : U) = v from Subtype.ext rfl] at hpath

/-- **Connected-component reduction for finite `r`-uniform hypergraphs (`2 ≤ r`).** For any
`r`-uniform hypergraph `H` on a finite nonempty vertex type `V`, there exists a nonempty subset
`U : Finset V` such that the restricted hypergraph `H_U` on `U` has connected `H_U.toHypergraph`,
achieves the same spectral radius
`H_U.toHypergraph.spectralRadius r = H.toHypergraph.spectralRadius r`,
and preserves Berge-`F`-freeness for every simple graph `F`. -/
theorem exists_connected_component_spectralRadius_eq {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] (H : UniformHypergraph r V) :
    ∃ U : Finset V, U.Nonempty ∧
      let H_U : UniformHypergraph r U :=
        { edges := Finset.univ.filter fun e : Finset U ↦
            e.map (Function.Embedding.subtype (· ∈ U)) ∈ H.edges
          edge_card := fun e he ↦ by
            simpa using H.edge_card _ (Finset.mem_filter.mp he).2 }
      H_U.toHypergraph.IsConnected ∧
        H_U.toHypergraph.spectralRadius r = H.toHypergraph.spectralRadius r ∧
        ∀ {W : Type*} (F : SimpleGraph W), H.IsBergeFree F → H_U.IsBergeFree F := by
  have hsup := H.toHypergraph.spectralRadius_eq_sup_components hr H.toHypergraph_vertexSet
    H.isUniform_toHypergraph
  dsimp only at hsup
  set hfin := H.toHypergraph.finite_components (Set.toFinite H.toHypergraph.vertexSet)
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact (Set.Finite.toFinset_nonempty _).mpr
      ⟨H.toHypergraph.componentOf v,
        H.toHypergraph.componentOf_mem_components (H.toHypergraph_vertexSet.symm ▸ Set.mem_univ v)⟩
  obtain ⟨C, hCS, hCeq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun C ↦ (H.toHypergraph.induce C).spectralRadius r)
  have hC : C ∈ H.toHypergraph.components := hfin.mem_toFinset.mp hCS
  let U : Finset V := (Set.toFinite C).toFinset
  have hUC : (U : Set V) = C := Set.Finite.coe_toFinset _
  have hUne : U.Nonempty := by
    rw [← Finset.coe_nonempty, hUC]
    exact H.toHypergraph.nonempty_of_mem_components hC
  refine ⟨U, hUne, isConnected_toHypergraph_restrictSubtype_of_mem_components H hC hUC, ?_,
    fun F hfree ↦ hfree.restrictSubtype U⟩
  change (H.restrictSubtype U).toHypergraph.spectralRadius r = H.toHypergraph.spectralRadius r
  rw [spectralRadius_toHypergraph_restrictSubtype_eq hr H U, hUC, ← hCeq, hsup]

end ComponentReduction

/-! ### Strict subhypergraph and embedding monotonicity of spectral radius -/

section StrictMonotonicity

/-- **Strict subhypergraph monotonicity (`2 ≤ r`).** If `H` is a connected `r`-uniform hypergraph on
a finite nonempty vertex type `V` and `H'` is a proper spanning subhypergraph
(`H'.edges ⊂ H.edges`), then
`H'.toHypergraph.spectralRadius r < H.toHypergraph.spectralRadius r`. -/
theorem spectralRadius_lt_of_ssubset {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [Nonempty V]
    {H' H : UniformHypergraph r V} (hconn : H.toHypergraph.IsConnected)
    (hsub : H'.edges ⊂ H.edges) :
    H'.toHypergraph.spectralRadius r < H.toHypergraph.spectralRadius r := by
  classical
  let A' : Hypermatrix r V ℝ := H'.toHypergraph.adjTensor r
  let A : Hypermatrix r V ℝ := H.toHypergraph.adjTensor r
  have hA'Sym : A'.IsSymmetric := H'.toHypergraph.isSymmetric_adjTensor r
  have hA'Nonneg : A'.IsNonneg := H'.toHypergraph.isNonneg_adjTensor r
  have hASym : A.IsSymmetric := H.toHypergraph.isSymmetric_adjTensor r
  have hANonneg : A.IsNonneg := H.toHypergraph.isNonneg_adjTensor r
  have hle_entry : ∀ m : Fin r → V, A' m ≤ A m := fun m ↦ by
    simp only [A', A, Hypergraph.adjTensor_apply, toHypergraph_edgeSet, Set.mem_ofPred_eq]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · rcases h1 with ⟨f, hf, hfm⟩
      exact absurd ⟨f, hsub.subset hf, hfm⟩ h2
    · positivity
    · exact le_rfl
  have hle : H'.toHypergraph.spectralRadius r ≤ H.toHypergraph.spectralRadius r :=
    Hypermatrix.spectralRadius_mono hr hA'Sym hA'Nonneg hASym hle_entry
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let y : V → ℝ := Hypermatrix.principalEigenvector hr A'
  have hy_sph : y ∈ Hypermatrix.unitSphereNonneg r V :=
    Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr A'
  have hy_eval' : Hypermatrix.eval A' y = H'.toHypergraph.spectralRadius r :=
    (Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr hA'Sym hA'Nonneg).symm
  have hy_le_eval : Hypermatrix.eval A' y ≤ Hypermatrix.eval A y :=
    Hypermatrix.eval_mono hle_entry hy_sph.1
  have hy_eval_le : Hypermatrix.eval A y ≤ H.toHypergraph.spectralRadius r :=
    Hypermatrix.eval_le_spectralRadius hr hASym hANonneg hy_sph
  have hy_eval : Hypermatrix.eval A y = H.toHypergraph.spectralRadius r :=
    le_antisymm hy_eval_le (heq ▸ hy_eval'.symm ▸ hy_le_eval)
  have hy_max : IsMaxOn (Hypermatrix.eval A) (Hypermatrix.unitSphereNonneg r V) y := by
    rw [Hypermatrix.isMaxOn_unitSphereNonneg_iff_isEigenvector hr hASym hANonneg hy_sph,
      ← Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hr hASym hANonneg hy_sph]
    exact hy_eval
  have hIrr : Hypermatrix.IsWeaklyIrreducible A :=
    (H.toHypergraph.isWeaklyIrreducible_adjTensor_iff hr H.toHypergraph_vertexSet
      H.isUniform_toHypergraph).mpr hconn
  have hy_pos : y ∈ Hypermatrix.posOrthant V :=
    Hypermatrix.mem_posOrthant_of_isMaxOn_unitSphereNonneg hr hANonneg hIrr hy_sph hy_max
  obtain ⟨e₀, he₀H, he₀H'⟩ := Finset.exists_of_ssubset hsub
  have hr1 : 1 ≤ r := by omega
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hprod_pos : 0 < ∏ v ∈ e₀, y v := Finset.prod_pos fun v _ ↦ hy_pos v
  have hsum_lt : (∑ e ∈ H'.edges, ∏ v ∈ e, y v) < ∑ e ∈ H.edges, ∏ v ∈ e, y v := by
    rw [← Finset.sum_sdiff hsub.subset]
    have hsdiff_pos : 0 < ∑ e ∈ H.edges \ H'.edges, ∏ v ∈ e, y v :=
      Finset.sum_pos' (fun e _ ↦ Finset.prod_nonneg fun v _ ↦ hy_sph.1 v)
        ⟨e₀, Finset.mem_sdiff.mpr ⟨he₀H, he₀H'⟩, hprod_pos⟩
    linarith
  have heval_lt : Hypermatrix.eval A' y < Hypermatrix.eval A y := by
    rw [eval_adjTensor_eq hr1 H' y, eval_adjTensor_eq hr1 H y]
    exact mul_lt_mul_of_pos_left hsum_lt hrpos
  linarith

/-- **Strict embedding monotonicity (`2 ≤ r`).** If `H` is a connected `r`-uniform hypergraph on a
finite vertex type `V`, `H'` is an `r`-uniform hypergraph on a finite nonempty vertex type `V'` with
`Fintype.card V' < Fintype.card V`, and `f : V' ↪ V` embeds `H'` into `H`
(`(map f H').edges ⊆ H.edges`), then
`H'.toHypergraph.spectralRadius r < H.toHypergraph.spectralRadius r`. -/
theorem spectralRadius_lt_of_mapEmb {r : ℕ} (hr : 2 ≤ r) {V' V : Type*} [Fintype V']
    [Nonempty V'] [Fintype V] {H' : UniformHypergraph r V'} {H : UniformHypergraph r V}
    (f : V' ↪ V) (hconn : H.toHypergraph.IsConnected) (hsub : (map f H').edges ⊆ H.edges)
    (hcard : Fintype.card V' < Fintype.card V) :
    H'.toHypergraph.spectralRadius r < H.toHypergraph.spectralRadius r := by
  have hneV : Nonempty V := ⟨f ‹Nonempty V'›.some⟩
  have hex : ∃ v₀ : V, v₀ ∉ Set.range f := by
    by_contra hall
    push Not at hall
    exact not_lt_of_ge (Fintype.card_le_of_surjective f fun y ↦ hall y) hcard
  obtain ⟨v₀, hv₀⟩ := hex
  obtain ⟨v₁'⟩ := ‹Nonempty V'›
  have hne_v : f v₁' ≠ v₀ := fun hEq ↦ hv₀ ⟨v₁', hEq⟩
  have hreach : H.toHypergraph.VertReachable (f v₁') v₀ :=
    hconn.2 (H.toHypergraph_vertexSet.symm ▸ Set.mem_univ (f v₁'))
      (H.toHypergraph_vertexSet.symm ▸ Set.mem_univ v₀)
  obtain ⟨u, _, hadj⟩ := (Relation.ReflTransGen.cases_tail hreach.2.2).resolve_left hne_v.symm
  rcases hadj with ⟨_, e, heE, _, hv₀e⟩
  rw [toHypergraph_edgeSet] at heE
  rcases heE with ⟨e₀, he₀H, rfl⟩
  have he₀_notMem : e₀ ∉ (map f H').edges := by
    rw [mem_map_edges]
    rintro ⟨e', _, rfl⟩
    rcases Finset.mem_map.mp hv₀e with ⟨v', _, rfl⟩
    exact hv₀ ⟨v', rfl⟩
  have hssub : (map f H').edges ⊂ H.edges :=
    Finset.ssubset_iff_of_subset hsub |>.mpr ⟨e₀, he₀H, he₀_notMem⟩
  rw [← spectralRadius_mapEmb hr H' f]
  exact spectralRadius_lt_of_ssubset hr hconn hssub

end StrictMonotonicity

end TauCeti.UniformHypergraph

/-! ### Non-vacuity and connectedness-sharpness witnesses -/

namespace Hypergraph

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

/-- The `2`-uniform hypergraph on `Fin 4` having two disjoint hyperedges `{0, 1}` and `{2, 3}`. -/
def twoDisjointEdgesTwoFin4 : UniformHypergraph 2 (Fin 4) :=
  ⟨{{0, 1}, {2, 3}}, fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he
    · decide
    · rw [Finset.mem_singleton.mp he]; decide⟩

/-- The hyperedge finset of `twoDisjointEdgesTwoFin4` is `{{0, 1}, {2, 3}}`. -/
@[simp]
lemma edges_twoDisjointEdgesTwoFin4 :
    twoDisjointEdgesTwoFin4.edges = {{0, 1}, {2, 3}} := by rfl

private lemma isRegularOfDegree_one_twoDisjointEdgesTwoFin4 :
    twoDisjointEdgesTwoFin4.toHypergraph.IsRegularOfDegree 1 := by
  intro v _
  rw [← twoDisjointEdgesTwoFin4.toHypergraph.card_incEdgeFinset v, toHypergraph_incEdgeFinset]
  have hinc : ∀ u : Fin 4, twoDisjointEdgesTwoFin4.incEdges u =
      ({({0, 1} : Finset (Fin 4)), {2, 3}} : Finset (Finset (Fin 4))).filter
        fun s ↦ u ∈ s := fun u ↦ by
    ext s
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff, edges_twoDisjointEdgesTwoFin4,
      Finset.mem_filter, and_comm]
  rw [hinc v]; fin_cases v <;> decide

private lemma spectralRadius_twoDisjointEdgesTwoFin4 :
    twoDisjointEdgesTwoFin4.toHypergraph.spectralRadius 2 = 1 := by
  have hreg := isRegularOfDegree_one_twoDisjointEdgesTwoFin4.spectralRadius_eq (by decide : 1 ≤ 2)
    twoDisjointEdgesTwoFin4.toHypergraph_vertexSet twoDisjointEdgesTwoFin4.isUniform_toHypergraph
  simpa using hreg

private lemma not_isConnected_twoDisjointEdgesTwoFin4 :
    ¬ twoDisjointEdgesTwoFin4.toHypergraph.IsConnected := by
  intro hconn
  have hreach : twoDisjointEdgesTwoFin4.toHypergraph.VertReachable (0 : Fin 4) 2 :=
    hconn.2 (by simp) (by simp)
  have hclosed : ∀ a b : Fin 4,
      Relation.ReflTransGen twoDisjointEdgesTwoFin4.toHypergraph.Adj a b →
        a ∈ ({0, 1} : Finset (Fin 4)) → b ∈ ({0, 1} : Finset (Fin 4)) := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail c d _ hadj ih =>
      intro ha
      have hc := ih ha
      rcases hadj with ⟨_, e, heE, hce, hde⟩
      rw [toHypergraph_edgeSet] at heE
      rcases heE with ⟨e₀, he₀, rfl⟩
      rw [edges_twoDisjointEdgesTwoFin4, Finset.mem_insert, Finset.mem_singleton] at he₀
      rcases he₀ with rfl | rfl
      · exact hde
      · fin_cases c <;> simp_all
  have h2 : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := hclosed 0 2 hreach.2.2 (by decide)
  revert h2; decide

private lemma isConnected_complete_two_fin3 :
    (complete 2 (Fin 3)).toHypergraph.IsConnected := by
  refine ⟨⟨0, by simp⟩, fun u _ v _ ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact VertReachable.refl (by simp)
  · refine VertReachable.of_adj
      ⟨huv, ({u, v} : Finset (Fin 3)), coe_mem_toHypergraph_edgeSet.mpr ?_, by simp, by simp⟩
    rw [mem_edges_complete, Finset.card_pair huv]

private lemma isRegularOfDegree_one_complete_two_fin2 :
    (complete 2 (Fin 2)).toHypergraph.IsRegularOfDegree 1 := by
  intro v _
  rw [← (complete 2 (Fin 2)).toHypergraph.card_incEdgeFinset v, toHypergraph_incEdgeFinset]
  have hinc : ∀ u : Fin 2, (complete 2 (Fin 2)).incEdges u =
      (Finset.univ.powersetCard 2 : Finset (Finset (Fin 2))).filter fun s ↦ u ∈ s := fun u ↦ by
    ext s
    rw [TauCeti.UniformHypergraph.mem_incEdges_iff, mem_edges_complete, Finset.mem_filter,
      Finset.mem_powersetCard]
    simp
  rw [hinc v]; fin_cases v <;> decide

/-- `[Nontrivial]` non-vacuity witness on `Fin 4`: `twoDisjointEdgesTwoFin4`
(`edges = {{0, 1}, {2, 3}}`) is disconnected with spectral radius `1`, and
`exists_connected_component_spectralRadius_eq` extracts a nonempty connected component `U`
(`#U = 2`) with the same spectral radius `1`. -/
theorem exists_disconnected_spectralRadius_component_witness :
    ¬ twoDisjointEdgesTwoFin4.toHypergraph.IsConnected ∧
      twoDisjointEdgesTwoFin4.toHypergraph.spectralRadius 2 = 1 ∧
      ∃ U : Finset (Fin 4), U.Nonempty ∧ #U = 2 ∧
        let H_U : UniformHypergraph 2 U :=
          { edges := Finset.univ.filter fun e : Finset U ↦
              e.map (Function.Embedding.subtype (· ∈ U)) ∈ twoDisjointEdgesTwoFin4.edges
            edge_card := fun e he ↦ by
              simpa using twoDisjointEdgesTwoFin4.edge_card _ (Finset.mem_filter.mp he).2 }
        H_U.toHypergraph.IsConnected ∧
          H_U.toHypergraph.spectralRadius 2 = 1 := by
  obtain ⟨U, hUne, hconn, hspec, _⟩ :=
    twoDisjointEdgesTwoFin4.exists_connected_component_spectralRadius_eq.{0, 0}
      (by decide : 2 ≤ 2)
  refine ⟨not_isConnected_twoDisjointEdgesTwoFin4, spectralRadius_twoDisjointEdgesTwoFin4,
    U, hUne, ?_, hconn, hspec.trans spectralRadius_twoDisjointEdgesTwoFin4⟩
  have hE_ne : (twoDisjointEdgesTwoFin4.restrictSubtype U).edges.Nonempty := by
    by_contra hE_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hE_empty
    have h0 : (twoDisjointEdgesTwoFin4.restrictSubtype U).toHypergraph.spectralRadius 2 = 0 :=
      spectralRadius_eq_zero_of_edges_empty (by decide : 1 ≤ 2) hE_empty
    have h1 : (twoDisjointEdgesTwoFin4.restrictSubtype U).toHypergraph.spectralRadius 2 = 1 :=
      hspec.trans spectralRadius_twoDisjointEdgesTwoFin4
    linarith
  obtain ⟨eU, heU⟩ := hE_ne
  have heU_mem := (mem_restrictSubtype_edges_iff).mp heU
  rw [edges_twoDisjointEdgesTwoFin4, Finset.mem_insert, Finset.mem_singleton] at heU_mem
  have h2_le : 2 ≤ #U := by
    have hcard : #(eU.map (Function.Embedding.subtype (· ∈ U))) = 2 := by
      rw [Finset.card_map]
      exact (twoDisjointEdgesTwoFin4.restrictSubtype U).edge_card eU heU
    have hsub : eU.map (Function.Embedding.subtype (· ∈ U)) ⊆ U := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
      exact u.property
    exact hcard ▸ Finset.card_le_card hsub
  have hclosed : ∀ x y : U,
      Relation.ReflTransGen (twoDisjointEdgesTwoFin4.restrictSubtype U).toHypergraph.Adj x y →
        x.val ∈ ({0, 1} : Finset (Fin 4)) → y.val ∈ ({0, 1} : Finset (Fin 4)) := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | @tail w z _ hadj ih =>
      intro hx
      have hw := ih hx
      rcases hadj with ⟨_, e, heE, hwe, hze⟩
      rw [toHypergraph_edgeSet] at heE
      rcases heE with ⟨e', he', rfl⟩
      have he'm := (mem_restrictSubtype_edges_iff).mp he'
      rw [edges_twoDisjointEdgesTwoFin4, Finset.mem_insert, Finset.mem_singleton] at he'm
      rcases he'm with h01 | h23
      · have hmem : z.val ∈ e'.map (Function.Embedding.subtype (· ∈ U)) :=
          Finset.mem_map_of_mem _ hze
        rwa [h01] at hmem
      · have hmem : w.val ∈ e'.map (Function.Embedding.subtype (· ∈ U)) :=
          Finset.mem_map_of_mem _ hwe
        rw [h23] at hmem
        obtain ⟨hw1, _⟩ := w
        change hw1 ∈ ({0, 1} : Finset (Fin 4)) at hw
        change hw1 ∈ ({2, 3} : Finset (Fin 4)) at hmem
        exfalso; revert hw hmem; fin_cases hw1 <;> decide
  have hsub_pair : U ⊆ ({0, 1} : Finset (Fin 4)) ∨ U ⊆ ({2, 3} : Finset (Fin 4)) := by
    rcases heU_mem with h01 | h23
    · refine Or.inl fun z hz ↦ ?_
      have h0U : (0 : Fin 4) ∈ U := by
        have : (0 : Fin 4) ∈ eU.map (Function.Embedding.subtype (· ∈ U)) := h01 ▸ by decide
        rcases Finset.mem_map.mp this with ⟨u, _, hu⟩; exact hu ▸ u.property
      exact hclosed ⟨0, h0U⟩ ⟨z, hz⟩
        (hconn.2 (by simp) (by simp)).2.2 (by simp)
    · refine Or.inr fun z hz ↦ ?_
      have h2U : (2 : Fin 4) ∈ U := by
        have : (2 : Fin 4) ∈ eU.map (Function.Embedding.subtype (· ∈ U)) := h23 ▸ by decide
        rcases Finset.mem_map.mp this with ⟨u, _, hu⟩; exact hu ▸ u.property
      by_contra hz23
      have hz01 : z ∈ ({0, 1} : Finset (Fin 4)) := by fin_cases z <;> simp_all
      have h2_01 : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) :=
        hclosed ⟨z, hz⟩ ⟨2, h2U⟩ (hconn.2 (by simp) (by simp)).2.2 hz01
      revert h2_01; decide
  rcases hsub_pair with hsub | hsub
  · have hle2 : #U ≤ 2 := (Finset.card_le_card hsub).trans_eq (by decide)
    omega
  · have hle2 : #U ≤ 2 := (Finset.card_le_card hsub).trans_eq (by decide)
    omega

/-- `[Nontrivial]` witnesses for strict subhypergraph and embedding monotonicity and sharpness of
connectedness:
1. `singleEdgeFin3.edges ⊂ (complete 2 (Fin 3)).edges` gives strict inequality
   `singleEdgeFin3.toHypergraph.spectralRadius 2 <
   (complete 2 (Fin 3)).toHypergraph.spectralRadius 2`.
2. Embedding `complete 2 (Fin 2)` into `complete 2 (Fin 3)` via `Fin.castSucc` gives
   `(complete 2 (Fin 2)).toHypergraph.spectralRadius 2 <
   (complete 2 (Fin 3)).toHypergraph.spectralRadius 2`.
3. Without connectedness, embedding `complete 2 (Fin 2)` into `twoDisjointEdgesTwoFin4` via
   `Fin.castAdd 2` yields a proper subhypergraph with equal spectral radius `1`. -/
theorem exists_spectralRadius_strict_mono_and_disconnected_witnesses :
    let f24 : Fin 2 ↪ Fin 4 :=
      ⟨Fin.castAdd 2, fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    singleEdgeFin3.toHypergraph.spectralRadius 2 <
        (complete 2 (Fin 3)).toHypergraph.spectralRadius 2 ∧
      (complete 2 (Fin 2)).toHypergraph.spectralRadius 2 <
        (complete 2 (Fin 3)).toHypergraph.spectralRadius 2 ∧
      (map f24 (complete 2 (Fin 2))).edges ⊂ twoDisjointEdgesTwoFin4.edges ∧
      (map f24 (complete 2 (Fin 2))).toHypergraph.spectralRadius 2 =
        twoDisjointEdgesTwoFin4.toHypergraph.spectralRadius 2 := by
  intro f24
  have hsub1 : singleEdgeFin3.edges ⊂ (complete 2 (Fin 3)).edges := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun e he ↦ ?_, fun hEq ↦ ?_⟩
    · rw [edges_singleEdgeFin3, Finset.mem_singleton] at he
      rw [he, mem_edges_complete]; decide
    · have h02 : ({0, 2} : Finset (Fin 3)) ∈ singleEdgeFin3.edges := by
        rw [hEq, mem_edges_complete]; decide
      rw [edges_singleEdgeFin3, Finset.mem_singleton] at h02
      exact (by decide : ({0, 2} : Finset (Fin 3)) ≠ {0, 1}) h02
  have hlt1 : singleEdgeFin3.toHypergraph.spectralRadius 2 <
      (complete 2 (Fin 3)).toHypergraph.spectralRadius 2 :=
    spectralRadius_lt_of_ssubset (by decide : 2 ≤ 2) isConnected_complete_two_fin3 hsub1
  have hlt2 : (complete 2 (Fin 2)).toHypergraph.spectralRadius 2 <
      (complete 2 (Fin 3)).toHypergraph.spectralRadius 2 :=
    spectralRadius_lt_of_mapEmb (by decide : 2 ≤ 2) ⟨Fin.castSucc, Fin.castSucc_injective 2⟩
      isConnected_complete_two_fin3
      (fun e he ↦ by
        rcases mem_map_edges.mp he with ⟨e₀, he₀, rfl⟩
        rw [mem_edges_complete, Finset.card_map]
        exact (mem_edges_complete.mp he₀))
      (by simp)
  have hsub3 : (map f24 (complete 2 (Fin 2))).edges ⊂ twoDisjointEdgesTwoFin4.edges := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun e he ↦ ?_, fun hEq ↦ ?_⟩
    · rcases mem_map_edges.mp he with ⟨e₀, he₀, rfl⟩
      have he₀_eq : e₀ = {0, 1} := by
        rw [Finset.eq_univ_of_card e₀ (by simpa using mem_edges_complete.mp he₀)]; decide
      have himg : ({0, 1} : Finset (Fin 2)).map f24 = {0, 1} := by decide
      rw [he₀_eq, himg, edges_twoDisjointEdgesTwoFin4]
      exact Finset.mem_insert_self _ _
    · have h23 : ({2, 3} : Finset (Fin 4)) ∈
          (map f24 (complete 2 (Fin 2))).edges := by
        rw [hEq, edges_twoDisjointEdgesTwoFin4]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases mem_map_edges.mp h23 with ⟨e₀, _, hmap⟩
      have h2 : (2 : Fin 4) ∈ e₀.map f24 := hmap ▸ by decide
      rcases Finset.mem_map.mp h2 with ⟨x, _, hx⟩
      fin_cases x <;> exact absurd hx (by decide)
  have heq3 : (map f24 (complete 2 (Fin 2))).toHypergraph.spectralRadius 2 =
      twoDisjointEdgesTwoFin4.toHypergraph.spectralRadius 2 := by
    rw [spectralRadius_mapEmb (by decide : 2 ≤ 2)]
    have h1 := isRegularOfDegree_one_complete_two_fin2.spectralRadius_eq (by decide : 1 ≤ 2)
      (complete 2 (Fin 2)).toHypergraph_vertexSet (complete 2 (Fin 2)).isUniform_toHypergraph
    simp only [Nat.cast_one] at h1
    exact h1.trans spectralRadius_twoDisjointEdgesTwoFin4.symm
  exact ⟨hlt1, hlt2, hsub3, heq3⟩

end Hypergraph
