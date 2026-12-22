/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.SpectralTensor
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Analysis.Convex.Maclaurin
import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Basic.Real.ConjExponents

/-!
# Uniform Clique Hypergraphs, Clique Tensors, and Clique Spectral Radius

This module develops the `t`-uniform clique hypergraph, order-`t` clique tensor, and `t`-clique
spectral radius for finite simple graphs on top of `Hypergraph` and `Hypermatrix`:

1. **Hypergraph spectral and counting bounds (`Hypergraph`)**: subadditivity of `spectralRadius`
   under hyperedge unions (`Hypergraph.spectralRadius_le_add_of_edgeSet_subset_union`), the
   degree-average edge bound (`Hypergraph.card_edgeFinset_le_div_mul_spectralRadius`) with regular
   equality (`Hypergraph.IsRegularOfDegree.card_edgeFinset_eq_div_mul_spectralRadius`), the
   Maclaurin–Hölder upper bound (`Hypergraph.IsUniform.spectralRadius_le`), and the exact spectral
   radius `1` of single-edge uniform hypergraphs
   (`Hypergraph.IsUniform.spectralRadius_eq_one_of_edgeFinset_singleton`).
2. **Clique hypergraphs, tensors, and spectral radii (`SimpleGraph`)**:
   `SimpleGraph.tCliqueHypergraph`, `SimpleGraph.tCliqueDegree`, `SimpleGraph.cliqueTensor`,
   `SimpleGraph.cliqueSpectralRadius`, isomorphism invariance (`SimpleGraph.Iso.tCliqueDegree_eq`,
   `SimpleGraph.Iso.cliqueSpectralRadius_eq`), and the `t = 2` identification with the adjacency
   matrix and adjacency spectral radius (`SimpleGraph.cliqueTensor_two_eq_adjMatrix`,
   `SimpleGraph.cliqueSpectralRadius_two_eq_adjSpectralRadius`).
3. **Clique-counting spectral inequality and equipartite evaluations (`SimpleGraph`)**:
   the Liu–Bu (2023) clique-counting inequality
   (`SimpleGraph.card_cliqueFinset_le_div_mul_cliqueSpectralRadius`) with constant-clique-degree
   equality (`SimpleGraph.card_cliqueFinset_eq_div_mul_cliqueSpectralRadius_of_tCliqueDegree_eq`),
   and exact `t`-clique degree and spectral radius evaluations on `completeEquipartiteGraph`
   (`SimpleGraph.tCliqueDegree_completeEquipartiteGraph`,
   `SimpleGraph.cliqueSpectralRadius_completeEquipartiteGraph`).

## Main declarations

- `Hypergraph.spectralRadius_of_isEmpty`,
  `Hypergraph.spectralRadius_le_add_of_edgeSet_subset_union`,
  `Hypergraph.IsRegularOfDegree.card_edgeFinset_eq_div_mul_spectralRadius`,
  `Hypergraph.card_edgeFinset_le_div_mul_spectralRadius`, `Hypergraph.IsUniform.spectralRadius_le`,
  `Hypergraph.IsUniform.spectralRadius_eq_one_of_edgeFinset_singleton`
- `SimpleGraph.tCliqueHypergraph`, `SimpleGraph.tCliqueHypergraph_isUniform`,
  `SimpleGraph.tCliqueDegree`, `SimpleGraph.cliqueTensor`, `SimpleGraph.eval_cliqueTensor`,
  `SimpleGraph.cliqueSpectralRadius`, `SimpleGraph.cliqueSpectralRadius_one`,
  `SimpleGraph.cliqueSpectralRadius_of_cliqueFree`, `SimpleGraph.Iso.tCliqueDegree_eq`,
  `SimpleGraph.Iso.cliqueSpectralRadius_eq`, `SimpleGraph.cliqueTensor_two_eq_adjMatrix`,
  `SimpleGraph.eval_cliqueTensor_two`, `SimpleGraph.cliqueSpectralRadius_two_eq_adjSpectralRadius`
- `SimpleGraph.card_cliqueFinset_le_div_mul_cliqueSpectralRadius`,
  `SimpleGraph.card_cliqueFinset_eq_div_mul_cliqueSpectralRadius_of_tCliqueDegree_eq`,
  `SimpleGraph.tCliqueDegree_completeEquipartiteGraph`,
  `SimpleGraph.cliqueSpectralRadius_completeEquipartiteGraph`

## References

* Chunmeng Liu, Changjiang Bu, *A tensor's spectral bound on the clique number*,
  arXiv:2412.19481 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Finset Matrix

/-! ### 1. Hypergraph Spectral Radius Subadditivity, Counting, and Upper Bounds -/

namespace Hypergraph

section SpectralBounds

variable {V : Type*} [Fintype V]

private lemma hypermatrix_spectralRadius_of_isEmpty [IsEmpty V] {r : ℕ}
    (A : Hypermatrix r V ℝ) : A.spectralRadius = 0 := by
  rw [Hypermatrix.spectralRadius_def]
  have hset :
      {t : ℝ | ∃ μ : ℂ, Hypermatrix.IsEigenvalue (R := ℂ) A.toComplex μ ∧ t = ‖μ‖} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro μ ⟨z, hz_ne, _⟩ _
    exact hz_ne (funext fun v ↦ (IsEmpty.false v).elim)
  rw [hset, Real.sSup_empty]

private lemma hypermatrix_spectralRadius_zero (r : ℕ) :
    (0 : Hypermatrix r V ℝ).spectralRadius = 0 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact hypermatrix_spectralRadius_of_isEmpty 0
  · refine le_antisymm (Real.sSup_le ?_ le_rfl) (Hypermatrix.spectralRadius_nonneg 0)
    rintro _ ⟨μ, ⟨z, hz_ne, hz_eq⟩, rfl⟩
    have ⟨i₀, hi₀⟩ : ∃ i : V, z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    have hcon := congrFun hz_eq i₀
    have hc0 : Hypermatrix.contract (R := ℂ) (0 : Hypermatrix r V ℝ).toComplex z i₀ = 0 := by
      cases r with
      | zero => simp
      | succ k => simp [Hypermatrix.contract_apply_succ, Hypermatrix.toComplex_apply]
    rw [hc0] at hcon
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hcon
    have hμ0 : μ = 0 := by
      cases r with
      | zero => simpa using hcon.symm
      | succ k =>
        rw [Nat.add_sub_cancel] at hcon
        exact (mul_eq_zero.mp hcon.symm).resolve_right (pow_ne_zero k hi₀)
    simp [hμ0]

/-- On an empty vertex type, every hypergraph adjacency spectral radius vanishes. -/
@[simp]
theorem spectralRadius_of_isEmpty [IsEmpty V] (r : ℕ) (H : Hypergraph V) :
    H.spectralRadius r = 0 :=
  hypermatrix_spectralRadius_of_isEmpty (H.adjTensor r)

/-- Subadditivity of hypergraph adjacency spectral radius under hyperedge unions (`2 ≤ r`). -/
theorem spectralRadius_le_add_of_edgeSet_subset_union {r : ℕ} (hr : 2 ≤ r) {H H₁ H₂ : Hypergraph V}
    (hsub : E(H) ⊆ E(H₁) ∪ E(H₂)) :
    H.spectralRadius r ≤ H₁.spectralRadius r + H₂.spectralRadius r := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [spectralRadius_def, Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
      (H.isSymmetric_adjTensor r) (H.isNonneg_adjTensor r)]
    set u := Hypermatrix.principalEigenvector hr (H.adjTensor r)
    have hu : u ∈ Hypermatrix.unitSphereNonneg r V :=
      Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr (H.adjTensor r)
    have hle_entry : ∀ m : Fin r → V, H.adjTensor r m ≤ H₁.adjTensor r m + H₂.adjTensor r m := by
      intro m
      classical
      simp only [adjTensor_apply]
      by_cases hE : Set.range m ∈ E(H)
      · rw [ite_eq_left hE]
        rcases hsub hE with h1 | h2
        · rw [ite_eq_left h1]
          exact le_add_of_nonneg_right (by split_ifs <;> positivity)
        · rw [ite_eq_left h2]
          exact le_add_of_nonneg_left (by split_ifs <;> positivity)
      · rw [ite_eq_right hE]
        exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    calc Hypermatrix.eval (H.adjTensor r) u
        ≤ Hypermatrix.eval (H₁.adjTensor r + H₂.adjTensor r) u :=
          Hypermatrix.eval_mono hle_entry hu.1
      _ = Hypermatrix.eval (H₁.adjTensor r) u + Hypermatrix.eval (H₂.adjTensor r) u :=
          Hypermatrix.eval_add _ _ u
      _ ≤ H₁.spectralRadius r + H₂.spectralRadius r :=
          add_le_add
            (Hypermatrix.eval_le_spectralRadius hr (H₁.isSymmetric_adjTensor r)
              (H₁.isNonneg_adjTensor r) hu)
            (Hypermatrix.eval_le_spectralRadius hr (H₂.isSymmetric_adjTensor r)
              (H₂.isNonneg_adjTensor r) hu)

/-- Exact edge count of a `d`-regular `r`-uniform hypergraph (`1 ≤ r`, `[Nonempty V]`,
`V(H) = Set.univ`): `(#H.edgeFinset : ℝ) = (|V| / r) * H.spectralRadius r`. -/
theorem IsRegularOfDegree.card_edgeFinset_eq_div_mul_spectralRadius [Nonempty V] {r d : ℕ}
    (hr : 1 ≤ r) {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform r)
    (hd : H.IsRegularOfDegree d) :
    (#H.edgeFinset : ℝ) = ((Fintype.card V : ℝ) / (r : ℝ)) * H.spectralRadius r := by
  rw [hd.spectralRadius_eq hr hV hU]
  have hdeg := (H.isRegularOfDegree_iff_of_vertexSet_eq_univ hV d).mp hd
  have hhand := hU.sum_degree_eq_mul_size_univ
  rw [← H.card_edgeFinset, Finset.sum_congr rfl fun v _ ↦ hdeg v, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hhand
  have hhand_r : (Fintype.card V : ℝ) * (d : ℝ) = (r : ℝ) * (#H.edgeFinset : ℝ) := by
    exact_mod_cast hhand
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_eq_mul_div, eq_div_iff hr_ne]; linarith

/-- Edge-counting spectral upper bound for `r`-uniform hypergraphs (`2 ≤ r`):
`(#H.edgeFinset : ℝ) ≤ (|V| / r) * H.spectralRadius r`. -/
theorem card_edgeFinset_le_div_mul_spectralRadius {r : ℕ} (hr : 2 ≤ r) {H : Hypergraph V}
    (hU : H.IsUniform r) :
    (#H.edgeFinset : ℝ) ≤ ((Fintype.card V : ℝ) / (r : ℝ)) * H.spectralRadius r := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hE0 : H.edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have hc := hU.card_eq_of_mem_edgeFinset he
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < #e)
      exact IsEmpty.false v
    simp [hE0]
  · have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hhand : (r : ℝ) * (#H.edgeFinset : ℝ) = ∑ i : V, (H.degree i : ℝ) := by
      have h := hU.sum_degree_eq_mul_size_univ
      rw [← H.card_edgeFinset] at h
      exact_mod_cast h.symm
    have heval := H.eval_adjTensor_uniformVec hr1 hU
    have hle := Hypermatrix.eval_le_spectralRadius hr (H.isSymmetric_adjTensor r)
      (H.isNonneg_adjTensor r) (Hypermatrix.uniformVec_mem_unitSphereNonneg hr1)
    rw [heval, ← hhand] at hle
    have hmul : (r : ℝ) * (#H.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) * H.spectralRadius r := by
      have h1 : (1 / (Fintype.card V : ℝ)) * ((r : ℝ) * (#H.edgeFinset : ℝ)) ≤
          H.spectralRadius r := hle
      have h2 := mul_le_mul_of_nonneg_left h1 hV_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hV_pos.ne', one_mul] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]; linarith

/-- Maclaurin–Hölder upper bound on the adjacency spectral radius of any `t`-uniform hypergraph
(`2 ≤ t`): `H.spectralRadius t ≤ (t / |V|) * C(|V|, t)^(1/t) * (#H.edgeFinset)^((t-1)/t)`. -/
theorem IsUniform.spectralRadius_le {t : ℕ} (ht : 2 ≤ t) {H : Hypergraph V} (hU : H.IsUniform t) :
    H.spectralRadius t ≤
      ((t : ℝ) / (Fintype.card V : ℝ)) * (((Fintype.card V).choose t : ℝ) ^ (1 / (t : ℝ))) *
        (#H.edgeFinset : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [spectralRadius_of_isEmpty]; positivity
  · set n : ℕ := Fintype.card V
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
    have ht1 : 1 ≤ t := by omega
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have ht_gt1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
    set x := Hypermatrix.principalEigenvector ht (H.adjTensor t)
    have hx := Hypermatrix.principalEigenvector_mem_unitSphereNonneg ht (H.adjTensor t)
    have hrho : H.spectralRadius t = (t : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v := by
      rw [spectralRadius_def, Hypermatrix.spectralRadius_eq_eval_principalEigenvector ht
        (H.isSymmetric_adjTensor t) (H.isNonneg_adjTensor t), H.eval_adjTensor ht1 hU x]
    let y : V → ℝ := fun v ↦ x v ^ t
    have hy0 : ∀ v : V, 0 ≤ y v := fun v ↦ pow_nonneg (hx.1 v) t
    have hy1 : ∑ v : V, y v = 1 := hx.2
    have hprod_eq : ∀ e ∈ H.edgeFinset,
        ∏ v ∈ e, x v = (1 : ℝ) * (∏ v ∈ e, y v) ^ (1 / (t : ℝ)) := fun e _ ↦ by
      rw [one_mul, show ∏ v ∈ e, y v = (∏ v ∈ e, x v) ^ t by simp [y, Finset.prod_pow],
        ← Real.rpow_natCast (∏ v ∈ e, x v) t,
        ← Real.rpow_mul (Finset.prod_nonneg fun v _ ↦ hx.1 v),
        mul_one_div_cancel ht_pos.ne', Real.rpow_one]
    have hpq : ((t : ℝ) / ((t : ℝ) - 1)).HolderConjugate (t : ℝ) :=
      (Real.HolderConjugate.conjExponent ht_gt1).symm
    have hholder : ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v ≤
        (#H.edgeFinset : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
          (∑ e ∈ H.edgeFinset, ∏ v ∈ e, y v) ^ (1 / (t : ℝ)) := by
      calc ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v
          = ∑ e ∈ H.edgeFinset, (1 : ℝ) * (∏ v ∈ e, y v) ^ (1 / (t : ℝ)) :=
            Finset.sum_congr rfl hprod_eq
        _ ≤ (∑ _e ∈ H.edgeFinset, (1 : ℝ) ^ ((t : ℝ) / ((t : ℝ) - 1))) ^
              (1 / ((t : ℝ) / ((t : ℝ) - 1))) *
              (∑ e ∈ H.edgeFinset, ((∏ v ∈ e, y v) ^ (1 / (t : ℝ))) ^ (t : ℝ)) ^ (1 / (t : ℝ)) :=
            Real.inner_le_Lp_mul_Lq_of_nonneg H.edgeFinset hpq (fun _ _ ↦ zero_le_one)
              fun e _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun v _ ↦ hy0 v) _
        _ = (#H.edgeFinset : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
              (∑ e ∈ H.edgeFinset, ∏ v ∈ e, y v) ^ (1 / (t : ℝ)) := by
            have he1 : (∑ _e ∈ H.edgeFinset, (1 : ℝ) ^ ((t : ℝ) / ((t : ℝ) - 1))) =
                (#H.edgeFinset : ℝ) := by simp [Real.one_rpow]
            have he2 : ∀ e ∈ H.edgeFinset,
                ((∏ v ∈ e, y v) ^ (1 / (t : ℝ))) ^ (t : ℝ) = ∏ v ∈ e, y v := fun e _ ↦ by
              rw [← Real.rpow_mul (Finset.prod_nonneg fun v _ ↦ hy0 v),
                one_div_mul_cancel ht_pos.ne', Real.rpow_one]
            rw [he1, one_div_div, Finset.sum_congr rfl he2]
    have hsum_y_le : ∑ e ∈ H.edgeFinset, ∏ v ∈ e, y v ≤ ((n.choose t : ℝ) / (n : ℝ) ^ t) := by
      have hsub : H.edgeFinset ⊆ (Finset.univ : Finset V).powersetCard t := fun e he ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hU.card_eq_of_mem_edgeFinset he⟩
      have h1 : ∑ e ∈ H.edgeFinset, ∏ v ∈ e, y v ≤ (Finset.univ : Finset V).esymmSum t y := by
        rw [Finset.esymmSum_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.prod_nonneg fun v _ ↦ hy0 v
      by_cases htn : t ≤ n
      · have hmac := Finset.esymmSum_le_choose_mul_avg_pow (Finset.univ : Finset V) ht1
          (by simpa [n] using htn) fun v _ ↦ hy0 v
        simp only [Finset.card_univ, hy1, div_pow, one_pow, mul_one_div] at hmac
        exact h1.trans (by simpa [n] using hmac)
      · have hemp : H.edgeFinset = ∅ := by
          ext e; simp only [Finset.notMem_empty, iff_false]; intro he
          exact htn (hU.card_eq_of_mem_edgeFinset he ▸ Finset.card_le_univ e)
        rw [hemp, Finset.sum_empty]; positivity
    have hrpow_y : (∑ e ∈ H.edgeFinset, ∏ v ∈ e, y v) ^ (1 / (t : ℝ)) ≤
        ((n.choose t : ℝ) ^ (1 / (t : ℝ))) / (n : ℝ) := by
      have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun e _ ↦ Finset.prod_nonneg fun v _ ↦ hy0 v)
        hsum_y_le (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
      rw [Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg hn_pos.le t),
        ← Real.rpow_natCast (n : ℝ) t, ← Real.rpow_mul hn_pos.le,
        mul_one_div_cancel ht_pos.ne', Real.rpow_one] at h1
      exact h1
    rw [hrho]
    calc (t : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v
        ≤ (t : ℝ) * ((#H.edgeFinset : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
            (∑ e ∈ H.edgeFinset, ∏ v ∈ e, y v) ^ (1 / (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hholder ht_pos.le
      _ ≤ (t : ℝ) * ((#H.edgeFinset : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) *
            (((n.choose t : ℝ) ^ (1 / (t : ℝ))) / (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_y ?_) ht_pos.le
          exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ = ((t : ℝ) / (n : ℝ)) * ((n.choose t : ℝ) ^ (1 / (t : ℝ))) *
            (#H.edgeFinset : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by ring

/-- An `r`-uniform hypergraph (`2 ≤ r`) with a single hyperedge has spectral radius `1`. -/
theorem IsUniform.spectralRadius_eq_one_of_edgeFinset_singleton {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hU : H.IsUniform r) {s : Finset V} (hs : H.edgeFinset = {s}) :
    H.spectralRadius r = 1 := by
  classical
  have hs_mem : s ∈ H.edgeFinset := by simp [hs]
  have hs_card : #s = r := hU.card_eq_of_mem_edgeFinset hs_mem
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < #s)
  have : Nonempty V := ⟨v₀⟩
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hle : H.spectralRadius r ≤ 1 := by
    rw [spectralRadius_def, Hypermatrix.spectralRadius_eq_eval_principalEigenvector hr
      (H.isSymmetric_adjTensor r) (H.isNonneg_adjTensor r), H.eval_adjTensor hr1 hU, hs,
      Finset.sum_singleton]
    set x := Hypermatrix.principalEigenvector hr (H.adjTensor r)
    have hx := Hypermatrix.principalEigenvector_mem_unitSphereNonneg hr (H.adjTensor r)
    have hgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (1 : ℝ) / (r : ℝ))
      (fun v ↦ x v ^ r) (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, hs_card, hr_pos.ne'])
      (fun v _ ↦ pow_nonneg (hx.1 v) r)
    have hprod_eq : ∏ v ∈ s, (x v ^ r) ^ ((1 : ℝ) / (r : ℝ)) = ∏ v ∈ s, x v :=
      Finset.prod_congr rfl fun v _ ↦ by
        rw [← Real.rpow_natCast (x v) r, ← Real.rpow_mul (hx.1 v),
          mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    have hsum_le : ∑ v ∈ s, ((1 : ℝ) / (r : ℝ)) * x v ^ r ≤ (1 : ℝ) / (r : ℝ) := by
      rw [← Finset.mul_sum]
      calc ((1 : ℝ) / (r : ℝ)) * ∑ v ∈ s, x v ^ r
          ≤ ((1 : ℝ) / (r : ℝ)) * ∑ v : V, x v ^ r :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
                fun v _ _ ↦ pow_nonneg (hx.1 v) r) (by positivity)
        _ = (1 : ℝ) / (r : ℝ) := by rw [hx.2, mul_one]
    rw [hprod_eq] at hgm
    have hprod_le : ∏ v ∈ s, x v ≤ (1 : ℝ) / (r : ℝ) := hgm.trans hsum_le
    calc (r : ℝ) * ∏ v ∈ s, x v ≤ (r : ℝ) * ((1 : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le hr_pos.le
      _ = 1 := mul_one_div_cancel hr_pos.ne'
  have hge : 1 ≤ H.spectralRadius r := by
    let ind : V → ℝ := fun v ↦ if v ∈ s then 1 else 0
    have hind_ne : ind ≠ 0 := fun h0 ↦ by have h := congrFun h0 v₀; simp [ind, hv₀] at h
    have heig : (H.adjTensor r).IsEigenvector (1 : ℝ) ind := by
      refine ⟨hind_ne, funext fun i ↦ ?_⟩
      rw [H.contract_adjTensor_apply hr1 hU]
      have hinc : H.incEdgeFinset i = if i ∈ s then {s} else ∅ := by
        ext e
        split_ifs with hi
        · simp only [incEdgeFinset_def, Finset.mem_filter, hs, Finset.mem_singleton]
          exact ⟨And.left, by rintro rfl; exact ⟨rfl, hi⟩⟩
        · simp only [incEdgeFinset_def, Finset.mem_filter, hs, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro rfl
          exact hi
      rw [hinc]
      split_ifs with hi
      · rw [Finset.sum_singleton, one_smul]
        have hprod : ∏ v ∈ s.erase i, ind v = 1 :=
          Finset.prod_eq_one fun v hv ↦ by simp [ind, (Finset.mem_erase.mp hv).2]
        simpa [ind, hi, Hypermatrix.powVec_apply] using hprod
      · simp [ind, hi, zero_pow (by omega : r - 1 ≠ 0)]
    simpa [spectralRadius_def] using Hypermatrix.abs_le_spectralRadius hr1 heig.isEigenvalue
  exact le_antisymm hle hge

end SpectralBounds

end Hypergraph

/-! ### 2. Simple-Graph `t`-Clique Hypergraph, Tensor, and Clique Spectral Radius -/

namespace SimpleGraph

section CliqueTensorDefs

variable {V : Type*}

/-- The `t`-uniform clique hypergraph of a simple graph `G`: vertex set `Set.univ` and hyperedges
given by the `t`-cliques of `G`. -/
def tCliqueHypergraph (G : SimpleGraph V) (t : ℕ) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := { e : Set V | ∃ s ∈ G.cliqueSet t, (s : Set V) = e }
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `SimpleGraph.tCliqueHypergraph`. -/
lemma tCliqueHypergraph_def (G : SimpleGraph V) (t : ℕ) :
    G.tCliqueHypergraph t =
      { vertexSet := Set.univ
        edgeSet := { e : Set V | ∃ s ∈ G.cliqueSet t, (s : Set V) = e }
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp]
theorem vertexSet_tCliqueHypergraph (G : SimpleGraph V) (t : ℕ) :
    (G.tCliqueHypergraph t).vertexSet = Set.univ := rfl

@[simp, grind =]
theorem mem_edgeSet_tCliqueHypergraph_iff (G : SimpleGraph V) (t : ℕ) (e : Set V) :
    e ∈ (G.tCliqueHypergraph t).edgeSet ↔ ∃ s ∈ G.cliqueSet t, (s : Set V) = e := Iff.rfl

/-- The `t`-clique hypergraph `G.tCliqueHypergraph t` is `t`-uniform. -/
theorem tCliqueHypergraph_isUniform (G : SimpleGraph V) (t : ℕ) :
    (G.tCliqueHypergraph t).IsUniform t := by
  intro e he
  rcases (mem_edgeSet_tCliqueHypergraph_iff G t e).mp he with ⟨s, hs, rfl⟩
  refine ⟨s.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  exact hs.card_eq

/-- For finite `G`, the hyperedges of `G.tCliqueHypergraph t` are precisely `G.cliqueFinset t`. -/
theorem mem_edgeFinset_tCliqueHypergraph_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (s : Finset V) :
    s ∈ (G.tCliqueHypergraph t).edgeFinset ↔ s ∈ G.cliqueFinset t := by
  rw [Hypergraph.mem_edgeFinset, mem_edgeSet_tCliqueHypergraph_iff, mem_cliqueFinset_iff]
  exact ⟨fun ⟨s', hs', heq⟩ ↦ (Finset.coe_injective heq) ▸ hs', fun hs ↦ ⟨s, hs, rfl⟩⟩

/-- The hyperedge finset of `G.tCliqueHypergraph t` equals `G.cliqueFinset t`. -/
theorem edgeFinset_tCliqueHypergraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    (G.tCliqueHypergraph t).edgeFinset = G.cliqueFinset t :=
  Finset.ext fun s ↦ G.mem_edgeFinset_tCliqueHypergraph_iff t s

/-- The size of `G.tCliqueHypergraph t` equals `#(G.cliqueFinset t)`. -/
theorem size_tCliqueHypergraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    (G.tCliqueHypergraph t).size = (G.cliqueFinset t).card := by
  rw [← Hypergraph.card_edgeFinset, G.edgeFinset_tCliqueHypergraph]

/-- The `t`-clique degree of a vertex `v` in `G`: the number of `t`-cliques of `G` containing
`v`. -/
noncomputable def tCliqueDegree (G : SimpleGraph V) (t : ℕ) (v : V) : ℕ :=
  (G.tCliqueHypergraph t).degree v

/-- Definitional unfolding of `SimpleGraph.tCliqueDegree`. -/
lemma tCliqueDegree_def (G : SimpleGraph V) (t : ℕ) (v : V) :
    G.tCliqueDegree t v = (G.tCliqueHypergraph t).degree v := rfl

/-- Explicit finite-set filter formula for `SimpleGraph.tCliqueDegree`. -/
theorem tCliqueDegree_eq_card_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (v : V) :
    G.tCliqueDegree t v = ((G.cliqueFinset t).filter (v ∈ ·)).card := by
  rw [tCliqueDegree_def, ← Hypergraph.card_incEdgeFinset]
  congr 1
  ext s
  rw [Hypergraph.mem_incEdgeFinset, Finset.mem_filter, ← Hypergraph.mem_edgeFinset,
    G.mem_edgeFinset_tCliqueHypergraph_iff, and_comm]

/-- Handshaking identity for `t`-cliques: `∑ v, G.tCliqueDegree t v = t * #(G.cliqueFinset t)`. -/
theorem sum_tCliqueDegree_eq_mul_card_cliqueFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    ∑ v : V, G.tCliqueDegree t v = t * (G.cliqueFinset t).card := by
  simpa [tCliqueDegree_def, G.size_tCliqueHypergraph] using
    (G.tCliqueHypergraph_isUniform t).sum_degree_eq_mul_size_univ

@[simp]
theorem tCliqueDegree_zero (G : SimpleGraph V) (v : V) : G.tCliqueDegree 0 v = 0 := by
  rw [tCliqueDegree_def, Hypergraph.degree_def]
  have hinc : (G.tCliqueHypergraph 0).incEdges v = ∅ := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, mem_edgeSet_tCliqueHypergraph_iff,
      mem_cliqueSet_iff, isNClique_iff, Finset.card_eq_zero, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨s, ⟨_, rfl⟩, rfl⟩, hv⟩
    simp at hv
  rw [hinc, Set.ncard_empty]

@[simp]
theorem tCliqueDegree_one (G : SimpleGraph V) (v : V) : G.tCliqueDegree 1 v = 1 := by
  rw [tCliqueDegree_def, Hypergraph.degree_def]
  have hinc : (G.tCliqueHypergraph 1).incEdges v = {({v} : Set V)} := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, mem_edgeSet_tCliqueHypergraph_iff,
      mem_cliqueSet_iff, isNClique_iff, Finset.card_eq_one, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨s, ⟨_, x, rfl⟩, rfl⟩, hv⟩
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hv
      simp [hv]
    · rintro rfl
      exact ⟨⟨{v}, ⟨by simp, v, rfl⟩, by simp⟩, Set.mem_singleton v⟩
  rw [hinc, Set.ncard_singleton]

/-- The `1`-clique hypergraph of any simple graph is `1`-regular. -/
theorem isRegularOfDegree_tCliqueHypergraph_one (G : SimpleGraph V) :
    (G.tCliqueHypergraph 1).IsRegularOfDegree 1 := by
  rw [(G.tCliqueHypergraph 1).isRegularOfDegree_iff_of_vertexSet_eq_univ rfl 1]
  exact G.tCliqueDegree_one

/-- The order-`t` clique tensor `𝒜_t(G)` of a simple graph `G`, whose entry at `m : Fin t → V` is
`1 / (t - 1)!` when `Set.range m` is a `t`-clique of `G` and `0` otherwise. -/
noncomputable def cliqueTensor (G : SimpleGraph V) (t : ℕ) : Hypermatrix t V ℝ :=
  (G.tCliqueHypergraph t).adjTensor t

/-- Definitional unfolding of `SimpleGraph.cliqueTensor`. -/
lemma cliqueTensor_def (G : SimpleGraph V) (t : ℕ) :
    G.cliqueTensor t = (G.tCliqueHypergraph t).adjTensor t := rfl

@[simp, grind =]
theorem cliqueTensor_apply (G : SimpleGraph V) (t : ℕ) (m : Fin t → V) :
    G.cliqueTensor t m = by
      classical exact if Set.range m ∈ (G.tCliqueHypergraph t).edgeSet then
        1 / ((t - 1).factorial : ℝ) else 0 := rfl

/-- Evaluation formula for `cliqueTensor` in terms of `G.cliqueFinset t`. -/
theorem cliqueTensor_apply_eq_ite [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (m : Fin t → V) :
    G.cliqueTensor t m =
      if Finset.univ.image m ∈ G.cliqueFinset t then 1 / ((t - 1).factorial : ℝ) else 0 := by
  classical
  have hiff : Set.range m ∈ (G.tCliqueHypergraph t).edgeSet ↔
      Finset.univ.image m ∈ G.cliqueFinset t := by
    rw [← G.mem_edgeFinset_tCliqueHypergraph_iff, Hypergraph.mem_edgeFinset, Finset.coe_image,
      Finset.coe_univ, Set.image_univ]
  rw [cliqueTensor_apply]
  exact if_congr hiff rfl rfl

/-- `G.cliqueTensor t` is symmetric. -/
theorem isSymmetric_cliqueTensor (G : SimpleGraph V) (t : ℕ) : (G.cliqueTensor t).IsSymmetric :=
  (G.tCliqueHypergraph t).isSymmetric_adjTensor t

/-- `G.cliqueTensor t` is entrywise nonnegative. -/
theorem isNonneg_cliqueTensor (G : SimpleGraph V) (t : ℕ) : (G.cliqueTensor t).IsNonneg :=
  (G.tCliqueHypergraph t).isNonneg_adjTensor t

/-- Homogeneous evaluation of `G.cliqueTensor t` (`1 ≤ t`) equals
`t * ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v`. -/
theorem eval_cliqueTensor [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) (x : V → ℝ) :
    Hypermatrix.eval (G.cliqueTensor t) x = (t : ℝ) * ∑ s ∈ G.cliqueFinset t, ∏ v ∈ s, x v := by
  rw [cliqueTensor_def,
    (G.tCliqueHypergraph t).eval_adjTensor ht (G.tCliqueHypergraph_isUniform t),
    G.edgeFinset_tCliqueHypergraph]

/-- The `t`-clique spectral radius `ρ_t(G)` of a finite simple graph `G`. -/
noncomputable def cliqueSpectralRadius [Fintype V] (G : SimpleGraph V) (t : ℕ) : ℝ :=
  (G.tCliqueHypergraph t).spectralRadius t

/-- Definitional unfolding of `SimpleGraph.cliqueSpectralRadius`. -/
lemma cliqueSpectralRadius_def [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    G.cliqueSpectralRadius t = (G.tCliqueHypergraph t).spectralRadius t := rfl

/-- Nonnegativity of `SimpleGraph.cliqueSpectralRadius`. -/
theorem cliqueSpectralRadius_nonneg [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    0 ≤ G.cliqueSpectralRadius t :=
  (G.tCliqueHypergraph t).spectralRadius_nonneg t

@[simp]
theorem cliqueSpectralRadius_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (t : ℕ) :
    G.cliqueSpectralRadius t = 0 :=
  (G.tCliqueHypergraph t).spectralRadius_of_isEmpty t

@[simp]
theorem cliqueSpectralRadius_zero [Fintype V] (G : SimpleGraph V) :
    G.cliqueSpectralRadius 0 = 0 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact G.cliqueSpectralRadius_isEmpty 0
  · refine le_antisymm (Real.sSup_le ?_ le_rfl) (G.cliqueSpectralRadius_nonneg 0)
    rintro _ ⟨μ, ⟨z, _, hz_eq⟩, rfl⟩
    have h0 := congrFun hz_eq v₀
    rw [Hypermatrix.contract_zero_order] at h0
    have hμ0 : μ = 0 := by simpa [Hypermatrix.powVec_apply] using h0.symm
    simp [hμ0]

@[simp]
theorem cliqueSpectralRadius_one [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.cliqueSpectralRadius 1 = 1 := by
  rw [cliqueSpectralRadius_def]
  exact_mod_cast (G.isRegularOfDegree_tCliqueHypergraph_one).spectralRadius_eq le_rfl rfl
    (G.tCliqueHypergraph_isUniform 1)

/-- If `G` is `K_t`-free, its `t`-clique spectral radius is `0`. -/
theorem cliqueSpectralRadius_of_cliqueFree [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (hG : G.CliqueFree t) : G.cliqueSpectralRadius t = 0 := by
  rcases Nat.lt_trichotomy t 1 with ht0 | rfl | _
  · obtain rfl : t = 0 := by omega
    exact G.cliqueSpectralRadius_zero
  · have : IsEmpty V := by
      rw [isEmpty_iff]; intro v; exact hG {v} (by simp)
    exact G.cliqueSpectralRadius_isEmpty 1
  · have hzero : G.cliqueTensor t = 0 := by
      ext m
      classical
      rw [cliqueTensor_apply]
      split_ifs with hm
      · rcases (mem_edgeSet_tCliqueHypergraph_iff G t (Set.range m)).mp hm with ⟨s, hs, _⟩
        exact (hG s hs).elim
      · rfl
    rw [cliqueSpectralRadius_def, Hypergraph.spectralRadius_def, ← cliqueTensor_def, hzero]
    exact Hypergraph.hypermatrix_spectralRadius_zero t

/-- The `t`-clique spectral radius (`2 ≤ t`) of the edgeless graph `⊥` vanishes. -/
theorem cliqueSpectralRadius_bot [Fintype V] {t : ℕ} (ht : 2 ≤ t) :
    (⊥ : SimpleGraph V).cliqueSpectralRadius t = 0 :=
  cliqueSpectralRadius_of_cliqueFree (cliqueFree_bot ht)

/-- Subgraph monotonicity of `cliqueSpectralRadius` for `2 ≤ t`. -/
theorem cliqueSpectralRadius_mono [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) {t : ℕ}
    (ht : 2 ≤ t) : G.cliqueSpectralRadius t ≤ H.cliqueSpectralRadius t := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [cliqueSpectralRadius_def, cliqueSpectralRadius_def,
      Hypergraph.spectralRadius_def, Hypergraph.spectralRadius_def,
      ← cliqueTensor_def, ← cliqueTensor_def]
    refine Hypermatrix.spectralRadius_mono ht (G.isSymmetric_cliqueTensor t)
      (G.isNonneg_cliqueTensor t) (H.isSymmetric_cliqueTensor t) fun m ↦ ?_
    classical
    simp only [cliqueTensor_apply]
    by_cases hG : Set.range m ∈ (G.tCliqueHypergraph t).edgeSet
    · obtain ⟨s, hs, heq⟩ := (mem_edgeSet_tCliqueHypergraph_iff G t (Set.range m)).mp hG
      have hH : Set.range m ∈ (H.tCliqueHypergraph t).edgeSet :=
        (mem_edgeSet_tCliqueHypergraph_iff H t (Set.range m)).mpr ⟨s, hs.mono hGH, heq⟩
      rw [ite_eq_left hG, ite_eq_left hH]
    · rw [ite_eq_right hG]
      split_ifs <;> positivity

end CliqueTensorDefs

section IsoAndTwo

/-- Graph isomorphisms preserve `t`-clique degree. -/
theorem Iso.tCliqueDegree_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (t : ℕ) (v : V) : H.tCliqueDegree t (e v) = G.tCliqueDegree t v := by
  classical
  let f : Set V → Set W := fun s ↦ (e : V → W) '' s
  have hf_inj : Function.Injective f := Set.image_injective.mpr e.injective
  have himg : (H.tCliqueHypergraph t).incEdges (e v) =
      f '' (G.tCliqueHypergraph t).incEdges v := by
    ext s
    simp only [Hypergraph.mem_incEdges_iff, mem_edgeSet_tCliqueHypergraph_iff, Set.mem_image, f]
    constructor
    · rintro ⟨⟨s₀, hs₀, rfl⟩, hevs₀⟩
      let s₁ := s₀.map e.symm.toEquiv.toEmbedding
      have hs₁ : G.IsNClique t s₁ := by
        refine ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_map, hs₀.card_eq]⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
        exact e.symm.map_rel_iff.mpr (hs₀.isClique ha' hb' fun h ↦ hab (congrArg e.symm h))
      refine ⟨(s₁ : Set V), ⟨⟨s₁, hs₁, rfl⟩, ?_⟩, ?_⟩
      · simp only [s₁, Finset.coe_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
          Set.mem_image, Finset.mem_coe]
        exact ⟨e v, hevs₀, e.symm_apply_apply v⟩
      · ext w
        simp only [s₁, Finset.coe_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
          Set.image_image, Set.mem_image, Finset.mem_coe, e.apply_symm_apply]
        exact ⟨fun ⟨w', hw', h⟩ ↦ h ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩
    · rintro ⟨s', ⟨⟨s₀, hs₀, rfl⟩, hvs₀⟩, rfl⟩
      let s₁ := s₀.map e.toEquiv.toEmbedding
      have hs₁ : H.IsNClique t s₁ := by
        refine ⟨fun a ha b hb hab ↦ ?_, by rw [Finset.card_map, hs₀.card_eq]⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
        exact e.map_rel_iff.mpr (hs₀.isClique ha' hb' fun h ↦ hab (congrArg e h))
      refine ⟨⟨s₁, hs₁, ?_⟩, ?_⟩
      · ext w; simp [s₁]
      · exact ⟨v, hvs₀, rfl⟩
  rw [tCliqueDegree_def, tCliqueDegree_def, Hypergraph.degree_def, Hypergraph.degree_def,
    himg, Set.ncard_image_of_injective _ hf_inj]

/-- Graph isomorphisms preserve `cliqueSpectralRadius`. -/
theorem Iso.cliqueSpectralRadius_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    G.cliqueSpectralRadius t = H.cliqueSpectralRadius t := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty; simp
  · have : Nonempty W := hV.map e
    rcases lt_or_ge t 2 with ht | ht2
    · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
      · simp
      · simp
    · have hsph : ∀ x : W → ℝ, x ∈ Hypermatrix.unitSphereNonneg t W ↔
          x ∘ e ∈ Hypermatrix.unitSphereNonneg t V := fun x ↦ by
        simp only [Hypermatrix.mem_unitSphereNonneg, Function.comp_apply]
        exact and_congr ⟨fun h v ↦ h (e v), fun h w ↦ by simpa using h (e.symm w)⟩
          (by rw [Fintype.sum_equiv e.toEquiv (fun v ↦ x (e v) ^ t) (fun w ↦ x w ^ t)
            fun _ ↦ rfl])
      have heval : ∀ x : W → ℝ,
          Hypermatrix.eval (G.cliqueTensor t) (x ∘ e) = Hypermatrix.eval (H.cliqueTensor t) x :=
        fun x ↦ by
          rw [G.eval_cliqueTensor (by omega), H.eval_cliqueTensor (by omega)]
          congr 1
          refine Finset.sum_nbij (fun s ↦ s.map e.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
          · intro s hs
            have hs' := mem_cliqueFinset_iff.mp hs
            refine mem_cliqueFinset_iff.mpr ⟨?_, by rw [Finset.card_map, hs'.card_eq]⟩
            intro a ha b hb hab
            rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
            rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
            exact e.map_rel_iff.mpr (hs'.isClique ha' hb' fun h ↦ hab (congrArg e h))
          · intro s₁ _ s₂ _ h
            exact Finset.map_injective _ h
          · intro s hs
            have hs' := mem_cliqueFinset_iff.mp hs
            let s' := s.map e.symm.toEquiv.toEmbedding
            refine ⟨s', Finset.mem_coe.mpr (mem_cliqueFinset_iff.mpr ⟨?_, by
              rw [Finset.card_map, hs'.card_eq]⟩), ?_⟩
            · intro a ha b hb hab
              rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
              rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
              exact e.symm.map_rel_iff.mpr (hs'.isClique ha' hb' fun h ↦ hab (congrArg e.symm h))
            · ext w
              simp only [s', Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
              exact ⟨fun ⟨v, ⟨w', hw', h1⟩, h2⟩ ↦ by
                have hw'w : w' = w := by rw [← h2, ← h1, e.apply_symm_apply]
                exact hw'w ▸ hw',
                fun hw ↦ ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
          · intro s _
            simp [Finset.prod_map]
      have himg : Hypermatrix.eval (G.cliqueTensor t) '' Hypermatrix.unitSphereNonneg t V =
          Hypermatrix.eval (H.cliqueTensor t) '' Hypermatrix.unitSphereNonneg t W := by
        ext y
        simp only [Set.mem_image]
        refine ⟨fun ⟨z, hz, hy⟩ ↦ ⟨z ∘ e.symm, (hsph _).mpr ?_, ?_⟩,
          fun ⟨x, hx, hy⟩ ↦ ⟨x ∘ e, (hsph x).mp hx, (heval x).trans hy⟩⟩
        · simpa [Function.comp_def] using hz
        · rw [← hy, ← heval (z ∘ e.symm)]; congr 1; funext v; simp
      rw [cliqueSpectralRadius_def, cliqueSpectralRadius_def,
        Hypergraph.spectralRadius_def, Hypergraph.spectralRadius_def,
        ← cliqueTensor_def, ← cliqueTensor_def,
        Hypermatrix.spectralRadius_eq_sSup_eval_unitSphereNonneg ht2
          (G.isSymmetric_cliqueTensor t) (G.isNonneg_cliqueTensor t),
        Hypermatrix.spectralRadius_eq_sSup_eval_unitSphereNonneg ht2
          (H.isSymmetric_cliqueTensor t) (H.isNonneg_cliqueTensor t), himg]

/-- Entrywise identification of the `2`-clique tensor with the adjacency matrix of `G`. -/
theorem cliqueTensor_two_eq_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : Fin 2 → V) : G.cliqueTensor 2 m = G.adjMatrix ℝ (m 0) (m 1) := by
  classical
  have hiff : Set.range m ∈ (G.tCliqueHypergraph 2).edgeSet ↔ G.Adj (m 0) (m 1) := by
    simp only [mem_edgeSet_tCliqueHypergraph_iff, mem_cliqueSet_iff, isNClique_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, ⟨hscl, hsc⟩, hseq⟩
      have hm0 : m 0 ∈ (s : Set V) := hseq ▸ Set.mem_range_self 0
      have hm1 : m 1 ∈ (s : Set V) := hseq ▸ Set.mem_range_self 1
      have hne : m 0 ≠ m 1 := by
        intro heq
        have hsub : Set.range m ⊆ ({m 0} : Set V) := by
          rintro x ⟨j, rfl⟩; fin_cases j <;> simp [heq]
        have hs1 : (s : Set V).ncard ≤ 1 := by
          rw [hseq]
          exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
        rw [Set.ncard_coe_finset, hsc] at hs1; omega
      exact hscl hm0 hm1 hne
    · intro hadj
      refine ⟨{m 0, m 1}, ⟨?_, Finset.card_pair hadj.ne⟩, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [absurd rfl hab, hadj, hadj.symm, absurd rfl hab]
      · ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]; tauto
  rw [cliqueTensor_apply, adjMatrix_apply]
  refine if_congr hiff ?_ rfl
  norm_num

/-- At `t = 2`, homogeneous evaluation of `G.cliqueTensor 2` equals the adjacency quadratic form
`x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)`. -/
theorem eval_cliqueTensor_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    Hypermatrix.eval (G.cliqueTensor 2) x = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  let e : (Fin 2 → V) ≃ V × V :=
    { toFun := fun m ↦ (m 0, m 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun m ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Hypermatrix.eval_def, Fintype.sum_equiv e _
    (fun p : V × V ↦ G.adjMatrix ℝ p.1 p.2 * (x p.1 * x p.2)) fun m ↦ by
      rw [cliqueTensor_two_eq_adjMatrix, Fin.prod_univ_two]; rfl]
  simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- At `t = 2`, the clique spectral radius coincides with the adjacency spectral radius:
`G.cliqueSpectralRadius 2 = G.adjSpectralRadius`. -/
theorem cliqueSpectralRadius_two_eq_adjSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.cliqueSpectralRadius 2 = G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · refine le_antisymm ?_ ?_
    · rw [cliqueSpectralRadius_def, Hypergraph.spectralRadius_def,
        Hypermatrix.spectralRadius_eq_eval_principalEigenvector le_rfl
          ((G.tCliqueHypergraph 2).isSymmetric_adjTensor 2)
          ((G.tCliqueHypergraph 2).isNonneg_adjTensor 2),
        ← cliqueTensor_def, eval_cliqueTensor_two]
      have hx := Hypermatrix.principalEigenvector_mem_unitSphereNonneg (by omega : 2 ≤ 2)
        (G.cliqueTensor 2)
      have hdot : Hypermatrix.principalEigenvector le_rfl (G.cliqueTensor 2) ⬝ᵥ
          Hypermatrix.principalEigenvector le_rfl (G.cliqueTensor 2) = 1 := by
        simpa [dotProduct, sq] using hx.2
      exact (G.adjSpectralRadius_dotProduct_mulVec_le _).trans_eq (by rw [hdot, mul_one])
    · obtain ⟨v, hv_nn, hv_unit, hv_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
      have hv_sph : v ∈ Hypermatrix.unitSphereNonneg 2 V :=
        ⟨hv_nn, by simpa [dotProduct, sq] using hv_unit⟩
      have heval : G.adjSpectralRadius = Hypermatrix.eval (G.cliqueTensor 2) v := by
        rw [eval_cliqueTensor_two, hv_eig, dotProduct_smul, smul_eq_mul, hv_unit, mul_one]
      rw [heval, cliqueSpectralRadius_def, Hypergraph.spectralRadius_def, ← cliqueTensor_def]
      exact Hypermatrix.eval_le_spectralRadius le_rfl (G.isSymmetric_cliqueTensor 2)
        (G.isNonneg_cliqueTensor 2) hv_sph

end IsoAndTwo

/-! ### 3. Clique-Counting Spectral Inequality and Complete Equipartite Evaluations -/

section CountingAndEquipartite

variable {V : Type*}

/-- **Clique-counting spectral inequality**: for `1 ≤ t`,
`#(G.cliqueFinset t) ≤ (|V| / t) * G.cliqueSpectralRadius t`. -/
theorem card_cliqueFinset_le_div_mul_cliqueSpectralRadius [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    (#(G.cliqueFinset t) : ℝ) ≤
      ((Fintype.card V : ℝ) / (t : ℝ)) * G.cliqueSpectralRadius t := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rcases isEmpty_or_nonempty V with hV | hV
    · have h0 : G.cliqueFinset 1 = ∅ := Finset.eq_empty_of_forall_notMem fun s hs ↦ by
        have hpos : 0 < #s := by rw [(mem_cliqueFinset_iff.mp hs).card_eq]; decide
        obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
        exact IsEmpty.false v
      simp [h0]
    · have hcard1 : #(G.cliqueFinset 1) = Fintype.card V := by
        rw [← Finset.card_univ]
        refine (Finset.card_bij (fun v _ ↦ ({v} : Finset V)) ?_ ?_ ?_).symm
        · intro v _; simp
        · intro u _ v _ h; exact Finset.singleton_injective h
        · intro s hs
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (mem_cliqueFinset_iff.mp hs).card_eq
          exact ⟨v, Finset.mem_univ v, rfl⟩
      simp [G.cliqueSpectralRadius_one, hcard1]
  · simpa [G.edgeFinset_tCliqueHypergraph t, cliqueSpectralRadius_def] using
      (G.tCliqueHypergraph t).card_edgeFinset_le_div_mul_spectralRadius ht2
        (G.tCliqueHypergraph_isUniform t)

/-- Equality holds in `SimpleGraph.card_cliqueFinset_le_div_mul_cliqueSpectralRadius` when every
vertex lies in the same number of `t`-cliques (`1 ≤ t`). -/
theorem card_cliqueFinset_eq_div_mul_cliqueSpectralRadius_of_tCliqueDegree_eq [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hreg : ∀ u v : V, G.tCliqueDegree t u = G.tCliqueDegree t v) :
    (#(G.cliqueFinset t) : ℝ) =
      ((Fintype.card V : ℝ) / (t : ℝ)) * G.cliqueSpectralRadius t := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : G.cliqueFinset t = ∅ := Finset.eq_empty_of_forall_notMem fun s hs ↦ by
      obtain ⟨v, _⟩ := Finset.card_pos.mp ((mem_cliqueFinset_iff.mp hs).card_eq.symm ▸ ht)
      exact IsEmpty.false v
    simp [h0]
  · have hregH : (G.tCliqueHypergraph t).IsRegular :=
      ((G.tCliqueHypergraph t).isRegular_iff_forall_degree_eq rfl).mpr hreg
    obtain ⟨d, hd⟩ := hregH
    simpa [G.edgeFinset_tCliqueHypergraph t, cliqueSpectralRadius_def] using
      hd.card_edgeFinset_eq_div_mul_spectralRadius ht rfl (G.tCliqueHypergraph_isUniform t)

/-- Exact `t`-clique degree of every vertex in `completeEquipartiteGraph ω m` (`1 ≤ t`):
`(ω - 1).choose (t - 1) * m ^ (t - 1)`. -/
theorem tCliqueDegree_completeEquipartiteGraph {ω m t : ℕ} (ht : 1 ≤ t) (v : Fin ω × Fin m) :
    (completeEquipartiteGraph ω m).tCliqueDegree t v = (ω - 1).choose (t - 1) * m ^ (t - 1) := by
  classical
  let G := completeEquipartiteGraph ω m
  rw [G.tCliqueDegree_eq_card_filter]
  let parts : Finset (Fin ω) := Finset.univ.erase v.1
  let proj : Finset (Fin ω × Fin m) → Finset (Fin ω) := fun s ↦ (s.image Prod.fst).erase v.1
  have hmaps : ∀ s ∈ (G.cliqueFinset t).filter (v ∈ ·),
      proj s ∈ parts.powersetCard (t - 1) := fun s hs ↦ by
    obtain ⟨hscl, hv⟩ := Finset.mem_filter.mp hs
    have hs' := mem_cliqueFinset_iff.mp hscl
    have hinj : Set.InjOn Prod.fst (s : Set (Fin ω × Fin m)) := fun a ha b hb heq ↦
      by_contra fun hne ↦ hs'.isClique ha hb hne heq
    have hv1 : v.1 ∈ s.image Prod.fst := Finset.mem_image_of_mem Prod.fst hv
    refine Finset.mem_powersetCard.mpr ⟨fun a ha ↦ ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_univ a⟩
    · rw [Finset.card_erase_of_mem hv1, Finset.card_image_of_injOn hinj, hs'.card_eq]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  trans ∑ _S ∈ parts.powersetCard (t - 1), m ^ (t - 1)
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨hSsub, hSc⟩ := Finset.mem_powersetCard.mp hS
    have hv1_not : v.1 ∉ S := fun h ↦ (Finset.mem_erase.mp (hSsub h)).1 rfl
    have hbij : {s ∈ (G.cliqueFinset t).filter (v ∈ ·) | proj s = S}.card =
        (Finset.univ : Finset (S → Fin m)).card := by
      refine (Finset.card_bij
        (fun (f : S → Fin m) _ ↦ insert v (S.attach.image fun a ↦ (a.val, f a)))
        ?_ ?_ ?_).symm
      · intro f _
        have hinj : Function.Injective (fun a : S ↦ (a.val, f a)) := fun a b hab ↦
          Subtype.ext (congrArg Prod.fst hab)
        have hv_not : v ∉ S.attach.image (fun a : S ↦ (a.val, f a)) := by
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_exists]
          intro a ha hpair
          exact hv1_not (congrArg Prod.fst hpair ▸ ha)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩,
          Finset.mem_insert_self v _⟩, ?_⟩
        · intro x hx y hy hne heq
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists] at hx hy
          rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
          · exact hne rfl
          · exact hv1_not (heq ▸ hb)
          · exact hv1_not (heq.symm ▸ ha)
          · subst heq; exact hne rfl
        · rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ hinj,
            Finset.card_attach, hSc]
          omega
        · ext i
          simp only [proj, Finset.mem_erase, Finset.mem_image, Finset.mem_insert,
            Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨hi, p, rfl | ⟨a, ha, rfl⟩, rfl⟩
            · exact (hi rfl).elim
            · exact ha
          · intro hi
            exact ⟨fun h ↦ hv1_not (h ▸ hi), (i, f ⟨i, hi⟩), Or.inr ⟨i, hi, rfl⟩, rfl⟩
      · intro f _ g _ heq
        funext a
        have hmem : (a.val, f a) ∈ insert v (S.attach.image fun b ↦ (b.val, g b)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_attach S a))
        rcases Finset.mem_insert.mp hmem with hpair | hmem'
        · exact (hv1_not (congrArg Prod.fst hpair ▸ a.property)).elim
        · rcases Finset.mem_image.mp hmem' with ⟨b, _, hpair⟩
          obtain ⟨hba, hfg⟩ := (Prod.mk.injEq ..).mp hpair
          have : b = a := Subtype.ext hba; subst this; exact hfg.symm
      · intro s hs
        simp only [Finset.mem_filter, mem_cliqueFinset_iff] at hs
        obtain ⟨⟨hs', hv⟩, hproj⟩ := hs
        have hex : ∀ a : S, ∃ j : Fin m, (a.val, j) ∈ s := fun a ↦ by
          have ha : a.val ∈ proj s := hproj.symm ▸ a.property
          rcases Finset.mem_image.mp (Finset.mem_erase.mp ha).2 with ⟨p, hp, hp1⟩
          exact ⟨p.2, hp1 ▸ hp⟩
        choose f hf using hex
        have hinj : Function.Injective (fun a : S ↦ (a.val, f a)) := fun a b hab ↦
          Subtype.ext (congrArg Prod.fst hab)
        have hv_not : v ∉ S.attach.image (fun a : S ↦ (a.val, f a)) := by
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_exists]
          intro a ha hpair
          exact hv1_not (congrArg Prod.fst hpair ▸ ha)
        refine ⟨f, Finset.mem_univ _, Finset.eq_of_subset_of_card_le ?_ ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hv
          · rcases Finset.mem_image.mp hp' with ⟨a, _, rfl⟩; exact hf a
        · rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ hinj,
            Finset.card_attach, hSc, hs'.card_eq]
          omega
    simpa [Fintype.card_fun, hSc] using hbij
  · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact `t`-clique spectral radius of `completeEquipartiteGraph ω m` (`1 ≤ ω`, `1 ≤ m`, `1 ≤ t`):
`(ω - 1).choose (t - 1) * m ^ (t - 1)`. -/
theorem cliqueSpectralRadius_completeEquipartiteGraph {ω m t : ℕ} (hω : 1 ≤ ω) (hm : 1 ≤ m)
    (ht : 1 ≤ t) :
    (completeEquipartiteGraph ω m).cliqueSpectralRadius t =
      (((ω - 1).choose (t - 1) : ℝ) * (m : ℝ) ^ (t - 1)) := by
  classical
  have : Nonempty (Fin ω × Fin m) := ⟨⟨⟨0, hω⟩, ⟨0, hm⟩⟩⟩
  let d := (ω - 1).choose (t - 1) * m ^ (t - 1)
  let H := (completeEquipartiteGraph ω m).tCliqueHypergraph t
  have hreg : H.IsRegularOfDegree d := by
    rw [H.isRegularOfDegree_iff_of_vertexSet_eq_univ rfl d]
    exact fun v ↦ tCliqueDegree_completeEquipartiteGraph ht v
  rw [cliqueSpectralRadius_def,
    hreg.spectralRadius_eq ht rfl ((completeEquipartiteGraph ω m).tCliqueHypergraph_isUniform t)]
  push_cast [d]; rfl

end CountingAndEquipartite

end SimpleGraph
