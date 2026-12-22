/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ObliviousRouting.HopClustering

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic

/-!
# Hop-Shift Padded Cluster Hierarchy and Partial Tree Embeddings

This module assembles the hop-shift padded cluster hierarchy of
`PaperLib.Combinatorics.ObliviousRouting.HopClustering` into rooted dominating partial tree
embeddings (`SimpleGraph.WeightedPartialTreeEmbedding`):

1. **Hierarchical clusters, parent pointers, and tree acyclicity**: `SimpleGraph.sameCluster`,
   `SimpleGraph.clusterRep`, `SimpleGraph.jumpLevel`, `SimpleGraph.treeParent`,
   `SimpleGraph.paddedTree`, and `SimpleGraph.paddedTree_isTree`.
2. **Dominating partial tree embedding (`SimpleGraph.paddedWeightedEmbedding`)**: edge paths of
   bounded hop length `O(h * L * T)`, geometric tree weights `2 * scaleRadius K M i m`,
   walk-length bound `paddedWeightedEmbedding_walk_length_le`, domination
   `paddedWeightedEmbedding_isDominating`, and distance-stretch upper bound
   `treeDist_le_of_sameCluster` for points merged at level `i`.
-/

@[expose] public section

open Finset Function
open scoped BigOperators ENNReal

namespace SimpleGraph

/-! ### 1. Hierarchical Cluster Representatives, Parents, and Tree Structure -/

section PaddedTree

variable {V : Type*} [Fintype V]

/-- Two vertices lie in the same level-`i` cluster if their cluster centers agree at all scales
`i ≤ j < L`. -/
def sameCluster {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    (i : ℕ) (x y : V) : Prop :=
  ∀ j : ℕ, i ≤ j → j < L →
    clusterCenter w hw K M h π m t j x = clusterCenter w hw K M h π m t j y

lemma sameCluster_def {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) (x y : V) :
    sameCluster hw K M L h π m t i x y =
      (∀ j : ℕ, i ≤ j → j < L →
        clusterCenter w hw K M h π m t j x = clusterCenter w hw K M h π m t j y) := rfl

lemma sameCluster_iff {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) (x y : V) :
    sameCluster hw K M L h π m t i x y ↔
      ∀ j : ℕ, i ≤ j → j < L →
        clusterCenter w hw K M h π m t j x = clusterCenter w hw K M h π m t j y := Iff.rfl

@[simp]
lemma sameCluster_refl {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) (x : V) :
    sameCluster hw K M L h π m t i x x :=
  fun _ _ _ ↦ rfl

lemma sameCluster_symm {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {K M L h : ℕ} {π : V ≃ Fin (Fintype.card V)} {m : Fin M} {t i : ℕ} {x y : V}
    (hxy : sameCluster hw K M L h π m t i x y) :
    sameCluster hw K M L h π m t i y x :=
  fun j hij hj ↦ (hxy j hij hj).symm

lemma sameCluster_trans {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {K M L h : ℕ} {π : V ≃ Fin (Fintype.card V)} {m : Fin M} {t i : ℕ} {x y z : V}
    (hxy : sameCluster hw K M L h π m t i x y)
    (hyz : sameCluster hw K M L h π m t i y z) :
    sameCluster hw K M L h π m t i x z :=
  fun j hij hj ↦ (hxy j hij hj).trans (hyz j hij hj)

lemma sameCluster_mono {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {K M L h : ℕ} {π : V ≃ Fin (Fintype.card V)} {m : Fin M} {t : ℕ}
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) {x y : V}
    (hxy : sameCluster hw K M L h π m t i₁ x y) :
    sameCluster hw K M L h π m t i₂ x y :=
  fun j hj₂ hjL ↦ hxy j (hi.trans hj₂) hjL

variable [Nonempty V]

lemma sameCluster_top {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (M : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (x y : V) :
    sameCluster hw (scaleExp (Fintype.card V) C) M (numScales (Fintype.card V) C) h π m t
      (2 * scaleExp (Fintype.card V) C) x y := by
  intro j hij hjL
  rw [numScales_def] at hjL
  have hj_eq : j = 2 * scaleExp (Fintype.card V) C := by omega
  subst hj_eq
  rw [clusterCenter_top hw_poly hw hC hn hh M π m t x,
    clusterCenter_top hw_poly hw hC hn hh M π m t y]

lemma sameCluster_zero_iff_eq {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (hM : 1 ≤ M) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) {x y : V} :
    sameCluster hw (scaleExp (Fintype.card V) C) M (numScales (Fintype.card V) C) h π m t 0 x y ↔
      x = y := by
  constructor
  · intro hxy
    have h0L : 0 < numScales (Fintype.card V) C := by rw [numScales_def]; omega
    have h0 := hxy 0 le_rfl h0L
    rwa [clusterCenter_zero hw_poly hw hC hn hh hM π m t x,
      clusterCenter_zero hw_poly hw hC hn hh hM π m t y] at h0
  · rintro rfl
    exact sameCluster_refl hw _ _ _ _ _ _ _ _ _

/-- Canonical cluster representative among surviving vertices of the level-`i` cluster. -/
noncomputable def clusterRep {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    (i : ℕ) (x : V) : V := by
  classical
  let S := (Finset.univ : Finset V).filter fun y ↦
    y ∈ survivingSet w hw K M L h π m t ∧ sameCluster hw K M L h π m t i x y
  exact if hS : S.Nonempty then finArgmin π S hS else π.symm 0

private lemma clusterRep_eq_finArgmin {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {K M L h : ℕ} {π : V ≃ Fin (Fintype.card V)} {m : Fin M} {t i : ℕ} {x : V}
    {S : Finset V} (hS_eq : ∀ y : V, y ∈ S ↔
      y ∈ survivingSet w hw K M L h π m t ∧ sameCluster hw K M L h π m t i x y)
    (hS : S.Nonempty) :
    clusterRep hw K M L h π m t i x = finArgmin π S hS := by
  classical
  dsimp only [clusterRep]
  split_ifs with hS'
  · refine (finArgmin_eq_iff π S hS ?_).mpr (fun y hy ↦ ?_) |>.symm
    · have hm := Finset.mem_filter.mp (finArgmin_mem π _ hS')
      exact (hS_eq _).mpr hm.2
    · exact apply_finArgmin_le π _ hS' (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (hS_eq y).mp hy⟩)
  · obtain ⟨y, hy⟩ := hS
    exact absurd ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, (hS_eq y).mp hy⟩⟩ hS'

private lemma clusterRep_le_of_mem {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {K M L h : ℕ} {π : V ≃ Fin (Fintype.card V)} {m : Fin M} {t i : ℕ} {x y : V}
    (hy_surv : y ∈ survivingSet w hw K M L h π m t)
    (hy_same : sameCluster hw K M L h π m t i x y) :
    π (clusterRep hw K M L h π m t i x) ≤ π y := by
  classical
  let S := (Finset.univ : Finset V).filter fun z ↦
    z ∈ survivingSet w hw K M L h π m t ∧ sameCluster hw K M L h π m t i x z
  have hS_eq : ∀ z, z ∈ S ↔
      z ∈ survivingSet w hw K M L h π m t ∧ sameCluster hw K M L h π m t i x z := fun z ↦ by
    simp [S]
  have hyS : y ∈ S := (hS_eq y).mpr ⟨hy_surv, hy_same⟩
  have hS : S.Nonempty := ⟨y, hyS⟩
  rw [clusterRep_eq_finArgmin hw hS_eq hS]
  exact apply_finArgmin_le π S hS hyS

lemma clusterRep_spec {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {K M L h : ℕ} {π : V ≃ Fin (Fintype.card V)} {m : Fin M} {t : ℕ}
    {i : ℕ} {x : V} (hx : x ∈ survivingSet w hw K M L h π m t) :
    clusterRep hw K M L h π m t i x ∈ survivingSet w hw K M L h π m t ∧
      sameCluster hw K M L h π m t i x (clusterRep hw K M L h π m t i x) := by
  classical
  let S := (Finset.univ : Finset V).filter fun y ↦
    y ∈ survivingSet w hw K M L h π m t ∧ sameCluster hw K M L h π m t i x y
  have hS_eq : ∀ y, y ∈ S ↔
      y ∈ survivingSet w hw K M L h π m t ∧ sameCluster hw K M L h π m t i x y := fun y ↦ by
    simp [S]
  have hS : S.Nonempty := ⟨x, (hS_eq x).mpr ⟨hx, sameCluster_refl hw K M L h π m t i x⟩⟩
  rw [clusterRep_eq_finArgmin hw hS_eq hS]
  exact (hS_eq _).mp (finArgmin_mem π S hS)

lemma clusterRep_eq_of_sameCluster {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {K M L h : ℕ} {π : V ≃ Fin (Fintype.card V)} {m : Fin M} {t : ℕ}
    {i : ℕ} {x y : V} (hxy : sameCluster hw K M L h π m t i x y) :
    clusterRep hw K M L h π m t i x = clusterRep hw K M L h π m t i y := by
  classical
  dsimp only [clusterRep]
  split_ifs with hx' hy' hy'
  · apply π.injective
    refine le_antisymm ?_ ?_
    · have hm := Finset.mem_filter.mp (finArgmin_mem π _ hy')
      exact apply_finArgmin_le π _ hx' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2.1,
        sameCluster_trans hw hxy hm.2.2⟩)
    · have hm := Finset.mem_filter.mp (finArgmin_mem π _ hx')
      exact apply_finArgmin_le π _ hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2.1,
        sameCluster_trans hw (sameCluster_symm hw hxy) hm.2.2⟩)
  · obtain ⟨z, hz⟩ := hx'
    have hzm := (Finset.mem_filter.mp hz).2
    exact absurd ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzm.1,
      sameCluster_trans hw (sameCluster_symm hw hxy) hzm.2⟩⟩ hy'
  · obtain ⟨z, hz⟩ := hy'
    have hzm := (Finset.mem_filter.mp hz).2
    exact absurd ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzm.1,
      sameCluster_trans hw hxy hzm.2⟩⟩ hx'
  · rfl

lemma clusterRep_idem {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {K M L h : ℕ} {π : V ≃ Fin (Fintype.card V)} {m : Fin M} {t i : ℕ}
    {x : V} (hx : x ∈ survivingSet w hw K M L h π m t) :
    clusterRep hw K M L h π m t i (clusterRep hw K M L h π m t i x) =
      clusterRep hw K M L h π m t i x :=
  (clusterRep_eq_of_sameCluster hw (clusterRep_spec hw hx).2).symm

lemma clusterRep_zero {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (hM : 1 ≤ M) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {x : V} (hx : x ∈ survivingSet w hw (scaleExp (Fintype.card V) C) M
      (numScales (Fintype.card V) C) h π m t) :
    clusterRep hw (scaleExp (Fintype.card V) C) M (numScales (Fintype.card V) C) h π m t 0 x =
      x := by
  have hspec := clusterRep_spec hw hx (i := 0)
  exact ((sameCluster_zero_iff_eq hw_poly hw hC hn hh hM π m t).mp hspec.2).symm

lemma clusterRep_top {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (M : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (x : V) :
    clusterRep hw (scaleExp (Fintype.card V) C) M (numScales (Fintype.card V) C) h π m t
      (2 * scaleExp (Fintype.card V) C) x = π.symm 0 := by
  let K := scaleExp (Fintype.card V) C
  let L := numScales (Fintype.card V) C
  let r₀ := π.symm 0
  have hr₀_surv : r₀ ∈ survivingSet w hw K M L h π m t := root_mem_survivingSet w hw K M L h π m t
  have hr₀_same : sameCluster hw K M L h π m t (2 * K) x r₀ :=
    sameCluster_top hw_poly hw hC hn hh M π m t x r₀
  have hle := clusterRep_le_of_mem hw hr₀_surv hr₀_same
  rw [π.apply_symm_apply] at hle
  exact π.injective (by rw [π.apply_symm_apply]; exact Fin.ext (Nat.le_zero.mp (Fin.le_def.mp hle)))

@[simp, grind =]
lemma clusterRep_root {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t i : ℕ) :
    clusterRep hw K M L h π m t i (π.symm 0) =
      π.symm 0 := by
  let r₀ := π.symm 0
  have hle := clusterRep_le_of_mem hw (root_mem_survivingSet w hw K M L h π m t)
    (sameCluster_refl hw K M L h π m t i r₀)
  rw [π.apply_symm_apply] at hle
  exact π.injective (by rw [π.apply_symm_apply]; exact Fin.ext (Nat.le_zero.mp (Fin.le_def.mp hle)))

/-- Lowest scale `i < L` at which `u` stops being the representative of its level-`i` cluster. -/
noncomputable def jumpLevel {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (u : V) : ℕ := by
  classical
  let A := (Finset.range L).filter fun i ↦ clusterRep hw K M L h π m t i u ≠ u
  exact if hA : A.Nonempty then A.min' hA else L

private lemma jumpLevel_lt_and_ne {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    {K M L h : ℕ} {π : V ≃ Fin (Fintype.card V)} {m : Fin M} {t : ℕ} {u : V}
    (hlt : jumpLevel hw K M L h π m t u < L) :
    clusterRep hw K M L h π m t (jumpLevel hw K M L h π m t u) u ≠ u := by
  classical
  dsimp only [jumpLevel] at hlt ⊢
  split_ifs at hlt ⊢ with hA
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ hA)).2
  · exact absurd hlt (lt_irrefl L)

@[simp, grind =]
lemma jumpLevel_root {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    jumpLevel hw K M L h π m t (π.symm 0) = L := by
  classical
  dsimp only [jumpLevel]
  split_ifs with hA
  · obtain ⟨i, hi⟩ := hA
    exact absurd (clusterRep_root hw K M L h π m t i) (Finset.mem_filter.mp hi).2
  · rfl

lemma jumpLevel_lt_L {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (M : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {u : V} (hne : u ≠ π.symm 0) :
    let n := Fintype.card V
    let K := scaleExp n C
    let L := numScales n C
    jumpLevel hw K M L h π m t u < L := by
  classical
  intro n K L
  have h2KL : 2 * K < L := by simp only [L, K, n, numScales_def]; omega
  dsimp only [jumpLevel]
  split_ifs with hA
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hA)).1
  · exfalso
    apply hA
    refine ⟨2 * K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2KL, ?_⟩⟩
    rw [clusterRep_top hw_poly hw hC hn hh M π m t u]
    exact hne.symm

lemma jumpLevel_le_L {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (u : V) :
    jumpLevel hw K M L h π m t u ≤ L := by
  classical
  dsimp only [jumpLevel]
  split_ifs with hA
  · exact (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hA)).1).le
  · exact le_rfl

lemma clusterRep_lt_jumpLevel {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {u : V} {j : ℕ} (hj : j < jumpLevel hw K M L h π m t u) (hjL : j < L) :
    clusterRep hw K M L h π m t j u = u := by
  classical
  by_contra hne
  have hle : jumpLevel hw K M L h π m t u ≤ j := by
    dsimp only [jumpLevel]
    split_ifs with hA
    · exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjL, hne⟩)
    · exfalso; exact hA ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjL, hne⟩⟩
  omega

/-- Canonical parent vertex in the padded cluster hierarchy. -/
noncomputable def treeParent {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (u : V) : V :=
  clusterRep hw K M L h π m t (jumpLevel hw K M L h π m t u) u

lemma treeParent_def {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) (u : V) :
    treeParent hw K M L h π m t u =
      clusterRep hw K M L h π m t (jumpLevel hw K M L h π m t u) u := rfl

lemma treeParent_mem_survivingSet {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {u : V} (hu : u ∈ survivingSet w hw K M L h π m t) :
    treeParent hw K M L h π m t u ∈ survivingSet w hw K M L h π m t :=
  (clusterRep_spec hw hu).1

@[simp, grind =]
lemma treeParent_root {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    treeParent hw K M L h π m t (π.symm 0) =
      π.symm 0 :=
  clusterRep_root hw K M L h π m t _

lemma treeParent_ne_of_ne_root {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (M : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {u : V} (hne : u ≠ π.symm 0) :
    treeParent hw (scaleExp (Fintype.card V) C) M (numScales (Fintype.card V) C) h π m t u ≠ u :=
  jumpLevel_lt_and_ne hw (jumpLevel_lt_L hw_poly hw hC hn hh M π m t hne)

lemma jumpLevel_lt_jumpLevel_treeParent {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (M : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {u : V} (hu : u ∈ survivingSet w hw (scaleExp (Fintype.card V) C) M
      (numScales (Fintype.card V) C) h π m t)
    (hne : u ≠ π.symm 0) :
    let K := scaleExp (Fintype.card V) C
    let L := numScales (Fintype.card V) C
    jumpLevel hw K M L h π m t u <
      jumpLevel hw K M L h π m t (treeParent hw K M L h π m t u) := by
  intro K L
  set i₀ := jumpLevel hw K M L h π m t u
  set v := treeParent hw K M L h π m t u
  have hi₀_lt : i₀ < L := jumpLevel_lt_L hw_poly hw hC hn hh M π m t hne
  have hsame : sameCluster hw K M L h π m t i₀ u v := (clusterRep_spec hw hu).2
  by_contra hnot
  have hj_le : jumpLevel hw K M L h π m t v ≤ i₀ := by omega
  have hrep_j : clusterRep hw K M L h π m t (jumpLevel hw K M L h π m t v) v ≠ v :=
    jumpLevel_lt_and_ne hw (lt_of_le_of_lt hj_le hi₀_lt)
  have hv_surv : v ∈ survivingSet w hw K M L h π m t :=
    treeParent_mem_survivingSet hw K M L h π m t hu
  by_cases hj_eq : jumpLevel hw K M L h π m t v = i₀
  · rw [hj_eq] at hrep_j
    exact hrep_j (clusterRep_idem hw hu)
  · have hsame_j := (clusterRep_spec hw hv_surv (i := jumpLevel hw K M L h π m t v)).2
    set p := clusterRep hw K M L h π m t (jumpLevel hw K M L h π m t v) v
    have hp_surv : p ∈ survivingSet w hw K M L h π m t := (clusterRep_spec hw hv_surv).1
    have hp_same_i₀ : sameCluster hw K M L h π m t i₀ u p :=
      sameCluster_trans hw hsame (sameCluster_mono hw hj_le hsame_j)
    have hle_πp : π v ≤ π p := clusterRep_le_of_mem hw hp_surv hp_same_i₀
    have hlt_πp : π v < π p :=
      lt_of_le_of_ne hle_πp (fun heq ↦ hrep_j.symm (π.injective heq))
    have hle_πv : π p ≤ π v :=
      clusterRep_le_of_mem hw hv_surv (sameCluster_refl hw K M L h π m t _ v)
    omega

/-- Edge relation of the padded hierarchical tree on `survivingSet`. -/
def paddedTree {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    SimpleGraph (survivingSet w hw K M L h π m t) :=
  SimpleGraph.fromRel fun a b : survivingSet w hw K M L h π m t ↦
    a.val ≠ b.val ∧
      (treeParent hw K M L h π m t a.val = b.val ∨ treeParent hw K M L h π m t b.val = a.val)

lemma paddedTree_adj_iff {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {a b : survivingSet w hw K M L h π m t} :
    (paddedTree hw K M L h π m t).Adj a b ↔
      a.val ≠ b.val ∧
        (treeParent hw K M L h π m t a.val = b.val ∨
            treeParent hw K M L h π m t b.val = a.val) := by
  simp only [paddedTree, SimpleGraph.fromRel_adj, ne_eq, Subtype.ext_iff]
  constructor
  · rintro ⟨_, ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h2⟩
    · exact ⟨fun heq ↦ h1 heq.symm, Or.inr h2⟩
    · exact ⟨fun heq ↦ h1 heq.symm, Or.inl h2⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl ⟨hne, h⟩⟩

lemma jumpLevel_strictMono_of_adj {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (M : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    let K := scaleExp (Fintype.card V) C
    let L := numScales (Fintype.card V) C
    ∀ {a b : survivingSet w hw K M L h π m t},
      (paddedTree hw K M L h π m t).Adj a b →
        (treeParent hw K M L h π m t a.val = b.val ∧
          jumpLevel hw K M L h π m t a.val < jumpLevel hw K M L h π m t b.val) ∨
        (treeParent hw K M L h π m t b.val = a.val ∧
          jumpLevel hw K M L h π m t b.val < jumpLevel hw K M L h π m t a.val) := by
  intro K L a b hadj
  rcases (paddedTree_adj_iff hw K M L h π m t).mp hadj with ⟨hne, hab | hba⟩
  · by_cases har : a.val = π.symm 0
    · have ha_top : treeParent hw K M L h π m t a.val = a.val := by
        rw [har, treeParent_root]
      exact absurd (ha_top.symm.trans hab) hne
    · refine Or.inl ⟨hab, ?_⟩
      have hinc := jumpLevel_lt_jumpLevel_treeParent hw_poly hw hC hn hh M π m t a.property har
      simpa [K, L, hab] using hinc
  · by_cases hbr : b.val = π.symm 0
    · have hb_top : treeParent hw K M L h π m t b.val = b.val := by
        rw [hbr, treeParent_root]
      exact absurd (hb_top.symm.trans hba) hne.symm
    · refine Or.inr ⟨hba, ?_⟩
      have hinc := jumpLevel_lt_jumpLevel_treeParent hw_poly hw hC hn hh M π m t b.property hbr
      simpa [K, L, hba] using hinc

private lemma treeParent_chain_reaches_root {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (M : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    let K := scaleExp (Fintype.card V) C
    let L := numScales (Fintype.card V) C
    ∀ a : survivingSet w hw K M L h π m t,
      (paddedTree hw K M L h π m t).Reachable a
        ⟨π.symm 0, root_mem_survivingSet w hw K M L h π m t⟩ := by
  intro K L a
  have hwf : ∀ d : ℕ, ∀ x : survivingSet w hw K M L h π m t,
      L - jumpLevel hw K M L h π m t x.val ≤ d →
        (paddedTree hw K M L h π m t).Reachable x
          ⟨π.symm 0, root_mem_survivingSet w hw K M L h π m t⟩ := by
    intro d
    induction d with
    | zero =>
      intro x hx
      by_cases hxr : x.val = π.symm 0
      · have hsub : x = ⟨π.symm 0,
            root_mem_survivingSet w hw K M L h π m t⟩ := Subtype.ext hxr
        rw [hsub]
      · have hlt : jumpLevel hw K M L h π m t x.val < L :=
          jumpLevel_lt_L hw_poly hw hC hn hh M π m t hxr
        omega
    | succ d ih =>
      intro x hx
      by_cases hxr : x.val = π.symm 0
      · have hsub : x = ⟨π.symm 0,
            root_mem_survivingSet w hw K M L h π m t⟩ := Subtype.ext hxr
        rw [hsub]
      · let y : survivingSet w hw K M L h π m t :=
          ⟨treeParent hw K M L h π m t x.val, treeParent_mem_survivingSet hw K M L h π m t
              x.property⟩
        have hadj : (paddedTree hw K M L h π m t).Adj x y :=
          (paddedTree_adj_iff hw K M L h π m t).mpr
            ⟨(treeParent_ne_of_ne_root hw_poly hw hC hn hh M π m t hxr).symm, Or.inl rfl⟩
        have hinc : jumpLevel hw K M L h π m t x.val < jumpLevel hw K M L h π m t y.val :=
          jumpLevel_lt_jumpLevel_treeParent hw_poly hw hC hn hh M π m t x.property hxr
        have hlt_L : jumpLevel hw K M L h π m t x.val < L :=
          jumpLevel_lt_L hw_poly hw hC hn hh M π m t hxr
        have hreach_y := ih y (by omega)
        exact (Adj.reachable hadj).trans hreach_y
  exact hwf L a (Nat.sub_le _ _)

/-- `paddedTree` is a tree on `survivingSet`. -/
theorem paddedTree_isTree {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (M : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    let K := scaleExp (Fintype.card V) C
    let L := numScales (Fintype.card V) C
    (paddedTree hw K M L h π m t).IsTree := by
  intro K L
  let T := paddedTree hw K M L h π m t
  let r₀ : survivingSet w hw K M L h π m t :=
    ⟨π.symm 0, root_mem_survivingSet w hw K M L h π m t⟩
  have hne : Nonempty (survivingSet w hw K M L h π m t) := ⟨r₀⟩
  have hconn : T.Connected := ⟨fun u v ↦
    (treeParent_chain_reaches_root hw_poly hw hC hn hh M π m t u).trans
      (treeParent_chain_reaches_root hw_poly hw hC hn hh M π m t v).symm⟩
  refine ⟨hconn, ?_⟩
  intro u c hc
  classical
  have hne_c : c.support.toFinset.Nonempty :=
    ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨z, hz_mem, hz_min⟩ := Finset.exists_min_image c.support.toFinset
    (fun x : survivingSet w hw K M L h π m t ↦ jumpLevel hw K M L h π m t x.val) hne_c
  have hz_supp : z ∈ c.support := List.mem_toFinset.mp hz_mem
  let c' := c.rotate z hz_supp
  have hc' : c'.IsCycle := hc.rotate hz_supp
  have hc'_nil : ¬ c'.Nil := hc'.not_nil
  have hadj₁ : T.Adj z c'.snd := c'.adj_snd hc'_nil
  have hadj₂ : T.Adj c'.penultimate z := c'.adj_penultimate hc'_nil
  have hsnd_supp : c'.snd ∈ c'.support := c'.getVert_mem_support 1
  have hpen_supp : c'.penultimate ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
  have hsnd_c : c'.snd ∈ c.support := (c.mem_support_rotate_iff z hz_supp).mp hsnd_supp
  have hpen_c : c'.penultimate ∈ c.support := (c.mem_support_rotate_iff z hz_supp).mp hpen_supp
  have hle_snd : jumpLevel hw K M L h π m t z.val ≤ jumpLevel hw K M L h π m t c'.snd.val :=
    hz_min c'.snd (List.mem_toFinset.mpr hsnd_c)
  have hle_pen : jumpLevel hw K M L h π m t z.val ≤ jumpLevel hw K M L h π m t c'.penultimate.val :=
    hz_min c'.penultimate (List.mem_toFinset.mpr hpen_c)
  have h1 := jumpLevel_strictMono_of_adj hw_poly hw hC hn hh M π m t hadj₁
  have h2 := jumpLevel_strictMono_of_adj hw_poly hw hC hn hh M π m t hadj₂.symm
  dsimp only [K, L] at hle_snd hle_pen
  rcases h1 with ⟨hp₁, hlt_snd⟩ | ⟨_, hlt₁⟩
  · rcases h2 with ⟨hp₂, _⟩ | ⟨_, hlt₂⟩
    · exact hc'.snd_ne_penultimate (Subtype.ext (hp₁.symm.trans hp₂))
    · omega
  · omega

end PaddedTree

/-! ### 2. Dominating Weighted Partial Tree Embeddings on `survivingSet` -/

section PaddedEmbedding

variable {V : Type*} [Fintype V] [Nonempty V]

private lemma completeHopDist_clusterRep_le {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (hh : 1 ≤ h) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {i : ℕ} (hi : i < L) {x : V} (hx : x ∈ survivingSet w hw K M L h π m t) :
    completeHopDist w (2 * smallHops h t) x (clusterRep hw K M L h π m t i x) ≤
      2 * scaleRadius K M i m := by
  have hspec := clusterRep_spec hw hx (i := i)
  set y := clusterRep hw K M L h π m t i x
  set c := clusterCenter w hw K M h π m t i x
  have hcx : clusterCenter w hw K M h π m t i y = c := (hspec.2 i le_rfl hi).symm
  have hact_x : completeHopDist w (smallHops h t) c x ≤ scaleRadius K M i m := hx ⟨i, hi⟩
  have hact_y : completeHopDist w (smallHops h t) c y ≤ scaleRadius K M i m := by
    have hmem : y ∈ survivingSet w hw K M L h π m t := hspec.1
    simpa [isClusterActive_iff, hcx] using hmem ⟨i, hi⟩
  have hs1 := one_le_smallHops hh t
  have htri : completeHopDist w (smallHops h t + smallHops h t) x y ≤
      completeHopDist w (smallHops h t) x c + completeHopDist w (smallHops h t) c y :=
    completeHopDist_triangle hw hs1 hs1 x c y
  rw [two_mul]
  rw [completeHopDist_symm w (smallHops h t) x c] at htri
  linarith

/-- Edge routing walk in `completeGraph V` assigned to an edge of `paddedTree`. -/
noncomputable def paddedEdgeWalk {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (hh : 1 ≤ h)
    (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {a b : survivingSet w hw K M L h π m t}
    (_hadj : (paddedTree hw K M L h π m t).Adj a b) : (completeGraph V).Walk a.val b.val := by
  classical
  have hpos : 1 ≤ 2 * smallHops h t := by
    have := one_le_smallHops hh t
    omega
  exact if _ : jumpLevel hw K M L h π m t a.val < jumpLevel hw K M L h π m t b.val then
    Classical.choose (exists_isPath_completeHopDist hw hpos a.val b.val)
  else
    (Classical.choose (exists_isPath_completeHopDist hw hpos b.val a.val)).reverse

lemma paddedEdgeWalk_def {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (hh : 1 ≤ h)
    (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    {a b : survivingSet w hw K M L h π m t}
    (hadj : (paddedTree hw K M L h π m t).Adj a b) :
    paddedEdgeWalk hw K M L h hh π m t hadj = by
      classical
      have hpos : 1 ≤ 2 * smallHops h t := by
        have := one_le_smallHops hh t
        omega
      exact if _ : jumpLevel hw K M L h π m t a.val < jumpLevel hw K M L h π m t b.val then
        Classical.choose (exists_isPath_completeHopDist hw hpos a.val b.val)
      else
        (Classical.choose (exists_isPath_completeHopDist hw hpos b.val a.val)).reverse := rfl

lemma paddedEdgeWalk_reverse {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    let K := scaleExp (Fintype.card V) C
    let L := numScales (Fintype.card V) C
    ∀ {a b : survivingSet w hw K M L h π m t}
      (hadj : (paddedTree hw K M L h π m t).Adj a b),
      (paddedEdgeWalk hw K M L h hh π m t hadj).reverse =
        paddedEdgeWalk hw K M L h hh π m t hadj.symm := by
  classical
  intro K L a b hadj
  have h1 := jumpLevel_strictMono_of_adj hw_poly hw hC hn hh M π m t hadj
  rw [paddedEdgeWalk_def, paddedEdgeWalk_def]
  rcases h1 with ⟨_, hlt⟩ | ⟨_, hlt⟩
  · change jumpLevel hw K M L h π m t a.val < jumpLevel hw K M L h π m t b.val at hlt
    have hnot : ¬ jumpLevel hw K M L h π m t b.val < jumpLevel hw K M L h π m t a.val := by omega
    simp only [hlt, hnot, ↓reduceDIte]
  · change jumpLevel hw K M L h π m t b.val < jumpLevel hw K M L h π m t a.val at hlt
    have hnot : ¬ jumpLevel hw K M L h π m t a.val < jumpLevel hw K M L h π m t b.val := by omega
    simp only [hlt, hnot, ↓reduceDIte, Walk.reverse_reverse]

/-- Edge weight on `paddedTree`, given by twice the scale radius at the lower endpoint level. -/
noncomputable def paddedEdgeWeight {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    (e : Sym2 (survivingSet w hw K M L h π m t)) : ℝ :=
  Sym2.lift ⟨fun a b ↦
    2 * scaleRadius K M (min (jumpLevel hw K M L h π m t a.val)
      (jumpLevel hw K M L h π m t b.val)) m,
    fun a b ↦ by dsimp only; rw [min_comm]⟩ e

@[simp, grind =]
lemma paddedEdgeWeight_mk {w : Sym2 V → ℝ}
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (K M L h : ℕ) (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ)
    (a b : survivingSet w hw K M L h π m t) :
    paddedEdgeWeight hw K M L h π m t s(a, b) =
      2 * scaleRadius K M (min (jumpLevel hw K M L h π m t a.val)
        (jumpLevel hw K M L h π m t b.val)) m := rfl

/-- Rooted dominating weighted partial tree embedding built from surviving vertices. -/
noncomputable def paddedWeightedEmbedding {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    (completeGraph V).WeightedPartialTreeEmbedding where
  vertices :=
    survivingSet w hw (scaleExp (Fintype.card V) C) M (numScales (Fintype.card V) C) h π m t
  tree := paddedTree hw (scaleExp (Fintype.card V) C) M (numScales (Fintype.card V) C) h π m t
  isTree := paddedTree_isTree hw_poly hw hC hn hh M π m t
  edgePath := fun hadj ↦ paddedEdgeWalk hw _ M _ h hh π m t hadj
  edgePath_reverse := fun hadj ↦ paddedEdgeWalk_reverse hw_poly hw hC hn hh π m t hadj
  treeWeight := paddedEdgeWeight hw _ M _ h π m t
  treeWeight_nonneg := fun a b _ ↦ by
    rw [paddedEdgeWeight_mk]
    exact mul_nonneg zero_le_two (scaleRadius_nonneg _ _ _ _)

@[simp, grind =]
lemma paddedWeightedEmbedding_vertices {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    (paddedWeightedEmbedding hw_poly hw hC hn hh π m t).vertices =
      survivingSet w hw (scaleExp (Fintype.card V) C) M (numScales (Fintype.card V) C) h π m t :=
  rfl

@[simp, grind =]
lemma paddedWeightedEmbedding_tree {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    (paddedWeightedEmbedding hw_poly hw hC hn hh π m t).tree =
      paddedTree hw (scaleExp (Fintype.card V) C) M (numScales (Fintype.card V) C) h π m t :=
  rfl

@[simp, grind =]
lemma paddedWeightedEmbedding_treeWeight {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    (paddedWeightedEmbedding hw_poly hw hC hn hh π m t).treeWeight =
      paddedEdgeWeight hw (scaleExp (Fintype.card V) C) M
        (numScales (Fintype.card V) C) h π m t :=
  rfl

private lemma paddedEdgeWalk_weight_le {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t T : ℕ) (ht : t < T) :
    let K := scaleExp (Fintype.card V) C
    let L := numScales (Fintype.card V) C
    ∀ {a b : survivingSet w hw K M L h π m t}
      (hadj : (paddedTree hw K M L h π m t).Adj a b),
      ((paddedEdgeWalk hw K M L h hh π m t hadj).weight (fun x y ↦ w s(x, y)) ≤
        paddedEdgeWeight hw K M L h π m t s(a, b)) ∧
      (paddedEdgeWalk hw K M L h hh π m t hadj).length ≤ 2 * (T + 1) * h := by
  classical
  intro K L a b hadj
  have hT_gt : t + 1 ≤ T := ht
  have h2small : 2 * smallHops h t ≤ 2 * (T + 1) * h := by
    rw [smallHops_def]; nlinarith
  have hpos : 1 ≤ 2 * smallHops h t := by
    have := one_le_smallHops hh t
    omega
  have hspec_a := fun {x y : V} ↦
    Classical.choose_spec (exists_isPath_completeHopDist hw hpos x y)
  have hrw : ∀ {x y : V} (hx : x ∈ survivingSet w hw K M L h π m t)
      (hp : treeParent hw K M L h π m t x = y) (hne : x ≠ π.symm 0),
      completeHopDist w (2 * smallHops h t) x y ≤
        2 * scaleRadius K M (jumpLevel hw K M L h π m t x) m := fun {x y} hx hp hne ↦ by
    have hlt : jumpLevel hw K M L h π m t x < L := jumpLevel_lt_L hw_poly hw hC hn hh M π m t hne
    rw [← hp, treeParent_def]
    exact completeHopDist_clusterRep_le hw K M L h hh π m t hlt hx
  have hmono := jumpLevel_strictMono_of_adj hw_poly hw hC hn hh M π m t hadj
  rw [paddedEdgeWalk_def]
  rcases hmono with ⟨hp, hlt⟩ | ⟨hp, hlt⟩
  · change treeParent hw K M L h π m t a.val = b.val at hp
    change jumpLevel hw K M L h π m t a.val < jumpLevel hw K M L h π m t b.val at hlt
    have hne : a.val ≠ π.symm 0 := by
      intro har
      have hmin : jumpLevel hw K M L h π m t a.val = L := by rw [har, jumpLevel_root]
      have hle_b : jumpLevel hw K M L h π m t b.val ≤ L := jumpLevel_le_L hw K M L h π m t b.val
      omega
    have hsp := hspec_a (x := a.val) (y := b.val)
    rw [paddedEdgeWeight_mk, min_eq_left hlt.le]
    simp only [hlt, ↓reduceDIte]
    exact ⟨hsp.2.2.le.trans (hrw a.property hp hne), hsp.2.1.trans h2small⟩
  · change treeParent hw K M L h π m t b.val = a.val at hp
    change jumpLevel hw K M L h π m t b.val < jumpLevel hw K M L h π m t a.val at hlt
    have hne : b.val ≠ π.symm 0 := by
      intro hbr
      have hmin : jumpLevel hw K M L h π m t b.val = L := by rw [hbr, jumpLevel_root]
      have hle_a : jumpLevel hw K M L h π m t a.val ≤ L := jumpLevel_le_L hw K M L h π m t a.val
      omega
    have hsp := hspec_a (x := b.val) (y := a.val)
    have hnot : ¬ jumpLevel hw K M L h π m t a.val < jumpLevel hw K M L h π m t b.val := by omega
    rw [paddedEdgeWeight_mk, min_eq_right hlt.le]
    simp only [hnot, ↓reduceDIte, Walk.length_reverse]
    rw [Walk.weight_reverse (fun x y ↦ by rw [Sym2.eq_swap])]
    exact ⟨hsp.2.2.le.trans (hrw b.property hp hne), hsp.2.1.trans h2small⟩

/-- `paddedWeightedEmbedding` dominates edge weights `w` on `completeGraph V`. -/
theorem paddedWeightedEmbedding_isDominating {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t T : ℕ) (ht : t < T) :
    (paddedWeightedEmbedding hw_poly hw hC hn hh π m t).IsDominating
      (fun x y ↦ w s(x, y)) := fun _ _ hadj ↦ by
  simpa [paddedWeightedEmbedding] using
    (paddedEdgeWalk_weight_le hw_poly hw hC hn hh π m t T ht hadj).1

/-- Every canonical walk in `paddedWeightedEmbedding` has hop length at most `4 * L * (T + 1) * h`.
-/
theorem paddedWeightedEmbedding_walk_length_le {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t T : ℕ) (ht : t < T) :
    let E := paddedWeightedEmbedding hw_poly hw hC hn hh π m t
    let L := numScales (Fintype.card V) C
    ∀ u v : E.vertices, (E.walk u v).length ≤ 4 * L * (T + 1) * h := by
  classical
  intro E L u v
  let K := scaleExp (Fintype.card V) C
  let r₀ : E.vertices :=
    ⟨π.symm 0, root_mem_survivingSet w hw K M L h π m t⟩
  have hdepth_le : ∀ x : E.vertices, E.tree.dist x r₀ ≤ L := by
    intro x
    have hwf : ∀ d : ℕ, ∀ y : E.vertices,
        L - jumpLevel hw K M L h π m t y.val ≤ d → E.tree.dist y r₀ ≤ d := by
      intro d
      induction d with
      | zero =>
        intro y hy
        by_cases hyr : y.val = π.symm 0
        · have hsub : y = r₀ := Subtype.ext hyr
          rw [hsub, dist_self]
        · have hlt : jumpLevel hw K M L h π m t y.val < L :=
            jumpLevel_lt_L hw_poly hw hC hn hh M π m t hyr
          omega
      | succ d ih =>
        intro y hy
        by_cases hyr : y.val = π.symm 0
        · have hsub : y = r₀ := Subtype.ext hyr
          rw [hsub, dist_self]; exact Nat.zero_le _
        · let p : E.vertices :=
            ⟨treeParent hw K M L h π m t y.val, treeParent_mem_survivingSet hw K M L h π m t
                y.property⟩
          have hadj : E.tree.Adj y p :=
            (paddedTree_adj_iff hw K M L h π m t).mpr
              ⟨(treeParent_ne_of_ne_root hw_poly hw hC hn hh M π m t hyr).symm, Or.inl rfl⟩
          have hinc : jumpLevel hw K M L h π m t y.val < jumpLevel hw K M L h π m t p.val :=
            jumpLevel_lt_jumpLevel_treeParent hw_poly hw hC hn hh M π m t y.property hyr
          have hlt_L : jumpLevel hw K M L h π m t y.val < L :=
            jumpLevel_lt_L hw_poly hw hC hn hh M π m t hyr
          have hdp : E.tree.dist p r₀ ≤ d := ih p (by omega)
          have hreach : E.tree.Reachable p r₀ := by
            simpa [E, paddedWeightedEmbedding, r₀, K, L] using
              treeParent_chain_reaches_root hw_poly hw hC hn hh M π m t p
          obtain ⟨qp, hqp⟩ := hreach.exists_walk_length_eq_dist
          have hle : E.tree.dist y r₀ ≤ (Walk.cons hadj qp).length := SimpleGraph.dist_le _
          rw [Walk.length_cons, hqp] at hle
          omega
    exact hwf L x (Nat.sub_le _ _)
  have hpath_le : (E.isTree.uniquePath u v).length ≤ 2 * L := by
    rw [E.isTree.uniquePath_length_eq_dist]
    have hreach_u : E.tree.Reachable u r₀ := by
      simpa [E, paddedWeightedEmbedding, r₀, K, L] using
        treeParent_chain_reaches_root hw_poly hw hC hn hh M π m t u
    have hreach_v : E.tree.Reachable v r₀ := by
      simpa [E, paddedWeightedEmbedding, r₀, K, L] using
        treeParent_chain_reaches_root hw_poly hw hC hn hh M π m t v
    obtain ⟨qu, hqu⟩ := hreach_u.exists_walk_length_eq_dist
    obtain ⟨qv, hqv⟩ := hreach_v.exists_walk_length_eq_dist
    have hle := SimpleGraph.dist_le (qu.append qv.reverse)
    rw [Walk.length_append, Walk.length_reverse, hqu, hqv] at hle
    exact hle.trans ((Nat.add_le_add (hdepth_le u) (hdepth_le v)).trans_eq (two_mul L).symm)
  have hglue_le : ∀ {x y : E.vertices} (q : E.tree.Walk x y),
      (E.glueWalk q).length ≤ q.length * (2 * (T + 1) * h) := by
    intro x y q
    induction q with
    | nil => simp
    | cons hadj q' ih =>
      rw [PartialTreeEmbedding.glueWalk_cons, Walk.length_append, Walk.length_cons]
      have hedge : (E.edgePath hadj).length ≤ 2 * (T + 1) * h := by
        simpa [E, paddedWeightedEmbedding] using
          (paddedEdgeWalk_weight_le hw_poly hw hC hn hh π m t T ht hadj).2
      have hsum := Nat.add_le_add hedge ih
      rw [Nat.succ_mul, add_comm (q'.length * (2 * (T + 1) * h))]
      exact hsum
  rw [PartialTreeEmbedding.walk_def]
  exact (hglue_le (E.isTree.uniquePath u v)).trans (by
    calc
      (E.isTree.uniquePath u v).length * (2 * (T + 1) * h)
          ≤ (2 * L) * (2 * (T + 1) * h) := Nat.mul_le_mul_right _ hpath_le
      _ = 4 * L * (T + 1) * h := by ring)

private lemma sum_two_pow_sub_le (K M i : ℕ) (m : Fin M) :
    ∑ j ∈ Finset.range (i + 1), scaleRadius K M j m ≤ 2 * scaleRadius K M i m := by
  have hr : ∀ j : ℕ, scaleRadius K M j m =
      (1 + (m.val : ℝ) / M) * (2 : ℝ) ^ (- (K : ℤ)) * (2 : ℝ) ^ j := fun j ↦ by
    rw [scaleRadius_def, sub_eq_neg_add, zpow_add₀ (by norm_num), zpow_natCast]
    ring
  simp_rw [hr, ← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range (i + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (i + 1) - 1 := by
    have := geom_sum_mul (2 : ℝ) (i + 1)
    linarith
  have hpos : 0 ≤ (1 + (m.val : ℝ) / M) * (2 : ℝ) ^ (- (K : ℤ)) := by positivity
  rw [hgeom, pow_succ']
  nlinarith

/-- If two surviving vertices lie in the same level-`i` cluster (`i ≤ 2 * K`), their weighted tree
distance in `paddedWeightedEmbedding` is at most `8 * scaleRadius K M i m`. -/
theorem treeDist_le_of_sameCluster {C : ℝ} {w : Sym2 V → ℝ}
    (hw_poly : (completeGraph V).HasPolyBoundedWeights C w)
    (hw : ∀ ⦃x y : V⦄, (completeGraph V).Adj x y → 0 ≤ w s(x, y))
    (hC : 0 ≤ C) (hn : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    {M : ℕ} (π : V ≃ Fin (Fintype.card V)) (m : Fin M) (t : ℕ) :
    let K := scaleExp (Fintype.card V) C
    let L := numScales (Fintype.card V) C
    let E := paddedWeightedEmbedding hw_poly hw hC hn hh π m t
    ∀ (x y : E.vertices) (i : ℕ),
      i ≤ 2 * K → sameCluster hw K M L h π m t i x.val y.val →
        E.treeDist x y ≤ 8 * scaleRadius K M i m := by
  classical
  intro K L E x y i hi hsame
  have hup : ∀ z : E.vertices,
      ∃ (w₀ : E.vertices) (p : E.tree.Walk z w₀),
        sameCluster hw K M L h π m t i z.val w₀.val ∧
        i < jumpLevel hw K M L h π m t w₀.val ∧
        (p.weight fun a b ↦ E.treeWeight s(a, b)) ≤
          2 * ∑ j ∈ Finset.range (i + 1), scaleRadius K M j m := by
    intro z
    have hwf : ∀ d : ℕ, ∀ u : E.vertices,
        (i + 1) - jumpLevel hw K M L h π m t u.val ≤ d →
          ∃ (w₀ : E.vertices) (p : E.tree.Walk u w₀),
            sameCluster hw K M L h π m t i u.val w₀.val ∧
            i < jumpLevel hw K M L h π m t w₀.val ∧
            (p.weight fun a b ↦ E.treeWeight s(a, b)) ≤
              2 * ∑ j ∈ Finset.Ico (jumpLevel hw K M L h π m t u.val) (i + 1),
                scaleRadius K M j m := by
      intro d
      induction d with
      | zero =>
        intro u hu
        have hlt : i < jumpLevel hw K M L h π m t u.val := by omega
        refine ⟨u, Walk.nil, sameCluster_refl hw K M L h π m t i u.val, hlt, ?_⟩
        rw [Walk.weight_nil]
        exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ scaleRadius_nonneg _ _ _ _)
      | succ d ih =>
        intro u hu
        by_cases hiu : i < jumpLevel hw K M L h π m t u.val
        · refine ⟨u, Walk.nil, sameCluster_refl hw K M L h π m t i u.val, hiu, ?_⟩
          rw [Walk.weight_nil]
          exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ scaleRadius_nonneg _ _ _ _)
        · have hj_le : jumpLevel hw K M L h π m t u.val ≤ i := by omega
          have hur : u.val ≠ π.symm 0 := by
            intro hru
            have hroot_L : jumpLevel hw K M L h π m t u.val = L := by rw [hru, jumpLevel_root]
            have hL_eq : L = 2 * K + 1 := numScales_def _ _
            omega
          let v : E.vertices :=
            ⟨treeParent hw K M L h π m t u.val, treeParent_mem_survivingSet hw K M L h π m t
                u.property⟩
          have hadj : E.tree.Adj u v :=
            (paddedTree_adj_iff hw K M L h π m t).mpr
              ⟨(treeParent_ne_of_ne_root hw_poly hw hC hn hh M π m t hur).symm, Or.inl rfl⟩
          have hinc : jumpLevel hw K M L h π m t u.val < jumpLevel hw K M L h π m t v.val :=
            jumpLevel_lt_jumpLevel_treeParent hw_poly hw hC hn hh M π m t u.property hur
          have hsame_uv : sameCluster hw K M L h π m t i u.val v.val :=
            sameCluster_mono hw hj_le (clusterRep_spec hw u.property).2
          obtain ⟨w₀, q, hsame_vw, hw₀_gt, hq_w⟩ := ih v (by omega)
          refine ⟨w₀, Walk.cons hadj q, sameCluster_trans hw hsame_uv hsame_vw, hw₀_gt, ?_⟩
          rw [Walk.weight_cons]
          have he_eq : E.treeWeight s(u, v) =
              2 * scaleRadius K M (jumpLevel hw K M L h π m t u.val) m := by
            change 2 * scaleRadius K M (min (jumpLevel hw K M L h π m t u.val)
              (jumpLevel hw K M L h π m t v.val)) m = _
            rw [min_eq_left hinc.le]
          have hsum_split :
              scaleRadius K M (jumpLevel hw K M L h π m t u.val) m +
                ∑ j ∈ Finset.Ico (jumpLevel hw K M L h π m t v.val) (i + 1),
                  scaleRadius K M j m ≤
              ∑ j ∈ Finset.Ico (jumpLevel hw K M L h π m t u.val) (i + 1),
                scaleRadius K M j m := by
            by_cases hvi : jumpLevel hw K M L h π m t v.val ≤ i + 1
            · have hsub : insert (jumpLevel hw K M L h π m t u.val)
                  (Finset.Ico (jumpLevel hw K M L h π m t v.val) (i + 1)) ⊆
                  Finset.Ico (jumpLevel hw K M L h π m t u.val) (i + 1) := by
                intro k hk
                rw [Finset.mem_insert, Finset.mem_Ico] at hk
                rw [Finset.mem_Ico]
                rcases hk with rfl | ⟨h1, h2⟩
                · exact ⟨le_rfl, by omega⟩
                · exact ⟨hinc.le.trans h1, h2⟩
              have hnot : jumpLevel hw K M L h π m t u.val ∉
                  Finset.Ico (jumpLevel hw K M L h π m t v.val) (i + 1) := by
                rw [Finset.mem_Ico]; omega
              have hfin : scaleRadius K M (jumpLevel hw K M L h π m t u.val) m +
                    ∑ j ∈ Finset.Ico (jumpLevel hw K M L h π m t v.val) (i + 1),
                      scaleRadius K M j m =
                  ∑ j ∈ insert (jumpLevel hw K M L h π m t u.val)
                      (Finset.Ico (jumpLevel hw K M L h π m t v.val) (i + 1)),
                    scaleRadius K M j m :=
                (Finset.sum_insert (f := fun j ↦ scaleRadius K M j m) hnot).symm
              rw [hfin]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                scaleRadius_nonneg _ _ _ _
            · have hico : Finset.Ico (jumpLevel hw K M L h π m t v.val) (i + 1) = ∅ :=
                Finset.Ico_eq_empty_of_le (by omega)
              rw [hico, Finset.sum_empty, add_zero]
              refine Finset.single_le_sum (f := fun j ↦ scaleRadius K M j m)
                (fun _ _ ↦ scaleRadius_nonneg _ _ _ _) ?_
              exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
          rw [he_eq]
          linarith
    obtain ⟨w₀, p, hsame_zw, hw₀_gt, hp_w⟩ := hwf (i + 1) z (Nat.sub_le _ _)
    refine ⟨w₀, p, hsame_zw, hw₀_gt, hp_w.trans ?_⟩
    have hsub_rng : Finset.Ico (jumpLevel hw K M L h π m t z.val) (i + 1) ⊆ Finset.range (i + 1) :=
      fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ ↦ scaleRadius_nonneg _ _ _ _)
      zero_le_two
  obtain ⟨wx, px, hsame_xw, hwx_gt, hpx_w⟩ := hup x
  obtain ⟨wy, py, hsame_yw, hwy_gt, hpy_w⟩ := hup y
  have hsame_wxy : sameCluster hw K M L h π m t i wx.val wy.val :=
    sameCluster_trans hw (sameCluster_symm hw hsame_xw) (sameCluster_trans hw hsame hsame_yw)
  have hi_L : i < L := by simp only [L, numScales_def]; omega
  have hwx_rep : wx.val = clusterRep hw K M L h π m t i wx.val :=
    (clusterRep_lt_jumpLevel hw K M L h π m t hwx_gt hi_L).symm
  have hwy_rep : wy.val = clusterRep hw K M L h π m t i wy.val :=
    (clusterRep_lt_jumpLevel hw K M L h π m t hwy_gt hi_L).symm
  have hwx_eq : wx = wy := Subtype.ext <| by
    rw [hwx_rep, hwy_rep]
    exact clusterRep_eq_of_sameCluster hw hsame_wxy
  subst hwx_eq
  have hx_dist : E.treeDist x wx ≤ 2 * ∑ j ∈ Finset.range (i + 1), scaleRadius K M j m :=
    (WeightedPartialTreeEmbedding.treeDist_eq_weightedDist E x wx ▸
      weightedDist_le_weight E.treeWeight_nonneg px).trans hpx_w
  have hy_dist : E.treeDist wx y ≤ 2 * ∑ j ∈ Finset.range (i + 1), scaleRadius K M j m := by
    rw [E.treeDist_symm]
    exact (WeightedPartialTreeEmbedding.treeDist_eq_weightedDist E y wx ▸
      weightedDist_le_weight E.treeWeight_nonneg py).trans hpy_w
  have htri : E.treeDist x y ≤ E.treeDist x wx + E.treeDist wx y := E.treeDist_triangle x wx y
  have hsum_le := sum_two_pow_sub_le K M i m
  linarith

end PaddedEmbedding

end SimpleGraph
