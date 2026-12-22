/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.CompactResolventCount

import PaperLib.Analysis.Normed.ProjectionRigidity.Complementation
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Phillips Spectral Flow for Compact-Resolvent Perturbations

Defines the Phillips spectral flow of a continuous one-parameter family of bounded self-adjoint
perturbations `t ↦ (B t).toLinearMap +ᵥ A` of an unbounded self-adjoint operator `A` with compact
resolvent on a complex Hilbert space `H`.

Following Phillips (1996), on each subinterval `[t_i, t_{i+1}]` of a sufficiently fine partition of
`[a, b]`, one chooses a symmetric spectral cutoff `Λ_i > 0` such that `±Λ_i` stay in the resolvent
set of `(B s).toLinearMap +ᵥ A` for all `s ∈ [t_i, t_{i+1}]`, and sums the net change in the
negative spectral count `negSpectralCountBelow Λ_i`.

## Main declarations

* `LinearPMap.SpectralFlowPartition`, `LinearPMap.SpectralFlowPartition.flowSum`: admissible
  partition–cutoff data on `[a, b]` and its signed spectral count sum.
* `LinearPMap.exists_spectralFlowPartition`: existence of an admissible partition via the Lebesgue
  number lemma on `[a, b]`.
* `LinearPMap.spectralFlowOn`, `LinearPMap.spectralFlow`: Phillips spectral flow on `[a, b]` and
  on `[0, 1]`.
* `LinearPMap.negSpectralCountBelow_sub_eq_of_resolventSet`,
  `LinearPMap.spectralFlowPartition_flowSum_eq`: cutoff and partition independence via Riesz
  projections and Kato's intertwiner rank invariance (`finrank_range_eq_of_norm_sub_lt_one`).
* `LinearPMap.spectralFlowOn_eq_single_cutoff`, `LinearPMap.spectralFlowOn_self`,
  `LinearPMap.spectralFlowOn_add`, `LinearPMap.spectralFlowOn_const`,
  `LinearPMap.spectralFlowOn_eq_zero_of_zero_mem_resolventSet`,
  `LinearPMap.spectralFlowOn_eq_zero_of_norm_mul_lt_one`: core algebraic and vanishing properties.
* `LinearPMap.spectralFlowOn_eq_ncard_of_eigenbasis`,
  `LinearPMap.abs_spectralFlowOn_le_ncard_crossing_of_eigenbasis`: eigenbasis crossing formula and
  crossing-number bound.
* `LinearPMap.exists_spectralFlow_fin2_eq_one`,
  `LinearPMap.exists_spectralFlow_fin2_eq_zero_nonconst`: concrete non-degenerate witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

All declarations are verified under standard Lean axioms.

## References

* Anik Chakraborty, Varinder Kumar, *Fredholm Theory on Twisted Hilbert Scales: A
  Frame-Theoretic Approach to Half-Integer Fourier Modes*, arXiv:2601.10753 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology ContinuousLinearMap InnerProductSpace TauCeti.Contour
open scoped InnerProductSpace

namespace LinearPMap

section PartitionAndFlow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An admissible Phillips spectral-flow partition of `[a, b]` for the family
`s ↦ (B s).toLinearMap +ᵥ A`: a monotone grid `pts : Fin (n + 1) → ℝ` from `a` to `b` together
with positive cutoffs `cutoff i > 0` such that `±cutoff i` remain in the resolvent set of
`(B s).toLinearMap +ᵥ A` throughout `[pts i.castSucc, pts i.succ]`. -/
structure SpectralFlowPartition (A : H →ₗ.[ℂ] H) (B : ℝ → H →L[ℂ] H) (a b : ℝ) where
  /-- Number of subintervals in the partition. -/
  n : ℕ
  /-- Monotone grid points `a = pts 0 ≤ ... ≤ pts n = b`. -/
  pts : Fin (n + 1) → ℝ
  /-- Positive real cutoff `cutoff i > 0` valid on `[pts i.castSucc, pts i.succ]`. -/
  cutoff : Fin n → ℝ
  pts_zero : pts 0 = a
  pts_last : pts ⟨n, Nat.lt_succ_self n⟩ = b
  pts_mono : ∀ i : Fin n, pts i.castSucc ≤ pts i.succ
  cutoff_pos : ∀ i : Fin n, 0 < cutoff i
  resolvent_pos : ∀ i : Fin n, ∀ s ∈ Set.Icc (pts i.castSucc) (pts i.succ),
    ((cutoff i : ℂ)) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet
  resolvent_neg : ∀ i : Fin n, ∀ s ∈ Set.Icc (pts i.castSucc) (pts i.succ),
    ((-cutoff i : ℂ)) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet

/-- The signed spectral-count sum associated with a `SpectralFlowPartition`:
`∑ i, (negCount(pts i.castSucc, cutoff i) - negCount(pts i.succ, cutoff i))`. -/
def SpectralFlowPartition.flowSum {A : H →ₗ.[ℂ] H} {B : ℝ → H →L[ℂ] H} {a b : ℝ}
    (P : SpectralFlowPartition A B a b) : ℤ :=
  ∑ i : Fin P.n,
    ((((B (P.pts i.castSucc)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ) -
      (((B (P.pts i.succ)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ))

/-- Unfolding lemma for `SpectralFlowPartition.flowSum`. -/
theorem SpectralFlowPartition.flowSum_def {A : H →ₗ.[ℂ] H} {B : ℝ → H →L[ℂ] H} {a b : ℝ}
    (P : SpectralFlowPartition A B a b) :
    P.flowSum = ∑ i : Fin P.n,
      ((((B (P.pts i.castSucc)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ) -
        (((B (P.pts i.succ)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ)) := by
  rw [SpectralFlowPartition.flowSum]

omit [CompleteSpace H] in
private lemma SpectralFlowPartition.pts_monotone {A : H →ₗ.[ℂ] H} {B : ℝ → H →L[ℂ] H} {a b : ℝ}
    (P : SpectralFlowPartition A B a b) : Monotone P.pts :=
  Fin.monotone_iff_le_succ.mpr P.pts_mono

omit [CompleteSpace H] in
private lemma SpectralFlowPartition.pts_mem_Icc {A : H →ₗ.[ℂ] H} {B : ℝ → H →L[ℂ] H} {a b : ℝ}
    (P : SpectralFlowPartition A B a b) (k : Fin (P.n + 1)) : P.pts k ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · simpa [P.pts_zero] using P.pts_monotone (Fin.zero_le k)
  · simpa [Fin.last, P.pts_last] using P.pts_monotone (Fin.le_last k)

omit [CompleteSpace H] in
private lemma SpectralFlowPartition.subinterval_subset_Icc {A : H →ₗ.[ℂ] H} {B : ℝ → H →L[ℂ] H}
    {a b : ℝ} (P : SpectralFlowPartition A B a b) (i : Fin P.n) :
    Set.Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2

/-- Existence of an admissible Phillips spectral-flow partition on `[a, b]` for any continuous
family of bounded self-adjoint perturbations `B` of a self-adjoint operator `A` with compact
resolvent. -/
theorem exists_spectralFlowPartition {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a ≤ b)
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ t ∈ Set.Icc a b, IsSelfAdjoint (B t)) :
    Nonempty (SpectralFlowPartition A B a b) := by
  classical
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨{
      n := 0
      pts := fun _ ↦ a
      cutoff := Fin.elim0
      pts_zero := rfl
      pts_last := rfl
      pts_mono := fun i ↦ Fin.elim0 i
      cutoff_pos := fun i ↦ Fin.elim0 i
      resolvent_pos := fun i ↦ Fin.elim0 i
      resolvent_neg := fun i ↦ Fin.elim0 i }⟩
  have hpoint : ∀ t : Set.Icc a b, ∃ Λ : ℝ, 0 < Λ ∧
      ∃ U : Set ℝ, IsOpen U ∧ (t : ℝ) ∈ U ∧ ∀ s ∈ U ∩ Set.Icc a b,
        (Λ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet ∧
        (-Λ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet := by
    intro ⟨t, ht⟩
    obtain ⟨Λ, hΛpos, hpos, hneg⟩ := exists_mem_resolventSet_pos_neg_of_hasCompactResolvent
      (isSelfAdjoint_perturb_bounded hA (hBsa t ht)) (hasCompactResolvent_perturb_bounded hA hcomp)
    let Spos : Set (H →L[ℂ] H) :=
      {T : H →L[ℂ] H | (Λ : ℂ) ∈ (T.toLinearMap +ᵥ A).continuousResolventSet}
    let Sneg : Set (H →L[ℂ] H) :=
      {T : H →L[ℂ] H | (-Λ : ℂ) ∈ (T.toLinearMap +ᵥ A).continuousResolventSet}
    have hopen : IsOpen (Spos ∩ Sneg) :=
      (isOpen_setOf_mem_resolventSet_vadd A (Λ : ℂ)).inter
        (isOpen_setOf_mem_resolventSet_vadd A (-Λ : ℂ))
    have hnhds : B ⁻¹' (Spos ∩ Sneg) ∈ 𝓝[Set.Icc a b] t :=
      (hBcont t ht).preimage_mem_nhdsWithin (hopen.mem_nhds ⟨hpos, hneg⟩)
    obtain ⟨U, hUmem, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨V, hVsub, hVopen, htV⟩ := mem_nhds_iff.mp hUmem
    refine ⟨Λ, hΛpos, V, hVopen, htV, fun s hs ↦ hUsub ⟨hVsub hs.1, hs.2⟩⟩
  choose Λ hΛpos U hUopen htU hUres using hpoint
  have hcover : Set.Icc a b ⊆ ⋃ t : Set.Icc a b, U t := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, htU ⟨x, hx⟩⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hUopen hcover
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / δ)
  let m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hstep_lt : (b - a) / m < δ := by
    have hk_lt : (b - a) / δ < m := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    rw [div_lt_iff₀ hδ] at hk_lt; rwa [div_lt_iff₀ hm_pos, mul_comm]
  let pts : Fin (m + 1) → ℝ := fun j ↦
    if (j : ℕ) = m then b else a + (j : ℝ) * (b - a) / m
  have hpts_eq : ∀ j : Fin (m + 1), pts j = a + (j : ℝ) * (b - a) / m := fun j ↦ by
    by_cases hj : (j : ℕ) = m
    · simp only [pts, hj, ↓reduceIte]; field_simp [hm_pos.ne']; ring
    · simp [pts, hj]
  have hpts_mono : ∀ i : Fin m, pts i.castSucc ≤ pts i.succ := fun i ↦ by
    rw [hpts_eq i.castSucc, hpts_eq i.succ]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have heq : a + ((i : ℝ) + 1) * (b - a) / m = a + (i : ℝ) * (b - a) / m + (b - a) / m := by
      ring
    rw [heq]; linarith [div_nonneg (sub_nonneg.mpr hab) hm_pos.le]
  have hpts_mem : ∀ j : Fin (m + 1), pts j ∈ Set.Icc a b := fun j ↦ by
    rw [hpts_eq j]
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hle : (j : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hdiv : 0 ≤ (b - a) / m := div_nonneg (sub_nonneg.mpr hab) hm_pos.le
    have hj_mul : (j : ℝ) * (b - a) / m = (j : ℝ) * ((b - a) / m) := by ring
    refine ⟨by rw [hj_mul]; linarith [mul_nonneg h0 hdiv], ?_⟩
    calc a + (j : ℝ) * (b - a) / m = a + (j : ℝ) * ((b - a) / m) := hj_mul ▸ rfl
      _ ≤ a + (m : ℝ) * ((b - a) / m) := by gcongr
      _ = b := by field_simp [hm_pos.ne']; ring
  have hcell : ∀ i : Fin m, ∃ t : Set.Icc a b,
      Set.Icc (pts i.castSucc) (pts i.succ) ⊆ U t := fun i ↦ by
    obtain ⟨t, ht⟩ := hleb (pts i.castSucc) (hpts_mem i.castSucc)
    refine ⟨t, fun s hs ↦ ht ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have hdiff : pts i.succ - pts i.castSucc = (b - a) / m := by
      rw [hpts_eq i.succ, hpts_eq i.castSucc]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    linarith [hs.2]
  choose t_cell ht_cell using hcell
  refine ⟨
    { n := m, pts := pts, cutoff := fun i ↦ Λ (t_cell i),
      pts_zero := by simp [pts, m], pts_last := by simp [pts], pts_mono := hpts_mono,
      cutoff_pos := fun i ↦ hΛpos (t_cell i),
      resolvent_pos := fun i s hs ↦ (hUres (t_cell i) s ⟨ht_cell i hs,
        Set.Icc_subset_Icc (hpts_mem i.castSucc).1 (hpts_mem i.succ).2 hs⟩).1,
      resolvent_neg := fun i s hs ↦ (hUres (t_cell i) s ⟨ht_cell i hs,
        Set.Icc_subset_Icc (hpts_mem i.castSucc).1 (hpts_mem i.succ).2 hs⟩).2 }⟩

/-- Phillips spectral flow of `t ↦ (B t).toLinearMap +ᵥ A` on `[a, b]`. Returns `0` when no
admissible partition exists. -/
def spectralFlowOn (A : H →ₗ.[ℂ] H) (B : ℝ → H →L[ℂ] H) (a b : ℝ) : ℤ := by
  classical
  exact if h : Nonempty (SpectralFlowPartition A B a b) then (Classical.choice h).flowSum else 0

/-- Unfolding lemma for `LinearPMap.spectralFlowOn`. -/
theorem spectralFlowOn_def (A : H →ₗ.[ℂ] H) (B : ℝ → H →L[ℂ] H) (a b : ℝ) :
    A.spectralFlowOn B a b =
      @dite ℤ (Nonempty (SpectralFlowPartition A B a b)) (Classical.propDecidable _)
        (fun h ↦ (Classical.choice h).flowSum) (fun _ ↦ 0) := by
  rw [spectralFlowOn]

/-- Phillips spectral flow of `t ↦ (B t).toLinearMap +ᵥ A` on the unit interval `[0, 1]`. -/
def spectralFlow (A : H →ₗ.[ℂ] H) (B : ℝ → H →L[ℂ] H) : ℤ :=
  A.spectralFlowOn B 0 1

/-- Unfolding lemma for `LinearPMap.spectralFlow`. -/
@[simp]
theorem spectralFlow_def (A : H →ₗ.[ℂ] H) (B : ℝ → H →L[ℂ] H) :
    A.spectralFlow B = A.spectralFlowOn B 0 1 := by
  rw [spectralFlow]

end PartitionAndFlow

section CutoffAndPartitionIndependence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma finrank_rieszProjection_eq_on_Icc {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {B : ℝ → H →L[ℂ] H} {u v : ℝ} (huv : u ≤ v)
    (hBcont : ContinuousOn B (Set.Icc u v))
    (hBsa : ∀ s ∈ Set.Icc u v, IsSelfAdjoint (B s))
    {c R : ℝ} (hR : 0 < R)
    (hplus : ∀ s ∈ Set.Icc u v,
      ((c + R : ℝ) : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet)
    (hminus : ∀ s ∈ Set.Icc u v,
      ((c - R : ℝ) : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet) :
    Module.finrank ℂ (LinearMap.range
        (((B u).toLinearMap +ᵥ A).rieszProjection (circleCycle (c : ℂ) R)).toLinearMap) =
      Module.finrank ℂ (LinearMap.range
        (((B v).toLinearMap +ᵥ A).rieszProjection (circleCycle (c : ℂ) R)).toLinearMap) := by
  let C : Cycle := circleCycle (c : ℂ) R
  let Pmap : Set.Icc u v → (H →L[ℂ] H) :=
    fun s ↦ ((B s.val).toLinearMap +ᵥ A).rieszProjection C
  let g : Set.Icc u v → ℕ :=
    fun s ↦ Module.finrank ℂ (LinearMap.range (Pmap s).toLinearMap)
  have hB_res : Continuous ((Set.Icc u v).domRestrict B) :=
    continuousOn_iff_continuous_domRestrict.mp hBcont
  have hP_cont : Continuous Pmap := by
    rw [continuous_iff_continuousAt]
    intro s₀
    have hC₀ : C.IsIn ((B s₀.val).toLinearMap +ᵥ A).continuousResolventSet :=
      isIn_resolventSet_circleCycle_of_real
        (isSelfAdjoint_perturb_bounded hA (hBsa s₀.val s₀.property)) hR
        (hplus s₀.val s₀.property) (hminus s₀.val s₀.property)
    have h1 : ContinuousAt (fun T : H →L[ℂ] H ↦ (T.toLinearMap +ᵥ A).rieszProjection C)
        ((Set.Icc u v).domRestrict B s₀) := continuousAt_rieszProjection_vadd hC₀
    exact h1.comp hB_res.continuousAt
  have hP_idem : ∀ s : Set.Icc u v, IsIdempotentElem (Pmap s) := fun s ↦
    rieszProjection_mul_self (isSpectralCycle_circleCycle_of_real
      (isSelfAdjoint_perturb_bounded hA (hBsa s.val s.property)) hR
      (hplus s.val s.property) (hminus s.val s.property))
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s₀
    have hev : ∀ᶠ s in 𝓝 s₀, Pmap s ∈ Metric.ball (Pmap s₀) 1 :=
      hP_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos)
    refine hev.mono fun s hs ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hs
    exact PaperLib.ContinuousLinearMap.finrank_range_eq_of_norm_sub_lt_one
      (hP_idem s) (hP_idem s₀) hs
  have : PreconnectedSpace (Set.Icc u v) := Subtype.preconnectedSpace isPreconnected_Icc
  exact hloc.apply_eq_of_isPreconnected (x := ⟨u, Set.left_mem_Icc.mpr huv⟩)
    (y := ⟨v, Set.right_mem_Icc.mpr huv⟩) PreconnectedSpace.isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ _)

private lemma negSpectralCountBelow_sub_eq_of_resolventSet_lt {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {u v : ℝ}
    (huv : u ≤ v) (hBcont : ContinuousOn B (Set.Icc u v))
    (hBsa : ∀ s ∈ Set.Icc u v, IsSelfAdjoint (B s)) {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hΛ : Λ₁ < Λ₂)
    (h1p : ∀ s ∈ Set.Icc u v, (Λ₁ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet)
    (h1n : ∀ s ∈ Set.Icc u v, (-Λ₁ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet)
    (h2p : ∀ s ∈ Set.Icc u v, (Λ₂ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet)
    (h2n : ∀ s ∈ Set.Icc u v, (-Λ₂ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet) :
    (((B u).toLinearMap +ᵥ A).negSpectralCountBelow Λ₁ : ℤ) -
        (((B v).toLinearMap +ᵥ A).negSpectralCountBelow Λ₁ : ℤ) =
      (((B u).toLinearMap +ᵥ A).negSpectralCountBelow Λ₂ : ℤ) -
        (((B v).toLinearMap +ᵥ A).negSpectralCountBelow Λ₂ : ℤ) := by
  have hR : 0 < (Λ₂ - Λ₁) / 2 := by linarith
  have hc_plus : ∀ s ∈ Set.Icc u v,
      (((-(Λ₁ + Λ₂) / 2 + (Λ₂ - Λ₁) / 2 : ℝ) : ℂ)) ∈
        ((B s).toLinearMap +ᵥ A).continuousResolventSet := by
    intro s hs
    have heq : ((-(Λ₁ + Λ₂) / 2 + (Λ₂ - Λ₁) / 2 : ℝ) : ℂ) = (-Λ₁ : ℂ) := by push_cast; ring
    rw [heq]; exact h1n s hs
  have hc_minus : ∀ s ∈ Set.Icc u v,
      (((-(Λ₁ + Λ₂) / 2 - (Λ₂ - Λ₁) / 2 : ℝ) : ℂ)) ∈
        ((B s).toLinearMap +ᵥ A).continuousResolventSet := by
    intro s hs
    have heq : ((-(Λ₁ + Λ₂) / 2 - (Λ₂ - Λ₁) / 2 : ℝ) : ℂ) = (-Λ₂ : ℂ) := by push_cast; ring
    rw [heq]; exact h2n s hs
  have hrank := finrank_rieszProjection_eq_on_Icc hA huv hBcont hBsa hR hc_plus hc_minus
  have hu := negSpectralCountBelow_add_finrank_rieszProjection
    (isSelfAdjoint_perturb_bounded hA (hBsa u (Set.left_mem_Icc.mpr huv)))
    (hasCompactResolvent_perturb_bounded hA hcomp) hΛ₁ hΛ
    (h1p u (Set.left_mem_Icc.mpr huv)) (h1n u (Set.left_mem_Icc.mpr huv))
    (h2p u (Set.left_mem_Icc.mpr huv)) (h2n u (Set.left_mem_Icc.mpr huv))
  have hv := negSpectralCountBelow_add_finrank_rieszProjection
    (isSelfAdjoint_perturb_bounded hA (hBsa v (Set.right_mem_Icc.mpr huv)))
    (hasCompactResolvent_perturb_bounded hA hcomp) hΛ₁ hΛ
    (h1p v (Set.right_mem_Icc.mpr huv)) (h1n v (Set.right_mem_Icc.mpr huv))
    (h2p v (Set.right_mem_Icc.mpr huv)) (h2n v (Set.right_mem_Icc.mpr huv))
  omega

/-- Single-interval cutoff independence: if two positive cutoffs `Λ₁, Λ₂` keep `±Λ₁, ±Λ₂` in the
resolvent set of `(B s).toLinearMap +ᵥ A` throughout `[u, v]`, then they yield the same signed
difference in `negSpectralCountBelow` between `u` and `v`. -/
theorem negSpectralCountBelow_sub_eq_of_resolventSet {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {u v : ℝ} (huv : u ≤ v)
    (hBcont : ContinuousOn B (Set.Icc u v))
    (hBsa : ∀ s ∈ Set.Icc u v, IsSelfAdjoint (B s)) {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (h1p : ∀ s ∈ Set.Icc u v, (Λ₁ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet)
    (h1n : ∀ s ∈ Set.Icc u v, (-Λ₁ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet)
    (h2p : ∀ s ∈ Set.Icc u v, (Λ₂ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet)
    (h2n : ∀ s ∈ Set.Icc u v, (-Λ₂ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet) :
    (((B u).toLinearMap +ᵥ A).negSpectralCountBelow Λ₁ : ℤ) -
        (((B v).toLinearMap +ᵥ A).negSpectralCountBelow Λ₁ : ℤ) =
      (((B u).toLinearMap +ᵥ A).negSpectralCountBelow Λ₂ : ℤ) -
        (((B v).toLinearMap +ᵥ A).negSpectralCountBelow Λ₂ : ℤ) := by
  rcases lt_trichotomy Λ₁ Λ₂ with hlt | rfl | hgt
  · exact negSpectralCountBelow_sub_eq_of_resolventSet_lt hA hcomp huv hBcont hBsa hΛ₁ hlt
      h1p h1n h2p h2n
  · rfl
  · exact (negSpectralCountBelow_sub_eq_of_resolventSet_lt hA hcomp huv hBcont hBsa hΛ₂ hgt
      h2p h2n h1p h1n).symm

private lemma sum_Ico_fin_eq {n : ℕ} (g : Fin (n + 1) → ℕ) (hg : Monotone g) (f : ℕ → ℤ) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ico (g i.castSucc) (g i.succ), f j =
      ∑ j ∈ Finset.Ico (g 0) (g ⟨n, Nat.lt_succ_self n⟩), f j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hg' : Monotone (fun k : Fin (m + 1) ↦ g k.castSucc) :=
      fun k₁ k₂ hk ↦ hg (Fin.castSucc_le_castSucc_iff.mpr hk)
    simp only [Fin.succ_castSucc]
    rw [ih (fun k ↦ g k.castSucc) hg']
    have h1 : g 0 ≤ g ⟨m, by omega⟩ := hg (Fin.zero_le _)
    have h2 : g ⟨m, by omega⟩ ≤ g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := hg (Fin.le_last _)
    change (∑ j ∈ Finset.Ico (g 0) (g ⟨m, by omega⟩), f j) +
        (∑ j ∈ Finset.Ico (g ⟨m, by omega⟩) (g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩), f j) = _
    exact Finset.sum_Ico_consecutive f h1 h2

private lemma flowSum_eq_of_strictMono_refinement {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ}
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s))
    (P Q : SpectralFlowPartition A B a b) (hQ_strict : StrictMono Q.pts)
    (href : ∀ k : Fin (P.n + 1), ∃ j : Fin (Q.n + 1), P.pts k = Q.pts j) :
    P.flowSum = Q.flowSum := by
  classical
  choose φ hφ using href
  have hφ_mono : Monotone φ := fun k₁ k₂ hk ↦
    hQ_strict.le_iff_le.mp (by rw [← hφ k₁, ← hφ k₂]; exact P.pts_monotone hk)
  have hφ_zero : φ 0 = 0 := hQ_strict.injective (by rw [← hφ 0, P.pts_zero, Q.pts_zero])
  have hφ_last : φ ⟨P.n, Nat.lt_succ_self P.n⟩ = ⟨Q.n, Nat.lt_succ_self Q.n⟩ :=
    hQ_strict.injective (by rw [← hφ _, P.pts_last, Q.pts_last])
  let termQ : ℕ → ℤ := fun j ↦
    if hj : j < Q.n then
      (((B (Q.pts ⟨j, Nat.lt_succ_of_lt hj⟩)).toLinearMap +ᵥ A).negSpectralCountBelow
          (Q.cutoff ⟨j, hj⟩) : ℤ) -
        (((B (Q.pts ⟨j + 1, Nat.succ_lt_succ hj⟩)).toLinearMap +ᵥ A).negSpectralCountBelow
          (Q.cutoff ⟨j, hj⟩) : ℤ)
    else 0
  have hQ_sum : Q.flowSum = ∑ j ∈ Finset.Ico (φ 0 : ℕ) (φ ⟨P.n, Nat.lt_succ_self P.n⟩ : ℕ),
      termQ j := by
    rw [Q.flowSum_def, hφ_zero, hφ_last]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.Ico_zero_eq_range]
    rw [← Fin.sum_univ_eq_sum_range termQ Q.n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [termQ, i.isLt, ↓reduceDIte]
    have h1 : i.castSucc = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := rfl
    have h2 : i.succ = ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := rfl
    rw [h1, h2]
  have hcell : ∀ i : Fin P.n,
      ∑ j ∈ Finset.Ico (φ i.castSucc : ℕ) (φ i.succ : ℕ), termQ j =
        (((B (P.pts i.castSucc)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ) -
          (((B (P.pts i.succ)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ) := by
    intro i
    let F : ℕ → ℤ := fun k ↦
      if hk : k ≤ Q.n then
        (((B (Q.pts ⟨k, Nat.lt_succ_of_le hk⟩)).toLinearMap +ᵥ A).negSpectralCountBelow
          (P.cutoff i) : ℤ)
      else 0
    have hsum_congr : ∑ j ∈ Finset.Ico (φ i.castSucc : ℕ) (φ i.succ : ℕ), termQ j =
        ∑ j ∈ Finset.Ico (φ i.castSucc : ℕ) (φ i.succ : ℕ), (F j - F (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lo : (φ i.castSucc : ℕ) ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_hi : j < (φ i.succ : ℕ) := (Finset.mem_Ico.mp hj).2
      have hjQ : j < Q.n := hj_hi.trans_le (Nat.le_of_lt_succ (φ i.succ).isLt)
      let jf : Fin Q.n := ⟨j, hjQ⟩
      have hsub : Set.Icc (Q.pts jf.castSucc) (Q.pts jf.succ) ⊆
          Set.Icc (P.pts i.castSucc) (P.pts i.succ) := by
        rw [hφ i.castSucc, hφ i.succ]
        exact Set.Icc_subset_Icc (hQ_strict.monotone (Fin.le_def.mpr hj_lo))
          (hQ_strict.monotone (Fin.le_def.mpr hj_hi))
      have hIcc_ab : Set.Icc (Q.pts jf.castSucc) (Q.pts jf.succ) ⊆ Set.Icc a b :=
        hsub.trans (P.subinterval_subset_Icc i)
      simp only [termQ, hjQ, ↓reduceDIte, F, hjQ.le, Nat.succ_le_of_lt hjQ]
      exact negSpectralCountBelow_sub_eq_of_resolventSet hA hcomp (Q.pts_mono jf)
        (hBcont.mono hIcc_ab) (fun s hs ↦ hBsa s (hIcc_ab hs))
        (Q.cutoff_pos jf) (P.cutoff_pos i) (Q.resolvent_pos jf) (Q.resolvent_neg jf)
        (fun s hs ↦ P.resolvent_pos i s (hsub hs)) (fun s hs ↦ P.resolvent_neg i s (hsub hs))
    have hle_phi : (φ i.castSucc : ℕ) ≤ (φ i.succ : ℕ) :=
      Fin.le_def.mp (hφ_mono (Fin.castSucc_le_succ i))
    rw [hsum_congr, Finset.sum_Ico_eq_sub _ hle_phi]
    have h1 := Finset.sum_range_sub' F (φ i.succ : ℕ)
    have h2 := Finset.sum_range_sub' F (φ i.castSucc : ℕ)
    have hlo_le : (φ i.castSucc : ℕ) ≤ Q.n := Nat.le_of_lt_succ (φ i.castSucc).isLt
    have hhi_le : (φ i.succ : ℕ) ≤ Q.n := Nat.le_of_lt_succ (φ i.succ).isLt
    have hsub_eq : ∑ j ∈ Finset.range (φ i.succ : ℕ), (F j - F (j + 1)) -
        ∑ j ∈ Finset.range (φ i.castSucc : ℕ), (F j - F (j + 1)) =
        F (φ i.castSucc : ℕ) - F (φ i.succ : ℕ) := by linarith
    rw [hsub_eq]
    simp only [F, hlo_le, ↓reduceDIte, hhi_le, Fin.eta]
    rw [← hφ i.castSucc, ← hφ i.succ]
  rw [P.flowSum_def, hQ_sum]
  calc ∑ i : Fin P.n,
        ((((B (P.pts i.castSucc)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ) -
          (((B (P.pts i.succ)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ))
      = ∑ i : Fin P.n, ∑ j ∈ Finset.Ico (φ i.castSucc : ℕ) (φ i.succ : ℕ), termQ j :=
        Finset.sum_congr rfl fun i _ ↦ (hcell i).symm
    _ = ∑ j ∈ Finset.Ico (φ 0 : ℕ) (φ ⟨P.n, Nat.lt_succ_self P.n⟩ : ℕ), termQ j :=
        sum_Ico_fin_eq (fun k ↦ (φ k : ℕ)) (fun _ _ hk ↦ Fin.le_def.mp (hφ_mono hk)) termQ

omit [CompleteSpace H] in
private lemma exists_subinterval_of_mem_pts {A : H →ₗ.[ℂ] H} {B : ℝ → H →L[ℂ] H} {a b : ℝ}
    (P : SpectralFlowPartition A B a b) (hab : a < b) {x y : ℝ} (hx : a ≤ x)
    (hy : y ≤ b) (hno : ∀ k : Fin (P.n + 1), P.pts k ≤ x ∨ y ≤ P.pts k) :
    ∃ i : Fin P.n, P.pts i.castSucc ≤ x ∧ y ≤ P.pts i.succ := by
  classical
  let s : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun k ↦ P.pts k ≤ x)
  have hs0 : (0 : Fin (P.n + 1)) ∈ s := by simp [s, P.pts_zero, hx]
  let k₀ : Fin (P.n + 1) := s.max' ⟨0, hs0⟩
  have hk₀_le : P.pts k₀ ≤ x := (Finset.mem_filter.mp (s.max'_mem ⟨0, hs0⟩)).2
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k₀.isLt) with hk₀_eq | hk₀_lt
  · have hk₀_last : k₀ = ⟨P.n, Nat.lt_succ_self P.n⟩ := Fin.ext hk₀_eq
    have hbx : b ≤ x := by simpa [hk₀_last, P.pts_last] using hk₀_le
    rcases Nat.eq_zero_or_pos P.n with hn0 | hn_pos
    · have hab_eq : a = b := by
        have h1 := P.pts_zero
        have h2 := P.pts_last
        simp only [hn0] at h2
        exact h1.symm.trans h2
      exact False.elim (hab.ne hab_eq)
    · let i : Fin P.n := ⟨P.n - 1, Nat.sub_lt hn_pos one_pos⟩
      have hi_succ : i.succ = ⟨P.n, Nat.lt_succ_self P.n⟩ := Fin.ext (Nat.sub_add_cancel hn_pos)
      refine ⟨i, (P.pts_mem_Icc i.castSucc).2.trans hbx, ?_⟩
      simpa [hi_succ, P.pts_last] using hy
  · let i : Fin P.n := ⟨k₀.val, hk₀_lt⟩
    have hi_not : i.succ ∉ s := fun hmem ↦ by
      have hle : i.succ ≤ k₀ := s.le_max' i.succ hmem
      have hle' : i.val + 1 ≤ k₀.val := hle
      have hi_eq : i.val = k₀.val := rfl
      omega
    have hgt : x < P.pts i.succ := by
      by_contra! hle
      exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    rcases hno i.succ with h1 | h2
    · exact False.elim (not_lt_of_ge h1 hgt)
    · exact ⟨i, hk₀_le, h2⟩

/-- Partition and cutoff independence: any two admissible `SpectralFlowPartition`s of `[a, b]`
for a continuous self-adjoint perturbation family `B` have the exact same `flowSum`. -/
theorem spectralFlowPartition_flowSum_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ}
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s))
    (P₁ P₂ : SpectralFlowPartition A B a b) :
    P₁.flowSum = P₂.flowSum := by
  classical
  have hab : a ≤ b := by
    have h0 := P₁.pts_monotone (Fin.zero_le ⟨P₁.n, Nat.lt_succ_self _⟩)
    rwa [P₁.pts_zero, P₁.pts_last] at h0
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hzero : ∀ P : SpectralFlowPartition A B a a, P.flowSum = 0 := fun P ↦ by
      rw [P.flowSum_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [le_antisymm (P.pts_mem_Icc i.castSucc).2 (P.pts_mem_Icc i.castSucc).1,
        le_antisymm (P.pts_mem_Icc i.succ).2 (P.pts_mem_Icc i.succ).1, sub_self]
    rw [hzero P₁, hzero P₂]
  · let S : Finset ℝ := Finset.image P₁.pts Finset.univ ∪ Finset.image P₂.pts Finset.univ
    have haS : a ∈ S := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P₁.pts_zero⟩)
    have hbS : b ∈ S := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨P₁.n, Nat.lt_succ_self _⟩, Finset.mem_univ _, P₁.pts_last⟩)
    have hcard_ge : 2 ≤ S.card := by
      have hsub : ({a, b} : Finset ℝ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab_lt.ne).symm
        _ ≤ S.card := Finset.card_le_card hsub
    let m : ℕ := S.card - 1
    have hcard_eq : S.card = m + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ S.card)).symm
    let q : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hcard_eq
    have hq_mem : ∀ j, q j ∈ S := fun j ↦ S.orderEmbOfFin_mem hcard_eq j
    have hS_sub : ∀ x ∈ S, x ∈ Set.Icc a b := fun x hx ↦ by
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact P₁.pts_mem_Icc k
      · exact P₂.pts_mem_Icc k
    have hq_zero : q 0 = a := by
      change q ⟨0, Nat.succ_pos m⟩ = a
      rw [Finset.orderEmbOfFin_zero hcard_eq (Nat.succ_pos m)]
      exact le_antisymm (Finset.min'_le S a haS) (hS_sub _ (Finset.min'_mem S _)).1
    have hq_last : q ⟨m, Nat.lt_succ_self m⟩ = b := by
      rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m)
        (Nat.succ_pos 0)⟩ from rfl, Finset.orderEmbOfFin_last hcard_eq (Nat.succ_pos m)]
      exact le_antisymm (hS_sub _ (Finset.max'_mem S _)).2 (Finset.le_max' S b hbS)
    have hsurj : ∀ x ∈ S, ∃ r : Fin (m + 1), q r = x := fun x hx ↦ by
      have himg : Finset.image q Finset.univ = S := Finset.image_orderEmbOfFin_univ S hcard_eq
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
      exact ⟨r, hr⟩
    have hcell : ∀ i : Fin m, ∃ j : Fin P₁.n,
        P₁.pts j.castSucc ≤ q i.castSucc ∧ q i.succ ≤ P₁.pts j.succ := fun i ↦ by
      refine exists_subinterval_of_mem_pts P₁ hab_lt
        (hS_sub _ (hq_mem i.castSucc)).1 (hS_sub _ (hq_mem i.succ)).2 fun k ↦ ?_
      obtain ⟨r, hr⟩ := hsurj (P₁.pts k) (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
      rw [← hr]
      rcases le_or_gt r i.castSucc with hle | hgt
      · exact Or.inl (q.monotone hle)
      · exact Or.inr (q.monotone (by
          change i.val + 1 ≤ r.val; change i.val < r.val at hgt; omega))
    choose j_cell hj_lo hj_hi using hcell
    let Q : SpectralFlowPartition A B a b :=
      { n := m, pts := q, cutoff := fun i ↦ P₁.cutoff (j_cell i),
        pts_zero := hq_zero, pts_last := hq_last,
        pts_mono := fun i ↦ q.monotone (Fin.castSucc_le_succ i),
        cutoff_pos := fun i ↦ P₁.cutoff_pos (j_cell i),
        resolvent_pos := fun i s hs ↦
          P₁.resolvent_pos (j_cell i) s ⟨(hj_lo i).trans hs.1, hs.2.trans (hj_hi i)⟩,
        resolvent_neg := fun i s hs ↦
          P₁.resolvent_neg (j_cell i) s ⟨(hj_lo i).trans hs.1, hs.2.trans (hj_hi i)⟩ }
    have href1 : ∀ k : Fin (P₁.n + 1), ∃ r : Fin (Q.n + 1), P₁.pts k = Q.pts r := fun k ↦ by
      obtain ⟨r, hr⟩ := hsurj (P₁.pts k) (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
      exact ⟨r, hr.symm⟩
    have href2 : ∀ k : Fin (P₂.n + 1), ∃ r : Fin (Q.n + 1), P₂.pts k = Q.pts r := fun k ↦ by
      obtain ⟨r, hr⟩ := hsurj (P₂.pts k) (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
      exact ⟨r, hr.symm⟩
    exact (flowSum_eq_of_strictMono_refinement hA hcomp hBcont hBsa P₁ Q q.strictMono href1).trans
      (flowSum_eq_of_strictMono_refinement hA hcomp hBcont hBsa P₂ Q q.strictMono href2).symm

/-- `spectralFlowOn` equals the `flowSum` of any admissible `SpectralFlowPartition`. -/
theorem spectralFlowOn_eq_flowSum {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ}
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s))
    (P : SpectralFlowPartition A B a b) :
    A.spectralFlowOn B a b = P.flowSum := by
  have hne : Nonempty (SpectralFlowPartition A B a b) := ⟨P⟩
  simp only [spectralFlowOn_def, hne, ↓reduceDIte]
  exact spectralFlowPartition_flowSum_eq hA hcomp hBcont hBsa (Classical.choice hne) P

/-- `spectralFlow` equals the `flowSum` of any admissible `SpectralFlowPartition` on `[0, 1]`. -/
theorem spectralFlow_eq_flowSum {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H}
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ s ∈ Set.Icc 0 1, IsSelfAdjoint (B s))
    (P : SpectralFlowPartition A B 0 1) :
    A.spectralFlow B = P.flowSum := by
  rw [spectralFlow_def]
  exact spectralFlowOn_eq_flowSum hA hcomp hBcont hBsa P

end CutoffAndPartitionIndependence

section CoreProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Single-cutoff formula on `[a, b]`: when one positive cutoff `Λ` keeps `±Λ` in the resolvent
set of `(B s).toLinearMap +ᵥ A` throughout `[a, b]`, the spectral flow equals the difference of
negative spectral counts below `Λ` at the endpoints. -/
theorem spectralFlowOn_eq_single_cutoff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a ≤ b)
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s))
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hpos : ∀ s ∈ Set.Icc a b, (Λ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet)
    (hneg : ∀ s ∈ Set.Icc a b, (-Λ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet) :
    A.spectralFlowOn B a b =
      (((B a).toLinearMap +ᵥ A).negSpectralCountBelow Λ : ℤ) -
        (((B b).toLinearMap +ᵥ A).negSpectralCountBelow Λ : ℤ) := by
  let P : SpectralFlowPartition A B a b :=
    { n := 1, pts := ![a, b], cutoff := fun _ ↦ Λ,
      pts_zero := rfl, pts_last := rfl,
      pts_mono := fun i ↦ by fin_cases i; exact hab,
      cutoff_pos := fun _ ↦ hΛ,
      resolvent_pos := fun i s hs ↦ by fin_cases i; exact hpos s hs,
      resolvent_neg := fun i s hs ↦ by fin_cases i; exact hneg s hs }
  rw [spectralFlowOn_eq_flowSum hA hcomp hBcont hBsa P, P.flowSum_def]
  simp [P]

/-- Single-cutoff formula on `[0, 1]`. -/
theorem spectralFlow_eq_single_cutoff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H}
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ s ∈ Set.Icc 0 1, IsSelfAdjoint (B s))
    {Λ : ℝ} (hΛ : 0 < Λ)
    (hpos : ∀ s ∈ Set.Icc 0 1, (Λ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet)
    (hneg : ∀ s ∈ Set.Icc 0 1, (-Λ : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet) :
    A.spectralFlow B =
      (((B 0).toLinearMap +ᵥ A).negSpectralCountBelow Λ : ℤ) -
        (((B 1).toLinearMap +ᵥ A).negSpectralCountBelow Λ : ℤ) := by
  rw [spectralFlow_def]
  exact spectralFlowOn_eq_single_cutoff hA hcomp zero_le_one hBcont hBsa hΛ hpos hneg

/-- Spectral flow on a degenerate interval `[a, a]` vanishes. -/
@[simp]
theorem spectralFlowOn_self (A : H →ₗ.[ℂ] H) (B : ℝ → H →L[ℂ] H) (a : ℝ) :
    A.spectralFlowOn B a a = 0 := by
  rw [spectralFlowOn_def]
  split_ifs with hne
  · let P := Classical.choice hne
    rw [P.flowSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [le_antisymm (P.pts_mem_Icc i.castSucc).2 (P.pts_mem_Icc i.castSucc).1,
      le_antisymm (P.pts_mem_Icc i.succ).2 (P.pts_mem_Icc i.succ).1, sub_self]
  · rfl

/-- Additivity (concatenation) of spectral flow on `[a, c]` and `[c, b]`. -/
theorem spectralFlowOn_add {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s)) :
    A.spectralFlowOn B a b = A.spectralFlowOn B a c + A.spectralFlowOn B c b := by
  have hac_sub : Set.Icc a c ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hcb
  have hcb_sub : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hac
  obtain ⟨P₁⟩ := exists_spectralFlowPartition hA hcomp hac (hBcont.mono hac_sub)
    (fun s hs ↦ hBsa s (hac_sub hs))
  obtain ⟨P₂⟩ := exists_spectralFlowPartition hA hcomp hcb (hBcont.mono hcb_sub)
    (fun s hs ↦ hBsa s (hcb_sub hs))
  let pts : Fin (P₁.n + P₂.n + 1) → ℝ := fun k ↦
    if hk : k.val ≤ P₁.n then P₁.pts ⟨k.val, Nat.lt_succ_of_le hk⟩
    else P₂.pts ⟨k.val - P₁.n, by omega⟩
  let cutoff : Fin (P₁.n + P₂.n) → ℝ := fun i ↦
    if hi : i.val < P₁.n then P₁.cutoff ⟨i.val, hi⟩ else P₂.cutoff ⟨i.val - P₁.n, by omega⟩
  have hpts_last : pts ⟨P₁.n + P₂.n, Nat.lt_succ_self _⟩ = b := by
    by_cases h2 : P₂.n = 0
    · have hcb_eq : c = b := by
        have h0 := P₂.pts_zero
        have h1 := P₂.pts_last
        simp only [h2] at h1
        exact h0.symm.trans h1
      simp [pts, h2, P₁.pts_last, hcb_eq]
    · simp [pts, show ¬ (P₁.n + P₂.n ≤ P₁.n) by omega, P₂.pts_last]
  have hpts_cast_lt : ∀ i : Fin (P₁.n + P₂.n), (hi : i.val < P₁.n) →
      pts i.castSucc = P₁.pts ⟨i.val, Nat.lt_succ_of_lt hi⟩ := fun i hi ↦ by
    simp [pts, hi.le]
  have hpts_succ_lt : ∀ i : Fin (P₁.n + P₂.n), (hi : i.val < P₁.n) →
      pts i.succ = P₁.pts ⟨i.val + 1, Nat.succ_lt_succ hi⟩ := fun i hi ↦ by
    simp [pts, Nat.succ_le_of_lt hi]
  have hpts_cast_ge : ∀ i : Fin (P₁.n + P₂.n), (hi : ¬ i.val < P₁.n) →
      pts i.castSucc = P₂.pts ⟨i.val - P₁.n, by omega⟩ := fun i hi ↦ by
    rcases Nat.eq_or_lt_of_le (not_lt.mp hi) with heq | hgt
    · simp only [pts, Fin.val_castSucc, heq.symm.le, ↓reduceDIte]
      have h1 : (⟨i.val, Nat.lt_succ_of_le heq.symm.le⟩ : Fin (P₁.n + 1)) =
          ⟨P₁.n, Nat.lt_succ_self P₁.n⟩ := Fin.ext heq.symm
      have h2 : (⟨i.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = 0 :=
        Fin.ext (by dsimp; omega)
      rw [h1, h2, P₁.pts_last, P₂.pts_zero]
    · simp [pts, not_le_of_gt hgt]
  have hpts_succ_ge : ∀ i : Fin (P₁.n + P₂.n), (hi : ¬ i.val < P₁.n) →
      pts i.succ = P₂.pts ⟨i.val - P₁.n + 1, by omega⟩ := fun i hi ↦ by
    simp only [pts, Fin.val_succ, show ¬ (i.val + 1 ≤ P₁.n) by omega, ↓reduceDIte]
    exact congrArg P₂.pts (Fin.ext (by dsimp; omega))
  let P : SpectralFlowPartition A B a b :=
    { n := P₁.n + P₂.n, pts := pts, cutoff := cutoff,
      pts_zero := by simp [pts, P₁.pts_zero], pts_last := hpts_last,
      pts_mono := fun i ↦ by
        by_cases hi : i.val < P₁.n
        · rw [hpts_cast_lt i hi, hpts_succ_lt i hi]; exact P₁.pts_mono ⟨i.val, hi⟩
        · rw [hpts_cast_ge i hi, hpts_succ_ge i hi]; exact P₂.pts_mono ⟨i.val - P₁.n, by omega⟩,
      cutoff_pos := fun i ↦ by
        by_cases hi : i.val < P₁.n <;> simp [cutoff, hi, P₁.cutoff_pos, P₂.cutoff_pos],
      resolvent_pos := fun i s hs ↦ by
        by_cases hi : i.val < P₁.n
        · simp only [cutoff, hi, ↓reduceDIte]; rw [hpts_cast_lt i hi, hpts_succ_lt i hi] at hs
          exact P₁.resolvent_pos ⟨i.val, hi⟩ s hs
        · simp only [cutoff, hi, ↓reduceDIte]; rw [hpts_cast_ge i hi, hpts_succ_ge i hi] at hs
          exact P₂.resolvent_pos ⟨i.val - P₁.n, by omega⟩ s hs,
      resolvent_neg := fun i s hs ↦ by
        by_cases hi : i.val < P₁.n
        · simp only [cutoff, hi, ↓reduceDIte]; rw [hpts_cast_lt i hi, hpts_succ_lt i hi] at hs
          exact P₁.resolvent_neg ⟨i.val, hi⟩ s hs
        · simp only [cutoff, hi, ↓reduceDIte]; rw [hpts_cast_ge i hi, hpts_succ_ge i hi] at hs
          exact P₂.resolvent_neg ⟨i.val - P₁.n, by omega⟩ s hs }
  rw [spectralFlowOn_eq_flowSum hA hcomp hBcont hBsa P,
    spectralFlowOn_eq_flowSum hA hcomp (hBcont.mono hac_sub) (fun s hs ↦ hBsa s (hac_sub hs)) P₁,
    spectralFlowOn_eq_flowSum hA hcomp (hBcont.mono hcb_sub) (fun s hs ↦ hBsa s (hcb_sub hs)) P₂,
    P.flowSum_def, P₁.flowSum_def, P₂.flowSum_def, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Fin.castAdd P₂.n i).val < P₁.n := i.isLt
    change (((B (pts (Fin.castAdd P₂.n i).castSucc)).toLinearMap +ᵥ A).negSpectralCountBelow
        (cutoff (Fin.castAdd P₂.n i)) : ℤ) -
      (((B (pts (Fin.castAdd P₂.n i).succ)).toLinearMap +ᵥ A).negSpectralCountBelow
        (cutoff (Fin.castAdd P₂.n i)) : ℤ) = _
    rw [hpts_cast_lt _ hi, hpts_succ_lt _ hi]; simp only [cutoff, hi, ↓reduceDIte]; rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ¬ (Fin.natAdd P₁.n i).val < P₁.n := by simp
    change (((B (pts (Fin.natAdd P₁.n i).castSucc)).toLinearMap +ᵥ A).negSpectralCountBelow
        (cutoff (Fin.natAdd P₁.n i)) : ℤ) -
      (((B (pts (Fin.natAdd P₁.n i).succ)).toLinearMap +ᵥ A).negSpectralCountBelow
        (cutoff (Fin.natAdd P₁.n i)) : ℤ) = _
    rw [hpts_cast_ge _ hi, hpts_succ_ge _ hi]; simp only [cutoff, hi, ↓reduceDIte]
    rw [show (⟨(Fin.natAdd P₁.n i).val - P₁.n, by simp⟩ : Fin (P₂.n + 1)) = i.castSucc from
        Fin.ext (by simp),
      show (⟨(Fin.natAdd P₁.n i).val - P₁.n + 1, by simp⟩ : Fin (P₂.n + 1)) = i.succ from
        Fin.ext (by simp),
      show (⟨(Fin.natAdd P₁.n i).val - P₁.n, by simp⟩ : Fin P₂.n) = i from Fin.ext (by simp)]

/-- Spectral flow vanishes when `B` is constant on `[a, b]`. -/
theorem spectralFlowOn_const {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a ≤ b)
    (hBa : IsSelfAdjoint (B a)) (hconst : ∀ s ∈ Set.Icc a b, B s = B a) :
    A.spectralFlowOn B a b = 0 := by
  have hBcont : ContinuousOn B (Set.Icc a b) :=
    continuousOn_const.congr (fun s hs ↦ hconst s hs)
  have hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s) := fun s hs ↦ by
    rw [hconst s hs]; exact hBa
  obtain ⟨Λ, hΛpos, hpos, hneg⟩ := exists_mem_resolventSet_pos_neg_of_hasCompactResolvent
    (isSelfAdjoint_perturb_bounded hA hBa) (hasCompactResolvent_perturb_bounded hA hcomp)
  rw [spectralFlowOn_eq_single_cutoff hA hcomp hab hBcont hBsa hΛpos
    (fun s hs ↦ by rw [hconst s hs]; exact hpos)
    (fun s hs ↦ by rw [hconst s hs]; exact hneg),
    hconst b (Set.right_mem_Icc.mpr hab), sub_self]

/-- Spectral flow vanishes whenever `0` remains in the resolvent set of `(B s).toLinearMap +ᵥ A`
for every `s ∈ [a, b]`. -/
theorem spectralFlowOn_eq_zero_of_zero_mem_resolventSet {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a ≤ b)
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s))
    (h0 : ∀ s ∈ Set.Icc a b, (0 : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet) :
    A.spectralFlowOn B a b = 0 := by
  obtain ⟨P⟩ := exists_spectralFlowPartition hA hcomp hab hBcont hBsa
  rw [spectralFlowOn_eq_flowSum hA hcomp hBcont hBsa P, P.flowSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsub := P.subinterval_subset_Icc i
  have hplus : ∀ s ∈ Set.Icc (P.pts i.castSucc) (P.pts i.succ),
      (((-P.cutoff i / 2 + P.cutoff i / 2 : ℝ) : ℂ)) ∈
        ((B s).toLinearMap +ᵥ A).continuousResolventSet :=
    fun s hs ↦ by
      have heq : ((-P.cutoff i / 2 + P.cutoff i / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [heq]; exact h0 s (hsub hs)
  have hminus : ∀ s ∈ Set.Icc (P.pts i.castSucc) (P.pts i.succ),
      (((-P.cutoff i / 2 - P.cutoff i / 2 : ℝ) : ℂ)) ∈
        ((B s).toLinearMap +ᵥ A).continuousResolventSet :=
    fun s hs ↦ by
      have heq : ((-P.cutoff i / 2 - P.cutoff i / 2 : ℝ) : ℂ) = (-P.cutoff i : ℂ) := by
        push_cast; ring
      rw [heq]; exact P.resolvent_neg i s hs
  have hrank := finrank_rieszProjection_eq_on_Icc hA (P.pts_mono i) (hBcont.mono hsub)
    (fun s hs ↦ hBsa s (hsub hs)) (half_pos (P.cutoff_pos i)) hplus hminus
  have hu := negSpectralCountBelow_eq_finrank_rieszProjection_of_zero_mem_resolventSet
    (isSelfAdjoint_perturb_bounded hA (hBsa _ (hsub (Set.left_mem_Icc.mpr (P.pts_mono i)))))
    (hasCompactResolvent_perturb_bounded hA hcomp)
    (h0 _ (hsub (Set.left_mem_Icc.mpr (P.pts_mono i)))) (P.cutoff_pos i)
    (P.resolvent_pos i _ (Set.left_mem_Icc.mpr (P.pts_mono i)))
    (P.resolvent_neg i _ (Set.left_mem_Icc.mpr (P.pts_mono i)))
  have hv := negSpectralCountBelow_eq_finrank_rieszProjection_of_zero_mem_resolventSet
    (isSelfAdjoint_perturb_bounded hA (hBsa _ (hsub (Set.right_mem_Icc.mpr (P.pts_mono i)))))
    (hasCompactResolvent_perturb_bounded hA hcomp)
    (h0 _ (hsub (Set.right_mem_Icc.mpr (P.pts_mono i)))) (P.cutoff_pos i)
    (P.resolvent_pos i _ (Set.right_mem_Icc.mpr (P.pts_mono i)))
    (P.resolvent_neg i _ (Set.right_mem_Icc.mpr (P.pts_mono i)))
  rw [hu, hv, hrank, sub_self]

/-- Spectral flow on `[0, 1]` vanishes when `0` remains in the resolvent set along `[0, 1]`. -/
theorem spectralFlow_eq_zero_of_zero_mem_resolventSet {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H}
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ s ∈ Set.Icc 0 1, IsSelfAdjoint (B s))
    (h0 : ∀ s ∈ Set.Icc 0 1, (0 : ℂ) ∈ ((B s).toLinearMap +ᵥ A).continuousResolventSet) :
    A.spectralFlow B = 0 := by
  rw [spectralFlow_def]
  exact spectralFlowOn_eq_zero_of_zero_mem_resolventSet hA hcomp zero_le_one hBcont hBsa h0

/-- Small-perturbation vanishing on `[a, b]`: if `0 ∈ A.continuousResolventSet` and
`‖B t‖ * ‖A.resolvent 0‖ < 1` for all `t ∈ [a, b]`, then `A.spectralFlowOn B a b = 0`. -/
theorem spectralFlowOn_eq_zero_of_norm_mul_lt_one {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a ≤ b)
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s))
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet)
    (hlt : ∀ s ∈ Set.Icc a b, ‖B s‖ * ‖A.resolvent 0‖ < 1) :
    A.spectralFlowOn B a b = 0 :=
  spectralFlowOn_eq_zero_of_zero_mem_resolventSet hA hcomp hab hBcont hBsa fun s hs ↦
    mem_resolventSet_vadd_of_norm_mul_lt_one h0 (hlt s hs)

/-- Small-perturbation vanishing on `[0, 1]`. -/
theorem spectralFlow_eq_zero_of_norm_mul_lt_one {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H}
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ s ∈ Set.Icc 0 1, IsSelfAdjoint (B s))
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet)
    (hlt : ∀ s ∈ Set.Icc 0 1, ‖B s‖ * ‖A.resolvent 0‖ < 1) :
    A.spectralFlow B = 0 := by
  rw [spectralFlow_def]
  exact spectralFlowOn_eq_zero_of_norm_mul_lt_one hA hcomp zero_le_one hBcont hBsa h0 hlt

end CoreProperties

section EigenbasisFormula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma finset_card_sub_card_eq_sdiff {κ : Type*} [DecidableEq κ] (S T : Finset κ) :
    (S.card : ℤ) - (T.card : ℤ) = ((S \ T).card : ℤ) - ((T \ S).card : ℤ) := by
  have h1 : S.card = (S ∩ T).card + (S \ T).card := by
    rw [add_comm, Finset.card_sdiff_add_card_inter]
  have h2 : T.card = (S ∩ T).card + (T \ S).card := by
    rw [add_comm, Finset.inter_comm, Finset.card_sdiff_add_card_inter]
  omega

private lemma neg_cutoff_stay_iff {f : ℝ → ℝ} {u v Λ : ℝ} (huv : u ≤ v)
    (hf : ContinuousOn f (Set.Icc u v)) (hne : ∀ s ∈ Set.Icc u v, f s ≠ -Λ) :
    -Λ < f u ↔ -Λ < f v := by
  constructor <;> intro h <;> by_contra! hle
  · obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc' huv hf (⟨hle, h.le⟩ : -Λ ∈ Set.Icc (f v) (f u))
    exact hne s hs hseq
  · obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc huv hf (⟨hle, h.le⟩ : -Λ ∈ Set.Icc (f u) (f v))
    exact hne s hs hseq

private lemma negSpectralCountBelow_eq_finset_card {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {κ : Type*} (hb : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : hb k ∈ A.domain, A ⟨hb k, hk⟩ = (lam k : ℂ) • hb k)
    {Λ : ℝ} (hΛ : 0 < Λ) (hp : (Λ : ℂ) ∈ A.continuousResolventSet)
    (hn : (-Λ : ℂ) ∈ A.continuousResolventSet)
    (hfin : {k : κ | -Λ < lam k ∧ lam k < 0}.Finite) :
    A.negSpectralCountBelow Λ = hfin.toFinset.card := by
  classical
  rw [negSpectralCountBelow_eq_ncard hA hcomp hb lam heig hΛ hp hn, ← Set.ncard_coe_finset]
  congr 1; ext k; simp

omit [CompleteSpace H] in
private lemma finite_neg_interval {A : H →ₗ.[ℂ] H} (hcomp : A.HasCompactResolvent)
    {κ : Type*} (hb : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : hb k ∈ A.domain, A ⟨hb k, hk⟩ = (lam k : ℂ) • hb k) (Λ : ℝ) :
    {k : κ | -Λ < lam k ∧ lam k < 0}.Finite := by
  refine (hcomp.northcott_norm_of_orthonormal hb.orthonormal heig |>.finite_le Λ).subset
    fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs] at hk ⊢
  rw [abs_of_neg hk.2]; linarith [hk.1]

/-- Eigenbasis crossing formula on `[a, b]`: when `hb` is a fixed Hilbert basis diagonalizing
`(B t).toLinearMap +ᵥ A` with continuous eigenvalue curves `μ k t`, and only finitely many modes
cross `0` on `[a, b]`, `spectralFlowOn A B a b` equals the number of upward crossings from `< 0`
to `≥ 0` minus the number of downward crossings from `≥ 0` to `< 0`. -/
theorem spectralFlowOn_eq_ncard_of_eigenbasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a ≤ b)
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s))
    {κ : Type*} (hb : HilbertBasis κ ℂ H) (μ : κ → ℝ → ℝ)
    (hcont : ∀ k, ContinuousOn (μ k) (Set.Icc a b))
    (heig : ∀ t ∈ Set.Icc a b, ∀ k, ∃ hk : hb k ∈ ((B t).toLinearMap +ᵥ A).domain,
      ((B t).toLinearMap +ᵥ A) ⟨hb k, hk⟩ = (μ k t : ℂ) • hb k)
    (hfin : {k : κ | ∃ t ∈ Set.Icc a b, μ k t = 0}.Finite) :
    A.spectralFlowOn B a b =
      ({k : κ | μ k a < 0 ∧ 0 ≤ μ k b}.ncard : ℤ) -
        ({k : κ | 0 ≤ μ k a ∧ μ k b < 0}.ncard : ℤ) := by
  classical
  obtain ⟨P⟩ := exists_spectralFlowPartition hA hcomp hab hBcont hBsa
  let F : Finset κ := hfin.toFinset
  let negF : ℝ → Finset κ := fun s ↦ F.filter (fun k ↦ μ k s < 0)
  have hcell : ∀ i : Fin P.n,
      ((((B (P.pts i.castSucc)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ) -
        (((B (P.pts i.succ)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ)) =
      ((negF (P.pts i.castSucc)).card : ℤ) - ((negF (P.pts i.succ)).card : ℤ) := by
    intro i
    let u := P.pts i.castSucc
    let v := P.pts i.succ
    let Λ := P.cutoff i
    have huv : u ≤ v := P.pts_mono i
    have hsub : Set.Icc u v ⊆ Set.Icc a b := P.subinterval_subset_Icc i
    have hAu_sa := isSelfAdjoint_perturb_bounded hA (hBsa u (P.pts_mem_Icc i.castSucc))
    have hAv_sa := isSelfAdjoint_perturb_bounded hA (hBsa v (P.pts_mem_Icc i.succ))
    have hAu_comp := hasCompactResolvent_perturb_bounded hA hcomp (T := B u)
    have hAv_comp := hasCompactResolvent_perturb_bounded hA hcomp (T := B v)
    have hfin_u := finite_neg_interval hAu_comp hb (fun k ↦ μ k u)
      (heig u (P.pts_mem_Icc i.castSucc)) Λ
    have hfin_v := finite_neg_interval hAv_comp hb (fun k ↦ μ k v)
      (heig v (P.pts_mem_Icc i.succ)) Λ
    let Su : Finset κ := hfin_u.toFinset
    let Sv : Finset κ := hfin_v.toFinset
    have hSu_card : ((B u).toLinearMap +ᵥ A).negSpectralCountBelow Λ = Su.card :=
      negSpectralCountBelow_eq_finset_card hAu_sa hAu_comp hb (fun k ↦ μ k u)
        (heig u (P.pts_mem_Icc i.castSucc)) (P.cutoff_pos i)
        (P.resolvent_pos i u (Set.left_mem_Icc.mpr huv))
        (P.resolvent_neg i u (Set.left_mem_Icc.mpr huv)) hfin_u
    have hSv_card : ((B v).toLinearMap +ᵥ A).negSpectralCountBelow Λ = Sv.card :=
      negSpectralCountBelow_eq_finset_card hAv_sa hAv_comp hb (fun k ↦ μ k v)
        (heig v (P.pts_mem_Icc i.succ)) (P.cutoff_pos i)
        (P.resolvent_pos i v (Set.right_mem_Icc.mpr huv))
        (P.resolvent_neg i v (Set.right_mem_Icc.mpr huv)) hfin_v
    have hne_neg : ∀ k, ∀ s ∈ Set.Icc u v, μ k s ≠ -Λ := fun k s hs heq ↦ by
      obtain ⟨hk, hAk⟩ := heig s (hsub hs) k
      have h0 := eq_zero_of_apply_eq_smul (P.resolvent_neg i s hs) ⟨hb k, hk⟩
        (by simpa [heq] using hAk)
      exact hb.orthonormal.ne_zero k (congrArg Subtype.val h0)
    have hstay : ∀ k, -Λ < μ k u ↔ -Λ < μ k v := fun k ↦
      neg_cutoff_stay_iff huv ((hcont k).mono hsub) (hne_neg k)
    have hsdiff_uv : Su \ Sv = negF u \ negF v := by
      ext k; simp only [Finset.mem_sdiff, Su, Sv, negF, F, Set.Finite.mem_toFinset,
        Finset.mem_filter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        have hv0 : 0 ≤ μ k v := by by_contra! hlt; exact hnot ⟨(hstay k).mp h1, hlt⟩
        obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc huv ((hcont k).mono hsub) ⟨h2.le, hv0⟩
        exact ⟨⟨⟨t, hsub ht, ht0⟩, h2⟩, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hv0 hlt⟩
      · rintro ⟨⟨hkF, hku⟩, hnot⟩
        have hv0 : 0 ≤ μ k v := by by_contra! hlt; exact hnot ⟨hkF, hlt⟩
        have h1u : -Λ < μ k u := by
          by_contra! hle
          have hkv : μ k v < -Λ := by
            by_contra! hge
            exact hne_neg k _ (intermediate_value_Icc huv ((hcont k).mono hsub)
              (⟨hle, hge⟩ : -Λ ∈ Set.Icc (μ k u) (μ k v))).choose_spec.1
              (intermediate_value_Icc huv ((hcont k).mono hsub)
                (⟨hle, hge⟩ : -Λ ∈ Set.Icc (μ k u) (μ k v))).choose_spec.2
          linarith [P.cutoff_pos i]
        exact ⟨⟨h1u, hku⟩, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hv0 hlt⟩
    have hsdiff_vu : Sv \ Su = negF v \ negF u := by
      ext k; simp only [Finset.mem_sdiff, Su, Sv, negF, F, Set.Finite.mem_toFinset,
        Finset.mem_filter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnot⟩
        have hu0 : 0 ≤ μ k u := by by_contra! hlt; exact hnot ⟨(hstay k).mpr h1, hlt⟩
        obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' huv ((hcont k).mono hsub) ⟨h2.le, hu0⟩
        exact ⟨⟨⟨t, hsub ht, ht0⟩, h2⟩, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hu0 hlt⟩
      · rintro ⟨⟨hkF, hkv⟩, hnot⟩
        have hu0 : 0 ≤ μ k u := by by_contra! hlt; exact hnot ⟨hkF, hlt⟩
        have h1v : -Λ < μ k v := by
          by_contra! hle
          have hku : μ k u < -Λ := by
            by_contra! hge
            exact hne_neg k _ (intermediate_value_Icc' huv ((hcont k).mono hsub)
              (⟨hle, hge⟩ : -Λ ∈ Set.Icc (μ k v) (μ k u))).choose_spec.1
              (intermediate_value_Icc' huv ((hcont k).mono hsub)
                (⟨hle, hge⟩ : -Λ ∈ Set.Icc (μ k v) (μ k u))).choose_spec.2
          linarith [P.cutoff_pos i]
        exact ⟨⟨h1v, hkv⟩, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hu0 hlt⟩
    rw [hSu_card, hSv_card, finset_card_sub_card_eq_sdiff Su Sv, hsdiff_uv, hsdiff_vu,
      ← finset_card_sub_card_eq_sdiff (negF u) (negF v)]
  rw [spectralFlowOn_eq_flowSum hA hcomp hBcont hBsa P, P.flowSum_def]
  have hsum : ∑ i : Fin P.n,
      ((((B (P.pts i.castSucc)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ) -
        (((B (P.pts i.succ)).toLinearMap +ᵥ A).negSpectralCountBelow (P.cutoff i) : ℤ)) =
      ∑ i : Fin P.n,
        (((negF (P.pts i.castSucc)).card : ℤ) - ((negF (P.pts i.succ)).card : ℤ)) :=
    Finset.sum_congr rfl fun i _ ↦ hcell i
  rw [hsum, Fin.sum_univ_castSucc_sub_succ (fun k ↦ ((negF (P.pts k)).card : ℤ)),
    P.pts_zero, show Fin.last P.n = ⟨P.n, Nat.lt_succ_self P.n⟩ from rfl, P.pts_last,
    finset_card_sub_card_eq_sdiff (negF a) (negF b)]
  have hup : ((negF a \ negF b : Finset κ) : Set κ) = {k : κ | μ k a < 0 ∧ 0 ≤ μ k b} := by
    ext k; simp only [Finset.mem_coe, Finset.mem_sdiff, negF, F, Finset.mem_filter,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hkF, hka⟩, hnot⟩; exact ⟨hka, by by_contra! hkb; exact hnot ⟨hkF, hkb⟩⟩
    · rintro ⟨hka, hkb⟩
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hab (hcont k) ⟨hka.le, hkb⟩
      exact ⟨⟨⟨t, ht, ht0⟩, hka⟩, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hkb hlt⟩
  have hdn : ((negF b \ negF a : Finset κ) : Set κ) = {k : κ | 0 ≤ μ k a ∧ μ k b < 0} := by
    ext k; simp only [Finset.mem_coe, Finset.mem_sdiff, negF, F, Finset.mem_filter,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hkF, hkb⟩, hnot⟩; exact ⟨by by_contra! hka; exact hnot ⟨hkF, hka⟩, hkb⟩
    · rintro ⟨hka, hkb⟩
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hab (hcont k) ⟨hkb.le, hka⟩
      exact ⟨⟨⟨t, ht, ht0⟩, hkb⟩, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hka hlt⟩
  rw [← Set.ncard_coe_finset (negF a \ negF b), ← Set.ncard_coe_finset (negF b \ negF a),
    hup, hdn]

/-- Eigenbasis crossing formula on `[0, 1]`. -/
theorem spectralFlow_eq_ncard_of_eigenbasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H}
    (hBcont : ContinuousOn B (Set.Icc 0 1))
    (hBsa : ∀ s ∈ Set.Icc 0 1, IsSelfAdjoint (B s))
    {κ : Type*} (hb : HilbertBasis κ ℂ H) (μ : κ → ℝ → ℝ)
    (hcont : ∀ k, ContinuousOn (μ k) (Set.Icc 0 1))
    (heig : ∀ t ∈ Set.Icc 0 1, ∀ k, ∃ hk : hb k ∈ ((B t).toLinearMap +ᵥ A).domain,
      ((B t).toLinearMap +ᵥ A) ⟨hb k, hk⟩ = (μ k t : ℂ) • hb k)
    (hfin : {k : κ | ∃ t ∈ Set.Icc 0 1, μ k t = 0}.Finite) :
    A.spectralFlow B =
      ({k : κ | μ k 0 < 0 ∧ 0 ≤ μ k 1}.ncard : ℤ) -
        ({k : κ | 0 ≤ μ k 0 ∧ μ k 1 < 0}.ncard : ℤ) := by
  rw [spectralFlow_def]
  exact spectralFlowOn_eq_ncard_of_eigenbasis hA hcomp zero_le_one hBcont hBsa hb μ hcont heig hfin

/-- Eigenbasis crossing formula when `0` is not an eigenvalue at the endpoints `a` and `b`. -/
theorem spectralFlowOn_eq_ncard_of_eigenbasis_ne_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a ≤ b)
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s))
    {κ : Type*} (hb : HilbertBasis κ ℂ H) (μ : κ → ℝ → ℝ)
    (hcont : ∀ k, ContinuousOn (μ k) (Set.Icc a b))
    (heig : ∀ t ∈ Set.Icc a b, ∀ k, ∃ hk : hb k ∈ ((B t).toLinearMap +ᵥ A).domain,
      ((B t).toLinearMap +ᵥ A) ⟨hb k, hk⟩ = (μ k t : ℂ) • hb k)
    (hfin : {k : κ | ∃ t ∈ Set.Icc a b, μ k t = 0}.Finite)
    (hne : ∀ k, μ k a ≠ 0 ∧ μ k b ≠ 0) :
    A.spectralFlowOn B a b =
      ({k : κ | μ k a < 0 ∧ 0 < μ k b}.ncard : ℤ) -
        ({k : κ | 0 < μ k a ∧ μ k b < 0}.ncard : ℤ) := by
  rw [spectralFlowOn_eq_ncard_of_eigenbasis hA hcomp hab hBcont hBsa hb μ hcont heig hfin]
  congr 2
  · congr 1; ext k; exact and_congr_right fun _ ↦ (hne k).2.symm.le_iff_lt
  · congr 1; ext k; exact and_congr_left fun _ ↦ (hne k).1.symm.le_iff_lt

/-- Crossing-number upper bound: the absolute value of the spectral flow is bounded above by the
number of eigenmodes whose eigenvalue curve vanishes somewhere on `[a, b]`. -/
theorem abs_spectralFlowOn_le_ncard_crossing_of_eigenbasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {B : ℝ → H →L[ℂ] H} {a b : ℝ} (hab : a ≤ b)
    (hBcont : ContinuousOn B (Set.Icc a b))
    (hBsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (B s))
    {κ : Type*} (hb : HilbertBasis κ ℂ H) (μ : κ → ℝ → ℝ)
    (hcont : ∀ k, ContinuousOn (μ k) (Set.Icc a b))
    (heig : ∀ t ∈ Set.Icc a b, ∀ k, ∃ hk : hb k ∈ ((B t).toLinearMap +ᵥ A).domain,
      ((B t).toLinearMap +ᵥ A) ⟨hb k, hk⟩ = (μ k t : ℂ) • hb k)
    (hfin : {k : κ | ∃ t ∈ Set.Icc a b, μ k t = 0}.Finite) :
    |(A.spectralFlowOn B a b : ℝ)| ≤
      ({k : κ | ∃ t ∈ Set.Icc a b, μ k t = 0}.ncard : ℝ) := by
  rw [spectralFlowOn_eq_ncard_of_eigenbasis hA hcomp hab hBcont hBsa hb μ hcont heig hfin]
  let U : Set κ := {k : κ | μ k a < 0 ∧ 0 ≤ μ k b}
  let D : Set κ := {k : κ | 0 ≤ μ k a ∧ μ k b < 0}
  let Z : Set κ := {k : κ | ∃ t ∈ Set.Icc a b, μ k t = 0}
  have hUZ : U ⊆ Z := fun k ⟨h1, h2⟩ ↦ intermediate_value_Icc hab (hcont k) ⟨h1.le, h2⟩
  have hDZ : D ⊆ Z := fun k ⟨h1, h2⟩ ↦ intermediate_value_Icc' hab (hcont k) ⟨h2.le, h1⟩
  have hUD : Disjoint U D := Set.disjoint_left.mpr fun k ⟨h1, _⟩ ⟨h2, _⟩ ↦ not_lt_of_ge h2 h1
  have hle_ncard : U.ncard + D.ncard ≤ Z.ncard := by
    rw [← Set.ncard_union_eq hUD (hfin.subset hUZ) (hfin.subset hDZ)]
    exact Set.ncard_le_ncard (Set.union_subset hUZ hDZ) hfin
  have hle' : (U.ncard : ℝ) + (D.ncard : ℝ) ≤ (Z.ncard : ℝ) := by exact_mod_cast hle_ncard
  have hle_real :
      |((({k : κ | μ k a < 0 ∧ 0 ≤ μ k b}.ncard : ℤ) -
          ({k : κ | 0 ≤ μ k a ∧ μ k b < 0}.ncard : ℤ) : ℤ) : ℝ)| ≤
        (U.ncard : ℝ) + (D.ncard : ℝ) := by
    rw [abs_le]; push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) U.ncard, Nat.cast_nonneg (α := ℝ) D.ncard]
  exact hle_real.trans hle'

end EigenbasisFormula

section Witnesses

private lemma isSelfAdjoint_real_smul_rankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (r : ℝ) (v : E) :
    IsSelfAdjoint ((r : ℂ) • InnerProductSpace.rankOne ℂ v v) := by
  rw [isSelfAdjoint_iff_isSymmetric]; intro x y
  change ⟪((r : ℂ) • InnerProductSpace.rankOne ℂ v v) x, y⟫_ℂ =
    ⟪x, ((r : ℂ) • InnerProductSpace.rankOne ℂ v v) y⟫_ℂ
  simp only [_root_.smul_apply, InnerProductSpace.rankOne_apply,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_conj_symm x v]; ring

private lemma hasCompactResolvent_of_finiteDimensional_isSelfAdjoint {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
    {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A) : A.HasCompactResolvent := by
  have hz : Complex.I ∈ A.continuousResolventSet := hA.I_mem_continuousResolventSet
  exact HasCompactResolvent.of_isCompactOperator_resolvent hz
    (LinearMap.HasFiniteRange.isCompactOperator LinearMap.HasFiniteRange.of_finite_dom)

private noncomputable def fin2DiagPMap :
    EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  ((-1 : ℂ) • InnerProductSpace.rankOne ℂ (b 0) (b 0) +
    (1 : ℂ) • InnerProductSpace.rankOne ℂ (b 1) (b 1)).toLinearMap.toPMap ⊤

private lemma isSelfAdjoint_fin2DiagPMap : IsSelfAdjoint fin2DiagPMap := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have h0 : IsSelfAdjoint ((-1 : ℂ) • InnerProductSpace.rankOne ℂ (b 0) (b 0)) := by
    simpa using isSelfAdjoint_real_smul_rankOne (-1) (b 0)
  have h1 : IsSelfAdjoint ((1 : ℂ) • InnerProductSpace.rankOne ℂ (b 1) (b 1)) := by
    simpa using isSelfAdjoint_real_smul_rankOne 1 (b 1)
  exact LinearPMap.isSelfAdjoint_toPMap_top (h0.add h1)

private lemma fin2DiagPMap_vadd_eigen (c : ℝ) (k : Fin 2) :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ hk : b.toHilbertBasis k ∈
        (((c : ℂ) • InnerProductSpace.rankOne ℂ (b 0) (b 0)).toLinearMap +ᵥ
          fin2DiagPMap).domain,
      (((c : ℂ) • InnerProductSpace.rankOne ℂ (b 0) (b 0)).toLinearMap +ᵥ fin2DiagPMap)
        ⟨b.toHilbertBasis k, hk⟩ =
        (((if k = 0 then c - 1 else 1 : ℝ) : ℂ)) • b.toHilbertBasis k := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hdiag (v : EuclideanSpace ℂ (Fin 2)) :
      fin2DiagPMap ⟨v, trivial⟩ =
        (-1 : ℂ) • (⟪b 0, v⟫_ℂ • b 0) + (1 : ℂ) • (⟪b 1, v⟫_ℂ • b 1) := rfl
  refine ⟨trivial, ?_⟩
  rw [LinearPMap.vadd_apply, OrthonormalBasis.coe_toHilbertBasis]
  change (c : ℂ) • (⟪b 0, b k⟫_ℂ • b 0) + fin2DiagPMap ⟨b k, trivial⟩ = _
  rw [hdiag]
  fin_cases k
  · change (c : ℂ) • (⟪b 0, b 0⟫_ℂ • b 0) +
        ((-1 : ℂ) • (⟪b 0, b 0⟫_ℂ • b 0) + (1 : ℂ) • (⟪b 1, b 0⟫_ℂ • b 1)) =
      ((c - 1 : ℝ) : ℂ) • b 0
    simp [horth, sub_eq_add_neg, add_smul]
  · change (c : ℂ) • (⟪b 0, b 1⟫_ℂ • b 0) +
        ((-1 : ℂ) • (⟪b 0, b 1⟫_ℂ • b 0) + (1 : ℂ) • (⟪b 1, b 1⟫_ℂ • b 1)) = (1 : ℂ) • b 1
    simp [horth]

/-- Crossing witness on `EuclideanSpace ℂ (Fin 2)`: a diagonal base operator with eigenvalues
`-1, 1` perturbed by `t ↦ (2 * t) • P₀` has spectral flow `1`. -/
theorem exists_spectralFlow_fin2_eq_one :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (B : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsSelfAdjoint A ∧ A.HasCompactResolvent ∧ ContinuousOn B (Set.Icc 0 1) ∧
        (∀ s ∈ Set.Icc 0 1, IsSelfAdjoint (B s)) ∧ A.spectralFlow B = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let B : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun t ↦ ((2 * t : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (b 0) (b 0)
  have hA_sa := isSelfAdjoint_fin2DiagPMap
  have hA_comp := hasCompactResolvent_of_finiteDimensional_isSelfAdjoint hA_sa
  have hBcont : ContinuousOn B (Set.Icc 0 1) :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).smul
      continuous_const).continuousOn
  have hBsa : ∀ s ∈ Set.Icc 0 1, IsSelfAdjoint (B s) := fun s _ ↦
    isSelfAdjoint_real_smul_rankOne (2 * s) (b 0)
  let μ : Fin 2 → ℝ → ℝ := fun k t ↦ if k = 0 then 2 * t - 1 else 1
  have hcont : ∀ k, ContinuousOn (μ k) (Set.Icc 0 1) := fun k ↦ by
    fin_cases k
    · exact ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
    · exact continuousOn_const
  have hflow : fin2DiagPMap.spectralFlow B = 1 := by
    rw [spectralFlow_eq_ncard_of_eigenbasis hA_sa hA_comp hBcont hBsa b.toHilbertBasis μ hcont
      (fun t _ k ↦ fin2DiagPMap_vadd_eigen (2 * t) k) (Set.toFinite _)]
    have hup : {k : Fin 2 | μ k 0 < 0 ∧ 0 ≤ μ k 1} = {0} := by ext k; fin_cases k <;> simp [μ]
    have hdn : {k : Fin 2 | 0 ≤ μ k 0 ∧ μ k 1 < 0} = ∅ := by ext k; fin_cases k <;> simp [μ]
    rw [hup, hdn, Set.ncard_singleton, Set.ncard_empty]; norm_num
  exact ⟨fin2DiagPMap, B, hA_sa, hA_comp, hBcont, hBsa, hflow⟩

/-- Non-crossing witness on `EuclideanSpace ℂ (Fin 2)`: a non-constant perturbation
`t ↦ (t / 2) • P₀` of a diagonal operator with eigenvalues `-1, 1` keeps `0` in the resolvent
set on `[0, 1]` and has spectral flow `0`. -/
theorem exists_spectralFlow_fin2_eq_zero_nonconst :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (B : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsSelfAdjoint A ∧ A.HasCompactResolvent ∧ ContinuousOn B (Set.Icc 0 1) ∧
        (∀ s ∈ Set.Icc 0 1, IsSelfAdjoint (B s)) ∧ B 0 ≠ B 1 ∧ A.spectralFlow B = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let B : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun t ↦ ((t / 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (b 0) (b 0)
  have hA_sa := isSelfAdjoint_fin2DiagPMap
  have hA_comp := hasCompactResolvent_of_finiteDimensional_isSelfAdjoint hA_sa
  have hBcont : ContinuousOn B (Set.Icc 0 1) :=
    ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).smul
      continuous_const).continuousOn
  have hBsa : ∀ s ∈ Set.Icc 0 1, IsSelfAdjoint (B s) := fun s _ ↦
    isSelfAdjoint_real_smul_rankOne (s / 2) (b 0)
  have h00 : ⟪b 0, b 0⟫_ℂ = 1 := by simp
  have hB_ne : B 0 ≠ B 1 := fun heq ↦ by
    have h0 := congrArg (fun f ↦ f (b 0)) heq
    simp only [B, zero_div, Complex.ofReal_zero, zero_smul, _root_.zero_apply,
      _root_.smul_apply, InnerProductSpace.rankOne_apply, h00, one_smul] at h0
    exact (smul_ne_zero (by norm_num) (b.orthonormal.ne_zero 0) :
      ((1 / 2 : ℝ) : ℂ) • b 0 ≠ 0) h0.symm
  have h0 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (0 : ℂ) ∈ ((B s).toLinearMap +ᵥ fin2DiagPMap).continuousResolventSet := fun s hs ↦ by
    refine IsSelfAdjoint.mem_resolventSet_of_eigenbasis
      (isSelfAdjoint_perturb_bounded hA_sa (hBsa s hs)) b.toHilbertBasis
      (fun k ↦ if k = 0 then s / 2 - 1 else 1) (fun k ↦ fin2DiagPMap_vadd_eigen (s / 2) k)
      (c := 1 / 2) (by norm_num) fun k ↦ ?_
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    fin_cases k
    · split_ifs with hk
      · rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.2]
      · exact False.elim (hk rfl)
    · split_ifs with hk
      · exact absurd hk (by decide)
      · norm_num
  exact ⟨fin2DiagPMap, B, hA_sa, hA_comp, hBcont, hBsa, hB_ne,
    spectralFlow_eq_zero_of_zero_mem_resolventSet hA_sa hA_comp hBcont hBsa h0⟩

end Witnesses

end LinearPMap

end
