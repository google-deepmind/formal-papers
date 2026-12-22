/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.MusielakBrezisLieb
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.OrliczSobolev.Duality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Musielak--Orlicz Duality, Radon--Nikodym Riesz Representation, and Reflexivity

Bilinear duality, Radon--Nikodym representation of continuous linear functionals, reflexivity, and
weak sequential compactness for Musielak--Orlicz Banach spaces `MusielakOrliczSpace E Φ μ`:

1. **Duality pairing and unconditional injectivity**: the continuous bilinear pairing
   `MusielakOrliczSpace.dualityPairing` (`‖dualityPairing u v‖ ≤ 2 * ‖u‖ * ‖v‖`) and canonical map
   `MusielakOrliczSpace.dualityCLM: L^Φ(μ; E) →L[ℝ] StrongDual ℝ (L^{\tilde{Φ}}(μ; E))`, proved
   injective on any `σ`-finite measure space without scaling or finite-dimensionality assumptions
   (`MusielakOrliczSpace.dualityCLM_injective`).
2. **Radon--Nikodym Riesz representation**: under `[FiniteDimensional ℝ E]`, `[SigmaFinite μ]`, and
   uniform scaling bounds `(ℓ, m)` (`1 < ℓ ≤ m`), every continuous linear functional `Λ` on
   `L^{\tilde{Φ}}(μ; E)` is represented by a unique `u ∈ L^Φ(μ; E)` with `‖u‖ ≤ ‖Λ‖`
   (`MusielakOrliczSpace.exists_dualityCLM_eq`).
3. **Isometric congruence, reflexivity, and weak sequential compactness**: isometric equivalence
   under kernel equality (`MusielakOrliczSpace.congrEquiv`), surjectivity of the canonical double
   dual inclusion (`MusielakOrliczSpace.surjective_inclusionInDoubleDual`), and weak sequential
   compactness of norm-bounded sequences (`MusielakOrliczSpace.exists_subseq_weak_tendsto`).

tex` and standard
Musielak--Orlicz duality theory (Harjulehto--Hästö, Springer LNM 2236, 2019; Musielak, Springer LNM
1034, 1983):
* `MusielakOrliczSpace.dualityPairing`,
  `MusielakOrliczSpace.dualityCLM`, `MusielakOrliczSpace.congrEquiv`.
* `MusielakOrliczSpace.norm_dualityCLM_le`,
  `MusielakOrliczSpace.dualityCLM_injective`, `MusielakOrliczSpace.exists_dualityCLM_eq`.
* `MusielakOrliczSpace.surjective_inclusionInDoubleDual`,
  `MusielakOrliczSpace.exists_subseq_weak_tendsto`,
  `MusielakOrliczSpace.surjective_inclusionInDoubleDual_rpow_var`.

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory NormedSpace Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section DualityHelpers

private lemma memGenMusielakOrlicz_indicator {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) {f : X → E} (hf : MemGenMusielakOrlicz Φ f μ) :
    MemGenMusielakOrlicz Φ (s.indicator f) μ :=
  ⟨hf.1.indicator hs, (eMusielakLuxemburgNorm_mono_ae hΦ (Eventually.of_forall fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx])).trans_lt hf.2⟩

private lemma measurable_finset_sup' {X : Type*} [MeasurableSpace X] {f : ℕ → X → ℝ}
    (hf : ∀ j, Measurable (f j)) (s : Finset ℕ) (hs : s.Nonempty) :
    Measurable fun x ↦ s.sup' hs (fun j ↦ f j x) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a
    · simp_rw [Finset.sup'_cons ht]; exact (hf a).sup (ih ht)

private def ratNonnegSeq (n : ℕ) : ℝ := ((Nat.unpair n).1 : ℝ) / ((Nat.unpair n).2 + 1 : ℝ)

private lemma ratNonnegSeq_nonneg (n : ℕ) : 0 ≤ ratNonnegSeq n := by
  dsimp [ratNonnegSeq]; positivity

private lemma iSup_ratNonnegSeq_sub_nComplement {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {y : ℝ}
    (hy : 0 ≤ y) :
    (⨆ N : ℕ, ENNReal.ofReal
      ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
        fun j ↦ y * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j))) = ENNReal.ofReal (Φ y) := by
  let M : ℕ → ℝ := fun N ↦ (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    fun j ↦ y * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j)
  have hle : (⨆ N : ℕ, ENNReal.ofReal (M N)) ≤ ENNReal.ofReal (Φ y) := iSup_le fun N ↦
    ENNReal.ofReal_le_ofReal (Finset.sup'_le _ _ fun j _ ↦ by
      have h := abs_mul_le_add_nComplement hΦ y (ratNonnegSeq j)
      rw [abs_mul, abs_of_nonneg hy, abs_of_nonneg (ratNonnegSeq_nonneg j)] at h; linarith)
  refine le_antisymm hle ?_
  have hne : (⨆ N : ℕ, ENNReal.ofReal (M N)) ≠ ∞ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  rw [ENNReal.ofReal_le_iff_le_toReal hne, ← hΦ.nComplement_nComplement, nComplement_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.nComplement.map_zero]⟩ fun _ ⟨s, hs, h⟩ ↦ ?_
  subst h; rw [abs_of_nonneg hy]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : Continuous (fun t : ℝ ↦ y * t - nComplement Φ t) :=
    (continuous_const.mul continuous_id).sub hΦ.nComplement.continuous
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := s)) ε hε
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < s + δ by linarith)
  have hq_nn : 0 ≤ q := Rat.cast_nonneg.1 (hs.trans hq1.le)
  let j : ℕ := Nat.pair q.num.toNat (q.den - 1)
  have hqj : ratNonnegSeq j = (q : ℝ) := by
    dsimp [ratNonnegSeq, j]; rw [Nat.unpair_pair, Rat.cast_def]
    rw [show (q.num.toNat : ℝ) = (q.num : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq_nn),
      show ((q.den - 1 : ℕ) : ℝ) + 1 = (q.den : ℝ) by exact_mod_cast Nat.sub_add_cancel q.pos]
  have hdist : dist (ratNonnegSeq j) s < δ := by
    rw [hqj, Real.dist_eq, abs_of_pos (sub_pos.2 hq1)]; linarith
  have hval := hδ_ball hdist; rw [Real.dist_eq, abs_lt] at hval
  have hMj : y * ratNonnegSeq j - nComplement Φ (ratNonnegSeq j) ≤ M j :=
    Finset.le_sup' (fun k ↦ y * ratNonnegSeq k - nComplement Φ (ratNonnegSeq k))
      (Finset.mem_range.2 (Nat.lt_succ_self j))
  have hM_le : M j ≤ (⨆ N : ℕ, ENNReal.ofReal (M N)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne).1 (le_iSup (fun N ↦ ENNReal.ofReal (M N)) j)
  linarith

private def dualTestFun {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : X → ℝ → ℝ) (u : X → E) (R : ℝ) : ℕ → X → E
  | 0, _ => 0
  | N + 1, x =>
    let Mprev := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
      fun j ↦ (‖u x‖ / R) * ratNonnegSeq j - genComplement Φ x (ratNonnegSeq j)
    let cur := (‖u x‖ / R) * ratNonnegSeq (N + 1) - genComplement Φ x (ratNonnegSeq (N + 1))
    if Mprev < cur then (ratNonnegSeq (N + 1) / ‖u x‖) • u x else dualTestFun Φ u R N x

private lemma stronglyMeasurable_dualTestFun {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {u : X → E} (hu : StronglyMeasurable u) (R : ℝ) (N : ℕ) :
    StronglyMeasurable (dualTestFun Φ u R N) := by
  induction N with
  | zero => exact stronglyMeasurable_const
  | succ N ih =>
    have hm_j : ∀ j, Measurable fun x ↦
        (‖u x‖ / R) * ratNonnegSeq j - genComplement Φ x (ratNonnegSeq j) := fun j ↦
      ((hu.norm.measurable.div_const R).mul_const _).sub
        (hΦ.genComplement.measurable_eval (ratNonnegSeq j))
    exact StronglyMeasurable.ite
      (measurableSet_lt (measurable_finset_sup' hm_j _ _) (hm_j (N + 1)))
      (((measurable_const.div hu.norm.measurable).stronglyMeasurable).smul hu) ih

private lemma norm_dualTestFun_le {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : X → ℝ → ℝ) (u : X → E) (R : ℝ) (N : ℕ) (x : X) :
    ‖dualTestFun Φ u R N x‖ ≤ ∑ j ∈ Finset.range (N + 1), ratNonnegSeq j := by
  induction N with
  | zero => simp [dualTestFun, ratNonnegSeq]
  | succ N ih =>
    simp only [dualTestFun]; split_ifs with hlt
    · have hle : ‖(ratNonnegSeq (N + 1) / ‖u x‖) • u x‖ ≤ ratNonnegSeq (N + 1) := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ratNonnegSeq_nonneg _) (norm_nonneg _))]
        rcases eq_or_ne ‖u x‖ 0 with h0 | h0
        · simp [h0, ratNonnegSeq_nonneg]
        · rw [div_mul_cancel₀ _ h0]
      exact hle.trans (Finset.single_le_sum (fun j _ ↦ ratNonnegSeq_nonneg j)
        (Finset.mem_range.2 (Nat.lt_succ_self _)))
    · exact ih.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        fun j _ _ ↦ ratNonnegSeq_nonneg j)

private lemma inner_sub_nComplement_dualTestFun {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {u : X → E} {R : ℝ} (hR : 0 < R) (N : ℕ) (x : X) :
    ⟪R⁻¹ • u x, dualTestFun Φ u R N x⟫ - genComplement Φ x ‖dualTestFun Φ u R N x‖ =
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
        fun j ↦ (‖u x‖ / R) * ratNonnegSeq j - genComplement Φ x (ratNonnegSeq j) := by
  induction N with
  | zero =>
    simp [dualTestFun, ratNonnegSeq, genComplement_apply, (hΦ.isNFunction x).nComplement.map_zero]
  | succ N ih =>
    let f : ℕ → ℝ := fun j ↦ (‖u x‖ / R) * ratNonnegSeq j - genComplement Φ x (ratNonnegSeq j)
    have hsup_eq : (Finset.range (N + 2)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ f =
        max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ f)
          (f (N + 1)) := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) (max_le
        (Finset.sup'_mono _ (Finset.range_mono (Nat.le_succ _)) _)
        (Finset.le_sup' f (Finset.mem_range.2 (Nat.lt_succ_self _))))
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hj) with hlt | rfl
      · exact (Finset.le_sup' f (Finset.mem_range.2 hlt)).trans (le_max_left _ _)
      · exact le_max_right _ _
    change ⟪R⁻¹ • u x, dualTestFun Φ u R (N + 1) x⟫ -
        genComplement Φ x ‖dualTestFun Φ u R (N + 1) x‖ =
      (Finset.range (N + 2)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ f
    rw [hsup_eq]; simp only [dualTestFun]; split_ifs with hlt
    · have hu0 : ‖u x‖ ≠ 0 := fun h0 ↦ by
        have hge0 : (0 : ℝ) ≤
            (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ f := by
          simpa [f, ratNonnegSeq, genComplement_apply,
            (hΦ.isNFunction x).nComplement.map_zero] using
            Finset.le_sup' f (Finset.mem_range.2 (Nat.succ_pos N))
        have hcur : f (N + 1) ≤ 0 := by
          dsimp [f]; rw [h0, zero_div, zero_mul, zero_sub]
          linarith [(hΦ.isNFunction x).nComplement.nonneg (ratNonnegSeq (N + 1))]
        exact (not_lt_of_ge (hcur.trans hge0)) hlt
      rw [show ‖(ratNonnegSeq (N + 1) / ‖u x‖) • u x‖ = ratNonnegSeq (N + 1) by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (ratNonnegSeq_nonneg _) (norm_nonneg _)),
            div_mul_cancel₀ _ hu0],
        show ⟪R⁻¹ • u x, (ratNonnegSeq (N + 1) / ‖u x‖) • u x⟫ =
            (‖u x‖ / R) * ratNonnegSeq (N + 1) by
          rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
          simp only [RCLike.conj_to_real]; field_simp [hu0, hR.ne'],
        max_eq_right hlt.le]
    · rw [ih, max_eq_left (not_lt.1 hlt)]

private lemma dual_lintegral_bound_of_exhaustion {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ)
    {μ : Measure X} {u : X → E} (hu : StronglyMeasurable u) {R : ℝ≥0} (hR : 0 < R)
    {C : ℝ≥0∞} (A : ℕ → ℕ → Set X) (C_bd : ℕ → ℕ → ℝ)
    (hA_meas : ∀ N k, MeasurableSet (A N k))
    (hA_fin : ∀ N k, μ (A N k) ≠ ∞)
    (hA_mono : ∀ N, Monotone (A N))
    (hA_union : ∀ N, (⋃ k, A N k) = Set.univ)
    (hA_bd : ∀ N k, ∀ x ∈ A N k,
      genComplement Φ x ‖dualTestFun Φ u (R : ℝ) N x‖ ≤ C_bd N k)
    (hint : ∀ N k, Integrable (fun x ↦
      ⟪u x, (A N k).indicator (dualTestFun Φ u (R : ℝ) N) x⟫) μ)
    (hbound : ∀ N k,
      ENNReal.ofReal
        ((∫ x, ⟪u x, (A N k).indicator (dualTestFun Φ u (R : ℝ) N) x⟫ ∂μ) / (R : ℝ) -
          ∫ x in A N k,
            genComplement Φ x ‖(A N k).indicator (dualTestFun Φ u (R : ℝ) N) x‖ ∂μ) ≤ C) :
    ∫⁻ x, ENNReal.ofReal (Φ x (‖u x‖ / (R : ℝ))) ∂μ ≤ C := by
  have hR_pos : 0 < (R : ℝ) := NNReal.coe_pos.2 hR
  let M : ℕ → X → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
      fun j ↦ (‖u x‖ / (R : ℝ)) * ratNonnegSeq j - genComplement Φ x (ratNonnegSeq j)
  have hM_nn : ∀ N x, 0 ≤ M N x := fun N x ↦ by
    simpa [M, ratNonnegSeq, genComplement_apply, (hΦ.isNFunction x).nComplement.map_zero] using
      Finset.le_sup'
        (fun j ↦ (‖u x‖ / (R : ℝ)) * ratNonnegSeq j - genComplement Φ x (ratNonnegSeq j))
        (Finset.mem_range.2 (Nat.succ_pos N))
  have hM_meas : ∀ N, Measurable (M N) := fun N ↦
    measurable_finset_sup' (fun j ↦ ((hu.norm.measurable.div_const (R : ℝ)).mul_const _).sub
      (hΦ.genComplement.measurable_eval _)) _ _
  have hN_le : ∀ N, ∫⁻ x, ENNReal.ofReal (M N x) ∂μ ≤ C := fun N ↦ by
    have hk_le : ∀ k, ∫⁻ x in A N k, ENNReal.ofReal (M N x) ∂μ ≤ C := fun k ↦ by
      let v : X → E := (A N k).indicator (dualTestFun Φ u (R : ℝ) N)
      have hv_sm : StronglyMeasurable v :=
        (stronglyMeasurable_dualTestFun hΦ hu (R : ℝ) N).indicator (hA_meas N k)
      have hcomp_on : IntegrableOn (fun x ↦ genComplement Φ x ‖v x‖) (A N k) μ :=
        IntegrableOn.of_bound (hA_fin N k).lt_top
          (hΦ.genComplement.aestronglyMeasurable_comp hv_sm.aestronglyMeasurable.norm)
          (C_bd N k) (ae_restrict_of_forall_mem (hA_meas N k) fun x hx ↦ by
            rw [Real.norm_of_nonneg ((hΦ.genComplement.isNFunction x).nonneg _)]
            simpa [v, indicator_of_mem hx] using hA_bd N k x hx)
      have hM_eq : ∀ x ∈ A N k,
          M N x = ⟪u x, v x⟫ / (R : ℝ) - genComplement Φ x ‖v x‖ := fun x hx ↦ by
        have hvx : v x = dualTestFun Φ u (R : ℝ) N x := indicator_of_mem hx _
        change (Finset.range (N + 1)).sup' _ _ = _
        rw [← inner_sub_nComplement_dualTestFun hΦ hR_pos N x, hvx, real_inner_smul_left]
        ring
      have hinner_supp : ∫ x, ⟪u x, v x⟫ ∂μ = ∫ x in A N k, ⟪u x, v x⟫ ∂μ := by
        rw [← integral_indicator (hA_meas N k)]
        congr 1; ext x; by_cases hx : x ∈ A N k
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          change ⟪u x, (A N k).indicator _ x⟫ = 0; rw [indicator_of_notMem hx, inner_zero_right]
      have hdiff_int : IntegrableOn (M N) (A N k) μ :=
        (((hint N k).div_const (R : ℝ)).integrableOn.sub hcomp_on).congr_fun
          (fun x hx ↦ (hM_eq x hx).symm) (hA_meas N k)
      rw [← ofReal_integral_eq_lintegral_ofReal hdiff_int (Eventually.of_forall fun x ↦ hM_nn N x),
        setIntegral_congr_fun (hA_meas N k) hM_eq,
        integral_sub ((hint N k).div_const (R : ℝ)).integrableOn hcomp_on, integral_div,
        ← hinner_supp]
      exact hbound N k
    let fn : ℕ → X → ℝ≥0∞ := fun k ↦ (A N k).indicator (fun y ↦ ENNReal.ofReal (M N y))
    have hunion : ∫⁻ x, ENNReal.ofReal (M N x) ∂μ = ∫⁻ x, ⨆ k, fn k x ∂μ :=
      lintegral_congr fun x ↦ by
        obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 ((hA_union N).symm ▸ mem_univ x)
        exact le_antisymm ((indicator_of_mem hk₀ _).symm.trans_le (le_iSup (fun k ↦ fn k x) k₀))
          (iSup_le fun _ ↦ indicator_le_self _ _ x)
    rw [hunion, lintegral_iSup (f := fn)
      (fun k ↦ (hM_meas N).ennreal_ofReal.indicator (hA_meas N k))
      (fun k₁ k₂ hk x ↦ indicator_le_indicator_of_subset (hA_mono N hk) (fun _ ↦ zero_le) x)]
    exact iSup_le fun k ↦ (lintegral_indicator (hA_meas N k) _).symm ▸ hk_le k
  have hcongr : ∫⁻ x, ENNReal.ofReal (Φ x (‖u x‖ / (R : ℝ))) ∂μ =
      ∫⁻ x, ⨆ N, ENNReal.ofReal (M N x) ∂μ := lintegral_congr fun x ↦
    (iSup_ratNonnegSeq_sub_nComplement (hΦ.isNFunction x)
      (div_nonneg (norm_nonneg _) hR_pos.le)).symm
  rw [hcongr, lintegral_iSup (fun N ↦ (hM_meas N).ennreal_ofReal)
    (fun N₁ N₂ hN x ↦ ENNReal.ofReal_le_ofReal
      (Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hN 1)) _))]
  exact iSup_le hN_le

end DualityHelpers

/-! ### 1. Duality Pairing and Unconditional Injectivity -/

section PairingAndInjectivity
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X}

/-- The continuous bilinear **Musielak--Orlicz duality pairing**
`dualityPairing u v = ∫ x, ⟪u x, v x⟫ ∂μ` between `L^Φ(μ; E)` and `L^{\tilde{Φ}}(μ; E)`. -/
def MusielakOrliczSpace.dualityPairing :
    MusielakOrliczSpace E Φ μ →L[ℝ] MusielakOrliczSpace E (genComplement Φ) μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ x, ⟪u x, v x⟫ ∂μ
          map_add' := fun v₁ v₂ ↦
            (integral_congr_ae <| (MusielakOrliczSpace.coeFn_add v₁ v₂).mono
              fun x hx ↦ by
                change ⟪u x, (v₁ + v₂) x⟫ = _; rw [hx, Pi.add_apply, inner_add_right]).trans
              (integral_add (MusielakOrliczSpace.integrable_inner u v₁)
                (MusielakOrliczSpace.integrable_inner u v₂))
          map_smul' := fun c v ↦ by
            simpa using (integral_congr_ae <| (MusielakOrliczSpace.coeFn_smul c v).mono
              fun x hx ↦ by
                change ⟪u x, (c • v) x⟫ = _; rw [hx, Pi.smul_apply, real_inner_smul_right]).trans
              (integral_const_mul c _) }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        exact (integral_congr_ae <| (MusielakOrliczSpace.coeFn_add u₁ u₂).mono fun x hx ↦ by
          change ⟪(u₁ + u₂) x, v x⟫ = _; rw [hx, Pi.add_apply, inner_add_left]).trans
          (integral_add (MusielakOrliczSpace.integrable_inner u₁ v)
            (MusielakOrliczSpace.integrable_inner u₂ v))
      map_smul' := fun c u ↦ by
        ext v
        exact (integral_congr_ae <| (MusielakOrliczSpace.coeFn_smul c u).mono fun x hx ↦ by
          change ⟪(c • u) x, v x⟫ = _; rw [hx, Pi.smul_apply, real_inner_smul_left]).trans
          (integral_const_mul c _) }
    2 fun u v ↦ MusielakOrliczSpace.abs_integral_inner_le u v

@[simp, grind =] theorem MusielakOrliczSpace.dualityPairing_apply
    (u : MusielakOrliczSpace E Φ μ) (v : MusielakOrliczSpace E (genComplement Φ) μ) :
    MusielakOrliczSpace.dualityPairing u v = ∫ x, ⟪u x, v x⟫ ∂μ := rfl

/-- The canonical linear embedding `L^Φ(μ; E) →L[ℝ] (L^{\tilde{Φ}}(μ; E))*`. -/
def MusielakOrliczSpace.dualityCLM :
    MusielakOrliczSpace E Φ μ →L[ℝ]
      StrongDual ℝ (MusielakOrliczSpace E (genComplement Φ) μ) :=
  MusielakOrliczSpace.dualityPairing

@[simp, grind =] theorem MusielakOrliczSpace.dualityCLM_apply
    (u : MusielakOrliczSpace E Φ μ) (v : MusielakOrliczSpace E (genComplement Φ) μ) :
    MusielakOrliczSpace.dualityCLM u v = ∫ x, ⟪u x, v x⟫ ∂μ := rfl

/-- Operator norm bound `‖dualityCLM u‖ ≤ 2 * ‖u‖`. -/
theorem MusielakOrliczSpace.norm_dualityCLM_le (u : MusielakOrliczSpace E Φ μ) :
    ‖MusielakOrliczSpace.dualityCLM u‖ ≤ 2 * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    MusielakOrliczSpace.abs_integral_inner_le u v

/-- **Unconditional injectivity of `dualityCLM`** on any `σ`-finite measure space (without
scaling bounds or finite-dimensionality). -/
theorem MusielakOrliczSpace.dualityCLM_injective [SigmaFinite μ] :
    Function.Injective (MusielakOrliczSpace.dualityCLM (X := X) (E := E) (Φ := Φ) (μ := μ)) := by
  intro u₁ u₂ h; suffices h0 : u₁ - u₂ = 0 from sub_eq_zero.1 h0
  set u := u₁ - u₂
  have hpair0 : ∀ v : MusielakOrliczSpace E (genComplement Φ) μ, ∫ x, ⟪u x, v x⟫ ∂μ = 0 :=
    fun v ↦ by
      have hv := DFunLike.congr_fun h v
      simp only [MusielakOrliczSpace.dualityCLM_apply] at hv
      rw [integral_congr_ae ((MusielakOrliczSpace.coeFn_sub u₁ u₂).mono fun x hx ↦ by
          change ⟪(u₁ - u₂) x, v x⟫ = _; rw [hx, Pi.sub_apply, inner_sub_left]),
        integral_sub (MusielakOrliczSpace.integrable_inner u₁ v)
          (MusielakOrliczSpace.integrable_inner u₂ v),
        hv, sub_self]
  let B : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range (N + 1), ratNonnegSeq j
  have hB_nn : ∀ N, 0 ≤ B N := fun N ↦ Finset.sum_nonneg fun j _ ↦ ratNonnegSeq_nonneg j
  let A : ℕ → ℕ → Set X := fun N k ↦
    spanningSets μ k ∩ {x | genComplement Φ x (B N) ≤ (k : ℝ) + 1}
  have hA_meas : ∀ N k, MeasurableSet (A N k) := fun N k ↦
    (measurableSet_spanningSets μ k).inter
      (measurableSet_le (hΦ.out.genComplement.measurable_eval (B N)) measurable_const)
  have hA_fin : ∀ N k, μ (A N k) ≠ ∞ := fun N k ↦
    ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ k)).ne
  have hA_mono : ∀ N, Monotone (A N) := fun N j k hjk x ⟨hxj, hxbd⟩ ↦
    ⟨monotone_spanningSets μ hjk hxj, Set.mem_ofPred.2 <| by
      have hj_le : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
      linarith [Set.mem_ofPred.1 hxbd]⟩
  have hA_union : ∀ N, (⋃ k, A N k) = Set.univ := fun N ↦
    eq_univ_iff_forall.2 fun x ↦ mem_iUnion.2 <| by
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      let k := max k₀ (Nat.ceil (genComplement Φ x (B N)))
      refine ⟨k, monotone_spanningSets μ (le_max_left _ _) hk₀, Set.mem_ofPred.2 ?_⟩
      have h1 : genComplement Φ x (B N) ≤ (Nat.ceil (genComplement Φ x (B N)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (genComplement Φ x (B N)) : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.2 (le_max_right _ _)
      linarith
  have hle : ∀ ε : ℝ≥0, 0 < ε → eMusielakLuxemburgNorm Φ u μ ≤ (ε : ℝ≥0∞) := by
    intro ε hε
    rw [eMusielakLuxemburgNorm_le_coe_iff hΦ.out (MusielakOrliczSpace.aestronglyMeasurable u) hε]
    have hv_mem : ∀ k N, MemGenMusielakOrlicz (genComplement Φ)
        ((A N k).indicator (dualTestFun Φ u (ε : ℝ) N)) μ := fun k N ↦
      MemGenMusielakOrlicz.of_bdd_support hΦ.out.genComplement
        ((stronglyMeasurable_dualTestFun hΦ.out (MusielakOrliczSpace.stronglyMeasurable u)
          (ε : ℝ) N).indicator (hA_meas N k)).aestronglyMeasurable
        (hA_meas N k) (hA_fin N k) (M := B N) (C := (k : ℝ) + 1)
        (fun x hx ↦ by
          rw [indicator_of_mem hx]; exact norm_dualTestFun_le Φ u (ε : ℝ) N x)
        (fun x hx ↦ indicator_of_notMem hx _) (fun x hx ↦ Set.mem_ofPred.1 hx.2)
    refine dual_lintegral_bound_of_exhaustion hΦ.out
      (MusielakOrliczSpace.stronglyMeasurable u) hε A (fun _ k ↦ (k : ℝ) + 1)
      hA_meas hA_fin hA_mono hA_union
      (fun N k x hx ↦ ((hΦ.out.genComplement.isNFunction x).strictMonoOn_Ici.monotoneOn
        (norm_nonneg _) (hB_nn N) (norm_dualTestFun_le Φ u (ε : ℝ) N x)).trans
        (Set.mem_ofPred.1 hx.2))
      (fun N k ↦ (MusielakOrliczSpace.integrable_inner u
          ((hv_mem k N).toMusielakOrliczSpace _)).congr
        ((MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hv_mem k N)).mono fun x hx ↦
          congrArg (⟪u x, ·⟫) hx))
      (fun N k ↦ ?_)
    have hi0 :
        ∫ x, ⟪u x, (A N k).indicator (dualTestFun Φ u (ε : ℝ) N) x⟫ ∂μ = 0 := by
      rw [← hpair0 ((hv_mem k N).toMusielakOrliczSpace _)]
      exact integral_congr_ae
        ((MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hv_mem k N)).symm.mono fun x hx ↦
          congrArg (⟪u x, ·⟫) hx)
    rw [hi0, zero_div, zero_sub, ENNReal.ofReal_of_nonpos
      (neg_nonpos.2 (integral_nonneg fun x ↦ (hΦ.out.genComplement.isNFunction x).nonneg _))]
    exact zero_le_one
  have he0 : eMusielakLuxemburgNorm Φ u μ = 0 :=
    nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      rw [zero_add]; exact hle ε hε
  exact MusielakOrliczSpace.eq_zero_iff_ae_eq_zero.2
    ((eMusielakLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.out
      (MusielakOrliczSpace.aestronglyMeasurable u)).1 he0)

end PairingAndInjectivity

/-! ### 2. Radon--Nikodym Riesz Representation -/

section RieszRepresentation
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X}

private def dualSignedMeasure (Λ : StrongDual ℝ (MusielakOrliczSpace E (genComplement Φ) μ))
    {S : Set X} (hS : MeasurableSet S) (hμS : μ S ≠ ∞)
    (hbd_c : ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, ∀ x ∈ S, genComplement Φ x M ≤ C) (e : E) :
    SignedMeasure X := by
  classical
  let C_e : ℝ := (hbd_c ‖e‖ (norm_nonneg e)).choose
  have hC_e : ∀ x ∈ S, genComplement Φ x ‖e‖ ≤ C_e :=
    (hbd_c ‖e‖ (norm_nonneg e)).choose_spec
  let indB (B : Set X) (hB : MeasurableSet B) (hμB : μ B ≠ ∞)
      (hBS : B ⊆ S) : MusielakOrliczSpace E (genComplement Φ) μ :=
    MusielakOrliczSpace.indicatorConstOfBdd hB hμB e ⟨C_e, fun x hx ↦ hC_e x (hBS hx)⟩
  refine
    { measureOf' := fun B ↦ if hB : MeasurableSet B then
        Λ (indB (B ∩ S) (hB.inter hS)
          (ne_top_of_le_ne_top hμS (measure_mono inter_subset_right)) inter_subset_right) else 0
      empty' := by
        simp only [MeasurableSet.empty, ↓reduceDIte, empty_inter]
        have hz : indB ∅ MeasurableSet.empty (by simp) (empty_subset S) = 0 :=
          MusielakOrliczSpace.eq_zero_iff_ae_eq_zero.2 <|
            (MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := genComplement Φ)
              MeasurableSet.empty (by simp) e
              ⟨C_e, fun x hx ↦ hC_e x (empty_subset S hx)⟩).mono fun x hx ↦ by
              rw [hx, indicator_empty]; rfl
        rw [hz, map_zero]
      not_measurable' := fun _ hB ↦ dite_eq_right hB
      m_iUnion' := fun f hf hdisj ↦ ?_ }
  simp only [MeasurableSet.iUnion hf, ↓reduceDIte, hf, HasSum,
    SummationFilter.unconditional_filter]
  let T : Set X := (⋃ j, f j) ∩ S
  have hT_meas : MeasurableSet T := (MeasurableSet.iUnion hf).inter hS
  have hT_fin : μ T ≠ ∞ := ne_top_of_le_ne_top hμS (measure_mono inter_subset_right)
  let rem (s : Finset ℕ) : Set X := T \ (⋃ j ∈ s, f j ∩ S)
  have hrem_meas : ∀ s : Finset ℕ, MeasurableSet (rem s) := fun s ↦
    hT_meas.diff (Finset.measurableSet_biUnion s fun j _ ↦ (hf j).inter hS)
  have hrem_fin : ∀ s : Finset ℕ, μ (rem s) ≠ ∞ := fun s ↦
    ne_top_of_le_ne_top hT_fin (measure_mono sdiff_subset)
  have hsub : ∀ s : Finset ℕ, (⋃ j ∈ s, f j ∩ S) ⊆ T := fun s x hx ↦ by
    rcases mem_iUnion₂.1 hx with ⟨j, _, hxj, hxS⟩; exact ⟨mem_iUnion.2 ⟨j, hxj⟩, hxS⟩
  have hdisj_k : Pairwise fun j₁ j₂ ↦ Disjoint (f j₁ ∩ S) (f j₂ ∩ S) :=
    fun _ _ hne ↦ (hdisj hne).mono inter_subset_left inter_subset_left
  have hsum_eq : ∀ s : Finset ℕ,
      ∑ j ∈ s, indB (f j ∩ S) ((hf j).inter hS)
        (ne_top_of_le_ne_top hμS (measure_mono inter_subset_right)) inter_subset_right =
      indB T hT_meas hT_fin inter_subset_right -
        indB (rem s) (hrem_meas s) (hrem_fin s) (sdiff_subset.trans inter_subset_right) := by
    intro s; apply MusielakOrliczSpace.ext
    filter_upwards [MusielakOrliczSpace.coeFn_finsetSum s (fun j ↦
        indB (f j ∩ S) ((hf j).inter hS)
          (ne_top_of_le_ne_top hμS (measure_mono inter_subset_right)) inter_subset_right),
      ae_all_iff.2 fun j : s ↦ MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := genComplement Φ)
        ((hf j.val).inter hS) (ne_top_of_le_ne_top hμS (measure_mono inter_subset_right)) e
        ⟨C_e, fun x hx ↦ hC_e x hx.2⟩,
      MusielakOrliczSpace.coeFn_sub
        (indB T hT_meas hT_fin inter_subset_right)
        (indB (rem s) (hrem_meas s) (hrem_fin s) (sdiff_subset.trans inter_subset_right)),
      MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := genComplement Φ) hT_meas hT_fin e
        ⟨C_e, fun x hx ↦ hC_e x hx.2⟩,
      MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := genComplement Φ)
        (hrem_meas s) (hrem_fin s) e
        ⟨C_e, fun x hx ↦ hC_e x (sdiff_subset hx).2⟩]
      with x hfin hind hsub_ae hT_ae hrem_ae
    have hind' : ∀ j ∈ s, (indB (f j ∩ S) ((hf j).inter hS)
        (ne_top_of_le_ne_top hμS (measure_mono inter_subset_right)) inter_subset_right) x =
        (f j ∩ S).indicator (fun _ ↦ e) x := fun j hj ↦ hind ⟨j, hj⟩
    rw [hfin, Finset.sum_apply, Finset.sum_congr rfl hind', hsub_ae, Pi.sub_apply, hT_ae, hrem_ae]
    by_cases hxU : x ∈ ⋃ j ∈ s, f j ∩ S
    · rcases mem_iUnion₂.1 hxU with ⟨j₀, hj₀, hxj₀⟩
      rw [Finset.sum_eq_single j₀
        (fun j _ hne ↦ indicator_of_notMem (fun hxj ↦ Set.disjoint_left.1 (hdisj_k hne) hxj hxj₀) _)
        (fun hnot ↦ (hnot hj₀).elim), indicator_of_mem hxj₀, indicator_of_mem (hsub s hxU),
        indicator_of_notMem (fun h ↦ ((Set.mem_sdiff (x := x)).1 h).2 hxU), sub_zero]
    · rw [Finset.sum_eq_zero fun j hj ↦
        indicator_of_notMem (fun hxj ↦ hxU (mem_iUnion₂.2 ⟨j, hj, hxj⟩)) _]
      by_cases hxT : x ∈ T
      · rw [indicator_of_mem hxT, indicator_of_mem (show x ∈ rem s from ⟨hxT, hxU⟩), sub_self]
      · rw [indicator_of_notMem hxT,
          indicator_of_notMem (fun h ↦ hxT ((Set.mem_sdiff (x := x)).1 h).1), sub_self]
  have hrem_tend : Tendsto (fun s : Finset ℕ ↦ μ (rem s)) atTop (𝓝 0) := by
    have hhas : Tendsto (fun s : Finset ℕ ↦ ∑ j ∈ s, μ (f j ∩ S)) atTop (𝓝 (μ T)) := by
      rw [show T = ⋃ j, f j ∩ S from iUnion_inter _ _,
        measure_iUnion hdisj_k fun j ↦ (hf j).inter hS]
      exact CompleteLattice.summable.hasSum
    have hdiff : ∀ s : Finset ℕ, μ (rem s) = μ T - ∑ j ∈ s, μ (f j ∩ S) := fun s ↦ by
      rw [← measure_biUnion_finset (fun _ _ _ _ hne ↦ hdisj_k hne) fun j _ ↦ (hf j).inter hS]
      exact measure_sdiff (hsub s)
        (Finset.measurableSet_biUnion s fun j _ ↦ (hf j).inter hS).nullMeasurableSet
        (ne_top_of_le_ne_top hT_fin (measure_mono (hsub s)))
    simp_rw [hdiff]
    simpa only [Function.comp_def, tsub_self] using
      ((ENNReal.continuous_sub_left hT_fin).continuousAt (x := μ T)).tendsto.comp hhas
  have hvec_tend : Tendsto (fun s : Finset ℕ ↦
      indB (rem s) (hrem_meas s) (hrem_fin s) (sdiff_subset.trans inter_subset_right))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (MusielakOrliczSpace.tendsto_norm_indicatorConstOfBdd_of_tendsto_measure
        (Φ := genComplement Φ) hrem_meas hrem_fin hrem_tend e
        (fun M hM ↦ ⟨(hbd_c M hM.le).choose,
          fun s x hx ↦ (hbd_c M hM.le).choose_spec x (hx.1.2)⟩)
        (fun s ↦ ⟨C_e, fun x hx ↦ hC_e x (sdiff_subset hx).2⟩))
  refine (show Tendsto (fun s : Finset ℕ ↦
      Λ (indB T hT_meas hT_fin inter_subset_right) -
      Λ (indB (rem s) (hrem_meas s) (hrem_fin s) (sdiff_subset.trans inter_subset_right))) atTop
      (𝓝 (Λ (indB T hT_meas hT_fin inter_subset_right))) by
    simpa [map_zero, sub_zero] using (tendsto_const_nhds (x :=
        Λ (indB T hT_meas hT_fin inter_subset_right))).sub
      ((Λ.continuous.tendsto 0).comp hvec_tend)).congr fun s ↦ ?_
  rw [← map_sub, ← hsum_eq s, map_sum]

private lemma dualSignedMeasure_apply (Λ : StrongDual ℝ (MusielakOrliczSpace E (genComplement Φ) μ))
    {S B : Set X} (hS : MeasurableSet S) (hμS : μ S ≠ ∞)
    (hbd_c : ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, ∀ x ∈ S, genComplement Φ x M ≤ C)
    (e : E) (hB : MeasurableSet B) :
    dualSignedMeasure Λ hS hμS hbd_c e B =
      Λ (MusielakOrliczSpace.indicatorConstOfBdd (hB.inter hS)
        (ne_top_of_le_ne_top hμS (measure_mono inter_subset_right)) e
        ⟨(hbd_c ‖e‖ (norm_nonneg e)).choose,
          fun x hx ↦ (hbd_c ‖e‖ (norm_nonneg e)).choose_spec x hx.2⟩) := by
  simp [dualSignedMeasure, hB]

private lemma dualSignedMeasure_ac (Λ : StrongDual ℝ (MusielakOrliczSpace E (genComplement Φ) μ))
    {S : Set X} (hS : MeasurableSet S) (hμS : μ S ≠ ∞)
    (hbd_c : ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, ∀ x ∈ S, genComplement Φ x M ≤ C) (e : E) :
    dualSignedMeasure Λ hS hμS hbd_c e ≪ᵥ (μ.restrict S).toENNRealVectorMeasure := by
  intro B hB0
  by_cases hB : MeasurableSet B
  · rw [dualSignedMeasure_apply Λ hS hμS hbd_c e hB]
    have hμ0 : μ (B ∩ S) = 0 := by
      simpa [Measure.toENNRealVectorMeasure, hB, Measure.restrict_apply hB] using hB0
    have hz : MusielakOrliczSpace.indicatorConstOfBdd (Φ := genComplement Φ) (hB.inter hS)
        (ne_top_of_le_ne_top hμS (measure_mono inter_subset_right)) e
        ⟨(hbd_c ‖e‖ (norm_nonneg e)).choose,
          fun x hx ↦ (hbd_c ‖e‖ (norm_nonneg e)).choose_spec x hx.2⟩ = 0 :=
      MusielakOrliczSpace.eq_zero_iff_ae_eq_zero.2 <| by
        filter_upwards [MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := genComplement Φ)
            (hB.inter hS) (ne_top_of_le_ne_top hμS (measure_mono inter_subset_right)) e
            ⟨(hbd_c ‖e‖ (norm_nonneg e)).choose,
              fun x hx ↦ (hbd_c ‖e‖ (norm_nonneg e)).choose_spec x hx.2⟩,
            measure_eq_zero_iff_ae_notMem.1 hμ0] with x hx hnx
        rw [hx, indicator_of_notMem hnx]; rfl
    rw [hz, map_zero]
  · exact (dualSignedMeasure Λ hS hμS hbd_c e).not_measurable hB

/-- **Riesz representation for Musielak--Orlicz spaces**: under `[FiniteDimensional ℝ E]`,
`[SigmaFinite μ]`, and uniform scaling `(ℓ, m)` (`1 < ℓ ≤ m`), every continuous linear functional
`Λ` on `L^{\tilde{Φ}}(μ; E)` is represented by a unique `u ∈ L^Φ(μ; E)` with `‖u‖ ≤ ‖Λ‖`. -/
theorem MusielakOrliczSpace.exists_dualityCLM_eq [FiniteDimensional ℝ E] [SigmaFinite μ]
    {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    (Λ : StrongDual ℝ (MusielakOrliczSpace E (genComplement Φ) μ)) :
    ∃ u : MusielakOrliczSpace E Φ μ, MusielakOrliczSpace.dualityCLM u = Λ ∧ ‖u‖ ≤ ‖Λ‖ := by
  have hm1 : 1 < m := lt_of_lt_of_le hℓ hℓm
  have hℓc_pos : 0 < m / (m - 1) := div_pos (by linarith) (by linarith)
  have hm_c : m / (m - 1) ≤ ℓ / (ℓ - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hsc_c : HasUniformScalingBoundsOn Set.univ (genComplement Φ)
      (m / (m - 1)) (ℓ / (ℓ - 1)) := hsc.genComplement hΦ.out hℓ hℓm
  rcases eq_or_lt_of_le (norm_nonneg Λ) with hΛ0 | hΛ_pos
  · refine ⟨0, ?_, by rw [norm_zero]; exact norm_nonneg Λ⟩
    ext v; simp only [MusielakOrliczSpace.dualityCLM_apply]
    have hΛv : Λ v = 0 := abs_nonpos_iff.1 (by
      have hop := Λ.le_opNorm v; rw [← hΛ0, zero_mul] at hop; exact hop)
    rw [hΛv]
    exact integral_eq_zero_of_ae (MusielakOrliczSpace.coeFn_zero.mono fun x hx ↦ by
      change ⟪(0 : MusielakOrliczSpace E Φ μ) x, v x⟫ = 0
      rw [hx, Pi.zero_apply, inner_zero_left])
  let b := stdOrthonormalBasis ℝ E
  let A : ℕ → Set X := fun k ↦ spanningSets μ k ∩ {x | genComplement Φ x 1 ≤ (k : ℝ) + 1}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_spanningSets μ k).inter
      (measurableSet_le (hΦ.out.genComplement.measurable_eval 1) measurable_const)
  have hA_fin : ∀ k, μ (A k) ≠ ∞ := fun k ↦
    ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ k)).ne
  have hA_mono : Monotone A := fun j k hjk x ⟨hxj, hxbd⟩ ↦
    ⟨monotone_spanningSets μ hjk hxj, Set.mem_ofPred.2 <| by
      have hj_le : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
      linarith [Set.mem_ofPred.1 hxbd]⟩
  have hA_union : (⋃ k, A k) = Set.univ :=
    eq_univ_iff_forall.2 fun x ↦ mem_iUnion.2 <| by
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ x)
      let k := max k₀ (Nat.ceil (genComplement Φ x 1))
      refine ⟨k, monotone_spanningSets μ (le_max_left _ _) hk₀, Set.mem_ofPred.2 ?_⟩
      have h1 : genComplement Φ x 1 ≤ (Nat.ceil (genComplement Φ x 1) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (genComplement Φ x 1) : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.2 (le_max_right _ _)
      linarith
  let Ck (k : ℕ) (M : ℝ) : ℝ :=
    ((k : ℝ) + 1) * simonenkoUpper (m / (m - 1)) (ℓ / (ℓ - 1)) M
  have hCk_nn : ∀ k {M : ℝ}, 0 ≤ M → 0 ≤ Ck k M := fun k _ hM ↦
    mul_nonneg (by positivity) (simonenkoUpper_nonneg _ _ hM)
  have hA_le_Ck : ∀ k {M : ℝ}, 0 ≤ M → ∀ x ∈ A k, genComplement Φ x M ≤ Ck k M := by
    intro k M hM x ⟨_, hx1⟩
    have hsc_x := (hasScalingBounds_iff.1 (hsc_c x (mem_univ x)) 1 zero_le_one M hM).2
    rw [one_mul, mul_comm] at hsc_x
    exact hsc_x.trans (mul_le_mul_of_nonneg_right (Set.mem_ofPred.1 hx1)
      (simonenkoUpper_nonneg _ _ hM))
  have hA_bd : ∀ k (M : ℝ), 0 ≤ M → ∃ C : ℝ, ∀ x ∈ A k, genComplement Φ x M ≤ C :=
    fun k M hM ↦ ⟨Ck k M, hA_le_Ck k hM⟩
  let indA (k : ℕ) {B : Set X} (hB : MeasurableSet B) (hBA : B ⊆ A k) (c : E) :
      MusielakOrliczSpace E (genComplement Φ) μ :=
    MusielakOrliczSpace.indicatorConstOfBdd hB (ne_top_of_le_ne_top (hA_fin k) (measure_mono hBA)) c
      ⟨(hA_bd k ‖c‖ (norm_nonneg c)).choose,
        fun x hx ↦ (hA_bd k ‖c‖ (norm_nonneg c)).choose_spec x (hBA hx)⟩
  let σ (k : ℕ) (i : Fin (Module.finrank ℝ E)) : SignedMeasure X :=
    dualSignedMeasure Λ (hA_meas k) (hA_fin k) (hA_bd k) (b i)
  let g (k : ℕ) (i : Fin (Module.finrank ℝ E)) : X → ℝ := (σ k i).rnDeriv (μ.restrict (A k))
  have hg_int : ∀ k i, Integrable (g k i) (μ.restrict (A k)) := fun _ _ ↦
    SignedMeasure.integrable_rnDeriv _ _
  have hg_eq : ∀ k i {B : Set X} (hB : MeasurableSet B),
      ∫ x in B ∩ A k, g k i x ∂μ =
        Λ (indA k (hB.inter (hA_meas k)) inter_subset_right (b i)) := fun k i B hB ↦ by
    have hval := congrArg (fun ν : SignedMeasure X ↦ ν B)
      (SignedMeasure.withDensityᵥ_rnDeriv_eq (σ k i) (μ.restrict (A k))
        (dualSignedMeasure_ac Λ (hA_meas k) (hA_fin k) (hA_bd k) (b i)))
    rwa [withDensityᵥ_apply (hg_int k i) hB, Measure.restrict_restrict hB,
      dualSignedMeasure_apply Λ (hA_meas k) (hA_fin k) (hA_bd k) (b i) hB] at hval
  have hg_compat : ∀ {j k : ℕ}, j ≤ k → ∀ i, g j i =ᵐ[μ.restrict (A j)] g k i := by
    intro j k hjk i
    have hsub : A j ⊆ A k := hA_mono hjk
    have : IsFiniteMeasure (μ.restrict (A j)) := ⟨by simp [(hA_fin j).lt_top]⟩
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ.restrict (A j))
      (fun _ _ _ ↦ (hg_int j i).integrableOn)
      (fun _ _ _ ↦ ((hg_int k i).mono_measure (Measure.restrict_mono hsub le_rfl)).integrableOn)
      fun B hB _ ↦ ?_
    rw [Measure.restrict_restrict hB, hg_eq j i hB]
    simpa [inter_eq_left.2 (inter_subset_right.trans hsub)] using
      (hg_eq k i (hB.inter (hA_meas j))).symm
  let D : ℕ → Set X := disjointed A
  have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hA_meas
  have hD_disj : Pairwise fun j₁ j₂ ↦ Disjoint (D j₁) (D j₂) := disjoint_disjointed A
  let uk (k : ℕ) (x : X) : E := ∑ i, g k i x • b i
  let u : X → E := fun x ↦ ∑' k, (D k).indicator (uk k) x
  have hu_sm : StronglyMeasurable u := stronglyMeasurable_of_tendsto atTop
    (f := fun N x ↦ ∑ k ∈ Finset.range N, (D k).indicator (uk k) x)
    (fun N ↦ Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
      (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (SignedMeasure.measurable_rnDeriv _ _).stronglyMeasurable.smul
          stronglyMeasurable_const).indicator (hD_meas k))
    (tendsto_pi_nhds.2 fun x ↦ by
      classical
      have hxex : ∃ k, x ∈ A k := mem_iUnion.1 (hA_union.symm ▸ mem_univ x)
      let k₀ := Nat.find hxex
      have hk₀ : x ∈ D k₀ := by
        dsimp only [D]; rw [disjointed_eq_inter_compl]
        exact ⟨Nat.find_spec hxex, mem_iInter₂.2 fun j hj hxj ↦ Nat.find_min hxex hj hxj⟩
      have hts : u x = uk k₀ x := by
        dsimp [u]
        rw [tsum_eq_single k₀ fun k hne ↦
          indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hD_disj hne) hxk hk₀) _]
        exact indicator_of_mem hk₀ _
      rw [hts]; refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
      rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ indicator_of_notMem (fun hxk ↦ Set.disjoint_left.1 (hD_disj hne) hxk hk₀) _)
        (fun hnot ↦ (hnot (Finset.mem_range.2 (Nat.lt_of_succ_le hN))).elim)]
      exact indicator_of_mem hk₀ _)
  have hu_eq_uk : ∀ k, u =ᵐ[μ.restrict (A k)] uk k := by
    intro k
    have hAk_eq : A k = ⋃ j ∈ Finset.range (k + 1), D j := by
      dsimp [D]; rw [biUnion_range_succ_disjointed, hA_mono.partialSups_eq]
    have hDj : ∀ j ∈ Finset.range (k + 1), u =ᵐ[μ.restrict (D j)] uk k := fun j hj ↦ by
      have hu_j : u =ᵐ[μ.restrict (D j)] uk j :=
        (ae_restrict_mem (hD_meas j)).mono fun x hxj ↦ by
          dsimp [u]
          rw [tsum_eq_single j fun m hne ↦
            indicator_of_notMem (fun hxm ↦ Set.disjoint_left.1 (hD_disj hne) hxm hxj) _]
          exact indicator_of_mem hxj _
      have hj_k : uk j =ᵐ[μ.restrict (D j)] uk k := by
        filter_upwards [ae_all_iff.2 fun i ↦ ae_restrict_of_ae_restrict_of_subset
          (disjointed_subset A j) (hg_compat (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) i)]
          with x hx; dsimp [uk]; simp_rw [hx]
      exact hu_j.trans hj_k
    exact (ae_restrict_iff' (hA_meas k)).2 <|
      ((ae_ball_iff (Finset.countable_toSet _)).2 fun j hj ↦
        (ae_restrict_iff' (hD_meas j)).1 (hDj j hj)).mono fun x hx hxA ↦ by
        rcases mem_iUnion₂.1 (hAk_eq ▸ hxA) with ⟨j, hj, hxj⟩; exact hx j hj hxj
  have hu_int_Ak : ∀ k, IntegrableOn u (A k) μ := fun k ↦
    (integrable_finsetSum _ fun i _ ↦ (hg_int k i).smul_const (b i)).congr (hu_eq_uk k).symm
  have hu_inner_int_Ak : ∀ k (w : X → E), StronglyMeasurable w →
      (∃ M : ℝ, ∀ x ∈ A k, ‖w x‖ ≤ M) → (∀ x ∉ A k, w x = 0) →
      Integrable (fun x ↦ ⟪u x, w x⟫) μ := by
    intro k w hw ⟨M, hMw⟩ hsupp
    let M₀ : ℝ := max M 0
    have hM₀ : 0 ≤ M₀ := le_max_right _ _
    have hon : IntegrableOn (fun x ↦ ⟪u x, w x⟫) (A k) μ := by
      refine ((hu_int_Ak k).norm.mul_const M₀).mono'
        (hu_sm.aestronglyMeasurable.inner hw.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (hA_meas k)] with x hxA
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (u x) (w x)).trans
        (mul_le_mul_of_nonneg_left ((hMw x hxA).trans (le_max_left _ _)) (norm_nonneg _))
    have hind : (fun x ↦ ⟪u x, w x⟫) = (A k).indicator (fun x ↦ ⟪u x, w x⟫) := by
      ext x; by_cases hx : x ∈ A k
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hsupp x hx, inner_zero_right]
    rw [hind]
    exact (integrable_indicator_iff (hA_meas k)).2 hon
  have hΛ_ind_Ak : ∀ k {B : Set X} (hB : MeasurableSet B) (hBA : B ⊆ A k) (c : E),
      Λ (indA k hB hBA c) = ∫ x in B, ⟪u x, c⟫ ∂μ := by
    intro k B hB hBA c
    have hind_c : indA k hB hBA c = ∑ i, ⟪b i, c⟫ • indA k hB hBA (b i) := by
      apply MusielakOrliczSpace.ext
      filter_upwards [MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := genComplement Φ) hB
          (ne_top_of_le_ne_top (hA_fin k) (measure_mono hBA)) c _,
        MusielakOrliczSpace.coeFn_finsetSum Finset.univ (fun i ↦
          ⟪b i, c⟫ • indA k hB hBA (b i)),
        ae_all_iff.2 fun i ↦ (MusielakOrliczSpace.coeFn_smul ⟪b i, c⟫
          (indA k hB hBA (b i))).trans
          ((MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := genComplement Φ) hB
            (ne_top_of_le_ne_top (hA_fin k) (measure_mono hBA)) (b i) _).const_smul _)]
        with x h1 h2 h3
      have h3' : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
          (⟪b i, c⟫ • indA k hB hBA (b i)) x = ⟪b i, c⟫ • B.indicator (fun _ ↦ b i) x :=
        fun i _ ↦ h3 i
      change (indA k hB hBA c) x = (∑ i, ⟪b i, c⟫ • indA k hB hBA (b i)) x
      rw [h1, h2, Finset.sum_apply, Finset.sum_congr rfl h3']
      by_cases hx : x ∈ B <;> simp [hx, b.sum_repr' c]
    have hg_on : ∀ i, IntegrableOn (g k i) (A k) μ := hg_int k
    rw [hind_c, map_sum, Finset.sum_congr rfl fun i _ ↦ show
        Λ (⟪b i, c⟫ • indA k hB hBA (b i)) = ∫ x in B, g k i x * ⟪b i, c⟫ ∂μ by
        rw [map_smul, smul_eq_mul, integral_mul_const, mul_comm]
        congr 1; simpa [inter_eq_left.2 hBA] using (hg_eq k i hB).symm,
      ← integral_finsetSum _ fun i _ ↦ ((hg_on i).mono_set hBA).mul_const _]
    refine setIntegral_congr_ae hB ?_
    filter_upwards [(ae_restrict_iff' (hA_meas k)).1 (hu_eq_uk k)] with x hx hxB
    rw [hx (hBA hxB)]; dsimp [uk]; rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
  have hΛ_bdd_Ak : ∀ k (w : X → E) (hw_sm : StronglyMeasurable w) {M : ℝ} (hM : 0 ≤ M)
      (hw_bd : ∀ x ∈ A k, ‖w x‖ ≤ M) (hw_supp : ∀ x ∉ A k, w x = 0)
      (hw_mem : MemGenMusielakOrlicz (genComplement Φ) w μ),
      Λ (hw_mem.toMusielakOrliczSpace w) = ∫ x, ⟪u x, w x⟫ ∂μ := by
    intro k w hw_sm M hM hw_bd hw_supp hw_mem
    let s : ℕ → SimpleFunc X E := fun n ↦ (hw_sm.approxBounded M n).restrict (A k)
    have hs_mem : ∀ n, MemGenMusielakOrlicz (genComplement Φ) (s n) μ := fun n ↦
      MemGenMusielakOrlicz.of_bdd_support hΦ.out.genComplement (s n).aestronglyMeasurable
        (hA_meas k) (hA_fin k) (M := M) (C := Ck k M)
        (fun x hxA ↦ by
          dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k), indicator_of_mem hxA]
          exact hw_sm.norm_approxBounded_le hM n x)
        (fun x hxA ↦ by
          dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k), indicator_of_notMem hxA])
        (hA_le_Ck k hM)
    let Sn : ℕ → MusielakOrliczSpace E (genComplement Φ) μ :=
      fun n ↦ (hs_mem n).toMusielakOrliczSpace (s n)
    let W := hw_mem.toMusielakOrliczSpace w
    have hs_tend : Tendsto Sn atTop (𝓝 W) := by
      rw [tendsto_iff_norm_sub_tendsto_zero,
        MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
          hℓc_pos hm_c hsc_c]
      have hmaj : Integrable (fun x ↦ (A k).indicator (fun _ ↦ Ck k (2 * M)) x) μ :=
        (integrable_indicator_iff (hA_meas k)).2 (integrableOn_const (hs := (hA_fin k)))
      have hdom : Tendsto (fun n ↦ ∫ x, genComplement Φ x ‖s n x - w x‖ ∂μ) atTop
          (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) :=
        tendsto_integral_of_dominated_convergence
          (fun x ↦ (A k).indicator (fun _ ↦ Ck k (2 * M)) x)
          (fun n ↦ hΦ.out.genComplement.aestronglyMeasurable_comp
            ((s n).aestronglyMeasurable.sub hw_sm.aestronglyMeasurable).norm)
          hmaj
          (fun n ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg ((hΦ.out.genComplement.isNFunction x).nonneg _)]
            dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k)]
            by_cases hxA : x ∈ A k
            · rw [indicator_of_mem hxA, indicator_of_mem hxA]
              have h2M : ‖hw_sm.approxBounded M n x - w x‖ ≤ 2 * M := by
                have ha := hw_sm.norm_approxBounded_le hM n x
                calc ‖_ - w x‖ ≤ ‖_‖ + ‖w x‖ := norm_sub_le _ _
                  _ ≤ M + M := add_le_add ha (hw_bd x hxA)
                  _ = 2 * M := by ring
              have h2M_nn : 0 ≤ 2 * M := mul_nonneg zero_le_two hM
              exact ((hΦ.out.genComplement.isNFunction x).strictMonoOn_Ici.monotoneOn
                (norm_nonneg _) h2M_nn h2M).trans
                (hA_le_Ck k h2M_nn x hxA)
            · rw [indicator_of_notMem hxA, indicator_of_notMem hxA, hw_supp x hxA, sub_self,
                norm_zero, (hΦ.out.genComplement.isNFunction x).map_zero])
          (Eventually.of_forall fun x ↦ by
            dsimp only [s]; simp_rw [SimpleFunc.restrict_apply _ (hA_meas k)]
            by_cases hxA : x ∈ A k
            · simp_rw [indicator_of_mem hxA]
              have ht := tendsto_zero_iff_norm_tendsto_zero.1 <| by
                simpa only [sub_self] using
                  (hw_sm.tendsto_approxBounded_of_norm_le (hw_bd x hxA)).sub_const (w x)
              simpa [Function.comp_def, (hΦ.out.isNFunction x).nComplement_zero] using
                Tendsto.comp ((hΦ.out.genComplement.isNFunction x).continuous.tendsto 0) ht
            · simp [hxA, hw_supp x hxA, (hΦ.out.isNFunction x).nComplement_zero])
      have hdom0 : Tendsto (fun n ↦ ∫ x, genComplement Φ x ‖s n x - w x‖ ∂μ) atTop (𝓝 0) := by
        simpa using hdom
      refine hdom0.congr' (Eventually.of_forall fun n ↦ ?_)
      refine integral_congr_ae ?_
      filter_upwards [MusielakOrliczSpace.coeFn_sub (Sn n) W,
        MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hs_mem n),
        MusielakOrliczSpace.coeFn_toMusielakOrliczSpace hw_mem] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hΛ_Sn : ∀ n, Λ (Sn n) = ∫ x, ⟪u x, s n x⟫ ∂μ := fun n ↦ by
      let F : Finset E := (s n).range
      have hB_meas : ∀ y : E, MeasurableSet ((s n) ⁻¹' {y} ∩ A k) := fun y ↦
        ((s n).measurableSet_fiber y).inter (hA_meas k)
      have hSn_sum : Sn n = ∑ y ∈ F, indA k (hB_meas y) inter_subset_right y := by
        apply MusielakOrliczSpace.ext
        filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hs_mem n),
          MusielakOrliczSpace.coeFn_finsetSum F
            (fun y ↦ indA k (hB_meas y) inter_subset_right y),
          ae_all_iff.2 fun y : F ↦
            MusielakOrliczSpace.coeFn_indicatorConstOfBdd (Φ := genComplement Φ)
              (hB_meas y.val) (ne_top_of_le_ne_top (hA_fin k)
                  (measure_mono inter_subset_right)) y.val
              ⟨(hA_bd k ‖y.val‖ (norm_nonneg y.val)).choose,
                fun x hx ↦ (hA_bd k ‖y.val‖ (norm_nonneg y.val)).choose_spec x hx.2⟩]
          with x hxS hxsum hxy
        have hxy' : ∀ y ∈ F, (indA k (hB_meas y) inter_subset_right y) x =
            ((s n) ⁻¹' {y} ∩ A k).indicator (fun _ ↦ y) x := fun y hy ↦ hxy ⟨y, hy⟩
        rw [hxS, hxsum, Finset.sum_apply, Finset.sum_congr rfl hxy']
        by_cases hxA : x ∈ A k
        · rw [Finset.sum_eq_single (s n x)]
          · simp [hxA]
          · intro y _ hy; simp [Set.indicator, hxA, hy.symm]
          · intro hnot; exact (hnot ((s n).mem_range_self x)).elim
        · have hs0 : s n x = 0 := by
            dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k), indicator_of_notMem hxA]
          rw [hs0, Finset.sum_eq_zero]
          intro y _; simp [Set.indicator, hxA]
      rw [hSn_sum, map_sum, Finset.sum_congr rfl fun y _ ↦ show
          Λ (indA k (hB_meas y) inter_subset_right y) =
            ∫ x, ((s n) ⁻¹' {y} ∩ A k).indicator (fun x ↦ ⟪u x, y⟫) x ∂μ by
          rw [hΛ_ind_Ak k (hB_meas y) inter_subset_right y, integral_indicator (hB_meas y)]]
      have hfib_int : ∀ y ∈ F,
          Integrable (fun x ↦ ((s n) ⁻¹' {y} ∩ A k).indicator (fun x ↦ ⟪u x, y⟫) x) μ :=
        fun y _ ↦ (integrable_indicator_iff (hB_meas y)).2
          (((hu_int_Ak k).mono_set inter_subset_right).norm.mul_const ‖y‖ |>.mono'
            ((hu_sm.aestronglyMeasurable).inner aestronglyMeasurable_const)
            (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm (u x) y))
      rw [← integral_finsetSum F hfib_int]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hxA : x ∈ A k
      · rw [Finset.sum_eq_single (s n x)]
        · simp [hxA]
        · intro y _ hy; simp [Set.indicator, hxA, hy.symm]
        · intro hnot; exact (hnot ((s n).mem_range_self x)).elim
      · have hs0 : s n x = 0 := by
          dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k), indicator_of_notMem hxA]
        rw [hs0, inner_zero_right, Finset.sum_eq_zero]
        intro y _; simp [Set.indicator, hxA]
    have hint_lim : Tendsto (fun n ↦ ∫ x, ⟪u x, s n x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪u x, w x⟫ ∂μ)) := by
      have hmaj : Integrable (fun x ↦ (A k).indicator (fun x ↦ ‖u x‖ * M) x) μ :=
        (integrable_indicator_iff (hA_meas k)).2 ((hu_int_Ak k).norm.mul_const M)
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (A k).indicator (fun x ↦ ‖u x‖ * M) x)
        (fun n ↦ hu_sm.aestronglyMeasurable.inner (s n).aestronglyMeasurable) hmaj
        (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs]
        by_cases hxA : x ∈ A k
        · rw [indicator_of_mem hxA]
          refine (abs_real_inner_le_norm (u x) (s n x)).trans
            (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k), indicator_of_mem hxA]
          exact hw_sm.norm_approxBounded_le hM n x
        · dsimp only [s]; rw [SimpleFunc.restrict_apply _ (hA_meas k), indicator_of_notMem hxA,
            indicator_of_notMem hxA, inner_zero_right, abs_zero]
      · dsimp only [s]; simp_rw [SimpleFunc.restrict_apply _ (hA_meas k)]
        by_cases hxA : x ∈ A k
        · simp_rw [indicator_of_mem hxA]
          exact ((continuous_const.inner continuous_id).tendsto (w x)).comp
            (hw_sm.tendsto_approxBounded_of_norm_le (hw_bd x hxA))
        · simp_rw [indicator_of_notMem hxA, hw_supp x hxA, inner_zero_right]
          exact tendsto_const_nhds
    have hΛ_lim : Tendsto (fun n ↦ Λ (Sn n)) atTop (𝓝 (Λ W)) :=
      (Λ.continuous.tendsto W).comp hs_tend
    simp_rw [hΛ_Sn] at hΛ_lim
    exact tendsto_nhds_unique hΛ_lim hint_lim
  let R : ℝ≥0 := ⟨‖Λ‖, hΛ_pos.le⟩
  have hR_pos : 0 < R := hΛ_pos
  have hR_coe : (R : ℝ) = ‖Λ‖ := rfl
  let B_seq : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range (N + 1), ratNonnegSeq j
  have hB_nn : ∀ N, 0 ≤ B_seq N := fun N ↦ Finset.sum_nonneg fun _ _ ↦ ratNonnegSeq_nonneg _
  have hu_norm_le : eMusielakLuxemburgNorm Φ u μ ≤ (R : ℝ≥0∞) := by
    rw [eMusielakLuxemburgNorm_le_coe_iff hΦ.out hu_sm.aestronglyMeasurable hR_pos]
    have hv_mem : ∀ N k, MemGenMusielakOrlicz (genComplement Φ)
        ((A k).indicator (dualTestFun Φ u (R : ℝ) N)) μ := fun N k ↦
      MemGenMusielakOrlicz.of_bdd_support hΦ.out.genComplement
        ((stronglyMeasurable_dualTestFun hΦ.out hu_sm (R : ℝ) N).indicator
          (hA_meas k)).aestronglyMeasurable
        (hA_meas k) (hA_fin k) (M := B_seq N) (C := Ck k (B_seq N))
        (fun x hxA ↦ by
          rw [indicator_of_mem hxA]; exact norm_dualTestFun_le Φ u (R : ℝ) N x)
        (fun x hxA ↦ indicator_of_notMem hxA _) (hA_le_Ck k (hB_nn N))
    refine dual_lintegral_bound_of_exhaustion hΦ.out hu_sm hR_pos (fun _ k ↦ A k)
      (fun N k ↦ Ck k (B_seq N)) (fun _ k ↦ hA_meas k) (fun _ k ↦ hA_fin k) (fun _ ↦ hA_mono)
      (fun _ ↦ hA_union)
      (fun N k x hxA ↦ ((hΦ.out.genComplement.isNFunction x).strictMonoOn_Ici.monotoneOn
        (norm_nonneg _) (hB_nn N) (norm_dualTestFun_le Φ u (R : ℝ) N x)).trans
        (hA_le_Ck k (hB_nn N) x hxA))
      (fun N k ↦ hu_inner_int_Ak k _
        ((stronglyMeasurable_dualTestFun hΦ.out hu_sm (R : ℝ) N).indicator (hA_meas k))
        ⟨B_seq N, fun x hxA ↦ by
          rw [indicator_of_mem hxA]; exact norm_dualTestFun_le Φ u (R : ℝ) N x⟩
        (fun x hxA ↦ indicator_of_notMem hxA _))
      (fun N k ↦ ?_)
    let v := (A k).indicator (dualTestFun Φ u (R : ℝ) N)
    let V := (hv_mem N k).toMusielakOrliczSpace v
    have hΛV : ∫ x, ⟪u x, v x⟫ ∂μ = Λ V :=
      (hΛ_bdd_Ak k v
        ((stronglyMeasurable_dualTestFun hΦ.out hu_sm (R : ℝ) N).indicator (hA_meas k))
        (hB_nn N)
        (fun x hxA ↦ by
          dsimp only [v]; rw [indicator_of_mem hxA]; exact norm_dualTestFun_le Φ u (R : ℝ) N x)
        (fun x hxA ↦ by dsimp only [v]; exact indicator_of_notMem hxA _) (hv_mem N k)).symm
    have hV_int : Integrable (fun x ↦ genComplement Φ x ‖V x‖) μ :=
      integrable_of_memGenMusielakOrlicz hΦ.out.genComplement hsc_c
        (MusielakOrliczSpace.memGenMusielakOrlicz V)
    have hJ_eq : ∫ x in A k, genComplement Φ x ‖v x‖ ∂μ =
        musielakIntegral (genComplement Φ) V μ := by
      rw [← integral_indicator (hA_meas k), musielakIntegral_def]
      refine integral_congr_ae ?_
      filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hv_mem N k)] with x hxV
      rw [hxV]
      by_cases hxA : x ∈ A k
      · rw [indicator_of_mem hxA]
      · simp [v, hxA, (hΦ.out.isNFunction x).nComplement_zero]
    have hnorm_le : ‖V‖ ≤ musielakIntegral (genComplement Φ) V μ + 1 :=
      MusielakOrliczSpace.norm_le_musielakIntegral_add_one V hV_int
    have hΛ_le : Λ V ≤ ‖Λ‖ * ‖V‖ := (le_abs_self (Λ V)).trans (Λ.le_opNorm V)
    have hdiv_le : Λ V / (R : ℝ) - musielakIntegral (genComplement Φ) V μ ≤ 1 := by
      rw [hR_coe]
      have h1 : Λ V / ‖Λ‖ ≤ ‖V‖ := (div_le_iff₀ hΛ_pos).2 (by rwa [mul_comm])
      linarith
    rw [hΛV, hJ_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hdiv_le
  have hu_mem : MemGenMusielakOrlicz Φ u μ :=
    ⟨hu_sm.aestronglyMeasurable, hu_norm_le.trans_lt ENNReal.coe_lt_top⟩
  let U : MusielakOrliczSpace E Φ μ := hu_mem.toMusielakOrliczSpace u
  have hU_norm : ‖U‖ ≤ ‖Λ‖ := by
    rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace, musielakLuxemburgNorm_def, ← hR_coe]
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hu_norm_le
  refine ⟨U, ?_, hU_norm⟩
  ext v
  simp only [MusielakOrliczSpace.dualityCLM_apply]
  let Bv : ℕ → Set X := fun k ↦ A k ∩ {x | ‖v x‖ ≤ (k : ℝ)}
  have hBv_meas : ∀ k, MeasurableSet (Bv k) := fun k ↦
    (hA_meas k).inter (measurableSet_le (MusielakOrliczSpace.stronglyMeasurable v).norm.measurable
      measurable_const)
  have hBv_union : (⋃ k, Bv k) = Set.univ := eq_univ_iff_forall.2 fun x ↦ mem_iUnion.2 <| by
    obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 (hA_union.symm ▸ mem_univ x)
    let k := max k₁ (Nat.ceil ‖v x‖)
    exact ⟨k, hA_mono (le_max_left _ _) hk₁, Set.mem_ofPred.2
      ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))⟩
  let vk_fn : ℕ → X → E := fun k ↦ (Bv k).indicator (⇑v)
  have hvk_mem : ∀ k, MemGenMusielakOrlicz (genComplement Φ) (vk_fn k) μ := fun k ↦
    memGenMusielakOrlicz_indicator hΦ.out.genComplement (hBv_meas k)
      (MusielakOrliczSpace.memGenMusielakOrlicz v)
  let Vk : ℕ → MusielakOrliczSpace E (genComplement Φ) μ :=
    fun k ↦ (hvk_mem k).toMusielakOrliczSpace (vk_fn k)
  have hVk_tend : Tendsto Vk atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero,
      MusielakOrliczSpace.tendsto_norm_zero_iff_tendsto_musielakIntegral_zero
        hℓc_pos hm_c hsc_c]
    have hv_int : Integrable (fun x ↦ genComplement Φ x ‖v x‖) μ :=
      integrable_of_memGenMusielakOrlicz hΦ.out.genComplement hsc_c
        (MusielakOrliczSpace.memGenMusielakOrlicz v)
    let H : ℕ → X → ℝ := fun k ↦ (Bv k)ᶜ.indicator (fun x ↦ genComplement Φ x ‖v x‖)
    have hH_tend : Tendsto (fun k ↦ ∫ x, H k x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ genComplement Φ x ‖v x‖)
        (fun k ↦ hv_int.aestronglyMeasurable.indicator (hBv_meas k).compl)
        hv_int
        (fun k ↦ Eventually.of_forall fun x ↦ by
          dsimp only [H]; by_cases hx : x ∈ Bv k
          · rw [indicator_of_notMem (not_not.2 hx), norm_zero]
            exact (hΦ.out.genComplement.isNFunction x).nonneg _
          · rw [indicator_of_mem hx,
              Real.norm_of_nonneg ((hΦ.out.genComplement.isNFunction x).nonneg _)])
        (Eventually.of_forall fun x ↦ by
          obtain ⟨k₀, hk₀⟩ := mem_iUnion.1 (hBv_union.symm ▸ mem_univ x)
          refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
          have hxk : x ∈ Bv k :=
            ⟨hA_mono hk hk₀.1, Set.mem_ofPred.2 ((Set.mem_ofPred.1 hk₀.2).trans (Nat.cast_le.2 hk))⟩
          exact indicator_of_notMem (not_not.2 hxk) _)
    have hH_tend0 : Tendsto (fun k ↦ ∫ x, H k x ∂μ) atTop (𝓝 0) := by simpa using hH_tend
    refine hH_tend0.congr' (Eventually.of_forall fun k ↦ ?_)
    refine integral_congr_ae ?_
    filter_upwards [MusielakOrliczSpace.coeFn_sub (Vk k) v,
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hvk_mem k)] with x h1 h2
    dsimp only [vk_fn, H] at h2 ⊢; rw [h1, Pi.sub_apply, h2]
    by_cases hx : x ∈ Bv k
    · simp [hx, (hΦ.out.isNFunction x).nComplement_zero]
    · simp [hx]
  have hΛ_Vk : ∀ k, Λ (Vk k) = MusielakOrliczSpace.dualityCLM U (Vk k) := fun k ↦ by
    rw [hΛ_bdd_Ak k (vk_fn k)
      ((MusielakOrliczSpace.stronglyMeasurable v).indicator (hBv_meas k)) (Nat.cast_nonneg k)
      (fun x _ ↦ by
        dsimp only [vk_fn]; by_cases hx : x ∈ Bv k
        · rw [indicator_of_mem hx]; exact Set.mem_ofPred.1 hx.2
        · rw [indicator_of_notMem hx, norm_zero]; exact Nat.cast_nonneg k)
      (fun x hxA ↦ indicator_of_notMem (fun hxB : x ∈ Bv k ↦ hxA hxB.1) _) (hvk_mem k),
      MusielakOrliczSpace.dualityCLM_apply]
    refine integral_congr_ae ?_
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace hu_mem,
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hvk_mem k)] with x hxU hxV
    rw [hxU, hxV]
  have hlim_L : Tendsto (fun k ↦ Λ (Vk k)) atTop (𝓝 (Λ v)) :=
    (Λ.continuous.tendsto v).comp hVk_tend
  have hlim_R : Tendsto (fun k ↦ MusielakOrliczSpace.dualityCLM U (Vk k)) atTop
      (𝓝 (MusielakOrliczSpace.dualityCLM U v)) :=
    ((MusielakOrliczSpace.dualityCLM U).continuous.tendsto v).comp hVk_tend
  simp_rw [hΛ_Vk] at hlim_L
  exact (tendsto_nhds_unique hlim_L hlim_R).symm

end RieszRepresentation

/-! ### 3. Isometric Congruence, Reflexivity, and Weak Sequential Compactness -/

section Reflexivity

/-- Isometric linear equivalence between Musielak--Orlicz spaces with pointwise equal kernels. -/
def MusielakOrliczSpace.congrEquiv {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ₁ Φ₂ : X → ℝ → ℝ} [hΦ₁ : Fact (IsGenNFunction Φ₁)]
    [hΦ₂ : Fact (IsGenNFunction Φ₂)] {μ : Measure X} (h : Φ₁ = Φ₂) :
    MusielakOrliczSpace E Φ₁ μ ≃ₗᵢ[ℝ] MusielakOrliczSpace E Φ₂ μ where
  toFun u := ⟨u.val, by subst h; exact u.property⟩
  invFun v := ⟨v.val, by subst h; exact v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    subst h
    rfl

@[simp, grind =] theorem MusielakOrliczSpace.coeFn_congrEquiv {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ₁ Φ₂ : X → ℝ → ℝ}
    [Fact (IsGenNFunction Φ₁)] [Fact (IsGenNFunction Φ₂)] {μ : Measure X}
    (h : Φ₁ = Φ₂) (u : MusielakOrliczSpace E Φ₁ μ) :
    ⇑(MusielakOrliczSpace.congrEquiv h u) = ⇑u := rfl

@[simp, grind =] theorem MusielakOrliczSpace.coeFn_congrEquiv_symm {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ₁ Φ₂ : X → ℝ → ℝ}
    [Fact (IsGenNFunction Φ₁)] [Fact (IsGenNFunction Φ₂)] {μ : Measure X}
    (h : Φ₁ = Φ₂) (v : MusielakOrliczSpace E Φ₂ μ) :
    ⇑((MusielakOrliczSpace.congrEquiv h).symm v) = ⇑v := rfl

/-- **Reflexivity of Musielak--Orlicz spaces**: under `[FiniteDimensional ℝ E]`,
`[SigmaFinite μ]`, and uniform scaling bounds `(ℓ, m)` (`1 < ℓ ≤ m`), the canonical evaluation map
into the strong double dual is surjective. -/
theorem MusielakOrliczSpace.surjective_inclusionInDoubleDual {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X} [SigmaFinite μ]
    {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m) :
    Function.Surjective (inclusionInDoubleDual ℝ (MusielakOrliczSpace E Φ μ)) := by
  intro Ψ
  have hm1 : 1 < m := lt_of_lt_of_le hℓ hℓm
  have hℓ_c : 1 < m / (m - 1) := (one_lt_div (by linarith)).2 (by linarith)
  have hm_c : m / (m - 1) ≤ ℓ / (ℓ - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hsc_c : HasUniformScalingBoundsOn Set.univ (genComplement Φ)
      (m / (m - 1)) (ℓ / (ℓ - 1)) := hsc.genComplement hΦ.out hℓ hℓm
  let eqv := MusielakOrliczSpace.congrEquiv (E := E) (μ := μ) hΦ.out.genComplement_genComplement
  let J : MusielakOrliczSpace E (genComplement Φ) μ →L[ℝ]
      StrongDual ℝ (MusielakOrliczSpace E Φ μ) :=
    (MusielakOrliczSpace.dualityPairing (X := X) (E := E) (Φ := Φ) (μ := μ)).flip
  let Θ : StrongDual ℝ (MusielakOrliczSpace E (genComplement Φ) μ) := Ψ.comp J
  obtain ⟨u₀, hu₀_eq, _⟩ := MusielakOrliczSpace.exists_dualityCLM_eq hℓ hℓm hsc Θ
  refine ⟨u₀, ?_⟩
  ext Λ
  rw [NormedSpace.dual_def]
  let Λ' : StrongDual ℝ (MusielakOrliczSpace E (genComplement (genComplement Φ)) μ) :=
    Λ.comp eqv.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨v, hv_eq, _⟩ := MusielakOrliczSpace.exists_dualityCLM_eq hℓ_c hm_c hsc_c Λ'
  have hΛ_eq : Λ = J v := by
    ext w
    have hw := DFunLike.congr_fun hv_eq (eqv.symm w)
    simp only [MusielakOrliczSpace.dualityCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      eqv.apply_symm_apply, Λ'] at hw
    rw [← hw]
    change ∫ x, ⟪v x, w x⟫ ∂μ = ∫ x, ⟪w x, v x⟫ ∂μ
    exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm (w x) (v x))
  have hΘv := DFunLike.congr_fun hu₀_eq v
  simp only [MusielakOrliczSpace.dualityCLM_apply, Θ, ContinuousLinearMap.comp_apply] at hΘv
  rw [hΛ_eq]
  exact hΘv

/-- **Weak sequential compactness of Musielak--Orlicz spaces**: under `[FiniteDimensional ℝ E]`,
`[SigmaFinite μ]`, and uniform scaling bounds `(ℓ, m)` (`1 < ℓ ≤ m`), every norm-bounded sequence
in `L^Φ(μ; E)` admits a weakly convergent subsequence. -/
theorem MusielakOrliczSpace.exists_subseq_weak_tendsto {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : X → ℝ → ℝ} [hΦ : Fact (IsGenNFunction Φ)] {μ : Measure X} [SigmaFinite μ]
    {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn Set.univ Φ ℓ m)
    {u : ℕ → MusielakOrliczSpace E Φ μ} (hbdd : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) :
    ∃ u₀ : MusielakOrliczSpace E Φ μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (MusielakOrliczSpace E Φ μ) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (MusielakOrliczSpace E Φ μ) u₀)) := by
  obtain ⟨R, hR⟩ := hbdd
  have hrefl := MusielakOrliczSpace.surjective_inclusionInDoubleDual
    (E := E) (μ := μ) hℓ hℓm hsc
  have hK : IsCompact (toWeakSpace ℝ (MusielakOrliczSpace E Φ μ) '' Metric.closedBall 0 R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R
  have hseq := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK
  have hmem : ∀ n, toWeakSpace ℝ (MusielakOrliczSpace E Φ μ) (u n) ∈
      toWeakSpace ℝ (MusielakOrliczSpace E Φ μ) '' Metric.closedBall 0 R :=
    fun n ↦ ⟨u n, by simpa [Metric.mem_closedBall, dist_zero_right] using hR n, rfl⟩
  obtain ⟨w, ⟨u₀, _, rfl⟩, φ, hφ_mono, hφ_lim⟩ := hseq hmem
  exact ⟨u₀, φ, hφ_mono, hφ_lim⟩

/-- Domain-authentic reflexivity witness: for any measurable variable exponent `p : ℝ → ℝ` with
`1 < r_lo ≤ p x ≤ r_hi`, `MusielakOrliczSpace ℝ (fun x t ↦ (p x)⁻¹ * |t| ^ p x) volume` is
reflexive. -/
theorem MusielakOrliczSpace.surjective_inclusionInDoubleDual_rpow_var {p : ℝ → ℝ} {r_lo r_hi : ℝ}
    (hr_lo : 1 < r_lo) (hlo_hi : r_lo ≤ r_hi) (hp_meas : Measurable p)
    (hp_bd : ∀ x : ℝ, r_lo ≤ p x ∧ p x ≤ r_hi)
    [Fact (IsGenNFunction fun x t ↦ (p x)⁻¹ * |t| ^ p x)] :
    Function.Surjective
      (inclusionInDoubleDual ℝ
        (MusielakOrliczSpace ℝ (fun x t ↦ (p x)⁻¹ * |t| ^ p x) volume)) :=
  MusielakOrliczSpace.surjective_inclusionInDoubleDual hr_lo hlo_hi
    (isGenNFunction_rpow_var hr_lo hlo_hi hp_meas hp_bd).2.1

end Reflexivity

end MeasureTheory
