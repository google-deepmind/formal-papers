/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RandomFourier

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Empirical Fourier Feature Approximation for Shift-Invariant Kernels

This module builds on the Bochner cosine spectral representation in
`PaperLib.Analysis.Fourier.RandomFourier` (`MeasureTheory.IsShiftInvariantPosSemidefKernel` and
`MeasureTheory.exists_probabilityMeasure_integral_cos_eq`) to prove uniform deterministic
empirical cosine feature approximation on closed Euclidean balls. Compact-ball tail truncation,
open-ball disjointification on compact sets, and integer frequency-count rounding produce an
empirical cosine average uniformly approximating `f x y` to arbitrary precision `ε ∈ (0, 1)` on
`Metric.closedBall 0 R × Metric.closedBall 0 R`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `MeasureTheory.exists_cos_empirical_approx_of_shiftInvariant_posSemidef`: uniform empirical
  cosine feature approximation on `Metric.closedBall 0 R × Metric.closedBall 0 R`.
* `MeasureTheory.isShiftInvariantPosSemidefKernel_cos_inner` and
  `MeasureTheory.exists_nonconstant_isShiftInvariantPosSemidefKernel`: single-frequency cosine
  inner-product kernels and a non-constant witness on `EuclideanSpace ℝ (Fin 2)`.

## References

* S. Bochner, *Harmonic Analysis and the Theory of Probability*, University of California Press,
  1955 (`doi:10.1525/9780520345294`).
* A. Rahimi and B. Recht, *Random Features for Large-Scale Kernel Machines*, Advances in Neural
  Information Processing Systems **20** (2007), 1177–1184.
* F. Liu, X. Huang, Y. Chen, and J. A. K. Suykens, *Random Features for Kernel Approximation: A
  Survey on Algorithms, Theory, and Beyond*, IEEE Trans. Pattern Anal. Mach. Intell. **44** (2022),
  7128–7148 (`doi:10.1109/tpami.2021.3097011`).
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990 (`doi:10.1002/9781118165621`).
* Stanislav Budzinskiy, *When big data actually are low-rank, or entrywise approximation of
  certain function-generated matrices*, arXiv:2407.03250 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Function
open scoped Topology

namespace MeasureTheory

private lemma exists_closedBall_compl_measureReal_lt {m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, μ.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (K : ℝ))ᶜ < η := by
  let B : ℕ → Set (EuclideanSpace ℝ (Fin m)) :=
    fun K ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (K : ℝ)
  have hmono : Monotone B := fun _ _ hjk ↦
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hjk)
  have huniv : (⋃ K : ℕ, B K) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun q ↦ Set.mem_iUnion.mpr ⟨⌈‖q‖⌉₊, ?_⟩
    simp [B, dist_zero_right, Nat.le_ceil]
  have htend_enn : Filter.Tendsto (μ ∘ B) Filter.atTop (nhds 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rwa [huniv, measure_univ] at h
  have htend_real : Filter.Tendsto (fun K ↦ μ.real (B K)) Filter.atTop (nhds 1) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend_enn
  obtain ⟨K, hK⟩ := ((tendsto_order.mp htend_real).1 (1 - η) (by linarith)).exists
  refine ⟨K, ?_⟩
  have hcompl : μ.real (B K)ᶜ = 1 - μ.real (B K) :=
    probReal_compl_eq_one_sub measurableSet_closedBall
  linarith

private lemma exists_measurable_partition_closedBall {m : ℕ}
    (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (A : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin m)))
      (c : Fin (N + 1) → EuclideanSpace ℝ (Fin m)),
      (∀ k, MeasurableSet (A k)) ∧
      Pairwise (Disjoint on A) ∧
      (⋃ k, A k) = Set.univ ∧
      A 0 = (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) K)ᶜ ∧
      c 0 = 0 ∧
      ∀ (j : Fin N), ∀ q ∈ A j.succ, ‖q - c j.succ‖ < δ := by
  classical
  let B0 : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 K
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) K).elim_finite_subcover
    (fun q : EuclideanSpace ℝ (Fin m) ↦ Metric.ball q δ)
    (fun _ ↦ Metric.isOpen_ball)
    (fun q _ ↦ Set.mem_iUnion.mpr ⟨q, Metric.mem_ball_self hδ⟩)
  let N := s.card
  let e : Fin N ≃ s := s.equivFin.symm
  let qpt : Fin N → EuclideanSpace ℝ (Fin m) := fun j ↦ (e j).val
  have hcover : B0 ⊆ ⋃ j : Fin N, Metric.ball (qpt j) δ := by
    intro z hz
    obtain ⟨w, hw_mem_iUnion⟩ := Set.mem_iUnion.mp (hs hz)
    obtain ⟨hw_s, hw_ball⟩ := Set.mem_iUnion.mp hw_mem_iUnion
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨w, hw_s⟩, by simpa [qpt] using hw_ball⟩
  let E : Fin N → Set (EuclideanSpace ℝ (Fin m)) := fun j ↦
    (B0 ∩ Metric.ball (qpt j) δ) \ ⋃ l ∈ Finset.univ.filter (· < j), Metric.ball (qpt l) δ
  let A : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin m)) := Fin.cases B0ᶜ E
  let c : Fin (N + 1) → EuclideanSpace ℝ (Fin m) := Fin.cases 0 qpt
  refine ⟨N, A, c, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro k
    refine Fin.cases ?_ ?_ k
    · exact measurableSet_closedBall.compl
    · intro j
      exact (measurableSet_closedBall.inter measurableSet_ball).diff
        (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_ball)
  · intro k₁ k₂ hk
    induction k₁ using Fin.cases with
    | zero =>
      induction k₂ using Fin.cases with
      | zero => exact (hk rfl).elim
      | succ j₂ =>
        refine Set.disjoint_left.mpr fun z hz0 hzj ↦ hz0 hzj.1.1
    | succ j₁ =>
      induction k₂ using Fin.cases with
      | zero =>
        refine Set.disjoint_left.mpr fun z hzj hz0 ↦ hz0 hzj.1.1
      | succ j₂ =>
        have hne : j₁ ≠ j₂ := fun h ↦ hk (congrArg Fin.succ h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ hz2.2 ?_
          exact Set.mem_iUnion₂.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hz1.1.2⟩
        · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ hz1.2 ?_
          exact Set.mem_iUnion₂.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hz2.1.2⟩
  · refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    by_cases hz : z ∈ B0
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hz)
      let S : Finset (Fin N) := Finset.univ.filter fun l ↦ z ∈ Metric.ball (qpt l) δ
      have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let j₀ := S.min' hS
      have hj₀_mem : z ∈ Metric.ball (qpt j₀) δ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      refine Set.mem_iUnion.mpr ⟨j₀.succ, ⟨⟨hz, hj₀_mem⟩, ?_⟩⟩
      intro hprev
      obtain ⟨l, hl_filt, hl_ball⟩ := Set.mem_iUnion₂.mp hprev
      have hl_lt : l < j₀ := (Finset.mem_filter.mp hl_filt).2
      have hl_in_S : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_ball⟩
      exact not_le_of_gt hl_lt (Finset.min'_le S l hl_in_S)
    · exact Set.mem_iUnion.mpr ⟨0, hz⟩
  · intro j q hq
    simpa [A, c, E, Metric.mem_ball, dist_eq_norm] using hq.1.2

private lemma integral_cos_approx_weighted_sum {m : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure μ]
    {R ε : ℝ} (hR : 0 < R) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (N : ℕ) (p : Fin (N + 1) → ℝ) (c : Fin (N + 1) → EuclideanSpace ℝ (Fin m)),
      (∀ k, 0 ≤ p k) ∧
      ∑ k : Fin (N + 1), p k = 1 ∧
      ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ ≤ 2 * R →
        |∫ q, Real.cos (2 * Real.pi * @inner ℝ _ _ q z) ∂μ -
          ∑ k : Fin (N + 1), p k * Real.cos (2 * Real.pi * @inner ℝ _ _ (c k) z)| ≤
          2 * ε / 3 := by
  have hη : 0 < (ε * ε) / 6 := by positivity
  obtain ⟨K, hK_tail⟩ := exists_closedBall_compl_measureReal_lt μ hη
  have hpi : 0 < Real.pi := Real.pi_pos
  let δ : ℝ := ε / (12 * Real.pi * R)
  have hδ : 0 < δ := by positivity
  obtain ⟨N, A, c, hA_meas, hA_disj, hA_univ, hA0, _hc0, hA_ball⟩ :=
    exists_measurable_partition_closedBall (m := m) (K : ℝ) hδ
  let p : Fin (N + 1) → ℝ := fun k ↦ μ.real (A k)
  have hp_nonneg : ∀ k, 0 ≤ p k := fun _ ↦ measureReal_nonneg
  have hbiUnion : (⋃ k ∈ (Finset.univ : Finset (Fin (N + 1))), A k) = Set.univ := by
    simpa using hA_univ
  have hA_pw : Set.Pairwise (↑(Finset.univ : Finset (Fin (N + 1)))) (Disjoint on A) :=
    fun _ _ _ _ hne ↦ hA_disj hne
  have hp_sum : ∑ k : Fin (N + 1), p k = 1 := by
    have h1 :
        ∫ _ : EuclideanSpace ℝ (Fin m) in
          (⋃ k ∈ (Finset.univ : Finset (Fin (N + 1))), A k), (1 : ℝ) ∂μ =
          ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))), ∫ _ in A k, (1 : ℝ) ∂μ :=
      integral_biUnion_finset Finset.univ (fun k _ ↦ hA_meas k) hA_pw
        (fun _ _ ↦ integrableOn_const (hs := measure_ne_top μ _))
    rw [hbiUnion, Measure.restrict_univ] at h1
    simpa [p] using h1.symm
  refine ⟨N, p, c, hp_nonneg, hp_sum, fun z hz ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun q ↦ Real.cos (2 * Real.pi * @inner ℝ _ _ q z)
  have hg_cont : Continuous g :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.inner continuous_const))
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ by simp [g, Real.abs_cos_le_one])
  have hg_split : ∫ q, g q ∂μ = ∑ k : Fin (N + 1), ∫ q in A k, g q ∂μ := by
    have h := integral_biUnion_finset Finset.univ (fun k _ ↦ hA_meas k) hA_pw
      (fun _ _ ↦ hg_int.integrableOn)
    rwa [hbiUnion, Measure.restrict_univ] at h
  have hdiff_eq :
      ∫ q, g q ∂μ - ∑ k : Fin (N + 1), p k * g (c k) =
        ∑ k : Fin (N + 1), ∫ q in A k, (g q - g (c k)) ∂μ := by
    rw [hg_split, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : p k * g (c k) = ∫ _ in A k, g (c k) ∂μ := by simp [p]
    rw [hconst, ← integral_sub hg_int.integrableOn (integrableOn_const (hs := measure_ne_top μ _))]
  change |∫ q, g q ∂μ - ∑ k : Fin (N + 1), p k * g (c k)| ≤ 2 * ε / 3
  rw [hdiff_eq, ← Real.norm_eq_abs]
  have hsum_norm :
      ‖∑ k : Fin (N + 1), ∫ q in A k, (g q - g (c k)) ∂μ‖ ≤
        ‖∫ q in A 0, (g q - g (c 0)) ∂μ‖ +
          ∑ j : Fin N, ‖∫ q in A j.succ, (g q - g (c j.succ)) ∂μ‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_succ]
  have h0_bound : ‖∫ q in A 0, (g q - g (c 0)) ∂μ‖ ≤ ε / 3 := by
    have hle2 : ‖∫ q in A 0, (g q - g (c 0)) ∂μ‖ ≤ 2 * μ.real (A 0) := by
      refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (A 0)) fun q _ ↦ ?_
      rw [Real.norm_eq_abs]
      calc
        |g q - g (c 0)| ≤ |g q| + |g (c 0)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
    have hμA0 : μ.real (A 0) < ε * ε / 6 := hA0 ▸ hK_tail
    have hε_sq : ε * ε ≤ ε := mul_le_of_le_one_right hε0.le hε1.le
    linarith
  have hsucc_bound :
      ∀ j : Fin N, ‖∫ q in A j.succ, (g q - g (c j.succ)) ∂μ‖ ≤ (ε / 3) * p j.succ := by
    intro j
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (A j.succ)) fun q hq ↦ ?_
    rw [Real.norm_eq_abs]
    have hq_norm : ‖q - c j.succ‖ ≤ δ := (hA_ball j q hq).le
    calc
      |g q - g (c j.succ)|
          ≤ |2 * Real.pi * @inner ℝ _ _ q z - 2 * Real.pi * @inner ℝ _ _ (c j.succ) z| :=
        Real.abs_cos_sub_cos_le _ _
      _ = |2 * Real.pi * @inner ℝ _ _ (q - c j.succ) z| := by
        rw [inner_sub_left, mul_sub]
      _ = (2 * Real.pi) * |@inner ℝ _ _ (q - c j.succ) z| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ (2 * Real.pi) * (‖q - c j.succ‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ (2 * Real.pi) * (δ * (2 * R)) := by gcongr
      _ = ε / 3 := by
        dsimp [δ]
        field_simp
        ring
  have hsum_succ :
      ∑ j : Fin N, ‖∫ q in A j.succ, (g q - g (c j.succ)) ∂μ‖ ≤ ε / 3 := by
    have h1 :
        ∑ j : Fin N, ‖∫ q in A j.succ, (g q - g (c j.succ)) ∂μ‖ ≤
          (ε / 3) * ∑ j : Fin N, p j.succ := by
      calc
        ∑ j : Fin N, ‖∫ q in A j.succ, (g q - g (c j.succ)) ∂μ‖
            ≤ ∑ j : Fin N, (ε / 3) * p j.succ := Finset.sum_le_sum fun j _ ↦ hsucc_bound j
        _ = (ε / 3) * ∑ j : Fin N, p j.succ := (Finset.mul_sum _ _ _).symm
    have hp_tail_le : ∑ j : Fin N, p j.succ ≤ 1 := by
      have hp0 : 0 ≤ p 0 := hp_nonneg 0
      have hsplit : p 0 + ∑ j : Fin N, p j.succ = 1 := by
        rwa [Fin.sum_univ_succ] at hp_sum
      linarith
    nlinarith
  linarith

private lemma exists_empirical_index_approx {N : ℕ}
    {p : Fin (N + 1) → ℝ} (hp_nonneg : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin (N + 1), p k = 1) {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : ℕ) (_ : 0 < ρ) (idx : Fin ρ → Fin (N + 1)),
      ∀ h : Fin (N + 1) → ℝ, (∀ k, |h k| ≤ 1) →
        |∑ k : Fin (N + 1), p k * h k - (1 / (ρ : ℝ)) * ∑ i : Fin ρ, h (idx i)| ≤ η := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_nat_gt ((2 * (N : ℝ)) / η)
  let ρ : ℕ := ρ₀ + 1
  have hρ_pos : 0 < ρ := Nat.succ_pos ρ₀
  have hρ_real_pos : 0 < (ρ : ℝ) := Nat.cast_pos.mpr hρ_pos
  have hN_div_le : (2 * (N : ℝ)) / (ρ : ℝ) ≤ η := by
    have hlt : (2 * (N : ℝ)) / η < (ρ : ℝ) := by
      refine hρ₀.trans ?_
      exact_mod_cast Nat.lt_succ_self ρ₀
    have hmul : 2 * (N : ℝ) < η * (ρ : ℝ) := by
      have h := (div_lt_iff₀ hη).mp hlt
      linarith
    exact (div_le_iff₀ hρ_real_pos).mpr hmul.le
  let cntTail : Fin N → ℕ := fun j ↦ ⌊(ρ : ℝ) * p j.succ⌋₊
  have hcntTail_le : ∀ j : Fin N, (cntTail j : ℝ) ≤ (ρ : ℝ) * p j.succ := fun j ↦
    Nat.floor_le (mul_nonneg hρ_real_pos.le (hp_nonneg j.succ))
  have hcntTail_lt : ∀ j : Fin N, (ρ : ℝ) * p j.succ < (cntTail j : ℝ) + 1 := fun j ↦
    Nat.lt_floor_add_one _
  have hsum_tail_le : ∑ j : Fin N, cntTail j ≤ ρ := by
    have hcast : ((∑ j : Fin N, cntTail j : ℕ) : ℝ) ≤ (ρ : ℝ) := by
      rw [Nat.cast_sum]
      calc
        ∑ j : Fin N, (cntTail j : ℝ)
            ≤ ∑ j : Fin N, (ρ : ℝ) * p j.succ := Finset.sum_le_sum fun j _ ↦ hcntTail_le j
        _ = (ρ : ℝ) * ∑ j : Fin N, p j.succ := (Finset.mul_sum _ _ _).symm
        _ ≤ (ρ : ℝ) * 1 := by
          have hp0 : 0 ≤ p 0 := hp_nonneg 0
          have hsplit : p 0 + ∑ j : Fin N, p j.succ = 1 := by
            rwa [Fin.sum_univ_succ] at hp_sum
          exact mul_le_mul_of_nonneg_left (by linarith) hρ_real_pos.le
        _ = (ρ : ℝ) := mul_one _
    exact Nat.cast_le.mp hcast
  let cnt : Fin (N + 1) → ℕ := Fin.cases (ρ - ∑ j : Fin N, cntTail j) cntTail
  have hcnt_sum : ∑ k : Fin (N + 1), cnt k = ρ := by
    rw [Fin.sum_univ_succ]
    simp [cnt, Nat.sub_add_cancel hsum_tail_le]
  let S := Σ k : Fin (N + 1), Fin (cnt k)
  have hcard : Fintype.card S = ρ := by
    simp [S, hcnt_sum]
  let equiv : Fin ρ ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let idx : Fin ρ → Fin (N + 1) := fun i ↦ (equiv i).1
  have hdiff_tail : ∀ j : Fin N, |p j.succ - (cnt j.succ : ℝ) / (ρ : ℝ)| ≤ 1 / (ρ : ℝ) := by
    intro j
    have h1 : (cnt j.succ : ℝ) / (ρ : ℝ) ≤ p j.succ := by
      simp only [cnt, Fin.cases_succ]
      exact (div_le_iff₀ hρ_real_pos).mpr (by linarith [hcntTail_le j])
    have h2 : p j.succ ≤ (cnt j.succ : ℝ) / (ρ : ℝ) + 1 / (ρ : ℝ) := by
      simp only [cnt, Fin.cases_succ, ← add_div]
      exact (le_div_iff₀ hρ_real_pos).mpr (by linarith [hcntTail_lt j])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_zero : |p 0 - (cnt 0 : ℝ) / (ρ : ℝ)| ≤ (N : ℝ) / (ρ : ℝ) := by
    have hcnt0 :
        (cnt 0 : ℝ) / (ρ : ℝ) = 1 - ∑ j : Fin N, (cnt j.succ : ℝ) / (ρ : ℝ) := by
      simp only [cnt, Fin.cases_zero, Fin.cases_succ]
      rw [Nat.cast_sub hsum_tail_le, Nat.cast_sum, sub_div, div_self hρ_real_pos.ne',
        Finset.sum_div]
    have hp0_eq : p 0 = 1 - ∑ j : Fin N, p j.succ := by
      have hsplit : p 0 + ∑ j : Fin N, p j.succ = 1 := by
        rwa [Fin.sum_univ_succ] at hp_sum
      linarith
    have hsub :
        p 0 - (cnt 0 : ℝ) / (ρ : ℝ) =
          -∑ j : Fin N, (p j.succ - (cnt j.succ : ℝ) / (ρ : ℝ)) := by
      rw [hp0_eq, hcnt0, Finset.sum_sub_distrib]
      ring
    rw [hsub, abs_neg]
    calc
      |∑ j : Fin N, (p j.succ - (cnt j.succ : ℝ) / (ρ : ℝ))|
          ≤ ∑ j : Fin N, |p j.succ - (cnt j.succ : ℝ) / (ρ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, (1 / (ρ : ℝ)) := Finset.sum_le_sum fun j _ ↦ hdiff_tail j
      _ = (N : ℝ) / (ρ : ℝ) := by simp [div_eq_mul_inv]
  have hsum_diff : ∑ k : Fin (N + 1), |p k - (cnt k : ℝ) / (ρ : ℝ)| ≤ η := by
    rw [Fin.sum_univ_succ]
    have htail_sum :
        ∑ j : Fin N, |p j.succ - (cnt j.succ : ℝ) / (ρ : ℝ)| ≤ (N : ℝ) / (ρ : ℝ) := by
      calc
        ∑ j : Fin N, |p j.succ - (cnt j.succ : ℝ) / (ρ : ℝ)|
            ≤ ∑ _j : Fin N, (1 / (ρ : ℝ)) := Finset.sum_le_sum fun j _ ↦ hdiff_tail j
        _ = (N : ℝ) / (ρ : ℝ) := by simp [div_eq_mul_inv]
    have htwo : (N : ℝ) / (ρ : ℝ) + (N : ℝ) / (ρ : ℝ) = (2 * (N : ℝ)) / (ρ : ℝ) := by ring
    linarith
  refine ⟨ρ, hρ_pos, idx, fun h hh ↦ ?_⟩
  have hsum_idx : ∑ i : Fin ρ, h (idx i) = ∑ k : Fin (N + 1), (cnt k : ℝ) * h k := by
    calc
      ∑ i : Fin ρ, h (idx i) = ∑ s : S, h s.1 :=
        Equiv.sum_comp equiv (fun s : S ↦ h s.1)
      _ = ∑ k : Fin (N + 1), ∑ _l : Fin (cnt k), h k :=
        Fintype.sum_sigma (fun s : S ↦ h s.1)
      _ = ∑ k : Fin (N + 1), (cnt k : ℝ) * h k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
  rw [hsum_idx, Finset.mul_sum]
  have hrewrite :
      ∑ k : Fin (N + 1), p k * h k - ∑ k : Fin (N + 1), 1 / (ρ : ℝ) * ((cnt k : ℝ) * h k) =
        ∑ k : Fin (N + 1), (p k - (cnt k : ℝ) / (ρ : ℝ)) * h k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hrewrite]
  calc
    |∑ k : Fin (N + 1), (p k - (cnt k : ℝ) / (ρ : ℝ)) * h k|
        ≤ ∑ k : Fin (N + 1), |(p k - (cnt k : ℝ) / (ρ : ℝ)) * h k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (N + 1), |p k - (cnt k : ℝ) / (ρ : ℝ)| * |h k| := by
      refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
    _ ≤ ∑ k : Fin (N + 1), |p k - (cnt k : ℝ) / (ρ : ℝ)| * 1 := by
      refine Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hh k) (abs_nonneg _)
    _ = ∑ k : Fin (N + 1), |p k - (cnt k : ℝ) / (ρ : ℝ)| := by simp
    _ ≤ η := hsum_diff

/-- **Uniform cosine empirical-feature approximation (Rahimi–Recht existence theorem).**
For any normalized continuous shift-invariant positive-semidefinite kernel `f` on
`EuclideanSpace ℝ (Fin m)`, radius `R > 0`, and precision `ε ∈ (0, 1)`, there exist `ρ > 0` and
frequency vectors `ω : Fin ρ → EuclideanSpace ℝ (Fin m)` whose empirical cosine average uniformly
approximates `f x y` within `ε` for all `x, y ∈ Metric.closedBall 0 R`. -/
theorem exists_cos_empirical_approx_of_shiftInvariant_posSemidef {m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsShiftInvariantPosSemidefKernel f)
    {R ε : ℝ} (hR : 0 < R) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (ρ : ℕ) (_ : 0 < ρ) (ω : Fin ρ → EuclideanSpace ℝ (Fin m)),
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
          |f x y - (1 / (ρ : ℝ)) * ∑ i : Fin ρ, Real.cos (@inner ℝ _ _ (ω i) (x - y))| ≤ ε := by
  rcases hf with ⟨hf_cont, ⟨κ, hκ0, hκ_eq⟩, hf_sym, hf_psd⟩
  have hκ_apply : ∀ z, κ z = f z 0 := fun z ↦ by
    rw [hκ_eq z 0, sub_zero]
  have hκ_cont : Continuous κ := by
    have hcont0 : Continuous (fun z ↦ f z 0) :=
      hf_cont.comp (continuous_id.prodMk continuous_const)
    simpa [← hκ_apply] using hcont0
  have hκ_sym : ∀ z, κ (-z) = κ z := fun z ↦ by
    calc
      κ (-z) = κ (0 - z) := by rw [zero_sub]
      _ = f 0 z := (hκ_eq 0 z).symm
      _ = f z 0 := hf_sym 0 z
      _ = κ z := (hκ_apply z).symm
  have hκ_psd : ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m)),
      (Matrix.of fun i j ↦ κ (x i - x j)).PosSemidef := fun n x ↦ by
    have hmat :
        (Matrix.of fun i j ↦ κ (x i - x j)) = (Matrix.of fun i j ↦ f (x i) (x j)) := by
      ext i j
      exact (hκ_eq (x i) (x j)).symm
    rw [hmat]
    exact hf_psd n x
  obtain ⟨μ, hμ_prob, hκ_int⟩ :=
    exists_probabilityMeasure_integral_cos_eq hκ_cont hκ0 hκ_sym hκ_psd
  have := hμ_prob
  obtain ⟨N, p, c, hp_nonneg, hp_sum, hquad⟩ :=
    integral_cos_approx_weighted_sum μ hR hε0 hε1
  obtain ⟨ρ, hρ_pos, idx, hround⟩ :=
    exists_empirical_index_approx hp_nonneg hp_sum (η := ε / 3) (by positivity)
  let ω : Fin ρ → EuclideanSpace ℝ (Fin m) := fun i ↦ (2 * Real.pi) • c (idx i)
  refine ⟨ρ, hρ_pos, ω, fun x hx y hy ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hy_norm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hxy_norm : ‖x - y‖ ≤ 2 * R := by
    calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ R + R := add_le_add hx_norm hy_norm
      _ = 2 * R := by ring
  have h1 :
      |κ (x - y) -
          ∑ k : Fin (N + 1), p k * Real.cos (2 * Real.pi * @inner ℝ _ _ (c k) (x - y))| ≤
        2 * ε / 3 := by
    rw [hκ_int (x - y)]
    exact hquad (x - y) hxy_norm
  have h2 :
      |∑ k : Fin (N + 1), p k * Real.cos (2 * Real.pi * @inner ℝ _ _ (c k) (x - y)) -
          (1 / (ρ : ℝ)) * ∑ i : Fin ρ, Real.cos (@inner ℝ _ _ (ω i) (x - y))| ≤
        ε / 3 := by
    have hω_cos : ∀ i : Fin ρ,
        Real.cos (@inner ℝ _ _ (ω i) (x - y)) =
          Real.cos (2 * Real.pi * @inner ℝ _ _ (c (idx i)) (x - y)) := fun i ↦ by
      simp [ω, real_inner_smul_left]
    simp_rw [hω_cos]
    exact hround (fun k ↦ Real.cos (2 * Real.pi * @inner ℝ _ _ (c k) (x - y)))
      (fun _ ↦ Real.abs_cos_le_one _)
  rw [hκ_eq x y]
  calc
    |κ (x - y) - (1 / (ρ : ℝ)) * ∑ i : Fin ρ, Real.cos (@inner ℝ _ _ (ω i) (x - y))|
        ≤ |κ (x - y) -
              ∑ k : Fin (N + 1), p k * Real.cos (2 * Real.pi * @inner ℝ _ _ (c k) (x - y))| +
            |∑ k : Fin (N + 1), p k * Real.cos (2 * Real.pi * @inner ℝ _ _ (c k) (x - y)) -
              (1 / (ρ : ℝ)) * ∑ i : Fin ρ, Real.cos (@inner ℝ _ _ (ω i) (x - y))| :=
      abs_sub_le _ _ _
    _ ≤ 2 * ε / 3 + ε / 3 := add_le_add h1 h2
    _ = ε := by ring

/-- Every single-frequency cosine kernel `(x, y) ↦ cos ⟪ω, x - y⟫_ℝ` on `EuclideanSpace ℝ (Fin m)`
is a normalized continuous shift-invariant positive-semidefinite kernel. -/
theorem isShiftInvariantPosSemidefKernel_cos_inner {m : ℕ}
    (ω : EuclideanSpace ℝ (Fin m)) :
    IsShiftInvariantPosSemidefKernel
      (fun x y : EuclideanSpace ℝ (Fin m) ↦ Real.cos (@inner ℝ _ _ ω (x - y))) := by
  refine ⟨?_, ⟨fun z ↦ Real.cos (@inner ℝ _ _ ω z), by simp, fun _ _ ↦ rfl⟩, ?_, ?_⟩
  · exact Real.continuous_cos.comp
      (continuous_const.inner (continuous_fst.sub continuous_snd))
  · intro x y
    dsimp only
    have hneg : @inner ℝ _ _ ω (x - y) = -@inner ℝ _ _ ω (y - x) := by
      rw [← neg_sub y x, inner_neg_right]
    rw [hneg, Real.cos_neg]
  · intro n x
    have hrff : ∀ a b, ProbabilityTheory.rffKernel (fun _ : Fin 1 ↦ ω) a b =
        Real.cos (@inner ℝ _ _ ω (a - b)) := fun a b ↦ by
      simp [ProbabilityTheory.rffKernel_def]
    have hpsd := TauCeti.posSemidef_iff_finite_sum.mp
      (ProbabilityTheory.posSemidef_rffKernel (fun _ : Fin 1 ↦ ω))
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j
      simpa [Matrix.conjTranspose_apply, hrff] using
        ProbabilityTheory.rffKernel_symm (fun _ : Fin 1 ↦ ω) (x j) (x i)
    · have h := hpsd.2 x v
      refine h.trans_eq ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, hrff]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- Non-constant witness on `EuclideanSpace ℝ (Fin 2)` certifying that
`IsShiftInvariantPosSemidefKernel` is inhabited by non-constant kernels. -/
theorem exists_nonconstant_isShiftInvariantPosSemidefKernel :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      IsShiftInvariantPosSemidefKernel f ∧
      ∃ x y : EuclideanSpace ℝ (Fin 2), f x y ≠ f 0 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x y ↦ Real.cos (@inner ℝ _ _ e₀ (x - y))
  refine ⟨f, isShiftInvariantPosSemidefKernel_cos_inner e₀,
    EuclideanSpace.single 0 Real.pi, 0, ?_⟩
  have h1 : f (EuclideanSpace.single 0 Real.pi) 0 = -1 := by
    simp [f, e₀, EuclideanSpace.inner_single_left]
  have h2 : f 0 0 = 1 := by
    simp [f]
  rw [h1, h2]
  norm_num

end MeasureTheory
