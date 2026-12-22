/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.FiniteRankInertia
public import PaperLib.Analysis.Spectral.RieszProjection.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
public import TauCeti.Analysis.Normed.Operator.Resolvent.Perturbation

import TauCeti.Analysis.Contour.Cycle.Residue

/-!
# Self-Adjoint Operators with Compact Resolvent: Perturbations and Spectral Counts

Develops bounded perturbation stability, real-cutoff resolvent existence, Riesz-circle spectral
projections, and the negative spectral counting function `LinearPMap.negSpectralCountBelow` for
unbounded self-adjoint operators with compact resolvent on a complex Hilbert space `H`.

## Main results

* `LinearPMap.mem_resolventSet_vadd_of_norm_mul_lt_one`, `LinearPMap.norm_resolvent_vadd_sub_le`,
  `LinearPMap.continuousOn_resolvent_vadd`: openness and norm-resolvent continuity under bounded
  perturbations `T ↦ T.toLinearMap +ᵥ A`.
* `LinearPMap.hasCompactResolvent_perturb_bounded`: bounded perturbations preserve
  compactness of the resolvent.
* `LinearPMap.exists_mem_resolventSet_pos_neg_of_hasCompactResolvent`: existence of symmetric real
  cutoffs `±Λ ∈ A.continuousResolventSet` (`Λ > 0`).
* `LinearPMap.negSpectralCountBelow`, `LinearPMap.negSpectralCountBelow_eq_ncard`,
  `LinearPMap.negSpectralCountBelow_add_finrank_rieszProjection`,
  `LinearPMap.negSpectralCountBelow_eq_finrank_rieszProjection_of_zero_mem_resolventSet`:
  spectral count of eigenvalues in `(-Λ, 0)` via the Dunford–Riesz integral `∮_C z R(z, A) dz`.

All declarations are verified under standard Lean axioms.

## References

* Anik Chakraborty, Varinder Kumar, *Fredholm Theory on Twisted Hilbert Scales: A
  Frame-Theoretic Approach to Half-Integer Fourier Modes*, arXiv:2601.10753 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Topology ContinuousLinearMap InnerProductSpace TauCeti.Contour
open scoped InnerProductSpace Interval

namespace LinearPMap

section BoundedPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma vadd_vadd_clm (T₁ T₂ : H →L[ℂ] H) (A : H →ₗ.[ℂ] H) :
    T₁.toLinearMap +ᵥ (T₂.toLinearMap +ᵥ A) = (T₁ + T₂).toLinearMap +ᵥ A := by
  refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
  rw [LinearPMap.vadd_apply, LinearPMap.vadd_apply, LinearPMap.vadd_apply]
  simp [add_assoc]

omit [CompleteSpace H] in
private lemma sub_vadd_vadd_clm (T T₀ : H →L[ℂ] H) (A : H →ₗ.[ℂ] H) :
    (T - T₀).toLinearMap +ᵥ (T₀.toLinearMap +ᵥ A) = T.toLinearMap +ᵥ A := by
  rw [vadd_vadd_clm, sub_add_cancel]

/-- A resolvent point `z` of `A` persists under a bounded perturbation `T` whenever
`‖T‖ * ‖A.resolvent z‖ < 1`. -/
theorem mem_resolventSet_vadd_of_norm_mul_lt_one {A : H →ₗ.[ℂ] H} {z : ℂ}
    (hz : z ∈ A.continuousResolventSet) {T : H →L[ℂ] H} (h : ‖T‖ * ‖A.resolvent z‖ < 1) :
    z ∈ (T.toLinearMap +ᵥ A).continuousResolventSet :=
  ContinuousLinearMap.mem_continuousResolventSet_vadd T hz le_rfl h

/-- Norm difference bound for the resolvent of a small bounded perturbation `T.toLinearMap +ᵥ A`. -/
theorem norm_resolvent_vadd_sub_le {A : H →ₗ.[ℂ] H} {z : ℂ}
    (hz : z ∈ A.continuousResolventSet) {T : H →L[ℂ] H} (h : ‖T‖ * ‖A.resolvent z‖ < 1) :
    ‖(T.toLinearMap +ᵥ A).resolvent z - A.resolvent z‖ ≤
      ‖A.resolvent z‖ ^ 2 * ‖T‖ / (1 - ‖T‖ * ‖A.resolvent z‖) := by
  have hz' : z ∈ (T.toLinearMap +ᵥ A).continuousResolventSet :=
    mem_resolventSet_vadd_of_norm_mul_lt_one hz h
  have hdiff : (T.toLinearMap +ᵥ A).resolvent z - A.resolvent z =
      A.resolvent z * T * (T.toLinearMap +ᵥ A).resolvent z := by
    ext y
    set x : H := (T.toLinearMap +ᵥ A).resolvent z y
    have hx : x ∈ A.domain := resolvent_mem_domain hz' y
    have hsm : z • x - (T x + A ⟨x, hx⟩) = y := by
      have hs := smul_sub_apply_resolvent hz' y
      rwa [LinearPMap.vadd_apply] at hs
    have hA : (A.resolvent z) (y + T x) = x := by
      rw [show y + T x = z • x - A ⟨x, hx⟩ by rw [← hsm]; abel]
      exact A.resolvent_smul_sub_apply hz ⟨x, hx⟩
    rw [(A.resolvent z).map_add] at hA
    simp only [_root_.sub_apply, mul_apply_eq_comp]
    change x - A.resolvent z y = A.resolvent z (T x)
    rw [← eq_sub_iff_add_eq'] at hA
    exact hA.symm
  have hnorm : ‖(T.toLinearMap +ᵥ A).resolvent z‖ ≤
      ‖A.resolvent z‖ / (1 - ‖T‖ * ‖A.resolvent z‖) :=
    ContinuousLinearMap.norm_resolvent_vadd_le T hz le_rfl h
  have hden : 0 < 1 - ‖T‖ * ‖A.resolvent z‖ := sub_pos.mpr h
  calc
    ‖(T.toLinearMap +ᵥ A).resolvent z - A.resolvent z‖
        = ‖A.resolvent z * T * (T.toLinearMap +ᵥ A).resolvent z‖ := by rw [hdiff]
    _ ≤ ‖A.resolvent z * T‖ * ‖(T.toLinearMap +ᵥ A).resolvent z‖ := opNorm_comp_le _ _
    _ ≤ (‖A.resolvent z‖ * ‖T‖) * (‖A.resolvent z‖ / (1 - ‖T‖ * ‖A.resolvent z‖)) := by
      gcongr
      exact opNorm_comp_le _ _
    _ = ‖A.resolvent z‖ ^ 2 * ‖T‖ / (1 - ‖T‖ * ‖A.resolvent z‖) := by ring

/-- Openness of the set of bounded perturbations `T` keeping `z` in the resolvent set. -/
theorem isOpen_setOf_mem_resolventSet_vadd (A : H →ₗ.[ℂ] H) (z : ℂ) :
    IsOpen {T : H →L[ℂ] H | z ∈ (T.toLinearMap +ᵥ A).continuousResolventSet} := by
  rw [Metric.isOpen_iff]
  intro T₀ hT₀
  refine ⟨(‖(T₀.toLinearMap +ᵥ A).resolvent z‖ + 1)⁻¹, by positivity, fun T hT ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hT
  have hmul : ‖T - T₀‖ * ‖(T₀.toLinearMap +ᵥ A).resolvent z‖ < 1 := by
    have h1 : ‖T - T₀‖ * (‖(T₀.toLinearMap +ᵥ A).resolvent z‖ + 1) < 1 := by
      calc ‖T - T₀‖ * (‖(T₀.toLinearMap +ᵥ A).resolvent z‖ + 1)
          < (‖(T₀.toLinearMap +ᵥ A).resolvent z‖ + 1)⁻¹ *
              (‖(T₀.toLinearMap +ᵥ A).resolvent z‖ + 1) := by gcongr
        _ = 1 := inv_mul_cancel₀ (by positivity)
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)).trans_lt h1
  rw [Set.mem_ofPred_eq, ← sub_vadd_vadd_clm T T₀ A]
  exact mem_resolventSet_vadd_of_norm_mul_lt_one hT₀ hmul

/-- Operator-norm continuity of `T ↦ (T.toLinearMap +ᵥ A).resolvent z` on the open set where `z`
lies in the resolvent set. -/
theorem continuousOn_resolvent_vadd (A : H →ₗ.[ℂ] H) (z : ℂ) :
    ContinuousOn (fun T : H →L[ℂ] H ↦ (T.toLinearMap +ᵥ A).resolvent z)
      {T | z ∈ (T.toLinearMap +ᵥ A).continuousResolventSet} := by
  intro T₀ hT₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set M := ‖(T₀.toLinearMap +ᵥ A).resolvent z‖
  refine ⟨min (2 * (M + 1))⁻¹ (ε / (2 * M ^ 2 + 1)),
    lt_min (by positivity) (div_pos hε (by positivity)), fun T _ hT ↦ ?_⟩
  rw [dist_eq_norm] at hT ⊢
  have hhalf : ‖T - T₀‖ * M ≤ 1 / 2 := by
    have h1 : ‖T - T₀‖ * (2 * (M + 1)) < 1 := by
      calc ‖T - T₀‖ * (2 * (M + 1))
          < (2 * (M + 1))⁻¹ * (2 * (M + 1)) := by
            gcongr
            exact hT.trans_le (min_le_left _ _)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [norm_nonneg (T - T₀)]
  have hbd := norm_resolvent_vadd_sub_le (A := T₀.toLinearMap +ᵥ A) hT₀
    (hhalf.trans_lt (by norm_num))
  rw [sub_vadd_vadd_clm] at hbd
  have hden : (1 / 2 : ℝ) ≤ 1 - ‖T - T₀‖ * M := by linarith
  have hle : ‖(T.toLinearMap +ᵥ A).resolvent z - (T₀.toLinearMap +ᵥ A).resolvent z‖ ≤
      2 * M ^ 2 * ‖T - T₀‖ := by
    refine hbd.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg M) (norm_nonneg (T - T₀))]
  calc ‖(T.toLinearMap +ᵥ A).resolvent z - (T₀.toLinearMap +ᵥ A).resolvent z‖
      ≤ 2 * M ^ 2 * ‖T - T₀‖ := hle
    _ < (2 * M ^ 2 + 1) * (ε / (2 * M ^ 2 + 1)) := by
      have h2 : ‖T - T₀‖ < ε / (2 * M ^ 2 + 1) := hT.trans_le (min_le_right _ _)
      nlinarith [norm_nonneg (T - T₀), sq_nonneg M]
    _ = ε := by field_simp

private lemma exists_bound_resolvent_on_cycle {A : H →ₗ.[ℂ] H} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ Cycle.trace C, z ∈ A.continuousResolventSet ∧ ‖A.resolvent z‖ ≤ M := by
  have htr : Cycle.trace C ⊆ A.continuousResolventSet := Cycle.isIn_iff.mp hC
  rcases (Cycle.trace C).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun z hz ↦ (hemp ▸ hz : z ∈ (∅ : Set ℂ)).elim⟩
  · obtain ⟨z₀, _, hz₀⟩ := (Cycle.isCompact_trace C).exists_isMaxOn hne
      ((A.analyticOnNhd_resolvent.continuousOn.mono htr).norm)
    exact ⟨‖A.resolvent z₀‖, norm_nonneg _, fun z hz ↦ ⟨htr hz, hz₀ hz⟩⟩

private lemma exists_cycle_integral_bound (C : Cycle) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
      {f : ℂ → F} {B : ℝ}, (∀ s ∈ Cycle.trace C, ‖f s‖ ≤ B) →
        ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral f C‖ ≤ K * B :=
  ⟨‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * ∑ γ ∈ FreeAddCommGroup.support C,
      |(FreeAddCommGroup.coeff γ C : ℝ)| * ∫ t in Ι γ.a γ.b, ‖deriv γ t‖,
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (abs_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)),
    fun hf ↦ by
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left
        (Cycle.norm_integral_le_of_norm_le_const hf) (norm_nonneg _)).trans_eq ?_
      rw [← mul_assoc]⟩

/-- Stability of `C.IsIn (T.toLinearMap +ᵥ A).continuousResolventSet` under small bounded
perturbations. -/
theorem exists_pos_forall_isIn_resolventSet_vadd_cycle {A : H →ₗ.[ℂ] H} {T₀ : H →L[ℂ] H}
    {C : Cycle} (hC : C.IsIn (T₀.toLinearMap +ᵥ A).continuousResolventSet) :
    ∃ δ > 0, ∀ T : H →L[ℂ] H, ‖T - T₀‖ < δ →
      C.IsIn (T.toLinearMap +ᵥ A).continuousResolventSet := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_resolvent_on_cycle hC
  refine ⟨(M + 1)⁻¹, by positivity, fun T hT ↦ Cycle.isIn_iff.mpr fun z hz ↦ ?_⟩
  rw [← sub_vadd_vadd_clm T T₀ A]
  have h1 : ‖T - T₀‖ * (M + 1) < 1 := by
    calc ‖T - T₀‖ * (M + 1) < (M + 1)⁻¹ * (M + 1) := by gcongr
      _ = 1 := inv_mul_cancel₀ (by positivity)
  exact mem_resolventSet_vadd_of_norm_mul_lt_one (hM z hz).1
    ((mul_le_mul_of_nonneg_left ((hM z hz).2.trans (by linarith)) (norm_nonneg _)).trans_lt h1)

/-- Operator-norm continuity of `T ↦ (T.toLinearMap +ᵥ A).rieszProjection C` at `T₀` whenever
`C.IsIn (T₀.toLinearMap +ᵥ A).continuousResolventSet`. -/
theorem continuousAt_rieszProjection_vadd {A : H →ₗ.[ℂ] H} {T₀ : H →L[ℂ] H} {C : Cycle}
    (hC : C.IsIn (T₀.toLinearMap +ᵥ A).continuousResolventSet) :
    ContinuousAt (fun T : H →L[ℂ] H ↦ (T.toLinearMap +ᵥ A).rieszProjection C) T₀ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_resolvent_on_cycle hC
  obtain ⟨K, hK0, hK⟩ := exists_cycle_integral_bound C
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (2 * (M + 1))⁻¹ (ε / (K * (2 * M ^ 2) + 1)),
    lt_min (by positivity) (div_pos hε (by positivity)), fun T hT ↦ ?_⟩
  rw [dist_eq_norm] at hT ⊢
  have hhalf : ∀ z ∈ Cycle.trace C, ‖T - T₀‖ * ‖(T₀.toLinearMap +ᵥ A).resolvent z‖ ≤ 1 / 2 :=
    fun z hz ↦ by
      have h1 : ‖T - T₀‖ * (2 * (M + 1)) < 1 := by
        calc ‖T - T₀‖ * (2 * (M + 1))
            < (2 * (M + 1))⁻¹ * (2 * (M + 1)) := by
              gcongr
              exact hT.trans_le (min_le_left _ _)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      have h2 : ‖(T₀.toLinearMap +ᵥ A).resolvent z‖ ≤ M + 1 := (hM z hz).2.trans (by linarith)
      nlinarith [norm_nonneg (T - T₀)]
  have hCT : C.IsIn (T.toLinearMap +ᵥ A).continuousResolventSet :=
    Cycle.isIn_iff.mpr fun z hz ↦ by
      rw [← sub_vadd_vadd_clm T T₀ A]
      exact mem_resolventSet_vadd_of_norm_mul_lt_one (hM z hz).1
        ((hhalf z hz).trans_lt (by norm_num))
  rw [rieszProjection_def, rieszProjection_def, rieszIntegral_def, rieszIntegral_def, ← smul_sub,
    ← Cycle.integral_sub
      (by
        simpa only [one_smul] using
          ((T.toLinearMap +ᵥ A).analyticOnNhd_resolvent.continuousOn.mono
            (Cycle.isIn_iff.mp hCT)))
      (by
        simpa only [one_smul] using
          ((T₀.toLinearMap +ᵥ A).analyticOnNhd_resolvent.continuousOn.mono
            (Cycle.isIn_iff.mp hC)))]
  have hbd : ∀ z ∈ Cycle.trace C,
      ‖(1 : ℂ) • (T.toLinearMap +ᵥ A).resolvent z -
          (1 : ℂ) • (T₀.toLinearMap +ᵥ A).resolvent z‖ ≤
        2 * M ^ 2 * ‖T - T₀‖ := fun z hz ↦ by
    simp only [one_smul]
    have hle := norm_resolvent_vadd_sub_le (A := T₀.toLinearMap +ᵥ A) (hM z hz).1
      ((hhalf z hz).trans_lt (by norm_num))
    rw [sub_vadd_vadd_clm] at hle
    refine hle.trans ?_
    have hden : (1 / 2 : ℝ) ≤ 1 - ‖T - T₀‖ * ‖(T₀.toLinearMap +ᵥ A).resolvent z‖ := by
      linarith [hhalf z hz]
    rw [div_le_iff₀ (by linarith)]
    have hMz : ‖(T₀.toLinearMap +ᵥ A).resolvent z‖ ^ 2 ≤ M ^ 2 := by
      gcongr
      exact (hM z hz).2
    have hnum : ‖(T₀.toLinearMap +ᵥ A).resolvent z‖ ^ 2 * ‖T - T₀‖ ≤ M ^ 2 * ‖T - T₀‖ :=
      mul_le_mul_of_nonneg_right hMz (norm_nonneg _)
    nlinarith [mul_nonneg (norm_nonneg (T - T₀)) (sq_nonneg M)]
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • Cycle.integral
          (fun z ↦ (1 : ℂ) • (T.toLinearMap +ᵥ A).resolvent z -
            (1 : ℂ) • (T₀.toLinearMap +ᵥ A).resolvent z) C‖
      ≤ K * (2 * M ^ 2 * ‖T - T₀‖) := hK hbd
    _ = (K * (2 * M ^ 2)) * ‖T - T₀‖ := by ring
    _ < (K * (2 * M ^ 2) + 1) * (ε / (K * (2 * M ^ 2) + 1)) := by
      have h2 : ‖T - T₀‖ < ε / (K * (2 * M ^ 2) + 1) := hT.trans_le (min_le_right _ _)
      have hKM : 0 ≤ K * (2 * M ^ 2) := by positivity
      nlinarith [norm_nonneg (T - T₀)]
    _ = ε := by field_simp

/-- Bounded perturbations of a self-adjoint operator preserve compact resolvents. -/
theorem hasCompactResolvent_perturb_bounded {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {T : H →L[ℂ] H} :
    (T.toLinearMap +ᵥ A).HasCompactResolvent := by
  set r : ℝ := ‖T‖ + 1
  have hr : 0 < r := by positivity
  set z : ℂ := Complex.I * (r : ℂ)
  have hzA : z ∈ A.continuousResolventSet := hA.mem_continuousResolventSet_I_mul hr.ne'
  have hnorm : ‖A.resolvent z‖ ≤ r⁻¹ := by
    simpa [z, abs_of_pos hr] using hA.norm_resolvent_I_mul_le hr.ne'
  have hmul : ‖T‖ * ‖A.resolvent z‖ < 1 := by
    calc ‖T‖ * ‖A.resolvent z‖ ≤ ‖T‖ * r⁻¹ := by gcongr
      _ < r * r⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ hr.ne'
  have hunit : IsUnit (1 - T * A.resolvent z) :=
    isUnit_one_sub_of_norm_lt_one ((opNorm_comp_le _ _).trans_lt hmul)
  have hres := T.isResolventAt_vadd_of_isUnit_one_sub_mul_resolvent hzA hunit
  refine HasCompactResolvent.of_isCompactOperator_resolvent hres.mem_continuousResolventSet ?_
  rw [resolvent_eq_of_isResolventAt hres]
  exact IsCompactOperator.comp_clm (hcomp.isCompactOperator_resolvent hzA) _

end BoundedPerturbation

section EigenbasisAndCutoffs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `A` is self-adjoint with an orthonormal eigenbasis `(κ, b, lam)` and `z` stays at positive
distance `c` from `{lam k}`, then `z ∈ A.continuousResolventSet`. -/
theorem IsSelfAdjoint.mem_resolventSet_of_eigenbasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {z : ℂ} {c : ℝ} (hc : 0 < c) (hdist : ∀ k, c ≤ ‖z - (lam k : ℂ)‖) :
    z ∈ A.continuousResolventSet := by
  refine hA.mem_continuousResolventSet_of_norm_le hc fun x ↦ ?_
  have hcoef (k : κ) : ⟪b k, z • (x : H) - A x⟫_ℂ = (z - (lam k : ℂ)) * ⟪b k, (x : H)⟫_ℂ := by
    obtain ⟨hk, hAk⟩ := heig k
    have hsym := hA.isFormalAdjoint ⟨b k, hk⟩ x
    simp only at hsym
    rw [inner_sub_right, inner_smul_right, ← hsym, hAk, inner_smul_left, conj_ofReal, sub_mul]
  have hsq : (c * ‖(x : H)‖) ^ 2 ≤ ‖z • (x : H) - A x‖ ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) ((b.hasSum_norm_inner_sq (x : H)).mul_left (c ^ 2))
      (b.hasSum_norm_inner_sq (z • (x : H) - A x))
    rw [hcoef, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hdist k) 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)
    two_ne_zero).1 hsq

/-- For any open interval `(a, b)` with `0 ≤ a < b`, a self-adjoint operator with compact resolvent
admits a cutoff `Λ ∈ Set.Ioo a b` such that both `±Λ` lie in `A.continuousResolventSet`. -/
theorem exists_mem_resolventSet_Ioo_of_hasCompactResolvent {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ Λ ∈ Set.Ioo a b,
      (Λ : ℂ) ∈ A.continuousResolventSet ∧ (-Λ : ℂ) ∈ A.continuousResolventSet := by
  obtain ⟨κ, hb, lam, heig⟩ :=
    hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcomp
  have hnorth := hcomp.northcott_norm_of_orthonormal hb.orthonormal heig
  have hfin : {k : κ | |lam k| ≤ b}.Finite := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hnorth.finite_le b
  have himg : ((fun k ↦ |lam k|) '' {k : κ | |lam k| ≤ b}).Finite := hfin.image _
  have huncount : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨Λ, hΛIoo, hΛnot⟩ := (huncount.sdiff himg).nonempty
  have hΛpos : 0 < Λ := ha.trans_lt hΛIoo.1
  have hne : ∀ k : κ, |lam k| ≠ Λ := fun k heq ↦ hΛnot ⟨k, heq.le.trans hΛIoo.2.le, heq⟩
  have hgap : ∃ c > 0, ∀ k : κ, c ≤ |Λ - (|lam k|)| := by
    by_cases hne_fin : hfin.toFinset.Nonempty
    · obtain ⟨k₀, hk₀, hmin⟩ :=
        Finset.exists_min_image hfin.toFinset (fun k ↦ |Λ - (|lam k|)|) hne_fin
      have hpos₀ : 0 < |Λ - (|lam k₀|)| := abs_pos.mpr (sub_ne_zero.mpr (hne k₀).symm)
      refine ⟨min |Λ - (|lam k₀|)| (b - Λ), lt_min hpos₀ (sub_pos.mpr hΛIoo.2), fun k ↦ ?_⟩
      by_cases hk : |lam k| ≤ b
      · exact (min_le_left _ _).trans (hmin k (hfin.mem_toFinset.mpr hk))
      · push Not at hk
        refine (min_le_right _ _).trans ?_
        rw [abs_sub_comm, abs_of_pos (by linarith [hΛIoo.2])]
        linarith
    · refine ⟨b - Λ, sub_pos.mpr hΛIoo.2, fun k ↦ ?_⟩
      have hk : b < |lam k| := by
        by_contra hle
        exact hne_fin ⟨k, hfin.mem_toFinset.mpr (not_lt.mp hle)⟩
      rw [abs_sub_comm, abs_of_pos (by linarith [hΛIoo.2])]
      linarith
  obtain ⟨c, hc, hc_le⟩ := hgap
  refine ⟨Λ, hΛIoo, IsSelfAdjoint.mem_resolventSet_of_eigenbasis hA hb lam heig hc fun k ↦ ?_,
    IsSelfAdjoint.mem_resolventSet_of_eigenbasis hA hb lam heig hc fun k ↦ ?_⟩
  · have hnorm : ‖(Λ : ℂ) - (lam k : ℂ)‖ = |Λ - lam k| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact (hc_le k).trans (by
      calc |Λ - (|lam k|)| = |(|Λ|) - (|lam k|)| := by rw [abs_of_pos hΛpos]
        _ ≤ |Λ - lam k| := abs_abs_sub_abs_le_abs_sub Λ (lam k))
  · have hnorm : ‖(-Λ : ℂ) - (lam k : ℂ)‖ = |(-Λ) - lam k| := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have h2 : |Λ - (|lam k|)| ≤ |(-Λ) - lam k| := by
      calc |Λ - (|lam k|)| = |(|-Λ|) - (|lam k|)| := by rw [abs_neg, abs_of_pos hΛpos]
        _ ≤ |(-Λ) - lam k| := abs_abs_sub_abs_le_abs_sub (-Λ) (lam k)
    exact (hc_le k).trans h2

/-- A self-adjoint operator with compact resolvent admits a positive real cutoff `Λ > 0` such
that both `Λ` and `-Λ` lie in `A.continuousResolventSet`. -/
theorem exists_mem_resolventSet_pos_neg_of_hasCompactResolvent {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent) :
    ∃ Λ : ℝ, 0 < Λ ∧ (Λ : ℂ) ∈ A.continuousResolventSet ∧ (-Λ : ℂ) ∈ A.continuousResolventSet := by
  obtain ⟨Λ, hΛ, hpos, hneg⟩ :=
    exists_mem_resolventSet_Ioo_of_hasCompactResolvent hA hcomp le_rfl zero_lt_one
  exact ⟨Λ, hΛ.1, hpos, hneg⟩

end EigenbasisAndCutoffs

section RieszCircleAndNegCount

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A real-centered circle `circleCycle (c : ℂ) R` (`0 < R`) lies in the resolvent set of a
self-adjoint operator `A` whenever its two real endpoints `c ± R` lie in
`A.continuousResolventSet`. -/
theorem isIn_resolventSet_circleCycle_of_real {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c R : ℝ} (hR : 0 < R) (hplus : ((c + R : ℝ) : ℂ) ∈ A.continuousResolventSet)
    (hminus : ((c - R : ℝ) : ℂ) ∈ A.continuousResolventSet) :
    (circleCycle (c : ℂ) R).IsIn A.continuousResolventSet := by
  rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hR]
  intro z hz
  by_cases him : z.im = 0
  · have hdist : |z.re - c| = R := by
      have hnorm : ‖z - (c : ℂ)‖ = R := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hz
      have hz_eq : z - (c : ℂ) = ((z.re - c : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      rwa [hz_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
    rcases abs_eq hR.le |>.mp hdist with h1 | h2
    · have hz_eq : z = ((c + R : ℝ) : ℂ) := Complex.ext (by simp; linarith) (by simp [him])
      rwa [hz_eq]
    · have hz_eq : z = ((c - R : ℝ) : ℂ) := Complex.ext (by simp; linarith) (by simp [him])
      rwa [hz_eq]
  · exact hA.mem_continuousResolventSet_of_im_ne_zero him

/-- A real-centered circle `circleCycle (c : ℂ) R` (`0 < R`) whose real endpoints `c ± R` lie in
`A.continuousResolventSet` is a spectral cycle for `A.spectrum ∩ Metric.closedBall (c : ℂ) R`. -/
theorem isSpectralCycle_circleCycle_of_real {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {c R : ℝ} (hR : 0 < R) (hplus : ((c + R : ℝ) : ℂ) ∈ A.continuousResolventSet)
    (hminus : ((c - R : ℝ) : ℂ) ∈ A.continuousResolventSet) :
    A.IsSpectralCycle (A.spectrum ∩ Metric.closedBall (c : ℂ) R) (circleCycle (c : ℂ) R) := by
  have hC : (circleCycle (c : ℂ) R).IsIn A.continuousResolventSet :=
    isIn_resolventSet_circleCycle_of_real hA hR hplus hminus
  have hnot_sphere : ∀ z ∈ A.spectrum, dist z (c : ℂ) ≠ R := by
    intro z hz hdist
    have htr : z ∈ Cycle.trace (circleCycle (c : ℂ) R) := by
      rw [Cycle.trace_circleCycle, abs_of_pos hR]
      exact Metric.mem_sphere.mpr hdist
    exact (mem_spectrum_iff A z).mp hz (Cycle.isIn_iff.mp hC htr)
  refine
    { isIn_resolventSet := hC
      subset_spectrum := Set.inter_subset_left
      isCompact := (isCompact_closedBall (c : ℂ) R).inter_left A.isClosed_spectrum
      isClosed_sdiff := ?_
      windingNumber_eq_one := fun s hs ↦ ?_
      windingNumber_eq_zero := fun s hs ↦ ?_ }
  · have heq : A.spectrum \ (A.spectrum ∩ Metric.closedBall (c : ℂ) R) =
        A.spectrum ∩ (Metric.ball (c : ℂ) R)ᶜ := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_ball,
        Set.mem_compl_iff, not_and, not_le, not_lt]
      refine ⟨fun ⟨hz, hnot⟩ ↦ ⟨hz, (hnot hz).le⟩, fun ⟨hz, hge⟩ ↦ ⟨hz, fun _ ↦ ?_⟩⟩
      exact lt_of_le_of_ne hge (hnot_sphere z hz).symm
    rw [heq]
    exact A.isClosed_spectrum.inter Metric.isOpen_ball.isClosed_compl
  · exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
      (lt_of_le_of_ne (Metric.mem_closedBall.mp hs.2) (hnot_sphere s hs.1))
  · have hnot : ¬ dist s (c : ℂ) ≤ R := fun hle ↦ hs.2 ⟨hs.1, hle⟩
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le (not_le.mp hnot)

omit [CompleteSpace H] in
private lemma finite_setOf_dist_real_lt {A : H →ₗ.[ℂ] H} (hcomp : A.HasCompactResolvent)
    {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k) (c R : ℝ) :
    {k : κ | dist (lam k : ℂ) (c : ℂ) < R}.Finite := by
  have hnorth := hcomp.northcott_norm_of_orthonormal b.orthonormal heig
  refine (hnorth.finite_le (|c| + |R|)).subset fun k hk ↦ ?_
  have hk' : |lam k - c| < R := by
    rwa [Set.mem_ofPred_eq, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hk
  rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |lam k| ≤ |lam k - c| + |c| := by
    calc |lam k| = |(lam k - c) + c| := by congr 1; ring
      _ ≤ |lam k - c| + |c| := abs_add_le _ _
  linarith [le_abs_self R]

private lemma rieszIntegral_circleCycle_apply_basis {A : H →ₗ.[ℂ] H}
    {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {c : ℂ} {R : ℝ} (hC : (circleCycle c R).IsIn A.continuousResolventSet)
    {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (k : κ) :
    A.rieszIntegral φ (circleCycle c R) (b k) =
      ((Cycle.windingNumber (lam k : ℂ) (circleCycle c R) : ℂ) * φ (lam k : ℂ)) • b k := by
  have htr : Cycle.trace (circleCycle c R) ⊆ A.continuousResolventSet := Cycle.isIn_iff.mp hC
  have hnot : (lam k : ℂ) ∉ Cycle.trace (circleCycle c R) := by
    intro hmem
    obtain ⟨hk, hAk⟩ := heig k
    exact b.orthonormal.ne_zero k
      (congrArg Subtype.val (eq_zero_of_apply_eq_smul (htr hmem) ⟨b k, hk⟩ hAk))
  have hcongr : Cycle.integral (fun s ↦ φ s • A.resolvent s (b k)) (circleCycle c R) =
      Cycle.integral (fun s ↦ (φ s / (s - (lam k : ℂ))) • b k) (circleCycle c R) := by
    refine Cycle.integral_congr fun s hs ↦ ?_
    obtain ⟨hk, hAk⟩ := heig k
    rw [A.resolvent_apply_of_apply_eq_smul (htr hs) ⟨b k, hk⟩ hAk, smul_smul, div_eq_mul_inv,
      mul_comm]
  rw [A.rieszIntegral_apply hC hφ.continuous.continuousOn (b k), hcongr,
    Cycle.integral_smul_const,
    Cycle.cauchyIntegralFormula_nullHomologous isOpen_univ hφ.differentiableOn
      (Cycle.isIn_iff.mpr (Set.subset_univ _)) (Cycle.isNullHomologous_univ _) hnot,
    smul_smul]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  congr 1
  field_simp [h2pi]

private lemma rieszIntegral_circleCycle_eq_sum {A : H →ₗ.[ℂ] H}
    (hcomp : A.HasCompactResolvent) {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {c R : ℝ} (hR : 0 < R) (hC : (circleCycle (c : ℂ) R).IsIn A.continuousResolventSet)
    {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (x : H) :
    ∃ S : Finset κ, (∀ k, k ∈ S ↔ dist (lam k : ℂ) (c : ℂ) < R) ∧
      A.rieszIntegral φ (circleCycle (c : ℂ) R) x =
        ∑ k ∈ S, (φ (lam k : ℂ) * ⟪b k, x⟫_ℂ) • b k := by
  classical
  have hfin := finite_setOf_dist_real_lt hcomp b lam heig c R
  refine ⟨hfin.toFinset, fun k ↦ by simp, ?_⟩
  have htr : Cycle.trace (circleCycle (c : ℂ) R) ⊆ A.continuousResolventSet := Cycle.isIn_iff.mp hC
  have hnot_sphere : ∀ k, dist (lam k : ℂ) (c : ℂ) ≠ R := by
    intro k hdist
    have hmem : (lam k : ℂ) ∈ Cycle.trace (circleCycle (c : ℂ) R) := by
      rw [Cycle.trace_circleCycle, abs_of_pos hR]
      exact Metric.mem_sphere.mpr hdist
    obtain ⟨hk, hAk⟩ := heig k
    exact b.orthonormal.ne_zero k
      (congrArg Subtype.val (eq_zero_of_apply_eq_smul (htr hmem) ⟨b k, hk⟩ hAk))
  let T := A.rieszIntegral φ (circleCycle (c : ℂ) R)
  have hsum : HasSum (fun k ↦ T (b.repr x k • b k)) (T x) :=
    (b.hasSum_repr x).mapL T
  have hterm : ∀ k : κ, T (b.repr x k • b k) =
      if k ∈ hfin.toFinset then (φ (lam k : ℂ) * ⟪b k, x⟫_ℂ) • b k else 0 := by
    intro k
    rw [T.map_smul, rieszIntegral_circleCycle_apply_basis b lam heig hC hφ k,
      b.repr_apply_apply]
    by_cases hk : dist (lam k : ℂ) (c : ℂ) < R
    · have hw : Cycle.windingNumber (lam k : ℂ) (circleCycle (c : ℂ) R) = 1 :=
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hk
      have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hk
      simp [hmem, hw, smul_smul, mul_comm]
    · have hgt : R < dist (lam k : ℂ) (c : ℂ) :=
        lt_of_le_of_ne (not_lt.mp hk) (hnot_sphere k).symm
      have hw : Cycle.windingNumber (lam k : ℂ) (circleCycle (c : ℂ) R) = 0 :=
        Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hR.le hgt
      have hmem : k ∉ hfin.toFinset := by simp [hk]
      simp [hmem, hw]
  have hsum_eq : T x =
      ∑' k : κ, if k ∈ hfin.toFinset then (φ (lam k : ℂ) * ⟪b k, x⟫_ℂ) • b k else 0 := by
    rw [← hsum.tsum_eq]
    congr 1
    ext k
    exact hterm k
  rw [hsum_eq, tsum_eq_sum (s := hfin.toFinset) (fun k hk ↦ by simp [hk])]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [hk]

/-- Dimension of the range of the Riesz projection onto a real-centered circle in an eigenbasis. -/
theorem finrank_range_rieszProjection_circleCycle_eq_ncard {A : H →ₗ.[ℂ] H}
    (hcomp : A.HasCompactResolvent) {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {c R : ℝ} (hR : 0 < R) (hC : (circleCycle (c : ℂ) R).IsIn A.continuousResolventSet) :
    Module.finrank ℂ (LinearMap.range (A.rieszProjection (circleCycle (c : ℂ) R)).toLinearMap) =
      {k : κ | dist (lam k : ℂ) (c : ℂ) < R}.ncard := by
  classical
  have hfin := finite_setOf_dist_real_lt hcomp b lam heig c R
  let P := A.rieszProjection (circleCycle (c : ℂ) R)
  have hrange : LinearMap.range P.toLinearMap =
      Submodule.span ℂ ((fun k : κ ↦ b k) '' (hfin.toFinset : Set κ)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨S, hS, hPx⟩ := rieszIntegral_circleCycle_eq_sum hcomp b lam heig hR hC
        (differentiable_const 1) x
      have hSeq : S = hfin.toFinset := by ext k; exact (hS k).trans (by simp)
      rw [← rieszProjection_def] at hPx
      rw [ContinuousLinearMap.coe_coe, hPx, hSeq]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      have hbk := rieszIntegral_circleCycle_apply_basis b lam heig hC (differentiable_const 1) k
      have hk_dist : dist (lam k : ℂ) (c : ℂ) < R := by simpa using hk
      have hw : Cycle.windingNumber (lam k : ℂ) (circleCycle (c : ℂ) R) = 1 :=
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hk_dist
      simp only [← rieszProjection_def, hw, one_mul, one_smul] at hbk
      exact ⟨b k, hbk⟩
  rw [hrange]
  have hlin : LinearIndependent ℂ (fun k : hfin.toFinset ↦ b k.val) :=
    (b.orthonormal.comp Subtype.val Subtype.val_injective).linearIndependent
  have hsp : Submodule.span ℂ ((fun k : κ ↦ b k) '' (hfin.toFinset : Set κ)) =
      Submodule.span ℂ (Set.range (fun k : hfin.toFinset ↦ b k.val)) := by
    congr 1; ext y; simp
  rw [hsp, finrank_span_eq_card hlin, Fintype.card_coe, ← Set.ncard_coe_finset]
  congr 1
  ext k
  simp

/-- Number of negative eigenvalues of `A` inside `(-Λ, 0)`, defined via the Dunford–Riesz
operator `A.rieszIntegral id (circleCycle 0 Λ)` and its negative eigenvalue inertia count. -/
def negSpectralCountBelow (A : H →ₗ.[ℂ] H) (Λ : ℝ) : ℕ :=
  (A.rieszIntegral id (circleCycle (0 : ℂ) Λ)).negEigenvalueCount

/-- Unfolding lemma for `LinearPMap.negSpectralCountBelow`. -/
theorem negSpectralCountBelow_def (A : H →ₗ.[ℂ] H) (Λ : ℝ) :
    A.negSpectralCountBelow Λ =
      (A.rieszIntegral id (circleCycle (0 : ℂ) Λ)).negEigenvalueCount := by
  rw [negSpectralCountBelow]

/-- In any orthonormal eigenbasis `(κ, b, lam)` of a self-adjoint operator `A` with compact
resolvent, `A.negSpectralCountBelow Λ` counts the eigenvalues in `(-Λ, 0)` whenever `0 < Λ`
and `±Λ ∈ A.continuousResolventSet`. -/
theorem negSpectralCountBelow_eq_ncard {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {Λ : ℝ} (hΛ : 0 < Λ) (hplus : (Λ : ℂ) ∈ A.continuousResolventSet)
    (hminus : (-Λ : ℂ) ∈ A.continuousResolventSet) :
    A.negSpectralCountBelow Λ = {k : κ | -Λ < lam k ∧ lam k < 0}.ncard := by
  classical
  have hC : (circleCycle (0 : ℂ) Λ).IsIn A.continuousResolventSet :=
    isIn_resolventSet_circleCycle_of_real hA hΛ
      (by simpa using hplus) (by simpa using hminus)
  let T := A.rieszIntegral id (circleCycle (0 : ℂ) Λ)
  have hT_form : ∃ S : Finset κ, (∀ k, k ∈ S ↔ |lam k| < Λ) ∧
      ∀ x : H, T x = ∑ k ∈ S, ((lam k : ℂ) * ⟪b k, x⟫_ℂ) • b k := by
    have hfin := finite_setOf_dist_real_lt hcomp b lam heig 0 Λ
    refine ⟨hfin.toFinset, fun k ↦ ?_, fun x ↦ ?_⟩
    · simp [Complex.norm_real, Real.norm_eq_abs]
    · obtain ⟨S, hS, hTx⟩ :=
        rieszIntegral_circleCycle_eq_sum hcomp b lam heig hΛ
          (by rw [Complex.ofReal_zero]; exact hC) differentiable_id x
      have hSeq : S = hfin.toFinset := by
        ext k; exact (hS k).trans (by simp)
      simpa only [T, id_eq, hSeq, Complex.ofReal_zero] using hTx
  obtain ⟨S, hS, hTx⟩ := hT_form
  have hTSA : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, hTx x, hTx y, sum_inner, inner_sum]
    have hl : ∑ k ∈ S, ⟪((lam k : ℂ) * ⟪b k, x⟫_ℂ) • b k, y⟫_ℂ =
        ∑ k ∈ S, (lam k : ℂ) * ⟪x, b k⟫_ℂ * ⟪b k, y⟫_ℂ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, map_mul, Complex.conj_ofReal, inner_conj_symm, mul_assoc]
    have hr : ∑ k ∈ S, ⟪x, ((lam k : ℂ) * ⟪b k, y⟫_ℂ) • b k⟫_ℂ =
        ∑ k ∈ S, (lam k : ℂ) * ⟪x, b k⟫_ℂ * ⟪b k, y⟫_ℂ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right]
      ring
    rw [hl, hr]
  have hTFR : T.toLinearMap.HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range, Submodule.fg_iff_finiteDimensional]
    have hle : LinearMap.range T.toLinearMap ≤
        Submodule.span ℂ (Set.range fun k : S ↦ b k.val) := by
      rintro _ ⟨x, rfl⟩
      rw [ContinuousLinearMap.coe_coe, hTx x]
      exact Submodule.sum_mem _ fun k hk ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : S ↦ b k.val)) :=
      Module.Finite.span_of_finite ℂ (Set.finite_range _)
    exact Submodule.finiteDimensional_of_le hle
  have hre : ∀ v : H, (⟪v, T v⟫_ℂ).re = ∑ k ∈ S, lam k * ‖⟪b k, v⟫_ℂ‖ ^ 2 := fun v ↦ by
    rw [hTx v, inner_sum]
    have hterm : ∀ k ∈ S, (⟪v, ((lam k : ℂ) * ⟪b k, v⟫_ℂ) • b k⟫_ℂ).re =
        lam k * ‖⟪b k, v⟫_ℂ‖ ^ 2 := fun k _ ↦ by
      rw [inner_smul_right, ← inner_conj_symm v (b k), mul_assoc (lam k : ℂ),
        mul_comm ⟪b k, v⟫_ℂ _, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [Complex.re_sum, Finset.sum_congr rfl hterm]
  let Sneg : Finset κ := S.filter fun k ↦ lam k < 0
  have hSneg_iff : ∀ k : κ, k ∈ Sneg ↔ -Λ < lam k ∧ lam k < 0 := fun k ↦ by
    simp only [Sneg, Finset.mem_filter, hS k, abs_lt]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans hΛ⟩, h3⟩⟩
  have hle_count : Sneg.card ≤ T.negEigenvalueCount := by
    let V : Submodule ℂ H := Submodule.span ℂ (Set.range fun k : Sneg ↦ b k.val)
    have hlin : LinearIndependent ℂ (fun k : Sneg ↦ b k.val) :=
      (b.orthonormal.comp Subtype.val Subtype.val_injective).linearIndependent
    have hdimV : Module.finrank ℂ V = Sneg.card := by
      rw [finrank_span_eq_card hlin, Fintype.card_coe]
    rw [← hdimV]
    refine ContinuousLinearMap.finrank_le_negEigenvalueCount_of_re_inner_neg hTSA hTFR
      fun v hv hv0 ↦ ?_
    rw [hre v]
    have horth : ∀ k ∈ S, k ∉ Sneg → ⟪b k, v⟫_ℂ = 0 := fun k _ hk ↦ by
      refine Submodule.span_induction (p := fun u _ ↦ ⟪b k, u⟫_ℂ = 0) ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hv
      rintro _ ⟨j, rfl⟩
      exact b.orthonormal.inner_eq_zero (fun hkj ↦ hk (hkj ▸ j.property))
    have hex : ∃ k₀ ∈ Sneg, ⟪b k₀, v⟫_ℂ ≠ 0 := by
      by_contra! hall
      have hvv : ⟪v, v⟫_ℂ = 0 := by
        refine Submodule.span_induction (p := fun u _ ↦ ⟪u, v⟫_ℂ = 0) ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
        rintro _ ⟨j, rfl⟩
        exact hall j.val j.property
      exact hv0 (inner_self_eq_zero.mp hvv)
    obtain ⟨k₀, hk₀, hk₀_ne⟩ := hex
    have hsum_eq : ∑ k ∈ S, lam k * ‖⟪b k, v⟫_ℂ‖ ^ 2 =
        ∑ k ∈ Sneg, lam k * ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun k : κ ↦ lam k < 0) S)]
      intro k hk hkn
      simp [horth k hk hkn]
    rw [hsum_eq]
    refine Finset.sum_neg' (fun k hk ↦ ?_) ⟨k₀, hk₀, ?_⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hk).2.le (sq_nonneg _)
    · exact mul_neg_of_neg_of_pos (Finset.mem_filter.mp hk₀).2
        (sq_pos_of_pos (norm_pos_iff.mpr hk₀_ne))
  have hcount_le : T.negEigenvalueCount ≤ Sneg.card := by
    obtain ⟨W, hWfin, hWdim, hWneg⟩ :=
      ContinuousLinearMap.exists_subspace_finrank_eq_negEigenvalueCount hTSA hTFR
    let π : W →ₗ[ℂ] (Sneg → ℂ) :=
      { toFun := fun w k ↦ ⟪b k.val, (w : H)⟫_ℂ
        map_add' := fun u v ↦ by ext k; simp [inner_add_right]
        map_smul' := fun c u ↦ by ext k; simp [inner_smul_right] }
    have hinj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hw0
      have hcoef : ∀ k ∈ Sneg, ⟪b k, (w : H)⟫_ℂ = 0 := fun k hk ↦
        congrFun (LinearMap.mem_ker.mp hw) ⟨k, hk⟩
      have hge : 0 ≤ (⟪(w : H), T (w : H)⟫_ℂ).re := by
        rw [hre (w : H)]
        refine Finset.sum_nonneg fun k hk ↦ ?_
        by_cases hkneg : k ∈ Sneg
        · simp [hcoef k hkneg]
        · have hlam : 0 ≤ lam k := by
            by_contra hlt
            exact hkneg (Finset.mem_filter.mpr ⟨hk, not_le.mp hlt⟩)
          exact mul_nonneg hlam (sq_nonneg _)
      exact not_lt_of_ge hge (hWneg (w : H) w.property (fun h0 ↦ hw0 (Subtype.ext h0)))
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hWdim, Module.finrank_pi, Fintype.card_coe] at hfin
    exact hfin
  rw [negSpectralCountBelow_def]
  change T.negEigenvalueCount = _
  rw [le_antisymm hcount_le hle_count, ← Set.ncard_coe_finset]
  congr 1
  ext k
  exact hSneg_iff k

/-- For `0 < Λ₁ < Λ₂` with `±Λ₁, ±Λ₂ ∈ A.continuousResolventSet`, increasing the cutoff from `Λ₁`
to `Λ₂` adds the rank of the Riesz projection onto the real-centered circle enclosing
`(-Λ₂, -Λ₁)`. -/
theorem negSpectralCountBelow_add_finrank_rieszProjection {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hcomp : A.HasCompactResolvent) {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ < Λ₂)
    (h1p : (Λ₁ : ℂ) ∈ A.continuousResolventSet) (h1n : (-Λ₁ : ℂ) ∈ A.continuousResolventSet)
    (h2p : (Λ₂ : ℂ) ∈ A.continuousResolventSet) (h2n : (-Λ₂ : ℂ) ∈ A.continuousResolventSet) :
    A.negSpectralCountBelow Λ₂ =
      A.negSpectralCountBelow Λ₁ +
        Module.finrank ℂ (LinearMap.range
          (A.rieszProjection
            (circleCycle ((-(Λ₁ + Λ₂) / 2 : ℝ) : ℂ) ((Λ₂ - Λ₁) / 2))).toLinearMap) := by
  obtain ⟨κ, hb, lam, heig⟩ :=
    hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcomp
  have hΛ₂ : 0 < Λ₂ := hΛ₁.trans hΛ
  have hR : 0 < (Λ₂ - Λ₁) / 2 := by linarith
  have hc_plus :
      (((-(Λ₁ + Λ₂) / 2 + (Λ₂ - Λ₁) / 2 : ℝ) : ℂ)) ∈ A.continuousResolventSet := by
    have heq : -(Λ₁ + Λ₂) / 2 + (Λ₂ - Λ₁) / 2 = -Λ₁ := by ring
    rwa [heq, Complex.ofReal_neg]
  have hc_minus :
      (((-(Λ₁ + Λ₂) / 2 - (Λ₂ - Λ₁) / 2 : ℝ) : ℂ)) ∈ A.continuousResolventSet := by
    have heq : -(Λ₁ + Λ₂) / 2 - (Λ₂ - Λ₁) / 2 = -Λ₂ := by ring
    rwa [heq, Complex.ofReal_neg]
  have hC : (circleCycle ((-(Λ₁ + Λ₂) / 2 : ℝ) : ℂ) ((Λ₂ - Λ₁) / 2)).IsIn
      A.continuousResolventSet :=
    isIn_resolventSet_circleCycle_of_real hA hR hc_plus hc_minus
  rw [negSpectralCountBelow_eq_ncard hA hcomp hb lam heig hΛ₂ h2p h2n,
    negSpectralCountBelow_eq_ncard hA hcomp hb lam heig hΛ₁ h1p h1n,
    finrank_range_rieszProjection_circleCycle_eq_ncard hcomp hb lam heig hR hC]
  have hnot : ∀ k : κ, lam k ≠ -Λ₁ := fun k heq ↦ by
    obtain ⟨hk, hAk⟩ := heig k
    have h0 := eq_zero_of_apply_eq_smul h1n ⟨hb k, hk⟩ (by rw [hAk, heq, Complex.ofReal_neg])
    exact hb.orthonormal.ne_zero k (congrArg Subtype.val h0)
  have hdist_iff : ∀ k : κ,
      dist (lam k : ℂ) (((-(Λ₁ + Λ₂) / 2 : ℝ) : ℂ)) < (Λ₂ - Λ₁) / 2 ↔
        -Λ₂ < lam k ∧ lam k < -Λ₁ := fun k ↦ by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> intro ⟨hlo, hhi⟩ <;> constructor <;> linarith
  have hset_eq : {k : κ | -Λ₂ < lam k ∧ lam k < 0} =
      {k : κ | -Λ₁ < lam k ∧ lam k < 0} ∪
        {k : κ | dist (lam k : ℂ) (((-(Λ₁ + Λ₂) / 2 : ℝ) : ℂ)) < (Λ₂ - Λ₁) / 2} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_union, hdist_iff k]
    constructor
    · rintro ⟨hk2, hk0⟩
      rcases lt_trichotomy (lam k) (-Λ₁) with hlt | heq | hgt
      · exact Or.inr ⟨hk2, hlt⟩
      · exact False.elim (hnot k heq)
      · exact Or.inl ⟨hgt, hk0⟩
    · rintro (⟨hk1, hk0⟩ | ⟨hk2, hk1⟩)
      · exact ⟨by linarith, hk0⟩
      · exact ⟨hk2, by linarith⟩
  have hdisj : Disjoint {k : κ | -Λ₁ < lam k ∧ lam k < 0}
      {k : κ | dist (lam k : ℂ) (((-(Λ₁ + Λ₂) / 2 : ℝ) : ℂ)) < (Λ₂ - Λ₁) / 2} := by
    rw [Set.disjoint_left]
    intro k hk1 hk2
    rw [Set.mem_ofPred_eq, hdist_iff k] at hk2
    linarith [hk1.1, hk2.2]
  have hfin1 : {k : κ | -Λ₁ < lam k ∧ lam k < 0}.Finite := by
    refine (hcomp.northcott_norm_of_orthonormal hb.orthonormal heig |>.finite_le Λ₁).subset
      fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs] at hk ⊢
    rw [abs_of_neg hk.2]
    linarith [hk.1]
  have hfin2 : {k : κ | dist (lam k : ℂ) (((-(Λ₁ + Λ₂) / 2 : ℝ) : ℂ)) < (Λ₂ - Λ₁) / 2}.Finite :=
    finite_setOf_dist_real_lt hcomp hb lam heig (-(Λ₁ + Λ₂) / 2) ((Λ₂ - Λ₁) / 2)
  rw [hset_eq, Set.ncard_union_eq hdisj hfin1 hfin2]

/-- When `0` lies in `A.continuousResolventSet` and `±Λ ∈ A.continuousResolventSet` (`0 < Λ`),
`A.negSpectralCountBelow Λ` equals the rank of the Riesz projection onto the circle enclosing
`(-Λ, 0)`. -/
theorem negSpectralCountBelow_eq_finrank_rieszProjection_of_zero_mem_resolventSet
    {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) {Λ : ℝ} (hΛ : 0 < Λ)
    (hplus : (Λ : ℂ) ∈ A.continuousResolventSet) (hminus : (-Λ : ℂ) ∈ A.continuousResolventSet) :
    A.negSpectralCountBelow Λ =
      Module.finrank ℂ (LinearMap.range
        (A.rieszProjection (circleCycle ((-Λ / 2 : ℝ) : ℂ) (Λ / 2))).toLinearMap) := by
  obtain ⟨κ, hb, lam, heig⟩ :=
    hA.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hcomp
  have hR : 0 < Λ / 2 := by positivity
  have hc_plus : (((-Λ / 2 + Λ / 2 : ℝ) : ℂ)) ∈ A.continuousResolventSet := by
    simpa [show (-Λ / 2 + Λ / 2 : ℝ) = 0 by ring] using h0
  have hc_minus : (((-Λ / 2 - Λ / 2 : ℝ) : ℂ)) ∈ A.continuousResolventSet := by
    simpa [show (-Λ / 2 - Λ / 2 : ℝ) = -Λ by ring] using hminus
  have hC : (circleCycle ((-Λ / 2 : ℝ) : ℂ) (Λ / 2)).IsIn A.continuousResolventSet :=
    isIn_resolventSet_circleCycle_of_real hA hR hc_plus hc_minus
  rw [negSpectralCountBelow_eq_ncard hA hcomp hb lam heig hΛ hplus hminus,
    finrank_range_rieszProjection_circleCycle_eq_ncard hcomp hb lam heig hR hC]
  congr 1
  ext k
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Complex.dist_eq, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

end RieszCircleAndNegCount

end LinearPMap

end
