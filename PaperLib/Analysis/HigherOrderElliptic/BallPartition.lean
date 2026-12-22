/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.BallFlattening

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Partition of Unity, Neumann Resolvent Perturbation, and Cutoff Commutators

This module develops the functional-analytic and cutoff-localization tools used in the
local-to-global Dirichlet resolvent assembly for higher-order strongly elliptic operators on the
unit ball:

1. Neumann-series inversion (`exists_twoSidedInv_one_add`) and small-oscillation
   variable-coefficient perturbation of a scale-invariant constant-coefficient resolvent on an
   arbitrary open set and closed Sobolev domain (`variable_coeff_resolvent_of_const_resolvent`).
2. Bounded smooth cutoff multiplication operators on `L^p`, `dirichletDomainSubmodule`, and
   interior `W^{2m,p}` (`mulCutoffLpL`, `exists_mulCutoffDirichletL`, `exists_mulCutoffInteriorL`),
   change-of-variables composition on complex `L^p` (`compLpComplex`), and the bounded commutator
   operator `ellipticCommutatorL` with scale-weighted derivative estimate
   `norm_ellipticCommutatorL_le`.
3. Finite `C^∞` partitions of unity with dominating smooth cutoffs subordinate to an open cover of
   a compact subset of a finite-dimensional real normed space
   (`exists_smooth_partition_of_unity_compact`), and extension of strong ellipticity from the open
   unit ball to the closed unit ball (`isStronglyEllipticOn_closedBall_of_ball`).

All results are proved unconditionally under standard Lean axioms.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### 1. Neumann Series and Variable-Coefficient Resolvent Perturbation -/

section Perturbation

/-- Neumann-series two-sided inversion of `I + K` on a complex Banach space when `‖K‖ ≤ 1 / 2`,
with operator norm bound `‖(I + K)⁻¹‖ ≤ 2`. -/
theorem exists_twoSidedInv_one_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (K : E →L[ℂ] E) (hK : ‖K‖ ≤ 1 / 2) :
    ∃ S : E →L[ℂ] E,
      (ContinuousLinearMap.id ℂ E + K).comp S = ContinuousLinearMap.id ℂ E ∧
      S.comp (ContinuousLinearMap.id ℂ E + K) = ContinuousLinearMap.id ℂ E ∧
      ‖S‖ ≤ 2 := by
  let U : (E →L[ℂ] E)ˣ := Units.oneSub (-K) (by rw [norm_neg]; linarith)
  have hU : (U : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E + K := by
    change ContinuousLinearMap.id ℂ E - (-K) = _; rw [sub_neg_eq_add]
  have hright : (ContinuousLinearMap.id ℂ E + K).comp (↑U⁻¹ : E →L[ℂ] E) =
      ContinuousLinearMap.id ℂ E := by
    have h := U.mul_inv; rwa [hU] at h
  have hleft : (↑U⁻¹ : E →L[ℂ] E).comp (ContinuousLinearMap.id ℂ E + K) =
      ContinuousLinearMap.id ℂ E := by
    have h := U.inv_mul; rwa [hU] at h
  have hS_norm : ‖(↑U⁻¹ : E →L[ℂ] E)‖ ≤ 2 := by
    have h1 : (↑U⁻¹ : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E - K.comp (↑U⁻¹ : E →L[ℂ] E) := by
      have h := hright
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp] at h
      exact eq_sub_of_add_eq h
    have h2 : ‖(↑U⁻¹ : E →L[ℂ] E)‖ ≤ 1 + (1 / 2) * ‖(↑U⁻¹ : E →L[ℂ] E)‖ := by
      calc ‖(↑U⁻¹ : E →L[ℂ] E)‖
          = ‖ContinuousLinearMap.id ℂ E - K.comp (↑U⁻¹ : E →L[ℂ] E)‖ := congrArg norm h1
        _ ≤ ‖ContinuousLinearMap.id ℂ E‖ + ‖K.comp (↑U⁻¹ : E →L[ℂ] E)‖ := norm_sub_le _ _
        _ ≤ 1 + ‖K‖ * ‖(↑U⁻¹ : E →L[ℂ] E)‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ 1 + (1 / 2) * ‖(↑U⁻¹ : E →L[ℂ] E)‖ := by gcongr
    linarith
  exact ⟨↑U⁻¹, hright, hleft, hS_norm⟩

private lemma opNorm_mul_holderL_le {N : ℕ} {μ : Measure (Euc N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : Lp ℂ ⊤ μ) : ‖(ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ p p a‖ ≤ ‖a‖ := by
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by simp
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun g ↦ ?_
  calc _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖a‖ * ‖g‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ a g
    _ ≤ 1 * ‖a‖ * ‖g‖ := by gcongr
    _ = ‖a‖ * ‖g‖ := by rw [one_mul]

private lemma norm_toLp_top_le_of_ae_norm_le {N : ℕ} {μ : Measure (Euc N)} {f : Euc N → ℂ}
    (hf : MemLp f ⊤ μ) {M : ℝ} (hM : 0 ≤ M) (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    ‖hf.toLp f‖ ≤ M := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hM ?_
  rw [eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_exponent_top]
  · exact eLpNormEssSup_le_of_ae_bound hle
  · exact hf.aestronglyMeasurable

private lemma multiIndex_degree_le_of_le {N : ℕ} {β α : MultiIndex N} (h : β ≤ α) :
    MultiIndex.degree β ≤ MultiIndex.degree α := by
  simpa [MultiIndex.degree_def] using Finset.sum_le_sum fun i _ ↦ h i

private lemma coeFn_sum_lp {N : ℕ} {ι : Type} {μ : Measure (Euc N)} {p : ℝ≥0∞}
    (s : Finset ι) (F : ι → Lp ℂ p μ) :
    ((∑ i ∈ s, F i : Lp ℂ p μ) : Euc N → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (F i : Euc N → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℂ p μ
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ t, F i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma ellipticOpLpL_add_diff {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ω : Opens (Euc N))
    (b cOp : MultiIndex N → Euc N → ℂ)
    (hb : ∀ α, MultiIndex.degree α ≤ 2 * m → MemLp (b α) ⊤ (volume.restrict (Ω : Set (Euc N))))
    (hc : ∀ α, MultiIndex.degree α ≤ 2 * m → MemLp (cOp α) ⊤ (volume.restrict (Ω : Set (Euc N))))
    (u : ComplexWkp volume Ω p (2 * m)) :
    ellipticOpLpL Ω p m b hb u =
      ellipticOpLpL Ω p m cOp hc u +
        ellipticOpLpL Ω p m (fun α x ↦ b α x - cOp α x) (fun α hα ↦ (hb α hα).sub (hc α hα)) u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_ellipticOpLpL_ae Ω p m b hb u,
    coeFn_ellipticOpLpL_ae Ω p m cOp hc u,
    coeFn_ellipticOpLpL_ae Ω p m (fun α x ↦ b α x - cOp α x)
      (fun α hα ↦ (hb α hα).sub (hc α hα)) u,
    Lp.coeFn_add (ellipticOpLpL Ω p m cOp hc u)
      (ellipticOpLpL Ω p m (fun α x ↦ b α x - cOp α x)
        (fun α hα ↦ (hb α hα).sub (hc α hα)) u)] with x hb' hc' hd' hadd
  rw [hadd, Pi.add_apply, hb', hc', hd', ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by ring

private lemma opNorm_ellipticPerturb_le_half {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (Ω : Opens (Euc N)) (D : ClosedSubmodule ℂ (ComplexWkp volume Ω p (2 * m)))
    (diffCoeff : MultiIndex N → Euc N → ℂ)
    (hdiff : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (diffCoeff α) ⊤ (volume.restrict (Ω : Set (Euc N))))
    {C μ : ℝ} (hC : 0 < C) (hμ1 : 1 ≤ μ)
    (hosc : ∀ α, MultiIndex.degree α = 2 * m →
      ∀ᵐ x ∂volume.restrict (Ω : Set (Euc N)),
        ‖diffCoeff α x‖ ≤ 1 / (4 * (((multiIndicesLe N (2 * m)).card : ℝ) + 1) * C))
    (hμ_ge : 4 * ((∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        ‖(hdiff α.val (mem_multiIndicesLe.1 α.property)).toLp _‖) + 1) * C ≤ μ)
    (R₀ : Lp ℂ p (volume.restrict (Ω : Set (Euc N))) →L[ℂ] D)
    (hR₀_est : ∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
      μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R₀ f).val‖ ≤ C * ‖f‖) :
    ‖(ellipticOpLpL Ω p m diffCoeff hdiff).comp (D.toSubmodule.subtypeL.comp R₀)‖ ≤ 1 / 2 := by
  let ν := volume.restrict (Ω : Set (Euc N))
  let s := multiIndicesLe N (2 * m)
  let nCard : ℝ := (s.card : ℝ) + 1
  have hnCard : 0 < nCard := by positivity
  let ε : ℝ := 1 / (4 * nCard * C)
  have hε : 0 < ε := by positivity
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  let Mlow : ℝ := ∑ α ∈ s.attach, ‖(hdiff α.val (mem_multiIndicesLe.1 α.property)).toLp _‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  let term : {α // α ∈ s} → Lp ℂ p ν := fun α ↦
    ((ContinuousLinearMap.mul ℂ ℂ).holderL ν ⊤ p p
      ((hdiff α.val (mem_multiIndicesLe.1 α.property)).toLp (diffCoeff α.val)))
      (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) (R₀ f).val)
  have hPf : ellipticOpLpL Ω p m diffCoeff hdiff (R₀ f).val =
      (-1 : ℂ) ^ m • ∑ α ∈ s.attach, term α := by
    refine Lp.ext ?_
    have hterms : ∀ᵐ x ∂ν, ∀ α : {α // α ∈ s},
        (term α : Euc N → ℂ) x =
          diffCoeff α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) (R₀ f).val x :=
      ae_all_iff.2 fun α ↦ by
        filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p)
            ((hdiff α.val (mem_multiIndicesLe.1 α.property)).toLp (diffCoeff α.val))
            (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) (R₀ f).val),
          (hdiff α.val (mem_multiIndicesLe.1 α.property)).coeFn_toLp] with x h1 h2
        simpa [term, h2] using h1
    filter_upwards [coeFn_ellipticOpLpL_ae Ω p m diffCoeff hdiff (R₀ f).val,
      Lp.coeFn_smul ((-1 : ℂ) ^ m) (∑ α ∈ s.attach, term α),
      coeFn_sum_lp s.attach term, hterms] with x hL hsmul hsum ht
    rw [hL, hsmul, Pi.smul_apply, smul_eq_mul, hsum]
    congr 1
    exact Finset.sum_congr rfl fun α _ ↦ (ht α).symm
  have hterm_le : ∀ α : {α // α ∈ s},
      ‖term α‖ ≤ ε * C * ‖f‖ +
        ‖(hdiff α.val (mem_multiIndicesLe.1 α.property)).toLp _‖ * (C / μ) * ‖f‖ := fun α ↦ by
    have hα := mem_multiIndicesLe.1 α.property
    have h1 : ‖term α‖ ≤ ‖(hdiff α.val hα).toLp (diffCoeff α.val)‖ *
        ‖weakMultiDeriv α.val hα (R₀ f).val‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (opNorm_mul_holderL_le _) (norm_nonneg _))
    by_cases hdeg : MultiIndex.degree α.val = 2 * m
    · have hc_le : ‖(hdiff α.val hα).toLp (diffCoeff α.val)‖ ≤ ε :=
        norm_toLp_top_le_of_ae_norm_le _ hε.le (hosc α.val hdeg)
      have hd_le : ‖weakMultiDeriv α.val hα (R₀ f).val‖ ≤ C * ‖f‖ := by
        simpa [hdeg] using hR₀_est α.val hα f
      have htop : ‖term α‖ ≤ ε * C * ‖f‖ := by
        calc ‖term α‖ ≤ ‖(hdiff α.val hα).toLp (diffCoeff α.val)‖ *
              ‖weakMultiDeriv α.val hα (R₀ f).val‖ := h1
          _ ≤ ε * (C * ‖f‖) := mul_le_mul hc_le hd_le (norm_nonneg _) hε.le
          _ = ε * C * ‖f‖ := by ring
      exact htop.trans (le_add_of_nonneg_right (by positivity))
    · have hlt : 1 ≤ 2 * m - MultiIndex.degree α.val := by omega
      have hpow : μ ≤ μ ^ (2 * m - MultiIndex.degree α.val) := by
        simpa using pow_le_pow_right₀ hμ1 hlt
      have hd_le : ‖weakMultiDeriv α.val hα (R₀ f).val‖ ≤ (C / μ) * ‖f‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hμpos, mul_comm]
        exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hR₀_est α.val hα f)
      have hlo : ‖term α‖ ≤ ‖(hdiff α.val hα).toLp _‖ * (C / μ) * ‖f‖ := by
        calc ‖term α‖ ≤ ‖(hdiff α.val hα).toLp (diffCoeff α.val)‖ *
              ‖weakMultiDeriv α.val hα (R₀ f).val‖ := h1
          _ ≤ ‖(hdiff α.val hα).toLp _‖ * ((C / μ) * ‖f‖) :=
              mul_le_mul_of_nonneg_left hd_le (norm_nonneg _)
          _ = ‖(hdiff α.val hα).toLp _‖ * (C / μ) * ‖f‖ := by ring
      exact hlo.trans (le_add_of_nonneg_left (by positivity))
  have hnorm_Pf : ‖ellipticOpLpL Ω p m diffCoeff hdiff (R₀ f).val‖ ≤ ∑ α ∈ s.attach, ‖term α‖ := by
    rw [hPf, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_sum_le _ _
  have hsum_le : ∑ α ∈ s.attach, ‖term α‖ ≤
      (s.card : ℝ) * (ε * C * ‖f‖) + Mlow * (C / μ) * ‖f‖ := by
    refine (Finset.sum_le_sum fun α _ ↦ hterm_le α).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.sum_mul]
  have hpart1 : (s.card : ℝ) * (ε * C) ≤ 1 / 4 := by
    have hle : (s.card : ℝ) ≤ nCard := by dsimp only [nCard]; linarith
    calc (s.card : ℝ) * (ε * C) ≤ nCard * (ε * C) := by gcongr
      _ = 1 / 4 := by dsimp only [ε]; field_simp [hnCard.ne', hC.ne']
  have hpart2 : Mlow * (C / μ) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hμpos]
    nlinarith
  change ‖ellipticOpLpL Ω p m diffCoeff hdiff (R₀ f).val‖ ≤ (1 / 2) * ‖f‖
  calc ‖ellipticOpLpL Ω p m diffCoeff hdiff (R₀ f).val‖
      ≤ (s.card : ℝ) * (ε * C * ‖f‖) + Mlow * (C / μ) * ‖f‖ := hnorm_Pf.trans hsum_le
    _ = ((s.card : ℝ) * (ε * C) + Mlow * (C / μ)) * ‖f‖ := by ring
    _ ≤ (1 / 4 + 1 / 4) * ‖f‖ := by gcongr
    _ = (1 / 2) * ‖f‖ := by norm_num

/-- **Small-oscillation variable-coefficient perturbation of a constant-coefficient resolvent.**
Given a scale-invariant two-sided constant-coefficient resolvent on an open set `Ω` and closed
Sobolev domain `D ⊆ W^{2m,p}(Ω; ℂ)`, any variable-coefficient family `b` whose top-order
coefficients remain within `1 / (4 * (#{|α| ≤ 2m} + 1) * C)` of `c` a.e. on `Ω` admits a two-sided
resolvent on `D` for all sufficiently large `μ ≥ μ₁`, with scale-invariant derivative bound
`2 * C`. -/
theorem variable_coeff_resolvent_of_const_resolvent {N m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (D : ClosedSubmodule ℂ (ComplexWkp volume Ω p (2 * m)))
    (c : MultiIndex N → ℂ) {C : ℝ} (hC : 0 < C)
    (hR₀ : ∀ {μ : ℝ}, 0 < μ →
      ∃ R₀ : Lp ℂ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℂ] D,
        (∀ f,
          ellipticOpLpL Ω p m
            (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
            (fun α _ ↦ by
              by_cases h : MultiIndex.degree α = 2 * m
              · simp [h, memLp_top_const]
              · simp [h]) (R₀ f).val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R₀ f).val = f) ∧
        (∀ u : D,
          R₀ (ellipticOpLpL Ω p m
              (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
              (fun α _ ↦ by
                by_cases h : MultiIndex.degree α = 2 * m
                · simp [h, memLp_top_const]
                · simp [h]) u.val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
        (∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
          μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R₀ f).val‖ ≤ C * ‖f‖))
    (b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (hb_bdd : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hb_osc : ∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ‖b α x - c α‖ ≤ 1 / (4 * (((multiIndicesLe N (2 * m)).card : ℝ) + 1) * C)) :
    ∃ μ₁ : ℝ, 1 ≤ μ₁ ∧ ∀ {μ : ℝ}, μ₁ ≤ μ →
      ∃ R : Lp ℂ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℂ] D,
        (∀ f, ellipticOpLpL Ω p m b hb_bdd (R f).val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
        (∀ u : D, R (ellipticOpLpL Ω p m b hb_bdd u.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
        (∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
          μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ (2 * C) * ‖f‖) := by
  let _ := hm
  let ν := volume.restrict (Ω : Set (Euc N))
  let cOp : MultiIndex N → Euc N → ℂ :=
    fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0
  have hcOp : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m → MemLp (cOp α) ⊤ ν :=
    fun α _ ↦ by
      by_cases h : MultiIndex.degree α = 2 * m
      · simp [cOp, h, memLp_top_const]
      · simp [cOp, h]
  let diffCoeff : MultiIndex N → Euc N → ℂ := fun α x ↦ b α x - cOp α x
  have hdiff_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m → MemLp (diffCoeff α) ⊤ ν :=
    fun α hα ↦ (hb_bdd α hα).sub (hcOp α hα)
  let Mlow : ℝ := ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
    ‖(hdiff_bdd α.val (mem_multiIndicesLe.1 α.property)).toLp _‖
  let μ₁ : ℝ := max 1 (4 * (Mlow + 1) * C)
  refine ⟨μ₁, le_max_left _ _, fun {μ} hμ ↦ ?_⟩
  have hμ1 : 1 ≤ μ := (le_max_left _ _).trans hμ
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  obtain ⟨R₀, hR₀_right, hR₀_left, hR₀_est⟩ := hR₀ hμpos
  let P : Lp ℂ p ν →L[ℂ] Lp ℂ p ν :=
    (ellipticOpLpL Ω p m diffCoeff hdiff_bdd).comp (D.toSubmodule.subtypeL.comp R₀)
  have hP_norm : ‖P‖ ≤ 1 / 2 :=
    opNorm_ellipticPerturb_le_half Ω D diffCoeff hdiff_bdd hC hμ1
      (fun α hα ↦ (hb_osc α hα).mono fun x hx ↦ by simpa [diffCoeff, cOp, hα] using hx)
      ((le_max_right _ _).trans hμ) R₀ hR₀_est
  obtain ⟨S, hS_right, hS_left, hS_norm⟩ := exists_twoSidedInv_one_add P hP_norm
  refine ⟨R₀.comp S, fun f ↦ ?_, fun u ↦ ?_, fun α hα f ↦ ?_⟩
  · have h1 := ellipticOpLpL_add_diff Ω b cOp hb_bdd hcOp (R₀ (S f)).val
    have h2 : ellipticOpLpL Ω p m cOp hcOp (R₀ (S f)).val +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R₀ (S f)).val = S f := hR₀_right (S f)
    have h3 : S f + P (S f) = f := by
      simpa [add_apply, ContinuousLinearMap.comp_apply] using
        congrArg (fun T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν ↦ T f) hS_right
    change ellipticOpLpL Ω p m b hb_bdd (R₀ (S f)).val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R₀ (S f)).val = f
    rw [h1, add_right_comm, h2]
    exact h3
  · let g : Lp ℂ p ν :=
      ellipticOpLpL Ω p m cOp hcOp u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val
    have hR₀g : R₀ g = u := hR₀_left u
    have h1 := ellipticOpLpL_add_diff Ω b cOp hb_bdd hcOp u.val
    have hEq : ellipticOpLpL Ω p m b hb_bdd u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val =
        (ContinuousLinearMap.id ℂ (Lp ℂ p ν) + P) g := by
      rw [h1, add_right_comm]
      change g + ellipticOpLpL Ω p m diffCoeff hdiff_bdd u.val = g + P g
      rw [show P g = ellipticOpLpL Ω p m diffCoeff hdiff_bdd (R₀ g).val from rfl, hR₀g]
    have hSg : S ((ContinuousLinearMap.id ℂ (Lp ℂ p ν) + P) g) = g :=
      congrArg (fun T : Lp ℂ p ν →L[ℂ] Lp ℂ p ν ↦ T g) hS_left
    change R₀ (S _) = u
    rw [hEq, hSg, hR₀g]
  · change μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R₀ (S f)).val‖ ≤ _
    calc μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R₀ (S f)).val‖
        ≤ C * ‖S f‖ := hR₀_est α hα (S f)
      _ ≤ C * (‖S‖ * ‖f‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm S f) hC.le
      _ ≤ C * (2 * ‖f‖) := by gcongr
      _ = (2 * C) * ‖f‖ := by ring

end Perturbation

/-! ### 2. Smooth Cutoff Operators, `L^p` Change of Variables, and Commutators -/

section CutoffAndCommutator

private lemma memLp_top_ofReal_cutoff {N : ℕ} (Ω : Opens (Euc N)) {η : Euc N → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) :
    MemLp (fun x ↦ (η x : ℂ)) ⊤ (volume.restrict (Ω : Set (Euc N))) := by
  obtain ⟨M, hM⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hη_cpt.norm
  exact memLp_top_of_bound (Complex.continuous_ofReal.comp hη.continuous).aestronglyMeasurable
    (max 0 M) (Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real]
      exact (hM ⟨x, rfl⟩).trans (le_max_right 0 M))

/-- Bounded multiplication by a smooth compactly supported real cutoff on `L^p(Ω; ℂ)`. -/
def mulCutoffLpL {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) :
    Lp ℂ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℂ]
      Lp ℂ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (volume.restrict (Ω : Set (Euc N))) ⊤ p p
    ((memLp_top_ofReal_cutoff Ω hη hη_cpt).toLp (fun x ↦ (η x : ℂ)))

theorem coeFn_mulCutoffLpL_ae {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη_cpt : HasCompactSupport η)
    (f : Lp ℂ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    (mulCutoffLpL Ω p hη hη_cpt f : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ (η x : ℂ) * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p)
      ((memLp_top_ofReal_cutoff Ω hη hη_cpt).toLp (fun x ↦ (η x : ℂ))) f,
    (memLp_top_ofReal_cutoff Ω hη hη_cpt).coeFn_toLp] with x h1 h2
  simpa [mulCutoffLpL, h2] using h1

@[simp]
theorem mulCutoffLpL_zero {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (h0 : ContDiff ℝ ∞ (0 : EuclideanSpace ℝ (Fin N) → ℝ))
    (h0_cpt : HasCompactSupport (0 : EuclideanSpace ℝ (Fin N) → ℝ)) :
    mulCutoffLpL Ω p h0 h0_cpt = 0 := by
  ext1 f
  rw [zero_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_mulCutoffLpL_ae Ω p h0 h0_cpt f,
    Lp.coeFn_zero ℂ p (volume.restrict (Ω : Set (Euc N)))] with x h1 h2
  rw [h1, h2]
  simp

private lemma norm_indicator_mul_le {N : ℕ} {U V : Opens (Euc N)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {η : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    {g : Lp ℂ p (volume.restrict (U : Set (Euc N)))}
    {h : Lp ℂ p (volume.restrict (V : Set (Euc N)))}
    (hae : (h : Euc N → ℂ) =ᵐ[volume.restrict (V : Set (Euc N))]
      (U : Set (Euc N)).indicator (fun x ↦ (η x : ℂ) * g x)) :
    ‖h‖ ≤ ‖mulCutoffLpL U p hη hη_cpt‖ * ‖g‖ := by
  have hle : eLpNorm (h : Euc N → ℂ) p (volume.restrict (V : Set (Euc N))) ≤
      eLpNorm (mulCutoffLpL U p hη hη_cpt g : Euc N → ℂ) p (volume.restrict (U : Set (Euc N))) := by
    rw [eLpNorm_congr_ae hae]
    calc eLpNorm ((U : Set (Euc N)).indicator (fun x ↦ (η x : ℂ) * g x)) p
            (volume.restrict (V : Set (Euc N)))
        ≤ eLpNorm ((U : Set (Euc N)).indicator (fun x ↦ (η x : ℂ) * g x)) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fun x ↦ (η x : ℂ) * g x) p (volume.restrict (U : Set (Euc N))) :=
          eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet
      _ = eLpNorm (mulCutoffLpL U p hη hη_cpt g : Euc N → ℂ) p
            (volume.restrict (U : Set (Euc N))) :=
          eLpNorm_congr_ae (coeFn_mulCutoffLpL_ae U p hη hη_cpt g).symm
  have hnorm : ‖h‖ ≤ ‖mulCutoffLpL U p hη hη_cpt g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle
  exact hnorm.trans (ContinuousLinearMap.le_opNorm _ _)

private lemma continuous_of_toLp_ae_indicator_mul {N m : ℕ} {U V : Opens (Euc N)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {η : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (Tₗ : dirichletDomainSubmodule volume U p m →ₗ[ℂ] dirichletDomainSubmodule volume V p m)
    (hT : ∀ u : dirichletDomainSubmodule volume U p m,
      (ComplexWkp.toLp (Tₗ u).val : Euc N → ℂ) =ᵐ[volume.restrict (V : Set (Euc N))]
        (U : Set (Euc N)).indicator (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x)) :
    Continuous Tₗ := by
  have hU_ae : ∀ {P : Euc N → Prop}, (∀ᵐ x ∂volume.restrict (U : Set (Euc N)), P x) →
      ∀ᵐ x ∂volume.restrict (V : Set (Euc N)), x ∈ (U : Set (Euc N)) → P x :=
    fun h ↦ ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 h)
  refine LinearMap.continuous_of_seq_closed_graph Tₗ fun vn v y hv hy ↦ ?_
  have hval : ∀ {Ω : Opens (Euc N)} {un : ℕ → dirichletDomainSubmodule volume Ω p m} {u₀},
      Tendsto un atTop (𝓝 u₀) →
      Tendsto (fun n ↦ ComplexWkp.toLp (un n).val) atTop (𝓝 (ComplexWkp.toLp u₀.val)) :=
    fun {Ω _ _} h ↦ ((ComplexWkp.toLp.continuous.comp continuous_subtypeVal).tendsto _).comp h
  let Cη := ‖mulCutoffLpL U p hη hη_cpt‖
  refine Subtype.ext (ComplexWkp.toLp_injective (tendsto_nhds_unique (hval hy)
    (tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hval hv)).const_mul Cη))))
  refine norm_indicator_mul_le hη hη_cpt ?_
  filter_upwards [Lp.coeFn_sub (ComplexWkp.toLp (Tₗ (vn n)).val) (ComplexWkp.toLp (Tₗ v).val),
    hT (vn n), hT v,
    hU_ae (Lp.coeFn_sub (ComplexWkp.toLp (vn n).val) (ComplexWkp.toLp v.val))] with x h1 h2 h3 h4
  dsimp only [Function.comp_apply]
  rw [h1, Pi.sub_apply, h2, h3]
  by_cases hx : x ∈ (U : Set (Euc N))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      h4 hx, Pi.sub_apply, mul_sub]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
      sub_self]

/-- Bounded smooth cutoff transfer operator between higher-order Dirichlet domains on overlapping
open sets. -/
theorem exists_mulCutoffDirichletL {N m : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη_cpt : HasCompactSupport η)
    (hUK : (U : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport η ⊆ V)
    (hVK : (V : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport η ⊆ U) :
    ∃ T : dirichletDomainSubmodule volume U p m →L[ℂ] dirichletDomainSubmodule volume V p m,
      ∀ u : dirichletDomainSubmodule volume U p m,
        (ComplexWkp.toLp (T u).val : EuclideanSpace ℝ (Fin N) → ℂ)
          =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))]
          (U : Set (EuclideanSpace ℝ (Fin N))).indicator
            (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x) := by
  classical
  have hex : ∀ u : dirichletDomainSubmodule volume U p m,
      ∃ w : dirichletDomainSubmodule volume V p m,
        (ComplexWkp.toLp w.val : Euc N → ℂ) =ᵐ[volume.restrict (V : Set (Euc N))]
          (U : Set (Euc N)).indicator (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x) := fun u ↦ by
    obtain ⟨w, hw, hae⟩ := exists_mem_dirichletDomainSubmodule_toLp_ae_eq_indicator_mul
      (μ := volume) (U := U) (V := V) (p := p) hη hη_cpt hUK hVK u.property
    exact ⟨⟨w, hw⟩, hae⟩
  choose toFun htoFun using hex
  have hU_ae : ∀ {P : Euc N → Prop}, (∀ᵐ x ∂volume.restrict (U : Set (Euc N)), P x) →
      ∀ᵐ x ∂volume.restrict (V : Set (Euc N)), x ∈ (U : Set (Euc N)) → P x :=
    fun h ↦ ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 h)
  let Tₗ : dirichletDomainSubmodule volume U p m →ₗ[ℂ] dirichletDomainSubmodule volume V p m :=
    { toFun := toFun
      map_add' := fun u₁ u₂ ↦ Subtype.ext (ComplexWkp.toLp_injective (Lp.ext (by
        have hcoe : (toFun u₁ + toFun u₂ : dirichletDomainSubmodule volume V p m).val =
            (toFun u₁).val + (toFun u₂).val := rfl
        have hcoe' : (u₁ + u₂ : dirichletDomainSubmodule volume U p m).val = u₁.val + u₂.val := rfl
        rw [hcoe, map_add]
        filter_upwards [htoFun (u₁ + u₂), htoFun u₁, htoFun u₂,
          Lp.coeFn_add (ComplexWkp.toLp (toFun u₁).val) (ComplexWkp.toLp (toFun u₂).val),
          hU_ae (Lp.coeFn_add (ComplexWkp.toLp u₁.val)
              (ComplexWkp.toLp u₂.val))] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        by_cases hx : x ∈ (U : Set (Euc N))
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
            hcoe', map_add, h5 hx, Pi.add_apply, mul_add]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
            add_zero])))
      map_smul' := fun c u ↦ Subtype.ext (ComplexWkp.toLp_injective (Lp.ext (by
        have hcoe : (c • toFun u : dirichletDomainSubmodule volume V p m).val = c • (toFun u).val :=
          rfl
        have hcoe' : (c • u : dirichletDomainSubmodule volume U p m).val = c • u.val := rfl
        rw [RingHom.id_apply, hcoe, map_smul]
        filter_upwards [htoFun (c • u), htoFun u,
          Lp.coeFn_smul c (ComplexWkp.toLp (toFun u).val),
          hU_ae (Lp.coeFn_smul c (ComplexWkp.toLp u.val))] with x h1 h2 h3 h4
        rw [h1, h3, Pi.smul_apply, h2]
        by_cases hx : x ∈ (U : Set (Euc N))
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hcoe', map_smul, h4 hx,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]))) }
  exact ⟨⟨Tₗ, continuous_of_toLp_ae_indicator_mul hη hη_cpt Tₗ htoFun⟩, htoFun⟩

private lemma continuous_of_toLp_ae_interior_mul {N m : ℕ} {B : Opens (Euc N)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {η : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (Tₗ : ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m) →ₗ[ℂ]
      dirichletDomainSubmodule volume B p m)
    (hT : ∀ w : ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m),
      (ComplexWkp.toLp (Tₗ w).val : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
        fun x ↦ (η x : ℂ) * ComplexWkp.toLp w x) :
    Continuous Tₗ := by
  refine LinearMap.continuous_of_seq_closed_graph Tₗ fun vn v y hv hy ↦ ?_
  have hvalB : Tendsto (fun n ↦ ComplexWkp.toLp (Tₗ (vn n)).val) atTop
      (𝓝 (ComplexWkp.toLp y.val)) :=
    ((ComplexWkp.toLp.continuous.comp continuous_subtypeVal).tendsto _).comp hy
  have hvalT : Tendsto (fun n ↦ ComplexWkp.toLp (vn n)) atTop (𝓝 (ComplexWkp.toLp v)) :=
    (ComplexWkp.toLp.continuous.tendsto _).comp hv
  let Cη := ‖mulCutoffLpL (⊤ : Opens (Euc N)) p hη hη_cpt‖
  refine Subtype.ext (ComplexWkp.toLp_injective (tendsto_nhds_unique hvalB
    (tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hvalT).const_mul Cη))))
  refine norm_indicator_mul_le (U := ⊤) (V := B) hη hη_cpt ?_
  filter_upwards [Lp.coeFn_sub (ComplexWkp.toLp (Tₗ (vn n)).val) (ComplexWkp.toLp (Tₗ v).val),
    hT (vn n), hT v,
    ae_restrict_of_ae_restrict_of_subset (subset_univ _)
      (Lp.coeFn_sub (ComplexWkp.toLp (vn n)) (ComplexWkp.toLp v))] with x h1 h2 h3 h4
  have hxT : x ∈ ((⊤ : Opens (Euc N)) : Set (Euc N)) := trivial
  rw [h1, Pi.sub_apply, h2, h3, Set.indicator_of_mem hxT, h4, Pi.sub_apply, mul_sub]

/-- Bounded smooth interior cutoff from `W^{2m,p}(ℝ^N; ℂ)` into `dirichletDomainSubmodule B` when
`tsupport η ⊆ B`. -/
theorem exists_mulCutoffInteriorL {N m : ℕ} {B : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη_cpt : HasCompactSupport η)
    (hηB : tsupport η ⊆ (B : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ T : ComplexWkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p (2 * m) →L[ℂ]
        dirichletDomainSubmodule volume B p m,
      ∀ w : ComplexWkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p (2 * m),
        (ComplexWkp.toLp (T w).val : EuclideanSpace ℝ (Fin N) → ℂ)
          =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin N)))]
          fun x ↦ (η x : ℂ) * ComplexWkp.toLp w x := by
  classical
  have hex : ∀ w : ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m),
      ∃ v : dirichletDomainSubmodule volume B p m,
        (ComplexWkp.toLp v.val : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
          fun x ↦ (η x : ℂ) * ComplexWkp.toLp w x := fun w ↦ by
    obtain ⟨v, hv, hae⟩ := exists_mem_complexWkp0Submodule_toLp_ae_eq_mul
      (μ := volume) (Ω := B) (p := p) hp hη hη_cpt hηB (2 * m)
      (ComplexWkp.restrictL (le_top : B ≤ ⊤) (2 * m) w)
    refine ⟨⟨v, mem_dirichletDomainSubmodule_iff.2
      (hasZeroDirichletTraceM_of_mem_complexWkp0Submodule m (Nat.le_mul_of_pos_left m two_pos) hv)⟩,
      ?_⟩
    filter_upwards [hae, ComplexWkp.toLp_restrictL_ae (le_top : B ≤ ⊤) (2 * m) w] with x h1 h2
    rw [h1, h2]
  choose toFun htoFun using hex
  let Tₗ : ComplexWkp volume (⊤ : Opens (Euc N)) p (2 * m) →ₗ[ℂ]
      dirichletDomainSubmodule volume B p m :=
    { toFun := toFun
      map_add' := fun w₁ w₂ ↦ Subtype.ext (ComplexWkp.toLp_injective (Lp.ext (by
        have hcoe : (toFun w₁ + toFun w₂ : dirichletDomainSubmodule volume B p m).val =
            (toFun w₁).val + (toFun w₂).val := rfl
        rw [hcoe, map_add]
        filter_upwards [htoFun (w₁ + w₂), htoFun w₁, htoFun w₂,
          Lp.coeFn_add (ComplexWkp.toLp (toFun w₁).val) (ComplexWkp.toLp (toFun w₂).val),
          ae_restrict_of_ae_restrict_of_subset (subset_univ _)
            (Lp.coeFn_add (ComplexWkp.toLp w₁) (ComplexWkp.toLp w₂))] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, map_add, h5, Pi.add_apply, mul_add])))
      map_smul' := fun c w ↦ Subtype.ext (ComplexWkp.toLp_injective (Lp.ext (by
        have hcoe : (c • toFun w : dirichletDomainSubmodule volume B p m).val = c • (toFun w).val :=
          rfl
        rw [RingHom.id_apply, hcoe, map_smul]
        filter_upwards [htoFun (c • w), htoFun w,
          Lp.coeFn_smul c (ComplexWkp.toLp (toFun w).val),
          ae_restrict_of_ae_restrict_of_subset (subset_univ _)
            (Lp.coeFn_smul c (ComplexWkp.toLp w))] with x h1 h2 h3 h4
        rw [h1, h3, Pi.smul_apply, h2, map_smul, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring))) }
  exact ⟨⟨Tₗ, continuous_of_toLp_ae_interior_mul hη hη_cpt Tₗ htoFun⟩, htoFun⟩

private def covPiecewise {N : ℕ} (U : Opens (Euc N)) (Φ : Euc N → Euc N) : Euc N → Euc N :=
  @Set.piecewise (Euc N) (fun _ ↦ Euc N) (U : Set (Euc N)) Φ (fun _ ↦ 0)
    (fun _ ↦ Classical.propDecidable _)

private lemma cov_piecewise_ae {N : ℕ} (U : Opens (Euc N)) (Φ : Euc N → Euc N) :
    covPiecewise U Φ =ᵐ[volume.restrict (U : Set (Euc N))] Φ := by
  classical
  exact (ae_restrict_mem U.isOpen.measurableSet).mono fun _ hx ↦ Set.piecewise_eq_of_mem _ _ _ hx

private lemma cov_piecewise_map_le {N k : ℕ} {U V : Opens (Euc N)} {Φ : Euc N → Euc N} {L c : ℝ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) :
    Measure.map (covPiecewise U Φ) (volume.restrict (U : Set (Euc N))) ≤
      (ENNReal.ofReal c)⁻¹ • volume.restrict (V : Set (Euc N)) := by
  rw [Measure.map_congr (cov_piecewise_ae U Φ)]
  exact hΦ.map_restrict_le volume

private lemma cov_piecewise_measurable {N k : ℕ} {U V : Opens (Euc N)} {Φ : Euc N → Euc N}
    {L c : ℝ} (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) :
    Measurable (covPiecewise U Φ) := by
  classical
  exact ContinuousOn.measurable_piecewise hΦ.differentiableOn.continuousOn
    (continuousOn_const (c := (0 : Euc N))) U.isOpen.measurableSet

/-- Bounded composition operator `g ↦ g ∘ Φ` on complex `L^p` spaces induced by a change of
variables `Φ : U → V`. -/
def compLpComplex {N k : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L c : ℝ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) :
    Lp ℂ p (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) →L[ℂ]
      Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
  Lp.compOfMapLeSmul ℂ (cov_piecewise_measurable hΦ).aemeasurable
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hΦ.pos).ne') (cov_piecewise_map_le hΦ)

theorem compLpComplex_ae {N k : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L c : ℝ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c)
    (g : Lp ℂ p (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))))) :
    (compLpComplex hΦ g : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ g (Φ x) := by
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (cov_piecewise_measurable hΦ).aemeasurable
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hΦ.pos).ne')
      (cov_piecewise_map_le hΦ) g, cov_piecewise_ae U Φ] with x hx hx'
  simpa [compLpComplex, hx'] using hx

private lemma tsupport_coordMultiDeriv_subset {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : MultiIndex N) (f : Euc N → F) :
    tsupport (coordMultiDeriv α f) ⊆ tsupport f := by
  rw [coordMultiDeriv_def]
  have aux : ∀ l : List (Fin N), tsupport (TauCeti.coordinateDeriv l f) ⊆ tsupport f := by
    intro l
    induction l with
    | nil => rw [TauCeti.coordinateDeriv_nil]
    | cons j js ih =>
      have hcons : TauCeti.coordinateDeriv (j :: js) f =
          fun x ↦ fderiv ℝ (TauCeti.coordinateDeriv js f) x (EuclideanSpace.single j 1) :=
        funext (TauCeti.coordinateDeriv_cons j js f)
      rw [hcons]
      exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans ih
  exact aux (multiIndexCoordList α)

private lemma memLp_top_commCoeff {N m : ℕ} (U : Opens (Euc N))
    (a : MultiIndex N → Euc N → ℂ)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (Euc N))))
    {η : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (β : MultiIndex N) :
    MemLp (fun x ↦ a α x * (α.choose β : ℂ) * ((coordMultiDeriv (α - β) η x : ℝ) : ℂ)) ⊤
      (volume.restrict (U : Set (Euc N))) := by
  have hd_cd : ContDiff ℝ 0 (coordMultiDeriv (α - β) η) :=
    contDiff_iff_contDiffAt.2 fun x ↦
      contDiffAt_coordMultiDeriv (k := 0) (m := MultiIndex.degree (α - β)) (α - β)
        ((hη.of_le (WithTop.coe_le_coe.2 le_top :
          ((MultiIndex.degree (α - β) : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt) (by omega)
  have hd_cpt : HasCompactSupport (coordMultiDeriv (α - β) η) :=
    HasCompactSupport.of_support_subset_isCompact hη_cpt.isCompact
      ((subset_tsupport _).trans (tsupport_coordMultiDeriv_subset (α - β) η))
  obtain ⟨M, hM⟩ := hd_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hd_cpt.norm
  have hd_mem : MemLp (fun x ↦ ((coordMultiDeriv (α - β) η x : ℝ) : ℂ)) ⊤
      (volume.restrict (U : Set (Euc N))) :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp hd_cd.continuous).aestronglyMeasurable
      (max 0 M) (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real]
        exact (hM ⟨x, rfl⟩).trans (le_max_right 0 M))
  have h1 : MemLp (fun x ↦ a α x * (α.choose β : ℂ)) ⊤ (volume.restrict (U : Set (Euc N))) :=
    (ha α hα).mul_const _
  exact (h1.mul hd_mem).ae_eq (Eventually.of_forall fun _ ↦ rfl)

/-- Bounded lower-order commutator operator `[L_a, η] : W^{2m,p}(U; ℂ) →L[ℂ] L^p(U; ℂ)` for a
smooth compactly supported real multiplier `η`. -/
def ellipticCommutatorL {N m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) :
    ComplexWkp volume U p (2 * m) →L[ℂ]
      Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
  (-1 : ℂ) ^ m • ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
    ∑ β ∈ ((MultiIndex.iicFinset α.val).erase α.val).attach,
      (((ContinuousLinearMap.mul ℂ ℂ).holderL (volume.restrict (U : Set (Euc N))) ⊤ p p
        ((memLp_top_commCoeff U a ha hη hη_cpt α.val
            (mem_multiIndicesLe.1 α.property) β.val).toLp _)).comp
        (weakMultiDeriv β.val ((multiIndex_degree_le_of_le
          (MultiIndex.mem_iicFinset_iff.1 (Finset.mem_of_mem_erase β.property))).trans
          (mem_multiIndicesLe.1 α.property))))

/-- Exact commutator identity `L_a (η u) = η (L_a u) + [L_a, η] u` in `L^p(U; ℂ)`. -/
theorem ellipticOpLpL_cutoff_eq_add_commutator {N m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    {u v : ComplexWkp volume U p (2 * m)}
    (hv : (ComplexWkp.toLp v : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ (η x : ℂ) * ComplexWkp.toLp u x) :
    ellipticOpLpL U p m a ha v =
      mulCutoffLpL U p hη hη_cpt (ellipticOpLpL U p m a ha u) +
        ellipticCommutatorL U p a ha hη hη_cpt u := by
  let ν := volume.restrict (U : Set (Euc N))
  let term : (α : {α // α ∈ multiIndicesLe N (2 * m)}) →
      {β // β ∈ (MultiIndex.iicFinset α.val).erase α.val} → Lp ℂ p ν := fun α β ↦
    ((ContinuousLinearMap.mul ℂ ℂ).holderL ν ⊤ p p
      ((memLp_top_commCoeff U a ha hη hη_cpt α.val (mem_multiIndicesLe.1 α.property) β.val).toLp _))
      (weakMultiDeriv β.val ((multiIndex_degree_le_of_le
        (MultiIndex.mem_iicFinset_iff.1 (Finset.mem_of_mem_erase β.property))).trans
        (mem_multiIndicesLe.1 α.property)) u)
  let sumTerm : Lp ℂ p ν :=
    ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
      ∑ β ∈ ((MultiIndex.iicFinset α.val).erase α.val).attach, term α β
  have hcomm_ae : (ellipticCommutatorL U p a ha hη hη_cpt u : Euc N → ℂ) =ᵐ[ν]
      fun x ↦ (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        a α.val x * ∑ β ∈ (MultiIndex.iicFinset α.val).erase α.val,
          (α.val.choose β : ℂ) * ((coordMultiDeriv (α.val - β) η x : ℝ) : ℂ) *
            if hβ : MultiIndex.degree β ≤ 2 * m then
              (weakMultiDeriv β hβ u : Euc N → ℂ) x
            else 0 := by
    have happly : ellipticCommutatorL U p a ha hη hη_cpt u = (-1 : ℂ) ^ m • sumTerm := by
      simp [ellipticCommutatorL, sumTerm, term]
    have hinner : ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
        ((∑ β ∈ ((MultiIndex.iicFinset α.val).erase α.val).attach, term α β : Lp ℂ p ν) :
          Euc N → ℂ) =ᵐ[ν]
        fun x ↦ a α.val x * ∑ β ∈ (MultiIndex.iicFinset α.val).erase α.val,
          (α.val.choose β : ℂ) * ((coordMultiDeriv (α.val - β) η x : ℝ) : ℂ) *
            if hβ : MultiIndex.degree β ≤ 2 * m then
              (weakMultiDeriv β hβ u : Euc N → ℂ) x
            else 0 := fun α ↦ by
      have ht : ∀ᵐ x ∂ν, ∀ β : {β // β ∈ (MultiIndex.iicFinset α.val).erase α.val},
          (term α β : Euc N → ℂ) x =
            a α.val x * (α.val.choose β.val : ℂ) * ((coordMultiDeriv (α.val - β.val) η x : ℝ) : ℂ) *
              (weakMultiDeriv β.val ((multiIndex_degree_le_of_le
                (MultiIndex.mem_iicFinset_iff.1 (Finset.mem_of_mem_erase β.property))).trans
                (mem_multiIndicesLe.1 α.property)) u : Euc N → ℂ) x :=
        ae_all_iff.2 fun β ↦ by
          filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := p)
              ((memLp_top_commCoeff U a ha hη hη_cpt α.val
                  (mem_multiIndicesLe.1 α.property) β.val).toLp _)
              (weakMultiDeriv β.val _ u),
            (memLp_top_commCoeff U a ha hη hη_cpt α.val
                (mem_multiIndicesLe.1 α.property) β.val).coeFn_toLp]
            with x h1 h2
          simpa [term, h2] using h1
      filter_upwards [coeFn_sum_lp ((MultiIndex.iicFinset α.val).erase α.val).attach (term α), ht]
        with x hsum htx
      rw [hsum, Finset.mul_sum, ← Finset.sum_attach ((MultiIndex.iicFinset α.val).erase α.val)]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hβle : MultiIndex.degree β.val ≤ 2 * m :=
        (multiIndex_degree_le_of_le
          (MultiIndex.mem_iicFinset_iff.1 (Finset.mem_of_mem_erase β.property))).trans
          (mem_multiIndicesLe.1 α.property)
      rw [htx β]
      simp only [hβle, ↓reduceDIte]
      ring
    rw [happly]
    filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ m) sumTerm,
      coeFn_sum_lp (multiIndicesLe N (2 * m)).attach
        (fun α ↦ ∑ β ∈ ((MultiIndex.iicFinset α.val).erase α.val).attach, term α β),
      ae_all_iff.2 hinner] with x hsmul hsum hall
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hsum]
    congr 1
    exact Finset.sum_congr rfl fun α _ ↦ hall α
  refine Lp.ext ?_
  filter_upwards [ellipticOpLpL_cutoff_ae_eq U p m a ha hη hv,
    Lp.coeFn_add (mulCutoffLpL U p hη hη_cpt (ellipticOpLpL U p m a ha u))
      (ellipticCommutatorL U p a ha hη hη_cpt u),
    coeFn_mulCutoffLpL_ae U p hη hη_cpt (ellipticOpLpL U p m a ha u), hcomm_ae]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]

@[simp]
theorem ellipticCommutatorL_zero_cutoff {N m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (h0 : ContDiff ℝ ∞ (0 : EuclideanSpace ℝ (Fin N) → ℝ))
    (h0_cpt : HasCompactSupport (0 : EuclideanSpace ℝ (Fin N) → ℝ)) :
    ellipticCommutatorL U p a ha h0 h0_cpt = 0 := by
  ext1 u
  have hv : (ComplexWkp.toLp (0 : ComplexWkp volume U p (2 * m)) : Euc N → ℂ)
      =ᵐ[volume.restrict (U : Set (Euc N))]
      fun x ↦ (((0 : Euc N → ℝ) x : ℝ) : ℂ) * ComplexWkp.toLp u x := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ p (volume.restrict (U : Set (Euc N)))] with x hx
    rw [hx]
    simp
  have h := ellipticOpLpL_cutoff_eq_add_commutator U p a ha h0 h0_cpt hv
  rw [map_zero, mulCutoffLpL_zero, zero_apply, zero_add] at h
  exact h.symm

/-- Scale-weighted `O(μ⁻¹)` norm bound on the commutator `[L_a, η] u` in terms of the
`μ`-weighted Sobolev seminorms of `u`. -/
theorem norm_ellipticCommutatorL_le {N m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {μ : ℝ}, 1 ≤ μ → ∀ u : ComplexWkp volume U p (2 * m),
      ‖ellipticCommutatorL U p a ha hη hη_cpt u‖ ≤
        (K / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
          μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u‖ := by
  let ν := volume.restrict (U : Set (Euc N))
  let s := multiIndicesLe N (2 * m)
  let K : ℝ := ∑ α ∈ s.attach, ∑ β ∈ ((MultiIndex.iicFinset α.val).erase α.val).attach,
    ‖(memLp_top_commCoeff U a ha hη hη_cpt α.val (mem_multiIndicesLe.1 α.property) β.val).toLp _‖
  refine ⟨K, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun {μ} hμ1 u ↦ ?_⟩
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ1
  let W : ℝ := ∑ γ ∈ s.attach,
    μ ^ (2 * m - MultiIndex.degree γ.val) * ‖weakMultiDeriv γ.val
        (mem_multiIndicesLe.1 γ.property) u‖
  have happly : ellipticCommutatorL U p a ha hη hη_cpt u =
      (-1 : ℂ) ^ m • ∑ α ∈ s.attach, ∑ β ∈ ((MultiIndex.iicFinset α.val).erase α.val).attach,
        ((ContinuousLinearMap.mul ℂ ℂ).holderL ν ⊤ p p
          ((memLp_top_commCoeff U a ha hη hη_cpt α.val
              (mem_multiIndicesLe.1 α.property) β.val).toLp _))
          (weakMultiDeriv β.val ((multiIndex_degree_le_of_le
            (MultiIndex.mem_iicFinset_iff.1 (Finset.mem_of_mem_erase β.property))).trans
            (mem_multiIndicesLe.1 α.property)) u) := by
    simp [ellipticCommutatorL, s, ν]
  rw [happly, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_sum_le _ _).trans ?_
  change _ ≤ (K / μ) * W
  dsimp only [K]
  rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  have hβ_mem : β.val ∈ MultiIndex.iicFinset α.val := Finset.mem_of_mem_erase β.property
  have hβ_ne : β.val ≠ α.val := Finset.ne_of_mem_erase β.property
  have hβ_le_α : β.val ≤ α.val := MultiIndex.mem_iicFinset_iff.1 hβ_mem
  have hβ_deg_lt : MultiIndex.degree β.val < MultiIndex.degree α.val := by
    refine lt_of_le_of_ne (multiIndex_degree_le_of_le hβ_le_α) fun heq ↦ hβ_ne ?_
    have h0 := MultiIndex.eq_zero_of_degree_eq_zero (by rw [MultiIndex.degree_sub hβ_le_α]; omega)
    ext i
    have hi : (α.val - β.val) i = 0 := congrFun h0 i
    have hbi : β.val i ≤ α.val i := hβ_le_α i
    simp only [Pi.sub_apply] at hi
    omega
  have hβ_le : MultiIndex.degree β.val ≤ 2 * m :=
      hβ_deg_lt.le.trans (mem_multiIndicesLe.1 α.property)
  have hβ_strict : 1 ≤ 2 * m - MultiIndex.degree β.val := by
    have := mem_multiIndicesLe.1 α.property; omega
  have hpow : μ ≤ μ ^ (2 * m - MultiIndex.degree β.val) := by
    simpa using pow_le_pow_right₀ hμ1 hβ_strict
  have hsingle : μ ^ (2 * m - MultiIndex.degree β.val) * ‖weakMultiDeriv β.val hβ_le u‖ ≤ W :=
    Finset.single_le_sum (f := fun γ : {γ // γ ∈ s} ↦
      μ ^ (2 * m - MultiIndex.degree γ.val) * ‖weakMultiDeriv γ.val
          (mem_multiIndicesLe.1 γ.property) u‖)
      (fun _ _ ↦ by positivity) (Finset.mem_attach _ ⟨β.val, mem_multiIndicesLe.2 hβ_le⟩)
  have hderiv_le : ‖weakMultiDeriv β.val hβ_le u‖ ≤ W / μ := by
    rw [le_div_iff₀ hμpos, mul_comm]
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hsingle
  have h1 := ContinuousLinearMap.le_opNorm
    ((ContinuousLinearMap.mul ℂ ℂ).holderL ν ⊤ p p
      ((memLp_top_commCoeff U a ha hη hη_cpt α.val (mem_multiIndicesLe.1 α.property) β.val).toLp _))
    (weakMultiDeriv β.val hβ_le u)
  have h2 := opNorm_mul_holderL_le (p := p)
    ((memLp_top_commCoeff U a ha hη hη_cpt α.val (mem_multiIndicesLe.1 α.property) β.val).toLp _)
  calc _ ≤ ‖(memLp_top_commCoeff U a ha hη hη_cpt α.val
      (mem_multiIndicesLe.1 α.property) β.val).toLp _‖ *
        ‖weakMultiDeriv β.val hβ_le u‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ ≤ ‖(memLp_top_commCoeff U a ha hη hη_cpt α.val
        (mem_multiIndicesLe.1 α.property) β.val).toLp _‖ *
        (W / μ) := mul_le_mul_of_nonneg_left hderiv_le (norm_nonneg _)
    _ = ‖(memLp_top_commCoeff U a ha hη hη_cpt α.val
        (mem_multiIndicesLe.1 α.property) β.val).toLp _‖ *
        W / μ := by rw [mul_div_assoc']

end CutoffAndCommutator

/-! ### 3. Smooth Partition of Unity and Closed-Ball Strong Ellipticity -/

section PartitionAndEllipticity

private lemma sum_telescoping_partition {M : ℕ} (g : Fin M → ℝ) :
    ∑ i : Fin M, g i * ∏ j : Fin M with j < i, (1 - g j) = 1 - ∏ i : Fin M, (1 - g i) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hcast : ∀ i : Fin M,
        ∏ j : Fin (M + 1) with j < i.castSucc, (1 - g j) =
          ∏ j : Fin M with j < i, (1 - g j.castSucc) := fun i ↦ by
      refine Finset.prod_bij
        (fun j hj ↦ ⟨j.val, lt_trans (Fin.lt_def.1 (Finset.mem_filter.1 hj).2) i.isLt⟩)
        ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.1 (Finset.mem_filter.1 hj).2⟩
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) heq)
      · intro j hj
        refine ⟨j.castSucc, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Fin.lt_def.2 (Fin.lt_def.1 (Finset.mem_filter.1 hj).2)⟩, Fin.ext rfl⟩
      · intro j _
        rfl
    have hlast : ∏ j : Fin (M + 1) with j < Fin.last M, (1 - g j) =
        ∏ j : Fin M, (1 - g j.castSucc) := by
      refine Finset.prod_bij
        (fun j hj ↦ ⟨j.val, Fin.lt_def.1 (Finset.mem_filter.1 hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
        (fun j _ ↦ ⟨j.castSucc, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩,
          Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hcast]
    rw [ih (fun i ↦ g i.castSucc), hlast]
    ring

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | @insert a s ha ih =>
    have hmul : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Finite smooth partition of unity with dominating cutoffs on a compact set.**
Given a compact set `K` covered by finitely many open sets `W : Fin M → Set E` in a
finite-dimensional real normed space `E`, there exist `C^∞` compactly supported functions
`η, χ : Fin M → E → ℝ` such that `tsupport (η i) ⊆ interior (χ i ⁻¹' {1})`,
`tsupport (χ i) ⊆ W i`, and `∑ i, η i x = 1` for all `x ∈ K`. -/
theorem exists_smooth_partition_of_unity_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : ℕ} {K : Set E} (hK : IsCompact K)
    {W : Fin M → Set E} (hW : ∀ i, IsOpen (W i)) (hcov : K ⊆ ⋃ i, W i) :
    ∃ (η χ : Fin M → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (η i)) ∧
      (∀ i, HasCompactSupport (η i)) ∧
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i, tsupport (η i) ⊆ interior (χ i ⁻¹' {1})) ∧
      (∀ i, tsupport (χ i) ⊆ W i) ∧
      (∀ x ∈ K, ∑ i, η i x = 1) := by
  have hpoint : ∀ x ∈ K, ∃ (i : Fin M) (r : ℝ), 0 < r ∧ Metric.closedBall x r ⊆ W i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hx)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hW i) x hi
    exact ⟨i, r / 2, half_pos hr,
      (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose ix rx hrx_pos hrx_sub using fun x : K ↦ hpoint x.val x.property
  have hopen_cov : K ⊆ ⋃ x : K, Metric.ball x.val (rx x) := fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hrx_pos ⟨x, hx⟩)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.val (rx x))
    (fun _ ↦ Metric.isOpen_ball) hopen_cov
  let Ki : Fin M → Set E := fun i ↦
    ⋃ x ∈ F.filter (fun y ↦ ix y = i), Metric.closedBall x.val (rx x)
  have hKi_cpt : ∀ i, IsCompact (Ki i) := fun i ↦
    (F.filter (fun y ↦ ix y = i)).isCompact_biUnion fun x _ ↦ isCompact_closedBall x.val (rx x)
  have hKi_sub : ∀ i, Ki i ⊆ W i := fun i x hx ↦ by
    simp only [Ki, Set.mem_iUnion, Finset.mem_filter] at hx
    rcases hx with ⟨y, ⟨_, rfl⟩, hy⟩
    exact hrx_sub y hy
  have hK_sub_Ki : K ⊆ ⋃ i, Ki i := fun x hx ↦ by
    have hxF := hF hx
    simp only [Set.mem_iUnion, exists_prop] at hxF
    rcases hxF with ⟨y, hyF, hyb⟩
    exact Set.mem_iUnion.2 ⟨ix y, Set.mem_biUnion (Finset.mem_filter.2 ⟨hyF, rfl⟩)
      (Metric.ball_subset_closedBall hyb)⟩
  choose g hg_cd _ hg_one hg_cpt hg_tsupp using fun i : Fin M ↦
    (hKi_cpt i).exists_contDiff_cutoff (hW i) (hKi_sub i)
  let η : Fin M → E → ℝ := fun i x ↦ g i x * ∏ j : Fin M with j < i, (1 - g j x)
  have hη_cd : ∀ i, ContDiff ℝ ∞ (η i) := fun i ↦
    (hg_cd i).mul (contDiff_finset_prod _ (fun j x ↦ 1 - g j x) fun j _ ↦
      contDiff_const.sub (hg_cd j))
  have hη_tsupp : ∀ i, tsupport (η i) ⊆ tsupport (g i) := fun i ↦ tsupport_mul_subset_left
  have hη_cpt : ∀ i, HasCompactSupport (η i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact (hg_cpt i).isCompact
      ((subset_tsupport _).trans (hη_tsupp i))
  choose χ hχ_cd _ hχ_one hχ_cpt hχ_tsupp using fun i : Fin M ↦
    (hη_cpt i).isCompact.exists_contDiff_cutoff (hW i) ((hη_tsupp i).trans (hg_tsupp i))
  refine ⟨η, χ, hη_cd, hη_cpt, hχ_cd, hχ_cpt, hχ_one, hχ_tsupp, fun x hx ↦ ?_⟩
  have hsum := sum_telescoping_partition (fun i ↦ g i x)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 (hK_sub_Ki hx)
  have hg1 : g i₀ x = 1 := interior_subset (hg_one i₀ hi₀)
  have hprod0 : ∏ i : Fin M, (1 - g i x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hg1, sub_self])
  simpa [η, hprod0] using hsum

private lemma continuousOn_finset_sum_local {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → X → ℂ) (S : Set X) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Extending strong ellipticity from the open unit ball to the closed unit ball when the top-order
coefficients are continuous on `Metric.closedBall 0 1`. -/
theorem isStronglyEllipticOn_closedBall_of_ball {N m : ℕ}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha_cont : ∀ α : MultiIndex N, MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1))
    (hell : IsStronglyEllipticOn (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) m a) :
    IsStronglyEllipticOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) m a := by
  rw [isStronglyEllipticOn_def] at hell ⊢
  obtain ⟨lam, hlam, hbound⟩ := hell
  refine ⟨lam, hlam, fun x hx ξ ↦ ?_⟩
  let xn : ℕ → Euc N := fun n ↦ ((n : ℝ) / ((n : ℝ) + 1)) • x
  have hxn_ball : ∀ n : ℕ, xn n ∈ Metric.ball (0 : Euc N) 1 := fun n ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hfrac_nonneg : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hfrac_lt : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
    have hx_le : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    calc ‖xn n‖ = ((n : ℝ) / ((n : ℝ) + 1)) * ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hfrac_nonneg]
      _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hx_le hfrac_nonneg
      _ < 1 := by simpa using hfrac_lt
  have hxn_cl : ∀ n : ℕ, xn n ∈ Metric.closedBall (0 : Euc N) 1 := fun n ↦
    Metric.ball_subset_closedBall (hxn_ball n)
  have htend_t : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have htend_x : Tendsto xn atTop (𝓝 x) := by
    simpa [xn] using htend_t.smul_const x
  have hsym_cont : ContinuousOn (fun y ↦ (principalSymbol m a y ξ).re)
      (Metric.closedBall (0 : Euc N) 1) := by
    have h1 : ContinuousOn (fun y ↦ principalSymbol m a y ξ)
        (Metric.closedBall (0 : Euc N) 1) := by
      have heq : (fun y ↦ principalSymbol m a y ξ) =
          fun y ↦ ∑ α ∈ multiIndicesEq N (2 * m), a α y * (monomialSymbol α ξ : ℂ) :=
        funext fun y ↦ principalSymbol_def m a y ξ
      rw [heq]
      exact continuousOn_finset_sum_local _ _ _ fun α hα ↦
        (ha_cont α (mem_multiIndicesEq.1 hα)).mul continuousOn_const
    exact Complex.continuous_re.comp_continuousOn h1
  have htend_sym : Tendsto (fun n ↦ (principalSymbol m a (xn n) ξ).re) atTop
      (𝓝 ((principalSymbol m a x ξ).re)) :=
    (hsym_cont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      htend_x (Eventually.of_forall hxn_cl))
  exact ge_of_tendsto htend_sym (Eventually.of_forall fun n ↦ hbound (xn n) (hxn_ball n) ξ)

end PartitionAndEllipticity

end HigherOrderElliptic
