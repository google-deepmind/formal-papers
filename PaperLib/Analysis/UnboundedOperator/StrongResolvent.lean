/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Strong Resolvent Convergence and Unbounded Spectral Witnesses

This module establishes strong resolvent convergence theorems for nonnegative self-adjoint
partial linear maps on a complex Hilbert space `H` (including bounded perturbations of truncated
fractional powers and their square roots) and constructs a concrete unbounded diagonal witness
`LinearPMap.natShiftDiag` on `ℓ²(ℕ, ℂ)`.

## Main declarations

* **Strong resolvent convergence:** `LinearPMap.tendsto_integral_of_tendsto_resolvent`,
  `LinearPMap.tendsto_resolvent_add_rpow_truncate`, `LinearPMap.tendsto_sqrt_add_rpow_truncate`.
* **Unbounded witness:** `LinearPMap.natShiftDiagDomain`, `LinearPMap.mem_natShiftDiagDomain_iff`,
  `LinearPMap.natShiftDiag`, `LinearPMap.natShiftDiag_domain`, `LinearPMap.natShiftDiag_apply`,
  `LinearPMap.isSelfAdjoint_natShiftDiag`, `LinearPMap.isNonnegative_natShiftDiag`,
  `LinearPMap.not_mem_natShiftDiag_domain_witness`, `LinearPMap.supportProj_natShiftDiag`,
  `LinearPMap.single_mem_natShiftDiag_domain`, `LinearPMap.natShiftDiag_single`,
  `LinearPMap.truncate_natShiftDiag_single`, `LinearPMap.single_mem_natShiftDiag_rpow_domain`,
  `LinearPMap.rpow_natShiftDiag_single`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VIII.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265 (2012),
  Chapters 4–5 and 13.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal Polynomial

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Private spectral-integral and strong-convergence helpers -/

section Helpers

private lemma pvm_integral_add (P : ProjValMeasure ℝ H) (f g : BoundedBorelFunction ℝ) :
    P.integral (f + g) = P.integral f + P.integral g := by simp

private lemma pvm_integral_sub (P : ProjValMeasure ℝ H) (f g : BoundedBorelFunction ℝ) :
    P.integral (f - g) = P.integral f - P.integral g := by simp

private lemma pvm_integral_neg (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ) :
    P.integral (-f) = -P.integral f := by simp

private lemma pvm_integral_smul (P : ProjValMeasure ℝ H) (c : ℂ) (f : BoundedBorelFunction ℝ) :
    P.integral (c • f) = c • P.integral f := by simp

private lemma isSelfAdjoint_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) : IsSelfAdjoint T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint

private lemma isNonnegative_toPMap_top {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    (T.toLinearMap.toPMap ⊤).IsNonnegative := by
  rw [isNonnegative_iff]; intro y
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  have hy : (T.toLinearMap.toPMap ⊤) y = T (y : H) := rfl
  have hsym := hpos.isSelfAdjoint.isSymmetric (y : H) (y : H)
  rw [ContinuousLinearMap.coe_coe] at hsym
  rw [hy, RCLike.re_to_complex, ← hsym]; exact hpos.re_inner_nonneg_left (y : H)

private lemma aeval_pvm_integral (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    (p : ℂ[X]) : Polynomial.aeval (P.integral f) p = P.integral (Polynomial.aeval f p) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [Polynomial.aeval_add, Polynomial.aeval_add, pvm_integral_add, h₁, h₂]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, map_mul, map_pow]
    rw [pvm_integral_smul, map_one]

private lemma aeval_bbf_apply (f : BoundedBorelFunction ℝ) (p : ℂ[X]) (r : ℝ) :
    (Polynomial.aeval f p) r = p.eval (f r) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [Polynomial.aeval_add, _root_.add_apply, Polynomial.eval_add, h₁, h₂]
  | monomial k c =>
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.eval_monomial]

omit [CompleteSpace H] in
private lemma tendsto_mul_apply_of_strong {α : Type*} {l : Filter α}
    {S T : α → H →L[ℂ] H} {S₀ T₀ : H →L[ℂ] H} {M : ℝ} (hbd : ∀ᶠ n in l, ‖S n‖ ≤ M)
    (hS : ∀ y : H, Tendsto (fun n ↦ S n y) l (𝓝 (S₀ y)))
    (hT : ∀ y : H, Tendsto (fun n ↦ T n y) l (𝓝 (T₀ y))) (x : H) :
    Tendsto (fun n ↦ (S n * T n) x) l (𝓝 ((S₀ * T₀) x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n ↦ ‖S n (T n x - T₀ x)‖) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n ↦ max M 0 * ‖T n x - T₀ x‖) ?_ ?_
    · filter_upwards [hbd] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (ContinuousLinearMap.le_opNorm (S n) _).trans
        (mul_le_mul_of_nonneg_right (hn.trans (le_max_left M 0)) (norm_nonneg _))
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hT x)).const_mul (max M 0)
  have hlim : Tendsto (fun n ↦ ‖S n (T n x - T₀ x)‖ + ‖S n (T₀ x) - S₀ (T₀ x)‖) l (𝓝 0) := by
    simpa using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp (hS (T₀ x)))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  rw [show (S n * T n) x - (S₀ * T₀) x = S n (T n x - T₀ x) + (S n (T₀ x) - S₀ (T₀ x)) by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, (S n).map_sub (T n x) (T₀ x)]; abel]
  exact norm_add_le _ _

end Helpers

/-! ### Strong resolvent convergence -/

section StrongResolvent

/-- **Strong resolvent convergence of bounded continuous functional calculus.** -/
theorem tendsto_integral_of_tendsto_resolvent {T : ℕ → H →ₗ.[ℂ] H} {T₀ : H →ₗ.[ℂ] H}
    (hT : ∀ n, IsSelfAdjoint (T n)) (hT_nn : ∀ n, (T n).IsNonnegative)
    (hT₀ : IsSelfAdjoint T₀) (hT₀_nn : T₀.IsNonnegative)
    (hres : ∀ x : H, Tendsto (fun n : ℕ ↦ (-(T n).resolvent (-(1 : ℂ))) x) atTop
      (𝓝 ((-T₀.resolvent (-(1 : ℂ))) x)))
    {g : ℝ → ℂ} (hg : Continuous g) {l : ℂ} (hl : Tendsto g atTop (𝓝 l))
    (gTilde : BoundedBorelFunction ℝ) (hgT : ∀ r : ℝ, 0 ≤ r → gTilde r = g r) (x : H) :
    Tendsto (fun n : ℕ ↦ ((T n).spectralPVM (hT n)).integral gTilde x) atTop
      (𝓝 ((T₀.spectralPVM hT₀).integral gTilde x)) := by
  let R : ℕ → H →L[ℂ] H := fun n ↦ -(T n).resolvent (-(1 : ℂ))
  let R₀ : H →L[ℂ] H := -T₀.resolvent (-(1 : ℂ))
  have hR_bd (n : ℕ) : ‖R n‖ ≤ 1 := by
    simpa [R, norm_neg] using (hT_nn n).norm_resolvent_neg_ofReal_le (hT n) zero_lt_one
  let F : ℝ → ℂ := fun u ↦ if u ≤ 0 then l else g (u⁻¹ - 1)
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [ContinuousWithinAt, show F 0 = l by simp [F], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hl ε hε
      refine ⟨(max M 0 + 1)⁻¹, by positivity, fun v hv hdist ↦ ?_⟩
      by_cases hv0 : v = 0
      · subst hv0; simpa [F] using hε
      · have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
        have hinv : max M 0 + 1 < v⁻¹ := (lt_inv_comm₀ (by positivity) hv_pos).mpr
          (by simpa [Real.dist_eq, abs_of_pos hv_pos] using hdist)
        simpa [F, not_le.mpr hv_pos] using hM (v⁻¹ - 1) (by linarith [le_max_left M 0])
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hloc : F =ᶠ[𝓝 u] fun v ↦ g (v⁻¹ - 1) :=
        Filter.Eventually.mono (Ioi_mem_nhds hu_pos) fun v hv ↦ by simp [F, not_le.mpr hv]
      exact ((hg.continuousAt.comp ((continuousAt_inv₀ hu0).sub continuousAt_const)).congr
        hloc.symm).continuousWithinAt
  have hpow_conv (k : ℕ) (y : H) :
      Tendsto (fun n : ℕ ↦ (R n ^ k) y) atTop (𝓝 ((R₀ ^ k) y)) := by
    induction k generalizing y with
    | zero => simpa only [pow_zero] using tendsto_const_nhds
    | succ k ih =>
      simp_rw [pow_succ']
      exact tendsto_mul_apply_of_strong (M := 1) (Eventually.of_forall hR_bd) hres ih y
  have hpoly_conv (p : ℂ[X]) (y : H) :
      Tendsto (fun n : ℕ ↦ (Polynomial.aeval (R n) p) y) atTop (𝓝 ((Polynomial.aeval R₀ p) y)) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [Polynomial.aeval_add, _root_.add_apply]; exact hp₁.add hp₂
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
        mul_apply_eq_comp, one_apply_eq_self]
      exact (hpow_conv k y).const_smul c
  rw [Metric.tendsto_atTop]; intro ε hε
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, fun _ _ ↦ by simpa using hε⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set δ : ℝ := ε / (6 * ‖x‖); have hδ : 0 < δ := by positivity
  obtain ⟨pr, hpr⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun u ↦ (F u).re)
    (Complex.continuous_re.comp_continuousOn hF_cont) δ hδ
  obtain ⟨pi, hpi⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun u ↦ (F u).im)
    (Complex.continuous_im.comp_continuousOn hF_cont) δ hδ
  let p : ℂ[X] := pr.map (algebraMap ℝ ℂ) + Polynomial.C I * pi.map (algebraMap ℝ ℂ)
  have hp_near : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖p.eval (u : ℂ) - F u‖ ≤ 2 * δ := fun u hu ↦ by
    have hev : p.eval (u : ℂ) = ((pr.eval u : ℝ) : ℂ) + I * ((pi.eval u : ℝ) : ℂ) := by
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      rw [show (u : ℂ) = algebraMap ℝ ℂ u from rfl, Polynomial.eval_map_apply,
        Polynomial.eval_map_apply]; rfl
    have hF_split : F u = ((F u).re : ℂ) + I * ((F u).im : ℂ) := by
      rw [mul_comm I]; exact (Complex.re_add_im (F u)).symm
    have hsub : p.eval (u : ℂ) - F u =
        ((pr.eval u - (F u).re : ℝ) : ℂ) + I * ((pi.eval u - (F u).im : ℝ) : ℂ) := by
      conv_lhs => rw [hev, hF_split]
      push_cast; ring
    rw [hsub]
    calc ‖((pr.eval u - (F u).re : ℝ) : ℂ) + I * ((pi.eval u - (F u).im : ℝ) : ℂ)‖
        ≤ ‖((pr.eval u - (F u).re : ℝ) : ℂ)‖ + ‖I * ((pi.eval u - (F u).im : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |pr.eval u - (F u).re| + |pi.eval u - (F u).im| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ δ + δ := add_le_add (hpr u hu).le (hpi u hu).le
      _ = 2 * δ := by ring
  have happ_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) :
      ‖(A.spectralPVM hA).integral gTilde x - (Polynomial.aeval (-A.resolvent (-(1 : ℂ))) p) x‖ ≤
        2 * δ * ‖x‖ := by
    rw [show -A.resolvent (-(1 : ℂ)) =
          (A.spectralPVM hA).integral (-nonnegResolventSymbol 1 zero_lt_one) by
        rw [pvm_integral_neg, hA_nn.spectralPVM_resolvent_neg_ofReal hA zero_lt_one,
          Complex.ofReal_one],
      aeval_pvm_integral, ← _root_.sub_apply, ← pvm_integral_sub]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [(A.spectralPVM hA).norm_sq_integral_apply]
    set qSym := gTilde - Polynomial.aeval (-nonnegResolventSymbol 1 zero_lt_one) p
    have hint : Integrable (fun r ↦ ‖qSym r‖ ^ 2) ((A.spectralPVM hA).diag x) :=
      Integrable.of_bound ((qSym.measurable.norm).pow_const 2).aestronglyMeasurable (‖qSym‖ ^ 2)
        (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (qSym.norm_coe_le_norm r) 2)
    have hle : ∫ r, ‖qSym r‖ ^ 2 ∂((A.spectralPVM hA).diag x) ≤
        ∫ _ : ℝ, (2 * δ) ^ 2 ∂((A.spectralPVM hA).diag x) := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [(A.spectralPVM hA).ae_diag_of_ae x
        (hA_nn.spectralPVM_ae_nonneg hA)] with r hr
      have h1 : (-nonnegResolventSymbol 1 zero_lt_one) r = (((r + 1)⁻¹ : ℝ) : ℂ) := by
        rw [_root_.neg_apply, nonnegResolventSymbol_apply, max_eq_left hr,
          Complex.ofReal_one, show -(1 : ℂ) - (r : ℂ) = -((r : ℂ) + 1) by ring, inv_neg, neg_neg]
        push_cast; rfl
      rw [show qSym r = gTilde r - (Polynomial.aeval (-nonnegResolventSymbol 1 zero_lt_one) p) r
        from rfl, hgT r hr, aeval_bbf_apply, h1, norm_sub_rev]
      have hu : (r + 1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
      have hFu : F (r + 1)⁻¹ = g r := by
        simp [F, not_le.mpr (inv_pos.mpr (by linarith : (0 : ℝ) < r + 1))]
      rw [← hFu]; exact pow_le_pow_left₀ (norm_nonneg _) (hp_near _ hu) 2
    refine hle.trans ?_
    rw [integral_const, smul_eq_mul, measureReal_def, (A.spectralPVM hA).diag_univ,
      ENNReal.toReal_pow, toReal_eNorm]; ring_nf; exact le_rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpoly_conv p x) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have h1 := happ_bound (T n) (hT n) (hT_nn n)
  have h2 := hN n hn; rw [dist_eq_norm] at h2
  have h3 := happ_bound T₀ hT₀ hT₀_nn
  have h4 := norm_sub_le_norm_sub_add_norm_sub (((T n).spectralPVM (hT n)).integral gTilde x)
    ((Polynomial.aeval (R n) p) x) ((T₀.spectralPVM hT₀).integral gTilde x)
  have h5 := norm_sub_le_norm_sub_add_norm_sub ((Polynomial.aeval (R n) p) x)
    ((Polynomial.aeval R₀ p) x) ((T₀.spectralPVM hT₀).integral gTilde x)
  rw [norm_sub_rev ((Polynomial.aeval R₀ p) x)] at h5
  have h2δ : 2 * δ * ‖x‖ = ε / 3 := by simp only [δ]; field_simp [hx_pos.ne']; ring
  linarith

private lemma tendsto_resolvent_truncate_rpow {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : H) :
    Tendsto (fun N : ℕ ↦
        (((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α).toLinearMap.toPMap ⊤).resolvent
          (-(t : ℂ)) x)
      atTop (𝓝 ((B.rpow hB hB_nn α).resolvent (-(t : ℂ)) x)) := by
  set P := B.spectralPVM hB; let f : ℝ → ℝ := fun r ↦ (max r 0) ^ α
  have hf : Measurable f := measurable_max_zero_rpow α
  have hbd_val (N : ℕ) (r : ℝ) :
      ‖(-(t : ℂ) - (((min (max r 0) (N : ℝ)) ^ α : ℝ) : ℂ))⁻¹‖ ≤ t⁻¹ := by
    rw [norm_inv]; refine inv_anti₀ ht ?_
    have h0 := Real.rpow_nonneg (le_min (le_max_right r 0) (Nat.cast_nonneg N)) α
    have hre : t ≤ |(-(t : ℂ) - (((min (max r 0) (N : ℝ)) ^ α : ℝ) : ℂ)).re| := by
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
      rw [abs_of_nonpos (by linarith)]; linarith
    exact hre.trans (Complex.abs_re_le_norm _)
  let S : ℕ → BoundedBorelFunction ℝ := fun N ↦
    BoundedBorelFunction.ofFunction
      (fun r : ℝ ↦ (-(t : ℂ) - (((min (max r 0) (N : ℝ)) ^ α : ℝ) : ℂ))⁻¹)
      ((measurable_const.sub (Complex.continuous_ofReal.measurable.comp
        (((measurable_id.max measurable_const).min measurable_const).pow_const α))).inv)
      ⟨t⁻¹, inv_nonneg.mpr ht.le, hbd_val N⟩
  have hRes_N (N : ℕ) :
      (((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α).toLinearMap.toPMap ⊤).resolvent
          (-(t : ℂ)) = P.integral (S N) := by
    have hne_all (r : ℝ) : -(t : ℂ) - (((min (max r 0) (N : ℝ)) ^ α : ℝ) : ℂ) ≠ 0 := by
      have h0 := Real.rpow_nonneg (le_min (le_max_right r 0) (Nat.cast_nonneg N)) α
      intro h0'; have := congrArg Complex.re h0'; simp at this; linarith
    set gN : BoundedBorelFunction ℝ :=
      -(t : ℂ) • 1 - truncateRpowSymbol (N : ℝ) (Nat.cast_nonneg N) α hα
    have hsub_eq : -(t : ℂ) • (1 : H →L[ℂ] H) - (B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α =
        P.integral gN := by
      rw [truncate_rpow_eq_integral hB (Nat.cast_nonneg N) hα, pvm_integral_sub,
        pvm_integral_smul, map_one]
    have hprod : gN * S N = 1 := by
      ext r; simp only [gN, S, _root_.mul_apply, _root_.sub_apply, _root_.smul_apply,
        _root_.one_apply, BoundedBorelFunction.ofFunction_apply, truncateRpowSymbol_apply,
        smul_eq_mul, mul_one]
      exact mul_inv_cancel₀ (hne_all r)
    have hmul : (-(t : ℂ) • (1 : H →L[ℂ] H) - (B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α) *
        P.integral (S N) = 1 := by rw [hsub_eq, ← map_mul, hprod, map_one]
    have hmul' : P.integral (S N) *
        (-(t : ℂ) • (1 : H →L[ℂ] H) - (B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α) = 1 := by
      rw [hsub_eq, ← map_mul, mul_comm, hprod, map_one]
    exact resolvent_eq_of_isResolventAt ⟨fun _ ↦ trivial,
      fun y ↦ by simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T y) hmul,
      fun y ↦ by
        change P.integral (S N) (-(t : ℂ) • (y : H) -
          ((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α) (y : H)) = (y : H)
        simpa [mul_apply_eq_comp] using congrArg (fun T : H →L[ℂ] H ↦ T (y : H)) hmul'⟩
  have hRes_lim : (B.rpow hB hB_nn α).resolvent (-(t : ℂ)) =
      P.integral (BoundedBorelFunction.compStarAlgHom' f hf (nonnegResolventSymbol t ht)) := by
    rw [← (isNonnegative_rpow hB hB_nn α).spectralPVM_resolvent_neg_ofReal
        (isSelfAdjoint_rpow hB hB_nn α) ht,
      spectralPVM_rpow hB hB_nn α, ProjValMeasure.integral_map]
  simp_rw [hRes_N]; rw [hRes_lim]
  refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := t⁻¹) x
    (Eventually.of_forall fun N ↦ Eventually.of_forall fun r ↦ by
      simpa only [S, BoundedBorelFunction.ofFunction_apply] using hbd_val N r)
    (Eventually.of_forall fun r ↦ ?_)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max r 0)
  refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
  have hmin : min (max r 0) (N : ℝ) = max r 0 := min_eq_left (hN₀.trans (Nat.cast_le.mpr hN))
  simp [S, f, hmin, max_eq_left (Real.rpow_nonneg (le_max_right r 0) α)]

/-- **Strong resolvent convergence for bounded perturbations of truncated fractional powers.** -/
theorem tendsto_resolvent_add_rpow_truncate {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {A : H →L[ℂ] H} (hA_nn : 0 ≤ A) {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) (x : H) :
    Tendsto (fun N : ℕ ↦
        ((A + (B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α).toLinearMap.toPMap ⊤).resolvent
          (-(t : ℂ)) x)
      atTop (𝓝 (((B.rpow hB hB_nn α).addBounded A).resolvent (-(t : ℂ)) x)) := by
  have hA_sa := isSelfAdjoint_of_nonneg hA_nn
  let C : ℕ → H →ₗ.[ℂ] H := fun N ↦
    (A + (B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α).toLinearMap.toPMap ⊤
  let C₀ : H →ₗ.[ℂ] H := (B.rpow hB hB_nn α).addBounded A
  let D : ℕ → H →ₗ.[ℂ] H := fun N ↦
    ((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α).toLinearMap.toPMap ⊤
  let D₀ : H →ₗ.[ℂ] H := B.rpow hB hB_nn α
  have hD_sa (N : ℕ) : IsSelfAdjoint (D N) :=
    isSelfAdjoint_toPMap_top (isSelfAdjoint_of_nonneg CFC.rpow_nonneg)
  have hD_nn (N : ℕ) : (D N).IsNonnegative := isNonnegative_toPMap_top CFC.rpow_nonneg
  have hD₀_sa : IsSelfAdjoint D₀ := isSelfAdjoint_rpow hB hB_nn α
  have hD₀_nn : D₀.IsNonnegative := isNonnegative_rpow hB hB_nn α
  have hC_eq (N : ℕ) : C N = (D N).addBounded A :=
    LinearPMap.ext (addBounded_domain (D N) A).symm fun y _ hy2 ↦ by
      rw [addBounded_apply (D N) A ⟨y, hy2⟩]
      change (A + (B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α) y =
        ((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α) y + A y
      rw [_root_.add_apply, add_comm]
  have hC_sa (N : ℕ) : IsSelfAdjoint (C N) := hC_eq N ▸ isSelfAdjoint_addBounded (hD_sa N) hA_sa
  have hC_nn (N : ℕ) : (C N).IsNonnegative := hC_eq N ▸ isNonnegative_addBounded (hD_nn N) hA_nn
  have hC₀_sa : IsSelfAdjoint C₀ := isSelfAdjoint_addBounded hD₀_sa hA_sa
  have hC₀_nn : C₀.IsNonnegative := isNonnegative_addBounded hD₀_nn hA_nn
  set t₀ : ℝ := ‖A‖ + 1; have ht₀ : 0 < t₀ := by positivity
  set q : ℝ := ‖A‖ / t₀; have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := (div_lt_one ht₀).mpr (by linarith)
  have hconv_t₀ (y : H) :
      Tendsto (fun N : ℕ ↦ (C N).resolvent (-(t₀ : ℂ)) y) atTop
        (𝓝 (C₀.resolvent (-(t₀ : ℂ)) y)) := by
    let K : ℕ → H →L[ℂ] H := fun N ↦ A * (D N).resolvent (-(t₀ : ℂ))
    let K₀ : H →L[ℂ] H := A * D₀.resolvent (-(t₀ : ℂ))
    have hK_bd (N : ℕ) : ‖K N‖ ≤ q := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left ((hD_nn N).norm_resolvent_neg_ofReal_le (hD_sa N) ht₀)
        (norm_nonneg A)).trans_eq (div_eq_mul_inv _ _).symm
    have hK₀_bd : ‖K₀‖ ≤ q := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left (hD₀_nn.norm_resolvent_neg_ofReal_le hD₀_sa ht₀)
        (norm_nonneg A)).trans_eq (div_eq_mul_inv _ _).symm
    have hK_conv (w : H) : Tendsto (fun N : ℕ ↦ K N w) atTop (𝓝 (K₀ w)) :=
      (A.continuous.tendsto (D₀.resolvent (-(t₀ : ℂ)) w)).comp
        (tendsto_resolvent_truncate_rpow hB hB_nn hα ht₀ w)
    have hK_pow (k : ℕ) (v : H) :
        Tendsto (fun N : ℕ ↦ (K N ^ k) v) atTop (𝓝 ((K₀ ^ k) v)) := by
      induction k generalizing v with
      | zero => simpa only [pow_zero] using tendsto_const_nhds
      | succ k ih =>
        simp_rw [pow_succ']
        exact tendsto_mul_apply_of_strong (M := q) (Eventually.of_forall hK_bd) hK_conv ih v
    have hsum_apply (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (hT_nn : T.IsNonnegative) :
        (T.addBounded A).resolvent (-(t₀ : ℂ)) y =
          ∑' k : ℕ, (T.resolvent (-(t₀ : ℂ)) * (A * T.resolvent (-(t₀ : ℂ))) ^ k) y := by
      have hz := hT_nn.neg_ofReal_mem_continuousResolventSet hT ht₀
      have hnorm_AR : ‖A * T.resolvent (-(t₀ : ℂ))‖ < 1 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt <|
          (mul_le_mul_of_nonneg_left (hT_nn.norm_resolvent_neg_ofReal_le hT ht₀)
            (norm_nonneg A)).trans_lt (by rwa [← div_eq_mul_inv])
      have hNeum : (T.addBounded A).resolvent (-(t₀ : ℂ)) =
          T.resolvent (-(t₀ : ℂ)) * ∑' k : ℕ, (A * T.resolvent (-(t₀ : ℂ))) ^ k := by
        rw [addBounded_eq_vadd, resolvent_eq_of_isResolventAt
          (ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one A hz hnorm_AR),
          geom_series_eq_inverse _ hnorm_AR]
      have hs : HasSum (fun k : ℕ ↦ (T.resolvent (-(t₀ : ℂ)) * (A * T.resolvent (-(t₀ : ℂ))) ^ k) y)
          ((T.addBounded A).resolvent (-(t₀ : ℂ)) y) := by
        rw [hNeum]
        exact ((summable_geometric_of_norm_lt_one hnorm_AR).hasSum.map
          (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (T.resolvent (-(t₀ : ℂ))))
          (ContinuousLinearMap.continuous _)).map (ContinuousLinearMap.apply ℂ H y)
          (ContinuousLinearMap.continuous _)
      exact hs.tsum_eq.symm
    simp_rw [show ∀ N, (C N).resolvent (-(t₀ : ℂ)) y =
        ∑' k : ℕ, ((D N).resolvent (-(t₀ : ℂ)) * K N ^ k) y from
          fun N ↦ by rw [hC_eq N]; exact hsum_apply (D N) (hD_sa N) (hD_nn N)]
    rw [show C₀.resolvent (-(t₀ : ℂ)) y = ∑' k : ℕ, (D₀.resolvent (-(t₀ : ℂ)) * K₀ ^ k) y from
      hsum_apply D₀ hD₀_sa hD₀_nn]
    refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ ↦ t₀⁻¹ * q ^ k * ‖y‖)
      (((summable_geometric_of_lt_one hq_nn hq_lt).mul_left t₀⁻¹).mul_right ‖y‖)
      (fun k ↦ tendsto_mul_apply_of_strong (M := t₀⁻¹)
        (Eventually.of_forall fun N ↦ (hD_nn N).norm_resolvent_neg_ofReal_le (hD_sa N) ht₀)
        (fun w ↦ tendsto_resolvent_truncate_rpow hB hB_nn hα ht₀ w) (hK_pow k) y)
      (Eventually.of_forall fun N k ↦ ?_)
    have hKpow_le : ‖K N ^ k‖ ≤ q ^ k := by
      induction k with
      | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ih (hK_bd N) (norm_nonneg _) (pow_nonneg hq_nn k))
    calc ‖((D N).resolvent (-(t₀ : ℂ)) * K N ^ k) y‖
        ≤ (‖(D N).resolvent (-(t₀ : ℂ))‖ * ‖K N ^ k‖) * ‖y‖ :=
          (ContinuousLinearMap.le_opNorm _ y).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg y))
      _ ≤ (t₀⁻¹ * q ^ k) * ‖y‖ := by
          gcongr; exact (hD_nn N).norm_resolvent_neg_ofReal_le (hD_sa N) ht₀
  have hfactor (N : ℕ) :
      (C N).resolvent (-(t : ℂ)) - C₀.resolvent (-(t : ℂ)) =
        (1 + ((t : ℂ) - (t₀ : ℂ)) • (C N).resolvent (-(t : ℂ))) *
          ((C N).resolvent (-(t₀ : ℂ)) - C₀.resolvent (-(t₀ : ℂ))) *
          (1 + ((t : ℂ) - (t₀ : ℂ)) • C₀.resolvent (-(t : ℂ))) := by
    have hres_id (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (hT_nn : T.IsNonnegative) :
        T.resolvent (-(t : ℂ)) - T.resolvent (-(t₀ : ℂ)) =
          ((t : ℂ) - (t₀ : ℂ)) • (T.resolvent (-(t : ℂ)) * T.resolvent (-(t₀ : ℂ))) := by
      have h := resolvent_sub_resolvent (hT_nn.neg_ofReal_mem_continuousResolventSet hT ht)
        (hT_nn.neg_ofReal_mem_continuousResolventSet hT ht₀)
      rw [show -(t₀ : ℂ) - -(t : ℂ) = (t : ℂ) - (t₀ : ℂ) by ring] at h; exact h
    have hleft : (1 + ((t : ℂ) - (t₀ : ℂ)) • (C N).resolvent (-(t : ℂ))) *
        (C N).resolvent (-(t₀ : ℂ)) = (C N).resolvent (-(t : ℂ)) := by
      rw [add_mul, one_mul, smul_mul_assoc, ← hres_id (C N) (hC_sa N) (hC_nn N)]; abel
    have hcomm : C₀.resolvent (-(t₀ : ℂ)) * C₀.resolvent (-(t : ℂ)) =
        C₀.resolvent (-(t : ℂ)) * C₀.resolvent (-(t₀ : ℂ)) :=
      resolvent_comm (hC₀_nn.neg_ofReal_mem_continuousResolventSet hC₀_sa ht₀)
        (hC₀_nn.neg_ofReal_mem_continuousResolventSet hC₀_sa ht)
    have hright : C₀.resolvent (-(t₀ : ℂ)) *
        (1 + ((t : ℂ) - (t₀ : ℂ)) • C₀.resolvent (-(t : ℂ))) = C₀.resolvent (-(t : ℂ)) := by
      rw [mul_add, mul_one, mul_smul_comm, hcomm, ← hres_id C₀ hC₀_sa hC₀_nn]; abel
    calc (C N).resolvent (-(t : ℂ)) - C₀.resolvent (-(t : ℂ))
        = (C N).resolvent (-(t : ℂ)) * (1 + ((t : ℂ) - (t₀ : ℂ)) • C₀.resolvent (-(t : ℂ))) -
            (1 + ((t : ℂ) - (t₀ : ℂ)) • (C N).resolvent (-(t : ℂ))) * C₀.resolvent (-(t : ℂ)) := by
            simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]; abel
      _ = (1 + ((t : ℂ) - (t₀ : ℂ)) • (C N).resolvent (-(t : ℂ))) * (C N).resolvent (-(t₀ : ℂ)) *
            (1 + ((t : ℂ) - (t₀ : ℂ)) • C₀.resolvent (-(t : ℂ))) -
          (1 + ((t : ℂ) - (t₀ : ℂ)) • (C N).resolvent (-(t : ℂ))) *
            (C₀.resolvent (-(t₀ : ℂ)) *
              (1 + ((t : ℂ) - (t₀ : ℂ)) • C₀.resolvent (-(t : ℂ)))) := by rw [hleft, hright]
      _ = _ := by rw [← mul_assoc _ (C₀.resolvent (-(t₀ : ℂ))), ← sub_mul, ← mul_sub]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set w : H := (1 + ((t : ℂ) - (t₀ : ℂ)) • C₀.resolvent (-(t : ℂ))) x
  have hlim_rhs : Tendsto (fun N : ℕ ↦ (1 + ‖(t : ℂ) - (t₀ : ℂ)‖ * t⁻¹) *
      ‖(C N).resolvent (-(t₀ : ℂ)) w - C₀.resolvent (-(t₀ : ℂ)) w‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hconv_t₀ w)).const_mul
      (1 + ‖(t : ℂ) - (t₀ : ℂ)‖ * t⁻¹)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim_rhs
  have hstep : (C N).resolvent (-(t : ℂ)) x - C₀.resolvent (-(t : ℂ)) x =
      (1 + ((t : ℂ) - (t₀ : ℂ)) • (C N).resolvent (-(t : ℂ)))
        ((C N).resolvent (-(t₀ : ℂ)) w - C₀.resolvent (-(t₀ : ℂ)) w) := by
    simpa [w, _root_.sub_apply, mul_apply_eq_comp] using
      congrArg (fun T : H →L[ℂ] H ↦ T x) (hfactor N)
  rw [hstep]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc ‖(1 : H →L[ℂ] H) + ((t : ℂ) - (t₀ : ℂ)) • (C N).resolvent (-(t : ℂ))‖
      ≤ 1 + ‖(t : ℂ) - (t₀ : ℂ)‖ * ‖(C N).resolvent (-(t : ℂ))‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul]; exact add_le_add ContinuousLinearMap.norm_id_le le_rfl)
    _ ≤ 1 + ‖(t : ℂ) - (t₀ : ℂ)‖ * t⁻¹ := by
        gcongr; exact (hC_nn N).norm_resolvent_neg_ofReal_le (hC_sa N) ht

private lemma spectralPVM_toPMap_ae_mem_Icc {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    let hT_sa := isSelfAdjoint_toPMap_top (isSelfAdjoint_of_nonneg hT)
    ∀ᶠ r in ((T.toLinearMap.toPMap ⊤).spectralPVM hT_sa).ae, r ∈ Set.Icc (0 : ℝ) ‖T‖ := by
  intro hT_sa
  set A := T.toLinearMap.toPMap ⊤; set P := A.spectralPVM hT_sa; set M : ℝ := ‖T‖
  have hle_ae : ∀ᶠ r in P.ae, r ≤ M := by
    have h0 : P.proj (Set.Ioi M) measurableSet_Ioi = 0 := by
      let s : ℕ → Set ℝ := fun k ↦ Set.Icc (M + 1 / ((k : ℝ) + 1)) (M + (k : ℝ) + 1)
      have hs : ∀ k, MeasurableSet (s k) := fun _ ↦ measurableSet_Icc
      have hunion : (⋃ k : ℕ, s k) = Set.Ioi M := by
        ext r; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ioi, s]
        refine ⟨fun ⟨k, hk, _⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity],
          fun hr ↦ ?_⟩
        obtain ⟨k₁, hk₁⟩ := exists_nat_ge (r - M); obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((r - M)⁻¹)
        refine ⟨max k₁ k₂, ?_, ?_⟩
        · have h2 : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
          have hinv : 1 / (((max k₁ k₂ : ℕ) : ℝ) + 1) < r - M := by
            rw [one_div]; exact (inv_lt_comm₀ (sub_pos.mpr hr) (by positivity)).mp (by linarith)
          linarith
        · linarith [show (k₁ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) from Nat.cast_le.mpr (le_max_left _ _)]
      rw [P.proj_congr hunion.symm measurableSet_Ioi (MeasurableSet.iUnion hs)]
      refine P.proj_iUnion_eq_zero s hs fun k ↦ ?_; ext v
      set y : H := P.proj (s k) (hs k) v
      have hsq := norm_sq_apply_eq_integral hT_sa (⟨y, trivial⟩ : A.domain)
      have hdiag_y : P.diag y = (P.diag v).restrict (s k) := Measure.ext fun B hB ↦ by
        rw [← P.enorm_sq_proj_apply B hB,
          show P.proj B hB y = (P.proj B hB * P.proj (s k) (hs k)) v from rfl,
          P.proj_inter B (s k) hB (hs k), P.enorm_sq_proj_apply, Measure.restrict_apply hB]
      rw [hdiag_y] at hsq
      have hge : (M + 1 / ((k : ℝ) + 1)) ^ 2 * ‖y‖ ^ 2 ≤ ‖T y‖ ^ 2 := by
        have h1 : ∫ _ : ℝ, (M + 1 / ((k : ℝ) + 1)) ^ 2 ∂((P.diag v).restrict (s k)) ≤
            ∫ r : ℝ, r ^ 2 ∂((P.diag v).restrict (s k)) :=
          integral_mono_ae (integrable_const _)
            ((continuous_pow 2).integrableOn_Icc (μ := P.diag v))
            ((ae_restrict_mem (hs k)).mono fun r hr ↦ pow_le_pow_left₀ (by positivity) hr.1 2)
        rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
          ← P.norm_sq_proj_apply (s k) (hs k) v, mul_comm] at h1
        exact h1.trans_eq hsq.symm
      have hle : ‖T y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm y) 2
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hM0 : 0 ≤ M := norm_nonneg T
      have hstrict : M ^ 2 < (M + 1 / ((k : ℝ) + 1)) ^ 2 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y‖]))
    have hcompl := (P.proj_eq_zero_iff_compl_mem_ae (Set.Ioi M) measurableSet_Ioi).mp h0
    rwa [Set.compl_Ioi] at hcompl
  filter_upwards [(isNonnegative_toPMap_top hT).spectralPVM_ae_nonneg hT_sa, hle_ae] with r h1 h2
    using ⟨h1, h2⟩

private lemma integral_sqrt_div_add_one {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (hT_nn : T.IsNonnegative) (gSym : BoundedBorelFunction ℝ)
    (hgSym : ∀ r : ℝ, gSym r = (((max r 0) ^ (1 / 2 : ℝ) / (max r 0 + 1) : ℝ) : ℂ))
    (x : T.domain) :
    (T.spectralPVM hT).integral gSym (T x + (x : H)) =
      T.rpow hT hT_nn (1 / 2)
        ⟨(x : H), rpow_domain_le_of_le hT hT_nn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num)
          (by rw [rpow_one hT hT_nn]; exact x.property)⟩ := by
  have hz : -(1 : ℂ) ∈ T.continuousResolventSet := by
    simpa using hT_nn.neg_ofReal_mem_continuousResolventSet hT zero_lt_one
  have hTx : (x : H) = (-T.resolvent (-(1 : ℂ))) (T x + (x : H)) := by
    rw [_root_.neg_apply,
      show T x + (x : H) = -(-(1 : ℂ) • (x : H) - T x) by module,
      ContinuousLinearMap.map_neg, neg_neg, resolvent_smul_sub_apply hz x]
  set f : ℝ → ℝ := fun r ↦ (max r 0) ^ (1 / 2 : ℝ)
  have hf : Measurable f := measurable_max_zero_rpow (1 / 2)
  let cut : ℕ → BoundedBorelFunction ℝ := fun n ↦
    BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)
  have hcut (n : ℕ) (r : ℝ) : cut n r = if |f r| ≤ (n : ℝ) then (f r : ℂ) else 0 := by
    simp [cut, BoundedBorelFunction.truncate_apply, Set.indicator_apply]
  have hdom : (x : H) ∈ (T.rpow hT hT_nn (1 / 2)).domain :=
    rpow_domain_le_of_le hT hT_nn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num)
      (by rw [rpow_one hT hT_nn]; exact x.property)
  refine tendsto_nhds_unique ?_ (tendsto_rpow_apply hT hT_nn (1 / 2) ⟨(x : H), hdom⟩)
  have hmul (n : ℕ) : (T.spectralPVM hT).integral (cut n) (x : H) =
      (T.spectralPVM hT).integral (cut n * (-nonnegResolventSymbol 1 zero_lt_one))
        (T x + (x : H)) := by
    conv_lhs => rw [hTx]
    rw [← mul_apply_eq_comp, map_mul, pvm_integral_neg,
      hT_nn.spectralPVM_resolvent_neg_ofReal hT zero_lt_one, Complex.ofReal_one]
  change Tendsto (fun n : ℕ ↦ (T.spectralPVM hT).integral (cut n) (x : H)) atTop _
  simp_rw [hmul]
  exact (T.spectralPVM hT).tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
    (T x + (x : H))
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun r ↦ by
      simp only [_root_.mul_apply, hcut, _root_.neg_apply, nonnegResolventSymbol_apply, f]
      have h0 : 0 ≤ max r 0 := le_max_right r 0
      split_ifs
      · rw [norm_mul, norm_neg, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
        have hden : max r 0 + 1 ≤ ‖-(1 : ℂ) - ((max r 0 : ℝ) : ℂ)‖ := by
          have hre : max r 0 + 1 ≤ |(-(1 : ℂ) - ((max r 0 : ℝ) : ℂ)).re| := by
            simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.ofReal_re]
            rw [abs_of_nonpos (by linarith)]; linarith
          exact hre.trans (Complex.abs_re_le_norm _)
        calc (max r 0) ^ (1 / 2 : ℝ) * ‖-(1 : ℂ) - ((max r 0 : ℝ) : ℂ)‖⁻¹
            ≤ (max r 0) ^ (1 / 2 : ℝ) * (max r 0 + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) hden) (Real.rpow_nonneg h0 _)
          _ = (max r 0) ^ (1 / 2 : ℝ) / (max r 0 + 1) := (div_eq_mul_inv _ _).symm
          _ ≤ 1 := by
              rw [div_le_one (by linarith), ← Real.sqrt_eq_rpow]
              nlinarith [Real.sq_sqrt h0, sq_nonneg (Real.sqrt (max r 0) - 1)]
      · simp)
    (Eventually.of_forall fun r ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge |f r|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ ?_
      have hrm : |f r| ≤ (n : ℝ) := hN₀.trans (Nat.cast_le.mpr hn)
      have hne : ((max r 0 : ℝ) : ℂ) + 1 ≠ 0 := by
        intro h0'; have := congrArg Complex.re h0'; simp at this; linarith [le_max_right r 0]
      have hne' : -(1 : ℂ) - ((max r 0 : ℝ) : ℂ) ≠ 0 := by
        intro h0'; have := congrArg Complex.re h0'; simp at this; linarith [le_max_right r 0]
      simp only [_root_.mul_apply, hcut, hrm, ↓reduceIte, _root_.neg_apply,
        nonnegResolventSymbol_apply, hgSym r, f]
      push_cast; field_simp [hne, hne']; ring)

/-- **Strong convergence of square roots of bounded perturbations of truncated fractional
powers.** -/
theorem tendsto_sqrt_add_rpow_truncate {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {A : H →L[ℂ] H} (hA_nn : 0 ≤ A) {α : ℝ} (hα : 0 < α)
    (h : (B.rpow hB hB_nn α).domain) :
    let S := (B.rpow hB hB_nn α).addBounded A
    let hS := isSelfAdjoint_addBounded (isSelfAdjoint_rpow hB hB_nn α)
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_nn).isSelfAdjoint
    let hS_nn := isNonnegative_addBounded (isNonnegative_rpow hB hB_nn α) hA_nn
    Tendsto (fun N : ℕ ↦
        ((A + (B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α) ^ (1 / 2 : ℝ)) (h : H))
      atTop (𝓝 (S.rpow hS hS_nn (1 / 2)
        ⟨(h : H), rpow_domain_le_of_le hS hS_nn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num)
          (by rw [rpow_one hS hS_nn, addBounded_domain]; exact h.property)⟩)) := by
  intro S hS hS_nn
  let C_op : ℕ → H →L[ℂ] H := fun N ↦ A + (B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α
  let C : ℕ → H →ₗ.[ℂ] H := fun N ↦ (C_op N).toLinearMap.toPMap ⊤
  have hC_op_nn (N : ℕ) : 0 ≤ C_op N := add_nonneg hA_nn CFC.rpow_nonneg
  have hC_sa (N : ℕ) : IsSelfAdjoint (C N) :=
    isSelfAdjoint_toPMap_top (isSelfAdjoint_of_nonneg (hC_op_nn N))
  have hC_nn (N : ℕ) : (C N).IsNonnegative := isNonnegative_toPMap_top (hC_op_nn N)
  have hSh_mem : (h : H) ∈ S.domain := by rw [addBounded_domain]; exact h.property
  have hSh_eq : S ⟨(h : H), hSh_mem⟩ = B.rpow hB hB_nn α h + A (h : H) :=
    addBounded_apply (B.rpow hB hB_nn α) A ⟨(h : H), hSh_mem⟩
  have hCh_conv : Tendsto (fun N : ℕ ↦ C_op N (h : H) + (h : H)) atTop
      (𝓝 (S ⟨(h : H), hSh_mem⟩ + (h : H))) := by
    have h2 : Tendsto (fun N : ℕ ↦ A (h : H) +
        ((B.truncate hB (N : ℝ) (Nat.cast_nonneg N)) ^ α) (h : H) + (h : H))
        atTop (𝓝 (A (h : H) + B.rpow hB hB_nn α h + (h : H))) :=
      (tendsto_const_nhds.add (tendsto_truncate_rpow_apply hB hB_nn hα h)).add tendsto_const_nhds
    simpa only [C_op, _root_.add_apply, hSh_eq, add_comm (A (h : H))] using h2
  let g : ℝ → ℂ := fun r ↦ (((max r 0) ^ (1 / 2 : ℝ) / (max r 0 + 1) : ℝ) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp <|
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)).div
        ((continuous_id.max continuous_const).add continuous_const)
        fun r ↦ by linarith [le_max_right r 0]
  have hg_le1 (r : ℝ) : ‖g r‖ ≤ 1 := by
    have h0 : 0 ≤ max r 0 := le_max_right r 0
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h0 _) (by linarith)),
      div_le_one (by linarith), ← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt h0, sq_nonneg (Real.sqrt (max r 0) - 1)]
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl]
    refine (Complex.continuous_ofReal.tendsto 0).comp <|
      squeeze_zero' (g := fun r : ℝ ↦ (Real.sqrt r)⁻¹)
        (Eventually.of_forall fun r ↦
          div_nonneg (Real.rpow_nonneg (le_max_right r 0) _) (by linarith [le_max_right r 0]))
        ?_ (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [max_eq_left hr.le, ← Real.sqrt_eq_rpow, div_le_iff₀ (by linarith), inv_mul_eq_div,
      le_div_iff₀ (Real.sqrt_pos.mpr hr), Real.mul_self_sqrt hr.le]; linarith
  let gSym : BoundedBorelFunction ℝ :=
    BoundedBorelFunction.ofFunction g hg_cont.measurable ⟨1, zero_le_one, hg_le1⟩
  have hg_conv (y : H) :
      Tendsto (fun N : ℕ ↦ ((C N).spectralPVM (hC_sa N)).integral gSym y) atTop
        (𝓝 ((S.spectralPVM hS).integral gSym y)) :=
    tendsto_integral_of_tendsto_resolvent hC_sa hC_nn hS hS_nn
      (fun z ↦ by
        have htr := (tendsto_resolvent_add_rpow_truncate hB hB_nn hA_nn hα zero_lt_one z).neg
        simpa only [_root_.neg_apply, Complex.ofReal_one, C, C_op, S] using htr)
      hg_cont hg_lim gSym (fun _ _ ↦ BoundedBorelFunction.ofFunction_apply ..) y
  have hg_bd (N : ℕ) : ‖((C N).spectralPVM (hC_sa N)).integral gSym‖ ≤ 1 :=
    ((C N).spectralPVM (hC_sa N)).norm_integral_le zero_le_one fun r ↦ by
      rw [show gSym r = g r from BoundedBorelFunction.ofFunction_apply ..]; exact hg_le1 r
  have hS_eval := integral_sqrt_div_add_one hS hS_nn gSym
    (fun _ ↦ BoundedBorelFunction.ofFunction_apply ..) ⟨(h : H), hSh_mem⟩
  have hC_eval (N : ℕ) :
      ((C N).spectralPVM (hC_sa N)).integral gSym (C_op N (h : H) + (h : H)) =
        ((C_op N) ^ (1 / 2 : ℝ)) (h : H) := by
    let M : ℝ := ‖C_op N‖; have hM : 0 ≤ M := norm_nonneg _
    have hspec_ae : ∀ᶠ r in ((C N).spectralPVM (hC_sa N)).ae, r ∈ Set.Icc (0 : ℝ) M :=
      spectralPVM_toPMap_ae_mem_Icc (hC_op_nn N)
    have htrunc_eq : (C N).truncate (hC_sa N) M hM = C_op N := by
      have h1 := borelFunc_eq_integral_of_bdd (hC_sa N) (f := fun r ↦ min (max r 0) M)
        ((measurable_id.max measurable_const).min measurable_const) hM
        (fun r ↦ by rw [abs_of_nonneg (le_min (le_max_right r 0) hM)]; exact min_le_right _ _)
      have h2 : (C N).borelFunc (hC_sa N) (fun r ↦ min (max r 0) M)
            ((measurable_id.max measurable_const).min measurable_const) = C N :=
        (borelFunc_congr_ae (hC_sa N) _ measurable_id
          (hspec_ae.mono fun r hr ↦ by simp [max_eq_left hr.1, min_eq_left hr.2])).trans
            (borelFunc_id (hC_sa N))
      rw [h2] at h1; rw [truncate_def]; ext v
      have hv := (LinearPMap.ext_iff.mp h1).2 (x := v) (hf := trivial) (hg := trivial)
      refine (DFunLike.congr_fun (((C N).spectralPVM (hC_sa N)).integral.congr_arg ?_) v).trans
        hv.symm
      ext r; rw [truncateSymbol_apply, BoundedBorelFunction.ofFunction_apply]
    have hpow := truncate_rpow_eq_integral (hC_sa N) hM (by norm_num : (0 : ℝ) < 1 / 2)
    rw [htrunc_eq] at hpow
    have hC_rpow_eq : (C N).rpow (hC_sa N) (hC_nn N) (1 / 2) =
        ((C_op N) ^ (1 / 2 : ℝ)).toLinearMap.toPMap ⊤ := by
      rw [rpow_def, hpow]
      have hmeas_tr : Measurable (fun r : ℝ ↦ (min (max r 0) M) ^ (1 / 2 : ℝ)) :=
        (((measurable_id.max measurable_const).min measurable_const).pow_const (1 / 2))
      have hbnd_tr : ∀ r : ℝ, |(min (max r 0) M) ^ (1 / 2 : ℝ)| ≤ M ^ (1 / 2 : ℝ) := fun r ↦ by
        have h0 : 0 ≤ min (max r 0) M := le_min (le_max_right r 0) hM
        rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
        exact Real.rpow_le_rpow h0 (min_le_right _ _) (by norm_num)
      refine (borelFunc_congr_ae (hC_sa N) (measurable_max_zero_rpow (1 / 2)) hmeas_tr
        (hspec_ae.mono fun r hr ↦ by simp [max_eq_left hr.1, min_eq_left hr.2])).trans ?_
      refine (borelFunc_eq_integral_of_bdd (hC_sa N) hmeas_tr
        (Real.rpow_nonneg hM (1 / 2)) hbnd_tr).trans ?_
      congr 3; ext r; rw [BoundedBorelFunction.ofFunction_apply, truncateRpowSymbol_apply]
    have hstep := integral_sqrt_div_add_one (hC_sa N) (hC_nn N) gSym
      (fun _ ↦ BoundedBorelFunction.ofFunction_apply ..) (⟨(h : H), trivial⟩ : (C N).domain)
    have hval : (C N).rpow (hC_sa N) (hC_nn N) (1 / 2)
        ⟨(h : H), rpow_domain_le_of_le (hC_sa N) (hC_nn N) (p := 1) (q := 1 / 2)
          (by norm_num) (by norm_num) (by rw [rpow_one (hC_sa N) (hC_nn N)]; trivial)⟩ =
        ((C_op N) ^ (1 / 2 : ℝ)) (h : H) :=
      (LinearPMap.ext_iff.mp hC_rpow_eq).2 (hg := trivial)
    exact hstep.trans hval
  change Tendsto (fun N : ℕ ↦ ((C_op N) ^ (1 / 2 : ℝ)) (h : H)) atTop _
  simp_rw [← hC_eval]; rw [← hS_eval, tendsto_iff_norm_sub_tendsto_zero]
  set G : ℕ → H →L[ℂ] H := fun N ↦ ((C N).spectralPVM (hC_sa N)).integral gSym
  set G₀ : H →L[ℂ] H := (S.spectralPVM hS).integral gSym
  set v₀ : H := S ⟨(h : H), hSh_mem⟩ + (h : H)
  have h1 : Tendsto (fun N : ℕ ↦ ‖G N ((C_op N (h : H) + (h : H)) - v₀)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ (ContinuousLinearMap.le_opNorm (G N) _).trans
        (by simpa using mul_le_mul_of_nonneg_right (hg_bd N) (norm_nonneg _)))
      (tendsto_iff_norm_sub_tendsto_zero.mp hCh_conv)
  have hlim : Tendsto (fun N : ℕ ↦
      ‖G N ((C_op N (h : H) + (h : H)) - v₀)‖ + ‖G N v₀ - G₀ v₀‖) atTop (𝓝 0) := by
    simpa using h1.add (tendsto_iff_norm_sub_tendsto_zero.mp (hg_conv v₀))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim
  rw [show G N (C_op N (h : H) + (h : H)) - G₀ v₀ =
      G N ((C_op N (h : H) + (h : H)) - v₀) + (G N v₀ - G₀ v₀) by
      rw [ContinuousLinearMap.map_sub (G N)]; abel]
  exact norm_add_le _ _

end StrongResolvent

/-! ### Concrete unbounded witness on `ℓ²(ℕ, ℂ)` -/

section ConcreteWitness

/-- Domain of the diagonal shift operator `(x n) ↦ (n + 1) x n` on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def natShiftDiagDomain : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {x | Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : lp (fun _ : ℕ ↦ ℂ) 2) n) = 0
      by ext n; simp]; exact zero_memℓp
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x + y) n) =
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) + (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * y n) by
      ext n; simp [mul_add]]; exact hx.add hy
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, show (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • x) n) =
      c • (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) by ext n; simp [mul_left_comm]]
    exact hx.const_smul c

@[simp]
theorem mem_natShiftDiagDomain_iff (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    x ∈ natShiftDiagDomain ↔ Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * x n) 2 := (Iff.rfl)

/-- The **unbounded diagonal shift operator** `D_diag` on `ℓ²(ℕ, ℂ)`. -/
def natShiftDiag : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain := natShiftDiagDomain
  toFun :=
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n, x.property⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext n; exact mul_left_comm _ _ _ }

/-- Explicit domain of `LinearPMap.natShiftDiag`. -/
theorem natShiftDiag_domain : natShiftDiag.domain = natShiftDiagDomain := (rfl)

/-- Coordinatewise action of `LinearPMap.natShiftDiag`. -/
@[simp]
theorem natShiftDiag_apply (x : natShiftDiag.domain) (n : ℕ) :
    natShiftDiag x n = ((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n := (rfl)

/-- `LinearPMap.natShiftDiag` is self-adjoint. -/
theorem isSelfAdjoint_natShiftDiag : IsSelfAdjoint natShiftDiag := by
  have hsym : natShiftDiag.IsFormalAdjoint natShiftDiag := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; congr 1; ext n
    simp only [natShiftDiag_apply, RCLike.inner_apply, map_mul, map_natCast]; ring
  refine isSelfAdjoint_of_surjective_sub_smul hsym (μ := -1) fun y ↦ ?_
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hy2 := (memℓp_gen_iff h2pos).mp y.memℓp
  have hmem_x : Memℓp (fun n : ℕ ↦ (((n + 2 : ℕ) : ℂ))⁻¹ * y n) 2 :=
    (memℓp_gen_iff h2pos).mpr <| hy2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_inv]
      have hle1 : ‖((n + 2 : ℕ) : ℂ)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
        rw [Complex.norm_natCast]; exact_mod_cast (by omega : 1 ≤ n + 2))
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hle1) 2
  let x : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ (((n + 2 : ℕ) : ℂ))⁻¹ * y n, hmem_x⟩
  have hx_dom : x ∈ natShiftDiag.domain :=
    (memℓp_gen_iff h2pos).mpr <| hy2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      change ‖((n + 1 : ℕ) : ℂ) * ((((n + 2 : ℕ) : ℂ))⁻¹ * y n)‖ ^ 2 ≤ ‖y n‖ ^ 2
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast, ← mul_assoc]
      have hle : ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast (by omega : n + 1 ≤ n + 2)
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hle) 2
  refine ⟨⟨x, hx_dom⟩, ?_⟩; ext n
  have hne : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change ((n + 1 : ℕ) : ℂ) * ((((n + 2 : ℕ) : ℂ))⁻¹ * y n) -
      ((-1 : ℝ) : ℂ) * ((((n + 2 : ℕ) : ℂ))⁻¹ * y n) = y n
  rw [show ((n + 1 : ℕ) : ℂ) * ((((n + 2 : ℕ) : ℂ))⁻¹ * y n) -
        ((-1 : ℝ) : ℂ) * ((((n + 2 : ℕ) : ℂ))⁻¹ * y n) =
      (((n + 2 : ℕ) : ℂ)) * (((n + 2 : ℕ) : ℂ))⁻¹ * y n by push_cast; ring,
    mul_inv_cancel₀ hne, one_mul]

/-- `LinearPMap.natShiftDiag` is nonnegative (in fact bounded below by `1`). -/
theorem isNonnegative_natShiftDiag : natShiftDiag.IsNonnegative := by
  rw [isNonnegative_iff]; intro x
  rw [lp.inner_eq_tsum, RCLike.re_to_complex, ← Complex.reCLM_apply,
    ContinuousLinearMap.map_tsum Complex.reCLM (lp.summable_inner (x : lp (fun _ : ℕ ↦ ℂ) 2) _)]
  refine tsum_nonneg fun n ↦ ?_
  rw [Complex.reCLM_apply, natShiftDiag_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

/-- Unboundedness witness: the sequence `((n + 1)⁻¹)` belongs to `ℓ²(ℕ, ℂ)` but not to
`natShiftDiag.domain`. -/
theorem not_mem_natShiftDiag_domain_witness :
    ∃ x : lp (fun _ : ℕ ↦ ℂ) 2, x ∉ natShiftDiag.domain := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ))⁻¹) 2 := (memℓp_gen_iff h2pos).mpr <|
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun n ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_inv, Complex.norm_natCast, one_div,
        inv_pow]
  refine ⟨⟨fun n ↦ (((n + 1 : ℕ) : ℂ))⁻¹, hmem⟩, fun hdom ↦ ?_⟩
  rw [natShiftDiag_domain, mem_natShiftDiagDomain_iff, memℓp_gen_iff h2pos, lp.coe_mk,
    show (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) * (((n + 1 : ℕ) : ℂ))⁻¹‖ ^ (2 : ℝ≥0∞).toReal) =
      fun _ : ℕ ↦ (1 : ℝ) by
    ext n; rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), norm_one,
      Real.one_rpow]] at hdom
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdom.tendsto_atTop_zero)

/-- The support projection of `LinearPMap.natShiftDiag` is the identity `1`. -/
theorem supportProj_natShiftDiag :
    natShiftDiag.supportProj isSelfAdjoint_natShiftDiag = 1 := by
  have hker : natShiftDiag.ker = ⊥ := LinearPMap.ker_eq_bot'.mpr fun x hx ↦ by
    ext n; have hn := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v n) hx
    exact (mul_eq_zero.mp hn).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [supportProj_eq_starProjection_ker_orthogonal isSelfAdjoint_natShiftDiag
    isNonnegative_natShiftDiag]
  exact ContinuousLinearMap.ext fun x ↦ by
    simpa using Submodule.starProjection_eq_self_iff.mpr
      (show x ∈ natShiftDiag.kerᗮ by rw [hker, Submodule.bot_orthogonal_eq_top]; trivial)

/-- Every standard basis vector `lp.single 2 n 1` lies in `natShiftDiag.domain`. -/
theorem single_mem_natShiftDiag_domain (n : ℕ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 ∈ natShiftDiag.domain := by
  rw [natShiftDiag_domain, mem_natShiftDiagDomain_iff,
    memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
    simp [lp.single_apply, show k ≠ n by simpa using hk]

/-- Every standard basis vector `lp.single 2 n 1` is an eigenvector of `natShiftDiag` with
eigenvalue `n + 1`. -/
theorem natShiftDiag_single (n : ℕ) :
    natShiftDiag ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, single_mem_natShiftDiag_domain n⟩ =
      ((n + 1 : ℕ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
  ext k; by_cases hkn : k = n <;> simp [lp.single_apply, hkn]

private lemma diag_natShiftDiag_single (n : ℕ) :
    (natShiftDiag.spectralPVM isSelfAdjoint_natShiftDiag).diag
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) = Measure.dirac ((n + 1 : ℕ) : ℝ) := by
  let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
  set e : H₂ := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1
  have he_norm : ‖e‖ = 1 := by rw [lp.norm_single (by norm_num), norm_one]
  have hres (z : ℂ) (hz : z.im ≠ 0) :
      natShiftDiag.resolvent z e = (z - ((n + 1 : ℕ) : ℂ))⁻¹ • e :=
    resolvent_apply_of_apply_eq_smul
      (isSelfAdjoint_natShiftDiag.mem_continuousResolventSet_of_im_ne_zero hz)
      ⟨e, single_mem_natShiftDiag_domain n⟩ (natShiftDiag_single n)
  set c₀ : ℂ := (((n + 1 : ℕ) : ℂ) - I) / (((n + 1 : ℕ) : ℂ) + I)
  have hcay : natShiftDiag.cayley e = c₀ • e := by
    rw [cayley_apply, hres (-I) (by simp), smul_smul,
      show e + (2 * I * (-I - ((n + 1 : ℕ) : ℂ))⁻¹) • e =
        (1 + 2 * I * (-I - ((n + 1 : ℕ) : ℂ))⁻¹) • e by rw [add_smul, one_smul]]
    have hne : ((n + 1 : ℕ) : ℂ) + I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    have hne' : -I - ((n + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this
    congr 1; simp only [c₀]; field_simp [hne, hne']; ring
  have hUnorm := isSelfAdjoint_natShiftDiag.isStarNormal_cayley
  set U : H₂ →L[ℂ] H₂ := natShiftDiag.cayley
  have hc₀_spec : c₀ ∈ _root_.spectrum ℂ U := by
    intro hunit; obtain ⟨V, hV⟩ := hunit
    have h1 : (algebraMap ℂ (H₂ →L[ℂ] H₂) c₀ - U) e = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self,
        hcay, sub_self]
    have h2 : (↑V⁻¹ : H₂ →L[ℂ] H₂) ((↑V : H₂ →L[ℂ] H₂) e) = 0 := by
      rw [hV, h1, ContinuousLinearMap.map_zero]
    have h3 : e = 0 := by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] at h2; exact h2
    rw [h3, norm_zero] at he_norm; exact zero_ne_one he_norm
  have hU_diag : U.spectralPVM.diag e = Measure.dirac ⟨c₀, hc₀_spec⟩ := by
    rw [ContinuousLinearMap.spectralPVM_diag]
    refine ((U.eq_diagMeasure_iff e (Measure.dirac ⟨c₀, hc₀_spec⟩)).mpr fun f ↦ ?_).symm
    rw [integral_dirac]
    have hcfc_eval : cfcHom (a := U) hUnorm f e = f ⟨c₀, hc₀_spec⟩ • e := by
      let S : StarSubalgebra ℂ C(_root_.spectrum ℂ U, ℂ) :=
        { carrier := {g | cfcHom (a := U) hUnorm g e = g ⟨c₀, hc₀_spec⟩ • e}
          mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
            change cfcHom (a := U) hUnorm (g₁ * g₂) e = (g₁ * g₂) ⟨c₀, hc₀_spec⟩ • e
            rw [map_mul, mul_apply_eq_comp, h₂, ContinuousLinearMap.map_smul, h₁, smul_smul,
              mul_comm]; rfl
          one_mem' := by change cfcHom (a := U) hUnorm 1 e = 1 • e; simp
          add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
            change cfcHom (a := U) hUnorm (g₁ + g₂) e = (g₁ + g₂) ⟨c₀, hc₀_spec⟩ • e
            rw [_root_.map_add, _root_.add_apply, h₁, h₂, ← add_smul]; rfl
          zero_mem' := by change cfcHom (a := U) hUnorm 0 e = (0 : ℂ) • e; simp
          algebraMap_mem' := fun c ↦ by
            change cfcHom (a := U) hUnorm (algebraMap ℂ _ c) e = c • e
            rw [Algebra.algebraMap_eq_smul_one, _root_.map_smul, map_one,
              _root_.smul_apply, one_apply_eq_self]
          star_mem' := fun {g} hg ↦ by
            change cfcHom (a := U) hUnorm (star g) e = star (g ⟨c₀, hc₀_spec⟩) • e
            rw [map_star]; set A := cfcHom (a := U) hUnorm g; set c := g ⟨c₀, hc₀_spec⟩
            have hcomm : star A * A = A * star A := by
              rw [← map_star, ← map_mul, ← map_mul, mul_comm]
            have h1 : ‖star A e‖ ^ 2 = ‖A e‖ ^ 2 := by
              have hc : ⟪star A e, star A e⟫_ℂ = ⟪A e, A e⟫_ℂ := by
                rw [← ContinuousLinearMap.adjoint_inner_right,
                  ← ContinuousLinearMap.adjoint_inner_right]
                simp_rw [← ContinuousLinearMap.star_eq_adjoint, star_star, ← mul_apply_eq_comp]
                rw [hcomm]
              have hre := congrArg Complex.re hc
              rwa [← RCLike.re_to_complex, inner_self_eq_norm_sq, ← RCLike.re_to_complex,
                inner_self_eq_norm_sq] at hre
            have h4 : ⟪star A e, star c • e⟫_ℂ = ((‖c‖ ^ 2 * ‖e‖ ^ 2 : ℝ) : ℂ) := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
                ContinuousLinearMap.map_smul, inner_smul_right, hg, inner_smul_right,
                inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.star_def, ← mul_assoc,
                mul_comm (starRingEnd ℂ c), Complex.mul_conj']
              push_cast; rfl
            exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
              rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, h1, hg, norm_smul, norm_smul,
                norm_star, h4, Complex.ofReal_re]; ring))) }
      have hS_closed : _root_.IsClosed (S : Set C(_root_.spectrum ℂ U, ℂ)) :=
        isClosed_eq ((ContinuousLinearMap.apply ℂ H₂ e).continuous.comp (cfcHom_continuous hUnorm))
          (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) e).continuous).comp
            (continuous_eval_const (⟨c₀, hc₀_spec⟩ : _root_.spectrum ℂ U)))
      have hS_top : S.topologicalClosure = ⊤ := by
        refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S
          fun x y hxy ↦ ⟨_, ⟨(ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ U), ?_, rfl⟩,
            Subtype.coe_ne_coe.mpr hxy⟩
        change cfcHom (a := U) hUnorm ((ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ U)) e =
          c₀ • e
        rw [cfcHom_id]; exact hcay
      have hf_mem : f ∈ (S : Set C(_root_.spectrum ℂ U, ℂ)) :=
        hS_closed.closure_eq ▸ (show f ∈ _root_.closure (S : Set C(_root_.spectrum ℂ U, ℂ)) from
          show f ∈ S.topologicalClosure from hS_top ▸ trivial)
      exact hf_mem
    rw [hcfc_eval, inner_smul_right, inner_self_eq_norm_sq_to_K, he_norm]; simp
  rw [spectralPVM_def, ProjValMeasure.map_diag, hU_diag,
    show (fun u : _root_.spectrum ℂ U ↦ Complex.inverseCayleyCoord (u : ℂ)) =
        Complex.inverseCayleyCoord ∘ Subtype.val from rfl,
    Measure.map_dirac' (Complex.measurable_inverseCayleyCoord.comp measurable_subtypeVal)]
  congr 1; simp [c₀]

private lemma integral_natShiftDiag_single (n : ℕ) (s : BoundedBorelFunction ℝ) :
    (natShiftDiag.spectralPVM isSelfAdjoint_natShiftDiag).integral s
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) =
      s ((n + 1 : ℕ) : ℝ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
  set P := natShiftDiag.spectralPVM isSelfAdjoint_natShiftDiag
  set e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1
  set c : ℂ := s ((n + 1 : ℕ) : ℝ)
  suffices h0 : ‖P.integral s e - c • e‖ ^ 2 = 0 from
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hsub : P.integral s e - c • e = P.integral (s - c • 1) e := by
    rw [pvm_integral_sub, pvm_integral_smul, map_one, _root_.sub_apply, _root_.smul_apply,
      one_apply_eq_self]
  rw [hsub, P.norm_sq_integral_apply, diag_natShiftDiag_single n, integral_dirac]; simp [c]

/-- Evaluation of the spectral truncation of `natShiftDiag` on a standard basis vector. -/
theorem truncate_natShiftDiag_single (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    natShiftDiag.truncate isSelfAdjoint_natShiftDiag N hN
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1) =
      ((min ((n + 1 : ℕ) : ℝ) N : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
  rw [truncate_def, integral_natShiftDiag_single, truncateSymbol_apply,
    max_eq_left (Nat.cast_nonneg _)]

/-- Every standard basis vector `lp.single 2 n 1` lies in the domain of any fractional power
`natShiftDiag.rpow ... p`. -/
theorem single_mem_natShiftDiag_rpow_domain (n : ℕ) (p : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 ∈
      (natShiftDiag.rpow isSelfAdjoint_natShiftDiag isNonnegative_natShiftDiag p).domain := by
  rw [mem_rpow_domain_iff, diag_natShiftDiag_single n]; exact integrable_dirac (by simp)

/-- Evaluation of the fractional power `natShiftDiag.rpow ... p` on a standard basis vector. -/
theorem rpow_natShiftDiag_single (n : ℕ) (p : ℝ) :
    natShiftDiag.rpow isSelfAdjoint_natShiftDiag isNonnegative_natShiftDiag p
      ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, single_mem_natShiftDiag_rpow_domain n p⟩ =
      ((((n + 1 : ℕ) : ℝ) ^ p : ℝ) : ℂ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1 := by
  refine tendsto_nhds_unique (tendsto_rpow_apply isSelfAdjoint_natShiftDiag
      isNonnegative_natShiftDiag p
      ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, single_mem_natShiftDiag_rpow_domain n p⟩) ?_
  obtain ⟨M, hM⟩ := exists_nat_ge |((max ((n + 1 : ℕ) : ℝ) 0) ^ p)|
  refine tendsto_atTop_of_eventually_const (i₀ := M) fun k hk ↦ ?_
  dsimp only; rw [integral_natShiftDiag_single, BoundedBorelFunction.truncate_apply]
  have hle : ((n + 1 : ℕ) : ℝ) ∈ {y : ℝ | ‖(((max y 0) ^ p : ℝ) : ℂ)‖ ≤ (k : ℝ)} := by
    rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs]
    exact hM.trans (Nat.cast_le.mpr hk)
  rw [Set.indicator_of_mem hle, max_eq_left (Nat.cast_nonneg (n + 1))]

end ConcreteWitness

end LinearPMap

end
