/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import PaperLib.Analysis.UnboundedOperator.SpectralPowersComposition
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem

import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.Bounded
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Fractional Power Calculus, Spectral Gaps, and Lions' Interpolation

This module extends `PaperLib.Analysis.UnboundedOperator.SpectralPowers`,
`PaperLib.Analysis.UnboundedOperator.SpectralTheorem`, and
`PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.Bounded` with:

1. **Eigenbasis calculus for fractional powers:** domain, basis-action, matrix-element, Parseval,
   and series formulas for fractional powers `B.rpow hB hB_nn p`.
2. **Zero power and spectral-gap API:** `rpow 0 = id`, nonnegative domain monotonicity,
   `P_B((-∞, c)) = 0` and `0 ∈ ρ(B)` under `c > 0`, spectral-gap propagation to `B ^ p` (`0 ≤ p`),
   boundedness and `domain = ⊤` for `p ≤ 0`, full-range domain monotonicity (`q ≤ p : ℝ`), and
   the spectral Poincaré inequality `‖B^q x‖ ≤ c ^ (q - p) * ‖B^p x‖`.
3. **Composition and inner-product exponent splitting:** `B^p (B^q x) = B^(p + q) x` and
   `⟪B^p u, B^q v⟫ = ⟪B^r u, B^s v⟫` (`p + q = r + s`) for nonnegative exponents and for arbitrary
   real exponents under a positive spectral gap.
4. **Lions' interpolation theorem:** sharp log-convexity / Landau–Kolmogorov estimates with `L = 1`
   for `0 ≤ α < β < γ` and for all `α < β < γ : ℝ` under a positive spectral gap.
5. **Concrete nontrivial and sharpness witnesses:** diagonal operators on
   `EuclideanSpace ℂ (Fin 2)` realizing equality, strictness, negative-exponent lower-bound
   failure, and necessity of the spectral gap for `α < β = 0 < γ`.

## Main declarations

* `LinearPMap`: `eigenvalue_nonneg_of_isNonnegative`,
  `mem_rpow_domain_iff_summable_of_hilbertBasis`, `rpow_eigenbasis_mem_domain`,
  `rpow_eigenbasis_apply`, `inner_eigenbasis_rpow_apply`,
  `norm_sq_rpow_apply_eq_tsum_of_hilbertBasis`, `hasSum_rpow_apply_of_hilbertBasis`,
  `rpow_apply_eq_tsum_of_hilbertBasis`, `rpow_zero`,
  `mem_rpow_zero_domain_iff`, `rpow_domain_le_of_le_of_nonneg`,
  `spectralPVM_proj_Iio_eq_zero_of_spectralGap`, `ae_spectralPVM_ge_of_spectralGap`,
  `ae_diag_ge_of_spectralGap`,
  `norm_resolvent_zero_le_of_spectralGap`, `rpow_spectralGap`, `rpow_domain_eq_top_of_nonpos`,
  `mem_rpow_domain_of_nonpos_of_spectralGap`, `norm_rpow_apply_le_of_nonpos_of_spectralGap`,
  `rpow_domain_le_of_le_of_spectralGap`, `norm_rpow_le_mul_norm_rpow_of_spectralGap`,
  `diag_borelFunc_apply`, `diag_rpow_apply`, `rpow_rpow_mem_domain_iff_of_{nonneg,spectralGap}`,
  `rpow_rpow_mem_domain_of_{nonneg,spectralGap}`, `rpow_rpow_apply_of_{nonneg,spectralGap}`,
  `rpow_rpow_apply_of_nonneg_left_of_spectralGap`,
  `inner_rpow_rpow_eq_of_add_eq_of_{nonneg,spectralGap}`,
  `inner_rpow_rpow_eq_inner_rpow_add_of_{nonneg,spectralGap}`,
  `mem_rpow_half_domain_of_spectralGap`,
  `inner_rpow_eq_inner_rpow_half_of_{nonneg,spectralGap}`,
  `inner_rpow_left_eq_apply_right_of_{nonneg,spectralGap}`,
  `norm_rpow_interp_le_of_nonneg`, `norm_rpow_interp_zero_le_of_nonneg`,
  `norm_rpow_interp_le_of_spectralGap`,
  `exists_lions_interp_equality_and_strict_euclideanSpace`,
  `exists_lions_interp_sharpness_no_spectralGap_euclideanSpace`.

## References

* Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero,
  Santos Richard Wieller Sanguino Bejarano, *Analyticity for Double Wall Carbon Nanotubes
  Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping*, arXiv:2510.09865
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Private spectral-cutoff and measure helpers -/

section Helpers

private def restrictBorelSymbol (f : ℝ → ℝ) (hf : Measurable f) (S : Set ℝ)
    (hS : MeasurableSet S) {M : ℝ} (hM : ∀ r ∈ S, |f r| ≤ M) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r ↦ S.indicator (fun t ↦ (f t : ℂ)) r)
    ((Complex.continuous_ofReal.measurable.comp hf).indicator hS)
    ⟨max M 0, le_max_right M 0, fun r ↦ by
      by_cases hr : r ∈ S
      · rw [Set.indicator_of_mem hr, Complex.norm_real, Real.norm_eq_abs]
        exact (hM r hr).trans (le_max_left M 0)
      · rw [Set.indicator_of_notMem hr, norm_zero]; exact le_max_right M 0⟩

private lemma restrictBorelSymbol_apply (f : ℝ → ℝ) (hf : Measurable f) (S : Set ℝ)
    (hS : MeasurableSet S) {M : ℝ} (hM : ∀ r ∈ S, |f r| ≤ M) (r : ℝ) :
    restrictBorelSymbol f hf S hS hM r = S.indicator (fun t ↦ (f t : ℂ)) r :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma indicator_mul_truncate_eq {f : ℝ → ℝ} (hf : Measurable f) {S : Set ℝ}
    (hS : MeasurableSet S) {M : ℝ} (hM : ∀ r ∈ S, |f r| ≤ M) {n : ℕ}
    (hn : max M 0 ≤ (n : ℝ)) :
    BoundedBorelFunction.indicator S hS 1 *
        BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
          (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ) =
      restrictBorelSymbol f hf S hS hM := by
  ext r
  simp only [_root_.mul_apply, BoundedBorelFunction.indicator_apply,
    BoundedBorelFunction.truncate_apply, Set.indicator_apply, Set.mem_ofPred_eq,
    Complex.norm_real, Real.norm_eq_abs, restrictBorelSymbol_apply]
  by_cases hr : r ∈ S
  · have hle : |f r| ≤ (n : ℝ) := (hM r hr).trans ((le_max_left M 0).trans hn)
    simp [hr, hle]
  · simp [hr]

private lemma rpow_apply_eq_borelFunc {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (p : ℝ) (x : (B.rpow hB hB_nn p).domain) :
    B.rpow hB hB_nn p x =
      B.borelFunc hB (fun r : ℝ ↦ (max r 0) ^ p) (measurable_max_zero_rpow p)
        ⟨(x : H), (rpow_def B hB hB_nn p) ▸ x.property⟩ :=
  (LinearPMap.ext_iff.mp (rpow_def B hB hB_nn p)).2 (hf := x.property)
    (hg := (rpow_def B hB hB_nn p) ▸ x.property)

private lemma proj_rpow_apply_eq_integral {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (p : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {M : ℝ}
    (hM : ∀ r ∈ S, |(max r 0) ^ p| ≤ M) (x : (B.rpow hB hB_nn p).domain) :
    (B.spectralPVM hB).proj S hS (B.rpow hB hB_nn p x) =
      (B.spectralPVM hB).integral
        (restrictBorelSymbol (fun r ↦ (max r 0) ^ p) (measurable_max_zero_rpow p) S hS hM)
        (x : H) := by
  set P := B.spectralPVM hB
  rw [rpow_apply_eq_borelFunc]
  let cut : ℕ → BoundedBorelFunction ℝ := fun n ↦
    BoundedBorelFunction.truncate (fun r : ℝ ↦ (((max r 0) ^ p : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp (measurable_max_zero_rpow p)) (n : ℝ)
  have ht1 : Tendsto (fun n : ℕ ↦ P.proj S hS (P.integral (cut n) (x : H)))
      atTop (𝓝 (P.proj S hS (B.borelFunc hB (fun r ↦ (max r 0) ^ p)
        (measurable_max_zero_rpow p) ⟨(x : H), (rpow_def B hB hB_nn p) ▸ x.property⟩))) :=
    ((P.proj S hS).continuous.tendsto _).comp (tendsto_borelFunc_apply hB _ _)
  obtain ⟨N, hN⟩ := exists_nat_ge (max M 0)
  have ht2 : Tendsto (fun n : ℕ ↦ P.proj S hS (P.integral (cut n) (x : H)))
      atTop (𝓝 (P.integral (restrictBorelSymbol (fun r ↦ (max r 0) ^ p)
        (measurable_max_zero_rpow p) S hS hM) (x : H))) := by
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    rw [← P.integral_indicator hS, ← mul_apply_eq_comp, ← map_mul,
      indicator_mul_truncate_eq (measurable_max_zero_rpow p) hS hM
        (hN.trans (Nat.cast_le.mpr hn))]
  exact tendsto_nhds_unique ht1 ht2

private lemma rpow_proj_mem_domain {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (p : ℝ) {S : Set ℝ} (hS : MeasurableSet S) {M : ℝ}
    (hM : ∀ r ∈ S, |(max r 0) ^ p| ≤ M) (x : H) :
    (B.spectralPVM hB).proj S hS x ∈ (B.rpow hB hB_nn p).domain := by
  set P := B.spectralPVM hB; rw [mem_rpow_domain_iff]
  have hdiag : P.diag (P.proj S hS x) = (P.diag x).restrict S := by
    refine Measure.ext fun C hC ↦ ?_
    rw [← P.enorm_sq_proj_apply C hC, ← mul_apply_eq_comp, P.proj_inter C S hC hS,
      P.enorm_sq_proj_apply, Measure.restrict_apply hC]
  rw [hdiag]
  refine Integrable.of_bound ((measurable_max_zero_rpow p).pow_const 2).aestronglyMeasurable
    (max M 0 ^ 2) ((ae_restrict_mem hS).mono fun r hr ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hM r hr).trans (le_max_left M 0)) 2

private lemma ae_of_proj_compl_eq_zero {P : ProjValMeasure ℝ H} {S : Set ℝ}
    (hS : MeasurableSet S) (h0 : P.proj Sᶜ hS.compl = 0) : ∀ᶠ r in P.ae, r ∈ S := by
  have h := (P.proj_eq_zero_iff_compl_mem_ae Sᶜ hS.compl).mp h0
  rwa [compl_compl] at h

private lemma tendsto_proj_Icc_of_ae_ge (P : ProjValMeasure ℝ H) {c : ℝ}
    (hc : ∀ᶠ r in P.ae, c ≤ r) (u : H) :
    Tendsto (fun n : ℕ ↦ P.proj (Set.Icc c (c + n)) measurableSet_Icc u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n : ℕ ↦ ‖P.proj (Set.Icc c (c + n)) measurableSet_Icc u - u‖ ^ 2)
      atTop (𝓝 0) := by
    have hnorm (n : ℕ) :
        ‖P.proj (Set.Icc c (c + n)) measurableSet_Icc u - u‖ ^ 2 =
          ∫ r : ℝ, (Set.Icc c (c + n))ᶜ.indicator (fun _ ↦ (1 : ℝ)) r ∂(P.diag u) := by
      rw [← norm_neg, neg_sub, show u - P.proj (Set.Icc c (c + n)) measurableSet_Icc u =
          P.proj (Set.Icc c (c + n))ᶜ measurableSet_Icc.compl u by
          have h := DFunLike.congr_fun (P.proj_compl (Set.Icc c (c + n)) measurableSet_Icc) u
          rw [h]; simp,
        P.norm_sq_proj_apply, ← measureReal_def, ← integral_indicator_one measurableSet_Icc.compl]
      rfl
    simp_rw [hnorm]
    have hdom : Tendsto (fun n : ℕ ↦
        ∫ r : ℝ, (Set.Icc c (c + n))ᶜ.indicator (fun _ ↦ (1 : ℝ)) r ∂(P.diag u))
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂(P.diag u))) := by
      refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_const.indicator measurableSet_Icc.compl).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun r ↦ by
          by_cases hr : r ∈ (Set.Icc c (c + n))ᶜ <;> simp [hr])
        ((P.ae_diag_of_ae u hc).mono fun r hr ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge (r - c)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hr_mem : r ∈ Set.Icc c (c + n) :=
        ⟨hr, by linarith [hN, show (N : ℝ) ≤ n by exact_mod_cast hn]⟩
      simp [hr_mem]
    simpa using hdom
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma rpow_max_zero_mul_of_nonneg (r : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (max r 0) ^ p * (max r 0) ^ q = (max r 0) ^ (p + q) := by
  rcases eq_or_lt_of_le (le_max_right r 0) with h0 | hpos
  · rw [← h0]
    rcases eq_or_lt_of_le hp with rfl | hp_pos <;> rcases eq_or_lt_of_le hq with rfl | hq_pos
    · simp
    · simp [Real.zero_rpow hq_pos.ne']
    · simp [Real.zero_rpow hp_pos.ne']
    · simp [Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne',
        Real.zero_rpow (add_pos hp_pos hq_pos).ne']
  · exact (Real.rpow_add hpos p q).symm

private lemma rpow_max_zero_mul_of_pos {r : ℝ} (hr : 0 < r) (p q : ℝ) :
    (max r 0) ^ p * (max r 0) ^ q = (max r 0) ^ (p + q) := by
  rw [max_eq_left hr.le, ← Real.rpow_add hr]

private lemma rpow_max_zero_bdd_Icc {R : ℝ} {p : ℝ} (hp : 0 ≤ p) (r : ℝ)
    (hr : r ∈ Set.Icc (-R) R) : |(max r 0) ^ p| ≤ max (R ^ p) 1 := by
  rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right r 0) p)]
  have hmax : max r 0 ≤ max R 0 := max_le_max hr.2 le_rfl
  by_cases hR : 0 ≤ R
  · rw [max_eq_left hR] at hmax
    exact (Real.rpow_le_rpow (le_max_right r 0) hmax hp).trans (le_max_left _ _)
  · have hr0 : r ≤ 0 := hr.2.trans (not_le.mp hR).le
    rw [max_eq_right hr0]
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · simp
    · rw [Real.zero_rpow hp_pos.ne']; positivity

private lemma rpow_max_zero_bdd_Icc_pos {c R : ℝ} (hc : 0 < c) (p : ℝ) (r : ℝ)
    (hr : r ∈ Set.Icc c R) : |(max r 0) ^ p| ≤ max (c ^ p) (R ^ p) := by
  have hrpos : 0 < r := hc.trans_le hr.1
  rw [max_eq_left hrpos.le, abs_of_nonneg (Real.rpow_nonneg hrpos.le p)]
  by_cases hp : 0 ≤ p
  · exact (Real.rpow_le_rpow hrpos.le hr.2 hp).trans (le_max_right _ _)
  · push Not at hp
    exact (Real.rpow_le_rpow_of_nonpos hc hr.1 hp.le).trans (le_max_left _ _)

private lemma rpow_sq_le_of_spectralGap {c r p q : ℝ} (hc : 0 < c) (hr : c ≤ r) (hqp : q ≤ p) :
    ((max r 0) ^ q) ^ 2 ≤ (c ^ (q - p)) ^ 2 * ((max r 0) ^ p) ^ 2 := by
  have hrpos : 0 < r := hc.trans_le hr
  rw [max_eq_left hrpos.le, ← mul_pow]
  refine pow_le_pow_left₀ (Real.rpow_nonneg hrpos.le q) ?_ 2
  calc r ^ q = r ^ (q - p + p) := by congr 1; ring
    _ = r ^ (q - p) * r ^ p := Real.rpow_add hrpos _ _
    _ ≤ c ^ (q - p) * r ^ p :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hc hr (sub_nonpos.mpr hqp))
        (Real.rpow_nonneg hrpos.le p)

private lemma mem_rpow_domain_iff_lintegral_lt_top {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (s : ℝ) (y : H) :
    y ∈ (B.rpow hB hB_nn s).domain ↔
      ∫⁻ r : ℝ, ENNReal.ofReal (((max r 0) ^ s) ^ 2) ∂((B.spectralPVM hB).diag y) < ⊤ := by
  rw [mem_rpow_domain_iff]
  have hm : AEStronglyMeasurable (fun r : ℝ ↦ ((max r 0) ^ s) ^ 2)
      ((B.spectralPVM hB).diag y) :=
    ((measurable_max_zero_rpow s).pow_const 2).aestronglyMeasurable
  have hfn : (fun r : ℝ ↦ ‖((max r 0) ^ s) ^ 2‖ₑ) =
      fun r : ℝ ↦ ENNReal.ofReal (((max r 0) ^ s) ^ 2) :=
    funext fun r ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  exact ⟨fun hi ↦ by rw [← hfn]; exact hi.2,
    fun hlt ↦ ⟨hm, by rw [HasFiniteIntegral, hfn]; exact hlt⟩⟩

end Helpers

/-! ### 1. Eigenbasis calculus for `rpow` -/

section EigenbasisAndBridge

omit [CompleteSpace H] in
/-- Every eigenvalue of a nonnegative operator in an eigenbasis is nonnegative. -/
theorem eigenvalue_nonneg_of_isNonnegative {ι : Type*} {B : H →ₗ.[ℂ] H}
    (hB_nn : B.IsNonnegative) (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ B.domain, B ⟨e i, h⟩ = (Λ i : ℂ) • e i) (i : ι) :
    0 ≤ Λ i := by
  obtain ⟨hi, hBi⟩ := he i
  have hre := hB_nn.re_inner_nonneg ⟨e i, hi⟩
  rw [hBi, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i] at hre
  simpa using hre

/-- **Eigenbasis domain characterization for `rpow`:** `x ∈ dom(B^p)` if and only if
`∑' i, ((Λ i) ^ p) ^ 2 * ‖⟪e i, x⟫_ℂ‖ ^ 2 < ∞`. -/
theorem mem_rpow_domain_iff_summable_of_hilbertBasis {ι : Type*} {B : H →ₗ.[ℂ] H}
    (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative) (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ B.domain, B ⟨e i, h⟩ = (Λ i : ℂ) • e i) (p : ℝ) (x : H) :
    x ∈ (B.rpow hB hB_nn p).domain ↔
      Summable fun i : ι ↦ ((Λ i) ^ p) ^ 2 * ‖⟪e i, x⟫_ℂ‖ ^ 2 := by
  rw [mem_rpow_domain_iff_lintegral_lt_top hB hB_nn p]
  have hlint : ∫⁻ r : ℝ, ENNReal.ofReal (((max r 0) ^ p) ^ 2) ∂((B.spectralPVM hB).diag x) =
      ∑' i : ι, ENNReal.ofReal (((Λ i) ^ p) ^ 2 * ‖⟪e i, x⟫_ℂ‖ ^ 2) := by
    rw [spectralPVM_eq_realSpectralPVM hB, realSpectralPVM_eq_eigenbasisPVM hB e he,
      ProjValMeasure.eigenbasisPVM_diag, lintegral_sum_measure]
    refine tsum_congr fun i ↦ ?_
    rw [lintegral_smul_measure,
      lintegral_dirac' _ ((measurable_max_zero_rpow p).pow_const 2).ennreal_ofReal,
      smul_eq_mul, max_eq_left (eigenvalue_nonneg_of_isNonnegative hB_nn e he i), mul_comm,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [hlint]
  refine ⟨fun hlt ↦ (ENNReal.summable_toReal hlt.ne).congr fun _ ↦
      ENNReal.toReal_ofReal (by positivity), fun hsum ↦ ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

/-- Every eigenvector `e i` in an eigenbasis of `B` belongs to `dom(B^p)` for all `p : ℝ`. -/
theorem rpow_eigenbasis_mem_domain {ι : Type*} {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ B.domain, B ⟨e i, h⟩ = (Λ i : ℂ) • e i) (p : ℝ) (i : ι) :
    e i ∈ (B.rpow hB hB_nn p).domain := by
  classical
  rw [mem_rpow_domain_iff_summable_of_hilbertBasis hB hB_nn e he p (e i)]
  refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
  rw [e.orthonormal.2 (Finset.mem_singleton.not.mp hj)]; simp

/-- Action of `B.rpow hB hB_nn p` on an eigenvector `e i`: `B^p e_i = (Λ_i ^ p) • e_i`. -/
theorem rpow_eigenbasis_apply {ι : Type*} {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ B.domain, B ⟨e i, h⟩ = (Λ i : ℂ) • e i) (p : ℝ) (i : ι) :
    B.rpow hB hB_nn p ⟨e i, rpow_eigenbasis_mem_domain hB hB_nn e he p i⟩ =
      (((Λ i) ^ p : ℝ) : ℂ) • e i := by
  have hΛ : 0 ≤ Λ i := eigenvalue_nonneg_of_isNonnegative hB_nn e he i
  have ht := tendsto_rpow_apply hB hB_nn p ⟨e i, rpow_eigenbasis_mem_domain hB hB_nn e he p i⟩
  obtain ⟨N, hN⟩ := exists_nat_ge |(Λ i) ^ p|
  refine tendsto_nhds_unique ht (tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_)
  rw [spectralPVM_eq_realSpectralPVM hB, integral_realSpectralPVM_eigenbasis hB e he]
  simp [BoundedBorelFunction.truncate_apply, max_eq_left hΛ, hN.trans (Nat.cast_le.mpr hn)]

/-- Eigenbasis coordinate formula for `B^p`:
`⟪e i, B^p x⟫_ℂ = ((Λ i) ^ p : ℂ) * ⟪e i, x⟫_ℂ`. -/
theorem inner_eigenbasis_rpow_apply {ι : Type*} {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ B.domain, B ⟨e i, h⟩ = (Λ i : ℂ) • e i) (p : ℝ)
    (x : (B.rpow hB hB_nn p).domain) (i : ι) :
    ⟪e i, B.rpow hB hB_nn p x⟫_ℂ = (((Λ i) ^ p : ℝ) : ℂ) * ⟪e i, (x : H)⟫_ℂ := by
  have hsym := (isSelfAdjoint_rpow hB hB_nn p).isFormalAdjoint
    ⟨e i, rpow_eigenbasis_mem_domain hB hB_nn e he p i⟩ x
  rw [← hsym, rpow_eigenbasis_apply hB hB_nn e he p i, inner_smul_left, Complex.conj_ofReal]

/-- Parseval norm formula for `B^p x` in an eigenbasis:
`‖B^p x‖ ^ 2 = ∑' i, ((Λ i) ^ p) ^ 2 * ‖⟪e i, x⟫_ℂ‖ ^ 2`. -/
theorem norm_sq_rpow_apply_eq_tsum_of_hilbertBasis {ι : Type*} {B : H →ₗ.[ℂ] H}
    (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative) (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ B.domain, B ⟨e i, h⟩ = (Λ i : ℂ) • e i) (p : ℝ)
    (x : (B.rpow hB hB_nn p).domain) :
    ‖B.rpow hB hB_nn p x‖ ^ 2 = ∑' i : ι, ((Λ i) ^ p) ^ 2 * ‖⟪e i, (x : H)⟫_ℂ‖ ^ 2 := by
  rw [← (e.hasSum_norm_inner_sq (B.rpow hB hB_nn p x)).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  have hΛ : 0 ≤ Λ i := eigenvalue_nonneg_of_isNonnegative hB_nn e he i
  rw [inner_eigenbasis_rpow_apply hB hB_nn e he p x i, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hΛ p), mul_pow]

/-- Unconditional series expansion of `B^p x` in an eigenbasis. -/
theorem hasSum_rpow_apply_of_hilbertBasis {ι : Type*} {B : H →ₗ.[ℂ] H}
    (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative) (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ B.domain, B ⟨e i, h⟩ = (Λ i : ℂ) • e i) (p : ℝ)
    (x : (B.rpow hB hB_nn p).domain) :
    HasSum (fun i : ι ↦ ((((Λ i) ^ p : ℝ) : ℂ) * ⟪e i, (x : H)⟫_ℂ) • e i)
      (B.rpow hB hB_nn p x) :=
  (e.hasSum_repr (B.rpow hB hB_nn p x)).congr_fun fun i ↦ by
    rw [HilbertBasis.repr_apply_apply, inner_eigenbasis_rpow_apply hB hB_nn e he p x i]

/-- `tsum` expansion of `B^p x` in an eigenbasis. -/
theorem rpow_apply_eq_tsum_of_hilbertBasis {ι : Type*} {B : H →ₗ.[ℂ] H}
    (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative) (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ B.domain, B ⟨e i, h⟩ = (Λ i : ℂ) • e i) (p : ℝ)
    (x : (B.rpow hB hB_nn p).domain) :
    B.rpow hB hB_nn p x = ∑' i : ι, ((((Λ i) ^ p : ℝ) : ℂ) * ⟪e i, (x : H)⟫_ℂ) • e i :=
  (hasSum_rpow_apply_of_hilbertBasis hB hB_nn e he p x).tsum_eq.symm

end EigenbasisAndBridge

/-! ### 2. Zero fractional power and spectral-gap API -/

section ZeroAndSpectralGap

/-- The zeroth fractional power recovers the identity on all of `H`:
`B.rpow hB hB_nn 0 = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤`. -/
theorem rpow_zero {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative) :
    B.rpow hB hB_nn 0 = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ := by
  rw [rpow_def,
    borelFunc_congr_ae hB (measurable_max_zero_rpow 0) measurable_const
      (Eventually.of_forall fun r ↦ Real.rpow_zero _),
    borelFunc_eq_integral_of_bdd hB measurable_const zero_le_one (fun _ ↦ by norm_num)]
  have h1 : (B.spectralPVM hB).integral (BoundedBorelFunction.ofFunction (fun _ : ℝ ↦ ((1 : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp measurable_const)
      ⟨1, zero_le_one, fun _ ↦ by norm_num⟩) = 1 := by
    rw [show BoundedBorelFunction.ofFunction (fun _ : ℝ ↦ ((1 : ℝ) : ℂ)) _ _ =
        (1 : BoundedBorelFunction ℝ) from by ext r; simp, map_one]
  rw [h1]; exact LinearPMap.ext rfl fun _ _ _ ↦ rfl

/-- Membership in `(B.rpow hB hB_nn 0).domain` holds for every vector `x : H`. -/
theorem mem_rpow_zero_domain_iff {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (x : H) :
    x ∈ (B.rpow hB hB_nn 0).domain ↔ True := by
  rw [rpow_zero_domain hB hB_nn]; simp

/-- Extended domain monotonicity for nonnegative operators: if `0 ≤ q ≤ p`, then
`dom(B^p) ≤ dom(B^q)`. -/
theorem rpow_domain_le_of_le_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    (B.rpow hB hB_nn p).domain ≤ (B.rpow hB hB_nn q).domain := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [rpow_zero_domain hB hB_nn]; exact le_top
  · exact rpow_domain_le_of_le hB hB_nn hq_pos hqp

/-- Under a lower bound `c * ‖x‖^2 ≤ Re ⟪x, B x⟫`, the spectral projection of `(-∞, c)`
vanishes. -/
theorem spectralPVM_proj_Iio_eq_zero_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    {c : ℝ} (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re) :
    (B.spectralPVM hB).proj (Set.Iio c) measurableSet_Iio = 0 := by
  set P := B.spectralPVM hB
  let s : ℕ → Set ℝ := fun n ↦ Set.Icc (c - (n + 1 : ℝ)) (c - 1 / (n + 1 : ℝ))
  have hs : ∀ n, MeasurableSet (s n) := fun _ ↦ measurableSet_Icc
  have hunion : (⋃ n : ℕ, s n) = Set.Iio c := by
    ext r; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Iio, s]; constructor
    · rintro ⟨n, -, hr⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · intro hr
      obtain ⟨n₁, hn₁⟩ := exists_nat_ge (c - r); obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((c - r)⁻¹)
      set m : ℕ := max n₁ n₂
      refine ⟨m, by have : (n₁ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_left _ _); linarith, ?_⟩
      have h2 : (n₂ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_right _ _)
      have hinv : 1 / ((m : ℝ) + 1) < c - r := by
        rw [one_div]; exact (inv_lt_comm₀ (sub_pos.mpr hr) (by positivity)).mp (by linarith)
      linarith
  rw [P.proj_congr hunion.symm measurableSet_Iio (MeasurableSet.iUnion hs)]
  refine P.proj_iUnion_eq_zero s hs fun n ↦ ?_; ext x
  let N : ℝ := |c| + (n + 1 : ℝ)
  have hsub : s n ⊆ Set.Icc (-N) N := fun r hr ↦
    ⟨by linarith [hr.1, neg_abs_le c],
     by have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [hr.2, le_abs_self c, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]⟩
  have hdom : P.proj (s n) (hs n) x ∈ B.domain := by
    rw [show P.proj (s n) (hs n) x =
        P.proj (Set.Icc (-N) N) measurableSet_Icc (P.proj (s n) (hs n) x) by
        rw [← mul_apply_eq_comp, P.proj_mul_eq_right_of_subset hsub (hs n) measurableSet_Icc]]
    exact spectralProj_Icc_mem_domain hB N (P.proj (s n) (hs n) x)
  have hproj_diag : P.diag (P.proj (s n) (hs n) x) = (P.diag x).restrict (s n) := by
    refine Measure.ext fun C hC ↦ ?_
    rw [← P.enorm_sq_proj_apply C hC, ← mul_apply_eq_comp, P.proj_inter C (s n) hC (hs n),
      P.enorm_sq_proj_apply, Measure.restrict_apply hC]
  have hre : c * ‖P.proj (s n) (hs n) x‖ ^ 2 ≤ ∫ r : ℝ, r ∂((P.diag x).restrict (s n)) := by
    have h := hgap ⟨P.proj (s n) (hs n) x, hdom⟩
    rwa [inner_self_apply_eq_integral hB, integral_complex_ofReal, Complex.ofReal_re,
      hproj_diag] at h
  have hle : ∫ r : ℝ, r ∂((P.diag x).restrict (s n)) ≤
      ∫ _ : ℝ, (c - 1 / (n + 1 : ℝ)) ∂((P.diag x).restrict (s n)) :=
    integral_mono_ae (continuous_id.integrableOn_Icc (μ := P.diag x)) (integrable_const _)
      ((ae_restrict_mem (hs n)).mono fun _ hr ↦ hr.2)
  rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
    ← P.norm_sq_proj_apply (s n) (hs n) x] at hle
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖P.proj (s n) (hs n) x‖]))

/-- Under a spectral gap `c`, `c ≤ λ` holds `B.spectralPVM hB`-almost everywhere. -/
theorem ae_spectralPVM_ge_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    {c : ℝ} (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re) :
    ∀ᶠ r in (B.spectralPVM hB).ae, c ≤ r := by
  have h0 : (B.spectralPVM hB).proj (Set.Ici c)ᶜ measurableSet_Ici.compl = 0 := by
    rw [(B.spectralPVM hB).proj_congr Set.compl_Ici measurableSet_Ici.compl measurableSet_Iio]
    exact spectralPVM_proj_Iio_eq_zero_of_spectralGap hB hgap
  exact ae_of_proj_compl_eq_zero measurableSet_Ici h0

/-- Under a spectral gap `c`, `c ≤ λ` holds `(B.spectralPVM hB).diag x`-almost everywhere for
every `x : H`. -/
theorem ae_diag_ge_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    {c : ℝ} (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re) (x : H) :
    ∀ᵐ r ∂(B.spectralPVM hB).diag x, c ≤ r :=
  (B.spectralPVM hB).ae_diag_of_ae x (ae_spectralPVM_ge_of_spectralGap hB hgap)

omit [CompleteSpace H] in
private lemma mul_norm_le_norm_zero_smul_sub {B : H →ₗ.[ℂ] H} {c : ℝ}
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re) (x : B.domain) :
    c * ‖(x : H)‖ ≤ ‖(0 : ℂ) • (x : H) - B x‖ := by
  rw [zero_smul, zero_sub, norm_neg]
  by_cases hx0 : (x : H) = 0
  · rw [hx0, norm_zero, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
    have h1 : c * ‖(x : H)‖ ^ 2 ≤ ‖(x : H)‖ * ‖B x‖ :=
      (hgap x).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    exact le_of_mul_le_mul_left (by nlinarith) hpos

/-- Under a positive spectral gap `0 < c`, `‖B.resolvent 0‖ ≤ c⁻¹`. -/
theorem norm_resolvent_zero_le_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re) :
    ‖B.resolvent 0‖ ≤ c⁻¹ :=
  hB.norm_resolvent_le_of_norm_le hc (mul_norm_le_norm_zero_smul_sub hgap)

/-- **Spectral-gap propagation to nonnegative fractional powers:** if `B` has spectral gap `0 < c`
and `0 ≤ p`, then `B ^ p` has spectral gap `c ^ p > 0`, `0 ∈ (B ^ p).continuousResolventSet`, and
`‖(B ^ p).resolvent 0‖ ≤ (c ^ p)⁻¹`. -/
theorem rpow_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {p : ℝ} (hp : 0 ≤ p) :
    0 < c ^ p ∧
      (∀ x : (B.rpow hB hB_nn p).domain,
        c ^ p * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B.rpow hB hB_nn p x⟫_ℂ).re) ∧
      (0 : ℂ) ∈ (B.rpow hB hB_nn p).continuousResolventSet ∧
      ‖(B.rpow hB hB_nn p).resolvent 0‖ ≤ (c ^ p)⁻¹ := by
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hgap_p : ∀ x : (B.rpow hB hB_nn p).domain,
      c ^ p * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B.rpow hB hB_nn p x⟫_ℂ).re := by
    intro x
    rw [inner_rpow_self hB hB_nn p x, integral_complex_ofReal, Complex.ofReal_re]
    have hint : Integrable (fun r : ℝ ↦ (max r 0) ^ p) ((B.spectralPVM hB).diag (x : H)) := by
      refine ((integrable_const (1 : ℝ)).add
        ((mem_rpow_domain_iff hB hB_nn p (x : H)).mp x.property)).mono'
        (measurable_max_zero_rpow p).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right r 0) p), Pi.add_apply]
      nlinarith [sq_nonneg ((max r 0) ^ p - 1)]
    have hle := integral_mono_ae (integrable_const (c ^ p)) hint
      ((ae_diag_ge_of_spectralGap hB hgap (x : H)).mono fun r hr ↦ by
        dsimp only; rw [max_eq_left (hc.le.trans hr)]
        exact Real.rpow_le_rpow hc.le hr hp)
    simpa [integral_const, smul_eq_mul, (B.spectralPVM hB).diag_real_univ, mul_comm] using hle
  have hBp := isSelfAdjoint_rpow hB hB_nn p
  exact ⟨hcp, hgap_p, by
    simpa using hBp.ofReal_mem_continuousResolventSet_of_lt
      (fun x ↦ by rw [hBp.isFormalAdjoint x x]; exact hgap_p x) hcp,
    norm_resolvent_zero_le_of_spectralGap hBp hcp hgap_p⟩

/-- Under a positive spectral gap `0 < c`, every nonpositive power `B ^ p` (`p ≤ 0`) has full
domain `⊤`. -/
theorem rpow_domain_eq_top_of_nonpos {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {p : ℝ} (hp : p ≤ 0) :
    (B.rpow hB hB_nn p).domain = ⊤ := by
  ext x; simp only [mem_rpow_domain_iff, Submodule.mem_top, iff_true]
  refine (integrable_const ((c ^ p) ^ 2)).mono'
    ((measurable_max_zero_rpow p).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_diag_ge_of_spectralGap hB hgap x] with r hr
  rw [Real.norm_of_nonneg (sq_nonneg _), max_eq_left (hc.le.trans hr)]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (hc.le.trans hr) p)
    (Real.rpow_le_rpow_of_nonpos hc hr hp) 2

/-- Membership in `dom(B ^ p)` holds for every vector `x : H` when `p ≤ 0` and `B` has a
positive spectral gap. -/
theorem mem_rpow_domain_of_nonpos_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {p : ℝ} (hp : p ≤ 0) (x : H) :
    x ∈ (B.rpow hB hB_nn p).domain := by
  rw [rpow_domain_eq_top_of_nonpos hB hB_nn hc hgap hp]; trivial

/-- Under a positive spectral gap `0 < c`, every nonpositive power `B ^ p` (`p ≤ 0`) is bounded
with norm at most `c ^ p`. -/
theorem norm_rpow_apply_le_of_nonpos_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {p : ℝ} (hp : p ≤ 0) (x : (B.rpow hB hB_nn p).domain) :
    ‖B.rpow hB hB_nn p x‖ ≤ c ^ p * ‖(x : H)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_rpow_apply, mul_pow]
  have hle := integral_mono_ae ((mem_rpow_domain_iff hB hB_nn p (x : H)).mp x.property)
    (integrable_const ((c ^ p) ^ 2))
    ((ae_diag_ge_of_spectralGap hB hgap (x : H)).mono fun r hr ↦ by
      dsimp only; rw [max_eq_left (hc.le.trans hr)]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (hc.le.trans hr) p)
        (Real.rpow_le_rpow_of_nonpos hc hr hp) 2)
  simpa [integral_const, smul_eq_mul, (B.spectralPVM hB).diag_real_univ, mul_comm] using hle

/-- **Full-range domain monotonicity under spectral gap:** for arbitrary `q ≤ p : ℝ`,
`dom(B ^ p) ≤ dom(B ^ q)`. -/
theorem rpow_domain_le_of_le_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {p q : ℝ} (hqp : q ≤ p) :
    (B.rpow hB hB_nn p).domain ≤ (B.rpow hB hB_nn q).domain := by
  intro x hx; rw [mem_rpow_domain_iff] at hx ⊢
  refine (hx.const_mul ((c ^ (q - p)) ^ 2)).mono'
    ((measurable_max_zero_rpow q).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_diag_ge_of_spectralGap hB hgap x] with r hr
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact rpow_sq_le_of_spectralGap hc hr hqp

/-- **Spectral Poincaré / continuous scale-embedding inequality:** under spectral gap `0 < c`,
for all `q ≤ p : ℝ` and `x ∈ dom(B ^ p)`, `‖B ^ q x‖ ≤ c ^ (q - p) * ‖B ^ p x‖`. -/
theorem norm_rpow_le_mul_norm_rpow_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {p q : ℝ} (hqp : q ≤ p) (x : (B.rpow hB hB_nn p).domain) :
    ‖B.rpow hB hB_nn q ⟨(x : H), rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap hqp
        x.property⟩‖ ≤
      c ^ (q - p) * ‖B.rpow hB hB_nn p x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_rpow_apply, mul_pow, norm_sq_rpow_apply, ← integral_const_mul]
  exact integral_mono_ae
    ((mem_rpow_domain_iff hB hB_nn q (x : H)).mp
      (rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap hqp x.property))
    (((mem_rpow_domain_iff hB hB_nn p (x : H)).mp x.property).const_mul ((c ^ (q - p)) ^ 2))
    ((ae_diag_ge_of_spectralGap hB hgap (x : H)).mono fun r hr ↦
      rpow_sq_le_of_spectralGap hc hr hqp)

end ZeroAndSpectralGap

/-! ### 3. Diagonal measures, composition, and inner-product exponent splitting -/

section CompositionAndInner

/-- Diagonal spectral measure of `B.borelFunc hB f hf x`:
`P_B.diag (f(B) x) = (P_B.diag x).withDensity (fun λ ↦ ENNReal.ofReal ((f λ) ^ 2))`. -/
theorem diag_borelFunc_apply {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    {f : ℝ → ℝ} (hf : Measurable f) (x : (B.borelFunc hB f hf).domain) :
    (B.spectralPVM hB).diag (B.borelFunc hB f hf x) =
      ((B.spectralPVM hB).diag (x : H)).withDensity fun r ↦ ENNReal.ofReal ((f r) ^ 2) := by
  set P := B.spectralPVM hB
  refine Measure.ext fun S hS ↦ ?_
  let cut : ℕ → BoundedBorelFunction ℝ := fun n ↦
    BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)
  have ht1 : Tendsto (fun n : ℕ ↦ ‖P.proj S hS (P.integral (cut n) (x : H))‖ ^ 2)
      atTop (𝓝 (‖P.proj S hS (B.borelFunc hB f hf x)‖ ^ 2)) :=
    (((P.proj S hS).continuous.tendsto _).comp (tendsto_borelFunc_apply hB hf x)).norm.pow 2
  have ht2 : Tendsto (fun n : ℕ ↦
        ∫ r : ℝ, S.indicator (fun t ↦ ‖cut n t‖ ^ 2) r ∂(P.diag (x : H)))
      atTop (𝓝 (∫ r : ℝ, S.indicator (fun t ↦ (f t) ^ 2) r ∂(P.diag (x : H)))) := by
    refine tendsto_integral_of_dominated_convergence (fun r ↦ (f r) ^ 2)
      (fun n ↦ ((cut n).measurable.norm.pow_const 2).aestronglyMeasurable.indicator hS)
      ((mem_borelFunc_domain_iff hB hf (x : H)).mp x.property)
      (fun n ↦ Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ S
        · rw [Set.indicator_of_mem hr, Real.norm_of_nonneg (sq_nonneg _)]
          simp only [cut, BoundedBorelFunction.truncate_apply, Set.indicator_apply,
            Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs]
          split_ifs <;> simp [sq_nonneg]
        · rw [Set.indicator_of_notMem hr, norm_zero]; exact sq_nonneg _)
      (Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ S
        · obtain ⟨N, hN⟩ := exists_nat_ge |f r|
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          simp only [Set.indicator_of_mem hr, cut, BoundedBorelFunction.truncate_apply,
            Set.indicator_apply, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
            hN.trans (Nat.cast_le.mpr hn), ↓reduceIte, sq_abs]
        · simp [Set.indicator_of_notMem hr])
  have heq : (fun n : ℕ ↦ ‖P.proj S hS (P.integral (cut n) (x : H))‖ ^ 2) =
      fun n : ℕ ↦ ∫ r : ℝ, S.indicator (fun t ↦ ‖cut n t‖ ^ 2) r ∂(P.diag (x : H)) := by
    funext n
    rw [← P.integral_indicator hS, ← mul_apply_eq_comp, ← map_mul, P.norm_sq_integral_apply]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ S <;> simp [hr, BoundedBorelFunction.indicator_apply]
  rw [heq] at ht1
  have hnorm_eq : ‖P.proj S hS (B.borelFunc hB f hf x)‖ ^ 2 =
      ∫ r : ℝ, S.indicator (fun t ↦ (f t) ^ 2) r ∂(P.diag (x : H)) :=
    tendsto_nhds_unique ht1 ht2
  have hint_s : Integrable (S.indicator fun t ↦ (f t) ^ 2) (P.diag (x : H)) :=
    ((mem_borelFunc_domain_iff hB hf (x : H)).mp x.property).indicator hS
  have hlt :
      ∫⁻ r : ℝ, ENNReal.ofReal (S.indicator (fun t ↦ (f t) ^ 2) r) ∂(P.diag (x : H)) ≠ ⊤ := by
    have hfin : ∫⁻ r : ℝ, ‖S.indicator (fun t ↦ (f t) ^ 2) r‖ₑ ∂(P.diag (x : H)) < ⊤ := hint_s.2
    refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun r ↦ ?_) hfin)
    rw [← ofReal_norm, Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) r)]
  rw [← ofReal_measureReal (μ := P.diag (B.borelFunc hB f hf x)), measureReal_def,
    ← P.norm_sq_proj_apply S hS, hnorm_eq,
    ofReal_integral_eq_lintegral_ofReal hint_s
      (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _),
    withDensity_apply _ hS, ← lintegral_indicator hS]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ S <;> simp [hr]

/-- Diagonal spectral measure of `B.rpow hB hB_nn p x`. -/
theorem diag_rpow_apply {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
    (p : ℝ) (x : (B.rpow hB hB_nn p).domain) :
    (B.spectralPVM hB).diag (B.rpow hB hB_nn p x) =
      ((B.spectralPVM hB).diag (x : H)).withDensity fun r ↦
        ENNReal.ofReal (((max r 0) ^ p) ^ 2) := by
  rw [rpow_apply_eq_borelFunc]
  exact diag_borelFunc_apply hB (measurable_max_zero_rpow p) _

private lemma rpow_rpow_mem_domain_iff_of_ae {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p q : ℝ}
    (hmul : ∀ᶠ r in (B.spectralPVM hB).ae,
      (max r 0) ^ p * (max r 0) ^ q = (max r 0) ^ (p + q))
    (x : (B.rpow hB hB_nn q).domain) :
    B.rpow hB hB_nn q x ∈ (B.rpow hB hB_nn p).domain ↔
      (x : H) ∈ (B.rpow hB hB_nn (p + q)).domain := by
  set P := B.spectralPVM hB
  rw [mem_rpow_domain_iff_lintegral_lt_top hB hB_nn p,
    mem_rpow_domain_iff_lintegral_lt_top hB hB_nn (p + q), diag_rpow_apply hB hB_nn q x,
    lintegral_withDensity_eq_lintegral_mul _
      ((measurable_max_zero_rpow q).pow_const 2).ennreal_ofReal
      ((measurable_max_zero_rpow p).pow_const 2).ennreal_ofReal]
  have hae : (fun r : ℝ ↦ ((fun t ↦ ENNReal.ofReal (((max t 0) ^ q) ^ 2)) *
        fun t ↦ ENNReal.ofReal (((max t 0) ^ p) ^ 2)) r) =ᵐ[P.diag (x : H)]
      fun r : ℝ ↦ ENNReal.ofReal (((max r 0) ^ (p + q)) ^ 2) := by
    filter_upwards [P.ae_diag_of_ae (x : H) hmul] with r hr
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, mul_comm, hr]
  rw [lintegral_congr_ae hae]

private lemma inner_rpow_rpow_eq_of_ae {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p q r s : ℝ}
    (hmul : ∀ᶠ t in (B.spectralPVM hB).ae,
      (max t 0) ^ p * (max t 0) ^ q = (max t 0) ^ r * (max t 0) ^ s)
    {S : ℕ → Set ℝ} (hS : ∀ n, MeasurableSet (S n))
    (hbd_p : ∀ n, ∃ M, ∀ t ∈ S n, |(max t 0) ^ p| ≤ M)
    (hbd_q : ∀ n, ∃ M, ∀ t ∈ S n, |(max t 0) ^ q| ≤ M)
    (hbd_r : ∀ n, ∃ M, ∀ t ∈ S n, |(max t 0) ^ r| ≤ M)
    (hbd_s : ∀ n, ∃ M, ∀ t ∈ S n, |(max t 0) ^ s| ≤ M)
    (htend : ∀ u : H, Tendsto (fun n : ℕ ↦ (B.spectralPVM hB).proj (S n) (hS n) u) atTop (𝓝 u))
    (u : (B.rpow hB hB_nn p).domain) (hur : (u : H) ∈ (B.rpow hB hB_nn r).domain)
    (v : (B.rpow hB hB_nn q).domain) (hvs : (v : H) ∈ (B.rpow hB hB_nn s).domain) :
    ⟪B.rpow hB hB_nn p u, B.rpow hB hB_nn q v⟫_ℂ =
      ⟪B.rpow hB hB_nn r ⟨(u : H), hur⟩, B.rpow hB hB_nn s ⟨(v : H), hvs⟩⟫_ℂ := by
  set P := B.spectralPVM hB
  have hstep (n : ℕ) :
      ⟪P.proj (S n) (hS n) (B.rpow hB hB_nn p u), B.rpow hB hB_nn q v⟫_ℂ =
        ⟪P.proj (S n) (hS n) (B.rpow hB hB_nn r ⟨(u : H), hur⟩),
          B.rpow hB hB_nn s ⟨(v : H), hvs⟩⟫_ℂ := by
    obtain ⟨Mp, hMp⟩ := hbd_p n; obtain ⟨Mq, hMq⟩ := hbd_q n
    obtain ⟨Mr, hMr⟩ := hbd_r n; obtain ⟨Ms, hMs⟩ := hbd_s n
    let fp := restrictBorelSymbol _ (measurable_max_zero_rpow p) (S n) (hS n) hMp
    let fq := restrictBorelSymbol _ (measurable_max_zero_rpow q) (S n) (hS n) hMq
    let fr := restrictBorelSymbol _ (measurable_max_zero_rpow r) (S n) (hS n) hMr
    let fs := restrictBorelSymbol _ (measurable_max_zero_rpow s) (S n) (hS n) hMs
    have hstar (f : ℝ → ℝ) (hf : Measurable f) {M : ℝ} (hM : ∀ t ∈ S n, |f t| ≤ M) :
        star (restrictBorelSymbol f hf (S n) (hS n) hM) =
          restrictBorelSymbol f hf (S n) (hS n) hM := by
      ext t; simp only [BoundedBorelFunction.star_apply, restrictBorelSymbol_apply]
      by_cases ht : t ∈ S n <;> simp [ht]
    have hprod : ⇑(fp * fq) =ᶠ[P.ae] ⇑(fr * fs) := by
      filter_upwards [hmul] with t ht
      simp only [fp, fq, fr, fs, _root_.mul_apply, restrictBorelSymbol_apply]
      by_cases htS : t ∈ S n
      · simp only [Set.indicator_of_mem htS, ← Complex.ofReal_mul]
        exact congrArg Complex.ofReal ht
      · simp [Set.indicator_of_notMem htS]
    have hside (a b : ℝ) (ua : (B.rpow hB hB_nn a).domain) (vb : (B.rpow hB hB_nn b).domain)
        {Ma Mb : ℝ} (hMa : ∀ t ∈ S n, |(max t 0) ^ a| ≤ Ma)
        (hMb : ∀ t ∈ S n, |(max t 0) ^ b| ≤ Mb)
        (hua : (ua : H) = (u : H)) (hvb : (vb : H) = (v : H)) :
        ⟪P.proj (S n) (hS n) (B.rpow hB hB_nn a ua), B.rpow hB hB_nn b vb⟫_ℂ =
          ⟪(u : H), P.integral (restrictBorelSymbol (fun t ↦ (max t 0) ^ a)
            (measurable_max_zero_rpow a) (S n) (hS n) hMa *
            restrictBorelSymbol (fun t ↦ (max t 0) ^ b)
            (measurable_max_zero_rpow b) (S n) (hS n) hMb) (v : H)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        (P.isSelfAdjoint_proj (S n) (hS n)).star_eq, P.inner_proj_eq_inner_proj_proj (S n) (hS n),
        proj_rpow_apply_eq_integral hB hB_nn a (hS n) hMa ua,
        proj_rpow_apply_eq_integral hB hB_nn b (hS n) hMb vb,
        hua, hvb, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, hstar _ (measurable_max_zero_rpow a) hMa, ← mul_apply_eq_comp, ← map_mul]
    rw [hside p q u v hMp hMq rfl rfl, hside r s ⟨(u : H), hur⟩ ⟨(v : H), hvs⟩ hMr hMs rfl rfl,
      P.integral_congr_ae hprod]
  have htL : Tendsto (fun n : ℕ ↦
      ⟪P.proj (S n) (hS n) (B.rpow hB hB_nn r ⟨(u : H), hur⟩),
        B.rpow hB hB_nn s ⟨(v : H), hvs⟩⟫_ℂ)
      atTop (𝓝 ⟪B.rpow hB hB_nn p u, B.rpow hB hB_nn q v⟫_ℂ) :=
    ((htend (B.rpow hB hB_nn p u)).inner tendsto_const_nhds).congr fun n ↦ hstep n
  have htR : Tendsto (fun n : ℕ ↦
      ⟪P.proj (S n) (hS n) (B.rpow hB hB_nn r ⟨(u : H), hur⟩),
        B.rpow hB hB_nn s ⟨(v : H), hvs⟩⟫_ℂ)
      atTop (𝓝 ⟪B.rpow hB hB_nn r ⟨(u : H), hur⟩, B.rpow hB hB_nn s ⟨(v : H), hvs⟩⟫_ℂ) :=
    (htend (B.rpow hB hB_nn r ⟨(u : H), hur⟩)).inner tendsto_const_nhds
  exact tendsto_nhds_unique htL htR

private lemma rpow_rpow_apply_of_ae {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p q : ℝ}
    (hmul : ∀ᶠ r in (B.spectralPVM hB).ae,
      (max r 0) ^ p * (max r 0) ^ q = (max r 0) ^ (p + q))
    {S : ℕ → Set ℝ} (hS : ∀ n, MeasurableSet (S n))
    (hbd_p : ∀ n, ∃ M, ∀ r ∈ S n, |(max r 0) ^ p| ≤ M)
    (hbd_q : ∀ n, ∃ M, ∀ r ∈ S n, |(max r 0) ^ q| ≤ M)
    (hbd_pq : ∀ n, ∃ M, ∀ r ∈ S n, |(max r 0) ^ (p + q)| ≤ M)
    (htend : ∀ u : H, Tendsto (fun n : ℕ ↦ (B.spectralPVM hB).proj (S n) (hS n) u) atTop (𝓝 u))
    (x : (B.rpow hB hB_nn q).domain) (hx : (x : H) ∈ (B.rpow hB hB_nn (p + q)).domain) :
    B.rpow hB hB_nn p
        ⟨B.rpow hB hB_nn q x, (rpow_rpow_mem_domain_iff_of_ae hB hB_nn hmul x).mpr hx⟩ =
      B.rpow hB hB_nn (p + q) ⟨(x : H), hx⟩ := by
  set P := B.spectralPVM hB
  have hxpq := (rpow_rpow_mem_domain_iff_of_ae hB hB_nn hmul x).mpr hx
  have hmul' : ∀ᶠ t in P.ae,
      (max t 0) ^ p * (max t 0) ^ q = (max t 0) ^ (0 : ℝ) * (max t 0) ^ (p + q) :=
    hmul.mono fun t ht ↦ by simp [ht]
  have heq (n : ℕ) (z : H) :
      ⟪P.proj (S n) (hS n) z, B.rpow hB hB_nn p ⟨B.rpow hB hB_nn q x, hxpq⟩⟫_ℂ =
        ⟪P.proj (S n) (hS n) z, B.rpow hB hB_nn (p + q) ⟨(x : H), hx⟩⟫_ℂ := by
    obtain ⟨Mp, hMp⟩ := hbd_p n
    have hzp : P.proj (S n) (hS n) z ∈ (B.rpow hB hB_nn p).domain :=
      rpow_proj_mem_domain hB hB_nn p (hS n) hMp z
    have hz0 : P.proj (S n) (hS n) z ∈ (B.rpow hB hB_nn 0).domain :=
      (mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial
    have hsp := inner_rpow_rpow_eq_of_ae hB hB_nn hmul' hS hbd_p hbd_q
      (fun _ ↦ ⟨1, fun _ _ ↦ by simp⟩) hbd_pq htend
      ⟨P.proj (S n) (hS n) z, hzp⟩ hz0 x hx
    rw [(isSelfAdjoint_rpow hB hB_nn p).isFormalAdjoint ⟨P.proj (S n) (hS n) z, hzp⟩
      ⟨B.rpow hB hB_nn q x, hxpq⟩] at hsp
    simpa only [rpow_zero_apply] using hsp
  refine ext_inner_left ℂ fun z ↦ ?_
  have htL : Tendsto (fun n : ℕ ↦
      ⟪P.proj (S n) (hS n) z, B.rpow hB hB_nn (p + q) ⟨(x : H), hx⟩⟫_ℂ)
      atTop (𝓝 ⟪z, B.rpow hB hB_nn p ⟨B.rpow hB hB_nn q x, hxpq⟩⟫_ℂ) :=
    ((htend z).inner tendsto_const_nhds).congr fun n ↦ heq n z
  have htR : Tendsto (fun n : ℕ ↦
      ⟪P.proj (S n) (hS n) z, B.rpow hB hB_nn (p + q) ⟨(x : H), hx⟩⟫_ℂ)
      atTop (𝓝 ⟪z, B.rpow hB hB_nn (p + q) ⟨(x : H), hx⟩⟫_ℂ) :=
    (htend z).inner tendsto_const_nhds
  exact tendsto_nhds_unique htL htR

/-- Domain equivalence for iterated fractional powers with nonnegative exponents `0 ≤ p, 0 ≤ q`. -/
theorem rpow_rpow_mem_domain_iff_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (x : (B.rpow hB hB_nn q).domain) :
    B.rpow hB hB_nn q x ∈ (B.rpow hB hB_nn p).domain ↔
      (x : H) ∈ (B.rpow hB hB_nn (p + q)).domain :=
  rpow_rpow_mem_domain_iff_of_ae hB hB_nn
    (Eventually.of_forall fun r ↦ rpow_max_zero_mul_of_nonneg r hp hq) x

/-- If `0 ≤ p, 0 ≤ q` and `x ∈ dom(B^(p + q))`, then `B^q x ∈ dom(B^p)`. -/
theorem rpow_rpow_mem_domain_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (x : (B.rpow hB hB_nn (p + q)).domain) :
    B.rpow hB hB_nn q
        ⟨(x : H), rpow_domain_le_of_le_of_nonneg hB hB_nn hq
            (le_add_of_nonneg_left hp) x.property⟩ ∈
      (B.rpow hB hB_nn p).domain :=
  (rpow_rpow_mem_domain_iff_of_nonneg hB hB_nn hp hq _).mpr x.property

/-- **Semigroup composition law for nonnegative fractional powers:** if `0 ≤ p`, `0 ≤ q`, and
`x ∈ dom(B^(p + q))`, then `B^p (B^q x) = B^(p + q) x`. -/
theorem rpow_rpow_apply_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (x : (B.rpow hB hB_nn (p + q)).domain) :
    B.rpow hB hB_nn p
        ⟨B.rpow hB hB_nn q
          ⟨(x : H), rpow_domain_le_of_le_of_nonneg hB hB_nn hq
              (le_add_of_nonneg_left hp) x.property⟩,
          rpow_rpow_mem_domain_of_nonneg hB hB_nn hp hq x⟩ =
      B.rpow hB hB_nn (p + q) x :=
  rpow_rpow_apply_of_ae hB hB_nn
    (Eventually.of_forall fun r ↦ rpow_max_zero_mul_of_nonneg r hp hq)
    (S := fun n : ℕ ↦ Set.Icc (-(n : ℝ)) n) (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ ⟨_, fun r hr ↦ rpow_max_zero_bdd_Icc hp r hr⟩)
    (fun _ ↦ ⟨_, fun r hr ↦ rpow_max_zero_bdd_Icc hq r hr⟩)
    (fun _ ↦ ⟨_, fun r hr ↦ rpow_max_zero_bdd_Icc (add_nonneg hp hq) r hr⟩)
    (tendsto_spectralProj_Icc hB)
    ⟨(x : H), rpow_domain_le_of_le_of_nonneg hB hB_nn hq
        (le_add_of_nonneg_left hp) x.property⟩ x.property

/-- Domain equivalence for iterated fractional powers with arbitrary exponents `p, q : ℝ` under a
positive spectral gap `0 < c`. -/
theorem rpow_rpow_mem_domain_iff_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    (p q : ℝ) (x : (B.rpow hB hB_nn q).domain) :
    B.rpow hB hB_nn q x ∈ (B.rpow hB hB_nn p).domain ↔
      (x : H) ∈ (B.rpow hB hB_nn (p + q)).domain :=
  rpow_rpow_mem_domain_iff_of_ae hB hB_nn
    ((ae_spectralPVM_ge_of_spectralGap hB hgap).mono fun _ hr ↦
      rpow_max_zero_mul_of_pos (hc.trans_le hr) p q) x

/-- Under a positive spectral gap `0 < c`, if `x ∈ dom(B^q) ∩ dom(B^(p + q))`, then
`B^q x ∈ dom(B^p)`. -/
theorem rpow_rpow_mem_domain_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    (p q : ℝ) (x : (B.rpow hB hB_nn q).domain)
    (hx : (x : H) ∈ (B.rpow hB hB_nn (p + q)).domain) :
    B.rpow hB hB_nn q x ∈ (B.rpow hB hB_nn p).domain :=
  (rpow_rpow_mem_domain_iff_of_spectralGap hB hB_nn hc hgap p q x).mpr hx

/-- **Group composition law under spectral gap:** for arbitrary `p, q : ℝ`, if
`x ∈ dom(B^q) ∩ dom(B^(p + q))`, then `B^p (B^q x) = B^(p + q) x`. -/
theorem rpow_rpow_apply_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    (p q : ℝ) (x : (B.rpow hB hB_nn q).domain)
    (hx : (x : H) ∈ (B.rpow hB hB_nn (p + q)).domain) :
    B.rpow hB hB_nn p
        ⟨B.rpow hB hB_nn q x,
          rpow_rpow_mem_domain_of_spectralGap hB hB_nn hc hgap p q x hx⟩ =
      B.rpow hB hB_nn (p + q) ⟨(x : H), hx⟩ :=
  rpow_rpow_apply_of_ae hB hB_nn
    ((ae_spectralPVM_ge_of_spectralGap hB hgap).mono fun _ hr ↦
      rpow_max_zero_mul_of_pos (hc.trans_le hr) p q)
    (S := fun n : ℕ ↦ Set.Icc c (c + n)) (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ ⟨_, fun r hr ↦ rpow_max_zero_bdd_Icc_pos hc p r hr⟩)
    (fun _ ↦ ⟨_, fun r hr ↦ rpow_max_zero_bdd_Icc_pos hc q r hr⟩)
    (fun _ ↦ ⟨_, fun r hr ↦ rpow_max_zero_bdd_Icc_pos hc (p + q) r hr⟩)
    (tendsto_proj_Icc_of_ae_ge (B.spectralPVM hB) (ae_spectralPVM_ge_of_spectralGap hB hgap))
    x hx

/-- Group composition law under spectral gap when `0 ≤ p`, where `x ∈ dom(B^(p + q))`
automatically guarantees `x ∈ dom(B^q)`. -/
theorem rpow_rpow_apply_of_nonneg_left_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {p : ℝ} (hp : 0 ≤ p) (q : ℝ) (x : (B.rpow hB hB_nn (p + q)).domain) :
    ∃ hxq : (x : H) ∈ (B.rpow hB hB_nn q).domain,
      ∃ hxpq : B.rpow hB hB_nn q ⟨(x : H), hxq⟩ ∈ (B.rpow hB hB_nn p).domain,
        B.rpow hB hB_nn p ⟨B.rpow hB hB_nn q ⟨(x : H), hxq⟩, hxpq⟩ =
          B.rpow hB hB_nn (p + q) x := by
  have hxq : (x : H) ∈ (B.rpow hB hB_nn q).domain :=
    rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap (le_add_of_nonneg_left hp) x.property
  exact ⟨hxq, rpow_rpow_mem_domain_of_spectralGap hB hB_nn hc hgap p q ⟨(x : H), hxq⟩ x.property,
    rpow_rpow_apply_of_spectralGap hB hB_nn hc hgap p q ⟨(x : H), hxq⟩ x.property⟩

/-- **Four-exponent inner-product splitting for nonnegative fractional powers:** for
`0 ≤ p, q, r, s` with `p + q = r + s`, `⟪B^p u, B^q v⟫_ℂ = ⟪B^r u, B^s v⟫_ℂ`. -/
theorem inner_rpow_rpow_eq_of_add_eq_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hpqrs : p + q = r + s)
    (u : (B.rpow hB hB_nn p).domain) (hur : (u : H) ∈ (B.rpow hB hB_nn r).domain)
    (v : (B.rpow hB hB_nn q).domain) (hvs : (v : H) ∈ (B.rpow hB hB_nn s).domain) :
    ⟪B.rpow hB hB_nn p u, B.rpow hB hB_nn q v⟫_ℂ =
      ⟪B.rpow hB hB_nn r ⟨(u : H), hur⟩, B.rpow hB hB_nn s ⟨(v : H), hvs⟩⟫_ℂ :=
  inner_rpow_rpow_eq_of_ae hB hB_nn
    (Eventually.of_forall fun t ↦ by
      rw [rpow_max_zero_mul_of_nonneg t hp hq, rpow_max_zero_mul_of_nonneg t hr hs, hpqrs])
    (S := fun n : ℕ ↦ Set.Icc (-(n : ℝ)) n) (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ ⟨_, fun t ht ↦ rpow_max_zero_bdd_Icc hp t ht⟩)
    (fun _ ↦ ⟨_, fun t ht ↦ rpow_max_zero_bdd_Icc hq t ht⟩)
    (fun _ ↦ ⟨_, fun t ht ↦ rpow_max_zero_bdd_Icc hr t ht⟩)
    (fun _ ↦ ⟨_, fun t ht ↦ rpow_max_zero_bdd_Icc hs t ht⟩)
    (tendsto_spectralProj_Icc hB) u hur v hvs

/-- **Four-exponent inner-product splitting under spectral gap:** for arbitrary `p, q, r, s : ℝ`
with `p + q = r + s`, `⟪B^p u, B^q v⟫_ℂ = ⟪B^r u, B^s v⟫_ℂ`. -/
theorem inner_rpow_rpow_eq_of_add_eq_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {p q r s : ℝ} (hpqrs : p + q = r + s)
    (u : (B.rpow hB hB_nn p).domain) (hur : (u : H) ∈ (B.rpow hB hB_nn r).domain)
    (v : (B.rpow hB hB_nn q).domain) (hvs : (v : H) ∈ (B.rpow hB hB_nn s).domain) :
    ⟪B.rpow hB hB_nn p u, B.rpow hB hB_nn q v⟫_ℂ =
      ⟪B.rpow hB hB_nn r ⟨(u : H), hur⟩, B.rpow hB hB_nn s ⟨(v : H), hvs⟩⟫_ℂ :=
  inner_rpow_rpow_eq_of_ae hB hB_nn
    ((ae_spectralPVM_ge_of_spectralGap hB hgap).mono fun _ ht ↦ by
      rw [rpow_max_zero_mul_of_pos (hc.trans_le ht) p q,
        rpow_max_zero_mul_of_pos (hc.trans_le ht) r s, hpqrs])
    (S := fun n : ℕ ↦ Set.Icc c (c + n)) (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ ⟨_, fun t ht ↦ rpow_max_zero_bdd_Icc_pos hc p t ht⟩)
    (fun _ ↦ ⟨_, fun t ht ↦ rpow_max_zero_bdd_Icc_pos hc q t ht⟩)
    (fun _ ↦ ⟨_, fun t ht ↦ rpow_max_zero_bdd_Icc_pos hc r t ht⟩)
    (fun _ ↦ ⟨_, fun t ht ↦ rpow_max_zero_bdd_Icc_pos hc s t ht⟩)
    (tendsto_proj_Icc_of_ae_ge (B.spectralPVM hB) (ae_spectralPVM_ge_of_spectralGap hB hgap))
    u hur v hvs

/-- For `0 ≤ p, 0 ≤ q`, `u ∈ dom(B^p)`, and `v ∈ dom(B^(p + q))`,
`⟪B^p u, B^q v⟫_ℂ = ⟪u, B^(p + q) v⟫_ℂ`. -/
theorem inner_rpow_rpow_eq_inner_rpow_add_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (u : (B.rpow hB hB_nn p).domain) (v : (B.rpow hB hB_nn (p + q)).domain) :
    ⟪B.rpow hB hB_nn p u,
        B.rpow hB hB_nn q
          ⟨(v : H), rpow_domain_le_of_le_of_nonneg hB hB_nn hq
              (le_add_of_nonneg_left hp) v.property⟩⟫_ℂ =
      ⟪(u : H), B.rpow hB hB_nn (p + q) v⟫_ℂ := by
  have h1 := inner_rpow_rpow_eq_of_add_eq_of_nonneg hB hB_nn hp hq le_rfl
    (add_nonneg hp hq) (zero_add (p + q)).symm u ((mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial)
    ⟨(v : H), rpow_domain_le_of_le_of_nonneg hB hB_nn hq
        (le_add_of_nonneg_left hp) v.property⟩ v.property
  simpa only [rpow_zero_apply] using h1

/-- Under spectral gap `0 < c`, for any `p, q : ℝ`, `u ∈ dom(B^p)`, and
`v ∈ dom(B^q) ∩ dom(B^(p + q))`, `⟪B^p u, B^q v⟫_ℂ = ⟪u, B^(p + q) v⟫_ℂ`. -/
theorem inner_rpow_rpow_eq_inner_rpow_add_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    (p q : ℝ) (u : (B.rpow hB hB_nn p).domain) (v : (B.rpow hB hB_nn q).domain)
    (hv : (v : H) ∈ (B.rpow hB hB_nn (p + q)).domain) :
    ⟪B.rpow hB hB_nn p u, B.rpow hB hB_nn q v⟫_ℂ =
      ⟪(u : H), B.rpow hB hB_nn (p + q) ⟨(v : H), hv⟩⟫_ℂ := by
  have h1 := inner_rpow_rpow_eq_of_add_eq_of_spectralGap hB hB_nn hc hgap
    (zero_add (p + q)).symm u ((mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial) v hv
  simpa only [rpow_zero_apply] using h1

/-- Symmetric half-exponent inner-product splitting for `0 ≤ σ`:
`⟪B^σ u, v⟫_ℂ = ⟪B^(σ / 2) u, B^(σ / 2) v⟫_ℂ`. -/
theorem inner_rpow_eq_inner_rpow_half_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {σ : ℝ} (hσ : 0 ≤ σ)
    (u : (B.rpow hB hB_nn σ).domain) (v : (B.rpow hB hB_nn (σ / 2)).domain) :
    ⟪B.rpow hB hB_nn σ u, (v : H)⟫_ℂ =
      ⟪B.rpow hB hB_nn (σ / 2)
          ⟨(u : H), rpow_domain_le_of_le_of_nonneg hB hB_nn (div_nonneg hσ zero_le_two)
            (half_le_self hσ) u.property⟩,
        B.rpow hB hB_nn (σ / 2) v⟫_ℂ := by
  have hhalf : 0 ≤ σ / 2 := div_nonneg hσ zero_le_two
  have h1 := inner_rpow_rpow_eq_of_add_eq_of_nonneg hB hB_nn hσ le_rfl hhalf hhalf
    (by ring) u (rpow_domain_le_of_le_of_nonneg hB hB_nn hhalf (half_le_self hσ) u.property)
    ⟨(v : H), (mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial⟩ v.property
  simpa only [rpow_zero_apply] using h1

/-- Under a positive spectral gap `0 < c`, every vector in `dom(B^σ)` also lies in
`dom(B^(σ / 2))` for every real exponent `σ : ℝ`. -/
theorem mem_rpow_half_domain_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {σ : ℝ} {u : H} (hu : u ∈ (B.rpow hB hB_nn σ).domain) :
    u ∈ (B.rpow hB hB_nn (σ / 2)).domain := by
  by_cases hσ : 0 ≤ σ
  · exact rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap (half_le_self hσ) hu
  · exact mem_rpow_domain_of_nonpos_of_spectralGap hB hB_nn hc hgap
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hσ) zero_le_two) u

/-- Symmetric half-exponent inner-product splitting under spectral gap `0 < c` for any `σ : ℝ`:
`⟪B^σ u, v⟫_ℂ = ⟪B^(σ / 2) u, B^(σ / 2) v⟫_ℂ`. -/
theorem inner_rpow_eq_inner_rpow_half_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    (σ : ℝ) (u : (B.rpow hB hB_nn σ).domain) (v : (B.rpow hB hB_nn (σ / 2)).domain) :
    ⟪B.rpow hB hB_nn σ u, (v : H)⟫_ℂ =
      ⟪B.rpow hB hB_nn (σ / 2)
          ⟨(u : H), mem_rpow_half_domain_of_spectralGap hB hB_nn hc hgap u.property⟩,
        B.rpow hB hB_nn (σ / 2) v⟫_ℂ := by
  have h1 := inner_rpow_rpow_eq_of_add_eq_of_spectralGap hB hB_nn hc hgap
    (p := σ) (q := 0) (r := σ / 2) (s := σ / 2) (by ring)
    u (mem_rpow_half_domain_of_spectralGap hB hB_nn hc hgap u.property)
    ⟨(v : H), (mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial⟩ v.property
  simpa only [rpow_zero_apply] using h1

/-- Operator shift splitting in inner products for `1 ≤ α`:
`⟪B^α u, v⟫_ℂ = ⟪B^(α - 1) u, B v⟫_ℂ` for `u ∈ dom(B^α)` and `v ∈ dom(B)`. -/
theorem inner_rpow_left_eq_apply_right_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {α : ℝ} (hα : 1 ≤ α)
    (u : (B.rpow hB hB_nn α).domain) (v : B.domain) :
    ⟪B.rpow hB hB_nn α u, (v : H)⟫_ℂ =
      ⟪B.rpow hB hB_nn (α - 1)
          ⟨(u : H), rpow_domain_le_of_le_of_nonneg hB hB_nn (sub_nonneg.mpr hα)
            (sub_le_self α zero_le_one) u.property⟩,
        B v⟫_ℂ := by
  have hv1 : (v : H) ∈ (B.rpow hB hB_nn 1).domain := by rw [rpow_one hB hB_nn]; exact v.property
  have hB_eq : B.rpow hB hB_nn 1 ⟨(v : H), hv1⟩ = B v :=
    (LinearPMap.ext_iff.mp (rpow_one hB hB_nn)).2 (hf := hv1) (hg := v.property)
  have h1 := inner_rpow_rpow_eq_of_add_eq_of_nonneg hB hB_nn (by linarith) le_rfl
    (sub_nonneg.mpr hα) zero_le_one (by ring)
    u (rpow_domain_le_of_le_of_nonneg hB hB_nn (sub_nonneg.mpr hα)
        (sub_le_self α zero_le_one) u.property)
    ⟨(v : H), (mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial⟩ hv1
  simpa only [rpow_zero_apply, hB_eq] using h1

/-- Operator shift splitting in inner products under spectral gap `0 < c` for any `α : ℝ`:
`⟪B^α u, v⟫_ℂ = ⟪B^(α - 1) u, B v⟫_ℂ` for `u ∈ dom(B^α)` and `v ∈ dom(B)`. -/
theorem inner_rpow_left_eq_apply_right_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    (α : ℝ) (u : (B.rpow hB hB_nn α).domain) (v : B.domain) :
    ⟪B.rpow hB hB_nn α u, (v : H)⟫_ℂ =
      ⟪B.rpow hB hB_nn (α - 1)
          ⟨(u : H), rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap
            (sub_le_self α zero_le_one) u.property⟩,
        B v⟫_ℂ := by
  have hv1 : (v : H) ∈ (B.rpow hB hB_nn 1).domain := by rw [rpow_one hB hB_nn]; exact v.property
  have hB_eq : B.rpow hB hB_nn 1 ⟨(v : H), hv1⟩ = B v :=
    (LinearPMap.ext_iff.mp (rpow_one hB hB_nn)).2 (hf := hv1) (hg := v.property)
  have h1 := inner_rpow_rpow_eq_of_add_eq_of_spectralGap hB hB_nn hc hgap
    (p := α) (q := 0) (r := α - 1) (s := 1) (by ring)
    u (rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap (sub_le_self α zero_le_one) u.property)
    ⟨(v : H), (mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial⟩ hv1
  simpa only [rpow_zero_apply, hB_eq] using h1

end CompositionAndInner

/-! ### 4. Lions' Interpolation Theorem -/

section LionsInterpolation

private lemma integral_rpow_interp_le {μ : Measure ℝ}
    {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hae : ∀ᵐ r ∂μ, ((max r 0) ^ β) ^ 2 =
      (((max r 0) ^ α) ^ 2) ^ ((γ - β) / (γ - α)) *
      (((max r 0) ^ γ) ^ 2) ^ ((β - α) / (γ - α)))
    (hα_int : Integrable (fun r : ℝ ↦ ((max r 0) ^ α) ^ 2) μ)
    (hβ_int : Integrable (fun r : ℝ ↦ ((max r 0) ^ β) ^ 2) μ)
    (hγ_int : Integrable (fun r : ℝ ↦ ((max r 0) ^ γ) ^ 2) μ) :
    Real.sqrt (∫ r : ℝ, ((max r 0) ^ β) ^ 2 ∂μ) ≤
      (Real.sqrt (∫ r : ℝ, ((max r 0) ^ α) ^ 2 ∂μ)) ^ ((γ - β) / (γ - α)) *
      (Real.sqrt (∫ r : ℝ, ((max r 0) ^ γ) ^ 2 ∂μ)) ^ ((β - α) / (γ - α)) := by
  set θ : ℝ := (γ - β) / (γ - α)
  have h1θ : 1 - θ = (β - α) / (γ - α) := by
    dsimp [θ]; field_simp [show γ - α ≠ 0 by linarith]; ring
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hβγ) (sub_pos.mpr (hαβ.trans hβγ))
  have h1θ0 : 0 < 1 - θ := by
    rw [h1θ]; exact div_pos (sub_pos.mpr hαβ) (sub_pos.mpr (hαβ.trans hβγ))
  rw [← h1θ]; rw [← h1θ] at hae
  set A2 : ℝ := ∫ r : ℝ, ((max r 0) ^ α) ^ 2 ∂μ
  set B2 : ℝ := ∫ r : ℝ, ((max r 0) ^ β) ^ 2 ∂μ
  set C2 : ℝ := ∫ r : ℝ, ((max r 0) ^ γ) ^ 2 ∂μ
  have hA2_nn : 0 ≤ A2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hC2_nn : 0 ≤ C2 := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA2_nn with hA2z | hA2_pos
  · have hae0 : (fun r : ℝ ↦ ((max r 0) ^ α) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hα_int).mp hA2z.symm
    have hB2z : B2 = 0 := integral_eq_zero_of_ae <| by
      filter_upwards [hae, hae0] with r hr hr0
      rw [hr, hr0, Pi.zero_apply, Real.zero_rpow hθ0.ne', zero_mul]
    rw [hB2z, Real.sqrt_zero]; positivity
  rcases eq_or_lt_of_le hC2_nn with hC2z | hC2_pos
  · have hce0 : (fun r : ℝ ↦ ((max r 0) ^ γ) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hγ_int).mp hC2z.symm
    have hB2z : B2 = 0 := integral_eq_zero_of_ae <| by
      filter_upwards [hae, hce0] with r hr hr0
      rw [hr, hr0, Pi.zero_apply, Real.zero_rpow h1θ0.ne', mul_zero]
    rw [hB2z, Real.sqrt_zero]; positivity
  have hpt : ∀ᵐ r ∂μ,
      ((max r 0) ^ β) ^ 2 / (A2 ^ θ * C2 ^ (1 - θ)) ≤
        θ * (((max r 0) ^ α) ^ 2 / A2) + (1 - θ) * (((max r 0) ^ γ) ^ 2 / C2) := by
    filter_upwards [hae] with r hr
    have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := ((max r 0) ^ α) ^ 2 / A2)
      (p₂ := ((max r 0) ^ γ) ^ 2 / C2) hθ0.le h1θ0.le
      (div_nonneg (sq_nonneg _) hA2_nn) (div_nonneg (sq_nonneg _) hC2_nn) (add_sub_cancel θ 1)
    rwa [Real.div_rpow (sq_nonneg _) hA2_nn, Real.div_rpow (sq_nonneg _) hC2_nn,
      div_mul_div_comm, ← hr] at hgm
  have hbound : B2 / (A2 ^ θ * C2 ^ (1 - θ)) ≤ 1 := by
    have hmono := integral_mono_ae (hβ_int.div_const _)
      (((hα_int.div_const A2).const_mul θ).add ((hγ_int.div_const C2).const_mul (1 - θ))) hpt
    have hsum :
        ∫ r : ℝ, (θ * (((max r 0) ^ α) ^ 2 / A2) +
          (1 - θ) * (((max r 0) ^ γ) ^ 2 / C2)) ∂μ =
          θ * (A2 / A2) + (1 - θ) * (C2 / C2) := by
      rw [integral_add ((hα_int.div_const A2).const_mul θ)
          ((hγ_int.div_const C2).const_mul (1 - θ)),
        integral_const_mul, integral_const_mul, integral_div, integral_div]
    have h1 : θ * (A2 / A2) + (1 - θ) * (C2 / C2) = 1 := by
      rw [div_self hA2_pos.ne', div_self hC2_pos.ne']; ring
    simpa only [integral_div] using hmono.trans_eq (hsum.trans h1)
  have hB2_le : B2 ≤ A2 ^ θ * C2 ^ (1 - θ) :=
    (div_le_one (mul_pos (Real.rpow_pos_of_pos hA2_pos θ)
      (Real.rpow_pos_of_pos hC2_pos (1 - θ)))).mp hbound
  calc Real.sqrt B2 ≤ Real.sqrt (A2 ^ θ * C2 ^ (1 - θ)) := Real.sqrt_le_sqrt hB2_le
    _ = Real.sqrt (A2 ^ θ) * Real.sqrt (C2 ^ (1 - θ)) :=
      Real.sqrt_mul (Real.rpow_nonneg hA2_nn θ) _
    _ = (Real.sqrt A2) ^ θ * (Real.sqrt C2) ^ (1 - θ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hA2_nn, ← Real.rpow_mul hC2_nn, ← Real.rpow_mul hA2_nn,
        ← Real.rpow_mul hC2_nn, mul_comm θ, mul_comm (1 - θ)]

private lemma rpow_interp_identity_of_nonneg {α β γ : ℝ} (hα : 0 ≤ α) (hαβ : α < β)
    (hβγ : β < γ) (r : ℝ) :
    ((max r 0) ^ β) ^ 2 =
      (((max r 0) ^ α) ^ 2) ^ ((γ - β) / (γ - α)) *
      (((max r 0) ^ γ) ^ 2) ^ ((β - α) / (γ - α)) := by
  have h1θ0 : 0 < (β - α) / (γ - α) := div_pos (sub_pos.mpr hαβ) (sub_pos.mpr (hαβ.trans hβγ))
  rcases eq_or_lt_of_le (le_max_right r 0) with h0 | ht
  · rw [← h0, Real.zero_rpow (hα.trans_lt hαβ).ne',
      Real.zero_rpow (hα.trans_lt (hαβ.trans hβγ)).ne',
      zero_pow two_ne_zero, Real.zero_rpow h1θ0.ne', mul_zero]
  · have hlin : 2 * β = (2 * α) * ((γ - β) / (γ - α)) + (2 * γ) * ((β - α) / (γ - α)) := by
      field_simp [show γ - α ≠ 0 by linarith]; ring
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1; push_cast; linarith [hlin]

private lemma rpow_interp_identity_of_pos {α β γ r : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hr : 0 < r) :
    ((max r 0) ^ β) ^ 2 =
      (((max r 0) ^ α) ^ 2) ^ ((γ - β) / (γ - α)) *
      (((max r 0) ^ γ) ^ 2) ^ ((β - α) / (γ - α)) := by
  have hlin : 2 * β = (2 * α) * ((γ - β) / (γ - α)) + (2 * γ) * ((β - α) / (γ - α)) := by
    field_simp [show γ - α ≠ 0 by linarith]; ring
  rw [max_eq_left hr.le, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le,
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  congr 1; push_cast; linarith [hlin]

/-- **Lions' interpolation theorem for nonnegative operators:** for `0 ≤ α < β < γ` and
`x ∈ dom(B^γ)`,
`‖B^β x‖ ≤ ‖B^α x‖ ^ ((γ - β) / (γ - α)) * ‖B^γ x‖ ^ ((β - α) / (γ - α))`. -/
theorem norm_rpow_interp_le_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {α β γ : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβγ : β < γ)
    (x : (B.rpow hB hB_nn γ).domain) :
    ‖B.rpow hB hB_nn β ⟨(x : H),
        rpow_domain_le_of_le_of_nonneg hB hB_nn (hα.trans hαβ.le) hβγ.le x.property⟩‖ ≤
      ‖B.rpow hB hB_nn α ⟨(x : H),
        rpow_domain_le_of_le_of_nonneg hB hB_nn hα (hαβ.le.trans hβγ.le) x.property⟩‖ ^
        ((γ - β) / (γ - α)) *
      ‖B.rpow hB hB_nn γ x‖ ^ ((β - α) / (γ - α)) := by
  have hβ_mem := rpow_domain_le_of_le_of_nonneg hB hB_nn (hα.trans hαβ.le) hβγ.le x.property
  have hα_mem := rpow_domain_le_of_le_of_nonneg hB hB_nn hα (hαβ.le.trans hβγ.le) x.property
  have hint := integral_rpow_interp_le hαβ hβγ
    (Eventually.of_forall fun r ↦ rpow_interp_identity_of_nonneg hα hαβ hβγ r)
    ((mem_rpow_domain_iff hB hB_nn α (x : H)).mp hα_mem)
    ((mem_rpow_domain_iff hB hB_nn β (x : H)).mp hβ_mem)
    ((mem_rpow_domain_iff hB hB_nn γ (x : H)).mp x.property)
  rwa [← norm_sq_rpow_apply hB hB_nn α ⟨(x : H), hα_mem⟩,
    ← norm_sq_rpow_apply hB hB_nn β ⟨(x : H), hβ_mem⟩,
    ← norm_sq_rpow_apply hB hB_nn γ x,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hint

/-- **Lions' interpolation with base exponent `α = 0`:** for `0 < β < γ` and `x ∈ dom(B^γ)`,
`‖B^β x‖ ≤ ‖x‖ ^ ((γ - β) / γ) * ‖B^γ x‖ ^ (β / γ)`. -/
theorem norm_rpow_interp_zero_le_of_nonneg {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {β γ : ℝ} (hβ : 0 < β) (hβγ : β < γ)
    (x : (B.rpow hB hB_nn γ).domain) :
    ‖B.rpow hB hB_nn β ⟨(x : H), rpow_domain_le_of_le_of_nonneg hB hB_nn hβ.le hβγ.le x.property⟩‖ ≤
      ‖(x : H)‖ ^ ((γ - β) / γ) * ‖B.rpow hB hB_nn γ x‖ ^ (β / γ) := by
  simpa only [sub_zero, rpow_zero_apply] using
    norm_rpow_interp_le_of_nonneg hB hB_nn le_rfl hβ hβγ x

/-- **Lions' interpolation theorem under a positive spectral gap:** for arbitrary real exponents
`α < β < γ` (including negative exponents) and `x ∈ dom(B^γ)`,
`‖B^β x‖ ≤ ‖B^α x‖ ^ ((γ - β) / (γ - α)) * ‖B^γ x‖ ^ ((β - α) / (γ - α))`. -/
theorem norm_rpow_interp_le_of_spectralGap {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {c : ℝ} (hc : 0 < c)
    (hgap : ∀ x : B.domain, c * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), B x⟫_ℂ).re)
    {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ) (x : (B.rpow hB hB_nn γ).domain) :
    ‖B.rpow hB hB_nn β ⟨(x : H),
        rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap hβγ.le x.property⟩‖ ≤
      ‖B.rpow hB hB_nn α ⟨(x : H),
        rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap (hαβ.le.trans hβγ.le) x.property⟩‖ ^
        ((γ - β) / (γ - α)) *
      ‖B.rpow hB hB_nn γ x‖ ^ ((β - α) / (γ - α)) := by
  have hβ_mem := rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap hβγ.le x.property
  have hα_mem := rpow_domain_le_of_le_of_spectralGap hB hB_nn hc hgap
      (hαβ.le.trans hβγ.le) x.property
  have hint := integral_rpow_interp_le hαβ hβγ
    ((ae_diag_ge_of_spectralGap hB hgap (x : H)).mono fun r hr ↦
      rpow_interp_identity_of_pos hαβ hβγ (hc.trans_le hr))
    ((mem_rpow_domain_iff hB hB_nn α (x : H)).mp hα_mem)
    ((mem_rpow_domain_iff hB hB_nn β (x : H)).mp hβ_mem)
    ((mem_rpow_domain_iff hB hB_nn γ (x : H)).mp x.property)
  rwa [← norm_sq_rpow_apply hB hB_nn α ⟨(x : H), hα_mem⟩,
    ← norm_sq_rpow_apply hB hB_nn β ⟨(x : H), hβ_mem⟩,
    ← norm_sq_rpow_apply hB hB_nn γ x,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hint

end LionsInterpolation

/-! ### 5. Concrete nontrivial positive and sharpness witnesses -/

section Witnesses

private def diagFin2CLM (a b : ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![(a : ℂ) * v 0, (b : ℂ) * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma diagFin2CLM_apply_zero (a b : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    diagFin2CLM a b v 0 = (a : ℂ) * v 0 := rfl

private lemma diagFin2CLM_apply_one (a b : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
    diagFin2CLM a b v 1 = (b : ℂ) * v 1 := rfl

private def diagFin2Op (a b : ℝ) :
    EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (diagFin2CLM a b).toLinearMap.toPMap ⊤

private lemma isSelfAdjoint_diagFin2Op (a b : ℝ) : IsSelfAdjoint (diagFin2Op a b) :=
  isSelfAdjoint_toPMap_top <| by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, diagFin2CLM_apply_zero, diagFin2CLM_apply_one,
      RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring

private lemma hasLowerBound_diagFin2Op {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    ∀ x : (diagFin2Op a b).domain,
      c * ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
        (⟪(x : EuclideanSpace ℂ (Fin 2)), diagFin2Op a b x⟫_ℂ).re := by
  intro x
  have hnorm : ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 =
      ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 + ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hre : (⟪(x : EuclideanSpace ℂ (Fin 2)), diagFin2Op a b x⟫_ℂ).re =
      a * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 + b * ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 := by
    change
      (⟪(x : EuclideanSpace ℂ (Fin 2)), diagFin2CLM a b (x : EuclideanSpace ℂ (Fin 2))⟫_ℂ).re = _
    simp only [PiLp.inner_apply, Fin.sum_univ_two, diagFin2CLM_apply_zero, diagFin2CLM_apply_one,
      RCLike.inner_apply, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnorm, hre]
  nlinarith [sq_nonneg ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖,
    sq_nonneg ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖]

private lemma isNonnegative_diagFin2Op {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagFin2Op a b).IsNonnegative := by
  rw [isNonnegative_iff]; intro x; simpa using hasLowerBound_diagFin2Op ha hb x

private lemma diagFin2Op_eigenbasis (a b : ℝ) :
    let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
    let Λ : Fin 2 → ℝ := ![a, b]
    ∀ i : Fin 2, ∃ h : e i ∈ (diagFin2Op a b).domain,
      diagFin2Op a b ⟨e i, h⟩ = (Λ i : ℂ) • e i := by
  intro e Λ i; refine ⟨trivial, ?_⟩
  change diagFin2CLM a b (e i) = (Λ i : ℂ) • e i; ext j
  simp only [e, OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Λ, diagFin2CLM_apply_zero, diagFin2CLM_apply_one]

private lemma diagFin2Op_rpow_norm_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : ℝ) (x : ((diagFin2Op a b).rpow (isSelfAdjoint_diagFin2Op a b)
      (isNonnegative_diagFin2Op ha hb) p).domain) :
    ‖(diagFin2Op a b).rpow (isSelfAdjoint_diagFin2Op a b)
        (isNonnegative_diagFin2Op ha hb) p x‖ ^ 2 =
      (a ^ p) ^ 2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 +
        (b ^ p) ^ 2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  rw [norm_sq_rpow_apply_eq_tsum_of_hilbertBasis (isSelfAdjoint_diagFin2Op a b)
    (isNonnegative_diagFin2Op ha hb) e (diagFin2Op_eigenbasis a b) p x, tsum_fintype,
    Fin.sum_univ_two]
  have hinner (i : Fin 2) : ⟪e i, (x : EuclideanSpace ℂ (Fin 2))⟫_ℂ =
      (x : EuclideanSpace ℂ (Fin 2)) i := by
    simp only [e, OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply,
      PiLp.inner_apply, PiLp.single_apply]
    fin_cases i <;> simp
  simp [hinner]

/-- **Positive equality and strictness witness for Lions' interpolation:** on
`E := EuclideanSpace ℂ (Fin 2)`, the diagonal operator `B = diag(1, 4)` is self-adjoint,
nonnegative, and has spectral gap `c = 1 > 0`; for `α = -1 < β = 0 < γ = 1`:
1. The eigenvector `e₁` attains exact equality in Lions' inequality (`1 = (1/4)^(1/2) * 4^(1/2)`).
2. The superposition `e₀ + e₁` satisfies strict inequality (`√2 < ((17/16) * 17)^(1/4)`).
3. `c ^ (-1) = 1` fails to be a lower bound of `B ^ (-1)` (`Re ⟪e₁, B^(-1) e₁⟫ = 1/4 < 1`). -/
theorem exists_lions_interp_equality_and_strict_euclideanSpace :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ (B : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
        (hB : IsSelfAdjoint B) (hB_nn : B.IsNonnegative)
        (hgap : ∀ x : B.domain, 1 * ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
          (⟪(x : EuclideanSpace ℂ (Fin 2)), B x⟫_ℂ).re),
        (∃ x₁ : (B.rpow hB hB_nn 1).domain, (x₁ : EuclideanSpace ℂ (Fin 2)) ≠ 0 ∧
          ‖B.rpow hB hB_nn 0 ⟨(x₁ : EuclideanSpace ℂ (Fin 2)),
              (mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial⟩‖ =
            ‖B.rpow hB hB_nn (-1) ⟨(x₁ : EuclideanSpace ℂ (Fin 2)),
                rpow_domain_le_of_le_of_spectralGap hB hB_nn zero_lt_one hgap
                  (by norm_num) x₁.property⟩‖ ^ (((1 : ℝ) - 0) / (1 - (-1))) *
              ‖B.rpow hB hB_nn 1 x₁‖ ^ (((0 : ℝ) - (-1)) / (1 - (-1)))) ∧
        (∃ x₂ : (B.rpow hB hB_nn 1).domain, (x₂ : EuclideanSpace ℂ (Fin 2)) ≠ 0 ∧
          ‖B.rpow hB hB_nn 0 ⟨(x₂ : EuclideanSpace ℂ (Fin 2)),
              (mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial⟩‖ <
            ‖B.rpow hB hB_nn (-1) ⟨(x₂ : EuclideanSpace ℂ (Fin 2)),
                rpow_domain_le_of_le_of_spectralGap hB hB_nn zero_lt_one hgap
                  (by norm_num) x₂.property⟩‖ ^ (((1 : ℝ) - 0) / (1 - (-1))) *
              ‖B.rpow hB hB_nn 1 x₂‖ ^ (((0 : ℝ) - (-1)) / (1 - (-1)))) ∧
        (∃ y : (B.rpow hB hB_nn (-1)).domain,
          (⟪(y : EuclideanSpace ℂ (Fin 2)), B.rpow hB hB_nn (-1) y⟫_ℂ).re <
            (1 : ℝ) ^ (-1 : ℝ) * ‖(y : EuclideanSpace ℂ (Fin 2))‖ ^ 2) := by
  let B := diagFin2Op 1 4
  have hB : IsSelfAdjoint B := isSelfAdjoint_diagFin2Op 1 4
  have hB_nn : B.IsNonnegative := isNonnegative_diagFin2Op (by norm_num) (by norm_num)
  have hgap : ∀ x : B.domain, 1 * ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
      (⟪(x : EuclideanSpace ℂ (Fin 2)), B x⟫_ℂ).re :=
    hasLowerBound_diagFin2Op (by norm_num) (by norm_num)
  refine ⟨inferInstance, B, hB, hB_nn, hgap, ?_, ?_, ?_⟩
  · let v₁ : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.basisFun (Fin 2) ℂ) 1
    have hv₁_1 : v₁ ∈ (B.rpow hB hB_nn 1).domain := by rw [rpow_one hB hB_nn]; trivial
    refine ⟨⟨v₁, hv₁_1⟩, fun h0 ↦ ?_, ?_⟩
    · have := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) h0
      simp [v₁, EuclideanSpace.basisFun_apply] at this
    · have h0_val : ‖B.rpow hB hB_nn 0
          ⟨v₁, (mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial⟩‖ = 1 := by
        rw [rpow_zero_apply]; simp [v₁, EuclideanSpace.basisFun_apply]
      have hm1_mem := rpow_domain_le_of_le_of_spectralGap (q := -1) hB hB_nn zero_lt_one hgap
        (by norm_num) hv₁_1
      have hm1_sq : ‖B.rpow hB hB_nn (-1) ⟨v₁, hm1_mem⟩‖ ^ 2 = 1 / 16 := by
        rw [diagFin2Op_rpow_norm_sq (by norm_num) (by norm_num)]
        simp [v₁, EuclideanSpace.basisFun_apply]; norm_num
      have h1_sq : ‖B.rpow hB hB_nn 1 ⟨v₁, hv₁_1⟩‖ ^ 2 = 16 := by
        rw [diagFin2Op_rpow_norm_sq (by norm_num) (by norm_num)]
        simp [v₁, EuclideanSpace.basisFun_apply]; norm_num
      have hm1_val : ‖B.rpow hB hB_nn (-1) ⟨v₁, hm1_mem⟩‖ = 1 / 4 := by
        nlinarith [norm_nonneg (B.rpow hB hB_nn (-1) ⟨v₁, hm1_mem⟩)]
      have h1_val : ‖B.rpow hB hB_nn 1 ⟨v₁, hv₁_1⟩‖ = 4 := by
        nlinarith [norm_nonneg (B.rpow hB hB_nn 1 ⟨v₁, hv₁_1⟩)]
      rw [h0_val, hm1_val, h1_val]; norm_num
  · let v₂ : EuclideanSpace ℂ (Fin 2) :=
      (EuclideanSpace.basisFun (Fin 2) ℂ) 0 + (EuclideanSpace.basisFun (Fin 2) ℂ) 1
    have hv₂_1 : v₂ ∈ (B.rpow hB hB_nn 1).domain := by rw [rpow_one hB hB_nn]; trivial
    refine ⟨⟨v₂, hv₂_1⟩, fun h0 ↦ ?_, ?_⟩
    · have := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0
      simp [v₂, EuclideanSpace.basisFun_apply] at this
    · have h0_sq : ‖B.rpow hB hB_nn 0
          ⟨v₂, (mem_rpow_zero_domain_iff hB hB_nn _).mpr trivial⟩‖ ^ 2 = 2 := by
        rw [rpow_zero_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [v₂, EuclideanSpace.basisFun_apply]; norm_num
      have hm1_sq : ‖B.rpow hB hB_nn (-1) ⟨v₂, rpow_domain_le_of_le_of_spectralGap hB hB_nn
          zero_lt_one hgap (by norm_num) hv₂_1⟩‖ ^ 2 = 17 / 16 := by
        rw [diagFin2Op_rpow_norm_sq (by norm_num) (by norm_num)]
        simp [v₂, EuclideanSpace.basisFun_apply]; norm_num
      have h1_sq : ‖B.rpow hB hB_nn 1 ⟨v₂, hv₂_1⟩‖ ^ 2 = 17 := by
        rw [diagFin2Op_rpow_norm_sq (by norm_num) (by norm_num)]
        simp [v₂, EuclideanSpace.basisFun_apply]; norm_num
      have hexp1 : ((1 : ℝ) - 0) / (1 - (-1)) = 1 / 2 := by norm_num
      have hexp2 : ((0 : ℝ) - (-1)) / (1 - (-1)) = 1 / 2 := by norm_num
      rw [hexp1, hexp2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [h0_sq, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
      refine (sq_lt_sq₀ (by norm_num) (by positivity)).mp ?_
      rw [mul_pow, hm1_sq, h1_sq]; norm_num
  · let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
    have he1 : e 1 ∈ (B.rpow hB hB_nn (-1)).domain :=
      rpow_eigenbasis_mem_domain hB hB_nn e (diagFin2Op_eigenbasis 1 4) (-1) 1
    refine ⟨⟨e 1, he1⟩, ?_⟩
    rw [rpow_eigenbasis_apply hB hB_nn e (diagFin2Op_eigenbasis 1 4) (-1) 1,
      inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 1]
    simp only [mul_one, one_pow, Complex.re_ofReal_mul]; norm_num

/-- **Sharpness witness (necessity of the spectral gap for negative exponents):** on
`E := EuclideanSpace ℂ (Fin 2)`, the diagonal operator `B₀ = diag(0, 1)` is self-adjoint and
nonnegative (`B₀ ≠ 0`) with a degenerate `0` eigenvalue and no positive spectral gap; at `x₀ = e₀`
and `α = -1 < β = 0 < γ = 1`, `‖B₀^(-1) x₀‖ = 0` and `‖B₀^1 x₀‖ = 0`, whereas `‖B₀^0 x₀‖ = 1`,
so Lions' interpolation inequality fails for every constant `L : ℝ`. -/
theorem exists_lions_interp_sharpness_no_spectralGap_euclideanSpace :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ (B₀ : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
        (hB₀ : IsSelfAdjoint B₀) (hB₀_nn : B₀.IsNonnegative),
        B₀ ≠ 0 ∧
        (¬ ∃ c : ℝ, 0 < c ∧ ∀ x : B₀.domain,
          c * ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
            (⟪(x : EuclideanSpace ℂ (Fin 2)), B₀ x⟫_ℂ).re) ∧
        ∃ x₀ : (B₀.rpow hB₀ hB₀_nn 1).domain,
          ∃ hx₀m : (x₀ : EuclideanSpace ℂ (Fin 2)) ∈ (B₀.rpow hB₀ hB₀_nn (-1)).domain,
            ∀ L : ℝ,
              L * ‖B₀.rpow hB₀ hB₀_nn (-1) ⟨(x₀ : EuclideanSpace ℂ (Fin 2)), hx₀m⟩‖ ^
                  (((1 : ℝ) - 0) / (1 - (-1))) *
                ‖B₀.rpow hB₀ hB₀_nn 1 x₀‖ ^ (((0 : ℝ) - (-1)) / (1 - (-1))) <
                ‖B₀.rpow hB₀ hB₀_nn 0 ⟨(x₀ : EuclideanSpace ℂ (Fin 2)),
                  (mem_rpow_zero_domain_iff hB₀ hB₀_nn _).mpr trivial⟩‖ := by
  let B₀ := diagFin2Op 0 1
  have hB₀ : IsSelfAdjoint B₀ := isSelfAdjoint_diagFin2Op 0 1
  have hB₀_nn : B₀.IsNonnegative := isNonnegative_diagFin2Op le_rfl zero_le_one
  let e := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis
  have hne : B₀ ≠ 0 := by
    intro h0
    have happ := (LinearPMap.ext_iff.mp h0).2 (x := e 1) (hf := trivial) (hg := trivial)
    obtain ⟨_, he1⟩ := diagFin2Op_eigenbasis 0 1 1
    have hzero : (1 : ℂ) • e 1 = 0 := by simpa [B₀] using he1.symm.trans happ
    have hnorm := congrArg norm hzero
    simp [e.orthonormal.1 1] at hnorm
  have hnogap : ¬ ∃ c : ℝ, 0 < c ∧ ∀ x : B₀.domain,
      c * ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
        (⟪(x : EuclideanSpace ℂ (Fin 2)), B₀ x⟫_ℂ).re := by
    rintro ⟨c, hc, hgap⟩
    obtain ⟨h0, he0⟩ := diagFin2Op_eigenbasis 0 1 0
    have h := hgap ⟨e 0, h0⟩
    rw [show B₀ ⟨e 0, h0⟩ = ((0 : ℝ) : ℂ) • e 0 from he0] at h
    simp [e.orthonormal.1 0] at h; linarith
  have hx1 : e 0 ∈ (B₀.rpow hB₀ hB₀_nn 1).domain :=
    rpow_eigenbasis_mem_domain hB₀ hB₀_nn e (diagFin2Op_eigenbasis 0 1) 1 0
  have hxm1 : e 0 ∈ (B₀.rpow hB₀ hB₀_nn (-1)).domain :=
    rpow_eigenbasis_mem_domain hB₀ hB₀_nn e (diagFin2Op_eigenbasis 0 1) (-1) 0
  refine ⟨inferInstance, B₀, hB₀, hB₀_nn, hne, hnogap, ⟨e 0, hx1⟩, hxm1, fun L ↦ ?_⟩
  have hm1_val : ‖B₀.rpow hB₀ hB₀_nn (-1) ⟨e 0, hxm1⟩‖ = 0 := by
    rw [rpow_eigenbasis_apply hB₀ hB₀_nn e (diagFin2Op_eigenbasis 0 1) (-1) 0]
    simp [Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
  have h1_val : ‖B₀.rpow hB₀ hB₀_nn 1 ⟨e 0, hx1⟩‖ = 0 := by
    rw [rpow_eigenbasis_apply hB₀ hB₀_nn e (diagFin2Op_eigenbasis 0 1) 1 0]; simp
  have h0_val : ‖B₀.rpow hB₀ hB₀_nn 0
      ⟨e 0, (mem_rpow_zero_domain_iff hB₀ hB₀_nn _).mpr trivial⟩‖ = 1 := by
    rw [rpow_zero_apply, e.orthonormal.1 0]
  rw [hm1_val, h1_val, h0_val]; norm_num

end Witnesses

end LinearPMap

end
