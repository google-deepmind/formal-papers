/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.BorichevTomilov
public import PaperLib.Analysis.Semigroups.GearhartPruss
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum.Basic
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum.Parts
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Approximate Point Spectrum, Compact Resolvents, and Complex Semigroup Generation

This module develops spectral and generation tools for unbounded operators (`LinearPMap`) on normed
and Banach spaces and strongly continuous semigroups (`C₀`-semigroups) on complex Hilbert spaces:

1. **Approximate point spectrum of unbounded operators** (`LinearPMap.approxPointSpectrum`):
   defines the approximate point spectrum of `A : X →ₗ.[𝕜] X`, establishes its sequential
   characterization, closedness, spectral inclusion, and resolvent-boundary inclusion via
   resolvent norm blowup, proves that the imaginary-axis spectrum of a uniformly bounded
   complex-linear `C₀`-semigroup coincides with its imaginary-axis approximate point spectrum
   (`imag_mem_spectrum_iff_mem_approxPointSpectrum`), and constructs the unilateral right shift on
   `ℓ²(ℕ, ℂ)` as a Hilbert-space counterexample when uniform boundedness fails.
2. **Compact resolvents and pure point spectrum** (`LinearPMap.HasCompactResolvent`):
   proves a factorization criterion (`HasCompactResolvent.of_resolvent_eq_comp`), proves via the
   resolvent spectral mapping theorem and the compact Fredholm alternative that every spectral
   value of an operator with compact resolvent is an eigenvalue
   (`HasCompactResolvent.hasEigenpair_of_mem_spectrum`,
   `HasCompactResolvent.mem_spectrum_iff_exists_nonzero_apply_eq_smul`), and verifies both on the
   diagonal operator `eₙ ↦ -(n + 1) eₙ` in `ℓ²(ℕ, ℂ)`.
3. **Complex Hilbert Lumer–Phillips generation and resolvent stability bridges**:
   upgrades `Re ⟪A x, x⟫_ℂ ≤ 0` and `0 ∈ ρ(A)` on a complex Hilbert space to `m`-dissipativity of
   `A.restrictScalars ℝ` (`isMDissipative_restrictScalars_of_re_inner_nonpos`), constructs the
   unique complex-linear contraction semigroup and unique mild/classical Cauchy problem solutions
   (`contractionSemigroupOfReInnerNonpos`,
   `existsUnique_contractionSemigroup_of_re_inner_nonpos`), extends large-`|ω|` imaginary-axis
   a priori resolvent estimates globally (`forall_norm_resolvent_imag_le_mul_one_add_rpow_of_large`,
   `forall_norm_resolvent_imag_le_of_large`), and bridges directly to Gearhart–Prüss exponential
   stability and Borichev–Tomilov polynomial stability.

## Main declarations

* `LinearPMap.approxPointSpectrum`, `LinearPMap.approxPointSpectrum_def`,
  `LinearPMap.mem_approxPointSpectrum_iff`, `LinearPMap.mem_approxPointSpectrum_iff_seq`,
  `LinearPMap.approxPointSpectrum_subset_spectrum`, `LinearPMap.isClosed_approxPointSpectrum`,
  `LinearPMap.notMem_approxPointSpectrum_iff`, `LinearPMap.approxPointSpectrum_toPMap_top`.
* `LinearPMap.tendsto_norm_resolvent_atTop_of_tendsto_resolventSet`,
  `LinearPMap.exists_ne_zero_norm_smul_sub_lt_of_tendsto_resolventSet`,
  `LinearPMap.mem_approxPointSpectrum_of_tendsto_resolventSet`,
  `LinearPMap.frontier_spectrum_subset_approxPointSpectrum`.
* `StronglyContinuousSemigroup.mem_spectrum_iff_mem_approxPointSpectrum_of_re_eq`,
  `StronglyContinuousSemigroup.imag_mem_spectrum_iff_mem_approxPointSpectrum`.
* `LinearPMap.rightShiftLp2`, `LinearPMap.rightShiftSemigroup`,
  `LinearPMap.zero_mem_spectrum_rightShiftSemigroup`,
  `LinearPMap.zero_notMem_approxPointSpectrum_rightShiftSemigroup`,
  `LinearPMap.not_hasGrowthBound_zero_rightShiftSemigroup`.
* `LinearPMap.HasCompactResolvent.of_resolvent_eq_comp`,
  `LinearPMap.HasCompactResolvent.hasEigenpair_of_mem_spectrum`,
  `LinearPMap.HasCompactResolvent.mem_spectrum_iff_exists_nonzero_apply_eq_smul`,
  `LinearPMap.HasCompactResolvent.spectrum_eq_approxPointSpectrum`.
* `LinearPMap.isDissipative_restrictScalars_of_re_inner_nonpos`,
  `LinearPMap.isMDissipative_restrictScalars_of_re_inner_nonpos`,
  `LinearPMap.contractionSemigroupOfReInnerNonpos`,
  `LinearPMap.existsUnique_contractionSemigroup_of_re_inner_nonpos`,
  `LinearPMap.exists_uniqueOn_isMildSolution_of_re_inner_nonpos`,
  `LinearPMap.exists_uniqueOn_isClassicalSolution_of_re_inner_nonpos`.
* `LinearPMap.forall_norm_resolvent_imag_le_mul_one_add_rpow_of_large`,
  `LinearPMap.forall_norm_resolvent_imag_le_of_large`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_of_large_imag_resolvent_bound`,
  `ContractionSemigroup.isUniformlyExponentiallyStable_of_large_imag_resolvent_bound`,
  `StronglyContinuousSemigroup.isPolynomiallyStableOfOrder_of_large_imag_resolvent_bound`,
  `ContractionSemigroup.isPolynomiallyStableOfOrder_of_large_imag_resolvent_bound`.
* `LinearPMap.negSuccDiagOp`, `LinearPMap.hasCompactResolvent_negSuccDiagOp`,
  `LinearPMap.spectrum_negSuccDiagOp`, `LinearPMap.negSuccDiagSemigroup`,
  `LinearPMap.isUniformlyExponentiallyStable_negSuccDiagSemigroup`.

## References

* Jun Zhou, Jiamin He, *Well-posedness and Stability of Thermoelastic Suspension Bridges with
  Cattaneo Heat Conduction: The Role of Viscoelastic Memory*, arXiv:2606.12786 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Complex TauCeti.Semigroups
open scoped Topology NNReal ENNReal InnerProductSpace lp

/-! ## Section 1: Approximate Point Spectrum of Unbounded Operators -/

namespace LinearPMap

section ApproxPointSpectrum

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The **approximate point spectrum** of an unbounded linear operator `A : X →ₗ.[𝕜] X`:
scalars `z : 𝕜` for which `(z • I - A)` has arbitrarily small residuals on unit vectors in
`A.domain`. -/
@[expose] def approxPointSpectrum (A : X →ₗ.[𝕜] X) : Set 𝕜 :=
  {z | ∀ ε : ℝ, 0 < ε → ∃ x : A.domain, ‖(x : X)‖ = 1 ∧ ‖z • (x : X) - A x‖ < ε}

/-- Definitional unfolding of `LinearPMap.approxPointSpectrum`. -/
theorem approxPointSpectrum_def (A : X →ₗ.[𝕜] X) :
    A.approxPointSpectrum =
      {z | ∀ ε : ℝ, 0 < ε → ∃ x : A.domain, ‖(x : X)‖ = 1 ∧ ‖z • (x : X) - A x‖ < ε} :=
  rfl

/-- Membership characterization for `LinearPMap.approxPointSpectrum`. -/
@[simp, grind =]
theorem mem_approxPointSpectrum_iff {A : X →ₗ.[𝕜] X} {z : 𝕜} :
    z ∈ A.approxPointSpectrum ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : A.domain, ‖(x : X)‖ = 1 ∧ ‖z • (x : X) - A x‖ < ε :=
  Iff.rfl

/-- Sequential characterization of `LinearPMap.approxPointSpectrum`: `z ∈ A.approxPointSpectrum` if
and only if there is a sequence of unit vectors `uₙ ∈ A.domain` with
`z • uₙ - A uₙ → 0`. -/
theorem mem_approxPointSpectrum_iff_seq {A : X →ₗ.[𝕜] X} {z : 𝕜} :
    z ∈ A.approxPointSpectrum ↔
      ∃ u : ℕ → A.domain, (∀ n, ‖(u n : X)‖ = 1) ∧
        Tendsto (fun n ↦ z • (u n : X) - A (u n)) atTop (𝓝 0) := by
  constructor
  · intro hz
    choose u hu_norm hu_lt using fun n : ℕ ↦
      (mem_approxPointSpectrum_iff.mp hz) (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨u, hu_norm, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_lt n).le)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · rintro ⟨u, hu_norm, hu_lim⟩ ε hε
    rw [tendsto_zero_iff_norm_tendsto_zero] at hu_lim
    obtain ⟨n, hn⟩ := (hu_lim.eventually (gt_mem_nhds hε)).exists
    exact ⟨u n, hu_norm n, hn⟩

/-- Every point of the approximate point spectrum of `A` lies in `A.spectrum`. -/
theorem approxPointSpectrum_subset_spectrum (A : X →ₗ.[𝕜] X) :
    A.approxPointSpectrum ⊆ A.spectrum := by
  intro z hz
  rw [mem_spectrum_iff]
  intro hres
  have hcont : ContinuousAt (A.resolvent z) 0 := (A.resolvent z).continuous.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  obtain ⟨x, hx_norm, hx_lt⟩ := (mem_approxPointSpectrum_iff.mp hz) δ hδ_pos
  have hdist : dist (z • (x : X) - A x) 0 < δ := by
    simpa only [dist_zero_right] using hx_lt
  have hres_lt : dist (A.resolvent z (z • (x : X) - A x)) (A.resolvent z 0) < 1 := hδ hdist
  rw [resolvent_smul_sub_apply hres x, ContinuousLinearMap.map_zero, dist_zero_right,
    hx_norm] at hres_lt
  exact lt_irrefl 1 hres_lt

/-- On a subsingleton normed space, `A.approxPointSpectrum` is empty. -/
@[simp]
theorem approxPointSpectrum_eq_empty_of_subsingleton [Subsingleton X] (A : X →ₗ.[𝕜] X) :
    A.approxPointSpectrum = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  obtain ⟨x, hx_norm, -⟩ := (mem_approxPointSpectrum_iff.mp hz) 1 zero_lt_one
  have hx0 : (x : X) = 0 := Subsingleton.elim _ _
  rw [hx0, norm_zero] at hx_norm
  exact zero_ne_one hx_norm

/-- The approximate point spectrum of any partial linear map is closed in `𝕜`. -/
theorem isClosed_approxPointSpectrum (A : X →ₗ.[𝕜] X) :
    _root_.IsClosed A.approxPointSpectrum := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  rw [mem_approxPointSpectrum_iff]
  intro ε hε
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (by positivity)
  obtain ⟨x, hx_norm, hx_lt⟩ :=
    (mem_approxPointSpectrum_iff.mp hw) (ε / 2) (by positivity)
  refine ⟨x, hx_norm, ?_⟩
  have hzw' : ‖z - w‖ < ε / 2 := by simpa [dist_eq_norm] using hzw
  have htri : ‖z • (x : X) - A x‖ ≤ ‖(z - w) • (x : X)‖ + ‖w • (x : X) - A x‖ := by
    have hsplit : z • (x : X) - A x = (z - w) • (x : X) + (w • (x : X) - A x) := by
      rw [sub_smul]
      abel
    rw [hsplit]
    exact norm_add_le _ _
  rw [norm_smul, hx_norm, mul_one] at htri
  linarith

end ApproxPointSpectrum

section ApproxPointSpectrumRCLike

variable {𝕜 X : Type*} [NormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Rescaling a nonzero vector in `A.domain` to unit norm over an `IsRCLikeNormedField`. -/
private lemma exists_unit_smul_domain {A : X →ₗ.[𝕜] X} {x : A.domain} (hx : (x : X) ≠ 0) :
    ∃ u : A.domain, ∃ c : 𝕜, c ≠ 0 ∧ (u : X) = c • (x : X) ∧ ‖(u : X)‖ = 1 ∧
      ‖c‖ = ‖(x : X)‖⁻¹ := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have hxpos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx
  set c : 𝕜 := ((‖(x : X)‖⁻¹ : ℝ) : 𝕜)
  have hc_ne : c ≠ 0 := RCLike.ofReal_ne_zero.mpr (inv_ne_zero hxpos.ne')
  have hc_norm : ‖c‖ = ‖(x : X)‖⁻¹ := by
    simp [c]
  refine ⟨c • x, c, hc_ne, rfl, ?_, hc_norm⟩
  rw [Submodule.coe_smul, norm_smul, hc_norm, inv_mul_cancel₀ hxpos.ne']

/-- Over an `IsRCLikeNormedField` (such as `ℝ` or `ℂ`), `z` lies outside `A.approxPointSpectrum`
if and only if `z • I - A` is bounded below by a positive constant on `A.domain`. -/
theorem notMem_approxPointSpectrum_iff (A : X →ₗ.[𝕜] X) (z : 𝕜) :
    z ∉ A.approxPointSpectrum ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : A.domain, c * ‖(x : X)‖ ≤ ‖z • (x : X) - A x‖ := by
  rw [mem_approxPointSpectrum_iff]
  push Not
  constructor
  · rintro ⟨c, hc, hbound⟩
    refine ⟨c, hc, fun x ↦ ?_⟩
    rcases eq_or_ne (x : X) 0 with hx0 | hxne
    · simp [hx0]
    · obtain ⟨u, k, -, hu_eq, hu_norm, hk_norm⟩ := exists_unit_smul_domain hxne
      have hku := hbound u hu_norm
      have hAu : z • (u : X) - A u = k • (z • (x : X) - A x) := by
        have hux : u = k • x := Subtype.ext hu_eq
        rw [hux, A.map_smul, Submodule.coe_smul, smul_sub, smul_comm z k]
      rw [hAu, norm_smul, hk_norm] at hku
      have hxpos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hxne
      rw [le_inv_mul_iff₀ hxpos] at hku
      linarith
  · rintro ⟨c, hc, hbound⟩
    exact ⟨c, hc, fun x hx ↦ by simpa only [hx, mul_one] using hbound x⟩

/-- Over an `IsRCLikeNormedField` (such as `ℝ` or `ℂ`), every eigenvalue of `A` lies in
`A.approxPointSpectrum`. -/
theorem mem_approxPointSpectrum_of_apply_eq_smul {A : X →ₗ.[𝕜] X} {z : 𝕜}
    {w : A.domain} (hw : (w : X) ≠ 0) (heig : A w = z • (w : X)) :
    z ∈ A.approxPointSpectrum := by
  rw [mem_approxPointSpectrum_iff]
  intro ε hε
  obtain ⟨u, k, -, hu_eq, hu_norm, -⟩ := exists_unit_smul_domain hw
  have huk : u = k • w := Subtype.ext hu_eq
  have hres : z • (u : X) - A u = 0 := by
    rw [huk, A.map_smul, Submodule.coe_smul, heig, smul_comm z k, sub_self]
  exact ⟨u, hu_norm, by simpa only [hres, norm_zero] using hε⟩

/-- Bridge to Tau Ceti's bounded approximate-point spectrum for everywhere-defined operators. -/
@[simp]
theorem approxPointSpectrum_toPMap_top {𝕜' : Type*} [RCLike 𝕜'] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜' E] (T : E →L[𝕜'] E) :
    ((T : E →ₗ[𝕜'] E).toPMap ⊤).approxPointSpectrum = T.approximatePointSpectrum := by
  ext z
  rw [mem_approxPointSpectrum_iff, ContinuousLinearMap.mem_approximatePointSpectrum_iff_forall_pos]
  constructor
  · intro hz ε hε
    obtain ⟨x, hx_norm, hx_lt⟩ := hz ε hε
    refine ⟨(x : E), hx_norm, ?_⟩
    have hval : ((T : E →ₗ[𝕜'] E).toPMap ⊤) x = T (x : E) :=
      LinearMap.toPMap_apply (T : E →ₗ[𝕜'] E) ⊤ ⟨(x : E), Submodule.mem_top⟩
    rw [hval, norm_sub_rev] at hx_lt
    exact hx_lt
  · intro hz ε hε
    obtain ⟨x, hx_norm, hx_lt⟩ := hz ε hε
    refine ⟨⟨x, Submodule.mem_top⟩, hx_norm, ?_⟩
    have hval : ((T : E →ₗ[𝕜'] E).toPMap ⊤) ⟨x, Submodule.mem_top⟩ = T x :=
      LinearMap.toPMap_apply (T : E →ₗ[𝕜'] E) ⊤ ⟨x, Submodule.mem_top⟩
    rw [hval, norm_sub_rev]
    exact hx_lt

end ApproxPointSpectrumRCLike

section ResolventBoundary

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Resolvent norm blowup**: if a sequence `zₙ ∈ A.continuousResolventSet` converges to a
spectral value `z ∈ A.spectrum`, then `‖A.resolvent (zₙ)‖ → ∞`. -/
theorem tendsto_norm_resolvent_atTop_of_tendsto_resolventSet {A : X →ₗ.[𝕜] X}
    {z_n : ℕ → 𝕜} {z : 𝕜} (hres : ∀ n, z_n n ∈ A.continuousResolventSet)
    (htend : Tendsto z_n atTop (𝓝 z)) (hz : z ∈ A.spectrum) :
    Tendsto (fun n ↦ ‖A.resolvent (z_n n)‖) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  set δ : ℝ := 1 / (max M 1 + 1)
  have hδ_pos : 0 < δ := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero] at htend
  filter_upwards [htend.eventually (gt_mem_nhds hδ_pos)] with n hn
  by_contra hlt
  push Not at hlt
  have hnorm_lt : ‖z - z_n n‖ * ‖A.resolvent (z_n n)‖ < 1 := by
    rw [norm_sub_rev]
    have hM_lt : ‖A.resolvent (z_n n)‖ ≤ max M 1 := hlt.le.trans (le_max_left M 1)
    calc ‖z_n n - z‖ * ‖A.resolvent (z_n n)‖
        ≤ δ * max M 1 := mul_le_mul hn.le hM_lt (norm_nonneg _) hδ_pos.le
      _ < δ * (max M 1 + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
      _ = 1 := one_div_mul_cancel (by positivity)
  have hz_res : z ∈ A.continuousResolventSet :=
    TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one (hres n) hnorm_lt
  exact (mem_spectrum_iff A z).mp hz hz_res

/-- **Boundary residual blowup over arbitrary nontrivially normed fields**: if
`zₙ ∈ A.continuousResolventSet` converges to `z ∈ A.spectrum`, then for every `ε > 0` there exists
`x ∈ A.domain` with `x ≠ 0` and `‖z • x - A x‖ < ε * ‖x‖`. -/
theorem exists_ne_zero_norm_smul_sub_lt_of_tendsto_resolventSet {A : X →ₗ.[𝕜] X}
    {z_n : ℕ → 𝕜} {z : 𝕜} (hres : ∀ n, z_n n ∈ A.continuousResolventSet)
    (htend : Tendsto z_n atTop (𝓝 z)) (hz : z ∈ A.spectrum) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : A.domain, (x : X) ≠ 0 ∧ ‖z • (x : X) - A x‖ < ε * ‖(x : X)‖ := by
  have hblow := tendsto_norm_resolvent_atTop_of_tendsto_resolventSet hres htend hz
  have htend_norm : Tendsto (fun n ↦ ‖z - z_n n‖) atTop (𝓝 0) := by
    simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp htend
  have hsmall := (htend_norm.eventually (gt_mem_nhds (half_pos hε))).and
    (hblow.eventually (eventually_gt_atTop (2 / ε)))
  obtain ⟨n, hzn, hRn⟩ := hsmall.exists
  have hex : ∃ y : X, (2 / ε) * ‖y‖ < ‖A.resolvent (z_n n) y‖ := by
    by_contra hnot
    push Not at hnot
    exact hRn.not_ge ((A.resolvent (z_n n)).opNorm_le_bound (by positivity) hnot)
  obtain ⟨y, hy⟩ := hex
  set x : A.domain := ⟨A.resolvent (z_n n) y, A.resolvent_mem_domain (hres n) y⟩
  have hx_pos : 0 < ‖(x : X)‖ :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg y)) hy
  have hx_ne : (x : X) ≠ 0 := norm_pos_iff.mp hx_pos
  have hres_eq : z_n n • (x : X) - A x = y := smul_sub_apply_resolvent (hres n) y
  have hy_lt : ‖z_n n • (x : X) - A x‖ < (ε / 2) * ‖(x : X)‖ := by
    rw [hres_eq]
    have hmul := mul_lt_mul_of_pos_left hy (half_pos hε)
    have hcancel : (ε / 2) * ((2 / ε) * ‖y‖) = ‖y‖ := by
      field_simp [hε.ne']
    rwa [hcancel] at hmul
  refine ⟨x, hx_ne, ?_⟩
  have htri : ‖z • (x : X) - A x‖ ≤ ‖(z - z_n n) • (x : X)‖ + ‖z_n n • (x : X) - A x‖ := by
    have hsplit : z • (x : X) - A x = (z - z_n n) • (x : X) + (z_n n • (x : X) - A x) := by
      rw [sub_smul]
      abel
    rw [hsplit]
    exact norm_add_le _ _
  rw [norm_smul] at htri
  have h1 : ‖z - z_n n‖ * ‖(x : X)‖ < (ε / 2) * ‖(x : X)‖ :=
    mul_lt_mul_of_pos_right hzn hx_pos
  linarith

end ResolventBoundary

section ResolventBoundaryRCLike

variable {𝕜 X : Type*} [NormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Boundary of the resolvent set lies in the approximate point spectrum**: over an
`IsRCLikeNormedField` (such as `ℝ` or `ℂ`), if `zₙ ∈ A.continuousResolventSet` converges to
`z ∈ A.spectrum`, then `z ∈ A.approxPointSpectrum`. -/
theorem mem_approxPointSpectrum_of_tendsto_resolventSet {A : X →ₗ.[𝕜] X}
    {z_n : ℕ → 𝕜} {z : 𝕜} (hres : ∀ n, z_n n ∈ A.continuousResolventSet)
    (htend : Tendsto z_n atTop (𝓝 z)) (hz : z ∈ A.spectrum) :
    z ∈ A.approxPointSpectrum := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  rw [mem_approxPointSpectrum_iff]
  intro ε hε
  obtain ⟨x, hx_ne, hx_lt⟩ :=
    exists_ne_zero_norm_smul_sub_lt_of_tendsto_resolventSet hres htend hz hε
  obtain ⟨u, k, -, hu_eq, hu_norm, hk_norm⟩ := exists_unit_smul_domain hx_ne
  refine ⟨u, hu_norm, ?_⟩
  have hu_res : z • (u : X) - A u = k • (z • (x : X) - A x) := by
    have huk : u = k • x := Subtype.ext hu_eq
    rw [huk, A.map_smul, Submodule.coe_smul, smul_sub, smul_comm z k]
  rw [hu_res, norm_smul, hk_norm]
  have hxpos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx_ne
  rw [inv_mul_lt_iff₀ hxpos]
  rwa [mul_comm]

/-- Every topological boundary point of `A.spectrum` belongs to `A.approxPointSpectrum`. -/
theorem frontier_spectrum_subset_approxPointSpectrum (A : X →ₗ.[𝕜] X) :
    frontier A.spectrum ⊆ A.approxPointSpectrum := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  intro z hz
  have hz_spec : z ∈ A.spectrum := A.isClosed_spectrum.frontier_subset hz
  have hcompl : A.spectrumᶜ = A.continuousResolventSet := by
    ext w
    simp [mem_spectrum_iff]
  have hz_cl : z ∈ _root_.closure A.continuousResolventSet := by
    rw [← hcompl, closure_compl]
    exact hz.2
  rw [mem_closure_iff_seq_limit] at hz_cl
  obtain ⟨z_n, hz_n, htend⟩ := hz_cl
  exact mem_approxPointSpectrum_of_tendsto_resolventSet hz_n htend hz_spec

end ResolventBoundaryRCLike

/-! ## Section 2: Compact Resolvents and Pure Point Spectrum -/

section CompactResolvent

/-- **Factorization criterion for compact resolvents**: if `A.resolvent z₀` at some resolvent point
`z₀ ∈ A.continuousResolventSet` factors as `J ∘L B` with `J` compact and `B` bounded, then `A`
has compact resolvent. -/
theorem HasCompactResolvent.of_resolvent_eq_comp {𝕜 X Y : Type*} [Ring 𝕜] [AddCommGroup X]
    [TopologicalSpace X] [Module 𝕜 X] [AddCommGroup Y] [TopologicalSpace Y] [Module 𝕜 Y]
    {A : X →ₗ.[𝕜] X} {z₀ : 𝕜} (hz₀ : z₀ ∈ A.continuousResolventSet) {J : Y →L[𝕜] X}
    (hJ : IsCompactOperator J) (B : X →L[𝕜] Y) (heq : A.resolvent z₀ = J ∘L B) :
    A.HasCompactResolvent := by
  refine HasCompactResolvent.of_isCompactOperator_resolvent hz₀ ?_
  rw [heq, ContinuousLinearMap.coe_comp]
  exact hJ.comp_clm B

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Compact resolvent implies every spectral point is an eigenvalue**: if `A : X →ₗ.[𝕜] X` has
compact resolvent on a Banach space `X`, then every `z ∈ A.spectrum` admits a nonzero eigenvector
`w ∈ A.domain` with `A w = z • w`. -/
theorem HasCompactResolvent.hasEigenpair_of_mem_spectrum {A : X →ₗ.[𝕜] X}
    (hA : A.HasCompactResolvent) {z : 𝕜} (hz : z ∈ A.spectrum) :
    ∃ w : A.domain, (w : X) ≠ 0 ∧ A w = z • (w : X) := by
  obtain ⟨z₀, hz₀, hc⟩ := hasCompactResolvent_def.mp hA
  have hne : z₀ - z ≠ 0 := by
    intro hsub
    have heq : z = z₀ := (sub_eq_zero.mp hsub).symm
    rw [heq] at hz
    exact (mem_spectrum_iff A z₀).mp hz hz₀
  set μ : 𝕜 := (z₀ - z)⁻¹
  have hμ : μ ≠ 0 := inv_ne_zero hne
  have hμ_spec : μ ∈ _root_.spectrum 𝕜 (A.resolvent z₀) := by
    by_contra hnot
    have hmem := (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz₀ hμ).mp hnot
    have hid : z₀ - μ⁻¹ = z := by
      dsimp only [μ]
      rw [inv_inv, sub_sub_cancel]
    rw [hid] at hmem
    exact (mem_spectrum_iff A z).mp hz hmem
  have heig := (hc.hasEigenvalue_iff_mem_spectrum hμ).mpr hμ_spec
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  have hv_apply : A.resolvent z₀ v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  set w : A.domain := ⟨A.resolvent z₀ v, A.resolvent_mem_domain hz₀ v⟩
  have hw_coe : (w : X) = μ • v := hv_apply
  refine ⟨w, ?_, ?_⟩
  · rw [hw_coe]
    exact smul_ne_zero hμ hv_ne
  · change A ⟨A.resolvent z₀ v, A.resolvent_mem_domain hz₀ v⟩ = z • (w : X)
    rw [apply_resolvent hz₀ v, hv_apply, hw_coe]
    have hv_eq : v = (z₀ - z) • (μ • v) := by
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    conv_lhs => rhs; rw [hv_eq]
    rw [sub_smul]
    abel

/-- **Pure point spectrum for operators with compact resolvent**: `z ∈ A.spectrum` if and only if
`z` is an eigenvalue of `A`. -/
theorem HasCompactResolvent.mem_spectrum_iff_exists_nonzero_apply_eq_smul {A : X →ₗ.[𝕜] X}
    (hA : A.HasCompactResolvent) (z : 𝕜) :
    z ∈ A.spectrum ↔ ∃ w : A.domain, (w : X) ≠ 0 ∧ A w = z • (w : X) := by
  refine ⟨hA.hasEigenpair_of_mem_spectrum, ?_⟩
  rintro ⟨w, hw0, hAw⟩
  rw [mem_spectrum_iff]
  intro hres
  exact hw0 (congrArg Subtype.val (eq_zero_of_apply_eq_smul hres w hAw))

/-- For an operator with compact resolvent over an `IsRCLikeNormedField` (such as `ℝ` or `ℂ`),
the spectrum equals the approximate point spectrum. -/
theorem HasCompactResolvent.spectrum_eq_approxPointSpectrum [IsRCLikeNormedField 𝕜]
    {A : X →ₗ.[𝕜] X} (hA : A.HasCompactResolvent) :
    A.spectrum = A.approxPointSpectrum := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) A.approxPointSpectrum_subset_spectrum
  obtain ⟨w, hw0, hAw⟩ := hA.hasEigenpair_of_mem_spectrum hz
  exact mem_approxPointSpectrum_of_apply_eq_smul hw0 hAw

end CompactResolvent

end LinearPMap

/-! ## Section 3: Boundary Spectrum of `C₀`-Semigroups and Shift Counterexample -/

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section BoundarySpectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- If `S` is a complex-linear `C₀`-semigroup on a complex Banach space with growth bound
`(ω₀, M)`, then every point `z` on the boundary line `Re z = ω₀` belongs to `σ(A)` if and only if
it belongs to the approximate point spectrum of the complex generator `A`. -/
theorem mem_spectrum_iff_mem_approxPointSpectrum_of_re_eq
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {ω₀ M : ℝ}
    (hb : S.HasGrowthBound ω₀ M) {z : ℂ} (hz : z.re = ω₀) :
    z ∈ (S.complexGenerator hS).spectrum ↔ z ∈ (S.complexGenerator hS).approxPointSpectrum := by
  refine ⟨fun hspec ↦ ?_,
    fun happrox ↦ (S.complexGenerator hS).approxPointSpectrum_subset_spectrum happrox⟩
  let z_n : ℕ → ℂ := fun n ↦ z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hres : ∀ n : ℕ, z_n n ∈ (S.complexGenerator hS).continuousResolventSet := fun n ↦ by
    apply S.mem_continuousResolventSet_complexGenerator hS hb
    simp only [z_n, Complex.add_re, Complex.ofReal_re, hz]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have htend : Tendsto z_n atTop (𝓝 z) := by
    have hreal : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [z_n] using tendsto_const_nhds.add hreal
  exact LinearPMap.mem_approxPointSpectrum_of_tendsto_resolventSet hres htend hspec

/-- **Boundary spectrum on the imaginary axis**: for a uniformly bounded complex-linear
`C₀`-semigroup `S` on a complex Banach space (`S.HasGrowthBound 0 M`), an imaginary-axis point
`iω` belongs to the spectrum of its complex generator if and only if it belongs to the approximate
point spectrum. -/
theorem imag_mem_spectrum_iff_mem_approxPointSpectrum
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (ω : ℝ) :
    (ω : ℂ) * I ∈ (S.complexGenerator hS).spectrum ↔
      (ω : ℂ) * I ∈ (S.complexGenerator hS).approxPointSpectrum :=
  S.mem_spectrum_iff_mem_approxPointSpectrum_of_re_eq hS hb (by simp)

end BoundarySpectrum

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace LinearPMap

section RightShiftCounterexample

/-- The bounded unilateral left shift `(y₀, y₁, …) ↦ (y₁, y₂, …)` on `ℓ²(ℕ, ℂ)`. -/
private def leftShiftLp2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨Set.univ.indicator (x ∘ Nat.succ),
          Memℓp.indicator_comp (lp.memℓp x) fun _ _ _ _ h ↦ Nat.succ.inj h⟩
      map_add' := fun x y ↦ by
        ext n
        change Set.univ.indicator ((x + y : lp (fun _ : ℕ ↦ ℂ) 2) ∘ Nat.succ) n =
          Set.univ.indicator (x ∘ Nat.succ) n + Set.univ.indicator (y ∘ Nat.succ) n
        simp only [Set.indicator_of_mem (Set.mem_univ _), Function.comp_apply]
        rfl
      map_smul' := fun c x ↦ by
        ext n
        change Set.univ.indicator ((c • x : lp (fun _ : ℕ ↦ ℂ) 2) ∘ Nat.succ) n =
          c • Set.univ.indicator (x ∘ Nat.succ) n
        simp only [Set.indicator_of_mem (Set.mem_univ _), Function.comp_apply]
        rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (fun _ _ _ _ h ↦ Nat.succ.inj h) fun _ ↦ rfl)

/-- The bounded unilateral right shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` on the complex Hilbert
space `ℓ²(ℕ, ℂ)`. -/
def rightShiftLp2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨{k : ℕ | 1 ≤ k}.indicator (x ∘ fun k ↦ k - 1),
          Memℓp.indicator_comp (lp.memℓp x) fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab⟩
      map_add' := fun x y ↦ by
        ext n
        change {k : ℕ | 1 ≤ k}.indicator ((x + y : lp (fun _ : ℕ ↦ ℂ) 2) ∘ (· - 1)) n =
          {k : ℕ | 1 ≤ k}.indicator (x ∘ (· - 1)) n +
          {k : ℕ | 1 ≤ k}.indicator (y ∘ (· - 1)) n
        cases n with
        | zero => simp
        | succ k =>
          have hmem : k + 1 ∈ {m : ℕ | 1 ≤ m} := Nat.succ_pos k
          simp only [Set.indicator_of_mem hmem, Function.comp_apply, Nat.add_sub_cancel]
          rfl
      map_smul' := fun c x ↦ by
        ext n
        change {k : ℕ | 1 ≤ k}.indicator ((c • x : lp (fun _ : ℕ ↦ ℂ) 2) ∘ (· - 1)) n =
          c • {k : ℕ | 1 ≤ k}.indicator (x ∘ (· - 1)) n
        cases n with
        | zero => simp
        | succ k =>
          have hmem : k + 1 ∈ {m : ℕ | 1 ≤ m} := Nat.succ_pos k
          simp only [Set.indicator_of_mem hmem, Function.comp_apply, Nat.add_sub_cancel]
          rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab) fun _ ↦ rfl)

/-- The zeroth coordinate of `rightShiftLp2 x` vanishes. -/
@[simp, grind =]
theorem rightShiftLp2_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    rightShiftLp2 x 0 = 0 := by
  change {k : ℕ | 1 ≤ k}.indicator (x ∘ (· - 1)) 0 = 0
  simp

/-- The `(n + 1)`-st coordinate of `rightShiftLp2 x` equals `x n`. -/
@[simp, grind =]
theorem rightShiftLp2_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    rightShiftLp2 x (n + 1) = x n := by
  change {k : ℕ | 1 ≤ k}.indicator (x ∘ (· - 1)) (n + 1) = x n
  simp

/-- `rightShiftLp2` is a linear isometry on `ℓ²(ℕ, ℂ)`. -/
@[simp]
theorem norm_rightShiftLp2 (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖rightShiftLp2 x‖ = ‖x‖ := by
  have hupper : ‖rightShiftLp2 x‖ ≤ ‖x‖ :=
    lp.norm_le_of_forall_eq_indicator_comp
      (fun _ ha _ hb hab ↦ tsub_inj_left ha hb hab) fun _ ↦ rfl
  have hleft : leftShiftLp2 (rightShiftLp2 x) = x := by
    ext n
    change Set.univ.indicator ((rightShiftLp2 x) ∘ Nat.succ) n = x n
    simp [Set.indicator_of_mem, rightShiftLp2_apply_succ]
  have hlower : ‖x‖ ≤ ‖rightShiftLp2 x‖ := by
    calc ‖x‖ = ‖leftShiftLp2 (rightShiftLp2 x)‖ := by rw [hleft]
      _ ≤ ‖rightShiftLp2 x‖ :=
          lp.norm_le_of_forall_eq_indicator_comp
            (fun _ _ _ _ h ↦ Nat.succ.inj h) fun _ ↦ rfl
  exact le_antisymm hupper hlower

/-- The first standard basis vector `e₀` does not lie in the range of `rightShiftLp2`. -/
theorem single_zero_notMem_range_rightShiftLp2 :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ∉ Set.range rightShiftLp2 := by
  rintro ⟨x, hx⟩
  have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0) hx
  simp only [rightShiftLp2_apply_zero, lp.single_apply, Pi.single_eq_same] at h0
  exact zero_ne_one h0

/-- The uniformly continuous complex-linear `C₀`-semigroup generated by the unilateral right shift
on `ℓ²(ℕ, ℂ)`. -/
@[expose] def rightShiftSemigroup : StronglyContinuousSemigroup (lp (fun _ : ℕ ↦ ℂ) 2) :=
  StronglyContinuousSemigroup.ofBounded (rightShiftLp2.restrictScalars ℝ)

/-- Definitional unfolding of `rightShiftSemigroup`. -/
theorem rightShiftSemigroup_def :
    rightShiftSemigroup =
      StronglyContinuousSemigroup.ofBounded (rightShiftLp2.restrictScalars ℝ) :=
  rfl

/-- Helper equating the real generator of `rightShiftSemigroup` with the scalar restriction of
`rightShiftLp2`. -/
private lemma rightShiftSemigroup_generator_eq :
    @StronglyContinuousSemigroup.generator (lp (fun _ : ℕ ↦ ℂ) 2) _
        NormedSpace.complexToReal rightShiftSemigroup =
      ((rightShiftLp2 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ]
        lp (fun _ : ℕ ↦ ℂ) 2).toPMap ⊤).restrictScalars ℝ := by
  have h1 := StronglyContinuousSemigroup.ofBounded_generator (rightShiftLp2.restrictScalars ℝ)
  have h2 : ((rightShiftLp2.restrictScalars ℝ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ]
        lp (fun _ : ℕ ↦ ℂ) 2).toPMap ⊤) =
      ((rightShiftLp2 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ]
        lp (fun _ : ℕ ↦ ℂ) 2).toPMap ⊤).restrictScalars ℝ :=
    LinearPMap.ext (by ext x; simp) (fun x _ _ ↦ by
      rw [LinearPMap.restrictScalars_apply]
      rfl)
  exact h1.trans h2

/-- `rightShiftSemigroup` is complex linear. -/
theorem rightShiftSemigroup_isComplexLinear :
    rightShiftSemigroup.IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
    rightShiftSemigroup_generator_eq

/-- The complex generator of `rightShiftSemigroup` is `rightShiftLp2` on the whole space. -/
@[simp]
theorem rightShiftSemigroup_complexGenerator :
    rightShiftSemigroup.complexGenerator rightShiftSemigroup_isComplexLinear =
      (rightShiftLp2 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).toPMap ⊤ :=
  StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _
    rightShiftSemigroup_isComplexLinear rightShiftSemigroup_generator_eq

/-- `0` lies in the spectrum of the complex generator of `rightShiftSemigroup` because `e₀` is
outside the range of `rightShiftLp2`. -/
theorem zero_mem_spectrum_rightShiftSemigroup :
    (0 : ℂ) ∈
      (rightShiftSemigroup.complexGenerator rightShiftSemigroup_isComplexLinear).spectrum := by
  rw [rightShiftSemigroup_complexGenerator, LinearPMap.mem_spectrum_iff]
  intro hres
  have hsurj := (LinearPMap.smul_sub_bijective hres).surjective
  obtain ⟨x, hx⟩ := hsurj (-lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
  refine single_zero_notMem_range_rightShiftLp2 ⟨(x : lp (fun _ : ℕ ↦ ℂ) 2), ?_⟩
  have hval : ((rightShiftLp2 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ]
      lp (fun _ : ℕ ↦ ℂ) 2).toPMap ⊤) x = rightShiftLp2 (x : lp (fun _ : ℕ ↦ ℂ) 2) :=
    LinearMap.toPMap_apply _ ⊤ ⟨(x : lp (fun _ : ℕ ↦ ℂ) 2), Submodule.mem_top⟩
  dsimp only at hx
  rw [zero_smul, zero_sub, hval] at hx
  exact neg_inj.mp hx

/-- `0` does not lie in the approximate point spectrum of the complex generator of
`rightShiftSemigroup`, because `‖rightShiftLp2 x‖ = ‖x‖`. -/
theorem zero_notMem_approxPointSpectrum_rightShiftSemigroup :
    (0 : ℂ) ∉
      (rightShiftSemigroup.complexGenerator
        rightShiftSemigroup_isComplexLinear).approxPointSpectrum := by
  rw [rightShiftSemigroup_complexGenerator, LinearPMap.mem_approxPointSpectrum_iff]
  push Not
  refine ⟨1, zero_lt_one, fun x hx_norm ↦ ?_⟩
  have hval : ((rightShiftLp2 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ]
      lp (fun _ : ℕ ↦ ℂ) 2).toPMap ⊤) x = rightShiftLp2 (x : lp (fun _ : ℕ ↦ ℂ) 2) :=
    LinearMap.toPMap_apply _ ⊤ ⟨(x : lp (fun _ : ℕ ↦ ℂ) 2), Submodule.mem_top⟩
  have hnorm : ‖(0 : ℂ) • (x : lp (fun _ : ℕ ↦ ℂ) 2) -
      ((rightShiftLp2 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).toPMap ⊤) x‖ = 1 := by
    rw [zero_smul, zero_sub, norm_neg, hval, norm_rightShiftLp2, hx_norm]
  exact hnorm.ge

/-- Consequently, `rightShiftSemigroup` cannot satisfy any uniform bound `HasGrowthBound 0 M`. -/
theorem not_hasGrowthBound_zero_rightShiftSemigroup (M : ℝ) :
    ¬ rightShiftSemigroup.HasGrowthBound (0 : ℝ) M := fun hb ↦ by
  have hspec := zero_mem_spectrum_rightShiftSemigroup
  have hz : (0 : ℂ) = ((0 : ℝ) : ℂ) * I := by simp
  rw [hz] at hspec
  have happrox := (rightShiftSemigroup.imag_mem_spectrum_iff_mem_approxPointSpectrum
    rightShiftSemigroup_isComplexLinear hb 0).mp hspec
  rw [← hz] at happrox
  exact zero_notMem_approxPointSpectrum_rightShiftSemigroup happrox

end RightShiftCounterexample

/-! ## Section 4: Complex Hilbert Lumer–Phillips Generation and Well-Posedness -/

section ComplexHilbertLumerPhillips

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A complex-linear operator `A : H →ₗ.[ℂ] H` satisfying `Re ⟪A x, x⟫_ℂ ≤ 0` on its domain has
dissipative real restriction `A.restrictScalars ℝ`. -/
theorem isDissipative_restrictScalars_of_re_inner_nonpos {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0) :
    IsDissipative (A.restrictScalars ℝ) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  refine (isDissipative_iff_real_inner_nonpos (A.restrictScalars ℝ)).mpr fun x ↦ ?_
  rw [real_inner_eq_re_inner, RCLike.re_to_complex, LinearPMap.restrictScalars_apply]
  exact hdiss ⟨(x : H), (A.mem_restrictScalars_domain ℝ).mp x.property⟩

variable [CompleteSpace H]

/-- **Complex Hilbert `m`-dissipativity criterion**: if `A : H →ₗ.[ℂ] H` on a complex Hilbert space
satisfies `Re ⟪A x, x⟫_ℂ ≤ 0` on `D(A)` and `(0 : ℂ) ∈ A.continuousResolventSet`, then
`A.restrictScalars ℝ` is `m`-dissipative. -/
theorem isMDissipative_restrictScalars_of_re_inner_nonpos {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) :
    IsMDissipative (A.restrictScalars ℝ) := by
  have hd : IsDissipative (A.restrictScalars ℝ) :=
    isDissipative_restrictScalars_of_re_inner_nonpos hdiss
  set A_R := A.restrictScalars ℝ
  have h0_mem : (0 : ℝ) ∈ LinearPMap.continuousResolventSet A_R :=
    LinearPMap.mem_continuousResolventSet_restrictScalars_iff.mpr (by simpa using h0)
  set lam : ℝ := 1 / (2 * (‖LinearPMap.resolvent A_R (0 : ℝ)‖ + 1))
  have hlam_pos : 0 < lam := by positivity
  have hsmall : ‖lam - (0 : ℝ)‖ * ‖LinearPMap.resolvent A_R (0 : ℝ)‖ < 1 := by
    rw [sub_zero, Real.norm_of_nonneg hlam_pos.le]
    have hden : 0 < ‖LinearPMap.resolvent A_R (0 : ℝ)‖ + 1 := by positivity
    calc lam * ‖LinearPMap.resolvent A_R (0 : ℝ)‖
        ≤ 1 / (2 * (‖LinearPMap.resolvent A_R (0 : ℝ)‖ + 1)) *
            (‖LinearPMap.resolvent A_R (0 : ℝ)‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
      _ = 1 / 2 := by field_simp [hden.ne']
      _ < 1 := by norm_num
  exact hd.isMDissipative hlam_pos
    (LinearPMap.smul_sub_bijective
      (TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one h0_mem hsmall)).surjective

/-- The canonical complex-linear contraction semigroup generated by a densely defined complex-linear
operator `A : H →ₗ.[ℂ] H` on a complex Hilbert space satisfying `Re ⟪A x, x⟫_ℂ ≤ 0` and
`(0 : ℂ) ∈ A.continuousResolventSet`. -/
noncomputable def contractionSemigroupOfReInnerNonpos {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hdense : Dense (A.domain : Set H)) :
    ContractionSemigroup H :=
  (isMDissipative_restrictScalars_of_re_inner_nonpos hdiss h0).yosidaLimitSemigroup
    (by
      have hdom : (((A.restrictScalars ℝ).domain : Submodule ℝ H) : Set H) =
          (A.domain : Set H) := by
        ext x
        simp
      rwa [hdom])

/-- The real infinitesimal generator of `contractionSemigroupOfReInnerNonpos` is
`A.restrictScalars ℝ`. -/
@[simp]
theorem contractionSemigroupOfReInnerNonpos_generator {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hdense : Dense (A.domain : Set H)) :
    (contractionSemigroupOfReInnerNonpos hdiss h0 hdense).toStronglyContinuousSemigroup.generator =
      A.restrictScalars ℝ :=
  (isMDissipative_restrictScalars_of_re_inner_nonpos hdiss h0).yosidaLimitSemigroup_generator _

/-- `contractionSemigroupOfReInnerNonpos` is complex linear. -/
theorem contractionSemigroupOfReInnerNonpos_isComplexLinear {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hdense : Dense (A.domain : Set H)) :
    (contractionSemigroupOfReInnerNonpos hdiss h0
        hdense).toStronglyContinuousSemigroup.IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
    (contractionSemigroupOfReInnerNonpos_generator hdiss h0 hdense)

/-- The complex generator of `contractionSemigroupOfReInnerNonpos` is `A`. -/
@[simp]
theorem contractionSemigroupOfReInnerNonpos_complexGenerator {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hdense : Dense (A.domain : Set H)) :
    (contractionSemigroupOfReInnerNonpos hdiss h0
        hdense).toStronglyContinuousSemigroup.complexGenerator
        (contractionSemigroupOfReInnerNonpos_isComplexLinear hdiss h0 hdense) = A :=
  StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _
    (contractionSemigroupOfReInnerNonpos_isComplexLinear hdiss h0 hdense)
    (contractionSemigroupOfReInnerNonpos_generator hdiss h0 hdense)

/-- **Complex Hilbert Lumer–Phillips generation theorem**: a densely defined complex-linear operator
`A` on a complex Hilbert space `H` with `Re ⟪A x, x⟫_ℂ ≤ 0` and
`(0 : ℂ) ∈ A.continuousResolventSet` generates a unique contraction semigroup `S`, which is complex
linear with complex generator `A`. -/
theorem existsUnique_contractionSemigroup_of_re_inner_nonpos {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hdense : Dense (A.domain : Set H)) :
    ∃! S : ContractionSemigroup H,
      S.toStronglyContinuousSemigroup.generator = A.restrictScalars ℝ ∧
        ∃ hS : S.toStronglyContinuousSemigroup.IsComplexLinear,
          S.toStronglyContinuousSemigroup.complexGenerator hS = A :=
  ⟨contractionSemigroupOfReInnerNonpos hdiss h0 hdense,
    ⟨contractionSemigroupOfReInnerNonpos_generator hdiss h0 hdense,
      contractionSemigroupOfReInnerNonpos_isComplexLinear hdiss h0 hdense,
      contractionSemigroupOfReInnerNonpos_complexGenerator hdiss h0 hdense⟩,
    fun _ ⟨hgen, _⟩ ↦ ContractionSemigroup.eq_of_generator_eq
      (hgen.trans (contractionSemigroupOfReInnerNonpos_generator hdiss h0 hdense).symm)⟩

/-- Every orbit of `contractionSemigroupOfReInnerNonpos` is a mild solution of the abstract Cauchy
problem `u' = A u`, `u(0) = U₀`. -/
theorem isMildSolution_contractionSemigroupOfReInnerNonpos {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hdense : Dense (A.domain : Set H)) (U₀ : H) :
    IsMildSolution (A.restrictScalars ℝ) U₀
      (fun t ↦ (contractionSemigroupOfReInnerNonpos hdiss h0
        hdense).toStronglyContinuousSemigroup.realOperator t U₀) := by
  have hm := (contractionSemigroupOfReInnerNonpos hdiss h0
    hdense).toStronglyContinuousSemigroup.isMildSolution_realOperator U₀
  rwa [contractionSemigroupOfReInnerNonpos_generator hdiss h0 hdense] at hm

/-- **Well-posedness (mild solutions)** on `[0, ∞)` for `u' = A u`, `u(0) = U₀` (`U₀ : H`). -/
theorem exists_uniqueOn_isMildSolution_of_re_inner_nonpos {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hdense : Dense (A.domain : Set H)) (U₀ : H) :
    ∃ u : ℝ → H, IsMildSolution (A.restrictScalars ℝ) U₀ u ∧
      ∀ v : ℝ → H, IsMildSolution (A.restrictScalars ℝ) U₀ v → Set.EqOn v u (Set.Ici 0) := by
  set S := (contractionSemigroupOfReInnerNonpos hdiss h0 hdense).toStronglyContinuousSemigroup
  have hgen := contractionSemigroupOfReInnerNonpos_generator hdiss h0 hdense
  refine ⟨fun t ↦ S.realOperator t U₀,
    isMildSolution_contractionSemigroupOfReInnerNonpos hdiss h0 hdense U₀, fun v hv t ht ↦ ?_⟩
  rw [← hgen] at hv
  exact hv.eq_realOperator ht

/-- Every orbit of `contractionSemigroupOfReInnerNonpos` starting in `U₀ ∈ A.domain` is a
classical solution of `u' = A u`, `u(0) = U₀`. -/
theorem isClassicalSolution_contractionSemigroupOfReInnerNonpos {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hdense : Dense (A.domain : Set H)) (U₀ : A.domain) :
    IsClassicalSolution (A.restrictScalars ℝ) (U₀ : H)
      (fun t ↦ (contractionSemigroupOfReInnerNonpos hdiss h0
        hdense).toStronglyContinuousSemigroup.realOperator t (U₀ : H)) := by
  set S := (contractionSemigroupOfReInnerNonpos hdiss h0 hdense).toStronglyContinuousSemigroup
  have hgen := contractionSemigroupOfReInnerNonpos_generator hdiss h0 hdense
  have hU₀ : (U₀ : H) ∈ S.domain :=
    (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mpr U₀.property
  have hc := S.isClassicalSolution_realOperator ⟨(U₀ : H), hU₀⟩
  rwa [hgen] at hc

/-- **Well-posedness (classical solutions)** on `[0, ∞)` for `u' = A u`, `u(0) = U₀`
(`U₀ ∈ A.domain`). -/
theorem exists_uniqueOn_isClassicalSolution_of_re_inner_nonpos {A : H →ₗ.[ℂ] H}
    (hdiss : ∀ x : A.domain, (⟪A x, (x : H)⟫_ℂ).re ≤ 0)
    (h0 : (0 : ℂ) ∈ A.continuousResolventSet) (hdense : Dense (A.domain : Set H)) (U₀ : A.domain) :
    ∃ u : ℝ → H, IsClassicalSolution (A.restrictScalars ℝ) (U₀ : H) u ∧
      ∀ v : ℝ → H, IsClassicalSolution (A.restrictScalars ℝ) (U₀ : H) v →
        Set.EqOn v u (Set.Ici 0) := by
  set S := (contractionSemigroupOfReInnerNonpos hdiss h0 hdense).toStronglyContinuousSemigroup
  have hgen := contractionSemigroupOfReInnerNonpos_generator hdiss h0 hdense
  refine ⟨fun t ↦ S.realOperator t (U₀ : H),
    isClassicalSolution_contractionSemigroupOfReInnerNonpos hdiss h0 hdense U₀, fun v hv t ht ↦ ?_⟩
  rw [← hgen] at hv
  exact hv.eq_realOperator ht

end ComplexHilbertLumerPhillips

/-! ## Section 5: Imaginary-Axis Resolvent Extension and Stability Bridges -/

section ResolventImagExtension

/-- **Imaginary-axis resolvent extension from large-`|ω|` a priori estimates**: if `iℝ ⊆ ρ(A)` and
for some `k ≥ 0`, `R₀ ≥ 0`, `C > 0` every `ω` with `R₀ ≤ |ω|` satisfies
`‖U‖ ≤ C |ω| ^ k ‖iω U - A U‖` on `A.domain`, then there exists `K > 0` such that
`‖A.resolvent (iω)‖ ≤ K (1 + |ω|) ^ k` for all `ω : ℝ`. -/
theorem forall_norm_resolvent_imag_le_mul_one_add_rpow_of_large
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : X →ₗ.[ℂ] X} (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ A.continuousResolventSet)
    {k R₀ C : ℝ} (hk : 0 ≤ k) (hR₀ : 0 ≤ R₀) (hC : 0 < C)
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| → ∀ U : A.domain,
      ‖(U : X)‖ ≤ C * |ω| ^ k * ‖((ω : ℂ) * I) • (U : X) - A U‖) :
    ∃ K : ℝ, 0 < K ∧ ∀ ω : ℝ, ‖A.resolvent ((ω : ℂ) * I)‖ ≤ K * (1 + |ω|) ^ k := by
  have hcont : Continuous (fun ω : ℝ ↦ ‖A.resolvent ((ω : ℂ) * I)‖) :=
    continuous_norm.comp <| continuous_iff_continuousAt.mpr fun ω ↦
      ContinuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * I)
        (LinearPMap.analyticOnNhd_resolvent A _ (h_imag ω)).continuousAt
        ((Complex.continuous_ofReal.mul continuous_const).continuousAt)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R₀) R₀)
    hcont.continuousOn
  have hK₀_nn : 0 ≤ K₀ := by
    have h0 := hK₀ 0 ⟨neg_nonpos.mpr hR₀, hR₀⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨max K₀ C, hC.trans_le (le_max_right K₀ C), fun ω ↦ ?_⟩
  by_cases hω : ω ∈ Set.Icc (-R₀) R₀
  · have h1 := hK₀ ω hω
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    have hpow1 : 1 ≤ (1 + |ω|) ^ k := Real.one_le_rpow (by linarith [abs_nonneg ω]) hk
    calc ‖A.resolvent ((ω : ℂ) * I)‖
        ≤ K₀ := h1
      _ = K₀ * 1 := (mul_one K₀).symm
      _ ≤ K₀ * (1 + |ω|) ^ k := mul_le_mul_of_nonneg_left hpow1 hK₀_nn
      _ ≤ max K₀ C * (1 + |ω|) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_left K₀ C) (by positivity)
  · rw [Set.mem_Icc] at hω
    push Not at hω
    have hR₀_le : R₀ ≤ |ω| := by
      by_cases hneg : ω < -R₀
      · linarith [neg_le_abs ω]
      · exact ((hω (not_lt.mp hneg)).le).trans (le_abs_self ω)
    have hop : ‖A.resolvent ((ω : ℂ) * I)‖ ≤ C * |ω| ^ k := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      have hU := hbound ω hR₀_le
        ⟨A.resolvent ((ω : ℂ) * I) y, A.resolvent_mem_domain (h_imag ω) y⟩
      rwa [LinearPMap.smul_sub_apply_resolvent (h_imag ω) y] at hU
    have hpow : |ω| ^ k ≤ (1 + |ω|) ^ k :=
      Real.rpow_le_rpow (abs_nonneg ω) (by linarith) hk
    calc ‖A.resolvent ((ω : ℂ) * I)‖
        ≤ C * |ω| ^ k := hop
      _ ≤ C * (1 + |ω|) ^ k := mul_le_mul_of_nonneg_left hpow hC.le
      _ ≤ max K₀ C * (1 + |ω|) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_right K₀ C) (by positivity)

/-- **Uniform imaginary-axis resolvent extension (`k = 0`)**: if `iℝ ⊆ ρ(A)` and for some
`R₀ ≥ 0`, `C > 0` every `ω` with `R₀ ≤ |ω|` satisfies `‖U‖ ≤ C ‖iω U - A U‖` on `A.domain`, then
`‖A.resolvent (iω)‖ ≤ K` uniformly for all `ω : ℝ`. -/
theorem forall_norm_resolvent_imag_le_of_large
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {A : X →ₗ.[ℂ] X} (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ A.continuousResolventSet)
    {R₀ C : ℝ} (hR₀ : 0 ≤ R₀) (hC : 0 < C)
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| → ∀ U : A.domain,
      ‖(U : X)‖ ≤ C * ‖((ω : ℂ) * I) • (U : X) - A U‖) :
    ∃ K : ℝ, 0 < K ∧ ∀ ω : ℝ, ‖A.resolvent ((ω : ℂ) * I)‖ ≤ K := by
  obtain ⟨K, hK_pos, hK⟩ := forall_norm_resolvent_imag_le_mul_one_add_rpow_of_large h_imag
    (k := 0) le_rfl hR₀ hC fun ω hω U ↦ by
      simpa only [Real.rpow_zero, mul_one] using hbound ω hω U
  exact ⟨K, hK_pos, fun ω ↦ by simpa only [Real.rpow_zero, mul_one] using hK ω⟩

end ResolventImagExtension

end LinearPMap

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

section StabilityBridges

/-- **Gearhart–Prüss bridge from high-frequency resolvent estimates**: a uniformly bounded
complex-linear `C₀`-semigroup `S` on a complex Hilbert space with `iℝ ⊆ ρ(A)` and a large-`|ω|`
resolvent bound `‖U‖ ≤ C ‖iω U - A U‖` is uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_of_large_imag_resolvent_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    {R₀ C : ℝ} (hR₀ : 0 ≤ R₀) (hC : 0 < C)
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| → ∀ U : (S.complexGenerator hS).domain,
      ‖(U : H)‖ ≤ C * ‖((ω : ℂ) * I) • (U : H) - S.complexGenerator hS U‖) :
    S.IsUniformlyExponentiallyStable := by
  obtain ⟨K, -, hK⟩ := LinearPMap.forall_norm_resolvent_imag_le_of_large h_imag hR₀ hC hbound
  exact (S.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS hb).mpr ⟨h_imag, K, hK⟩

/-- **Borichev–Tomilov bridge from high-frequency resolvent estimates**: a uniformly bounded
complex-linear `C₀`-semigroup `S` on a complex Hilbert space with `iℝ ⊆ ρ(A)` and a large-`|ω|`
resolvent bound `‖U‖ ≤ C |ω|^{1/α} ‖iω U - A U‖` (`α > 0`) is polynomially stable of order `α`. -/
theorem isPolynomiallyStableOfOrder_of_large_imag_resolvent_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear) {M α : ℝ}
    (hb : S.HasGrowthBound 0 M) (hα : 0 < α)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    {R₀ C : ℝ} (hR₀ : 0 ≤ R₀) (hC : 0 < C)
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| → ∀ U : (S.complexGenerator hS).domain,
      ‖(U : H)‖ ≤ C * |ω| ^ (1 / α) * ‖((ω : ℂ) * I) • (U : H) - S.complexGenerator hS U‖) :
    S.IsPolynomiallyStableOfOrder α := by
  obtain ⟨K, -, hK⟩ := LinearPMap.forall_norm_resolvent_imag_le_mul_one_add_rpow_of_large h_imag
    (one_div_nonneg.mpr hα.le) hR₀ hC hbound
  exact S.isPolynomiallyStableOfOrder_of_resolvent_poly_imag hS hb hα h_imag hK

end StabilityBridges

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace TauCeti.Semigroups.ContractionSemigroup

section StabilityBridges

/-- **Gearhart–Prüss bridge for contraction semigroups** from a large-`|ω|` imaginary-axis
resolvent bound. -/
theorem isUniformlyExponentiallyStable_of_large_imag_resolvent_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    (h_imag : ∀ ω : ℝ,
      (ω : ℂ) * I ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet)
    {R₀ C : ℝ} (hR₀ : 0 ≤ R₀) (hC : 0 < C)
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| →
      ∀ U : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        ‖(U : H)‖ ≤ C * ‖((ω : ℂ) * I) • (U : H) -
          S.toStronglyContinuousSemigroup.complexGenerator hS U‖) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable :=
  S.toStronglyContinuousSemigroup.isUniformlyExponentiallyStable_of_large_imag_resolvent_bound
    hS S.hasGrowthBound h_imag hR₀ hC hbound

/-- **Borichev–Tomilov bridge for contraction semigroups** from a large-`|ω|` imaginary-axis
resolvent bound. -/
theorem isPolynomiallyStableOfOrder_of_large_imag_resolvent_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear)
    {α : ℝ} (hα : 0 < α)
    (h_imag : ∀ ω : ℝ,
      (ω : ℂ) * I ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).continuousResolventSet)
    {R₀ C : ℝ} (hR₀ : 0 ≤ R₀) (hC : 0 < C)
    (hbound : ∀ ω : ℝ, R₀ ≤ |ω| →
      ∀ U : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain,
        ‖(U : H)‖ ≤ C * |ω| ^ (1 / α) * ‖((ω : ℂ) * I) • (U : H) -
          S.toStronglyContinuousSemigroup.complexGenerator hS U‖) :
    S.toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder α :=
  S.toStronglyContinuousSemigroup.isPolynomiallyStableOfOrder_of_large_imag_resolvent_bound
    hS S.hasGrowthBound hα h_imag hR₀ hC hbound

end StabilityBridges

end TauCeti.Semigroups.ContractionSemigroup

/-! ## Section 6: Positive Witness on `ℓ²(ℕ, ℂ)` (`eₙ ↦ -(n + 1) eₙ`) -/

namespace LinearPMap

section CompactResolventWitness

/-- The unbounded negative diagonal operator `eₙ ↦ -(n + 1) eₙ` on `ℓ²(ℕ, ℂ)`. -/
@[expose] def negSuccDiagOp : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain :=
    { carrier := {x : lp (fun _ : ℕ ↦ ℂ) 2 | Memℓp (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * x n) 2}
      zero_mem' := by
        change Memℓp (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * (0 : lp (fun _ : ℕ ↦ ℂ) 2) n) 2
        have h : (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * (0 : lp (fun _ : ℕ ↦ ℂ) 2) n) = 0 :=
          funext fun _ ↦ by simp
        exact h ▸ lp.memℓp (0 : lp (fun _ : ℕ ↦ ℂ) 2)
      add_mem' := fun {x y} hx hy ↦ by
        change Memℓp (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * (x + y) n) 2
        have hfun : (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * (x + y) n) =
            (fun n ↦ -((n + 1 : ℕ) : ℂ) * x n) + fun n ↦ -((n + 1 : ℕ) : ℂ) * y n :=
          funext fun n ↦ by simp [mul_add]
        exact hfun ▸ hx.add hy
      smul_mem' := fun c {x} hx ↦ by
        change Memℓp (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * (c • x) n) 2
        have hfun : (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * (c • x) n) =
            c • fun n ↦ -((n + 1 : ℕ) : ℂ) * x n :=
          funext fun n ↦ by simp [mul_left_comm]
        exact hfun ▸ hx.const_smul c }
  toFun :=
    { toFun := fun x ↦ ⟨fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * x.val n, x.property⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext n; exact mul_left_comm _ _ _ }

/-- Coordinatewise action of `negSuccDiagOp`. -/
@[simp, grind =]
theorem negSuccDiagOp_apply (x : negSuccDiagOp.domain) (n : ℕ) :
    negSuccDiagOp x n = -((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n :=
  rfl

private lemma single_mem_negSuccDiagOp_domain (n : ℕ) (a : ℂ) :
    lp.single (E := fun _ : ℕ ↦ ℂ) 2 n a ∈ negSuccDiagOp.domain := by
  change Memℓp (fun k : ℕ ↦ -((k + 1 : ℕ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n a k) 2
  have hfun : (fun k : ℕ ↦ -((k + 1 : ℕ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n a k) =
      fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (-((n + 1 : ℕ) : ℂ) * a) k := by
    funext k
    by_cases hkn : k = n
    · subst hkn; rw [lp.single_apply_self, lp.single_apply_self]
    · rw [lp.single_apply, lp.single_apply, Pi.single_eq_of_ne hkn, Pi.single_eq_of_ne hkn,
        mul_zero]
  rw [hfun]
  exact lp.memℓp _

/-- The domain of `negSuccDiagOp` is dense in `ℓ²(ℕ, ℂ)`. -/
theorem dense_negSuccDiagOp_domain :
    Dense (negSuccDiagOp.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  rw [dense_iff_closure_eq]
  refine Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ ?_
  have hsum : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (x n))
      atTop (𝓝 x) := lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
  exact mem_closure_of_tendsto hsum
    (Eventually.of_forall fun s ↦ negSuccDiagOp.domain.sum_mem fun n _ ↦
      single_mem_negSuccDiagOp_domain n (x n))

/-- Bounded sequence `n ↦ (iω + n + 1)⁻¹` in `ℓ^∞(ℕ, ℂ)` representing `R(iω, negSuccDiagOp)`. -/
@[expose] def negSuccDiagImagInvSeq (ω : ℝ) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n : ℕ ↦ (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹,
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      change ‖(((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹‖ ≤ 1
      rw [norm_inv]
      have hge : (1 : ℝ) ≤ ‖((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ)‖ := by
        have hre : (1 : ℝ) ≤ (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ)).re := by simp
        exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      exact inv_le_one_of_one_le₀ hge⟩⟩

/-- Coordinate formula for `negSuccDiagImagInvSeq`. -/
@[simp, grind =]
theorem negSuccDiagImagInvSeq_apply (ω : ℝ) (n : ℕ) :
    negSuccDiagImagInvSeq ω n = (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹ :=
  rfl

private lemma negSuccDiag_imag_sub_ne_zero (ω : ℝ) (n : ℕ) :
    ((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    natCast_re, zero_add, zero_re] at hre
  exact absurd hre (by positivity)

/-- On the entire imaginary axis `iℝ`, `negSuccDiagOp` has explicit diagonal resolvent
`lp.diagonalCLM (p := 2) (negSuccDiagImagInvSeq ω)`. -/
theorem negSuccDiagOp_isResolventAt_imag (ω : ℝ) :
    negSuccDiagOp.IsResolventAt ((ω : ℂ) * I)
      (lp.diagonalCLM (p := 2) (negSuccDiagImagInvSeq ω)) := by
  set R := lp.diagonalCLM (p := 2) (negSuccDiagImagInvSeq ω)
  have hmem : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, R y ∈ negSuccDiagOp.domain := fun y ↦ by
    change Memℓp (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * R y n) 2
    have hbd : Memℓp (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * (negSuccDiagImagInvSeq ω n)) ∞ := by
      refine memℓp_infty ⟨1 + |ω|, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hne := negSuccDiag_imag_sub_ne_zero ω n
      have hid : -((n + 1 : ℕ) : ℂ) * negSuccDiagImagInvSeq ω n =
          ((ω : ℂ) * I) * negSuccDiagImagInvSeq ω n - 1 := by
        rw [negSuccDiagImagInvSeq_apply]
        calc -((n + 1 : ℕ) : ℂ) * (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹
            = (((ω : ℂ) * I) - (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))) *
                (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹ := by ring
          _ = ((ω : ℂ) * I) * (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹ - 1 := by
              rw [sub_mul, mul_inv_cancel₀ hne]
      change ‖-((n + 1 : ℕ) : ℂ) * negSuccDiagImagInvSeq ω n‖ ≤ 1 + |ω|
      rw [hid]
      have hinv1 : ‖negSuccDiagImagInvSeq ω n‖ ≤ 1 := by
        rw [negSuccDiagImagInvSeq_apply, norm_inv]
        refine inv_le_one_of_one_le₀ ?_
        have hre : (1 : ℝ) ≤ (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ)).re := by simp
        exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      calc ‖((ω : ℂ) * I) * negSuccDiagImagInvSeq ω n - 1‖
          ≤ ‖((ω : ℂ) * I) * negSuccDiagImagInvSeq ω n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = |ω| * ‖negSuccDiagImagInvSeq ω n‖ + 1 := by simp
        _ ≤ |ω| * 1 + 1 := by gcongr
        _ = 1 + |ω| := by ring
    have hfun : (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ) * R y n) =
        fun n ↦ (lp.diagonalCLM (p := 2)
          ⟨fun n ↦ -((n + 1 : ℕ) : ℂ) * negSuccDiagImagInvSeq ω n, hbd⟩ y) n := by
      funext n
      simp [R, lp.diagonalCLM_apply, mul_assoc]
    rw [hfun]
    exact lp.memℓp _
  refine ⟨hmem, fun y ↦ ?_, fun x ↦ ?_⟩
  · ext n
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      negSuccDiagOp_apply, R, lp.diagonalCLM_apply, negSuccDiagImagInvSeq_apply]
    have heq : ((ω : ℂ) * I) * ((((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹ * y n) -
        -((n + 1 : ℕ) : ℂ) * ((((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹ * y n) =
        ((((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ)) * (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹) * y n := by
      ring
    rw [heq, mul_inv_cancel₀ (negSuccDiag_imag_sub_ne_zero ω n), one_mul]
  · ext n
    simp only [R, lp.diagonalCLM_apply, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, negSuccDiagOp_apply, negSuccDiagImagInvSeq_apply]
    have heq : (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹ *
        (((ω : ℂ) * I) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n -
          -((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n) =
        ((((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹ * (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))) *
          (x : lp (fun _ : ℕ ↦ ℂ) 2) n := by
      ring
    rw [heq, inv_mul_cancel₀ (negSuccDiag_imag_sub_ne_zero ω n), one_mul]

/-- Every imaginary-axis point `iω` lies in the resolvent set of `negSuccDiagOp`. -/
theorem imag_mem_resolventSet_negSuccDiagOp (ω : ℝ) :
    (ω : ℂ) * I ∈ negSuccDiagOp.continuousResolventSet :=
  (negSuccDiagOp_isResolventAt_imag ω).mem_continuousResolventSet

/-- Positive witness for `LinearPMap.HasCompactResolvent`: `negSuccDiagOp` on `ℓ²(ℕ, ℂ)` has
compact resolvent. -/
theorem hasCompactResolvent_negSuccDiagOp : negSuccDiagOp.HasCompactResolvent := by
  have h0 : (0 : ℂ) ∈ negSuccDiagOp.continuousResolventSet := by
    simpa only [Complex.ofReal_zero, zero_mul] using imag_mem_resolventSet_negSuccDiagOp 0
  have hR0 : negSuccDiagOp.resolvent 0 = lp.diagonalCLM (p := 2) (negSuccDiagImagInvSeq 0) := by
    simpa only [Complex.ofReal_zero, zero_mul] using
      LinearPMap.resolvent_eq_of_isResolventAt (negSuccDiagOp_isResolventAt_imag 0)
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent h0 ?_
  rw [hR0]
  refine lp.isCompactOperator_diagonalCLM (negSuccDiagImagInvSeq 0) ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖negSuccDiagImagInvSeq 0 n‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    funext n
    simp only [negSuccDiagImagInvSeq_apply, Complex.ofReal_zero, zero_mul, zero_add, norm_inv,
      Nat.cast_add, Nat.cast_one, one_div]
    rw [show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]]
  rw [hnorm]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The spectrum of `negSuccDiagOp` is purely point spectrum, equal to `{-1, -2, -3, …}`. -/
theorem spectrum_negSuccDiagOp :
    negSuccDiagOp.spectrum = Set.range (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ)) := by
  ext z
  rw [hasCompactResolvent_negSuccDiagOp.mem_spectrum_iff_exists_nonzero_apply_eq_smul]
  constructor
  · rintro ⟨w, hw0, hAw⟩
    have hex : ∃ n : ℕ, (w : lp (fun _ : ℕ ↦ ℂ) 2) n ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hw0 (lp.ext (funext hnot))
    obtain ⟨n, hn⟩ := hex
    have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f n) hAw
    rw [negSuccDiagOp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    exact ⟨n, mul_right_cancel₀ hn hcoord⟩
  · rintro ⟨n, rfl⟩
    refine ⟨⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ),
        single_mem_negSuccDiagOp_domain n 1⟩, ?_, ?_⟩
    · intro h0
      have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f n) h0
      simp only [lp.single_apply, Pi.single_eq_same, FunLike.coe_zero, Pi.zero_apply] at hcoord
      exact one_ne_zero hcoord
    · ext k
      rw [negSuccDiagOp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      change -((k + 1 : ℕ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) k =
        -((n + 1 : ℕ) : ℂ) * lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) k
      simp only [lp.single_apply]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn]

/-- Dissipativity inner-product estimate for `negSuccDiagOp`: `Re ⟪A x, x⟫_ℂ ≤ 0`. -/
theorem re_inner_negSuccDiagOp_le (x : negSuccDiagOp.domain) :
    (⟪negSuccDiagOp x, (x : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ).re ≤ 0 := by
  have hsum : Summable fun n : ℕ ↦
      ⟪negSuccDiagOp x n, (x : lp (fun _ : ℕ ↦ ℂ) 2) n⟫_ℂ :=
    lp.summable_inner (𝕜 := ℂ) (negSuccDiagOp x) (x : lp (fun _ : ℕ ↦ ℂ) 2)
  rw [lp.inner_eq_tsum, Complex.re_tsum hsum]
  refine tsum_nonpos fun n ↦ ?_
  rw [negSuccDiagOp_apply]
  set xn : ℂ := (x : lp (fun _ : ℕ ↦ ℂ) 2) n
  rw [neg_mul, inner_neg_left, Complex.neg_re, neg_nonpos, ← smul_eq_mul, inner_smul_left,
    Complex.conj_natCast, show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  positivity

/-- The complex-linear contraction semigroup on `ℓ²(ℕ, ℂ)` generated by `negSuccDiagOp`. -/
noncomputable def negSuccDiagSemigroup : ContractionSemigroup (lp (fun _ : ℕ ↦ ℂ) 2) :=
  contractionSemigroupOfReInnerNonpos re_inner_negSuccDiagOp_le
    (by simpa only [Complex.ofReal_zero, zero_mul] using imag_mem_resolventSet_negSuccDiagOp 0)
    dense_negSuccDiagOp_domain

/-- `negSuccDiagSemigroup` is uniformly exponentially stable, witnessed via our complex Hilbert
generation and Gearhart–Prüss large-frequency resolvent bridges. -/
theorem isUniformlyExponentiallyStable_negSuccDiagSemigroup :
    negSuccDiagSemigroup.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  have h0 : (0 : ℂ) ∈ negSuccDiagOp.continuousResolventSet := by
    simpa only [Complex.ofReal_zero, zero_mul] using imag_mem_resolventSet_negSuccDiagOp 0
  have hS : negSuccDiagSemigroup.toStronglyContinuousSemigroup.IsComplexLinear :=
    contractionSemigroupOfReInnerNonpos_isComplexLinear re_inner_negSuccDiagOp_le h0
      dense_negSuccDiagOp_domain
  have hcgen : negSuccDiagSemigroup.toStronglyContinuousSemigroup.complexGenerator hS =
      negSuccDiagOp :=
    contractionSemigroupOfReInnerNonpos_complexGenerator re_inner_negSuccDiagOp_le h0
      dense_negSuccDiagOp_domain
  refine negSuccDiagSemigroup.isUniformlyExponentiallyStable_of_large_imag_resolvent_bound hS
    (fun ω ↦ by rw [hcgen]; exact imag_mem_resolventSet_negSuccDiagOp ω)
    (R₀ := 0) (C := 1) le_rfl zero_lt_one fun ω _ U ↦ ?_
  rw [one_mul]
  have hres := negSuccDiagOp_isResolventAt_imag ω
  have hU_mem : (U : lp (fun _ : ℕ ↦ ℂ) 2) ∈ negSuccDiagOp.domain := by
    have hdom : (negSuccDiagSemigroup.toStronglyContinuousSemigroup.complexGenerator hS).domain =
        negSuccDiagOp.domain := by rw [hcgen]
    rw [← hdom]
    exact U.property
  have hU_eq : (U : lp (fun _ : ℕ ↦ ℂ) 2) =
      lp.diagonalCLM (p := 2) (negSuccDiagImagInvSeq ω)
        (((ω : ℂ) * I) • (U : lp (fun _ : ℕ ↦ ℂ) 2) -
          negSuccDiagOp ⟨(U : lp (fun _ : ℕ ↦ ℂ) 2), hU_mem⟩) := by
    simpa only using (hres.apply_smul_sub ⟨(U : lp (fun _ : ℕ ↦ ℂ) 2), hU_mem⟩).symm
  have hOp_norm : ‖lp.diagonalCLM (p := 2) (negSuccDiagImagInvSeq ω)‖ ≤ 1 := by
    rw [lp.norm_diagonalCLM]
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    change ‖(((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ))⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by
      have hre : (1 : ℝ) ≤ (((ω : ℂ) * I) + ((n + 1 : ℕ) : ℂ)).re := by simp
      exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  have hcgen_val : (negSuccDiagSemigroup.toStronglyContinuousSemigroup.complexGenerator hS) U =
      negSuccDiagOp ⟨(U : lp (fun _ : ℕ ↦ ℂ) 2), hU_mem⟩ :=
    LinearPMap.congr_fun hcgen U.property hU_mem
  rw [hcgen_val]
  calc ‖(U : lp (fun _ : ℕ ↦ ℂ) 2)‖
      = ‖lp.diagonalCLM (p := 2) (negSuccDiagImagInvSeq ω)
          (((ω : ℂ) * I) • (U : lp (fun _ : ℕ ↦ ℂ) 2) -
            negSuccDiagOp ⟨(U : lp (fun _ : ℕ ↦ ℂ) 2), hU_mem⟩)‖ := by
          conv_lhs => rw [hU_eq]
    _ ≤ ‖lp.diagonalCLM (p := 2) (negSuccDiagImagInvSeq ω)‖ *
          ‖((ω : ℂ) * I) • (U : lp (fun _ : ℕ ↦ ℂ) 2) -
            negSuccDiagOp ⟨(U : lp (fun _ : ℕ ↦ ℂ) 2), hU_mem⟩‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖((ω : ℂ) * I) • (U : lp (fun _ : ℕ ↦ ℂ) 2) -
          negSuccDiagOp ⟨(U : lp (fun _ : ℕ ↦ ℂ) 2), hU_mem⟩‖ :=
        mul_le_mul_of_nonneg_right hOp_norm (norm_nonneg _)
    _ = ‖((ω : ℂ) * I) • (U : lp (fun _ : ℕ ↦ ℂ) 2) -
          negSuccDiagOp ⟨(U : lp (fun _ : ℕ ↦ ℂ) 2), hU_mem⟩‖ := one_mul _

end CompactResolventWitness

end LinearPMap

end
