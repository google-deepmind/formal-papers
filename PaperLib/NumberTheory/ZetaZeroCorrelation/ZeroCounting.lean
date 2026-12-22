/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBounds
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Zero-Counting Functions and Multiplicity Symmetries for the Riemann Zeta Function

This module defines the finite sets of critical-strip zeros of `riemannZeta` up to height `T`,
their analytic multiplicities, the logarithmic density scale `L(T) = log T / (2 * π)`, and the
unconditional zero-counting and pair-correlation counting functions used in the Gallagher–Mueller
method without assuming the Riemann Hypothesis. It bridges `zeroCount` unconditionally to the
completed-zeta zero count `ExplicitPrimeAbundancy.zetaZeroCount` and establishes the standard Lean
axioms
Riemann–von Mangoldt asymptotic `N(T) ~ T L(T)`, the uniform unit-interval bound
`N(T + 1) - N(T) = O(L(T))`, and asymptotic 100% simplicity and critical-line concentration from
essential simplicity.

## Main declarations

* `RiemannZeta.PairCorrelation.zetaZerosIoc`: the finite set of zeros `ρ` of `riemannZeta` with
  `0 < ρ.im ≤ T`.
* `RiemannZeta.PairCorrelation.zeroMultiplicity`: analytic vanishing order of `riemannZeta` at `ρ`.
* `RiemannZeta.PairCorrelation.analyticOrderAt_riemannZeta_ne_top`: `riemannZeta` has finite
  vanishing order at every `s ≠ 1`.
* `RiemannZeta.PairCorrelation.zeroMultiplicity_conj`,
  `RiemannZeta.PairCorrelation.one_sub_conj_re_mem_Ioo`,
  `RiemannZeta.PairCorrelation.one_sub_conj_eq_self_iff`,
  `RiemannZeta.PairCorrelation.riemannZeta_one_sub_conj_eq_zero_iff`,
  `RiemannZeta.PairCorrelation.zeroMultiplicity_one_sub_conj_of_re_mem_Ioo`,
  `RiemannZeta.PairCorrelation.one_sub_conj_mem_zetaZerosIoc`,
  `RiemannZeta.PairCorrelation.zeroMultiplicity_one_sub_conj`,
  `RiemannZeta.PairCorrelation.filter_one_sub_conj_eq_self_zetaZerosIoc`: conjugation and
  critical-line reflection symmetries of zeros, multiplicities, and fixed-point loci.
* `RiemannZeta.PairCorrelation.zetaEntireCompletion_eq_zero_iff`,
  `RiemannZeta.PairCorrelation.analyticOrderNatAt_zetaEntireCompletion_eq_zeroMultiplicity`:
  characterization of zeros of `zetaEntireCompletion` and agreement of vanishing multiplicities on
  the open critical strip `0 < Re s < 1`.
* `RiemannZeta.PairCorrelation.logScale`: the logarithmic density scale `L(T) = log T / (2 * π)`.
* `RiemannZeta.PairCorrelation.zeroCount`, `RiemannZeta.PairCorrelation.zeroCountStar`,
  `RiemannZeta.PairCorrelation.zeroCountOffLineStar`,
  `RiemannZeta.PairCorrelation.zeroCountCritical`, `RiemannZeta.PairCorrelation.zeroCountSimple`,
  `RiemannZeta.PairCorrelation.zeroCountSimpleCritical`,
  `RiemannZeta.PairCorrelation.zeroCountSameHeight`, `RiemannZeta.PairCorrelation.pairCount`,
  `RiemannZeta.PairCorrelation.secondMomentSum`: zero-counting, pair-counting, and short-interval
  second-moment sums counted with multiplicity.
* `RiemannZeta.PairCorrelation.zeroCount_eq_explicitPrimeAbundancy`,
  `RiemannZeta.PairCorrelation.finite_support_zetaEntireCompletion_abs_im_le`,
  `RiemannZeta.PairCorrelation.zeroCount_eq_half_finsum_zetaEntireCompletion`: exact completed-zeta
  and symmetric strip representations of `zeroCount T`.
* `RiemannZeta.PairCorrelation.abs_zeroCount_sub_main_le`,
  `RiemannZeta.PairCorrelation.zeroCount_sub_main_isBigO_log`,
  `RiemannZeta.PairCorrelation.zeroCount_isEquivalent_mul_logScale`,
  `RiemannZeta.PairCorrelation.exists_zeroCount_unit_diff_le_logScale`,
  `RiemannZeta.PairCorrelation.exists_zeroCount_unit_diff_le_log`,
  `RiemannZeta.PairCorrelation.zeroCount_unit_diff_isBigO_logScale`,
  `RiemannZeta.PairCorrelation.zeroCount_unit_diff_isBigO_log`,
  `RiemannZeta.PairCorrelation.eventually_zeroCount_pos`: unconditional Riemann–von Mangoldt
  asymptotics, uniform `T ≥ 2` unit-interval bounds, and eventual strict positivity `0 < N(T)`.
* `RiemannZeta.PairCorrelation.zeroCountStar_add_offLineStar_le_sameHeight`,
  `RiemannZeta.PairCorrelation.two_mul_zeroCount_sub_sameHeight_le_simpleCritical`,
  `RiemannZeta.PairCorrelation.sameHeight_add_two_mul_pairCount_eq`,
  `RiemannZeta.PairCorrelation.tendsto_simpleCritical_div_of_sameHeight_equiv`,
  `RiemannZeta.PairCorrelation.tendsto_simple_div_of_sameHeight_equiv`,
  `RiemannZeta.PairCorrelation.tendsto_critical_div_of_sameHeight_equiv`: unconditional algebraic
  and symmetry inequalities and asymptotic 100% density of simple critical-line zeros under
  essential simplicity `N^⊛(T) ~ T L(T)`.
-/

public section

open Filter Topology Asymptotics

namespace RiemannZeta.PairCorrelation

/-! ## Critical-Strip Zeros and Multiplicity -/

private lemma re_pos_of_riemannZeta_eq_zero_of_im_pos {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (him : 0 < ρ.im) : 0 < ρ.re := by
  by_contra! hre
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hre).mp hζ
  have him0 : ρ.im = 0 := by simp [hn]
  linarith

private lemma re_lt_one_of_riemannZeta_eq_zero {ρ : ℂ} (hζ : riemannZeta ρ = 0) : ρ.re < 1 := by
  by_contra! hre
  exact riemannZeta_ne_zero_of_one_le_re hre hζ

private lemma finite_zetaZerosIoc (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + max T 0)).inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨hζ, him_pos, him_le⟩
  refine ⟨?_, hζ⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre_pos : 0 < ρ.re := re_pos_of_riemannZeta_eq_zero_of_im_pos hζ him_pos
  have hre_lt : ρ.re < 1 := re_lt_one_of_riemannZeta_eq_zero hζ
  have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
  rw [abs_of_pos hre_pos, abs_of_pos him_pos] at hnorm
  linarith [le_max_left T 0]

/-- The finite set of zeros `ρ` of `riemannZeta` with imaginary part in `(0, T]`. -/
noncomputable def zetaZerosIoc (T : ℝ) : Finset ℂ := (finite_zetaZerosIoc T).toFinset

/-- Membership characterization for `zetaZerosIoc`. -/
@[simp, grind =]
theorem mem_zetaZerosIoc {T : ℝ} {ρ : ℂ} :
    ρ ∈ zetaZerosIoc T ↔ riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T := by
  simp [zetaZerosIoc]

/-- There are no zeros of `riemannZeta` with imaginary part in `(0, T]` when `T ≤ 0`. -/
theorem zetaZerosIoc_eq_empty_of_nonpos {T : ℝ} (hT : T ≤ 0) : zetaZerosIoc T = ∅ := by
  ext ρ
  simp only [mem_zetaZerosIoc, Finset.notMem_empty, iff_false, not_and]
  intro _ him_pos
  linarith

/-- The finite set of zeros `zetaZerosIoc T` is monotone in `T`. -/
theorem zetaZerosIoc_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : zetaZerosIoc T₁ ⊆ zetaZerosIoc T₂ := by
  intro ρ hρ
  rw [mem_zetaZerosIoc] at hρ ⊢
  exact ⟨hρ.1, hρ.2.1, hρ.2.2.trans h⟩

/-- Every zero in `zetaZerosIoc T` lies strictly to the right of `Re s = 0`. -/
theorem re_pos_of_mem_zetaZerosIoc {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc T) : 0 < ρ.re :=
  re_pos_of_riemannZeta_eq_zero_of_im_pos (mem_zetaZerosIoc.mp hρ).1 (mem_zetaZerosIoc.mp hρ).2.1

/-- Every zero in `zetaZerosIoc T` lies strictly to the left of `Re s = 1`. -/
theorem re_lt_one_of_mem_zetaZerosIoc {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc T) : ρ.re < 1 :=
  re_lt_one_of_riemannZeta_eq_zero (mem_zetaZerosIoc.mp hρ).1

/-- Every zero in `zetaZerosIoc T` is distinct from the pole `s = 1`. -/
theorem ne_one_of_mem_zetaZerosIoc {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc T) : ρ ≠ 1 := by
  intro h
  have hlt := re_lt_one_of_mem_zetaZerosIoc hρ
  simp [h] at hlt

/-- The vanishing multiplicity of `riemannZeta` at `ρ`, given by `analyticOrderNatAt`. -/
noncomputable def zeroMultiplicity (ρ : ℂ) : ℕ := analyticOrderNatAt riemannZeta ρ

/-- Definitional unfolding of `zeroMultiplicity`. -/
theorem zeroMultiplicity_def (ρ : ℂ) :
    zeroMultiplicity ρ = analyticOrderNatAt riemannZeta ρ := by rfl

/-- `riemannZeta` is complex-analytic at every zero in `zetaZerosIoc T`. -/
theorem analyticAt_riemannZeta_of_mem {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc T) :
    AnalyticAt ℂ riemannZeta ρ :=
  analyticOn_riemannZeta ρ (ne_one_of_mem_zetaZerosIoc hρ)

/-- `riemannZeta` does not vanish identically near any point `s ≠ 1`. -/
theorem analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have h2_ord : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
    have hnz : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
    rw [(analyticOn_riemannZeta 2 h2).analyticOrderAt_eq_zero.mpr hnz]
    exact ENat.zero_ne_top
  exact analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected h2 hs h2_ord

/-- Every zero in `zetaZerosIoc T` has strictly positive multiplicity. -/
theorem zeroMultiplicity_pos_of_mem {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc T) :
    0 < zeroMultiplicity ρ := by
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 :=
    (analyticAt_riemannZeta_of_mem hρ).analyticOrderAt_ne_zero.mpr (mem_zetaZerosIoc.mp hρ).1
  have hnetop : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    analyticOrderAt_riemannZeta_ne_top (ne_one_of_mem_zetaZerosIoc hρ)
  rw [zeroMultiplicity_def]
  refine Nat.pos_of_ne_zero fun h0 ↦ hne0 ?_
  rw [← Nat.cast_analyticOrderNatAt hnetop, h0, Nat.cast_zero]

/-- Every zero in `zetaZerosIoc T` has multiplicity at least `1`. -/
theorem one_le_zeroMultiplicity_of_mem {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc T) :
    1 ≤ zeroMultiplicity ρ :=
  zeroMultiplicity_pos_of_mem hρ

/-! ## Conjugation, Functional-Equation Symmetry, and Entire-Completion Multiplicity -/

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) :
    AnalyticAt ℂ (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ z₀) := by
  obtain ⟨U, hU_an, hU_open, hz₀⟩ := eventually_nhds_iff.mp hf.eventually_analyticAt
  have hV_open : IsOpen ((starRingEnd ℂ) ⁻¹' U) := hU_open.preimage Complex.continuous_conj
  have hV_mem : starRingEnd ℂ z₀ ∈ (starRingEnd ℂ) ⁻¹' U := by simpa using hz₀
  have hdiff : DifferentiableOn ℂ (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w)))
      ((starRingEnd ℂ) ⁻¹' U) := fun w hw ↦
    (differentiableAt_conj_conj_iff.mpr (hU_an _ hw).differentiableAt).differentiableWithinAt
  exact hdiff.analyticAt (hV_open.mem_nhds hV_mem)

private lemma analyticOrderAt_conj_conj {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hfin : analyticOrderAt f z₀ ≠ ⊤) :
    analyticOrderAt (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ z₀) =
      analyticOrderAt f z₀ := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn]
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hn.symm
  refine (analyticAt_conj_conj hf).analyticOrderAt_eq_natCast.mpr
    ⟨fun w ↦ starRingEnd ℂ (g (starRingEnd ℂ w)), analyticAt_conj_conj hg, by simpa using hg0, ?_⟩
  have hcont : Filter.Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ z₀)) (𝓝 z₀) := by
    simpa using (Complex.continuous_conj.continuousAt (x := starRingEnd ℂ z₀)).tendsto
  filter_upwards [hcont.eventually hfg] with w hw
  simpa [smul_eq_mul, map_mul, map_pow, map_sub] using congrArg (starRingEnd ℂ) hw

/-- Complex conjugation preserves the vanishing multiplicity of `riemannZeta` away from `s = 1`. -/
theorem zeroMultiplicity_conj {s : ℂ} (hs : s ≠ 1) :
    zeroMultiplicity (starRingEnd ℂ s) = zeroMultiplicity s := by
  have hfun : (fun w ↦ starRingEnd ℂ (riemannZeta (starRingEnd ℂ w))) = riemannZeta := by
    ext w; rw [_root_.riemannZeta_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hord := analyticOrderAt_conj_conj (analyticOn_riemannZeta s hs)
    (analyticOrderAt_riemannZeta_ne_top hs)
  rw [hfun] at hord
  simp [zeroMultiplicity_def, analyticOrderNatAt, hord]

/-- Critical-line reflection `s ↦ 1 - conj s` preserves the open critical strip `0 < Re s < 1`
while fixing `Im (1 - conj s) = Im s`. -/
theorem one_sub_conj_re_mem_Ioo {s : ℂ} (hre0 : 0 < s.re) (hre1 : s.re < 1) :
    0 < (1 - starRingEnd ℂ s).re ∧ (1 - starRingEnd ℂ s).re < 1 ∧
      (1 - starRingEnd ℂ s).im = s.im := by
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re,
    Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
  exact ⟨by linarith, by linarith, trivial⟩

/-- The fixed points of `s ↦ 1 - conj s` in `ℂ` are precisely the points on `Re s = 1 / 2`. -/
theorem one_sub_conj_eq_self_iff {s : ℂ} :
    1 - starRingEnd ℂ s = s ↔ s.re = 1 / 2 := by
  rw [Complex.ext_iff]
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re,
    Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg, and_true]
  constructor <;> intro h <;> linarith

/-- On the open critical strip `0 < Re s < 1`, `riemannZeta (1 - conj s) = 0 ↔ riemannZeta s = 0`.
-/
theorem riemannZeta_one_sub_conj_eq_zero_iff {s : ℂ} (hre0 : 0 < s.re) (hre1 : s.re < 1) :
    riemannZeta (1 - starRingEnd ℂ s) = 0 ↔ riemannZeta s = 0 := by
  have himp : ∀ {z : ℂ}, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
      riemannZeta (1 - starRingEnd ℂ z) = 0 := fun {z} hz0 hz1 hζ ↦ by
    have hz_ne0 : z ≠ 0 := fun h ↦ by simp [h] at hz0
    have h1_re : 0 < (1 - starRingEnd ℂ z).re := by simp [hz1]
    have h1_ne0 : 1 - starRingEnd ℂ z ≠ 0 := fun h ↦ by simp [h] at h1_re
    have hΛ : completedRiemannZeta z = 0 := by
      have hdef := riemannZeta_def_of_ne_zero hz_ne0
      rw [hζ] at hdef
      exact (div_eq_zero_iff.mp hdef.symm).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hz0)
    rw [riemannZeta_def_of_ne_zero h1_ne0, completedRiemannZeta_one_sub,
      completedRiemannZeta_conj, hΛ, map_zero, zero_div]
  refine ⟨fun h ↦ ?_, himp hre0 hre1⟩
  obtain ⟨h1_pos, h1_lt, _⟩ := one_sub_conj_re_mem_Ioo hre0 hre1
  have h2 := himp h1_pos h1_lt h
  rwa [map_sub, map_one, Complex.conj_conj, sub_sub_cancel] at h2

/-- If `ρ` is a critical-strip zero with `0 < ρ.im ≤ T`, then so is its critical-line reflection
`1 - conj ρ`. -/
theorem one_sub_conj_mem_zetaZerosIoc {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc T) :
    1 - starRingEnd ℂ ρ ∈ zetaZerosIoc T := by
  have hre_pos : 0 < ρ.re := re_pos_of_mem_zetaZerosIoc hρ
  have hre_lt : ρ.re < 1 := re_lt_one_of_mem_zetaZerosIoc hρ
  obtain ⟨hζ, him0, himT⟩ := mem_zetaZerosIoc.mp hρ
  exact mem_zetaZerosIoc.mpr ⟨(riemannZeta_one_sub_conj_eq_zero_iff hre_pos hre_lt).mpr hζ,
    by simpa using him0, by simpa using himT⟩

/-- Within `zetaZerosIoc T`, the fixed points of `ρ ↦ 1 - conj ρ` are precisely the critical-line
zeros `Re ρ = 1 / 2`. -/
theorem filter_one_sub_conj_eq_self_zetaZerosIoc (T : ℝ) :
    (zetaZerosIoc T).filter (fun ρ ↦ 1 - starRingEnd ℂ ρ = ρ) =
      (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2) := by
  ext ρ
  simp [one_sub_conj_eq_self_iff]

private lemma analyticAt_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    AnalyticAt ℂ completedRiemannZeta s := by
  have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite {0, 1}).isClosed.isOpen_compl
  have hsU : s ∈ ({0, 1}ᶜ : Set ℂ) := by simp [hs0, hs1]
  have hdiff : DifferentiableOn ℂ completedRiemannZeta ({0, 1}ᶜ : Set ℂ) := fun z hz ↦ by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    exact (differentiableAt_completedZeta hz.1 hz.2).differentiableWithinAt
  exact hdiff.analyticAt (hU.mem_nhds hsU)

private lemma analyticOrderAt_riemannZeta_eq_completed {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) :
    analyticOrderAt riemannZeta s = analyticOrderAt completedRiemannZeta s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hre
  have hcomp_an : AnalyticAt ℂ completedRiemannZeta s := analyticAt_completedRiemannZeta hs0 hs1
  have hgam_an : AnalyticAt ℂ (fun z ↦ (Complex.Gammaℝ z)⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv.analyticAt s
  have hgam_ord : analyticOrderAt (fun z ↦ (Complex.Gammaℝ z)⁻¹) s = 0 :=
    hgam_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hre))
  have heq : riemannZeta =ᶠ[𝓝 s] fun z ↦ completedRiemannZeta z * (Complex.Gammaℝ z)⁻¹ := by
    filter_upwards [eventually_ne_nhds hs0] with z hz
    rw [riemannZeta_def_of_ne_zero hz, div_eq_mul_inv]
  rw [analyticOrderAt_congr heq, show (fun z ↦ completedRiemannZeta z * (Complex.Gammaℝ z)⁻¹) =
    completedRiemannZeta * fun z ↦ (Complex.Gammaℝ z)⁻¹ from rfl,
    analyticOrderAt_mul hcomp_an hgam_an, hgam_ord, add_zero]

/-- A complex number `s` is a zero of `TauCeti.LFunctions.zetaEntireCompletion` if and only if it
lies in the open critical strip `0 < Re s < 1` and satisfies `riemannZeta s = 0`. -/
theorem zetaEntireCompletion_eq_zero_iff {s : ℂ} :
    TauCeti.LFunctions.zetaEntireCompletion s = 0 ↔
      0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 :=
  ⟨ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero, fun ⟨h0, _, hζ⟩ ↦
    ExplicitPrimeAbundancy.zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero hζ h0⟩

/-- On the open critical strip `0 < Re s < 1`, the analytic vanishing multiplicity of the entire
completion `TauCeti.LFunctions.zetaEntireCompletion` coincides with `zeroMultiplicity s`. -/
theorem analyticOrderNatAt_zetaEntireCompletion_eq_zeroMultiplicity {s : ℂ}
    (hre0 : 0 < s.re) (hre1 : s.re < 1) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion s = zeroMultiplicity s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hre0
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hre1
  have hp_an : AnalyticAt ℂ (fun z : ℂ ↦ z * (z - 1)) s :=
    analyticAt_id.mul (analyticAt_id.sub analyticAt_const)
  have hp_ord : analyticOrderAt (fun z : ℂ ↦ z * (z - 1)) s = 0 :=
    hp_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
  have hcomp_an : AnalyticAt ℂ completedRiemannZeta s := analyticAt_completedRiemannZeta hs0 hs1
  have heq : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 s]
      fun z : ℂ ↦ (z * (z - 1)) * completedRiemannZeta z := by
    filter_upwards [eventually_ne_nhds hs0, eventually_ne_nhds hs1] with z hz0 hz1
    exact TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1
  have hord : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion s =
      analyticOrderAt riemannZeta s := by
    rw [analyticOrderAt_congr heq,
      show (fun z : ℂ ↦ (z * (z - 1)) * completedRiemannZeta z) =
        (fun z : ℂ ↦ z * (z - 1)) * completedRiemannZeta from rfl,
      analyticOrderAt_mul hp_an hcomp_an, hp_ord, zero_add,
      analyticOrderAt_riemannZeta_eq_completed hre0 hs1]
  rw [zeroMultiplicity_def]
  simp only [analyticOrderNatAt, hord]

/-- For every `s` in the open critical strip `0 < Re s < 1`, critical-line reflection `1 - conj s`
preserves `zeroMultiplicity`. -/
theorem zeroMultiplicity_one_sub_conj_of_re_mem_Ioo {s : ℂ} (hre0 : 0 < s.re) (hre1 : s.re < 1) :
    zeroMultiplicity (1 - starRingEnd ℂ s) = zeroMultiplicity s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hre1
  obtain ⟨h1_re, h1_lt, _⟩ := one_sub_conj_re_mem_Ioo hre0 hre1
  have h1_ne1 : 1 - starRingEnd ℂ s ≠ 1 := fun h ↦ by simp [h] at h1_lt
  have hconj_re : 0 < (starRingEnd ℂ s).re := by simpa using hre0
  have hconj_ne1 : starRingEnd ℂ s ≠ 1 := fun h ↦ by
    have hre_eq : (starRingEnd ℂ s).re = 1 := by simp [h]
    simp only [Complex.conj_re] at hre_eq; linarith
  have hcomp_one_sub :
      analyticOrderAt completedRiemannZeta (1 - starRingEnd ℂ s) =
        analyticOrderAt completedRiemannZeta (starRingEnd ℂ s) := by
    have hfun : completedRiemannZeta = completedRiemannZeta ∘ fun z : ℂ ↦ 1 - z := by
      ext z; exact (completedRiemannZeta_one_sub z).symm
    have hderiv : deriv (fun z : ℂ ↦ (1 : ℂ) - z) (1 - starRingEnd ℂ s) ≠ 0 := by
      have hd : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) - z) (-1) (1 - starRingEnd ℂ s) :=
        (hasDerivAt_id (1 - starRingEnd ℂ s)).const_sub (1 : ℂ)
      rw [hd.deriv]; norm_num
    have hstep := analyticOrderAt_comp_of_deriv_ne_zero (f := completedRiemannZeta)
      (g := fun z : ℂ ↦ (1 : ℂ) - z) (z₀ := 1 - starRingEnd ℂ s) (by fun_prop) hderiv
    rw [← hfun] at hstep
    simpa [sub_sub_cancel] using hstep
  have hζ_conj :
      analyticOrderAt riemannZeta (starRingEnd ℂ s) = analyticOrderAt riemannZeta s := by
    have hfun : (fun w ↦ starRingEnd ℂ (riemannZeta (starRingEnd ℂ w))) = riemannZeta := by
      ext w; rw [_root_.riemannZeta_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hord := analyticOrderAt_conj_conj (analyticOn_riemannZeta s hs1)
      (analyticOrderAt_riemannZeta_ne_top hs1)
    rwa [hfun] at hord
  have hord_eq :
      analyticOrderAt riemannZeta (1 - starRingEnd ℂ s) = analyticOrderAt riemannZeta s := by
    rw [analyticOrderAt_riemannZeta_eq_completed h1_re h1_ne1, hcomp_one_sub,
      ← analyticOrderAt_riemannZeta_eq_completed hconj_re hconj_ne1, hζ_conj]
  simp [zeroMultiplicity_def, analyticOrderNatAt, hord_eq]

/-- The critical-line reflection `1 - conj ρ` of a zero `ρ ∈ zetaZerosIoc T` has the same
multiplicity as `ρ`. -/
theorem zeroMultiplicity_one_sub_conj {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaZerosIoc T) :
    zeroMultiplicity (1 - starRingEnd ℂ ρ) = zeroMultiplicity ρ :=
  zeroMultiplicity_one_sub_conj_of_re_mem_Ioo
    (re_pos_of_mem_zetaZerosIoc hρ) (re_lt_one_of_mem_zetaZerosIoc hρ)

/-! ## Logarithmic Density Scale `L(T)` -/

/-- The logarithmic zero-density scale `L(T) = log T / (2 * π)`. -/
noncomputable def logScale (T : ℝ) : ℝ := Real.log T / (2 * Real.pi)

/-- Definitional unfolding of `logScale`. -/
theorem logScale_def (T : ℝ) : logScale T = Real.log T / (2 * Real.pi) := by rfl

/-- `logScale T > 0` for `T > 1`. -/
theorem logScale_pos {T : ℝ} (hT : 1 < T) : 0 < logScale T :=
  div_pos (Real.log_pos hT) (by positivity)

/-- `logScale T ≥ 0` for `T ≥ 1`. -/
theorem logScale_nonneg {T : ℝ} (hT : 1 ≤ T) : 0 ≤ logScale T :=
  div_nonneg (Real.log_nonneg hT) (by positivity)

/-- `logScale` is monotone on `(0, ∞)`. -/
theorem logScale_mono {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h : T₁ ≤ T₂) : logScale T₁ ≤ logScale T₂ :=
  div_le_div_of_nonneg_right (Real.log_le_log h₁ h) (by positivity)

/-- `logScale T → +∞` as `T → +∞`. -/
theorem tendsto_logScale_atTop : Tendsto logScale atTop atTop :=
  Real.tendsto_log_atTop.atTop_div_const (by positivity)

/-- `T * logScale T → +∞` as `T → +∞`. -/
theorem tendsto_mul_logScale_atTop : Tendsto (fun T ↦ T * logScale T) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_logScale_atTop

/-! ## Zero-Counting and Pair-Correlation Functions -/

/-- The zero-counting function `N(T)`, counting zeros of `riemannZeta` with `0 < Im ρ ≤ T`
weighted by multiplicity. -/
noncomputable def zeroCount (T : ℝ) : ℝ := ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℝ)

/-- Definitional unfolding of `zeroCount`. -/
theorem zeroCount_def (T : ℝ) :
    zeroCount T = ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℝ) := by rfl

/-- Exact agreement between `zeroCount T` and the completed-zeta zero count
`ExplicitPrimeAbundancy.zetaZeroCount T`. -/
theorem zeroCount_eq_explicitPrimeAbundancy (T : ℝ) :
    zeroCount T = (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) := by
  rw [zeroCount_def, ExplicitPrimeAbundancy.zetaZeroCount_eq]
  have hsupp : (Function.support fun ρ : ℂ ↦
      if 0 < ρ.im ∧ ρ.im ≤ T then
        analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ
      else 0) ⊆ (zetaZerosIoc T : Set ℂ) := by
    intro ρ hρ
    simp only [Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with hcond
    · have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 :=
        apply_eq_zero_of_analyticOrderNatAt_ne_zero hρ
      obtain ⟨_, _, hζ0⟩ := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξ0
      exact Finset.mem_coe.mpr (mem_zetaZerosIoc.mpr ⟨hζ0, hcond.1, hcond.2⟩)
    · exact (hρ rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hcond : 0 < ρ.im ∧ ρ.im ≤ T := (mem_zetaZerosIoc.mp hρ).2
  simp only [hcond, and_self, ↓reduceIte,
    analyticOrderNatAt_zetaEntireCompletion_eq_zeroMultiplicity
      (re_pos_of_mem_zetaZerosIoc hρ) (re_lt_one_of_mem_zetaZerosIoc hρ)]

/-- Finiteness of the support of the symmetric strip multiplicity integrand `|Im ρ| ≤ T` for
`TauCeti.LFunctions.zetaEntireCompletion`. -/
theorem finite_support_zetaEntireCompletion_abs_im_le (T : ℝ) :
    (Function.support fun ρ : ℂ ↦
      if |ρ.im| ≤ T then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
      else 0).Finite := by
  refine (ExplicitPrimeAbundancy.finite_zeros_zetaEntireCompletion_strip T).subset ?_
  intro ρ hρ
  simp only [Function.mem_support, ne_eq] at hρ
  split_ifs at hρ with him
  · exact ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.cast_ne_zero.mp hρ), him⟩
  · exact (hρ rfl).elim

/-- Symmetric completed-zeta strip representation of `zeroCount T`:
`N(T) = (1 / 2) * ∑_{|Im ρ| ≤ T} ord_ρ(ξ)`. -/
theorem zeroCount_eq_half_finsum_zetaEntireCompletion (T : ℝ) :
    zeroCount T =
      (1 / 2 : ℝ) * ∑ᶠ ρ : ℂ,
        if |ρ.im| ≤ T then
          (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
        else 0 := by
  set U : Finset ℂ := zetaZerosIoc T ∪ (zetaZerosIoc T).image (starRingEnd ℂ)
  have hdisj : Disjoint (zetaZerosIoc T) ((zetaZerosIoc T).image (starRingEnd ℂ)) := by
    rw [Finset.disjoint_left]
    intro ρ hρ hmem
    obtain ⟨ρ', hρ', rfl⟩ := Finset.mem_image.mp hmem
    have hpos := (mem_zetaZerosIoc.mp hρ).2.1
    have hpos' := (mem_zetaZerosIoc.mp hρ').2.1
    simp only [Complex.conj_im] at hpos
    linarith
  have hsupp : (Function.support fun ρ : ℂ ↦
      if |ρ.im| ≤ T then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
      else 0) ⊆ (U : Set ℂ) := by
    intro ρ hρ
    simp only [Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with him
    · have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 :=
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.cast_ne_zero.mp hρ)
      obtain ⟨hre0, hre1, hζ0⟩ := zetaEntireCompletion_eq_zero_iff.mp hξ0
      have him_ne : ρ.im ≠ 0 := fun him0 ↦ by
        let _ := Complex.partialOrder
        have hsr : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [him0])
        exact (TauCeti.riemannZeta_lt_zero hre0 hre1).ne (hsr ▸ hζ0)
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · have hconj_mem : starRingEnd ℂ ρ ∈ zetaZerosIoc T := by
          refine mem_zetaZerosIoc.mpr ⟨?_, ?_, ?_⟩
          · rw [_root_.riemannZeta_conj, hζ0, map_zero]
          · simp only [Complex.conj_im]; linarith
          · rw [abs_of_neg hneg] at him; simp only [Complex.conj_im]; exact him
        exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨starRingEnd ℂ ρ, hconj_mem, Complex.conj_conj ρ⟩))
      · rw [abs_of_pos hpos] at him
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (mem_zetaZerosIoc.mpr ⟨hζ0, hpos, him⟩))
    · exact (hρ rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_union hdisj]
  have hsum_pos : (∑ ρ ∈ zetaZerosIoc T,
      if |ρ.im| ≤ T then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
      else 0) = zeroCount T := by
    rw [zeroCount_def]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    obtain ⟨_, hpos, hle⟩ := mem_zetaZerosIoc.mp hρ
    have habs : |ρ.im| ≤ T := (abs_of_pos hpos).trans_le hle
    simp only [habs, ↓reduceIte,
      analyticOrderNatAt_zetaEntireCompletion_eq_zeroMultiplicity
        (re_pos_of_mem_zetaZerosIoc hρ) (re_lt_one_of_mem_zetaZerosIoc hρ)]
  have hsum_neg : (∑ ρ ∈ (zetaZerosIoc T).image (starRingEnd ℂ),
      if |ρ.im| ≤ T then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ)
      else 0) = zeroCount T := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ RingHom.injective (starRingEnd ℂ) h), zeroCount_def]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    obtain ⟨_, hpos, hle⟩ := mem_zetaZerosIoc.mp hρ
    have habs : |(starRingEnd ℂ ρ).im| ≤ T := by
      simp only [Complex.conj_im, abs_neg, abs_of_pos hpos]; exact hle
    have hre0 : 0 < (starRingEnd ℂ ρ).re := by simpa using re_pos_of_mem_zetaZerosIoc hρ
    have hre1 : (starRingEnd ℂ ρ).re < 1 := by simpa using re_lt_one_of_mem_zetaZerosIoc hρ
    simp only [habs, ↓reduceIte,
      analyticOrderNatAt_zetaEntireCompletion_eq_zeroMultiplicity hre0 hre1,
      zeroMultiplicity_conj (ne_one_of_mem_zetaZerosIoc hρ)]
  rw [hsum_pos, hsum_neg]
  ring

/-- The multiplicity-squared zero-counting function `N^*(T) = ∑_{0 < γ ≤ T} m_ρ^2`. -/
noncomputable def zeroCountStar (T : ℝ) : ℝ := ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℝ) ^ 2

/-- Definitional unfolding of `zeroCountStar`. -/
theorem zeroCountStar_def (T : ℝ) :
    zeroCountStar T = ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℝ) ^ 2 := by rfl

/-- The off-critical-line multiplicity-squared count `N^*_{β ≠ 1/2}(T)`. -/
noncomputable def zeroCountOffLineStar (T : ℝ) : ℝ :=
  ∑ ρ ∈ (zetaZerosIoc T).filter (fun ρ ↦ ρ.re ≠ 1 / 2), (zeroMultiplicity ρ : ℝ) ^ 2

/-- Definitional unfolding of `zeroCountOffLineStar`. -/
theorem zeroCountOffLineStar_def (T : ℝ) :
    zeroCountOffLineStar T =
      ∑ ρ ∈ (zetaZerosIoc T).filter (fun ρ ↦ ρ.re ≠ 1 / 2), (zeroMultiplicity ρ : ℝ) ^ 2 := by rfl

/-- The critical-line zero-counting function `N_0(T)`, counted with multiplicity. -/
noncomputable def zeroCountCritical (T : ℝ) : ℝ :=
  ∑ ρ ∈ (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2), (zeroMultiplicity ρ : ℝ)

/-- Definitional unfolding of `zeroCountCritical`. -/
theorem zeroCountCritical_def (T : ℝ) :
    zeroCountCritical T =
      ∑ ρ ∈ (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2), (zeroMultiplicity ρ : ℝ) := by rfl

/-- The simple-zero counting function `N_s(T)`. -/
noncomputable def zeroCountSimple (T : ℝ) : ℝ :=
  ∑ _ ∈ (zetaZerosIoc T).filter (fun ρ ↦ zeroMultiplicity ρ = 1), (1 : ℝ)

/-- Definitional unfolding of `zeroCountSimple`. -/
theorem zeroCountSimple_def (T : ℝ) :
    zeroCountSimple T =
      ∑ _ ∈ (zetaZerosIoc T).filter (fun ρ ↦ zeroMultiplicity ρ = 1), (1 : ℝ) := by rfl

/-- The counting function `N_{s,0}(T)` of simple zeros on the critical line `Re ρ = 1/2`. -/
noncomputable def zeroCountSimpleCritical (T : ℝ) : ℝ :=
  ∑ _ ∈ (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2 ∧ zeroMultiplicity ρ = 1), (1 : ℝ)

/-- Definitional unfolding of `zeroCountSimpleCritical`. -/
theorem zeroCountSimpleCritical_def (T : ℝ) :
    zeroCountSimpleCritical T =
      ∑ _ ∈ (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2 ∧ zeroMultiplicity ρ = 1), (1 : ℝ) := by
  rfl

/-- The same-height pair count `N^⊛(T) = ∑_{γ = γ'} m_ρ m_{ρ'}`. -/
noncomputable def zeroCountSameHeight (T : ℝ) : ℝ :=
  ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
    if ρ.im = ρ'.im then (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) else 0

/-- Definitional unfolding of `zeroCountSameHeight`. -/
theorem zeroCountSameHeight_def (T : ℝ) :
    zeroCountSameHeight T =
      ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        if ρ.im = ρ'.im then (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) else 0 := by rfl

/-- The pair-correlation counting function `N(T, λ)` of ordered pairs `(ρ, ρ')` with
`0 < (Im ρ - Im ρ') * L(T) ≤ λ`, weighted by multiplicity. -/
noncomputable def pairCount (T lam : ℝ) : ℝ :=
  ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
    if 0 < (ρ.im - ρ'.im) * logScale T ∧ (ρ.im - ρ'.im) * logScale T ≤ lam then
      (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ)
    else 0

/-- Definitional unfolding of `pairCount`. -/
theorem pairCount_def (T lam : ℝ) :
    pairCount T lam =
      ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        if 0 < (ρ.im - ρ'.im) * logScale T ∧ (ρ.im - ρ'.im) * logScale T ≤ lam then
          (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ)
        else 0 := by rfl

/-- The Gallagher–Mueller second-moment pair sum `D(T, λ)`. -/
noncomputable def secondMomentSum (T lam : ℝ) : ℝ :=
  ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
    if |(ρ.im - ρ'.im) * logScale T| ≤ lam then
      (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
        (lam / logScale T - |ρ.im - ρ'.im|)
    else 0

/-- Definitional unfolding of `secondMomentSum`. -/
theorem secondMomentSum_def (T lam : ℝ) :
    secondMomentSum T lam =
      ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        if |(ρ.im - ρ'.im) * logScale T| ≤ lam then
          (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) *
            (lam / logScale T - |ρ.im - ρ'.im|)
        else 0 := by rfl

/-! ### Basic Nonnegativity, Vanishing, and Monotonicity API -/

/-- `zeroCount T` is nonnegative for every `T`. -/
theorem zeroCount_nonneg (T : ℝ) : 0 ≤ zeroCount T :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `zeroCountStar T` is nonnegative for every `T`. -/
theorem zeroCountStar_nonneg (T : ℝ) : 0 ≤ zeroCountStar T :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `zeroCountOffLineStar T` is nonnegative for every `T`. -/
theorem zeroCountOffLineStar_nonneg (T : ℝ) : 0 ≤ zeroCountOffLineStar T :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `zeroCountCritical T` is nonnegative for every `T`. -/
theorem zeroCountCritical_nonneg (T : ℝ) : 0 ≤ zeroCountCritical T :=
  Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `zeroCountSimple T` is nonnegative for every `T`. -/
theorem zeroCountSimple_nonneg (T : ℝ) : 0 ≤ zeroCountSimple T :=
  Finset.sum_nonneg fun _ _ ↦ zero_le_one

/-- `zeroCountSimpleCritical T` is nonnegative for every `T`. -/
theorem zeroCountSimpleCritical_nonneg (T : ℝ) : 0 ≤ zeroCountSimpleCritical T :=
  Finset.sum_nonneg fun _ _ ↦ zero_le_one

/-- `zeroCountSameHeight T` is nonnegative for every `T`. -/
theorem zeroCountSameHeight_nonneg (T : ℝ) : 0 ≤ zeroCountSameHeight T :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- `pairCount T lam` is nonnegative for all `T` and `lam`. -/
theorem pairCount_nonneg (T lam : ℝ) : 0 ≤ pairCount T lam :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- `secondMomentSum T lam ≥ 0` whenever `1 < T` (so `logScale T > 0`). -/
theorem secondMomentSum_nonneg {T lam : ℝ} (hT : 1 < T) : 0 ≤ secondMomentSum T lam := by
  have hL : 0 < logScale T := logScale_pos hT
  refine Finset.sum_nonneg fun ρ _ ↦ Finset.sum_nonneg fun ρ' _ ↦ ?_
  split_ifs with h
  · rw [abs_mul, abs_of_pos hL] at h
    have hdiff : 0 ≤ lam / logScale T - |ρ.im - ρ'.im| := sub_nonneg.mpr ((le_div_iff₀ hL).mpr h)
    positivity
  · exact le_rfl

/-- `zeroCount T = 0` when `T ≤ 0`. -/
theorem zeroCount_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) : zeroCount T = 0 := by
  simp [zeroCount, zetaZerosIoc_eq_empty_of_nonpos hT]

/-- `zeroCountStar T = 0` when `T ≤ 0`. -/
theorem zeroCountStar_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) : zeroCountStar T = 0 := by
  simp [zeroCountStar, zetaZerosIoc_eq_empty_of_nonpos hT]

/-- `zeroCountOffLineStar T = 0` when `T ≤ 0`. -/
theorem zeroCountOffLineStar_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    zeroCountOffLineStar T = 0 := by
  simp [zeroCountOffLineStar, zetaZerosIoc_eq_empty_of_nonpos hT]

/-- `zeroCountCritical T = 0` when `T ≤ 0`. -/
theorem zeroCountCritical_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) : zeroCountCritical T = 0 := by
  simp [zeroCountCritical, zetaZerosIoc_eq_empty_of_nonpos hT]

/-- `zeroCountSimple T = 0` when `T ≤ 0`. -/
theorem zeroCountSimple_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) : zeroCountSimple T = 0 := by
  simp [zeroCountSimple, zetaZerosIoc_eq_empty_of_nonpos hT]

/-- `zeroCountSimpleCritical T = 0` when `T ≤ 0`. -/
theorem zeroCountSimpleCritical_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    zeroCountSimpleCritical T = 0 := by
  simp [zeroCountSimpleCritical, zetaZerosIoc_eq_empty_of_nonpos hT]

/-- `zeroCountSameHeight T = 0` when `T ≤ 0`. -/
theorem zeroCountSameHeight_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    zeroCountSameHeight T = 0 := by
  simp [zeroCountSameHeight, zetaZerosIoc_eq_empty_of_nonpos hT]

/-- `pairCount T lam = 0` whenever `lam ≤ 0`. -/
theorem pairCount_eq_zero_of_nonpos {T lam : ℝ} (hlam : lam ≤ 0) : pairCount T lam = 0 := by
  rw [pairCount_def]
  refine Finset.sum_eq_zero fun ρ _ ↦ Finset.sum_eq_zero fun ρ' _ ↦ ?_
  split_ifs with h
  · linarith [h.1, h.2]
  · rfl

/-- `pairCount T lam = 0` whenever `T ≤ 0`. -/
theorem pairCount_eq_zero_of_left_nonpos {T lam : ℝ} (hT : T ≤ 0) : pairCount T lam = 0 := by
  simp [pairCount, zetaZerosIoc_eq_empty_of_nonpos hT]

/-- `pairCount T 0 = 0` for every `T`. -/
@[simp, grind =]
theorem pairCount_zero (T : ℝ) : pairCount T 0 = 0 := pairCount_eq_zero_of_nonpos le_rfl

/-- `secondMomentSum T lam = 0` whenever `T ≤ 0`. -/
theorem secondMomentSum_eq_zero_of_nonpos {T lam : ℝ} (hT : T ≤ 0) :
    secondMomentSum T lam = 0 := by
  simp [secondMomentSum, zetaZerosIoc_eq_empty_of_nonpos hT]

/-- The zero-counting function `zeroCount` is monotone. -/
theorem zeroCount_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : zeroCount T₁ ≤ zeroCount T₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (zetaZerosIoc_mono h) fun _ _ _ ↦ Nat.cast_nonneg _

/-- `pairCount T lam` is monotone in `lam`. -/
theorem pairCount_mono_right {T lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    pairCount T lam₁ ≤ pairCount T lam₂ := by
  refine Finset.sum_le_sum fun ρ _ ↦ Finset.sum_le_sum fun ρ' _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ ⟨h₁.1, h₁.2.trans h⟩).elim
  · positivity
  · exact le_rfl

/-- Increment of `zeroCount` on `(T₁, T₂]` equals the multiplicity-weighted sum over zeros with
`T₁ < Im ρ ≤ T₂`. -/
theorem zeroCount_sub_eq_sum_Ioc {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    zeroCount T₂ - zeroCount T₁ =
      ∑ ρ ∈ (zetaZerosIoc T₂).filter (fun ρ ↦ T₁ < ρ.im), (zeroMultiplicity ρ : ℝ) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (zetaZerosIoc T₂)
    (fun ρ ↦ ρ.im ≤ T₁) (fun ρ ↦ (zeroMultiplicity ρ : ℝ))).symm
  have hle : (zetaZerosIoc T₂).filter (fun ρ ↦ ρ.im ≤ T₁) = zetaZerosIoc T₁ := by
    ext ρ
    simp only [Finset.mem_filter, mem_zetaZerosIoc]
    exact ⟨fun ⟨⟨hζ, hp, _⟩, hle⟩ ↦ ⟨hζ, hp, hle⟩, fun ⟨hζ, hp, hle⟩ ↦ ⟨⟨hζ, hp, hle.trans h⟩, hle⟩⟩
  have hgt : (zetaZerosIoc T₂).filter (fun ρ ↦ ¬ ρ.im ≤ T₁) =
      (zetaZerosIoc T₂).filter (fun ρ ↦ T₁ < ρ.im) := by ext ρ; simp [not_le]
  rw [hle, hgt] at hsplit
  rw [zeroCount_def, zeroCount_def, hsplit]
  ring

/-! ## Unconditional Algebraic and Symmetry Inequalities -/

/-- Every zero multiplicity satisfies `m ≤ m^2`, hence `N(T) ≤ N^*(T)`. -/
theorem zeroCount_le_zeroCountStar (T : ℝ) : zeroCount T ≤ zeroCountStar T := by
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  rw [sq]
  exact_mod_cast Nat.le_mul_self (zeroMultiplicity ρ)

/-- Critical-line reflection pairs distinct off-line zeros of equal height and equal multiplicity,
giving `N^*(T) + N^*_{β ≠ 1/2}(T) ≤ N^⊛(T)`. -/
theorem zeroCountStar_add_offLineStar_le_sameHeight (T : ℝ) :
    zeroCountStar T + zeroCountOffLineStar T ≤ zeroCountSameHeight T := by
  classical
  rw [zeroCountStar_def, zeroCountOffLineStar_def, Finset.sum_filter, ← Finset.sum_add_distrib,
    zeroCountSameHeight_def]
  refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  have hnonneg : ∀ ρ' ∈ zetaZerosIoc T,
      0 ≤ if ρ.im = ρ'.im then (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ) else 0 := by
    intro ρ' _; split_ifs <;> positivity
  by_cases hre : ρ.re = 1 / 2
  · simp only [ne_eq, hre, not_true_eq_false, ↓reduceIte, add_zero]
    have hdiag : (zeroMultiplicity ρ : ℝ) ^ 2 =
        if ρ.im = ρ.im then (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ : ℝ) else 0 := by
      simp [sq]
    rw [hdiag]
    exact Finset.single_le_sum hnonneg hρ
  · simp only [ne_eq, hre, not_false_eq_true, ↓reduceIte]
    set ρ₁ : ℂ := 1 - starRingEnd ℂ ρ
    have hρ₁_mem : ρ₁ ∈ zetaZerosIoc T := one_sub_conj_mem_zetaZerosIoc hρ
    have hρ₁_ne : ρ₁ ≠ ρ := fun heq ↦ by
      have hre_eq : ρ₁.re = ρ.re := congrArg Complex.re heq
      simp only [ρ₁, Complex.sub_re, Complex.one_re, Complex.conj_re] at hre_eq
      exact hre (by linarith)
    have hρ₁_im : ρ.im = ρ₁.im := by simp [ρ₁]
    have hρ₁_mult : zeroMultiplicity ρ₁ = zeroMultiplicity ρ := zeroMultiplicity_one_sub_conj hρ
    have hsub : ({ρ, ρ₁} : Finset ℂ) ⊆ zetaZerosIoc T := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ ↦ hnonneg z hz
    rw [Finset.sum_pair hρ₁_ne.symm] at hpair
    simpa [hρ₁_im, hρ₁_mult, sq] using hpair

/-- `N^*(T) ≤ N^⊛(T)`. -/
theorem zeroCountStar_le_sameHeight (T : ℝ) : zeroCountStar T ≤ zeroCountSameHeight T := by
  linarith [zeroCountStar_add_offLineStar_le_sameHeight T, zeroCountOffLineStar_nonneg T]

/-- `N(T) ≤ N^⊛(T)`. -/
theorem zeroCount_le_sameHeight (T : ℝ) : zeroCount T ≤ zeroCountSameHeight T :=
  (zeroCount_le_zeroCountStar T).trans (zeroCountStar_le_sameHeight T)

/-- Unconditional lower bound on simple zeros: `2 N(T) - N^*(T) ≤ N_s(T)`. -/
theorem two_mul_zeroCount_sub_star_le_simple (T : ℝ) :
    2 * zeroCount T - zeroCountStar T ≤ zeroCountSimple T := by
  rw [zeroCount_def, zeroCountStar_def, zeroCountSimple_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  set m : ℕ := zeroMultiplicity ρ
  split_ifs with hm
  · rw [hm]; norm_num
  · rcases eq_or_ne m 0 with h0 | h0
    · simp [h0]
    · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      nlinarith

/-- Splitting zeros into critical-line and off-critical-line zeros yields
`N(T) ≤ N_0(T) + N^*_{β ≠ 1/2}(T)`. -/
theorem zeroCount_le_critical_add_offLineStar (T : ℝ) :
    zeroCount T ≤ zeroCountCritical T + zeroCountOffLineStar T := by
  rw [zeroCount_def, zeroCountCritical_def, zeroCountOffLineStar_def,
    ← Finset.sum_filter_add_sum_filter_not (zetaZerosIoc T) (fun ρ ↦ ρ.re = 1 / 2)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun ρ _ ↦ ?_)
  rw [sq]
  exact_mod_cast Nat.le_mul_self (zeroMultiplicity ρ)

/-- Unconditional lower bound on simple critical-line zeros:
`2 N(T) - N^⊛(T) ≤ N_{s,0}(T)`. -/
theorem two_mul_zeroCount_sub_sameHeight_le_simpleCritical (T : ℝ) :
    2 * zeroCount T - zeroCountSameHeight T ≤ zeroCountSimpleCritical T := by
  refine (by linarith [zeroCountStar_add_offLineStar_le_sameHeight T] :
    2 * zeroCount T - zeroCountSameHeight T ≤
      2 * zeroCount T - (zeroCountStar T + zeroCountOffLineStar T)).trans ?_
  rw [zeroCount_def, zeroCountStar_def, zeroCountOffLineStar_def, zeroCountSimpleCritical_def,
    Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ρ _ ↦ ?_
  set m : ℕ := zeroMultiplicity ρ
  by_cases hre : ρ.re = 1 / 2
  · simp only [ne_eq, hre, not_true_eq_false, ↓reduceIte, add_zero, true_and]
    split_ifs with hm
    · rw [hm]; norm_num
    · rcases eq_or_ne m 0 with h0 | h0
      · simp [h0]
      · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
        nlinarith
  · simp only [ne_eq, hre, not_false_eq_true, ↓reduceIte, false_and]
    have hle : (m : ℝ) ≤ (m : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.le_mul_self m
    linarith

/-- Every simple critical-line zero is simple: `N_{s,0}(T) ≤ N_s(T)`. -/
theorem zeroCountSimpleCritical_le_simple (T : ℝ) :
    zeroCountSimpleCritical T ≤ zeroCountSimple T := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ zero_le_one
  intro ρ hρ
  simp only [Finset.mem_filter] at hρ ⊢
  exact ⟨hρ.1, hρ.2.2⟩

/-- Every simple critical-line zero lies on the critical line: `N_{s,0}(T) ≤ N_0(T)`. -/
theorem zeroCountSimpleCritical_le_critical (T : ℝ) :
    zeroCountSimpleCritical T ≤ zeroCountCritical T := by
  rw [zeroCountSimpleCritical_def, zeroCountCritical_def]
  have hsub : (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2 ∧ zeroMultiplicity ρ = 1) ⊆
      (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2) := fun ρ hρ ↦ by
    simp only [Finset.mem_filter] at hρ ⊢
    exact ⟨hρ.1, hρ.2.1⟩
  calc
    ∑ ρ ∈ (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2 ∧ zeroMultiplicity ρ = 1), (1 : ℝ)
      = ∑ ρ ∈ (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2 ∧ zeroMultiplicity ρ = 1),
          (zeroMultiplicity ρ : ℝ) :=
          Finset.sum_congr rfl fun ρ hρ ↦ by simp [(Finset.mem_filter.mp hρ).2.2]
    _ ≤ ∑ ρ ∈ (zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2), (zeroMultiplicity ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _

/-- Simple zeros are bounded by all zeros: `N_s(T) ≤ N(T)`. -/
theorem zeroCountSimple_le_zeroCount (T : ℝ) : zeroCountSimple T ≤ zeroCount T := by
  rw [zeroCountSimple_def, zeroCount_def]
  calc
    ∑ ρ ∈ (zetaZerosIoc T).filter (fun ρ ↦ zeroMultiplicity ρ = 1), (1 : ℝ)
      = ∑ ρ ∈ (zetaZerosIoc T).filter (fun ρ ↦ zeroMultiplicity ρ = 1),
          (zeroMultiplicity ρ : ℝ) :=
          Finset.sum_congr rfl fun ρ hρ ↦ by simp [(Finset.mem_filter.mp hρ).2]
    _ ≤ ∑ ρ ∈ zetaZerosIoc T, (zeroMultiplicity ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _

/-- Critical-line zeros are bounded by all zeros: `N_0(T) ≤ N(T)`. -/
theorem zeroCountCritical_le_zeroCount (T : ℝ) : zeroCountCritical T ≤ zeroCount T :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _

/-- Symmetry identity splitting all pairs with `|(Im ρ - Im ρ') * L(T)| ≤ λ` into equal-height
pairs and strictly ordered pairs (valid for `1 < T` and `0 ≤ λ`). -/
theorem sameHeight_add_two_mul_pairCount_eq {T lam : ℝ} (hT : 1 < T) (hlam : 0 ≤ lam) :
    zeroCountSameHeight T + 2 * pairCount T lam =
      ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        if |(ρ.im - ρ'.im) * logScale T| ≤ lam then
          (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ)
        else 0 := by
  have hL : 0 < logScale T := logScale_pos hT
  have hswap : pairCount T lam =
      ∑ ρ ∈ zetaZerosIoc T, ∑ ρ' ∈ zetaZerosIoc T,
        if 0 < (ρ'.im - ρ.im) * logScale T ∧ (ρ'.im - ρ.im) * logScale T ≤ lam then
          (zeroMultiplicity ρ : ℝ) * (zeroMultiplicity ρ' : ℝ)
        else 0 := by
    rw [pairCount_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun ρ' _ ↦ ?_
    split_ifs <;> ring
  rw [two_mul, ← add_assoc, zeroCountSameHeight_def]
  conv_lhs => lhs; rhs; rw [pairCount_def]
  rw [hswap]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun ρ' _ ↦ ?_
  set d : ℝ := (ρ.im - ρ'.im) * logScale T
  have hneg : (ρ'.im - ρ.im) * logScale T = -d := by simp [d]; ring
  rw [hneg]
  rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
  · have hne : ρ.im ≠ ρ'.im := fun h ↦ by
      have hd0 : d = 0 := by simp [d, h]
      linarith
    have hnotpos : ¬ (0 < d ∧ d ≤ lam) := fun h ↦ by linarith
    simp only [hne, ↓reduceIte, hnotpos, neg_pos.mpr hd_neg, true_and, abs_of_neg hd_neg, zero_add]
  · have heq : ρ.im = ρ'.im := by
      linarith [(mul_eq_zero.mp hd_zero).resolve_right hL.ne']
    have hnot1 : ¬ (0 < d ∧ d ≤ lam) := fun h ↦ by linarith
    have hnot2 : ¬ (0 < -d ∧ -d ≤ lam) := fun h ↦ by linarith
    have habs : |d| ≤ lam := by simpa [hd_zero] using hlam
    simp only [heq, ↓reduceIte, hnot1, hnot2, habs, add_zero]
  · have hne : ρ.im ≠ ρ'.im := fun h ↦ by
      have hd0 : d = 0 := by simp [d, h]
      linarith
    have hnotneg : ¬ (0 < -d ∧ -d ≤ lam) := fun h ↦ by linarith
    simp only [hne, ↓reduceIte, hd_pos, true_and, hnotneg, abs_of_pos hd_pos, zero_add, add_zero]

/-! ## Unconditional Riemann–von Mangoldt Asymptotic and Unit-Interval Bound -/

private lemma zeroCount_mainTerm_eq_of_pos {T : ℝ} (hT : 0 < T) :
    (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8 =
      T * logScale T - T * ((Real.log (2 * Real.pi) + 1) / (2 * Real.pi)) + 7 / 8 := by
  rw [logScale_def, Real.log_div hT.ne' (by positivity)]
  ring

private lemma abs_zeroCount_sub_expanded_le {T : ℝ} (hT : 10 ≤ T) :
    |zeroCount T -
        (T * logScale T - T * ((Real.log (2 * Real.pi) + 1) / (2 * Real.pi)) + 7 / 8)| ≤
      4 * Real.log T + 21 := by
  rw [zeroCount_eq_explicitPrimeAbundancy, ← zeroCount_mainTerm_eq_of_pos (by linarith)]
  exact ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_main_le hT

/-- Explicit unconditional Riemann–von Mangoldt remainder bound: for `10 ≤ T`,
`|N(T) - (T / (2 * π)) * log (T / (2 * π * e))| ≤ 4 * log T + 22`. -/
theorem abs_zeroCount_sub_main_le {T : ℝ} (hT : 10 ≤ T) :
    |zeroCount T - (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤
      4 * Real.log T + 22 := by
  have hT_pos : 0 < T := by linarith
  have hdiv : T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 := by ring
  have hlog : Real.log (T / (2 * Real.pi * Real.exp 1)) = Real.log (T / (2 * Real.pi)) - 1 := by
    rw [hdiv, Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
  have hmain : (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) =
      T * logScale T - T * ((Real.log (2 * Real.pi) + 1) / (2 * Real.pi)) := by
    have hm := zeroCount_mainTerm_eq_of_pos hT_pos
    rw [hlog]
    linarith
  have hsplit : zeroCount T - (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) =
      (zeroCount T - (T * logScale T - T * ((Real.log (2 * Real.pi) + 1) / (2 * Real.pi)) + 7 / 8))
        + 7 / 8 := by
    rw [hmain]; ring
  calc |zeroCount T - (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))|
      ≤ |zeroCount T -
          (T * logScale T - T * ((Real.log (2 * Real.pi) + 1) / (2 * Real.pi)) + 7 / 8)| +
          |(7 / 8 : ℝ)| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ (4 * Real.log T + 21) + 7 / 8 :=
          add_le_add (abs_zeroCount_sub_expanded_le hT) (by norm_num)
    _ ≤ 4 * Real.log T + 22 := by linarith

/-- Unconditional Riemann–von Mangoldt remainder asymptotic:
`N(T) - (T / (2 * π)) * log (T / (2 * π * e)) = O(log T)` as `T → +∞`. -/
theorem zeroCount_sub_main_isBigO_log :
    (fun T ↦ zeroCount T - (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)))
      =O[Filter.atTop] Real.log := by
  refine Asymptotics.IsBigO.of_bound 26 ?_
  filter_upwards [eventually_ge_atTop (max 10 (Real.exp 1))] with T hT
  have hT10 : 10 ≤ T := le_trans (le_max_left _ _) hT
  have hlog_ge1 : 1 ≤ Real.log T := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_right _ _) hT)
  have hbd := abs_zeroCount_sub_main_le hT10
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one hlog_ge1)]
  linarith

private lemma one_le_logScale_of_exp_le {T : ℝ} (hT : Real.exp (2 * Real.pi) ≤ T) :
    1 ≤ logScale T := by
  rw [logScale_def, one_le_div (by positivity)]
  calc 2 * Real.pi = Real.log (Real.exp (2 * Real.pi)) := (Real.log_exp _).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) hT

private lemma log_eq_two_pi_mul_logScale (T : ℝ) : Real.log T = 2 * Real.pi * logScale T := by
  rw [logScale_def]; field_simp [Real.pi_pos.ne']

/-- Unconditional Riemann–von Mangoldt asymptotic: `N(T) ~ T L(T)` as `T → +∞`. -/
theorem zeroCount_isEquivalent_mul_logScale :
    zeroCount ~[Filter.atTop] fun T ↦ T * logScale T := by
  set c : ℝ := (Real.log (2 * Real.pi) + 1) / (2 * Real.pi)
  have hpos_TL : ∀ᶠ T in atTop, 0 < T * logScale T :=
    tendsto_mul_logScale_atTop.eventually_gt_atTop 0
  have hne_TL : ∀ᶠ T in atTop, T * logScale T ≠ 0 := hpos_TL.mono fun _ h ↦ h.ne'
  refine (Asymptotics.isEquivalent_iff_tendsto_one hne_TL).mpr ?_
  have herr_tendsto :
      Tendsto (fun T ↦ (zeroCount T - T * logScale T) / (T * logScale T)) atTop (𝓝 0) := by
    set B : ℝ → ℝ := fun T ↦
      (8 * Real.pi + 21) / T + |c| / logScale T + 1 / (T * logScale T)
    have hB0 : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ ↦ (8 * Real.pi + 21) / T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun T : ℝ ↦ |c| / logScale T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_logScale_atTop
      have h3 : Tendsto (fun T : ℝ ↦ (1 : ℝ) / (T * logScale T)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_mul_logScale_atTop
      simpa [B] using (h1.add h2).add h3
    refine squeeze_zero_norm' ?_ hB0
    filter_upwards [eventually_ge_atTop (max 10 (Real.exp (2 * Real.pi)))] with T hT
    have hT10 : 10 ≤ T := le_trans (le_max_left _ _) hT
    have hT_pos : 0 < T := by linarith
    have hL_ge1 : 1 ≤ logScale T := one_le_logScale_of_exp_le (le_trans (le_max_right _ _) hT)
    have hL_pos : 0 < logScale T := lt_of_lt_of_le zero_lt_one hL_ge1
    have hbd := abs_zeroCount_sub_expanded_le hT10
    have htri : |zeroCount T - T * logScale T| ≤
        (8 * Real.pi + 21) * logScale T + |c| * T + 1 := by
      have hsplit : zeroCount T - T * logScale T =
          (zeroCount T - (T * logScale T - T * c + 7 / 8)) + (-c * T + 7 / 8) := by ring
      have h1 : |-c * T + 7 / 8| ≤ |c| * T + 1 := by
        calc |-c * T + 7 / 8| ≤ |-c * T| + |(7 / 8 : ℝ)| := abs_add_le _ _
          _ = |c| * T + 7 / 8 := by rw [abs_mul, abs_neg, abs_of_pos hT_pos]; norm_num
          _ ≤ |c| * T + 1 := by linarith
      calc |zeroCount T - T * logScale T|
          = |(zeroCount T - (T * logScale T - T * c + 7 / 8)) + (-c * T + 7 / 8)| := by rw [hsplit]
        _ ≤ |zeroCount T - (T * logScale T - T * c + 7 / 8)| + |-c * T + 7 / 8| := abs_add_le _ _
        _ ≤ (4 * Real.log T + 21) + (|c| * T + 1) := add_le_add hbd h1
        _ = (8 * Real.pi * logScale T + 21) + (|c| * T + 1) := by
              rw [log_eq_two_pi_mul_logScale T]; ring
        _ ≤ (8 * Real.pi + 21) * logScale T + |c| * T + 1 := by linarith [hL_ge1]
    have hTL_pos : 0 < T * logScale T := mul_pos hT_pos hL_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hTL_pos]
    calc |zeroCount T - T * logScale T| / (T * logScale T)
        ≤ ((8 * Real.pi + 21) * logScale T + |c| * T + 1) / (T * logScale T) :=
            div_le_div_of_nonneg_right htri hTL_pos.le
      _ = B T := by simp only [B]; field_simp [hT_pos.ne', hL_pos.ne']
  have h1 : Tendsto (fun T ↦ 1 + (zeroCount T - T * logScale T) / (T * logScale T))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add herr_tendsto
  refine h1.congr' ?_
  filter_upwards [hne_TL] with T hne
  rw [Pi.div_apply, sub_div, div_self hne]
  ring

private lemma abs_zeroCount_unit_diff_le_of_large {T : ℝ}
    (hT : max 10 (Real.exp (2 * Real.pi)) ≤ T) :
    |zeroCount (T + 1) - zeroCount T| ≤
      (24 * Real.pi + (2 + |(Real.log (2 * Real.pi) + 1) / (2 * Real.pi)| +
        1 / (2 * Real.pi)) + 42) * logScale T := by
  set c : ℝ := (Real.log (2 * Real.pi) + 1) / (2 * Real.pi)
  set C₀ : ℝ := 2 + |c| + 1 / (2 * Real.pi)
  have hT10 : 10 ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := by linarith
  have hL_ge1 : 1 ≤ logScale T := one_le_logScale_of_exp_le (le_trans (le_max_right _ _) hT)
  have hlog_eq : Real.log T = 2 * Real.pi * logScale T := log_eq_two_pi_mul_logScale T
  have hlog_succ : Real.log (T + 1) ≤ 4 * Real.pi * logScale T := by
    calc Real.log (T + 1) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
      _ = 4 * Real.pi * logScale T := by rw [hlog_eq]; ring
  have hL_succ_nn : 0 ≤ logScale (T + 1) := logScale_nonneg (by linarith)
  have hL_succ : logScale (T + 1) ≤ 2 * logScale T := by
    rw [logScale_def, div_le_iff₀ (by positivity)]
    linarith [hlog_succ]
  have hinc_L : 0 ≤ T * (logScale (T + 1) - logScale T) ∧
      T * (logScale (T + 1) - logScale T) ≤ 1 / (2 * Real.pi) := by
    have hdiff_eq : logScale (T + 1) - logScale T =
        Real.log ((T + 1) / T) / (2 * Real.pi) := by
      rw [logScale_def, logScale_def, ← sub_div, Real.log_div (by positivity) hT_pos.ne']
    constructor
    · exact mul_nonneg hT_pos.le (sub_nonneg.mpr (logScale_mono hT_pos (by linarith)))
    · have hlog_r : Real.log ((T + 1) / T) ≤ 1 / T := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (T + 1) / T)
        have h2 : (T + 1) / T - 1 = 1 / T := by field_simp [hT_pos.ne']; ring
        linarith
      rw [hdiff_eq]
      calc T * (Real.log ((T + 1) / T) / (2 * Real.pi))
          ≤ T * ((1 / T) / (2 * Real.pi)) := by gcongr
        _ = 1 / (2 * Real.pi) := by field_simp [hT_pos.ne']
  have hbd0 := abs_zeroCount_sub_expanded_le hT10
  have hbd1 := abs_zeroCount_sub_expanded_le (by linarith : 10 ≤ T + 1)
  set M0 : ℝ := T * logScale T - T * c + 7 / 8
  set M1 : ℝ := (T + 1) * logScale (T + 1) - (T + 1) * c + 7 / 8
  have hM_diff : |M1 - M0| ≤ C₀ * logScale T := by
    have h1 : M1 - M0 = logScale (T + 1) + T * (logScale (T + 1) - logScale T) - c := by
      simp only [M0, M1]; ring
    have hC0_nn : 0 ≤ |c| + 1 / (2 * Real.pi) := by positivity
    rw [h1]
    calc |logScale (T + 1) + T * (logScale (T + 1) - logScale T) - c|
        ≤ |logScale (T + 1) + T * (logScale (T + 1) - logScale T)| + |c| := abs_sub _ _
      _ ≤ |logScale (T + 1)| + |T * (logScale (T + 1) - logScale T)| + |c| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 2 * logScale T + 1 / (2 * Real.pi) + |c| := by
            rw [abs_of_nonneg hL_succ_nn, abs_of_nonneg hinc_L.1]
            linarith [hL_succ, hinc_L.2]
      _ ≤ C₀ * logScale T := by simp only [C₀]; nlinarith [hL_ge1, hC0_nn]
  have hsplit : zeroCount (T + 1) - zeroCount T =
      (zeroCount (T + 1) - M1) + (M1 - M0) - (zeroCount T - M0) := by ring
  rw [hsplit]
  calc |(zeroCount (T + 1) - M1) + (M1 - M0) - (zeroCount T - M0)|
      ≤ |(zeroCount (T + 1) - M1) + (M1 - M0)| + |zeroCount T - M0| := abs_sub _ _
    _ ≤ |zeroCount (T + 1) - M1| + |M1 - M0| + |zeroCount T - M0| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (4 * Real.log (T + 1) + 21) + C₀ * logScale T +
          (4 * Real.log T + 21) := add_le_add (add_le_add hbd1 hM_diff) hbd0
    _ ≤ (16 * Real.pi * logScale T + 21) + C₀ * logScale T +
          (8 * Real.pi * logScale T + 21) := by linarith [hlog_succ, hlog_eq]
    _ ≤ (24 * Real.pi + C₀ + 42) * logScale T := by linarith [hL_ge1]

/-- Uniform unit-interval zero-count bound for all `T ≥ 2`: `N(T + 1) - N(T) ≤ C * L(T)`. -/
theorem exists_zeroCount_unit_diff_le_logScale :
    ∃ C > 0, ∀ T : ℝ, 2 ≤ T → zeroCount (T + 1) - zeroCount T ≤ C * logScale T := by
  set T₁ : ℝ := max 10 (Real.exp (2 * Real.pi))
  set C₁ : ℝ := 24 * Real.pi +
    (2 + |(Real.log (2 * Real.pi) + 1) / (2 * Real.pi)| + 1 / (2 * Real.pi)) + 42
  have hC₁_pos : 0 < C₁ := by positivity
  have hL2_pos : 0 < logScale 2 := logScale_pos (by norm_num)
  refine ⟨max C₁ ((zeroCount (T₁ + 1) + 1) / logScale 2),
    lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun T hT ↦ ?_⟩
  have hL_pos : 0 < logScale T := logScale_pos (by linarith)
  by_cases hlarge : T₁ ≤ T
  · calc zeroCount (T + 1) - zeroCount T
        ≤ |zeroCount (T + 1) - zeroCount T| := le_abs_self _
      _ ≤ C₁ * logScale T := abs_zeroCount_unit_diff_le_of_large hlarge
      _ ≤ max C₁ ((zeroCount (T₁ + 1) + 1) / logScale 2) * logScale T :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le
  · push Not at hlarge
    have hL2_le : logScale 2 ≤ logScale T := logScale_mono (by norm_num) hT
    have hC_nn : 0 ≤ max C₁ ((zeroCount (T₁ + 1) + 1) / logScale 2) :=
      (lt_of_lt_of_le hC₁_pos (le_max_left _ _)).le
    calc zeroCount (T + 1) - zeroCount T
        ≤ zeroCount (T + 1) := sub_le_self _ (zeroCount_nonneg T)
      _ ≤ zeroCount (T₁ + 1) := zeroCount_mono (by linarith)
      _ ≤ zeroCount (T₁ + 1) + 1 := by linarith
      _ = ((zeroCount (T₁ + 1) + 1) / logScale 2) * logScale 2 :=
            (div_mul_cancel₀ _ hL2_pos.ne').symm
      _ ≤ max C₁ ((zeroCount (T₁ + 1) + 1) / logScale 2) * logScale 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hL2_pos.le
      _ ≤ max C₁ ((zeroCount (T₁ + 1) + 1) / logScale 2) * logScale T :=
            mul_le_mul_of_nonneg_left hL2_le hC_nn

/-- Uniform unit-interval zero-count bound in terms of `Real.log T` for all `T ≥ 2`. -/
theorem exists_zeroCount_unit_diff_le_log :
    ∃ C > 0, ∀ T : ℝ, 2 ≤ T → zeroCount (T + 1) - zeroCount T ≤ C * Real.log T := by
  obtain ⟨C, hC_pos, hC⟩ := exists_zeroCount_unit_diff_le_logScale
  refine ⟨C / (2 * Real.pi), by positivity, fun T hT ↦ ?_⟩
  exact (hC T hT).trans_eq (by rw [logScale_def]; ring)

/-- Unit-interval zero-count bound: `N(T + 1) - N(T) = O(L(T))` as `T → +∞`. -/
theorem zeroCount_unit_diff_isBigO_logScale :
    (fun T ↦ zeroCount (T + 1) - zeroCount T) =O[Filter.atTop] logScale := by
  obtain ⟨C, _, hC⟩ := exists_zeroCount_unit_diff_le_logScale
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hdiff_nn : 0 ≤ zeroCount (T + 1) - zeroCount T :=
    sub_nonneg.mpr (zeroCount_mono (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdiff_nn,
    abs_of_pos (logScale_pos (by linarith))]
  exact hC T hT

/-- Unit-interval zero-count bound: `N(T + 1) - N(T) = O(log T)` as `T → +∞`. -/
theorem zeroCount_unit_diff_isBigO_log :
    (fun T ↦ zeroCount (T + 1) - zeroCount T) =O[Filter.atTop] Real.log := by
  obtain ⟨C, _, hC⟩ := exists_zeroCount_unit_diff_le_log
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hdiff_nn : 0 ≤ zeroCount (T + 1) - zeroCount T :=
    sub_nonneg.mpr (zeroCount_mono (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdiff_nn,
    abs_of_pos (Real.log_pos (by linarith))]
  exact hC T hT

/-- The zero-counting function `N(T)` is eventually strictly positive as `T → +∞`. -/
theorem eventually_zeroCount_pos : ∀ᶠ T in Filter.atTop, 0 < zeroCount T := by
  have hpos_TL : ∀ᶠ T in atTop, 0 < T * logScale T :=
    tendsto_mul_logScale_atTop.eventually_gt_atTop 0
  have hne_TL : ∀ᶠ T in atTop, T * logScale T ≠ 0 := hpos_TL.mono fun _ h ↦ h.ne'
  have hdiv : Tendsto (fun T ↦ zeroCount T / (T * logScale T)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne_TL).mp zeroCount_isEquivalent_mul_logScale
  have hdiv_pos : ∀ᶠ T in atTop, 0 < zeroCount T / (T * logScale T) :=
    hdiv.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hpos_TL, hdiv_pos] with T hTL hq
  exact (div_pos_iff_of_pos_right hTL).mp hq

/-! ## Asymptotic 100% Simple Critical-Line Zeros from Essential Simplicity -/

/-- If `N^⊛(T) ~ T L(T)` as `T → +∞`, then asymptotically 100% of zeros are both simple and on
the critical line: `N_{s,0}(T) / N(T) → 1`. -/
theorem tendsto_simpleCritical_div_of_sameHeight_equiv
    (hES1 : zeroCountSameHeight ~[atTop] fun T ↦ T * logScale T) :
    Tendsto (fun T ↦ zeroCountSimpleCritical T / zeroCount T) atTop (𝓝 1) := by
  have hpos : ∀ᶠ T in atTop, 0 < zeroCount T := eventually_zeroCount_pos
  have hne : ∀ᶠ T in atTop, zeroCount T ≠ 0 := hpos.mono fun _ h ↦ h.ne'
  have hratio : Tendsto (fun T ↦ zeroCountSameHeight T / zeroCount T) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp
      (hES1.trans zeroCount_isEquivalent_mul_logScale.symm)
  have hlow : Tendsto (fun T ↦ 2 - zeroCountSameHeight T / zeroCount T) atTop (𝓝 1) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using (tendsto_const_nhds (x := (2 : ℝ))).sub hratio
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with T hT
    have hdiv := div_le_div_of_nonneg_right
      (two_mul_zeroCount_sub_sameHeight_le_simpleCritical T) hT.le
    rwa [sub_div, mul_div_cancel_right₀ _ hT.ne'] at hdiv
  · filter_upwards [hpos] with T hT
    exact (div_le_one hT).mpr
      ((zeroCountSimpleCritical_le_simple T).trans (zeroCountSimple_le_zeroCount T))

/-- If `N^⊛(T) ~ T L(T)` as `T → +∞`, then asymptotically 100% of zeros are simple:
`N_s(T) / N(T) → 1`. -/
theorem tendsto_simple_div_of_sameHeight_equiv
    (hES1 : zeroCountSameHeight ~[atTop] fun T ↦ T * logScale T) :
    Tendsto (fun T ↦ zeroCountSimple T / zeroCount T) atTop (𝓝 1) := by
  have hpos : ∀ᶠ T in atTop, 0 < zeroCount T := eventually_zeroCount_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_simpleCritical_div_of_sameHeight_equiv hES1) tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with T hT
    exact div_le_div_of_nonneg_right (zeroCountSimpleCritical_le_simple T) hT.le
  · filter_upwards [hpos] with T hT
    exact (div_le_one hT).mpr (zeroCountSimple_le_zeroCount T)

/-- If `N^⊛(T) ~ T L(T)` as `T → +∞`, then asymptotically 100% of zeros lie on the critical line:
`N_0(T) / N(T) → 1`. -/
theorem tendsto_critical_div_of_sameHeight_equiv
    (hES1 : zeroCountSameHeight ~[atTop] fun T ↦ T * logScale T) :
    Tendsto (fun T ↦ zeroCountCritical T / zeroCount T) atTop (𝓝 1) := by
  have hpos : ∀ᶠ T in atTop, 0 < zeroCount T := eventually_zeroCount_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_simpleCritical_div_of_sameHeight_equiv hES1) tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with T hT
    exact div_le_div_of_nonneg_right (zeroCountSimpleCritical_le_critical T) hT.le
  · filter_upwards [hpos] with T hT
    exact (div_le_one hT).mpr (zeroCountCritical_le_zeroCount T)

end RiemannZeta.PairCorrelation
