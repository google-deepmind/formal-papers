/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hill.Dirichlet
public import PaperLib.Analysis.ODE.Hill.Discriminant

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ordered Periodic and Antiperiodic Hill Spectra, Interlacing, and Shift Covariance

Ordered periodic (`Δ(λ) = 2`) and antiperiodic (`Δ(λ) = -2`) spectra, spectral-band
sign characterization, interlacing with Dirichlet eigenvalues, closed-gap multiplicity-two
characterizations, constant-shift covariance, and free-potential evaluations for the
Carathéodory Hill equation `-y'' + q(x) y = λ y` with `q ∈ L¹([0, 1])`:

1. **Ordered periodic and antiperiodic eigenvalues**: `ODE.hillPeriodicEig`,
   `ODE.hillAntiperiodicEig`, `ODE.hillGapLength`,
   `ODE.hillDiscriminant_hillPeriodicEig`, `ODE.isPeriodicHillEigenvalue_hillPeriodicEig`,
   `ODE.hillDiscriminant_hillAntiperiodicEig`,
   `ODE.isAntiperiodicHillEigenvalue_hillAntiperiodicEig`.
2. **Interlacing, monotonicity, divergence, and exhaustiveness**:
   `λ₀ < μ₀ ≤ D₀ ≤ μ₁ < λ₁ ≤ D₁ ≤ λ₂ < μ₂ ≤ D₂ ≤ μ₃ < ⋯`,
   `ODE.monotone_hillPeriodicEig`, `ODE.monotone_hillAntiperiodicEig`,
   `ODE.tendsto_hillPeriodicEig_atTop`, `ODE.tendsto_hillAntiperiodicEig_atTop`,
   `ODE.isPeriodicHillEigenvalue_iff_exists_hillPeriodicEig`,
   `ODE.isAntiperiodicHillEigenvalue_iff_exists_hillAntiperiodicEig`, and
   `ODE.hillPeriodicEig_odd_eq_even_iff_hillFundMat`,
   `ODE.hillAntiperiodicEig_even_eq_odd_iff_hillFundMat`.
3. **Shift covariance and free-potential values**: `ODE.hillTheta_add_const`,
   `ODE.hillPhi_add_const`, `ODE.hillFundMat_add_const`, `ODE.hillDiscriminant_add_const`,
   `ODE.hillDirichletEig_add_const`, `ODE.hillPeriodicEig_add_const`,
   `ODE.hillAntiperiodicEig_add_const`, `ODE.hillGapLength_add_const`, and exact closed
   forms for `q = 0`.

## Main declarations

* `ODE.hillPeriodicEig`, `ODE.hillAntiperiodicEig`, `ODE.hillGapLength`,
  `ODE.hillGapLength_zero`, `ODE.hillGapLength_odd`, `ODE.hillGapLength_even`,
  `ODE.hillGapLength_nonneg`.
* `ODE.hillDiscriminant_hillPeriodicEig`, `ODE.isPeriodicHillEigenvalue_hillPeriodicEig`,
  `ODE.hillDiscriminant_hillAntiperiodicEig`,
  `ODE.isAntiperiodicHillEigenvalue_hillAntiperiodicEig`.
* `ODE.hillPeriodicEig_zero_lt_hillDirichletEig_zero`,
  `ODE.hillPeriodicEig_zero_lt_hillAntiperiodicEig_zero`,
  `ODE.hillAntiperiodicEig_even_le_hillDirichletEig`,
  `ODE.hillDirichletEig_le_hillAntiperiodicEig_odd`,
  `ODE.hillAntiperiodicEig_even_le_odd`,
  `ODE.hillAntiperiodicEig_odd_lt_hillPeriodicEig_odd`,
  `ODE.hillDirichletEig_lt_hillPeriodicEig_odd`,
  `ODE.hillPeriodicEig_odd_le_hillDirichletEig`,
  `ODE.hillDirichletEig_le_hillPeriodicEig_even`,
  `ODE.hillPeriodicEig_even_lt_hillDirichletEig`,
  `ODE.hillPeriodicEig_odd_le_even`,
  `ODE.hillPeriodicEig_even_lt_hillAntiperiodicEig_even`,
  `ODE.monotone_hillPeriodicEig`, `ODE.monotone_hillAntiperiodicEig`,
  `ODE.tendsto_hillPeriodicEig_atTop`, `ODE.tendsto_hillAntiperiodicEig_atTop`.
* `ODE.isPeriodicHillEigenvalue_iff_exists_hillPeriodicEig`,
  `ODE.isAntiperiodicHillEigenvalue_iff_exists_hillAntiperiodicEig`,
  `ODE.hillPeriodicEig_odd_eq_even_iff_hillFundMat`,
  `ODE.hillAntiperiodicEig_even_eq_odd_iff_hillFundMat`.
* `ODE.hillTheta_add_const`, `ODE.hillThetaDeriv_add_const`,
  `ODE.hillPhi_add_const`, `ODE.hillPhiDeriv_add_const`,
  `ODE.hillFundMat_add_const`, `ODE.hillDiscriminant_add_const`,
  `ODE.hillDirichletEig_add_const`, `ODE.hillPeriodicEig_add_const`,
  `ODE.hillAntiperiodicEig_add_const`, `ODE.hillGapLength_add_const`.
* `ODE.hillDirichletEig_zero`, `ODE.hillPeriodicEig_zero_zero`,
  `ODE.hillPeriodicEig_zero_odd`, `ODE.hillPeriodicEig_zero_even`,
  `ODE.hillAntiperiodicEig_zero_even`, `ODE.hillAntiperiodicEig_zero_odd`,
  `ODE.hillGapLength_zero_potential`.

## References

* Alp Arslan Kıraç, *Some inverse problems associated with Hill operator*, arXiv:1504.06547
  (2015) (source licensed under CC-PDDC).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

section BandMonotonicity

private lemma neg_one_pow_succ_mul_self (k : ℕ) : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_mul_self (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow]

private lemma exists_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x b : ℝ} (hxb : x < b)
    (hd : HasDerivAt f f' x) (hf' : f' < 0) : ∃ y ∈ Ioo x b, f y < f x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hd).eventually (Iio_mem_nhds hf'))
  let y : ℝ := x + min ((b - x) / 2) (δ / 2)
  have hyx : x < y := by
    dsimp only [y]; linarith [lt_min (half_pos (sub_pos.mpr hxb)) (half_pos hδ)]
  have hsl : slope f x y < 0 := hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hyx)]
    dsimp only [y]; linarith [min_le_right ((b - x) / 2) (δ / 2)], hyx.ne'⟩
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hyx), zero_mul, sub_lt_zero] at hsl
  exact ⟨y, ⟨hyx, by dsimp only [y]; linarith [min_le_left ((b - x) / 2) (δ / 2)]⟩, hsl⟩

private lemma strict_lt_of_band_deriv_neg {f f' : ℝ → ℝ} (U : Set ℝ) (hf : Continuous f)
    (hd : ∀ x ∈ U, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ U, |f x| ≤ 2 → f' x < 0)
    {c x₁ x₂ : ℝ} (hc : c ∈ Icc (-2 : ℝ) 2) (hx : x₁ < x₂) (hsub : Icc x₁ x₂ ⊆ U)
    (hf1 : f x₁ ≤ c) : f x₂ < c := by
  have strict_case : ∀ y₁ y₂ : ℝ, y₁ < y₂ → Icc y₁ y₂ ⊆ U → f y₁ < c → f y₂ < c := by
    intro y₁ y₂ hy hyU hfy1; by_contra hge; push Not at hge
    let S : Set ℝ := {t ∈ Icc y₁ y₂ | c ≤ f t}
    have hS_bdd : BddBelow S := ⟨y₁, fun _ ht ↦ ht.1.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S :=
      (isClosed_Icc.inter (isClosed_Ici.preimage hf)).csInf_mem ⟨y₂, ⟨hy.le, le_rfl⟩, hge⟩ hS_bdd
    have hy1_lt_t₀ : y₁ < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun heq ↦ by
      have := ht₀_mem.2; rw [← heq] at this; linarith
    have hft₀_eq : f t₀ = c := le_antisymm (by
      by_contra hgt; push Not at hgt
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hy1_lt_t₀.le hf.continuousOn
        (show c ∈ Icc (f y₁) (f t₀) from ⟨hfy1.le, hgt.le⟩)
      have hteq : t = t₀ :=
        le_antisymm ht.2 (csInf_le hS_bdd ⟨⟨ht.1, ht.2.trans ht₀_mem.1.2⟩, hft.ge⟩)
      subst hteq; linarith) ht₀_mem.2
    have ht₀U : t₀ ∈ U := hyU ht₀_mem.1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp (hd t₀ ht₀U)).eventually
        (Iio_mem_nhds (hneg t₀ ht₀U (by rw [hft₀_eq, abs_le]; exact hc))))
    let t : ℝ := t₀ - min ((t₀ - y₁) / 2) (δ / 2)
    have htt₀ : t < t₀ := by
      dsimp only [t]; linarith [lt_min (half_pos (sub_pos.mpr hy1_lt_t₀)) (half_pos hδ)]
    have hft_lt : f t < c := by
      by_contra hft_ge; push Not at hft_ge
      have hyt : y₁ ≤ t := by dsimp only [t]; linarith [min_le_left ((t₀ - y₁) / 2) (δ / 2)]
      exact absurd (csInf_le hS_bdd ⟨⟨hyt, htt₀.le.trans ht₀_mem.1.2⟩, hft_ge⟩) htt₀.not_ge
    have hsl : slope f t₀ t < 0 := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr htt₀)]
      dsimp only [t]; linarith [min_le_right ((t₀ - y₁) / 2) (δ / 2)], htt₀.ne⟩
    rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr htt₀), zero_mul, sub_pos] at hsl
    linarith [hft₀_eq]
  rcases eq_or_lt_of_le hf1 with hfeq | hflt
  · have hx₁U : x₁ ∈ U := hsub (left_mem_Icc.mpr hx.le)
    obtain ⟨y, hy, hfy⟩ := exists_lt_of_hasDerivAt_neg hx (hd x₁ hx₁U)
      (hneg x₁ hx₁U (by rw [hfeq, abs_le]; exact hc))
    exact strict_case y x₂ hy.2 (fun z hz ↦ hsub ⟨hy.1.le.trans hz.1, hz.2⟩) (hfeq ▸ hfy)
  · exact strict_case x₁ x₂ hx hsub hflt

private lemma strict_gt_of_band_deriv_pos {f f' : ℝ → ℝ} (U : Set ℝ) (hf : Continuous f)
    (hd : ∀ x ∈ U, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ U, |f x| ≤ 2 → 0 < f' x)
    {c x₁ x₂ : ℝ} (hc : c ∈ Icc (-2 : ℝ) 2) (hx : x₁ < x₂) (hsub : Icc x₁ x₂ ⊆ U)
    (hf1 : c ≤ f x₁) : c < f x₂ := by
  linarith [strict_lt_of_band_deriv_neg U (f := fun x ↦ -f x) (f' := fun x ↦ -f' x) hf.neg
    (fun x hxU ↦ (hd x hxU).neg)
    (fun x hxU habs ↦ neg_lt_zero.mpr (hpos x hxU (by simpa [abs_neg] using habs)))
    (c := -c) ⟨by linarith [hc.2], by linarith [hc.1]⟩ hx hsub (neg_le_neg hf1)]

private lemma hillDiscriminantDeriv_neg_of_lt_D0 {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {lam : ℝ} (hlam : lam < hillDirichletEig q 0)
    (habs : |hillDiscriminant q lam| ≤ 2) : hillDiscriminantDeriv q lam < 0 := by
  have h2 : hillPruferAngle q lam 1 < Real.pi := by
    have hlt := strictMono_hillPruferAngle hq hlam
    simpa [hillPruferAngle_hillDirichletEig hq 0] using hlt
  have hφ : 0 < hillPhi q lam 1 := by
    rw [hillPhi_eq_polar hq lam (right_mem_Icc.mpr zero_le_one)]
    exact mul_pos (hillPruferAmp_pos hq lam (right_mem_Icc.mpr zero_le_one))
      (Real.sin_pos_of_pos_of_lt_pi (hillPruferAngle_pos hq lam ⟨zero_lt_one, le_rfl⟩) h2)
  nlinarith [neg_hillPhi_mul_hillDiscriminantDeriv_pos hq (Or.inr ⟨habs, hφ.ne'⟩)]

private lemma sign_hillDiscriminantDeriv_mem_Ioo {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (k : ℕ) {lam : ℝ}
    (hlam : lam ∈ Ioo (hillDirichletEig q k) (hillDirichletEig q (k + 1)))
    (habs : |hillDiscriminant q lam| ≤ 2) : 0 < (-1 : ℝ) ^ k * hillDiscriminantDeriv q lam := by
  have h1 : ((k + 1 : ℕ) : ℝ) * Real.pi < hillPruferAngle q lam 1 := by
    have h : hillPruferAngle q (hillDirichletEig q k) 1 < hillPruferAngle q lam 1 :=
      strictMono_hillPruferAngle hq hlam.1
    rw [hillPruferAngle_hillDirichletEig hq k] at h; push_cast; exact h
  have h2 : hillPruferAngle q lam 1 < ((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi := by
    have h : hillPruferAngle q lam 1 < hillPruferAngle q (hillDirichletEig q (k + 1)) 1 :=
      strictMono_hillPruferAngle hq hlam.2
    rw [hillPruferAngle_hillDirichletEig hq (k + 1)] at h; push_cast at h ⊢; linarith
  let θ : ℝ := hillPruferAngle q lam 1 - ((k + 1 : ℕ) : ℝ) * Real.pi
  have hsin : Real.sin (hillPruferAngle q lam 1) = (-1 : ℝ) ^ (k + 1) * Real.sin θ := by
    rw [show hillPruferAngle q lam 1 = θ + ((k + 1 : ℕ) : ℝ) * Real.pi by dsimp only [θ]; ring]
    exact Real.sin_add_nat_mul_pi θ (k + 1)
  have hφ : 0 < (-1 : ℝ) ^ (k + 1) * hillPhi q lam 1 := by
    rw [hillPhi_eq_polar hq lam (right_mem_Icc.mpr zero_le_one), hsin]
    calc (-1 : ℝ) ^ (k + 1) * (hillPruferAmp q lam 1 * ((-1 : ℝ) ^ (k + 1) * Real.sin θ))
        = ((-1 : ℝ) ^ (k + 1)) ^ 2 * (hillPruferAmp q lam 1 * Real.sin θ) := by ring
      _ = hillPruferAmp q lam 1 * Real.sin θ := by rw [neg_one_pow_succ_mul_self k, one_mul]
      _ > 0 := mul_pos (hillPruferAmp_pos hq lam (right_mem_Icc.mpr zero_le_one))
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hne : hillPhi q lam 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hφ; exact lt_irrefl 0 hφ
  have hprod : 0 < ((-1 : ℝ) ^ (k + 1) * hillPhi q lam 1) *
      ((-1 : ℝ) ^ k * hillDiscriminantDeriv q lam) := by
    rw [show ((-1 : ℝ) ^ (k + 1) * hillPhi q lam 1) * ((-1 : ℝ) ^ k * hillDiscriminantDeriv q lam)
        = ((-1 : ℝ) ^ k) ^ 2 * (-hillPhi q lam 1 * hillDiscriminantDeriv q lam) by
          rw [pow_succ]; ring, neg_one_pow_mul_self k, one_mul]
    exact neg_hillPhi_mul_hillDiscriminantDeriv_pos hq (Or.inr ⟨habs, hne⟩)
  exact (pos_iff_pos_of_mul_pos hprod).mp hφ

end BandMonotonicity

section DefinitionsAndPairStructure

private lemma hillDiscriminant_hillDirichletEig_even_le {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillDiscriminant q (hillDirichletEig q (2 * m)) ≤ -2 := by
  have h := sign_hillDiscriminant_hillDirichletEig hq (2 * m)
  rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]] at h
  linarith

private lemma hillDiscriminant_hillDirichletEig_odd_ge {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    2 ≤ hillDiscriminant q (hillDirichletEig q (2 * m + 1)) := by
  have h := sign_hillDiscriminant_hillDirichletEig hq (2 * m + 1)
  rw [show (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, neg_one_sq, one_pow], one_mul] at h
  exact h

private lemma existsUnique_ground_periodic {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    ∃! lam : ℝ, lam ≤ hillDirichletEig q 0 ∧ hillDiscriminant q lam = 2 := by
  let D₀ := hillDirichletEig q 0
  obtain ⟨B, hB⟩ := tendsto_atBot_atTop.mp (tendsto_hillDiscriminant_atBot hq) 3
  have hlo : 3 ≤ hillDiscriminant q (min B (D₀ - 1)) := hB _ (min_le_left _ _)
  have hD₀ : hillDiscriminant q D₀ ≤ -2 := by
    simpa using hillDiscriminant_hillDirichletEig_even_le hq 0
  obtain ⟨lam₀, hmem, hΔ⟩ := intermediate_value_Icc' ((min_le_right _ _).trans (by linarith))
    (continuous_hillDiscriminant hq).continuousOn
    (show (2 : ℝ) ∈ Icc (hillDiscriminant q D₀) (hillDiscriminant q (min B (D₀ - 1))) from
      ⟨by linarith, by linarith⟩)
  refine ⟨lam₀, ⟨hmem.2, hΔ⟩, fun lam ⟨hlam_le, hlam_Δ⟩ ↦ ?_⟩
  have hlam₀_lt : lam₀ < D₀ := lt_of_le_of_ne hmem.2 fun heq ↦ by rw [heq] at hΔ; linarith
  have hlam_lt : lam < D₀ := lt_of_le_of_ne hlam_le fun heq ↦ by rw [heq] at hlam_Δ; linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strict_lt_of_band_deriv_neg (Iio D₀) (continuous_hillDiscriminant hq)
      (fun x _ ↦ hasDerivAt_hillDiscriminant hq x)
      (fun x hx habs ↦ hillDiscriminantDeriv_neg_of_lt_D0 hq hx habs)
      (c := 2) ⟨by norm_num, le_rfl⟩ hlt (fun z hz ↦ hz.2.trans_lt hlam₀_lt) hlam_Δ.le]
  · linarith [strict_lt_of_band_deriv_neg (Iio D₀) (continuous_hillDiscriminant hq)
      (fun x _ ↦ hasDerivAt_hillDiscriminant hq x)
      (fun x hx habs ↦ hillDiscriminantDeriv_neg_of_lt_D0 hq hx habs)
      (c := 2) ⟨by norm_num, le_rfl⟩ hgt (fun z hz ↦ hz.2.trans_lt hlam_lt) hΔ.le]

/-- The `n`-th periodic Hill eigenvalue `λₙ(q)` (`n = 0, 1, 2, ...`) of `-y'' + q(x) y = λ y`
on `[0, 1]`, characterized by `hillDiscriminant q (λₙ(q)) = 2` (`0` if `q ∉ L¹([0, 1])`). -/
noncomputable def hillPeriodicEig (q : ℝ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if hq : IntervalIntegrable q volume 0 1 then
    match n with
    | 0 => (existsUnique_ground_periodic hq).choose
    | n' + 1 =>
      let m := n' / 2
      if n' % 2 = 0 then
        sInf {lam ∈ Icc (hillDirichletEig q (2 * m)) (hillDirichletEig q (2 * m + 2)) |
          2 ≤ hillDiscriminant q lam}
      else
        sSup {lam ∈ Icc (hillDirichletEig q (2 * m)) (hillDirichletEig q (2 * m + 2)) |
          2 ≤ hillDiscriminant q lam}
  else 0

private noncomputable def antiLeft (q : ℝ → ℝ) : ℕ → ℝ
  | 0 => hillPeriodicEig q 0
  | k + 1 => hillDirichletEig q (2 * k + 1)

/-- The `n`-th antiperiodic Hill eigenvalue `μₙ(q)` (`n = 0, 1, 2, ...`) of `-y'' + q(x) y = λ y`
on `[0, 1]`, characterized by `hillDiscriminant q (μₙ(q)) = -2` (`0` if `q ∉ L¹([0, 1])`). -/
noncomputable def hillAntiperiodicEig (q : ℝ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if hq : IntervalIntegrable q volume 0 1 then
    let m := n / 2
    if n % 2 = 0 then
      sInf {lam ∈ Icc (antiLeft q m) (hillDirichletEig q (2 * m + 1)) |
        hillDiscriminant q lam ≤ -2}
    else
      sSup {lam ∈ Icc (antiLeft q m) (hillDirichletEig q (2 * m + 1)) |
        hillDiscriminant q lam ≤ -2}
  else 0

/-- Length of the `n`-th instability gap (`0` for `n = 0`, `μ_{2m+1} - μ_{2m}` for `n = 2m + 1`,
and `λ_{2m+2} - λ_{2m+1}` for `n = 2m + 2`). -/
@[expose] noncomputable def hillGapLength (q : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if n % 2 = 0 then hillAntiperiodicEig q (n + 1) - hillAntiperiodicEig q n
    else hillPeriodicEig q (n + 1) - hillPeriodicEig q n

@[simp]
theorem hillGapLength_zero (q : ℝ → ℝ) : hillGapLength q 0 = 0 := rfl

@[simp]
theorem hillGapLength_odd (q : ℝ → ℝ) (m : ℕ) :
    hillGapLength q (2 * m + 1) =
      hillAntiperiodicEig q (2 * m + 1) - hillAntiperiodicEig q (2 * m) := by
  simp [hillGapLength, show (2 * m) % 2 = 0 by omega]

@[simp]
theorem hillGapLength_even (q : ℝ → ℝ) (m : ℕ) :
    hillGapLength q (2 * m + 2) =
      hillPeriodicEig q (2 * m + 2) - hillPeriodicEig q (2 * m + 1) := by
  simp [hillGapLength]

private lemma hillPeriodicEig_zero_eq_choose {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    hillPeriodicEig q 0 = (existsUnique_ground_periodic hq).choose := by
  unfold hillPeriodicEig; rw [dite_eq_left hq]

private lemma hillPeriodicEig_odd_eq_sInf {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillPeriodicEig q (2 * m + 1) =
      sInf {lam ∈ Icc (hillDirichletEig q (2 * m)) (hillDirichletEig q (2 * m + 2)) |
        2 ≤ hillDiscriminant q lam} := by
  unfold hillPeriodicEig; rw [dite_eq_left hq]
  simp [show (2 * m) / 2 = m by omega, show (2 * m) % 2 = 0 by omega]

private lemma hillPeriodicEig_even_eq_sSup {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillPeriodicEig q (2 * m + 2) =
      sSup {lam ∈ Icc (hillDirichletEig q (2 * m)) (hillDirichletEig q (2 * m + 2)) |
        2 ≤ hillDiscriminant q lam} := by
  unfold hillPeriodicEig; rw [dite_eq_left hq]; simp [show (2 * m + 1) / 2 = m by omega]

private lemma hillAntiperiodicEig_even_eq_sInf {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillAntiperiodicEig q (2 * m) =
      sInf {lam ∈ Icc (antiLeft q m) (hillDirichletEig q (2 * m + 1)) |
        hillDiscriminant q lam ≤ -2} := by
  unfold hillAntiperiodicEig; rw [dite_eq_left hq]
  simp [show (2 * m) / 2 = m by omega, show (2 * m) % 2 = 0 by omega]

private lemma hillAntiperiodicEig_odd_eq_sSup {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillAntiperiodicEig q (2 * m + 1) =
      sSup {lam ∈ Icc (antiLeft q m) (hillDirichletEig q (2 * m + 1)) |
        hillDiscriminant q lam ≤ -2} := by
  unfold hillAntiperiodicEig; rw [dite_eq_left hq]; simp [show (2 * m + 1) / 2 = m by omega]

private lemma hillPeriodicEig_zero_lt_D0 {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    hillPeriodicEig q 0 < hillDirichletEig q 0 := by
  rw [hillPeriodicEig_zero_eq_choose hq]
  have hspec := (existsUnique_ground_periodic hq).choose_spec.1
  have hD₀ : hillDiscriminant q (hillDirichletEig q 0) ≤ -2 := by
    simpa using hillDiscriminant_hillDirichletEig_even_le hq 0
  exact lt_of_le_of_ne hspec.1 fun heq ↦ by rw [heq] at hspec; linarith

private lemma hillDiscriminant_hillPeriodicEig_zero {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) : hillDiscriminant q (hillPeriodicEig q 0) = 2 := by
  rw [hillPeriodicEig_zero_eq_choose hq]; exact (existsUnique_ground_periodic hq).choose_spec.1.2

private lemma two_lt_hillDiscriminant_of_lt_ground {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) {lam : ℝ} (hlam : lam < hillPeriodicEig q 0) :
    2 < hillDiscriminant q lam := by
  by_contra hle; push Not at hle
  linarith [strict_lt_of_band_deriv_neg (Iio (hillDirichletEig q 0))
    (continuous_hillDiscriminant hq) (fun x _ ↦ hasDerivAt_hillDiscriminant hq x)
    (fun x hx habs ↦ hillDiscriminantDeriv_neg_of_lt_D0 hq hx habs) (c := 2) ⟨by norm_num, le_rfl⟩
    hlam (fun z hz ↦ hz.2.trans_lt (hillPeriodicEig_zero_lt_D0 hq)) hle,
    hillDiscriminant_hillPeriodicEig_zero hq]

private lemma hillFundMat_hillDirichletEig_eq_smul_iff {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (k : ℕ) :
    hillFundMat q (hillDirichletEig q k) 1 =
        ((-1 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ↔
      hillDiscriminant q (hillDirichletEig q k) = 2 * (-1 : ℝ) ^ (k + 1) ∧
        hillDiscriminantDeriv q (hillDirichletEig q k) = 0 := by
  set D := hillDirichletEig q k; set s : ℝ := (-1 : ℝ) ^ (k + 1)
  have hs_mul : s * s = 1 := by simpa [sq] using neg_one_pow_succ_mul_self k
  constructor
  · intro hM
    have h00 := congrFun (congrFun hM 0) 0; have h10 := congrFun (congrFun hM 1) 0
    have h01 := congrFun (congrFun hM 0) 1; have h11 := congrFun (congrFun hM 1) 1
    rw [hillFundMat_def] at h00 h10 h01 h11
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, mul_one, mul_zero] at h00 h10 h01 h11
    exact ⟨by rw [hillDiscriminant_def, h00, h11]; ring,
      by rw [hillDiscriminantDeriv_def, h00, h10, h01, h11]; ring⟩
  · rintro ⟨hΔ, hΔ'⟩
    have hB : hillPhi q D 1 = 0 := hillPhi_hillDirichletEig hq k
    have hdet := det_hillFundMat_eq_one hq D (right_mem_Icc.mpr zero_le_one)
    rw [Matrix.det_fin_two, hillFundMat_def] at hdet; dsimp at hdet
    rw [hB, zero_mul, sub_zero] at hdet
    set a : ℝ := s * hillPhiDeriv q D 1
    have ha : 0 < a := sign_hillPhiDeriv_hillDirichletEig hq k
    have hθ_inv : s * hillTheta q D 1 = a⁻¹ := eq_inv_of_mul_eq_one_right <| by
      calc a * (s * hillTheta q D 1)
          = (s * s) * (hillTheta q D 1 * hillPhiDeriv q D 1) := by dsimp only [a]; ring
        _ = 1 := by rw [hs_mul, hdet, mul_one]
    have hsum : a⁻¹ + a = 2 := by
      calc a⁻¹ + a = s * (hillTheta q D 1 + hillPhiDeriv q D 1) := by
            rw [← hθ_inv]; dsimp only [a]; ring
        _ = s * hillDiscriminant q D := by rw [hillDiscriminant_def]
        _ = 2 := by rw [hΔ]; linear_combination 2 * hs_mul
    have ha1 : a = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp <| by
      have h := congrArg (· * a) hsum; rw [add_mul, inv_mul_cancel₀ ha.ne'] at h; linarith)
    have hD_eq : hillPhiDeriv q D 1 = s := by
      calc hillPhiDeriv q D 1 = (s * s) * hillPhiDeriv q D 1 := by rw [hs_mul, one_mul]
        _ = s := by linear_combination s * ha1
    have hA_eq : hillTheta q D 1 = s := by
      calc hillTheta q D 1 = (s * s) * hillTheta q D 1 := by rw [hs_mul, one_mul]
        _ = s * a⁻¹ := by rw [mul_assoc, hθ_inv]
        _ = s := by rw [ha1, inv_one, mul_one]
    have hφ_pos : 0 < ∫ u in (0 : ℝ)..1, hillPhi q D u ^ 2 := by
      obtain ⟨t, ht, hne⟩ := (isRealHillSolOn_hillPhi hq D).complex.exists_ne_zero_of_init_ne_zero
        zero_lt_one (Or.inr (by simp))
      exact intervalIntegral.integral_pos zero_lt_one
        ((isRealHillSolOn_hillPhi hq D).continuousOn.pow 2) (fun _ _ ↦ sq_nonneg _)
        ⟨t, ht, sq_pos_iff.mpr (Complex.ofReal_ne_zero.mp hne)⟩
    have hC_eq : hillThetaDeriv q D 1 = 0 := (mul_eq_zero.mp <| by
      rwa [hillDiscriminantDeriv_def, hA_eq, hD_eq, hB, sub_self, zero_mul, zero_mul,
        sub_zero, zero_add] at hΔ').resolve_right hφ_pos.ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp [hillFundMat_def, hA_eq, hB, hC_eq, hD_eq]

private structure HillPairProps (q : ℝ → ℝ) (A D B ℓ u target : ℝ) : Prop where
  ord : A < ℓ ∧ ℓ ≤ D ∧ D ≤ u ∧ u < B
  val_eq : hillDiscriminant q ℓ = target ∧ hillDiscriminant q u = target
  roots : ∀ lam ∈ Icc A B, hillDiscriminant q lam = target → lam = ℓ ∨ lam = u
  at_D : hillFundMat q D 1 = (target / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) → ℓ = D ∧ u = D
  eq_iff : ℓ = u ↔ hillFundMat q ℓ 1 = (target / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma pair_sublevel_props {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (k : ℕ)
    {A B : ℝ} (hAD : A < hillDirichletEig q k) (hDB : hillDirichletEig q k < B)
    (hA_gt : -2 < (-1 : ℝ) ^ k * hillDiscriminant q A)
    (hB_gt : -2 < (-1 : ℝ) ^ k * hillDiscriminant q B)
    (hderiv_left : ∀ x ∈ Ioo A (hillDirichletEig q k),
      |(-1 : ℝ) ^ k * hillDiscriminant q x| ≤ 2 → (-1 : ℝ) ^ k * hillDiscriminantDeriv q x < 0)
    (hderiv_right : ∀ x ∈ Ioo (hillDirichletEig q k) B,
      |(-1 : ℝ) ^ k * hillDiscriminant q x| ≤ 2 → 0 < (-1 : ℝ) ^ k * hillDiscriminantDeriv q x)
    (hD_unique : ∀ x ∈ Ioo A B, hillPhi q x 1 = 0 → x = hillDirichletEig q k) :
    let D := hillDirichletEig q k; let s : ℝ := (-1 : ℝ) ^ k
    let S : Set ℝ := {lam ∈ Icc A B | s * hillDiscriminant q lam ≤ -2}
    let ℓ := sInf S; let u := sSup S
    (A < ℓ ∧ ℓ ≤ D ∧ D ≤ u ∧ u < B) ∧
    (s * hillDiscriminant q ℓ = -2 ∧ s * hillDiscriminant q u = -2) ∧
    (∀ lam ∈ Icc A B, s * hillDiscriminant q lam = -2 → lam = ℓ ∨ lam = u) ∧
    (hillFundMat q D 1 = (-s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) → ℓ = D ∧ u = D) ∧
    (ℓ = u ↔ hillFundMat q ℓ 1 = (-s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro D s S ℓ u
  let f : ℝ → ℝ := fun x ↦ s * hillDiscriminant q x
  let f' : ℝ → ℝ := fun x ↦ s * hillDiscriminantDeriv q x
  have hf_cont : Continuous f := continuous_const.mul (continuous_hillDiscriminant hq)
  have hf_deriv : ∀ x, HasDerivAt f (f' x) x := fun x ↦
    (hasDerivAt_hillDiscriminant hq x).const_mul s
  have hD_le : f D ≤ -2 := by
    have hsign := sign_hillDiscriminant_hillDirichletEig hq k
    have heq : (-1 : ℝ) ^ (k + 1) * hillDiscriminant q D = -f D := by
      dsimp only [f, s]; rw [pow_succ]; ring
    linarith
  have hD_mem : D ∈ S := ⟨⟨hAD.le, hDB.le⟩, hD_le⟩
  have hS_ne : S.Nonempty := ⟨D, hD_mem⟩
  have hS_bddB : BddBelow S := ⟨A, fun _ hx ↦ hx.1.1⟩
  have hS_bddA : BddAbove S := ⟨B, fun _ hx ↦ hx.1.2⟩
  have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hf_cont)
  have hℓ_mem : ℓ ∈ S := hS_cl.csInf_mem hS_ne hS_bddB
  have hu_mem : u ∈ S := hS_cl.csSup_mem hS_ne hS_bddA
  have hA_lt_ℓ : A < ℓ := lt_of_le_of_ne hℓ_mem.1.1 fun heq ↦ by
    have := hℓ_mem.2; rw [← heq] at this; linarith
  have hℓ_le_D : ℓ ≤ D := csInf_le hS_bddB hD_mem
  have hD_le_u : D ≤ u := le_csSup hS_bddA hD_mem
  have hu_lt_B : u < B := lt_of_le_of_ne hu_mem.1.2 fun heq ↦ by
    have := hu_mem.2; rw [heq] at this; linarith
  have hfℓ : f ℓ = -2 := le_antisymm hℓ_mem.2 <| by
    by_contra hlt; push Not at hlt
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hA_lt_ℓ.le hf_cont.continuousOn
      (show (-2 : ℝ) ∈ Icc (f ℓ) (f A) from ⟨hlt.le, hA_gt.le⟩)
    have hteq : t = ℓ := le_antisymm ht.2 (csInf_le hS_bddB ⟨⟨ht.1, ht.2.trans hℓ_mem.1.2⟩, hft.le⟩)
    subst hteq; linarith
  have hfu : f u = -2 := le_antisymm hu_mem.2 <| by
    by_contra hlt; push Not at hlt
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hu_lt_B.le hf_cont.continuousOn
      (show (-2 : ℝ) ∈ Icc (f u) (f B) from ⟨hlt.le, hB_gt.le⟩)
    have hteq : t = u := le_antisymm (le_csSup hS_bddA ⟨⟨hu_mem.1.1.trans ht.1, ht.2⟩, hft.le⟩) ht.1
    subst hteq; linarith
  have hleft_gt : ∀ lam ∈ Ico A ℓ, -2 < f lam := fun lam hlam ↦ by
    by_contra hle; push Not at hle
    exact absurd (csInf_le hS_bddB ⟨⟨hlam.1, hlam.2.le.trans hℓ_mem.1.2⟩, hle⟩) hlam.2.not_ge
  have hright_gt : ∀ lam ∈ Ioc u B, -2 < f lam := fun lam hlam ↦ by
    by_contra hle; push Not at hle
    exact absurd (le_csSup hS_bddA ⟨⟨hu_mem.1.1.trans hlam.1.le, hlam.2⟩, hle⟩) hlam.1.not_ge
  have hIoo_lt_D : ∀ lam ∈ Ioo ℓ D, f lam < -2 := fun lam hlam ↦
    strict_lt_of_band_deriv_neg (Ioo A D) hf_cont (fun x _ ↦ hf_deriv x) hderiv_left
      (c := -2) ⟨le_rfl, by norm_num⟩ hlam.1
      (fun z hz ↦ ⟨hA_lt_ℓ.trans_le hz.1, hz.2.trans_lt hlam.2⟩) hfℓ.le
  have hIoo_gt_D : ∀ lam ∈ Ioo D u, f lam < -2 := fun lam hlam ↦ by
    by_contra hle; push Not at hle
    linarith [strict_gt_of_band_deriv_pos (Ioo D B) hf_cont (fun x _ ↦ hf_deriv x) hderiv_right
      (c := -2) ⟨le_rfl, by norm_num⟩ hlam.2
      (fun z hz ↦ ⟨hlam.1.trans_le hz.1, hz.2.trans_lt hu_lt_B⟩) hle]
  have hs_sq : s * s = 1 := by simpa [sq] using neg_one_pow_mul_self k
  have hneg_s : (-1 : ℝ) ^ (k + 1) = -s := by dsimp only [s]; rw [pow_succ]; ring
  have hsmul_of_ext : hillDiscriminantDeriv q D = 0 → f D = -2 →
      hillFundMat q D 1 = (-s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun hΔ'0 hfD ↦ by
    have hΔ_eq : hillDiscriminant q D = 2 * (-1 : ℝ) ^ (k + 1) := by
      calc hillDiscriminant q D = (s * s) * hillDiscriminant q D := by rw [hs_sq, one_mul]
        _ = s * f D := by dsimp only [f]; ring
        _ = 2 * (-1 : ℝ) ^ (k + 1) := by rw [hfD]; dsimp only [s]; rw [pow_succ]; ring
    simpa [hneg_s] using (hillFundMat_hillDirichletEig_eq_smul_iff hq k).mpr ⟨hΔ_eq, hΔ'0⟩
  have hM_D_imp : hillFundMat q D 1 = (-s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) → ℓ = D ∧ u = D := by
    intro hM
    obtain ⟨δ, hδ, hloc⟩ := hillDiscriminant_strictLocalExtremum_of_eq_smul hq
      (by rw [neg_sq]; exact neg_one_pow_mul_self k) hM
    have hloc' : ∀ μ, 0 < |μ - D| → |μ - D| < δ → -2 < f μ := fun μ hp hl ↦ by
      have h := hloc μ hp hl
      rw [show (-s) * (hillDiscriminant q μ - 2 * (-s)) = -(f μ + 2) by
        dsimp only [f]; linear_combination -(2 * hs_sq)] at h
      linarith
    refine ⟨le_antisymm hℓ_le_D ?_, le_antisymm ?_ hD_le_u⟩
    · by_contra hlt; push Not at hlt
      let μ := D - min ((D - ℓ) / 2) (δ / 2)
      have hμ2 : μ < D := by
        dsimp only [μ]; linarith [lt_min (half_pos (sub_pos.mpr hlt)) (half_pos hδ)]
      linarith [hIoo_lt_D μ ⟨by dsimp only [μ]; linarith [min_le_left ((D - ℓ) / 2) (δ / 2)], hμ2⟩,
        hloc' μ (abs_pos.mpr (sub_ne_zero.mpr hμ2.ne)) (by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hμ2)]
          dsimp only [μ]; linarith [min_le_right ((D - ℓ) / 2) (δ / 2)])]
    · by_contra hlt; push Not at hlt
      let μ := D + min ((u - D) / 2) (δ / 2)
      have hμ1 : D < μ := by
        dsimp only [μ]; linarith [lt_min (half_pos (sub_pos.mpr hlt)) (half_pos hδ)]
      linarith [hIoo_gt_D μ ⟨hμ1, by dsimp only [μ]; linarith [min_le_left ((u - D) / 2) (δ / 2)]⟩,
        hloc' μ (abs_pos.mpr (sub_ne_zero.mpr hμ1.ne')) (by
          rw [abs_of_pos (sub_pos.mpr hμ1)]
          dsimp only [μ]; linarith [min_le_right ((u - D) / 2) (δ / 2)])]
  have hIoo_lt : ∀ lam ∈ Ioo ℓ u, f lam < -2 := fun lam hlam ↦ by
    rcases lt_trichotomy lam D with hlt | heq | hgt
    · exact hIoo_lt_D lam ⟨hlam.1, hlt⟩
    · have hD_mem_Ioo : D ∈ Ioo ℓ u := heq ▸ hlam
      by_contra hle; push Not at hle
      have hfD : f D = -2 := le_antisymm hD_le (heq ▸ hle)
      have hlocmax : IsLocalMax f D := by
        rw [IsLocalMax, IsMaxFilter, eventually_iff_exists_mem]
        let δ' := min (D - ℓ) (u - D)
        have hδ' : 0 < δ' := lt_min (sub_pos.mpr hD_mem_Ioo.1) (sub_pos.mpr hD_mem_Ioo.2)
        refine ⟨Ioo (D - δ') (D + δ'), Ioo_mem_nhds (by linarith) (by linarith), fun t ht ↦ ?_⟩
        rcases lt_trichotomy t D with h1 | rfl | h2
        · rw [hfD]; exact (hIoo_lt_D t ⟨by linarith [ht.1, min_le_left (D - ℓ) (u - D)], h1⟩).le
        · exact le_rfl
        · rw [hfD]; exact (hIoo_gt_D t ⟨h2, by linarith [ht.2, min_le_right (D - ℓ) (u - D)]⟩).le
      have hΔ'0 := (mul_eq_zero.mp (hlocmax.hasDerivAt_eq_zero (hf_deriv D))).resolve_left
        (pow_ne_zero k (by norm_num))
      linarith [(hM_D_imp (hsmul_of_ext hΔ'0 hfD)).1, hD_mem_Ioo.1]
    · exact hIoo_gt_D lam ⟨hgt, hlam.2⟩
  have hroots : ∀ lam ∈ Icc A B, f lam = -2 → lam = ℓ ∨ lam = u := fun lam hlam _ ↦ by
    rcases lt_trichotomy lam ℓ with h1 | rfl | h2
    · exfalso; linarith [hleft_gt lam ⟨hlam.1, h1⟩]
    · exact Or.inl rfl
    · rcases lt_trichotomy lam u with h3 | rfl | h4
      · exfalso; linarith [hIoo_lt lam ⟨h2, h3⟩]
      · exact Or.inr rfl
      · exfalso; linarith [hright_gt lam ⟨h4, hlam.2⟩]
  have heq_iff : ℓ = u ↔ hillFundMat q ℓ 1 = (-s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    constructor
    · intro hlu
      have hℓD : ℓ = D := le_antisymm hℓ_le_D (hlu.symm ▸ hD_le_u)
      have hlocmin : IsLocalMin f D := by
        rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
        let δ' := min (D - A) (B - D)
        have hδ' : 0 < δ' := lt_min (sub_pos.mpr hAD) (sub_pos.mpr hDB)
        refine ⟨Ioo (D - δ') (D + δ'), Ioo_mem_nhds (by linarith) (by linarith), fun t ht ↦ ?_⟩
        have htAB : t ∈ Icc A B := ⟨by linarith [ht.1, min_le_left (D - A) (B - D)],
          by linarith [ht.2, min_le_right (D - A) (B - D)]⟩
        rcases lt_trichotomy t D with h1 | rfl | h2
        · rw [← hℓD, hfℓ]; exact (hleft_gt t ⟨htAB.1, hℓD.symm ▸ h1⟩).le
        · exact le_rfl
        · rw [← hℓD, hfℓ]; exact (hright_gt t ⟨(hlu ▸ hℓD) ▸ h2, htAB.2⟩).le
      have hΔ'0 := (mul_eq_zero.mp (hlocmin.hasDerivAt_eq_zero (hf_deriv D))).resolve_left
        (pow_ne_zero k (by norm_num))
      simpa [← hℓD] using hsmul_of_ext hΔ'0 (by rw [← hℓD, hfℓ])
    · intro hM
      have hφ0 : hillPhi q ℓ 1 = 0 := by
        have h01 := congrFun (congrFun hM 0) 1; rw [hillFundMat_def] at h01; simpa using h01
      have hℓD : ℓ = D := hD_unique ℓ ⟨hA_lt_ℓ, hℓ_le_D.trans_lt hDB⟩ hφ0
      rw [hℓD] at hM; obtain ⟨h1, h2⟩ := hM_D_imp hM; rw [h1, h2]
  exact ⟨⟨hA_lt_ℓ, hℓ_le_D, hD_le_u, hu_lt_B⟩, ⟨hfℓ, hfu⟩, hroots, hM_D_imp, heq_iff⟩

private lemma hillPhi_unique_Ioo {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (k : ℕ)
    {A : ℝ} (hA_ge : (k : ℝ) * Real.pi ≤ hillPruferAngle q A 1) {x : ℝ}
    (hx : x ∈ Ioo A (hillDirichletEig q (k + 1))) (hφ : hillPhi q x 1 = 0) :
    x = hillDirichletEig q k := by
  have h1 : (k : ℝ) * Real.pi < hillPruferAngle q x 1 :=
    hA_ge.trans_lt (strictMono_hillPruferAngle hq hx.1)
  have h2 : hillPruferAngle q x 1 < ((k : ℝ) + 2) * Real.pi := by
    have hlt : hillPruferAngle q x 1 < hillPruferAngle q (hillDirichletEig q (k + 1)) 1 :=
      strictMono_hillPruferAngle hq hx.2
    rw [hillPruferAngle_hillDirichletEig hq (k + 1)] at hlt; push_cast at hlt ⊢; linarith
  obtain ⟨j, hj⟩ := (hillPhi_eq_zero_iff_hillPruferAngle hq x (right_mem_Icc.mpr zero_le_one)).mp hφ
  rw [hj] at h1 h2
  have hj1 : (k : ℤ) < j := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < j)
  have hj2 : j < (k : ℤ) + 2 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (j : ℝ) < k + 2)
  rw [show j = (k : ℤ) + 1 by omega] at hj
  exact ((hillDirichletEig_eq_iff hq k x).mpr (by push_cast at hj ⊢; exact hj)).symm

private lemma antiperiodic_pair_props {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    HillPairProps q (antiLeft q m) (hillDirichletEig q (2 * m)) (hillDirichletEig q (2 * m + 1))
      (hillAntiperiodicEig q (2 * m)) (hillAntiperiodicEig q (2 * m + 1)) (-2) := by
  let a := antiLeft q m
  let D := hillDirichletEig q (2 * m)
  let B := hillDirichletEig q (2 * m + 1)
  have hAD : a < D := by
    cases m with
    | zero => exact hillPeriodicEig_zero_lt_D0 hq
    | succ k => exact strictMono_hillDirichletEig hq (by omega)
  have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  have ha_gt : -2 < (-1 : ℝ) ^ (2 * m) * hillDiscriminant q a := by
    rw [hpow, one_mul]
    cases m with
    | zero => rw [show a = hillPeriodicEig q 0 from rfl, hillDiscriminant_hillPeriodicEig_zero hq]
              norm_num
    | succ k => dsimp only [a, antiLeft]; linarith [hillDiscriminant_hillDirichletEig_odd_ge hq k]
  have hderiv_left : ∀ x ∈ Ioo a D, |(-1 : ℝ) ^ (2 * m) * hillDiscriminant q x| ≤ 2 →
      (-1 : ℝ) ^ (2 * m) * hillDiscriminantDeriv q x < 0 := fun x hx habs ↦ by
    rw [hpow, one_mul] at habs ⊢
    cases m with
    | zero => exact hillDiscriminantDeriv_neg_of_lt_D0 hq hx.2 habs
    | succ k =>
      have hd := sign_hillDiscriminantDeriv_mem_Ioo hq (2 * k + 1) hx habs
      rw [show (-1 : ℝ) ^ (2 * k + 1) = -1 by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]] at hd; linarith
  have hD_unique : ∀ x ∈ Ioo a B, hillPhi q x 1 = 0 → x = D := fun x hx hφ ↦
    hillPhi_unique_Ioo hq (2 * m) (by
      cases m with
      | zero => simp only [mul_zero, CharP.cast_eq_zero, zero_mul]
                exact (hillPruferAngle_pos hq a ⟨zero_lt_one, le_rfl⟩).le
      | succ k => dsimp only [a, antiLeft]; rw [hillPruferAngle_hillDirichletEig hq (2 * k + 1)]
                  push_cast; linarith) hx hφ
  obtain ⟨h1, h2, h3, h4, h5⟩ := pair_sublevel_props hq (2 * m) hAD
    (strictMono_hillDirichletEig hq (by omega)) ha_gt
    (by rw [hpow, one_mul]; linarith [hillDiscriminant_hillDirichletEig_odd_ge hq m])
    hderiv_left (fun x hx habs ↦ by
      rw [hpow, one_mul] at habs ⊢
      simpa [hpow] using sign_hillDiscriminantDeriv_mem_Ioo hq (2 * m) hx habs)
    hD_unique
  simp only [hpow, one_mul, neg_one_smul] at h1 h2 h3 h4 h5
  rw [← hillAntiperiodicEig_even_eq_sInf hq m,
    ← hillAntiperiodicEig_odd_eq_sSup hq m] at h1 h2 h3 h4 h5
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;>
    simpa [show ((-2 : ℝ) / 2) = -1 by norm_num, neg_one_smul] using (by assumption)

private lemma periodic_pair_props {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    HillPairProps q (hillDirichletEig q (2 * m)) (hillDirichletEig q (2 * m + 1))
      (hillDirichletEig q (2 * m + 2)) (hillPeriodicEig q (2 * m + 1))
      (hillPeriodicEig q (2 * m + 2)) 2 := by
  let A := hillDirichletEig q (2 * m); let D := hillDirichletEig q (2 * m + 1)
  let B := hillDirichletEig q (2 * m + 2)
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hB_gt : -2 < (-1 : ℝ) ^ (2 * m + 1) * hillDiscriminant q B := by
    have hB := hillDiscriminant_hillDirichletEig_even_le hq (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hB; rw [hpow, neg_one_mul]; linarith
  have hderiv_left : ∀ x ∈ Ioo A D, |(-1 : ℝ) ^ (2 * m + 1) * hillDiscriminant q x| ≤ 2 →
      (-1 : ℝ) ^ (2 * m + 1) * hillDiscriminantDeriv q x < 0 := fun x hx habs ↦ by
    rw [hpow, neg_one_mul, abs_neg] at habs; rw [hpow, neg_one_mul, neg_lt_zero]
    have hd := sign_hillDiscriminantDeriv_mem_Ioo hq (2 * m) hx habs
    rwa [show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul] at hd
  have hD_unique : ∀ x ∈ Ioo A B, hillPhi q x 1 = 0 → x = D := fun x hx hφ ↦
    hillPhi_unique_Ioo hq (2 * m + 1) (by
      dsimp only [A]; rw [hillPruferAngle_hillDirichletEig hq (2 * m)]; push_cast; linarith) hx hφ
  obtain ⟨h1, h2, h3, h4, h5⟩ := pair_sublevel_props hq (2 * m + 1)
    (strictMono_hillDirichletEig hq (by omega)) (strictMono_hillDirichletEig hq (by omega))
    (by rw [hpow, neg_one_mul]; linarith [hillDiscriminant_hillDirichletEig_even_le hq m])
    hB_gt hderiv_left (fun x hx habs ↦ by
      rw [hpow, neg_one_mul, abs_neg] at habs
      exact sign_hillDiscriminantDeriv_mem_Ioo hq (2 * m + 1) hx habs) hD_unique
  simp only [hpow, neg_one_mul, neg_neg, one_smul] at h1 h2 h3 h4 h5
  have hset : {lam ∈ Icc A B | -hillDiscriminant q lam ≤ -2} =
      {lam ∈ Icc A B | 2 ≤ hillDiscriminant q lam} := by
    ext lam; simp only [mem_ofPred_eq, neg_le_neg_iff]
  rw [hset, ← hillPeriodicEig_odd_eq_sInf hq m,
    ← hillPeriodicEig_even_eq_sSup hq m] at h1 h2 h3 h4 h5
  refine ⟨h1, ⟨by linarith [h2.1], by linarith [h2.2]⟩, fun lam hl heq ↦ h3 lam hl (by linarith),
    ?_, ?_⟩ <;> simpa [show ((2 : ℝ) / 2) = 1 by norm_num] using (by assumption)

end DefinitionsAndPairStructure

/-! ### 1. Discriminant Equations and Spectral Membership -/

section SpectralMembership

/-- The `n`-th periodic Hill eigenvalue satisfies `hillDiscriminant q (hillPeriodicEig q n) = 2`. -/
theorem hillDiscriminant_hillPeriodicEig {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (n : ℕ) : hillDiscriminant q (hillPeriodicEig q n) = 2 := by
  rcases n with _ | n'
  · exact hillDiscriminant_hillPeriodicEig_zero hq
  · rcases Nat.even_or_odd' n' with ⟨m, rfl | rfl⟩
    · exact (periodic_pair_props hq m).val_eq.1
    · exact (periodic_pair_props hq m).val_eq.2

/-- Every `hillPeriodicEig q n` is a periodic Hill eigenvalue. -/
theorem isPeriodicHillEigenvalue_hillPeriodicEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (n : ℕ) :
    IsPeriodicHillEigenvalue q (hillPeriodicEig q n) :=
  (isPeriodicHillEigenvalue_iff_hillDiscriminant_eq_two hq _).mpr
    (hillDiscriminant_hillPeriodicEig hq n)

/-- The `n`-th antiperiodic Hill eigenvalue satisfies
`hillDiscriminant q (hillAntiperiodicEig q n) = -2`. -/
theorem hillDiscriminant_hillAntiperiodicEig {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (n : ℕ) : hillDiscriminant q (hillAntiperiodicEig q n) = -2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact (antiperiodic_pair_props hq m).val_eq.1
  · exact (antiperiodic_pair_props hq m).val_eq.2

/-- Every `hillAntiperiodicEig q n` is an antiperiodic Hill eigenvalue. -/
theorem isAntiperiodicHillEigenvalue_hillAntiperiodicEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (n : ℕ) :
    IsAntiperiodicHillEigenvalue q (hillAntiperiodicEig q n) :=
  (isAntiperiodicHillEigenvalue_iff_hillDiscriminant_eq_neg_two hq _).mpr
    (hillDiscriminant_hillAntiperiodicEig hq n)

end SpectralMembership

/-! ### 2. Interlacing, Monotonicity, Divergence, and Gap Nonnegativity -/

section InterlacingAndMonotonicity

/-- Strict ordering `λ₀ < D₀`. -/
theorem hillPeriodicEig_zero_lt_hillDirichletEig_zero {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) : hillPeriodicEig q 0 < hillDirichletEig q 0 :=
  hillPeriodicEig_zero_lt_D0 hq

/-- Strict ordering `λ₀ < μ₀`. -/
theorem hillPeriodicEig_zero_lt_hillAntiperiodicEig_zero {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) : hillPeriodicEig q 0 < hillAntiperiodicEig q 0 :=
  (antiperiodic_pair_props hq 0).ord.1

/-- Ordering `μ_{2m} ≤ D_{2m}`. -/
theorem hillAntiperiodicEig_even_le_hillDirichletEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillAntiperiodicEig q (2 * m) ≤ hillDirichletEig q (2 * m) :=
  (antiperiodic_pair_props hq m).ord.2.1

/-- Ordering `D_{2m} ≤ μ_{2m+1}`. -/
theorem hillDirichletEig_le_hillAntiperiodicEig_odd {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillDirichletEig q (2 * m) ≤ hillAntiperiodicEig q (2 * m + 1) :=
  (antiperiodic_pair_props hq m).ord.2.2.1

/-- Ordering `μ_{2m} ≤ μ_{2m+1}`. -/
theorem hillAntiperiodicEig_even_le_odd {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillAntiperiodicEig q (2 * m) ≤ hillAntiperiodicEig q (2 * m + 1) :=
  (hillAntiperiodicEig_even_le_hillDirichletEig hq m).trans
    (hillDirichletEig_le_hillAntiperiodicEig_odd hq m)

/-- Strict ordering `D_{2m} < λ_{2m+1}`. -/
theorem hillDirichletEig_lt_hillPeriodicEig_odd {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillDirichletEig q (2 * m) < hillPeriodicEig q (2 * m + 1) :=
  (periodic_pair_props hq m).ord.1

/-- Ordering `λ_{2m+1} ≤ D_{2m+1}`. -/
theorem hillPeriodicEig_odd_le_hillDirichletEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillPeriodicEig q (2 * m + 1) ≤ hillDirichletEig q (2 * m + 1) :=
  (periodic_pair_props hq m).ord.2.1

/-- Ordering `D_{2m+1} ≤ λ_{2m+2}`. -/
theorem hillDirichletEig_le_hillPeriodicEig_even {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillDirichletEig q (2 * m + 1) ≤ hillPeriodicEig q (2 * m + 2) :=
  (periodic_pair_props hq m).ord.2.2.1

/-- Strict ordering `λ_{2m+2} < D_{2m+2}`. -/
theorem hillPeriodicEig_even_lt_hillDirichletEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillPeriodicEig q (2 * m + 2) < hillDirichletEig q (2 * m + 2) :=
  (periodic_pair_props hq m).ord.2.2.2

/-- Ordering `λ_{2m+1} ≤ λ_{2m+2}`. -/
theorem hillPeriodicEig_odd_le_even {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillPeriodicEig q (2 * m + 1) ≤ hillPeriodicEig q (2 * m + 2) :=
  (hillPeriodicEig_odd_le_hillDirichletEig hq m).trans
    (hillDirichletEig_le_hillPeriodicEig_even hq m)

/-- Strict interlacing `μ_{2m+1} < λ_{2m+1}` across the `(2m, 2m+1)` Dirichlet interval. -/
theorem hillAntiperiodicEig_odd_lt_hillPeriodicEig_odd {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillAntiperiodicEig q (2 * m + 1) < hillPeriodicEig q (2 * m + 1) := by
  have hD_le_mu := hillDirichletEig_le_hillAntiperiodicEig_odd hq m
  have hD_lt_lam := hillDirichletEig_lt_hillPeriodicEig_odd hq m
  have hmu_lt_D1 := (antiperiodic_pair_props hq m).ord.2.2.2
  rcases eq_or_lt_of_le hD_le_mu with heq | hlt
  · rw [← heq]; exact hD_lt_lam
  · by_contra hle; push Not at hle
    have hlt' : hillPeriodicEig q (2 * m + 1) < hillAntiperiodicEig q (2 * m + 1) :=
      lt_of_le_of_ne hle fun heq ↦ by
        have h1 := hillDiscriminant_hillPeriodicEig hq (2 * m + 1)
        rw [heq] at h1; linarith [hillDiscriminant_hillAntiperiodicEig hq (2 * m + 1)]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    linarith [strict_gt_of_band_deriv_pos
      (Ioo (hillDirichletEig q (2 * m)) (hillDirichletEig q (2 * m + 1)))
      (continuous_hillDiscriminant hq) (fun x _ ↦ hasDerivAt_hillDiscriminant hq x)
      (fun x hx habs ↦ by simpa [hpow] using sign_hillDiscriminantDeriv_mem_Ioo hq (2 * m) hx habs)
      (c := 2) ⟨by norm_num, le_rfl⟩ hlt'
      (fun z hz ↦ ⟨hD_lt_lam.trans_le hz.1, hz.2.trans_lt hmu_lt_D1⟩)
      (hillDiscriminant_hillPeriodicEig hq (2 * m + 1)).ge,
      hillDiscriminant_hillAntiperiodicEig hq (2 * m + 1)]

/-- Strict interlacing `λ_{2m+2} < μ_{2m+2}` across the `(2m+1, 2m+2)` Dirichlet interval. -/
theorem hillPeriodicEig_even_lt_hillAntiperiodicEig_even {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillPeriodicEig q (2 * m + 2) < hillAntiperiodicEig q (2 * m + 2) := by
  have hD_le_lam := hillDirichletEig_le_hillPeriodicEig_even hq m
  have hD_lt_mu : hillDirichletEig q (2 * m + 1) < hillAntiperiodicEig q (2 * m + 2) := by
    simpa [antiLeft, show 2 * (m + 1) = 2 * m + 2 by ring] using
      (antiperiodic_pair_props hq (m + 1)).ord.1
  have hlam_lt_D2 := hillPeriodicEig_even_lt_hillDirichletEig hq m
  rcases eq_or_lt_of_le hD_le_lam with heq | hlt
  · rw [← heq]; exact hD_lt_mu
  · by_contra hle; push Not at hle
    have hlt' : hillAntiperiodicEig q (2 * m + 2) < hillPeriodicEig q (2 * m + 2) :=
      lt_of_le_of_ne hle fun heq ↦ by
        have h2 := hillDiscriminant_hillAntiperiodicEig hq (2 * m + 2)
        rw [heq] at h2; linarith [hillDiscriminant_hillPeriodicEig hq (2 * m + 2)]
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    linarith [strict_lt_of_band_deriv_neg
      (Ioo (hillDirichletEig q (2 * m + 1)) (hillDirichletEig q (2 * m + 2)))
      (continuous_hillDiscriminant hq) (fun x _ ↦ hasDerivAt_hillDiscriminant hq x)
      (fun x hx habs ↦ by
        have hd := sign_hillDiscriminantDeriv_mem_Ioo hq (2 * m + 1) hx habs
        rw [hpow] at hd; linarith)
      (c := -2) ⟨le_rfl, by norm_num⟩ hlt'
      (fun z hz ↦ ⟨hD_lt_mu.trans_le hz.1, hz.2.trans_lt hlam_lt_D2⟩)
      (hillDiscriminant_hillAntiperiodicEig hq (2 * m + 2)).le,
      hillDiscriminant_hillPeriodicEig hq (2 * m + 2)]

/-- Monotonicity of the periodic Hill eigenvalue sequence `n ↦ hillPeriodicEig q n`. -/
theorem monotone_hillPeriodicEig {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Monotone (hillPeriodicEig q) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases n with _ | n'
  · exact ((hillPeriodicEig_zero_lt_hillDirichletEig_zero hq).trans
      (hillDirichletEig_lt_hillPeriodicEig_odd hq 0)).le
  · rcases Nat.even_or_odd' n' with ⟨m, rfl | rfl⟩
    · exact hillPeriodicEig_odd_le_even hq m
    · have h1 := hillPeriodicEig_even_lt_hillAntiperiodicEig_even hq m
      have h2 := hillAntiperiodicEig_even_le_odd hq (m + 1)
      have h3 := hillAntiperiodicEig_odd_lt_hillPeriodicEig_odd hq (m + 1)
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring,
        show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, show 2 * (m + 1) = 2 * m + 2 by ring] at *
      linarith

/-- Monotonicity of the antiperiodic Hill eigenvalue sequence `n ↦ hillAntiperiodicEig q n`. -/
theorem monotone_hillAntiperiodicEig {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Monotone (hillAntiperiodicEig q) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hillAntiperiodicEig_even_le_odd hq m
  · have h1 := hillAntiperiodicEig_odd_lt_hillPeriodicEig_odd hq m
    have h2 := hillPeriodicEig_odd_le_even hq m
    have h3 := hillPeriodicEig_even_lt_hillAntiperiodicEig_even hq m
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]; linarith

/-- Divergence `hillPeriodicEig q n → +∞` as `n → ∞`. -/
theorem tendsto_hillPeriodicEig_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (hillPeriodicEig q) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp (tendsto_atTop.mp (tendsto_hillDirichletEig_atTop hq) B)
  refine ⟨2 * K + 2, fun n hn ↦ ?_⟩
  linarith [hK (2 * K + 1) (by omega), hillDirichletEig_le_hillPeriodicEig_even hq K,
    monotone_hillPeriodicEig hq hn]

/-- Divergence `hillAntiperiodicEig q n → +∞` as `n → ∞`. -/
theorem tendsto_hillAntiperiodicEig_atTop {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Tendsto (hillAntiperiodicEig q) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  obtain ⟨K, hK⟩ :=
    Filter.eventually_atTop.mp (tendsto_atTop.mp (tendsto_hillDirichletEig_atTop hq) B)
  refine ⟨2 * K + 1, fun n hn ↦ ?_⟩
  linarith [hK (2 * K) (by omega), hillDirichletEig_le_hillAntiperiodicEig_odd hq K,
    monotone_hillAntiperiodicEig hq hn]

/-- Nonnegativity of every gap length `hillGapLength q n`. -/
theorem hillGapLength_nonneg (q : ℝ → ℝ) (n : ℕ) : 0 ≤ hillGapLength q n := by
  by_cases hq : IntervalIntegrable q volume 0 1
  · rcases n with _ | n'
    · simp
    · rcases Nat.even_or_odd' n' with ⟨m, rfl | rfl⟩
      · rw [hillGapLength_odd]; linarith [hillAntiperiodicEig_even_le_odd hq m]
      · rw [hillGapLength_even]; linarith [hillPeriodicEig_odd_le_even hq m]
  · rcases n with _ | n'
    · simp
    · rcases Nat.even_or_odd' n' with ⟨m, rfl | rfl⟩
      · rw [hillGapLength_odd]; unfold hillAntiperiodicEig; simp [dite_eq_right hq]
      · rw [hillGapLength_even]; unfold hillPeriodicEig; simp [dite_eq_right hq]

end InterlacingAndMonotonicity

/-! ### 3. Spectral Exhaustiveness and Multiplicity-Two Characterizations -/

section ExhaustivenessAndMultiplicityTwo

/-- Exhaustiveness of the ordered periodic Hill spectrum: `lam` is a periodic Hill eigenvalue
if and only if `lam = hillPeriodicEig q n` for some `n : ℕ`. -/
theorem isPeriodicHillEigenvalue_iff_exists_hillPeriodicEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    IsPeriodicHillEigenvalue q lam ↔ ∃ n : ℕ, lam = hillPeriodicEig q n := by
  constructor
  · intro hper
    have hΔ := (isPeriodicHillEigenvalue_iff_hillDiscriminant_eq_two hq lam).mp hper
    by_cases hle0 : lam ≤ hillDirichletEig q 0
    · refine ⟨0, ?_⟩
      rw [hillPeriodicEig_zero_eq_choose hq]
      exact (existsUnique_ground_periodic hq).unique ⟨hle0, hΔ⟩
        (existsUnique_ground_periodic hq).choose_spec.1
    · have hgt0 : hillDirichletEig q 0 < lam := lt_of_not_ge hle0
      have hex : ∃ k : ℕ, lam ≤ hillDirichletEig q (2 * k) := by
        obtain ⟨K, hK⟩ :=
          Filter.eventually_atTop.mp (tendsto_atTop.mp (tendsto_hillDirichletEig_atTop hq) lam)
        exact ⟨K, hK (2 * K) (by omega)⟩
      classical
      let k := Nat.find hex
      have hk_spec : lam ≤ hillDirichletEig q (2 * k) := Nat.find_spec hex
      have hk_ne : k ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk_spec; linarith
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      rw [hm_eq] at hk_spec
      have hm_lt : hillDirichletEig q (2 * m) < lam := by
        by_contra hle; push Not at hle
        exact absurd (Nat.find_min hex (by omega : m < k)) (not_not.mpr hle)
      rcases (periodic_pair_props hq m).roots lam ⟨hm_lt.le, hk_spec⟩ hΔ with rfl | rfl
      · exact ⟨2 * m + 1, rfl⟩
      · exact ⟨2 * m + 2, rfl⟩
  · rintro ⟨n, rfl⟩; exact isPeriodicHillEigenvalue_hillPeriodicEig hq n

/-- Exhaustiveness of the ordered antiperiodic Hill spectrum: `lam` is an antiperiodic Hill
eigenvalue if and only if `lam = hillAntiperiodicEig q n` for some `n : ℕ`. -/
theorem isAntiperiodicHillEigenvalue_iff_exists_hillAntiperiodicEig {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (lam : ℝ) :
    IsAntiperiodicHillEigenvalue q lam ↔ ∃ n : ℕ, lam = hillAntiperiodicEig q n := by
  constructor
  · intro hanti
    have hΔ := (isAntiperiodicHillEigenvalue_iff_hillDiscriminant_eq_neg_two hq lam).mp hanti
    have hgt_lam0 : hillPeriodicEig q 0 < lam := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith [hillDiscriminant_hillPeriodicEig_zero hq]
      · linarith [two_lt_hillDiscriminant_of_lt_ground hq hlt]
    have hex : ∃ m : ℕ, lam ≤ hillDirichletEig q (2 * m + 1) := by
      obtain ⟨K, hK⟩ :=
        Filter.eventually_atTop.mp (tendsto_atTop.mp (tendsto_hillDirichletEig_atTop hq) lam)
      exact ⟨K, hK (2 * K + 1) (by omega)⟩
    classical
    let m := Nat.find hex
    have ha_le : antiLeft q m ≤ lam := by
      by_cases hm0 : m = 0
      · rw [hm0]; exact hgt_lam0.le
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        rw [hk, antiLeft]; by_contra hlt; push Not at hlt
        exact absurd (Nat.find_min hex (by omega : k < m)) (not_not.mpr hlt.le)
    rcases (antiperiodic_pair_props hq m).roots lam ⟨ha_le, Nat.find_spec hex⟩ hΔ with heq | heq
    · exact ⟨2 * m, heq⟩
    · exact ⟨2 * m + 1, heq⟩
  · rintro ⟨n, rfl⟩; exact isAntiperiodicHillEigenvalue_hillAntiperiodicEig hq n

/-- Closed periodic gap characterization: `λ_{2m+1} = λ_{2m+2}` if and only if the monodromy
matrix at `λ_{2m+1}` is the identity `1` (geometric multiplicity two). -/
theorem hillPeriodicEig_odd_eq_even_iff_hillFundMat {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillPeriodicEig q (2 * m + 1) = hillPeriodicEig q (2 * m + 2) ↔
      hillFundMat q (hillPeriodicEig q (2 * m + 1)) 1 = 1 := by
  simpa [show ((2 : ℝ) / 2) = 1 by norm_num] using (periodic_pair_props hq m).eq_iff

/-- Closed antiperiodic gap characterization: `μ_{2m} = μ_{2m+1}` if and only if the monodromy
matrix at `μ_{2m}` is `-1` (geometric multiplicity two). -/
theorem hillAntiperiodicEig_even_eq_odd_iff_hillFundMat {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (m : ℕ) :
    hillAntiperiodicEig q (2 * m) = hillAntiperiodicEig q (2 * m + 1) ↔
      hillFundMat q (hillAntiperiodicEig q (2 * m)) 1 = -1 := by
  simpa [show ((-2 : ℝ) / 2) = -1 by norm_num, neg_one_smul] using
    (antiperiodic_pair_props hq m).eq_iff

end ExhaustivenessAndMultiplicityTwo

/-! ### 4. Constant-Shift Covariance and Free-Potential Evaluations -/

section ShiftCovarianceAndFreePotential

private lemma isRealHillSolOn_shift {q y y' : ℝ → ℝ} {lam c : ℝ}
    (h : IsRealHillSolOn q lam y y' 0 1) :
    IsRealHillSolOn (fun t ↦ q t + c) (lam + c) y y' 0 1 := by
  rw [isRealHillSolOn_iff]
  refine ⟨h.le, h.continuousOn, h.continuousOn_deriv, fun t ht ↦ ⟨h.eq_add_integral ht, ?_⟩⟩
  rw [show (fun s ↦ (q s + c - (lam + c)) * y s) = fun s ↦ (q s - lam) * y s by ext s; ring]
  exact h.deriv_eq_add_integral ht

private lemma hillTheta_add_const_pair {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c lam : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillTheta (fun t ↦ q t + c) (lam + c) x = hillTheta q lam x ∧
      hillThetaDeriv (fun t ↦ q t + c) (lam + c) x = hillThetaDeriv q lam x := by
  have hqc : IntervalIntegrable (fun t ↦ q t + c) volume 0 1 := hq.add intervalIntegrable_const
  have hz := ((isRealHillSolOn_hillTheta hqc (lam + c)).sub
    (isRealHillSolOn_shift (c := c) (isRealHillSolOn_hillTheta hq lam)) hqc).eqOn_zero_of_init_zero
    hqc (by simp) (by simp) x hx
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

private lemma hillPhi_add_const_pair {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c lam : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhi (fun t ↦ q t + c) (lam + c) x = hillPhi q lam x ∧
      hillPhiDeriv (fun t ↦ q t + c) (lam + c) x = hillPhiDeriv q lam x := by
  have hqc : IntervalIntegrable (fun t ↦ q t + c) volume 0 1 := hq.add intervalIntegrable_const
  have hz := ((isRealHillSolOn_hillPhi hqc (lam + c)).sub
    (isRealHillSolOn_shift (c := c) (isRealHillSolOn_hillPhi hq lam)) hqc).eqOn_zero_of_init_zero
    hqc (by simp) (by simp) x hx
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

/-- Shift covariance of `hillTheta`. -/
theorem hillTheta_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (c lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillTheta (fun t ↦ q t + c) (lam + c) x = hillTheta q lam x :=
  (hillTheta_add_const_pair hq c lam hx).1

/-- Shift covariance of `hillThetaDeriv`. -/
theorem hillThetaDeriv_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (c lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillThetaDeriv (fun t ↦ q t + c) (lam + c) x = hillThetaDeriv q lam x :=
  (hillTheta_add_const_pair hq c lam hx).2

/-- Shift covariance of `hillPhi`. -/
theorem hillPhi_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (c lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhi (fun t ↦ q t + c) (lam + c) x = hillPhi q lam x :=
  (hillPhi_add_const_pair hq c lam hx).1

/-- Shift covariance of `hillPhiDeriv`. -/
theorem hillPhiDeriv_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (c lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhiDeriv (fun t ↦ q t + c) (lam + c) x = hillPhiDeriv q lam x :=
  (hillPhi_add_const_pair hq c lam hx).2

/-- Shift covariance of the fundamental matrix `hillFundMat`. -/
theorem hillFundMat_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (c lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillFundMat (fun t ↦ q t + c) (lam + c) x = hillFundMat q lam x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hillFundMat_def, hillTheta_add_const hq c lam hx,
      hillThetaDeriv_add_const hq c lam hx, hillPhi_add_const hq c lam hx,
      hillPhiDeriv_add_const hq c lam hx]

/-- Shift covariance of the Hill discriminant `hillDiscriminant`. -/
theorem hillDiscriminant_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c lam : ℝ) : hillDiscriminant (fun t ↦ q t + c) (lam + c) = hillDiscriminant q lam := by
  have hx : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  rw [hillDiscriminant_def, hillDiscriminant_def, hillTheta_add_const hq c lam hx,
    hillPhiDeriv_add_const hq c lam hx]

private lemma hillPruferAngle_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c lam : ℝ) : hillPruferAngle (fun t ↦ q t + c) (lam + c) 1 = hillPruferAngle q lam 1 := by
  let q' : ℝ → ℝ := fun t ↦ q t + c; let lam' : ℝ := lam + c
  have hqc : IntervalIntegrable q' volume 0 1 := hq.add intervalIntegrable_const
  let δ : ℝ → ℝ := fun t ↦ hillPruferAngle q' lam' t - hillPruferAngle q lam t
  have hδ_c : ContinuousOn δ (Icc 0 1) :=
    (continuousOn_hillPruferAngle hqc lam').sub (continuousOn_hillPruferAngle hq lam)
  have hsin_eq : ∀ t ∈ Icc (0 : ℝ) 1, Real.sin (δ t) = 0 := fun t ht ↦ by
    have hamp : hillPruferAmp q' lam' t = hillPruferAmp q lam t := by
      rw [hillPruferAmp_def, hillPruferAmp_def, hillPhi_add_const hq c lam ht,
        hillPhiDeriv_add_const hq c lam ht]
    have hr := hillPruferAmp_pos hq lam ht
    have hsin := mul_left_cancel₀ hr.ne' <| by
      calc hillPruferAmp q lam t * Real.sin (hillPruferAngle q' lam' t)
          = hillPruferAmp q' lam' t * Real.sin (hillPruferAngle q' lam' t) := by rw [hamp]
        _ = hillPhi q' lam' t := (hillPhi_eq_polar hqc lam' ht).symm
        _ = hillPhi q lam t := hillPhi_add_const hq c lam ht
        _ = hillPruferAmp q lam t * Real.sin (hillPruferAngle q lam t) := hillPhi_eq_polar hq lam ht
    have hcos := mul_left_cancel₀ hr.ne' <| by
      calc hillPruferAmp q lam t * Real.cos (hillPruferAngle q' lam' t)
          = hillPruferAmp q' lam' t * Real.cos (hillPruferAngle q' lam' t) := by rw [hamp]
        _ = hillPhiDeriv q' lam' t := (hillPhiDeriv_eq_polar hqc lam' ht).symm
        _ = hillPhiDeriv q lam t := hillPhiDeriv_add_const hq c lam ht
        _ = hillPruferAmp q lam t * Real.cos (hillPruferAngle q lam t) :=
            hillPhiDeriv_eq_polar hq lam ht
    dsimp only [δ]; rw [Real.sin_sub, hsin, hcos]; ring
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (hsin_eq 1 (right_mem_Icc.mpr zero_le_one))
  have hk0 : k = 0 := by
    by_contra hne; have hδ0 : δ 0 = 0 := by simp [δ]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      obtain ⟨t, ht, hdt⟩ := intermediate_value_Icc' zero_le_one hδ_c
        (show -(Real.pi / 2) ∈ Icc (δ 1) (δ 0) from
          ⟨by rw [← hk]; nlinarith [Real.pi_pos], by rw [hδ0]; linarith [Real.pi_pos]⟩)
      have hs := hsin_eq t ht; rw [hdt, Real.sin_neg, Real.sin_pi_div_two] at hs; norm_num at hs
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      obtain ⟨t, ht, hdt⟩ := intermediate_value_Icc zero_le_one hδ_c
        (show Real.pi / 2 ∈ Icc (δ 0) (δ 1) from
          ⟨by rw [hδ0]; linarith [Real.pi_pos], by rw [← hk]; nlinarith [Real.pi_pos]⟩)
      have hs := hsin_eq t ht; rw [hdt, Real.sin_pi_div_two] at hs; norm_num at hs
  rw [hk0, Int.cast_zero, zero_mul] at hk; exact sub_eq_zero.mp hk.symm

/-- Shift covariance of Dirichlet eigenvalues `hillDirichletEig`. -/
theorem hillDirichletEig_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c : ℝ) (k : ℕ) : hillDirichletEig (fun x ↦ q x + c) k = hillDirichletEig q k + c := by
  have hqc : IntervalIntegrable (fun x ↦ q x + c) volume 0 1 := hq.add intervalIntegrable_const
  rw [hillDirichletEig_eq_iff hqc k (hillDirichletEig q k + c),
    hillPruferAngle_add_const hq c (hillDirichletEig q k), hillPruferAngle_hillDirichletEig hq k]

private lemma sInf_shift_eq {S S' : Set ℝ} {c : ℝ} (hS : S.Nonempty) (hB : BddBelow S)
    (heq : ∀ x, x ∈ S' ↔ x - c ∈ S) : sInf S' = sInf S + c := by
  have hS' : S'.Nonempty := let ⟨x, hx⟩ := hS; ⟨x + c, (heq (x + c)).mpr (by simpa using hx)⟩
  have hB' : BddBelow S' := let ⟨b, hb⟩ := hB; ⟨b + c, fun x hx ↦ by linarith [hb ((heq x).mp hx)]⟩
  refine le_antisymm ?_ (le_csInf hS' fun x hx ↦ by linarith [csInf_le hB ((heq x).mp hx)])
  have hle : sInf S' - c ≤ sInf S :=
    le_csInf hS fun x hx ↦ by linarith [csInf_le hB' ((heq (x + c)).mpr (by simpa using hx))]
  linarith

private lemma sSup_shift_eq {S S' : Set ℝ} {c : ℝ} (hS : S.Nonempty) (hB : BddAbove S)
    (heq : ∀ x, x ∈ S' ↔ x - c ∈ S) : sSup S' = sSup S + c := by
  have hS' : S'.Nonempty := let ⟨x, hx⟩ := hS; ⟨x + c, (heq (x + c)).mpr (by simpa using hx)⟩
  have hB' : BddAbove S' := let ⟨b, hb⟩ := hB; ⟨b + c, fun x hx ↦ by linarith [hb ((heq x).mp hx)]⟩
  refine le_antisymm (csSup_le hS' fun x hx ↦ by linarith [le_csSup hB ((heq x).mp hx)]) ?_
  have hle : sSup S ≤ sSup S' - c :=
    csSup_le hS fun x hx ↦ by linarith [le_csSup hB' ((heq (x + c)).mpr (by simpa using hx))]
  linarith

private lemma mem_shift_sublevel_iff {Δ Δ' : ℝ → ℝ} {a b c : ℝ} (P : ℝ → Prop) {x : ℝ}
    (hP : ∀ y, P (Δ' y) ↔ P (Δ (y - c))) :
    x ∈ {lam ∈ Icc (a + c) (b + c) | P (Δ' lam)} ↔
      x - c ∈ {lam ∈ Icc a b | P (Δ lam)} := by
  simp only [mem_ofPred_eq, mem_Icc, hP]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩

/-- Shift covariance of periodic eigenvalues `hillPeriodicEig`. -/
theorem hillPeriodicEig_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c : ℝ) (n : ℕ) : hillPeriodicEig (fun x ↦ q x + c) n = hillPeriodicEig q n + c := by
  have hqc : IntervalIntegrable (fun x ↦ q x + c) volume 0 1 := hq.add intervalIntegrable_const
  have hP : ∀ y, (2 ≤ hillDiscriminant (fun t ↦ q t + c) y) ↔
      (2 ≤ hillDiscriminant q (y - c)) := fun y ↦ by
    rw [show hillDiscriminant (fun t ↦ q t + c) y = hillDiscriminant q (y - c) by
      simpa [sub_add_cancel] using hillDiscriminant_add_const hq c (y - c)]
  rcases n with _ | n'
  · rw [hillPeriodicEig_zero_eq_choose hqc, hillPeriodicEig_zero_eq_choose hq]
    have h0 := (existsUnique_ground_periodic hq).choose_spec.1
    exact (existsUnique_ground_periodic hqc).unique (existsUnique_ground_periodic hqc).choose_spec.1
      ⟨by linarith [h0.1, hillDirichletEig_add_const hq c 0],
        by rw [hillDiscriminant_add_const hq c, h0.2]⟩
  · have hne : ({lam ∈ Icc (hillDirichletEig q (2 * (n' / 2)))
        (hillDirichletEig q (2 * (n' / 2) + 2)) | 2 ≤ hillDiscriminant q lam}).Nonempty :=
      ⟨hillDirichletEig q (2 * (n' / 2) + 1),
        ⟨(strictMono_hillDirichletEig hq (by omega)).le,
          (strictMono_hillDirichletEig hq (by omega)).le⟩,
        hillDiscriminant_hillDirichletEig_odd_ge hq (n' / 2)⟩
    rcases Nat.even_or_odd' n' with ⟨m, rfl | rfl⟩
    · rw [hillPeriodicEig_odd_eq_sInf hqc m, hillPeriodicEig_odd_eq_sInf hq m,
        hillDirichletEig_add_const hq c, hillDirichletEig_add_const hq c]
      exact sInf_shift_eq (by simpa [show (2 * m) / 2 = m by omega] using hne)
        ⟨hillDirichletEig q (2 * m), fun _ hx ↦ hx.1.1⟩
        fun _ ↦ mem_shift_sublevel_iff (2 ≤ ·) hP
    · rw [hillPeriodicEig_even_eq_sSup hqc m, hillPeriodicEig_even_eq_sSup hq m,
        hillDirichletEig_add_const hq c, hillDirichletEig_add_const hq c]
      exact sSup_shift_eq (by simpa [show (2 * m + 1) / 2 = m by omega] using hne)
        ⟨hillDirichletEig q (2 * m + 2), fun _ hx ↦ hx.1.2⟩
        fun _ ↦ mem_shift_sublevel_iff (2 ≤ ·) hP

/-- Shift covariance of antiperiodic eigenvalues `hillAntiperiodicEig`. -/
theorem hillAntiperiodicEig_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c : ℝ) (n : ℕ) : hillAntiperiodicEig (fun x ↦ q x + c) n = hillAntiperiodicEig q n + c := by
  have hqc : IntervalIntegrable (fun x ↦ q x + c) volume 0 1 := hq.add intervalIntegrable_const
  have ha_eq : ∀ m : ℕ, antiLeft (fun x ↦ q x + c) m = antiLeft q m + c := fun m ↦ by
    cases m with
    | zero => exact hillPeriodicEig_add_const hq c 0
    | succ k => exact hillDirichletEig_add_const hq c (2 * k + 1)
  have ha_le : ∀ m : ℕ, antiLeft q m ≤ hillDirichletEig q (2 * m) := fun m ↦ by
    cases m with
    | zero => exact (hillPeriodicEig_zero_lt_hillDirichletEig_zero hq).le
    | succ k => exact (strictMono_hillDirichletEig hq (by omega)).le
  have hP : ∀ y, (hillDiscriminant (fun t ↦ q t + c) y ≤ -2) ↔
      (hillDiscriminant q (y - c) ≤ -2) := fun y ↦ by
    rw [show hillDiscriminant (fun t ↦ q t + c) y = hillDiscriminant q (y - c) by
      simpa [sub_add_cancel] using hillDiscriminant_add_const hq c (y - c)]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [hillAntiperiodicEig_even_eq_sInf hqc m, hillAntiperiodicEig_even_eq_sInf hq m,
      ha_eq m, hillDirichletEig_add_const hq c]
    exact sInf_shift_eq ⟨hillDirichletEig q (2 * m),
      ⟨ha_le m, (strictMono_hillDirichletEig hq (by omega)).le⟩,
      hillDiscriminant_hillDirichletEig_even_le hq m⟩ ⟨antiLeft q m, fun _ hx ↦ hx.1.1⟩
      fun _ ↦ mem_shift_sublevel_iff (· ≤ -2) hP
  · rw [hillAntiperiodicEig_odd_eq_sSup hqc m, hillAntiperiodicEig_odd_eq_sSup hq m,
      ha_eq m, hillDirichletEig_add_const hq c]
    exact sSup_shift_eq ⟨hillDirichletEig q (2 * m),
      ⟨ha_le m, (strictMono_hillDirichletEig hq (by omega)).le⟩,
      hillDiscriminant_hillDirichletEig_even_le hq m⟩
      ⟨hillDirichletEig q (2 * m + 1), fun _ hx ↦ hx.1.2⟩
      fun _ ↦ mem_shift_sublevel_iff (· ≤ -2) hP

/-- Shift invariance of every gap length `hillGapLength`. -/
theorem hillGapLength_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    (c : ℝ) (n : ℕ) : hillGapLength (fun x ↦ q x + c) n = hillGapLength q n := by
  rcases n with _ | n'
  · simp
  · rcases Nat.even_or_odd' n' with ⟨m, rfl | rfl⟩
    · rw [hillGapLength_odd, hillGapLength_odd, hillAntiperiodicEig_add_const hq c,
        hillAntiperiodicEig_add_const hq c]; ring
    · rw [hillGapLength_even, hillGapLength_even, hillPeriodicEig_add_const hq c,
        hillPeriodicEig_add_const hq c]; ring

private lemma integrable_zero_01 : IntervalIntegrable (0 : ℝ → ℝ) volume 0 1 :=
  (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 1)

private lemma hillFundMat_zero_nat_pi_sq {n : ℕ} (hn : 0 < n) :
    hillFundMat 0 (((n : ℝ) * Real.pi) ^ 2) 1 =
      ((-1 : ℝ) ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hq0 := integrable_zero_01; let s : ℝ := (n : ℝ) * Real.pi
  have hs : 0 < s := mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos
  have hx : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hθ := (isRealHillSolOn_hillTheta hq0 (s ^ 2)).eq_voc_trig hs.ne' hq0 hx
  have hθ' := (isRealHillSolOn_hillTheta hq0 (s ^ 2)).deriv_eq_voc_trig s hq0 hx
  have hφ := (isRealHillSolOn_hillPhi hq0 (s ^ 2)).eq_voc_trig hs.ne' hq0 hx
  have hφ' := (isRealHillSolOn_hillPhi hq0 (s ^ 2)).deriv_eq_voc_trig s hq0 hx
  simp only [hillTheta_zero, hillThetaDeriv_zero, hillPhi_zero, hillPhiDeriv_zero,
    sub_zero, mul_one, zero_div, zero_mul, Pi.zero_apply, mul_zero,
    intervalIntegral.integral_zero, add_zero, one_mul, zero_add] at hθ hθ' hφ hφ'
  dsimp only [s] at hθ hθ' hφ hφ'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hillFundMat_def, hθ, hθ', hφ, hφ', Real.sin_nat_mul_pi n, Real.cos_nat_mul_pi n]

/-- Concrete Dirichlet eigenvalues of the free potential `q = 0`:
`hillDirichletEig 0 k = ((k + 1) * π)^2`. -/
theorem hillDirichletEig_zero (k : ℕ) : hillDirichletEig 0 k = (((k : ℝ) + 1) * Real.pi) ^ 2 := by
  have hq0 := integrable_zero_01
  let s : ℝ := ((k : ℝ) + 1) * Real.pi; have hs : 0 < s := by positivity
  have hφ := (isRealHillSolOn_hillPhi hq0 (s ^ 2)).eq_voc_trig hs.ne' hq0
    (right_mem_Icc.mpr zero_le_one)
  simp only [hillPhi_zero, hillPhiDeriv_zero, sub_zero, zero_mul, one_div, zero_add,
    Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, zero_div, add_zero, mul_one] at hφ
  have hsin0 : Real.sin s = 0 := by
    rw [show s = ((k + 1 : ℕ) : ℝ) * Real.pi by dsimp only [s]; push_cast; ring]
    exact Real.sin_nat_mul_pi (k + 1)
  obtain ⟨j, hj⟩ := (hillPhi_eq_zero_iff_hillPruferAngle hq0 (s ^ 2)
    (right_mem_Icc.mpr zero_le_one)).mp (by rw [hφ, hsin0, mul_zero])
  have hmod := abs_hillModPruferAngle_sub_le hq0 hs
  simp only [Pi.zero_apply, abs_zero, intervalIntegral.integral_zero, zero_div] at hmod
  have hdist := abs_hillPruferAngle_sub_hillModPruferAngle_lt hq0 hs (right_mem_Icc.mpr zero_le_one)
  rw [sub_eq_zero.mp (abs_nonpos_iff.mp hmod), hj] at hdist
  have hpi : |((j : ℝ) - ((k : ℝ) + 1)) * Real.pi| < Real.pi / 2 := by
    simpa [s, sub_mul] using hdist
  rw [abs_mul, abs_of_pos Real.pi_pos] at hpi
  have hjk : |((j : ℤ) : ℝ) - (((k + 1 : ℕ) : ℤ) : ℝ)| < 1 / 2 := by
    push_cast; nlinarith [Real.pi_pos]
  have hj_lt : (j : ℤ) < (k + 1 : ℕ) + 1 := by
    exact_mod_cast (by linarith [(abs_lt.mp hjk).2] :
      ((j : ℤ) : ℝ) < (((k + 1 : ℕ) : ℤ) : ℝ) + 1)
  have hj_gt : ((k + 1 : ℕ) : ℤ) - 1 < j := by
    exact_mod_cast (by linarith [(abs_lt.mp hjk).1] : (((k + 1 : ℕ) : ℤ) : ℝ) - 1 < (j : ℝ))
  rw [show j = ((k + 1 : ℕ) : ℤ) by omega] at hj
  exact (hillDirichletEig_eq_iff hq0 k (s ^ 2)).mpr (by push_cast at hj ⊢; exact hj)

/-- Ground periodic eigenvalue of the free potential `q = 0`. -/
theorem hillPeriodicEig_zero_zero : hillPeriodicEig 0 0 = 0 := by
  have hq0 := integrable_zero_01; rw [hillPeriodicEig_zero_eq_choose hq0]
  have hD0 : (0 : ℝ) ≤ hillDirichletEig 0 0 := by rw [hillDirichletEig_zero 0]; positivity
  exact (existsUnique_ground_periodic hq0).unique (existsUnique_ground_periodic hq0).choose_spec.1
    ⟨hD0, by simpa using hillDiscriminant_zero_sq 0⟩

private lemma hillPeriodicEig_zero_pair (m : ℕ) :
    hillPeriodicEig 0 (2 * m + 1) = (((2 * m + 2 : ℝ)) * Real.pi) ^ 2 ∧
      hillPeriodicEig 0 (2 * m + 2) = (((2 * m + 2 : ℝ)) * Real.pi) ^ 2 := by
  have hq0 := integrable_zero_01
  have hD : hillDirichletEig 0 (2 * m + 1) = (((2 * m + 2 : ℕ) : ℝ) * Real.pi) ^ 2 := by
    rw [hillDirichletEig_zero (2 * m + 1)]; push_cast; ring_nf
  have hM := hillFundMat_zero_nat_pi_sq (n := 2 * m + 2) (by omega)
  rw [show (-1 : ℝ) ^ (2 * m + 2) = 1 by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, neg_one_sq, one_pow],
    one_smul, ← hD] at hM
  obtain ⟨h1, h2⟩ := (periodic_pair_props hq0 m).at_D (by simpa using hM)
  exact ⟨by rw [h1, hD]; push_cast; ring_nf, by rw [h2, hD]; push_cast; ring_nf⟩

/-- Odd periodic eigenvalues of the free potential `q = 0`:
`hillPeriodicEig 0 (2 * m + 1) = ((2 * m + 2) * π)^2`. -/
theorem hillPeriodicEig_zero_odd (m : ℕ) :
    hillPeriodicEig 0 (2 * m + 1) = (((2 * m + 2 : ℝ)) * Real.pi) ^ 2 :=
  (hillPeriodicEig_zero_pair m).1

/-- Even periodic eigenvalues of the free potential `q = 0`:
`hillPeriodicEig 0 (2 * m + 2) = ((2 * m + 2) * π)^2`. -/
theorem hillPeriodicEig_zero_even (m : ℕ) :
    hillPeriodicEig 0 (2 * m + 2) = (((2 * m + 2 : ℝ)) * Real.pi) ^ 2 :=
  (hillPeriodicEig_zero_pair m).2

private lemma hillAntiperiodicEig_zero_pair (m : ℕ) :
    hillAntiperiodicEig 0 (2 * m) = (((2 * m + 1 : ℝ)) * Real.pi) ^ 2 ∧
      hillAntiperiodicEig 0 (2 * m + 1) = (((2 * m + 1 : ℝ)) * Real.pi) ^ 2 := by
  have hq0 := integrable_zero_01
  have hD : hillDirichletEig 0 (2 * m) = (((2 * m + 1 : ℕ) : ℝ) * Real.pi) ^ 2 := by
    rw [hillDirichletEig_zero (2 * m)]; push_cast; ring_nf
  have hM := hillFundMat_zero_nat_pi_sq (n := 2 * m + 1) (by omega)
  rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul],
    neg_one_smul, ← hD] at hM
  obtain ⟨h1, h2⟩ := (antiperiodic_pair_props hq0 m).at_D
    (by simpa [show ((-2 : ℝ) / 2) = -1 by norm_num, neg_one_smul] using hM)
  exact ⟨by rw [h1, hD]; push_cast; ring_nf, by rw [h2, hD]; push_cast; ring_nf⟩

/-- Even antiperiodic eigenvalues of the free potential `q = 0`:
`hillAntiperiodicEig 0 (2 * m) = ((2 * m + 1) * π)^2`. -/
theorem hillAntiperiodicEig_zero_even (m : ℕ) :
    hillAntiperiodicEig 0 (2 * m) = (((2 * m + 1 : ℝ)) * Real.pi) ^ 2 :=
  (hillAntiperiodicEig_zero_pair m).1

/-- Odd antiperiodic eigenvalues of the free potential `q = 0`:
`hillAntiperiodicEig 0 (2 * m + 1) = ((2 * m + 1) * π)^2`. -/
theorem hillAntiperiodicEig_zero_odd (m : ℕ) :
    hillAntiperiodicEig 0 (2 * m + 1) = (((2 * m + 1 : ℝ)) * Real.pi) ^ 2 :=
  (hillAntiperiodicEig_zero_pair m).2

/-- All instability gaps vanish identically for the free potential `q = 0`. -/
theorem hillGapLength_zero_potential (n : ℕ) : hillGapLength 0 n = 0 := by
  rcases n with _ | n'
  · simp
  · rcases Nat.even_or_odd' n' with ⟨m, rfl | rfl⟩
    · rw [hillGapLength_odd, hillAntiperiodicEig_zero_odd, hillAntiperiodicEig_zero_even, sub_self]
    · rw [hillGapLength_even, hillPeriodicEig_zero_even, hillPeriodicEig_zero_odd, sub_self]

end ShiftCovarianceAndFreePotential

end ODE
