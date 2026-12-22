/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.LogSobolev.Entropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The Entropy Method and Variance-Sensitive Empirical-Process Concentration

This module develops the Boucheron--Lugosi--Massart entropy method for product probability
measures directly on `MeasureTheory.Measure.entropy` (from
`PaperLib.Probability.LogSobolev.Entropy`), proved unconditionally under standard Lean axioms, and
derives variance-sensitive exponential concentration for suprema of nonnegative bounded empirical
processes and squared-function empirical processes.

## Main declarations

- `PaperLib.ProbabilityTheory.entropy_exp_le_sq_posPart_sub`: one-coordinate symmetric modified
  log-Sobolev inequality on `MeasureTheory.Measure.entropy`.
- `PaperLib.ProbabilityTheory.hasSubGammaMGF_sub_integral_of_entropy_exp_le`:
  Boucheron--Lugosi--Massart sub-gamma differential inequality.
- `PaperLib.ProbabilityTheory.hasSubGammaMGF_finset_abs_empirical_sub_integral_of_nonneg`,
  `PaperLib.ProbabilityTheory.measureReal_finset_abs_empirical_ge_le_exp_of_nonneg`,
  `PaperLib.ProbabilityTheory.measureReal_iSup_abs_empirical_sub_integral_ge_le_exp_of_nonneg`:
  sub-gamma MGF and variance-sensitive exponential tail bounds for suprema of empirical processes
  over nonnegative bounded function classes.
- `PaperLib.ProbabilityTheory.hasSubGammaMGF_finset_abs_sq_empirical_sub_integral`,
  `PaperLib.ProbabilityTheory.measureReal_finset_abs_sq_empirical_ge_le_exp`,
  `PaperLib.ProbabilityTheory.measureReal_iSup_abs_sq_empirical_sub_integral_ge_le_exp`:
  squared-class variance-sensitive empirical-process concentration corollaries.

## References

- M. Ledoux, *On Talagrand's deviation inequalities for product measures*,
  ESAIM: Probab. Stat. **1** (1997), 63–87, DOI `10.1051/ps:1997103`.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration inequalities using the entropy method*,
  Ann. Probab. **31** (2003), no. 3, 1583–1614, DOI `10.1214/aop/1055425791`.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, ISBN `978-0-19-953525-5`,
  DOI `10.1093/acprof:oso/9780199535255.001.0001`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma nonempty_of_isProb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra hne
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), measure_empty] at h1
  exact zero_ne_one h1

private lemma integrable_of_bdd_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {c₁ c₂ : ℝ} (hY : Measurable Y) (hc₁ : 0 < c₁)
    (hlo : ∀ ω, c₁ ≤ Y ω) (hhi : ∀ ω, Y ω ≤ c₂) :
    Integrable Y μ ∧ Integrable (fun ω ↦ Y ω * Real.log (Y ω)) μ := by
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω ↦ hc₁.le.trans (hlo ω)
  refine ⟨Integrable.of_bound hY.aestronglyMeasurable c₂
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hY0 ω)]; exact hhi ω),
    Integrable.of_bound (hY.mul hY.log).aestronglyMeasurable
      (c₂ * max |Real.log c₁| |Real.log c₂|) (ae_of_all _ fun ω ↦ ?_)⟩
  have hlog : |Real.log (Y ω)| ≤ max |Real.log c₁| |Real.log c₂| := abs_le.mpr
    ⟨by linarith [Real.log_le_log hc₁ (hlo ω), neg_abs_le (Real.log c₁),
        le_max_left |Real.log c₁| |Real.log c₂|],
     (Real.log_le_log (hc₁.trans_le (hlo ω)) (hhi ω)).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hY0 ω)]
  exact mul_le_mul (hhi ω) hlog (abs_nonneg _) (hc₁.le.trans ((hlo ω).trans (hhi ω)))

/-! ### 1. One-coordinate symmetric modified log-Sobolev inequality -/

section ModifiedLSI

private lemma exp_sub_mul_le_sq_posPart_of_le {a b lam : ℝ} (hlam : 0 ≤ lam) (hba : b ≤ a) :
    (Real.exp (lam * a) - Real.exp (lam * b)) * (lam * a - lam * b) ≤
      lam ^ 2 * (Real.exp (lam * a) * (a - b) ^ 2) := by
  have hdiff : 0 ≤ a - b := sub_nonneg.mpr hba
  have hu : 0 ≤ lam * (a - b) := mul_nonneg hlam hdiff
  have hexp_eq : Real.exp (lam * a) - Real.exp (lam * b) =
      Real.exp (lam * a) * (1 - Real.exp (-(lam * (a - b)))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hineq : (1 - Real.exp (-(lam * (a - b)))) * (lam * (a - b)) ≤ (lam * (a - b)) ^ 2 := by
    nlinarith [Real.add_one_le_exp (-(lam * (a - b)))]
  calc (Real.exp (lam * a) - Real.exp (lam * b)) * (lam * a - lam * b)
      = Real.exp (lam * a) * ((1 - Real.exp (-(lam * (a - b)))) * (lam * (a - b))) := by
          rw [hexp_eq]; ring
    _ ≤ Real.exp (lam * a) * (lam * (a - b)) ^ 2 :=
          mul_le_mul_of_nonneg_left hineq (Real.exp_nonneg _)
    _ = lam ^ 2 * (Real.exp (lam * a) * (a - b) ^ 2) := by ring

private lemma exp_mul_sub_le_sq_posPart {a b lam : ℝ} (hlam : 0 ≤ lam) :
    (Real.exp (lam * a) - Real.exp (lam * b)) * (lam * a - lam * b) ≤
      lam ^ 2 * (Real.exp (lam * a) * (max (a - b) 0) ^ 2 +
        Real.exp (lam * b) * (max (b - a) 0) ^ 2) := by
  rcases le_total b a with hba | hab
  · rw [max_eq_left (sub_nonneg.mpr hba), max_eq_right (sub_nonpos.mpr hba),
      zero_pow two_ne_zero, mul_zero, add_zero]
    exact exp_sub_mul_le_sq_posPart_of_le hlam hba
  · rw [max_eq_right (sub_nonpos.mpr hab), max_eq_left (sub_nonneg.mpr hab),
      zero_pow two_ne_zero, mul_zero, zero_add,
      show (Real.exp (lam * a) - Real.exp (lam * b)) * (lam * a - lam * b) =
        (Real.exp (lam * b) - Real.exp (lam * a)) * (lam * b - lam * a) by ring]
    exact exp_sub_mul_le_sq_posPart_of_le hlam hab

/-- **One-coordinate symmetric modified log-Sobolev inequality**: for any probability measure `μ`,
bounded measurable `Z : α → ℝ`, and `0 ≤ lam`,
`μ.entropy (exp (lam * Z)) ≤ lam ^ 2 * ∫ x, exp (lam * Z x) * ∫ x', (max (Z x - Z x') 0) ^ 2`.
-/
theorem entropy_exp_le_sq_posPart_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → ℝ} {M lam : ℝ}
    (hZ : Measurable Z) (hM : ∀ x, |Z x| ≤ M) (hlam : 0 ≤ lam) :
    μ.entropy (fun x ↦ Real.exp (lam * Z x)) ≤
      lam ^ 2 * ∫ x, Real.exp (lam * Z x) * (∫ x', (max (Z x - Z x') 0) ^ 2 ∂μ) ∂μ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (nonempty_of_isProb (μ := μ)).some)
  set E : α → ℝ := fun x ↦ Real.exp (lam * Z x)
  have hE_meas : Measurable E := (hZ.const_mul lam).exp
  have hE_bdd : ∀ x, E x ≤ Real.exp (lam * M) := fun x ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) hlam)
  have hE_int : Integrable E μ := Integrable.of_bound hE_meas.aestronglyMeasurable
    (Real.exp (lam * M)) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hE_bdd x)
  have hZ_int : Integrable Z μ := Integrable.of_bound hZ.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
  have hEZ_int : Integrable (fun x ↦ E x * (lam * Z x)) μ :=
    Integrable.of_bound (hE_meas.mul (hZ.const_mul lam)).aestronglyMeasurable
      (Real.exp (lam * M) * (lam * M)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_mul,
          abs_of_nonneg hlam]
        exact mul_le_mul (hE_bdd x) (mul_le_mul_of_nonneg_left (hM x) hlam)
          (by positivity) (Real.exp_nonneg _))
  have hjensen : Real.exp (lam * ∫ x, Z x ∂μ) ≤ ∫ x, E x ∂μ := by
    rw [← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (hZ_int.const_mul lam) hE_int
  have hE_pos : 0 < ∫ x, E x ∂μ := (Real.exp_pos _).trans_le hjensen
  have hlog_ge : lam * ∫ x, Z x ∂μ ≤ Real.log (∫ x, E x ∂μ) := by
    rw [← Real.log_exp (lam * ∫ x, Z x ∂μ)]; exact Real.log_le_log (Real.exp_pos _) hjensen
  have hstep1 : μ.entropy E ≤
      ∫ x, E x * (lam * Z x) ∂μ - (∫ x, E x ∂μ) * (lam * ∫ x, Z x ∂μ) := by
    rw [Measure.entropy_def]
    simp_rw [show ∀ x, E x * Real.log (E x) = E x * (lam * Z x) from
      fun x ↦ by dsimp only [E]; rw [Real.log_exp]]
    nlinarith [hE_pos]
  let F : α × α → ℝ := fun p ↦ (E p.1 - E p.2) * (lam * Z p.1 - lam * Z p.2)
  let G₁ : α × α → ℝ := fun p ↦ E p.1 * (max (Z p.1 - Z p.2) 0) ^ 2
  let G₂ : α × α → ℝ := fun p ↦ E p.2 * (max (Z p.2 - Z p.1) 0) ^ 2
  have h1 : Integrable (fun p : α × α ↦ E p.1 * (lam * Z p.1)) (μ.prod μ) :=
    hEZ_int.comp_fst (ν := μ)
  have h2 : Integrable (fun p : α × α ↦ E p.1 * (lam * Z p.2)) (μ.prod μ) :=
    hE_int.mul_prod (hZ_int.const_mul lam)
  have h3 : Integrable (fun p : α × α ↦ E p.2 * (lam * Z p.1)) (μ.prod μ) :=
    ((hZ_int.const_mul lam).mul_prod hE_int).congr (ae_of_all _ fun p ↦ mul_comm _ _)
  have h4 : Integrable (fun p : α × α ↦ E p.2 * (lam * Z p.2)) (μ.prod μ) :=
    hEZ_int.comp_snd (μ := μ)
  have hexpand : F = fun p ↦
      (E p.1 * (lam * Z p.1) - E p.1 * (lam * Z p.2)) -
        (E p.2 * (lam * Z p.1) - E p.2 * (lam * Z p.2)) := funext fun p ↦ by dsimp only [F]; ring
  have hF_int : Integrable F (μ.prod μ) := by rw [hexpand]; exact (h1.sub h2).sub (h3.sub h4)
  have hG₁_int : Integrable G₁ (μ.prod μ) :=
    Integrable.of_bound ((hE_meas.comp measurable_fst).mul
        ((((hZ.comp measurable_fst).sub (hZ.comp measurable_snd)).max
          measurable_const).pow_const 2)).aestronglyMeasurable
      (Real.exp (lam * M) * (2 * M) ^ 2) (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        exact mul_le_mul (hE_bdd p.1) (pow_le_pow_left₀ (le_max_right _ _) (max_le
          (by linarith [(le_abs_self _).trans (hM p.1), (neg_le_abs _).trans (hM p.2)])
          (by positivity)) 2) (sq_nonneg _) (Real.exp_nonneg _))
  have hswap := Measure.measurePreserving_swap (μ := μ) (ν := μ)
  have hG₂_int : Integrable G₂ (μ.prod μ) := hswap.integrable_comp_of_integrable hG₁_int
  have hG₂_eq : ∫ p, G₂ p ∂(μ.prod μ) = ∫ p, G₁ p ∂(μ.prod μ) :=
    hswap.integral_comp' (f := MeasurableEquiv.prodComm) G₁
  have hF_eq : ∫ p, F p ∂(μ.prod μ) =
      2 * (∫ x, E x * (lam * Z x) ∂μ - (∫ x, E x ∂μ) * (lam * ∫ x, Z x ∂μ)) := by
    have hsub0 := integral_sub (h1.sub h2) (h3.sub h4)
    have hsub1 := integral_sub h1 h2
    have hsub2 := integral_sub h3 h4
    dsimp only [Pi.sub_apply] at hsub0 hsub1 hsub2
    have hi1 : ∫ p : α × α, E p.1 * (lam * Z p.1) ∂(μ.prod μ) = ∫ x, E x * (lam * Z x) ∂μ := by
      rw [integral_prod _ h1]; simp [integral_const]
    have hi2 : ∫ p : α × α, E p.1 * (lam * Z p.2) ∂(μ.prod μ) =
        (∫ x, E x ∂μ) * (lam * ∫ x, Z x ∂μ) := by
      rw [integral_prod _ h2]; simp_rw [integral_const_mul, integral_mul_const]
    have hi3 : ∫ p : α × α, E p.2 * (lam * Z p.1) ∂(μ.prod μ) =
        (∫ x, E x ∂μ) * (lam * ∫ x, Z x ∂μ) := by
      rw [integral_prod _ h3]; simp_rw [integral_mul_const, integral_const_mul]
    have hi4 : ∫ p : α × α, E p.2 * (lam * Z p.2) ∂(μ.prod μ) = ∫ x, E x * (lam * Z x) ∂μ := by
      rw [integral_prod _ h4]; simp [integral_const]
    rw [hexpand, hsub0, hsub1, hsub2, hi1, hi2, hi3, hi4]; ring
  have hmono : ∫ p, F p ∂(μ.prod μ) ≤ ∫ p, lam ^ 2 * (G₁ p + G₂ p) ∂(μ.prod μ) :=
    integral_mono hF_int ((hG₁_int.add hG₂_int).const_mul (lam ^ 2)) fun _ ↦
      exp_mul_sub_le_sq_posPart hlam
  rw [integral_const_mul, integral_add hG₁_int hG₂_int, hG₂_eq, hF_eq, integral_prod _ hG₁_int,
    integral_congr_ae (ae_of_all _ fun x ↦ integral_const_mul (E x) _)] at hmono
  linarith

end ModifiedLSI

/-! ### 2. Boucheron--Lugosi--Massart sub-gamma differential inequality -/

section SubGammaODE

/-- **Boucheron--Lugosi--Massart sub-gamma differential inequality**: if a bounded measurable
random variable `Z` on a probability space `(Ω, P)` satisfies the linear exponential entropy bound
`P.entropy (exp (lam * Z)) ≤ lam ^ 2 * ∫ exp (lam * Z) * (a * Z + b) ∂P` for all
`lam ∈ (0, 1 / a)` (with `0 < a` and `0 ≤ a * ∫ Z + b`), then `Z - ∫ Z` satisfies
`HasSubGammaMGF` with variance factor `2 * (a * ∫ Z + b)` and scale parameter `a`. -/
theorem hasSubGammaMGF_sub_integral_of_entropy_exp_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {M a b : ℝ} (hZ : Measurable Z) (hM : ∀ ω, |Z ω| ≤ M)
    (ha : 0 < a) (hv : 0 ≤ a * (∫ y, Z y ∂P) + b)
    (hent : ∀ lam : ℝ, 0 < lam → lam < 1 / a →
      P.entropy (fun ω ↦ Real.exp (lam * Z ω)) ≤
        lam ^ 2 * ∫ ω, Real.exp (lam * Z ω) * (a * Z ω + b) ∂P) :
    HasSubGammaMGF (fun ω ↦ Z ω - ∫ y, Z y ∂P)
      (⟨2 * (a * (∫ y, Z y ∂P) + b), by linarith⟩ : ℝ≥0) (⟨a, ha.le⟩ : ℝ≥0) P := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (nonempty_of_isProb (μ := P)).some)
  set μZ : ℝ := ∫ y, Z y ∂P
  have hE_int : ∀ s : ℝ, Integrable (fun ω ↦ Real.exp (s * Z ω)) P := fun s ↦
    integrable_exp_mul_of_mem_Icc (a := -M) (b := M) hZ.aemeasurable
      (ae_of_all _ fun ω ↦ abs_le.mp (hM ω))
  have hexp_shift : ∀ t : ℝ, (fun ω ↦ Real.exp (t * (Z ω - μZ))) =
      fun ω ↦ Real.exp (-(t * μZ)) * Real.exp (t * Z ω) := fun t ↦
    funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
  refine hasSubGammaMGF_iff.mpr
    ⟨fun t _ _ ↦ by rw [hexp_shift]; exact (hE_int t).const_mul _, fun t ht hat ↦ ?_⟩
  change mgf (fun ω ↦ Z ω - μZ) P t ≤
    Real.exp ((2 * (a * μZ + b)) * t ^ 2 / (2 * (1 - a * t)))
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [mgf]
  have ht_lt : t < 1 / a := (lt_div_iff₀ ha).mpr (by linarith [show a * t < 1 from hat])
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, Real.exp (s * Z ω) ∂P
  let F : ℝ → ℝ := fun s ↦ Real.log (φ s)
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s ↦ integral_exp_pos (hE_int s)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F ((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s) s :=
    fun s ↦ (hasDerivAt_mgf (by simp [integrableExpSet, hE_int])).log (hφ_pos s).ne'
  let g : ℝ → ℝ := fun s ↦ F s / s - a * F s - b * s
  have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) (1 / a),
      HasDerivAt g (((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s * s - F s * 1) / s ^ 2 -
        a * ((∫ ω, Z ω * Real.exp (s * Z ω) ∂P) / φ s) - b) s := fun s hs ↦
    (((hF_deriv s).div (hasDerivAt_id s) hs.1.ne').sub ((hF_deriv s).const_mul a)).sub
      (by simpa using (hasDerivAt_id s).const_mul b)
  have hg_deriv_nonpos : ∀ s ∈ Ioo (0 : ℝ) (1 / a), deriv g s ≤ 0 := fun s hs ↦ by
    rw [(hg_deriv s hs).deriv]
    have hent_s := hent s hs.1 hs.2
    rw [Measure.entropy_def] at hent_s
    simp_rw [show ∀ ω, Real.exp (s * Z ω) * Real.log (Real.exp (s * Z ω)) =
      s * (Z ω * Real.exp (s * Z ω)) from fun ω ↦ by rw [Real.log_exp]; ring] at hent_s
    rw [integral_const_mul] at hent_s
    have hZE_int : Integrable (fun ω ↦ Z ω * Real.exp (s * Z ω)) P :=
      Integrable.of_bound (hZ.mul (hZ.const_mul s).exp).aestronglyMeasurable
        (M * Real.exp (|s| * M)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul (hM ω) (Real.exp_le_exp.mpr ((le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM ω) (abs_nonneg s))))
            (Real.exp_nonneg _) hM0)
    have hrhs_eq : ∫ ω, Real.exp (s * Z ω) * (a * Z ω + b) ∂P =
        a * (∫ ω, Z ω * Real.exp (s * Z ω) ∂P) + b * φ s := by
      rw [show (fun ω ↦ Real.exp (s * Z ω) * (a * Z ω + b)) =
          fun ω ↦ a * (Z ω * Real.exp (s * Z ω)) + b * Real.exp (s * Z ω) from
        funext fun ω ↦ by ring,
        integral_add (hZE_int.const_mul a) ((hE_int s).const_mul b),
        integral_const_mul, integral_const_mul]
    rw [hrhs_eq] at hent_s
    set I : ℝ := ∫ ω, Z ω * Real.exp (s * Z ω) ∂P
    rw [show (I / φ s * s - F s * 1) / s ^ 2 - a * (I / φ s) - b =
        (s * I - φ s * F s - s ^ 2 * (a * I + b * φ s)) / (s ^ 2 * φ s) by
      field_simp [hs.1.ne', (hφ_pos s).ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (hφ_pos s).le)
  have hg_anti : AntitoneOn g (Ioo 0 (1 / a)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo 0 (1 / a))
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ hg_deriv_nonpos s (interior_subset hs))
  have hF0 : F 0 = 0 := by simp [F, φ]
  have hderiv0 : HasDerivAt F μZ 0 := by simpa [φ, μZ] using hF_deriv 0
  have hdiv_tend : Tendsto (fun s ↦ F s / s) (𝓝[>] 0) (𝓝 μZ) :=
    ((hasDerivAt_iff_tendsto_slope.mp hderiv0).mono_left (nhdsWithin_mono (0 : ℝ)
      fun _ hs ↦ ne_of_gt hs)).congr fun s ↦ by simp [slope_def_field, hF0]
  have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa [hF0] using hderiv0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 μZ) := by
    have haF : Tendsto (fun s ↦ a * F s) (𝓝[>] 0) (𝓝 0) := by simpa using hF_tend.const_mul a
    have hbs : Tendsto (fun s : ℝ ↦ b * s) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ b * s) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using (hdiv_tend.sub haF).sub hbs
  have hgt_le : g t ≤ μZ := ge_of_tendsto hg_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT ht_pos) fun s hs ↦
      hg_anti ⟨hs.1, hs.2.trans ht_lt⟩ ⟨ht_pos, ht_lt⟩ hs.2.le
  have h1at : 0 < 1 - a * t := sub_pos.mpr hat
  have hFt_le : F t - t * μZ ≤ (a * μZ + b) * t ^ 2 / (1 - a * t) := by
    have hmt := mul_le_mul_of_nonneg_left hgt_le ht_pos.le
    rw [show t * g t = (1 - a * t) * F t - b * t ^ 2 by
      dsimp only [g]; field_simp [ht_pos.ne']] at hmt
    exact (le_div_iff₀ h1at).mpr (by nlinarith)
  rw [mgf, hexp_shift, integral_const_mul,
    show Real.exp (-(t * μZ)) * φ t = Real.exp (F t - t * μZ) by
      rw [Real.exp_sub, Real.exp_log (hφ_pos t), Real.exp_neg, div_eq_inv_mul]]
  exact Real.exp_le_exp.mpr (hFt_le.trans_eq (by field_simp [h1at.ne']))

end SubGammaODE

/-! ### 3. Variance-sensitive concentration for nonnegative bounded and squared classes -/

section EmpiricalConcentration

private lemma measurable_finset_sup' {δ ι : Type*} [MeasurableSpace δ]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → δ → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  have heq : (fun x ↦ s.sup' hs (fun i ↦ f i x)) = s.sup' hs f := by ext x; simp [Finset.sup'_apply]
  rw [heq]; exact Finset.measurable_sup' hs hf

private lemma le_finset_sup'_real {ι : Type*} {s : Finset ι} {hs : s.Nonempty}
    (f : ι → ℝ) {i : ι} (hi : i ∈ s) : f i ≤ s.sup' hs f :=
  Finset.le_sup' (α := ℝ) (β := ι) f hi

private lemma mul_finset_sup'_of_nonneg {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * s.sup' hs f = s.sup' hs (fun i ↦ c * f i) := by
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (le_finset_sup'_real f hi) hc)
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_sup' hs f
  rw [hEq]; exact le_finset_sup'_real (fun j ↦ c * f j) hi

private lemma nonneg_of_mem_finset_nonneg_int {α : Type*} [MeasurableSpace α]
    {Q : Measure α} {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty) {v : ℝ}
    (hnn : ∀ h ∈ ℱ, ∀ z, 0 ≤ h z) (hint : ∀ h ∈ ℱ, ∫ z, h z ∂Q ≤ v) :
    0 ≤ v := by
  obtain ⟨h₀, hh₀⟩ := hℱ
  exact (integral_nonneg (hnn h₀ hh₀)).trans (hint h₀ hh₀)

private lemma integrable_of_nonneg_le {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {h : α → ℝ} {B : ℝ} (hh_meas : Measurable h)
    (hh_nn : ∀ z, 0 ≤ h z) (hh_bdd : ∀ z, h z ≤ B) : Integrable h Q :=
  Integrable.of_bound hh_meas.aestronglyMeasurable B (ae_of_all _ fun w ↦ by
    rw [Real.norm_of_nonneg (hh_nn w)]; exact hh_bdd w)

private lemma abs_sub_integral_div_le_one {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {h : α → ℝ} {B : ℝ} (hB : 0 < B) (hh_meas : Measurable h)
    (hh_nn : ∀ z, 0 ≤ h z) (hh_bdd : ∀ z, h z ≤ B) (z : α) :
    |(h z - ∫ w, h w ∂Q) / B| ≤ 1 := by
  have hint_nn : 0 ≤ ∫ w, h w ∂Q := integral_nonneg hh_nn
  have hint_le : ∫ w, h w ∂Q ≤ B := by
    simpa using integral_mono (integrable_of_nonneg_le (Q := Q) hh_meas hh_nn hh_bdd)
      (integrable_const B) hh_bdd
  rw [abs_div, abs_of_pos hB, div_le_one hB, abs_le]
  exact ⟨by linarith [hh_nn z], by linarith [hh_bdd z]⟩

private lemma integral_sq_centered_div_le_of_nonneg {α : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsProbabilityMeasure Q] {h : α → ℝ} {B v : ℝ} (hB : 0 < B)
    (hh_meas : Measurable h) (hh_nn : ∀ z, 0 ≤ h z) (hh_bdd : ∀ z, h z ≤ B)
    (hh_int : ∫ w, h w ∂Q ≤ v) :
    ∫ y, ((h y - ∫ w, h w ∂Q) / B) ^ 2 ∂Q ≤ v / B := by
  have h1_int : Integrable h Q := integrable_of_nonneg_le (Q := Q) hh_meas hh_nn hh_bdd
  have h2_int : Integrable (fun y ↦ h y ^ 2) Q :=
    Integrable.of_bound (hh_meas.pow_const 2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hh_nn w) (hh_bdd w) 2)
  set m : ℝ := ∫ w, h w ∂Q
  have hvar_eq : ∫ y, (h y - m) ^ 2 ∂Q = (∫ y, h y ^ 2 ∂Q) - m ^ 2 := by
    have ha := integral_add (h2_int.sub (h1_int.const_mul (2 * m))) (integrable_const (m ^ 2))
    have hb := integral_sub h2_int (h1_int.const_mul (2 * m))
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb
    rw [show (fun y ↦ (h y - m) ^ 2) = fun y ↦ (h y ^ 2 - 2 * m * h y) + m ^ 2 from
      funext fun y ↦ by ring, ha, hb, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul, m]; ring
  have h2_le : ∫ y, h y ^ 2 ∂Q ≤ B * m := by
    simpa [integral_const_mul] using integral_mono h2_int (h1_int.const_mul B) fun y ↦ by
      nlinarith [hh_nn y, hh_bdd y]
  rw [show ∫ y, ((h y - m) / B) ^ 2 ∂Q = (∫ y, (h y - m) ^ 2 ∂Q) / B ^ 2 by
    simp_rw [div_pow, integral_div], hvar_eq, div_le_div_iff₀ (sq_pos_of_pos hB) hB]
  nlinarith [sq_nonneg m, sq_nonneg B, mul_le_mul_of_nonneg_left hh_int (sq_nonneg B)]

private lemma finset_unscaled_abs_sup_props {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {n : ℕ} {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty) {B : ℝ}
    (hB : 0 < B) (hmeas : ∀ h ∈ ℱ, Measurable h) (hnn : ∀ h ∈ ℱ, ∀ z, 0 ≤ h z)
    (hbdd : ∀ h ∈ ℱ, ∀ z, h z ≤ B) :
    let Z : (Fin n → α) → ℝ :=
      fun x ↦ ℱ.sup' hℱ fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / B|
    Measurable Z ∧ (∀ x, 0 ≤ Z x) ∧ (∀ x, Z x ≤ (n : ℝ)) := by
  intro Z
  refine ⟨measurable_finset_sup' ℱ hℱ _ fun h hh ↦ continuous_abs.measurable.comp <|
      Finset.measurable_sum Finset.univ fun i _ ↦
        (((hmeas h hh).comp (measurable_pi_apply i)).sub measurable_const).div_const B,
    fun x ↦ (abs_nonneg _).trans (le_finset_sup'_real (hs := hℱ)
      (fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / B|) hℱ.choose_spec),
    fun x ↦ Finset.sup'_le hℱ _ fun h hh ↦
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        abs_sub_integral_div_le_one (Q := Q) hB (hmeas h hh) (hnn h hh) (hbdd h hh) (x i))).trans_eq
        (by simp)⟩

private lemma finset_abs_sup_jump_sum_le {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {n : ℕ} {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty) {B v : ℝ}
    (hB : 0 < B) (hmeas : ∀ h ∈ ℱ, Measurable h) (hnn : ∀ h ∈ ℱ, ∀ z, 0 ≤ h z)
    (hbdd : ∀ h ∈ ℱ, ∀ z, h z ≤ B) (hint : ∀ h ∈ ℱ, ∫ z, h z ∂Q ≤ v) (x : Fin n → α) :
    let Z : (Fin n → α) → ℝ :=
      fun x ↦ ℱ.sup' hℱ fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / B|
    ∑ i : Fin n, ∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂Q ≤
      Z x + 3 * (n : ℝ) * (v / B) := by
  intro Z
  obtain ⟨hZ_meas, hZ_nonneg, hZ_le_n⟩ :=
    finset_unscaled_abs_sup_props (Q := Q) (n := n) hℱ hB hmeas hnn hbdd
  obtain ⟨h, hh, hhx⟩ := Finset.exists_mem_eq_sup' hℱ
    (fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / B|)
  let φ : α → ℝ := fun z ↦ (h z - ∫ w, h w ∂Q) / B
  have hφ_meas : Measurable φ := ((hmeas h hh).sub measurable_const).div_const B
  have hφ_bdd : ∀ z, |φ z| ≤ 1 :=
    abs_sub_integral_div_le_one (Q := Q) hB (hmeas h hh) (hnn h hh) (hbdd h hh)
  have hφ_mean : ∫ y, φ y ∂Q = 0 := by
    dsimp only [φ]
    rw [integral_div, integral_sub (integrable_of_nonneg_le (Q := Q) (hmeas h hh)
      (hnn h hh) (hbdd h hh)) (integrable_const _), integral_const]
    simp
  have hφ_int : Integrable φ Q := Integrable.of_bound hφ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd y)
  have hφ_sq_int : Integrable (fun y ↦ φ y ^ 2) Q :=
    Integrable.of_bound (hφ_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hφ_bdd y))
  have hφ_var : ∫ y, φ y ^ 2 ∂Q ≤ v / B :=
    integral_sq_centered_div_le_of_nonneg (Q := Q) hB (hmeas h hh) (hnn h hh) (hbdd h hh)
      (hint h hh)
  have hcoord : ∀ i : Fin n,
      ∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂Q ≤ φ (x i) ^ 2 + v / B := fun i ↦ by
    have hpt : ∀ y : α, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ≤ (φ (x i) - φ y) ^ 2 := by
      intro y
      have hge : |∑ j : Fin n, φ (Function.update x i y j)| ≤ Z (Function.update x i y) :=
        le_finset_sup'_real (hs := hℱ) (fun f ↦
          |∑ j : Fin n, (f (Function.update x i y j) - ∫ w, f w ∂Q) / B|) hh
      have hsum_diff : (∑ j : Fin n, φ (x j)) - ∑ j : Fin n, φ (Function.update x i y j) =
          φ (x i) - φ y := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
          (fun j _ hji ↦ by simp [Function.update_of_ne hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
      have hdiff_le : Z x - Z (Function.update x i y) ≤ |φ (x i) - φ y| :=
        calc Z x - Z (Function.update x i y)
            ≤ |∑ j : Fin n, φ (x j)| - |∑ j : Fin n, φ (Function.update x i y j)| := by
                have hx_eq : Z x = |∑ j : Fin n, φ (x j)| := hhx; linarith
          _ ≤ |(∑ j : Fin n, φ (x j)) - ∑ j : Fin n, φ (Function.update x i y j)| :=
                abs_sub_abs_le_abs_sub _ _
          _ = |φ (x i) - φ y| := by rw [hsum_diff]
      exact (pow_le_pow_left₀ (le_max_right _ _) (max_le hdiff_le (abs_nonneg _)) 2).trans_eq
        (sq_abs _)
    have hlhs_int : Integrable (fun y ↦ (max (Z x - Z (Function.update x i y)) 0) ^ 2) Q :=
      Integrable.of_bound (((measurable_const.sub (hZ_meas.comp (measurable_update x))).max
          measurable_const).pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_max_right _ _)
          (max_le (by linarith [hZ_le_n x, hZ_nonneg (Function.update x i y)])
            (Nat.cast_nonneg n)) 2)
    have hsplit : (fun y ↦ (φ (x i) - φ y) ^ 2) =
        fun y ↦ (φ (x i) ^ 2 - 2 * φ (x i) * φ y) + φ y ^ 2 := by ext y; ring
    have hrhs_int : Integrable (fun y ↦ (φ (x i) - φ y) ^ 2) Q := by
      rw [hsplit]; exact ((integrable_const _).sub (hφ_int.const_mul _)).add hφ_sq_int
    calc ∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂Q
        ≤ ∫ y, (φ (x i) - φ y) ^ 2 ∂Q := integral_mono hlhs_int hrhs_int hpt
      _ = φ (x i) ^ 2 + ∫ y, φ y ^ 2 ∂Q := by
          have h1 := integral_add ((integrable_const (φ (x i) ^ 2)).sub
            (hφ_int.const_mul (2 * φ (x i)))) hφ_sq_int
          have h2 := integral_sub (integrable_const (φ (x i) ^ 2)) (hφ_int.const_mul (2 * φ (x i)))
          dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
          rw [hsplit, h1, h2, integral_const_mul, hφ_mean, integral_const]; simp
      _ ≤ φ (x i) ^ 2 + v / B := by linarith
  have hφ_sq_le : ∀ i : Fin n, φ (x i) ^ 2 ≤ φ (x i) + 2 * (v / B) := fun i ↦ by
    have hm_le : (∫ w, h w ∂Q) / B ≤ v / B := div_le_div_of_nonneg_right (hint h hh) hB.le
    have hlow : -((∫ w, h w ∂Q) / B) ≤ φ (x i) := by
      dsimp only [φ]; rw [sub_div]; linarith [div_nonneg (hnn h hh (x i)) hB.le]
    have h1 : φ (x i) ^ 2 ≤ |φ (x i)| := by
      have hmul := mul_le_mul_of_nonneg_right (hφ_bdd (x i)) (abs_nonneg (φ (x i)))
      rwa [← sq, sq_abs, one_mul] at hmul
    have h2 : |φ (x i)| ≤ φ (x i) + 2 * ((∫ w, h w ∂Q) / B) := by
      rcases le_total 0 (φ (x i)) with hnnφ | hnpφ
      · rw [abs_of_nonneg hnnφ]
        linarith [div_nonneg (integral_nonneg (μ := Q) (hnn h hh)) hB.le]
      · rw [abs_of_nonpos hnpφ]; linarith
    linarith
  calc ∑ i : Fin n, ∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂Q
      ≤ ∑ i : Fin n, (φ (x i) + 2 * (v / B) + v / B) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [hcoord i, hφ_sq_le i]
    _ = (∑ i : Fin n, φ (x i)) + 3 * (n : ℝ) * (v / B) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
    _ ≤ Z x + 3 * (n : ℝ) * (v / B) := by
        have hx_eq : Z x = |∑ i : Fin n, φ (x i)| := hhx
        linarith [le_abs_self (∑ i, φ (x i))]

private lemma integrable_exp_mul_coord_jump {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {n : ℕ} {Z : (Fin n → α) → ℝ} {M lam : ℝ}
    (hZ : Measurable Z) (hZ_nn : ∀ x, 0 ≤ Z x) (hZ_le : ∀ x, Z x ≤ M) (hlam : 0 ≤ lam)
    (i : Fin n) :
    Integrable (fun x ↦ Real.exp (lam * Z x) *
      (∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂Q))
      (Measure.pi fun _ : Fin n ↦ Q) := by
  have hM0 : 0 ≤ M := (hZ_nn (fun _ ↦ (nonempty_of_isProb (μ := Q)).some)).trans (hZ_le _)
  have hker : Measurable fun p : (Fin n → α) × α ↦
      (max (Z p.1 - Z (Function.update p.1 i p.2)) 0) ^ 2 :=
    (((hZ.comp measurable_fst).sub
      (hZ.comp (measurable_update' (a := i)))).max measurable_const).pow_const 2
  refine Integrable.of_bound ((hZ.const_mul lam).exp.stronglyMeasurable.mul
      (hker.stronglyMeasurable.integral_prod_right' (ν := Q))).aestronglyMeasurable
    (Real.exp (lam * M) * M ^ 2) (ae_of_all _ fun x ↦ ?_)
  have h0 : 0 ≤ ∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂Q :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h0)]
  have hpt : ∀ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ≤ M ^ 2 := fun y ↦
    pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [hZ_le x, hZ_nn (Function.update x i y)]) hM0) 2
  have hi : Integrable (fun y ↦ (max (Z x - Z (Function.update x i y)) 0) ^ 2) Q :=
    Integrable.of_bound (((measurable_const.sub (hZ.comp (measurable_update x))).max
        measurable_const).pow_const 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZ_le x) hlam))
    (by simpa using integral_mono hi (integrable_const (M ^ 2)) hpt) h0 (Real.exp_nonneg _)

/-- **Sub-gamma MGF bound for a finite nonnegative bounded empirical supremum**: for any nonempty
finite family `ℱ : Finset (α → ℝ)` of measurable functions satisfying `0 ≤ h z ≤ B` (with
`0 < B`) and `∫ z, h z ∂Q ≤ v`, the unscaled supremum
`Z x := ℱ.sup' hℱ (fun h ↦ |∑ i, (h (x i) - ∫ z, h z ∂Q) / B|)` satisfies
`HasSubGammaMGF (fun x ↦ Z x - ∫ x', Z x' ∂P) (Real.toNNReal (2 * (∫ Z + 3 * n * (v / B)))) 1`
under `P := Measure.pi (fun _ : Fin n ↦ Q)`. -/
theorem hasSubGammaMGF_finset_abs_empirical_sub_integral_of_nonneg
    {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {n : ℕ} {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty) {B v : ℝ} (hB : 0 < B)
    (hmeas : ∀ h ∈ ℱ, Measurable h) (hnn : ∀ h ∈ ℱ, ∀ z, 0 ≤ h z)
    (hbdd : ∀ h ∈ ℱ, ∀ z, h z ≤ B) (hint : ∀ h ∈ ℱ, ∫ z, h z ∂Q ≤ v) :
    let P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ Q
    let Z : (Fin n → α) → ℝ :=
      fun x ↦ ℱ.sup' hℱ fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / B|
    HasSubGammaMGF (fun x ↦ Z x - ∫ x', Z x' ∂P)
      (Real.toNNReal (2 * ((∫ x', Z x' ∂P) + 3 * (n : ℝ) * (v / B)))) 1 P := by
  intro P Z
  have hv0 : 0 ≤ v := nonneg_of_mem_finset_nonneg_int hℱ hnn hint
  have hvB0 : 0 ≤ v / B := div_nonneg hv0 hB.le
  obtain ⟨hZ_meas, hZ_nonneg, hZ_le_n⟩ :=
    finset_unscaled_abs_sup_props (Q := Q) (n := n) hℱ hB hmeas hnn hbdd
  have hZ_abs : ∀ x, |Z x| ≤ (n : ℝ) := fun x ↦ by rw [abs_of_nonneg (hZ_nonneg x)]; exact hZ_le_n x
  have hEZ0 : 0 ≤ ∫ x', Z x' ∂P := integral_nonneg hZ_nonneg
  have hent : ∀ lam : ℝ, 0 < lam → lam < 1 / 1 →
      P.entropy (fun x ↦ Real.exp (lam * Z x)) ≤
        lam ^ 2 * ∫ x, Real.exp (lam * Z x) * (1 * Z x + 3 * (n : ℝ) * (v / B)) ∂P := by
    intro lam hlam _
    have hE_meas : Measurable (fun x ↦ Real.exp (lam * Z x)) := (hZ_meas.const_mul lam).exp
    have hE_lo : ∀ x, Real.exp (-(lam * (n : ℝ))) ≤ Real.exp (lam * Z x) := fun x ↦
      Real.exp_le_exp.mpr (by nlinarith [hZ_nonneg x])
    have hE_hi : ∀ x, Real.exp (lam * Z x) ≤ Real.exp (lam * (n : ℝ)) := fun x ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hZ_le_n x) hlam.le)
    obtain ⟨hE_int, hElog_int⟩ :=
      integrable_of_bdd_pos (μ := P) hE_meas (Real.exp_pos _) hE_lo hE_hi
    have hterm_int : ∀ i : Fin n, Integrable (fun x ↦ Real.exp (lam * Z x) *
        (∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂Q)) P :=
      integrable_exp_mul_coord_jump hZ_meas hZ_nonneg hZ_le_n hlam.le
    have hslice_le : ∀ i : Fin n,
        ∫ x, TauCeti.entropyAlong (fun _ : Fin n ↦ Q) (fun x ↦ Real.exp (lam * Z x)) i x ∂P ≤
          lam ^ 2 * ∫ x, Real.exp (lam * Z x) *
            (∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂Q) ∂P := fun i ↦ by
      have hlhs_int : Integrable
          (TauCeti.entropyAlong (fun _ : Fin n ↦ Q) (fun x ↦ Real.exp (lam * Z x)) i) P :=
        TauCeti.integrable_entropyAlong (fun _ : Fin n ↦ Q) hE_int.aestronglyMeasurable
          hElog_int i
      let hfn : (Fin n → α) → ℝ := fun x ↦
        Real.exp (lam * Z x) * (∫ y', (max (Z x - Z (Function.update x i y')) 0) ^ 2 ∂Q)
      let H : (Fin n → α) × α → ℝ := fun p ↦ hfn (Function.update p.1 i p.2)
      have hmp := TauCeti.measurePreserving_update_prod_pi (fun _ : Fin n ↦ Q) i
      have hH_int : Integrable H (P.prod Q) := hmp.integrable_comp_of_integrable (hterm_int i)
      have hpt : ∀ x,
          TauCeti.entropyAlong (fun _ : Fin n ↦ Q) (fun x ↦ Real.exp (lam * Z x)) i x ≤
            lam ^ 2 * ∫ y, H (x, y) ∂Q := fun x ↦ by
        rw [TauCeti.entropyAlong_def]
        simpa only [H, hfn, Function.update_idem] using entropy_exp_le_sq_posPart_sub (μ := Q)
          (Z := fun y ↦ Z (Function.update x i y)) (M := (n : ℝ))
          (hZ_meas.comp (measurable_update x)) (fun y ↦ hZ_abs _) hlam.le
      have hrhs_eq : ∫ x, (∫ y, H (x, y) ∂Q) ∂P = ∫ x, hfn x ∂P :=
        TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ Q) i (hterm_int i)
      calc ∫ x, TauCeti.entropyAlong (fun _ : Fin n ↦ Q) (fun x ↦ Real.exp (lam * Z x)) i x ∂P
          ≤ ∫ x, lam ^ 2 * (∫ y, H (x, y) ∂Q) ∂P :=
            integral_mono hlhs_int (hH_int.integral_prod_left.const_mul (lam ^ 2)) hpt
        _ = lam ^ 2 * ∫ x, hfn x ∂P := by rw [integral_const_mul, hrhs_eq]
    have hrhs_int : Integrable (fun x ↦ Real.exp (lam * Z x) *
        (1 * Z x + 3 * (n : ℝ) * (v / B))) P :=
      Integrable.of_bound
        (hE_meas.mul ((hZ_meas.const_mul 1).add measurable_const)).aestronglyMeasurable
        (Real.exp (lam * (n : ℝ)) * ((n : ℝ) + 3 * (n : ℝ) * (v / B))) (ae_of_all _ fun x ↦ by
          have hnn_rhs : 0 ≤ 1 * Z x + 3 * (n : ℝ) * (v / B) := by
            linarith [hZ_nonneg x, show 0 ≤ 3 * (n : ℝ) * (v / B) by positivity]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hnn_rhs)]
          exact mul_le_mul (hE_hi x) (by linarith [hZ_le_n x]) hnn_rhs (Real.exp_nonneg _))
    calc P.entropy (fun x ↦ Real.exp (lam * Z x))
        ≤ ∑ i : Fin n,
            ∫ x, TauCeti.entropyAlong (fun _ : Fin n ↦ Q) (fun x ↦ Real.exp (lam * Z x)) i x ∂P :=
          TauCeti.entropy_pi_le_sum_integral (fun _ : Fin n ↦ Q)
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hE_int.aestronglyMeasurable hElog_int
      _ ≤ lam ^ 2 * ∫ x, ∑ i : Fin n, Real.exp (lam * Z x) *
            (∫ y, (max (Z x - Z (Function.update x i y)) 0) ^ 2 ∂Q) ∂P := by
          rw [integral_finsetSum _ fun i _ ↦ hterm_int i, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ hslice_le i
      _ ≤ lam ^ 2 * ∫ x, Real.exp (lam * Z x) * (1 * Z x + 3 * (n : ℝ) * (v / B)) ∂P :=
          mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ fun i _ ↦ hterm_int i)
            hrhs_int fun x ↦ by
              rw [← Finset.mul_sum, one_mul]
              exact mul_le_mul_of_nonneg_left
                (finset_abs_sup_jump_sum_le hℱ hB hmeas hnn hbdd hint x) (Real.exp_nonneg _))
            (sq_nonneg _)
  have hsg := hasSubGammaMGF_sub_integral_of_entropy_exp_le hZ_meas hZ_abs
    zero_lt_one (by linarith [show 0 ≤ 3 * (n : ℝ) * (v / B) by positivity]) hent
  have hv_eq : (⟨2 * (1 * (∫ x', Z x' ∂P) + 3 * (n : ℝ) * (v / B)),
      by linarith [show 0 ≤ 3 * (n : ℝ) * (v / B) by positivity]⟩ : ℝ≥0) =
      Real.toNNReal (2 * ((∫ x', Z x' ∂P) + 3 * (n : ℝ) * (v / B))) := by
    apply NNReal.eq
    change 2 * (1 * (∫ x', Z x' ∂P) + 3 * (n : ℝ) * (v / B)) =
      (Real.toNNReal (2 * ((∫ x', Z x' ∂P) + 3 * (n : ℝ) * (v / B))) : ℝ)
    rw [Real.coe_toNNReal _ (by linarith [show 0 ≤ 3 * (n : ℝ) * (v / B) by positivity])]; ring
  rwa [hv_eq] at hsg

/-- **Finite-class exponential tail bound for nonnegative bounded empirical suprema**: under the
hypotheses of `hasSubGammaMGF_finset_abs_empirical_sub_integral_of_nonneg`, for every `u ≥ 0`,
`P.real {x | ∫ Z + u ≤ Z x} ≤ exp (-u ^ 2 / (2 * (2 * (∫ Z + 3 * n * (v / B)) + u)))`. -/
theorem measureReal_finset_abs_empirical_ge_le_exp_of_nonneg
    {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {n : ℕ} {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty) {B v u : ℝ} (hB : 0 < B) (hu : 0 ≤ u)
    (hmeas : ∀ h ∈ ℱ, Measurable h) (hnn : ∀ h ∈ ℱ, ∀ z, 0 ≤ h z)
    (hbdd : ∀ h ∈ ℱ, ∀ z, h z ≤ B) (hint : ∀ h ∈ ℱ, ∫ z, h z ∂Q ≤ v) :
    let P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ Q
    let Z : (Fin n → α) → ℝ :=
      fun x ↦ ℱ.sup' hℱ fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / B|
    P.real {x | (∫ x', Z x' ∂P) + u ≤ Z x} ≤
      Real.exp (-(u ^ 2) / (2 * (2 * ((∫ x', Z x' ∂P) + 3 * (n : ℝ) * (v / B)) + u))) := by
  intro P Z
  have hv0 : 0 ≤ v := nonneg_of_mem_finset_nonneg_int hℱ hnn hint
  have htail := (hasSubGammaMGF_finset_abs_empirical_sub_integral_of_nonneg (n := n) hℱ hB
    hmeas hnn hbdd hint).measureReal_ge_le hu
  have hEZ0 : 0 ≤ ∫ x', Z x' ∂P :=
    integral_nonneg (finset_unscaled_abs_sup_props (Q := Q) (n := n) hℱ hB hmeas hnn hbdd).2.1
  rw [show {x : Fin n → α | (∫ x', Z x' ∂P) + u ≤ Z x} =
      {x : Fin n → α | u ≤ Z x - ∫ x', Z x' ∂P} by
    ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  rwa [Real.coe_toNNReal _ (by linarith [show 0 ≤ 3 * (n : ℝ) * (v / B) by positivity]),
    NNReal.coe_one, one_mul] at htail

private lemma measureReal_finset_scaled_abs_ge_le_exp
    {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 0 < n) {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty)
    {B v E_Z w : ℝ} (hB : 0 < B) (hE0 : 0 ≤ E_Z) (hw : 0 < w)
    (hmeas : ∀ h ∈ ℱ, Measurable h) (hnn : ∀ h ∈ ℱ, ∀ z, 0 ≤ h z)
    (hbdd : ∀ h ∈ ℱ, ∀ z, h z ≤ B) (hint : ∀ h ∈ ℱ, ∫ z, h z ∂Q ≤ v)
    (hEZ : ∫ x, (ℱ.sup' hℱ fun h ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) - ∫ z, h z ∂Q|)
      ∂(Measure.pi fun _ : Fin n ↦ Q) ≤ E_Z) :
    (Measure.pi fun _ : Fin n ↦ Q).real
        {x | E_Z + w ≤ ℱ.sup' hℱ fun h ↦
          |(n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) - ∫ z, h z ∂Q|} ≤
      Real.exp (-(n : ℝ) * w ^ 2 / (2 * B * (2 * (E_Z + 3 * v) + w))) := by
  set P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ Q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv0 : 0 ≤ v := nonneg_of_mem_finset_nonneg_int hℱ hnn hint
  let W : (Fin n → α) → ℝ :=
    fun x ↦ ℱ.sup' hℱ fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / B|
  let Z : (Fin n → α) → ℝ :=
    fun x ↦ ℱ.sup' hℱ fun h ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) - ∫ z, h z ∂Q|
  have hscale : ∀ x, W x = ((n : ℝ) / B) * Z x := fun x ↦ by
    have hpos : 0 ≤ (n : ℝ) / B := by positivity
    dsimp only [W, Z]; rw [mul_finset_sup'_of_nonneg ℱ hℱ _ hpos]
    refine Finset.sup'_congr hℱ rfl fun h _ ↦ ?_
    rw [← abs_of_nonneg hpos, ← abs_mul]; congr 1
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne', hB.ne']
  have hEW_le : ∫ x, W x ∂P ≤ ((n : ℝ) / B) * E_Z := by
    simp_rw [hscale, integral_const_mul]; exact mul_le_mul_of_nonneg_left hEZ (by positivity)
  have hEW_nn : 0 ≤ ∫ x, W x ∂P :=
    integral_nonneg (finset_unscaled_abs_sup_props (Q := Q) (n := n) hℱ hB hmeas hnn hbdd).2.1
  have hsub : {x | E_Z + w ≤ Z x} ⊆ {x | (∫ x', W x' ∂P) + ((n : ℝ) / B) * w ≤ W x} :=
    fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hscale x]; linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (n : ℝ) / B)]
  refine (measureReal_mono hsub).trans ((measureReal_finset_abs_empirical_ge_le_exp_of_nonneg
    (n := n) hℱ hB (u := ((n : ℝ) / B) * w) (by positivity) hmeas hnn hbdd hint).trans
      (Real.exp_le_exp.mpr ?_))
  have hden_pos : 0 < 2 * (2 * ((∫ x', W x' ∂P) + 3 * (n : ℝ) * (v / B)) +
      ((n : ℝ) / B) * w) := by
    linarith [show 0 < ((n : ℝ) / B) * w by positivity,
      show 0 ≤ 3 * (n : ℝ) * (v / B) by positivity]
  have halg : (((n : ℝ) / B) * w) ^ 2 /
        (2 * (2 * (((n : ℝ) / B) * E_Z + 3 * (n : ℝ) * (v / B)) + ((n : ℝ) / B) * w)) =
      (n : ℝ) * w ^ 2 / (2 * B * (2 * (E_Z + 3 * v) + w)) := by
    have hden2 : 0 < 2 * (E_Z + 3 * v) + w := by linarith
    field_simp [hn_pos.ne', hB.ne', hden2.ne']
  rw [neg_div, show -(n : ℝ) * w ^ 2 / (2 * B * (2 * (E_Z + 3 * v) + w)) =
      -((n : ℝ) * w ^ 2 / (2 * B * (2 * (E_Z + 3 * v) + w))) by ring,
    neg_le_neg_iff, ← halg]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)

/-- **Variance-sensitive empirical-process concentration for countable nonnegative bounded
classes**: for any nonempty countable class `D : Set (α → ℝ)` of measurable functions satisfying
`0 ≤ h z ≤ B` (`0 < B`) and `∫ z, h z ∂Q ≤ v`, setting
`Z x := ⨆ h : D, |(n : ℝ)⁻¹ * ∑ i : Fin n, h.val (x i) - ∫ z, h.val z ∂Q|`, for every `u ≥ 0` and
every `E_Z ≥ 0` with `∫ x, Z x ∂P ≤ E_Z`,
`P.real {x | E_Z + u ≤ Z x} ≤ exp (-n * u ^ 2 / (2 * B * (2 * (E_Z + 3 * v) + u)))`. -/
theorem measureReal_iSup_abs_empirical_sub_integral_ge_le_exp_of_nonneg
    {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {n : ℕ} {D : Set (α → ℝ)} (hD_count : D.Countable) (hD_ne : D.Nonempty)
    {B v E_Z u : ℝ} (hB : 0 < B) (hE0 : 0 ≤ E_Z) (hu : 0 ≤ u)
    (hmeas : ∀ h ∈ D, Measurable h) (hnn : ∀ h ∈ D, ∀ z, 0 ≤ h z)
    (hbdd : ∀ h ∈ D, ∀ z, h z ≤ B) (hint : ∀ h ∈ D, ∫ z, h z ∂Q ≤ v)
    (hEZ : ∫ x, (⨆ h : D, |(n : ℝ)⁻¹ * ∑ i : Fin n, h.val (x i) - ∫ z, h.val z ∂Q|)
      ∂(Measure.pi fun _ : Fin n ↦ Q) ≤ E_Z) :
    (Measure.pi fun _ : Fin n ↦ Q).real
        {x | E_Z + u ≤ ⨆ h : D, |(n : ℝ)⁻¹ * ∑ i : Fin n, h.val (x i) - ∫ z, h.val z ∂Q|} ≤
      Real.exp (-(n : ℝ) * u ^ 2 / (2 * B * (2 * (E_Z + 3 * v) + u))) := by
  classical
  set P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ Q
  let f : (α → ℝ) → (Fin n → α) → ℝ :=
    fun h x ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) - ∫ z, h z ∂Q|
  let Z : (Fin n → α) → ℝ := fun x ↦ ⨆ h : D, f h.val x
  change P.real {x | E_Z + u ≤ Z x} ≤ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero]; exact measureReal_le_one
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp only [sq, mul_zero, zero_div, Real.exp_zero]; exact measureReal_le_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : Nonempty D := hD_ne.to_subtype
  have : Countable D := hD_count.to_subtype
  have hv0 : 0 ≤ v := by
    obtain ⟨h₀, hh₀⟩ := hD_ne
    exact (integral_nonneg (hnn h₀ hh₀)).trans (hint h₀ hh₀)
  have hf_bdd : ∀ h ∈ D, ∀ x, f h x ≤ B := fun h hh x ↦ by
    have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hnn h hh (x i))
    have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) ≤ B :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbdd h hh (x i))
        (by positivity)).trans_eq (by simp [inv_mul_cancel_left₀ hn_pos.ne'])
    have hint_nn : 0 ≤ ∫ z, h z ∂Q := integral_nonneg (hnn h hh)
    have hint_le : ∫ z, h z ∂Q ≤ B := by
      simpa using integral_mono (integrable_of_nonneg_le (Q := Q) (hmeas h hh)
        (hnn h hh) (hbdd h hh)) (integrable_const B) (hbdd h hh)
    dsimp only [f]; rw [abs_le]; constructor <;> linarith
  have hZ_bdd : ∀ x, BddAbove (range fun h : D ↦ f h.val x) := fun x ↦
    ⟨B, by rintro _ ⟨h, rfl⟩; exact hf_bdd h.val h.property x⟩
  have hf_meas : ∀ h ∈ D, Measurable (f h) := fun h hh ↦ continuous_abs.measurable.comp <|
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (hmeas h hh).comp (measurable_pi_apply i))).sub measurable_const
  have hZ_meas : Measurable Z := Measurable.iSup fun h ↦ hf_meas h.val h.property
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by
      have h0 : 0 ≤ Z x := le_ciSup_of_le (hZ_bdd x) (Classical.arbitrary D) (abs_nonneg _)
      rw [Real.norm_of_nonneg h0]; exact ciSup_le fun h ↦ hf_bdd h.val h.property x)
  obtain ⟨e, he_surj⟩ := exists_surjective_nat D
  let ℱ : ℕ → Finset (α → ℝ) := fun k ↦ (Finset.range (k + 1)).image (fun j ↦ (e j).val)
  have hℱ_ne : ∀ k, (ℱ k).Nonempty := fun k ↦
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)).image _
  have hℱ_sub : ∀ k, ∀ h ∈ ℱ k, h ∈ D := fun k h hh ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hh; exact (e j).property
  let Zk : ℕ → (Fin n → α) → ℝ := fun k x ↦ (ℱ k).sup' (hℱ_ne k) (fun h ↦ f h x)
  have hZk_le_Z : ∀ k x, Zk k x ≤ Z x := fun k x ↦
    Finset.sup'_le (hℱ_ne k) _ fun h hh ↦ le_ciSup_of_le (hZ_bdd x) ⟨h, hℱ_sub k h hh⟩ le_rfl
  have hZk_mono : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ x, Zk k₁ x ≤ Zk k₂ x := fun k₁ k₂ hk x ↦
    Finset.sup'_le (hℱ_ne k₁) _ fun h hh ↦ le_finset_sup'_real (hs := hℱ_ne k₂) (fun h ↦ f h x)
      (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hk)) hh)
  have hZk_tend : ∀ x, Tendsto (fun k ↦ Zk k x) atTop (𝓝 (Z x)) := fun x ↦ by
    have hbdd_k : BddAbove (range fun k ↦ Zk k x) :=
      ⟨B, by
        rintro _ ⟨k, rfl⟩
        exact (hZk_le_Z k x).trans (ciSup_le fun h ↦ hf_bdd h.val h.property x)⟩
    have hsup_eq : (⨆ k, Zk k x) = Z x := by
      refine le_antisymm (ciSup_le fun k ↦ hZk_le_Z k x) (ciSup_le fun h ↦ ?_)
      obtain ⟨j, rfl⟩ := he_surj h
      have hmem : (e j).val ∈ ℱ j :=
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), rfl⟩
      have hstep : f (e j).val x ≤ Zk j x :=
        le_finset_sup'_real (hs := hℱ_ne j) (fun h' ↦ f h' x) hmem
      exact le_ciSup_of_le hbdd_k j hstep
    rw [← hsup_eq]; exact tendsto_atTop_ciSup (fun k₁ k₂ hk ↦ hZk_mono k₁ k₂ hk x) hbdd_k
  have hZk_int : ∀ k, Integrable (Zk k) P := fun k ↦ by
    have hmk : Measurable (Zk k) :=
      measurable_finset_sup' (ℱ k) (hℱ_ne k) f fun h hh ↦ hf_meas h (hℱ_sub k h hh)
    refine Integrable.of_bound hmk.aestronglyMeasurable B (ae_of_all _ fun x ↦ ?_)
    obtain ⟨h, hh⟩ := hℱ_ne k
    have h0 : 0 ≤ Zk k x :=
      (abs_nonneg _).trans (le_finset_sup'_real (hs := hℱ_ne k) (fun h ↦ f h x) hh)
    rw [Real.norm_of_nonneg h0]
    exact (hZk_le_Z k x).trans (ciSup_le fun h ↦ hf_bdd h.val h.property x)
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < u →
      P.real {x | E_Z + u ≤ Z x} ≤ Real.exp (-(n : ℝ) * (u - ε) ^ 2 /
        (2 * B * (2 * (E_Z + 3 * v) + (u - ε)))) := fun ε _ hεu ↦ by
    let A : ℕ → Set (Fin n → α) := fun k ↦ {x | E_Z + (u - ε) ≤ Zk k x}
    have hA_mono : Monotone A := fun k₁ k₂ hk x hx ↦ le_trans hx (hZk_mono k₁ k₂ hk x)
    have hsub_union : {x | E_Z + u ≤ Z x} ⊆ ⋃ k : ℕ, A k := fun x hx ↦ by
      have hlt : E_Z + (u - ε) < Z x := by linarith [show E_Z + u ≤ Z x from hx]
      obtain ⟨k, hk⟩ := ((tendsto_order.mp (hZk_tend x)).1 _ hlt).exists
      exact mem_iUnion.mpr ⟨k, hk.le⟩
    have hAk_le : ∀ k : ℕ, P.real (A k) ≤ Real.exp (-(n : ℝ) * (u - ε) ^ 2 /
        (2 * B * (2 * (E_Z + 3 * v) + (u - ε)))) := fun k ↦
      measureReal_finset_scaled_abs_ge_le_exp hn (hℱ_ne k) hB hE0 (sub_pos.mpr hεu)
        (fun h hh ↦ hmeas h (hℱ_sub k h hh)) (fun h hh ↦ hnn h (hℱ_sub k h hh))
        (fun h hh ↦ hbdd h (hℱ_sub k h hh)) (fun h hh ↦ hint h (hℱ_sub k h hh))
        ((integral_mono (hZk_int k) hZ_int (hZk_le_Z k)).trans hEZ)
    have htend_meas : Tendsto (fun k ↦ P.real (A k)) atTop (𝓝 (P.real (⋃ k, A k))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hA_mono)
    exact (measureReal_mono hsub_union).trans
      (le_of_tendsto htend_meas (Eventually.of_forall hAk_le))
  have hden_pos : 0 < 2 * B * (2 * (E_Z + 3 * v) + u) := by
    have : 0 < 2 * (E_Z + 3 * v) + u := by linarith
    positivity
  have hnum : ContinuousAt (fun ε : ℝ ↦ -(n : ℝ) * (u - ε) ^ 2) 0 :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousAt
  have hden : ContinuousAt (fun ε : ℝ ↦ 2 * B * (2 * (E_Z + 3 * v) + (u - ε))) 0 :=
    (continuous_const.mul (continuous_const.add (continuous_const.sub continuous_id))).continuousAt
  have hden0 : 2 * B * (2 * (E_Z + 3 * v) + (u - (0 : ℝ))) ≠ 0 := by
    rw [sub_zero]; exact hden_pos.ne'
  have hcont : ContinuousAt (fun ε : ℝ ↦ Real.exp (-(n : ℝ) * (u - ε) ^ 2 /
      (2 * B * (2 * (E_Z + 3 * v) + (u - ε))))) 0 :=
    Real.continuous_exp.continuousAt.comp (hnum.div hden hden0)
  have htend0 : Tendsto (fun ε : ℝ ↦ Real.exp (-(n : ℝ) * (u - ε) ^ 2 /
      (2 * B * (2 * (E_Z + 3 * v) + (u - ε))))) (𝓝[>] 0)
      (𝓝 (Real.exp (-(n : ℝ) * u ^ 2 / (2 * B * (2 * (E_Z + 3 * v) + u))))) := by
    simpa only [sub_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend0
    (eventually_of_mem (Ioo_mem_nhdsGT hu_pos) fun ε hε ↦ hbound_eps ε hε.1 hε.2)

private lemma sq_le_sq_of_abs_le {u b : ℝ} (h : |u| ≤ b) : u ^ 2 ≤ b ^ 2 :=
  (sq_abs u).symm.trans_le (pow_le_pow_left₀ (abs_nonneg u) h 2)

/-- **Sub-gamma MGF bound for a finite squared-class empirical supremum**: for any nonempty finite
family `ℱ : Finset (α → ℝ)` of measurable functions with `|g z| ≤ b` (`0 < b`) and
`∫ z, g z ^ 2 ∂Q ≤ v`, the unscaled supremum
`Z x := ℱ.sup' hℱ (fun g ↦ |∑ i, (g (x i) ^ 2 - ∫ z, g z ^ 2 ∂Q) / b ^ 2|)` satisfies
`HasSubGammaMGF (fun x ↦ Z x - ∫ x', Z x' ∂P) (Real.toNNReal (2 * (∫ Z + 3 * n * (v / b ^ 2)))) 1`
under `P := Measure.pi (fun _ : Fin n ↦ Q)`. -/
theorem hasSubGammaMGF_finset_abs_sq_empirical_sub_integral
    {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {n : ℕ} {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty) {b v : ℝ} (hb : 0 < b)
    (hmeas : ∀ g ∈ ℱ, Measurable g) (hbdd : ∀ g ∈ ℱ, ∀ z, |g z| ≤ b)
    (hvar : ∀ g ∈ ℱ, ∫ z, g z ^ 2 ∂Q ≤ v) :
    let P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ Q
    let Z : (Fin n → α) → ℝ :=
      fun x ↦ ℱ.sup' hℱ fun g ↦ |∑ i : Fin n, (g (x i) ^ 2 - ∫ z, g z ^ 2 ∂Q) / b ^ 2|
    HasSubGammaMGF (fun x ↦ Z x - ∫ x', Z x' ∂P)
      (Real.toNNReal (2 * ((∫ x', Z x' ∂P) + 3 * (n : ℝ) * (v / b ^ 2)))) 1 P := by
  classical
  intro P Z
  let sqMap : (α → ℝ) → (α → ℝ) := fun g z ↦ g z ^ 2
  let ℱ' : Finset (α → ℝ) := ℱ.image sqMap
  have hℱ' : ℱ'.Nonempty := hℱ.image sqMap
  have hZ_eq : ∀ x, Z x =
      ℱ'.sup' hℱ' fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / b ^ 2| := fun x ↦
    (Finset.sup'_image hℱ' (fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / b ^ 2|)).symm
  have hmain := hasSubGammaMGF_finset_abs_empirical_sub_integral_of_nonneg (n := n) hℱ'
    (sq_pos_of_pos hb)
    (fun h hh ↦ by obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh; exact (hmeas g hg).pow_const 2)
    (fun h hh z ↦ by obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hh; exact sq_nonneg (g z))
    (fun h hh z ↦ by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
      exact sq_le_sq_of_abs_le (hbdd g hg z))
    (fun h hh ↦ by obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh; exact hvar g hg)
  simpa only [← hZ_eq] using hmain

/-- **Finite-class exponential tail bound for squared empirical suprema**: under the hypotheses of
`hasSubGammaMGF_finset_abs_sq_empirical_sub_integral`, for every `u ≥ 0`,
`P.real {x | ∫ Z + u ≤ Z x} ≤ exp (-u ^ 2 / (2 * (2 * (∫ Z + 3 * n * (v / b ^ 2)) + u)))`. -/
theorem measureReal_finset_abs_sq_empirical_ge_le_exp
    {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {n : ℕ} {ℱ : Finset (α → ℝ)} (hℱ : ℱ.Nonempty) {b v u : ℝ} (hb : 0 < b) (hu : 0 ≤ u)
    (hmeas : ∀ g ∈ ℱ, Measurable g) (hbdd : ∀ g ∈ ℱ, ∀ z, |g z| ≤ b)
    (hvar : ∀ g ∈ ℱ, ∫ z, g z ^ 2 ∂Q ≤ v) :
    let P : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ Q
    let Z : (Fin n → α) → ℝ :=
      fun x ↦ ℱ.sup' hℱ fun g ↦ |∑ i : Fin n, (g (x i) ^ 2 - ∫ z, g z ^ 2 ∂Q) / b ^ 2|
    P.real {x | (∫ x', Z x' ∂P) + u ≤ Z x} ≤
      Real.exp (-(u ^ 2) / (2 * (2 * ((∫ x', Z x' ∂P) + 3 * (n : ℝ) * (v / b ^ 2)) + u))) := by
  classical
  intro P Z
  let sqMap : (α → ℝ) → (α → ℝ) := fun g z ↦ g z ^ 2
  let ℱ' : Finset (α → ℝ) := ℱ.image sqMap
  have hℱ' : ℱ'.Nonempty := hℱ.image sqMap
  have hZ_eq : ∀ x, Z x =
      ℱ'.sup' hℱ' fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / b ^ 2| := fun x ↦
    (Finset.sup'_image hℱ' (fun h ↦ |∑ i : Fin n, (h (x i) - ∫ z, h z ∂Q) / b ^ 2|)).symm
  have hmain := measureReal_finset_abs_empirical_ge_le_exp_of_nonneg (n := n) hℱ'
    (sq_pos_of_pos hb) hu
    (fun h hh ↦ by obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh; exact (hmeas g hg).pow_const 2)
    (fun h hh z ↦ by obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hh; exact sq_nonneg (g z))
    (fun h hh z ↦ by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
      exact sq_le_sq_of_abs_le (hbdd g hg z))
    (fun h hh ↦ by obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh; exact hvar g hg)
  simpa only [← hZ_eq] using hmain

/-- **Variance-sensitive empirical-process concentration for countable squared function classes**:
for any nonempty countable class `D : Set (α → ℝ)` of measurable functions with `|g z| ≤ b`
(`0 < b`) and `∫ z, g z ^ 2 ∂Q ≤ v`, setting
`Z x := ⨆ g : D, |(n : ℝ)⁻¹ * ∑ i : Fin n, g.val (x i) ^ 2 - ∫ z, g.val z ^ 2 ∂Q|`, for every
`u ≥ 0` and every `E_Z ≥ 0` with `∫ x, Z x ∂P ≤ E_Z`,
`P.real {x | E_Z + u ≤ Z x} ≤ exp (-n * u ^ 2 / (2 * b ^ 2 * (2 * (E_Z + 3 * v) + u)))`. -/
theorem measureReal_iSup_abs_sq_empirical_sub_integral_ge_le_exp
    {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {n : ℕ} {D : Set (α → ℝ)} (hD_count : D.Countable) (hD_ne : D.Nonempty)
    {b v E_Z u : ℝ} (hb : 0 < b) (hE0 : 0 ≤ E_Z) (hu : 0 ≤ u)
    (hmeas : ∀ g ∈ D, Measurable g) (hbdd : ∀ g ∈ D, ∀ z, |g z| ≤ b)
    (hvar : ∀ g ∈ D, ∫ z, g z ^ 2 ∂Q ≤ v)
    (hEZ : ∫ x, (⨆ g : D, |(n : ℝ)⁻¹ * ∑ i : Fin n, g.val (x i) ^ 2 - ∫ z, g.val z ^ 2 ∂Q|)
      ∂(Measure.pi fun _ : Fin n ↦ Q) ≤ E_Z) :
    (Measure.pi fun _ : Fin n ↦ Q).real
        {x | E_Z + u ≤
          ⨆ g : D, |(n : ℝ)⁻¹ * ∑ i : Fin n, g.val (x i) ^ 2 - ∫ z, g.val z ^ 2 ∂Q|} ≤
      Real.exp (-(n : ℝ) * u ^ 2 / (2 * b ^ 2 * (2 * (E_Z + 3 * v) + u))) := by
  let sqMap : (α → ℝ) → (α → ℝ) := fun g z ↦ g z ^ 2
  let D' : Set (α → ℝ) := sqMap '' D
  have hD'_count : D'.Countable := hD_count.image sqMap
  have hD'_ne : D'.Nonempty := hD_ne.image sqMap
  have hmeas' : ∀ h ∈ D', Measurable h := by
    rintro _ ⟨g, hg, rfl⟩; exact (hmeas g hg).pow_const 2
  have hnn' : ∀ h ∈ D', ∀ z, 0 ≤ h z := by
    rintro _ ⟨g, _, rfl⟩ z; exact sq_nonneg (g z)
  have hbdd' : ∀ h ∈ D', ∀ z, h z ≤ b ^ 2 := by
    rintro _ ⟨g, hg, rfl⟩ z; exact sq_le_sq_of_abs_le (hbdd g hg z)
  have hint' : ∀ h ∈ D', ∫ z, h z ∂Q ≤ v := by
    rintro _ ⟨g, hg, rfl⟩; exact hvar g hg
  have : Nonempty D := hD_ne.to_subtype
  have : Nonempty D' := hD'_ne.to_subtype
  have hsup_eq : ∀ x : Fin n → α,
      (⨆ h : D', |(n : ℝ)⁻¹ * ∑ i : Fin n, h.val (x i) - ∫ z, h.val z ∂Q|) =
        ⨆ g : D, |(n : ℝ)⁻¹ * ∑ i : Fin n, g.val (x i) ^ 2 - ∫ z, g.val z ^ 2 ∂Q| := fun x ↦ by
    have hterm_bdd : ∀ h ∈ D', |(n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) - ∫ z, h z ∂Q| ≤ b ^ 2 :=
      fun h hh ↦ by
      have hint_nn : 0 ≤ ∫ z, h z ∂Q := integral_nonneg (hnn' h hh)
      have hint_le : ∫ z, h z ∂Q ≤ b ^ 2 := by
        simpa using integral_mono
          (integrable_of_nonneg_le (Q := Q) (hmeas' h hh) (hnn' h hh) (hbdd' h hh))
          (integrable_const (b ^ 2)) (hbdd' h hh)
      have havg_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hnn' h hh (x i))
      have havg_le : (n : ℝ)⁻¹ * ∑ i : Fin n, h (x i) ≤ b ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp only [Nat.cast_zero, inv_zero, zero_mul]; exact sq_nonneg b
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbdd' h hh (x i))
            (by positivity)).trans_eq (by simp [inv_mul_cancel_left₀ hn_pos.ne'])
      rw [abs_le]; constructor <;> linarith
    have hbdd1 : BddAbove (range fun h : D' ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, h.val (x i) - ∫ z, h.val z ∂Q|) :=
      ⟨b ^ 2, by rintro _ ⟨h, rfl⟩; exact hterm_bdd h.val h.property⟩
    have hbdd2 : BddAbove (range fun g : D ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, g.val (x i) ^ 2 - ∫ z, g.val z ^ 2 ∂Q|) :=
      ⟨b ^ 2, by rintro _ ⟨g, rfl⟩; exact hterm_bdd (sqMap g.val) ⟨g.val, g.property, rfl⟩⟩
    refine le_antisymm (ciSup_le fun h ↦ ?_) (ciSup_le fun g ↦ ?_)
    · obtain ⟨g, hg, hge⟩ := h.property
      exact le_ciSup_of_le hbdd2 ⟨g, hg⟩ (by simp only [← hge]; rfl)
    · exact le_ciSup_of_le hbdd1 ⟨sqMap g.val, ⟨g.val, g.property, rfl⟩⟩ le_rfl
  simp_rw [← hsup_eq] at hEZ ⊢
  exact measureReal_iSup_abs_empirical_sub_integral_ge_le_exp_of_nonneg
    hD'_count hD'_ne (sq_pos_of_pos hb) hE0 hu hmeas' hnn' hbdd' hint' hEZ

end EmpiricalConcentration

example :
    let Q : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let h₀ : Bool → ℝ := fun b ↦ if b then 1 else 0
    let D : Set (Bool → ℝ) := {h₀}
    IsProbabilityMeasure Q ∧
      (Measure.pi fun _ : Fin 1 ↦ Q).real
          {x | (1 / 2 : ℝ) + (1 / 2 : ℝ) ≤
            ⨆ h : D, |(1 : ℝ)⁻¹ * ∑ i : Fin 1, h.val (x i) - ∫ z, h.val z ∂Q|} ≤
        Real.exp (-(1 : ℝ) * (1 / 2 : ℝ) ^ 2 /
          (2 * 1 * (2 * ((1 / 2 : ℝ) + 3 * (1 / 2 : ℝ)) + (1 / 2 : ℝ)))) ∧
      Real.exp (-(1 : ℝ) * (1 / 2 : ℝ) ^ 2 /
        (2 * 1 * (2 * ((1 / 2 : ℝ) + 3 * (1 / 2 : ℝ)) + (1 / 2 : ℝ)))) < 1 := by
  let Q : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hQ : IsProbabilityMeasure Q := ⟨by
    simp [Q, Bool.univ_eq, Measure.dirac_apply', ENNReal.inv_two_add_inv_two]⟩
  let _ : IsProbabilityMeasure Q := hQ
  let h₀ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let D : Set (Bool → ℝ) := {h₀}
  have hh₀_int : ∫ z, h₀ z ∂Q = 1 / 2 := by
    have hint : Integrable h₀ Q := Integrable.of_finite
    rw [integral_fintype hint]
    simp [Q, measureReal_def, h₀]
  have hsup_eq : ∀ x : Fin 1 → Bool,
      (⨆ h : D, |(1 : ℝ)⁻¹ * ∑ i : Fin 1, h.val (x i) - ∫ z, h.val z ∂Q|) = 1 / 2 := fun x ↦ by
    have : Unique D := ⟨⟨⟨h₀, rfl⟩⟩, fun ⟨h, hh⟩ ↦ Subtype.ext hh⟩
    rw [ciSup_unique,
      show (default : D).val = h₀ from Set.mem_singleton_iff.mp (default : D).property, hh₀_int]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, inv_one, one_mul, h₀]
    cases x 0 <;> norm_num
  have hEZ : ∫ x, (⨆ h : D, |(1 : ℝ)⁻¹ * ∑ i : Fin 1, h.val (x i) - ∫ z, h.val z ∂Q|)
      ∂(Measure.pi fun _ : Fin 1 ↦ Q) ≤ (1 / 2 : ℝ) := by
    simp_rw [hsup_eq]; simp
  have htail := measureReal_iSup_abs_empirical_sub_integral_ge_le_exp_of_nonneg (n := 1)
    (Set.countable_singleton h₀) (Set.singleton_nonempty h₀) (B := 1) (v := 1 / 2)
    (E_Z := 1 / 2) (u := 1 / 2) zero_lt_one (by norm_num) (by norm_num)
    (by rintro h rfl; exact Measurable.of_discrete)
    (by rintro h rfl z; cases z <;> norm_num [h₀])
    (by rintro h rfl z; cases z <;> norm_num [h₀])
    (by rintro h rfl; rw [hh₀_int])
    (by simpa only [Nat.cast_one] using hEZ)
  refine ⟨hQ, by simpa only [Nat.cast_one] using htail, Real.exp_lt_one_iff.mpr (by norm_num)⟩

end PaperLib.ProbabilityTheory
