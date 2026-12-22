module

public import PaperLib.Probability.Copula.Archimedean.Families
public import PaperLib.Probability.Copula.DiagonalTail
public import PaperLib.Statistics.Dependence.Concordance.ArchimedeanKendall
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Gumbel–Hougaard Generator and Parametric Copula Family

This module develops the Gumbel–Hougaard Laplace-type generator `ψ_{GH,θ}(s) = exp(-s^{1/θ})` and
the corresponding one-parameter family of strict Archimedean copulas `Copula.gumbelHougaard θ hθ`
for `θ ∈ [1, ∞)`.

## Main declarations

* `ProbabilityTheory.gumbelHougaardGen`, `ProbabilityTheory.hasDerivAt_gumbelHougaardGen`,
  `ProbabilityTheory.hasDerivAt_deriv_gumbelHougaardGen`,
  `ProbabilityTheory.isStrictLaplaceGenerator_gumbelHougaardGen_iff`,
  `ProbabilityTheory.isStrictLaplaceGenerator_gumbelHougaardGen`,
  `ProbabilityTheory.not_isStrictLaplaceGenerator_gumbelHougaardGen_half`,
  `ProbabilityTheory.strictLaplaceInv_gumbelHougaardGen`: the Gumbel–Hougaard generator, its first
  and second derivatives on `(0, ∞)`, sharp parameter characterization `1 ≤ θ`, counterexample at
  `θ = 1 / 2`, and closed-form inverse `(-log u)^θ`.
* `ProbabilityTheory.Copula.gumbelHougaard`, `ProbabilityTheory.Copula.gumbelHougaard_apply_of_pos`,
  `ProbabilityTheory.Copula.gumbelHougaard_one`, `ProbabilityTheory.Copula.swap_gumbelHougaard`,
  `ProbabilityTheory.Copula.gumbelHougaard_mono`,
  `ProbabilityTheory.Copula.gumbelHougaard_strictMono`,
  `ProbabilityTheory.Copula.indep_le_gumbelHougaard`,
  `ProbabilityTheory.Copula.indep_lt_gumbelHougaard`,
  `ProbabilityTheory.Copula.gumbelHougaard_lt_frechetUpper`: bundled Gumbel–Hougaard copulas,
  reduction to `Copula.indep` at `θ = 1`, symmetry, concordance monotonicity in `θ`, positive
  quadrant dominance, and strict upper-bound separation.
* `ProbabilityTheory.Copula.hasUpperTailDep_gumbelHougaard`,
  `ProbabilityTheory.Copula.hasLowerTailDep_gumbelHougaard`: asymmetric extremal tail dependence
  (`λ_U = 2 - 2^{1/θ}` and `λ_L = 0`).
* `ProbabilityTheory.Copula.hasDerivAt_gumbelHougaard_cdf_left`,
  `ProbabilityTheory.Copula.concaveOn_gumbelHougaard_cdf_left`: explicit first-coordinate partial
  derivative on `(0, 1)²` and concavity of `u ↦ C_{GH,θ}(u, v)` on `[0, 1]`.
* `ProbabilityTheory.kendallTau_of_sklarCopula_gumbelHougaard`,
  `ProbabilityTheory.kendallTau_of_sklarCopula_survival_gumbelHougaard`: Genest–MacKay Kendall's
  tau evaluation `τ = (θ - 1) / θ` for Gumbel–Hougaard Sklar and survival copulas.

## References

* Brahim Brahimi, *Involving copula functions in Conditional Tail Expectation*, arXiv:1205.4345
  (2014) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Gumbel–Hougaard Generator, Derivatives, and Sharp Parameter Range -/

/-- The **Gumbel–Hougaard Laplace generator** `ψ_{GH,θ}(s) = exp(-(s ^ (1 / θ)))`. -/
def gumbelHougaardGen (θ s : ℝ) : ℝ := Real.exp (-(s ^ (1 / θ)))

/-- Definitional unfolding of `gumbelHougaardGen`. -/
theorem gumbelHougaardGen_def (θ : ℝ) :
    gumbelHougaardGen θ = fun s ↦ Real.exp (-(s ^ (1 / θ))) := (rfl)

/-- Pointwise evaluation of `gumbelHougaardGen`. -/
@[simp, grind =] theorem gumbelHougaardGen_apply (θ s : ℝ) :
    gumbelHougaardGen θ s = Real.exp (-(s ^ (1 / θ))) := (rfl)

/-- First derivative of `gumbelHougaardGen θ` on `(0, ∞)`:
`ψ_{GH,θ}'(s) = -(1 / θ) * s ^ (1 / θ - 1) * ψ_{GH,θ}(s)`. -/
theorem hasDerivAt_gumbelHougaardGen (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (gumbelHougaardGen θ)
      (-(1 / θ) * s ^ (1 / θ - 1) * gumbelHougaardGen θ s) s := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ (1 / θ)) ((1 / θ) * s ^ (1 / θ - 1)) s := by
    simpa using (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
  rw [gumbelHougaardGen_def]
  exact hp.fun_neg.exp.congr_deriv (by ring)

/-- Explicit `deriv` formula for `gumbelHougaardGen θ` on `(0, ∞)`. -/
theorem deriv_gumbelHougaardGen (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (gumbelHougaardGen θ) s = -(1 / θ) * s ^ (1 / θ - 1) * gumbelHougaardGen θ s :=
  (hasDerivAt_gumbelHougaardGen θ hs).deriv

/-- Second derivative of `gumbelHougaardGen θ` on `(0, ∞)` for `θ ≠ 0`:
`ψ_{GH,θ}''(s) = (s ^ (1 / θ - 2) / θ ^ 2) * (θ - 1 + s ^ (1 / θ)) * ψ_{GH,θ}(s)`. -/
theorem hasDerivAt_deriv_gumbelHougaardGen {θ : ℝ} (hθ : θ ≠ 0) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv (gumbelHougaardGen θ))
      ((s ^ (1 / θ - 2) / θ ^ 2) * (θ - 1 + s ^ (1 / θ)) * gumbelHougaardGen θ s) s := by
  have hpref : HasDerivAt (fun t : ℝ ↦ -(1 / θ) * t ^ (1 / θ - 1))
      (-(1 / θ) * ((1 / θ - 1) * s ^ (1 / θ - 2))) s := by
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / θ - 1)) ((1 / θ - 1) * s ^ (1 / θ - 2)) s := by
      refine (Real.hasDerivAt_rpow_const (p := 1 / θ - 1) (Or.inl hs.ne')).congr_deriv ?_
      rw [show (1 / θ - 1) - 1 = 1 / θ - 2 by ring]
    exact hrpow.const_mul _
  have hfun : HasDerivAt (fun t : ℝ ↦ -(1 / θ) * t ^ (1 / θ - 1) * gumbelHougaardGen θ t)
      ((-(1 / θ) * ((1 / θ - 1) * s ^ (1 / θ - 2))) * gumbelHougaardGen θ s +
        (-(1 / θ) * s ^ (1 / θ - 1)) *
          (-(1 / θ) * s ^ (1 / θ - 1) * gumbelHougaardGen θ s)) s :=
    hpref.mul (hasDerivAt_gumbelHougaardGen θ hs)
  have hderiv_val : (-(1 / θ) * ((1 / θ - 1) * s ^ (1 / θ - 2))) * gumbelHougaardGen θ s +
      (-(1 / θ) * s ^ (1 / θ - 1)) *
        (-(1 / θ) * s ^ (1 / θ - 1) * gumbelHougaardGen θ s) =
      (s ^ (1 / θ - 2) / θ ^ 2) * (θ - 1 + s ^ (1 / θ)) * gumbelHougaardGen θ s := by
    have hmul : s ^ (1 / θ - 1) * s ^ (1 / θ - 1) = s ^ (1 / θ - 2) * s ^ (1 / θ) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1
      ring
    calc (-(1 / θ) * ((1 / θ - 1) * s ^ (1 / θ - 2))) * gumbelHougaardGen θ s +
          (-(1 / θ) * s ^ (1 / θ - 1)) *
            (-(1 / θ) * s ^ (1 / θ - 1) * gumbelHougaardGen θ s)
        = (-(1 / θ) * (1 / θ - 1) * s ^ (1 / θ - 2) +
            (1 / θ) ^ 2 * (s ^ (1 / θ - 1) * s ^ (1 / θ - 1))) * gumbelHougaardGen θ s := by ring
      _ = (-(1 / θ) * (1 / θ - 1) * s ^ (1 / θ - 2) +
            (1 / θ) ^ 2 * (s ^ (1 / θ - 2) * s ^ (1 / θ))) * gumbelHougaardGen θ s := by
            rw [hmul]
      _ = (s ^ (1 / θ - 2) / θ ^ 2) * (θ - 1 + s ^ (1 / θ)) * gumbelHougaardGen θ s := by
            field_simp [hθ]
            ring
  rw [hderiv_val] at hfun
  refine hfun.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
  exact deriv_gumbelHougaardGen θ ht

/-- Explicit second `deriv` formula for `gumbelHougaardGen θ` on `(0, ∞)` (`θ ≠ 0`). -/
theorem deriv_deriv_gumbelHougaardGen {θ : ℝ} (hθ : θ ≠ 0) {s : ℝ} (hs : 0 < s) :
    deriv (deriv (gumbelHougaardGen θ)) s =
      (s ^ (1 / θ - 2) / θ ^ 2) * (θ - 1 + s ^ (1 / θ)) * gumbelHougaardGen θ s :=
  (hasDerivAt_deriv_gumbelHougaardGen hθ hs).deriv

/-- **Sharp parameter characterization of the Gumbel–Hougaard generator**: for `θ > 0`,
`gumbelHougaardGen θ` is a strict Laplace-type generator on `[0, ∞)` if and only if `1 ≤ θ`. -/
theorem isStrictLaplaceGenerator_gumbelHougaardGen_iff {θ : ℝ} (hθ : 0 < θ) :
    IsStrictLaplaceGenerator (gumbelHougaardGen θ) ↔ 1 ≤ θ := by
  have hinv_pos : 0 < 1 / θ := one_div_pos.mpr hθ
  have hcont_rpow : Continuous (fun s : ℝ ↦ s ^ (1 / θ)) :=
    Real.continuous_rpow_const hinv_pos.le
  have hcont : Continuous (gumbelHougaardGen θ) := by
    rw [gumbelHougaardGen_def]
    exact Real.continuous_exp.comp hcont_rpow.neg
  constructor
  · intro hgen
    by_contra hlt
    push Not at hlt
    let s₀ : ℝ := (1 - θ) ^ θ
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hlt
    have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos h1θ_pos θ
    have hs₀_pow : s₀ ^ (1 / θ) = 1 - θ := by
      dsimp [s₀]
      rw [← Real.rpow_mul h1θ_pos.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
    have hsc : StrictConcaveOn ℝ (Set.Icc 0 s₀) (gumbelHougaardGen θ) := by
      refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 s₀) hcont.continuousOn ?_
      intro s hs
      rw [interior_Icc] at hs
      change deriv (deriv (gumbelHougaardGen θ)) s < 0
      rw [deriv_deriv_gumbelHougaardGen hθ.ne' hs.1]
      have hlt_pow : s ^ (1 / θ) < s₀ ^ (1 / θ) :=
        Real.rpow_lt_rpow hs.1.le hs.2 hinv_pos
      have hfac_neg : θ - 1 + s ^ (1 / θ) < 0 := by linarith [hs₀_pow]
      have hpre_pos : 0 < s ^ (1 / θ - 2) / θ ^ 2 :=
        div_pos (Real.rpow_pos_of_pos hs.1 _) (sq_pos_of_pos hθ)
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpre_pos hfac_neg) (Real.exp_pos _)
    have hstrict := hsc.2 (⟨le_rfl, hs₀_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 s₀)
      (⟨hs₀_pos.le, le_rfl⟩ : s₀ ∈ Set.Icc 0 s₀) hs₀_pos.ne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hconv := hgen.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (hs₀_pos.le : s₀ ∈ Set.Ici 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact not_lt_of_ge hconv hstrict
  · intro hθ₁
    rw [isStrictLaplaceGenerator_iff]
    have hzero : gumbelHougaardGen θ 0 = 1 := by
      simp only [gumbelHougaardGen_apply, one_div]
      rw [Real.zero_rpow (inv_ne_zero hθ.ne'), neg_zero, Real.exp_zero]
    refine ⟨hzero, ?_, hcont.continuousOn, ?_, ?_⟩
    · have hrpow_top : Tendsto (fun s : ℝ ↦ s ^ (1 / θ)) atTop atTop :=
        tendsto_rpow_atTop hinv_pos
      rw [gumbelHougaardGen_def]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hrpow_top)
    · intro s₁ hs₁ s₂ _ hlt
      simp only [gumbelHougaardGen_apply]
      exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.rpow_lt_rpow (mem_Ici.mp hs₁) hlt hinv_pos))
    · refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont.continuousOn
        (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs
        exact (hasDerivAt_gumbelHougaardGen θ hs).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hs
        exact (hasDerivAt_deriv_gumbelHougaardGen hθ.ne' hs).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hs
        change 0 ≤ deriv (deriv (gumbelHougaardGen θ)) s
        rw [deriv_deriv_gumbelHougaardGen hθ.ne' hs]
        have h1 : 0 ≤ θ - 1 + s ^ (1 / θ) :=
          add_nonneg (sub_nonneg.mpr hθ₁) (Real.rpow_nonneg hs.le _)
        exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg θ)) h1)
          (Real.exp_pos _).le

/-- For every `θ ≥ 1`, `gumbelHougaardGen θ` is a strict Laplace-type generator on `[0, ∞)`. -/
theorem isStrictLaplaceGenerator_gumbelHougaardGen {θ : ℝ} (hθ : 1 ≤ θ) :
    IsStrictLaplaceGenerator (gumbelHougaardGen θ) :=
  (isStrictLaplaceGenerator_gumbelHougaardGen_iff (zero_lt_one.trans_le hθ)).mpr hθ

/-- Sharpness witness: `gumbelHougaardGen (1 / 2)` is not a strict Laplace-type generator on
`[0, ∞)`. -/
theorem not_isStrictLaplaceGenerator_gumbelHougaardGen_half :
    ¬ IsStrictLaplaceGenerator (gumbelHougaardGen (1 / 2)) := by
  rw [isStrictLaplaceGenerator_gumbelHougaardGen_iff (by norm_num)]
  norm_num

/-- Explicit inverse `ψ_{GH,θ}^{-1}(u) = (-log u)^θ` of the Gumbel–Hougaard generator on `(0, 1]`.
-/
@[simp, grind =] theorem strictLaplaceInv_gumbelHougaardGen {θ : ℝ} (hθ : 1 ≤ θ)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (gumbelHougaardGen θ) u = (-Real.log u) ^ θ := by
  have hθ₀ : 0 < θ := zero_lt_one.trans_le hθ
  have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
  have hs_nn : 0 ≤ (-Real.log u) ^ θ := Real.rpow_nonneg hlog_nn θ
  have heval : gumbelHougaardGen θ ((-Real.log u) ^ θ) = u := by
    rw [gumbelHougaardGen_apply, ← Real.rpow_mul hlog_nn, mul_one_div_cancel hθ₀.ne',
      Real.rpow_one, neg_neg, Real.exp_log hu.1]
  conv_lhs => rw [← heval]
  exact strictLaplaceInv_apply_self (isStrictLaplaceGenerator_gumbelHougaardGen hθ) hs_nn

/-! ### 2. The Gumbel–Hougaard Copula Family and Order Properties -/

namespace Copula

/-- The **Gumbel–Hougaard copula** `C_{GH,θ}` with parameter `θ ∈ [1, ∞)`. -/
def gumbelHougaard (θ : ℝ) (hθ : 1 ≤ θ) : Copula :=
  ofStrictLaplace (gumbelHougaardGen θ) (isStrictLaplaceGenerator_gumbelHougaardGen hθ)

/-- Definitional unfolding of `Copula.gumbelHougaard`. -/
theorem gumbelHougaard_def (θ : ℝ) (hθ : 1 ≤ θ) :
    gumbelHougaard θ hθ =
      ofStrictLaplace (gumbelHougaardGen θ) (isStrictLaplaceGenerator_gumbelHougaardGen hθ) :=
  (rfl)

/-- Explicit closed-form evaluation of `Copula.gumbelHougaard θ hθ` on `(0, 1] × (0, 1]`:
`C_{GH,θ}(u, v) = exp(-((-log u)^θ + (-log v)^θ)^{1 / θ})`. -/
@[simp, grind =] theorem gumbelHougaard_apply_of_pos {θ : ℝ} (hθ : 1 ≤ θ)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    gumbelHougaard θ hθ u v =
      Real.exp (-(((-Real.log u) ^ θ + (-Real.log v) ^ θ) ^ (1 / θ))) := by
  have hgen := isStrictLaplaceGenerator_gumbelHougaardGen hθ
  rw [gumbelHougaard_def, ofStrictLaplace_apply_of_pos hgen hu hv,
    strictLaplaceInv_gumbelHougaardGen hθ ⟨hu, u.property.2⟩,
    strictLaplaceInv_gumbelHougaardGen hθ ⟨hv, v.property.2⟩,
    gumbelHougaardGen_apply]

/-- At parameter `θ = 1`, `Copula.gumbelHougaard` reduces to `Copula.indep`. -/
@[simp] theorem gumbelHougaard_one : gumbelHougaard 1 le_rfl = indep := by
  ext u v
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · rw [show u = 0 from Subtype.ext hu0.symm]; simp
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · rw [show v = 0 from Subtype.ext hv0.symm]; simp
  rw [gumbelHougaard_apply_of_pos le_rfl hu hv, indep_apply]
  simp [Real.rpow_one, Real.exp_add, Real.exp_log hu, Real.exp_log hv]
  ring

/-- Every Gumbel–Hougaard copula is symmetric. -/
@[simp] theorem swap_gumbelHougaard {θ : ℝ} (hθ : 1 ≤ θ) :
    (gumbelHougaard θ hθ).swap = gumbelHougaard θ hθ :=
  swap_ofStrictLaplace _ _

/-- **Parameter monotonicity of the Gumbel–Hougaard copula family**:
`1 ≤ θ₁ ≤ θ₂ → gumbelHougaard θ₁ ≤ gumbelHougaard θ₂`. -/
theorem gumbelHougaard_mono {θ₁ θ₂ : ℝ} (hθ₁ : 1 ≤ θ₁) (hθ₁₂ : θ₁ ≤ θ₂) :
    gumbelHougaard θ₁ hθ₁ ≤ gumbelHougaard θ₂ (hθ₁.trans hθ₁₂) := by
  have hθ₂ : 1 ≤ θ₂ := hθ₁.trans hθ₁₂
  have hθ₁_pos : 0 < θ₁ := zero_lt_one.trans_le hθ₁
  have hθ₂_pos : 0 < θ₂ := zero_lt_one.trans_le hθ₂
  let p : ℝ := θ₁ / θ₂
  have hp0 : 0 ≤ p := div_nonneg hθ₁_pos.le hθ₂_pos.le
  have hp1 : p ≤ 1 := (div_le_one hθ₂_pos).mpr hθ₁₂
  have hp_pos : 0 < p := div_pos hθ₁_pos hθ₂_pos
  have hgen₁ := isStrictLaplaceGenerator_gumbelHougaardGen hθ₁
  have hgen₂ := isStrictLaplaceGenerator_gumbelHougaardGen hθ₂
  rw [gumbelHougaard_def, gumbelHougaard_def]
  refine ofStrictLaplace_le_of_subadditive hgen₂ hgen₁ fun s t hs ht ↦ ?_
  have hω : ∀ x ≥ 0, strictLaplaceInv (gumbelHougaardGen θ₁) (gumbelHougaardGen θ₂ x) = x ^ p := by
    intro x hx
    have hmem := hgen₂.apply_mem_Ioc hx
    rw [strictLaplaceInv_gumbelHougaardGen hθ₁ hmem, gumbelHougaardGen_apply, Real.log_exp,
      neg_neg, ← Real.rpow_mul hx]
    congr 1
    dsimp [p]
    ring
  rw [hω (s + t) (add_nonneg hs ht), hω s hs, hω t ht]
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ p) := Real.concaveOn_rpow hp0 hp1
  exact subadditive_Ici_of_concaveOn hconc (Real.zero_rpow hp_pos.ne') hs ht

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem halfUnit_pos : 0 < (halfUnit : ℝ) := by norm_num [halfUnit]

private theorem log_halfUnit_neg : Real.log (halfUnit : ℝ) < 0 :=
  Real.log_neg halfUnit_pos (by norm_num [halfUnit])

/-- **Strict parameter monotonicity of the Gumbel–Hougaard copula family**:
`1 ≤ θ₁ < θ₂ → gumbelHougaard θ₁ < gumbelHougaard θ₂`. -/
theorem gumbelHougaard_strictMono {θ₁ θ₂ : ℝ} (hθ₁ : 1 ≤ θ₁) (hθ₁₂ : θ₁ < θ₂) :
    gumbelHougaard θ₁ hθ₁ < gumbelHougaard θ₂ (hθ₁.trans hθ₁₂.le) := by
  have hθ₂ : 1 ≤ θ₂ := hθ₁.trans hθ₁₂.le
  have hθ₁_pos : 0 < θ₁ := zero_lt_one.trans_le hθ₁
  have hθ₂_pos : 0 < θ₂ := zero_lt_one.trans_le hθ₂
  refine lt_of_le_of_ne (gumbelHougaard_mono hθ₁ hθ₁₂.le) fun heq ↦ ?_
  have hval := congrArg (fun C : Copula ↦ C halfUnit halfUnit) heq
  rw [gumbelHougaard_apply_of_pos hθ₁ halfUnit_pos halfUnit_pos,
    gumbelHougaard_apply_of_pos hθ₂ halfUnit_pos halfUnit_pos] at hval
  have hl_pos : 0 < -Real.log (halfUnit : ℝ) := neg_pos.mpr log_halfUnit_neg
  have hdiag (θ : ℝ) (hθ_pos : 0 < θ) :
      ((-Real.log (halfUnit : ℝ)) ^ θ + (-Real.log (halfUnit : ℝ)) ^ θ) ^ (1 / θ) =
        (2 : ℝ) ^ (1 / θ) * (-Real.log (halfUnit : ℝ)) := by
    rw [← two_mul, Real.mul_rpow two_pos.le (Real.rpow_nonneg hl_pos.le _),
      ← Real.rpow_mul hl_pos.le, mul_one_div_cancel hθ_pos.ne', Real.rpow_one]
  rw [hdiag θ₁ hθ₁_pos, hdiag θ₂ hθ₂_pos] at hval
  have hlt_exp : (2 : ℝ) ^ (1 / θ₂) < (2 : ℝ) ^ (1 / θ₁) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (one_div_lt_one_div_of_lt hθ₁_pos hθ₁₂)
  have hlt_arg : -((2 : ℝ) ^ (1 / θ₁) * (-Real.log (halfUnit : ℝ))) <
      -((2 : ℝ) ^ (1 / θ₂) * (-Real.log (halfUnit : ℝ))) := by nlinarith
  exact (Real.exp_lt_exp.mpr hlt_arg).ne hval

/-- Positive quadrant dominance of `Copula.gumbelHougaard`:
`indep ≤ gumbelHougaard θ hθ` for all `θ ≥ 1`. -/
theorem indep_le_gumbelHougaard {θ : ℝ} (hθ : 1 ≤ θ) : indep ≤ gumbelHougaard θ hθ := by
  simpa only [gumbelHougaard_one] using gumbelHougaard_mono le_rfl hθ

/-- Strict positive quadrant dependence of the Gumbel–Hougaard copula:
`indep < gumbelHougaard θ hθ` for all `θ > 1`. -/
theorem indep_lt_gumbelHougaard {θ : ℝ} (hθ : 1 < θ) : indep < gumbelHougaard θ hθ.le := by
  simpa only [gumbelHougaard_one] using gumbelHougaard_strictMono le_rfl hθ

/-- Strict upper-bound separation `gumbelHougaard θ hθ < frechetUpper` for all `θ ≥ 1`. -/
theorem gumbelHougaard_lt_frechetUpper {θ : ℝ} (hθ : 1 ≤ θ) :
    gumbelHougaard θ hθ < frechetUpper :=
  lt_of_le_of_ne le_top (ofStrictLaplace_ne_frechetUpper _ _)

/-! ### 3. Extremal Tail Dependence of the Gumbel–Hougaard Family -/

private lemma gumbelHougaard_diag_eq {θ : ℝ} (hθ : 1 ≤ θ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    gumbelHougaard θ hθ ⟨u, hu.1.le, hu.2.le⟩ ⟨u, hu.1.le, hu.2.le⟩ = u ^ ((2 : ℝ) ^ (1 / θ)) := by
  have hθ₀ : 0 < θ := zero_lt_one.trans_le hθ
  have hl_pos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  rw [gumbelHougaard_apply_of_pos hθ hu.1 hu.1, ← two_mul,
    Real.mul_rpow two_pos.le (Real.rpow_nonneg hl_pos.le _),
    ← Real.rpow_mul hl_pos.le, mul_one_div_cancel hθ₀.ne', Real.rpow_one,
    Real.rpow_def_of_pos hu.1]
  congr 1
  ring

/-- **Gumbel–Hougaard upper tail dependence**: for every `θ ≥ 1`, `Copula.gumbelHougaard θ hθ` has
upper tail-dependence coefficient `2 - 2 ^ (1 / θ)`. -/
theorem hasUpperTailDep_gumbelHougaard {θ : ℝ} (hθ : 1 ≤ θ) :
    (gumbelHougaard θ hθ).HasUpperTailDep (2 - (2 : ℝ) ^ (1 / θ)) := by
  rw [hasUpperTailDep_iff]
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ ((2 : ℝ) ^ (1 / θ))) ((2 : ℝ) ^ (1 / θ)) 1 := by
    simpa using Real.hasDerivAt_rpow_const (p := (2 : ℝ) ^ (1 / θ)) (Or.inl one_ne_zero)
  have hsub_nhds : 𝓝[Set.Ioo (0 : ℝ) 1] 1 ≤ 𝓝[≠] 1 :=
    nhdsWithin_mono 1 fun _ hu ↦ hu.2.ne
  have hslope : Tendsto (fun u : ℝ ↦ (u ^ ((2 : ℝ) ^ (1 / θ)) - 1) / (u - 1))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 ((2 : ℝ) ^ (1 / θ))) := by
    refine (hd.tendsto_slope.mono_left hsub_nhds).congr' (Eventually.of_forall fun u ↦ ?_)
    rw [slope_def_field, Real.one_rpow]
  have hlim : Tendsto (fun u : ℝ ↦ 2 - (u ^ ((2 : ℝ) ^ (1 / θ)) - 1) / (u - 1))
      (𝓝[Set.Ioo 0 1] 1) (𝓝 (2 - (2 : ℝ) ^ (1 / θ))) :=
    tendsto_const_nhds.sub hslope
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hne1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
  have hne2 : u - 1 ≠ 0 := sub_ne_zero.mpr hu.2.ne
  rw [(gumbelHougaard θ hθ).upperTailQuotient_of_mem_Ioo hu, gumbelHougaard_diag_eq hθ hu]
  field_simp [hne1, hne2]
  ring

/-- **Gumbel–Hougaard lower tail independence**: for every `θ ≥ 1`, `Copula.gumbelHougaard θ hθ`
has lower tail-dependence coefficient `0`. -/
theorem hasLowerTailDep_gumbelHougaard {θ : ℝ} (hθ : 1 ≤ θ) :
    (gumbelHougaard θ hθ).HasLowerTailDep 0 := by
  rw [hasLowerTailDep_iff]
  have hinv_pos : 0 < 1 / θ := one_div_pos.mpr (zero_lt_one.trans_le hθ)
  have hgt : 1 < (2 : ℝ) ^ (1 / θ) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hinv_pos
  have hp : 0 < (2 : ℝ) ^ (1 / θ) - 1 := sub_pos.mpr hgt
  have hcont : ContinuousAt (fun u : ℝ ↦ u ^ ((2 : ℝ) ^ (1 / θ) - 1)) 0 :=
    Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)
  have hlim : Tendsto (fun u : ℝ ↦ u ^ ((2 : ℝ) ^ (1 / θ) - 1)) (𝓝[Set.Ioo 0 1] 0) (𝓝 0) := by
    have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioo 0 1))
    rwa [Real.zero_rpow hp.ne'] at h0
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [(gumbelHougaard θ hθ).lowerTailQuotient_of_mem_Ioo hu, gumbelHougaard_diag_eq hθ hu,
    Real.rpow_sub hu.1, Real.rpow_one]

/-! ### 4. First-Coordinate Partial Derivative and Slice Concavity -/

private lemma gumbelHougaard_cdf_eq_exp_neg {θ : ℝ} (hθ : 1 ≤ θ) {u v : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1) :
    (gumbelHougaard θ hθ).cdf u v =
      Real.exp (-(((-Real.log u) ^ θ + (-Real.log v) ^ θ) ^ (1 / θ))) := by
  rw [Copula.cdf_of_mem_Icc _ ⟨hu.le, hu1⟩ ⟨hv.le, hv1⟩,
    gumbelHougaard_apply_of_pos hθ hu hv]

/-- Explicit first-coordinate partial derivative of `(Copula.gumbelHougaard θ hθ).cdf` on
`(0, 1)²`:
`∂_u C_{GH,θ}(u, v₀) = u⁻¹ (-log u)^{θ - 1} C_{GH,θ}(u, v₀) (-log C_{GH,θ}(u, v₀))^{1 - θ}`. -/
theorem hasDerivAt_gumbelHougaard_cdf_left {θ : ℝ} (hθ : 1 ≤ θ) {u₀ v₀ : ℝ}
    (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u ↦ (gumbelHougaard θ hθ).cdf u v₀)
      (u₀⁻¹ * (-Real.log u₀) ^ (θ - 1) * (gumbelHougaard θ hθ).cdf u₀ v₀ *
        (-Real.log ((gumbelHougaard θ hθ).cdf u₀ v₀)) ^ (1 - θ)) u₀ := by
  have hθ₀ : 0 < θ := zero_lt_one.trans_le hθ
  set b : ℝ := (-Real.log v₀) ^ θ
  have hlu₀ : 0 < -Real.log u₀ := neg_pos.mpr (Real.log_neg hu₀.1 hu₀.2)
  have hlv₀ : 0 < -Real.log v₀ := neg_pos.mpr (Real.log_neg hv₀.1 hv₀.2)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hlv₀ θ
  have hsum_pos : 0 < (-Real.log u₀) ^ θ + b :=
    add_pos (Real.rpow_pos_of_pos hlu₀ θ) hb_pos
  have hd_log : HasDerivAt (fun u : ℝ ↦ -Real.log u) (-u₀⁻¹) u₀ :=
    (Real.hasDerivAt_log hu₀.1.ne').neg
  have hd_pow : HasDerivAt (fun u : ℝ ↦ (-Real.log u) ^ θ + b)
      (θ * (-Real.log u₀) ^ (θ - 1) * (-u₀⁻¹)) u₀ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (-Real.log u) ^ θ)
        (θ * (-Real.log u₀) ^ (θ - 1) * (-u₀⁻¹)) u₀ :=
      (hd_log.rpow_const (Or.inl hlu₀.ne')).congr_deriv (by ring)
    exact h1.add_const b
  have hd_outer : HasDerivAt (fun u : ℝ ↦ ((-Real.log u) ^ θ + b) ^ (1 / θ))
      ((1 / θ) * ((-Real.log u₀) ^ θ + b) ^ (1 / θ - 1) *
        (θ * (-Real.log u₀) ^ (θ - 1) * (-u₀⁻¹))) u₀ :=
    (hd_pow.rpow_const (Or.inl hsum_pos.ne')).congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(((-Real.log u) ^ θ + b) ^ (1 / θ))))
      (-((1 / θ) * ((-Real.log u₀) ^ θ + b) ^ (1 / θ - 1) *
        (θ * (-Real.log u₀) ^ (θ - 1) * (-u₀⁻¹))) *
        Real.exp (-(((-Real.log u₀) ^ θ + b) ^ (1 / θ)))) u₀ :=
    hd_outer.fun_neg.exp.congr_deriv (by ring)
  have hC₀ : (gumbelHougaard θ hθ).cdf u₀ v₀ =
      Real.exp (-(((-Real.log u₀) ^ θ + b) ^ (1 / θ))) :=
    gumbelHougaard_cdf_eq_exp_neg hθ hu₀.1 hu₀.2.le hv₀.1 hv₀.2.le
  have hlogC₀ : -Real.log ((gumbelHougaard θ hθ).cdf u₀ v₀) =
      ((-Real.log u₀) ^ θ + b) ^ (1 / θ) := by
    rw [hC₀, Real.log_exp, neg_neg]
  have hpowC : (-Real.log ((gumbelHougaard θ hθ).cdf u₀ v₀)) ^ (1 - θ) =
      ((-Real.log u₀) ^ θ + b) ^ (1 / θ - 1) := by
    rw [hlogC₀, ← Real.rpow_mul hsum_pos.le]
    congr 1
    field_simp [hθ₀.ne']
  have hd_simp :
      -((1 / θ) * ((-Real.log u₀) ^ θ + b) ^ (1 / θ - 1) *
        (θ * (-Real.log u₀) ^ (θ - 1) * (-u₀⁻¹))) *
        Real.exp (-(((-Real.log u₀) ^ θ + b) ^ (1 / θ))) =
      u₀⁻¹ * (-Real.log u₀) ^ (θ - 1) * (gumbelHougaard θ hθ).cdf u₀ v₀ *
        (-Real.log ((gumbelHougaard θ hθ).cdf u₀ v₀)) ^ (1 - θ) := by
    rw [← hC₀, hpowC]
    field_simp [hθ₀.ne']
  rw [hd_simp] at hd_exp
  refine hd_exp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu₀.1 hu₀.2] with u hu
  exact gumbelHougaard_cdf_eq_exp_neg hθ hu.1 hu.2.le hv₀.1 hv₀.2.le

private lemma gumbelHougaard_cdf_left_deriv_antitone {θ : ℝ} (hθ : 1 ≤ θ) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Ioo (0 : ℝ) 1) :
    AntitoneOn (fun u ↦ deriv (fun x ↦ (gumbelHougaard θ hθ).cdf x v₀) u) (Set.Ioo 0 1) := by
  have hθ₀ : 0 < θ := zero_lt_one.trans_le hθ
  set b : ℝ := (-Real.log v₀) ^ θ
  have hlv₀ : 0 < -Real.log v₀ := neg_pos.mpr (Real.log_neg hv₀.1 hv₀.2)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hlv₀ θ
  let rpowQuot : ℝ → ℝ := fun s ↦ (s / (s ^ θ + b) ^ (1 / θ)) ^ (θ - 1)
  let logDiff : ℝ → ℝ := fun s ↦ s - (s ^ θ + b) ^ (1 / θ)
  have hrpowQuot_bounds : ∀ s > 0, 0 ≤ s / (s ^ θ + b) ^ (1 / θ) ∧
      s / (s ^ θ + b) ^ (1 / θ) ≤ 1 := fun s hs ↦ by
    have hsθ_pos : 0 < s ^ θ := Real.rpow_pos_of_pos hs θ
    have hsum_pos : 0 < s ^ θ + b := add_pos hsθ_pos hb_pos
    have hden_pos : 0 < (s ^ θ + b) ^ (1 / θ) := Real.rpow_pos_of_pos hsum_pos _
    have hle_sum : s ^ θ ≤ s ^ θ + b := le_add_of_nonneg_right hb_pos.le
    have hs_eq : s = (s ^ θ) ^ (1 / θ) := by
      rw [← Real.rpow_mul hs.le, mul_one_div_cancel hθ₀.ne', Real.rpow_one]
    have hle_den : s ≤ (s ^ θ + b) ^ (1 / θ) := by
      conv_lhs => rw [hs_eq]
      exact Real.rpow_le_rpow hsθ_pos.le hle_sum (one_div_nonneg.mpr hθ₀.le)
    exact ⟨div_nonneg hs.le hden_pos.le, (div_le_one hden_pos).mpr hle_den⟩
  have hrpowQuot_mono : MonotoneOn rpowQuot (Set.Ioi 0) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hr1 : 0 ≤ s₁ / (s₁ ^ θ + b) ^ (1 / θ) := (hrpowQuot_bounds s₁ hs₁).1
    have hq_le : s₁ / (s₁ ^ θ + b) ^ (1 / θ) ≤ s₂ / (s₂ ^ θ + b) ^ (1 / θ) := by
      have hratio : s₁ ^ θ / (s₁ ^ θ + b) ≤ s₂ ^ θ / (s₂ ^ θ + b) := by
        have hp1 : 0 < s₁ ^ θ + b := add_pos (Real.rpow_pos_of_pos hs₁ θ) hb_pos
        have hp2 : 0 < s₂ ^ θ + b := add_pos (Real.rpow_pos_of_pos hs₂ θ) hb_pos
        rw [div_le_div_iff₀ hp1 hp2]
        have hspow : s₁ ^ θ ≤ s₂ ^ θ := Real.rpow_le_rpow hs₁.le h12 hθ₀.le
        nlinarith [hb_pos.le]
      have hpow_le : (s₁ ^ θ / (s₁ ^ θ + b)) ^ (1 / θ) ≤ (s₂ ^ θ / (s₂ ^ θ + b)) ^ (1 / θ) :=
        Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hs₁.le θ)
          (add_pos (Real.rpow_pos_of_pos hs₁ θ) hb_pos).le) hratio (one_div_nonneg.mpr hθ₀.le)
      have hrew (s : ℝ) (hs : 0 < s) :
          (s ^ θ / (s ^ θ + b)) ^ (1 / θ) = s / (s ^ θ + b) ^ (1 / θ) := by
        rw [Real.div_rpow (Real.rpow_nonneg hs.le θ)
          (add_pos (Real.rpow_pos_of_pos hs θ) hb_pos).le,
          ← Real.rpow_mul hs.le, mul_one_div_cancel hθ₀.ne', Real.rpow_one]
      rwa [hrew s₁ hs₁, hrew s₂ hs₂] at hpow_le
    exact Real.rpow_le_rpow hr1 hq_le (sub_nonneg.mpr hθ)
  have hlogDiff_mono : MonotoneOn logDiff (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ fun s hs ↦ ?_
    · refine continuousOn_id.sub ?_
      have hr1 : ContinuousOn (fun s : ℝ ↦ s ^ θ) (Set.Ioi 0) :=
        continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne'
      exact (hr1.add continuousOn_const).rpow_const fun s hs ↦
        Or.inl (add_pos (Real.rpow_pos_of_pos (mem_Ioi.mp hs) θ) hb_pos).ne'
    · intro s hs
      rw [interior_Ioi] at hs
      have hsum_pos : 0 < s ^ θ + b := add_pos (Real.rpow_pos_of_pos hs θ) hb_pos
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ θ + b) (θ * s ^ (θ - 1)) s :=
        ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).add_const b).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (t ^ θ + b) ^ (1 / θ))
          ((1 / θ) * (s ^ θ + b) ^ (1 / θ - 1) * (θ * s ^ (θ - 1))) s :=
        (hd1.rpow_const (Or.inl hsum_pos.ne')).congr_deriv (by ring)
      exact ((hasDerivAt_id s).fun_sub hd2).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hs
      have hsum_pos : 0 < s ^ θ + b := add_pos (Real.rpow_pos_of_pos hs θ) hb_pos
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ θ + b) (θ * s ^ (θ - 1)) s :=
        ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).add_const b).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (t ^ θ + b) ^ (1 / θ))
          ((1 / θ) * (s ^ θ + b) ^ (1 / θ - 1) * (θ * s ^ (θ - 1))) s :=
        (hd1.rpow_const (Or.inl hsum_pos.ne')).congr_deriv (by ring)
      have hd : HasDerivAt logDiff
          (1 - 1 / θ * (s ^ θ + b) ^ (1 / θ - 1) * (θ * s ^ (θ - 1))) s :=
        (hasDerivAt_id s).fun_sub hd2
      rw [hd.deriv]
      have hpow_le : (s / (s ^ θ + b) ^ (1 / θ)) ^ (θ - 1) ≤ 1 :=
        Real.rpow_le_one (hrpowQuot_bounds s hs).1 (hrpowQuot_bounds s hs).2 (sub_nonneg.mpr hθ)
      have hfac_eq : (1 / θ) * (s ^ θ + b) ^ (1 / θ - 1) * (θ * s ^ (θ - 1)) =
          (s / (s ^ θ + b) ^ (1 / θ)) ^ (θ - 1) := by
        have hden_pos : 0 < (s ^ θ + b) ^ (1 / θ) := Real.rpow_pos_of_pos hsum_pos _
        rw [Real.div_rpow hs.le hden_pos.le, ← Real.rpow_mul hsum_pos.le,
          show (1 / θ) * (θ - 1) = 1 - 1 / θ by field_simp [hθ₀.ne'],
          div_eq_mul_inv (s ^ (θ - 1)), ← Real.rpow_neg hsum_pos.le,
          show -(1 - 1 / θ) = 1 / θ - 1 by ring]
        field_simp [hθ₀.ne']
      rw [hfac_eq]
      linarith
  have hderiv_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun x ↦ (gumbelHougaard θ hθ).cdf x v₀) u =
        rpowQuot (-Real.log u) * Real.exp (logDiff (-Real.log u)) := by
    intro u hu
    rw [(hasDerivAt_gumbelHougaard_cdf_left hθ hu hv₀).deriv,
      gumbelHougaard_cdf_eq_exp_neg hθ hu.1 hu.2.le hv₀.1 hv₀.2.le, Real.log_exp, neg_neg]
    set s : ℝ := -Real.log u
    have hs : 0 < s := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    have hsum_pos : 0 < s ^ θ + b := add_pos (Real.rpow_pos_of_pos hs θ) hb_pos
    have hden_pos : 0 < (s ^ θ + b) ^ (1 / θ) := Real.rpow_pos_of_pos hsum_pos _
    have hinv : u⁻¹ = Real.exp s := by
      rw [show s = -Real.log u by rfl, Real.exp_neg, Real.exp_log hu.1]
    have hneg_rpow : ((s ^ θ + b) ^ (1 / θ)) ^ (1 - θ) = ((s ^ θ + b) ^ (1 / θ)) ^ (-(θ - 1)) := by
      congr 1; ring
    dsimp [rpowQuot, logDiff]
    rw [Real.div_rpow hs.le hden_pos.le, Real.rpow_sub hs, Real.rpow_one, hinv]
    calc Real.exp s * (s ^ θ / s) * Real.exp (-((s ^ θ + b) ^ (1 / θ))) *
          ((s ^ θ + b) ^ (1 / θ)) ^ (1 - θ)
        = (s ^ θ / s) * ((s ^ θ + b) ^ (1 / θ)) ^ (1 - θ) *
            (Real.exp s * Real.exp (-((s ^ θ + b) ^ (1 / θ)))) := by ring
      _ = s ^ θ / s / ((s ^ θ + b) ^ (1 / θ)) ^ (θ - 1) *
            Real.exp (s - (s ^ θ + b) ^ (1 / θ)) := by
          rw [hneg_rpow, Real.rpow_neg hden_pos.le, ← Real.exp_add, ← sub_eq_add_neg]
          field_simp [hden_pos.ne']
  intro u₁ hu₁ u₂ hu₂ hu12
  dsimp only
  rw [hderiv_eq u₁ hu₁, hderiv_eq u₂ hu₂]
  have hs₁ : 0 < -Real.log u₁ := neg_pos.mpr (Real.log_neg hu₁.1 hu₁.2)
  have hs₂ : 0 < -Real.log u₂ := neg_pos.mpr (Real.log_neg hu₂.1 hu₂.2)
  have hs_le : -Real.log u₂ ≤ -Real.log u₁ := neg_le_neg (Real.log_le_log hu₁.1 hu12)
  have h1 : 0 ≤ rpowQuot (-Real.log u₂) :=
    Real.rpow_nonneg (hrpowQuot_bounds (-Real.log u₂) hs₂).1 _
  have h2 : rpowQuot (-Real.log u₂) ≤ rpowQuot (-Real.log u₁) := hrpowQuot_mono hs₂ hs₁ hs_le
  have h3 : 0 ≤ Real.exp (logDiff (-Real.log u₂)) := (Real.exp_pos _).le
  have h4 : Real.exp (logDiff (-Real.log u₂)) ≤ Real.exp (logDiff (-Real.log u₁)) :=
    Real.exp_le_exp.mpr (hlogDiff_mono hs₂ hs₁ hs_le)
  exact mul_le_mul h2 h4 h3 (h1.trans h2)

/-- **First-coordinate concavity of Gumbel–Hougaard copulas**: for every `θ ≥ 1` and fixed
`v₀ ∈ [0, 1]`, the slice `u ↦ (gumbelHougaard θ hθ).cdf u v₀` is concave on `[0, 1]`. -/
theorem concaveOn_gumbelHougaard_cdf_left {θ : ℝ} (hθ : 1 ≤ θ) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun u ↦ (gumbelHougaard θ hθ).cdf u v₀) := by
  rcases eq_or_lt_of_le hv₀.1 with rfl | hv₀_pos
  · have hfun : (fun u ↦ (gumbelHougaard θ hθ).cdf u 0) = fun _ ↦ (0 : ℝ) :=
      funext fun u ↦ (gumbelHougaard θ hθ).cdf_of_nonpos_right u le_rfl
    rw [hfun]
    exact concaveOn_const 0 (convex_Icc 0 1)
  rcases eq_or_lt_of_le hv₀.2 with rfl | hv₀_lt1
  · refine (concaveOn_id (convex_Icc 0 1)).congr fun u hu ↦ ?_
    rw [id_eq, (gumbelHougaard θ hθ).cdf_of_one_le_right u le_rfl,
      Set.projIcc_of_mem zero_le_one hu]
  have hv₀_Ioo : v₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv₀_pos, hv₀_lt1⟩
  have hcont : ContinuousOn (fun u ↦ (gumbelHougaard θ hθ).cdf u v₀) (Set.Icc 0 1) :=
    ((gumbelHougaard θ hθ).continuous_uncurry_cdf.comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hdiff : DifferentiableOn ℝ (fun u ↦ (gumbelHougaard θ hθ).cdf u v₀)
      (interior (Set.Icc 0 1)) := by
    intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_gumbelHougaard_cdf_left hθ hu hv₀_Ioo).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (deriv (fun u ↦ (gumbelHougaard θ hθ).cdf u v₀))
      (interior (Set.Icc 0 1)) := by
    rw [interior_Icc]
    exact gumbelHougaard_cdf_left_deriv_antitone hθ hv₀_Ioo
  exact hanti.concaveOn_of_deriv (convex_Icc 0 1) hcont hdiff

end Copula

/-! ### 5. Genest–MacKay Evaluation of Kendall's Tau for Gumbel–Hougaard -/

private lemma gumbelHougaardGen_deriv_sq_integral {θ : ℝ} (hθ : 1 ≤ θ) :
    (∫ s in Set.Ioi (0 : ℝ), s * (-(1 / θ) * s ^ (1 / θ - 1) * gumbelHougaardGen θ s) ^ 2) =
      1 / (4 * θ) := by
  have hθ₀ : 0 < θ := zero_lt_one.trans_le hθ
  have hinv_pos : 0 < 1 / θ := one_div_pos.mpr hθ₀
  let H : ℝ → ℝ := fun s ↦ -(1 / (4 * θ)) * (2 * s ^ (1 / θ) + 1) * Real.exp (-2 * s ^ (1 / θ))
  have hH_cont : ContinuousWithinAt H (Set.Ici 0) 0 := by
    have hcont : Continuous H := by
      have hp : Continuous (fun s : ℝ ↦ s ^ (1 / θ)) := Real.continuous_rpow_const hinv_pos.le
      exact (continuous_const.mul ((continuous_const.mul hp).add continuous_const)).mul
        (Real.continuous_exp.comp (continuous_const.mul hp))
    exact hcont.continuousWithinAt
  have hH_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt H (s * (-(1 / θ) * s ^ (1 / θ - 1) * gumbelHougaardGen θ s) ^ 2) s := by
    intro s hs
    have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / θ)) ((1 / θ) * s ^ (1 / θ - 1)) s := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(1 / (4 * θ)) * (2 * t ^ (1 / θ) + 1))
        (-(1 / (4 * θ)) * (2 * ((1 / θ) * s ^ (1 / θ - 1)))) s :=
      ((hd_rpow.const_mul 2).add_const 1).const_mul _
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t ^ (1 / θ)))
        ((-2 * ((1 / θ) * s ^ (1 / θ - 1))) * Real.exp (-2 * s ^ (1 / θ))) s :=
      (hd_rpow.const_mul (-2)).exp.congr_deriv (by ring)
    have h_exp : Real.exp (-2 * s ^ (1 / θ)) = (gumbelHougaardGen θ s) ^ 2 := by
      rw [gumbelHougaardGen_apply, sq, ← Real.exp_add]
      congr 1
      ring
    have h_rpow_sq : s * (s ^ (1 / θ - 1)) ^ 2 = s ^ (1 / θ) * s ^ (1 / θ - 1) := by
      calc s * (s ^ (1 / θ - 1)) ^ 2
          = (s ^ (1 : ℝ) * s ^ (1 / θ - 1)) * s ^ (1 / θ - 1) := by rw [Real.rpow_one, sq]; ring
        _ = s ^ (1 + (1 / θ - 1)) * s ^ (1 / θ - 1) := by rw [← Real.rpow_add hs]
        _ = s ^ (1 / θ) * s ^ (1 / θ - 1) := by ring_nf
    refine (hd1.mul hd2).congr_deriv ?_
    calc -(1 / (4 * θ)) * (2 * ((1 / θ) * s ^ (1 / θ - 1))) * Real.exp (-2 * s ^ (1 / θ)) +
          -(1 / (4 * θ)) * (2 * s ^ (1 / θ) + 1) *
            (-2 * ((1 / θ) * s ^ (1 / θ - 1)) * Real.exp (-2 * s ^ (1 / θ)))
        = (1 / θ ^ 2) * (s ^ (1 / θ) * s ^ (1 / θ - 1)) * Real.exp (-2 * s ^ (1 / θ)) := by
            field_simp [hθ₀.ne']
            ring
      _ = (1 / θ ^ 2) * (s * (s ^ (1 / θ - 1)) ^ 2) * (gumbelHougaardGen θ s) ^ 2 := by
            rw [h_rpow_sq, h_exp]
      _ = s * (-(1 / θ) * s ^ (1 / θ - 1) * gumbelHougaardGen θ s) ^ 2 := by ring
  have hH_nn : ∀ s ∈ Set.Ioi (0 : ℝ),
      0 ≤ s * (-(1 / θ) * s ^ (1 / θ - 1) * gumbelHougaardGen θ s) ^ 2 := fun s hs ↦
    mul_nonneg hs.le (sq_nonneg _)
  have hH_top : Tendsto H atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ ↦ 2 * s ^ (1 / θ)) atTop atTop :=
      Tendsto.const_mul_atTop two_pos (tendsto_rpow_atTop hinv_pos)
    have ht1 : Tendsto (fun s : ℝ ↦ (2 * s ^ (1 / θ)) * Real.exp (-(2 * s ^ (1 / θ)))) atTop
        (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h2
    have ht2 : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * s ^ (1 / θ)))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp h2
    have hcomb : Tendsto (fun s : ℝ ↦
        -(1 / (4 * θ)) * ((2 * s ^ (1 / θ)) * Real.exp (-(2 * s ^ (1 / θ)))) +
          -(1 / (4 * θ)) * Real.exp (-(2 * s ^ (1 / θ)))) atTop (𝓝 0) := by
      simpa using (ht1.const_mul (-(1 / (4 * θ)))).add (ht2.const_mul (-(1 / (4 * θ))))
    refine hcomb.congr fun s ↦ ?_
    dsimp [H]
    rw [show -2 * s ^ (1 / θ) = -(2 * s ^ (1 / θ)) by ring]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hH_cont hH_deriv hH_nn hH_top]
  simp only [H, Real.zero_rpow hinv_pos.ne', mul_zero, zero_add, mul_one, Real.exp_zero]
  ring

private lemma continuousOn_gumbelHougaardGen_deriv2 {θ : ℝ} (hθ : 1 ≤ θ) :
    ContinuousOn (fun s : ℝ ↦
      (s ^ (1 / θ - 2) / θ ^ 2) * (θ - 1 + s ^ (1 / θ)) * gumbelHougaardGen θ s) (Set.Ioi 0) := by
  have hr1 : ContinuousOn (fun s : ℝ ↦ s ^ (1 / θ - 2)) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hs ↦ Or.inl hs.ne'
  have hr2 : ContinuousOn (fun s : ℝ ↦ s ^ (1 / θ)) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hs ↦ Or.inl hs.ne'
  have hgen : ContinuousOn (gumbelHougaardGen θ) (Set.Ioi 0) :=
    (isStrictLaplaceGenerator_gumbelHougaardGen hθ).continuousOn.mono Ioi_subset_Ici_self
  exact ((hr1.div_const _).mul (continuousOn_const.add hr2)).mul hgen

/-- **Gumbel–Hougaard Kendall's tau (Sklar copula)**: for every planar probability measure `π`
with atom-free marginals and `sklarCopula π = Copula.gumbelHougaard θ hθ` (`θ ≥ 1`),
`kendallTau π = (θ - 1) / θ`. -/
theorem kendallTau_of_sklarCopula_gumbelHougaard {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {θ : ℝ} (hθ : 1 ≤ θ) (hcop : sklarCopula π = Copula.gumbelHougaard θ hθ) :
    kendallTau π = (θ - 1) / θ := by
  have hθ₀ : 0 < θ := zero_lt_one.trans_le hθ
  have hderiv2 : ∀ s > 0,
      HasDerivAt (fun t : ℝ ↦ -(1 / θ) * t ^ (1 / θ - 1) * gumbelHougaardGen θ t)
        ((s ^ (1 / θ - 2) / θ ^ 2) * (θ - 1 + s ^ (1 / θ)) * gumbelHougaardGen θ s) s := by
    intro s hs
    refine (hasDerivAt_deriv_gumbelHougaardGen hθ₀.ne' hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact (deriv_gumbelHougaardGen θ ht).symm
  rw [kendallTau_of_sklarCopula_ofStrictLaplace (isStrictLaplaceGenerator_gumbelHougaardGen hθ)
      (fun _ hs ↦ hasDerivAt_gumbelHougaardGen θ hs) hderiv2
      (continuousOn_gumbelHougaardGen_deriv2 hθ)
      (hcop.trans (Copula.gumbelHougaard_def θ hθ)),
    gumbelHougaardGen_deriv_sq_integral hθ]
  field_simp [hθ₀.ne']

/-- **Gumbel–Hougaard Kendall's tau (survival copula)**: for every planar probability measure `π`
with atom-free marginals and `(sklarCopula π).survival = Copula.gumbelHougaard θ hθ` (`θ ≥ 1`),
`kendallTau π = (θ - 1) / θ`. -/
theorem kendallTau_of_sklarCopula_survival_gumbelHougaard {π : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π] [NullSingletonClass π.fst] [NullSingletonClass π.snd]
    {θ : ℝ} (hθ : 1 ≤ θ) (hcop : (sklarCopula π).survival = Copula.gumbelHougaard θ hθ) :
    kendallTau π = (θ - 1) / θ := by
  have hθ₀ : 0 < θ := zero_lt_one.trans_le hθ
  have hderiv2 : ∀ s > 0,
      HasDerivAt (fun t : ℝ ↦ -(1 / θ) * t ^ (1 / θ - 1) * gumbelHougaardGen θ t)
        ((s ^ (1 / θ - 2) / θ ^ 2) * (θ - 1 + s ^ (1 / θ)) * gumbelHougaardGen θ s) s := by
    intro s hs
    refine (hasDerivAt_deriv_gumbelHougaardGen hθ₀.ne' hs).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact (deriv_gumbelHougaardGen θ ht).symm
  rw [kendallTau_of_sklarCopula_survival_ofStrictLaplace
      (isStrictLaplaceGenerator_gumbelHougaardGen hθ)
      (fun _ hs ↦ hasDerivAt_gumbelHougaardGen θ hs) hderiv2
      (continuousOn_gumbelHougaardGen_deriv2 hθ)
      (hcop.trans (Copula.gumbelHougaard_def θ hθ)),
    gumbelHougaardGen_deriv_sq_integral hθ]
  field_simp [hθ₀.ne']

end ProbabilityTheory
