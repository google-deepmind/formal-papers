module

public import PaperLib.Probability.Copula.Archimedean.Multivariate

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Multivariate Clayton Archimedean Generator Family

This module develops the multivariate Clayton Archimedean generator family across both the positive
completely monotone regime (`γ > 0`, recovering `claytonGen γ`) and the negative finite-order
`d`-monotone regime (`-1 / (d - 1) ≤ γ < 0`, `d ≥ 2`), where the generator takes the truncated
power form `claytonMultivariateGen γ t = (max (1 + γ * t) 0) ^ (-1 / γ)`.

We establish boundary normalization and identification with `claytonGen` on `[0, ∞)` for `γ > 0`,
closed-form generalized inverses, derivatives, derivatives at the inverse, and negative
log-derivative ratios; `d`-monotonicity and `d`-dimensional Archimedean generation across the sharp
McNeil–Nešlehová parameter threshold `-1 / (d - 1) ≤ γ` (`γ ≠ 0`); and super-additivity of
composite generators yielding multivariate concordance ordering for the positive Clayton family.

## Main declarations

* `ProbabilityTheory.claytonMultivariateGen`, `ProbabilityTheory.claytonMultivariateGen_def`,
  `ProbabilityTheory.claytonMultivariateGen_apply`,
  `ProbabilityTheory.claytonMultivariateGen_zero`,
  `ProbabilityTheory.claytonMultivariateGen_eq_claytonGen_of_pos`,
  `ProbabilityTheory.claytonMultivariateGen_eq_zero_of_ge`: truncated power Clayton generator,
  boundary normalization, agreement with `claytonGen` for `γ > 0`, and vanishing beyond `-1 / γ`
  for `γ < 0`.
* `ProbabilityTheory.archimedeanInv_claytonGen`, `ProbabilityTheory.hasDerivAt_claytonGen`,
  `ProbabilityTheory.deriv_claytonGen`, `ProbabilityTheory.deriv_claytonGen_archimedeanInv`,
  `ProbabilityTheory.neg_claytonGen_div_deriv`: explicit inverse and derivative calculus for
  `claytonGen γ` (`γ > 0`).
* `ProbabilityTheory.isSuperadditiveOnIci_archimedeanInv_claytonGen_comp_expLaplaceGen`,
  `ProbabilityTheory.isSuperadditiveOnIci_archimedeanInv_claytonGen_comp_claytonGen`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_expLaplaceGen_le_claytonGen`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_claytonGen_le_of_le`: super-additivity of
  composite generators and multivariate concordance ordering for `claytonGen`.
* `ProbabilityTheory.isDMonotoneOn_claytonMultivariateGen_of_neg`,
  `ProbabilityTheory.isArchimedeanGenerator_claytonMultivariateGen_of_neg`,
  `ProbabilityTheory.isDMonotoneOn_claytonMultivariateGen`,
  `ProbabilityTheory.isArchimedeanGenerator_claytonMultivariateGen`: finite-order `d`-monotonicity
  and `d`-dimensional Archimedean generation on `-(1 / (d - 1)) ≤ γ`, `γ ≠ 0`.
* `ProbabilityTheory.archimedeanInv_claytonMultivariateGen`,
  `ProbabilityTheory.hasDerivAt_claytonMultivariateGen_of_pos_arg`,
  `ProbabilityTheory.deriv_claytonMultivariateGen_archimedeanInv`,
  `ProbabilityTheory.neg_claytonMultivariateGen_div_deriv`,
  `ProbabilityTheory.deriv_claytonMultivariateGen_eq_zero_of_gt`,
  `ProbabilityTheory.MultivariateCopula.ofArchimedean_claytonMultivariateGen_eq_claytonGen`:
  full-range inverse and derivative identities and copula coincidence on `γ > 0`.

## References

* Idir Arab, Milto Hadjikyriakou, Paulo Eduardo Oliveira, *Stochastic Ordering of Dependent
  Systems under Transformation Models and Archimedean Copulas*, arXiv:2604.26026 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Multivariate Clayton Generator Definition and Basic Identities -/

/-- The **multivariate Clayton Archimedean generator**
`ψ_{Cl,γ}(t) = (max (1 + γ * t) 0) ^ (-1 / γ)`, valid across both the completely monotone regime
`γ > 0` and the finite-order `d`-monotone regime `-1 / (d - 1) ≤ γ < 0`. -/
def claytonMultivariateGen (γ t : ℝ) : ℝ :=
  (max (1 + γ * t) 0) ^ (-1 / γ)

/-- Definitional unfolding of `claytonMultivariateGen`. -/
theorem claytonMultivariateGen_def (γ : ℝ) :
    claytonMultivariateGen γ = fun t ↦ (max (1 + γ * t) 0) ^ (-1 / γ) := (rfl)

/-- Pointwise evaluation of `claytonMultivariateGen`. -/
@[simp, grind =]
theorem claytonMultivariateGen_apply (γ t : ℝ) :
    claytonMultivariateGen γ t = (max (1 + γ * t) 0) ^ (-1 / γ) := (rfl)

/-- Boundary normalization `claytonMultivariateGen γ 0 = 1`. -/
theorem claytonMultivariateGen_zero (γ : ℝ) :
    claytonMultivariateGen γ 0 = 1 := by
  simp [claytonMultivariateGen_apply]

/-- For `γ > 0` and `t ≥ 0`, `claytonMultivariateGen γ t` agrees with `claytonGen γ t`. -/
theorem claytonMultivariateGen_eq_claytonGen_of_pos {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    claytonMultivariateGen γ t = claytonGen γ t := by
  have hnn : 0 ≤ 1 + γ * t := by nlinarith
  rw [claytonMultivariateGen_apply, claytonGen_apply, max_eq_left hnn]

/-- For `γ < 0`, `claytonMultivariateGen γ t` vanishes for all `t ≥ -1 / γ`. -/
theorem claytonMultivariateGen_eq_zero_of_ge {γ t : ℝ} (hγ : γ < 0) (ht : -1 / γ ≤ t) :
    claytonMultivariateGen γ t = 0 := by
  have hmul : γ * t ≤ γ * (-1 / γ) := mul_le_mul_of_nonpos_left ht hγ.le
  have harg : 1 + γ * t ≤ 0 := by
    have hsimp : γ * (-1 / γ) = -1 := by field_simp [hγ.ne]
    linarith
  have hexp : -1 / γ ≠ 0 := div_ne_zero (by norm_num) hγ.ne
  rw [claytonMultivariateGen_apply, max_eq_right harg, Real.zero_rpow hexp]

/-! ### 2. Positive Clayton Calculus and Multivariate Concordance Ordering -/

/-- Closed-form generalized inverse `archimedeanInv (claytonGen γ) u = (u ^ (-γ) - 1) / γ` on
`(0, 1]` for `γ > 0`. -/
theorem archimedeanInv_claytonGen {γ u : ℝ} (hγ : 0 < γ) (hu : u ∈ Ioc (0 : ℝ) 1) :
    archimedeanInv (claytonGen γ) u = (u ^ (-γ) - 1) / γ := by
  rw [archimedeanInv_eq_strictLaplaceInv, strictLaplaceInv_claytonGen hγ hu]

/-- First derivative of `claytonGen γ` at `t > 0` for `γ > 0`. -/
theorem hasDerivAt_claytonGen {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    HasDerivAt (claytonGen γ) (-(1 + γ * t) ^ (-(γ + 1) / γ)) t := by
  have hpos : 0 < 1 + γ * t := by nlinarith
  have haff : HasDerivAt (fun s : ℝ ↦ 1 + γ * s) γ t := by
    simpa using ((hasDerivAt_id t).const_mul γ).const_add (1 : ℝ)
  have hpow := haff.rpow_const (p := -1 / γ) (Or.inl hpos.ne')
  have heq : claytonGen γ = fun s : ℝ ↦ (1 + γ * s) ^ (-1 / γ) := funext (claytonGen_apply γ)
  rw [heq]
  convert hpow using 1
  have hexp : -1 / γ - 1 = -(γ + 1) / γ := by field_simp [hγ.ne']; ring
  rw [hexp]
  field_simp [hγ.ne']

/-- Explicit `deriv` formula for `claytonGen γ` at `t > 0` for `γ > 0`. -/
theorem deriv_claytonGen {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    deriv (claytonGen γ) t = -(1 + γ * t) ^ (-(γ + 1) / γ) :=
  (hasDerivAt_claytonGen hγ ht).deriv

/-- Evaluation of `deriv (claytonGen γ)` at `archimedeanInv (claytonGen γ) u` for `u ∈ (0, 1)`
and `γ > 0`. -/
theorem deriv_claytonGen_archimedeanInv {γ u : ℝ} (hγ : 0 < γ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (claytonGen γ) (archimedeanInv (claytonGen γ) u) = -(u ^ (γ + 1)) := by
  have ht_pos : 0 < archimedeanInv (claytonGen γ) u :=
    archimedeanInv_pos (isArchimedeanGenerator_claytonGen le_rfl hγ) hu
  rw [deriv_claytonGen hγ ht_pos, archimedeanInv_claytonGen hγ ⟨hu.1, hu.2.le⟩,
    mul_div_cancel₀ _ hγ.ne', add_sub_cancel, ← Real.rpow_mul hu.1.le,
    show -γ * (-(γ + 1) / γ) = γ + 1 by field_simp [hγ.ne']]

/-- Negative inverse log-derivative `-claytonGen γ t / deriv (claytonGen γ) t = 1 + γ * t` at
`t > 0` for `γ > 0`. -/
theorem neg_claytonGen_div_deriv {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    -claytonGen γ t / deriv (claytonGen γ) t = 1 + γ * t := by
  have hpos : 0 < 1 + γ * t := by nlinarith
  rw [claytonGen_apply, deriv_claytonGen hγ ht, neg_div_neg_eq, ← Real.rpow_sub hpos,
    show -1 / γ - -(γ + 1) / γ = 1 by field_simp [hγ.ne']; ring, Real.rpow_one]

/-- Super-additivity of `archimedeanInv (claytonGen γ) ∘ expLaplaceGen` on `[0, ∞)` for `γ > 0`. -/
theorem isSuperadditiveOnIci_archimedeanInv_claytonGen_comp_expLaplaceGen {γ : ℝ} (hγ : 0 < γ) :
    IsSuperadditiveOnIci (archimedeanInv (claytonGen γ) ∘ expLaplaceGen) := by
  let g : ℝ → ℝ := fun s ↦ (Real.exp (γ * s) - 1) / γ
  have hg_eq : ∀ s : ℝ, 0 ≤ s →
      (archimedeanInv (claytonGen γ) ∘ expLaplaceGen) s = g s := fun s hs ↦ by
    rw [Function.comp_apply,
      archimedeanInv_claytonGen hγ (isStrictLaplaceGenerator_expLaplaceGen.apply_mem_Ioc hs),
      expLaplaceGen_apply, ← Real.exp_mul]
    dsimp only [g]
    rw [show -s * -γ = γ * s by ring]
  have hg_conv : ConvexOn ℝ (Ici 0) g := by
    have hexp : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ Real.exp (γ * s)) :=
      (convexOn_exp.comp_linearMap (γ • LinearMap.id)).subset (subset_univ _) (convex_Ici 0)
    have hsub : ConvexOn ℝ (Ici 0) (fun s : ℝ ↦ Real.exp (γ * s) - 1) :=
      hexp.add (convexOn_const (-1) (convex_Ici 0))
    simpa [g, div_eq_inv_mul] using hsub.smul (inv_nonneg.mpr hγ.le)
  have hsup_g := isSuperadditiveOnIci_of_convexOn hg_conv (by simp [g])
  rw [isSuperadditiveOnIci_iff]
  intro x y hx hy
  rw [hg_eq x hx, hg_eq y hy, hg_eq (x + y) (add_nonneg hx hy)]
  exact isSuperadditiveOnIci_iff.mp hsup_g hx hy

/-- Super-additivity of `archimedeanInv (claytonGen γ₂) ∘ claytonGen γ₁` on `[0, ∞)` whenever
`0 < γ₁ ≤ γ₂`. -/
theorem isSuperadditiveOnIci_archimedeanInv_claytonGen_comp_claytonGen {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (claytonGen γ₂) ∘ claytonGen γ₁) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ₁₂
  let p : ℝ := γ₂ / γ₁
  have hp : 1 ≤ p := (one_le_div hγ₁).mpr hγ₁₂
  let g : ℝ → ℝ := fun s ↦ ((1 + γ₁ * s) ^ p - 1) / γ₂
  have hg_eq : ∀ s : ℝ, 0 ≤ s →
      (archimedeanInv (claytonGen γ₂) ∘ claytonGen γ₁) s = g s := fun s hs ↦ by
    have hmem := (isStrictLaplaceGenerator_claytonGen hγ₁).apply_mem_Ioc hs
    rw [Function.comp_apply, archimedeanInv_claytonGen hγ₂ hmem, claytonGen_apply,
      ← Real.rpow_mul (by nlinarith : 0 ≤ 1 + γ₁ * s),
      show (-1 / γ₁) * (-γ₂) = p by dsimp only [p]; field_simp [hγ₁.ne']]
  have hg_conv : ConvexOn ℝ (Ici 0) g := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    have hcomb : 1 + γ₁ * (a * x + b * y) = a * (1 + γ₁ * x) + b * (1 + γ₁ * y) := by
      rw [show a = 1 - b by linarith]; ring
    have hrpow := (convexOn_rpow hp).2 (show 0 ≤ 1 + γ₁ * x by nlinarith [mem_Ici.mp hx])
      (show 0 ≤ 1 + γ₁ * y by nlinarith [mem_Ici.mp hy]) ha hb hab
    simp only [smul_eq_mul] at hrpow
    rw [hcomb]
    have hdiv := div_le_div_of_nonneg_right
      (a := (a * (1 + γ₁ * x) + b * (1 + γ₁ * y)) ^ p - 1)
      (b := a * ((1 + γ₁ * x) ^ p - 1) + b * ((1 + γ₁ * y) ^ p - 1))
      (by linarith) hγ₂.le
    exact hdiv.trans_eq (by ring)
  have hsup_g := isSuperadditiveOnIci_of_convexOn hg_conv (by simp [g, Real.one_rpow])
  rw [isSuperadditiveOnIci_iff]
  intro x y hx hy
  rw [hg_eq x hx, hg_eq y hy, hg_eq (x + y) (add_nonneg hx hy)]
  exact isSuperadditiveOnIci_iff.mp hsup_g hx hy

/-- For every `n ≥ 2` and `γ > 0`, the `n`-dimensional independence copula lies below the
`n`-dimensional Clayton copula in the concordance order. -/
theorem MultivariateCopula.ofArchimedean_expLaplaceGen_le_claytonGen {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : 0 < γ) :
    MultivariateCopula.ofArchimedean n expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hn) ≤
      MultivariateCopula.ofArchimedean n (claytonGen γ)
        (isArchimedeanGenerator_claytonGen hn hγ) :=
  MultivariateCopula.ofArchimedean_le_of_superadditive
    (isArchimedeanGenerator_expLaplaceGen hn) (isArchimedeanGenerator_claytonGen hn hγ)
    (isSuperadditiveOnIci_archimedeanInv_claytonGen_comp_expLaplaceGen hγ)

/-- Parameter monotonicity in the concordance order for positive `n`-dimensional Clayton copulas:
`0 < γ₁ ≤ γ₂` implies `ofArchimedean n (claytonGen γ₁) _ ≤ ofArchimedean n (claytonGen γ₂) _`. -/
theorem MultivariateCopula.ofArchimedean_claytonGen_le_of_le {n : ℕ} (hn : 2 ≤ n)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) :
    MultivariateCopula.ofArchimedean n (claytonGen γ₁)
        (isArchimedeanGenerator_claytonGen hn hγ₁) ≤
      MultivariateCopula.ofArchimedean n (claytonGen γ₂)
        (isArchimedeanGenerator_claytonGen hn (hγ₁.trans_le hγ₁₂)) :=
  MultivariateCopula.ofArchimedean_le_of_superadditive
    (isArchimedeanGenerator_claytonGen hn hγ₁)
    (isArchimedeanGenerator_claytonGen hn (hγ₁.trans_le hγ₁₂))
    (isSuperadditiveOnIci_archimedeanInv_claytonGen_comp_claytonGen hγ₁ hγ₁₂)

/-! ### 3. Negative and Full-Range `d`-Monotone Clayton Generators -/

private lemma hasDerivAt_max_linear_rpow {m p : ℝ} (hm : 0 < m) (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max (1 - s / m) 0) ^ p)
      (-(p / m) * (max (1 - t / m) 0) ^ (p - 1)) t := by
  have hp0 : p ≠ 0 := by linarith
  have hpm1_pos : 0 < p - 1 := by linarith
  rcases lt_trichotomy t m with hlt | hEq | hgt
  · have hpos : 0 < 1 - t / m := sub_pos.mpr ((div_lt_one hm).mpr hlt)
    have haff : HasDerivAt (fun s : ℝ ↦ 1 - s / m) (-(1 / m)) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const m).const_sub (1 : ℝ)
    have hpow := haff.rpow_const (p := p) (Or.inl hpos.ne')
    have hev : (fun s : ℝ ↦ (max (1 - s / m) 0) ^ p) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (1 - s / m) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        dsimp only
        have hs' : 0 ≤ 1 - s / m := sub_nonneg.mpr ((div_le_one hm).mpr (mem_Iio.mp hs).le)
        rw [max_eq_left hs']
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_left hpos.le]; ring
  · subst hEq
    have hval : (max (1 - t / t) (0 : ℝ)) ^ p = 0 := by
      rw [div_self hm.ne', sub_self, max_self, Real.zero_rpow hp0]
    have hderiv0 : -(p / t) * (max (1 - t / t) (0 : ℝ)) ^ (p - 1) = 0 := by
      rw [div_self hm.ne', sub_self, max_self, Real.zero_rpow hpm1_pos.ne', mul_zero]
    rw [hderiv0, hasDerivAt_iff_tendsto_slope_zero]
    have hlim0 : Tendsto (fun s : ℝ ↦ |s| ^ (p - 1) / t ^ p) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ |s| ^ (p - 1) / t ^ p) :=
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hpm1_pos.le).div_const _)
      have h0 : |(0 : ℝ)| ^ (p - 1) / t ^ p = 0 := by
        rw [abs_zero, Real.zero_rpow hpm1_pos.ne', zero_div]
      have htend : Tendsto (fun s : ℝ ↦ |s| ^ (p - 1) / t ^ p) (𝓝 0) (𝓝 0) := by
        have h := (hc.continuousAt (x := (0 : ℝ))).tendsto
        rwa [h0] at h
      exact htend.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim0
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ ?_
    have hs_ne : s ≠ 0 := mem_compl_singleton_iff.mp hs
    have h1 : 1 - (t + s) / t = -(s / t) := by field_simp [hm.ne']; ring
    rw [hval, sub_zero, smul_eq_mul, h1, Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases hsign : 0 ≤ s
    · have hle : -(s / t) ≤ 0 := neg_nonpos.mpr (div_nonneg hsign hm.le)
      rw [max_eq_right hle, Real.zero_rpow hp0, abs_zero, mul_zero]
      exact div_nonneg (Real.rpow_nonneg (abs_nonneg s) _) (Real.rpow_pos_of_pos hm p).le
    · push Not at hsign
      have hpos : 0 < -(s / t) := neg_pos.mpr (div_neg_of_neg_of_pos hsign hm)
      have habs : -(s / t) = |s| / t := by rw [abs_of_neg hsign, neg_div]
      rw [max_eq_left hpos.le, habs, Real.div_rpow (abs_nonneg s) hm.le,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg s) _)
          (Real.rpow_pos_of_pos hm p).le)]
      have hpow_split : |s| ^ p = |s| * |s| ^ (p - 1) := by
        rw [← Real.rpow_one_add' (abs_nonneg s) (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]
        ring_nf
      rw [hpow_split, show |s|⁻¹ * (|s| * |s| ^ (p - 1) / t ^ p) =
          (|s|⁻¹ * |s|) * (|s| ^ (p - 1) / t ^ p) by ring,
        inv_mul_cancel₀ (abs_pos.mpr hs_ne).ne', one_mul]
  · have hneg : 1 - t / m < 0 := sub_neg.mpr ((one_lt_div hm).mpr hgt)
    have hev : (fun s : ℝ ↦ (max (1 - s / m) 0) ^ p) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by
        dsimp only
        have hs' : 1 - s / m ≤ 0 := sub_nonpos.mpr ((one_le_div hm).mpr (mem_Ioi.mp hs).le)
        rw [max_eq_right hs', Real.zero_rpow hp0]
    refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_right hneg.le, Real.zero_rpow hpm1_pos.ne', mul_zero]

private lemma iteratedDeriv_max_linear_rpow {m : ℝ} (hm : 0 < m) (k : ℕ) :
    ∀ p : ℝ, (k : ℝ) < p → ∀ t : ℝ,
      iteratedDeriv k (fun s : ℝ ↦ (max (1 - s / m) 0) ^ p) t =
        (-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, (p - (j : ℝ)) / m) *
          (max (1 - t / m) 0) ^ (p - (k : ℝ)) := by
  induction k with
  | zero => intro p _ t; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro p hp t
    have hp1 : 1 < p := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hderiv_eq : deriv (fun s : ℝ ↦ (max (1 - s / m) 0) ^ p) =
        fun s : ℝ ↦ (-(p / m)) * (max (1 - s / m) 0) ^ (p - 1) :=
      funext fun s ↦ (hasDerivAt_max_linear_rpow hm hp1 s).deriv
    rw [iteratedDeriv_succ', hderiv_eq,
      show (fun s : ℝ ↦ (-(p / m)) * (max (1 - s / m) 0) ^ (p - 1)) =
        (-(p / m)) • (fun s : ℝ ↦ (max (1 - s / m) 0) ^ (p - 1)) from rfl,
      iteratedDeriv_const_smul_field, smul_eq_mul,
      ih (p - 1) (by push_cast at hp; linarith) t]
    have hprod : (p / m) * ∏ j ∈ Finset.range k, (p - 1 - (j : ℝ)) / m =
        ∏ j ∈ Finset.range (k + 1), (p - (j : ℝ)) / m := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring
    rw [show p - 1 - (k : ℝ) = p - ((k + 1 : ℕ) : ℝ) by push_cast; ring, pow_succ]
    calc -(p / m) * ((-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, (p - 1 - (j : ℝ)) / m) *
            (max (1 - t / m) 0) ^ (p - ((k + 1 : ℕ) : ℝ)))
        = (-1 : ℝ) ^ k * (-1) * ((p / m) * ∏ j ∈ Finset.range k, (p - 1 - (j : ℝ)) / m) *
            (max (1 - t / m) 0) ^ (p - ((k + 1 : ℕ) : ℝ)) := by ring
      _ = (-1 : ℝ) ^ k * (-1) * (∏ j ∈ Finset.range (k + 1), (p - (j : ℝ)) / m) *
            (max (1 - t / m) 0) ^ (p - ((k + 1 : ℕ) : ℝ)) := by rw [hprod]

private lemma claytonMultivariateGen_eq_max_linear {γ : ℝ} :
    claytonMultivariateGen γ = fun s : ℝ ↦ (max (1 - s / (-1 / γ)) 0) ^ (-1 / γ) := by
  ext s
  rw [claytonMultivariateGen_apply]
  have heq : 1 + γ * s = 1 - s / (-1 / γ) := by
    by_cases hγ : γ = 0
    · simp [hγ]
    · field_simp [hγ]; ring
  rw [heq]

private lemma neg_inv_ge_of_ge_neg_inv {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ_neg : γ < 0)
    (hγ_ge : -(1 / ((d : ℝ) - 1)) ≤ γ) : ((d : ℝ) - 1) ≤ -1 / γ := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hnegγ_pos : 0 < -γ := neg_pos.mpr hγ_neg
  have hle : -γ ≤ 1 / ((d : ℝ) - 1) := by linarith
  have h1 : (d : ℝ) - 1 ≤ 1 / (-γ) := by
    rw [le_div_iff₀ hnegγ_pos]
    have := (le_div_iff₀ hd1_pos).mp hle
    linarith
  rwa [show 1 / (-γ) = -1 / γ by ring] at h1

/-- **McNeil–Nešlehová sharp `d`-monotonicity of negative Clayton generators**: for `d ≥ 2` and
`-1 / (d - 1) ≤ γ < 0`, `claytonMultivariateGen γ` is `d`-monotone on `(0, ∞)`. -/
theorem isDMonotoneOn_claytonMultivariateGen_of_neg {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hγ_neg : γ < 0) (hγ_ge : -(1 / ((d : ℝ) - 1)) ≤ γ) :
    IsDMonotoneOn d (Ioi 0) (claytonMultivariateGen γ) := by
  set m : ℝ := -1 / γ
  have hd1_ge : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hm_ge : (d : ℝ) - 1 ≤ m := neg_inv_ge_of_ge_neg_inv hd hγ_neg hγ_ge
  have hm_pos : 0 < m := by linarith
  have hgen_eq : claytonMultivariateGen γ = fun s : ℝ ↦ (max (1 - s / m) 0) ^ m :=
    claytonMultivariateGen_eq_max_linear
  have hcoeff_nonneg : ∀ k : ℕ, k ≤ d - 2 → 0 ≤ ∏ j ∈ Finset.range k, (m - (j : ℝ)) / m :=
    fun k hk ↦ Finset.prod_nonneg fun j hj ↦ by
      have hj_lt : j < d - 2 := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      have hj_cast : (j : ℝ) < (d : ℝ) - 1 := by
        have : (j : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast hj_lt.le
        have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
          rw [Nat.cast_sub hd]; norm_num
        linarith
      exact div_nonneg (by linarith) hm_pos.le
  have hlt_m : ∀ k : ℕ, k ≤ d - 2 → (k : ℝ) < m := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast hk
    have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd]; norm_num
    linarith
  have hneg_sq : ∀ k : ℕ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := fun k ↦ by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have htop_eq : (fun x : ℝ ↦ (-1 : ℝ) ^ (d - 2) *
        iteratedDeriv (d - 2) (claytonMultivariateGen γ) x) =
      fun x : ℝ ↦ (∏ j ∈ Finset.range (d - 2), (m - (j : ℝ)) / m) *
        (max (1 - x / m) 0) ^ (m - ((d - 2 : ℕ) : ℝ)) := by
    ext x
    rw [hgen_eq, iteratedDeriv_max_linear_rpow hm_pos (d - 2) m (hlt_m (d - 2) le_rfl) x,
      ← mul_assoc, ← mul_assoc, hneg_sq (d - 2), one_mul]
  have hc : 0 ≤ ∏ j ∈ Finset.range (d - 2), (m - (j : ℝ)) / m := hcoeff_nonneg (d - 2) le_rfl
  have hpow_ge : 1 ≤ m - ((d - 2 : ℕ) : ℝ) := by
    have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd]; norm_num
    linarith
  rw [isDMonotoneOn_iff]
  refine ⟨hd, fun i hi ↦ ?_, fun i hi x _ ↦ ?_, ?_, ?_⟩
  · rw [hgen_eq]
    have hiter : iteratedDeriv i (fun s : ℝ ↦ (max (1 - s / m) 0) ^ m) =
        fun s : ℝ ↦ ((-1 : ℝ) ^ i * ∏ j ∈ Finset.range i, (m - (j : ℝ)) / m) *
          (max (1 - s / m) 0) ^ (m - (i : ℝ)) :=
      funext fun s ↦ iteratedDeriv_max_linear_rpow hm_pos i m (hlt_m i hi.le) s
    rw [hiter]
    have hp1 : 1 < m - (i : ℝ) := by
      have hi1 : i + 1 ≤ d - 2 := hi
      have hcast : ((i + 1 : ℕ) : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast hi1
      have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd]; norm_num
      push_cast at hcast; linarith
    exact fun x _ ↦
      ((hasDerivAt_max_linear_rpow hm_pos hp1 x).const_mul _).differentiableAt
        |>.differentiableWithinAt
  · rw [hgen_eq, iteratedDeriv_max_linear_rpow hm_pos i m (hlt_m i hi) x,
      ← mul_assoc, ← mul_assoc, hneg_sq i, one_mul]
    exact mul_nonneg (hcoeff_nonneg i hi) (Real.rpow_nonneg (le_max_right _ _) _)
  · rw [htop_eq]
    intro x _ y _ hxy
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hmax_le : max (1 - y / m) 0 ≤ max (1 - x / m) 0 :=
      max_le_max_right 0 (sub_le_sub_left (div_le_div_of_nonneg_right hxy hm_pos.le) 1)
    exact Real.rpow_le_rpow (le_max_right _ _) hmax_le (by linarith)
  · rw [htop_eq]
    have hlin_conv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ max (1 - x / m) 0) := by
      refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have haff : 1 - (a * x + b * y) / m = a * (1 - x / m) + b * (1 - y / m) := by
        rw [show a = 1 - b by linarith]; ring
      rw [haff]
      refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    have hpow_conv : ConvexOn ℝ (Ioi (0 : ℝ))
        (fun x : ℝ ↦ (max (1 - x / m) 0) ^ (m - ((d - 2 : ℕ) : ℝ))) := by
      refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hlin := hlin_conv.2 hx hy ha hb hab
      simp only [smul_eq_mul] at hlin ⊢
      have hr1 := Real.rpow_le_rpow (le_max_right _ _) hlin
        (by linarith : 0 ≤ m - ((d - 2 : ℕ) : ℝ))
      have hr2 := (convexOn_rpow hpow_ge).2 (le_max_right (1 - x / m) (0 : ℝ))
        (le_max_right (1 - y / m) (0 : ℝ)) ha hb hab
      simp only [smul_eq_mul] at hr2
      exact hr1.trans hr2
    simpa [smul_eq_mul] using hpow_conv.smul hc

/-- For `d ≥ 2` and `-1 / (d - 1) ≤ γ < 0`, `claytonMultivariateGen γ` is a `d`-dimensional
Archimedean generator. -/
theorem isArchimedeanGenerator_claytonMultivariateGen_of_neg {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hγ_neg : γ < 0) (hγ_ge : -(1 / ((d : ℝ) - 1)) ≤ γ) :
    IsArchimedeanGenerator d (claytonMultivariateGen γ) := by
  have hexp_pos : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ_neg
  rw [isArchimedeanGenerator_iff]
  refine ⟨?_, claytonMultivariateGen_zero γ, ?_,
    isDMonotoneOn_claytonMultivariateGen_of_neg hd hγ_neg hγ_ge⟩
  · rw [claytonMultivariateGen_def]
    have hcont : Continuous (fun t : ℝ ↦ max (1 + γ * t) 0) :=
      (continuous_const.add (continuous_const.mul continuous_id)).max continuous_const
    exact (hcont.rpow_const fun _ ↦ Or.inr hexp_pos.le).continuousOn
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨-1 / γ, fun t ht ↦
      (claytonMultivariateGen_eq_zero_of_ge hγ_neg ht).symm⟩)

private lemma isDMonotoneOn_Ioi_congr {d : ℕ} {f g : ℝ → ℝ} (hfg : EqOn f g (Ioi 0))
    (hf : IsDMonotoneOn d (Ioi 0) f) : IsDMonotoneOn d (Ioi 0) g := by
  have hiter : ∀ i : ℕ, EqOn (iteratedDeriv i f) (iteratedDeriv i g) (Ioi 0) := fun i x hx ↦
    Filter.EventuallyEq.iteratedDeriv_eq i
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ hfg hy)
  rw [isDMonotoneOn_iff]
  refine ⟨hf.two_le, fun i hi ↦ (hf.differentiableOn_iteratedDeriv hi).congr (fun x hx ↦
      (hiter i hx).symm),
    fun i hi x hx ↦ by rw [← hiter i hx]; exact hf.neg_one_pow_mul_iteratedDeriv_nonneg hi hx,
    fun x hx y hy hxy ↦ by
      dsimp only
      rw [← hiter (d - 2) hx, ← hiter (d - 2) hy]
      exact hf.antitoneOn_top hx hy hxy,
    ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ by
      have hxy_mem : a • x + b • y ∈ Ioi (0 : ℝ) := convex_Ioi 0 hx hy ha hb hab
      dsimp only
      rw [← hiter (d - 2) hxy_mem, ← hiter (d - 2) hx, ← hiter (d - 2) hy]
      exact hf.convexOn_top.2 hx hy ha hb hab⟩⟩

/-- **Full-range `d`-monotonicity of the multivariate Clayton generator**: for every `d ≥ 2` and
every nonzero `γ ≥ -1 / (d - 1)`, `claytonMultivariateGen γ` is `d`-monotone on `(0, ∞)`. -/
theorem isDMonotoneOn_claytonMultivariateGen {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ_ne : γ ≠ 0)
    (hγ_ge : -(1 / ((d : ℝ) - 1)) ≤ γ) :
    IsDMonotoneOn d (Ioi 0) (claytonMultivariateGen γ) := by
  rcases hγ_ne.lt_or_gt with hγ_neg | hγ_pos
  · exact isDMonotoneOn_claytonMultivariateGen_of_neg hd hγ_neg hγ_ge
  · exact isDMonotoneOn_Ioi_congr
      (fun t ht ↦ (claytonMultivariateGen_eq_claytonGen_of_pos hγ_pos (mem_Ioi.mp ht).le).symm)
      (isArchimedeanGenerator_claytonGen hd hγ_pos).isDMonotoneOn

/-- **Full-range `d`-dimensional Archimedean generation** for the multivariate Clayton family: for
every `d ≥ 2` and every nonzero `γ ≥ -1 / (d - 1)`, `claytonMultivariateGen γ` is a
`d`-dimensional Archimedean generator. -/
theorem isArchimedeanGenerator_claytonMultivariateGen {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hγ_ne : γ ≠ 0) (hγ_ge : -(1 / ((d : ℝ) - 1)) ≤ γ) :
    IsArchimedeanGenerator d (claytonMultivariateGen γ) := by
  rcases hγ_ne.lt_or_gt with hγ_neg | hγ_pos
  · exact isArchimedeanGenerator_claytonMultivariateGen_of_neg hd hγ_neg hγ_ge
  · have hpos := isArchimedeanGenerator_claytonGen hd hγ_pos
    have heq : EqOn (claytonMultivariateGen γ) (claytonGen γ) (Ici 0) :=
      fun t ht ↦ claytonMultivariateGen_eq_claytonGen_of_pos hγ_pos ht
    rw [isArchimedeanGenerator_iff]
    refine ⟨hpos.continuousOn.congr heq, claytonMultivariateGen_zero γ,
      hpos.tendsto_atTop.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (heq ht).symm⟩),
      isDMonotoneOn_claytonMultivariateGen hd hγ_ne hγ_ge⟩

/-! ### 4. Full-Range Inverse, Derivative Calculus, and Positive Coincidence -/

/-- Closed-form generalized inverse
`archimedeanInv (claytonMultivariateGen γ) u = (u ^ (-γ) - 1) / γ` on `(0, 1]` for every nonzero
`γ ≥ -1`. -/
theorem archimedeanInv_claytonMultivariateGen {γ u : ℝ} (hγ_ne : γ ≠ 0) (hγ_ge : -1 ≤ γ)
    (hu : u ∈ Ioc (0 : ℝ) 1) :
    archimedeanInv (claytonMultivariateGen γ) u = (u ^ (-γ) - 1) / γ := by
  have hgen : IsArchimedeanGenerator 2 (claytonMultivariateGen γ) :=
    isArchimedeanGenerator_claytonMultivariateGen le_rfl hγ_ne (by norm_num; linarith)
  set t : ℝ := (u ^ (-γ) - 1) / γ
  have ht_nn : 0 ≤ t := by
    dsimp only [t]
    rcases hγ_ne.lt_or_gt with hγ_neg | hγ_pos
    · have hle : u ^ (-γ) ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (neg_nonneg.mpr hγ_neg.le)
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) hγ_neg.le
    · have hge : 1 ≤ u ^ (-γ) := by
        simpa using Real.rpow_le_rpow_of_nonpos hu.1 hu.2 (neg_nonpos.mpr hγ_pos.le)
      exact div_nonneg (sub_nonneg.mpr hge) hγ_pos.le
  have heval : claytonMultivariateGen γ t = u := by
    rw [claytonMultivariateGen_apply]
    have harg : 1 + γ * t = u ^ (-γ) := by dsimp only [t]; field_simp [hγ_ne]; ring
    rw [harg, max_eq_left (Real.rpow_pos_of_pos hu.1 _).le, ← Real.rpow_mul hu.1.le,
      show -γ * (-1 / γ) = 1 by field_simp [hγ_ne], Real.rpow_one]
  conv_lhs => rw [← heval]
  exact archimedeanInv_apply_self hgen ht_nn (heval.symm ▸ hu.1)

/-- First derivative of `claytonMultivariateGen γ` at any point `t` with `1 + γ * t > 0`
(`γ ≠ 0`). -/
theorem hasDerivAt_claytonMultivariateGen_of_pos_arg {γ t : ℝ} (hγ_ne : γ ≠ 0)
    (harg : 0 < 1 + γ * t) :
    HasDerivAt (claytonMultivariateGen γ) (-(1 + γ * t) ^ (-(γ + 1) / γ)) t := by
  have haff : HasDerivAt (fun s : ℝ ↦ 1 + γ * s) γ t := by
    simpa using ((hasDerivAt_id t).const_mul γ).const_add (1 : ℝ)
  have hpow := haff.rpow_const (p := -1 / γ) (Or.inl harg.ne')
  have hev : claytonMultivariateGen γ =ᶠ[𝓝 t] fun s : ℝ ↦ (1 + γ * s) ^ (-1 / γ) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ 1 + γ * s) t := by fun_prop
    exact (hcont.eventually (Ioi_mem_nhds harg)).mono fun s hs ↦ by
      rw [claytonMultivariateGen_apply, max_eq_left (mem_Ioi.mp hs).le]
  refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
  have hexp : -1 / γ - 1 = -(γ + 1) / γ := by field_simp [hγ_ne]; ring
  rw [hexp]; field_simp [hγ_ne]

/-- Evaluation of `deriv (claytonMultivariateGen γ)` at
`archimedeanInv (claytonMultivariateGen γ) u` for `u ∈ (0, 1)` and nonzero `γ ≥ -1`. -/
theorem deriv_claytonMultivariateGen_archimedeanInv {γ u : ℝ} (hγ_ne : γ ≠ 0) (hγ_ge : -1 ≤ γ)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (claytonMultivariateGen γ) (archimedeanInv (claytonMultivariateGen γ) u) =
      -(u ^ (γ + 1)) := by
  rw [archimedeanInv_claytonMultivariateGen hγ_ne hγ_ge ⟨hu.1, hu.2.le⟩]
  have harg : 1 + γ * ((u ^ (-γ) - 1) / γ) = u ^ (-γ) := by field_simp [hγ_ne]; ring
  have harg_pos : 0 < 1 + γ * ((u ^ (-γ) - 1) / γ) := by
    rw [harg]; exact Real.rpow_pos_of_pos hu.1 _
  rw [(hasDerivAt_claytonMultivariateGen_of_pos_arg hγ_ne harg_pos).deriv, harg,
    ← Real.rpow_mul hu.1.le, show -γ * (-(γ + 1) / γ) = γ + 1 by field_simp [hγ_ne]]

/-- Negative inverse log-derivative
`-claytonMultivariateGen γ t / deriv (claytonMultivariateGen γ) t = 1 + γ * t` whenever
`1 + γ * t > 0` (`γ ≠ 0`). -/
theorem neg_claytonMultivariateGen_div_deriv {γ t : ℝ} (hγ_ne : γ ≠ 0) (harg : 0 < 1 + γ * t) :
    -claytonMultivariateGen γ t / deriv (claytonMultivariateGen γ) t = 1 + γ * t := by
  rw [claytonMultivariateGen_apply, max_eq_left harg.le,
    (hasDerivAt_claytonMultivariateGen_of_pos_arg hγ_ne harg).deriv, neg_div_neg_eq,
    ← Real.rpow_sub harg, show -1 / γ - -(γ + 1) / γ = 1 by field_simp [hγ_ne]; ring,
    Real.rpow_one]

/-- Zero derivative beyond the support threshold: for `γ < 0` and `t > -1 / γ`,
`deriv (claytonMultivariateGen γ) t = 0`. -/
theorem deriv_claytonMultivariateGen_eq_zero_of_gt {γ t : ℝ} (hγ_neg : γ < 0) (ht : -1 / γ < t) :
    deriv (claytonMultivariateGen γ) t = 0 := by
  have hev : claytonMultivariateGen γ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      claytonMultivariateGen_eq_zero_of_ge hγ_neg (mem_Ioi.mp hs).le
  rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]

/-- For every `n ≥ 2` and `γ > 0`, the `n`-dimensional Archimedean copula generated by
`claytonMultivariateGen γ` coincides with that generated by `claytonGen γ`. -/
theorem MultivariateCopula.ofArchimedean_claytonMultivariateGen_eq_claytonGen {n : ℕ}
    (hn : 2 ≤ n) {γ : ℝ} (hγ : 0 < γ) (hge : -(1 / ((n : ℝ) - 1)) ≤ γ) :
    MultivariateCopula.ofArchimedean n (claytonMultivariateGen γ)
        (isArchimedeanGenerator_claytonMultivariateGen hn hγ.ne' hge) =
      MultivariateCopula.ofArchimedean n (claytonGen γ)
        (isArchimedeanGenerator_claytonGen hn hγ) := by
  have hge1 : -1 ≤ γ := by linarith
  ext u
  by_cases h0 : ∃ i : Fin n, (u i : ℝ) = 0
  · rcases h0 with ⟨i, hi⟩
    have hui : u i = 0 := Subtype.ext (hi.trans Set.Icc.coe_zero.symm)
    simp [MultivariateCopula.ofArchimedean_apply,
      archimedeanCopulaFun_eq_zero_of_apply_eq_zero n _ hui]
  · push Not at h0
    have hu_pos : ∀ i : Fin n, 0 < (u i : ℝ) := fun i ↦
      lt_of_le_of_ne' (unitInterval.nonneg (u i)) (h0 i)
    rw [MultivariateCopula.ofArchimedean_apply_of_pos _ hu_pos,
      MultivariateCopula.ofArchimedean_apply_of_pos _ hu_pos]
    have hinv_eq : ∀ i : Fin n,
        archimedeanInv (claytonMultivariateGen γ) (u i : ℝ) =
          archimedeanInv (claytonGen γ) (u i : ℝ) := fun i ↦ by
      rw [archimedeanInv_claytonMultivariateGen hγ.ne' hge1 ⟨hu_pos i, (u i).property.2⟩,
        archimedeanInv_claytonGen hγ ⟨hu_pos i, (u i).property.2⟩]
    simp_rw [hinv_eq]
    exact claytonMultivariateGen_eq_claytonGen_of_pos hγ
      (Finset.sum_nonneg fun i _ ↦
        archimedeanInv_nonneg (isArchimedeanGenerator_claytonGen hn hγ) (hu_pos i))

end ProbabilityTheory
