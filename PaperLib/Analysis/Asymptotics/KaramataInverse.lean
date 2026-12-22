module

public import PaperLib.Analysis.Asymptotics.Karamata
public import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Zero-Side Karamata Theory, Asymptotic Inverses, and Monotone Density

This module extends `PaperLib.Analysis.Asymptotics.RegularVariation` and
`PaperLib.Analysis.Asymptotics.Karamata` with:

1. Zero-side Uniform Convergence Theorem, two-variable Potter bounds (`HasPotterBoundAtZero`),
   polynomial dominance, and direct/tail Karamata integration theorems at $0^+$.
2. Karamata's log-integral theorems (Bingham--Goldie--Teugels Proposition 1.5.9a/b) at $+\infty$
   and $0^+$.
3. Asymptotic inverses at $+\infty$ and $0^+$ (`IsAsymptoticInverseAtTop`,
   `IsAsymptoticInverseAtZero`), uniqueness and regular variation of asymptotic inverses
   (Bingham--Goldie--Teugels Theorem 1.5.12), and existence via `generalizedInverse`.
4. The Landau--Karamata Monotone Density Theorem (Bingham--Goldie--Teugels Theorem 1.7.2) at
   $+\infty$ and $0^+$ (direct and tail forms).

## Main declarations

- `Asymptotics.isRegularlyVaryingAtZero_iff_isSlowlyVaryingAtZero_rpow_neg_mul`,
  `Asymptotics.IsRegularlyVaryingAtZero.of_isEquivalent`,
  `Asymptotics.IsSlowlyVaryingAtZero.of_isEquivalent`,
  `Asymptotics.IsRegularlyVaryingAtZero.tendstoUniformlyOn_div`,
  `Asymptotics.IsSlowlyVaryingAtZero.tendstoUniformlyOn_div`,
  `Asymptotics.HasPotterBoundAtZero`,
  `Asymptotics.IsSlowlyVaryingAtZero.exists_potter_bound`,
  `Asymptotics.IsSlowlyVaryingAtZero.hasPotterBoundAtZero`,
  `Asymptotics.IsRegularlyVaryingAtZero.hasPotterBoundAtZero`,
  `Asymptotics.IsSlowlyVaryingAtZero.tendsto_rpow_mul_nhds_zero`,
  `Asymptotics.IsSlowlyVaryingAtZero.tendsto_rpow_neg_mul_atTop`,
  `Asymptotics.IsSlowlyVaryingAtZero.eventually_le_const_mul_rpow_neg`,
  `Asymptotics.IsSlowlyVaryingAtZero.eventually_integrableOn_Ioc_rpow_mul`,
  `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_integral_zero_rpow_mul`,
  `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_integral_rpow_mul`,
  `Asymptotics.IsRegularlyVaryingAtZero.isEquivalent_integral_zero`,
  `Asymptotics.IsRegularlyVaryingAtZero.isEquivalent_integral`: zero-side UCT, Potter bounds,
  polynomial dominance, and Karamata integration.
- `Asymptotics.IsSlowlyVarying.tendsto_div_integral_div`,
  `Asymptotics.IsSlowlyVarying.isSlowlyVarying_integral_div`,
  `Asymptotics.IsSlowlyVarying.tendsto_div_setIntegral_Ioi_div_and_isSlowlyVarying`,
  `Asymptotics.IsSlowlyVaryingAtZero.tendsto_div_integral_div_and_isSlowlyVaryingAtZero`,
  `Asymptotics.IsSlowlyVaryingAtZero.tendsto_div_integral_zero_div_and_isSlowlyVaryingAtZero`:
  Karamata log-integral theorems at $+\infty$ and $0^+$.
- `Asymptotics.IsAsymptoticInverseAtTop`, `Asymptotics.IsAsymptoticInverseAtZero`,
  `Asymptotics.generalizedInverse`,
  `Asymptotics.IsRegularlyVarying.isEquivalent_of_comp_isEquivalent`,
  `Asymptotics.IsRegularlyVarying.isRegularlyVarying_of_comp_isEquivalent_id`,
  `Asymptotics.IsRegularlyVaryingAtZero.isEquivalent_of_comp_isEquivalent`,
  `Asymptotics.IsRegularlyVaryingAtZero.isRegularlyVaryingAtZero_of_comp_isEquivalent_id`,
  `Asymptotics.IsRegularlyVarying.isAsymptoticInverseAtTop_generalizedInverse`:
  asymptotic inverse uniqueness, regular variation, and monotone existence.
- `Asymptotics.IsSlowlyVarying.isEquivalent_of_integral_isEquivalent_of_monotone`,
  `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_of_integral_zero_isEquivalent_of_monotone`,
  `Asymptotics.IsSlowlyVaryingAtZero.isEquivalent_of_integral_tail_isEquivalent_of_antitone`:
  Landau--Karamata monotone density theorems.

## References

* Azam Imomov, *On conditioned limit structure of the Markov branching process without finite
  second moment*, arXiv:2201.01941 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Zero-Side UCT, Potter Bounds, and Karamata Integration -/

/-- Canonical decomposition at $0^+$: $f$ is regularly varying of index $\rho$ at $0^+$ if and
only if $u \mapsto u^{-\rho} f(u)$ is slowly varying at $0^+$. -/
theorem isRegularlyVaryingAtZero_iff_isSlowlyVaryingAtZero_rpow_neg_mul {f : ℝ → ℝ} {ρ : ℝ} :
    IsRegularlyVaryingAtZero f ρ ↔ IsSlowlyVaryingAtZero (fun u ↦ u ^ (-ρ) * f u) := by
  rw [isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv,
    isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul,
    isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv]
  refine ⟨fun h ↦ h.congr ?_, fun h ↦ h.congr ?_⟩ <;>
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx <;>
    simp [Real.inv_rpow hx.le, Real.rpow_neg hx.le]

/-- Regular variation at $0^+$ is preserved under asymptotic equivalence along `𝓝[>] 0`. -/
theorem IsRegularlyVaryingAtZero.of_isEquivalent {f g : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) (hfg : g ~[𝓝[>] (0 : ℝ)] f) :
    IsRegularlyVaryingAtZero g ρ :=
  isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr <|
    (isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hf).of_isEquivalent
      (hfg.comp_tendsto tendsto_inv_atTop_nhdsGT_zero)

/-- Slow variation at $0^+$ is preserved under asymptotic equivalence along `𝓝[>] 0`. -/
theorem IsSlowlyVaryingAtZero.of_isEquivalent {ℓ₁ ℓ₂ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ₁) (heq : ℓ₂ ~[𝓝[>] (0 : ℝ)] ℓ₁) :
    IsSlowlyVaryingAtZero ℓ₂ :=
  isRegularlyVaryingAtZero_zero_iff.mp
    ((isRegularlyVaryingAtZero_zero_iff.mpr hℓ).of_isEquivalent heq)

/-- Zero-side Uniform Convergence Theorem for Borel measurable regularly varying functions on
$[a, b] \subset (0, \infty)$. -/
theorem IsRegularlyVaryingAtZero.tendstoUniformlyOn_div {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) (hmeas : Measurable f) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun u c ↦ f (c * u) / f u) (fun c ↦ c ^ ρ) (𝓝[>] (0 : ℝ)) (Icc a b) := by
  by_cases hab : a ≤ b
  · have hF := (isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hf).tendstoUniformlyOn_div
      (hmeas.comp measurable_inv) (inv_pos.mpr (ha.trans_le hab)) (b := a⁻¹)
    rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually (hF ε hε)] with
      u _ hFu c hc
    have hc0 : 0 < c := ha.trans_le hc.1
    have hstep := hFu c⁻¹ ⟨inv_anti₀ hc0 hc.2, inv_anti₀ ha hc.1⟩
    rw [Real.inv_rpow hc0.le, Real.rpow_neg hc0.le, inv_inv, ← mul_inv_rev, mul_comm u c,
      inv_inv, inv_inv] at hstep
    exact hstep
  · rw [Icc_eq_empty hab]; exact tendstoUniformlyOn_empty

/-- Zero-side Uniform Convergence Theorem for Borel measurable slowly varying functions on
$[a, b] \subset (0, \infty)$. -/
theorem IsSlowlyVaryingAtZero.tendstoUniformlyOn_div {ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ)
    (hmeas : Measurable ℓ) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun u c ↦ ℓ (c * u) / ℓ u) (fun _ ↦ 1) (𝓝[>] (0 : ℝ)) (Icc a b) := by
  simpa only [Real.rpow_zero] using
    (isRegularlyVaryingAtZero_zero_iff.mpr hℓ).tendstoUniformlyOn_div hmeas ha (b := b)

/-- Two-variable Potter bound of index $\rho \in \mathbb{R}$ at $0^+$. -/
def HasPotterBoundAtZero (f : ℝ → ℝ) (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A > 0, ∃ x₀ > 0, (∀ x ∈ Ioc (0 : ℝ) x₀, 0 < f x) ∧
    ∀ x ∈ Ioc (0 : ℝ) x₀, ∀ y ∈ Ioc (0 : ℝ) x₀,
      f y / f x ≤ A * (y / x) ^ ρ * max ((y / x) ^ δ) ((y / x) ^ (-δ))

@[simp, grind =]
lemma hasPotterBoundAtZero_iff {f : ℝ → ℝ} {ρ : ℝ} :
    HasPotterBoundAtZero f ρ ↔
      ∀ δ : ℝ, 0 < δ → ∃ A > 0, ∃ x₀ > 0, (∀ x ∈ Ioc (0 : ℝ) x₀, 0 < f x) ∧
        ∀ x ∈ Ioc (0 : ℝ) x₀, ∀ y ∈ Ioc (0 : ℝ) x₀,
          f y / f x ≤ A * (y / x) ^ ρ * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := Iff.rfl

/-- Definitional unfolding of `HasPotterBoundAtZero f ρ`. -/
lemma hasPotterBoundAtZero_def (f : ℝ → ℝ) (ρ : ℝ) :
    HasPotterBoundAtZero f ρ =
      (∀ δ : ℝ, 0 < δ → ∃ A > 0, ∃ x₀ > 0, (∀ x ∈ Ioc (0 : ℝ) x₀, 0 < f x) ∧
        ∀ x ∈ Ioc (0 : ℝ) x₀, ∀ y ∈ Ioc (0 : ℝ) x₀,
          f y / f x ≤ A * (y / x) ^ ρ * max ((y / x) ^ δ) ((y / x) ^ (-δ))) := rfl

private lemma max_rpow_inv {r δ : ℝ} (hr : 0 < r) :
    max ((r⁻¹) ^ δ) ((r⁻¹) ^ (-δ)) = max (r ^ δ) (r ^ (-δ)) := by
  rw [Real.inv_rpow hr.le, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, Real.rpow_neg hr.le,
    inv_inv, ← Real.rpow_neg hr.le, max_comm]

/-- Sharp arbitrary-$A > 1$ two-variable Potter bound at $0^+$ for Borel measurable slowly
varying $\ell$. -/
theorem IsSlowlyVaryingAtZero.exists_potter_bound {ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ)
    (hmeas : Measurable ℓ) {A : ℝ} (hA : 1 < A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x₀ > 0, (∀ x ∈ Ioc (0 : ℝ) x₀, 0 < ℓ x) ∧
      ∀ x ∈ Ioc (0 : ℝ) x₀, ∀ y ∈ Ioc (0 : ℝ) x₀,
        ℓ y / ℓ x ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  obtain ⟨T, hT, hpos, hpot⟩ :=
    (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ).exists_potter_bound
      (hmeas.comp measurable_inv) hA hδ
  refine ⟨T⁻¹, inv_pos.mpr hT,
    fun x hx ↦ by simpa only [inv_inv] using hpos x⁻¹ ((le_inv_comm₀ hx.1 hT).mp hx.2),
    fun x hx y hy ↦ ?_⟩
  have hstep := hpot x⁻¹ ((le_inv_comm₀ hx.1 hT).mp hx.2) y⁻¹ ((le_inv_comm₀ hy.1 hT).mp hy.2)
  simp only [inv_inv] at hstep
  rwa [show y⁻¹ / x⁻¹ = (y / x)⁻¹ by field_simp [hx.1.ne', hy.1.ne'],
    max_rpow_inv (div_pos hy.1 hx.1)] at hstep

/-- Every Borel measurable slowly varying function at $0^+$ satisfies
`HasPotterBoundAtZero ℓ 0`. -/
theorem IsSlowlyVaryingAtZero.hasPotterBoundAtZero {ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ)
    (hmeas : Measurable ℓ) : HasPotterBoundAtZero ℓ 0 := fun δ hδ ↦ by
  obtain ⟨x₀, hx₀, hpos, hpot⟩ := hℓ.exists_potter_bound hmeas one_lt_two hδ
  exact ⟨2, two_pos, x₀, hx₀, hpos, fun x hx y hy ↦ by
    simpa only [Real.rpow_zero, mul_one] using hpot x hx y hy⟩

/-- Every Borel measurable regularly varying function at $0^+$ of index $\rho$ satisfies
`HasPotterBoundAtZero f ρ`. -/
theorem IsRegularlyVaryingAtZero.hasPotterBoundAtZero {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) (hmeas : Measurable f) :
    HasPotterBoundAtZero f ρ := fun δ hδ ↦ by
  obtain ⟨A, hA, T, hT, hpos, hpot⟩ :=
    (isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hf).hasPotterBound
      (hmeas.comp measurable_inv) δ hδ
  refine ⟨A, hA, T⁻¹, inv_pos.mpr hT,
    fun x hx ↦ by simpa only [inv_inv] using hpos x⁻¹ ((le_inv_comm₀ hx.1 hT).mp hx.2),
    fun x hx y hy ↦ ?_⟩
  have hstep := hpot x⁻¹ ((le_inv_comm₀ hx.1 hT).mp hx.2) y⁻¹ ((le_inv_comm₀ hy.1 hT).mp hy.2)
  simp only [inv_inv] at hstep
  rwa [show y⁻¹ / x⁻¹ = (y / x)⁻¹ by field_simp [hx.1.ne', hy.1.ne'],
    Real.inv_rpow (div_pos hy.1 hx.1).le, Real.rpow_neg (div_pos hy.1 hx.1).le, inv_inv,
    max_rpow_inv (div_pos hy.1 hx.1)] at hstep

/-- Non-vacuity witness for `HasPotterBoundAtZero`. -/
theorem exists_hasPotterBoundAtZero (ρ : ℝ) : ∃ f : ℝ → ℝ, HasPotterBoundAtZero f ρ := by
  refine ⟨fun u ↦ (u⁻¹) ^ (-ρ), ?_⟩
  have hrv : IsRegularlyVaryingAtZero (fun u : ℝ ↦ (u⁻¹) ^ (-ρ)) ρ := by
    simpa only [neg_neg] using
      isRegularlyVarying_iff_isRegularlyVaryingAtZero_inv.mp (isRegularlyVarying_rpow (-ρ))
  exact hrv.hasPotterBoundAtZero (measurable_inv.pow_const (-ρ))

/-- Non-tautology witness for `HasPotterBoundAtZero`. -/
theorem exists_not_hasPotterBoundAtZero (ρ : ℝ) : ∃ f : ℝ → ℝ, ¬ HasPotterBoundAtZero f ρ := by
  refine ⟨fun u ↦ Real.exp u⁻¹, fun h ↦ not_hasPotterBound_exp (-ρ) (fun δ hδ ↦ ?_)⟩
  obtain ⟨A, hA, x₀, hx₀, hpos, hpot⟩ := h δ hδ
  refine ⟨A, hA, x₀⁻¹, inv_pos.mpr hx₀, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hx0 : 0 < x := (inv_pos.mpr hx₀).trans_le hx
    simpa only [inv_inv] using hpos x⁻¹ ⟨inv_pos.mpr hx0, (inv_le_comm₀ hx₀ hx0).mp hx⟩
  · have hx0 : 0 < x := (inv_pos.mpr hx₀).trans_le hx
    have hy0 : 0 < y := (inv_pos.mpr hx₀).trans_le hy
    have hstep := hpot x⁻¹ ⟨inv_pos.mpr hx0, (inv_le_comm₀ hx₀ hx0).mp hx⟩
      y⁻¹ ⟨inv_pos.mpr hy0, (inv_le_comm₀ hx₀ hy0).mp hy⟩
    simp only [inv_inv] at hstep
    rwa [show y⁻¹ / x⁻¹ = (y / x)⁻¹ by field_simp [hx0.ne', hy0.ne'],
      Real.inv_rpow (div_pos hy0 hx0).le, ← Real.rpow_neg (div_pos hy0 hx0).le,
      max_rpow_inv (div_pos hy0 hx0)] at hstep

/-- Polynomial decay at $0^+$: $\lim_{u \to 0^+} u^\varepsilon \ell(u) = 0$ for
$\varepsilon > 0$. -/
theorem IsSlowlyVaryingAtZero.tendsto_rpow_mul_nhds_zero {ℓ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hmeas : Measurable ℓ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun u : ℝ ↦ u ^ ε * ℓ u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine (((isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ).tendsto_rpow_neg_mul_nhds_zero
    (hmeas.comp measurable_inv) hε).comp tendsto_inv_nhdsGT_zero).congr'
    (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [inv_inv, Real.inv_rpow hu.le, Real.rpow_neg hu.le, inv_inv]

/-- Polynomial growth at $0^+$: $\lim_{u \to 0^+} u^{-\varepsilon} \ell(u) = +\infty$ for
$\varepsilon > 0$. -/
theorem IsSlowlyVaryingAtZero.tendsto_rpow_neg_mul_atTop {ℓ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hmeas : Measurable ℓ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun u : ℝ ↦ u ^ (-ε) * ℓ u) (𝓝[>] (0 : ℝ)) atTop := by
  refine (((isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ).tendsto_rpow_mul_atTop
    (hmeas.comp measurable_inv) hε).comp tendsto_inv_nhdsGT_zero).congr'
    (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [inv_inv, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]

/-- One-variable Potter upper bound at $0^+$: for $\delta > 0$, $\ell(u) \le C u^{-\delta}$
eventually as $u \to 0^+$. -/
theorem IsSlowlyVaryingAtZero.eventually_le_const_mul_rpow_neg {ℓ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hmeas : Measurable ℓ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ᶠ u in 𝓝[>] (0 : ℝ), ℓ u ≤ C * u ^ (-δ) := by
  obtain ⟨x₀, hx₀, hpos, hpot⟩ := hℓ.exists_potter_bound hmeas one_lt_two hδ
  refine ⟨2 * ℓ x₀ * x₀ ^ δ, by positivity [hpos x₀ ⟨hx₀, le_rfl⟩], ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hx₀] with u hu
  have hstep := hpot x₀ ⟨hx₀, le_rfl⟩ u ⟨hu.1, hu.2.le⟩
  rw [max_rpow_eq_of_le_one (div_pos hu.1 hx₀) ((div_le_one hx₀).mpr hu.2.le) hδ,
    Real.div_rpow hu.1.le hx₀.le, Real.rpow_neg hx₀.le, div_inv_eq_mul] at hstep
  have hle := (div_le_iff₀ (hpos x₀ ⟨hx₀, le_rfl⟩)).mp hstep
  linarith [show 2 * (u ^ (-δ) * x₀ ^ δ) * ℓ x₀ = 2 * ℓ x₀ * x₀ ^ δ * u ^ (-δ) by ring]

private lemma inv_sq_mul_inv_rpow {t α : ℝ} (ht : 0 < t) :
    (t ^ 2)⁻¹ * (t⁻¹) ^ α = t ^ (-α - 2) := by
  rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le,
    show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by rw [Real.rpow_neg ht.le]; norm_cast, ← Real.rpow_add ht]
  ring_nf

private lemma inv_image_Ioi {x : ℝ} (hx : 0 < x) :
    (Inv.inv : ℝ → ℝ) '' Ioi x⁻¹ = Ioo (0 : ℝ) x := by
  ext u; constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := (inv_pos.mpr hx).trans ht
    exact ⟨inv_pos.mpr ht0, (inv_lt_comm₀ hx ht0).mp ht⟩
  · rintro ⟨hu0, hux⟩
    exact ⟨u⁻¹, inv_strictAnti₀ hu0 hux, inv_inv u⟩

private lemma integrableOn_Ioc_zero_iff_Ioi_inv {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    IntegrableOn g (Ioc 0 x) volume ↔
      IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹ * g t⁻¹) (Ioi x⁻¹) volume := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← inv_image_Ioi hx,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t ht ↦ (hasDerivAt_inv ((inv_pos.mpr hx).trans ht).ne').hasDerivWithinAt)
      inv_injective.injOn]
  refine integrableOn_congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos ((inv_pos.mpr hx).trans ht))]

private lemma integral_Ioc_zero_eq_Ioi_inv {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioc (0 : ℝ) x, g u = ∫ t in Ioi x⁻¹, (t ^ 2)⁻¹ * g t⁻¹ := by
  rw [integral_Ioc_eq_integral_Ioo, ← inv_image_Ioi hx,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t ht ↦ (hasDerivAt_inv ((inv_pos.mpr hx).trans ht).ne').hasDerivWithinAt)
      inv_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  simp only [smul_eq_mul, abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos ((inv_pos.mpr hx).trans ht))]

private lemma intervalIntegral_eq_inv {g : ℝ → ℝ} {x a : ℝ} (hx : 0 < x) (hxa : x ≤ a) :
    ∫ u in x..a, g u = ∫ t in a⁻¹..x⁻¹, (t ^ 2)⁻¹ * g t⁻¹ := by
  have ha : 0 < a := hx.trans_le hxa
  have hax : a⁻¹ ≤ x⁻¹ := inv_anti₀ hx hxa
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := Inv.inv) (f' := fun t : ℝ ↦ -(t ^ 2)⁻¹) (g := g) (a := a⁻¹) (b := x⁻¹)
    (by
      rw [uIcc_of_le hax]
      exact continuousOn_inv₀.mono fun t ht ↦ ((inv_pos.mpr ha).trans_le ht.1).ne')
    (fun t ht ↦ by
      rw [min_eq_left hax] at ht; exact hasDerivAt_inv ((inv_pos.mpr ha).trans ht.1).ne')
    (fun t _ ↦ neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg t)))
  simp only [inv_inv, Function.comp_apply] at hcov
  rw [intervalIntegral.integral_symm x a] at hcov
  have hneg : ∫ t in a⁻¹..x⁻¹, g t⁻¹ * -(t ^ 2)⁻¹ = -∫ t in a⁻¹..x⁻¹, (t ^ 2)⁻¹ * g t⁻¹ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  linarith

private lemma locallyIntegrableOn_congr_set {f g : ℝ → ℝ} {s : Set ℝ}
    (hs : IsLocallyClosed s) (hf : LocallyIntegrableOn f s volume) (hfg : EqOn f g s) :
    LocallyIntegrableOn g s volume :=
  (locallyIntegrableOn_iff hs).mpr fun K hKs hK ↦
    ((locallyIntegrableOn_iff hs).mp hf K hKs hK).congr_fun (hfg.mono hKs) hK.measurableSet

private lemma locallyIntegrableOn_Ioc_inv {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hloc : LocallyIntegrableOn g (Ioc 0 a) volume) :
    LocallyIntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹ * g t⁻¹) (Ici a⁻¹) volume := by
  refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr fun K hKsub hK ↦ ?_
  obtain ⟨B, hB⟩ := hK.bddAbove
  let M : ℝ := max B a⁻¹
  have hM_ge : a⁻¹ ≤ M := le_max_right B a⁻¹
  have hM_pos : 0 < M := (inv_pos.mpr ha).trans_le hM_ge
  have hsub : K ⊆ Icc a⁻¹ M := fun t ht ↦ ⟨hKsub ht, (hB ht).trans (le_max_left B a⁻¹)⟩
  have hg_int : IntervalIntegrable g volume M⁻¹ a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ((inv_le_comm₀ hM_pos ha).mpr hM_ge)).mpr <|
      hloc.integrableOn_compact_subset
        (fun u hu ↦ ⟨(inv_pos.mpr hM_pos).trans_le hu.1, hu.2⟩) isCompact_Icc
  have hint_neg := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (f := Inv.inv) (f' := fun t : ℝ ↦ -(t ^ 2)⁻¹) (g := g) (a := a⁻¹) (b := M)
    (by
      rw [uIcc_of_le hM_ge]
      exact continuousOn_inv₀.mono fun t ht ↦ ((inv_pos.mpr ha).trans_le ht.1).ne')
    (fun t ht ↦ by
      rw [min_eq_left hM_ge] at ht; exact hasDerivAt_inv ((inv_pos.mpr ha).trans ht.1).ne')
    (fun t _ ↦ neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg t)))).mpr
    (by rw [inv_inv]; exact hg_int.symm)
  exact (((intervalIntegrable_iff_integrableOn_Icc_of_le hM_ge).mp hint_neg.neg).congr_fun
    (fun t _ ↦ by dsimp only [Pi.neg_apply, Function.comp_apply]; ring)
    measurableSet_Icc).mono_set hsub

/-- Eventual local integrability near $0^+$ for Karamata's direct integration theorem
($\alpha > -1$). -/
theorem IsSlowlyVaryingAtZero.eventually_integrableOn_Ioc_rpow_mul {ℓ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hmeas : Measurable ℓ) {α : ℝ} (hα : -1 < α) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), IntegrableOn (fun u ↦ u ^ α * ℓ u) (Ioc 0 x) volume := by
  have hL :=
    (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ).eventually_integrableOn_Ioi_rpow_mul
      (hmeas.comp measurable_inv) (by linarith : -α - 2 < -1)
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually hL] with x (hx : 0 < x) hI
  rw [integrableOn_Ioc_zero_iff_Ioi_inv hx]
  exact hI.congr_fun (fun t ht ↦ by
    rw [← mul_assoc, inv_sq_mul_inv_rpow ((inv_pos.mpr hx).trans ht)]) measurableSet_Ioi

/-- Direct Karamata Integration Theorem at $0^+$ ($\alpha > -1$): if $\ell$ is Borel measurable and
slowly varying at $0^+$, then $\int_0^x u^\alpha \ell(u)\,\mathrm{d}u \sim
\frac{x^{\alpha + 1} \ell(x)}{\alpha + 1}$ as $x \to 0^+$. -/
theorem IsSlowlyVaryingAtZero.isEquivalent_integral_zero_rpow_mul {ℓ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hmeas : Measurable ℓ) {α : ℝ} (hα : -1 < α) :
    (fun x ↦ ∫ u in (0 : ℝ)..x, u ^ α * ℓ u) ~[𝓝[>] (0 : ℝ)]
      (fun x ↦ x ^ (α + 1) * ℓ x / (α + 1)) := by
  have hL :=
    (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ).isEquivalent_setIntegral_Ioi_rpow_mul
      (hmeas.comp measurable_inv) (by linarith : -α - 2 < -1)
  have h1 : (fun x ↦ ∫ u in (0 : ℝ)..x, u ^ α * ℓ u) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x ↦ ∫ t in Ioi x⁻¹, t ^ (-α - 2) * ℓ t⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_zero_eq_Ioi_inv hx]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← mul_assoc, inv_sq_mul_inv_rpow ((inv_pos.mpr hx).trans ht)]
  have h2 : (fun x ↦ (x⁻¹) ^ (-α - 2 + 1) * ℓ (x⁻¹)⁻¹ / (-(-α - 2) - 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x ↦ x ^ (α + 1) * ℓ x / (α + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [inv_inv, Real.inv_rpow hx.le, show -α - 2 + 1 = -(α + 1) by ring,
      Real.rpow_neg hx.le, inv_inv, show -(-α - 2) - 1 = α + 1 by ring]
  exact h1.isEquivalent.trans <| (hL.comp_tendsto tendsto_inv_nhdsGT_zero).trans h2.isEquivalent

/-- Tail Karamata Integration Theorem at $0^+$ ($\alpha < -1$): if $\ell$ is Borel measurable and
slowly varying at $0^+$, $a > 0$, and $u \mapsto u^\alpha \ell(u)$ is locally integrable on
$(0, a]$, then $\int_x^a u^\alpha \ell(u)\,\mathrm{d}u \sim
\frac{x^{\alpha + 1} \ell(x)}{-\alpha - 1}$ as $x \to 0^+$. -/
theorem IsSlowlyVaryingAtZero.isEquivalent_integral_rpow_mul {ℓ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hmeas : Measurable ℓ) {α a : ℝ} (hα : α < -1) (ha : 0 < a)
    (hloc : LocallyIntegrableOn (fun u ↦ u ^ α * ℓ u) (Ioc 0 a) volume) :
    (fun x ↦ ∫ u in x..a, u ^ α * ℓ u) ~[𝓝[>] (0 : ℝ)]
      (fun x ↦ x ^ (α + 1) * ℓ x / (-α - 1)) := by
  have hloc' : LocallyIntegrableOn (fun t ↦ t ^ (-α - 2) * ℓ t⁻¹) (Ici a⁻¹) volume :=
    locallyIntegrableOn_congr_set isClosed_Ici.isLocallyClosed
      (locallyIntegrableOn_Ioc_inv ha hloc) fun t ht ↦ by
        rw [← mul_assoc, inv_sq_mul_inv_rpow ((inv_pos.mpr ha).trans_le ht)]
  have hL := (isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ).isEquivalent_integral_rpow_mul
    (hmeas.comp measurable_inv) (by linarith : -1 < -α - 2) (inv_pos.mpr ha) hloc'
  have h1 : (fun x ↦ ∫ u in x..a, u ^ α * ℓ u) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x ↦ ∫ t in a⁻¹..x⁻¹, t ^ (-α - 2) * ℓ t⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT ha] with x hx
    rw [intervalIntegral_eq_inv hx.1 hx.2.le]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (inv_anti₀ hx.1 hx.2.le)] at ht
    rw [← mul_assoc, inv_sq_mul_inv_rpow ((inv_pos.mpr ha).trans_le ht.1)]
  have h2 : (fun x ↦ (x⁻¹) ^ (-α - 2 + 1) * ℓ (x⁻¹)⁻¹ / (-α - 2 + 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x ↦ x ^ (α + 1) * ℓ x / (-α - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [inv_inv, Real.inv_rpow hx.le, show -α - 2 + 1 = -(α + 1) by ring,
      Real.rpow_neg hx.le, inv_inv]
    congr 1; ring
  exact h1.isEquivalent.trans <| (hL.comp_tendsto tendsto_inv_nhdsGT_zero).trans h2.isEquivalent

/-- Direct Karamata Integration Theorem at $0^+$ for Borel measurable regularly varying functions
of index $\rho > -1$: $\int_0^x f(u)\,\mathrm{d}u \sim \frac{x f(x)}{\rho + 1}$ as $x \to 0^+$. -/
theorem IsRegularlyVaryingAtZero.isEquivalent_integral_zero {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) (hmeas : Measurable f) (hρ : -1 < ρ) :
    (fun x ↦ ∫ u in (0 : ℝ)..x, f u) ~[𝓝[>] (0 : ℝ)] (fun x ↦ x * f x / (ρ + 1)) := by
  let ℓ : ℝ → ℝ := fun u ↦ u ^ (-ρ) * f u
  have h := (isRegularlyVaryingAtZero_iff_isSlowlyVaryingAtZero_rpow_neg_mul.mp hf)
    |>.isEquivalent_integral_zero_rpow_mul ((measurable_id.pow_const (-ρ)).mul hmeas) hρ
  have h1 : (fun x ↦ ∫ u in (0 : ℝ)..x, f u) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x ↦ ∫ u in (0 : ℝ)..x, u ^ ρ * ℓ u) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      dsimp only [ℓ]
      rw [← mul_assoc, ← Real.rpow_add hu.1, add_neg_cancel, Real.rpow_zero, one_mul]
  have h2 : (fun x ↦ x ^ (ρ + 1) * ℓ x / (ρ + 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x ↦ x * f x / (ρ + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [ℓ]
    rw [← mul_assoc, ← Real.rpow_add hx, show ρ + 1 + -ρ = 1 by ring, Real.rpow_one]
  exact h1.isEquivalent.trans (h.trans h2.isEquivalent)

/-- Tail Karamata Integration Theorem at $0^+$ for Borel measurable regularly varying functions
of index $\rho < -1$: $\int_x^a f(u)\,\mathrm{d}u \sim \frac{x f(x)}{-\rho - 1}$ as
$x \to 0^+$. -/
theorem IsRegularlyVaryingAtZero.isEquivalent_integral {f : ℝ → ℝ} {ρ a : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) (hmeas : Measurable f) (hρ : ρ < -1) (ha : 0 < a)
    (hloc : LocallyIntegrableOn f (Ioc 0 a) volume) :
    (fun x ↦ ∫ u in x..a, f u) ~[𝓝[>] (0 : ℝ)] (fun x ↦ x * f x / (-ρ - 1)) := by
  let ℓ : ℝ → ℝ := fun u ↦ u ^ (-ρ) * f u
  have hloc' : LocallyIntegrableOn (fun u ↦ u ^ ρ * ℓ u) (Ioc 0 a) volume := fun x hx ↦ by
    obtain ⟨s, hs, hfs⟩ := hloc x hx
    refine ⟨s ∩ Ioc 0 a, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
    exact (hfs.mono_set inter_subset_left).congr
      ((ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (ae_restrict_mem measurableSet_Ioc)).mono fun u hu ↦ by
          dsimp only [ℓ]
          rw [← mul_assoc, ← Real.rpow_add hu.1, add_neg_cancel, Real.rpow_zero, one_mul])
  have h := (isRegularlyVaryingAtZero_iff_isSlowlyVaryingAtZero_rpow_neg_mul.mp hf)
    |>.isEquivalent_integral_rpow_mul ((measurable_id.pow_const (-ρ)).mul hmeas) hρ ha hloc'
  have h1 : (fun x ↦ ∫ u in x..a, f u) =ᶠ[𝓝[>] (0 : ℝ)] (fun x ↦ ∫ u in x..a, u ^ ρ * ℓ u) := by
    filter_upwards [Ioo_mem_nhdsGT ha] with x hx
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hx.2.le] at hu
    dsimp only [ℓ]
    rw [← mul_assoc, ← Real.rpow_add (hx.1.trans_le hu.1), add_neg_cancel, Real.rpow_zero, one_mul]
  have h2 : (fun x ↦ x ^ (ρ + 1) * ℓ x / (-ρ - 1)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x ↦ x * f x / (-ρ - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [ℓ]
    rw [← mul_assoc, ← Real.rpow_add hx, show ρ + 1 + -ρ = 1 by ring, Real.rpow_one]
  exact h1.isEquivalent.trans (h.trans h2.isEquivalent)

/-! ### 2. Karamata's Log-Integral Theorems -/

private lemma eventually_half_log_le_integral_div {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {x₀ a b : ℝ} (hx₀ : 0 < x₀) (ha : 0 < a) (hab : a ≤ b)
    (hloc : LocallyIntegrableOn (fun t ↦ L t / t) (Ici x₀) volume) :
    ∀ᶠ x in atTop, (1 / 2) * L x * Real.log (b / a) ≤ ∫ t in (a * x)..(b * x), L t / t := by
  filter_upwards [eventually_ge_atTop (max x₀ (x₀ / a)), hL.1,
    Metric.tendstoUniformlyOn_iff.mp (hL.tendstoUniformlyOn_div hmeas (a := a) (b := b) ha)
      (1 / 2) (by norm_num)] with x hx hLx hux
  have hx0 : 0 < x := hx₀.trans_le ((le_max_left _ _).trans hx)
  have hax : x₀ ≤ a * x := by
    rw [mul_comm]; exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hx)
  have habx : a * x ≤ b * x := mul_le_mul_of_nonneg_right hab hx0.le
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ ((1 / 2) * L x) * t⁻¹) volume (a * x) (b * x) :=
    ((continuousOn_inv₀.mono fun t (ht : t ∈ Icc (a * x) (b * x)) ↦
      ((mul_pos ha hx0).trans_le ht.1).ne').intervalIntegrable_of_Icc habx).const_mul _
  have hint_L : IntervalIntegrable (fun t ↦ L t / t) volume (a * x) (b * x) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le habx).mpr <|
      hloc.integrableOn_compact_subset (fun t ht ↦ hax.trans ht.1) isCompact_Icc
  have hmono := intervalIntegral.integral_mono_on habx hint_inv hint_L fun t ht ↦ by
    have hd := hux (t / x) ⟨(le_div_iff₀ hx0).mpr ht.1, (div_le_iff₀ hx0).mpr ht.2⟩
    rw [div_mul_cancel₀ t hx0.ne', Real.dist_eq] at hd
    have h1 : (1 / 2) * L x ≤ L t := (le_div_iff₀ hLx).mp (by linarith [(abs_lt.mp hd).2])
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr ((mul_pos ha hx0).trans_le ht.1).le)
  rw [intervalIntegral.integral_const_mul,
    integral_inv_of_pos (mul_pos ha hx0) (mul_pos (ha.trans_le hab) hx0),
    mul_div_mul_right b a hx0.ne'] at hmono
  exact hmono

private lemma eventually_abs_integral_div_le {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {x₀ c : ℝ} (hx₀ : 0 < x₀) (hc : 0 < c)
    (hloc : LocallyIntegrableOn (fun t ↦ L t / t) (Ici x₀) volume) :
    ∀ᶠ x in atTop, |∫ t in x..(c * x), L t / t| ≤ 2 * L x * |Real.log c| := by
  let a : ℝ := min 1 c
  let b : ℝ := max 1 c
  have ha : 0 < a := lt_min zero_lt_one hc
  filter_upwards [eventually_ge_atTop (max x₀ (x₀ / a)), hL.1,
    Metric.tendstoUniformlyOn_iff.mp (hL.tendstoUniformlyOn_div hmeas (a := a) (b := b) ha)
      1 zero_lt_one] with x hx hLx hux
  have hx0 : 0 < x := hx₀.trans_le ((le_max_left _ _).trans hx)
  have hax : x₀ ≤ a * x := by
    rw [mul_comm]; exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hx)
  have habx : a * x ≤ b * x := mul_le_mul_of_nonneg_right (min_le_max) hx0.le
  have h_le : |∫ t in (a * x)..(b * x), L t / t| ≤ 2 * L x * Real.log (b / a) := by
    have hint_L : IntervalIntegrable (fun t ↦ L t / t) volume (a * x) (b * x) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le habx).mpr <|
        hloc.integrableOn_compact_subset (fun t ht ↦ hax.trans ht.1) isCompact_Icc
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm habx).trans ?_
    have hmono := intervalIntegral.integral_mono_on habx hint_L.norm
      (((continuousOn_inv₀.mono fun t (ht : t ∈ Icc (a * x) (b * x)) ↦
        ((mul_pos ha hx0).trans_le ht.1).ne').intervalIntegrable_of_Icc habx).const_mul (2 * L x))
      fun t ht ↦ by
        have hd := hux (t / x) ⟨(le_div_iff₀ hx0).mpr ht.1, (div_le_iff₀ hx0).mpr ht.2⟩
        rw [div_mul_cancel₀ t hx0.ne', Real.dist_eq, abs_sub_comm] at hd
        have hLt : |L t| ≤ 2 * L x := by
          have h1 : |L t / L x| ≤ 2 := by
            have := abs_sub_abs_le_abs_sub (L t / L x) 1; rw [abs_one] at this; linarith
          rwa [abs_div, abs_of_pos hLx, div_le_iff₀ hLx] at h1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ((mul_pos ha hx0).trans_le ht.1), div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hLt (inv_nonneg.mpr ((mul_pos ha hx0).trans_le ht.1).le)
    rwa [intervalIntegral.integral_const_mul,
      integral_inv_of_pos (mul_pos ha hx0) (mul_pos (ha.trans_le min_le_max) hx0),
      mul_div_mul_right b a hx0.ne'] at hmono
  rcases le_total 1 c with hc1 | hc1
  · have ha1 : a = 1 := min_eq_left hc1
    have hbc : b = c := max_eq_right hc1
    simpa [ha1, hbc, abs_of_nonneg (Real.log_nonneg hc1)] using h_le
  · have hac : a = c := min_eq_right hc1
    have hb1 : b = 1 := max_eq_left hc1
    rw [intervalIntegral.integral_symm, abs_neg]
    simpa [hac, hb1, Real.log_inv, abs_of_nonpos (Real.log_nonpos hc.le hc1)] using h_le

/-- Karamata's Log-Integral Theorem at $+\infty$ (divergent case, ratio to zero). -/
theorem IsSlowlyVarying.tendsto_div_integral_div {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hloc : LocallyIntegrableOn (fun t ↦ L t / t) (Ici x₀) volume)
    (hdiv : Tendsto (fun x ↦ ∫ t in x₀..x, L t / t) atTop atTop) :
    Tendsto (fun x ↦ L x / ∫ t in x₀..x, L t / t) atTop (𝓝 0) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL.1
  let T : ℝ := max x₀ T₀
  have hint : ∀ a b, x₀ ≤ a → a ≤ b → IntervalIntegrable (fun t ↦ L t / t) volume a b :=
    fun a b ha hab ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      hloc.integrableOn_compact_subset (fun t ht ↦ ha.trans ht.1) isCompact_Icc
  rw [Metric.tendsto_atTop]; intro ε hε
  let c : ℝ := Real.exp (4 / ε)
  have hc_gt : 1 < c := Real.one_lt_exp_iff.mpr (div_pos (by norm_num) hε)
  let C₀ : ℝ := ∫ t in x₀..T, L t / t
  obtain ⟨X, hX⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (c * T)).and <| (hdiv.eventually_ge_atTop (max 1 (2 * |C₀|))).and <|
    hL.1.and (eventually_half_log_le_integral_div hL hmeas hx₀
      (inv_pos.mpr (zero_lt_one.trans hc_gt)) (inv_le_one_of_one_le₀ hc_gt.le) hloc)
  refine ⟨X, fun x hx ↦ ?_⟩
  obtain ⟨hx_cT, hI_ge, hLx, hlow⟩ := hX x hx
  have hT_pos : 0 < T := hx₀.trans_le (le_max_left _ _)
  have hx_pos : 0 < x := (mul_pos (zero_lt_one.trans hc_gt) hT_pos).trans_le hx_cT
  have hxc_ge : T ≤ c⁻¹ * x := by
    rw [inv_mul_eq_div]; exact (le_div_iff₀ (zero_lt_one.trans hc_gt)).mpr (by linarith)
  have hxc_le : c⁻¹ * x ≤ x := by nlinarith [inv_le_one_of_one_le₀ hc_gt.le]
  have hI_pos : 0 < ∫ t in x₀..x, L t / t := zero_lt_one.trans_le ((le_max_left _ _).trans hI_ge)
  rw [one_mul, div_inv_eq_mul, one_mul, Real.log_exp] at hlow
  have h_nn : 0 ≤ ∫ t in T..(c⁻¹ * x), L t / t :=
    intervalIntegral.integral_nonneg hxc_ge fun t ht ↦
      div_nonneg (hT₀ t ((le_max_right x₀ T₀).trans ht.1)).le (hT_pos.trans_le ht.1).le
  have h_add1 := intervalIntegral.integral_add_adjacent_intervals
    (hint T (c⁻¹ * x) (le_max_left x₀ T₀) hxc_ge)
    (hint (c⁻¹ * x) x ((le_max_left x₀ T₀).trans hxc_ge) hxc_le)
  have h_add2 := intervalIntegral.integral_add_adjacent_intervals
    (hint x₀ T le_rfl (le_max_left x₀ T₀))
    (hint T x (le_max_left x₀ T₀) (hxc_ge.trans hxc_le))
  have h_Tx_le : ∫ t in T..x, L t / t ≤ (3 / 2) * ∫ t in x₀..x, L t / t := by
    have : 2 * |C₀| ≤ ∫ t in x₀..x, L t / t := (le_max_right _ _).trans hI_ge
    linarith [neg_abs_le C₀]
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hLx hI_pos), div_lt_iff₀ hI_pos]
  have h_key : (1 / 2) * L x * (4 / ε) ≤ (3 / 2) * ∫ t in x₀..x, L t / t := by linarith
  have h_mul := mul_le_mul_of_nonneg_right h_key hε.le
  rw [show (1 / 2) * L x * (4 / ε) * ε = 2 * L x by field_simp [hε.ne']; ring] at h_mul
  nlinarith

/-- Karamata's Log-Integral Theorem at $+\infty$ (divergent case, slow variation). -/
theorem IsSlowlyVarying.isSlowlyVarying_integral_div {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hloc : LocallyIntegrableOn (fun t ↦ L t / t) (Ici x₀) volume)
    (hdiv : Tendsto (fun x ↦ ∫ t in x₀..x, L t / t) atTop atTop) :
    IsSlowlyVarying (fun x ↦ ∫ t in x₀..x, L t / t) := by
  have hratio := hL.tendsto_div_integral_div hmeas hx₀ hloc hdiv
  refine ⟨hdiv.eventually_gt_atTop 0, fun c hc ↦ ?_⟩
  have h_diff_zero : Tendsto (fun x ↦ (∫ t in x..(c * x), L t / t) / ∫ t in x₀..x, L t / t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using hratio.const_mul (2 * |Real.log c|))
    filter_upwards [hdiv.eventually_gt_atTop 0,
      eventually_abs_integral_div_le hL hmeas hx₀ hc hloc] with x hIx hbd
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hIx]
    calc |∫ t in x..(c * x), L t / t| / ∫ t in x₀..x, L t / t
        ≤ (2 * L x * |Real.log c|) / ∫ t in x₀..x, L t / t := div_le_div_of_nonneg_right hbd hIx.le
      _ = 2 * |Real.log c| * (L x / ∫ t in x₀..x, L t / t) := by ring
  have h1 : Tendsto (fun x ↦ 1 + (∫ t in x..(c * x), L t / t) / ∫ t in x₀..x, L t / t)
      atTop (𝓝 1) := by simpa only [add_zero] using tendsto_const_nhds.add h_diff_zero
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (max x₀ (x₀ / c)), hdiv.eventually_gt_atTop 0] with x hx hIx
  have hx_x₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hcx_x₀ : x₀ ≤ c * x := by
    rw [mul_comm]; exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hx)
  have hint_sub : ∀ p q, x₀ ≤ p → x₀ ≤ q → IntervalIntegrable (fun t ↦ L t / t) volume p q :=
    fun p q hp hq ↦ by
      rcases le_total p q with hpq | hqp
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr <|
          hloc.integrableOn_compact_subset (fun t ht ↦ hp.trans ht.1) isCompact_Icc
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hqp).mpr <|
          hloc.integrableOn_compact_subset (fun t ht ↦ hq.trans ht.1) isCompact_Icc).symm
  rw [← div_self hIx.ne', ← add_div, intervalIntegral.integral_add_adjacent_intervals
    (hint_sub x₀ x le_rfl hx_x₀) (hint_sub x (c * x) hx_x₀ hcx_x₀)]

/-- Karamata's Log-Integral Theorem at $+\infty$ (convergent tail case). -/
theorem IsSlowlyVarying.tendsto_div_setIntegral_Ioi_div_and_isSlowlyVarying {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hint : IntegrableOn (fun t ↦ L t / t) (Ioi x₀) volume) :
    Tendsto (fun x ↦ L x / ∫ t in Ioi x, L t / t) atTop (𝓝 0) ∧
      IsSlowlyVarying (fun x ↦ ∫ t in Ioi x, L t / t) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL.1
  let T : ℝ := max x₀ T₀
  have hT_pos : 0 < T := hx₀.trans_le (le_max_left _ _)
  have hloc : LocallyIntegrableOn (fun t ↦ L t / t) (Ici T) volume :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (hint.mono_set (Ioi_subset_Ioi (le_max_left x₀ T₀)))).locallyIntegrableOn
  have hI_pos : ∀ x ≥ T, 0 < ∫ t in Ioi x, L t / t := fun x hx ↦ by
    have hsub := hint.mono_set (Ioi_subset_Ioi ((le_max_left x₀ T₀).trans hx))
    refine (integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        div_nonneg (hT₀ t (((le_max_right x₀ T₀).trans hx).trans ht.le)).le
          ((hT_pos.trans_le hx).trans ht).le) hsub).mpr ?_
    rw [Measure.restrict_apply' measurableSet_Ioi]
    have hsub_supp : Ioi x ⊆ Function.support (fun t ↦ L t / t) := fun t ht ↦
      (div_pos (hT₀ t (((le_max_right x₀ T₀).trans hx).trans ht.le))
        ((hT_pos.trans_le hx).trans ht)).ne'
    rw [inter_eq_right.mpr hsub_supp, Real.volume_Ioi]
    simp
  have hratio : Tendsto (fun x ↦ L x / ∫ t in Ioi x, L t / t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let c : ℝ := Real.exp (3 / ε)
    have hc_gt : 1 < c := Real.one_lt_exp_iff.mpr (div_pos (by norm_num) hε)
    obtain ⟨X, hX⟩ := eventually_atTop.mp <|
      (eventually_ge_atTop T).and (eventually_half_log_le_integral_div hL hmeas hT_pos
        zero_lt_one hc_gt.le hloc)
    refine ⟨X, fun x hx ↦ ?_⟩
    obtain ⟨hx_T, hlow⟩ := hX x hx
    have hx_pos : 0 < x := hT_pos.trans_le hx_T
    have hLx : 0 < L x := hT₀ x ((le_max_right x₀ T₀).trans hx_T)
    have hIx : 0 < ∫ t in Ioi x, L t / t := hI_pos x hx_T
    rw [one_mul, div_one, Real.log_exp, intervalIntegral.integral_of_le (by nlinarith)] at hlow
    have h_sub : ∫ t in Ioc x (c * x), L t / t ≤ ∫ t in Ioi x, L t / t :=
      setIntegral_mono_set (hint.mono_set (Ioi_subset_Ioi ((le_max_left x₀ T₀).trans hx_T)))
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          div_nonneg (hT₀ t (((le_max_right x₀ T₀).trans hx_T).trans ht.le)).le
            (hx_pos.trans ht).le)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hLx hIx), div_lt_iff₀ hIx]
    have h_mul := mul_le_mul_of_nonneg_right (hlow.trans h_sub) hε.le
    rw [show (1 / 2) * L x * (3 / ε) * ε = (3 / 2) * L x by field_simp [hε.ne']] at h_mul
    nlinarith
  refine ⟨hratio, (eventually_ge_atTop T).mono hI_pos, fun c hc ↦ ?_⟩
  have h_diff_zero : Tendsto (fun x ↦ (∫ t in x..(c * x), L t / t) / ∫ t in Ioi x, L t / t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using hratio.const_mul (2 * |Real.log c|))
    filter_upwards [eventually_ge_atTop T,
      eventually_abs_integral_div_le hL hmeas hT_pos hc hloc] with x hx_T hbd
    have hIx := hI_pos x hx_T
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hIx]
    calc |∫ t in x..(c * x), L t / t| / ∫ t in Ioi x, L t / t
        ≤ (2 * L x * |Real.log c|) / ∫ t in Ioi x, L t / t := div_le_div_of_nonneg_right hbd hIx.le
      _ = 2 * |Real.log c| * (L x / ∫ t in Ioi x, L t / t) := by ring
  have h1 : Tendsto (fun x ↦ 1 - (∫ t in x..(c * x), L t / t) / ∫ t in Ioi x, L t / t)
      atTop (𝓝 1) := by simpa only [sub_zero] using tendsto_const_nhds.sub h_diff_zero
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (max T (T / c))] with x hx
  have hx_T : T ≤ x := (le_max_left _ _).trans hx
  have hcx_T : T ≤ c * x := by
    rw [mul_comm]; exact (div_le_iff₀ hc).mp ((le_max_right _ _).trans hx)
  have hIx := hI_pos x hx_T
  have h_eq : (∫ t in Ioi x, L t / t) - (∫ t in x..(c * x), L t / t) =
      ∫ t in Ioi (c * x), L t / t := by
    rcases le_total x (c * x) with hxc | hcx
    · rw [intervalIntegral.integral_of_le hxc]
      have hu := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set (Ioc_subset_Ioi_self.trans
          (Ioi_subset_Ioi ((le_max_left x₀ T₀).trans hx_T))))
        (hint.mono_set (Ioi_subset_Ioi ((le_max_left x₀ T₀).trans hcx_T)))
      rw [Ioc_union_Ioi_eq_Ioi hxc] at hu; linarith
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hcx]
      have hu := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set (Ioc_subset_Ioi_self.trans
          (Ioi_subset_Ioi ((le_max_left x₀ T₀).trans hcx_T))))
        (hint.mono_set (Ioi_subset_Ioi ((le_max_left x₀ T₀).trans hx_T)))
      rw [Ioc_union_Ioi_eq_Ioi hcx] at hu; linarith
  rw [← div_self hIx.ne', ← sub_div, h_eq]

/-- Karamata's Log-Integral Theorem at $0^+$ (divergent tail case). -/
theorem IsSlowlyVaryingAtZero.tendsto_div_integral_div_and_isSlowlyVaryingAtZero {ℓ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hmeas : Measurable ℓ) {a : ℝ} (ha : 0 < a)
    (hloc : LocallyIntegrableOn (fun u ↦ ℓ u / u) (Ioc 0 a) volume)
    (hdiv : Tendsto (fun x ↦ ∫ u in x..a, ℓ u / u) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun x ↦ ℓ x / ∫ u in x..a, ℓ u / u) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      IsSlowlyVaryingAtZero (fun x ↦ ∫ u in x..a, ℓ u / u) := by
  have hL : IsSlowlyVarying (fun t ↦ ℓ t⁻¹) := isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ
  have hloc' : LocallyIntegrableOn (fun t ↦ ℓ t⁻¹ / t) (Ici a⁻¹) volume :=
    locallyIntegrableOn_congr_set isClosed_Ici.isLocallyClosed
      (locallyIntegrableOn_Ioc_inv ha hloc) fun t ht ↦ by
        have ht0 : 0 < t := (inv_pos.mpr ha).trans_le ht
        field_simp [ht0.ne']
  have h_eq : (fun x ↦ ∫ t in a⁻¹..x, ℓ t⁻¹ / t) =ᶠ[atTop] (fun x ↦ ∫ u in x⁻¹..a, ℓ u / u) := by
    filter_upwards [eventually_ge_atTop a⁻¹] with x hx
    have hx0 : 0 < x := (inv_pos.mpr ha).trans_le hx
    rw [intervalIntegral_eq_inv (inv_pos.mpr hx0) ((inv_le_comm₀ ha hx0).mp hx), inv_inv]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    field_simp [((inv_pos.mpr ha).trans_le ht.1).ne']
  have hdiv' : Tendsto (fun x ↦ ∫ t in a⁻¹..x, ℓ t⁻¹ / t) atTop atTop :=
    (hdiv.comp tendsto_inv_atTop_nhdsGT_zero).congr' h_eq.symm
  have h1 := hL.tendsto_div_integral_div (hmeas.comp measurable_inv) (inv_pos.mpr ha) hloc' hdiv'
  have h2 := hL.isSlowlyVarying_integral_div
    (hmeas.comp measurable_inv) (inv_pos.mpr ha) hloc' hdiv'
  refine ⟨(h1.comp tendsto_inv_nhdsGT_zero).congr' ?_,
    (isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp h2).congr ?_⟩
  · filter_upwards [tendsto_inv_nhdsGT_zero.eventually h_eq] with x hxe
    dsimp only [Function.comp_apply] at hxe ⊢
    rw [inv_inv, hxe, inv_inv]
  · filter_upwards [tendsto_inv_nhdsGT_zero.eventually h_eq] with x hxe
    simpa only [inv_inv] using hxe

/-- Karamata's Log-Integral Theorem at $0^+$ (convergent zero-integral case). -/
theorem IsSlowlyVaryingAtZero.tendsto_div_integral_zero_div_and_isSlowlyVaryingAtZero {ℓ : ℝ → ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hmeas : Measurable ℓ) {a : ℝ} (ha : 0 < a)
    (hint : IntegrableOn (fun u ↦ ℓ u / u) (Ioc 0 a) volume) :
    Tendsto (fun x ↦ ℓ x / ∫ u in (0 : ℝ)..x, ℓ u / u) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      IsSlowlyVaryingAtZero (fun x ↦ ∫ u in (0 : ℝ)..x, ℓ u / u) := by
  have hL : IsSlowlyVarying (fun t ↦ ℓ t⁻¹) := isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hℓ
  have hint' : IntegrableOn (fun t ↦ ℓ t⁻¹ / t) (Ioi a⁻¹) volume :=
    ((integrableOn_Ioc_zero_iff_Ioi_inv ha).mp hint).congr_fun
      (fun t ht ↦ by field_simp [((inv_pos.mpr ha).trans ht).ne']) measurableSet_Ioi
  obtain ⟨h1, h2⟩ := hL.tendsto_div_setIntegral_Ioi_div_and_isSlowlyVarying
    (hmeas.comp measurable_inv) (inv_pos.mpr ha) hint'
  have h_eq : ∀ x > (0 : ℝ), ∫ t in Ioi x⁻¹, ℓ t⁻¹ / t = ∫ u in (0 : ℝ)..x, ℓ u / u :=
    fun x hx ↦ by
      rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_zero_eq_Ioi_inv hx]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        field_simp [((inv_pos.mpr hx).trans ht).ne']
  refine ⟨(h1.comp tendsto_inv_nhdsGT_zero).congr'
    (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ by
      dsimp only [Function.comp_apply]; rw [inv_inv, h_eq x hx]),
    (isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp h2).congr
      (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ h_eq x hx)⟩

/-! ### 3. Asymptotic Inverses (Bingham--Goldie--Teugels Theorem 1.5.12) -/

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is an asymptotic inverse of $f$ at $+\infty$ if
$g(x) \to +\infty$ and $f(g(x)) \sim x$ as $x \to +\infty$. -/
def IsAsymptoticInverseAtTop (f g : ℝ → ℝ) : Prop :=
  Tendsto g atTop atTop ∧ (fun x ↦ f (g x)) ~[atTop] id

/-- Characterization of `IsAsymptoticInverseAtTop f g`. -/
@[simp, grind =]
lemma isAsymptoticInverseAtTop_iff {f g : ℝ → ℝ} :
    IsAsymptoticInverseAtTop f g ↔ Tendsto g atTop atTop ∧ (fun x ↦ f (g x)) ~[atTop] id := Iff.rfl

/-- Definitional unfolding of `IsAsymptoticInverseAtTop f g`. -/
lemma isAsymptoticInverseAtTop_def (f g : ℝ → ℝ) :
    IsAsymptoticInverseAtTop f g = (Tendsto g atTop atTop ∧ (fun x ↦ f (g x)) ~[atTop] id) := rfl

/-- Non-vacuity witness for `IsAsymptoticInverseAtTop`. -/
theorem exists_isAsymptoticInverseAtTop : ∃ f g : ℝ → ℝ, IsAsymptoticInverseAtTop f g :=
  ⟨id, id, tendsto_id, IsEquivalent.refl⟩

/-- Non-tautology witness for `IsAsymptoticInverseAtTop`. -/
theorem exists_not_isAsymptoticInverseAtTop : ∃ f g : ℝ → ℝ, ¬ IsAsymptoticInverseAtTop f g := by
  refine ⟨fun _ ↦ 0, id, fun h ↦ ?_⟩
  have h1 := (isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')).mp h.2
  have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 1) :=
    h1.congr fun x ↦ by simp [Pi.div_apply]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h0)

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is an asymptotic inverse of $f$ at $0^+$ if
$g(x) \to 0^+$ and $f(g(x)) \sim x$ as $x \to 0^+$. -/
def IsAsymptoticInverseAtZero (f g : ℝ → ℝ) : Prop :=
  Tendsto g (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧ (fun x ↦ f (g x)) ~[𝓝[>] (0 : ℝ)] id

/-- Characterization of `IsAsymptoticInverseAtZero f g`. -/
@[simp, grind =]
lemma isAsymptoticInverseAtZero_iff {f g : ℝ → ℝ} :
    IsAsymptoticInverseAtZero f g ↔
      Tendsto g (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧ (fun x ↦ f (g x)) ~[𝓝[>] (0 : ℝ)] id := Iff.rfl

/-- Definitional unfolding of `IsAsymptoticInverseAtZero f g`. -/
lemma isAsymptoticInverseAtZero_def (f g : ℝ → ℝ) :
    IsAsymptoticInverseAtZero f g =
      (Tendsto g (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧ (fun x ↦ f (g x)) ~[𝓝[>] (0 : ℝ)] id) := rfl

/-- Non-vacuity witness for `IsAsymptoticInverseAtZero`. -/
theorem exists_isAsymptoticInverseAtZero : ∃ f g : ℝ → ℝ, IsAsymptoticInverseAtZero f g :=
  ⟨id, id, tendsto_id, IsEquivalent.refl⟩

/-- Non-tautology witness for `IsAsymptoticInverseAtZero`. -/
theorem exists_not_isAsymptoticInverseAtZero : ∃ f g : ℝ → ℝ, ¬ IsAsymptoticInverseAtZero f g := by
  refine ⟨fun _ ↦ 0, id, fun h ↦ ?_⟩
  have h1 := (isEquivalent_iff_tendsto_one
    (eventually_mem_nhdsWithin.mono fun _ (hx : 0 < _) ↦ hx.ne')).mp h.2
  have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    h1.congr fun x ↦ by simp [Pi.div_apply]
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Inversion uniqueness at $+\infty$: if $f$ is Borel measurable and regularly varying of nonzero
index $\rho \ne 0$, $g_1, g_2 \to +\infty$, and $f \circ g_1 \sim f \circ g_2$, then
$g_1 \sim g_2$. -/
theorem IsRegularlyVarying.isEquivalent_of_comp_isEquivalent {f g₁ g₂ : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hρ : ρ ≠ 0)
    (hg₁ : Tendsto g₁ atTop atTop) (hg₂ : Tendsto g₂ atTop atTop)
    (hcomp : (fun x ↦ f (g₁ x)) ~[atTop] (fun x ↦ f (g₂ x))) :
    g₁ ~[atTop] g₂ := by
  wlog hρ_pos : 0 < ρ generalizing f ρ
  · exact this hf.inv hmeas.inv (neg_ne_zero.mpr hρ) hcomp.inv
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hρ_pos) hρ))
  have hδ : 0 < ρ / 2 := half_pos hρ_pos
  obtain ⟨A, hA, X, hX, hpos, hpot⟩ := hf.hasPotterBound hmeas (ρ / 2) hδ
  have hratio : Tendsto (fun x ↦ f (g₁ x) / f (g₂ x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hg₂.eventually hf.eventually_ne_zero)).mp hcomp
  let M : ℝ := max 1 ((2 * A) ^ (ρ / 2)⁻¹)
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  have hbdd : ∀ᶠ x in atTop, g₁ x / g₂ x ∈ Icc M⁻¹ M := by
    filter_upwards [hg₁.eventually (eventually_ge_atTop X), hg₂.eventually (eventually_ge_atTop X),
      hratio.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))]
      with x hx₁ hx₂ hr
    have hg₁_pos : 0 < g₁ x := hX.trans_le hx₁
    have hg₂_pos : 0 < g₂ x := hX.trans_le hx₂
    have hfg₁ : 0 < f (g₁ x) := hpos (g₁ x) hx₁
    have hfg₂ : 0 < f (g₂ x) := hpos (g₂ x) hx₂
    have hstep : ∀ {u v : ℝ}, X ≤ u → X ≤ v → u ≤ v → f v / f u ≤ 2 → v / u ≤ M :=
      fun {u v} hu hv huv hfv ↦ by
        have hu0 : 0 < u := hX.trans_le hu
        have hv0 : 0 < v := hX.trans_le hv
        have hp := hpot v hv u hu
        rw [max_rpow_eq_of_le_one (div_pos hu0 hv0) ((div_le_one hv0).mpr huv) hδ,
          mul_assoc, ← Real.rpow_add (div_pos hu0 hv0), show ρ + -(ρ / 2) = ρ / 2 by ring,
          show u / v = (v / u)⁻¹ by field_simp [hu0.ne', hv0.ne'],
          Real.inv_rpow (div_pos hv0 hu0).le] at hp
        have hhalf : (1 / 2 : ℝ) ≤ f u / f v := by
          have : f v ≤ 2 * f u := (div_le_iff₀ (hpos u hu)).mp hfv
          rw [div_le_div_iff₀ two_pos (hpos v hv)]; linarith
        have hvu_pos : 0 < (v / u) ^ (ρ / 2) := Real.rpow_pos_of_pos (div_pos hv0 hu0) (ρ / 2)
        have hvu_pow : (v / u) ^ (ρ / 2) ≤ 2 * A := by
          have h2 := mul_le_mul_of_nonneg_left (hhalf.trans hp) hvu_pos.le
          rw [mul_comm A, ← mul_assoc, mul_inv_cancel₀ hvu_pos.ne', one_mul] at h2
          linarith
        calc v / u = ((v / u) ^ (ρ / 2)) ^ (ρ / 2)⁻¹ := by
              rw [← Real.rpow_mul (div_pos hv0 hu0).le, mul_inv_cancel₀ hδ.ne', Real.rpow_one]
          _ ≤ (2 * A) ^ (ρ / 2)⁻¹ :=
              Real.rpow_le_rpow hvu_pos.le hvu_pow (inv_nonneg.mpr hδ.le)
          _ ≤ M := le_max_right _ _
    rcases le_total (g₁ x) (g₂ x) with hle | hle
    · have h2 : g₂ x / g₁ x ≤ M := hstep hx₁ hx₂ hle (by
        have : (1 / 2) * f (g₂ x) ≤ f (g₁ x) := (le_div_iff₀ hfg₂).mp hr.1
        exact (div_le_iff₀ hfg₁).mpr (by linarith))
      exact ⟨by
          rw [← one_div, div_le_div_iff₀ hM_pos hg₂_pos, one_mul, mul_comm]
          exact (div_le_iff₀ hg₁_pos).mp h2,
        ((div_le_one hg₂_pos).mpr hle).trans hM_ge⟩
    · exact ⟨(inv_le_one_of_one_le₀ hM_ge).trans ((one_le_div hg₂_pos).mpr hle),
        hstep hx₂ hx₁ hle hr.2⟩
  have hdiff : Tendsto (fun x ↦ f (g₁ x) / f (g₂ x) - (g₁ x / g₂ x) ^ ρ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hf.tendstoUniformlyOn_div hmeas (inv_pos.mpr hM_pos) (b := M)) ε hε)
    obtain ⟨Z, hZ⟩ := eventually_atTop.mp
      (hbdd.and <| hg₂.eventually (eventually_ge_atTop (max Y 1)))
    refine ⟨Z, fun x hx ↦ ?_⟩
    obtain ⟨hmem, hg₂_ge⟩ := hZ x hx
    have hg₂_pos : 0 < g₂ x := zero_lt_one.trans_le ((le_max_right _ _).trans hg₂_ge)
    have hstep := hY (g₂ x) ((le_max_left _ _).trans hg₂_ge) (g₁ x / g₂ x) hmem
    rw [div_mul_cancel₀ _ hg₂_pos.ne', Real.dist_eq, abs_sub_comm] at hstep
    simpa only [Real.dist_eq, sub_zero] using hstep
  have hpow : Tendsto (fun x ↦ (g₁ x / g₂ x) ^ ρ) atTop (𝓝 1) := by
    simpa only [sub_zero] using (hratio.sub hdiff).congr fun x ↦ by ring
  refine isEquivalent_of_tendsto_one ?_
  have h1 := hpow.rpow_const (p := ρ⁻¹) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h1
  refine h1.congr' ?_
  filter_upwards [hg₁.eventually (eventually_gt_atTop 0), hg₂.eventually (eventually_gt_atTop 0)]
    with x hx₁ hx₂
  change ((g₁ x / g₂ x) ^ ρ) ^ ρ⁻¹ = g₁ x / g₂ x
  rw [← Real.rpow_mul (div_pos hx₁ hx₂).le, mul_inv_cancel₀ hρ_pos.ne', Real.rpow_one]

/-- Bingham--Goldie--Teugels Theorem 1.5.12 (regular variation of asymptotic inverses at $+\infty$):
if $f$ is Borel measurable and regularly varying of index $\rho > 0$ at $+\infty$, and $g$ is an
asymptotic inverse of $f$ at $+\infty$, then $g$ is regularly varying of index $1 / \rho$ at
$+\infty$. -/
theorem IsRegularlyVarying.isRegularlyVarying_of_comp_isEquivalent_id {f g : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hmeas : Measurable f) (hρ : 0 < ρ)
    (hinv : IsAsymptoticInverseAtTop f g) :
    IsRegularlyVarying g (1 / ρ) := by
  refine ⟨hinv.1.eventually (eventually_gt_atTop 0), fun c hc ↦ ?_⟩
  have hcr_pos : 0 < c ^ (1 / ρ) := Real.rpow_pos_of_pos hc _
  have hcomp₁ : (fun x ↦ f (g (c * x))) ~[atTop] (fun x ↦ c * x) :=
    hinv.2.comp_tendsto (tendsto_id.const_mul_atTop hc)
  have hcomp₂ : (fun x ↦ f (c ^ (1 / ρ) * g x)) ~[atTop] (fun x ↦ c * x) := by
    have h1 : Tendsto (fun x ↦ f (c ^ (1 / ρ) * g x) / f (g x)) atTop (𝓝 c) := by
      have h := (hf.tendsto_div hcr_pos).comp hinv.1
      rwa [← Real.rpow_mul hc.le, one_div_mul_cancel hρ.ne', Real.rpow_one] at h
    have h2 : (fun x ↦ f (c ^ (1 / ρ) * g x)) ~[atTop] (fun x ↦ c * f (g x)) := by
      refine isEquivalent_of_tendsto_one ?_
      have hdiv := h1.div_const c
      rw [div_self hc.ne'] at hdiv
      exact hdiv.congr fun x ↦ by dsimp only [Pi.div_apply]; rw [div_div, mul_comm (f (g x)) c]
    exact h2.trans ((IsEquivalent.refl (u := fun _ ↦ c)).mul hinv.2)
  have heq : (fun x ↦ g (c * x)) ~[atTop] (fun x ↦ c ^ (1 / ρ) * g x) :=
    hf.isEquivalent_of_comp_isEquivalent hmeas hρ.ne'
      (hinv.1.comp (tendsto_id.const_mul_atTop hc)) (hinv.1.const_mul_atTop hcr_pos)
      (hcomp₁.trans hcomp₂.symm)
  have h1 := ((isEquivalent_iff_tendsto_one
    (hinv.1.eventually (eventually_gt_atTop 0) |>.mono fun _ hx ↦
      mul_ne_zero hcr_pos.ne' hx.ne')).mp heq).const_mul (c ^ (1 / ρ))
  rw [mul_one] at h1
  exact h1.congr fun x ↦ by dsimp only [Pi.div_apply]; field_simp [hcr_pos.ne']

/-- Zero-side inversion uniqueness: if $f$ is Borel measurable and regularly varying of index
$\rho \ne 0$ at $0^+$, $g_1, g_2 \to 0^+$, and $f \circ g_1 \sim f \circ g_2$ at $0^+$, then
$g_1 \sim g_2$ at $0^+$. -/
theorem IsRegularlyVaryingAtZero.isEquivalent_of_comp_isEquivalent {f g₁ g₂ : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVaryingAtZero f ρ) (hmeas : Measurable f) (hρ : ρ ≠ 0)
    (hg₁ : Tendsto g₁ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)))
    (hg₂ : Tendsto g₂ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)))
    (hcomp : (fun x ↦ f (g₁ x)) ~[𝓝[>] (0 : ℝ)] (fun x ↦ f (g₂ x))) :
    g₁ ~[𝓝[>] (0 : ℝ)] g₂ := by
  have hF : IsRegularlyVarying (fun t ↦ f t⁻¹) (-ρ) :=
    isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hf
  have hG₁ : Tendsto (fun t ↦ (g₁ t⁻¹)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (hg₁.comp tendsto_inv_atTop_nhdsGT_zero)
  have hG₂ : Tendsto (fun t ↦ (g₂ t⁻¹)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (hg₂.comp tendsto_inv_atTop_nhdsGT_zero)
  have hcomp' : (fun t ↦ f ((g₁ t⁻¹)⁻¹)⁻¹) ~[atTop] (fun t ↦ f ((g₂ t⁻¹)⁻¹)⁻¹) :=
    (hcomp.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).congr_left
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, inv_inv]) |>.congr_right
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, inv_inv])
  have hG := hF.isEquivalent_of_comp_isEquivalent (hmeas.comp measurable_inv) (neg_ne_zero.mpr hρ)
    hG₁ hG₂ hcomp'
  exact (hG.inv.comp_tendsto tendsto_inv_nhdsGT_zero).congr_left
    (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, Pi.inv_apply, inv_inv])
    |>.congr_right
    (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, Pi.inv_apply, inv_inv])

/-- Zero-side Bingham--Goldie--Teugels Theorem 1.5.12: if $f$ is Borel measurable and regularly
varying of index $\rho > 0$ at $0^+$, and $g$ is an asymptotic inverse of $f$ at $0^+$, then $g$
is regularly varying of index $1 / \rho$ at $0^+$. -/
theorem IsRegularlyVaryingAtZero.isRegularlyVaryingAtZero_of_comp_isEquivalent_id {f g : ℝ → ℝ}
    {ρ : ℝ} (hf : IsRegularlyVaryingAtZero f ρ) (hmeas : Measurable f) (hρ : 0 < ρ)
    (hinv : IsAsymptoticInverseAtZero f g) :
    IsRegularlyVaryingAtZero g (1 / ρ) := by
  have hF : IsRegularlyVarying (fun t ↦ (f t⁻¹)⁻¹) ρ := by
    simpa only [neg_neg] using (isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mp hf).inv
  have hG_inv : IsAsymptoticInverseAtTop (fun t ↦ (f t⁻¹)⁻¹) (fun t ↦ (g t⁻¹)⁻¹) := by
    refine ⟨tendsto_inv_nhdsGT_zero.comp (hinv.1.comp tendsto_inv_atTop_nhdsGT_zero), ?_⟩
    exact ((hinv.2.comp_tendsto tendsto_inv_atTop_nhdsGT_zero).inv).congr_left
      (Eventually.of_forall fun _ ↦ by simp only [Function.comp_apply, Pi.inv_apply, inv_inv])
      |>.congr_right (Eventually.of_forall fun _ ↦ by
        simp only [Function.comp_apply, Pi.inv_apply, id_eq, inv_inv])
  have hG_rv := hF.isRegularlyVarying_of_comp_isEquivalent_id (hmeas.comp measurable_inv).inv hρ
    hG_inv
  exact isRegularlyVaryingAtZero_iff_isRegularlyVarying_inv.mpr
    (by simpa only [inv_inv] using hG_rv.inv)

/-- Left-continuous generalized inverse $f^\leftarrow(y) = \inf\{x > 0 : f(x) \ge y\}$ on
$(0, \infty)$. -/
noncomputable def generalizedInverse (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ y ≤ f x}

/-- Definitional unfolding of `generalizedInverse f y`. -/
lemma generalizedInverse_def (f : ℝ → ℝ) (y : ℝ) :
    generalizedInverse f y = sInf {x : ℝ | 0 < x ∧ y ≤ f x} := rfl

/-- Existence of asymptotic inverses at $+\infty$: if $f$ is monotone on $(0, \infty)$ and
regularly varying of index $\rho > 0$ at $+\infty$, then `generalizedInverse f` is an asymptotic
inverse of $f$ at $+\infty$. -/
theorem IsRegularlyVarying.isAsymptoticInverseAtTop_generalizedInverse {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ) (hρ : 0 < ρ) (hmono : MonotoneOn f (Ioi 0)) :
    IsAsymptoticInverseAtTop f (generalizedInverse f) := by
  have h2ρ : (1 : ℝ) < 2 ^ ρ := Real.one_lt_rpow one_lt_two hρ
  let r : ℝ := (1 + 2 ^ ρ) / 2
  have hr_gt : 1 < r := by dsimp only [r]; linarith
  have hr_lt : r < 2 ^ ρ := by dsimp only [r]; linarith
  obtain ⟨X, hX⟩ := eventually_atTop.mp <| (eventually_gt_atTop (0 : ℝ)).and <|
    hf.1.and ((hf.tendsto_div two_pos).eventually (Ioi_mem_nhds hr_lt))
  have hX_pos : 0 < X := (hX X le_rfl).1
  have hfX_pos : 0 < f X := (hX X le_rfl).2.1
  have hpow : ∀ n : ℕ, r ^ n * f X ≤ f ((2 : ℝ) ^ n * X) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hx_ge : X ≤ (2 : ℝ) ^ n * X := by
        nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := n)]
      have hmul : r * f ((2 : ℝ) ^ n * X) ≤ f (2 * ((2 : ℝ) ^ n * X)) :=
        ((lt_div_iff₀ (hX _ hx_ge).2.1).mp (hX _ hx_ge).2.2).le
      calc r ^ (n + 1) * f X = r * (r ^ n * f X) := by ring
        _ ≤ r * f ((2 : ℝ) ^ n * X) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ f (2 * ((2 : ℝ) ^ n * X)) := hmul
        _ = f ((2 : ℝ) ^ (n + 1) * X) := by congr 1; ring
  have hne : ∀ y : ℝ, {x : ℝ | 0 < x ∧ y ≤ f x}.Nonempty := fun y ↦ by
    obtain ⟨n, hn⟩ := eventually_atTop.mp <|
      ((tendsto_pow_atTop_atTop_of_one_lt hr_gt).atTop_mul_const hfX_pos).eventually_ge_atTop y
    exact ⟨(2 : ℝ) ^ n * X, by positivity, (hn n le_rfl).trans (hpow n)⟩
  have hbdd : ∀ y : ℝ, BddBelow {x : ℝ | 0 < x ∧ y ≤ f x} := fun _ ↦ ⟨0, fun _ hx ↦ hx.1.le⟩
  have hg_top : Tendsto (generalizedInverse f) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    refine ⟨f (max M 1) + 1, fun y hy ↦ le_csInf (hne y) fun x hx ↦ ?_⟩
    by_contra hlt
    have : f x ≤ f (max M 1) := hmono hx.1 (zero_lt_one.trans_le (le_max_right M 1))
      ((not_le.mp hlt).le.trans (le_max_left M 1))
    linarith [hx.2]
  refine ⟨hg_top, isEquivalent_of_tendsto_one ?_⟩
  have hinv_lim : Tendsto (fun y ↦ y / f (generalizedInverse f y)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)) (ε / 2) (half_pos hε)
    let η : ℝ := min (1 / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ_pos)
    have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_ltδ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hlow_dist : |(1 - η) ^ ρ - 1| < ε / 2 := by
      simpa only [Real.one_rpow, Real.dist_eq] using hδ (by
        rw [Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
        exact hη_ltδ)
    have hhigh_dist : |(1 + η) ^ ρ - 1| < ε / 2 := by
      simpa only [Real.one_rpow, Real.dist_eq] using hδ (by
        rw [Real.dist_eq]; simp only [add_sub_cancel_left, abs_of_pos hη_pos]; exact hη_ltδ)
    obtain ⟨Y, hY⟩ := eventually_atTop.mp <| (hg_top.eventually (eventually_gt_atTop 0)).and <|
      (hg_top.eventually hf.1).and <|
      (((hf.tendsto_div (sub_pos.mpr hη_lt1)).comp hg_top).eventually
        (Metric.ball_mem_nhds _ (half_pos hε))).and
      (((hf.tendsto_div (by linarith : 0 < 1 + η)).comp hg_top).eventually
        (Metric.ball_mem_nhds _ (half_pos hε)))
    refine ⟨Y, fun y hy ↦ ?_⟩
    obtain ⟨hgy_pos, hfgy_pos, hlow_ev, hhigh_ev⟩ := hY y hy
    have h1 : f ((1 - η) * generalizedInverse f y) ≤ y := by
      by_contra hlt
      have hle : generalizedInverse f y ≤ (1 - η) * generalizedInverse f y :=
        csInf_le (hbdd y) ⟨mul_pos (sub_pos.mpr hη_lt1) hgy_pos, (not_le.mp hlt).le⟩
      nlinarith
    have h2 : y ≤ f ((1 + η) * generalizedInverse f y) := by
      obtain ⟨x, hx, hxl⟩ := (csInf_lt_iff (hbdd y) (hne y)).mp (by nlinarith :
        generalizedInverse f y < (1 + η) * generalizedInverse f y)
      exact hx.2.trans (hmono hx.1 (mul_pos (by linarith) hgy_pos) hxl.le)
    have hr1 := div_le_div_of_nonneg_right h1 hfgy_pos.le
    have hr2 := div_le_div_of_nonneg_right h2 hfgy_pos.le
    dsimp only [Function.comp_apply] at hlow_ev hhigh_ev
    rw [Real.dist_eq] at hlow_ev hhigh_ev ⊢
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp hlow_ev).1, (abs_lt.mp hlow_ev).2,
      (abs_lt.mp hhigh_ev).1, (abs_lt.mp hhigh_ev).2,
      (abs_lt.mp hlow_dist).1, (abs_lt.mp hlow_dist).2,
      (abs_lt.mp hhigh_dist).1, (abs_lt.mp hhigh_dist).2]
  have h := hinv_lim.inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun y ↦ by dsimp only [Pi.div_apply, id_eq]; rw [inv_div]

/-! ### 4. Landau--Karamata Monotone Density Theorem (Bingham--Goldie--Teugels Theorem 1.7.2) -/

private lemma exists_rpow_slope_pair (α c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ s > (1 : ℝ),
      |c * ((r ^ α - 1) / (r - 1)) - c * α| < ε ∧
        |c * ((s ^ α - 1) / (s - 1)) - c * α| < ε := by
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ α) α 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := α) (Or.inl one_ne_zero)
  have hslope : Tendsto (fun r : ℝ ↦ (r ^ α - 1) / (r - 1)) (𝓝[≠] (1 : ℝ)) (𝓝 α) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun r ↦ by simp [slope_def_field]
  have hlim : Tendsto (fun t : ℝ ↦ c * ((t ^ α - 1) / (t - 1))) (𝓝[≠] (1 : ℝ)) (𝓝 (c * α)) :=
    hslope.const_mul c
  have hlt := ((hlim.mono_left (nhdsWithin_mono 1 (s := Iio 1) fun _ ht ↦ ht.ne)).eventually
    (Metric.ball_mem_nhds _ hε) |>.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hgt := ((hlim.mono_left (nhdsWithin_mono 1 (s := Ioi 1) fun _ ht ↦ ht.ne')).eventually
    (Metric.ball_mem_nhds _ hε) |>.and self_mem_nhdsWithin).exists
  obtain ⟨r, hr_ball, hr_Ioo⟩ := hlt
  obtain ⟨s, hs_ball, hs_gt⟩ := hgt
  exact ⟨r, hr_Ioo, s, hs_gt, by simpa [Real.dist_eq] using hr_ball,
    by simpa [Real.dist_eq] using hs_ball⟩

private lemma tendsto_sub_div_of_isEquivalent_atTop {L U : ℝ → ℝ} {c β s : ℝ}
    (hL : IsSlowlyVarying L) (hc : c ≠ 0) (hs : 0 < s)
    (heq : U ~[atTop] (fun x ↦ c * x ^ β * L x)) :
    Tendsto (fun x ↦ (U (s * x) - U x) / (x ^ β * L x)) atTop (𝓝 (c * (s ^ β - 1))) := by
  have hU : Tendsto (fun x ↦ U x / (x ^ β * L x)) atTop (𝓝 c) := by
    have h1 := ((isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero] with x hx hLx
      exact mul_ne_zero (mul_ne_zero hc (Real.rpow_pos_of_pos hx β).ne') hLx)).mp heq).const_mul c
    rw [mul_one] at h1
    exact h1.congr fun x ↦ by dsimp only [Pi.div_apply]; field_simp [hc]
  have hUs : Tendsto (fun x ↦ U (s * x) / (x ^ β * L x)) atTop (𝓝 (c * s ^ β)) := by
    have hmul := (((hU.comp (tendsto_id.const_mul_atTop hs)).mul_const (s ^ β)).mul
      (hL.tendsto_div hs))
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_ne_zero,
      (tendsto_id.const_mul_atTop hs).eventually hL.eventually_ne_zero] with x hx hLx hLsx
    dsimp only [Function.comp_apply, id_eq] at hLsx ⊢
    rw [Real.mul_rpow hs.le hx.le]
    field_simp [(Real.rpow_pos_of_pos hs β).ne', (Real.rpow_pos_of_pos hx β).ne', hLx, hLsx]
  simpa only [mul_sub, mul_one, sub_div] using hUs.sub hU

private lemma tendsto_sub_div_of_isEquivalent_nhdsGT {ℓ U : ℝ → ℝ} {c β s : ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hc : c ≠ 0) (hs : 0 < s)
    (heq : U ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ β * ℓ x)) :
    Tendsto (fun x ↦ (U (s * x) - U x) / (x ^ β * ℓ x)) (𝓝[>] (0 : ℝ)) (𝓝 (c * (s ^ β - 1))) := by
  have hmap : Tendsto (fun x : ℝ ↦ s * x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_const_mul s).tendsto (0 : ℝ)),
      eventually_mem_nhdsWithin.mono fun x hx ↦ mul_pos hs hx⟩
  have hU : Tendsto (fun x ↦ U x / (x ^ β * ℓ x)) (𝓝[>] 0) (𝓝 c) := by
    have h1 := ((isEquivalent_iff_tendsto_one (by
      filter_upwards [self_mem_nhdsWithin, hℓ.eventually_ne_zero] with x (hx : 0 < x) hLx
      exact mul_ne_zero (mul_ne_zero hc (Real.rpow_pos_of_pos hx β).ne') hLx)).mp heq).const_mul c
    rw [mul_one] at h1
    exact h1.congr fun x ↦ by dsimp only [Pi.div_apply]; field_simp [hc]
  have hUs : Tendsto (fun x ↦ U (s * x) / (x ^ β * ℓ x)) (𝓝[>] 0) (𝓝 (c * s ^ β)) := by
    have hmul := (((hU.comp hmap).mul_const (s ^ β)).mul (hℓ.tendsto_div hs))
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hℓ.eventually_ne_zero,
      hmap.eventually hℓ.eventually_ne_zero] with x (hx : 0 < x) hLx hLsx
    dsimp only [Function.comp_apply] at hLsx ⊢
    rw [Real.mul_rpow hs.le hx.le]
    field_simp [(Real.rpow_pos_of_pos hs β).ne', (Real.rpow_pos_of_pos hx β).ne', hLx, hLsx]
  simpa only [mul_sub, mul_one, sub_div] using hUs.sub hU

private lemma isEquivalent_of_integral_squeeze {l : Filter ℝ} {L u U : ℝ → ℝ} {c β : ℝ}
    (hcβ : c * β ≠ 0) (hpos_x : ∀ᶠ x in l, 0 < x) (hpos_L : ∀ᶠ x in l, 0 < L x)
    (hdiff : ∀ s > (0 : ℝ),
      Tendsto (fun x ↦ (U (s * x) - U x) / (x ^ β * L x)) l (𝓝 (c * (s ^ β - 1))))
    (hsqueeze :
      ((∀ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ x in l, U x - U (r * x) ≤ (1 - r) * x * u x) ∧
       (∀ s > (1 : ℝ), ∀ᶠ x in l, (s - 1) * x * u x ≤ U (s * x) - U x)) ∨
      ((∀ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ x in l, (1 - r) * x * u x ≤ U x - U (r * x)) ∧
       (∀ s > (1 : ℝ), ∀ᶠ x in l, U (s * x) - U x ≤ (s - 1) * x * u x))) :
    u ~[l] (fun x ↦ c * β * x ^ (β - 1) * L x) := by
  have hlim : Tendsto (fun x ↦ u x / (x ^ (β - 1) * L x)) l (𝓝 (c * β)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨r, hr, s, hs, hre, hse⟩ := exists_rpow_slope_pair β c hε
    let Ar : ℝ → ℝ := fun x ↦ (U (r * x) - U x) / (x ^ β * L x) / (r - 1)
    let Bs : ℝ → ℝ := fun x ↦ (U (s * x) - U x) / (x ^ β * L x) / (s - 1)
    have hAr : Tendsto Ar l (𝓝 (c * ((r ^ β - 1) / (r - 1)))) := by
      simpa only [mul_div_assoc] using (hdiff r hr.1).div_const (r - 1)
    have hBs : Tendsto Bs l (𝓝 (c * ((s ^ β - 1) / (s - 1)))) := by
      simpa only [mul_div_assoc] using (hdiff s (zero_lt_one.trans hs)).div_const (s - 1)
    have hrew : ∀ {x : ℝ}, 0 < x → 0 < L x →
        Ar x = (U x - U (r * x)) / ((1 - r) * x * (x ^ (β - 1) * L x)) ∧
        Bs x = (U (s * x) - U x) / ((s - 1) * x * (x ^ (β - 1) * L x)) := fun {x} hx0 hLx ↦ by
      have hpow : x ^ (β - 1) * x = x ^ β := by
        rw [Real.rpow_sub hx0, Real.rpow_one, div_mul_cancel₀ _ hx0.ne']
      have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
      have hr1 : r - 1 ≠ 0 := (sub_neg.mpr hr.2).ne
      have hs1 : s - 1 ≠ 0 := (sub_pos.mpr hs).ne'
      have hden : x ^ (β - 1) * L x ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hx0 _) hLx).ne'
      constructor
      · dsimp only [Ar]; rw [← hpow]; field_simp [h1r, hr1, hden, hx0.ne']; ring
      · dsimp only [Bs]; rw [← hpow]; field_simp [hs1, hden, hx0.ne']
    rcases hsqueeze with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · filter_upwards [hpos_x, hpos_L, h1 r hr, h2 s hs,
        hAr.eventually (Ioi_mem_nhds (by linarith [(abs_lt.mp hre).1] :
          c * β - ε < c * ((r ^ β - 1) / (r - 1)))),
        hBs.eventually (Iio_mem_nhds (by linarith [(abs_lt.mp hse).2] :
          c * ((s ^ β - 1) / (s - 1)) < c * β + ε))] with x hx0 hLx hle1 hle2 hAx hBx
      obtain ⟨hAeq, hBeq⟩ := hrew hx0 hLx
      have hden : 0 < x ^ (β - 1) * L x := mul_pos (Real.rpow_pos_of_pos hx0 _) hLx
      have hlow : Ar x ≤ u x / (x ^ (β - 1) * L x) := by
        rw [hAeq, div_le_div_iff₀ (mul_pos (mul_pos (sub_pos.mpr hr.2) hx0) hden) hden]
        nlinarith [mul_le_mul_of_nonneg_right hle1 hden.le]
      have hhigh : u x / (x ^ (β - 1) * L x) ≤ Bs x := by
        rw [hBeq, div_le_div_iff₀ hden (mul_pos (mul_pos (sub_pos.mpr hs) hx0) hden)]
        nlinarith [mul_le_mul_of_nonneg_right hle2 hden.le]
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · filter_upwards [hpos_x, hpos_L, h1 r hr, h2 s hs,
        hBs.eventually (Ioi_mem_nhds (by linarith [(abs_lt.mp hse).1] :
          c * β - ε < c * ((s ^ β - 1) / (s - 1)))),
        hAr.eventually (Iio_mem_nhds (by linarith [(abs_lt.mp hre).2] :
          c * ((r ^ β - 1) / (r - 1)) < c * β + ε))] with x hx0 hLx hle1 hle2 hBx hAx
      obtain ⟨hAeq, hBeq⟩ := hrew hx0 hLx
      have hden : 0 < x ^ (β - 1) * L x := mul_pos (Real.rpow_pos_of_pos hx0 _) hLx
      have hlow : Bs x ≤ u x / (x ^ (β - 1) * L x) := by
        rw [hBeq, div_le_div_iff₀ (mul_pos (mul_pos (sub_pos.mpr hs) hx0) hden) hden]
        nlinarith [mul_le_mul_of_nonneg_right hle2 hden.le]
      have hhigh : u x / (x ^ (β - 1) * L x) ≤ Ar x := by
        rw [hAeq, div_le_div_iff₀ hden (mul_pos (mul_pos (sub_pos.mpr hr.2) hx0) hden)]
        nlinarith [mul_le_mul_of_nonneg_right hle1 hden.le]
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine isEquivalent_of_tendsto_one ?_
  have h1 := hlim.div_const (c * β)
  rw [div_self hcβ] at h1
  exact h1.congr fun x ↦ by dsimp only [Pi.div_apply]; field_simp [hcβ]

/-- Landau--Karamata Monotone Density Theorem at $+\infty$ (Bingham--Goldie--Teugels
Theorem 1.7.2): if $u$ is locally integrable and monotone (or antitone) on $[x_0, \infty)$ and
$\int_{x_0}^x u(t)\,\mathrm{d}t \sim c x^\rho L(x)$ with $c > 0$, $\rho > 0$, and $L$ slowly
varying at $+\infty$, then $u(x) \sim c \rho x^{\rho - 1} L(x)$ as $x \to +\infty$. -/
theorem IsSlowlyVarying.isEquivalent_of_integral_isEquivalent_of_monotone {L u : ℝ → ℝ}
    {x₀ c ρ : ℝ} (hL : IsSlowlyVarying L) (hc : 0 < c) (hρ : 0 < ρ)
    (hmono : MonotoneOn u (Ici x₀) ∨ AntitoneOn u (Ici x₀))
    (hloc : LocallyIntegrableOn u (Ici x₀) volume)
    (heq : (fun x ↦ ∫ t in x₀..x, u t) ~[atTop] (fun x ↦ c * x ^ ρ * L x)) :
    u ~[atTop] (fun x ↦ c * ρ * x ^ (ρ - 1) * L x) := by
  have hint : ∀ {a b : ℝ}, x₀ ≤ a → a ≤ b → IntervalIntegrable u volume a b := fun ha hab ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      hloc.integrableOn_compact_subset (fun t ht ↦ ha.trans ht.1) isCompact_Icc
  refine isEquivalent_of_integral_squeeze (mul_pos hc hρ).ne' (eventually_gt_atTop 0) hL.1
    (fun s hs ↦ tendsto_sub_div_of_isEquivalent_atTop hL hc.ne' hs heq) ?_
  rcases hmono with hm | ha
  · refine Or.inl ⟨fun r hr ↦ ?_, fun s hs ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop (max 1 (max x₀ (x₀ / r)))] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
      have hrx : x₀ ≤ r * x := by
        rw [mul_comm]
        exact (div_le_iff₀ hr.1).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
      have hrx_le : r * x ≤ x := by nlinarith [hr.2]
      have hsub : (∫ t in x₀..x, u t) - (∫ t in x₀..(r * x), u t) = ∫ t in (r * x)..x, u t := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hrx) (hint hrx hrx_le)]
      have hI := intervalIntegral.integral_mono_on hrx_le (hint hrx hrx_le) intervalIntegrable_const
        fun t ht ↦ hm (hrx.trans ht.1) (hrx.trans hrx_le) ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith
    · filter_upwards [eventually_ge_atTop (max 1 x₀)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
      have hxx₀ : x₀ ≤ x := (le_max_right _ _).trans hx
      have hxs : x ≤ s * x := by nlinarith [hs]
      have hsub : (∫ t in x₀..(s * x), u t) - (∫ t in x₀..x, u t) = ∫ t in x..(s * x), u t := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hxx₀) (hint hxx₀ hxs)]
      have hI := intervalIntegral.integral_mono_on hxs intervalIntegrable_const (hint hxx₀ hxs)
        fun t ht ↦ hm hxx₀ (hxx₀.trans ht.1) ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith
  · refine Or.inr ⟨fun r hr ↦ ?_, fun s hs ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop (max 1 (max x₀ (x₀ / r)))] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
      have hrx : x₀ ≤ r * x := by
        rw [mul_comm]
        exact (div_le_iff₀ hr.1).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
      have hrx_le : r * x ≤ x := by nlinarith [hr.2]
      have hsub : (∫ t in x₀..x, u t) - (∫ t in x₀..(r * x), u t) = ∫ t in (r * x)..x, u t := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hrx) (hint hrx hrx_le)]
      have hI := intervalIntegral.integral_mono_on hrx_le intervalIntegrable_const (hint hrx hrx_le)
        fun t ht ↦ ha (hrx.trans ht.1) (hrx.trans hrx_le) ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith
    · filter_upwards [eventually_ge_atTop (max 1 x₀)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
      have hxx₀ : x₀ ≤ x := (le_max_right _ _).trans hx
      have hxs : x ≤ s * x := by nlinarith [hs]
      have hsub : (∫ t in x₀..(s * x), u t) - (∫ t in x₀..x, u t) = ∫ t in x..(s * x), u t := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hxx₀) (hint hxx₀ hxs)]
      have hI := intervalIntegral.integral_mono_on hxs (hint hxx₀ hxs) intervalIntegrable_const
        fun t ht ↦ ha hxx₀ (hxx₀.trans ht.1) ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith

/-- Direct zero-side Landau--Karamata Monotone Density Theorem: if $u$ is integrable on $(0, a]$
and monotone (or antitone) on $(0, a)$ with $\int_0^x u(t)\,\mathrm{d}t \sim c x^\rho \ell(x)$
as $x \to 0^+$ ($c, \rho > 0$, $\ell$ slowly varying at $0^+$), then
$u(x) \sim c \rho x^{\rho - 1} \ell(x)$ as $x \to 0^+$. -/
theorem IsSlowlyVaryingAtZero.isEquivalent_of_integral_zero_isEquivalent_of_monotone
    {ℓ u : ℝ → ℝ} {a c ρ : ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) (ha : 0 < a)
    (hc : 0 < c) (hρ : 0 < ρ)
    (hmono : MonotoneOn u (Ioo 0 a) ∨ AntitoneOn u (Ioo 0 a))
    (hint : IntegrableOn u (Ioc 0 a) volume)
    (heq : (fun x ↦ ∫ t in (0 : ℝ)..x, u t) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ ρ * ℓ x)) :
    u ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * ρ * x ^ (ρ - 1) * ℓ x) := by
  have hi : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ a → IntervalIntegrable u volume p q :=
    fun hp hpq hqa ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mpr <|
      hint.mono_set fun t ht ↦ ⟨hp.trans_lt ht.1, ht.2.trans hqa⟩
  refine isEquivalent_of_integral_squeeze (mul_pos hc hρ).ne' self_mem_nhdsWithin hℓ.1
    (fun s hs ↦ tendsto_sub_div_of_isEquivalent_nhdsGT hℓ hc.ne' hs heq) ?_
  rcases hmono with hm | hanti
  · refine Or.inl ⟨fun r hr ↦ ?_, fun s hs ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT ha] with x hx
      have hrx0 : 0 < r * x := mul_pos hr.1 hx.1
      have hrx_le : r * x ≤ x := by nlinarith [hr.2, hx.1]
      have hsub : (∫ t in (0 : ℝ)..x, u t) - (∫ t in (0 : ℝ)..(r * x), u t) =
          ∫ t in (r * x)..x, u t := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hi le_rfl hrx0.le (hrx_le.trans hx.2.le)) (hi hrx0.le hrx_le hx.2.le)]
      have hI := intervalIntegral.integral_mono_on hrx_le (hi hrx0.le hrx_le hx.2.le)
        intervalIntegrable_const fun t ht ↦ hm ⟨hrx0.trans_le ht.1, ht.2.trans_lt hx.2⟩ hx ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith
    · filter_upwards [Ioo_mem_nhdsGT (div_pos ha (zero_lt_one.trans hs))] with x hx
      have hsxa : s * x < a := by rw [mul_comm]; exact (lt_div_iff₀ (zero_lt_one.trans hs)).mp hx.2
      have hxs : x ≤ s * x := by nlinarith [hs, hx.1]
      have hsub : (∫ t in (0 : ℝ)..(s * x), u t) - (∫ t in (0 : ℝ)..x, u t) =
          ∫ t in x..(s * x), u t := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hi le_rfl hx.1.le (hxs.trans hsxa.le)) (hi hx.1.le hxs hsxa.le)]
      have hI := intervalIntegral.integral_mono_on hxs intervalIntegrable_const
        (hi hx.1.le hxs hsxa.le) fun t ht ↦
          hm ⟨hx.1, hxs.trans_lt hsxa⟩ ⟨hx.1.trans_le ht.1, ht.2.trans_lt hsxa⟩ ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith
  · refine Or.inr ⟨fun r hr ↦ ?_, fun s hs ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT ha] with x hx
      have hrx0 : 0 < r * x := mul_pos hr.1 hx.1
      have hrx_le : r * x ≤ x := by nlinarith [hr.2, hx.1]
      have hsub : (∫ t in (0 : ℝ)..x, u t) - (∫ t in (0 : ℝ)..(r * x), u t) =
          ∫ t in (r * x)..x, u t := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hi le_rfl hrx0.le (hrx_le.trans hx.2.le)) (hi hrx0.le hrx_le hx.2.le)]
      have hI := intervalIntegral.integral_mono_on hrx_le intervalIntegrable_const
        (hi hrx0.le hrx_le hx.2.le) fun t ht ↦
          hanti ⟨hrx0.trans_le ht.1, ht.2.trans_lt hx.2⟩ hx ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith
    · filter_upwards [Ioo_mem_nhdsGT (div_pos ha (zero_lt_one.trans hs))] with x hx
      have hsxa : s * x < a := by rw [mul_comm]; exact (lt_div_iff₀ (zero_lt_one.trans hs)).mp hx.2
      have hxs : x ≤ s * x := by nlinarith [hs, hx.1]
      have hsub : (∫ t in (0 : ℝ)..(s * x), u t) - (∫ t in (0 : ℝ)..x, u t) =
          ∫ t in x..(s * x), u t := by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hi le_rfl hx.1.le (hxs.trans hsxa.le)) (hi hx.1.le hxs hsxa.le)]
      have hI := intervalIntegral.integral_mono_on hxs (hi hx.1.le hxs hsxa.le)
        intervalIntegrable_const fun t ht ↦
          hanti ⟨hx.1, hxs.trans_lt hsxa⟩ ⟨hx.1.trans_le ht.1, ht.2.trans_lt hsxa⟩ ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith

/-- Tail zero-side Landau--Karamata Monotone Density Theorem: if $u$ is antitone and locally
integrable on $(0, a]$ with $\int_x^a u(t)\,\mathrm{d}t \sim c x^{-\rho} \ell(x)$ as $x \to 0^+$
($c, \rho > 0$, $\ell$ slowly varying at $0^+$), then
$u(x) \sim c \rho x^{-\rho - 1} \ell(x)$ as $x \to 0^+$. -/
theorem IsSlowlyVaryingAtZero.isEquivalent_of_integral_tail_isEquivalent_of_antitone
    {ℓ u : ℝ → ℝ} {a c ρ : ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) (ha : 0 < a)
    (hc : 0 < c) (hρ : 0 < ρ) (hanti : AntitoneOn u (Ioc 0 a))
    (hloc : LocallyIntegrableOn u (Ioc 0 a) volume)
    (heq : (fun x ↦ ∫ t in x..a, u t) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ (-ρ) * ℓ x)) :
    u ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * ρ * x ^ (-ρ - 1) * ℓ x) := by
  have hi : ∀ {p q : ℝ}, 0 < p → p ≤ q → q ≤ a → IntervalIntegrable u volume p q :=
    fun hp hpq hqa ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr <|
      hloc.integrableOn_compact_subset (fun t ht ↦ ⟨hp.trans_le ht.1, ht.2.trans hqa⟩) isCompact_Icc
  have heq' : (fun x ↦ -∫ t in x..a, u t) ~[𝓝[>] (0 : ℝ)] (fun x ↦ (-c) * x ^ (-ρ) * ℓ x) := by
    simpa only [neg_mul] using heq.neg
  have h := isEquivalent_of_integral_squeeze (l := 𝓝[>] (0 : ℝ)) (u := u)
    (U := fun x ↦ -∫ t in x..a, u t) (c := -c) (β := -ρ)
    (by rw [neg_mul_neg]; exact (mul_pos hc hρ).ne') self_mem_nhdsWithin hℓ.1
    (fun s hs ↦ tendsto_sub_div_of_isEquivalent_nhdsGT hℓ (neg_ne_zero.mpr hc.ne') hs heq')
    (Or.inr ⟨fun r hr ↦ ?_, fun s hs ↦ ?_⟩)
  · simpa only [neg_mul_neg] using h
  · filter_upwards [Ioo_mem_nhdsGT ha] with x hx
    have hrx0 : 0 < r * x := mul_pos hr.1 hx.1
    have hrx_le : r * x ≤ x := by nlinarith [hr.2, hx.1]
    have hsub : (-∫ t in x..a, u t) - (-∫ t in (r * x)..a, u t) = ∫ t in (r * x)..x, u t := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (hi hrx0 hrx_le hx.2.le)
        (hi hx.1 hx.2.le le_rfl)]
    have hI := intervalIntegral.integral_mono_on hrx_le intervalIntegrable_const
      (hi hrx0 hrx_le hx.2.le) fun t ht ↦
        hanti ⟨hrx0.trans_le ht.1, ht.2.trans hx.2.le⟩ ⟨hx.1, hx.2.le⟩ ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith
  · filter_upwards [Ioo_mem_nhdsGT (div_pos ha (zero_lt_one.trans hs))] with x hx
    have hsxa : s * x ≤ a := by
      rw [mul_comm]; exact ((lt_div_iff₀ (zero_lt_one.trans hs)).mp hx.2).le
    have hxs : x ≤ s * x := by nlinarith [hs, hx.1]
    have hsub : (-∫ t in (s * x)..a, u t) - (-∫ t in x..a, u t) = ∫ t in x..(s * x), u t := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (hi hx.1 hxs hsxa)
        (hi (hx.1.trans_le hxs) hsxa le_rfl)]
    have hI := intervalIntegral.integral_mono_on hxs (hi hx.1 hxs hsxa) intervalIntegrable_const
      fun t ht ↦ hanti ⟨hx.1, hxs.trans hsxa⟩ ⟨hx.1.trans_le ht.1, ht.2.trans hsxa⟩ ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI; linarith

end Asymptotics
