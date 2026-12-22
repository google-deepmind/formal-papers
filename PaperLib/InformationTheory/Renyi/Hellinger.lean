module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Hellinger Integrals, Affinity, Squared Hellinger Distance, and Chi-Square Divergence

Measure-theoretic Hellinger integrals, Hellinger affinity, squared Hellinger distance, and Pearson
chi-square divergence on general measurable spaces, with Hölder inequalities, rigidity
characterizations, total variation bounds, and finite-space formulas.

## Main declarations

* `InformationTheory.hellingerIntegral`, `InformationTheory.ehellingerAffinity`,
  `InformationTheory.ehellingerSq`, `InformationTheory.chiSqDiv`: Hellinger integral
  $H_\alpha(\mu \Vert \nu)$, affinity $H_{1/2}$, squared Hellinger distance $H^2$, and Pearson
  $\chi^2$-divergence.
* `InformationTheory.hellingerIntegral_eq_lintegral_rnDeriv_mul`,
  `InformationTheory.hellingerIntegral_one_sub`: dominating-measure invariance and skew-symmetry
  for $0 < \alpha < 1$.
* `InformationTheory.hellingerIntegral_le_rpow_mul_rpow`,
  `InformationTheory.rpow_mul_rpow_le_hellingerIntegral`: forward and reverse Hölder bounds.
* `InformationTheory.hellingerIntegral_eq_zero_iff`,
  `InformationTheory.hellingerIntegral_zero_eq_one_iff`,
  `InformationTheory.hellingerIntegral_eq_one_iff`: singularity, domination, and equality rigidity.
* `InformationTheory.etvDist_eq_lintegral_rnDeriv`,
  `InformationTheory.two_mul_ehellingerSq_le_etvDist`,
  `InformationTheory.etvDist_sq_le_four_mul_one_sub_ehellingerAffinity_sq`,
  `InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity`,
  `InformationTheory.two_mul_ehellingerSq_eq_ofReal_hellingerSq`,
  `InformationTheory.etvDist_sq_le_eight_mul_ehellingerSq`,
  `InformationTheory.etvDist_sq_le_chiSqDiv`: $L^1$ representation of total variation and sharp
  Le Cam / Kraft / Cauchy–Schwarz bounds.
* `InformationTheory.hellingerIntegral_fintype`: singleton-mass formula on finite spaces.

## References

* Seyyed Ali Hashemi, Marco Mondelli, Arman Fazeli, Alexander Vardy, John Cioffi, et al.,
  *Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar Codes*,
  arXiv:2012.13378 (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Definitions and basic evaluation API -/

section Definitions

variable {X : Type*} [MeasurableSpace X]

/-- The **Hellinger integral** $H_\alpha(\mu \Vert \nu)$ of real order $\alpha \in \mathbb{R}$
between measures $\mu$ and $\nu$, taking values in $[0, \infty]$: $0$ for $\alpha < 0$,
$\nu(\{x \mid 0 < d\mu/d\nu(x)\})$ for $\alpha = 0$, $\int (d\mu/d\nu)^\alpha \, d\nu$ for
$0 < \alpha \le 1$, and $\int (d\mu/d\nu)^\alpha \, d\nu$ if $\mu \ll \nu$ (else $\infty$) for
$\alpha > 1$. -/
noncomputable def hellingerIntegral (α : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  if α < 0 then 0
  else if α = 0 then ν {x | 0 < μ.rnDeriv ν x}
  else if α ≤ 1 then ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν
  else @ite ℝ≥0∞ (μ ≪ ν) (Classical.propDecidable _) (∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) ∞

/-- Definitional unfolding of `hellingerIntegral` for any real order $\alpha$ and measures
$\mu, \nu$. -/
theorem hellingerIntegral_def (α : ℝ) (μ ν : Measure X) :
    hellingerIntegral α μ ν = if α < 0 then 0 else if α = 0 then ν {x | 0 < μ.rnDeriv ν x}
      else if α ≤ 1 then ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν
      else @ite ℝ≥0∞ (μ ≪ ν) (Classical.propDecidable _) (∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) ∞ := (rfl)

/-- For any negative order $\alpha < 0$, the Hellinger integral $H_\alpha(\mu \Vert \nu)$
vanishes. -/
theorem hellingerIntegral_of_neg {α : ℝ} (hα : α < 0) (μ ν : Measure X) :
    hellingerIntegral α μ ν = 0 := by rw [hellingerIntegral_def, ite_eq_left hα]

/-- At order $\alpha = 0$, $H_0(\mu \Vert \nu)$ equals $\nu(\{x \mid 0 < (d\mu/d\nu)(x)\})$. -/
@[simp, grind =]
theorem hellingerIntegral_zero (μ ν : Measure X) :
    hellingerIntegral 0 μ ν = ν {x | 0 < μ.rnDeriv ν x} := by simp [hellingerIntegral_def]

/-- For $0 < \alpha \le 1$, $H_\alpha(\mu \Vert \nu) = \int (d\mu/d\nu)^\alpha \, d\nu$. -/
theorem hellingerIntegral_of_pos_of_le_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (μ ν : Measure X) :
    hellingerIntegral α μ ν = ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν := by
  rw [hellingerIntegral_def, ite_eq_right (not_lt.2 hα₀.le), ite_eq_right hα₀.ne', ite_eq_left hα₁]

/-- At order $\alpha = 1$, $H_1(\mu \Vert \nu) = \int (d\mu/d\nu) \, d\nu$. -/
@[simp, grind =]
theorem hellingerIntegral_one (μ ν : Measure X) :
    hellingerIntegral 1 μ ν = ∫⁻ x, μ.rnDeriv ν x ∂ν := by
  simp [hellingerIntegral_of_pos_of_le_one zero_lt_one le_rfl]

/-- When $\mu \ll \nu$ (with Lebesgue decomposition), $H_1(\mu \Vert \nu) = \mu(X)$. -/
theorem hellingerIntegral_one_of_ac {μ ν : Measure X} [μ.HaveLebesgueDecomposition ν]
    (hμν : μ ≪ ν) :
    hellingerIntegral 1 μ ν = μ Set.univ := by
  rw [hellingerIntegral_one, Measure.lintegral_rnDeriv hμν]

/-- For $\alpha > 1$ and $\mu \ll \nu$,
$H_\alpha(\mu \Vert \nu) = \int (d\mu/d\nu)^\alpha \, d\nu$. -/
theorem hellingerIntegral_of_one_lt_of_ac {α : ℝ} (hα : 1 < α) {μ ν : Measure X} (hμν : μ ≪ ν) :
    hellingerIntegral α μ ν = ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  rw [hellingerIntegral_def, ite_eq_right (not_lt.2 hα₀.le), ite_eq_right hα₀.ne',
    ite_eq_right (not_le.2 hα), ite_eq_left hμν]

/-- For $\alpha > 1$, failure of absolute continuity $\mu \not\ll \nu$ forces
$H_\alpha(\mu \Vert \nu) = \infty$. -/
theorem hellingerIntegral_of_one_lt_of_not_ac {α : ℝ} (hα : 1 < α) {μ ν : Measure X}
    (hμν : ¬ μ ≪ ν) :
    hellingerIntegral α μ ν = ∞ := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  rw [hellingerIntegral_def, ite_eq_right (not_lt.2 hα₀.le), ite_eq_right hα₀.ne',
    ite_eq_right (not_le.2 hα), ite_eq_right hμν]

/-- For $\alpha > 0$ and $\mu \ll \nu$,
$H_\alpha(\mu \Vert \nu) = \int (d\mu/d\nu)^\alpha \, d\nu$. -/
theorem hellingerIntegral_of_pos_of_ac {α : ℝ} (hα : 0 < α) {μ ν : Measure X} (hμν : μ ≪ ν) :
    hellingerIntegral α μ ν = ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν := by
  rcases le_or_gt α 1 with hα₁ | hα₁
  · exact hellingerIntegral_of_pos_of_le_one hα hα₁ μ ν
  · exact hellingerIntegral_of_one_lt_of_ac hα₁ hμν

/-- For a $\sigma$-finite measure $\mu$ and $\alpha \ge 0$,
$H_\alpha(\mu \Vert \mu) = \mu(X)$. -/
@[simp, grind =]
theorem hellingerIntegral_self (μ : Measure X) [SigmaFinite μ] {α : ℝ} (hα : 0 ≤ α) :
    hellingerIntegral α μ μ = μ Set.univ := by
  rcases hα.eq_or_lt with rfl | hα₀
  · rw [hellingerIntegral_zero]
    exact measure_congr ((Measure.rnDeriv_self μ).mono fun _ hx ↦ by simp [hx])
  · rw [hellingerIntegral_of_pos_of_ac hα₀ Measure.AbsolutelyContinuous.rfl]
    exact (lintegral_congr_ae (g := fun _ ↦ (1 : ℝ≥0∞))
      ((Measure.rnDeriv_self μ).mono fun _ hx ↦ by dsimp; simp [hx])).trans (by simp)

/-- The Hellinger integral of the zero measure with respect to $\nu$ vanishes for every real
order $\alpha$. -/
@[simp, grind =]
theorem hellingerIntegral_zero_left {α : ℝ} (ν : Measure X) :
    hellingerIntegral α 0 ν = 0 := by
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · exact hellingerIntegral_of_neg hα 0 ν
  · rw [hellingerIntegral_zero]
    exact (measure_congr (t := (∅ : Set X))
      ((Measure.rnDeriv_zero ν).mono fun _ hx ↦ by simp [hx])).trans measure_empty
  · rw [hellingerIntegral_of_pos_of_ac hα (Measure.AbsolutelyContinuous.zero ν)]
    refine (lintegral_congr_ae (g := 0)
      ((Measure.rnDeriv_zero ν).mono fun _ hx ↦ ?_)).trans lintegral_zero
    dsimp; simp [hx, ENNReal.zero_rpow_of_pos hα]

/-- The **Hellinger affinity** (or Bhattacharyya coefficient) $H_{1/2}(\mu \Vert \nu)$. -/
noncomputable def ehellingerAffinity (μ ν : Measure X) : ℝ≥0∞ := hellingerIntegral (1 / 2) μ ν

/-- Definitional unfolding of `ehellingerAffinity` as `hellingerIntegral (1 / 2) μ ν`. -/
theorem ehellingerAffinity_def (μ ν : Measure X) :
    ehellingerAffinity μ ν = hellingerIntegral (1 / 2) μ ν := (rfl)

/-- For a $\sigma$-finite measure $\mu$, the self-affinity `ehellingerAffinity μ μ` equals
$\mu(X)$. -/
@[simp, grind =]
theorem ehellingerAffinity_self (μ : Measure X) [SigmaFinite μ] :
    ehellingerAffinity μ μ = μ Set.univ := hellingerIntegral_self μ (by positivity)

/-- The **squared Hellinger distance**
$H^2(\mu, \nu) = \frac{1}{2} \int (\sqrt{d\mu / d(\mu + \nu)} - \sqrt{d\nu / d(\mu + \nu)})^2
\, d(\mu + \nu)$. -/
noncomputable def ehellingerSq (μ ν : Measure X) : ℝ≥0∞ :=
  2⁻¹ * ∫⁻ x, ENNReal.ofReal
    ((Real.sqrt (μ.rnDeriv (μ + ν) x).toReal -
      Real.sqrt (ν.rnDeriv (μ + ν) x).toReal) ^ 2) ∂(μ + ν)

/-- Definitional unfolding of the squared Hellinger distance `ehellingerSq` for measures
$\mu, \nu$. -/
theorem ehellingerSq_def (μ ν : Measure X) :
    ehellingerSq μ ν =
      2⁻¹ * ∫⁻ x, ENNReal.ofReal
        ((Real.sqrt (μ.rnDeriv (μ + ν) x).toReal -
          Real.sqrt (ν.rnDeriv (μ + ν) x).toReal) ^ 2) ∂(μ + ν) := (rfl)

/-- The squared Hellinger distance from any measure $\mu$ to itself vanishes. -/
@[simp, grind =]
theorem ehellingerSq_self (μ : Measure X) : ehellingerSq μ μ = 0 := by simp [ehellingerSq_def]

/-- Symmetry of the squared Hellinger distance. -/
theorem ehellingerSq_comm (μ ν : Measure X) : ehellingerSq μ ν = ehellingerSq ν μ := by
  rw [ehellingerSq_def, ehellingerSq_def, add_comm ν μ]; congr 2; ext x; congr 1; ring


end Definitions

/-! ### Density evaluation, dominating-measure invariance, and skew-symmetry -/

section DominatingAndSymmetry

variable {X : Type*} [MeasurableSpace X]

/-- For $\alpha > 0$ and any $\nu$-almost-everywhere measurable density $f : X \to [0, \infty]$,
the Hellinger integral of $\nu.\mathrm{withDensity}(f)$ with respect to a $\sigma$-finite measure
$\nu$ is $\int f^\alpha \, d\nu$. -/
theorem hellingerIntegral_withDensity {ν : Measure X} [SigmaFinite ν] {f : X → ℝ≥0∞}
    (hf : AEMeasurable f ν) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α (ν.withDensity f) ν = ∫⁻ x, f x ^ α ∂ν := by
  rw [hellingerIntegral_of_pos_of_ac hα (withDensity_absolutelyContinuous ν f)]
  exact lintegral_congr_ae ((Measure.rnDeriv_withDensity₀ ν hf).mono fun _ hx ↦ by dsimp; rw [hx])

/-- **Dominating-measure invariance of the Hellinger integral**: for $\sigma$-finite measures
$\mu, \nu, \rho$ with $\nu \ll \rho$ and $0 < \alpha < 1$,
$H_\alpha(\mu \Vert \nu) = \int (d\mu/d\rho)^\alpha (d\nu/d\rho)^{1-\alpha} \, d\rho$. -/
theorem hellingerIntegral_eq_lintegral_rnDeriv_mul {μ ν ρ : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] (hνρ : ν ≪ ρ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    hellingerIntegral α μ ν = ∫⁻ x, μ.rnDeriv ρ x ^ α * ν.rnDeriv ρ x ^ (1 - α) ∂ρ := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  rw [hellingerIntegral_of_pos_of_le_one hα₀ hα₁.le,
    ← lintegral_rnDeriv_mul hνρ ((Measure.measurable_rnDeriv μ ν).pow_const α).aemeasurable]
  let hs := Measure.mutuallySingular_singularPart μ ν
  have hdecomp : μ.rnDeriv ρ =ᵐ[ρ]
      (μ.singularPart ν).rnDeriv ρ + (ν.withDensity (μ.rnDeriv ν)).rnDeriv ρ := by
    conv_lhs => rw [μ.haveLebesgueDecomposition_add ν]
    exact Measure.rnDeriv_add' (μ.singularPart ν) (ν.withDensity (μ.rnDeriv ν)) ρ
  have hwd := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hνρ
    (Measure.measurable_rnDeriv μ ν).aemeasurable
  refine lintegral_congr_ae ?_
  filter_upwards [hdecomp, hwd,
    Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := ρ) hs.measure_nullSet,
    Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := ρ) hs.measure_compl_nullSet,
    Measure.rnDeriv_ne_top ν ρ] with x hx_dec hx_wd hx_sing hx_compl hx_top
  rcases eq_or_ne (ν.rnDeriv ρ x) 0 with hν0 | hν0
  · simp [hν0, ENNReal.zero_rpow_of_pos h1α]
  · have hxS : x ∈ hs.nullSet := by by_contra hxSc; exact hν0 (hx_compl hxSc)
    have hμx : μ.rnDeriv ρ x = μ.rnDeriv ν x * ν.rnDeriv ρ x := by
      rw [hx_dec, Pi.add_apply, hx_sing hxS, zero_add, hx_wd]
    rw [hμx, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, mul_assoc,
      ← ENNReal.rpow_add _ _ hν0 hx_top, add_sub_cancel, ENNReal.rpow_one, mul_comm]

/-- **Skew-symmetry of Hellinger integrals**: for $\sigma$-finite measures $\mu, \nu$ and
$0 < \alpha < 1$, $H_{1-\alpha}(\mu \Vert \nu) = H_\alpha(\nu \Vert \mu)$. -/
theorem hellingerIntegral_one_sub {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    hellingerIntegral (1 - α) μ ν = hellingerIntegral α ν μ := by
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul (ρ := μ + ν)
      (Measure.AbsolutelyContinuous.rfl.add_right' μ) (sub_pos.2 hα₁) (sub_lt_self 1 hα₀),
    hellingerIntegral_eq_lintegral_rnDeriv_mul (ρ := μ + ν)
      (Measure.AbsolutelyContinuous.rfl.add_right ν) hα₀ hα₁]
  exact lintegral_congr fun _ ↦ by rw [sub_sub_cancel, mul_comm]

/-- Symmetry of the Hellinger affinity for $\sigma$-finite measures. -/
theorem ehellingerAffinity_comm {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] :
    ehellingerAffinity μ ν = ehellingerAffinity ν μ := by
  have h : (1 / 2 : ℝ) = 1 - 1 / 2 := by ring
  rw [ehellingerAffinity_def, ehellingerAffinity_def]; conv_lhs => rw [h]
  exact hellingerIntegral_one_sub (by norm_num) (by norm_num)

end DominatingAndSymmetry

/-! ### Hölder bounds and rigidity characterizations -/

section HolderAndRigidity

variable {X : Type*} [MeasurableSpace X]

/-- **Hölder upper bound for Hellinger integrals ($0 < \alpha < 1$)**: for $\sigma$-finite measures
$\mu, \nu$, $H_\alpha(\mu \Vert \nu) \le \mu(X)^\alpha \nu(X)^{1-\alpha}$. -/
theorem hellingerIntegral_le_rpow_mul_rpow {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    hellingerIntegral α μ ν ≤ μ Set.univ ^ α * ν Set.univ ^ (1 - α) := by
  have hμ_ac : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν_ac : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hν_ac hα₀ hα₁,
    ← Measure.lintegral_rnDeriv hμ_ac, ← Measure.lintegral_rnDeriv hν_ac]
  exact ENNReal.lintegral_mul_norm_pow_le
    (Measure.measurable_rnDeriv μ (μ + ν)).aemeasurable
    (Measure.measurable_rnDeriv ν (μ + ν)).aemeasurable
    hα₀.le (sub_pos.2 hα₁).le (add_sub_cancel α 1)

/-- For probability measures $\mu, \nu$ and $\alpha \le 1$, $H_\alpha(\mu \Vert \nu) \le 1$. -/
theorem hellingerIntegral_le_one {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hα : α ≤ 1) :
    hellingerIntegral α μ ν ≤ 1 := by
  rcases lt_trichotomy α 0 with hα₀ | rfl | hα₀
  · simp [hellingerIntegral_of_neg hα₀]
  · rw [hellingerIntegral_zero]; exact prob_le_one
  · rcases hα.eq_or_lt with rfl | hα₁
    · rw [hellingerIntegral_one]; exact Measure.lintegral_rnDeriv_le.trans_eq measure_univ
    · exact (hellingerIntegral_le_rpow_mul_rpow hα₀ hα₁).trans_eq (by simp)

/-- **Reverse Hölder lower bound for Hellinger integrals ($\alpha > 1$)**: for $\sigma$-finite
measures $\mu, \nu$, $\mu(X)^\alpha \nu(X)^{1-\alpha} \le H_\alpha(\mu \Vert \nu)$. -/
theorem rpow_mul_rpow_le_hellingerIntegral {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {α : ℝ} (hα : 1 < α) :
    μ Set.univ ^ α * ν Set.univ ^ (1 - α) ≤ hellingerIntegral α μ ν := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  by_cases hμν : μ ≪ ν
  swap
  · rw [hellingerIntegral_of_one_lt_of_not_ac hα hμν]; exact le_top
  rcases eq_or_ne (ν Set.univ) 0 with hν0 | hν0
  · obtain rfl : ν = 0 := Measure.measure_univ_eq_zero.1 hν0
    obtain rfl : μ = 0 := Measure.absolutelyContinuous_zero_iff.1 hμν
    simp [ENNReal.zero_rpow_of_pos hα₀]
  rcases eq_or_ne (ν Set.univ) ∞ with hνtop | hνtop
  · simp [hνtop, ENNReal.top_rpow_of_neg (sub_lt_zero.2 hα)]
  rw [hellingerIntegral_of_one_lt_of_ac hα hμν]
  have h_holder : μ Set.univ ≤
      (∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) ^ α⁻¹ * ν Set.univ ^ (1 - α⁻¹) := by
    rw [← Measure.lintegral_rnDeriv hμν, lintegral_congr fun x ↦ show μ.rnDeriv ν x =
      (μ.rnDeriv ν x ^ α) ^ α⁻¹ * (1 : ℝ≥0∞) ^ (1 - α⁻¹) by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', ENNReal.rpow_one, ENNReal.one_rpow,
          mul_one]]
    exact (ENNReal.lintegral_mul_norm_pow_le
      ((Measure.measurable_rnDeriv μ ν).pow_const α).aemeasurable aemeasurable_const
      (inv_nonneg.2 hα₀.le) (sub_nonneg.2 (inv_le_one_of_one_le₀ hα.le))
      (add_sub_cancel α⁻¹ 1)).trans_eq (by simp)
  have h_pow : μ Set.univ ^ α ≤ (∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) * ν Set.univ ^ (α - 1) := by
    refine (ENNReal.rpow_le_rpow h_holder hα₀.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hα₀.ne', ENNReal.rpow_one]
    congr 2; field_simp [hα₀.ne']
  calc
    μ Set.univ ^ α * ν Set.univ ^ (1 - α) ≤
        ((∫⁻ x, μ.rnDeriv ν x ^ α ∂ν) * ν Set.univ ^ (α - 1)) * ν Set.univ ^ (1 - α) := by gcongr
    _ = ∫⁻ x, μ.rnDeriv ν x ^ α ∂ν := by
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hν0 hνtop, sub_add_sub_cancel, sub_self,
        ENNReal.rpow_zero, mul_one]

/-- For probability measures $\mu, \nu$ and $\alpha > 1$, $1 \le H_\alpha(\mu \Vert \nu)$. -/
theorem one_le_hellingerIntegral {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) :
    1 ≤ hellingerIntegral α μ ν := by
  simpa using rpow_mul_rpow_le_hellingerIntegral (μ := μ) (ν := ν) hα

/-- **Singularity characterization**: for $\sigma$-finite measures $\mu, \nu$ and
$0 \le \alpha \le 1$, $H_\alpha(\mu \Vert \nu) = 0$ if and only if $\mu \perp \nu$. -/
theorem hellingerIntegral_eq_zero_iff {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    hellingerIntegral α μ ν = 0 ↔ μ ⟂ₘ ν := by
  rcases hα₀.eq_or_lt with rfl | hα₀
  · rw [hellingerIntegral_zero, ← Measure.rnDeriv_eq_zero μ ν]
    change ν {x | 0 < μ.rnDeriv ν x} = 0 ↔ ∀ᵐ x ∂ν, μ.rnDeriv ν x = 0
    rw [ae_iff]
    have hset : {x | 0 < μ.rnDeriv ν x} = {x | ¬ μ.rnDeriv ν x = 0} := by
      ext x; simp [pos_iff_ne_zero]
    rw [hset]
  · rw [hellingerIntegral_of_pos_of_le_one hα₀ hα₁,
      lintegral_eq_zero_iff ((Measure.measurable_rnDeriv μ ν).pow_const α),
      ← Measure.rnDeriv_eq_zero μ ν]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.rpow_eq_zero_iff, hα₀, not_lt.2 hα₀.le]

/-- **Order-zero domination characterization**: for probability measures $\mu, \nu$,
$H_0(\mu \Vert \nu) = 1$ if and only if $\nu \ll \mu$. -/
theorem hellingerIntegral_zero_eq_one_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerIntegral 0 μ ν = 1 ↔ ν ≪ μ := by
  rw [hellingerIntegral_zero]
  let Z : Set X := {x | μ.rnDeriv ν x = 0}
  have hZ : MeasurableSet Z :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv μ ν) measurable_const
  have hZcompl : {x | 0 < μ.rnDeriv ν x} = Zᶜ := by ext x; simp [Z, pos_iff_ne_zero]
  have hcompl_eq_one : ν Zᶜ = 1 ↔ ν Z = 0 := by
    have hadd : ν Z + ν Zᶜ = 1 := by simpa using measure_add_measure_compl (μ := ν) hZ
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ by rw [h0, zero_add] at hadd; exact hadd⟩
    have h1' : ν Z + 1 = 0 + 1 := (congrArg (ν Z + ·) h1.symm).trans (by rw [hadd, zero_add])
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 h1'
  rw [hZcompl, hcompl_eq_one]
  refine ⟨fun hνZ ↦ Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_, fun hνμ ↦ ?_⟩
  · have hwdA : ∫⁻ x in A, μ.rnDeriv ν x ∂ν = 0 :=
      le_antisymm ((Measure.setLIntegral_rnDeriv_le A).trans_eq hμA) zero_le
    rw [setLIntegral_eq_zero_iff hA (Measure.measurable_rnDeriv μ ν), ae_iff] at hwdA
    have hsub : A ⊆ (A ∩ Z) ∪ {x | ¬(x ∈ A → μ.rnDeriv ν x = 0)} := fun x hxA ↦
      if hxZ : x ∈ Z then Or.inl ⟨hxA, hxZ⟩ else Or.inr fun h ↦ hxZ (h hxA)
    rw [← nonpos_iff_eq_zero]
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
      ((add_le_add (measure_mono inter_subset_right) hwdA.le).trans_eq (by simp [hνZ]))
  · obtain ⟨T, _, hμT, hνTc⟩ := Measure.mutuallySingular_singularPart μ ν
    have hwdZ : ν.withDensity (μ.rnDeriv ν) Z = 0 := by
      rw [withDensity_apply _ hZ, setLIntegral_eq_zero_iff hZ (Measure.measurable_rnDeriv μ ν)]
      exact Filter.Eventually.of_forall fun _ hx ↦ hx
    have hμZT : μ (Z ∩ T) = 0 := by
      conv_lhs => rw [μ.haveLebesgueDecomposition_add ν]
      rw [_root_.add_apply, add_eq_zero]
      exact ⟨measure_mono_null inter_subset_right hμT, measure_mono_null inter_subset_left hwdZ⟩
    rw [← inter_union_compl Z T]
    exact measure_union_null (hνμ hμZT) (measure_mono_null inter_subset_right hνTc)

/-- **Equality rigidity for Hellinger integrals**: for probability measures $\mu, \nu$ and
$\alpha > 0$ with $\alpha \ne 1$, $H_\alpha(\mu \Vert \nu) = 1$ if and only if $\mu = \nu$. -/
theorem hellingerIntegral_eq_one_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    hellingerIntegral α μ ν = 1 ↔ μ = ν := by
  refine ⟨fun h1 ↦ ?_, fun h ↦ by subst h; simp [hellingerIntegral_self μ hα₀.le]⟩
  rcases hα₁.lt_or_gt with hlt | hgt
  · have hμ_ac : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
    have hν_ac : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
    have h1α : 0 < 1 - α := sub_pos.2 hlt
    have hpq : (α⁻¹).HolderConjugate ((1 - α)⁻¹) :=
      Real.holderConjugate_iff.2 ⟨(one_lt_inv₀ hα₀).2 hlt, by simp [add_sub_cancel]⟩
    let f : X → ℝ≥0∞ := fun x ↦ μ.rnDeriv (μ + ν) x ^ α
    let g : X → ℝ≥0∞ := fun x ↦ ν.rnDeriv (μ + ν) x ^ (1 - α)
    have hf_norm : ∫⁻ x, f x ^ α⁻¹ ∂(μ + ν) = 1 := by
      have hf_pow : (fun x ↦ f x ^ α⁻¹) = μ.rnDeriv (μ + ν) := by
        ext x; simp [f, ← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne']
      rw [hf_pow, Measure.lintegral_rnDeriv hμ_ac, measure_univ]
    have hg_norm : ∫⁻ x, g x ^ (1 - α)⁻¹ ∂(μ + ν) = 1 := by
      have hg_pow : (fun x ↦ g x ^ (1 - α)⁻¹) = ν.rnDeriv (μ + ν) := by
        ext x; simp [g, ← ENNReal.rpow_mul, mul_inv_cancel₀ h1α.ne']
      rw [hg_pow, Measure.lintegral_rnDeriv hν_ac, measure_univ]
    rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hν_ac hα₀ hlt] at h1
    have hae := (ENNReal.lintegral_mul_eq_one_iff_of_lintegral_rpow_eq_one hpq
      ((Measure.measurable_rnDeriv μ (μ + ν)).pow_const α).aemeasurable
      ((Measure.measurable_rnDeriv ν (μ + ν)).pow_const (1 - α)).aemeasurable
      hf_norm hg_norm).1 h1
    have hrn : μ.rnDeriv (μ + ν) =ᵐ[μ + ν] ν.rnDeriv (μ + ν) :=
      hae.mono fun _ hx ↦ by
        simpa [f, g, ← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne', mul_inv_cancel₀ h1α.ne'] using hx
    exact (Measure.withDensity_rnDeriv_eq μ (μ + ν) hμ_ac).symm.trans
      ((withDensity_congr_ae hrn).trans (Measure.withDensity_rnDeriv_eq ν (μ + ν) hν_ac))
  · have hμν : μ ≪ ν := by
      by_contra hnot
      exact ENNReal.top_ne_one (hellingerIntegral_of_one_lt_of_not_ac hgt hnot ▸ h1)
    rw [hellingerIntegral_of_one_lt_of_ac hgt hμν] at h1
    have hpq : α.HolderConjugate ((1 - α⁻¹)⁻¹) :=
      Real.holderConjugate_iff.2 ⟨hgt, by simp [add_sub_cancel]⟩
    have hg_norm : ∫⁻ x, (1 : X → ℝ≥0∞) x ^ (1 - α⁻¹)⁻¹ ∂ν = 1 := by simp
    have hmul : ∫⁻ x, (μ.rnDeriv ν * (1 : X → ℝ≥0∞)) x ∂ν = 1 := by
      simpa using (Measure.lintegral_rnDeriv hμν).trans measure_univ
    have hae := (ENNReal.lintegral_mul_eq_one_iff_of_lintegral_rpow_eq_one hpq
      (Measure.measurable_rnDeriv μ ν).aemeasurable
      (aemeasurable_const : AEMeasurable (1 : X → ℝ≥0∞) ν) h1 hg_norm).1 hmul
    refine (Measure.rnDeriv_eq_one_iff_eq hμν).1 (hae.mono fun x hx ↦ ?_)
    have hx' := congrArg (fun z : ℝ≥0∞ ↦ z ^ α⁻¹) hx
    simpa [← ENNReal.rpow_mul, mul_inv_cancel₀ hα₀.ne'] using hx'

end HolderAndRigidity

/-! ### Squared Hellinger distance, chi-square divergence, and total variation bounds -/

section TVAndChiSqBounds

variable {X : Type*} [MeasurableSpace X]

private lemma ofReal_sqrt_toReal_eq_rpow_half {z : ℝ≥0∞} (hz : z ≠ ∞) :
    ENNReal.ofReal (Real.sqrt z.toReal) = z ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal hz]

private lemma ennreal_one_sub_mul_one_add {a : ℝ≥0∞} (ha : a ≤ 1) :
    (1 - a) * (1 + a) = 1 - a ^ 2 := by
  have ha_top : a ^ 2 ≠ ∞ := by
    rw [sq]
    exact ENNReal.mul_ne_top (ha.trans_lt ENNReal.one_lt_top).ne
      (ha.trans_lt ENNReal.one_lt_top).ne
  refine ENNReal.eq_sub_of_add_eq ha_top ?_
  calc
    (1 - a) * (1 + a) + a ^ 2 = (1 - a) + ((1 - a) + a) * a := by ring
    _ = (1 - a) + 1 * a := by congr 2; exact tsub_add_cancel_of_le ha
    _ = 1 := by rw [one_mul, tsub_add_cancel_of_le ha]

private lemma measure_le_add_setLIntegral_posPart_of_ac {μ ν ρ : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (hμρ : μ ≪ ρ) (hνρ : ν ≪ ρ) {A : Set X} (hA : MeasurableSet A) :
    μ A ≤ ν A + ∫⁻ x in {x | (ν.rnDeriv ρ x).toReal ≤ (μ.rnDeriv ρ x).toReal},
      ENNReal.ofReal ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) ∂ρ := by
  let p : X → ℝ := fun x ↦ (μ.rnDeriv ρ x).toReal
  let q : X → ℝ := fun x ↦ (ν.rnDeriv ρ x).toReal
  let P : Set X := {x | q x ≤ p x}
  have hP : MeasurableSet P :=
    measurableSet_le (Measure.measurable_rnDeriv ν ρ).ennreal_toReal
      (Measure.measurable_rnDeriv μ ρ).ennreal_toReal
  rw [← Measure.setLIntegral_rnDeriv' hμρ hA, ← Measure.setLIntegral_rnDeriv' hνρ hA]
  have hae : ∀ᵐ x ∂ρ.restrict A,
      μ.rnDeriv ρ x ≤ ν.rnDeriv ρ x + P.indicator (fun x ↦ ENNReal.ofReal (p x - q x)) x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top μ ρ, Measure.rnDeriv_ne_top ν ρ] with x hμx hνx
    by_cases hxP : x ∈ P
    · rw [indicator_of_mem hxP, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hμx, ENNReal.ofReal_toReal hνx, add_comm]
      exact le_tsub_add
    · rw [indicator_of_notMem hxP, add_zero, ← ENNReal.ofReal_toReal hμx,
        ← ENNReal.ofReal_toReal hνx]
      exact ENNReal.ofReal_le_ofReal (not_le.1 hxP).le
  calc
    ∫⁻ x in A, μ.rnDeriv ρ x ∂ρ
      ≤ (∫⁻ x in A, ν.rnDeriv ρ x ∂ρ) +
          ∫⁻ x in A, P.indicator (fun x ↦ ENNReal.ofReal (p x - q x)) x ∂ρ :=
        (lintegral_mono_ae hae).trans_eq (lintegral_add_left (Measure.measurable_rnDeriv ν ρ) _)
    _ ≤ (∫⁻ x in A, ν.rnDeriv ρ x ∂ρ) + ∫⁻ x in P, ENNReal.ofReal (p x - q x) ∂ρ :=
        add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator hP _))

private lemma etvDist_le_lintegral_abs_sub_of_ac {μ ν ρ : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ]
    (hμρ : μ ≪ ρ) (hνρ : ν ≪ ρ) :
    etvDist μ ν ≤ ∫⁻ x, ENNReal.ofReal
      |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| ∂ρ := by
  let p : X → ℝ := fun x ↦ (μ.rnDeriv ρ x).toReal
  let q : X → ℝ := fun x ↦ (ν.rnDeriv ρ x).toReal
  let P : Set X := {x | q x ≤ p x}
  let Q : Set X := {x | p x ≤ q x}
  have hP : MeasurableSet P :=
    measurableSet_le (Measure.measurable_rnDeriv ν ρ).ennreal_toReal
      (Measure.measurable_rnDeriv μ ρ).ennreal_toReal
  have hQ_eq : ∫⁻ x in Q, ENNReal.ofReal (q x - p x) ∂ρ =
      ∫⁻ x in Pᶜ, ENNReal.ofReal (q x - p x) ∂ρ := by
    rw [← lintegral_indicator (measurableSet_le (Measure.measurable_rnDeriv μ ρ).ennreal_toReal
      (Measure.measurable_rnDeriv ν ρ).ennreal_toReal), ← lintegral_indicator hP.compl]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxP : q x ≤ p x
    · have hxPc : x ∉ Pᶜ := fun h ↦ h hxP
      by_cases hxQ : p x ≤ q x
      · rw [indicator_of_mem (show x ∈ Q from hxQ), indicator_of_notMem hxPc,
          le_antisymm hxP hxQ, sub_self, ENNReal.ofReal_zero]
      · rw [indicator_of_notMem (show x ∉ Q from hxQ), indicator_of_notMem hxPc]
    · rw [indicator_of_mem (show x ∈ Q from (not_le.1 hxP).le),
        indicator_of_mem (show x ∈ Pᶜ from hxP)]
  refine (etvDist_le_of_forall_le_add
    (fun A hA ↦ measure_le_add_setLIntegral_posPart_of_ac hμρ hνρ hA)
    (fun A hA ↦ hQ_eq ▸ measure_le_add_setLIntegral_posPart_of_ac hνρ hμρ hA)).trans_eq ?_
  rw [← lintegral_add_compl (fun x ↦ ENNReal.ofReal |p x - q x|) hP]
  congr 1
  · exact setLIntegral_congr_fun hP fun x hx ↦ by rw [abs_of_nonneg (sub_nonneg.2 hx)]
  · exact setLIntegral_congr_fun hP.compl fun x hx ↦ by
      rw [abs_of_neg (sub_neg.2 (not_le.1 hx)), neg_sub]

/-- Identity $H^2(\mu, \nu) + H_{1/2}(\mu \Vert \nu) = 1$ for probability measures $\mu, \nu$. -/
theorem ehellingerSq_add_ehellingerAffinity {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ehellingerSq μ ν + ehellingerAffinity μ ν = 1 := by
  let ρ := μ + ν
  have hμ_ac : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν_ac : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  rw [ehellingerSq_def, ehellingerAffinity_def,
    hellingerIntegral_eq_lintegral_rnDeriv_mul (α := 1 / 2) hν_ac (by norm_num) (by norm_num)]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h12]
  set I := ∫⁻ x, ENNReal.ofReal
    ((Real.sqrt (μ.rnDeriv ρ x).toReal - Real.sqrt (ν.rnDeriv ρ x).toReal) ^ 2) ∂ρ
  set J := ∫⁻ x, μ.rnDeriv ρ x ^ (1 / 2 : ℝ) * ν.rnDeriv ρ x ^ (1 / 2 : ℝ) ∂ρ
  have h2J : 2 * J = ∫⁻ x, 2 * (μ.rnDeriv ρ x ^ (1 / 2 : ℝ) * ν.rnDeriv ρ x ^ (1 / 2 : ℝ)) ∂ρ :=
    (lintegral_const_mul 2
      (f := fun x ↦ μ.rnDeriv ρ x ^ (1 / 2 : ℝ) * ν.rnDeriv ρ x ^ (1 / 2 : ℝ))
      (by fun_prop)).symm
  have hsum : I + 2 * J = 2 := by
    rw [h2J, ← lintegral_add_left (by fun_prop)]
    refine (lintegral_congr_ae (g := fun x ↦ μ.rnDeriv ρ x + ν.rnDeriv ρ x) ?_).trans ?_
    · filter_upwards [Measure.rnDeriv_ne_top μ ρ, Measure.rnDeriv_ne_top ν ρ] with x hμx hνx
      set p := (μ.rnDeriv ρ x).toReal; set q := (ν.rnDeriv ρ x).toReal
      have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
      rw [← ofReal_sqrt_toReal_eq_rpow_half hμx, ← ofReal_sqrt_toReal_eq_rpow_half hνx,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg p), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q))),
        ← ENNReal.ofReal_toReal hμx, ← ENNReal.ofReal_toReal hνx, ← ENNReal.ofReal_add hp hq]
      congr 1; nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
    · rw [lintegral_add_left (Measure.measurable_rnDeriv μ ρ), Measure.lintegral_rnDeriv hμ_ac,
        Measure.lintegral_rnDeriv hν_ac, measure_univ, measure_univ]; norm_num
  calc
    2⁻¹ * I + J = 2⁻¹ * I + (2⁻¹ * 2) * J := by
      rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ = 1 := by
      rw [mul_assoc, ← mul_add, hsum, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Positive definiteness of the squared Hellinger distance for $\sigma$-finite measures. -/
theorem ehellingerSq_eq_zero_iff {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] :
    ehellingerSq μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ehellingerSq_self μ⟩
  rw [ehellingerSq_def, mul_eq_zero] at h
  have hI := (lintegral_eq_zero_iff (by fun_prop)).1
    (h.resolve_left (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
  have hμ_ac : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν_ac : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hrn : μ.rnDeriv (μ + ν) =ᵐ[μ + ν] ν.rnDeriv (μ + ν) := by
    filter_upwards [hI, Measure.rnDeriv_ne_top μ (μ + ν), Measure.rnDeriv_ne_top ν (μ + ν)]
      with x hx hμx hνx
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    have hsub := sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hx (sq_nonneg _)))
    have htr : (μ.rnDeriv (μ + ν) x).toReal = (ν.rnDeriv (μ + ν) x).toReal := by
      rw [← Real.sq_sqrt ENNReal.toReal_nonneg, hsub, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_eq_toReal_iff' hμx hνx).1 htr
  exact (Measure.withDensity_rnDeriv_eq μ (μ + ν) hμ_ac).symm.trans
    ((withDensity_congr_ae hrn).trans (Measure.withDensity_rnDeriv_eq ν (μ + ν) hν_ac))

/-- Identity $H_2(\mu \Vert \nu) = \chi^2(\mu \Vert \nu) + 1$ for probability measures
$\mu, \nu$. -/
theorem hellingerIntegral_two_eq_chiSqDiv_add_one {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerIntegral 2 μ ν = chiSqDiv μ ν + 1 := by
  by_cases hμν : μ ≪ ν
  swap
  · simp [hellingerIntegral_of_one_lt_of_not_ac one_lt_two hμν, chiSqDiv_of_not_ac hμν]
  rw [hellingerIntegral_of_one_lt_of_ac one_lt_two hμν, chiSqDiv_of_ac hμν]
  have h_eq : (∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν) + 2 =
      (∫⁻ x, μ.rnDeriv ν x ^ (2 : ℝ) ∂ν) + 1 := by
    have h2 : (2 : ℝ≥0∞) = 2 * ∫⁻ x, μ.rnDeriv ν x ∂ν := by
      rw [Measure.lintegral_rnDeriv hμν, measure_univ, mul_one]
    have h1 : (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂ν := by simp
    conv_lhs => rw [h2]
    conv_rhs => rw [h1]
    rw [← lintegral_const_mul 2 (Measure.measurable_rnDeriv μ ν),
      ← lintegral_add_left (by fun_prop),
      ← lintegral_add_left ((Measure.measurable_rnDeriv μ ν).pow_const 2)]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx
    set r := (μ.rnDeriv ν x).toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have h_r2 : μ.rnDeriv ν x ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
      rw [← ENNReal.ofReal_toReal hx, ENNReal.ofReal_rpow_of_nonneg hr zero_le_two,
        Real.rpow_two]
    rw [h_r2, ← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sq_nonneg _) zero_le_one]
    congr 1; ring
  have h11 : (1 : ℝ≥0∞) + 1 = 2 := one_add_one_eq_two
  have h_eq' : ((∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν) + 1) + 1 =
      (∫⁻ x, μ.rnDeriv ν x ^ (2 : ℝ) ∂ν) + 1 := by rw [add_assoc, h11, h_eq]
  exact ((ENNReal.add_left_inj ENNReal.one_ne_top).1 h_eq').symm

/-- For finite measures $\mu, \nu$, the extended Hellinger affinity `ehellingerAffinity`
coincides with the real-valued `hellingerAffinity` via `ENNReal.ofReal`. -/
theorem ehellingerAffinity_eq_ofReal_hellingerAffinity {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ehellingerAffinity μ ν = ENNReal.ofReal (hellingerAffinity μ ν) := by
  rw [ehellingerAffinity_def, hellingerAffinity_def]
  set ρ := μ + ν
  have hν_ac : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hint : Integrable
      (fun x ↦ Real.sqrt ((μ.rnDeriv ρ x).toReal * (ν.rnDeriv ρ x).toReal)) ρ := by
    refine (((Measure.integrable_toReal_rnDeriv (μ := μ)).add
      (Measure.integrable_toReal_rnDeriv (μ := ν))).div_const 2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    simp only [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : 0 ≤ (Real.sqrt (μ.rnDeriv ρ x).toReal -
        Real.sqrt (ν.rnDeriv ρ x).toReal) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := μ.rnDeriv ρ x)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := ν.rnDeriv ρ x)),
      Real.sqrt_mul (ENNReal.toReal_nonneg (a := μ.rnDeriv ρ x)) (ν.rnDeriv ρ x).toReal]
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul (α := 1 / 2) hν_ac (by norm_num) (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h12]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top μ ρ, Measure.rnDeriv_ne_top ν ρ] with x hμx hνx
  rw [Real.sqrt_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ofReal_sqrt_toReal_eq_rpow_half hμx, ofReal_sqrt_toReal_eq_rpow_half hνx]

/-- For finite measures $\mu, \nu$, twice the normalized extended squared Hellinger distance
`ehellingerSq` coincides with `hellingerSq` via `ENNReal.ofReal`. -/
theorem two_mul_ehellingerSq_eq_ofReal_hellingerSq {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    2 * ehellingerSq μ ν = ENNReal.ofReal (hellingerSq μ ν) := by
  rw [ehellingerSq_def, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul, hellingerSq_def]
  set ρ := μ + ν
  have hint : Integrable (fun x ↦
      (Real.sqrt (μ.rnDeriv ρ x).toReal - Real.sqrt (ν.rnDeriv ρ x).toReal) ^ 2) ρ := by
    refine ((Measure.integrable_toReal_rnDeriv (μ := μ)).add
      (Measure.integrable_toReal_rnDeriv (μ := ν))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := μ.rnDeriv ρ x)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := ν.rnDeriv ρ x)),
      Real.sqrt_nonneg (μ.rnDeriv ρ x).toReal, Real.sqrt_nonneg (ν.rnDeriv ρ x).toReal]
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]

private lemma setLIntegral_posPart_le_iSup_sub {μ ν ρ : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ] (hμρ : μ ≪ ρ) (hνρ : ν ≪ ρ) :
    ∫⁻ x in {x | (ν.rnDeriv ρ x).toReal ≤ (μ.rnDeriv ρ x).toReal},
        ENNReal.ofReal ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) ∂ρ ≤
      ⨆ (A : Set X) (_ : MeasurableSet A), μ A - ν A := by
  let P : Set X := {x | (ν.rnDeriv ρ x).toReal ≤ (μ.rnDeriv ρ x).toReal}
  have hP : MeasurableSet P :=
    measurableSet_le (Measure.measurable_rnDeriv ν ρ).ennreal_toReal
      (Measure.measurable_rnDeriv μ ρ).ennreal_toReal
  refine le_trans ?_ (le_iSup₂ (f := fun (A : Set X) (_ : MeasurableSet A) ↦ μ A - ν A) P hP)
  have hc_add : (∫⁻ x in P, ENNReal.ofReal
      ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) ∂ρ) + ν P = μ P := by
    rw [← Measure.setLIntegral_rnDeriv' hνρ hP, ← Measure.setLIntegral_rnDeriv' hμρ hP,
      ← lintegral_add_left (by fun_prop)]
    refine setLIntegral_congr_fun_ae hP ?_
    filter_upwards [Measure.rnDeriv_ne_top μ ρ, Measure.rnDeriv_ne_top ν ρ] with x hμx hνx hxP
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hμx,
      ENNReal.ofReal_toReal hνx, tsub_add_cancel_of_le ((ENNReal.toReal_le_toReal hνx hμx).1 hxP)]
  rw [← hc_add, ENNReal.add_sub_cancel_right (measure_ne_top ν P)]

/-- **$L^1$ density representation of total variation distance**: for finite measures $\mu, \nu$,
`etvDist μ ν` equals $\int |d\mu / d(\mu + \nu) - d\nu / d(\mu + \nu)| \, d(\mu + \nu)$. -/
theorem etvDist_eq_lintegral_rnDeriv {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist μ ν = ∫⁻ x, ENNReal.ofReal
      |(μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal| ∂(μ + ν) := by
  let ρ := μ + ν
  have hμ_ac : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν_ac : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  apply le_antisymm (etvDist_le_lintegral_abs_sub_of_ac hμ_ac hν_ac)
  let p : X → ℝ := fun x ↦ (μ.rnDeriv ρ x).toReal
  let q : X → ℝ := fun x ↦ (ν.rnDeriv ρ x).toReal
  let P : Set X := {x | q x ≤ p x}
  let Q : Set X := {x | p x ≤ q x}
  have hP : MeasurableSet P :=
    measurableSet_le (Measure.measurable_rnDeriv ν ρ).ennreal_toReal
      (Measure.measurable_rnDeriv μ ρ).ennreal_toReal
  have hsplit : ∫⁻ x, ENNReal.ofReal |p x - q x| ∂ρ ≤
      (∫⁻ x in P, ENNReal.ofReal (p x - q x) ∂ρ) + ∫⁻ x in Q, ENNReal.ofReal (q x - p x) ∂ρ := by
    rw [← lintegral_add_compl (fun x ↦ ENNReal.ofReal |p x - q x|) hP]
    refine add_le_add
      (setLIntegral_congr_fun hP fun x hx ↦ by rw [abs_of_nonneg (sub_nonneg.2 hx)]).le ?_
    have hPQ : Pᶜ ⊆ Q := fun x hx ↦ (not_le.1 (show ¬ q x ≤ p x from hx)).le
    exact (setLIntegral_congr_fun hP.compl fun x hx ↦ by
      rw [abs_of_neg (sub_neg.2 (not_le.1 hx)), neg_sub]).le.trans (lintegral_mono_set hPQ)
  rw [etvDist_eq_iSup_sub_add_iSup_sub]
  exact hsplit.trans (add_le_add
    (setLIntegral_posPart_le_iSup_sub hμ_ac hν_ac)
    (setLIntegral_posPart_le_iSup_sub hν_ac hμ_ac))

/-- **Lower Le Cam bound**: $2 H^2(\mu, \nu) \le \mathrm{etvDist}(\mu, \nu)$ for finite measures
$\mu, \nu$. -/
theorem two_mul_ehellingerSq_le_etvDist {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    2 * ehellingerSq μ ν ≤ etvDist μ ν := by
  rw [ehellingerSq_def, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul, etvDist_eq_lintegral_rnDeriv]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  set p := (μ.rnDeriv (μ + ν) x).toReal; set q := (ν.rnDeriv (μ + ν) x).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have habs_le : |Real.sqrt p - Real.sqrt q| ≤ Real.sqrt p + Real.sqrt q :=
    abs_le.2 ⟨by linarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q],
      by linarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q]⟩
  calc
    (Real.sqrt p - Real.sqrt q) ^ 2 =
        |Real.sqrt p - Real.sqrt q| * |Real.sqrt p - Real.sqrt q| := by rw [← sq_abs, sq]
    _ ≤ |Real.sqrt p - Real.sqrt q| * (Real.sqrt p + Real.sqrt q) :=
      mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
    _ = |p - q| := by
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)), ← abs_mul]
      congr 1
      nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]

/-- **Kraft–Le Cam upper bound**: for probability measures $\mu, \nu$,
$\mathrm{etvDist}(\mu, \nu)^2 \le 4 (1 - H_{1/2}(\mu \Vert \nu)^2)$. -/
theorem etvDist_sq_le_four_mul_one_sub_ehellingerAffinity_sq {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist μ ν ^ 2 ≤ 4 * (1 - ehellingerAffinity μ ν ^ 2) := by
  let ρ := μ + ν
  have hμ_ac : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν_ac : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  let F : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    ((Real.sqrt (μ.rnDeriv ρ x).toReal - Real.sqrt (ν.rnDeriv ρ x).toReal) ^ 2)
  let G : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    ((Real.sqrt (μ.rnDeriv ρ x).toReal + Real.sqrt (ν.rnDeriv ρ x).toReal) ^ 2)
  have hFG : etvDist μ ν = ∫⁻ x, F x ^ (1 / 2 : ℝ) * G x ^ (1 / 2 : ℝ) ∂ρ := by
    rw [etvDist_eq_lintegral_rnDeriv]
    refine lintegral_congr fun x ↦ ?_
    set p := (μ.rnDeriv ρ x).toReal; set q := (ν.rnDeriv ρ x).toReal
    have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
    have hsum_nn : 0 ≤ Real.sqrt p + Real.sqrt q :=
      add_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)
    have hF_half : F x ^ (1 / 2 : ℝ) = ENNReal.ofReal |Real.sqrt p - Real.sqrt q| := by
      dsimp [F]; rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    have hG_half : G x ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt p + Real.sqrt q) := by
      dsimp [G]; rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hsum_nn]
    rw [hF_half, hG_half, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← abs_of_nonneg hsum_nn, ← abs_mul]
    congr 2
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  have hCS_sq : etvDist μ ν ^ 2 ≤ (∫⁻ x, F x ∂ρ) * (∫⁻ x, G x ∂ρ) := by
    have hCS : etvDist μ ν ≤ (∫⁻ x, F x ∂ρ) ^ (1 / 2 : ℝ) * (∫⁻ x, G x ∂ρ) ^ (1 / 2 : ℝ) := by
      rw [hFG]
      exact ENNReal.lintegral_mul_norm_pow_le (by fun_prop) (by fun_prop)
        (by positivity) (by positivity) (by norm_num)
    refine (pow_le_pow_left hCS 2).trans_eq ?_
    rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]; norm_num
  set a := ehellingerAffinity μ ν
  have ha_le : a ≤ 1 := hellingerIntegral_le_one (by norm_num)
  have hF_int : ∫⁻ x, F x ∂ρ = 2 * (1 - a) := by
    have hsq : ehellingerSq μ ν = 1 - a :=
      ENNReal.eq_sub_of_add_eq (ha_le.trans_lt ENNReal.one_lt_top).ne
        ehellingerSq_add_ehellingerAffinity
    calc
      ∫⁻ x, F x ∂ρ = 2 * (2⁻¹ * ∫⁻ x, F x ∂ρ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
      _ = 2 * (1 - a) := by rw [← ehellingerSq_def, hsq]
  have hFG_sum : (∫⁻ x, G x ∂ρ) + (∫⁻ x, F x ∂ρ) = 4 := by
    rw [← lintegral_add_left (by fun_prop)]
    refine (lintegral_congr_ae (g := fun x ↦ 2 * (μ.rnDeriv ρ x + ν.rnDeriv ρ x)) ?_).trans ?_
    · filter_upwards [Measure.rnDeriv_ne_top μ ρ, Measure.rnDeriv_ne_top ν ρ] with x hμx hνx
      dsimp [F, G]; set p := (μ.rnDeriv ρ x).toReal; set q := (ν.rnDeriv ρ x).toReal
      have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_toReal hμx,
        ← ENNReal.ofReal_toReal hνx, ← ENNReal.ofReal_add hp hq, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
    · rw [lintegral_const_mul 2 (f := fun x ↦ μ.rnDeriv ρ x + ν.rnDeriv ρ x) (by fun_prop),
        lintegral_add_left (Measure.measurable_rnDeriv μ ρ), Measure.lintegral_rnDeriv hμ_ac,
        Measure.lintegral_rnDeriv hν_ac, measure_univ, measure_univ]; norm_num
  have hG_int : ∫⁻ x, G x ∂ρ = 2 * (1 + a) := by
    have hF_ne_top : 2 * (1 - a) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
    have h4 : 2 * (1 + a) + 2 * (1 - a) = 4 := by
      rw [← mul_add, add_assoc, add_tsub_cancel_of_le ha_le]; norm_num
    exact (ENNReal.add_left_inj hF_ne_top).1 ((hF_int ▸ hFG_sum).trans h4.symm)
  calc
    etvDist μ ν ^ 2 ≤ (2 * (1 - a)) * (2 * (1 + a)) := by rwa [hF_int, hG_int] at hCS_sq
    _ = 4 * ((1 - a) * (1 + a)) := by ring
    _ = 4 * (1 - a ^ 2) := by rw [ennreal_one_sub_mul_one_add ha_le]

/-- **Squared Hellinger upper bound on total variation**: for probability measures $\mu, \nu$,
$\mathrm{etvDist}(\mu, \nu)^2 \le 8 H^2(\mu, \nu)$. -/
theorem etvDist_sq_le_eight_mul_ehellingerSq {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist μ ν ^ 2 ≤ 8 * ehellingerSq μ ν := by
  set a := ehellingerAffinity μ ν
  have ha_le : a ≤ 1 := hellingerIntegral_le_one (by norm_num)
  have hsq : 1 - a = ehellingerSq μ ν :=
    (ENNReal.eq_sub_of_add_eq (ha_le.trans_lt ENNReal.one_lt_top).ne
      ehellingerSq_add_ehellingerAffinity).symm
  have hdiff : 1 - a ^ 2 ≤ 2 * (1 - a) := by
    rw [← ennreal_one_sub_mul_one_add ha_le, mul_comm 2 (1 - a)]
    gcongr
    exact le_trans (add_le_add le_rfl ha_le) (by norm_num)
  calc
    etvDist μ ν ^ 2 ≤ 4 * (1 - a ^ 2) := etvDist_sq_le_four_mul_one_sub_ehellingerAffinity_sq
    _ ≤ 4 * (2 * (1 - a)) := mul_le_mul_right hdiff 4
    _ = 8 * ehellingerSq μ ν := by rw [hsq, ← mul_assoc]; norm_num

/-- **Cauchy–Schwarz / $\chi^2$ bound on total variation**: for probability measures $\mu, \nu$,
$\mathrm{etvDist}(\mu, \nu)^2 \le \chi^2(\mu \Vert \nu)$. -/
theorem etvDist_sq_le_chiSqDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : etvDist μ ν ^ 2 ≤ chiSqDiv μ ν := by
  by_cases hμν : μ ≪ ν
  swap
  · rw [chiSqDiv_of_not_ac hμν]; exact le_top
  rw [chiSqDiv_of_ac hμν]
  have hetv_le : etvDist μ ν ≤ ∫⁻ x, ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν :=
    (etvDist_le_lintegral_abs_sub_of_ac hμν Measure.AbsolutelyContinuous.rfl).trans_eq
      (lintegral_congr_ae ((Measure.rnDeriv_self ν).mono fun _ hx ↦ by dsimp; simp [hx]))
  have hCS : ∫⁻ x, ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν ≤
      (∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν) ^ (1 / 2 : ℝ) := by
    calc
      ∫⁻ x, ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν
        = ∫⁻ x, (ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2)) ^ (1 / 2 : ℝ) *
            (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) ∂ν :=
          lintegral_congr fun _ ↦ by
            rw [ENNReal.one_rpow, mul_one,
              ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
              ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
      _ ≤ (∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν) ^ (1 / 2 : ℝ) *
            (∫⁻ _, (1 : ℝ≥0∞) ∂ν) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_norm_pow_le (by fun_prop) aemeasurable_const
            (by positivity) (by positivity) (by norm_num)
      _ = (∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν) ^ (1 / 2 : ℝ) := by simp
  refine (pow_le_pow_left (hetv_le.trans hCS) 2).trans_eq ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

end TVAndChiSqBounds

/-! ### Finite measurable spaces and non-vacuity witnesses -/

section FiniteSpaceAndWitnesses

/-- **Finite-space singleton formula for Hellinger integrals**: for any measure $\mu$ and finite
measure $\nu$ on a finite measurable space $X$ with measurable singletons and $0 < \alpha < 1$,
$H_\alpha(\mu \Vert \nu) = \sum_{x \in X} \mu(\{x\})^\alpha \nu(\{x\})^{1-\alpha}$. -/
theorem hellingerIntegral_fintype {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) {ν : Measure X} [IsFiniteMeasure ν]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    hellingerIntegral α μ ν = ∑ x : X, μ {x} ^ α * ν {x} ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  rw [hellingerIntegral_of_pos_of_le_one hα₀ hα₁.le, lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_ne (ν {x}) 0 with hν0 | hν0
  · simp [hν0, ENNReal.zero_rpow_of_pos h1α]
  · have hν_top : ν {x} ≠ ∞ := measure_ne_top ν {x}
    rw [Measure.rnDeriv_eq_measure_singleton_div hν0 hν_top, div_eq_mul_inv,
      ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_assoc]
    congr 1
    nth_rw 2 [← ENNReal.rpow_one (ν {x})]
    rw [← ENNReal.rpow_add _ _ hν0 hν_top, neg_add_eq_sub]

/-- Non-vacuity witness on `Bool`: distinct probability measures with strictly intermediate
Hellinger affinity $0 < H_{1/2}(\mu \Vert \nu) < 1$, strictly positive squared Hellinger distance,
and finite nonzero Pearson $\chi^2$-divergence. -/
theorem exists_bool_ehellingerAffinity_pos_lt_one :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      0 < ehellingerAffinity μ ν ∧ ehellingerAffinity μ ν < 1 ∧
      0 < ehellingerSq μ ν ∧ 0 < chiSqDiv μ ν ∧ chiSqDiv μ ν < ∞ := by
  let μ : Measure Bool := Measure.dirac true
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hne : μ ≠ ν := fun heq ↦ by
    have hfalse : μ {false} = ν {false} := congrArg (fun m : Measure Bool ↦ m {false}) heq
    simp only [μ, ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton false), mem_singleton_iff,
      Bool.true_eq_false, not_false_eq_true, indicator_of_notMem, indicator_of_mem,
      Pi.one_apply, mul_zero, mul_one, zero_add] at hfalse
    exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hfalse.symm
  have haff_pos : 0 < ehellingerAffinity μ ν := by
    rw [ehellingerAffinity_def, hellingerIntegral_fintype μ (by norm_num) (by norm_num),
      Fintype.sum_bool]
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    have hμt : μ {true} = 1 := by simp [μ]
    have hμf : μ {false} = 0 := by simp [μ]
    have hνt : ν {true} = 2⁻¹ := by simp [ν]
    rw [h12, hμt, hμf, hνt]; simp only [ENNReal.one_rpow, one_mul,
      ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2), zero_mul, add_zero]
    exact ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.2 two_ne_zero)
  have haff_lt_one : ehellingerAffinity μ ν < 1 :=
    lt_of_le_of_ne (hellingerIntegral_le_one (by norm_num)) fun h1 ↦
      hne ((hellingerIntegral_eq_one_iff (by norm_num) (by norm_num)).1 h1)
  have hμν : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ by
    simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul, add_eq_zero,
      mul_eq_zero, ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or] at hνs
    exact hνs.1
  have hchi_lt_top : chiSqDiv μ ν < ∞ := by
    rw [chiSqDiv_of_ac hμν, lintegral_fintype, Fintype.sum_bool]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
  exact ⟨μ, ν, inferInstance, hν, hne, haff_pos, haff_lt_one,
    pos_iff_ne_zero.2 (mt ehellingerSq_eq_zero_iff.1 hne),
    pos_iff_ne_zero.2 (mt chiSqDiv_eq_zero_iff.1 hne), hchi_lt_top⟩

/-- Mutually singular witness on `Bool`: orthogonal Dirac probability measures have zero Hellinger
affinity and infinite Pearson $\chi^2$-divergence. -/
theorem exists_bool_ehellingerAffinity_eq_zero :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ehellingerAffinity μ ν = 0 ∧ chiSqDiv μ ν = ∞ := by
  refine ⟨Measure.dirac true, Measure.dirac false, inferInstance, inferInstance, ?_, ?_⟩
  · rw [ehellingerAffinity_def, hellingerIntegral_eq_zero_iff (by norm_num) (by norm_num)]
    exact ⟨{false}, MeasurableSet.singleton false, by simp, by simp⟩
  · refine chiSqDiv_of_not_ac fun h ↦ ?_
    have h1 : (Measure.dirac true : Measure Bool) {true} = 0 := h (by simp)
    simp at h1

end FiniteSpaceAndWitnesses

end InformationTheory
