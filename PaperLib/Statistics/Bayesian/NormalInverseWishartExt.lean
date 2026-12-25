/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Bayesian.NormalInverseWishart

/-!
# Normal--Inverse-Wishart Prior Distributions (Domain-Guarded Interface)

Domain-guarded Normal--Inverse-Wishart (NIW) interface factoring `normalInverseWishartMeasure`,
`normalInverseWishartPDFReal`, and `normalInverseWishartPDF` onto the canonical NIW carrier
(`ProbabilityTheory.niwMeasure`, `ProbabilityTheory.niwPDFReal`, `ProbabilityTheory.niwPDF`, and
`ProbabilityTheory.normalInverseWishartGaussianKernel`) in
`PaperLib.Statistics.Bayesian.NormalInverseWishart`. Outside the valid hyperparameter region
`0 < τ`, `(p : ℝ) - 1 < m`, and `Λ.PosDef`, the guarded measure and densities vanish identically.

## Main definitions

* `ProbabilityTheory.normalInverseWishartMeasure`: domain-guarded joint NIW measure on `(μ, Σ)`
  agreeing with `ProbabilityTheory.niwMeasure` for `0 < τ` and vanishing for `τ ≤ 0`.
* `ProbabilityTheory.normalInverseWishartPDFReal`, `ProbabilityTheory.normalInverseWishartPDF`:
  domain-guarded real- and `ℝ≥0∞`-valued NIW joint densities agreeing with
  `ProbabilityTheory.niwPDFReal` and `ProbabilityTheory.niwPDF` on the valid hyperparameter domain.

## Main results

* `ProbabilityTheory.normalInverseWishartMeasure_eq_niwMeasure`,
  `ProbabilityTheory.normalInverseWishartPDFReal_eq_niwPDFReal`,
  `ProbabilityTheory.normalInverseWishartPDF_eq_niwPDF`: exact identification with the canonical
  NIW carrier on the valid hyperparameter domain.
* `ProbabilityTheory.isProbabilityMeasure_normalInverseWishartMeasure`,
  `ProbabilityTheory.normalInverseWishartMeasure_eq_withDensity`,
  `ProbabilityTheory.hasPDF_of_hasLaw_normalInverseWishartMeasure`,
  `ProbabilityTheory.rnDeriv_normalInverseWishartMeasure`: normalization and Radon--Nikodym
  density presentation.
* `ProbabilityTheory.map_snd_normalInverseWishartMeasure`,
  `ProbabilityTheory.condDistrib_fst_snd_normalInverseWishartMeasure`: marginal inverse-Wishart law
  and regular conditional Gaussian law of $\mu$ given $\Sigma$.
* `ProbabilityTheory.map_affine_normalInverseWishartMeasure`,
  `ProbabilityTheory.map_perm_normalInverseWishartMeasure`: invertible affine-congruence
  equivariance $(\mu, S) \mapsto (C \mu + b, C S C^T)$ and simultaneous coordinate/row-column
  permutation equivariance.

## References

* A. Gelman, J. B. Carlin, H. S. Stern, and D. B. Rubin, *Bayesian Data Analysis*, Chapman &
  Hall/CRC, 1995 (DOI `10.1201/9780429258411`).
* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, John Wiley & Sons, 2003
  (ISBN `978-0-471-36091-9`).
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021
  (DOI `10.1007/978-3-030-61871-1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* Mingyang Cai, Stef van Buuren, Gerko Vink, *Joint distribution properties of Fully Conditional
  Specification under the normal linear model with normal inverse-gamma priors*,
  arXiv:2208.12930 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder

namespace ProbabilityTheory

section Definitions

variable {p : ℕ}

/-- The joint **Normal--Inverse-Wishart measure** $\mathcal{N}\mathcal{W}^{-1}(\mu_0, \tau, m,
\Lambda)$ on `(μ, S)`. Outside the valid parameter domain `0 < τ`, `(p : ℝ) - 1 < m`, and
`Λ.PosDef`, it reduces to the zero measure. -/
@[expose]
def normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    Measure (EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
  if 0 < τ then niwMeasure μ₀ τ m Λ else 0

/-- On positive precision scale `0 < τ`, `normalInverseWishartMeasure` coincides with the
canonical `ProbabilityTheory.niwMeasure`. -/
theorem normalInverseWishartMeasure_eq_niwMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) {τ : ℝ}
    (hτ : 0 < τ) (m : ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    normalInverseWishartMeasure μ₀ τ m Λ = niwMeasure μ₀ τ m Λ := by
  simp [normalInverseWishartMeasure, hτ]

/-- Definitional unfolding of `ProbabilityTheory.normalInverseWishartMeasure`. -/
theorem normalInverseWishartMeasure_def (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    normalInverseWishartMeasure μ₀ τ m Λ =
      if 0 < τ then
        (inverseWishartMeasure m Λ ⊗ₘ normalInverseWishartGaussianKernel μ₀ τ).map Prod.swap
      else 0 := by
  simp only [normalInverseWishartMeasure, niwMeasure_eq_map_swap_compProd]

/-- On positive precision scale `0 < τ`, `normalInverseWishartMeasure` is the swapped `compProd`
of `inverseWishartMeasure` and `normalInverseWishartGaussianKernel`. -/
theorem normalInverseWishartMeasure_of_pos (μ₀ : EuclideanSpace ℝ (Fin p)) {τ : ℝ} (hτ : 0 < τ)
    (m : ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    normalInverseWishartMeasure μ₀ τ m Λ =
      (inverseWishartMeasure m Λ ⊗ₘ normalInverseWishartGaussianKernel μ₀ τ).map Prod.swap := by
  rw [normalInverseWishartMeasure_eq_niwMeasure μ₀ hτ m Λ, niwMeasure_eq_map_swap_compProd]

/-- When `τ ≤ 0`, `normalInverseWishartMeasure` vanishes. -/
@[simp]
theorem normalInverseWishartMeasure_of_tau_nonpos (μ₀ : EuclideanSpace ℝ (Fin p)) {τ : ℝ}
    (hτ : τ ≤ 0) (m : ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    normalInverseWishartMeasure μ₀ τ m Λ = 0 := by
  simp [normalInverseWishartMeasure, not_lt.mpr hτ]

/-- When `Λ` is not positive definite, `normalInverseWishartMeasure` vanishes. -/
@[simp]
theorem normalInverseWishartMeasure_of_not_posDef (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : ¬ Λ.PosDef) :
    normalInverseWishartMeasure μ₀ τ m Λ = 0 := by
  simp [normalInverseWishartMeasure, niwMeasure_of_not_posDef _ _ _ hΛ]

/-- When `m ≤ (p : ℝ) - 1`, `normalInverseWishartMeasure` vanishes. -/
@[simp]
theorem normalInverseWishartMeasure_of_le (μ₀ : EuclideanSpace ℝ (Fin p)) (τ : ℝ) {m : ℝ}
    (Λ : Matrix (Fin p) (Fin p) ℝ) (hm : m ≤ (p : ℝ) - 1) :
    normalInverseWishartMeasure μ₀ τ m Λ = 0 := by
  simp [normalInverseWishartMeasure, niwMeasure_of_le _ _ _ hm]

/-- The real-valued **Normal--Inverse-Wishart density** at `(μ, S)` against the product of
Lebesgue measure on `EuclideanSpace ℝ (Fin p)` and `TauCeti.symmetricLebesgue p`. It vanishes off
the positive-definite cone or outside the valid hyperparameter range. -/
@[expose]
def normalInverseWishartPDFReal (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) : ℝ :=
  by
    classical
    exact if 0 < τ ∧ (p : ℝ) - 1 < m ∧ Λ.PosDef ∧
        (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef then
      niwPDFReal μ₀ τ m Λ θ
    else 0

/-- On the valid hyperparameter domain, `normalInverseWishartPDFReal` coincides with the canonical
`ProbabilityTheory.niwPDFReal` everywhere. -/
theorem normalInverseWishartPDFReal_eq_niwPDFReal (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    normalInverseWishartPDFReal μ₀ τ m Λ θ = niwPDFReal μ₀ τ m Λ θ := by
  classical
  by_cases hS : (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef
  · simp [normalInverseWishartPDFReal, hτ, hm, hΛ, hS]
  · simp [normalInverseWishartPDFReal, hS, niwPDFReal_of_not_posDef]

/-- Definitional unfolding of `ProbabilityTheory.normalInverseWishartPDFReal`. -/
theorem normalInverseWishartPDFReal_def (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    normalInverseWishartPDFReal μ₀ τ m Λ θ =
      by
        classical
        exact if 0 < τ ∧ (p : ℝ) - 1 < m ∧ Λ.PosDef ∧
            (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef then
          inverseWishartPDFReal m Λ θ.2 *
            multivariateGaussianPDFReal μ₀ (τ⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1
        else 0 := by
  classical
  simp only [normalInverseWishartPDFReal, niwPDFReal_def]

/-- Evaluation of `normalInverseWishartPDFReal` on valid parameters and a positive-definite
covariance `θ.2`. -/
theorem normalInverseWishartPDFReal_of_posDef (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hS : (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    normalInverseWishartPDFReal μ₀ τ m Λ θ =
      inverseWishartPDFReal m Λ θ.2 *
        multivariateGaussianPDFReal μ₀ (τ⁻¹ • (θ.2 : Matrix (Fin p) (Fin p) ℝ)) θ.1 := by
  classical
  rw [normalInverseWishartPDFReal_def, ite_eq_left ⟨hτ, hm, hΛ, hS⟩]

/-- Off the positive-definite cone, `normalInverseWishartPDFReal` vanishes. -/
@[simp]
theorem normalInverseWishartPDFReal_of_not_posDef (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hS : ¬ (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    normalInverseWishartPDFReal μ₀ τ m Λ θ = 0 := by
  classical
  rw [normalInverseWishartPDFReal_def, ite_eq_right fun h ↦ hS h.2.2.2]

/-- Nonnegativity of `ProbabilityTheory.normalInverseWishartPDFReal` everywhere. -/
theorem normalInverseWishartPDFReal_nonneg (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    0 ≤ normalInverseWishartPDFReal μ₀ τ m Λ θ := by
  classical
  simp only [normalInverseWishartPDFReal]
  split_ifs with h
  · exact niwPDFReal_nonneg μ₀ τ h.2.2.1 h.2.1 θ
  · exact le_rfl

/-- Strict positivity of `ProbabilityTheory.normalInverseWishartPDFReal` on the positive-definite
cone for valid hyperparameters. -/
theorem normalInverseWishartPDFReal_pos (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    {θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hS : (θ.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    0 < normalInverseWishartPDFReal μ₀ τ m Λ θ := by
  rw [normalInverseWishartPDFReal_eq_niwPDFReal μ₀ hτ hm hΛ θ]
  exact (niwPDFReal_pos_iff μ₀ hτ hΛ hm).mpr hS

/-- The `ℝ≥0∞`-valued **Normal--Inverse-Wishart density** companion to
`ProbabilityTheory.normalInverseWishartPDFReal`. -/
@[expose]
def normalInverseWishartPDF (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (normalInverseWishartPDFReal μ₀ τ m Λ θ)

/-- Definitional unfolding of `ProbabilityTheory.normalInverseWishartPDF`. -/
theorem normalInverseWishartPDF_def (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    normalInverseWishartPDF μ₀ τ m Λ θ =
      ENNReal.ofReal (normalInverseWishartPDFReal μ₀ τ m Λ θ) := rfl

/-- On the valid hyperparameter domain, `normalInverseWishartPDF` coincides with the canonical
`ProbabilityTheory.niwPDF` everywhere. -/
theorem normalInverseWishartPDF_eq_niwPDF (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    normalInverseWishartPDF μ₀ τ m Λ θ = niwPDF μ₀ τ m Λ θ := by
  rw [normalInverseWishartPDF_def, niwPDF_def,
    normalInverseWishartPDFReal_eq_niwPDFReal μ₀ hτ hm hΛ θ]

/-- Converting `normalInverseWishartPDF` back to `ℝ` recovers `normalInverseWishartPDFReal`. -/
@[simp]
theorem toReal_normalInverseWishartPDF (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ)
    (θ : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    (normalInverseWishartPDF μ₀ τ m Λ θ).toReal = normalInverseWishartPDFReal μ₀ τ m Λ θ :=
  ENNReal.toReal_ofReal (normalInverseWishartPDFReal_nonneg μ₀ τ m Λ θ)

/-- Measurability of `ProbabilityTheory.normalInverseWishartPDFReal`. -/
@[fun_prop]
theorem measurable_normalInverseWishartPDFReal (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (normalInverseWishartPDFReal μ₀ τ m Λ) := by
  classical
  by_cases hp : 0 < τ ∧ (p : ℝ) - 1 < m ∧ Λ.PosDef
  · have hfun : normalInverseWishartPDFReal μ₀ τ m Λ = niwPDFReal μ₀ τ m Λ :=
      funext fun θ ↦ normalInverseWishartPDFReal_eq_niwPDFReal μ₀ hp.1 hp.2.1 hp.2.2 θ
    rw [hfun]
    exact measurable_niwPDFReal μ₀ τ m Λ
  · have hfun : normalInverseWishartPDFReal μ₀ τ m Λ = 0 := by
      funext θ
      simp only [normalInverseWishartPDFReal, Pi.zero_apply]
      exact ite_eq_right fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
    rw [hfun]
    exact measurable_const

/-- Measurability of `ProbabilityTheory.normalInverseWishartPDF`. -/
@[fun_prop]
theorem measurable_normalInverseWishartPDF (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    Measurable (normalInverseWishartPDF μ₀ τ m Λ) :=
  (measurable_normalInverseWishartPDFReal μ₀ τ m Λ).ennreal_ofReal

end Definitions

section NormalizationAndDensity

variable {p : ℕ}

/-- **The Normal--Inverse-Wishart law is a probability measure** on the valid hyperparameter range
`0 < τ`, `(p : ℝ) - 1 < m`, and `Λ.PosDef`. -/
theorem isProbabilityMeasure_normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p))
    {τ m : ℝ} (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ}
    (hΛ : Λ.PosDef) :
    IsProbabilityMeasure (normalInverseWishartMeasure μ₀ τ m Λ) := by
  rw [normalInverseWishartMeasure_eq_niwMeasure μ₀ hτ m Λ]
  exact isProbabilityMeasure_niwMeasure μ₀ τ hΛ hm

/-- **Density presentation of the Normal--Inverse-Wishart law** against the product of Lebesgue
measure on `EuclideanSpace ℝ (Fin p)` and `TauCeti.symmetricLebesgue p`. -/
theorem normalInverseWishartMeasure_eq_withDensity (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef) :
    normalInverseWishartMeasure μ₀ τ m Λ =
      ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)).withDensity
        (normalInverseWishartPDF μ₀ τ m Λ) := by
  rw [normalInverseWishartMeasure_eq_niwMeasure μ₀ hτ m Λ,
    niwMeasure_eq_withDensity μ₀ hτ hΛ hm]
  congr 1
  funext θ
  exact (normalInverseWishartPDF_eq_niwPDF μ₀ hτ hm hΛ θ).symm

/-- A random pair `(μ, S)` distributed according to `normalInverseWishartMeasure` on the valid
hyperparameter domain has a joint probability density against `volume.prod (symmetricLebesgue p)`.
-/
theorem hasPDF_of_hasLaw_normalInverseWishartMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    {μ₀ : EuclideanSpace ℝ (Fin p)} {τ m : ℝ} (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m)
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    (hX : HasLaw X (normalInverseWishartMeasure μ₀ τ m Λ) P) :
    HasPDF X P ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)) :=
  hasPDF_of_hasLaw_niwMeasure hτ hΛ hm
    (by rwa [← normalInverseWishartMeasure_eq_niwMeasure μ₀ hτ m Λ])

/-- The Radon--Nikodym derivative of `normalInverseWishartMeasure` against
`volume.prod (symmetricLebesgue p)` equals `normalInverseWishartPDF` almost everywhere. -/
theorem rnDeriv_normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m) {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef) :
    (normalInverseWishartMeasure μ₀ τ m Λ).rnDeriv
        ((volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin p))).prod (symmetricLebesgue p)]
      normalInverseWishartPDF μ₀ τ m Λ := by
  have hpdf : normalInverseWishartPDF μ₀ τ m Λ = niwPDF μ₀ τ m Λ :=
    funext fun θ ↦ normalInverseWishartPDF_eq_niwPDF μ₀ hτ hm hΛ θ
  rw [normalInverseWishartMeasure_eq_niwMeasure μ₀ hτ m Λ, hpdf]
  exact rnDeriv_niwMeasure μ₀ hτ hΛ hm

end NormalizationAndDensity

section MarginalConditionalAndCongruence

variable {p : ℕ}

/-- **Marginal covariance law**: under `normalInverseWishartMeasure μ₀ τ m Λ` (with `0 < τ`), the
marginal distribution of `S` is `inverseWishartMeasure m Λ`. -/
theorem map_snd_normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) {τ : ℝ}
    (hτ : 0 < τ) (m : ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    (normalInverseWishartMeasure μ₀ τ m Λ).map Prod.snd = inverseWishartMeasure m Λ := by
  rw [normalInverseWishartMeasure_eq_niwMeasure μ₀ hτ m Λ]
  exact map_snd_niwMeasure μ₀ τ m Λ

/-- **Conditional mean given covariance**: under `normalInverseWishartMeasure μ₀ τ m Λ`, the
regular conditional distribution of `μ` given `S` is `S ↦ N(μ₀, τ⁻¹ • S)`. -/
theorem condDistrib_fst_snd_normalInverseWishartMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ))
    (μ₀ : EuclideanSpace ℝ (Fin p)) {τ m : ℝ} (hτ : 0 < τ) (hm : (p : ℝ) - 1 < m)
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef)
    (hX : HasLaw X (normalInverseWishartMeasure μ₀ τ m Λ) P) :
    condDistrib (fun ω ↦ (X ω).1) (fun ω ↦ (X ω).2) P =ᵐ[P.map (fun ω ↦ (X ω).2)]
      normalInverseWishartGaussianKernel μ₀ τ :=
  condDistrib_fst_snd_niwMeasure X μ₀ τ hΛ hm
    (by rwa [← normalInverseWishartMeasure_eq_niwMeasure μ₀ hτ m Λ])

/-- **Invertible affine congruence equivariance** of the Normal--Inverse-Wishart family: mapping
`(μ, S) ↦ (C μ + b, C S Cᵀ)` sends `NIW(μ₀, τ, m, Λ)` to `NIW(C μ₀ + b, τ, m, C Λ Cᵀ)`. -/
theorem map_affine_normalInverseWishartMeasure (μ₀ b : EuclideanSpace ℝ (Fin p))
    (τ m : ℝ) (Λ : Matrix (Fin p) (Fin p) ℝ) (C : Matrix.GeneralLinearGroup (Fin p) ℝ) :
    (normalInverseWishartMeasure μ₀ τ m Λ).map
        (fun θ ↦ ((C : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin θ.1 + b,
          Matrix.GeneralLinearGroup.symmetricCongruence C θ.2)) =
      normalInverseWishartMeasure ((C : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin μ₀ + b) τ m
        ((C : Matrix (Fin p) (Fin p) ℝ) * Λ * (C : Matrix (Fin p) (Fin p) ℝ)ᵀ) := by
  by_cases hτ : 0 < τ
  · rw [normalInverseWishartMeasure_eq_niwMeasure μ₀ hτ m Λ,
      normalInverseWishartMeasure_eq_niwMeasure _ hτ m _]
    exact map_affine_niwMeasure μ₀ b hτ m Λ C
  · have hτle : τ ≤ 0 := not_lt.mp hτ
    rw [normalInverseWishartMeasure_of_tau_nonpos μ₀ hτle, Measure.map_zero,
      normalInverseWishartMeasure_of_tau_nonpos _ hτle]

/-- **Permutation equivariance** of the Normal--Inverse-Wishart family: simultaneously permuting
coordinates of `μ` and rows/columns of `S` transforms `(μ₀, Λ)` by the same permutation. -/
theorem map_perm_normalInverseWishartMeasure (μ₀ : EuclideanSpace ℝ (Fin p)) (τ m : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) (σ : Equiv.Perm (Fin p)) :
    (normalInverseWishartMeasure μ₀ τ m Λ).map
        (fun θ ↦ (WithLp.toLp 2 (fun i ↦ θ.1 (σ.symm i)),
          ⟨(θ.2 : Matrix (Fin p) (Fin p) ℝ).submatrix σ.symm σ.symm, by
            exact (selfAdjoint.isHermitian_coe θ.2).submatrix σ.symm⟩)) =
      normalInverseWishartMeasure (WithLp.toLp 2 (fun i ↦ μ₀ (σ.symm i))) τ m
        (Λ.submatrix σ.symm σ.symm) := by
  by_cases hτ : 0 < τ
  · rw [normalInverseWishartMeasure_eq_niwMeasure μ₀ hτ m Λ,
      normalInverseWishartMeasure_eq_niwMeasure _ hτ m _]
    exact map_perm_niwMeasure μ₀ hτ m Λ σ
  · have hτle : τ ≤ 0 := not_lt.mp hτ
    rw [normalInverseWishartMeasure_of_tau_nonpos μ₀ hτle, Measure.map_zero,
      normalInverseWishartMeasure_of_tau_nonpos _ hτle]

end MarginalConditionalAndCongruence

section Witness

example :
    let μ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let I₂ : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.isHermitian_iff_isSelfAdjoint.mp
        Matrix.isHermitian_one⟩
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsProbabilityMeasure (normalInverseWishartMeasure μ₀ 1 4 Λ) ∧
      0 < normalInverseWishartPDFReal μ₀ 1 4 Λ (μ₀, I₂) ∧
      normalInverseWishartPDFReal μ₀ 1 4 Λ (x₁, I₂) <
        normalInverseWishartPDFReal μ₀ 1 4 Λ (μ₀, I₂) := by
  intro μ₀ Λ I₂ x₁
  have hΛ : Λ.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hm : ((2 : ℕ) : ℝ) - 1 < 4 := by norm_num
  have hI₂ : (I₂ : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨isProbabilityMeasure_normalInverseWishartMeasure μ₀ one_pos hm hΛ,
    normalInverseWishartPDFReal_pos μ₀ one_pos hm hΛ hI₂, ?_⟩
  rw [normalInverseWishartPDFReal_of_posDef μ₀ one_pos hm hΛ hI₂,
    normalInverseWishartPDFReal_of_posDef μ₀ one_pos hm hΛ hI₂]
  have hiw : 0 < inverseWishartPDFReal 4 Λ I₂ :=
    (inverseWishartPDFReal_pos_iff hΛ hm).mpr hI₂
  refine mul_lt_mul_of_pos_left ?_ hiw
  have hμ₀_sub : μ₀ - μ₀ = (0 : EuclideanSpace ℝ (Fin 2)) := sub_self μ₀
  rw [multivariateGaussianPDFReal_def]
  simp only [inv_one, one_smul, I₂, Matrix.det_one, Real.one_rpow, mul_one, hμ₀_sub, map_zero,
    inner_zero_right, neg_zero, zero_div, Real.exp_zero]
  have hc_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine mul_lt_of_lt_one_right hc_pos ?_
  rw [Real.exp_lt_one_iff]
  have hx₁_sub : x₁ - μ₀ = x₁ := sub_zero x₁
  have hid_lin : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x₁ = x₁ := by
    ext i; simp
  have hquad : inner ℝ (x₁ - μ₀)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (x₁ - μ₀)) = 1 := by
    rw [hx₁_sub, hid_lin, EuclideanSpace.inner_eq_star_dotProduct]
    simp [x₁, dotProduct, Fin.sum_univ_two]
  rw [hquad]
  norm_num

end Witness

end ProbabilityTheory
