module

public import PaperLib.InformationTheory.DifferentialPrivacy.BalleWangGaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Isotropic Multivariate Gaussian Mechanisms and Coupling Reduction

This module extends `PaperLib.InformationTheory.DifferentialPrivacy.BalleWangGaussian` to
finite-dimensional real inner product spaces and Euclidean spaces:

1. **Product invariance with an independent probability measure**:
   `InformationTheory.IsApproxIndistinguishable.prod_const_right` lifts $(\varepsilon, \delta)$
   approximate indistinguishability from $(P, Q)$ to $(P \otimes \nu, Q \otimes \nu)$ for any
   probability measure $\nu$.
2. **Single-step isotropic Gaussian coupling**:
   `InformationTheory.gaussianStepCouplingMap` couples two shifted isotropic Gaussians
   $(x \mapsto \mu_1 + \sigma x)_* \gamma_E$ and $(x \mapsto \mu_2 + \sigma x)_* \gamma_E$ with
   $\|\mu_2 - \mu_1\| \le \Delta$ to the univariate pair
   $(\mathcal{N}(0, 1), \mathcal{N}(\Delta/\sigma, 1))$ augmented with independent auxiliary noise,
   yielding $(\varepsilon, \delta)$-indistinguishability on any finite-dimensional real inner
   product space $E$ and on `EuclideanSpace ℝ ι` (`ProbabilityTheory.multivariateGaussian`).
3. **Multivariate Gaussian differential privacy and witnesses**:
   `InformationTheory.isDifferentiallyPrivate_multivariateGaussian` together with a concrete
   positive $(\varepsilon, \delta)$-privacy witness on `EuclideanSpace ℝ (Fin 2)` and a negative
   sharpness witness when the additive slack is halved.

## Main declarations

- `InformationTheory.IsApproxIndistinguishable.prod_const_right`: invariance of
  $(\varepsilon, \delta)$-indistinguishability under right product with a probability measure.
- `InformationTheory.gaussianStepCouplingMap`,
  `InformationTheory.gaussianStepCouplingMap_def`,
  `InformationTheory.measurable_gaussianStepCouplingMap`,
  `InformationTheory.map_gaussianStepCouplingMap_zero`,
  `InformationTheory.map_gaussianStepCouplingMap_shift`: explicit measurable coupling map and
  marginal pushforward identities.
- `InformationTheory.isApproxIndistinguishable_isotropicGaussian`,
  `InformationTheory.isApproxIndistinguishable_multivariateGaussian_balleWang`,
  `InformationTheory.isDifferentiallyPrivate_multivariateGaussian`: single-step isotropic and
  Euclidean multivariate Gaussian indistinguishability and differential privacy.
- `InformationTheory.isApproxIndistinguishable_multivariateGaussian_unit_shift`,
  `InformationTheory.not_isApproxIndistinguishable_multivariateGaussian_unit_shift_half`:
  base-case and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Sina Rezaei Aghdam, Ehsan Amid, Marija Furdek, Alexandre Graell i Amat, *Privacy-Preserving
  Wireless Federated Learning Exploiting Inherent Hardware Impairments*, arXiv:2102.10639 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### Right product invariance with an independent probability measure -/

section ProductInvariance

/-- Forming the product with a common probability measure $\nu$ preserves
$(\varepsilon, \delta)$-approximate indistinguishability: if $P \approx_{\varepsilon, \delta} Q$
on $X$ and $\nu$ is a probability measure on $Y$, then
$P \otimes \nu \approx_{\varepsilon, \delta} Q \otimes \nu$. -/
theorem IsApproxIndistinguishable.prod_const_right {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ε δ : ℝ} {P Q : Measure X} (hPQ : IsApproxIndistinguishable ε δ P Q)
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsApproxIndistinguishable ε δ (P.prod ν) (Q.prod ν) := by
  have _ : IsFiniteMeasure P := hPQ.isFiniteMeasure_left
  have _ : IsFiniteMeasure Q := hPQ.isFiniteMeasure_right
  have hside : ∀ (M N : Measure X) [IsFiniteMeasure M] [IsFiniteMeasure N],
      IsApproxIndistinguishable ε δ M N →
      ∀ A : Set (X × Y), MeasurableSet A → (M.prod ν).real A ≤ Real.exp ε * (N.prod ν).real A + δ :=
    by
    intro M N _ _ hMN A hA
    have hmeas_sec : ∀ y : Y, MeasurableSet ((fun x : X ↦ (x, y)) ⁻¹' A) := fun y ↦
      measurable_prodMk_right hA
    have hδ0 : 0 ≤ δ := by
      have h0 := (hMN.approxIndistinguishableReal MeasurableSet.empty).1
      simpa using h0
    have hle_lint : (M.prod ν) A ≤
        ENNReal.ofReal (Real.exp ε) * (N.prod ν) A + ENNReal.ofReal δ := by
      rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
      calc
        ∫⁻ y, M ((fun x : X ↦ (x, y)) ⁻¹' A) ∂ν
            ≤ ∫⁻ y, ENNReal.ofReal (Real.exp ε) * N ((fun x : X ↦ (x, y)) ⁻¹' A) +
                ENNReal.ofReal δ ∂ν := by
          refine lintegral_mono fun y ↦ ?_
          have hR := (hMN.approxIndistinguishableReal (hmeas_sec y)).1
          have hof := ENNReal.ofReal_le_ofReal hR
          rwa [MeasureTheory.ofReal_measureReal (measure_ne_top M _),
            ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg) hδ0,
            ENNReal.ofReal_mul (Real.exp_nonneg ε),
            MeasureTheory.ofReal_measureReal (measure_ne_top N _)] at hof
        _ = (∫⁻ y, ENNReal.ofReal (Real.exp ε) * N ((fun x : X ↦ (x, y)) ⁻¹' A) ∂ν) +
              ∫⁻ _, ENNReal.ofReal δ ∂ν :=
          lintegral_add_right _ measurable_const
        _ = ENNReal.ofReal (Real.exp ε) *
              (∫⁻ y, N ((fun x : X ↦ (x, y)) ⁻¹' A) ∂ν) + ENNReal.ofReal δ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
            measure_univ, mul_one]
    have hfin : ENNReal.ofReal (Real.exp ε) * (N.prod ν) A + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A), ENNReal.ofReal_ne_top⟩
    have htoReal := ENNReal.toReal_mono hfin hle_lint
    rwa [ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A))
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε),
      ENNReal.toReal_ofReal hδ0, ← measureReal_def, ← measureReal_def] at htoReal
  rw [isApproxIndistinguishable_iff_forall]
  intro A hA
  rw [approxIndistinguishableReal_iff]
  exact ⟨hside P Q hPQ A hA, hside Q P hPQ.symm A hA⟩

end ProductInvariance

/-! ### Single-step isotropic multivariate Gaussian coupling -/

section IsotropicCoupling

/-- Explicit single-step isotropic Gaussian coupling map sending $(z, w, g) \in \mathbb{R} \times
\mathbb{R} \times E$ to $\mu_1 + \sigma \bigl((\alpha z + \sqrt{1 - \alpha^2} w - \langle u, g
\rangle) u + g\bigr)$, where $u = \|\mu_2 - \mu_1\|^{-1} (\mu_2 - \mu_1)$ and
$\alpha = \min(\|\mu_2 - \mu_1\| / \Delta, 1)$ (or $0$ if $\Delta \le 0$). -/
@[expose] def gaussianStepCouplingMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ₁ μ₂ : E) (σ Δ : ℝ) (z w : ℝ) (g : E) : E :=
  let d : E := μ₂ - μ₁
  let r : ℝ := ‖d‖
  let u : E := r⁻¹ • d
  let α : ℝ := if Δ ≤ 0 then 0 else min (r / Δ) 1
  μ₁ + σ • ((α * z + Real.sqrt (1 - α ^ 2) * w - ⟪u, g⟫) • u + g)

/-- Unfolding formula for `InformationTheory.gaussianStepCouplingMap`. -/
lemma gaussianStepCouplingMap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ₁ μ₂ : E) (σ Δ : ℝ) (z w : ℝ) (g : E) :
    gaussianStepCouplingMap μ₁ μ₂ σ Δ z w g =
      let d : E := μ₂ - μ₁
      let r : ℝ := ‖d‖
      let u : E := r⁻¹ • d
      let α : ℝ := if Δ ≤ 0 then 0 else min (r / Δ) 1
      μ₁ + σ • ((α * z + Real.sqrt (1 - α ^ 2) * w - ⟪u, g⟫) • u + g) := rfl

/-- Joint measurability of `InformationTheory.gaussianStepCouplingMap` in `(μ₁, μ₂, z, w, g)` on
any second-countable real inner product space with the Borel $\sigma$-algebra. -/
lemma measurable_gaussianStepCouplingMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (σ Δ : ℝ) :
    Measurable (fun p : E × E × ℝ × ℝ × E ↦
      gaussianStepCouplingMap p.1 p.2.1 σ Δ p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let d : E × E × ℝ × ℝ × E → E := fun p ↦ p.2.1 - p.1
  let r : E × E × ℝ × ℝ × E → ℝ := fun p ↦ ‖d p‖
  let u : E × E × ℝ × ℝ × E → E := fun p ↦ (r p)⁻¹ • d p
  let α : E × E × ℝ × ℝ × E → ℝ := fun p ↦ if Δ ≤ 0 then 0 else min (r p / Δ) 1
  have hd : Measurable d := measurable_snd.fst.sub measurable_fst
  have hr : Measurable r := hd.norm
  have hu : Measurable u := (hr.inv).smul hd
  have hα : Measurable α := by
    by_cases hΔ : Δ ≤ 0
    · simp [α, hΔ]
    · simpa [α, hΔ] using (hr.div_const Δ).min measurable_const
  have hz : Measurable (fun p : E × E × ℝ × ℝ × E ↦ p.2.2.1) := measurable_snd.snd.fst
  have hw : Measurable (fun p : E × E × ℝ × ℝ × E ↦ p.2.2.2.1) := measurable_snd.snd.snd.fst
  have hg : Measurable (fun p : E × E × ℝ × ℝ × E ↦ p.2.2.2.2) := measurable_snd.snd.snd.snd
  have hsqrt : Measurable (fun p ↦ Real.sqrt (1 - (α p) ^ 2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (hα.pow_const 2))
  have hinn : Measurable (fun p ↦ ⟪u p, p.2.2.2.2⟫) :=
    continuous_inner.measurable.comp (hu.prodMk hg)
  have hcoeff : Measurable (fun p ↦ α p * p.2.2.1 + Real.sqrt (1 - (α p) ^ 2) * p.2.2.2.1 -
      ⟪u p, p.2.2.2.2⟫) :=
    ((hα.mul hz).add (hsqrt.mul hw)).sub hinn
  exact measurable_fst.add ((hcoeff.smul hu |>.add hg).const_smul σ)

private lemma charFun_gaussianStepCouplingMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₁ μ₂ : E) (σ Δ m : ℝ) (t : E) :
    charFun (((gaussianReal m 1).prod ((gaussianReal 0 1).prod (stdGaussian E))).map
      fun p : ℝ × ℝ × E ↦ gaussianStepCouplingMap μ₁ μ₂ σ Δ p.1 p.2.1 p.2.2) t =
      Complex.exp (((⟪μ₁, t⟫ + m * σ * (if Δ ≤ 0 then 0 else min (‖μ₂ - μ₁‖ / Δ) 1) *
        ⟪‖μ₂ - μ₁‖⁻¹ • (μ₂ - μ₁), t⟫ : ℝ) : ℂ) * Complex.I -
          ((σ ^ 2 * ‖t‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  let d : E := μ₂ - μ₁
  let r : ℝ := ‖d‖
  let u : E := r⁻¹ • d
  let α : ℝ := if Δ ≤ 0 then 0 else min (r / Δ) 1
  let ψ : ℝ × ℝ × E → E := fun p ↦ gaussianStepCouplingMap μ₁ μ₂ σ Δ p.1 p.2.1 p.2.2
  let P₁ : Measure ℝ := gaussianReal m 1
  let P₂ : Measure ℝ := gaussianReal 0 1
  let P₃ : Measure E := stdGaussian E
  have hψ_meas : Measurable ψ := by
    have hcomp := measurable_gaussianStepCouplingMap (E := E) σ Δ
    exact hcomp.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hcont_exp : Continuous (fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  rw [charFun_apply, integral_map hψ_meas.aemeasurable hcont_exp.aestronglyMeasurable]
  have hf_int : Integrable (fun p : ℝ × ℝ × E ↦ Complex.exp (⟪ψ p, t⟫ * Complex.I))
      (P₁.prod (P₂.prod P₃)) := by
    refine Integrable.of_bound
      ((hcont_exp.measurable.comp hψ_meas).aestronglyMeasurable) 1
      (Eventually.of_forall fun p ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hψ_inner : ∀ z w : ℝ, ∀ g : E,
      ⟪ψ (z, w, g), t⟫ =
        ⟪μ₁, t⟫ + (σ * α * ⟪u, t⟫) * z + (σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) * w +
          ⟪g, σ • (t - ⟪u, t⟫ • u)⟫ := fun z w g ↦ by
    dsimp [ψ, gaussianStepCouplingMap]
    change ⟪μ₁ + σ • ((α * z + Real.sqrt (1 - α ^ 2) * w - ⟪u, g⟫) • u + g), t⟫ = _
    rw [inner_add_left, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_comm u g]
    ring
  have hsplit : ∀ z w : ℝ, ∀ g : E,
      Complex.exp (⟪ψ (z, w, g), t⟫ * Complex.I) =
        Complex.exp (⟪μ₁, t⟫ * Complex.I) *
          Complex.exp (↑(σ * α * ⟪u, t⟫) * ↑z * Complex.I) *
          Complex.exp (↑(σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) * ↑w * Complex.I) *
          Complex.exp (⟪g, σ • (t - ⟪u, t⟫ • u)⟫ * Complex.I) := fun z w g ↦ by
    rw [hψ_inner]
    push_cast
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hf_int' : Integrable (fun x : ℝ × ℝ × E ↦
      Complex.exp (⟪μ₁, t⟫ * Complex.I) *
        Complex.exp (↑(σ * α * ⟪u, t⟫) * ↑x.1 * Complex.I) *
        Complex.exp (↑(σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) * ↑x.2.1 * Complex.I) *
        Complex.exp (⟪x.2.2, σ • (t - ⟪u, t⟫ • u)⟫ * Complex.I))
      (P₁.prod (P₂.prod P₃)) := by
    simpa [hsplit] using hf_int
  simp_rw [hsplit]
  rw [integral_prod _ hf_int']
  have hprod_wg : ∀ z : ℝ,
      (∫ q : ℝ × E,
        Complex.exp (⟪μ₁, t⟫ * Complex.I) *
          Complex.exp (↑(σ * α * ⟪u, t⟫) * ↑z * Complex.I) *
          Complex.exp (↑(σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) * ↑q.1 * Complex.I) *
          Complex.exp (⟪q.2, σ • (t - ⟪u, t⟫ • u)⟫ * Complex.I) ∂(P₂.prod P₃)) =
      Complex.exp (⟪μ₁, t⟫ * Complex.I) *
        Complex.exp (↑(σ * α * ⟪u, t⟫) * ↑z * Complex.I) *
        (charFun P₂ (σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) *
          charFun P₃ (σ • (t - ⟪u, t⟫ • u))) := by
    intro z
    have hconst : ∀ q : ℝ × E,
        Complex.exp (⟪μ₁, t⟫ * Complex.I) *
          Complex.exp (↑(σ * α * ⟪u, t⟫) * ↑z * Complex.I) *
          Complex.exp (↑(σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) * ↑q.1 * Complex.I) *
          Complex.exp (⟪q.2, σ • (t - ⟪u, t⟫ • u)⟫ * Complex.I) =
        (Complex.exp (⟪μ₁, t⟫ * Complex.I) *
          Complex.exp (↑(σ * α * ⟪u, t⟫) * ↑z * Complex.I)) *
          (Complex.exp (↑(σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) * ↑q.1 * Complex.I) *
          Complex.exp (⟪q.2, σ • (t - ⟪u, t⟫ • u)⟫ * Complex.I)) := fun q ↦ by ring
    simp_rw [hconst, integral_const_mul]
    congr 1
    have hq_int : Integrable (fun q : ℝ × E ↦
        Complex.exp (↑(σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) * ↑q.1 * Complex.I) *
        Complex.exp (⟪q.2, σ • (t - ⟪u, t⟫ • u)⟫ * Complex.I)) (P₂.prod P₃) := by
      refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun q ↦ ?_)
      rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [integral_prod _ hq_int]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, charFun_apply_real, charFun_apply]
  simp_rw [hprod_wg, integral_mul_const, integral_const_mul]
  have hz_cf : (∫ z : ℝ, Complex.exp (↑(σ * α * ⟪u, t⟫) * ↑z * Complex.I) ∂P₁) =
      charFun P₁ (σ * α * ⟪u, t⟫) := (charFun_apply_real _).symm
  rw [hz_cf]
  have hcf1 : charFun P₁ (σ * α * ⟪u, t⟫) =
      Complex.exp (((σ * α * ⟪u, t⟫ * m : ℝ) : ℂ) * Complex.I -
        (((σ * α * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [show P₁ = gaussianReal m 1 from rfl, charFun_gaussianReal]
    congr 1
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul]
    push_cast
    ring
  have hcf2 : charFun P₂ (σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) =
      Complex.exp (-(((σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [show P₂ = gaussianReal 0 1 from rfl, charFun_gaussianReal]
    congr 1
    simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
      mul_zero, zero_mul, zero_sub]
    push_cast
    ring
  have hcf3 : charFun P₃ (σ • (t - ⟪u, t⟫ • u)) =
      Complex.exp (-((‖σ • (t - ⟪u, t⟫ • u)‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [show P₃ = stdGaussian E from rfl, charFun_stdGaussian]
    congr 1
    push_cast
    ring
  rw [hcf1, hcf2, hcf3, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hnorm_sq : ‖t - ⟪u, t⟫ • u‖ ^ 2 = ‖t‖ ^ 2 - 2 * ⟪u, t⟫ ^ 2 + ⟪u, t⟫ ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm t u, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsmul_sq : ‖σ • (t - ⟪u, t⟫ • u)‖ ^ 2 = σ ^ 2 * ‖t - ⟪u, t⟫ • u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsum_quad :
      (σ * α * ⟪u, t⟫) ^ 2 / 2 + (σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) ^ 2 / 2 +
        ‖σ • (t - ⟪u, t⟫ • u)‖ ^ 2 / 2 = σ ^ 2 * ‖t‖ ^ 2 / 2 := by
    by_cases hr0 : r = 0
    · have hu0 : u = 0 := by dsimp [u]; rw [hr0, inv_zero, zero_smul]
      have hα0 : α = 0 := by dsimp [α]; rw [hr0, zero_div]; split_ifs <;> simp
      simp [hu0, hα0, norm_smul, Real.norm_eq_abs, mul_pow]
    · have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg d),
          inv_mul_cancel₀ hr0]
      have hα_nonneg : 0 ≤ α := by
        dsimp [α]; split_ifs
        · exact le_rfl
        · exact le_min (div_nonneg (norm_nonneg d) (by linarith)) zero_le_one
      have hα_le : α ≤ 1 := by
        dsimp [α]; split_ifs
        · exact zero_le_one
        · exact min_le_right _ _
      have h1sub : 0 ≤ 1 - α ^ 2 := by nlinarith
      have hsq_rt : (Real.sqrt (1 - α ^ 2)) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1sub
      rw [hsmul_sq, hnorm_sq, hu_norm, one_pow, mul_one]
      have hsq_mid : (σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) ^ 2 =
          σ ^ 2 * (1 - α ^ 2) * ⟪u, t⟫ ^ 2 := by
        calc
          (σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) ^ 2
              = σ ^ 2 * (Real.sqrt (1 - α ^ 2)) ^ 2 * ⟪u, t⟫ ^ 2 := by ring
          _ = σ ^ 2 * (1 - α ^ 2) * ⟪u, t⟫ ^ 2 := by rw [hsq_rt]
      rw [mul_pow, mul_pow, hsq_mid]
      ring
  have hreal_part :
      ((((σ * α * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ) +
        (((σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ) +
        ((‖σ • (t - ⟪u, t⟫ • u)‖ ^ 2 / 2 : ℝ) : ℂ)) = ((σ ^ 2 * ‖t‖ ^ 2 / 2 : ℝ) : ℂ) := by
    exact_mod_cast hsum_quad
  have h_re_lhs :
      (⟪μ₁, t⟫ : ℂ) * Complex.I +
        (((σ * α * ⟪u, t⟫ * m : ℝ) : ℂ) * Complex.I -
          (((σ * α * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ)) +
        (-(((σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ)) +
        (-((‖σ • (t - ⟪u, t⟫ • u)‖ ^ 2 / 2 : ℝ) : ℂ)) =
      ((⟪μ₁, t⟫ + m * σ * α * ⟪u, t⟫ : ℝ) : ℂ) * Complex.I -
        ((σ ^ 2 * ‖t‖ ^ 2 / 2 : ℝ) : ℂ) := by
    calc
      (⟪μ₁, t⟫ : ℂ) * Complex.I +
          (((σ * α * ⟪u, t⟫ * m : ℝ) : ℂ) * Complex.I -
            (((σ * α * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ)) +
          (-(((σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ)) +
          (-((‖σ • (t - ⟪u, t⟫ • u)‖ ^ 2 / 2 : ℝ) : ℂ))
          = ((⟪μ₁, t⟫ : ℂ) + ((σ * α * ⟪u, t⟫ * m : ℝ) : ℂ)) * Complex.I -
              ((((σ * α * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ) +
                (((σ * Real.sqrt (1 - α ^ 2) * ⟪u, t⟫) ^ 2 / 2 : ℝ) : ℂ) +
                ((‖σ • (t - ⟪u, t⟫ • u)‖ ^ 2 / 2 : ℝ) : ℂ)) := by ring
      _ = ((⟪μ₁, t⟫ + m * σ * α * ⟪u, t⟫ : ℝ) : ℂ) * Complex.I -
            ((σ ^ 2 * ‖t‖ ^ 2 / 2 : ℝ) : ℂ) := by
        rw [hreal_part]
        push_cast
        ring
  rw [← add_assoc]
  simpa [α, u, r, d] using h_re_lhs

/-- Under `(gaussianReal 0 1) ⊗ (gaussianReal 0 1 ⊗ stdGaussian E)`, pushing forward by
`gaussianStepCouplingMap μ₁ μ₂ σ Δ` recovers the isotropic Gaussian law around $\mu_1$. -/
theorem map_gaussianStepCouplingMap_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₁ μ₂ : E) (σ Δ : ℝ) :
    ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (stdGaussian E))).map
        (fun p : ℝ × ℝ × E ↦ gaussianStepCouplingMap μ₁ μ₂ σ Δ p.1 p.2.1 p.2.2) =
      (stdGaussian E).map (fun x ↦ μ₁ + σ • x) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_gaussianStepCouplingMap μ₁ μ₂ σ Δ 0 t,
    show (fun x : E ↦ μ₁ + σ • x) = (μ₁ + ·) ∘ (σ • ·) from rfl,
    ← Measure.map_map (measurable_const_add μ₁) (measurable_const_smul σ),
    charFun_map_const_add, charFun_map_smul, charFun_stdGaussian]
  have hnorm : ((‖σ • t‖ ^ 2 / 2 : ℝ) : ℂ) = ((σ ^ 2 * ‖t‖ ^ 2 / 2 : ℝ) : ℂ) := by
    exact_mod_cast (show ‖σ • t‖ ^ 2 / 2 = σ ^ 2 * ‖t‖ ^ 2 / 2 by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
  rw [← Complex.exp_add]
  congr 1
  simp only [zero_mul, add_zero]
  rw [add_comm, sub_eq_add_neg, ← hnorm]
  push_cast
  ring

/-- When $\|\mu_2 - \mu_1\| \le \Delta$ and $\sigma \ne 0$, pushing
`(gaussianReal (Δ / σ) 1) ⊗ (gaussianReal 0 1 ⊗ stdGaussian E)` forward by
`gaussianStepCouplingMap μ₁ μ₂ σ Δ` recovers the isotropic Gaussian law around $\mu_2$. -/
theorem map_gaussianStepCouplingMap_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ₁ μ₂ : E} {σ Δ : ℝ} (hσ : σ ≠ 0) (hΔ_nonneg : 0 ≤ Δ) (hΔ : ‖μ₂ - μ₁‖ ≤ Δ) :
    ((gaussianReal (Δ / σ) 1).prod ((gaussianReal 0 1).prod (stdGaussian E))).map
        (fun p : ℝ × ℝ × E ↦ gaussianStepCouplingMap μ₁ μ₂ σ Δ p.1 p.2.1 p.2.2) =
      (stdGaussian E).map (fun x ↦ μ₂ + σ • x) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_gaussianStepCouplingMap μ₁ μ₂ σ Δ (Δ / σ) t,
    show (fun x : E ↦ μ₂ + σ • x) = (μ₂ + ·) ∘ (σ • ·) from rfl,
    ← Measure.map_map (measurable_const_add μ₂) (measurable_const_smul σ),
    charFun_map_const_add, charFun_map_smul, charFun_stdGaussian]
  have hnorm : ((‖σ • t‖ ^ 2 / 2 : ℝ) : ℂ) = ((σ ^ 2 * ‖t‖ ^ 2 / 2 : ℝ) : ℂ) := by
    exact_mod_cast (show ‖σ • t‖ ^ 2 / 2 = σ ^ 2 * ‖t‖ ^ 2 / 2 by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
  rw [← Complex.exp_add]
  congr 1
  have hmean : ⟪μ₁, t⟫ + (Δ / σ) * σ *
      (if Δ ≤ 0 then 0 else min (‖μ₂ - μ₁‖ / Δ) 1) *
      ⟪‖μ₂ - μ₁‖⁻¹ • (μ₂ - μ₁), t⟫ = ⟪μ₂, t⟫ := by
    by_cases hΔ0 : Δ ≤ 0
    · have hΔ_eq : Δ = 0 := le_antisymm hΔ0 hΔ_nonneg
      have hnorm0 : ‖μ₂ - μ₁‖ = 0 := le_antisymm (hΔ.trans_eq hΔ_eq) (norm_nonneg _)
      have hμeq : μ₂ = μ₁ := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      simp [hΔ0, hμeq]
    · have hΔpos : 0 < Δ := lt_of_not_ge hΔ0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hΔ0),
        min_eq_left (div_le_one_of_le₀ hΔ hΔpos.le)]
      by_cases hr0 : ‖μ₂ - μ₁‖ = 0
      · have hμeq : μ₂ = μ₁ := sub_eq_zero.mp (norm_eq_zero.mp hr0)
        simp [hμeq]
      · rw [real_inner_smul_left]
        have hcancel : (Δ / σ) * σ * (‖μ₂ - μ₁‖ / Δ) * ‖μ₂ - μ₁‖⁻¹ = 1 := by
          field_simp [hσ, hΔpos.ne', hr0]
        calc
          ⟪μ₁, t⟫ + (Δ / σ) * σ * (‖μ₂ - μ₁‖ / Δ) * (‖μ₂ - μ₁‖⁻¹ * ⟪μ₂ - μ₁, t⟫)
              = ⟪μ₁, t⟫ + ((Δ / σ) * σ * (‖μ₂ - μ₁‖ / Δ) * ‖μ₂ - μ₁‖⁻¹) * ⟪μ₂ - μ₁, t⟫ := by ring
          _ = ⟪μ₁, t⟫ + 1 * ⟪μ₂ - μ₁, t⟫ := by rw [hcancel]
          _ = ⟪μ₁ + (μ₂ - μ₁), t⟫ := by rw [one_mul, inner_add_left]
          _ = ⟪μ₂, t⟫ := by rw [add_sub_cancel]
  rw [hmean, add_comm, sub_eq_add_neg, ← hnorm]
  push_cast
  ring

/-- Single-step isotropic Gaussian indistinguishability on any finite-dimensional real inner
product space $E$: if $\|\mu_1 - \mu_2\| \le \Delta$ ($\Delta \ge 0$), $\sigma > 0$,
$\varepsilon \ge 0$, and $\delta_{\mathrm{BW}}(\varepsilon, (\Delta/\sigma)^2) \le \delta$, then
$(x \mapsto \mu_1 + \sigma x)_* \gamma_E \approx_{\varepsilon, \delta}
(x \mapsto \mu_2 + \sigma x)_* \gamma_E$. -/
theorem isApproxIndistinguishable_isotropicGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ₁ μ₂ : E} {σ Δ ε δ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε) (hΔ0 : 0 ≤ Δ)
    (hΔ : ‖μ₂ - μ₁‖ ≤ Δ) (hδ : balleWangGaussianDelta ε ((Δ / σ) ^ 2) ≤ δ) :
    IsApproxIndistinguishable ε δ
      ((stdGaussian E).map (fun x ↦ μ₁ + σ • x))
      ((stdGaussian E).map (fun x ↦ μ₂ + σ • x)) := by
  have h1d : IsApproxIndistinguishable ε δ (gaussianReal 0 1) (gaussianReal (Δ / σ) 1) := by
    refine isApproxIndistinguishable_gaussianReal_balleWang one_ne_zero hε ?_ hδ
    rw [zero_sub, neg_sq, NNReal.coe_one, div_one]
  let νaux : Measure (ℝ × E) := (gaussianReal 0 1).prod (stdGaussian E)
  let ψ : ℝ × ℝ × E → E := fun p ↦ gaussianStepCouplingMap μ₁ μ₂ σ Δ p.1 p.2.1 p.2.2
  have hψ : Measurable ψ :=
    (measurable_gaussianStepCouplingMap (E := E) σ Δ).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have _ : IsProbabilityMeasure νaux := inferInstance
  rw [← map_gaussianStepCouplingMap_zero μ₁ μ₂ σ Δ,
    ← map_gaussianStepCouplingMap_shift hσ.ne' hΔ0 hΔ]
  exact (h1d.prod_const_right νaux).map hψ

/-- Multivariate isotropic Gaussian indistinguishability on `EuclideanSpace ℝ ι`: if
$\|\mu_1 - \mu_2\| \le \Delta$ ($\Delta \ge 0$), $\sigma > 0$, $\varepsilon \ge 0$, and
$\delta_{\mathrm{BW}}(\varepsilon, (\Delta/\sigma)^2) \le \delta$, then
`multivariateGaussian μ₁ (σ ^ 2 • 1)` and `multivariateGaussian μ₂ (σ ^ 2 • 1)` are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_multivariateGaussian_balleWang {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ₁ μ₂ : EuclideanSpace ℝ ι} {σ Δ ε δ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hΔ0 : 0 ≤ Δ) (hΔ : ‖μ₂ - μ₁‖ ≤ Δ) (hδ : balleWangGaussianDelta ε ((Δ / σ) ^ 2) ≤ δ) :
    IsApproxIndistinguishable ε δ
      (multivariateGaussian μ₁ (σ ^ 2 • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian μ₂ (σ ^ 2 • (1 : Matrix ι ι ℝ))) := by
  have hlaw : ∀ μ : EuclideanSpace ℝ ι,
      multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ)) =
        (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ μ + σ • x) := fun μ ↦ by
    rw [← multivariateGaussian_zero_one,
      TauCeti.Probability.map_add_smul_multivariateGaussian 0 (Matrix.PosSemidef.one) μ σ,
      smul_zero, add_zero]
  rw [hlaw μ₁, hlaw μ₂]
  exact isApproxIndistinguishable_isotropicGaussian hσ hε hΔ0 hΔ hδ

/-- Multivariate isotropic Gaussian differential privacy mechanism on `EuclideanSpace ℝ ι`: if
$q : (\mathrm{Fin}\,n \to Z) \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ has
$\ell_2$-sensitivity $\Delta \ge 0$, $\sigma > 0$, $\varepsilon \ge 0$, and
$\delta_{\mathrm{BW}}(\varepsilon, (\Delta/\sigma)^2) \le \delta$, then
$S \mapsto \mathrm{multivariateGaussian}(q(S), \sigma^2 I)$ is
$(\varepsilon, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_multivariateGaussian {Z ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ σ ε δ : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hΔ0 : 0 ≤ Δ)
    (hq : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖q S' - q S‖ ≤ Δ)
    (hδ : balleWangGaussianDelta ε ((Δ / σ) ^ 2) ≤ δ) :
    IsDifferentiallyPrivate
      (fun S ↦ multivariateGaussian (q S) (σ ^ 2 • (1 : Matrix ι ι ℝ))) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact isApproxIndistinguishable_multivariateGaussian_balleWang hσ hε hΔ0 (hq S S' hAdj) hδ

end IsotropicCoupling

/-! ### Unconditional base-case and sharpness witnesses -/

section Witnesses

/-- Base-case witness on `EuclideanSpace ℝ (Fin 2)`: standard isotropic Gaussians centered at $0$
and $e_0$ are $(0, \delta_{\mathrm{BW}}(0, 1))$-indistinguishable. -/
lemma isApproxIndistinguishable_multivariateGaussian_unit_shift :
    IsApproxIndistinguishable 0 (balleWangGaussianDelta 0 1)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (multivariateGaussian (EuclideanSpace.single 0 (1 : ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp
  rw [h1]
  refine isApproxIndistinguishable_multivariateGaussian_balleWang zero_lt_one le_rfl zero_le_one
    ?_ (by norm_num)
  rw [sub_zero, PiLp.norm_single, norm_one]

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: halving the exact Balle--Wang slack causes
$(0, \delta_{\mathrm{BW}}(0, 1)/2)$-indistinguishability of $\mathcal{N}(0, I_2)$ and
$\mathcal{N}(e_0, I_2)$ to fail. -/
lemma not_isApproxIndistinguishable_multivariateGaussian_unit_shift_half :
    ¬ IsApproxIndistinguishable 0 (balleWangGaussianDelta 0 1 / 2)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (multivariateGaussian (EuclideanSpace.single 0 (1 : ℝ))
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro hInd
  have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1d : IsApproxIndistinguishable 0 (balleWangGaussianDelta 0 1 / 2)
      (gaussianReal 0 1) (gaussianReal 1 1) := by
    have hmap := hInd.map hproj
    have hm0 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ x 0) = gaussianReal 0 1 := by
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
        Measure.map_map hproj (WithLp.measurable_toLp 2 (Fin 2 → ℝ))]
      change (Measure.pi fun i : Fin 2 ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1).map
        (Function.eval 0) = gaussianReal 0 1
      rw [(measurePreserving_eval _ 0).map_eq]
      simp
    have hm1 : (multivariateGaussian (EuclideanSpace.single 0 (1 : ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).map (fun x ↦ x 0) = gaussianReal 1 1 := by
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
        Measure.map_map hproj (WithLp.measurable_toLp 2 (Fin 2 → ℝ))]
      change (Measure.pi fun i : Fin 2 ↦
        gaussianReal ((EuclideanSpace.single 0 (1 : ℝ)) i) 1).map (Function.eval 0) =
        gaussianReal 1 1
      rw [(measurePreserving_eval _ 0).map_eq]
      simp
    rwa [hm0, hm1] at hmap
  exact not_isApproxIndistinguishable_gaussianReal_unit_shift_half h1d

end Witnesses

end InformationTheory
