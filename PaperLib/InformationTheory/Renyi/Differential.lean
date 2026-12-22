module

public import PaperLib.InformationTheory.Entropy.Euclidean

/-!
# Euclidean Differential Rényi Entropy, Entropy Power, and $p$-Fisher Information

Euclidean differential Rényi entropy $\mathcal{H}_p(f)$, critical porous-medium and fast-diffusion
exponents, $p$-Rényi entropy power $\mathcal{N}_p(f)$, $p$-Fisher information $\mathcal{I}_p(f)$,
the pressure-gradient representation, the $p$-Cramér–Rao inequality and its equality
characterization, the scale-invariant Rényi–variance functional $\Lambda_{n,p}(f)$, the
generalized De Bruijn differentiation rule, and the functional power form of the $p$-Rényi
isoperimetric inequality on finite-dimensional real inner product spaces `E`.

## Main declarations

- `renyiDiffEntropy`, `renyiDiffEntropy_def`, `renyiDiffEntropy_of_ne_one`,
  `renyiDiffEntropy_one`, `exp_one_sub_mul_renyiDiffEntropy`, `integrable_rpow_dilateDensity`,
  `renyiDiffEntropy_dilateDensity`, `isotropicGaussianPDF_rpow_eq`,
  `integrable_rpow_isotropicGaussianPDF`, `integral_rpow_isotropicGaussianPDF`,
  `renyiDiffEntropy_isotropicGaussianPDF`, `tendsto_renyiDiffEntropy_isotropicGaussianPDF_one`,
  `tendsto_renyiDiffEntropy_one`.
- `criticalMassExponent`, `criticalVarianceExponent`, `sobolevThresholdExponent`,
  `criticalMassExponent_lt_criticalVarianceExponent`,
  `criticalMassExponent_lt_sobolevThresholdExponent`,
  `sobolevThresholdExponent_le_criticalVarianceExponent_of_le_two`,
  `criticalVarianceExponent_lt_sobolevThresholdExponent_of_three_le`,
  `criticalMassExponent_lt_iff`, `renyiEntropyPower`, `renyiEntropyPower_def`,
  `renyiEntropyPower_of_finrank_pos`, `renyiEntropyPower_pos`, `renyiEntropyPower_one`,
  `renyiEntropyPower_dilateDensity`, `renyiEntropyPower_eq_integral_rpow`.
- `pFisherNumerator`, `pFisherNumerator_def`, `pFisherNumerator_nonneg`,
  `pFisherNumerator_one_eq_fisherInfoQuot`, `pFisherInfo`, `pFisherInfo_def`,
  `pFisherInfo_nonneg`, `pFisherInfo_one_eq_fisherInfoQuot`, `pFisherNumerator_dilateDensity`,
  `pFisherInfo_dilateDensity`, `renyiEntropyPower_mul_pFisherInfo_dilateDensity`,
  `tendsto_pFisherInfo_one`, `fderiv_rpow_eq_mul_fderiv_rpow_sub_one`,
  `norm_fderiv_rpow_sq_div_eq_pressure_grad`, `setIntegral_pressure_grad_sq_eq_pFisherNumerator`.
- `abs_setIntegral_fderiv_rpow_apply_le_sqrt_mul_sqrt`, `p_cramerRao_ineq`,
  `p_cramerRao_exp_renyiDiffEntropy`, `p_cramerRao_eq_iff`.
- `renyiVarianceFunctional`, `renyiVarianceFunctional_def`, `renyiVarianceFunctional_apply`,
  `renyiVarianceFunctional_dilateDensity`,
  `renyiEntropyPower_div_secondMoment_rpow_eq_exp_renyiVarianceFunctional`,
  `hasDerivAt_renyiDiffEntropy_of_hasDerivAt_integral_rpow`,
  `hasDerivAt_renyiVarianceFunctional`, `renyiEntropyPower_mul_pFisherInfo_ge_iff`.

## References

* Rameesa Jan, T. R. Jan, Peer Bilal Ahmad, *Exponentiated Inverse Power Lindley Distribution
  and its Applications*, arXiv:1808.07410 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Filter MeasureTheory Real Set
open scoped Pointwise RealInnerProductSpace Topology
noncomputable section
namespace InformationTheory

section RenyiDiffEntropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Euclidean differential Rényi entropy of order `p` for `f : E → ℝ`, defined by
`(1 - p)⁻¹ * log (∫ x, (f x) ^ p)` for `p ≠ 1` and agreeing with `shannonDiffEntropy f` at
`p = 1`. -/
def renyiDiffEntropy (p : ℝ) (f : E → ℝ) : ℝ :=
  if p = 1 then shannonDiffEntropy f else (1 - p)⁻¹ * Real.log (∫ x, (f x) ^ p)

theorem renyiDiffEntropy_def (p : ℝ) (f : E → ℝ) :
    renyiDiffEntropy p f =
      if p = 1 then shannonDiffEntropy f else (1 - p)⁻¹ * Real.log (∫ x, (f x) ^ p) := rfl

theorem renyiDiffEntropy_of_ne_one {p : ℝ} (hp : p ≠ 1) (f : E → ℝ) :
    renyiDiffEntropy p f = (1 - p)⁻¹ * Real.log (∫ x, (f x) ^ p) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

@[simp, grind =] theorem renyiDiffEntropy_one (f : E → ℝ) :
    renyiDiffEntropy 1 f = shannonDiffEntropy f :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Exponential inversion of `renyiDiffEntropy` for `p ≠ 1` and strictly positive `∫ f ^ p`:
`exp ((1 - p) * H_p(f)) = ∫ x, (f x) ^ p`. -/
theorem exp_one_sub_mul_renyiDiffEntropy {p : ℝ} (hp : p ≠ 1) {f : E → ℝ}
    (hpos : 0 < ∫ x, (f x) ^ p) :
    Real.exp ((1 - p) * renyiDiffEntropy p f) = ∫ x, (f x) ^ p := by
  rw [renyiDiffEntropy_of_ne_one hp, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hp.symm),
    one_mul, Real.exp_log hpos]

/-- Mass-preserving spatial dilation (`a > 0`) preserves Lebesgue integrability of `x ↦ (f x) ^ p`
for every nonnegative `f : E → ℝ` and `p : ℝ`. -/
theorem integrable_rpow_dilateDensity {a : ℝ} (ha : 0 < a) (p : ℝ) {f : E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfp : Integrable (fun x ↦ (f x) ^ p) volume) :
    Integrable (fun x ↦ (dilateDensity a f x) ^ p) volume := by
  have hrew : (fun x : E ↦ (dilateDensity a f x) ^ p) =
      fun x ↦ (a ^ Module.finrank ℝ E) ^ p * (f (a • x)) ^ p := funext fun x ↦ by
    rw [dilateDensity_of_pos ha, Real.mul_rpow (pow_nonneg ha.le _) (hf (a • x))]
  rw [hrew]
  exact (hfp.comp_smul ha.ne').const_mul _

/-- Dilation scaling law for `renyiDiffEntropy` (`a > 0`, `p ≠ 1`, `f ≥ 0`, `∫ f ^ p > 0`):
`H_p(dilateDensity a f) = H_p(f) - finrank ℝ E * log a`. -/
theorem renyiDiffEntropy_dilateDensity {a p : ℝ} (ha : 0 < a) (hp : p ≠ 1) {f : E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hpos : 0 < ∫ x, (f x) ^ p) :
    renyiDiffEntropy p (dilateDensity a f) =
      renyiDiffEntropy p f - (Module.finrank ℝ E : ℝ) * Real.log a := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [renyiDiffEntropy_of_ne_one hp, renyiDiffEntropy_of_ne_one hp,
    integral_rpow_dilateDensity ha hf p,
    Real.log_mul (Real.rpow_pos_of_pos ha _).ne' hpos.ne', Real.log_rpow ha]
  field_simp [h1p]
  ring

/-- General Shannon limit of Euclidean differential Rényi entropy as `p → 1` (`p ≠ 1`): if
`∫ x, f x = 1` and `p ↦ ∫ x, (f x) ^ p` has derivative `∫ x, f x * log (f x)` at `p = 1`, then
`renyiDiffEntropy p f → shannonDiffEntropy f` along `𝓝[≠] 1`. -/
theorem tendsto_renyiDiffEntropy_one {f : E → ℝ} (h1 : ∫ x, f x = 1)
    (hderiv : HasDerivAt (fun p : ℝ ↦ ∫ x, (f x) ^ p) (∫ x, f x * Real.log (f x)) 1) :
    Tendsto (fun p : ℝ ↦ renyiDiffEntropy p f) (𝓝[≠] 1) (𝓝 (shannonDiffEntropy f)) := by
  have hg1 : (∫ x, (f x) ^ (1 : ℝ)) = 1 := by simp only [Real.rpow_one]; exact h1
  have hlog : HasDerivAt (fun p : ℝ ↦ Real.log (∫ x, (f x) ^ p))
      (∫ x, f x * Real.log (f x)) 1 := by
    simpa [hg1, h1] using hderiv.log (hg1.symm ▸ one_ne_zero)
  have hslope := hlog.tendsto_slope.neg
  rw [← shannonDiffEntropy_def] at hslope
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun p hp ↦ ?_)
  dsimp only
  rw [renyiDiffEntropy_of_ne_one hp, slope_def_field, hg1, Real.log_one, sub_zero, ← div_neg,
    neg_sub, div_eq_inv_mul]
end RenyiDiffEntropy

section IsotropicGaussianRenyi
section IsotropicGaussianRenyiPointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise `p`-th power identity for the isotropic Gaussian density `M_σ` (`σ > 0`, `p > 0`):
`M_σ(x) ^ p = (2πσ)^(-n(p - 1)/2) * p^(-n/2) * M_{σ/p}(x)`. -/
theorem isotropicGaussianPDF_rpow_eq {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) (x : E) :
    (isotropicGaussianPDF σ x) ^ p =
      (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) * (p - 1) / 2) *
        p ^ (-(Module.finrank ℝ E : ℝ) / 2) * isotropicGaussianPDF (σ / p) x := by
  have h2piσ : 0 < 2 * π * σ := by positivity
  rw [isotropicGaussianPDF_apply hσ, isotropicGaussianPDF_apply (div_pos hσ hp),
    Real.mul_rpow (Real.rpow_nonneg h2piσ.le _) (Real.exp_nonneg _),
    ← Real.rpow_mul h2piσ.le, ← Real.exp_mul]
  have hdiv : 2 * π * (σ / p) = (2 * π * σ) * p⁻¹ := by ring
  rw [hdiv, Real.mul_rpow h2piσ.le (inv_nonneg.mpr hp.le), Real.inv_rpow hp.le]
  have hexp1 : (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) / 2 * p) =
      (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) * (p - 1) / 2) *
        (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_add h2piσ]; congr 1; ring
  have hexp2 : -‖x‖ ^ 2 / (2 * σ) * p = -‖x‖ ^ 2 / (2 * (σ / p)) := by
    field_simp [hp.ne', hσ.ne']
  rw [hexp1, hexp2]
  have hp_ne : p ^ (-(Module.finrank ℝ E : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  set A := (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) * (p - 1) / 2)
  set B := (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  set P := p ^ (-(Module.finrank ℝ E : ℝ) / 2)
  set E_x := Real.exp (-‖x‖ ^ 2 / (2 * (σ / p)))
  field_simp [hp_ne]
end IsotropicGaussianRenyiPointwise

section IsotropicGaussianRenyiMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Integrability of `x ↦ (isotropicGaussianPDF σ x) ^ p` for `σ > 0` and `p > 0`. -/
theorem integrable_rpow_isotropicGaussianPDF {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) :
    Integrable (fun x : E ↦ (isotropicGaussianPDF σ x) ^ p) volume := by
  have hrew : (fun x : E ↦ (isotropicGaussianPDF σ x) ^ p) =
      fun x ↦ ((2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) * (p - 1) / 2) *
        p ^ (-(Module.finrank ℝ E : ℝ) / 2)) * isotropicGaussianPDF (σ / p) x :=
    funext (isotropicGaussianPDF_rpow_eq hσ hp)
  rw [hrew]
  exact (integrable_isotropicGaussianPDF (σ / p)).const_mul _

/-- Exact `Lᵖ` power integral of the isotropic Gaussian density `M_σ` (`σ > 0`, `p > 0`):
`∫ x, M_σ(x) ^ p = (2πσ)^(-n(p - 1)/2) * p^(-n/2)`. -/
theorem integral_rpow_isotropicGaussianPDF {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) :
    (∫ x : E, (isotropicGaussianPDF σ x) ^ p) =
      (2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) * (p - 1) / 2) *
        p ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  have hrew : (fun x : E ↦ (isotropicGaussianPDF σ x) ^ p) =
      fun x ↦ ((2 * π * σ) ^ (-(Module.finrank ℝ E : ℝ) * (p - 1) / 2) *
        p ^ (-(Module.finrank ℝ E : ℝ) / 2)) * isotropicGaussianPDF (σ / p) x :=
    funext (isotropicGaussianPDF_rpow_eq hσ hp)
  rw [hrew, integral_const_mul, integral_isotropicGaussianPDF (div_pos hσ hp), mul_one]

/-- Closed-form Rényi entropy of order `p > 0` (`p ≠ 1`) of the isotropic Gaussian density `M_σ`
(`σ > 0`): `H_p(M_σ) = (n / 2) * log (2πσ) - (n / 2) * (log p / (1 - p))`. -/
theorem renyiDiffEntropy_isotropicGaussianPDF {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) (hp1 : p ≠ 1) :
    renyiDiffEntropy p (isotropicGaussianPDF σ : E → ℝ) =
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * π * σ) -
        (Module.finrank ℝ E : ℝ) / 2 * (Real.log p / (1 - p)) := by
  have h2piσ : 0 < 2 * π * σ := by positivity
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  rw [renyiDiffEntropy_of_ne_one hp1, integral_rpow_isotropicGaussianPDF hσ hp,
    Real.log_mul (Real.rpow_pos_of_pos h2piσ _).ne' (Real.rpow_pos_of_pos hp _).ne',
    Real.log_rpow h2piσ, Real.log_rpow hp]
  field_simp [h1p]
  ring

/-- Convergence of the Gaussian Rényi entropy `H_p(M_σ)` to the Gaussian Shannon differential
entropy `h(M_σ)` as `p → 1` (`p ≠ 1`) for every `σ > 0`. -/
theorem tendsto_renyiDiffEntropy_isotropicGaussianPDF_one {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun p : ℝ ↦ renyiDiffEntropy p (isotropicGaussianPDF σ : E → ℝ)) (𝓝[≠] 1)
      (𝓝 (shannonDiffEntropy (isotropicGaussianPDF σ : E → ℝ))) := by
  rw [shannonDiffEntropy_isotropicGaussianPDF hσ]
  have h2piσ : 0 < 2 * π * σ := by positivity
  have hlog : Real.log (2 * π * Real.exp 1 * σ) = Real.log (2 * π * σ) + 1 := by
    rw [show 2 * π * Real.exp 1 * σ = (2 * π * σ) * Real.exp 1 by ring,
      Real.log_mul h2piσ.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog]
  have hslope : Tendsto (fun p : ℝ ↦ Real.log p / (1 - p)) (𝓝[≠] 1) (𝓝 (-1)) := by
    have hlog1 : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    refine hlog1.tendsto_slope.neg.congr' (eventually_nhdsWithin_of_forall fun p _ ↦ ?_)
    simp only [slope_def_field, Real.log_one, sub_zero, ← div_neg, neg_sub]
  have hcomb : Tendsto (fun p : ℝ ↦
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * π * σ) -
        (Module.finrank ℝ E : ℝ) / 2 * (Real.log p / (1 - p)))
      (𝓝[≠] 1) (𝓝 ((Module.finrank ℝ E : ℝ) / 2 * (Real.log (2 * π * σ) + 1))) := by
    have h2 := (tendsto_const_nhds (x := (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * π * σ))).sub
      (hslope.const_mul ((Module.finrank ℝ E : ℝ) / 2))
    convert h2 using 2
    ring
  refine hcomb.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos),
    self_mem_nhdsWithin] with p hp_pos hp_ne
  exact (renyiDiffEntropy_isotropicGaussianPDF hσ hp_pos hp_ne).symm
end IsotropicGaussianRenyiMeasure
end IsotropicGaussianRenyi

section CriticalExponentsAndEntropyPower
/-- Critical mass-conservation exponent `(n - 2) / n` for `n ≠ 0` (guarded to `0` at `n = 0`). -/
def criticalMassExponent (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((n : ℝ) - 2) / (n : ℝ)

theorem criticalMassExponent_def (n : ℕ) :
    criticalMassExponent n = if n = 0 then 0 else ((n : ℝ) - 2) / (n : ℝ) := rfl

@[simp, grind =] theorem criticalMassExponent_zero : criticalMassExponent 0 = 0 := rfl

theorem criticalMassExponent_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    criticalMassExponent n = ((n : ℝ) - 2) / (n : ℝ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- Critical finite-variance exponent `n / (n + 2)` in dimension `n`. -/
def criticalVarianceExponent (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + 2)

theorem criticalVarianceExponent_def (n : ℕ) :
    criticalVarianceExponent n = (n : ℝ) / ((n : ℝ) + 2) := rfl

@[simp, grind =] theorem criticalVarianceExponent_apply (n : ℕ) :
    criticalVarianceExponent n = (n : ℝ) / ((n : ℝ) + 2) := rfl

/-- Sobolev concavity threshold exponent `(n - 1) / n` for `n ≠ 0` (guarded to `0` at `n = 0`). -/
def sobolevThresholdExponent (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((n : ℝ) - 1) / (n : ℝ)

theorem sobolevThresholdExponent_def (n : ℕ) :
    sobolevThresholdExponent n = if n = 0 then 0 else ((n : ℝ) - 1) / (n : ℝ) := rfl

@[simp, grind =] theorem sobolevThresholdExponent_zero : sobolevThresholdExponent 0 = 0 := rfl

theorem sobolevThresholdExponent_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    sobolevThresholdExponent n = ((n : ℝ) - 1) / (n : ℝ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn

/-- For every dimension `n ≥ 1`, `criticalMassExponent n < criticalVarianceExponent n`. -/
theorem criticalMassExponent_lt_criticalVarianceExponent {n : ℕ} (hn : 1 ≤ n) :
    criticalMassExponent n < criticalVarianceExponent n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [criticalMassExponent_of_ne_zero (by omega), criticalVarianceExponent_def,
    div_lt_div_iff₀ hn_pos (by linarith)]
  nlinarith

/-- For every dimension `n ≥ 1`, `criticalMassExponent n < sobolevThresholdExponent n`. -/
theorem criticalMassExponent_lt_sobolevThresholdExponent {n : ℕ} (hn : 1 ≤ n) :
    criticalMassExponent n < sobolevThresholdExponent n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [criticalMassExponent_of_ne_zero (by omega), sobolevThresholdExponent_of_ne_zero (by omega),
    div_lt_div_iff_of_pos_right hn_pos]
  linarith

/-- In dimensions `1 ≤ n ≤ 2`, `sobolevThresholdExponent n ≤ criticalVarianceExponent n`. -/
theorem sobolevThresholdExponent_le_criticalVarianceExponent_of_le_two {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    sobolevThresholdExponent n ≤ criticalVarianceExponent n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_le : (n : ℝ) ≤ 2 := Nat.cast_le.mpr hn2
  rw [sobolevThresholdExponent_of_ne_zero (by omega), criticalVarianceExponent_def,
    div_le_div_iff₀ hn_pos (by linarith)]
  nlinarith

/-- In every dimension `n ≥ 3`, `criticalVarianceExponent n < sobolevThresholdExponent n`. -/
theorem criticalVarianceExponent_lt_sobolevThresholdExponent_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    criticalVarianceExponent n < sobolevThresholdExponent n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [criticalVarianceExponent_def, sobolevThresholdExponent_of_ne_zero (by omega),
    div_lt_div_iff₀ (by linarith) hn_pos]
  nlinarith

/-- For `n ≥ 1`, `criticalMassExponent n < p` holds iff `0 < 2 / n + p - 1`. -/
theorem criticalMassExponent_lt_iff {n : ℕ} {p : ℝ} (hn : 1 ≤ n) :
    criticalMassExponent n < p ↔ 0 < 2 / (n : ℝ) + p - 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [criticalMassExponent_of_ne_zero (by omega),
    show 2 / (n : ℝ) + p - 1 = p - ((n : ℝ) - 2) / (n : ℝ) by field_simp [hn_pos.ne']; ring,
    sub_pos]

section RenyiEntropyPower
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Euclidean `p`-Rényi entropy power `exp ((2 / n + p - 1) * H_p(f))` for `n = finrank ℝ E ≠ 0`,
guarded to `0` when `finrank ℝ E = 0`. -/
def renyiEntropyPower (p : ℝ) (f : E → ℝ) : ℝ :=
  if Module.finrank ℝ E = 0 then 0
  else Real.exp ((2 / (Module.finrank ℝ E : ℝ) + p - 1) * renyiDiffEntropy p f)

theorem renyiEntropyPower_def (p : ℝ) (f : E → ℝ) :
    renyiEntropyPower p f =
      if Module.finrank ℝ E = 0 then 0
      else Real.exp ((2 / (Module.finrank ℝ E : ℝ) + p - 1) * renyiDiffEntropy p f) := rfl

theorem renyiEntropyPower_of_finrank_pos (hdim : 0 < Module.finrank ℝ E) (p : ℝ) (f : E → ℝ) :
    renyiEntropyPower p f =
      Real.exp ((2 / (Module.finrank ℝ E : ℝ) + p - 1) * renyiDiffEntropy p f) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hdim.ne'

theorem renyiEntropyPower_pos (hdim : 0 < Module.finrank ℝ E) (p : ℝ) (f : E → ℝ) :
    0 < renyiEntropyPower p f :=
  renyiEntropyPower_of_finrank_pos hdim p f ▸ Real.exp_pos _

@[simp, grind =] theorem renyiEntropyPower_one (f : E → ℝ) :
    renyiEntropyPower 1 f = shannonEntropyPower f := by
  rw [renyiEntropyPower_def, shannonEntropyPower_def]
  split_ifs
  · rfl
  · rw [renyiDiffEntropy_one, add_sub_cancel_right]

/-- Dilation scaling law for `renyiEntropyPower` (`a > 0`, `finrank ℝ E > 0`, `p ≠ 1`, `f ≥ 0`,
`∫ f ^ p > 0`): `N_p(dilateDensity a f) = a ^ (-(2 + n * (p - 1))) * N_p(f)`. -/
theorem renyiEntropyPower_dilateDensity {a p : ℝ} (ha : 0 < a) (hdim : 0 < Module.finrank ℝ E)
    (hp : p ≠ 1) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) (hpos : 0 < ∫ x, (f x) ^ p) :
    renyiEntropyPower p (dilateDensity a f) =
      a ^ (-(2 + (Module.finrank ℝ E : ℝ) * (p - 1))) * renyiEntropyPower p f := by
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  rw [renyiEntropyPower_of_finrank_pos hdim, renyiEntropyPower_of_finrank_pos hdim,
    renyiDiffEntropy_dilateDensity ha hp hf hpos, mul_sub,
    show (2 / (Module.finrank ℝ E : ℝ) + p - 1) * ((Module.finrank ℝ E : ℝ) * Real.log a) =
      (2 + (Module.finrank ℝ E : ℝ) * (p - 1)) * Real.log a by field_simp [hn]; ring,
    sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp _),
    show -((2 + (Module.finrank ℝ E : ℝ) * (p - 1)) * Real.log a) =
      Real.log a * -(2 + (Module.finrank ℝ E : ℝ) * (p - 1)) by ring,
    ← Real.rpow_def_of_pos ha]

/-- Power-integral representation of `renyiEntropyPower` (`finrank ℝ E > 0`, `p ≠ 1`,
`∫ f ^ p > 0`): `N_p(f) = (∫ x, (f x) ^ p) ^ (-(2 / n + p - 1) / (p - 1))`. -/
theorem renyiEntropyPower_eq_integral_rpow {p : ℝ} (hdim : 0 < Module.finrank ℝ E) (hp : p ≠ 1)
    {f : E → ℝ} (hpos : 0 < ∫ x, (f x) ^ p) :
    renyiEntropyPower p f =
      (∫ x, (f x) ^ p) ^ (-(2 / (Module.finrank ℝ E : ℝ) + p - 1) / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [renyiEntropyPower_of_finrank_pos hdim, renyiDiffEntropy_of_ne_one hp,
    Real.rpow_def_of_pos hpos]
  congr 1
  field_simp [hp1, h1p]
  ring
end RenyiEntropyPower
end CriticalExponentsAndEntropyPower

section PFisherInfo
section PressureGradientPointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise pressure-gradient identity (`p ≠ 1`, `0 < f x`, `DifferentiableAt ℝ f x`):
`D(f ^ p)(x) = ((p / (p - 1)) * f x) • D(f ^ (p - 1))(x)`. -/
theorem fderiv_rpow_eq_mul_fderiv_rpow_sub_one {f : E → ℝ} {p : ℝ} {x : E} (hp : p ≠ 1)
    (hfx : 0 < f x) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y ↦ (f y) ^ p) x =
      ((p / (p - 1)) * f x) • fderiv ℝ (fun y ↦ (f y) ^ (p - 1)) x := by
  have hd1 : HasFDerivAt (fun y ↦ (f y) ^ p) ((p * (f x) ^ (p - 1)) • fderiv ℝ f x) x :=
    hf.hasFDerivAt.rpow_const (Or.inl hfx.ne')
  have hd2 : HasFDerivAt (fun y ↦ (f y) ^ (p - 1))
      (((p - 1) * (f x) ^ (p - 1 - 1)) • fderiv ℝ f x) x :=
    hf.hasFDerivAt.rpow_const (Or.inl hfx.ne')
  rw [hd1.fderiv, hd2.fderiv, smul_smul]
  congr 1
  have hrpow : (f x) ^ (p - 1) = f x * (f x) ^ (p - 1 - 1) := by
    conv_lhs => rw [show p - 1 = 1 + (p - 1 - 1) by ring, Real.rpow_add hfx, Real.rpow_one]
  rw [hrpow]
  field_simp [sub_ne_zero.mpr hp]

/-- Pointwise squared-norm pressure-gradient identity (`p ≠ 1`, `0 < f x`,
`DifferentiableAt ℝ f x`):
`‖D(f ^ p)(x)‖ ^ 2 / f x = p ^ 2 * f x * (‖D(f ^ (p - 1))(x)‖ / |p - 1|) ^ 2`. -/
theorem norm_fderiv_rpow_sq_div_eq_pressure_grad {f : E → ℝ} {p : ℝ} {x : E} (hp : p ≠ 1)
    (hfx : 0 < f x) (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x =
      p ^ 2 * f x * (‖fderiv ℝ (fun y ↦ (f y) ^ (p - 1)) x‖ / |p - 1|) ^ 2 := by
  rw [fderiv_rpow_eq_mul_fderiv_rpow_sub_one hp hfx hf, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_div, abs_of_pos hfx, mul_pow, mul_pow, div_pow, div_pow, sq_abs]
  field_simp [hfx.ne', abs_ne_zero.mpr (sub_ne_zero.mpr hp)]
end PressureGradientPointwise

section PFisherMeasure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Unnormalized `p`-Fisher numerator `∫ x in {x | 0 < f x}, ‖D(f ^ p)(x)‖ ^ 2 / f x`. -/
def pFisherNumerator (p : ℝ) (f : E → ℝ) : ℝ :=
  ∫ x in {x : E | 0 < f x}, ‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x

theorem pFisherNumerator_def (p : ℝ) (f : E → ℝ) :
    pFisherNumerator p f =
      ∫ x in {x : E | 0 < f x}, ‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x := rfl

theorem pFisherNumerator_nonneg (p : ℝ) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ pFisherNumerator p f :=
  setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (hf x))

@[simp, grind =] theorem pFisherNumerator_one_eq_fisherInfoQuot (f : E → ℝ) :
    pFisherNumerator 1 f = fisherInfoQuot f := by
  rw [pFisherNumerator_def, fisherInfoQuot_def]
  simp only [Real.rpow_one]

/-- Euclidean `p`-Fisher information `pFisherNumerator p f / ∫ x, (f x) ^ p`. -/
def pFisherInfo (p : ℝ) (f : E → ℝ) : ℝ :=
  pFisherNumerator p f / ∫ x, (f x) ^ p

theorem pFisherInfo_def (p : ℝ) (f : E → ℝ) :
    pFisherInfo p f = pFisherNumerator p f / ∫ x, (f x) ^ p := rfl

theorem pFisherInfo_nonneg (p : ℝ) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ pFisherInfo p f :=
  div_nonneg (pFisherNumerator_nonneg p hf)
    (integral_nonneg fun x ↦ Real.rpow_nonneg (hf x) p)

/-- At `p = 1` for unit-mass `f` (`∫ x, f x = 1`), `pFisherInfo 1 f` coincides with
`fisherInfoQuot f`. -/
theorem pFisherInfo_one_eq_fisherInfoQuot {f : E → ℝ} (h1 : ∫ x, f x = 1) :
    pFisherInfo 1 f = fisherInfoQuot f := by
  rw [pFisherInfo_def, pFisherNumerator_one_eq_fisherInfoQuot]
  simp only [Real.rpow_one, h1, div_one]

/-- Continuity limit of `pFisherInfo p f` to `fisherInfoQuot f` as `p → 1` when
`pFisherNumerator p f → fisherInfoQuot f` and `∫ x, (f x) ^ p → 1`. -/
theorem tendsto_pFisherInfo_one {f : E → ℝ}
    (hnum : Tendsto (fun p : ℝ ↦ pFisherNumerator p f) (𝓝 1) (𝓝 (fisherInfoQuot f)))
    (hden : Tendsto (fun p : ℝ ↦ ∫ x, (f x) ^ p) (𝓝 1) (𝓝 1)) :
    Tendsto (fun p : ℝ ↦ pFisherInfo p f) (𝓝 1) (𝓝 (fisherInfoQuot f)) := by
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv

/-- Dilation scaling law for `pFisherNumerator` (`a > 0`, `f ≥ 0`):
`J_p(dilateDensity a f) = a ^ (2 + 2 * n * (p - 1)) * J_p(f)`. -/
theorem pFisherNumerator_dilateDensity {a : ℝ} (ha : 0 < a) (p : ℝ) {f : E → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    pFisherNumerator p (dilateDensity a f) =
      a ^ (2 + 2 * (Module.finrank ℝ E : ℝ) * (p - 1)) * pFisherNumerator p f := by
  set n := Module.finrank ℝ E
  have hset : a • {x : E | 0 < dilateDensity a f x} = {y : E | 0 < f y} := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem₀ ha.ne']
    change 0 < dilateDensity a f (a⁻¹ • y) ↔ 0 < f y
    rw [dilateDensity_of_pos ha, smul_inv_smul₀ ha.ne', mul_pos_iff_of_pos_left (pow_pos ha n)]
  have hpow : (fun y : E ↦ (dilateDensity a f y) ^ p) =
      (a ^ ((n : ℝ) * p)) • fun y ↦ (f (a • y)) ^ p := funext fun y ↦ by
    rw [dilateDensity_of_pos ha, Real.mul_rpow (pow_nonneg ha.le n) (hf (a • y)),
      ← Real.rpow_natCast a n, ← Real.rpow_mul ha.le, Pi.smul_apply, smul_eq_mul]
  have hfderiv (x : E) : fderiv ℝ (fun y ↦ (dilateDensity a f y) ^ p) x =
      (a ^ ((n : ℝ) * p + 1)) • fderiv ℝ (fun z ↦ (f z) ^ p) (a • x) := by
    rw [hpow, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_comp_smul (f := fun z ↦ (f z) ^ p) a, smul_smul, Real.rpow_add_one ha.ne']
  have hrew : (fun x : E ↦
      ‖fderiv ℝ (fun y ↦ (dilateDensity a f y) ^ p) x‖ ^ 2 / dilateDensity a f x) =
      fun x ↦ a ^ (2 + (n : ℝ) * (2 * p - 1)) *
        (‖fderiv ℝ (fun z ↦ (f z) ^ p) (a • x)‖ ^ 2 / f (a • x)) := funext fun x ↦ by
    rw [hfderiv x, dilateDensity_of_pos ha, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), mul_pow,
      ← Real.rpow_natCast (a ^ ((n : ℝ) * p + 1)) 2, ← Real.rpow_mul ha.le,
      ← Real.rpow_natCast a n, mul_div_mul_comm, ← Real.rpow_sub ha]
    congr 2; push_cast; ring
  rw [pFisherNumerator_def, pFisherNumerator_def, hrew, integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos volume
      (fun z ↦ ‖fderiv ℝ (fun y ↦ (f y) ^ p) z‖ ^ 2 / f z) _ ha,
    hset, smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast a n, ← Real.rpow_neg ha.le,
    ← Real.rpow_add ha]
  congr 2; ring

/-- Dilation scaling law for `pFisherInfo` (`a > 0`, `f ≥ 0`):
`I_p(dilateDensity a f) = a ^ (2 + n * (p - 1)) * I_p(f)`. -/
theorem pFisherInfo_dilateDensity {a : ℝ} (ha : 0 < a) (p : ℝ) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) :
    pFisherInfo p (dilateDensity a f) =
      a ^ (2 + (Module.finrank ℝ E : ℝ) * (p - 1)) * pFisherInfo p f := by
  rw [pFisherInfo_def, pFisherInfo_def, pFisherNumerator_dilateDensity ha p hf,
    integral_rpow_dilateDensity ha hf p, mul_div_mul_comm, ← Real.rpow_sub ha]
  congr 2; ring

/-- Dilation invariance of the `p`-Stam product `N_p(f) * I_p(f)` (`a > 0`, `finrank ℝ E > 0`,
`p ≠ 1`, `f ≥ 0`, `∫ f ^ p > 0`). -/
theorem renyiEntropyPower_mul_pFisherInfo_dilateDensity {a p : ℝ} (ha : 0 < a)
    (hdim : 0 < Module.finrank ℝ E) (hp : p ≠ 1) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hpos : 0 < ∫ x, (f x) ^ p) :
    renyiEntropyPower p (dilateDensity a f) * pFisherInfo p (dilateDensity a f) =
      renyiEntropyPower p f * pFisherInfo p f := by
  rw [renyiEntropyPower_dilateDensity ha hdim hp hf hpos, pFisherInfo_dilateDensity ha p hf,
    mul_mul_mul_comm, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Integral equivalence between the squared `p`-pressure gradient norm and `pFisherNumerator`
(`p ≠ 1`, `{0 < f}` measurable, `f` differentiable on `{0 < f}`). -/
theorem setIntegral_pressure_grad_sq_eq_pFisherNumerator {f : E → ℝ} {p : ℝ} (hp : p ≠ 1)
    (hs : MeasurableSet {x : E | 0 < f x}) (hdiff : ∀ x, 0 < f x → DifferentiableAt ℝ f x) :
    (∫ x in {x : E | 0 < f x},
        p ^ 2 * f x * (‖fderiv ℝ (fun y ↦ (f y) ^ (p - 1)) x‖ / |p - 1|) ^ 2) =
      pFisherNumerator p f := by
  rw [pFisherNumerator_def]
  exact setIntegral_congr_fun hs fun x hx ↦
    (norm_fderiv_rpow_sq_div_eq_pressure_grad hp hx (hdiff x hx)).symm
end PFisherMeasure
end PFisherInfo

section PCramerRao
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma nullMeasurableSet_pos_of_integrable {f : E → ℝ} (hf : Integrable f volume) :
    NullMeasurableSet {x : E | 0 < f x} volume :=
  hf.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ioi

private lemma pFisher_quadratic_eq {f : E → ℝ} {p : ℝ} (hf : HasFiniteSecondMoment f)
    (hfish : IntegrableOn (fun x ↦ ‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x)
      {x : E | 0 < f x} volume)
    (hibp_int : IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ (f y) ^ p) x x)
      {x : E | 0 < f x} volume) (t : ℝ) :
    IntegrableOn (fun x ↦
        ‖fderiv ℝ (fun y ↦ (f y) ^ p) x + (t * f x) • innerSL ℝ x‖ ^ 2 / f x)
      {x : E | 0 < f x} volume ∧
      (∫ x in {x : E | 0 < f x},
          ‖fderiv ℝ (fun y ↦ (f y) ^ p) x + (t * f x) • innerSL ℝ x‖ ^ 2 / f x) =
        pFisherNumerator p f +
          2 * t * (∫ x in {x : E | 0 < f x}, fderiv ℝ (fun y ↦ (f y) ^ p) x x) +
          t ^ 2 * densitySecondMoment f := by
  have hs : NullMeasurableSet {x : E | 0 < f x} volume :=
    nullMeasurableSet_pos_of_integrable hf.1.integrable
  have hae : (fun x : E ↦
        ‖fderiv ℝ (fun y ↦ (f y) ^ p) x + (t * f x) • innerSL ℝ x‖ ^ 2 / f x) =ᵐ[
        volume.restrict {x : E | 0 < f x}]
      fun x ↦ (‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x +
        2 * t * fderiv ℝ (fun y ↦ (f y) ^ p) x x) + t ^ 2 * (‖x‖ ^ 2 * f x) := by
    filter_upwards [ae_restrict_mem₀ hs] with x hx
    change 0 < f x at hx
    set L := fderiv ℝ (fun y ↦ (f y) ^ p) x
    set φ := (InnerProductSpace.toDual ℝ E).symm
    have hmap : φ (L + (t * f x) • innerSL ℝ x) = φ L + (t * f x) • x := by
      rw [map_add, map_smul]; congr 2; exact (InnerProductSpace.toDual ℝ E).symm_apply_apply x
    have hsq : ‖L + (t * f x) • innerSL ℝ x‖ ^ 2 =
        ‖L‖ ^ 2 + 2 * (t * f x) * L x + (t * f x) ^ 2 * ‖x‖ ^ 2 := by
      rw [← φ.norm_map, hmap, norm_add_sq_real, φ.norm_map, inner_smul_right,
        InnerProductSpace.toDual_symm_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hsq]; field_simp [hx.ne']
  have h12 : IntegrableOn (fun x ↦ ‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x +
      2 * t * fderiv ℝ (fun y ↦ (f y) ^ p) x x) {x : E | 0 < f x} volume :=
    hfish.add (hibp_int.const_mul (2 * t))
  have h3 : IntegrableOn (fun x ↦ t ^ 2 * (‖x‖ ^ 2 * f x)) {x : E | 0 < f x} volume :=
    hf.2.integrableOn.const_mul (t ^ 2)
  have hm2 : (∫ x in {x : E | 0 < f x}, ‖x‖ ^ 2 * f x) = densitySecondMoment f := by
    rw [densitySecondMoment_def]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : f x = 0 := le_antisymm (not_lt.mp hx) (hf.1.nonneg x); simp [h0]
  refine ⟨(h12.add h3).congr_fun_ae hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add h12 h3, integral_add hfish (hibp_int.const_mul (2 * t)),
    integral_const_mul, integral_const_mul, hm2, pFisherNumerator_def]

/-- Pressure Cauchy–Schwarz inequality: for a probability density `f` with finite second moment,
`|∫ x in {0 < f}, D(f ^ p)(x)(x)| ≤ √(E(f)) * √(J_p(f))`. -/
theorem abs_setIntegral_fderiv_rpow_apply_le_sqrt_mul_sqrt {f : E → ℝ} {p : ℝ}
    (hf : HasFiniteSecondMoment f)
    (hfish : IntegrableOn (fun x ↦ ‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x)
      {x : E | 0 < f x} volume)
    (hibp_int : IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ (f y) ^ p) x x)
      {x : E | 0 < f x} volume) :
    |∫ x in {x : E | 0 < f x}, fderiv ℝ (fun y ↦ (f y) ^ p) x x| ≤
      Real.sqrt (densitySecondMoment f) * Real.sqrt (pFisherNumerator p f) := by
  set A := densitySecondMoment f
  set B := ∫ x in {x : E | 0 < f x}, fderiv ℝ (fun y ↦ (f y) ^ p) x x
  set C := pFisherNumerator p f
  have hquad (t : ℝ) : 0 ≤ C + 2 * t * B + t ^ 2 * A := by
    rw [← (pFisher_quadratic_eq hf hfish hibp_int t).2]
    exact setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (hf.1.nonneg x))
  have hA : 0 ≤ A := densitySecondMoment_nonneg hf.1.nonneg
  have hC : 0 ≤ C := pFisherNumerator_nonneg p hf.1.nonneg
  have hsq : B ^ 2 ≤ A * C := by
    rcases hA.eq_or_lt with hA0 | hApos
    · rw [← hA0, zero_mul]
      by_contra hB
      have hBne : B ≠ 0 := fun h0 ↦ hB (by simp [h0])
      have hev := hquad (-(C + 1) / B)
      rw [← hA0, mul_zero, add_zero] at hev
      have hsimp : C + 2 * (-(C + 1) / B) * B = -C - 2 := by field_simp [hBne]; ring
      linarith
    · have hev := mul_nonneg hApos.le (hquad (-B / A))
      have hid : A * (C + 2 * (-B / A) * B + (-B / A) ^ 2 * A) = A * C - B ^ 2 := by
        field_simp [hApos.ne']; ring
      linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt hsq

/-- **`p`-Cramér–Rao inequality**: under finite second moment, integrable `p`-Fisher numerator, and
radial power-gradient IBP `∫_{0 < f} D(f ^ p)(x)(x) = -n * ∫ f ^ p`,
`(finrank ℝ E) ^ 2 * ∫ x, (f x) ^ p ≤ densitySecondMoment f * pFisherInfo p f`. -/
theorem p_cramerRao_ineq {f : E → ℝ} {p : ℝ} (hf : HasFiniteSecondMoment f)
    (hfish : IntegrableOn (fun x ↦ ‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x)
      {x : E | 0 < f x} volume)
    (hibp : (∫ x in {x : E | 0 < f x}, fderiv ℝ (fun y ↦ (f y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x, (f x) ^ p) :
    (Module.finrank ℝ E : ℝ) ^ 2 * ∫ x, (f x) ^ p ≤
      densitySecondMoment f * pFisherInfo p f := by
  set I := ∫ x, (f x) ^ p
  have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ Real.rpow_nonneg (hf.1.nonneg x) p
  by_cases hn0 : Module.finrank ℝ E = 0
  · rw [hn0, Nat.cast_zero, zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg (densitySecondMoment_nonneg hf.1.nonneg) (pFisherInfo_nonneg p hf.1.nonneg)
  rcases hI_nn.eq_or_lt with hI0 | hIpos
  · rw [← hI0, mul_zero]
    exact mul_nonneg (densitySecondMoment_nonneg hf.1.nonneg) (pFisherInfo_nonneg p hf.1.nonneg)
  have hne : -(Module.finrank ℝ E : ℝ) * I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn0)) hIpos.ne'
  have hibp_int : IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ (f y) ^ p) x x)
      {x : E | 0 < f x} volume := Integrable.of_integral_ne_zero (hibp ▸ hne)
  have hcs := abs_setIntegral_fderiv_rpow_apply_le_sqrt_mul_sqrt hf hfish hibp_int
  rw [hibp, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hIpos] at hcs
  have hsq : ((Module.finrank ℝ E : ℝ) * I) ^ 2 ≤
      densitySecondMoment f * pFisherNumerator p f := by
    have h1 := pow_le_pow_left₀ (by positivity) hcs 2
    rwa [mul_pow (Real.sqrt _), Real.sq_sqrt (densitySecondMoment_nonneg hf.1.nonneg),
      Real.sq_sqrt (pFisherNumerator_nonneg p hf.1.nonneg)] at h1
  rw [pFisherInfo_def, ← mul_div_assoc, le_div_iff₀ hIpos]
  linarith [show ((Module.finrank ℝ E : ℝ) * I) ^ 2 = (Module.finrank ℝ E : ℝ) ^ 2 * I * I by ring]

/-- Rényi-entropy form of the `p`-Cramér–Rao inequality (`p ≠ 1`, `∫ f ^ p > 0`):
`(finrank ℝ E) ^ 2 * exp ((1 - p) * H_p(f)) ≤ densitySecondMoment f * pFisherInfo p f`. -/
theorem p_cramerRao_exp_renyiDiffEntropy {f : E → ℝ} {p : ℝ} (hp : p ≠ 1)
    (hf : HasFiniteSecondMoment f) (hpos : 0 < ∫ x, (f x) ^ p)
    (hfish : IntegrableOn (fun x ↦ ‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x)
      {x : E | 0 < f x} volume)
    (hibp : (∫ x in {x : E | 0 < f x}, fderiv ℝ (fun y ↦ (f y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x, (f x) ^ p) :
    (Module.finrank ℝ E : ℝ) ^ 2 * Real.exp ((1 - p) * renyiDiffEntropy p f) ≤
      densitySecondMoment f * pFisherInfo p f := by
  rw [exp_one_sub_mul_renyiDiffEntropy hp hpos]
  exact p_cramerRao_ineq hf hfish hibp

/-- **Equality characterization in the `p`-Cramér–Rao inequality**: for `finrank ℝ E > 0` and
`∫ f ^ p > 0`, equality holds iff a.e. on `{0 < f}` we have
`D(f ^ p)(x) = -(((n * ∫ f ^ p) / E(f)) * f x) • innerSL ℝ x`. -/
theorem p_cramerRao_eq_iff {f : E → ℝ} {p : ℝ} (hdim : 0 < Module.finrank ℝ E)
    (hf : HasFiniteSecondMoment f) (hpos : 0 < ∫ x, (f x) ^ p)
    (hfish : IntegrableOn (fun x ↦ ‖fderiv ℝ (fun y ↦ (f y) ^ p) x‖ ^ 2 / f x)
      {x : E | 0 < f x} volume)
    (hibp : (∫ x in {x : E | 0 < f x}, fderiv ℝ (fun y ↦ (f y) ^ p) x x) =
      -(Module.finrank ℝ E : ℝ) * ∫ x, (f x) ^ p) :
    (Module.finrank ℝ E : ℝ) ^ 2 * ∫ x, (f x) ^ p =
        densitySecondMoment f * pFisherInfo p f ↔
      ∀ᵐ x : E ∂volume, 0 < f x →
        fderiv ℝ (fun y ↦ (f y) ^ p) x =
          -((((Module.finrank ℝ E : ℝ) * ∫ y, (f y) ^ p) / densitySecondMoment f) * f x) •
            innerSL ℝ x := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set I : ℝ := ∫ x, (f x) ^ p
  set m2 : ℝ := densitySecondMoment f
  set c : ℝ := (n * I) / m2
  have hm2 : 0 < m2 := densitySecondMoment_pos hdim hf
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  have hibp_int : IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ (f y) ^ p) x x)
      {x : E | 0 < f x} volume :=
    Integrable.of_integral_ne_zero (hibp ▸ mul_ne_zero (neg_ne_zero.mpr hn) hpos.ne')
  obtain ⟨hint, hdef⟩ := pFisher_quadratic_eq hf hfish hibp_int c
  rw [hibp] at hdef
  have hval : pFisherNumerator p f + 2 * c * (-n * I) + c ^ 2 * m2 =
      pFisherNumerator p f - n ^ 2 * I ^ 2 / m2 := by
    dsimp only [c]; field_simp [hm2.ne']; ring
  rw [hval] at hdef
  have hs : NullMeasurableSet {x : E | 0 < f x} volume :=
    nullMeasurableSet_pos_of_integrable hf.1.integrable
  have hiff : n ^ 2 * I = m2 * pFisherInfo p f ↔ pFisherNumerator p f - n ^ 2 * I ^ 2 / m2 = 0 := by
    rw [pFisherInfo_def, sub_eq_zero, eq_div_iff hm2.ne', ← mul_div_assoc, eq_div_iff hpos.ne']
    constructor <;> intro h <;> linarith [show n ^ 2 * I * I = n ^ 2 * I ^ 2 by ring]
  rw [hiff, ← hdef,
    integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (hf.1.nonneg x)) hint]
  change (∀ᵐ x : E ∂volume.restrict {x : E | 0 < f x},
      ‖fderiv ℝ (fun y ↦ (f y) ^ p) x + (c * f x) • innerSL ℝ x‖ ^ 2 / f x = 0) ↔ _
  rw [ae_restrict_iff'₀ hs]
  refine ⟨fun hae ↦ hae.mono fun x hx hfx ↦ ?_, fun hae ↦ hae.mono fun x hx hfx ↦ ?_⟩
  · have hnorm := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (hx hfx)).resolve_right hfx.ne')
    rw [norm_eq_zero, add_eq_zero_iff_eq_neg] at hnorm
    simpa [neg_smul] using hnorm
  · simp [hx hfx, neg_smul]
end PCramerRao

section RenyiVarianceAndIsoperimetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Scale-invariant Rényi–variance functional
`Λ_{n,p}(f) = H_p(f) - (finrank ℝ E / 2) * log (densitySecondMoment f)`. -/
def renyiVarianceFunctional (p : ℝ) (f : E → ℝ) : ℝ :=
  renyiDiffEntropy p f - (Module.finrank ℝ E : ℝ) / 2 * Real.log (densitySecondMoment f)

theorem renyiVarianceFunctional_def (p : ℝ) (f : E → ℝ) :
    renyiVarianceFunctional p f =
      renyiDiffEntropy p f -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (densitySecondMoment f) := rfl

@[simp, grind =] theorem renyiVarianceFunctional_apply (p : ℝ) (f : E → ℝ) :
    renyiVarianceFunctional p f =
      renyiDiffEntropy p f -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (densitySecondMoment f) := rfl

/-- Scale invariance of `renyiVarianceFunctional` under mass-preserving dilation (`a > 0`,
`p ≠ 1`, `f ≥ 0`, `∫ f ^ p > 0`, `densitySecondMoment f > 0`). -/
theorem renyiVarianceFunctional_dilateDensity {a p : ℝ} (ha : 0 < a) (hp : p ≠ 1) {f : E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hpos : 0 < ∫ x, (f x) ^ p) (hE : 0 < densitySecondMoment f) :
    renyiVarianceFunctional p (dilateDensity a f) = renyiVarianceFunctional p f := by
  rw [renyiVarianceFunctional_def, renyiVarianceFunctional_def,
    renyiDiffEntropy_dilateDensity ha hp hf hpos, densitySecondMoment_dilateDensity ha,
    Real.log_mul (Real.rpow_pos_of_pos ha _).ne' hE.ne', Real.log_rpow ha]
  ring

/-- Exponential identity relating `N_p(f) / E(f) ^ (1 + n(p - 1)/2)` to
`exp ((2 / n + p - 1) * Λ_{n,p}(f))` (`finrank ℝ E > 0`, `densitySecondMoment f > 0`). -/
theorem renyiEntropyPower_div_secondMoment_rpow_eq_exp_renyiVarianceFunctional (p : ℝ)
    (hdim : 0 < Module.finrank ℝ E) {f : E → ℝ} (hE : 0 < densitySecondMoment f) :
    renyiEntropyPower p f /
        (densitySecondMoment f) ^ (1 + (Module.finrank ℝ E : ℝ) * (p - 1) / 2) =
      Real.exp ((2 / (Module.finrank ℝ E : ℝ) + p - 1) * renyiVarianceFunctional p f) := by
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  rw [renyiEntropyPower_of_finrank_pos hdim, renyiVarianceFunctional_def,
    Real.rpow_def_of_pos hE, ← Real.exp_sub]
  congr 1
  field_simp [hn]
  ring

/-- Generalized De Bruijn differentiation rule (`p ≠ 1`): if `0 < ∫ (v t) ^ p` and
`s ↦ ∫ (v s) ^ p` has derivative `-(p - 1) * pFisherNumerator p (v t)` at `t`, then
`s ↦ renyiDiffEntropy p (v s)` has derivative `pFisherInfo p (v t)` at `t`. -/
theorem hasDerivAt_renyiDiffEntropy_of_hasDerivAt_integral_rpow {v : ℝ → E → ℝ} {p t : ℝ}
    (hp : p ≠ 1) (hpos : 0 < ∫ x, (v t x) ^ p)
    (hderiv : HasDerivAt (fun s ↦ ∫ x, (v s x) ^ p) (-(p - 1) * pFisherNumerator p (v t)) t) :
    HasDerivAt (fun s ↦ renyiDiffEntropy p (v s)) (pFisherInfo p (v t)) t := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hfun : (fun s ↦ renyiDiffEntropy p (v s)) =
      fun s ↦ (1 - p)⁻¹ * Real.log (∫ x, (v s x) ^ p) :=
    funext fun s ↦ renyiDiffEntropy_of_ne_one hp (v s)
  rw [hfun]
  refine ((hderiv.log hpos.ne').const_mul (1 - p)⁻¹).congr_deriv ?_
  rw [pFisherInfo_def, show -(p - 1) = 1 - p by ring]
  field_simp [h1p, hpos.ne']

/-- Time derivative of `renyiVarianceFunctional p (v s)` along a flow satisfying the generalized
De Bruijn identity and nonlinear second-moment growth `d/dt E(v(t)) = 2n ∫ v(t) ^ p`. -/
theorem hasDerivAt_renyiVarianceFunctional {v : ℝ → E → ℝ} {p t : ℝ}
    (hE : 0 < densitySecondMoment (v t))
    (hH : HasDerivAt (fun s ↦ renyiDiffEntropy p (v s)) (pFisherInfo p (v t)) t)
    (hE_deriv : HasDerivAt (fun s ↦ densitySecondMoment (v s))
      (2 * (Module.finrank ℝ E : ℝ) * ∫ x, (v t x) ^ p) t) :
    HasDerivAt (fun s ↦ renyiVarianceFunctional p (v s))
      (pFisherInfo p (v t) -
        (Module.finrank ℝ E : ℝ) ^ 2 * (∫ x, (v t x) ^ p) / densitySecondMoment (v t)) t := by
  have hfun : (fun s ↦ renyiVarianceFunctional p (v s)) =
      fun s ↦ renyiDiffEntropy p (v s) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (densitySecondMoment (v s)) :=
    funext fun s ↦ renyiVarianceFunctional_def p (v s)
  rw [hfun]
  refine (hH.sub ((hE_deriv.log hE.ne').const_mul ((Module.finrank ℝ E : ℝ) / 2))).congr_deriv ?_
  field_simp [hE.ne']

/-- Equivalence between the scale-invariant `p`-Rényi isoperimetric inequality
`γ ≤ N_p(f) * I_p(f)` and its functional power form
`γ * (∫ f ^ p) ^ ((2 + 2n(p - 1)) / (n(p - 1))) ≤ pFisherNumerator p f`
(`finrank ℝ E > 0`, `p ≠ 1`, `∫ f ^ p > 0`). -/
theorem renyiEntropyPower_mul_pFisherInfo_ge_iff {p γ : ℝ} {f : E → ℝ}
    (hdim : 0 < Module.finrank ℝ E) (hp : p ≠ 1) (hpos : 0 < ∫ x, (f x) ^ p) :
    γ ≤ renyiEntropyPower p f * pFisherInfo p f ↔
      γ * (∫ x, (f x) ^ p) ^
          ((2 + 2 * (Module.finrank ℝ E : ℝ) * (p - 1)) /
            ((Module.finrank ℝ E : ℝ) * (p - 1))) ≤
        pFisherNumerator p f := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set I : ℝ := ∫ x, (f x) ^ p
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr hdim.ne'
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hrhs : renyiEntropyPower p f * pFisherInfo p f =
      pFisherNumerator p f / I ^ ((2 + 2 * n * (p - 1)) / (n * (p - 1))) := by
    rw [renyiEntropyPower_eq_integral_rpow hdim hp hpos, pFisherInfo_def, mul_div_assoc',
      mul_comm (I ^ _), div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← Real.rpow_neg_one I, ← Real.rpow_add hpos, ← Real.rpow_neg hpos.le]
    congr 1
    field_simp [hn, hp1]
    ring
  rw [hrhs, le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
end RenyiVarianceAndIsoperimetric
end InformationTheory
