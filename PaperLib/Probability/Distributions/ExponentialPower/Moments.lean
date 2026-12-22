/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.ExponentialPower.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Moments and Radial–Spherical Decomposition of Exponential Power Laws

This module develops the radial–spherical stochastic decomposition, second-moment integrability,
mean vector, and covariance matrix of multivariate exponential power distributions
`ProbabilityTheory.expPowerMeasure μ Sigma q` on `EuclideanSpace ℝ ι` for a finite nonempty index
type `ι` (`d = Fintype.card ι`), positive shape `q > 0`, and positive-definite scatter matrix
`Sigma`, verified under standard Lean axioms.

For `Z ~ expPowerMeasure 0 1 q` and any basepoint `e` on the unit sphere, the direction
`TauCeti.sphereDirection e Z` and the transformed radius `‖Z‖ ^ q` are independent, distributed
respectively as `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)` and
`gammaMeasure (d / q) (1 / 2)`. Transporting along `z ↦ μ + CFC.sqrt Sigma z` yields both the
generative representation `μ + S ^ (1 / q) • CFC.sqrt Sigma U` and the forward independence and
reconstruction theorems for the Mahalanobis quadratic form and standardized direction.

Using spherical symmetry and the radial second moment from `Basic.lean`, `expPowerMeasure μ Sigma q`
has finite second moment (`MemLp id 2`), mean `μ`, and covariance `expPowerVarScale d q • Sigma`,
where
`expPowerVarScale d q = 2 ^ (2 / q) * Γ((d + 2) / q) / (d * Γ(d / q))`.

## Main definitions

* `ProbabilityTheory.expPowerVarScale`: variance scaling constant
  `2 ^ (2 / q) * Γ((d + 2) / q) / (d * Γ(d / q))`.

## Main results

* `ProbabilityTheory.expPowerVarScale_def`, `ProbabilityTheory.expPowerVarScale_pos`,
  `ProbabilityTheory.expPowerVarScale_nonneg`, `ProbabilityTheory.expPowerVarScale_two`,
  `ProbabilityTheory.expPowerVarScale_one_one`: variance scaling identities and special values at
  `q = 2` and `(d, q) = (1, 1)`.
* `ProbabilityTheory.map_norm_rpow_expPowerMeasure_zero_one`,
  `ProbabilityTheory.map_sphereDirection_prod_norm_rpow_expPowerMeasure`: radial Gamma law and
  joint polar factorization of `expPowerMeasure 0 1 q`.
* `ProbabilityTheory.hasLaw_radial_spherical_expPowerMeasure`: generative radial–spherical
  representation of `expPowerMeasure μ Sigma q`.
* `ProbabilityTheory.hasLaw_mahalanobis_rpow_expPowerMeasure`,
  `ProbabilityTheory.hasLaw_standardizedDirection_expPowerMeasure`,
  `ProbabilityTheory.indepFun_mahalanobis_rpow_standardizedDirection_expPowerMeasure`,
  `ProbabilityTheory.indepFun_mahalanobis_standardizedDirection_expPowerMeasure`,
  `ProbabilityTheory.add_sqrt_mahalanobis_smul_standardizedDirection`,
  `ProbabilityTheory.ae_add_sqrt_mahalanobis_smul_standardizedDirection`: marginal laws,
  independence, and reconstruction of the Mahalanobis radius and standardized direction.
* `ProbabilityTheory.memLp_id_expPowerMeasure_zero_one`,
  `ProbabilityTheory.memLp_id_expPowerMeasure`, `ProbabilityTheory.integrable_id_expPowerMeasure`,
  `ProbabilityTheory.integral_id_expPowerMeasure_zero_one`,
  `ProbabilityTheory.integral_id_expPowerMeasure`: `L²` integrability and mean `μ`.
* `ProbabilityTheory.covarianceBilin_expPowerMeasure_zero_one`,
  `ProbabilityTheory.covarianceBilin_expPowerMeasure`,
  `ProbabilityTheory.covMatrix_expPowerMeasure`: covariance bilinear form and covariance matrix
  `expPowerVarScale d q • Sigma`.
* `ProbabilityTheory.covMatrix_isoExpPowerMeasure`,
  `ProbabilityTheory.integral_norm_sub_sq_expPowerMeasure`,
  `ProbabilityTheory.integral_norm_sub_sq_isoExpPowerMeasure`,
  `ProbabilityTheory.integral_eval_sub_sq_expPowerMeasure`,
  `ProbabilityTheory.integral_eval_sub_sq_isoExpPowerMeasure`: isotropic covariance and second
  central moments.

## References

* E. Gómez, M. A. Gómez-Villegas, and J. M. Marín, *A multivariate generalization of the power
  exponential family of distributions*, Communications in Statistics — Theory and Methods 27(3),
  589–600 (1998).
* Zeyuan Yu, Zhi Chang, Shiwei Lan, *Probabilistic Geodesic Flow Matching on Location-Scale
  Families*, arXiv:2609.34613 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open MeasureTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace MatrixOrder

/-! ### Variance Scaling Constant -/

section VarScale

/-- Variance scaling constant
`s_{q,d} = 2 ^ (2 / q) * Γ((d + 2) / q) / (d * Γ(d / q))`
relating the scatter matrix `Sigma` to the covariance matrix `s_{q,d} • Sigma` of a
`d`-dimensional multivariate exponential power distribution with shape `q`. -/
@[expose] def expPowerVarScale (d : ℕ) (q : ℝ) : ℝ :=
  2 ^ (2 / q) * Real.Gamma (((d : ℝ) + 2) / q) / ((d : ℝ) * Real.Gamma ((d : ℝ) / q))

/-- Definitional expansion of `expPowerVarScale d q`. -/
theorem expPowerVarScale_def (d : ℕ) (q : ℝ) :
    expPowerVarScale d q =
      2 ^ (2 / q) * Real.Gamma (((d : ℝ) + 2) / q) / ((d : ℝ) * Real.Gamma ((d : ℝ) / q)) :=
  rfl

/-- For positive dimension `d` and positive shape `q`, the variance scaling constant is strictly
positive. -/
theorem expPowerVarScale_pos {d : ℕ} {q : ℝ} (hd : 0 < d) (hq : 0 < q) :
    0 < expPowerVarScale d q := by
  rw [expPowerVarScale]
  have hG1 : 0 < Real.Gamma (((d : ℝ) + 2) / q) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((d : ℝ) / q) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- For positive shape `q`, the variance scaling constant is nonnegative in every dimension `d`. -/
theorem expPowerVarScale_nonneg (d : ℕ) {q : ℝ} (hq : 0 < q) :
    0 ≤ expPowerVarScale d q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [expPowerVarScale]
  · exact (expPowerVarScale_pos hd hq).le

/-- At shape `q = 2` and positive dimension `d`, the variance scaling constant equals `1`. -/
theorem expPowerVarScale_two {d : ℕ} (hd : 0 < d) :
    expPowerVarScale d 2 = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hhalf : (d : ℝ) / 2 ≠ 0 := by positivity
  have hG : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [expPowerVarScale, div_self two_ne_zero, Real.rpow_one,
    show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring, Real.Gamma_add_one hhalf]
  field_simp

/-- In dimension `d = 1` and shape `q = 1`, the variance scaling constant equals `8`. -/
@[simp]
theorem expPowerVarScale_one_one : expPowerVarScale 1 1 = 8 := by
  rw [expPowerVarScale, Nat.cast_one, show (1 : ℝ) / 1 = 1 by norm_num,
    show ((1 : ℝ) + 2) / 1 = (2 : ℕ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, Real.Gamma_one]
  norm_num

end VarScale

/-! ### Radial–Spherical Stochastic Decomposition -/

section RadialSpherical

private lemma nontrivial_euclideanSpace {ι : Type*} [Nonempty ι] :
    Nontrivial (EuclideanSpace ℝ ι) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by
    simpa using congrArg (fun v ↦ v i₀) h⟩⟩

private lemma map_norm_withDensity_eq_restrict_Ioi {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ((volume : Measure (EuclideanSpace ℝ ι)).withDensity fun z ↦ φ ‖z‖).map (‖·‖) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦
        (volume : Measure (EuclideanSpace ℝ ι)).toSphere univ *
          ENNReal.ofReal (r ^ (Fintype.card ι - 1)) * φ r := by
  have := nontrivial_euclideanSpace (ι := ι)
  let ψ : ℝ → ℝ≥0∞ := fun r ↦
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere univ *
      ENNReal.ofReal (r ^ (Fintype.card ι - 1)) * φ r
  have hψ : Measurable ψ := by fun_prop
  ext t ht
  have hind_eq : ∀ z : EuclideanSpace ℝ ι,
      ((‖·‖) ⁻¹' t).indicator (fun z ↦ φ ‖z‖) z = t.indicator φ ‖z‖ := fun z ↦ by
    by_cases hz : ‖z‖ ∈ t <;> simp [hz]
  rw [Measure.map_apply measurable_norm ht, withDensity_apply _ (measurable_norm ht),
    ← lintegral_indicator (measurable_norm ht)]
  simp_rw [hind_eq]
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (f := fun z : EuclideanSpace ℝ ι ↦ t.indicator φ ‖z‖)
    ((hφ.indicator ht).comp measurable_norm)]
  have hray : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1)) *
          t.indicator φ ‖r • (u : EuclideanSpace ℝ ι)‖) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Fintype.card ι - 1)) * t.indicator φ r := fun u ↦ by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hnr : ‖r • (u : EuclideanSpace ℝ ι)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
    rw [finrank_euclideanSpace, hnr]
  simp_rw [hray, lintegral_const]
  have hm : Measurable fun r : ℝ ↦
      ENNReal.ofReal (r ^ (Fintype.card ι - 1)) * t.indicator φ r :=
    (measurable_id.pow_const _).ennreal_ofReal.mul (hφ.indicator ht)
  rw [mul_comm _ ((volume : Measure (EuclideanSpace ℝ ι)).toSphere univ),
    ← lintegral_const_mul _ hm]
  have hψ_ind : ∀ r : ℝ,
      (volume : Measure (EuclideanSpace ℝ ι)).toSphere univ *
          (ENNReal.ofReal (r ^ (Fintype.card ι - 1)) * t.indicator φ r) =
        t.indicator ψ r := fun r ↦ by
    by_cases hr : r ∈ t <;> simp [hr, ψ, mul_assoc]
  simp_rw [hψ_ind]
  rw [lintegral_indicator ht, withDensity_apply ψ ht]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_sqrt_ne_zero {Sigma : Matrix ι ι ℝ} (hS : Sigma.PosDef) :
    (CFC.sqrt Sigma).det ≠ 0 := by
  have hdetR : (CFC.sqrt Sigma).det = √Sigma.det := by simpa using hS.posSemidef.det_sqrt
  rw [hdetR]
  exact (Real.sqrt_pos.mpr hS.det_pos).ne'

private lemma inner_inv_toEuclideanLin_eq_norm_sq {Sigma : Matrix ι ι ℝ} (hS : Sigma.PosDef)
    (z : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt Sigma)⁻¹) z‖ ^ 2 =
      ⟪z, Sigma⁻¹.toEuclideanLin z⟫ := by
  have hR : (CFC.sqrt Sigma).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sigma)
  have hRR : CFC.sqrt Sigma * CFC.sqrt Sigma = Sigma :=
    CFC.sqrt_mul_sqrt_self Sigma hS.posSemidef.nonneg
  have hconj : ((CFC.sqrt Sigma)⁻¹).conjTranspose * 1 * (CFC.sqrt Sigma)⁻¹ = Sigma⁻¹ := by
    rw [mul_one, hR.isHermitian.inv.eq, ← Matrix.mul_inv_rev, hRR]
  rw [Matrix.toEuclideanCLM_apply, ← real_inner_self_eq_norm_sq, ← hconj,
    ← Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt Sigma)⁻¹ 1 z]
  simp

/-- For `[Nonempty ι]` and `0 < q`, raising the Euclidean norm of a standard multivariate
exponential power vector `Z ~ expPowerMeasure 0 1 q` to the `q`-th power yields a
`gammaMeasure (d / q) (1 / 2)` variable, where `d = Fintype.card ι`. -/
theorem map_norm_rpow_expPowerMeasure_zero_one [Nonempty ι] {q : ℝ} (hq : 0 < q) :
    (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q).map (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ q) =
      gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2) := by
  have := nontrivial_euclideanSpace (ι := ι)
  have hd_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hd_real : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hd_pos
  let φ : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (expPowerNormConst (Fintype.card ι) q * Real.exp (-r ^ q / 2))
  let ψ : ℝ → ℝ≥0∞ := fun r ↦
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere univ *
      ENNReal.ofReal (r ^ (Fintype.card ι - 1)) * φ r
  have hφ : Measurable φ := by fun_prop
  have hmeas : expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q =
      volume.withDensity fun z : EuclideanSpace ℝ ι ↦ φ ‖z‖ := by
    rw [expPowerMeasure_def]
    congr 1
    funext z
    rw [expPowerPDF_def, expPowerPDFReal_zero_one hq]
  have himage : (fun r : ℝ ↦ r ^ q) '' Ioi 0 = Ioi 0 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y ^ (1 / q), Real.rpow_pos_of_pos hy _, ?_⟩⟩
    · rintro ⟨r, hr, rfl⟩
      exact Real.rpow_pos_of_pos hr q
    · dsimp only
      rw [one_div, Real.rpow_inv_rpow (le_of_lt hy) hq.ne']
  have hinj : InjOn (fun r : ℝ ↦ r ^ q) (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ h
    have h1 : (r₁ ^ q) ^ (1 / q) = (r₂ ^ q) ^ (1 / q) := congrArg (· ^ (1 / q)) h
    rwa [one_div, Real.rpow_rpow_inv (le_of_lt hr₁) hq.ne',
      Real.rpow_rpow_inv (le_of_lt hr₂) hq.ne'] at h1
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ q) (q * r ^ (q - 1)) (Ioi 0) r := fun r hr ↦ by
    simpa using ((hasDerivAt_id r).rpow_const (Or.inl (ne_of_gt hr))).hasDerivWithinAt
  have hweight : ψ =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r ↦
      ENNReal.ofReal |q * r ^ (q - 1)| *
        gammaPDF ((Fintype.card ι : ℝ) / q) (1 / 2) (r ^ q) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr_pos : 0 < r := hr
    have hG2 : Real.Gamma ((Fintype.card ι : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    dsimp only [ψ, φ]
    rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace,
      gammaPDF_of_nonneg (Real.rpow_nonneg hr_pos.le q),
      abs_of_pos (mul_pos hq (Real.rpow_pos_of_pos hr_pos _)),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [expPowerNormConst_def]
    have hpi : Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
        Real.pi ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
      rw [neg_div, ← Real.rpow_add Real.pi_pos, add_neg_cancel, Real.rpow_zero]
    have hhalf : (1 / 2 : ℝ) ^ ((Fintype.card ι : ℝ) / q) =
        2 ^ (-(Fintype.card ι : ℝ) / q) := by
      rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_div]
    have hrpow1 : (r ^ q) ^ ((Fintype.card ι : ℝ) / q - 1) =
        r ^ ((Fintype.card ι : ℝ) - q) := by
      rw [← Real.rpow_mul hr_pos.le]
      congr 1
      field_simp
    have hrpow2 : r ^ (q - 1) * r ^ ((Fintype.card ι : ℝ) - q) = r ^ (Fintype.card ι - 1) := by
      rw [← Real.rpow_add hr_pos, ← Real.rpow_natCast r (Fintype.card ι - 1),
        Nat.cast_sub hd_pos, Nat.cast_one]
      congr 1
      ring
    have hexp : -r ^ q / 2 = -(1 / 2 * r ^ q) := by ring
    rw [hhalf, hrpow1, hexp]
    calc
      2 * Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.Gamma ((Fintype.card ι : ℝ) / 2) *
          r ^ (Fintype.card ι - 1) *
          (q * Real.Gamma ((Fintype.card ι : ℝ) / 2) /
            (2 * Real.Gamma ((Fintype.card ι : ℝ) / q)) *
            2 ^ (-(Fintype.card ι : ℝ) / q) * Real.pi ^ (-(Fintype.card ι : ℝ) / 2) *
            Real.exp (-(1 / 2 * r ^ q)))
        = q * (2 / 2) *
            (Real.Gamma ((Fintype.card ι : ℝ) / 2) / Real.Gamma ((Fintype.card ι : ℝ) / 2)) *
            (Real.pi ^ ((Fintype.card ι : ℝ) / 2) *
              Real.pi ^ (-(Fintype.card ι : ℝ) / 2)) *
            2 ^ (-(Fintype.card ι : ℝ) / q) / Real.Gamma ((Fintype.card ι : ℝ) / q) *
            r ^ (Fintype.card ι - 1) * Real.exp (-(1 / 2 * r ^ q)) := by ring
      _ = q * 1 * 1 * 1 * 2 ^ (-(Fintype.card ι : ℝ) / q) /
            Real.Gamma ((Fintype.card ι : ℝ) / q) *
            (r ^ (q - 1) * r ^ ((Fintype.card ι : ℝ) - q)) *
            Real.exp (-(1 / 2 * r ^ q)) := by
          rw [div_self two_ne_zero, div_self hG2, hpi, hrpow2]
      _ = q * r ^ (q - 1) *
            (2 ^ (-(Fintype.card ι : ℝ) / q) / Real.Gamma ((Fintype.card ι : ℝ) / q) *
              r ^ ((Fintype.card ι : ℝ) - q) * Real.exp (-(1 / 2 * r ^ q))) := by ring
  have hcomp : (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ q) = (fun r : ℝ ↦ r ^ q) ∘ (‖·‖) := rfl
  rw [hmeas, hcomp, ← Measure.map_map (by fun_prop) measurable_norm,
    map_norm_withDensity_eq_restrict_Ioi hφ, withDensity_congr_ae hweight,
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi hderiv hinj,
    himage, ← TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi]

/-- **Standard joint polar decomposition**: for `[Nonempty ι]`, `0 < q`, and unit vector `e`,
pushing `expPowerMeasure 0 1 q` forward along `z ↦ (TauCeti.sphereDirection e z, ‖z‖ ^ q)`
yields `(uniformSphereMeasure (EuclideanSpace ℝ ι)).prod (gammaMeasure (d / q) (1 / 2))`. -/
theorem map_sphereDirection_prod_norm_rpow_expPowerMeasure [Nonempty ι] {q : ℝ} (hq : 0 < q)
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q).map
        (fun z ↦ (TauCeti.sphereDirection e z, ‖z‖ ^ q)) =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).prod
        (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)) := by
  have := nontrivial_euclideanSpace (ι := ι)
  have hprob := isProbabilityMeasure_expPowerMeasure (ι := ι) hq Matrix.PosDef.one 0
  let φ : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (expPowerNormConst (Fintype.card ι) q * Real.exp (-r ^ q / 2))
  have hmeas : expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q =
      volume.withDensity fun z : EuclideanSpace ℝ ι ↦ φ ‖z‖ := by
    rw [expPowerMeasure_def]
    congr 1
    funext z
    rw [expPowerPDF_def, expPowerPDFReal_zero_one hq]
  have hfin :
      IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ ι)).withDensity fun z ↦ φ ‖z‖) :=
    hmeas ▸ inferInstance
  have hpolar := TauCeti.Probability.map_sphereDirection_prod_norm_withDensity e (φ := φ)
    (by fun_prop)
  rw [← hmeas] at hpolar
  have hcomp : (fun z : EuclideanSpace ℝ ι ↦ (TauCeti.sphereDirection e z, ‖z‖ ^ q)) =
      Prod.map id (fun r : ℝ ↦ r ^ q) ∘ fun z ↦ (TauCeti.sphereDirection e z, ‖z‖) := rfl
  rw [hcomp, ← Measure.map_map (measurable_id.prodMap (by fun_prop))
    ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm), hpolar,
    ← Measure.map_prod_map_of_aemeasurable _ _ aemeasurable_id (by fun_prop),
    Measure.map_id, Measure.map_map (by fun_prop) measurable_norm]
  exact congrArg _ (map_norm_rpow_expPowerMeasure_zero_one hq)

/-- **Generative radial–spherical representation**: if `S ~ gammaMeasure (d / q) (1 / 2)` and
`U ~ uniformSphereMeasure (EuclideanSpace ℝ ι)` are independent, then
`μ + S ^ (1 / q) • CFC.sqrt Sigma U` has law `expPowerMeasure μ Sigma q`. -/
theorem hasLaw_radial_spherical_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    HasLaw
      (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        μ + p.1 ^ (1 / q) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma) (p.2 : EuclideanSpace ℝ ι))
      (expPowerMeasure μ Sigma q)
      ((gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))) := by
  have := nontrivial_euclideanSpace (ι := ι)
  let f : ℝ × Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → EuclideanSpace ℝ ι := fun p ↦
    μ + p.1 ^ (1 / q) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma) (p.2 : EuclideanSpace ℝ ι)
  have hf_meas : Measurable f := by fun_prop
  refine ⟨hf_meas.aemeasurable, ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
    ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [PiLp.norm_single]⟩
  have hprod :
      (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)).prod
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) =
        (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q).map
          (fun z ↦ (‖z‖ ^ q, TauCeti.sphereDirection e z)) := by
    rw [← Measure.prod_swap, ← map_sphereDirection_prod_norm_rpow_expPowerMeasure hq e,
      Measure.map_map measurable_swap
        ((TauCeti.measurable_sphereDirection e).prodMk (by fun_prop))]
    rfl
  rw [hprod, Measure.map_map hf_meas
    ((by fun_prop : Measurable fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ q).prodMk
      (TauCeti.measurable_sphereDirection e))]
  have hcomp :
      f ∘ (fun z : EuclideanSpace ℝ ι ↦ (‖z‖ ^ q, TauCeti.sphereDirection e z)) =
        fun z : EuclideanSpace ℝ ι ↦
          μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma) z := by
    funext z
    simp only [Function.comp_apply, f]
    rw [one_div, Real.rpow_rpow_inv (norm_nonneg z) hq.ne',
      ← ContinuousLinearMap.map_smul, TauCeti.norm_smul_sphereDirection e z]
  rw [hcomp, map_affine_expPowerMeasure_zero_one hq hS μ]

private lemma hasLaw_standardized_expPowerMeasure {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    HasLaw
      (fun x : EuclideanSpace ℝ ι ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt Sigma)⁻¹) (x - μ))
      (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q)
      (expPowerMeasure μ Sigma q) := by
  have hLdet : (CFC.sqrt Sigma).det ≠ 0 := det_sqrt_ne_zero hS
  have hLunit : IsUnit (CFC.sqrt Sigma).det := isUnit_iff_ne_zero.mpr hLdet
  have hLinv_det : (CFC.sqrt Sigma)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hLdet
  refine ⟨by fun_prop, ?_⟩
  rw [← map_affine_expPowerMeasure_zero_one hq hS μ,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      (fun x : EuclideanSpace ℝ ι ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt Sigma)⁻¹) (x - μ)) ∘
        (fun z : EuclideanSpace ℝ ι ↦
          μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma) z) = id := by
    funext z
    simp only [Function.comp_apply, add_sub_cancel_left, id_eq]
    have hinv2 : ((CFC.sqrt Sigma)⁻¹)⁻¹ = CFC.sqrt Sigma :=
      Matrix.nonsing_inv_nonsing_inv (CFC.sqrt Sigma) hLunit
    have happ := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hLinv_det z
    rwa [hinv2] at happ
  rw [hcomp, Measure.map_id]

private lemma hasLaw_standardizedDirection_prod_mahalanobis_rpow [Nonempty ι]
    {q : ℝ} {Sigma : Matrix ι ι ℝ} (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι)
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    HasLaw
      (fun x : EuclideanSpace ℝ ι ↦
        (TauCeti.sphereDirection e
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt Sigma)⁻¹) (x - μ)),
          ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ (q / 2)))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).prod
        (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)))
      (expPowerMeasure μ Sigma q) := by
  have hjoint :
      HasLaw
        (fun z : EuclideanSpace ℝ ι ↦ (TauCeti.sphereDirection e z, ‖z‖ ^ q))
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).prod
          (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)))
        (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) :=
    ⟨((TauCeti.measurable_sphereDirection e).prodMk (by fun_prop)).aemeasurable,
      map_sphereDirection_prod_norm_rpow_expPowerMeasure hq e⟩
  have hcomp := hjoint.fun_comp (hasLaw_standardized_expPowerMeasure hq hS μ)
  refine hcomp.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← inner_inv_toEuclideanLin_eq_norm_sq hS (x - μ),
    Real.sq_rpow_div_two (norm_nonneg _) q]

/-- Under `expPowerMeasure μ Sigma q`, the `(q / 2)`-th power of the Mahalanobis quadratic form
`⟪x - μ, Sigma⁻¹ (x - μ)⟫ ^ (q / 2)` has law `gammaMeasure (d / q) (1 / 2)`. -/
theorem hasLaw_mahalanobis_rpow_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ (q / 2))
      (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2))
      (expPowerMeasure μ Sigma q) := by
  have hnorm :
      HasLaw (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ q)
        (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2))
        (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) :=
    ⟨by fun_prop, map_norm_rpow_expPowerMeasure_zero_one hq⟩
  refine (hnorm.fun_comp (hasLaw_standardized_expPowerMeasure hq hS μ)).congr
    (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← inner_inv_toEuclideanLin_eq_norm_sq hS (x - μ),
    Real.sq_rpow_div_two (norm_nonneg _) q]

/-- Under `expPowerMeasure μ Sigma q`, the standardized direction
`TauCeti.sphereDirection e ((CFC.sqrt Sigma)⁻¹ (x - μ))` is uniformly distributed on the unit
sphere. -/
theorem hasLaw_standardizedDirection_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι)
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    HasLaw
      (fun x : EuclideanSpace ℝ ι ↦
        TauCeti.sphereDirection e
          (Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt Sigma)⁻¹) (x - μ)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))
      (expPowerMeasure μ Sigma q) := by
  have := isProbabilityMeasure_gammaMeasure (a := (Fintype.card ι : ℝ) / q) (r := 1 / 2)
    (div_pos (Nat.cast_pos.mpr Fintype.card_pos) hq) one_half_pos
  exact (measurePreserving_fst.hasLaw).fun_comp
    (hasLaw_standardizedDirection_prod_mahalanobis_rpow hq hS μ e)

/-- Under `expPowerMeasure μ Sigma q`, the Gamma-distributed power
`⟪x - μ, Sigma⁻¹ (x - μ)⟫ ^ (q / 2)` and the standardized unit-sphere direction are
independent. -/
theorem indepFun_mahalanobis_rpow_standardizedDirection_expPowerMeasure [Nonempty ι]
    {q : ℝ} {Sigma : Matrix ι ι ℝ} (hq : 0 < q) (hS : Sigma.PosDef)
    (μ : EuclideanSpace ℝ ι) (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    IndepFun
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ (q / 2))
      (fun x : EuclideanSpace ℝ ι ↦
        TauCeti.sphereDirection e
          (Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt Sigma)⁻¹) (x - μ)))
      (expPowerMeasure μ Sigma q) := by
  have := isProbabilityMeasure_expPowerMeasure hq hS μ
  have hind := (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_standardizedDirection_expPowerMeasure hq hS μ e)
    (hasLaw_mahalanobis_rpow_expPowerMeasure hq hS μ)).2
    (hasLaw_standardizedDirection_prod_mahalanobis_rpow hq hS μ e)
  exact hind.symm

/-- Under `expPowerMeasure μ Sigma q`, the Mahalanobis quadratic form `⟪x - μ, Sigma⁻¹ (x - μ)⟫`
and the standardized unit-sphere direction are independent. -/
theorem indepFun_mahalanobis_standardizedDirection_expPowerMeasure [Nonempty ι]
    {q : ℝ} {Sigma : Matrix ι ι ℝ} (hq : 0 < q) (hS : Sigma.PosDef)
    (μ : EuclideanSpace ℝ ι) (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    IndepFun
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫)
      (fun x : EuclideanSpace ℝ ι ↦
        TauCeti.sphereDirection e
          (Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt Sigma)⁻¹) (x - μ)))
      (expPowerMeasure μ Sigma q) := by
  have hind := indepFun_mahalanobis_rpow_standardizedDirection_expPowerMeasure hq hS μ e
  have hcomp :
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫) =
        (fun t : ℝ ↦ t ^ (2 / q)) ∘
          fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ (q / 2) := by
    funext x
    have hnn : 0 ≤ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ := by
      rw [← inner_inv_toEuclideanLin_eq_norm_sq hS (x - μ)]
      exact sq_nonneg _
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hnn, show (q / 2) * (2 / q) = 1 by field_simp, Real.rpow_one]
  rw [hcomp]
  exact hind.comp (by fun_prop) measurable_id

/-- Pointwise polar reconstruction in Mahalanobis coordinates: for positive-definite `Sigma`, every
`x : EuclideanSpace ℝ ι` is recovered from its Mahalanobis radius and standardized unit-sphere
direction. -/
theorem add_sqrt_mahalanobis_smul_standardizedDirection {Sigma : Matrix ι ι ℝ}
    (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι)
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (x : EuclideanSpace ℝ ι) :
    μ + Real.sqrt ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ •
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma)
          (TauCeti.sphereDirection e
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt Sigma)⁻¹) (x - μ)) :
            EuclideanSpace ℝ ι) =
      x := by
  rw [← inner_inv_toEuclideanLin_eq_norm_sq hS (x - μ), Real.sqrt_sq (norm_nonneg _),
    ← ContinuousLinearMap.map_smul, TauCeti.norm_smul_sphereDirection,
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (det_sqrt_ne_zero hS),
    add_sub_cancel]

/-- Almost-everywhere radial–spherical reconstruction under `expPowerMeasure μ Sigma q`. -/
theorem ae_add_sqrt_mahalanobis_smul_standardizedDirection {Sigma : Matrix ι ι ℝ}
    (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι)
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (q : ℝ) :
    ∀ᵐ x ∂(expPowerMeasure μ Sigma q),
      μ + Real.sqrt ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma)
            (TauCeti.sphereDirection e
              (Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt Sigma)⁻¹) (x - μ)) :
              EuclideanSpace ℝ ι) =
        x :=
  ae_of_all _ (add_sqrt_mahalanobis_smul_standardizedDirection hS μ e)

end RadialSpherical

/-! ### Moments and Covariance -/

section MomentsAndCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The identity map is `L²`-integrable under the standard multivariate exponential power law
`expPowerMeasure 0 1 q` for `[Nonempty ι]` and `0 < q`. -/
theorem memLp_id_expPowerMeasure_zero_one [Nonempty ι] {q : ℝ} (hq : 0 < q) :
    MemLp id 2 (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  have hα : -(Fintype.card ι : ℝ) < 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  simpa [Real.rpow_two] using integrable_norm_rpow_expPowerMeasure_zero_one (ι := ι) hq hα

/-- The identity map is `L²`-integrable under `expPowerMeasure μ Sigma q` for `[Nonempty ι]`,
`0 < q`, and `Sigma.PosDef`. -/
theorem memLp_id_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    MemLp id 2 (expPowerMeasure μ Sigma q) := by
  have := isProbabilityMeasure_expPowerMeasure (ι := ι) hq Matrix.PosDef.one 0
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma)
  let T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ μ + L z
  rw [← map_affine_expPowerMeasure_zero_one hq hS μ,
    memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  have hadd : (id ∘ T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = (fun _ ↦ μ) + ⇑L := rfl
  rw [hadd]
  exact (memLp_const μ).add (L.comp_memLp' (memLp_id_expPowerMeasure_zero_one hq))

/-- The identity map is Bochner integrable under `expPowerMeasure μ Sigma q` for `[Nonempty ι]`,
`0 < q`, and `Sigma.PosDef`. -/
theorem integrable_id_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    Integrable id (expPowerMeasure μ Sigma q) :=
  (memLp_id_expPowerMeasure hq hS μ).integrable one_le_two

/-- The mean of the standard multivariate exponential power law `expPowerMeasure 0 1 q` is `0`. -/
@[simp]
theorem integral_id_expPowerMeasure_zero_one (q : ℝ) :
    ∫ z : EuclideanSpace ℝ ι, z ∂(expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) = 0 := by
  have hsym : IsSphericallySymmetric
      (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) := by
    simpa using isSphericallySymmetric_expPowerMeasure_zero_smul (ι := ι) 1 q
  have : (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q).IsNegInvariant :=
    ⟨hsym.map_neg_eq_self⟩
  exact integral_eq_zero_of_odd (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- The mean of `expPowerMeasure μ Sigma q` is `μ`. -/
@[simp]
theorem integral_id_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, x ∂(expPowerMeasure μ Sigma q) = μ := by
  have := isProbabilityMeasure_expPowerMeasure (ι := ι) hq Matrix.PosDef.one 0
  have hint : Integrable (fun z : EuclideanSpace ℝ ι ↦ z)
      (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) :=
    (memLp_id_expPowerMeasure_zero_one hq).integrable one_le_two
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma)
  rw [← map_affine_expPowerMeasure_zero_one hq hS μ,
    integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const μ) (L.integrable_comp hint),
    integral_const, probReal_univ, one_smul, L.integral_comp_comm hint,
    integral_id_expPowerMeasure_zero_one q, map_zero, add_zero]

/-- The covariance bilinear form of `expPowerMeasure 0 1 q` is `expPowerVarScale d q • innerSL ℝ`.
-/
theorem covarianceBilin_expPowerMeasure_zero_one [Nonempty ι] {q : ℝ} (hq : 0 < q) :
    covarianceBilin (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) =
      expPowerVarScale (Fintype.card ι) q • innerSL ℝ := by
  have := isProbabilityMeasure_expPowerMeasure (ι := ι) hq Matrix.PosDef.one 0
  have hsym : IsSphericallySymmetric
      (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) := by
    simpa using isSphericallySymmetric_expPowerMeasure_zero_smul (ι := ι) 1 q
  rw [TauCeti.covarianceBilin_eq_smul_innerSL hsym, finrank_euclideanSpace]
  congr 1
  have hα : -(Fintype.card ι : ℝ) < 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have h2 := integral_norm_rpow_expPowerMeasure_zero_one (ι := ι) hq hα
  simp only [Real.rpow_two] at h2
  rw [h2, expPowerVarScale_def]
  ring

/-- The covariance bilinear form of `expPowerMeasure μ Sigma q` evaluates on `u, v` to
`expPowerVarScale (Fintype.card ι) q * (u ⬝ᵥ Sigma *ᵥ v)`. -/
theorem covarianceBilin_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ u v : EuclideanSpace ℝ ι) :
    covarianceBilin (expPowerMeasure μ Sigma q) u v =
      expPowerVarScale (Fintype.card ι) q * (u ⬝ᵥ Sigma *ᵥ v) := by
  have := isProbabilityMeasure_expPowerMeasure (ι := ι) hq Matrix.PosDef.one 0
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt Sigma)
  have hcomp : (fun z : EuclideanSpace ℝ ι ↦ μ + L z) = (fun z ↦ μ + z) ∘ L := rfl
  rw [← map_affine_expPowerMeasure_zero_one hq hS μ, hcomp,
    ← Measure.map_map (measurable_const_add μ) (by fun_prop),
    covarianceBilin_map_const_add,
    covarianceBilin_map (memLp_id_expPowerMeasure_zero_one hq),
    covarianceBilin_expPowerMeasure_zero_one hq]
  have hinner :
      (innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
          (L.adjoint u) (L.adjoint v) =
        ⟪L.adjoint u, L.adjoint v⟫ :=
    innerSL_apply_apply (𝕜 := ℝ) (L.adjoint u) (L.adjoint v)
  rw [smul_apply, smul_apply, smul_eq_mul, hinner]
  congr 1
  rw [ContinuousLinearMap.adjoint_inner_left,
    ((CFC.sqrt_nonneg Sigma).isSelfAdjoint.map _).adjoint_eq,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self Sigma hS.posSemidef.nonneg, Matrix.inner_toEuclideanCLM]

/-- The covariance matrix `TauCeti.covMatrix (expPowerMeasure μ Sigma q)` equals
`expPowerVarScale (Fintype.card ι) q • Sigma`. -/
theorem covMatrix_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (expPowerMeasure μ Sigma q) =
      expPowerVarScale (Fintype.card ι) q • Sigma := by
  ext i j
  rw [TauCeti.covMatrix_apply]
  have hi : (fun x : EuclideanSpace ℝ ι ↦ x i) =
      fun x ↦ ⟪EuclideanSpace.basisFun ι ℝ i, x⟫ := by
    ext x
    rw [EuclideanSpace.basisFun_inner]
  have hj : (fun x : EuclideanSpace ℝ ι ↦ x j) =
      fun x ↦ ⟪EuclideanSpace.basisFun ι ℝ j, x⟫ := by
    ext x
    rw [EuclideanSpace.basisFun_inner]
  rw [hi, hj, ← covarianceBilin_apply_eq_cov (memLp_id_expPowerMeasure hq hS μ),
    covarianceBilin_expPowerMeasure hq hS μ]
  simp

/-- Covariance matrix of the isotropic exponential power law `expPowerMeasure μ ((σ ^ 2) • 1) q`.
-/
theorem covMatrix_isoExpPowerMeasure [Nonempty ι] {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) =
      (expPowerVarScale (Fintype.card ι) q * σ ^ 2) • (1 : Matrix ι ι ℝ) := by
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  rw [covMatrix_expPowerMeasure hq hS μ, smul_smul]

/-- Total second central moment `E ‖X - μ‖ ^ 2` of `expPowerMeasure μ Sigma q`. -/
theorem integral_norm_sub_sq_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, ‖x - μ‖ ^ 2 ∂(expPowerMeasure μ Sigma q) =
      expPowerVarScale (Fintype.card ι) q * Matrix.trace Sigma := by
  have := isProbabilityMeasure_expPowerMeasure hq hS μ
  rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _
      (memLp_id_expPowerMeasure hq hS μ) μ,
    integral_id_expPowerMeasure hq hS μ, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    covMatrix_expPowerMeasure hq hS μ, Matrix.trace_smul, smul_eq_mul]

/-- Total second central moment `E ‖X - μ‖ ^ 2` of the isotropic exponential power law
`expPowerMeasure μ ((σ ^ 2) • 1) q`. -/
theorem integral_norm_sub_sq_isoExpPowerMeasure [Nonempty ι] {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι, ‖x - μ‖ ^ 2
        ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) =
      (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q * σ ^ 2 := by
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  rw [integral_norm_sub_sq_expPowerMeasure hq hS μ, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]
  ring

/-- Marginal coordinate variance `E (X i - μ i) ^ 2` of `expPowerMeasure μ Sigma q`. -/
theorem integral_eval_sub_sq_expPowerMeasure [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, (x i - μ i) ^ 2 ∂(expPowerMeasure μ Sigma q) =
      expPowerVarScale (Fintype.card ι) q * Sigma i i := by
  have := isProbabilityMeasure_expPowerMeasure hq hS μ
  have hae : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i) (expPowerMeasure μ Sigma q) := by
    fun_prop
  have hmean : ∫ x : EuclideanSpace ℝ ι, x i ∂(expPowerMeasure μ Sigma q) = μ i := by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (integrable_id_expPowerMeasure hq hS μ)
    simp only [id_eq, PiLp.proj_apply] at hproj
    rw [integral_id_expPowerMeasure hq hS μ] at hproj
    exact hproj
  have hvar1 : Var[fun x : EuclideanSpace ℝ ι ↦ x i; expPowerMeasure μ Sigma q] =
      ∫ x : EuclideanSpace ℝ ι, (x i - μ i) ^ 2 ∂(expPowerMeasure μ Sigma q) := by
    rw [variance_eq_integral hae]
    simp only [hmean]
  have hvar2 : Var[fun x : EuclideanSpace ℝ ι ↦ x i; expPowerMeasure μ Sigma q] =
      expPowerVarScale (Fintype.card ι) q * Sigma i i := by
    rw [← covariance_self hae]
    have hcov := congrArg (fun M : Matrix ι ι ℝ ↦ M i i) (covMatrix_expPowerMeasure hq hS μ)
    rw [TauCeti.covMatrix_apply, Matrix.smul_apply, smul_eq_mul] at hcov
    exact hcov
  exact hvar1.symm.trans hvar2

/-- Marginal coordinate variance `E (X i - μ i) ^ 2` of the isotropic exponential power law
`expPowerMeasure μ ((σ ^ 2) • 1) q`. -/
theorem integral_eval_sub_sq_isoExpPowerMeasure [Nonempty ι] {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) :
    ∀ i : ι,
      ∫ x : EuclideanSpace ℝ ι, (x i - μ i) ^ 2
          ∂(expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q) =
        expPowerVarScale (Fintype.card ι) q * σ ^ 2 := by
  intro i
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  rw [integral_eval_sub_sq_expPowerMeasure hq hS μ i]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  ring

end MomentsAndCovariance

/-! ### Concrete `Fin 2` and Gaussian Witnesses -/

section Witnesses

/-- At shape `q = 2`, the covariance matrix of `expPowerMeasure μ Sigma 2` equals `Sigma`. -/
theorem covMatrix_expPowerMeasure_two {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Sigma : Matrix ι ι ℝ} (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (expPowerMeasure μ Sigma 2) = Sigma := by
  rw [covMatrix_expPowerMeasure two_pos hS μ, expPowerVarScale_two Fintype.card_pos, one_smul]

/-- Concrete `Fin 2` witness: for `q = 1` and scatter `diag(4, 1)`, `expPowerVarScale 2 1 = 12`,
so the covariance matrix of `expPowerMeasure μ (diag(4, 1)) 1` is `diag(48, 12)`. -/
theorem covMatrix_expPowerMeasure_fin_two_witness (μ : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.covMatrix (expPowerMeasure μ (Matrix.diagonal ![(4 : ℝ), 1]) 1) =
      Matrix.diagonal ![(48 : ℝ), 12] := by
  have hS : (Matrix.diagonal ![(4 : ℝ), 1]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hscale : expPowerVarScale 2 1 = 12 := by
    rw [expPowerVarScale_def, Nat.cast_ofNat,
      show ((2 : ℝ) + 2) / 1 = (3 : ℕ) + 1 by norm_num,
      show (2 : ℝ) / 1 = (1 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [covMatrix_expPowerMeasure one_pos hS μ, Fintype.card_fin, hscale]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  norm_num

end Witnesses

end ProbabilityTheory

end

end
