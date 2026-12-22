/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Quadratic Gibbs Variational Optimality for Differential Entropy

This module establishes, under standard Lean axioms, the quadratic Gibbs free-energy variational
identity, global lower bound, and unique Gaussian attainment for Lebesgue differential entropy in
both multivariate (`EuclideanSpace ℝ ι`) and univariate (`ℝ`) settings:

1. **Multivariate quadratic Gibbs variational optimality**: for any symmetric positive-definite
   matrix `G : Matrix ι ι ℝ`, linear coupling `h : EuclideanSpace ℝ ι`, temperature `0 < lam`, and
   square-integrable Borel probability measure `P` (`MemLp id 2 P`), the quadratic Gibbs free
   energy decomposes exactly as
   `∫ (⟪u, G u⟫ + 2 ⟪h, u⟫) ∂P + lam * (-relDiffEntropy volume P) =`
   `lam * klDiv P (multivariateGaussian (-G⁻¹ h) ((lam / 2) • G⁻¹)) + optVal`,
   yielding the global lower bound and unique Gaussian attainment.
2. **Univariate quadratic Gibbs variational optimality**: specialization to `ℝ` with `gaussianReal`,
   together with closed-form evaluation on univariate Gaussians `gaussianReal μ v`.
3. **Sharpness witnesses**: univariate and bivariate Gaussian witnesses showing strict
   suboptimality whenever the policy covariance deviates from the Gibbs optimizer.

## Main results

* `InformationTheory.quadraticGibbs_eq_klDiv_add`, `InformationTheory.quadraticGibbs_ge`,
  `InformationTheory.quadraticGibbs_eq_iff`: multivariate quadratic Gibbs variational identity,
  lower bound, and unique Gaussian attainment on `EuclideanSpace ℝ ι`.
* `InformationTheory.quadraticGibbsReal_eq_klDiv_add`, `InformationTheory.quadraticGibbsReal_ge`,
  `InformationTheory.quadraticGibbsReal_eq_iff`,
  `InformationTheory.quadraticGibbsReal_gaussianReal`: univariate specialization on `ℝ` and
  closed-form evaluation on `gaussianReal μ v`.
* `InformationTheory.exists_strictly_suboptimal_quadraticGibbs`,
  `InformationTheory.exists_strictly_suboptimal_quadraticGibbs_fin_two`: univariate and bivariate
  Gaussian sharpness witnesses.

## References

* Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `doi:10.1002/047174882x`, ISBN `978-0-471-24195-9`.
* Dominique Bakry, Ivan Gentil, and Michel Ledoux, *Analysis and Geometry of Markov Diffusion
  Operators*, Grundlehren der mathematischen Wissenschaften 348, Springer, Cham, 2014,
  `doi:10.1007/978-3-319-00227-9`, ISBN `978-3-319-00226-2`.
* Lucky Li, *Reinforcement Learning for a Discrete-Time Linear-Quadratic Control Problem with an
  Application*, arXiv:2412.05906 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace InformationTheory

private lemma ereal_coe_mul_add_coe {lam : ℝ} (hlam : 0 < lam) {E : EReal} (hE : E ≠ ⊥)
    (r : ℝ) :
    (lam : EReal) * (E + (r : EReal)) = (lam : EReal) * E + ((lam * r : ℝ) : EReal) := by
  induction E using EReal.rec with
  | bot => exact absurd rfl hE
  | coe e => simp [← EReal.coe_mul, ← EReal.coe_add, mul_add]
  | top =>
      rw [EReal.top_add_coe, EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam), EReal.top_add_coe]

private lemma ereal_coe_le_coe_mul_add_coe {lam : ℝ} (hlam : 0 < lam) (D : ℝ≥0∞) (c : ℝ) :
    (c : EReal) ≤ (lam : EReal) * (D : EReal) + (c : EReal) :=
  le_add_of_nonneg_left (mul_nonneg (EReal.coe_nonneg.mpr hlam.le) (EReal.coe_ennreal_nonneg D))

private lemma ereal_coe_lt_coe_mul_add_coe {lam : ℝ} (hlam : 0 < lam) {D : ℝ≥0∞} (hD : D ≠ 0)
    (c : ℝ) :
    (c : EReal) < (lam : EReal) * (D : EReal) + (c : EReal) := by
  induction D using ENNReal.recTopCoe with
  | top =>
      rw [EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam), EReal.top_add_coe]
      exact EReal.coe_lt_top c
  | coe d =>
      have hd_pos : (0 : ℝ) < d := NNReal.coe_pos.mpr (ENNReal.coe_ne_zero.mp hD).bot_lt
      rw [show ((d : ℝ≥0) : EReal) = ((d : ℝ) : EReal) from rfl, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith [mul_pos hlam hd_pos]

private lemma ereal_coe_eq_coe_mul_add_coe_iff {lam : ℝ} (hlam : 0 < lam) (D : ℝ≥0∞) (c : ℝ) :
    (lam : EReal) * (D : EReal) + (c : EReal) = (c : EReal) ↔ D = 0 := by
  induction D using ENNReal.recTopCoe with
  | top =>
      simp only [EReal.coe_ennreal_top, EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam),
        EReal.top_add_coe, EReal.top_ne_coe, ENNReal.top_ne_zero]
  | coe d =>
      rw [show ((d : ℝ≥0) : EReal) = ((d : ℝ) : EReal) from rfl, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      simp only [add_eq_right, mul_eq_zero, hlam.ne', false_or, NNReal.coe_eq_zero,
        ENNReal.coe_eq_zero]

private lemma neg_ne_bot_of_ne_top {E : EReal} (h : E ≠ ⊤) : -E ≠ ⊥ := by
  induction E using EReal.rec with
  | bot => simp
  | coe _ => simp
  | top => exact absurd rfl h

/-! ### 1. Multivariate quadratic Gibbs variational optimality on `EuclideanSpace ℝ ι` -/

section MultivariateQuadraticGibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Multivariate quadratic Gibbs variational identity**: for `G.PosDef`, `h : EuclideanSpace ℝ ι`,
`0 < lam`, and any probability measure `P` with `MemLp id 2 P`, setting `μStar = -G⁻¹ h` and
`covStar = (lam / 2) • G⁻¹`,
`∫ (⟪u, G u⟫ + 2 ⟪h, u⟫) ∂P + lam * (-relDiffEntropy volume P) =`
`lam * klDiv P (multivariateGaussian μStar covStar) +`
`(-⟪h, G⁻¹ h⟫ + (lam / 2) * (|ι| * log (1 / (π * lam)) + log G.det))`. -/
theorem quadraticGibbs_eq_klDiv_add {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {G : Matrix ι ι ℝ} (hG : G.PosDef) (h : EuclideanSpace ℝ ι)
    {lam : ℝ} (hlam : 0 < lam) :
    ((∫ u, ⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫ ∂P : ℝ) : EReal) +
        (lam : EReal) * (-relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P) =
      (lam : EReal) *
          (klDiv P (multivariateGaussian (-(G⁻¹.toEuclideanLin h)) ((lam / 2) • G⁻¹)) : EReal) +
        (((-⟪h, G⁻¹.toEuclideanLin h⟫ +
          (lam / 2) * ((Fintype.card ι : ℝ) * Real.log (1 / (π * lam)) + Real.log G.det)) : ℝ) :
          EReal) := by
  -- Step 1: Optimizer covariance inverse and symmetry of `G`
  set μStar : EuclideanSpace ℝ ι := -(G⁻¹.toEuclideanLin h)
  set covStar : Matrix ι ι ℝ := (lam / 2) • G⁻¹
  have hcov : covStar.PosDef := hG.inv.smul (half_pos hlam)
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hG_inv_mul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_unit
  have hinv_G_mul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_unit
  have hcov_inv : covStar⁻¹ = (2 / lam) • G := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv_G_mul,
      show (lam / 2) * (2 / lam) = (1 : ℝ) by field_simp [hlam.ne'], one_smul]
  have hG_sym : G.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian
  have hG_hinv : G.toEuclideanLin (G⁻¹.toEuclideanLin h) = h := by
    have hmul : (G * G⁻¹).toEuclideanLin h = G.toEuclideanLin (G⁻¹.toEuclideanLin h) := by
      simp [Matrix.toEuclideanLin]
    rw [← hmul, hG_inv_mul]
    simp [Matrix.toEuclideanLin]
  -- Step 2: Pointwise completion of the square for the Mahalanobis quadratic form
  have hpt : ∀ u : EuclideanSpace ℝ ι,
      2⁻¹ * ⟪u - μStar, covStar⁻¹.toEuclideanLin (u - μStar)⟫ =
        lam⁻¹ * (⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫ + ⟪h, G⁻¹.toEuclideanLin h⟫) := fun u ↦ by
    have hsub : u - μStar = u + G⁻¹.toEuclideanLin h := by simp [μStar, sub_neg_eq_add]
    have hlin : covStar⁻¹.toEuclideanLin (u + G⁻¹.toEuclideanLin h) =
        (2 / lam) • (G.toEuclideanLin u + h) := by
      rw [hcov_inv, map_smul, LinearMap.smul_apply, map_add, hG_hinv]
    have hcross : ⟪G⁻¹.toEuclideanLin h, G.toEuclideanLin u⟫ = ⟪h, u⟫ := by
      rw [real_inner_comm, hG_sym u (G⁻¹.toEuclideanLin h), hG_hinv, real_inner_comm]
    rw [hsub, hlin, inner_smul_right, inner_add_left, inner_add_right, inner_add_right, hcross,
      real_inner_comm u h, real_inner_comm (G⁻¹.toEuclideanLin h) h]
    field_simp [hlam.ne']
    ring_nf
  -- Step 3: Integrate the completed square and simplify the log-determinant constant
  have hint_G : Integrable (fun u : EuclideanSpace ℝ ι ↦ ⟪u, G.toEuclideanLin u⟫) P :=
    (integrable_inner_toEuclideanLin_sub_of_memLp_two h2 G 0).congr
      (.of_forall fun u ↦ by simp)
  have hint_h : Integrable (fun u : EuclideanSpace ℝ ι ↦ (2 : ℝ) * ⟪h, u⟫) P :=
    (((h2.integrable one_le_two).inner_const h).const_mul (2 : ℝ)).congr
      (.of_forall fun u ↦ show (2 : ℝ) * ⟪id u, h⟫ = (2 : ℝ) * ⟪h, u⟫ by
        rw [real_inner_comm]; rfl)
  have hint_quad : (∫ u, ⟪u - μStar, covStar⁻¹.toEuclideanLin (u - μStar)⟫ ∂P) =
      2 * lam⁻¹ * ((∫ u, ⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫ ∂P) +
        ⟪h, G⁻¹.toEuclideanLin h⟫) := by
    have hpt2 : (fun u : EuclideanSpace ℝ ι ↦ ⟪u - μStar, covStar⁻¹.toEuclideanLin (u - μStar)⟫) =
        fun u ↦ (2 * lam⁻¹) * ((⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫) +
          ⟪h, G⁻¹.toEuclideanLin h⟫) := funext fun u ↦ by
      have hu := hpt u
      linarith
    rw [hpt2, integral_const_mul,
      integral_add (f := fun u ↦ ⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫)
        (g := fun _ ↦ ⟪h, G⁻¹.toEuclideanLin h⟫) (hint_G.add hint_h) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hdet_cov : covStar.det = (lam / 2) ^ Fintype.card ι * G.det⁻¹ := by
    rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hlog_cov : 2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * π) + Real.log covStar.det) =
      -(2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (1 / (π * lam)) + Real.log G.det)) := by
    rw [hdet_cov, Real.log_mul (by positivity) (inv_ne_zero hG.det_pos.ne'), Real.log_pow,
      Real.log_inv, show (1 : ℝ) / (π * lam) = (π * lam)⁻¹ from one_div _, Real.log_inv,
      show 2 * π = (π * lam) * (lam / 2)⁻¹ by field_simp [hlam.ne'],
      Real.log_mul (by positivity) (inv_ne_zero (half_pos hlam).ne'), Real.log_inv]
    ring
  -- Step 4: Substitute into the Boltzmann-KL bridge and scale by `lam`
  have hbridge := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add h2 μStar hcov
  rw [multivariateDiffEntropy_def,
    ← integral_inner_toEuclideanLin_sub_eq_trace_add h2 hcov.inv.isHermitian μStar, hint_quad]
    at hbridge
  have hne_top : relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊤ := by
    rw [← multivariateDiffEntropy_def]
    exact multivariateDiffEntropy_ne_top_of_memLp_two h2
  have hne_bot : -relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P ≠ ⊥ :=
    neg_ne_bot_of_ne_top hne_top
  have hmul := congrArg ((lam : EReal) * ·) hbridge
  rw [ereal_coe_mul_add_coe hlam hne_bot] at hmul
  rw [hmul]
  have halg : lam * (2⁻¹ * (2 * lam⁻¹ * ((∫ u, ⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫ ∂P) +
      ⟪h, G⁻¹.toEuclideanLin h⟫)) + (Fintype.card ι : ℝ) / 2 * Real.log (2 * π) +
      (2⁻¹ * Real.log covStar.det)) +
      (-⟪h, G⁻¹.toEuclideanLin h⟫ +
        (lam / 2) * ((Fintype.card ι : ℝ) * Real.log (1 / (π * lam)) + Real.log G.det)) =
      ∫ u, ⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫ ∂P := by
    have hconst : (Fintype.card ι : ℝ) / 2 * Real.log (2 * π) + 2⁻¹ * Real.log covStar.det =
        -(2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (1 / (π * lam)) + Real.log G.det)) := by
      linarith [hlog_cov]
    rw [add_assoc (2⁻¹ * _), hconst]
    field_simp [hlam.ne']
    ring
  rw [add_assoc, ← EReal.coe_add, halg, add_comm]

/-- **Global multivariate quadratic Gibbs lower bound**: for every `MemLp id 2 P` probability
measure `P` on `EuclideanSpace ℝ ι`, `G.PosDef`, `h : EuclideanSpace ℝ ι`, and `0 < lam`, the
entropy-regularized quadratic objective is bounded below by
`-⟪h, G⁻¹ h⟫ + (lam / 2) * (|ι| * log (1 / (π * lam)) + log G.det)`. -/
theorem quadraticGibbs_ge {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {G : Matrix ι ι ℝ} (hG : G.PosDef) (h : EuclideanSpace ℝ ι)
    {lam : ℝ} (hlam : 0 < lam) :
    (((-⟪h, G⁻¹.toEuclideanLin h⟫ +
        (lam / 2) * ((Fintype.card ι : ℝ) * Real.log (1 / (π * lam)) + Real.log G.det)) : ℝ) :
        EReal) ≤
      ((∫ u, ⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫ ∂P : ℝ) : EReal) +
        (lam : EReal) * (-relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P) := by
  rw [quadraticGibbs_eq_klDiv_add h2 hG h hlam]
  exact ereal_coe_le_coe_mul_add_coe hlam _ _

/-- **Unique Gaussian attainment in the multivariate quadratic Gibbs problem**: equality holds if
and only if `P = multivariateGaussian (-G⁻¹ h) ((lam / 2) • G⁻¹)`. -/
theorem quadraticGibbs_eq_iff {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {G : Matrix ι ι ℝ} (hG : G.PosDef) (h : EuclideanSpace ℝ ι)
    {lam : ℝ} (hlam : 0 < lam) :
    ((∫ u, ⟪u, G.toEuclideanLin u⟫ + 2 * ⟪h, u⟫ ∂P : ℝ) : EReal) +
        (lam : EReal) * (-relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) P) =
      (((-⟪h, G⁻¹.toEuclideanLin h⟫ +
        (lam / 2) * ((Fintype.card ι : ℝ) * Real.log (1 / (π * lam)) + Real.log G.det)) : ℝ) :
        EReal) ↔
      P = multivariateGaussian (-(G⁻¹.toEuclideanLin h)) ((lam / 2) • G⁻¹) := by
  rw [quadraticGibbs_eq_klDiv_add h2 hG h hlam,
    ereal_coe_eq_coe_mul_add_coe_iff hlam _ _, klDiv_eq_zero_iff]

end MultivariateQuadraticGibbs

/-! ### 2. Univariate quadratic Gibbs variational optimality on `ℝ` -/

section UnivariateQuadraticGibbs

/-- **One-dimensional quadratic Gibbs variational identity** on `ℝ`: for `0 < g`, `h : ℝ`,
`0 < lam`, and `P : Measure ℝ` with `MemLp id 2 P`,
`∫ (g * u ^ 2 + 2 * h * u) ∂P + lam * (-diffEntropy P)` equals
`lam * klDiv P (gaussianReal (-h / g) (lam / (2 * g)).toNNReal) +`
`(-h ^ 2 / g + (lam / 2) * log (g / (π * lam)))`. -/
theorem quadraticGibbsReal_eq_klDiv_add {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {g : ℝ} (hg : 0 < g) (h : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ((∫ u, g * u ^ 2 + 2 * h * u ∂P : ℝ) : EReal) + (lam : EReal) * (-diffEntropy P) =
      (lam : EReal) *
          (klDiv P (gaussianReal (-h / g) (lam / (2 * g)).toNNReal) : EReal) +
        (((-h ^ 2 / g + (lam / 2) * Real.log (g / (π * lam))) : ℝ) : EReal) := by
  set vStar : ℝ≥0 := (lam / (2 * g)).toNNReal
  have hv_ne : vStar ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hv_coe : (vStar : ℝ) = lam / (2 * g) := Real.coe_toNNReal _ (by positivity)
  have hbridge := klDiv_gaussianReal_eq_neg_diffEntropy_add h2 (-h / g) hv_ne
  have hint_sq_u : Integrable (fun u : ℝ ↦ u ^ 2) P := h2.integrable_sq
  have hint_u : Integrable (fun u : ℝ ↦ u) P := h2.integrable one_le_two
  have hint_lin : Integrable (fun u : ℝ ↦ g * u ^ 2 + 2 * h * u) P :=
    (hint_sq_u.const_mul g).add (hint_u.const_mul (2 * h))
  have hint_sub : (∫ u : ℝ, (u - -h / g) ^ 2 ∂P) =
      (∫ u : ℝ, g * u ^ 2 + 2 * h * u ∂P) / g + h ^ 2 / g ^ 2 := by
    have hpt : (fun u : ℝ ↦ (u - -h / g) ^ 2) =
        fun u ↦ g⁻¹ * (g * u ^ 2 + 2 * h * u) + h ^ 2 / g ^ 2 := funext fun u ↦ by
      field_simp [hg.ne']
      ring
    rw [hpt, integral_add (f := fun u ↦ g⁻¹ * (g * u ^ 2 + 2 * h * u))
        (g := fun _ ↦ h ^ 2 / g ^ 2) (hint_lin.const_mul g⁻¹) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  have hlog : 2⁻¹ * Real.log (2 * π * vStar) = -(2⁻¹ * Real.log (g / (π * lam))) := by
    rw [hv_coe, show 2 * π * (lam / (2 * g)) = (g / (π * lam))⁻¹ by field_simp [hg.ne', hlam.ne'],
      Real.log_inv]
    ring
  have hne_bot : -diffEntropy P ≠ ⊥ := neg_ne_bot_of_ne_top (diffEntropy_ne_top_of_memLp_two h2)
  have hmul := congrArg ((lam : EReal) * ·) hbridge
  rw [ereal_coe_mul_add_coe hlam hne_bot] at hmul
  rw [hmul, hint_sub, hlog, hv_coe]
  have halg : lam * ((2 * (lam / (2 * g)))⁻¹ *
      ((∫ u : ℝ, g * u ^ 2 + 2 * h * u ∂P) / g + h ^ 2 / g ^ 2) +
      -(2⁻¹ * Real.log (g / (π * lam)))) +
      (-h ^ 2 / g + (lam / 2) * Real.log (g / (π * lam))) =
      ∫ u : ℝ, g * u ^ 2 + 2 * h * u ∂P := by
    field_simp [hg.ne', hlam.ne']
    ring
  rw [add_assoc, ← EReal.coe_add, halg, add_comm]

/-- **One-dimensional quadratic Gibbs lower bound** on `ℝ`. -/
theorem quadraticGibbsReal_ge {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2 P)
    {g : ℝ} (hg : 0 < g) (h : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (((-h ^ 2 / g + (lam / 2) * Real.log (g / (π * lam))) : ℝ) : EReal) ≤
      ((∫ u, g * u ^ 2 + 2 * h * u ∂P : ℝ) : EReal) + (lam : EReal) * (-diffEntropy P) := by
  rw [quadraticGibbsReal_eq_klDiv_add h2 hg h hlam]
  exact ereal_coe_le_coe_mul_add_coe hlam _ _

/-- **Unique Gaussian attainment in the 1D quadratic Gibbs problem** on `ℝ`. -/
theorem quadraticGibbsReal_eq_iff {P : Measure ℝ} [IsProbabilityMeasure P] (h2 : MemLp id 2 P)
    {g : ℝ} (hg : 0 < g) (h : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ((∫ u, g * u ^ 2 + 2 * h * u ∂P : ℝ) : EReal) + (lam : EReal) * (-diffEntropy P) =
      (((-h ^ 2 / g + (lam / 2) * Real.log (g / (π * lam))) : ℝ) : EReal) ↔
      P = gaussianReal (-h / g) (lam / (2 * g)).toNNReal := by
  rw [quadraticGibbsReal_eq_klDiv_add h2 hg h hlam,
    ereal_coe_eq_coe_mul_add_coe_iff hlam _ _, klDiv_eq_zero_iff]

/-- **Closed-form quadratic Gibbs objective on a univariate Gaussian `gaussianReal μ v`** (`v ≠ 0`):
evaluates in `ℝ` to `g * μ ^ 2 + 2 * h * μ + g * v - (lam / 2) * log (2 * π * e * v)`. -/
theorem quadraticGibbsReal_gaussianReal (g h lam μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ((∫ u, g * u ^ 2 + 2 * h * u ∂gaussianReal μ v : ℝ) : EReal) +
        (lam : EReal) * (-diffEntropy (gaussianReal μ v)) =
      (((g * μ ^ 2 + 2 * h * μ + g * v - (lam / 2) * Real.log (2 * π * Real.exp 1 * v)) : ℝ) :
        EReal) := by
  have h2 : MemLp (fun u : ℝ ↦ u) 2 (gaussianReal μ v) := memLp_id_gaussianReal 2
  have hint_sq : (∫ u : ℝ, u ^ 2 ∂gaussianReal μ v) = μ ^ 2 + v := by
    rw [integral_sq_gaussianReal, add_comm]
  have hint_quad : (∫ u : ℝ, g * u ^ 2 + 2 * h * u ∂gaussianReal μ v) =
      g * μ ^ 2 + 2 * h * μ + g * v := by
    rw [integral_add (h2.integrable_sq.const_mul g) ((h2.integrable one_le_two).const_mul (2 * h)),
      integral_const_mul, integral_const_mul, hint_sq, integral_id_gaussianReal]
    ring
  rw [hint_quad, diffEntropy_gaussianReal μ hv, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1
  ring

end UnivariateQuadraticGibbs

/-! ### 3. Domain-authentic non-vacuity and sharpness witnesses -/

section Witnesses

/-- Univariate sharpness witness for `quadraticGibbsReal_ge`: a Gaussian policy with non-optimal
variance strictly exceeds the minimum quadratic Gibbs free energy. -/
theorem exists_strictly_suboptimal_quadraticGibbs :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ MemLp id 2 P ∧
      (((-((1 : ℝ) ^ 2) / 1 + (1 / 2) * Real.log (1 / (π * 1))) : ℝ) : EReal) <
        ((∫ u, 1 * u ^ 2 + 2 * 1 * u ∂P : ℝ) : EReal) +
          ((1 : ℝ) : EReal) * (-diffEntropy P) := by
  refine ⟨gaussianReal (-1) 1, inferInstance, memLp_id_gaussianReal 2, ?_⟩
  rw [quadraticGibbsReal_gaussianReal 1 1 1 (-1) one_ne_zero, EReal.coe_lt_coe_iff]
  simp only [NNReal.coe_one]
  have hlog : Real.log (2 * π * Real.exp 1 * 1) = Real.log 2 - Real.log (1 / (π * 1)) + 1 := by
    rw [mul_one, one_div, Real.log_inv, mul_one,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne',
      Real.log_mul (by norm_num) pi_ne_zero, Real.log_exp]
    ring
  have hlog2 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)]
  calc (-((1 : ℝ) ^ 2) / 1 + (1 / 2) * Real.log (1 / (π * 1)) : ℝ)
      = -1 + (1 / 2) * Real.log (1 / (π * 1)) := by ring
    _ = -1 / 2 - 1 / 2 + (1 / 2) * Real.log (1 / (π * 1)) := by ring
    _ < -1 / 2 - (1 / 2) * Real.log 2 + (1 / 2) * Real.log (1 / (π * 1)) := by linarith
    _ = 1 * (-1 : ℝ) ^ 2 + 2 * 1 * (-1 : ℝ) + 1 * 1 -
          (1 / 2) * Real.log (2 * π * Real.exp 1 * 1) := by
        rw [hlog]; ring

/-- Multivariate sharpness witness for `quadraticGibbs_ge` on `EuclideanSpace ℝ (Fin 2)`: the
isotropic Gaussian `multivariateGaussian 0 ((2 : ℝ) • 1)` strictly exceeds the minimum quadratic
Gibbs free energy for `G = 1`, `h = 0`, and `lam = 2`. -/
theorem exists_strictly_suboptimal_quadraticGibbs_fin_two :
    ∃ P : Measure (EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure P ∧ MemLp id 2 P ∧
      (((-⟪(0 : EuclideanSpace ℝ (Fin 2)),
          (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin 0⟫ +
        (2 / 2 : ℝ) * ((Fintype.card (Fin 2) : ℝ) * Real.log (1 / (π * 2)) +
          Real.log (1 : Matrix (Fin 2) (Fin 2) ℝ).det)) : ℝ) : EReal) <
        ((∫ u, ⟪u, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin u⟫ +
            2 * ⟪(0 : EuclideanSpace ℝ (Fin 2)), u⟫ ∂P : ℝ) : EReal) +
          ((2 : ℝ) : EReal) *
            (-relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin 2))) P) := by
  set P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • 1)
  have h2 : MemLp id 2 P := IsGaussian.memLp_two_id
  refine ⟨P, inferInstance, h2, ?_⟩
  rw [quadraticGibbs_eq_klDiv_add h2 Matrix.PosDef.one (0 : EuclideanSpace ℝ (Fin 2))
    (by norm_num : (0 : ℝ) < 2)]
  have hmean : -((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin 0) = 0 := by simp
  have hcov : ((2 : ℝ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by simp
  rw [hmean, hcov]
  have hne : P ≠ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro heq
    have hcov_eq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ TauCeti.covMatrix μ) heq
    rw [show TauCeti.covMatrix P = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from
      covMatrix_multivariateGaussian 0 (Matrix.PosDef.one.posSemidef.smul (by norm_num)),
      covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef] at hcov_eq
    have h00 := congrFun (congrFun hcov_eq 0) 0
    simp at h00
  have hkl : klDiv P (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 := by
    rwa [ne_eq, klDiv_eq_zero_iff]
  exact ereal_coe_lt_coe_mul_add_coe (by norm_num) hkl _

end Witnesses

end InformationTheory
