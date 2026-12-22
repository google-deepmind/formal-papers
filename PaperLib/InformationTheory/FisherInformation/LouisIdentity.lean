/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Parametric Observed Information and Louis' Missing-Information Identity

For `p : E → ℝ` on a real normed space `E`, `PaperLib.InformationTheory.logDensityScore` is
`D_θ (log p(θ))` and `PaperLib.InformationTheory.observedInfoBilin` is `-D²_θ (log p(θ))`, with
coordinate forms `PaperLib.InformationTheory.logDensityScoreVec` and
`PaperLib.InformationTheory.observedInfoMatrix` on `ι → ℝ`. For
`PaperLib.InformationTheory.marginalDensity q θ = ∑ z, q θ z` of a finite latent model
`q : E → Z → ℝ` with posterior weights `PaperLib.InformationTheory.latentPosteriorWeight q θ z`,
the marginal score equals the posterior expectation of the complete-data score and the marginal
observed information equals the posterior expected complete-data information minus the posterior
covariance of the complete-data score, proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.logDensityScore`,
  `PaperLib.InformationTheory.observedInfoBilin`,
  `PaperLib.InformationTheory.logDensityScoreVec`,
  `PaperLib.InformationTheory.observedInfoMatrix`: Fréchet and coordinate log-density scores and
  observed information forms.
- `PaperLib.InformationTheory.marginalDensity`,
  `PaperLib.InformationTheory.latentPosteriorWeight`,
  `PaperLib.InformationTheory.latentPosteriorPMF`: finite latent-variable marginal density,
  posterior weights, and posterior probability mass function.
- `PaperLib.InformationTheory.expectedCompleteInfoBilin`,
  `PaperLib.InformationTheory.missingInfoBilin`,
  `PaperLib.InformationTheory.expectedCompleteInfoMatrix`,
  `PaperLib.InformationTheory.missingInfoMatrix`: expected complete-data information and
  missing-information forms and matrices.

## Main results

- `PaperLib.InformationTheory.logDensityScore_marginalDensity`,
  `PaperLib.InformationTheory.logDensityScoreVec_marginalDensity`: Dempster–Laird–Rubin
  incomplete-data score identities.
- `PaperLib.InformationTheory.observedInfoBilin_marginalDensity`,
  `PaperLib.InformationTheory.observedInfoMatrix_marginalDensity`: Louis' missing-information
  identity in bilinear and matrix forms.
- `PaperLib.InformationTheory.missingInfoMatrix_eq_vecCov`,
  `PaperLib.InformationTheory.posSemidef_missingInfoMatrix`,
  `PaperLib.InformationTheory.posSemidef_expectedCompleteInfoMatrix_sub_observedInfoMatrix`,
  `PaperLib.InformationTheory.trace_observedInfoMatrix_marginal_le`,
  `PaperLib.InformationTheory.trace_observedInfoMatrix_marginal_lt_of_ne`: posterior covariance
  identification, Loewner dominance, and information trace reduction, with the bimodal Gaussian
  location witness `PaperLib.InformationTheory.bimodalLocationDensity`.

## References

- T. A. Louis, *Finding the observed information matrix when using the EM algorithm*,
  Journal of the Royal Statistical Society: Series B (Methodological) 44(2):226–233, 1982,
  `doi:10.1111/j.2517-6161.1982.tb01203.x`.
- A. P. Dempster, N. M. Laird, and D. B. Rubin, *Maximum likelihood from incomplete data via
  the EM algorithm*, Journal of the Royal Statistical Society: Series B (Methodological)
  39(1):1–38, 1977, `doi:10.1111/j.2517-6161.1977.tb01600.x`.
- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, Springer-Verlag, 1998,
  `doi:10.1007/b98854`.
- A. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  `doi:10.1017/cbo9780511802256`.
* Andre Herz, Daniel Durstewitz, Georgia Koppe, *Teacher Forcing as Generalized Bayes:
  Optimization Geometry Mismatch in Switching Surrogates for Chaotic Dynamics*, arXiv:2604.25904
  (2026) (source licensed under CC BY 4.0).

## Tags

observed information, score function, missing information, Louis identity, EM algorithm
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix ENNReal

namespace PaperLib.InformationTheory

/-! ### Fréchet Log-Density Score and Observed Information -/

section ScoreAndObservedInfo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p f g : E → ℝ} {θ : E}

private lemma contDiffAt_two_fderiv (hf : ContDiffAt ℝ 2 f θ) :
    (∀ᶠ θ' in 𝓝 θ, HasFDerivAt f (fderiv ℝ f θ') θ') ∧
      HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) θ) θ :=
  ⟨(hf.eventually (by simp)).mono fun _ h ↦ (h.differentiableAt (by simp)).hasFDerivAt,
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt⟩

/-- Fréchet log-density score `D_θ (log p(θ)) : E →L[ℝ] ℝ` of `p : E → ℝ` at `θ : E`. -/
noncomputable def logDensityScore (p : E → ℝ) (θ : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun θ' ↦ Real.log (p θ')) θ

/-- Definitional unfolding of `logDensityScore`. -/
lemma logDensityScore_def (p : E → ℝ) (θ : E) :
    logDensityScore p θ = fderiv ℝ (fun θ' ↦ Real.log (p θ')) θ := by rfl

/-- Pointwise evaluation of `logDensityScore`. -/
@[grind =] lemma logDensityScore_apply (p : E → ℝ) (θ u : E) :
    logDensityScore p θ u = fderiv ℝ (fun θ' ↦ Real.log (p θ')) θ u := by rfl

/-- Observed information continuous bilinear form `-D²_θ (log p(θ)) : E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable def observedInfoBilin (p : E → ℝ) (θ : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  -fderiv ℝ (fun θ' ↦ fderiv ℝ (fun θ'' ↦ Real.log (p θ'')) θ') θ

/-- Definitional unfolding of `observedInfoBilin`. -/
lemma observedInfoBilin_def (p : E → ℝ) (θ : E) : observedInfoBilin p θ =
    -fderiv ℝ (fun θ' ↦ fderiv ℝ (fun θ'' ↦ Real.log (p θ'')) θ') θ := by rfl

/-- Pointwise evaluation of `observedInfoBilin`. -/
@[grind =] lemma observedInfoBilin_apply (p : E → ℝ) (θ u v : E) :
    observedInfoBilin p θ u v =
      -fderiv ℝ (fun θ' ↦ fderiv ℝ (fun θ'' ↦ Real.log (p θ'')) θ') θ u v := by rfl

/-- Chain rule for `θ' ↦ log (p θ')` at `θ` when `p θ ≠ 0`. -/
theorem hasFDerivAt_log_density {p' : E →L[ℝ] ℝ} (hp : HasFDerivAt p p' θ) (hp0 : p θ ≠ 0) :
    HasFDerivAt (fun θ' ↦ Real.log (p θ')) ((p θ)⁻¹ • p') θ := by
  convert (Real.hasDerivAt_log hp0).comp_hasFDerivAt θ hp using 1
  ext u
  simp

/-- Quotient formula `D_θ log p(θ) = p(θ)⁻¹ • D_θ p(θ)` when `p` is differentiable and nonzero. -/
theorem logDensityScore_eq_inv_smul_fderiv (hp : DifferentiableAt ℝ p θ) (hp0 : p θ ≠ 0) :
    logDensityScore p θ = (p θ)⁻¹ • fderiv ℝ p θ :=
  (hasFDerivAt_log_density hp.hasFDerivAt hp0).fderiv

/-- Invariance of `logDensityScore` under multiplication by a nonzero constant `c`. -/
theorem logDensityScore_const_mul {c : ℝ} (hc : c ≠ 0) (hp : ∀ᶠ θ' in 𝓝 θ, p θ' ≠ 0) :
    logDensityScore (fun θ' ↦ c * p θ') θ = logDensityScore p θ := by
  rw [logDensityScore_def, logDensityScore_def,
    (EventuallyEq.fderiv_eq (hp.mono fun _ h ↦ Real.log_mul hc h)), fderiv_const_add]

/-- Invariance of `observedInfoBilin` under multiplication by a nonzero constant `c`. -/
theorem observedInfoBilin_const_mul {c : ℝ} (hc : c ≠ 0) (hp : ∀ᶠ θ' in 𝓝 θ, p θ' ≠ 0) :
    observedInfoBilin (fun θ' ↦ c * p θ') θ = observedInfoBilin p θ := by
  have hf : (fun θ' ↦ fderiv ℝ (fun θ'' ↦ Real.log (c * p θ'')) θ') =ᶠ[𝓝 θ]
      fun θ' ↦ fderiv ℝ (fun θ'' ↦ Real.log (p θ'')) θ' :=
    (EventuallyEq.eventuallyEq_nhds (hp.mono fun _ h ↦ Real.log_mul hc h)).mono fun _ h ↦ by
      dsimp only
      rw [h.fderiv_eq, fderiv_const_add]
  rw [observedInfoBilin_def, observedInfoBilin_def, hf.fderiv_eq]

/-- Logarithmic product rule for `logDensityScore` at `θ`. -/
theorem logDensityScore_mul (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ)
    (hf0 : f θ ≠ 0) (hg0 : g θ ≠ 0) :
    logDensityScore (fun θ' ↦ f θ' * g θ') θ = logDensityScore f θ + logDensityScore g θ := by
  rw [logDensityScore_def, logDensityScore_def, logDensityScore_def, (EventuallyEq.fderiv_eq
    (((hf.continuousAt.eventually_ne hf0).and (hg.continuousAt.eventually_ne hg0)).mono
      fun _ ⟨h1, h2⟩ ↦ Real.log_mul h1 h2))]
  exact fderiv_add (hasFDerivAt_log_density hf.hasFDerivAt hf0).differentiableAt
    (hasFDerivAt_log_density hg.hasFDerivAt hg0).differentiableAt

/-- Additivity of `observedInfoBilin` on products of `C²` densities that are nonzero at `θ`. -/
theorem observedInfoBilin_mul (hf : ContDiffAt ℝ 2 f θ) (hg : ContDiffAt ℝ 2 g θ) (hf0 : f θ ≠ 0)
    (hg0 : g θ ≠ 0) : observedInfoBilin (fun θ' ↦ f θ' * g θ') θ =
      observedInfoBilin f θ + observedInfoBilin g θ := by
  have hfderiv : (fun θ' ↦ fderiv ℝ (fun θ'' ↦ Real.log (f θ'' * g θ'')) θ') =ᶠ[𝓝 θ]
      (fun θ' ↦ fderiv ℝ (fun θ'' ↦ Real.log (f θ'')) θ') +
        fun θ' ↦ fderiv ℝ (fun θ'' ↦ Real.log (g θ'')) θ' := by
    filter_upwards [(EventuallyEq.eventuallyEq_nhds (((hf.continuousAt.eventually_ne hf0).and
      (hg.continuousAt.eventually_ne hg0)).mono fun _ ⟨h1, h2⟩ ↦ Real.log_mul h1 h2)),
      (contDiffAt_two_fderiv (hf.log hf0)).1, (contDiffAt_two_fderiv (hg.log hg0)).1]
      with _ hθ' hdf hdg
    dsimp only [Pi.add_apply]
    rw [hθ'.fderiv_eq]
    exact fderiv_add hdf.differentiableAt hdg.differentiableAt
  rw [observedInfoBilin_def, observedInfoBilin_def, observedInfoBilin_def, hfderiv.fderiv_eq,
    fderiv_add (contDiffAt_two_fderiv (hf.log hf0)).2.differentiableAt
      (contDiffAt_two_fderiv (hg.log hg0)).2.differentiableAt, neg_add]

/-- Second-derivative quotient identity for `observedInfoBilin`. -/
theorem observedInfoBilin_eq_neg_inv_smul_add {dp : E → E →L[ℝ] ℝ} {d2p : E →L[ℝ] E →L[ℝ] ℝ}
    (hdp : ∀ᶠ θ' in 𝓝 θ, HasFDerivAt p (dp θ') θ') (hd2p : HasFDerivAt dp d2p θ) (hp0 : p θ ≠ 0)
    (u v : E) : observedInfoBilin p θ u v =
      -(p θ)⁻¹ * d2p u v + logDensityScore p θ u * logDensityScore p θ v := by
  have hp_at : HasFDerivAt p (dp θ) θ := hdp.self_of_nhds
  have hinv : HasFDerivAt (fun θ' ↦ (p θ')⁻¹) ((-(p θ ^ 2)⁻¹) • dp θ) θ := by
    convert (hasDerivAt_inv hp0).comp_hasFDerivAt θ hp_at using 1
    ext w
    simp
  rw [observedInfoBilin_apply, ((hinv.smul hd2p).congr_of_eventuallyEq ((hdp.and
    (hp_at.continuousAt.eventually_ne hp0)).mono fun _ ⟨h1, h2⟩ ↦
      (hasFDerivAt_log_density h1 h2).fderiv)).fderiv,
    logDensityScore_apply, logDensityScore_apply, (hasFDerivAt_log_density hp_at hp0).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  field_simp [hp0]
  ring

/-- Symmetry of `observedInfoBilin p θ` when `p` is `C²` at `θ` and `p θ ≠ 0`. -/
theorem observedInfoBilin_comm (hp : ContDiffAt ℝ 2 p θ) (hp0 : p θ ≠ 0) (u v : E) :
    observedInfoBilin p θ u v = observedInfoBilin p θ v u := by
  simp only [observedInfoBilin_apply, neg_inj]
  exact ((hp.log hp0).isSymmSndFDerivAt (by simp)).eq u v

end ScoreAndObservedInfo

/-! ### Coordinate Score Vector and Observed Information Matrix -/

section CoordinateScoreAndObservedInfo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p f g : (ι → ℝ) → ℝ} {θ : ι → ℝ}

/-- Coordinate log-density score vector `∇_θ log p(θ) : ι → ℝ` on `ι → ℝ`. -/
noncomputable def logDensityScoreVec (p : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ι → ℝ :=
  fun i ↦ logDensityScore p θ (Pi.single i 1)

/-- Definitional unfolding of `logDensityScoreVec`. -/
lemma logDensityScoreVec_def (p : (ι → ℝ) → ℝ) (θ : ι → ℝ) :
    logDensityScoreVec p θ = fun i ↦ logDensityScore p θ (Pi.single i 1) := by rfl

/-- Coordinate evaluation of `logDensityScoreVec`. -/
@[grind =] lemma logDensityScoreVec_apply (p : (ι → ℝ) → ℝ) (θ : ι → ℝ) (i : ι) :
    logDensityScoreVec p θ i = logDensityScore p θ (Pi.single i 1) := by rfl

/-- Coordinate observed information matrix `-∇²_θ log p(θ) : Matrix ι ι ℝ` on `ι → ℝ`. -/
noncomputable def observedInfoMatrix (p : (ι → ℝ) → ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ observedInfoBilin p θ (Pi.single i 1) (Pi.single j 1)

/-- Definitional unfolding of `observedInfoMatrix`. -/
lemma observedInfoMatrix_def (p : (ι → ℝ) → ℝ) (θ : ι → ℝ) : observedInfoMatrix p θ =
    Matrix.of fun i j ↦ observedInfoBilin p θ (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Entry `(i, j)` of `observedInfoMatrix`. -/
@[grind =] lemma observedInfoMatrix_apply (p : (ι → ℝ) → ℝ) (θ : ι → ℝ) (i j : ι) :
    observedInfoMatrix p θ i j = observedInfoBilin p θ (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Constant-factor invariance of `logDensityScoreVec`. -/
theorem logDensityScoreVec_const_mul {c : ℝ} (hc : c ≠ 0) (hp : ∀ᶠ θ' in 𝓝 θ, p θ' ≠ 0) :
    logDensityScoreVec (fun θ' ↦ c * p θ') θ = logDensityScoreVec p θ :=
  funext fun i ↦ by simp only [logDensityScoreVec_apply, logDensityScore_const_mul hc hp]

/-- Constant-factor invariance of `observedInfoMatrix`. -/
theorem observedInfoMatrix_const_mul {c : ℝ} (hc : c ≠ 0) (hp : ∀ᶠ θ' in 𝓝 θ, p θ' ≠ 0) :
    observedInfoMatrix (fun θ' ↦ c * p θ') θ = observedInfoMatrix p θ :=
  Matrix.ext fun i j ↦ by simp only [observedInfoMatrix_apply, observedInfoBilin_const_mul hc hp]

/-- Coordinate product rule for `logDensityScoreVec`. -/
theorem logDensityScoreVec_mul (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ)
    (hf0 : f θ ≠ 0) (hg0 : g θ ≠ 0) : logDensityScoreVec (fun θ' ↦ f θ' * g θ') θ =
      logDensityScoreVec f θ + logDensityScoreVec g θ :=
  funext fun i ↦ by
    simp only [logDensityScoreVec_apply, Pi.add_apply, logDensityScore_mul hf hg hf0 hg0,
      add_apply]

/-- Coordinate product rule for `observedInfoMatrix`. -/
theorem observedInfoMatrix_mul (hf : ContDiffAt ℝ 2 f θ) (hg : ContDiffAt ℝ 2 g θ) (hf0 : f θ ≠ 0)
    (hg0 : g θ ≠ 0) : observedInfoMatrix (fun θ' ↦ f θ' * g θ') θ =
      observedInfoMatrix f θ + observedInfoMatrix g θ :=
  Matrix.ext fun i j ↦ by
    simp only [observedInfoMatrix_apply, Matrix.add_apply, observedInfoBilin_mul hf hg hf0 hg0,
      add_apply]

/-- Symmetry of `observedInfoMatrix p θ` when `p` is `C²` at `θ` and `p θ ≠ 0`. -/
theorem isSymm_observedInfoMatrix (hp : ContDiffAt ℝ 2 p θ) (hp0 : p θ ≠ 0) :
    (observedInfoMatrix p θ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ observedInfoBilin_comm hp hp0 (Pi.single j 1) (Pi.single i 1)

end CoordinateScoreAndObservedInfo

/-! ### Finite Latent-Variable Marginal Model and Posterior Weights -/

section LatentPosterior

variable {E Z : Type*} [Fintype Z] {q : E → Z → ℝ} {θ : E}

/-- Marginal density `m(θ) = ∑ z, q θ z` of a finite latent-variable model `q : E → Z → ℝ`. -/
def marginalDensity (q : E → Z → ℝ) (θ : E) : ℝ := ∑ z : Z, q θ z

/-- Definitional unfolding of `marginalDensity`. -/
lemma marginalDensity_def (q : E → Z → ℝ) : marginalDensity q = fun θ ↦ ∑ z : Z, q θ z := by rfl

/-- Pointwise evaluation of `marginalDensity`. -/
@[grind =] lemma marginalDensity_apply (q : E → Z → ℝ) (θ : E) :
    marginalDensity q θ = ∑ z : Z, q θ z := by rfl

/-- Nonnegativity of `marginalDensity` under nonnegative component densities. -/
theorem marginalDensity_nonneg (hq : ∀ z, 0 ≤ q θ z) : 0 ≤ marginalDensity q θ :=
  Finset.sum_nonneg fun z _ ↦ hq z

/-- Latent posterior weight `w_θ(z) = q θ z / ∑ z', q θ z'`. -/
noncomputable def latentPosteriorWeight (q : E → Z → ℝ) (θ : E) (z : Z) : ℝ :=
  q θ z / marginalDensity q θ

/-- Definitional unfolding of `latentPosteriorWeight`. -/
lemma latentPosteriorWeight_def (q : E → Z → ℝ) (θ : E) :
    latentPosteriorWeight q θ = fun z ↦ q θ z / marginalDensity q θ := by rfl

/-- Pointwise evaluation of `latentPosteriorWeight`. -/
@[grind =] lemma latentPosteriorWeight_apply (q : E → Z → ℝ) (θ : E) (z : Z) :
    latentPosteriorWeight q θ z = q θ z / marginalDensity q θ := by rfl

/-- Posterior weights sum to `1` whenever the marginal density is nonzero. -/
theorem sum_latentPosteriorWeight_eq_one (hm : marginalDensity q θ ≠ 0) :
    ∑ z : Z, latentPosteriorWeight q θ z = 1 := by
  simp only [latentPosteriorWeight_apply, ← Finset.sum_div]
  exact div_self hm

/-- Nonnegativity of `latentPosteriorWeight` under nonnegative densities. -/
theorem latentPosteriorWeight_nonneg {z : Z} (hq : 0 ≤ q θ z) (hm : 0 ≤ marginalDensity q θ) :
    0 ≤ latentPosteriorWeight q θ z :=
  div_nonneg hq hm

/-- Strict positivity of `latentPosteriorWeight` under positive component and marginal densities. -/
theorem latentPosteriorWeight_pos {z : Z} (hq : 0 < q θ z) (hm : 0 < marginalDensity q θ) :
    0 < latentPosteriorWeight q θ z :=
  div_pos hq hm

/-- Latent posterior `PMF Z` when `∀ z, 0 ≤ q θ z` and `0 < marginalDensity q θ`. -/
noncomputable def latentPosteriorPMF (q : E → Z → ℝ) (θ : E) (h0 : ∀ z, 0 ≤ q θ z)
    (hm : 0 < marginalDensity q θ) : PMF Z :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (latentPosteriorWeight q θ z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ latentPosteriorWeight_nonneg (h0 z) hm.le,
      sum_latentPosteriorWeight_eq_one hm.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `latentPosteriorPMF`. -/
lemma latentPosteriorPMF_def (q : E → Z → ℝ) (θ : E) (h0 : ∀ z, 0 ≤ q θ z)
    (hm : 0 < marginalDensity q θ) : latentPosteriorPMF q θ h0 hm =
    PMF.ofFintype (fun z ↦ ENNReal.ofReal (latentPosteriorWeight q θ z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ latentPosteriorWeight_nonneg (h0 z) hm.le,
        sum_latentPosteriorWeight_eq_one hm.ne', ENNReal.ofReal_one]) := by rfl

/-- Pointwise mass of `latentPosteriorPMF`. -/
@[simp, grind =] lemma latentPosteriorPMF_apply (q : E → Z → ℝ) (θ : E) (h0 : ∀ z, 0 ≤ q θ z)
    (hm : 0 < marginalDensity q θ) (z : Z) :
    latentPosteriorPMF q θ h0 hm z = ENNReal.ofReal (latentPosteriorWeight q θ z) :=
  PMF.ofFintype_apply _ z

private lemma weighted_cov_eq_sum_sub {w a b : Z → ℝ} (hw : ∑ z : Z, w z = 1) :
    ∑ z : Z, w z * ((a z - ∑ z' : Z, w z' * a z') * (b z - ∑ z' : Z, w z' * b z')) =
      (∑ z : Z, w z * (a z * b z)) - (∑ z : Z, w z * a z) * ∑ z : Z, w z * b z := by
  set ma := ∑ z : Z, w z * a z
  set mb := ∑ z : Z, w z * b z
  have h1 (z) : w z * ((a z - ma) * (b z - mb)) =
      w z * (a z * b z) - mb * (w z * a z) - ma * (w z * b z) + w z * (ma * mb) := by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hw]
  change (∑ z, w z * (a z * b z)) - mb * ma - ma * mb + 1 * (ma * mb) = _
  ring

private lemma weight_mul_congr {π : Z → ℝ} {L : E → Z → ℝ} {z : Z} {a b : ℝ}
    (h : π z ≠ 0 → a = b) : latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z * a =
      latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z * b := by
  by_cases hπ : π z = 0 <;> simp [latentPosteriorWeight_apply, *]

end LatentPosterior

/-! ### Dempster–Laird–Rubin Score and Louis Bilinear Identity -/

section LouisBilinear

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Z] {q : E → Z → ℝ}
variable {θ : E}

/-- Posterior expectation of the complete-data observed information bilinear form. -/
noncomputable def expectedCompleteInfoBilin (q : E → Z → ℝ) (θ : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ z : Z, latentPosteriorWeight q θ z • observedInfoBilin (fun θ' ↦ q θ' z) θ

/-- Definitional unfolding of `expectedCompleteInfoBilin`. -/
lemma expectedCompleteInfoBilin_def (q : E → Z → ℝ) (θ : E) : expectedCompleteInfoBilin q θ =
    ∑ z : Z, latentPosteriorWeight q θ z • observedInfoBilin (fun θ' ↦ q θ' z) θ := by rfl

/-- Pointwise bilinear evaluation of `expectedCompleteInfoBilin`. -/
@[grind =] lemma expectedCompleteInfoBilin_apply (q : E → Z → ℝ) (θ u v : E) :
    expectedCompleteInfoBilin q θ u v =
      ∑ z : Z, latentPosteriorWeight q θ z * observedInfoBilin (fun θ' ↦ q θ' z) θ u v := by
  simp [expectedCompleteInfoBilin_def]

/-- Missing-information bilinear form: posterior covariance of complete-data scores. -/
noncomputable def missingInfoBilin (q : E → Z → ℝ) (θ : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let s z := logDensityScore (fun θ' ↦ q θ' z) θ
  let m := ∑ z, latentPosteriorWeight q θ z • s z
  ∑ z, latentPosteriorWeight q θ z •
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (s z - m) (s z - m)

/-- Definitional unfolding of `missingInfoBilin`. -/
lemma missingInfoBilin_def (q : E → Z → ℝ) (θ : E) : missingInfoBilin q θ =
    let s z := logDensityScore (fun θ' ↦ q θ' z) θ
    let m := ∑ z, latentPosteriorWeight q θ z • s z
    ∑ z, latentPosteriorWeight q θ z •
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (s z - m) (s z - m) := by rfl

/-- Pointwise bilinear evaluation of `missingInfoBilin`. -/
@[grind =] lemma missingInfoBilin_apply (q : E → Z → ℝ) (θ u v : E) :
    missingInfoBilin q θ u v = ∑ z : Z, latentPosteriorWeight q θ z *
      ((logDensityScore (fun θ' ↦ q θ' z) θ u -
          ∑ z' : Z, latentPosteriorWeight q θ z' * logDensityScore (fun θ' ↦ q θ' z') θ u) *
        (logDensityScore (fun θ' ↦ q θ' z) θ v -
          ∑ z' : Z, latentPosteriorWeight q θ z' * logDensityScore (fun θ' ↦ q θ' z') θ v)) := by
  simp only [missingInfoBilin_def, sum_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.mul_apply', sub_apply, smul_eq_mul]

/-- Algebraic second-moment decomposition of `missingInfoBilin` when `marginalDensity q θ ≠ 0`. -/
theorem missingInfoBilin_eq_sum_sub (hm : marginalDensity q θ ≠ 0) : missingInfoBilin q θ =
    (∑ z : Z, latentPosteriorWeight q θ z • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (logDensityScore (fun θ' ↦ q θ' z) θ) (logDensityScore (fun θ' ↦ q θ' z) θ)) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (∑ z : Z, latentPosteriorWeight q θ z • logDensityScore (fun θ' ↦ q θ' z) θ)
      (∑ z : Z, latentPosteriorWeight q θ z • logDensityScore (fun θ' ↦ q θ' z) θ) := by
  ext u v
  simp only [missingInfoBilin_apply, sub_apply, sum_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
  exact weighted_cov_eq_sum_sub (sum_latentPosteriorWeight_eq_one hm)

/-- **Dempster–Laird–Rubin incomplete-data score identity**. -/
theorem logDensityScore_marginalDensity (hd : ∀ z, DifferentiableAt ℝ (fun θ' ↦ q θ' z) θ)
    (hz0 : ∀ z, q θ z = 0 → fderiv ℝ (fun θ' ↦ q θ' z) θ = 0) (hm : marginalDensity q θ ≠ 0) :
    logDensityScore (marginalDensity q) θ =
      ∑ z : Z, latentPosteriorWeight q θ z • logDensityScore (fun θ' ↦ q θ' z) θ := by
  have hsum : HasFDerivAt (marginalDensity q) (∑ z : Z, fderiv ℝ (fun θ' ↦ q θ' z) θ) θ :=
    HasFDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) ↦ (hd z).hasFDerivAt
  rw [logDensityScore_def, (hasFDerivAt_log_density hsum hm).fderiv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hqz : q θ z = 0
  · simp [latentPosteriorWeight_apply, hqz, hz0 z hqz]
  · rw [logDensityScore_eq_inv_smul_fderiv (hd z) hqz, smul_smul, latentPosteriorWeight_apply]
    congr 1
    field_simp [hqz]

/-- Prior-factored Dempster–Laird–Rubin score identity for `q θ' z = π z * L θ' z`. -/
theorem logDensityScore_marginal_const_mul {π : Z → ℝ} {L : E → Z → ℝ}
    (hd : ∀ z, DifferentiableAt ℝ (fun θ' ↦ L θ' z) θ) (hL0 : ∀ z, L θ z ≠ 0)
    (hm : (∑ z : Z, π z * L θ z) ≠ 0) : logDensityScore (fun θ' ↦ ∑ z : Z, π z * L θ' z) θ =
      ∑ z : Z, latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z •
        logDensityScore (fun θ' ↦ L θ' z) θ := by
  have hz0 : ∀ z, π z * L θ z = 0 → fderiv ℝ (fun θ' ↦ π z * L θ' z) θ = 0 := fun z hz ↦ by
    simp [(mul_eq_zero.mp hz).resolve_right (hL0 z)]
  change logDensityScore (marginalDensity (fun θ' z ↦ π z * L θ' z)) θ = _
  rw [logDensityScore_marginalDensity (fun z ↦ (hd z).const_mul (π z)) hz0 hm]
  ext u
  simp only [sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun z _ ↦ weight_mul_congr fun hπ ↦ by
    rw [logDensityScore_const_mul hπ ((hd z).continuousAt.eventually_ne (hL0 z))]

/-- **Louis' missing-information identity** (bilinear form). -/
theorem observedInfoBilin_marginalDensity {dq : Z → E → E →L[ℝ] ℝ} {d2q : Z → E →L[ℝ] E →L[ℝ] ℝ}
    (hdq : ∀ z, ∀ᶠ θ' in 𝓝 θ, HasFDerivAt (fun θ'' ↦ q θ'' z) (dq z θ') θ')
    (hd2q : ∀ z, HasFDerivAt (dq z) (d2q z) θ) (hz0 : ∀ z, q θ z = 0 → dq z θ = 0 ∧ d2q z = 0)
    (hm : marginalDensity q θ ≠ 0) :
    observedInfoBilin (marginalDensity q) θ =
      expectedCompleteInfoBilin q θ - missingInfoBilin q θ := by
  -- Step 1: Differentiate the finite marginal sum twice at `θ` and apply Dempster–Laird–Rubin.
  have hdq_all : ∀ᶠ θ' in 𝓝 θ, HasFDerivAt (marginalDensity q) (∑ z : Z, dq z θ') θ' :=
    (Filter.eventually_all.mpr hdq).mono fun _ hθ' ↦
      HasFDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) ↦ hθ' z
  have hd2q_sum : HasFDerivAt (fun θ' ↦ ∑ z : Z, dq z θ') (∑ z : Z, d2q z) θ :=
    HasFDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) ↦ hd2q z
  have hdlr := logDensityScore_marginalDensity (fun z ↦ (hdq z).self_of_nhds.differentiableAt)
    (fun z hqz ↦ by rw [(hdq z).self_of_nhds.fderiv, (hz0 z hqz).1]) hm
  -- Step 2: Expand `J_{m_q}` via the second-derivative quotient rule and match each `z`-term.
  ext u v
  rw [observedInfoBilin_eq_neg_inv_smul_add hdq_all hd2q_sum hm u v, hdlr, sub_apply,
    sub_apply, expectedCompleteInfoBilin_apply, missingInfoBilin_eq_sum_sub hm]
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul, Finset.mul_sum]
  have hterm (z : Z) : -(marginalDensity q θ)⁻¹ * d2q z u v =
      latentPosteriorWeight q θ z * observedInfoBilin (fun θ' ↦ q θ' z) θ u v -
        latentPosteriorWeight q θ z *
          (logDensityScore (fun θ' ↦ q θ' z) θ u * logDensityScore (fun θ' ↦ q θ' z) θ v) := by
    by_cases hqz : q θ z = 0
    · simp [latentPosteriorWeight_apply, hqz, (hz0 z hqz).2]
    · rw [observedInfoBilin_eq_neg_inv_smul_add (hdq z) (hd2q z) hqz u v, ← mul_sub,
        add_sub_cancel_right, latentPosteriorWeight_apply]
      field_simp [hqz, hm]
  simp_rw [hterm, Finset.sum_sub_distrib]
  ring

/-- Louis' missing-information identity for `C²` component densities that are nonzero at `θ`. -/
theorem observedInfoBilin_marginalDensity_of_contDiffAt
    (hq : ∀ z, ContDiffAt ℝ 2 (fun θ' ↦ q θ' z) θ) (hq0 : ∀ z, q θ z ≠ 0)
    (hm : marginalDensity q θ ≠ 0) : observedInfoBilin (marginalDensity q) θ =
      expectedCompleteInfoBilin q θ - missingInfoBilin q θ :=
  observedInfoBilin_marginalDensity (fun z ↦ (contDiffAt_two_fderiv (hq z)).1)
    (fun z ↦ (contDiffAt_two_fderiv (hq z)).2) (fun z h ↦ absurd h (hq0 z)) hm

/-- Prior-factored Louis missing-information identity for `q θ' z = π z * L θ' z`. -/
theorem observedInfoBilin_marginal_const_mul {π : Z → ℝ} {L : E → Z → ℝ}
    (hL : ∀ z, ContDiffAt ℝ 2 (fun θ' ↦ L θ' z) θ) (hL0 : ∀ z, L θ z ≠ 0)
    (hm : (∑ z : Z, π z * L θ z) ≠ 0) :
    observedInfoBilin (fun θ' ↦ ∑ z : Z, π z * L θ' z) θ =
      (∑ z, latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z •
        observedInfoBilin (fun θ' ↦ L θ' z) θ) -
      (let s z := logDensityScore (fun θ' ↦ L θ' z) θ
       let m := ∑ z, latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z • s z
       ∑ z, latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z •
         (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (s z - m) (s z - m)) := by
  have hev : ∀ z, ∀ᶠ θ' in 𝓝 θ, L θ' z ≠ 0 := fun z ↦ (hL z).continuousAt.eventually_ne (hL0 z)
  change observedInfoBilin (marginalDensity (fun θ' z ↦ π z * L θ' z)) θ = _
  rw [observedInfoBilin_marginalDensity (q := fun θ' z ↦ π z * L θ' z)
    (dq := fun z θ' ↦ π z • fderiv ℝ (fun θ'' ↦ L θ'' z) θ')
    (d2q := fun z ↦ π z • fderiv ℝ (fderiv ℝ (fun θ'' ↦ L θ'' z)) θ)
    (fun z ↦ (contDiffAt_two_fderiv (hL z)).1.mono fun _ h ↦ h.const_mul (π z))
    (fun z ↦ (contDiffAt_two_fderiv (hL z)).2.const_smul (π z))
    (fun z hz ↦ by simp [(mul_eq_zero.mp hz).resolve_right (hL0 z)]) hm]
  ext u v
  simp only [sub_apply, expectedCompleteInfoBilin_apply, missingInfoBilin_apply,
    sum_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul]
  have hs (w : E) : (∑ z', latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z' *
      logDensityScore (fun θ' ↦ π z' * L θ' z') θ w) = _ :=
    Finset.sum_congr rfl fun z _ ↦ weight_mul_congr fun hπ ↦ by
      rw [logDensityScore_const_mul hπ (hev z)]
  congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ weight_mul_congr fun hπ ↦ ?_
  · rw [observedInfoBilin_const_mul hπ (hev z)]
  · rw [hs u, hs v, logDensityScore_const_mul hπ (hev z)]

end LouisBilinear

/-! ### Coordinate Louis Identity, Positive Semidefiniteness, and Trace Reduction -/

section LouisMatrix

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z] {q : (ι → ℝ) → Z → ℝ} {θ : ι → ℝ}

/-- Coordinate matrix of posterior expected complete-data observed information on `ι → ℝ`. -/
noncomputable def expectedCompleteInfoMatrix (q : (ι → ℝ) → Z → ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ :=
  ∑ z : Z, latentPosteriorWeight q θ z • observedInfoMatrix (fun θ' ↦ q θ' z) θ

/-- Definitional unfolding of `expectedCompleteInfoMatrix`. -/
lemma expectedCompleteInfoMatrix_def (q : (ι → ℝ) → Z → ℝ) (θ : ι → ℝ) :
    expectedCompleteInfoMatrix q θ =
      ∑ z : Z, latentPosteriorWeight q θ z • observedInfoMatrix (fun θ' ↦ q θ' z) θ := by rfl

/-- Entry `(i, j)` of `expectedCompleteInfoMatrix`. -/
@[grind =] lemma expectedCompleteInfoMatrix_apply (q : (ι → ℝ) → Z → ℝ) (θ : ι → ℝ)
    (i j : ι) : expectedCompleteInfoMatrix q θ i j =
      ∑ z : Z, latentPosteriorWeight q θ z * observedInfoMatrix (fun θ' ↦ q θ' z) θ i j := by
  simp [expectedCompleteInfoMatrix_def, Matrix.sum_apply]

/-- Coordinate missing-information matrix: posterior covariance of complete-data score vectors. -/
noncomputable def missingInfoMatrix (q : (ι → ℝ) → Z → ℝ) (θ : ι → ℝ) : Matrix ι ι ℝ :=
  let s z := logDensityScoreVec (fun θ' ↦ q θ' z) θ
  let m := ∑ z, latentPosteriorWeight q θ z • s z
  ∑ z, latentPosteriorWeight q θ z • Matrix.vecMulVec (s z - m) (s z - m)

/-- Definitional unfolding of `missingInfoMatrix`. -/
lemma missingInfoMatrix_def (q : (ι → ℝ) → Z → ℝ) (θ : ι → ℝ) : missingInfoMatrix q θ =
    let s z := logDensityScoreVec (fun θ' ↦ q θ' z) θ
    let m := ∑ z, latentPosteriorWeight q θ z • s z
    ∑ z, latentPosteriorWeight q θ z • Matrix.vecMulVec (s z - m) (s z - m) := by rfl

/-- Entry `(i, j)` of `missingInfoMatrix`. -/
@[grind =] lemma missingInfoMatrix_apply (q : (ι → ℝ) → Z → ℝ) (θ : ι → ℝ) (i j : ι) :
    missingInfoMatrix q θ i j = ∑ z : Z, latentPosteriorWeight q θ z *
      ((logDensityScoreVec (fun θ' ↦ q θ' z) θ i -
          ∑ z' : Z, latentPosteriorWeight q θ z' * logDensityScoreVec (fun θ' ↦ q θ' z') θ i) *
        (logDensityScoreVec (fun θ' ↦ q θ' z) θ j -
          ∑ z' : Z, latentPosteriorWeight q θ z' *
            logDensityScoreVec (fun θ' ↦ q θ' z') θ j)) := by
  simp [missingInfoMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Second-moment outer-product identity for `missingInfoMatrix`. -/
theorem missingInfoMatrix_eq_sum_vecMulVec_sub (hm : marginalDensity q θ ≠ 0) :
    missingInfoMatrix q θ = (∑ z : Z, latentPosteriorWeight q θ z •
      Matrix.vecMulVec (logDensityScoreVec (fun θ' ↦ q θ' z) θ)
        (logDensityScoreVec (fun θ' ↦ q θ' z) θ)) - Matrix.vecMulVec
      (∑ z : Z, latentPosteriorWeight q θ z • logDensityScoreVec (fun θ' ↦ q θ' z) θ)
      (∑ z : Z, latentPosteriorWeight q θ z • logDensityScoreVec (fun θ' ↦ q θ' z) θ) := by
  ext i j
  simp only [missingInfoMatrix_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact weighted_cov_eq_sum_sub (sum_latentPosteriorWeight_eq_one hm)

/-- Identification of `missingInfoMatrix` with `ProbabilityTheory.vecCov` under the posterior. -/
theorem missingInfoMatrix_eq_vecCov [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (h0 : ∀ z, 0 ≤ q θ z) (hm : 0 < marginalDensity q θ) : missingInfoMatrix q θ =
      vecCov (latentPosteriorPMF q θ h0 hm).toMeasure
        (fun z ↦ logDensityScoreVec (fun θ' ↦ q θ' z) θ) := by
  ext i j
  rw [missingInfoMatrix_apply, vecCov_apply, covariance]
  simp only [PMF.integral_eq_sum, latentPosteriorPMF_apply, smul_eq_mul]
  simp_rw [fun z' ↦ ENNReal.toReal_ofReal (latentPosteriorWeight_nonneg (h0 z') hm.le)]

/-- Coordinate Dempster–Laird–Rubin incomplete-data score vector identity. -/
theorem logDensityScoreVec_marginalDensity (hd : ∀ z, DifferentiableAt ℝ (fun θ' ↦ q θ' z) θ)
    (hz0 : ∀ z, q θ z = 0 → fderiv ℝ (fun θ' ↦ q θ' z) θ = 0) (hm : marginalDensity q θ ≠ 0) :
    logDensityScoreVec (marginalDensity q) θ =
      ∑ z : Z, latentPosteriorWeight q θ z • logDensityScoreVec (fun θ' ↦ q θ' z) θ :=
  funext fun i ↦ by
    simp only [logDensityScoreVec_apply, logDensityScore_marginalDensity hd hz0 hm,
      sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Coordinate prior-factored Dempster–Laird–Rubin score identity for `q θ' z = π z * L θ' z`. -/
theorem logDensityScoreVec_marginal_const_mul {π : Z → ℝ} {L : (ι → ℝ) → Z → ℝ}
    (hd : ∀ z, DifferentiableAt ℝ (fun θ' ↦ L θ' z) θ) (hL0 : ∀ z, L θ z ≠ 0)
    (hm : (∑ z : Z, π z * L θ z) ≠ 0) : logDensityScoreVec (fun θ' ↦ ∑ z : Z, π z * L θ' z) θ =
      ∑ z : Z, latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z •
        logDensityScoreVec (fun θ' ↦ L θ' z) θ :=
  funext fun i ↦ by
    simp only [logDensityScoreVec_apply, logDensityScore_marginal_const_mul hd hL0 hm,
      sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Louis' missing-information identity** (coordinate matrix form). -/
theorem observedInfoMatrix_marginalDensity {dq : Z → (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    {d2q : Z → (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ}
    (hdq : ∀ z, ∀ᶠ θ' in 𝓝 θ, HasFDerivAt (fun θ'' ↦ q θ'' z) (dq z θ') θ')
    (hd2q : ∀ z, HasFDerivAt (dq z) (d2q z) θ) (hz0 : ∀ z, q θ z = 0 → dq z θ = 0 ∧ d2q z = 0)
    (hm : marginalDensity q θ ≠ 0) : observedInfoMatrix (marginalDensity q) θ =
      expectedCompleteInfoMatrix q θ - missingInfoMatrix q θ := by
  ext i j
  have h := DFunLike.congr_fun (DFunLike.congr_fun
    (observedInfoBilin_marginalDensity hdq hd2q hz0 hm) (Pi.single i 1)) (Pi.single j 1)
  simp only [sub_apply, expectedCompleteInfoBilin_apply, missingInfoBilin_apply] at h
  simpa only [observedInfoMatrix_apply, Matrix.sub_apply, expectedCompleteInfoMatrix_apply,
    missingInfoMatrix_apply, logDensityScoreVec_apply] using h

/-- Coordinate Louis missing-information identity for `C²` components nonzero at `θ`. -/
theorem observedInfoMatrix_marginalDensity_of_contDiffAt
    (hq : ∀ z, ContDiffAt ℝ 2 (fun θ' ↦ q θ' z) θ) (hq0 : ∀ z, q θ z ≠ 0)
    (hm : marginalDensity q θ ≠ 0) : observedInfoMatrix (marginalDensity q) θ =
      expectedCompleteInfoMatrix q θ - missingInfoMatrix q θ := by
  ext i j
  have h := DFunLike.congr_fun (DFunLike.congr_fun
    (observedInfoBilin_marginalDensity_of_contDiffAt hq hq0 hm) (Pi.single i 1)) (Pi.single j 1)
  simp only [sub_apply, expectedCompleteInfoBilin_apply, missingInfoBilin_apply] at h
  simpa only [observedInfoMatrix_apply, Matrix.sub_apply, expectedCompleteInfoMatrix_apply,
    missingInfoMatrix_apply, logDensityScoreVec_apply] using h

/-- Coordinate prior-factored Louis missing-information identity for `q θ' z = π z * L θ' z`. -/
theorem observedInfoMatrix_marginal_const_mul {π : Z → ℝ} {L : (ι → ℝ) → Z → ℝ}
    (hL : ∀ z, ContDiffAt ℝ 2 (fun θ' ↦ L θ' z) θ) (hL0 : ∀ z, L θ z ≠ 0)
    (hm : (∑ z : Z, π z * L θ z) ≠ 0) :
    observedInfoMatrix (fun θ' ↦ ∑ z : Z, π z * L θ' z) θ =
      (∑ z, latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z •
        observedInfoMatrix (fun θ' ↦ L θ' z) θ) -
      (let s z := logDensityScoreVec (fun θ' ↦ L θ' z) θ
       let m := ∑ z, latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z • s z
       ∑ z, latentPosteriorWeight (fun θ' z ↦ π z * L θ' z) θ z •
         Matrix.vecMulVec (s z - m) (s z - m)) := by
  ext i j
  have h := DFunLike.congr_fun (DFunLike.congr_fun
    (observedInfoBilin_marginal_const_mul hL hL0 hm) (Pi.single i 1)) (Pi.single j 1)
  simp only [observedInfoMatrix_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    logDensityScoreVec_apply, smul_eq_mul]
  simpa only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.mul_apply', observedInfoBilin_apply, logDensityScore_apply,
    smul_eq_mul] using h

/-- Symmetry of `missingInfoMatrix`. -/
theorem isSymm_missingInfoMatrix (q : (ι → ℝ) → Z → ℝ) (θ : ι → ℝ) :
    (missingInfoMatrix q θ).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
  simp only [missingInfoMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `missingInfoMatrix q θ` under nonnegative component densities. -/
theorem posSemidef_missingInfoMatrix (h0 : ∀ z, 0 ≤ q θ z) :
    (missingInfoMatrix q θ).PosSemidef := by
  rw [missingInfoMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun z _ ↦ ?_
  let d := logDensityScoreVec (fun θ' ↦ q θ' z) θ -
    ∑ z', latentPosteriorWeight q θ z' • logDensityScoreVec (fun θ' ↦ q θ' z') θ
  exact (by simpa using Matrix.posSemidef_vecMulVec_self_star d :
    (Matrix.vecMulVec d d).PosSemidef).smul
    (latentPosteriorWeight_nonneg (h0 z) (marginalDensity_nonneg h0))

/-- Explicit posterior squared-norm formula for `(missingInfoMatrix q θ).trace`. -/
theorem trace_missingInfoMatrix (q : (ι → ℝ) → Z → ℝ) (θ : ι → ℝ) :
    (missingInfoMatrix q θ).trace = ∑ z : Z, latentPosteriorWeight q θ z *
      ∑ i : ι, (logDensityScoreVec (fun θ' ↦ q θ' z) θ i -
        ∑ z' : Z, latentPosteriorWeight q θ z' *
          logDensityScoreVec (fun θ' ↦ q θ' z') θ i) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, missingInfoMatrix_apply, sq, Finset.mul_sum]
  exact Finset.sum_comm

/-- Nonnegativity of `(missingInfoMatrix q θ).trace` under nonnegative component densities. -/
theorem trace_missingInfoMatrix_nonneg (h0 : ∀ z, 0 ≤ q θ z) :
    0 ≤ (missingInfoMatrix q θ).trace := by
  rw [trace_missingInfoMatrix]
  exact Finset.sum_nonneg fun z _ ↦
    mul_nonneg (latentPosteriorWeight_nonneg (h0 z) (marginalDensity_nonneg h0))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict positivity of `(missingInfoMatrix q θ).trace` under distinct score vectors. -/
theorem trace_missingInfoMatrix_pos_of_ne (h0 : ∀ z, 0 ≤ q θ z) {z₁ z₂ : Z}
    (hz₁ : 0 < latentPosteriorWeight q θ z₁) (hz₂ : 0 < latentPosteriorWeight q θ z₂)
    (hne : logDensityScoreVec (fun θ' ↦ q θ' z₁) θ ≠ logDensityScoreVec (fun θ' ↦ q θ' z₂) θ) :
    0 < (missingInfoMatrix q θ).trace := by
  let s z := logDensityScoreVec (fun θ' ↦ q θ' z) θ
  let sBar i := ∑ z' : Z, latentPosteriorWeight q θ z' * s z' i
  obtain ⟨z₀, hw₀, hsz₀⟩ : ∃ z₀ : Z, 0 < latentPosteriorWeight q θ z₀ ∧ s z₀ ≠ sBar :=
    if h1 : s z₁ = sBar then ⟨z₂, hz₂, fun h2 ↦ hne (h1.trans h2.symm)⟩ else ⟨z₁, hz₁, h1⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hsz₀
  rw [trace_missingInfoMatrix]
  exact lt_of_lt_of_le (mul_pos hw₀ (lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))
    (Finset.single_le_sum (f := fun i ↦ (s z₀ i - sBar i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))))
    (Finset.single_le_sum (f := fun z ↦ latentPosteriorWeight q θ z * ∑ i, (s z i - sBar i) ^ 2)
      (fun z _ ↦ mul_nonneg (latentPosteriorWeight_nonneg (h0 z) (marginalDensity_nonneg h0))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Finset.mem_univ z₀))

/-- Loewner dominance of expected complete-data information over marginal observed information. -/
theorem posSemidef_expectedCompleteInfoMatrix_sub_observedInfoMatrix
    (hq : ∀ z, ContDiffAt ℝ 2 (fun θ' ↦ q θ' z) θ) (hq0 : ∀ z, 0 < q θ z)
    (hm : 0 < marginalDensity q θ) :
    (expectedCompleteInfoMatrix q θ - observedInfoMatrix (marginalDensity q) θ).PosSemidef := by
  rw [observedInfoMatrix_marginalDensity_of_contDiffAt hq (fun z ↦ (hq0 z).ne') hm.ne',
    sub_sub_cancel]
  exact posSemidef_missingInfoMatrix fun z ↦ (hq0 z).le

/-- Marginal observed information trace never exceeds expected complete-data information trace. -/
theorem trace_observedInfoMatrix_marginal_le (hq : ∀ z, ContDiffAt ℝ 2 (fun θ' ↦ q θ' z) θ)
    (hq0 : ∀ z, 0 < q θ z) (hm : 0 < marginalDensity q θ) :
    (observedInfoMatrix (marginalDensity q) θ).trace ≤
      (expectedCompleteInfoMatrix q θ).trace := by
  rw [observedInfoMatrix_marginalDensity_of_contDiffAt hq (fun z ↦ (hq0 z).ne') hm.ne',
    Matrix.trace_sub]
  linarith [trace_missingInfoMatrix_nonneg (θ := θ) fun z ↦ (hq0 z).le]

/-- Strict information trace reduction under distinct positively weighted score vectors. -/
theorem trace_observedInfoMatrix_marginal_lt_of_ne (hq : ∀ z, ContDiffAt ℝ 2 (fun θ' ↦ q θ' z) θ)
    (hq0 : ∀ z, 0 < q θ z) (hm : 0 < marginalDensity q θ) {z₁ z₂ : Z}
    (hz₁ : 0 < latentPosteriorWeight q θ z₁) (hz₂ : 0 < latentPosteriorWeight q θ z₂)
    (hne : logDensityScoreVec (fun θ' ↦ q θ' z₁) θ ≠ logDensityScoreVec (fun θ' ↦ q θ' z₂) θ) :
    (observedInfoMatrix (marginalDensity q) θ).trace <
      (expectedCompleteInfoMatrix q θ).trace := by
  rw [observedInfoMatrix_marginalDensity_of_contDiffAt hq (fun z ↦ (hq0 z).ne') hm.ne',
    Matrix.trace_sub]
  linarith [trace_missingInfoMatrix_pos_of_ne (fun z ↦ (hq0 z).le) hz₁ hz₂ hne]

end LouisMatrix

/-! ### Bimodal Gaussian Location Concrete Witness -/

section ConcreteWitness

/-- Symmetric two-component Gaussian location joint density on `(Fin 1 → ℝ) × Bool`. -/
noncomputable def bimodalLocationDensity (θ : Fin 1 → ℝ) (z : Bool) : ℝ :=
  if z then Real.exp (-(θ 0 + 1) ^ 2 / 2) else Real.exp (-(θ 0 - 1) ^ 2 / 2)

/-- Definitional unfolding of `bimodalLocationDensity`. -/
lemma bimodalLocationDensity_def (θ : Fin 1 → ℝ) (z : Bool) : bimodalLocationDensity θ z =
    if z then Real.exp (-(θ 0 + 1) ^ 2 / 2) else Real.exp (-(θ 0 - 1) ^ 2 / 2) := by rfl

/-- Evaluation of `bimodalLocationDensity` at `z = false`. -/
@[simp, grind =] lemma bimodalLocationDensity_false (θ : Fin 1 → ℝ) :
    bimodalLocationDensity θ false = Real.exp (-(θ 0 - 1) ^ 2 / 2) := by rfl

/-- Evaluation of `bimodalLocationDensity` at `z = true`. -/
@[simp, grind =] lemma bimodalLocationDensity_true (θ : Fin 1 → ℝ) :
    bimodalLocationDensity θ true = Real.exp (-(θ 0 + 1) ^ 2 / 2) := by rfl

private lemma score_exp_quad (c : ℝ) :
    logDensityScoreVec (fun θ' : Fin 1 → ℝ ↦ Real.exp (-(θ' 0 + c) ^ 2 / 2)) 0 0 = -c := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t + c) ^ 2 / 2) (-c) 0 := by
    simpa [neg_div] using (((hasDerivAt_id (0 : ℝ)).add_const c).pow 2).neg.div_const 2
  have hf := h1.comp_hasFDerivAt (0 : Fin 1 → ℝ)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  simp only [logDensityScoreVec_apply, logDensityScore_apply, Real.log_exp]
  change fderiv ℝ ((fun t : ℝ ↦ -(t + c) ^ 2 / 2) ∘
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) 0 (Pi.single 0 1) = -c
  rw [hf.fderiv]
  simp

private lemma logDensityScoreVec_bimodal_ne :
    logDensityScoreVec (fun θ' ↦ bimodalLocationDensity θ' false) 0 ≠
      logDensityScoreVec (fun θ' ↦ bimodalLocationDensity θ' true) 0 := fun h ↦ by
  have h0 := congr_fun h 0
  simp only [bimodalLocationDensity_false, bimodalLocationDensity_true, sub_eq_add_neg,
    score_exp_quad] at h0
  norm_num at h0

private lemma bimodal_pos (z : Bool) : 0 < bimodalLocationDensity 0 z := by
  cases z <;> simp [Real.exp_pos]

private lemma bimodal_marg_pos : 0 < marginalDensity bimodalLocationDensity 0 :=
  Finset.sum_pos (fun z _ ↦ bimodal_pos z) Finset.univ_nonempty

/-- Strictly positive missing-information trace at `θ = 0` for `bimodalLocationDensity`. -/
theorem trace_missingInfoMatrix_bimodalLocationDensity_zero_pos :
    0 < (missingInfoMatrix bimodalLocationDensity 0).trace :=
  trace_missingInfoMatrix_pos_of_ne (fun z ↦ (bimodal_pos z).le)
    (latentPosteriorWeight_pos (bimodal_pos false) bimodal_marg_pos)
    (latentPosteriorWeight_pos (bimodal_pos true) bimodal_marg_pos)
    logDensityScoreVec_bimodal_ne

/-- Strict marginal information trace reduction at `θ = 0` for `bimodalLocationDensity`. -/
theorem trace_observedInfoMatrix_bimodalLocationDensity_zero_lt :
    (observedInfoMatrix (marginalDensity bimodalLocationDensity) 0).trace <
      (expectedCompleteInfoMatrix bimodalLocationDensity 0).trace :=
  trace_observedInfoMatrix_marginal_lt_of_ne
    (fun z ↦ by cases z <;> dsimp [bimodalLocationDensity] <;> fun_prop)
    bimodal_pos bimodal_marg_pos
    (latentPosteriorWeight_pos (bimodal_pos false) bimodal_marg_pos)
    (latentPosteriorWeight_pos (bimodal_pos true) bimodal_marg_pos)
    logDensityScoreVec_bimodal_ne

end ConcreteWitness

end PaperLib.InformationTheory
