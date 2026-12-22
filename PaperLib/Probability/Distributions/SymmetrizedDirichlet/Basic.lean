module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Sqrt

/-!
# Symmetrized Dirichlet and Generalized Symmetrized Dirichlet Distributions

This module defines and develops the core measure-theoretic theory of the symmetrized Dirichlet
distribution $\mathcal{SD}(\alpha)$ and the generalized symmetrized Dirichlet distribution
$\mathcal{GSD}(\alpha, \mu_R)$ on `ι → ℝ` for a finite index type `ι`, built directly on
`TauCeti.Probability.dirichletMeasure`, `TauCeti.Probability.rademacherMeasure`,
`TauCeti.Probability.gammaMeasure`, and `TauCeti.Probability.uniformSphereMeasure`.

A symmetrized Dirichlet vector $U \sim \mathcal{SD}(\alpha)$ is constructed as
$U_i = S_i \sqrt{D_i}$ where $S = (S_i)_{i \in \iota}$ has independent Rademacher ($\pm 1$)
coordinates and $D \sim \mathrm{Dirichlet}(\alpha)$ is independent of $S$. A generalized
symmetrized Dirichlet vector $X \sim \mathcal{GSD}(\alpha, \mu_R)$ is constructed as $X = R U$
with radial law $\mu_R$ independent of $U \sim \mathcal{SD}(\alpha)$.

Specializing the radial law to the square root of a $\mathrm{Gamma}(\sum_i \alpha_i, 1/2)$
distribution produces the standardized Kotz Type I $\mathcal{GSD}$ law, which factors into
independent symmetric root-Gamma coordinates. At $\alpha \equiv 1/2$, each symmetric root-Gamma
coordinate is standard normal $\mathcal{N}(0, 1)$, yielding a direct proof that
$\mathcal{SD}(1/2, \dots, 1/2)$ coincides with the uniform law on the Euclidean unit sphere.

## Main declarations

- `ProbabilityTheory.ae_rademacherMeasure`, `ProbabilityTheory.rademacherMeasure_map_sq`,
  `ProbabilityTheory.rademacherMeasure_map_abs`, `ProbabilityTheory.rademacherMeasure_map_sign_mul`:
  elementary support and pushforward identities for `TauCeti.Probability.rademacherMeasure`.
- `ProbabilityTheory.symmDirichletMeasure`, `ProbabilityTheory.symmDirichletMeasure_def`,
  `ProbabilityTheory.symmDirichletMeasure_eq_zero_of_invalid`,
  `ProbabilityTheory.isProbabilityMeasure_symmDirichletMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_symmDirichletMeasure_iff`:
  definition and probability-measure characterization of $\mathcal{SD}(\alpha)$.
- `ProbabilityTheory.ae_sum_sq_eq_one_symmDirichletMeasure`,
  `ProbabilityTheory.ae_ne_zero_coord_symmDirichletMeasure`,
  `ProbabilityTheory.map_sq_symmDirichletMeasure`,
  `ProbabilityTheory.map_sign_mul_symmDirichletMeasure`:
  unit-sphere support, coordinate nonvanishing, squared-coordinate Dirichlet law, and coordinate
  sign-flip invariance of $\mathcal{SD}(\alpha)$.
- `ProbabilityTheory.genSymmDirichletMeasure`, `ProbabilityTheory.genSymmDirichletMeasure_def`,
  `ProbabilityTheory.genSymmDirichletMeasure_eq_zero_of_invalid`,
  `ProbabilityTheory.isProbabilityMeasure_genSymmDirichletMeasure`,
  `ProbabilityTheory.genSymmDirichletMeasure_dirac_one`,
  `ProbabilityTheory.map_sign_mul_genSymmDirichletMeasure`,
  `ProbabilityTheory.map_sum_sq_genSymmDirichletMeasure`,
  `ProbabilityTheory.map_norm_genSymmDirichletMeasure`,
  `ProbabilityTheory.genSymmDirichletMeasure_withDensity_radial`:
  definition, sign symmetry, radial law recovery, and radial Radon–Nikodym reweighting for
  $\mathcal{GSD}(\alpha, \mu_R)$.
- `ProbabilityTheory.symmRootGammaPDFReal`, `ProbabilityTheory.symmRootGammaMeasure`,
  `ProbabilityTheory.symmRootGammaMeasure_map_neg`,
  `ProbabilityTheory.symmRootGammaMeasure_map_sq`,
  `ProbabilityTheory.symmRootGammaMeasure_eq_withDensity`,
  `ProbabilityTheory.symmRootGammaMeasure_half`:
  one-dimensional symmetric root-Gamma law, its explicit Lebesgue density, and its standard
  Gaussian specialization at shape `1 / 2`.
- `ProbabilityTheory.stdKotzGSDMeasure`, `ProbabilityTheory.stdKotzGSDMeasure_def`,
  `ProbabilityTheory.stdKotzGSDMeasure_eq_pi_symmRootGammaMeasure`,
  `ProbabilityTheory.stdKotzGSDMeasure_eq_withDensity`,
  `ProbabilityTheory.map_eval_sq_stdKotzGSDMeasure`,
  `ProbabilityTheory.stdKotzGSDMeasure_half`,
  `ProbabilityTheory.symmDirichletMeasure_half_eq_map_uniformSphereMeasure`:
  standardized Kotz Type I $\mathcal{GSD}$ independence, joint density, squared-coordinate Gamma
  marginals, and equality between $\mathcal{SD}(1/2, \dots, 1/2)$ and the uniform sphere measure.
- `ProbabilityTheory.isProbabilityMeasure_symmDirichletMeasure_finTwo`,
  `ProbabilityTheory.not_isProbabilityMeasure_symmDirichletMeasure_zero`:
  non-vacuity and parameter-positivity sharpness witnesses on `Fin 2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Rademacher sign measure helpers -/

/-- A Rademacher sample equals `1` or `-1` almost surely. -/
theorem ae_rademacherMeasure :
    ∀ᵐ s : ℝ ∂rademacherMeasure, s = 1 ∨ s = -1 := by
  simpa using ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (μ := rademacherMeasure) (ε := id) Measure.map_id

/-- Squaring a Rademacher variable produces the Dirac mass at `1`. -/
@[simp]
theorem rademacherMeasure_map_sq :
    rademacherMeasure.map (fun s : ℝ ↦ s ^ 2) = Measure.dirac (1 : ℝ) := by
  have hae : (fun s : ℝ ↦ s ^ 2) =ᵐ[rademacherMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_rademacherMeasure] with s hs
    rcases hs with rfl | rfl <;> norm_num
  rw [Measure.map_congr hae, Measure.map_const]
  simp

/-- Taking the absolute value of a Rademacher variable produces the Dirac mass at `1`. -/
@[simp]
theorem rademacherMeasure_map_abs :
    rademacherMeasure.map (fun s : ℝ ↦ |s|) = Measure.dirac (1 : ℝ) := by
  have hae : (fun s : ℝ ↦ |s|) =ᵐ[rademacherMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_rademacherMeasure] with s hs
    rcases hs with rfl | rfl <;> norm_num
  rw [Measure.map_congr hae, Measure.map_const]
  simp

/-- Multiplying a Rademacher variable by `1` or `-1` leaves its law unchanged. -/
theorem rademacherMeasure_map_sign_mul {c : ℝ} (hc : c = 1 ∨ c = -1) :
    rademacherMeasure.map (fun s : ℝ ↦ c * s) = rademacherMeasure := by
  rcases hc with rfl | rfl
  · simp
  · rw [show (fun s : ℝ ↦ (-1 : ℝ) * s) = fun s ↦ -s from funext neg_one_mul,
      rademacherMeasure_map_neg]

/-! ### The symmetrized Dirichlet distribution -/

section SymmDirichlet

private theorem measurable_signSqrt {ι : Type*} [Finite ι] :
    Measurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ fun i ↦ p.1 i * Real.sqrt (p.2 i)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have h1 : Measurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ p.2 i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp measurable_snd
  exact h1.mul h2.sqrt

variable {ι : Type*} [Fintype ι]

/-- The symmetrized Dirichlet distribution $\mathcal{SD}(\alpha)$ on `ι → ℝ`, defined as the
pushforward of independent Rademacher signs and `TauCeti.Probability.dirichletMeasure α` under
`(s, d) ↦ fun i ↦ s i * √(d i)`. Outside the nonempty positive-parameter regime, it is the zero
measure. -/
def symmDirichletMeasure (α : ι → ℝ) : Measure (ι → ℝ) :=
  ((Measure.pi fun _ : ι ↦ rademacherMeasure).prod (dirichletMeasure α)).map
    fun p i ↦ p.1 i * Real.sqrt (p.2 i)

/-- Unfolding identity for `symmDirichletMeasure`. -/
theorem symmDirichletMeasure_def (α : ι → ℝ) :
    symmDirichletMeasure α =
      ((Measure.pi fun _ : ι ↦ rademacherMeasure).prod (dirichletMeasure α)).map
        fun p i ↦ p.1 i * Real.sqrt (p.2 i) :=
  rfl

/-- Outside the nonempty positive-parameter range, `symmDirichletMeasure α` is the zero measure. -/
@[simp]
theorem symmDirichletMeasure_eq_zero_of_invalid {α : ι → ℝ}
    (hα : ¬(Nonempty ι ∧ ∀ i, 0 < α i)) :
    symmDirichletMeasure α = 0 := by
  rw [symmDirichletMeasure_def, dirichletMeasure_eq_zero_of_invalid hα, Measure.prod_zero,
    Measure.map_zero]

/-- For a nonempty index type and positive shape vector `α`, `symmDirichletMeasure α` is a
probability measure. -/
theorem isProbabilityMeasure_symmDirichletMeasure [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) :
    IsProbabilityMeasure (symmDirichletMeasure α) := by
  rw [symmDirichletMeasure_def]
  have _ : IsProbabilityMeasure (dirichletMeasure α) :=
    isProbabilityMeasure_dirichletMeasure hα
  exact ⟨by
    rw [Measure.map_apply measurable_signSqrt MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- `symmDirichletMeasure α` is a probability measure if and only if `ι` is nonempty and every
shape parameter `α i` is strictly positive. -/
@[simp]
theorem isProbabilityMeasure_symmDirichletMeasure_iff {α : ι → ℝ} :
    IsProbabilityMeasure (symmDirichletMeasure α) ↔ Nonempty ι ∧ ∀ i, 0 < α i := by
  constructor
  · intro h
    by_contra hα
    rw [symmDirichletMeasure_eq_zero_of_invalid hα] at h
    exact not_isProbabilityMeasure_zero h
  · rintro ⟨hι, hα⟩
    exact @isProbabilityMeasure_symmDirichletMeasure _ _ hι _ hα

private theorem ae_pi_rademacherMeasure :
    ∀ᵐ s : ι → ℝ ∂(Measure.pi fun _ : ι ↦ rademacherMeasure), ∀ i, s i = 1 ∨ s i = -1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : ι ↦ rademacherMeasure) i).quasiMeasurePreserving.ae
    ae_rademacherMeasure

private theorem ae_prod_rademacher_dirichlet (α : ι → ℝ) :
    ∀ᵐ p : (ι → ℝ) × EuclideanSpace ℝ ι
      ∂((Measure.pi fun _ : ι ↦ rademacherMeasure).prod (dirichletMeasure α)),
      (∀ i, p.1 i = 1 ∨ p.1 i = -1) ∧ (∀ i, 0 < p.2 i) ∧ ∑ i, p.2 i = 1 := by
  by_cases hv : Nonempty ι ∧ ∀ i, 0 < α i
  · obtain ⟨hι, hα⟩ := hv
    have _ : IsProbabilityMeasure (dirichletMeasure α) :=
      @isProbabilityMeasure_dirichletMeasure _ _ hι _ hα
    have h1 := (Measure.quasiMeasurePreserving_fst (ν := dirichletMeasure α)).ae
      (ae_pi_rademacherMeasure (ι := ι))
    have h2 := (Measure.quasiMeasurePreserving_snd
      (μ := Measure.pi fun _ : ι ↦ rademacherMeasure)).ae (ae_pos_dirichletMeasure (a := α))
    have h3 := (Measure.quasiMeasurePreserving_snd
      (μ := Measure.pi fun _ : ι ↦ rademacherMeasure)).ae (ae_sum_eq_one_dirichletMeasure (a := α))
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩
  · rw [dirichletMeasure_eq_zero_of_invalid hv, Measure.prod_zero, ae_zero]
    exact Filter.eventually_bot

/-- A symmetrized Dirichlet vector lies almost surely on the Euclidean unit sphere. -/
theorem ae_sum_sq_eq_one_symmDirichletMeasure {α : ι → ℝ} :
    ∀ᵐ u ∂(symmDirichletMeasure α), ∑ i, (u i) ^ 2 = 1 := by
  rw [symmDirichletMeasure_def, ae_map_iff measurable_signSqrt.aemeasurable]
  · filter_upwards [ae_prod_rademacher_dirichlet α] with p ⟨hs, hdpos, hdsum⟩
    have hsq : ∀ i, (p.1 i * Real.sqrt (p.2 i)) ^ 2 = p.2 i := fun i ↦ by
      rw [mul_pow, Real.sq_sqrt (hdpos i).le]
      rcases hs i with h | h <;> simp [h]
    simp_rw [hsq]
    exact hdsum
  · exact isClosed_eq (by fun_prop) continuous_const |>.measurableSet

/-- Every coordinate of a symmetrized Dirichlet vector is almost surely nonzero. -/
theorem ae_ne_zero_coord_symmDirichletMeasure {α : ι → ℝ} :
    ∀ᵐ u ∂(symmDirichletMeasure α), ∀ i, u i ≠ 0 := by
  rw [symmDirichletMeasure_def, ae_map_iff measurable_signSqrt.aemeasurable]
  · filter_upwards [ae_prod_rademacher_dirichlet α] with p ⟨hs, hdpos, _⟩
    intro i
    apply mul_ne_zero
    · rcases hs i with h | h <;> simp [h]
    · exact (Real.sqrt_pos.mpr (hdpos i)).ne'
  · have hclosed : MeasurableSet {u : ι → ℝ | ∀ i, u i ≠ 0} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦
        (isClosed_singleton.preimage (continuous_apply i)).measurableSet.compl
    exact hclosed

/-- Squaring every coordinate of a symmetrized Dirichlet vector recovers the underlying Dirichlet
measure. -/
@[simp]
theorem map_sq_symmDirichletMeasure (α : ι → ℝ) :
    (symmDirichletMeasure α).map (fun u ↦ WithLp.toLp 2 (fun i ↦ (u i) ^ 2)) =
      dirichletMeasure α := by
  by_cases hv : Nonempty ι ∧ ∀ i, 0 < α i
  swap
  · rw [symmDirichletMeasure_eq_zero_of_invalid hv, dirichletMeasure_eq_zero_of_invalid hv,
      Measure.map_zero]
  obtain ⟨hι, hα⟩ := hv
  have _ : IsProbabilityMeasure (dirichletMeasure α) :=
    @isProbabilityMeasure_dirichletMeasure _ _ hι _ hα
  have hsq_meas : Measurable (fun u : ι → ℝ ↦ WithLp.toLp 2 (fun i ↦ (u i) ^ 2)) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).pow_const 2)
  rw [symmDirichletMeasure_def, Measure.map_map hsq_meas measurable_signSqrt]
  have hae : ((fun u : ι → ℝ ↦ WithLp.toLp 2 (fun i ↦ (u i) ^ 2)) ∘
      (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ fun i ↦ p.1 i * Real.sqrt (p.2 i))) =ᵐ[
      (Measure.pi fun _ : ι ↦ rademacherMeasure).prod (dirichletMeasure α)] Prod.snd := by
    filter_upwards [ae_prod_rademacher_dirichlet α] with p ⟨hs, hdpos, _⟩
    ext i
    simp only [Function.comp_apply, mul_pow, Real.sq_sqrt (hdpos i).le]
    rcases hs i with h | h <;> simp [h]
  rw [Measure.map_congr hae, Measure.map_snd_prod, measure_univ, one_smul]

/-- Coordinatewise sign flips leave `symmDirichletMeasure α` invariant. -/
theorem map_sign_mul_symmDirichletMeasure (α : ι → ℝ) {σ : ι → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    (symmDirichletMeasure α).map (fun u i ↦ σ i * u i) = symmDirichletMeasure α := by
  by_cases hv : Nonempty ι ∧ ∀ i, 0 < α i
  swap
  · rw [symmDirichletMeasure_eq_zero_of_invalid hv, Measure.map_zero]
  obtain ⟨hι, hα⟩ := hv
  have _ : IsProbabilityMeasure (dirichletMeasure α) :=
    @isProbabilityMeasure_dirichletMeasure _ _ hι _ hα
  have hflip_meas : Measurable (fun u : ι → ℝ ↦ fun i ↦ σ i * u i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  have hpi : (Measure.pi fun _ : ι ↦ rademacherMeasure).map (fun s i ↦ σ i * s i) =
      Measure.pi fun _ : ι ↦ rademacherMeasure := by
    rw [Measure.pi_map_pi (f := fun i (s : ℝ) ↦ σ i * s) (fun _ ↦ by fun_prop)]
    congr 1
    funext i
    exact rademacherMeasure_map_sign_mul (hσ i)
  rw [symmDirichletMeasure_def, Measure.map_map hflip_meas measurable_signSqrt]
  have hcomp : ((fun u : ι → ℝ ↦ fun i ↦ σ i * u i) ∘
      (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ fun i ↦ p.1 i * Real.sqrt (p.2 i))) =
      (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ fun i ↦ p.1 i * Real.sqrt (p.2 i)) ∘
        Prod.map (fun s i ↦ σ i * s i) id := by
    funext p
    funext i
    simp [mul_assoc]
  rw [hcomp, ← Measure.map_map measurable_signSqrt (hflip_meas.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hflip_meas measurable_id, hpi, Measure.map_id]

end SymmDirichlet

/-! ### The generalized symmetrized Dirichlet distribution -/

section GenSymmDirichlet

private theorem measurable_smul_pi {ι : Type*} :
    Measurable (fun p : ℝ × (ι → ℝ) ↦ p.1 • p.2) :=
  measurable_pi_iff.mpr fun i ↦
    measurable_fst.mul ((measurable_pi_apply i).comp measurable_snd)

variable {ι : Type*} [Fintype ι]

/-- The generalized symmetrized Dirichlet distribution $\mathcal{GSD}(\alpha, \mu_R)$ on `ι → ℝ`,
defined as the law of `R • U` where `R ~ μR` and `U ~ symmDirichletMeasure α` are independent. -/
def genSymmDirichletMeasure (α : ι → ℝ) (μR : Measure ℝ) : Measure (ι → ℝ) :=
  (μR.prod (symmDirichletMeasure α)).map fun p ↦ p.1 • p.2

/-- Unfolding identity for `genSymmDirichletMeasure`. -/
theorem genSymmDirichletMeasure_def (α : ι → ℝ) (μR : Measure ℝ) :
    genSymmDirichletMeasure α μR =
      (μR.prod (symmDirichletMeasure α)).map fun p ↦ p.1 • p.2 :=
  rfl

/-- Outside the nonempty positive-parameter range, `genSymmDirichletMeasure α μR` is the zero
measure. -/
@[simp]
theorem genSymmDirichletMeasure_eq_zero_of_invalid {α : ι → ℝ} (μR : Measure ℝ)
    (hα : ¬(Nonempty ι ∧ ∀ i, 0 < α i)) :
    genSymmDirichletMeasure α μR = 0 := by
  rw [genSymmDirichletMeasure_def, symmDirichletMeasure_eq_zero_of_invalid hα,
    Measure.prod_zero, Measure.map_zero]

/-- For a nonempty index type, positive shape vector `α`, and probability radial measure `μR`,
`genSymmDirichletMeasure α μR` is a probability measure. -/
theorem isProbabilityMeasure_genSymmDirichletMeasure [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (μR : Measure ℝ) [IsProbabilityMeasure μR] :
    IsProbabilityMeasure (genSymmDirichletMeasure α μR) := by
  have _ : IsProbabilityMeasure (symmDirichletMeasure α) :=
    isProbabilityMeasure_symmDirichletMeasure hα
  rw [genSymmDirichletMeasure_def]
  exact ⟨by
    rw [Measure.map_apply measurable_smul_pi MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Taking the radial law to be `Measure.dirac 1` recovers `symmDirichletMeasure α`. -/
@[simp]
theorem genSymmDirichletMeasure_dirac_one [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    genSymmDirichletMeasure α (Measure.dirac 1) = symmDirichletMeasure α := by
  have _ : IsProbabilityMeasure (symmDirichletMeasure α) :=
    isProbabilityMeasure_symmDirichletMeasure hα
  rw [genSymmDirichletMeasure_def]
  have hae : (fun p : ℝ × (ι → ℝ) ↦ p.1 • p.2) =ᵐ[(Measure.dirac (1 : ℝ)).prod
      (symmDirichletMeasure α)] Prod.snd := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := Measure.dirac (1 : ℝ))
      (ν := symmDirichletMeasure α)).ae (by simp : ∀ᵐ r ∂Measure.dirac (1 : ℝ), r = 1)
    filter_upwards [h1] with p hp
    simp [hp]
  rw [Measure.map_congr hae, Measure.map_snd_prod, measure_univ, one_smul]

/-- Coordinatewise sign flips leave `genSymmDirichletMeasure α μR` invariant. -/
theorem map_sign_mul_genSymmDirichletMeasure (α : ι → ℝ) (μR : Measure ℝ)
    {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    (genSymmDirichletMeasure α μR).map (fun x i ↦ σ i * x i) =
      genSymmDirichletMeasure α μR := by
  by_cases hv : Nonempty ι ∧ ∀ i, 0 < α i
  swap
  · rw [genSymmDirichletMeasure_eq_zero_of_invalid μR hv, Measure.map_zero]
  obtain ⟨hι, hα⟩ := hv
  have _ : IsProbabilityMeasure (symmDirichletMeasure α) :=
    @isProbabilityMeasure_symmDirichletMeasure _ _ hι _ hα
  have hflip_meas : Measurable (fun u : ι → ℝ ↦ fun i ↦ σ i * u i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  rw [genSymmDirichletMeasure_def, Measure.map_map hflip_meas measurable_smul_pi]
  have hcomp : ((fun x : ι → ℝ ↦ fun i ↦ σ i * x i) ∘ fun p : ℝ × (ι → ℝ) ↦ p.1 • p.2) =
      (fun p : ℝ × (ι → ℝ) ↦ p.1 • p.2) ∘ Prod.map id (fun u i ↦ σ i * u i) := by
    funext p
    funext i
    simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [hcomp, ← Measure.map_map measurable_smul_pi (measurable_id.prodMap hflip_meas),
    ← Measure.map_prod_map _ _ measurable_id hflip_meas, Measure.map_id,
    map_sign_mul_symmDirichletMeasure α hσ]

/-- The squared Euclidean norm of a $\mathcal{GSD}(\alpha, \mu_R)$ vector has the law of the square
of the radial variable. -/
theorem map_sum_sq_genSymmDirichletMeasure [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (μR : Measure ℝ) :
    (genSymmDirichletMeasure α μR).map (fun x ↦ ∑ i, (x i) ^ 2) =
      μR.map (fun r ↦ r ^ 2) := by
  have _ : IsProbabilityMeasure (symmDirichletMeasure α) :=
    isProbabilityMeasure_symmDirichletMeasure hα
  have hsum_meas : Measurable (fun x : ι → ℝ ↦ ∑ i, (x i) ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  rw [genSymmDirichletMeasure_def, Measure.map_map hsum_meas measurable_smul_pi]
  have hae : ((fun x : ι → ℝ ↦ ∑ i, (x i) ^ 2) ∘ fun p : ℝ × (ι → ℝ) ↦ p.1 • p.2) =ᵐ[
      μR.prod (symmDirichletMeasure α)] fun p ↦ p.1 ^ 2 := by
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := μR)).ae
      (ae_sum_sq_eq_one_symmDirichletMeasure (α := α))
    filter_upwards [h2] with p hp
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hp,
      mul_one]
  rw [Measure.map_congr hae,
    show (fun p : ℝ × (ι → ℝ) ↦ p.1 ^ 2) = (fun r : ℝ ↦ r ^ 2) ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- When the radial law `μR` is almost surely nonnegative, the Euclidean norm of a
$\mathcal{GSD}(\alpha, \mu_R)$ vector recovers `μR`. -/
theorem map_norm_genSymmDirichletMeasure [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (μR : Measure ℝ) (hR : ∀ᵐ r ∂μR, 0 ≤ r) :
    (genSymmDirichletMeasure α μR).map (fun x ↦ Real.sqrt (∑ i, (x i) ^ 2)) = μR := by
  have hsum_meas : Measurable (fun x : ι → ℝ ↦ ∑ i, (x i) ^ 2) :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  calc
    (genSymmDirichletMeasure α μR).map (fun x ↦ Real.sqrt (∑ i, (x i) ^ 2))
        = ((genSymmDirichletMeasure α μR).map (fun x ↦ ∑ i, (x i) ^ 2)).map Real.sqrt := by
          rw [Measure.map_map Real.continuous_sqrt.measurable hsum_meas]
          rfl
    _ = (μR.map (fun r ↦ r ^ 2)).map Real.sqrt := by
          rw [map_sum_sq_genSymmDirichletMeasure hα μR]
    _ = μR := Measure.map_sqrt_map_sq μR hR

/-- Reweighting a nonnegative radial law `μR` by a measurable radial density `φ` corresponds to
reweighting `genSymmDirichletMeasure α μR` by `x ↦ φ (√(∑ i, (x i) ^ 2))`. -/
theorem genSymmDirichletMeasure_withDensity_radial [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (μR : Measure ℝ) [SigmaFinite μR] (hR : ∀ᵐ r ∂μR, 0 ≤ r) {φ : ℝ → ℝ≥0∞}
    (hφ : Measurable φ) (hφ_top : ∀ᵐ r ∂μR, φ r ≠ ∞) :
    genSymmDirichletMeasure α (μR.withDensity φ) =
      (genSymmDirichletMeasure α μR).withDensity
        fun x ↦ φ (Real.sqrt (∑ i, (x i) ^ 2)) := by
  have _ : IsProbabilityMeasure (symmDirichletMeasure α) :=
    isProbabilityMeasure_symmDirichletMeasure hα
  have _ : SigmaFinite (μR.withDensity φ) := SigmaFinite.withDensity_of_ne_top hφ_top
  have hnorm_meas : Measurable (fun x : ι → ℝ ↦ φ (Real.sqrt (∑ i, (x i) ^ 2))) :=
    hφ.comp (Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2))
  have hprod : (μR.withDensity φ).prod (symmDirichletMeasure α) =
      (μR.prod (symmDirichletMeasure α)).withDensity fun p ↦ φ p.1 :=
    prod_withDensity_left (μ := μR) (ν := symmDirichletMeasure α) hφ
  have hae : (fun p : ℝ × (ι → ℝ) ↦ φ p.1) =ᵐ[μR.prod (symmDirichletMeasure α)]
      (fun x ↦ φ (Real.sqrt (∑ i, (x i) ^ 2))) ∘ (fun p : ℝ × (ι → ℝ) ↦ p.1 • p.2) := by
    have h1 := (Measure.quasiMeasurePreserving_fst (ν := symmDirichletMeasure α)).ae hR
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := μR)).ae
      (ae_sum_sq_eq_one_symmDirichletMeasure (α := α))
    filter_upwards [h1, h2] with p hr hu
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hu,
      mul_one, Real.sqrt_sq hr]
  rw [genSymmDirichletMeasure_def, hprod, withDensity_congr_ae hae,
    Measure.map_withDensity_comp measurable_smul_pi.aemeasurable hnorm_meas.aemeasurable,
    ← genSymmDirichletMeasure_def]

end GenSymmDirichlet

/-! ### Symmetric root-Gamma law and standardized Kotz Type I $\mathcal{GSD}$ -/

section SymmRootGamma

/-- Real-valued Lebesgue density of the symmetric root-Gamma distribution of shape `a`:
`2 ^ (-a) / Γ(a) * |x| ^ (2 * a - 1) * exp (-x ^ 2 / 2)`. -/
def symmRootGammaPDFReal (a x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-a) / Real.Gamma a * |x| ^ (2 * a - 1) * Real.exp (-x ^ 2 / 2)

/-- Unfolding identity for `symmRootGammaPDFReal`. -/
theorem symmRootGammaPDFReal_def (a x : ℝ) :
    symmRootGammaPDFReal a x =
      (2 : ℝ) ^ (-a) / Real.Gamma a * |x| ^ (2 * a - 1) * Real.exp (-x ^ 2 / 2) :=
  rfl

/-- `symmRootGammaPDFReal a` is an even function of `x`. -/
@[simp]
theorem symmRootGammaPDFReal_neg (a x : ℝ) :
    symmRootGammaPDFReal a (-x) = symmRootGammaPDFReal a x := by
  simp [symmRootGammaPDFReal_def]

/-- `symmRootGammaPDFReal a x` is nonnegative whenever `0 < a`. -/
theorem symmRootGammaPDFReal_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ symmRootGammaPDFReal a x := by
  rw [symmRootGammaPDFReal_def]
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  positivity

/-- `symmRootGammaPDFReal a` is measurable. -/
@[fun_prop]
theorem measurable_symmRootGammaPDFReal (a : ℝ) : Measurable (symmRootGammaPDFReal a) := by
  unfold symmRootGammaPDFReal
  fun_prop

/-- The symmetric root-Gamma measure on `ℝ` with shape `a`, defined as the law of `S * √G` where
`S` is Rademacher and `G ~ Gamma(a, 1/2)` are independent. -/
def symmRootGammaMeasure (a : ℝ) : Measure ℝ :=
  (rademacherMeasure.prod (gammaMeasure a (1 / 2))).map fun p ↦ p.1 * Real.sqrt p.2

/-- Unfolding identity for `symmRootGammaMeasure`. -/
theorem symmRootGammaMeasure_def (a : ℝ) :
    symmRootGammaMeasure a =
      (rademacherMeasure.prod (gammaMeasure a (1 / 2))).map fun p ↦ p.1 * Real.sqrt p.2 :=
  rfl

/-- For `0 < a`, `symmRootGammaMeasure a` is a probability measure. -/
theorem isProbabilityMeasure_symmRootGammaMeasure {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (symmRootGammaMeasure a) := by
  have _ : IsProbabilityMeasure (gammaMeasure a (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure ha (by norm_num)
  rw [symmRootGammaMeasure_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- `symmRootGammaMeasure a` is invariant under negation. -/
theorem symmRootGammaMeasure_map_neg (a : ℝ) :
    (symmRootGammaMeasure a).map (fun x : ℝ ↦ -x) = symmRootGammaMeasure a := by
  rw [symmRootGammaMeasure_def, Measure.map_map measurable_neg (by fun_prop)]
  have hcomp : ((fun x : ℝ ↦ -x) ∘ fun p : ℝ × ℝ ↦ p.1 * Real.sqrt p.2) =
      (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt p.2) ∘ Prod.map (fun s : ℝ ↦ -s) id := by
    funext p
    simp [neg_mul]
  rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_neg.prodMap measurable_id),
    ← Measure.map_prod_map _ _ measurable_neg measurable_id, rademacherMeasure_map_neg,
    Measure.map_id]

/-- Squaring a symmetric root-Gamma variable of shape `a` yields `Gamma(a, 1 / 2)`. -/
@[simp]
theorem symmRootGammaMeasure_map_sq (a : ℝ) :
    (symmRootGammaMeasure a).map (fun x : ℝ ↦ x ^ 2) = gammaMeasure a (1 / 2) := by
  rw [symmRootGammaMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hae : ((fun x : ℝ ↦ x ^ 2) ∘ fun p : ℝ × ℝ ↦ p.1 * Real.sqrt p.2) =ᵐ[
      rademacherMeasure.prod (gammaMeasure a (1 / 2))] Prod.snd := by
    have h1 := (Measure.quasiMeasurePreserving_fst (ν := gammaMeasure a (1 / 2))).ae
      ae_rademacherMeasure
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := rademacherMeasure)).ae
      (ae_pos_gammaMeasure a (1 / 2))
    filter_upwards [h1, h2] with p hs hg
    simp only [Function.comp_apply, mul_pow, Real.sq_sqrt hg.le]
    rcases hs with h | h <;> simp [h]
  rw [Measure.map_congr hae, Measure.map_snd_prod, measure_univ, one_smul]

/-- For `0 < a`, `symmRootGammaMeasure a` has Lebesgue density `symmRootGammaPDFReal a`. -/
theorem symmRootGammaMeasure_eq_withDensity {a : ℝ} (ha : 0 < a) :
    symmRootGammaMeasure a =
      volume.withDensity fun x ↦ ENNReal.ofReal (symmRootGammaPDFReal a x) := by
  set ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (symmRootGammaPDFReal a x)
  have hν_neg : ν.map (fun x : ℝ ↦ -x) = ν := by
    have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.neg ℝ) (volume : Measure ℝ)
      (fun x ↦ ENNReal.ofReal (symmRootGammaPDFReal a x))
    have hvol : (volume : Measure ℝ).map (MeasurableEquiv.neg ℝ) = volume :=
      Measure.map_neg_eq_self (volume : Measure ℝ)
    rw [hvol] at h
    refine h.trans (withDensity_congr_ae (.of_forall fun x ↦ ?_))
    simp [MeasurableEquiv.neg]
  have hν_sq : ν.map (fun x : ℝ ↦ x ^ 2) = gammaMeasure a (1 / 2) := by
    have hfold : ν.map (|·|) =
        (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal
          (2 * (1 / 2 : ℝ) ^ a / Real.Gamma a * t ^ (2 * a - 1) *
            Real.exp (-((1 / 2 : ℝ) * t ^ 2))) := by
      rw [map_abs_withDensity (measurable_symmRootGammaPDFReal a).ennreal_ofReal.aemeasurable,
        withDensity_indicator measurableSet_Ioi]
      refine withDensity_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) < t := ht
      rw [symmRootGammaPDFReal_neg, ← ENNReal.ofReal_add (symmRootGammaPDFReal_nonneg ha t)
        (symmRootGammaPDFReal_nonneg ha t)]
      congr 1
      rw [symmRootGammaPDFReal_def, abs_of_pos ht']
      have hpow : (2 : ℝ) ^ (-a) = (1 / 2 : ℝ) ^ a := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      rw [hpow]
      ring_nf
    calc
      ν.map (fun x : ℝ ↦ x ^ 2) = (ν.map (|·|)).map (fun t : ℝ ↦ t ^ 2) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
        ext x
        simp
      _ = gammaMeasure a (1 / 2) := by
        rw [hfold, map_sq_withDensity_eq_gammaMeasure a (1 / 2)]
  exact Measure.eq_of_map_sq_eq_of_map_neg_eq_self _ _
    (symmRootGammaMeasure_map_neg a) hν_neg
    (by rw [symmRootGammaMeasure_map_sq, hν_sq])

/-- At shape `1 / 2`, the symmetric root-Gamma law is the standard Gaussian `gaussianReal 0 1`. -/
theorem symmRootGammaMeasure_half :
    symmRootGammaMeasure (1 / 2) = gaussianReal 0 1 := by
  have hneg : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    simpa using h
  have hsq : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ x ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
    rw [gaussianReal_map_sq, chiSquaredMeasure_eq_gammaMeasure zero_lt_one]
  exact Measure.eq_of_map_sq_eq_of_map_neg_eq_self _ _
    (symmRootGammaMeasure_map_neg (1 / 2)) hneg
    (by rw [symmRootGammaMeasure_map_sq, hsq])

end SymmRootGamma

/-! ### Standardized Kotz Type I $\mathcal{GSD}$ and uniform sphere specialization -/

section StdKotz

variable {ι : Type*} [Fintype ι]

/-- The standardized Kotz Type I $\mathcal{GSD}$ distribution on `ι → ℝ`, obtained from
`genSymmDirichletMeasure α` by taking the radial law to be the square root of
`Gamma(∑ i, α i, 1 / 2)`. -/
def stdKotzGSDMeasure (α : ι → ℝ) : Measure (ι → ℝ) :=
  genSymmDirichletMeasure α ((gammaMeasure (∑ i, α i) (1 / 2)).map Real.sqrt)

/-- Unfolding identity for `stdKotzGSDMeasure`. -/
theorem stdKotzGSDMeasure_def (α : ι → ℝ) :
    stdKotzGSDMeasure α =
      genSymmDirichletMeasure α ((gammaMeasure (∑ i, α i) (1 / 2)).map Real.sqrt) :=
  rfl

/-- For a nonempty index type and positive shapes `α`, `stdKotzGSDMeasure α` is a probability
measure. -/
theorem isProbabilityMeasure_stdKotzGSDMeasure [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    IsProbabilityMeasure (stdKotzGSDMeasure α) := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have _ : IsProbabilityMeasure (gammaMeasure (∑ i, α i) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure hsum (by norm_num)
  have _ : IsProbabilityMeasure ((gammaMeasure (∑ i, α i) (1 / 2)).map Real.sqrt) :=
    ⟨by rw [Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  exact isProbabilityMeasure_genSymmDirichletMeasure hα _

/-- **Independent-coordinate factorization of the standardized Kotz Type I $\mathcal{GSD}$ law.**
When `ι` is nonempty and every `α i > 0`, `stdKotzGSDMeasure α` equals the product of independent
symmetric root-Gamma laws `symmRootGammaMeasure (α i)`. -/
theorem stdKotzGSDMeasure_eq_pi_symmRootGammaMeasure [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) :
    stdKotzGSDMeasure α = Measure.pi fun i ↦ symmRootGammaMeasure (α i) := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have _ (i : ι) : IsProbabilityMeasure (gammaMeasure (α i) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure (hα i) (by norm_num)
  have _ : IsProbabilityMeasure (gammaMeasure (∑ i, α i) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure hsum (by norm_num)
  have _ : IsProbabilityMeasure (dirichletMeasure α) :=
    isProbabilityMeasure_dirichletMeasure hα
  have _ : IsProbabilityMeasure (symmDirichletMeasure α) :=
    isProbabilityMeasure_symmDirichletMeasure hα
  -- Express the product of symmetric root-Gamma measures via `(s, g) ↦ fun i ↦ s i * √(g i)`.
  set μS : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ rademacherMeasure
  set μG : Measure (ι → ℝ) := Measure.pi fun i ↦ gammaMeasure (α i) (1 / 2)
  have hpi : Measure.pi (fun i ↦ symmRootGammaMeasure (α i)) =
      (μS.prod μG).map (fun p i ↦ p.1 i * Real.sqrt (p.2 i)) := by
    have h1 : Measure.pi (fun i ↦ symmRootGammaMeasure (α i)) =
        (Measure.pi fun i : ι ↦ rademacherMeasure.prod (gammaMeasure (α i) (1 / 2))).map
          (fun p i ↦ (p i).1 * Real.sqrt (p i).2) := by
      rw [Measure.pi_map_pi (f := fun _ (q : ℝ × ℝ) ↦ q.1 * Real.sqrt q.2)
        (fun _ ↦ by fun_prop)]
      rfl
    have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
      (fun _ : ι ↦ rademacherMeasure) (fun i : ι ↦ gammaMeasure (α i) (1 / 2))
    rw [h1, ← hmp.symm.map_eq, Measure.map_map (by fun_prop) hmp.symm.measurable]
    rfl
  -- Factor `μG` into `(dirichletNormalize g, ∑ i, g i) ~ dirichletMeasure α × Gamma(∑ α, 1/2)`.
  have hfact := map_dirichletNormalize_sum_pi_gammaMeasure hα (by norm_num : (0 : ℝ) < 1 / 2)
  set F : (ι → ℝ) × (EuclideanSpace ℝ ι × ℝ) → ι → ℝ :=
    fun q ↦ Real.sqrt q.2.2 • (fun i ↦ q.1 i * Real.sqrt (q.2.1 i))
  have hF_meas : Measurable F := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    have h1 : Measurable (fun q : (ι → ℝ) × (EuclideanSpace ℝ ι × ℝ) ↦ Real.sqrt q.2.2) :=
      Real.continuous_sqrt.measurable.comp (measurable_snd.comp measurable_snd)
    have h2 : Measurable (fun q : (ι → ℝ) × (EuclideanSpace ℝ ι × ℝ) ↦ q.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have h3 : Measurable (fun q : (ι → ℝ) × (EuclideanSpace ℝ ι × ℝ) ↦ q.2.1 i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp
        (measurable_fst.comp measurable_snd)
    exact h1.mul (h2.mul h3.sqrt)
  have hG_meas : Measurable (fun g : ι → ℝ ↦ (dirichletNormalize g, ∑ i, g i)) :=
    measurable_dirichletNormalize.prodMk (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hLHS : stdKotzGSDMeasure α =
      (μS.prod ((dirichletMeasure α).prod (gammaMeasure (∑ i, α i) (1 / 2)))).map F := by
    rw [stdKotzGSDMeasure_def, genSymmDirichletMeasure_def, symmDirichletMeasure_def]
    have hinner : ((gammaMeasure (∑ i, α i) (1 / 2)).map Real.sqrt).prod
        ((μS.prod (dirichletMeasure α)).map fun p i ↦ p.1 i * Real.sqrt (p.2 i)) =
        ((gammaMeasure (∑ i, α i) (1 / 2)).prod (μS.prod (dirichletMeasure α))).map
          (Prod.map Real.sqrt (fun p i ↦ p.1 i * Real.sqrt (p.2 i))) :=
      Measure.map_prod_map (gammaMeasure (∑ i, α i) (1 / 2)) (μS.prod (dirichletMeasure α))
        Real.continuous_sqrt.measurable measurable_signSqrt
    rw [hinner, Measure.map_map measurable_smul_pi
      (Real.continuous_sqrt.measurable.prodMap measurable_signSqrt)]
    let e : (ι → ℝ) × (EuclideanSpace ℝ ι × ℝ) ≃ᵐ ℝ × ((ι → ℝ) × EuclideanSpace ℝ ι) :=
      (MeasurableEquiv.prodAssoc.symm).trans (MeasurableEquiv.prodComm)
    have hemp : MeasurePreserving e
        (μS.prod ((dirichletMeasure α).prod (gammaMeasure (∑ i, α i) (1 / 2))))
        ((gammaMeasure (∑ i, α i) (1 / 2)).prod (μS.prod (dirichletMeasure α))) :=
      (measurePreserving_prodAssoc μS (dirichletMeasure α)
        (gammaMeasure (∑ i, α i) (1 / 2))).symm.trans Measure.measurePreserving_swap
    rw [← hemp.map_eq, Measure.map_map (measurable_smul_pi.comp
      (Real.continuous_sqrt.measurable.prodMap measurable_signSqrt)) hemp.measurable]
    congr 1
  rw [hLHS, ← hfact, ← Measure.map_id (μ := μS),
    Measure.map_prod_map _ _ measurable_id hG_meas,
    Measure.map_map hF_meas (measurable_id.prodMap hG_meas), hpi]
  refine Measure.map_congr ?_
  have hg_ae := (Measure.quasiMeasurePreserving_snd (μ := μS)).ae
    (ae_pos_pi_gammaMeasure α (fun _ ↦ 1 / 2))
  have hsum_ae := (Measure.quasiMeasurePreserving_snd (μ := μS)).ae
    (ae_pos_sum_pi_gammaMeasure α (fun _ ↦ 1 / 2))
  filter_upwards [hg_ae, hsum_ae] with p hg hsum_pos
  rcases p with ⟨s, g⟩
  funext i
  simp only [Function.comp_apply, Prod.map_apply, id_eq, F, Pi.smul_apply, smul_eq_mul,
    dirichletNormalize_apply]
  have hgt : 0 < g i := hg i
  have htot : 0 < ∑ j, g j := hsum_pos
  rw [Real.sqrt_div hgt.le, mul_left_comm, mul_div_cancel₀ _ (Real.sqrt_pos.mpr htot).ne']

/-- Joint Lebesgue density of `stdKotzGSDMeasure α` for a nonempty index type and positive shape
vector `α`. -/
theorem stdKotzGSDMeasure_eq_withDensity [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    stdKotzGSDMeasure α =
      volume.withDensity fun x : ι → ℝ ↦ ENNReal.ofReal
        ((2 : ℝ) ^ (-(∑ i, α i)) / (∏ i, Real.Gamma (α i)) *
          Real.exp (-(∑ i, (x i) ^ 2) / 2) * ∏ i, |x i| ^ (2 * α i - 1)) := by
  rw [stdKotzGSDMeasure_eq_pi_symmRootGammaMeasure hα]
  have hfam : (fun i : ι ↦ symmRootGammaMeasure (α i)) =
      fun i : ι ↦ volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (symmRootGammaPDFReal (α i) y) :=
    funext fun i ↦ symmRootGammaMeasure_eq_withDensity (hα i)
  have _ (i : ι) : IsProbabilityMeasure
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (symmRootGammaPDFReal (α i) y)) := by
    rw [← symmRootGammaMeasure_eq_withDensity (hα i)]
    exact isProbabilityMeasure_symmRootGammaMeasure (hα i)
  rw [hfam, TauCeti.pi_withDensity (fun _ : ι ↦ (volume : Measure ℝ))
    fun i ↦ (measurable_symmRootGammaPDFReal (α i)).ennreal_ofReal]
  change (volume : Measure (ι → ℝ)).withDensity _ = _
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ symmRootGammaPDFReal_nonneg (hα i) (x i)]
  congr 1
  simp_rw [symmRootGammaPDFReal_def, Finset.prod_mul_distrib, Finset.prod_div_distrib]
  have h2 : (∏ i : ι, (2 : ℝ) ^ (-α i)) = (2 : ℝ) ^ (-(∑ i, α i)) := by
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), Finset.sum_neg_distrib]
  have hexp : (∏ i : ι, Real.exp (-(x i) ^ 2 / 2)) = Real.exp (-(∑ i, (x i) ^ 2) / 2) := by
    rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h2, hexp]
  ring

/-- Every squared coordinate of `stdKotzGSDMeasure α` has law `Gamma(α i, 1 / 2)`. -/
@[simp]
theorem map_eval_sq_stdKotzGSDMeasure [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (i : ι) :
    (stdKotzGSDMeasure α).map (fun x ↦ (x i) ^ 2) = gammaMeasure (α i) (1 / 2) := by
  have _ (j : ι) : IsProbabilityMeasure (symmRootGammaMeasure (α j)) :=
    isProbabilityMeasure_symmRootGammaMeasure (hα j)
  have heval : (Measure.pi fun j ↦ symmRootGammaMeasure (α j)).map (fun x : ι → ℝ ↦ x i) =
      symmRootGammaMeasure (α i) :=
    (measurePreserving_eval (fun j ↦ symmRootGammaMeasure (α j)) i).map_eq
  calc
    (stdKotzGSDMeasure α).map (fun x ↦ (x i) ^ 2)
        = ((Measure.pi fun j ↦ symmRootGammaMeasure (α j)).map (fun x : ι → ℝ ↦ x i)).map
            (fun t : ℝ ↦ t ^ 2) := by
          rw [stdKotzGSDMeasure_eq_pi_symmRootGammaMeasure hα,
            Measure.map_map (by fun_prop) (show Measurable (fun x : ι → ℝ ↦ x i) from
              measurable_pi_apply i)]
          rfl
    _ = gammaMeasure (α i) (1 / 2) := by
          rw [heval, symmRootGammaMeasure_map_sq]

/-- At `α ≡ 1 / 2`, `stdKotzGSDMeasure` is the product of independent standard Gaussian laws. -/
theorem stdKotzGSDMeasure_half [Nonempty ι] :
    stdKotzGSDMeasure (fun _ : ι ↦ (1 / 2 : ℝ)) = Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
  rw [stdKotzGSDMeasure_eq_pi_symmRootGammaMeasure (fun _ ↦ by norm_num)]
  congr 1
  funext _
  exact symmRootGammaMeasure_half

/-- **Uniform sphere specialization.** At `α ≡ 1 / 2`, the symmetrized Dirichlet law
`symmDirichletMeasure (fun _ ↦ 1 / 2)` is the coordinate image of the uniform measure on the
Euclidean unit sphere `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)`. -/
theorem symmDirichletMeasure_half_eq_map_uniformSphereMeasure :
    symmDirichletMeasure (fun _ : ι ↦ (1 / 2 : ℝ)) =
      (uniformSphereMeasure (EuclideanSpace ℝ ι)).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          fun i ↦ (u : EuclideanSpace ℝ ι) i) := by
  classical
  by_cases hι : Nonempty ι
  swap
  · have _ : IsEmpty ι := not_nonempty_iff.1 hι
    have hzero : uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := Subsingleton.elim _ _
    rw [hzero, Measure.map_zero, symmDirichletMeasure_eq_zero_of_invalid (fun h ↦ hι h.1)]
  have _ : Nonempty ι := hι
  let i₀ : ι := Classical.arbitrary ι
  let e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨EuclideanSpace.single i₀ 1, by simp⟩
  have hsum : 0 < ∑ _ : ι, (1 / 2 : ℝ) :=
    Finset.sum_pos (fun _ _ ↦ by norm_num) Finset.univ_nonempty
  set μR : Measure ℝ := (gammaMeasure (∑ _ : ι, (1 / 2 : ℝ)) (1 / 2)).map Real.sqrt
  have _ : IsProbabilityMeasure (gammaMeasure (∑ _ : ι, (1 / 2 : ℝ)) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure hsum (by norm_num)
  have _ : IsProbabilityMeasure μR :=
    ⟨by rw [Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (symmDirichletMeasure (fun _ : ι ↦ (1 / 2 : ℝ))) :=
    isProbabilityMeasure_symmDirichletMeasure (fun _ ↦ by norm_num)
  let dir : (ι → ℝ) → (ι → ℝ) := fun x i ↦
    ((TauCeti.sphereDirection e (WithLp.toLp 2 x) : EuclideanSpace ℝ ι) i)
  have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable
  have hdir_meas : Measurable dir :=
    measurable_pi_iff.mpr fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp
        (continuous_subtypeVal.measurable.comp
          ((TauCeti.measurable_sphereDirection e).comp htoLp_meas))
  -- Push `stdKotzGSDMeasure (fun _ ↦ 1 / 2) = Measure.pi (fun _ ↦ gaussianReal 0 1)` by `dir`.
  have hG : (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map dir =
      (uniformSphereMeasure (EuclideanSpace ℝ ι)).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          fun i ↦ (u : EuclideanSpace ℝ ι) i) := by
    have hcoord_meas : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        fun i ↦ (u : EuclideanSpace ℝ ι) i) :=
      measurable_pi_iff.mpr fun i ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable).comp
          continuous_subtypeVal.measurable
    calc
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map dir
          = (((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (WithLp.toLp 2)).map
              (TauCeti.sphereDirection e)).map
              (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
                fun i ↦ (u : EuclideanSpace ℝ ι) i) := by
            rw [Measure.map_map hcoord_meas (TauCeti.measurable_sphereDirection e),
              Measure.map_map (hcoord_meas.comp (TauCeti.measurable_sphereDirection e)) htoLp_meas]
            rfl
      _ = (uniformSphereMeasure (EuclideanSpace ℝ ι)).map
            (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
              fun i ↦ (u : EuclideanSpace ℝ ι) i) := by
            rw [map_pi_eq_stdGaussian, stdGaussian_map_sphereDirection e]
  have hR_pos : ∀ᵐ r ∂μR, 0 < r := by
    rw [ae_map_iff Real.continuous_sqrt.measurable.aemeasurable measurableSet_Ioi]
    filter_upwards [ae_pos_gammaMeasure (∑ _ : ι, (1 / 2 : ℝ)) (1 / 2)] with g hg
    exact Real.sqrt_pos.mpr hg
  have hK : (stdKotzGSDMeasure (fun _ : ι ↦ (1 / 2 : ℝ))).map dir =
      symmDirichletMeasure (fun _ : ι ↦ (1 / 2 : ℝ)) := by
    rw [stdKotzGSDMeasure_def, genSymmDirichletMeasure_def,
      Measure.map_map hdir_meas measurable_smul_pi]
    have hae : (dir ∘ fun p : ℝ × (ι → ℝ) ↦ p.1 • p.2) =ᵐ[
        μR.prod (symmDirichletMeasure (fun _ : ι ↦ (1 / 2 : ℝ)))] Prod.snd := by
      have h1 := (Measure.quasiMeasurePreserving_fst
        (ν := symmDirichletMeasure (fun _ : ι ↦ (1 / 2 : ℝ)))).ae hR_pos
      have h2 := (Measure.quasiMeasurePreserving_snd (μ := μR)).ae
        (ae_sum_sq_eq_one_symmDirichletMeasure (α := fun _ : ι ↦ (1 / 2 : ℝ)))
      filter_upwards [h1, h2] with p hr hu
      have hnorm_u : ‖WithLp.toLp 2 p.2‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsq : ∑ i, ‖p.2 i‖ ^ 2 = 1 := by simpa [Real.norm_eq_abs, sq_abs] using hu
        rw [hsq, Real.sqrt_one]
      have hne : WithLp.toLp 2 (p.1 • p.2) ≠ (0 : EuclideanSpace ℝ ι) := by
        intro hzero
        have hnorm0 : ‖WithLp.toLp 2 (p.1 • p.2)‖ = 0 := by simp [hzero]
        have hsmul : WithLp.toLp 2 (p.1 • p.2) = p.1 • WithLp.toLp 2 p.2 := rfl
        rw [hsmul, norm_smul, Real.norm_of_nonneg hr.le, hnorm_u, mul_one] at hnorm0
        exact hr.ne' hnorm0
      funext i
      simp only [Function.comp_apply, dir, TauCeti.coe_sphereDirection_of_ne_zero e hne,
        NormedSpace.normalize]
      have hsmul : WithLp.toLp 2 (p.1 • p.2) = p.1 • WithLp.toLp 2 p.2 := rfl
      rw [hsmul, norm_smul, Real.norm_of_nonneg hr.le, hnorm_u, mul_one,
        inv_smul_smul₀ hr.ne']
    rw [Measure.map_congr hae, Measure.map_snd_prod, measure_univ, one_smul]
  rw [← hK, stdKotzGSDMeasure_half, hG]

end StdKotz

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: `symmDirichletMeasure` on `Fin 2` with unit parameters is a probability
measure. -/
theorem isProbabilityMeasure_symmDirichletMeasure_finTwo :
    IsProbabilityMeasure (symmDirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))) :=
  isProbabilityMeasure_symmDirichletMeasure fun _ ↦ zero_lt_one

/-- Negative witness: `symmDirichletMeasure` on `Fin 2` with zero parameters is not a probability
measure. -/
theorem not_isProbabilityMeasure_symmDirichletMeasure_zero :
    ¬ IsProbabilityMeasure (symmDirichletMeasure (fun _ : Fin 2 ↦ (0 : ℝ))) := by
  rw [isProbabilityMeasure_symmDirichletMeasure_iff]
  intro h
  exact lt_irrefl (0 : ℝ) (h.2 0)

end ProbabilityTheory
