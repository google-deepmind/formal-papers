module

public import PaperLib.Probability.Distributions.SymmetrizedDirichlet.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Sqrt

/-!
# Densities of Symmetrized Dirichlet, Generalized Symmetrized Dirichlet, and Kotz Type I Laws

This module develops the Lebesgue density theory of the symmetrized Dirichlet law
$\mathcal{SD}(\alpha)$ and the generalized symmetrized Dirichlet law $\mathcal{GSD}(\alpha, \mu_R)$
on `ι → ℝ`:

1. **Chart density of $\mathcal{SD}(\alpha)$**: dropping any coordinate `i₀ : ι`, the remaining
   coordinates have Lebesgue density
   `(Γ(∑ i, α i) / ∏ i, Γ(α i)) * (1 - ∑ j, u j ^ 2) ^ (α i₀ - 1) * ∏ j, |u j| ^ (2 * α j - 1)`
   on the open unit ball `{u | ∑ j, u j ^ 2 < 1}`.
2. **Density generator correspondence**: for any nonnegative measurable generator `g` on `(0, ∞)`,
   $\mathcal{GSD}(\alpha, \mu_R)$ has density `g (∑ i, x i ^ 2) * ∏ i, |x i| ^ (2 * α i - 1)` if
   and only if the radial law `μR` has density
   `2 * ((∏ i, Γ(α i)) / Γ(∑ i, α i)) * g (r ^ 2) * r ^ (2 * ∑ i, α i - 1)` on `(0, ∞)`.
   The proof avoids a spherical-polar Jacobian calculation by reweighting the standardized Kotz
   Type I law via `ProbabilityTheory.genSymmDirichletMeasure_withDensity_radial`.
3. **Kotz Type I $\mathcal{GSD}$ density**: explicit normalization and density theorem for the
   three-parameter Kotz Type I generator `c * t ^ N * exp (-r * t ^ s)` (`r > 0`, `s > 0`,
   `N > -∑ i, α i`), with normalizing factor
   `s * r ^ ((N + ∑ i, α i) / s) / Γ((N + ∑ i, α i) / s)`.
4. **Linear transformations and Gaussian specialization**: general change-of-variables formula for
   pushing a density forward under `x ↦ Aᵀ *ᵥ x` for invertible `A : Matrix ι ι ℝ`, specialized to
   `stdKotzGSDMeasure α` and identified at `α ≡ 1 / 2` with the centered multivariate Gaussian
   density of covariance `Σ = Aᵀ * A`.

## Main declarations

- `ProbabilityTheory.symmDirichletChartPDFReal`,
  `ProbabilityTheory.symmDirichletChartPDFReal_def`,
  `ProbabilityTheory.map_dropCoord_symmDirichletMeasure`:
  coordinate-drop chart density of $\mathcal{SD}(\alpha)$.
- `ProbabilityTheory.radialDensityOfGenerator`, `ProbabilityTheory.gsdDensityOfGenerator`,
  `ProbabilityTheory.lintegral_radialDensityOfGenerator`,
  `ProbabilityTheory.isProbabilityMeasure_radialDensityOfGenerator`,
  `ProbabilityTheory.genSymmDirichletMeasure_withDensity_radialDensityOfGenerator`,
  `ProbabilityTheory.genSymmDirichletMeasure_eq_withDensity_gsdDensityOfGenerator_iff`,
  `ProbabilityTheory.isProbabilityMeasure_gsdDensityOfGenerator`:
  radial-to-multivariate density generator correspondence for $\mathcal{GSD}(\alpha, \mu_R)$.
- `ProbabilityTheory.kotzTypeIGenerator`, `ProbabilityTheory.kotzTypeIPDFReal`,
  `ProbabilityTheory.lintegral_kotzTypeIGenerator_eq_one`,
  `ProbabilityTheory.integral_kotzTypeIGenerator_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_kotzTypeI_radial`,
  `ProbabilityTheory.kotzTypeI_genSymmDirichletMeasure_eq_withDensity`,
  `ProbabilityTheory.isProbabilityMeasure_kotzTypeIPDF`:
  Kotz Type I $\mathcal{GSD}$ density and normalization.
- `ProbabilityTheory.det_transpose_mul_self_pos`,
  `ProbabilityTheory.sqrt_det_transpose_mul_self`,
  `ProbabilityTheory.sum_sq_inv_transpose_mulVec`,
  `ProbabilityTheory.map_mulVec_transpose_withDensity`,
  `ProbabilityTheory.linearStdKotzPDFReal`,
  `ProbabilityTheory.map_mulVec_transpose_stdKotzGSDMeasure`,
  `ProbabilityTheory.linearStdKotzPDFReal_half`,
  `ProbabilityTheory.linearStdKotzPDFReal_half_eq_multivariateGaussianPDFReal`:
  linearly transformed densities and multivariate Gaussian specialization.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Matrix TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Chart density of the symmetrized Dirichlet distribution -/

section ChartDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued chart density of `symmDirichletMeasure α` after dropping coordinate `i₀ : ι`.
It equals `(Γ(∑ i, α i) / ∏ i, Γ(α i)) * (1 - ∑ j, u j ^ 2) ^ (α i₀ - 1) *`
`∏ j, |u j| ^ (2 * α j - 1)` on `{u | ∑ j, u j ^ 2 < 1}` and `0` elsewhere. -/
def symmDirichletChartPDFReal (α : ι → ℝ) (i₀ : ι) (u : {i // i ≠ i₀} → ℝ) : ℝ :=
  if ∑ j, (u j) ^ 2 < 1 then
    (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) *
      (1 - ∑ j, (u j) ^ 2) ^ (α i₀ - 1) * ∏ j, |u j| ^ (2 * α j.val - 1)
  else 0

/-- Unfolding identity for `symmDirichletChartPDFReal`. -/
theorem symmDirichletChartPDFReal_def (α : ι → ℝ) (i₀ : ι) (u : {i // i ≠ i₀} → ℝ) :
    symmDirichletChartPDFReal α i₀ u =
      if ∑ j, (u j) ^ 2 < 1 then
        (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) *
          (1 - ∑ j, (u j) ^ 2) ^ (α i₀ - 1) * ∏ j, |u j| ^ (2 * α j.val - 1)
      else 0 :=
  rfl

/-- Evaluation of `symmDirichletChartPDFReal` on the open unit ball. -/
@[simp]
theorem symmDirichletChartPDFReal_of_lt (α : ι → ℝ) (i₀ : ι) {u : {i // i ≠ i₀} → ℝ}
    (hu : ∑ j, (u j) ^ 2 < 1) :
    symmDirichletChartPDFReal α i₀ u =
      (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) *
        (1 - ∑ j, (u j) ^ 2) ^ (α i₀ - 1) * ∏ j, |u j| ^ (2 * α j.val - 1) :=
  ite_eq_left hu

/-- `symmDirichletChartPDFReal` vanishes outside the open unit ball. -/
@[simp]
theorem symmDirichletChartPDFReal_of_le (α : ι → ℝ) (i₀ : ι) {u : {i // i ≠ i₀} → ℝ}
    (hu : 1 ≤ ∑ j, (u j) ^ 2) :
    symmDirichletChartPDFReal α i₀ u = 0 :=
  ite_eq_right (not_lt.mpr hu)

/-- `symmDirichletChartPDFReal` is nonnegative whenever all shape parameters are positive. -/
theorem symmDirichletChartPDFReal_nonneg {α : ι → ℝ} (hα : ∀ i, 0 < α i) (i₀ : ι)
    (u : {i // i ≠ i₀} → ℝ) :
    0 ≤ symmDirichletChartPDFReal α i₀ u := by
  rw [symmDirichletChartPDFReal_def]
  split_ifs with hu
  · have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨i₀, Finset.mem_univ i₀⟩
    have hΓ : 0 < Real.Gamma (∑ i, α i) := Real.Gamma_pos_of_pos hsum
    have hΓprod : 0 < ∏ i, Real.Gamma (α i) :=
      Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
    have h1 : 0 ≤ (1 - ∑ j, (u j) ^ 2) ^ (α i₀ - 1) :=
      Real.rpow_nonneg (sub_nonneg.mpr hu.le) _
    have h2 : 0 ≤ ∏ j : {i // i ≠ i₀}, |u j| ^ (2 * α j.val - 1) :=
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    positivity
  · exact le_rfl

/-- `symmDirichletChartPDFReal α i₀` is measurable. -/
@[fun_prop]
theorem measurable_symmDirichletChartPDFReal (α : ι → ℝ) (i₀ : ι) :
    Measurable (symmDirichletChartPDFReal α i₀) := by
  unfold symmDirichletChartPDFReal
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2)
      measurable_const
  · fun_prop

private theorem ae_pi_ne_zero_volume {κ : Type*} [Fintype κ] :
    ∀ᵐ u : κ → ℝ ∂(volume : Measure (κ → ℝ)), ∀ j, u j ≠ 0 := by
  classical
  rw [ae_all_iff]
  intro j
  have h0 : (volume : Measure (κ → ℝ)) {u : κ → ℝ | u j = 0} = 0 := by
    have hset : {u : κ → ℝ | u j = 0} = Set.univ.pi (Function.update (fun _ ↦ Set.univ) j {0}) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hu k
        by_cases hkj : k = j
        · subst hkj; simp [hu]
        · simp [Function.update_of_ne hkj]
      · intro hu
        simpa using hu j
    rw [hset]
    change (Measure.pi fun _ : κ ↦ (volume : Measure ℝ)) _ = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  exact ae_iff.mpr (by simpa using h0)

private theorem map_signSqrt_prod_gammaOne_eq_withDensity {κ : Type*} [Fintype κ] :
    ((Measure.pi fun _ : κ ↦ rademacherMeasure).prod
        (Measure.pi fun _ : κ ↦ gammaMeasure (1 : ℝ) (1 / 2))).map
        (fun p j ↦ p.1 j * Real.sqrt (p.2 j)) =
      volume.withDensity fun u : κ → ℝ ↦ ∏ j, ENNReal.ofReal (symmRootGammaPDFReal 1 (u j)) := by
  have _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure one_pos (by norm_num)
  have _ : IsProbabilityMeasure (symmRootGammaMeasure 1) :=
    isProbabilityMeasure_symmRootGammaMeasure one_pos
  have h1 : Measure.pi (fun _ : κ ↦ symmRootGammaMeasure 1) =
      ((Measure.pi fun _ : κ ↦ rademacherMeasure).prod
        (Measure.pi fun _ : κ ↦ gammaMeasure (1 : ℝ) (1 / 2))).map
        (fun p j ↦ p.1 j * Real.sqrt (p.2 j)) := by
    have ha : Measure.pi (fun _ : κ ↦ symmRootGammaMeasure 1) =
        (Measure.pi fun _ : κ ↦ rademacherMeasure.prod (gammaMeasure (1 : ℝ) (1 / 2))).map
          (fun p j ↦ (p j).1 * Real.sqrt (p j).2) := by
      rw [Measure.pi_map_pi (f := fun _ (q : ℝ × ℝ) ↦ q.1 * Real.sqrt q.2)
        (fun _ ↦ by fun_prop)]
      rfl
    have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ κ
      (fun _ : κ ↦ rademacherMeasure) (fun _ : κ ↦ gammaMeasure (1 : ℝ) (1 / 2))
    rw [ha, ← hmp.symm.map_eq, Measure.map_map (by fun_prop) hmp.symm.measurable]
    rfl
  rw [← h1]
  have hfam : (fun _ : κ ↦ symmRootGammaMeasure 1) =
      fun _ : κ ↦ volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (symmRootGammaPDFReal 1 y) :=
    funext fun _ ↦ symmRootGammaMeasure_eq_withDensity one_pos
  have _ : IsProbabilityMeasure
      (volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (symmRootGammaPDFReal 1 y)) := by
    rw [← symmRootGammaMeasure_eq_withDensity one_pos]
    exact isProbabilityMeasure_symmRootGammaMeasure one_pos
  rw [hfam, TauCeti.pi_withDensity (fun _ : κ ↦ (volume : Measure ℝ))
    (fun _ ↦ (measurable_symmRootGammaPDFReal 1).ennreal_ofReal)]
  rfl

private theorem withDensity_dirichletChartPDF_eq_withDensity_gammaOne {α : ι → ℝ} (i₀ : ι) :
    (volume : Measure ({i // i ≠ i₀} → ℝ)).withDensity (dirichletChartPDF α i₀) =
      (Measure.pi fun _ : {i // i ≠ i₀} ↦ gammaMeasure (1 : ℝ) (1 / 2)).withDensity
        fun t ↦ ENNReal.ofReal
          (dirichletChartPDFReal α i₀ t * (2 : ℝ) ^ (Fintype.card {i // i ≠ i₀}) *
            Real.exp ((∑ j, t j) / 2)) := by
  let κ := {i // i ≠ i₀}
  have _ : IsProbabilityMeasure (volume.withDensity (gammaPDF (1 : ℝ) (1 / 2))) :=
    isProbabilityMeasure_gammaMeasure one_pos (by norm_num)
  have hμG1 : (Measure.pi fun _ : κ ↦ gammaMeasure (1 : ℝ) (1 / 2)) =
      (volume : Measure (κ → ℝ)).withDensity fun t ↦ ∏ j, gammaPDF 1 (1 / 2) (t j) := by
    change Measure.pi (fun _ : κ ↦ volume.withDensity (gammaPDF 1 (1 / 2))) = _
    rw [TauCeti.pi_withDensity (fun _ : κ ↦ (volume : Measure ℝ))
      (fun _ ↦ measurable_gammaPDF 1 (1 / 2))]
    rfl
  have hw_meas : Measurable (fun t : κ → ℝ ↦ ENNReal.ofReal
      (dirichletChartPDFReal α i₀ t * (2 : ℝ) ^ (Fintype.card κ) *
        Real.exp ((∑ j, t j) / 2))) :=
    ((measurable_dirichletChartPDFReal α i₀).mul measurable_const |>.mul
      (Real.continuous_exp.measurable.comp
        ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).div_const 2))).ennreal_ofReal
  have hg_meas : Measurable (fun t : κ → ℝ ↦ ∏ j, gammaPDF 1 (1 / 2) (t j)) :=
    Finset.measurable_prod _ fun j _ ↦ (measurable_gammaPDF 1 (1 / 2)).comp (measurable_pi_apply j)
  rw [hμG1, ← withDensity_mul (volume : Measure (κ → ℝ)) hg_meas hw_meas]
  refine withDensity_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [Pi.mul_apply]
  by_cases ht : t ∈ dirichletChartRegion i₀
  · have ht' := (mem_dirichletChartRegion_iff (i₀ := i₀)).mp ht
    have hprod_gamma : (∏ j : κ, gammaPDF 1 (1 / 2) (t j)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (Fintype.card κ) * Real.exp (-(∑ j, t j) / 2)) := by
      have hfac (j : κ) : gammaPDF 1 (1 / 2) (t j) =
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-((1 / 2 : ℝ) * t j))) := by
        rw [gammaPDF_eq, ite_eq_left (ht'.1 j).le]; simp
      simp_rw [hfac]
      rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by positivity]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hprod_gamma, dirichletChartPDF_eq_ofReal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h2 : (1 / 2 : ℝ) ^ Fintype.card κ * (2 : ℝ) ^ Fintype.card κ = 1 := by
      rw [← mul_pow]; norm_num
    have hexp : Real.exp (-(∑ j, t j) / 2) * Real.exp ((∑ j, t j) / 2) = 1 := by
      rw [← Real.exp_add, show -(∑ j, t j) / 2 + (∑ j, t j) / 2 = 0 by ring, Real.exp_zero]
    calc
      dirichletChartPDFReal α i₀ t
          = ((1 / 2 : ℝ) ^ Fintype.card κ * (2 : ℝ) ^ Fintype.card κ) *
              (Real.exp (-(∑ j, t j) / 2) * Real.exp ((∑ j, t j) / 2)) *
              dirichletChartPDFReal α i₀ t := by rw [h2, hexp]; ring
      _ = _ := by ring
  · simp [dirichletChartPDF_of_notMem α ht, dirichletChartPDFReal_of_notMem α ht]

/-- **Chart density of the symmetrized Dirichlet distribution.** Dropping any coordinate `i₀ : ι`
from `symmDirichletMeasure α` gives Lebesgue measure on `{i // i ≠ i₀} → ℝ` weighted by
`symmDirichletChartPDFReal α i₀`. -/
theorem map_dropCoord_symmDirichletMeasure {α : ι → ℝ} (hα : ∀ i, 0 < α i) (i₀ : ι) :
    (symmDirichletMeasure α).map (fun u (j : {i // i ≠ i₀}) ↦ u j.val) =
      volume.withDensity fun u ↦ ENNReal.ofReal (symmDirichletChartPDFReal α i₀ u) := by
  let κ := {i // i ≠ i₀}
  have _ : Nonempty ι := ⟨i₀⟩
  have _ : IsProbabilityMeasure (dirichletMeasure α) := isProbabilityMeasure_dirichletMeasure hα
  have _ : IsProbabilityMeasure (gammaMeasure (1 : ℝ) (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure one_pos (by norm_num)
  have hproj_meas : Measurable (fun u : ι → ℝ ↦ fun j : κ ↦ u j.val) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hprojE : Measurable (fun d : EuclideanSpace ℝ ι ↦ fun j : κ ↦ d j.val) :=
    measurable_pi_iff.mpr fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j.val).continuous.measurable
  have hsign_ι : Measurable (fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦
      fun i ↦ p.1 i * Real.sqrt (p.2 i)) := by fun_prop
  have hsign_κ : Measurable (fun p : (κ → ℝ) × (κ → ℝ) ↦ fun j ↦ p.1 j * Real.sqrt (p.2 j)) := by
    fun_prop
  set μS : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ rademacherMeasure
  set μG1 : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ gammaMeasure (1 : ℝ) (1 / 2)
  set w : (κ → ℝ) → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
    (dirichletChartPDFReal α i₀ t * (2 : ℝ) ^ (Fintype.card κ) * Real.exp ((∑ j, t j) / 2))
  have hw_meas : Measurable w := by unfold w; fun_prop
  have hdrop_sign : (Measure.pi fun _ : ι ↦ rademacherMeasure).map
      (fun s (j : κ) ↦ s j.val) = μS :=
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι ↦ rademacherMeasure)
      (Function.Embedding.subtype _)).map_eq
  have hdrop_dir : (dirichletMeasure α).map (fun d (j : κ) ↦ d j.val) = μG1.withDensity w := by
    rw [dirichletMeasure_eq_map_withDensity_dirichletChartPDF hα i₀,
      Measure.map_map hprojE measurable_dirichletChart,
      show ((fun d : EuclideanSpace ℝ ι ↦ fun j : κ ↦ d j.val) ∘ dirichletChart i₀) = id from
        funext fun _ ↦ funext fun _ ↦ by simp,
      Measure.map_id, withDensity_dirichletChartPDF_eq_withDensity_gammaOne i₀]
  have hsq_meas : Measurable (fun u : κ → ℝ ↦ w (fun j ↦ (u j) ^ 2)) := by fun_prop
  have hw_ae : (fun p : (κ → ℝ) × (κ → ℝ) ↦ w p.2) =ᵐ[μS.prod μG1]
      (fun u : κ → ℝ ↦ w (fun j ↦ (u j) ^ 2)) ∘ (fun p j ↦ p.1 j * Real.sqrt (p.2 j)) := by
    have h1 : ∀ᵐ s : κ → ℝ ∂μS, ∀ j, s j = 1 ∨ s j = -1 := ae_all_iff.mpr fun j ↦
      (measurePreserving_eval (fun _ : κ ↦ rademacherMeasure) j).quasiMeasurePreserving.ae
        ae_rademacherMeasure
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := μG1)).ae h1,
      (Measure.quasiMeasurePreserving_snd (μ := μS)).ae
        (ae_pos_pi_gammaMeasure (fun _ : κ ↦ (1 : ℝ)) (fun _ ↦ 1 / 2))] with p hs hg
    simp only [Function.comp_apply]; congr 1; funext j
    rw [mul_pow, Real.sq_sqrt (hg j).le]; rcases hs j with h | h <;> simp [h]
  have hprod_meas : Measurable (fun u : κ → ℝ ↦
      ∏ j, ENNReal.ofReal (symmRootGammaPDFReal 1 (u j))) := by fun_prop
  rw [symmDirichletMeasure_def, Measure.map_map hproj_meas hsign_ι,
    show ((fun u : ι → ℝ ↦ fun j : κ ↦ u j.val) ∘
      fun p : (ι → ℝ) × EuclideanSpace ℝ ι ↦ fun i ↦ p.1 i * Real.sqrt (p.2 i)) =
      (fun p : (κ → ℝ) × (κ → ℝ) ↦ fun j ↦ p.1 j * Real.sqrt (p.2 j)) ∘
        Prod.map (fun s (j : κ) ↦ s j.val) (fun d (j : κ) ↦ d j.val) from rfl,
    ← Measure.map_map hsign_κ (hproj_meas.prodMap hprojE),
    ← Measure.map_prod_map _ _ hproj_meas hprojE, hdrop_sign, hdrop_dir,
    prod_withDensity_right (μ := μS) (ν := μG1) hw_meas, withDensity_congr_ae hw_ae,
    Measure.map_withDensity_comp hsign_κ.aemeasurable hsq_meas.aemeasurable,
    map_signSqrt_prod_gammaOne_eq_withDensity,
    ← withDensity_mul (volume : Measure (κ → ℝ)) hprod_meas hsq_meas]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_pi_ne_zero_volume (κ := κ)] with u hu
  dsimp only [Pi.mul_apply, w]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ symmRootGammaPDFReal_nonneg one_pos (u j),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ symmRootGammaPDFReal_nonneg one_pos (u j))]
  congr 1
  have hprod_srg : (∏ j : κ, symmRootGammaPDFReal 1 (u j)) =
      (1 / 2 : ℝ) ^ (Fintype.card κ) * Real.exp (-(∑ j, (u j) ^ 2) / 2) * ∏ j, |u j| := by
    have hfac (j : κ) : symmRootGammaPDFReal 1 (u j) =
        (1 / 2 : ℝ) * Real.exp (-(u j) ^ 2 / 2) * |u j| := by
      rw [symmRootGammaPDFReal_def, Real.Gamma_one, div_one]; norm_num [Real.rpow_neg_one]; ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      ← Finset.sum_div, Finset.sum_neg_distrib]
  have h2 : (1 / 2 : ℝ) ^ Fintype.card κ * (2 : ℝ) ^ Fintype.card κ = 1 := by
    rw [← mul_pow]; norm_num
  have hexp : Real.exp (-(∑ j, (u j) ^ 2) / 2) * Real.exp ((∑ j, (u j) ^ 2) / 2) = 1 := by
    rw [← Real.exp_add, show -(∑ j, (u j) ^ 2) / 2 + (∑ j, (u j) ^ 2) / 2 = 0 by ring,
      Real.exp_zero]
  rw [hprod_srg, show (1 / 2 : ℝ) ^ Fintype.card κ * Real.exp (-(∑ j, (u j) ^ 2) / 2) *
      (∏ j, |u j|) * (dirichletChartPDFReal α i₀ (fun j ↦ (u j) ^ 2) *
        (2 : ℝ) ^ Fintype.card κ * Real.exp ((∑ j, (u j) ^ 2) / 2)) =
      dirichletChartPDFReal α i₀ (fun j ↦ (u j) ^ 2) * ∏ j, |u j| by
        calc
          _ = ((1 / 2 : ℝ) ^ Fintype.card κ * (2 : ℝ) ^ Fintype.card κ) *
                (Real.exp (-(∑ j, (u j) ^ 2) / 2) * Real.exp ((∑ j, (u j) ^ 2) / 2)) *
                (dirichletChartPDFReal α i₀ (fun j ↦ (u j) ^ 2) * ∏ j, |u j|) := by ring
          _ = _ := by rw [h2, hexp]; ring]
  by_cases hball : ∑ j : κ, (u j) ^ 2 < 1
  · have hmem : (fun j : κ ↦ (u j) ^ 2) ∈ dirichletChartRegion i₀ :=
      (mem_dirichletChartRegion_iff (i₀ := i₀)).mpr ⟨fun j ↦ sq_pos_of_ne_zero (hu j), hball⟩
    rw [dirichletChartPDFReal_of_mem α hmem, symmDirichletChartPDFReal_of_lt α i₀ hball]
    have hpow : (∏ j : κ, ((u j) ^ 2) ^ (α j.val - 1)) * (∏ j : κ, |u j|) =
        ∏ j : κ, |u j| ^ (2 * α j.val - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have habs_pos : 0 < |u j| := abs_pos.mpr (hu j)
      rw [← sq_abs (u j), ← Real.rpow_natCast |u j| 2, ← Real.rpow_mul habs_pos.le,
        show (2 : ℝ) * α j.val - 1 = (2 : ℕ) * (α j.val - 1) + 1 by push_cast; ring,
        Real.rpow_add_one habs_pos.ne']
    calc
      (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) * (∏ j : κ, ((u j) ^ 2) ^ (α j.val - 1)) *
          (1 - ∑ j : κ, (u j) ^ 2) ^ (α i₀ - 1) * ∏ j : κ, |u j|
          = (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) *
              (1 - ∑ j : κ, (u j) ^ 2) ^ (α i₀ - 1) *
              ((∏ j : κ, ((u j) ^ 2) ^ (α j.val - 1)) * ∏ j : κ, |u j|) := by ring
      _ = _ := by rw [hpow]
  · rw [dirichletChartPDFReal_of_notMem α (fun h ↦
        hball ((mem_dirichletChartRegion_iff (i₀ := i₀)).mp h).2),
      zero_mul, symmDirichletChartPDFReal_of_le α i₀ (not_lt.mp hball)]

end ChartDensity

/-! ### Density generator correspondence for $\mathcal{GSD}(\alpha, \mu_R)$ -/

section DensityGenerator

variable {ι : Type*} [Fintype ι]

/-- Radial density on `ℝ` associated with a generator `g : ℝ → ℝ` and shape vector `α`:
`2 * ((∏ i, Γ(α i)) / Γ(∑ i, α i)) * g (r ^ 2) * r ^ (2 * ∑ i, α i - 1)` for `r > 0`, and `0`
for `r ≤ 0`. -/
def radialDensityOfGenerator (α : ι → ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then
    2 * ((∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i)) *
      g (r ^ 2) * r ^ (2 * (∑ i, α i) - 1)
  else 0

/-- Unfolding identity for `radialDensityOfGenerator`. -/
theorem radialDensityOfGenerator_def (α : ι → ℝ) (g : ℝ → ℝ) (r : ℝ) :
    radialDensityOfGenerator α g r =
      if 0 < r then
        2 * ((∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i)) *
          g (r ^ 2) * r ^ (2 * (∑ i, α i) - 1)
      else 0 :=
  rfl

/-- Evaluation of `radialDensityOfGenerator` on `(0, ∞)`. -/
@[simp]
theorem radialDensityOfGenerator_of_pos (α : ι → ℝ) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialDensityOfGenerator α g r =
      2 * ((∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i)) *
        g (r ^ 2) * r ^ (2 * (∑ i, α i) - 1) :=
  ite_eq_left hr

/-- `radialDensityOfGenerator` vanishes on `(-∞, 0]`. -/
@[simp]
theorem radialDensityOfGenerator_of_nonpos (α : ι → ℝ) (g : ℝ → ℝ) {r : ℝ} (hr : r ≤ 0) :
    radialDensityOfGenerator α g r = 0 :=
  ite_eq_right (not_lt.mpr hr)

/-- `radialDensityOfGenerator` is nonnegative when `α > 0` and `g ≥ 0` on `(0, ∞)`. -/
theorem radialDensityOfGenerator_nonneg [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {g : ℝ → ℝ} (hg : ∀ t > 0, 0 ≤ g t) (r : ℝ) :
    0 ≤ radialDensityOfGenerator α g r := by
  rw [radialDensityOfGenerator_def]
  split_ifs with hr
  · have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
    have hΓ : 0 < Real.Gamma (∑ i, α i) := Real.Gamma_pos_of_pos hsum
    have hΓprod : 0 < ∏ i, Real.Gamma (α i) :=
      Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
    have hgr : 0 ≤ g (r ^ 2) := hg (r ^ 2) (sq_pos_of_pos hr)
    positivity
  · exact le_rfl

/-- `radialDensityOfGenerator α g` is measurable whenever `g` is measurable. -/
@[fun_prop]
theorem measurable_radialDensityOfGenerator (α : ι → ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (radialDensityOfGenerator α g) := by
  unfold radialDensityOfGenerator
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul (hg.comp (measurable_id.pow_const 2))).mul
    (measurable_id.pow_const _))

/-- Multivariate $\mathcal{GSD}$ density on `ι → ℝ` associated with a generator `g : ℝ → ℝ` and
shape vector `α`: `g (∑ i, x i ^ 2) * ∏ i, |x i| ^ (2 * α i - 1)`. -/
def gsdDensityOfGenerator (α : ι → ℝ) (g : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  g (∑ i, (x i) ^ 2) * ∏ i, |x i| ^ (2 * α i - 1)

/-- Unfolding identity for `gsdDensityOfGenerator`. -/
theorem gsdDensityOfGenerator_def (α : ι → ℝ) (g : ℝ → ℝ) (x : ι → ℝ) :
    gsdDensityOfGenerator α g x = g (∑ i, (x i) ^ 2) * ∏ i, |x i| ^ (2 * α i - 1) :=
  rfl

/-- `gsdDensityOfGenerator α g` is measurable whenever `g` is measurable. -/
@[fun_prop]
theorem measurable_gsdDensityOfGenerator (α : ι → ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (gsdDensityOfGenerator α g) := by
  unfold gsdDensityOfGenerator
  fun_prop

/-- The Lebesgue integral of `radialDensityOfGenerator α g` equals
`((∏ i, Γ(α i)) / Γ(∑ i, α i)) * ∫⁻ t in Ioi 0, ENNReal.ofReal (g t * t ^ (∑ i, α i - 1))`. -/
theorem lintegral_radialDensityOfGenerator [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (g : ℝ → ℝ) :
    ∫⁻ r, ENNReal.ofReal (radialDensityOfGenerator α g r) =
      ENNReal.ofReal ((∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t * t ^ ((∑ i, α i) - 1)) := by
  set αbar : ℝ := ∑ i, α i
  set C : ℝ := (∏ i, Real.Gamma (α i)) / Real.Gamma αbar
  have hsum : 0 < αbar := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hC_pos : 0 < C := div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i))
    (Real.Gamma_pos_of_pos hsum)
  have hIoi : ∫⁻ r, ENNReal.ofReal (radialDensityOfGenerator α g r) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) *
        ENNReal.ofReal (C * (g (r ^ 2) * (r ^ 2) ^ (αbar - 1))) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem hr, radialDensityOfGenerator_of_pos α g hr,
        ← ENNReal.ofReal_mul (mul_pos two_pos hr).le]
      congr 1
      have hpow : (r ^ 2) ^ (αbar - 1) * r = r ^ (2 * αbar - 1) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
          show 2 * αbar - 1 = (2 : ℕ) * (αbar - 1) + 1 by push_cast; ring,
          Real.rpow_add_one hr.ne']
      calc
        2 * C * g (r ^ 2) * r ^ (2 * αbar - 1)
            = 2 * C * g (r ^ 2) * ((r ^ 2) ^ (αbar - 1) * r) := by rw [hpow]
        _ = 2 * r * (C * (g (r ^ 2) * (r ^ 2) ^ (αbar - 1))) := by ring
    · rw [Set.indicator_of_notMem hr, radialDensityOfGenerator_of_nonpos α g (not_lt.mp hr),
        ENNReal.ofReal_zero]
  have hmap := congrArg (fun m : Measure ℝ ↦ m Set.univ)
    (TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi
      (fun t ↦ ENNReal.ofReal (C * (g t * t ^ (αbar - 1)))))
  simp only [Measure.map_apply (by fun_prop : Measurable fun t : ℝ ↦ t ^ 2) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmap
  rw [hIoi, hmap, ← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ENNReal.ofReal_mul hC_pos.le

/-- If `g` is nonnegative on `(0, ∞)` and satisfies the normalization identity
`((∏ i, Γ(α i)) / Γ(∑ i, α i)) * ∫ t in Ioi 0, g t * t ^ (∑ i, α i - 1) = 1`, then
`radialDensityOfGenerator α g` defines a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_radialDensityOfGenerator [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {g : ℝ → ℝ} (hg_nonneg : ∀ t > 0, 0 ≤ g t)
    (hnorm : (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) *
      ∫ t in Ioi (0 : ℝ), g t * t ^ ((∑ i, α i) - 1) = 1) :
    IsProbabilityMeasure
      (volume.withDensity fun r ↦ ENNReal.ofReal (radialDensityOfGenerator α g r)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ g t * t ^ ((∑ i, α i) - 1)) (Ioi 0) volume :=
    by_contra fun hnot ↦ by rw [integral_undef hnot, mul_zero] at hnorm; exact zero_ne_one hnorm
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ g t * t ^ ((∑ i, α i) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (hg_nonneg t ht) (Real.rpow_nonneg (le_of_lt ht) _)
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hC_pos : 0 < (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) :=
    div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i))
      (Real.Gamma_pos_of_pos hsum)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_radialDensityOfGenerator hα g,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg_ae,
    ← ENNReal.ofReal_mul hC_pos.le, hnorm, ENNReal.ofReal_one]

/-- **Density generator theorem for $\mathcal{GSD}(\alpha, \mu_R)$.** For any measurable generator
`g`, pushing the radial density `radialDensityOfGenerator α g` through
`genSymmDirichletMeasure α` produces Lebesgue measure weighted by `gsdDensityOfGenerator α g`. -/
theorem genSymmDirichletMeasure_withDensity_radialDensityOfGenerator [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {g : ℝ → ℝ} (hg_meas : Measurable g) :
    genSymmDirichletMeasure α
        (volume.withDensity fun r ↦ ENNReal.ofReal (radialDensityOfGenerator α g r)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (gsdDensityOfGenerator α g x) := by
  set αbar : ℝ := ∑ i, α i
  have hsum : 0 < αbar := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hΓbar : 0 < Real.Gamma αbar := Real.Gamma_pos_of_pos hsum
  have hΓprod : 0 < ∏ i, Real.Gamma (α i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
  set μR0 : Measure ℝ := (gammaMeasure αbar (1 / 2)).map Real.sqrt
  have _ : IsProbabilityMeasure (gammaMeasure αbar (1 / 2)) :=
    isProbabilityMeasure_gammaMeasure hsum (by norm_num)
  have _ : IsProbabilityMeasure μR0 :=
    ⟨by rw [Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  set φ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal
    (if 0 < r then
      (∏ i, Real.Gamma (α i)) * (2 : ℝ) ^ αbar * Real.exp (r ^ 2 / 2) * g (r ^ 2)
    else 0)
  have hφ_meas : Measurable φ :=
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).ennreal_ofReal
  have hf0_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal
      (2 * (1 / 2 : ℝ) ^ αbar / Real.Gamma αbar * r ^ (2 * αbar - 1) *
        Real.exp (-((1 / 2 : ℝ) * r ^ 2)))) := by fun_prop
  have hrad_eq : volume.withDensity (fun r ↦ ENNReal.ofReal (radialDensityOfGenerator α g r)) =
      μR0.withDensity φ := by
    rw [show μR0 = (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦ ENNReal.ofReal
        (2 * (1 / 2 : ℝ) ^ αbar / Real.Gamma αbar * r ^ (2 * αbar - 1) *
          Real.exp (-((1 / 2 : ℝ) * r ^ 2))) from map_sqrt_gammaMeasure αbar (1 / 2),
      ← withDensity_mul (volume.restrict (Ioi (0 : ℝ))) hf0_meas hφ_meas,
      ← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem hr]; dsimp only [Pi.mul_apply, φ]
      rw [radialDensityOfGenerator_of_pos α g hr, ite_eq_left hr,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h2 : (1 / 2 : ℝ) ^ αbar * (2 : ℝ) ^ αbar = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hexp : Real.exp (-((1 / 2 : ℝ) * r ^ 2)) * Real.exp (r ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, show -((1 / 2 : ℝ) * r ^ 2) + r ^ 2 / 2 = 0 by ring, Real.exp_zero]
      have h1 : ((1 / 2 : ℝ) ^ αbar * (2 : ℝ) ^ αbar) *
          (Real.exp (-((1 / 2 : ℝ) * r ^ 2)) * Real.exp (r ^ 2 / 2)) = 1 := by
        rw [h2, hexp, one_mul]
      trans ((1 / 2 : ℝ) ^ αbar * (2 : ℝ) ^ αbar) *
          (Real.exp (-((1 / 2 : ℝ) * r ^ 2)) * Real.exp (r ^ 2 / 2)) *
          (2 * ((∏ i, Real.Gamma (α i)) / Real.Gamma αbar) * g (r ^ 2) * r ^ (2 * αbar - 1))
      · rw [h1, one_mul]
      · ring
    · rw [Set.indicator_of_notMem hr]; dsimp only
      rw [radialDensityOfGenerator_of_nonpos α g (not_lt.mp hr), ENNReal.ofReal_zero]
  have hμR0_nonneg : ∀ᵐ r ∂μR0, 0 ≤ r :=
    (ae_map_iff Real.continuous_sqrt.measurable.aemeasurable measurableSet_Ici).2
      (ae_of_all _ Real.sqrt_nonneg)
  have hkotz_meas : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal
      ((2 : ℝ) ^ (-αbar) / (∏ i, Real.Gamma (α i)) *
        Real.exp (-(∑ i, (x i) ^ 2) / 2) * ∏ i, |x i| ^ (2 * α i - 1))) := by fun_prop
  have hφnorm_meas : Measurable (fun x : ι → ℝ ↦ φ (Real.sqrt (∑ i, (x i) ^ 2))) := by fun_prop
  rw [hrad_eq, genSymmDirichletMeasure_withDensity_radial hα μR0 hμR0_nonneg hφ_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)]
  change (stdKotzGSDMeasure α).withDensity _ = _
  rw [stdKotzGSDMeasure_eq_withDensity hα,
    ← withDensity_mul (volume : Measure (ι → ℝ)) hkotz_meas hφnorm_meas]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_pi_ne_zero_volume (κ := ι)] with x hx
  have hsq_pos : 0 < ∑ i, (x i) ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_ne_zero (hx i)) Finset.univ_nonempty
  dsimp only [Pi.mul_apply, φ]
  rw [ite_eq_left (Real.sqrt_pos.mpr hsq_pos), Real.sq_sqrt hsq_pos.le,
    ← ENNReal.ofReal_mul (by
      have hprod_abs : 0 ≤ ∏ i : ι, |x i| ^ (2 * α i - 1) :=
        Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      positivity)]
  congr 1
  have h2 : (2 : ℝ) ^ (-αbar) * (2 : ℝ) ^ αbar = 1 := by
    rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
  have hexp : Real.exp (-(∑ i, (x i) ^ 2) / 2) * Real.exp ((∑ i, (x i) ^ 2) / 2) = 1 := by
    rw [← Real.exp_add, show -(∑ i, (x i) ^ 2) / 2 + (∑ i, (x i) ^ 2) / 2 = 0 by ring,
      Real.exp_zero]
  rw [gsdDensityOfGenerator_def, div_eq_mul_inv]
  have hcancel : ((2 : ℝ) ^ (-αbar) * (2 : ℝ) ^ αbar) *
      ((∏ i, Real.Gamma (α i))⁻¹ * (∏ i, Real.Gamma (α i))) *
      (Real.exp (-(∑ i, (x i) ^ 2) / 2) * Real.exp ((∑ i, (x i) ^ 2) / 2)) = 1 := by
    rw [h2, inv_mul_cancel₀ hΓprod.ne', hexp, one_mul, one_mul]
  rw [← one_mul (g (∑ i, (x i) ^ 2) * ∏ i, |x i| ^ (2 * α i - 1)), ← hcancel]; ring

/-- **Two-way density generator characterization.** For a radial measure `μR` supported on
`[0, ∞)` and a measurable generator `g`, `genSymmDirichletMeasure α μR` has density
`gsdDensityOfGenerator α g` if and only if `μR` has density `radialDensityOfGenerator α g`. -/
theorem genSymmDirichletMeasure_eq_withDensity_gsdDensityOfGenerator_iff [Nonempty ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (μR : Measure ℝ) (hR : ∀ᵐ r ∂μR, 0 ≤ r)
    {g : ℝ → ℝ} (hg_meas : Measurable g) :
    genSymmDirichletMeasure α μR =
        volume.withDensity (fun x ↦ ENNReal.ofReal (gsdDensityOfGenerator α g x)) ↔
      μR = volume.withDensity (fun r ↦ ENNReal.ofReal (radialDensityOfGenerator α g r)) := by
  constructor
  · intro h
    set μR' : Measure ℝ :=
      volume.withDensity fun r ↦ ENNReal.ofReal (radialDensityOfGenerator α g r)
    have _ : SigmaFinite μR' :=
      SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
    have hR' : ∀ᵐ r ∂μR', 0 ≤ r := by
      rw [ae_withDensity_iff (measurable_radialDensityOfGenerator α hg_meas).ennreal_ofReal]
      filter_upwards with r hr
      by_contra hneg
      exact hr (by simp [radialDensityOfGenerator_of_nonpos α g (le_of_not_ge hneg)])
    have hnorm := congrArg (Measure.map fun x : ι → ℝ ↦ Real.sqrt (∑ i, (x i) ^ 2)) h
    rw [map_norm_genSymmDirichletMeasure hα μR hR,
      ← genSymmDirichletMeasure_withDensity_radialDensityOfGenerator hα hg_meas,
      map_norm_genSymmDirichletMeasure hα μR' hR'] at hnorm
    exact hnorm
  · intro h
    rw [h]
    exact genSymmDirichletMeasure_withDensity_radialDensityOfGenerator hα hg_meas

/-- Under the generator normalization identity, `gsdDensityOfGenerator α g` defines a probability
measure on `ι → ℝ`. -/
theorem isProbabilityMeasure_gsdDensityOfGenerator [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t > 0, 0 ≤ g t)
    (hnorm : (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) *
      ∫ t in Ioi (0 : ℝ), g t * t ^ ((∑ i, α i) - 1) = 1) :
    IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (gsdDensityOfGenerator α g x)) := by
  have _ := isProbabilityMeasure_radialDensityOfGenerator hα hg_nonneg hnorm
  rw [← genSymmDirichletMeasure_withDensity_radialDensityOfGenerator hα hg_meas]
  exact isProbabilityMeasure_genSymmDirichletMeasure hα _

end DensityGenerator

/-! ### Kotz Type I $\mathcal{GSD}$ density -/

section KotzTypeI

variable {ι : Type*} [Fintype ι]

/-- Density generator for the Kotz Type I $\mathcal{GSD}$ distribution with parameters
`r > 0`, `s > 0`, and `N > -∑ i, α i` (with the corrected factor `s` in the numerator). -/
def kotzTypeIGenerator (α : ι → ℝ) (r s N t : ℝ) : ℝ :=
  if 0 < t then
    (s * r ^ ((N + ∑ i, α i) / s) / Real.Gamma ((N + ∑ i, α i) / s)) *
      (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) *
      t ^ N * Real.exp (-(r * t ^ s))
  else 0

/-- Unfolding identity for `kotzTypeIGenerator`. -/
theorem kotzTypeIGenerator_def (α : ι → ℝ) (r s N t : ℝ) :
    kotzTypeIGenerator α r s N t =
      if 0 < t then
        (s * r ^ ((N + ∑ i, α i) / s) / Real.Gamma ((N + ∑ i, α i) / s)) *
          (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) *
          t ^ N * Real.exp (-(r * t ^ s))
      else 0 :=
  rfl

/-- Evaluation of `kotzTypeIGenerator` on `(0, ∞)`. -/
@[simp]
theorem kotzTypeIGenerator_of_pos (α : ι → ℝ) (r s N : ℝ) {t : ℝ} (ht : 0 < t) :
    kotzTypeIGenerator α r s N t =
      (s * r ^ ((N + ∑ i, α i) / s) / Real.Gamma ((N + ∑ i, α i) / s)) *
        (Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i)) *
        t ^ N * Real.exp (-(r * t ^ s)) :=
  ite_eq_left ht

/-- `kotzTypeIGenerator` is measurable. -/
@[fun_prop]
theorem measurable_kotzTypeIGenerator (α : ι → ℝ) (r s N : ℝ) :
    Measurable (kotzTypeIGenerator α r s N) := by
  unfold kotzTypeIGenerator
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- `kotzTypeIGenerator` is nonnegative on `(0, ∞)` in the valid parameter range. -/
theorem kotzTypeIGenerator_nonneg [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {r s N : ℝ} (hr : 0 < r) (hs : 0 < s) (hN : -(∑ i, α i) < N) {t : ℝ} (ht : 0 < t) :
    0 ≤ kotzTypeIGenerator α r s N t := by
  rw [kotzTypeIGenerator_of_pos α r s N ht]
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hΓ1 : 0 < Real.Gamma ((N + ∑ i, α i) / s) := Real.Gamma_pos_of_pos (div_pos (by linarith) hs)
  have hΓ2 : 0 < Real.Gamma (∑ i, α i) := Real.Gamma_pos_of_pos hsum
  have hΓprod : 0 < ∏ i, Real.Gamma (α i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
  positivity

/-- Real-valued Lebesgue density of the Kotz Type I $\mathcal{GSD}$ distribution on `ι → ℝ`. -/
def kotzTypeIPDFReal (α : ι → ℝ) (r s N : ℝ) (x : ι → ℝ) : ℝ :=
  gsdDensityOfGenerator α (kotzTypeIGenerator α r s N) x

/-- Unfolding identity for `kotzTypeIPDFReal`. -/
theorem kotzTypeIPDFReal_def (α : ι → ℝ) (r s N : ℝ) (x : ι → ℝ) :
    kotzTypeIPDFReal α r s N x = gsdDensityOfGenerator α (kotzTypeIGenerator α r s N) x :=
  rfl

/-- Exact Lebesgue normalization of the Kotz Type I generator. -/
theorem lintegral_kotzTypeIGenerator_eq_one [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {r s N : ℝ} (hr : 0 < r) (hs : 0 < s) (hN : -(∑ i, α i) < N) :
    ENNReal.ofReal ((∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (kotzTypeIGenerator α r s N t *
          t ^ ((∑ i, α i) - 1)) = 1 := by
  set αbar : ℝ := ∑ i, α i
  set a : ℝ := (N + αbar) / s
  have hsum : 0 < αbar := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have ha : 0 < a := div_pos (by linarith) hs
  have hΓbar : 0 < Real.Gamma αbar := Real.Gamma_pos_of_pos hsum
  have hΓprod : 0 < ∏ i, Real.Gamma (α i) :=
    Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i)
  let φ : ℝ → ℝ := fun t ↦ r * t ^ s
  let φ' : ℝ → ℝ := fun t ↦ r * s * t ^ (s - 1)
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t := fun t ht ↦ by
    simpa [φ, φ', mul_assoc] using
      ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).const_mul r).hasDerivWithinAt
  have hinj : InjOn φ (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have h1 := congrArg (· ^ s⁻¹) (mul_left_cancel₀ hr.ne' hxy)
    rwa [← Real.rpow_mul (le_of_lt hx), ← Real.rpow_mul (le_of_lt hy), mul_inv_cancel₀ hs.ne',
      Real.rpow_one, Real.rpow_one] at h1
  have himage : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos hr (Real.rpow_pos_of_pos ht s), fun hu ↦ ?_⟩
    refine ⟨(u / r) ^ s⁻¹, Real.rpow_pos_of_pos (div_pos hu hr) _, ?_⟩
    dsimp only [φ]
    rw [← Real.rpow_mul (div_pos hu hr).le, inv_mul_cancel₀ hs.ne', Real.rpow_one,
      mul_div_cancel₀ _ hr.ne']
  have hmap := congrArg (fun m : Measure ℝ ↦ m Set.univ)
    (TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := gammaPDF a 1)
      measurableSet_Ioi hderiv hinj)
  have hφ_meas : Measurable φ := measurable_const.mul (measurable_id.pow_const s)
  rw [himage, ← gammaMeasure_eq_withDensity_restrict_Ioi a 1,
    Measure.map_apply hφ_meas MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmap
  have _ : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  rw [measure_univ] at hmap
  rw [← hmap, ← lintegral_const_mul' (ENNReal.ofReal ((∏ i, Real.Gamma (α i)) / Real.Gamma αbar))
    _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht' : (0 : ℝ) < t := ht
  have hφ_pos : 0 < φ t := mul_pos hr (Real.rpow_pos_of_pos ht' s)
  have hφ'_pos : 0 < φ' t := mul_pos (mul_pos hr hs) (Real.rpow_pos_of_pos ht' _)
  rw [abs_of_pos hφ'_pos, gammaPDF_eq, ite_eq_left hφ_pos.le,
    ← ENNReal.ofReal_mul (div_nonneg hΓprod.le hΓbar.le),
    ← ENNReal.ofReal_mul hφ'_pos.le, kotzTypeIGenerator_of_pos α r s N ht']
  congr 1
  dsimp only [φ, φ']
  rw [Real.one_rpow, one_mul, Real.mul_rpow hr.le (Real.rpow_nonneg ht'.le s),
    ← Real.rpow_mul ht'.le]
  have hΓcancel : ((∏ i, Real.Gamma (α i)) / Real.Gamma αbar) *
      (Real.Gamma αbar / ∏ i, Real.Gamma (α i)) = 1 := by field_simp [hΓbar.ne', hΓprod.ne']
  have hr_pow : r * r ^ (a - 1) = r ^ a := by
    rw [mul_comm, Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne']
  have ht_pow : t ^ (s - 1) * t ^ (s * (a - 1)) = t ^ N * t ^ (αbar - 1) := by
    rw [← Real.rpow_add ht', ← Real.rpow_add ht']
    congr 1
    have hsa : s * a = N + αbar := mul_div_cancel₀ _ hs.ne'
    linarith
  calc
    _ = (((∏ i, Real.Gamma (α i)) / Real.Gamma αbar) * (Real.Gamma αbar / ∏ i, Real.Gamma (α i))) *
          (s * r ^ a / Real.Gamma a * (t ^ N * t ^ (αbar - 1)) * Real.exp (-(r * t ^ s))) := by ring
    _ = s * (r * r ^ (a - 1)) / Real.Gamma a * (t ^ (s - 1) * t ^ (s * (a - 1))) *
          Real.exp (-(r * t ^ s)) := by rw [hΓcancel, one_mul, hr_pow, ht_pow]
    _ = _ := by ring

/-- Bochner-integral normalization of the Kotz Type I generator. -/
theorem integral_kotzTypeIGenerator_eq_one [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {r s N : ℝ} (hr : 0 < r) (hs : 0 < s) (hN : -(∑ i, α i) < N) :
    (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) *
      ∫ t in Ioi (0 : ℝ), kotzTypeIGenerator α r s N t * t ^ ((∑ i, α i) - 1) = 1 := by
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  have hC_pos : 0 < (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) :=
    div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i))
      (Real.Gamma_pos_of_pos hsum)
  have hlint := lintegral_kotzTypeIGenerator_eq_one hα hr hs hN
  have hnonneg : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      0 ≤ kotzTypeIGenerator α r s N t * t ^ ((∑ i, α i) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (kotzTypeIGenerator_nonneg hα hr hs hN ht) (Real.rpow_nonneg (le_of_lt ht) _)
  have hlt_top : ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (kotzTypeIGenerator α r s N t * t ^ ((∑ i, α i) - 1)) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne'] at hlint
    exact ENNReal.top_ne_one hlint
  have hint : IntegrableOn (fun t : ℝ ↦ kotzTypeIGenerator α r s N t * t ^ ((∑ i, α i) - 1))
      (Ioi 0) volume :=
    ⟨((measurable_kotzTypeIGenerator α r s N).mul
      (measurable_id.pow_const _)).aestronglyMeasurable,
      by rw [hasFiniteIntegral_iff_ofReal hnonneg]; exact hlt_top⟩
  have hofReal : ENNReal.ofReal ((∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) *
      ∫ t in Ioi (0 : ℝ), kotzTypeIGenerator α r s N t * t ^ ((∑ i, α i) - 1)) =
      ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_mul hC_pos.le, ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg hC_pos.le (integral_nonneg_of_ae hnonneg)) zero_le_one).mp hofReal

/-- The Kotz Type I radial density defines a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_kotzTypeI_radial [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {r s N : ℝ} (hr : 0 < r) (hs : 0 < s) (hN : -(∑ i, α i) < N) :
    IsProbabilityMeasure (volume.withDensity fun x ↦
      ENNReal.ofReal (radialDensityOfGenerator α (kotzTypeIGenerator α r s N) x)) :=
  isProbabilityMeasure_radialDensityOfGenerator hα
    (fun _ ht ↦ kotzTypeIGenerator_nonneg hα hr hs hN ht)
    (integral_kotzTypeIGenerator_eq_one hα hr hs hN)

/-- The Kotz Type I $\mathcal{GSD}$ law has Lebesgue density `kotzTypeIPDFReal α r s N`. -/
theorem kotzTypeI_genSymmDirichletMeasure_eq_withDensity [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (r s N : ℝ) :
    genSymmDirichletMeasure α (volume.withDensity fun x ↦
        ENNReal.ofReal (radialDensityOfGenerator α (kotzTypeIGenerator α r s N) x)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (kotzTypeIPDFReal α r s N x) :=
  genSymmDirichletMeasure_withDensity_radialDensityOfGenerator hα
    (measurable_kotzTypeIGenerator α r s N)

/-- `kotzTypeIPDFReal α r s N` defines a probability measure on `ι → ℝ`. -/
theorem isProbabilityMeasure_kotzTypeIPDF [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {r s N : ℝ} (hr : 0 < r) (hs : 0 < s) (hN : -(∑ i, α i) < N) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (kotzTypeIPDFReal α r s N x)) :=
  isProbabilityMeasure_gsdDensityOfGenerator hα (measurable_kotzTypeIGenerator α r s N)
    (fun _ ht ↦ kotzTypeIGenerator_nonneg hα hr hs hN ht)
    (integral_kotzTypeIGenerator_eq_one hα hr hs hN)

end KotzTypeI

/-! ### Linear transformations of densities and multivariate Gaussian specialization -/

section LinearTransform

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For an invertible square matrix `A`, `det (Aᵀ * A) = (det A) ^ 2 > 0`. -/
theorem det_transpose_mul_self_pos {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    0 < (Aᵀ * A).det := by
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
  exact sq_pos_of_ne_zero hA.ne_zero

/-- For an invertible square matrix `A`, `√(det (Aᵀ * A)) = |det A|`. -/
theorem sqrt_det_transpose_mul_self {A : Matrix ι ι ℝ} :
    Real.sqrt (Aᵀ * A).det = |A.det| := by
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- For any square matrix `A`, setting `C := (Aᵀ)⁻¹` and `Σ := Aᵀ * A`, the Euclidean
squared norm of `C *ᵥ x` equals the quadratic form `x ⬝ᵥ (Σ⁻¹ *ᵥ x)`. -/
theorem sum_sq_inv_transpose_mulVec (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, (((Aᵀ)⁻¹ *ᵥ x) i) ^ 2 = x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x) := by
  have hinv : ((Aᵀ)⁻¹)ᵀ * (Aᵀ)⁻¹ = (Aᵀ * A)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.mul_inv_rev]
  calc
    ∑ i, (((Aᵀ)⁻¹ *ᵥ x) i) ^ 2
        = ((Aᵀ)⁻¹ *ᵥ x) ⬝ᵥ ((Aᵀ)⁻¹ *ᵥ x) := by simp [dotProduct, sq]
    _ = (x ᵥ* ((Aᵀ)⁻¹)ᵀ) ⬝ᵥ ((Aᵀ)⁻¹ *ᵥ x) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (((Aᵀ)⁻¹)ᵀ *ᵥ ((Aᵀ)⁻¹ *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
    _ = x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x) := by rw [Matrix.mulVec_mulVec, hinv]

/-- **Change of variables for a Lebesgue density under `x ↦ Aᵀ *ᵥ x`.** For any invertible square
matrix `A` and weight `f`, pushing `volume.withDensity f` forward by `x ↦ Aᵀ *ᵥ x` substitutes
`y ↦ (Aᵀ)⁻¹ *ᵥ y` and rescales by `(√(det (Aᵀ * A)))⁻¹`. -/
theorem map_mulVec_transpose_withDensity {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (f : (ι → ℝ) → ℝ≥0∞) :
    (volume.withDensity f).map (fun x ↦ Aᵀ *ᵥ x) =
      volume.withDensity fun y ↦
        ENNReal.ofReal (Real.sqrt (Aᵀ * A).det)⁻¹ * f ((Aᵀ)⁻¹ *ᵥ y) := by
  have hAt : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hA
  let eLin : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    LinearEquiv.ofLinearMap Aᵀ.mulVecLin (Aᵀ)⁻¹.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv _ hAt, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul _ hAt, Matrix.mulVecLin_one])
  let L : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := eLin.toContinuousLinearEquiv
  have hL_apply : ∀ x : ι → ℝ, L x = Aᵀ *ᵥ x := fun x ↦ by
    simp [L, eLin, Matrix.mulVec_transpose]
  have hL_symm : ∀ y : ι → ℝ, L.symm y = (Aᵀ)⁻¹ *ᵥ y := fun y ↦ by
    simp [L, eLin]
  have hdet : LinearMap.det (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = A.det := by
    have hcoe : (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = Aᵀ.mulVecLin := by ext x; simp [L, eLin]
    rw [hcoe, Matrix.det_mulVecLin, Matrix.det_transpose]
  have hmap := Measure.map_affine_withDensity (volume : Measure (ι → ℝ)) L 0 f
  simpa only [zero_add, sub_zero, hL_apply, hL_symm, hdet, abs_inv,
    sqrt_det_transpose_mul_self] using hmap

/-- Real-valued Lebesgue density of the linearly transformed standardized Kotz Type I
$\mathcal{GSD}$ vector `Aᵀ *ᵥ X` (omitting the extraneous `Γ(∑ i, α i)` factor). -/
def linearStdKotzPDFReal (α : ι → ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(∑ i, α i)) / ((∏ i, Real.Gamma (α i)) * Real.sqrt (Aᵀ * A).det) *
    Real.exp (-(x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x)) / 2) *
    ∏ i, |((Aᵀ)⁻¹ *ᵥ x) i| ^ (2 * α i - 1)

/-- Unfolding identity for `linearStdKotzPDFReal`. -/
theorem linearStdKotzPDFReal_def (α : ι → ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    linearStdKotzPDFReal α A x =
      (2 : ℝ) ^ (-(∑ i, α i)) / ((∏ i, Real.Gamma (α i)) * Real.sqrt (Aᵀ * A).det) *
        Real.exp (-(x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x)) / 2) *
        ∏ i, |((Aᵀ)⁻¹ *ᵥ x) i| ^ (2 * α i - 1) :=
  rfl

/-- **Density of a linearly transformed standardized Kotz Type I $\mathcal{GSD}$ vector.** For a
nonempty index type, positive shape vector `α`, and invertible matrix `A`, pushing
`stdKotzGSDMeasure α` forward by `x ↦ Aᵀ *ᵥ x` gives Lebesgue measure weighted by
`linearStdKotzPDFReal α A`. -/
theorem map_mulVec_transpose_stdKotzGSDMeasure [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    (stdKotzGSDMeasure α).map (fun x ↦ Aᵀ *ᵥ x) =
      volume.withDensity fun x ↦ ENNReal.ofReal (linearStdKotzPDFReal α A x) := by
  rw [stdKotzGSDMeasure_eq_withDensity hα, map_mulVec_transpose_withDensity hA]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hsqrt_pos : 0 < Real.sqrt (Aᵀ * A).det := Real.sqrt_pos.mpr (det_transpose_mul_self_pos hA)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le)]
  congr 1
  rw [linearStdKotzPDFReal_def, sum_sq_inv_transpose_mulVec]
  ring

/-- At `α ≡ 1 / 2`, `linearStdKotzPDFReal` reduces to the centered multivariate Gaussian density
with covariance `Σ = Aᵀ * A`. -/
theorem linearStdKotzPDFReal_half {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (x : ι → ℝ) :
    linearStdKotzPDFReal (fun _ ↦ 1 / 2) A x =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Aᵀ * A).det ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x)) / 2) := by
  rw [linearStdKotzPDFReal_def]
  have hdet_pos : 0 < (Aᵀ * A).det := det_transpose_mul_self_pos hA
  have hsum : ∑ _ : ι, (1 / 2 : ℝ) = (Fintype.card ι : ℝ) / 2 := by simp [div_eq_mul_inv]
  have hΓprod : ∏ _ : ι, Real.Gamma (1 / 2 : ℝ) = (Real.sqrt Real.pi) ^ (Fintype.card ι) := by
    rw [Finset.prod_const, Finset.card_univ, Real.Gamma_one_half_eq]
  have hprod1 : (∏ i : ι, |((Aᵀ)⁻¹ *ᵥ x) i| ^ (2 * (1 / 2 : ℝ) - 1)) = 1 := by simp
  have h2π : (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) / (Real.sqrt Real.pi) ^ (Fintype.card ι) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by
    have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
    have hsqrt_pow : (Real.sqrt Real.pi) ^ (Fintype.card ι) =
        Real.pi ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hπ.le]; congr 1; ring
    rw [hsqrt_pow, div_eq_mul_inv, ← Real.rpow_neg hπ.le,
      show -((Fintype.card ι : ℝ) / 2) = -(Fintype.card ι : ℝ) / 2 by ring,
      ← Real.mul_rpow (by norm_num) hπ.le]
  have hdet_rpow : (Real.sqrt (Aᵀ * A).det)⁻¹ = (Aᵀ * A).det ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet_pos.le]
  rw [hsum, hΓprod, hprod1, mul_one,
    show -((Fintype.card ι : ℝ) / 2) = -(Fintype.card ι : ℝ) / 2 by ring,
    div_mul_eq_div_div, div_eq_mul_inv _ (Real.sqrt (Aᵀ * A).det), h2π, hdet_rpow]

/-- At `α ≡ 1 / 2`, `linearStdKotzPDFReal` agrees pointwise with
`TauCeti.Probability.multivariateGaussianPDFReal 0 (Aᵀ * A)` under `WithLp.toLp 2`. -/
theorem linearStdKotzPDFReal_half_eq_multivariateGaussianPDFReal {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (x : ι → ℝ) :
    linearStdKotzPDFReal (fun _ ↦ 1 / 2) A x =
      multivariateGaussianPDFReal 0 (Aᵀ * A) (WithLp.toLp 2 x) := by
  rw [linearStdKotzPDFReal_half hA, multivariateGaussianPDFReal_def]
  simp only [sub_zero, neg_div]
  congr 2
  have hinner : inner ℝ (WithLp.toLp 2 x) ((Aᵀ * A)⁻¹.toEuclideanLin (WithLp.toLp 2 x)) =
      x ⬝ᵥ ((Aᵀ * A)⁻¹ *ᵥ x) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hinner]

end LinearTransform

end ProbabilityTheory
