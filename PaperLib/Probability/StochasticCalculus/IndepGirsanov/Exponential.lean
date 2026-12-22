module

public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.ExponentialMartingale
public import PaperLib.Probability.StochasticCalculus.MultiIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Data.Finset.Sort
import TauCeti.Probability.Distributions.Gaussian.Conditional.Exponential
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Independence.CondExp

/-!
# Multidimensional Doléans–Dade Exponential and Complex Girsanov Exponential

This module develops the basic calculus of the multidimensional Doléans–Dade stochastic exponential
`ProbabilityTheory.indepStochasticExp` for an arbitrary finite family of mutually independent
filtered Brownian motions `hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P` (`[Fintype ι]`),
together with the multidimensional complex exponential process
`ProbabilityTheory.indepGirsanovComplexExp` and its bounded-energy martingale set-integral theorem
`ProbabilityTheory.setIntegral_indepGirsanovComplexExp_of_multiItoQuadVar_le`.

## Main declarations

* `ProbabilityTheory.indepStochasticExp`, `ProbabilityTheory.indepStochasticExp_def`,
  `ProbabilityTheory.indepStochasticExp_apply`, `ProbabilityTheory.indepStochasticExp_pos`,
  `ProbabilityTheory.indepStochasticExp_nonneg`,
  `ProbabilityTheory.indepStochasticExp_eq_exp_multiLocalItoIntegral`,
  `ProbabilityTheory.indepStochasticExp_eq_doleansDadeExp`,
  `ProbabilityTheory.isStronglyPredictable_indepStochasticExp`,
  `ProbabilityTheory.stronglyAdapted_indepStochasticExp`,
  `ProbabilityTheory.ae_continuous_indepStochasticExp`,
  `ProbabilityTheory.indepStochasticExp_zero_time_ae_eq`,
  `ProbabilityTheory.indepStochasticExp_zero_indist`,
  `ProbabilityTheory.indepStochasticExp_const_indist`,
  `ProbabilityTheory.stoppedProcess_indepStochasticExp_indist`,
  `ProbabilityTheory.indepStochasticExp_mul_indist`,
  `ProbabilityTheory.indepStochasticExp_rpow_indist`.
* `ProbabilityTheory.indepGirsanovComplexExp`, `ProbabilityTheory.indepGirsanovComplexExp_def`,
  `ProbabilityTheory.indepGirsanovComplexExp_apply`,
  `ProbabilityTheory.norm_indepGirsanovComplexExp`,
  `ProbabilityTheory.indepGirsanovComplexExp_aestronglyMeasurable`,
  `ProbabilityTheory.setIntegral_indepGirsanovComplexExp_of_multiItoQuadVar_le`.

## References

* Shinji Kataoka, Kaoru Teranishi, Yasumasa Fujisaki, *Equivalence Between Continuous-Time
  Risk-Sensitive Control and Rényi Divergence Minimization*, arXiv:2609.07045 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Multidimensional Doléans–Dade stochastic exponential: basic calculus -/

namespace ProbabilityTheory

section IndepStochasticExp

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- The **multidimensional Doléans–Dade stochastic exponential** associated with a family
`H : ι → ℝ≥0 → Ω → ℝ` driven by `hB : IsFilteredIndepPreBrownian ℱ B P`: the coordinate product
`∏ i, (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)`. -/
@[expose] def indepStochasticExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∏ i : ι, (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i) t ω

/-- Function-level unfolding lemma for `ProbabilityTheory.indepStochasticExp`. -/
theorem indepStochasticExp_def (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) :
    indepStochasticExp hB H =
      fun t ω ↦ ∏ i : ι, (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i) t ω := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.indepStochasticExp`. -/
@[simp, grind =]
theorem indepStochasticExp_apply (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    indepStochasticExp hB H t ω =
      ∏ i : ι, (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i) t ω := rfl

/-- `indepStochasticExp hB H t ω` is strictly positive everywhere. -/
theorem indepStochasticExp_pos (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : 0 < indepStochasticExp hB H t ω :=
  Finset.prod_pos fun i _ ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp_pos (H i) t ω

/-- `indepStochasticExp hB H t ω` is nonnegative everywhere. -/
theorem indepStochasticExp_nonneg (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : 0 ≤ indepStochasticExp hB H t ω :=
  (indepStochasticExp_pos hB H t ω).le

/-- Exact exponential formula `exp (multiLocalItoIntegral hB H t ω - (1 / 2) *
multiItoQuadVar H t ω)` for `indepStochasticExp hB H t ω`. -/
theorem indepStochasticExp_eq_exp_multiLocalItoIntegral (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    indepStochasticExp hB H t ω =
      Real.exp (multiLocalItoIntegral hB H t ω - (1 / 2) * multiItoQuadVar H t ω) := by
  simp only [indepStochasticExp_apply,
    IsFilteredPreBrownianReal.stochasticExp_apply, ← Real.exp_sum,
    multiLocalItoIntegral_apply, multiItoQuadVar_apply, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

/-- `indepStochasticExp hB H` equals
`doleansDadeExp (multiLocalItoIntegral hB H) (multiItoQuadVar H)`. -/
theorem indepStochasticExp_eq_doleansDadeExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) :
    indepStochasticExp hB H =
      doleansDadeExp (multiLocalItoIntegral hB H) (multiItoQuadVar H) := by
  ext t ω
  rw [indepStochasticExp_eq_exp_multiLocalItoIntegral, doleansDadeExp_apply]

/-- `indepStochasticExp hB H` is strongly predictable relative to `ℱ` whenever every `H i` is
strongly predictable. -/
theorem isStronglyPredictable_indepStochasticExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, IsStronglyPredictable ℱ (H i)) :
    IsStronglyPredictable ℱ (indepStochasticExp hB H) := by
  rw [indepStochasticExp_def]
  exact Finset.stronglyMeasurable_fun_prod _ fun i _ ↦
    (hB.coord_isFilteredPreBrownianReal i).isStronglyPredictable_stochasticExp (hH i)

/-- `indepStochasticExp hB H` is strongly `ℱ`-adapted whenever every `H i` is strongly
predictable. -/
theorem stronglyAdapted_indepStochasticExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, IsStronglyPredictable ℱ (H i)) :
    StronglyAdapted ℱ (indepStochasticExp hB H) :=
  (isStronglyPredictable_indepStochasticExp hB hH).stronglyAdapted

/-- Sample paths of `indepStochasticExp hB H` are `P`-almost surely continuous on `ℝ≥0`. -/
theorem ae_continuous_indepStochasticExp (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ indepStochasticExp hB H t ω) := by
  classical
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).ae_continuous_stochasticExp (hc i) (hH i)] with ω hω
  change Continuous fun t ↦
    ∏ i ∈ (Finset.univ : Finset ι), (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i) t ω
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hω a).mul ih

/-- At time `0`, `indepStochasticExp hB H 0 = 1` `P`-almost surely. -/
theorem indepStochasticExp_zero_time_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    indepStochasticExp hB H 0 =ᵐ[P] 1 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).stochasticExp_zero_time_ae_eq (hc i) (hH i)]
    with ω hω
  rw [indepStochasticExp_apply]
  exact Finset.prod_eq_one fun i _ ↦ hω i

/-- The multidimensional stochastic exponential of `0` is `P`-indistinguishable from `1`. -/
theorem indepStochasticExp_zero_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) :
    indepStochasticExp hB 0 ≡ᵐ[P] 1 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).stochasticExp_zero_indist (hc i)] with ω hω t
  rw [indepStochasticExp_apply]
  exact Finset.prod_eq_one fun i _ ↦ hω i t

/-- On a deterministic constant vector drift `c : ι → ℝ`, `indepStochasticExp` agrees up to
`P`-indistinguishability with `exp (∑ i, c i * B i t - (1 / 2) * (∑ i, c i ^ 2) * t)`. -/
theorem indepStochasticExp_const_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (c : ι → ℝ) :
    indepStochasticExp hB (fun i _ _ ↦ c i) ≡ᵐ[P]
      fun t ω ↦ Real.exp ((∑ i : ι, c i * B i t ω) - (1 / 2) * (∑ i : ι, (c i) ^ 2) * (t : ℝ)) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).stochasticExp_const_indist (hc i) (c i)] with ω hω t
  simp only [indepStochasticExp_apply, hω, exponentialMartingale_def, ← Real.exp_sum,
    Finset.sum_sub_distrib]
  congr 1; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; ring

/-- Stopping `indepStochasticExp hB H` at any `ℱ`-stopping time `τ` is `P`-indistinguishable from
`indepStochasticExp hB (fun i t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H i t ω else 0)`. -/
theorem stoppedProcess_indepStochasticExp_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    stoppedProcess (indepStochasticExp hB H) τ ≡ᵐ[P]
      indepStochasticExp hB
        (fun i (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H i t ω else 0) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_stochasticExp_indist
      (hc i) (hH i) hτ] with ω hω t
  rw [stoppedProcess, indepStochasticExp_apply, indepStochasticExp_apply]
  exact Finset.prod_congr rfl fun i _ ↦ hω i t

/-- **Multidimensional Yor's multiplicative identity** for `indepStochasticExp`. -/
theorem indepStochasticExp_mul_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) {H K : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    (hK : ∀ i, LocallyBrownianIntegrable ℱ P (K i)) :
    (fun t ω ↦ indepStochasticExp hB H t ω * indepStochasticExp hB K t ω) ≡ᵐ[P]
      fun t ω ↦ indepStochasticExp hB (H + K) t ω *
        Real.exp (∑ i : ι, itoCovariation (H i) (K i) t ω) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).stochasticExp_mul_indist
      (hc i) (hH i) (hK i)] with ω hω t
  simp only [indepStochasticExp_apply, ← Finset.prod_mul_distrib, hω, Pi.add_apply,
    Real.exp_sum]

/-- **Multidimensional real power identity** for `indepStochasticExp`. -/
theorem indepStochasticExp_rpow_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (q : ℝ) :
    (fun t ω ↦ (indepStochasticExp hB H t ω) ^ q) ≡ᵐ[P]
      fun t ω ↦ indepStochasticExp hB (fun i s ω' ↦ q * H i s ω') t ω *
        Real.exp ((q * (q - 1) / 2) * multiItoQuadVar H t ω) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).stochasticExp_rpow_indist
      (hc i) (hH i) q] with ω hω t
  simp only [indepStochasticExp_apply, multiItoQuadVar_apply, Finset.mul_sum, Real.exp_sum]
  have hprod_rpow : (∏ i : ι, (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i) t ω) ^ q =
      ∏ i : ι, ((hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i) t ω) ^ q := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow
        ((hB.coord_isFilteredPreBrownianReal a).stochasticExp_nonneg (H a) t ω)
        (Finset.prod_nonneg fun i _ ↦
          (hB.coord_isFilteredPreBrownianReal i).stochasticExp_nonneg (H i) t ω), ih]
  rw [hprod_rpow]
  simp_rw [hω]
  exact Finset.prod_mul_distrib

end IndepStochasticExp

end ProbabilityTheory

/-! ### Multidimensional complex Girsanov exponential and bounded-energy martingale identity -/

namespace ProbabilityTheory

section ComplexGirsanovExp

private lemma isStronglyPredictable_const_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} : IsStronglyPredictable ℱ (1 : ℝ≥0 → Ω → ℝ) :=
  show StronglyMeasurable[ℱ.predictable] (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) from
    stronglyMeasurable_const

/-- Multidimensional complex Girsanov exponential process
`∏ i, exp (I * θ i * (B i t - ∫ s in (0, t], H i s ds) + (1 / 2) * (θ i)^2 * t) * Z i t`. -/
def indepGirsanovComplexExp {ι Ω : Type*} [Fintype ι]
    (B H Z : ι → ℝ≥0 → Ω → ℝ) (θ : ι → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  ∏ i : ι, Complex.exp (Complex.I * θ i *
      ((B i t ω - ∫ s in Ioc 0 t, H i s ω ∂nnvolume : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (θ i) ^ 2 * t) * (Z i t ω : ℂ)

/-- Definitional unfolding lemma for `ProbabilityTheory.indepGirsanovComplexExp`. -/
theorem indepGirsanovComplexExp_def {ι Ω : Type*} [Fintype ι]
    (B H Z : ι → ℝ≥0 → Ω → ℝ) (θ : ι → ℝ) (t : ℝ≥0) :
    indepGirsanovComplexExp B H Z θ t = fun ω ↦ ∏ i : ι, Complex.exp (Complex.I * θ i *
      ((B i t ω - ∫ s in Ioc 0 t, H i s ω ∂nnvolume : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (θ i) ^ 2 * t) * (Z i t ω : ℂ) := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.indepGirsanovComplexExp`. -/
@[simp, grind =] theorem indepGirsanovComplexExp_apply {ι Ω : Type*} [Fintype ι]
    (B H Z : ι → ℝ≥0 → Ω → ℝ) (θ : ι → ℝ) (t : ℝ≥0) (ω : Ω) :
    indepGirsanovComplexExp B H Z θ t ω =
      ∏ i : ι, Complex.exp (Complex.I * θ i *
        ((B i t ω - ∫ s in Ioc 0 t, H i s ω ∂nnvolume : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (θ i) ^ 2 * t) * (Z i t ω : ℂ) := by rfl

/-- Euclidean modulus of `indepGirsanovComplexExp` when all `Z i t ω` are nonnegative. -/
theorem norm_indepGirsanovComplexExp {ι Ω : Type*} [Fintype ι]
    {B H Z : ι → ℝ≥0 → Ω → ℝ} {θ : ι → ℝ} {t : ℝ≥0} {ω : Ω} (hZ : ∀ i, 0 ≤ Z i t ω) :
    ‖indepGirsanovComplexExp B H Z θ t ω‖ =
      Real.exp ((1 / 2) * (∑ i : ι, (θ i) ^ 2) * (t : ℝ)) * ∏ i : ι, Z i t ω := by
  rw [indepGirsanovComplexExp, norm_prod]
  have hfac (i : ι) :
      ‖Complex.exp (Complex.I * θ i *
        ((B i t ω - ∫ s in Ioc 0 t, H i s ω ∂nnvolume : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (θ i) ^ 2 * t) * (Z i t ω : ℂ)‖ =
        Real.exp ((1 / 2) * (θ i) ^ 2 * (t : ℝ)) * Z i t ω := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hZ i)]
    congr 2
    simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, sq]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2; rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- A.e.-strong measurability of `indepGirsanovComplexExp` for locally integrable drifts. -/
theorem indepGirsanovComplexExp_aestronglyMeasurable {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (θ : ι → ℝ) (t : ℝ≥0) :
    AEStronglyMeasurable (indepGirsanovComplexExp B H
      (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ t) P := by
  refine (Finset.stronglyMeasurable_fun_prod Finset.univ fun i _ ↦ ?_).aestronglyMeasurable
  have hI : StronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, H i s ω ∂nnvolume) := by
    have heq : (fun ω ↦ ∫ s in Ioc 0 t, H i s ω ∂nnvolume) =
        itoCovariation (H i) (1 : ℝ≥0 → Ω → ℝ) t := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact ((isStronglyPredictable_itoCovariation (hH i).isStronglyPredictable
      isStronglyPredictable_const_one).stronglyAdapted t).mono (ℱ.le t)
  have hBi_sm : StronglyMeasurable (B i t) :=
    (Measurable.stronglyMeasurable ((hB.coord_isFilteredPreBrownianReal i).adapted t)).mono (ℱ.le t)
  have hZi_sm : StronglyMeasurable
      ((hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i) t) :=
    (((hB.coord_isFilteredPreBrownianReal i).isStronglyPredictable_stochasticExp
      (hH i).isStronglyPredictable).stronglyAdapted t).mono (ℱ.le t)
  have harg : StronglyMeasurable (fun ω ↦ Complex.I * θ i * ((B i t ω -
      ∫ s in Ioc 0 t, H i s ω ∂nnvolume : ℝ) : ℂ) + (1 / 2 : ℂ) * (θ i) ^ 2 * t) :=
    ((Complex.continuous_ofReal.comp_stronglyMeasurable (hBi_sm.sub hI)).const_mul _).add
      stronglyMeasurable_const
  exact (Complex.continuous_exp.comp_stronglyMeasurable harg).mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hZi_sm)

private lemma lintegral_sq_norm_indepGirsanovComplexExp_le {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {t : ℝ≥0} {M : ℝ}
    (hQM : ∀ᵐ ω ∂P, multiItoQuadVar H t ω ≤ M) (θ : ι → ℝ) :
    ∫⁻ ω, ‖indepGirsanovComplexExp B H
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ t ω‖ₑ ^
        (2 : ℝ) ∂P ≤
      ENNReal.ofReal (Real.exp ((∑ i : ι, (θ i) ^ 2) * (t : ℝ) + M)) := by
  have := hB.isProbabilityMeasure
  let Z : ℝ≥0 → Ω → ℝ := indepStochasticExp hB H
  let Z2 : ℝ≥0 → Ω → ℝ := indepStochasticExp hB (fun i s ω ↦ 2 * H i s ω)
  have h2H_loc (i : ι) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ 2 * H i s ω) :=
    (hH i).const_mul 2
  have hsup := hB.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc hH 2 t
  have hZ2_eq : Z2 t =ᵐ[P] fun ω ↦ Real.exp (2 * multiLocalItoIntegral hB H t ω -
      2 ^ 2 / 2 * multiItoQuadVar H t ω) := by
    filter_upwards [(hB.multiLocalItoIntegral_const_mul_indist hc 2 hH).ae_eq_eval t] with ω hω
    dsimp only [Z2]
    rw [indepStochasticExp_eq_exp_multiLocalItoIntegral, hω, multiItoQuadVar_const_mul]
    congr 1; ring
  have hZ2_int : Integrable (Z2 t) P := hsup.1.congr hZ2_eq.symm
  have hZ2_le : ∫ ω, Z2 t ω ∂P ≤ 1 := by
    rw [integral_congr_ae hZ2_eq]; exact hsup.2
  have hZ_sq_ae : (fun ω ↦ (Z t ω) ^ 2) ≤ᵐ[P] fun ω ↦ Z2 t ω * Real.exp M := by
    filter_upwards [(indepStochasticExp_rpow_indist hB hc hH 2).ae_eq_eval t, hQM] with ω hr hq
    rw [← Real.rpow_two, hr]
    change Z2 t ω * Real.exp (2 * (2 - 1) / 2 * multiItoQuadVar H t ω) ≤ Z2 t ω * Real.exp M
    rw [show (2 : ℝ) * (2 - 1) / 2 * multiItoQuadVar H t ω = multiItoQuadVar H t ω by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (indepStochasticExp_nonneg _ _ _ _)
  have haesm_M : AEStronglyMeasurable
      (indepGirsanovComplexExp B H
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ t) P :=
    indepGirsanovComplexExp_aestronglyMeasurable hB hH θ t
  have hnorm_eq (ω : Ω) : ‖indepGirsanovComplexExp B H
      (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ t ω‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp ((∑ i : ι, (θ i) ^ 2) * (t : ℝ)) * (Z t ω) ^ 2) := by
    rw [ENNReal.rpow_two, ← eNorm_pow, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, norm_pow, norm_indepGirsanovComplexExp fun i ↦
        (hB.coord_isFilteredPreBrownianReal i).stochasticExp_nonneg (H i) t ω]
    change ENNReal.ofReal ((Real.exp ((1 / 2) * (∑ i : ι, (θ i) ^ 2) * (t : ℝ)) * Z t ω) ^ 2) = _
    rw [mul_pow, ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) *
      ((1 / 2 : ℝ) * (∑ i : ι, (θ i) ^ 2) * (t : ℝ)) =
      (∑ i : ι, (θ i) ^ 2) * (t : ℝ) by norm_num; ring]
  have hZ_sq_int : Integrable (fun ω ↦ (Z t ω) ^ 2) P :=
    (hZ2_int.mul_const (Real.exp M)).mono'
      ((((isStronglyPredictable_indepStochasticExp hB fun i ↦ (hH i).isStronglyPredictable)
        |>.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable.pow 2)
      (hZ_sq_ae.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  calc ∫⁻ ω, ‖indepGirsanovComplexExp B H
          (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ t ω‖ₑ ^ (2 : ℝ) ∂P
      = ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i : ι, (θ i) ^ 2) * (t : ℝ)) * (Z t ω) ^ 2) ∂P :=
        lintegral_congr hnorm_eq
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((∑ i : ι, (θ i) ^ 2) * (t : ℝ)) *
          (Z2 t ω * Real.exp M)) ∂P :=
        lintegral_mono_ae (hZ_sq_ae.mono fun ω hω ↦
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le))
    _ = ENNReal.ofReal (∫ ω, Real.exp ((∑ i : ι, (θ i) ^ 2) * (t : ℝ)) *
          (Z2 t ω * Real.exp M) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal ((hZ2_int.mul_const _).const_mul _)
          (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (indepStochasticExp_nonneg _ _ _ _) (Real.exp_pos _).le))).symm
    _ ≤ ENNReal.ofReal (Real.exp ((∑ i : ι, (θ i) ^ 2) * (t : ℝ) + M)) := by
        rw [integral_const_mul, integral_mul_const, Real.exp_add]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.exp ((∑ i : ι, (θ i) ^ 2) * (t : ℝ)) * ((∫ ω, Z2 t ω ∂P) * Real.exp M)
            ≤ Real.exp ((∑ i : ι, (θ i) ^ 2) * (t : ℝ)) * (1 * Real.exp M) := by
              gcongr
          _ = Real.exp ((∑ i : ι, (θ i) ^ 2) * (t : ℝ)) * Real.exp M := by rw [one_mul]

private lemma tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hHm_bi : ∀ m, BrownianIntegrable ℱ P (Hm m)) (hH_bi : BrownianIntegrable ℱ P H)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ ∫ s in Ioc 0 t, Hm m s ω ∂nnvolume) atTop
      (fun ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) := by
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ S ↦ by
      rw [show (0 : ℝ) = (0 : ℝ≥0).toReal from rfl,
        Measure.comap_coe_nnreal_restrict_Ioc _ 0 S, ← timeMeasure_def]; exact memLp_const 1⟩
  have hL1_prod : Tendsto (fun m ↦ eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 1
      ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hfin : ((timeMeasure t).prod P) univ ≠ ∞ := measure_ne_top _ _
    have hupper : Tendsto (fun m ↦
        eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P) *
          ((timeMeasure t).prod P univ) ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (ENNReal.Tendsto.mul_const hL2 (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
      fun m ↦ ?_
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (timeMeasure t).prod P) (p := 1)
      (q := 2) (by norm_num) (((hHm_bi m).memLp_timeMeasure t).sub
        (hH_bi.memLp_timeMeasure t)).aestronglyMeasurable
    simpa only [ENNReal.toReal_one, ENNReal.toReal_ofNat] using hle
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_prod (fun _ ↦ bot_le)
      fun m ↦ ?_)
  have hd := ((hHm_bi m).memLp_timeMeasure t).sub (hH_bi.memLp_timeMeasure t)
  have hsm_I (G : ℝ≥0 → Ω → ℝ) (hG : IsStronglyPredictable ℱ G) :
      AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, G s ω ∂nnvolume) P := by
    have heq : (fun ω ↦ ∫ s in Ioc 0 t, G s ω ∂nnvolume) =
        itoCovariation G (1 : ℝ≥0 → Ω → ℝ) t := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (((isStronglyPredictable_itoCovariation hG
      isStronglyPredictable_const_one).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm ((hsm_I (Hm m) (hHm_bi m).isStronglyPredictable).sub
      (hsm_I H hH_bi.isStronglyPredictable)),
    eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable,
    lintegral_prod_symm _ hd.aestronglyMeasurable.eNorm]
  refine lintegral_mono_ae ?_
  filter_upwards [(hHm_bi m).locallyBrownianIntegrable.ae_integrableOn_mul h1_loc,
    hH_bi.locallyBrownianIntegrable.ae_integrableOn_mul h1_loc] with ω h1 h2
  have h1' : IntegrableOn (fun s ↦ Hm m s ω) (Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h1 t
  have h2' : IntegrableOn (fun s ↦ H s ω) (Ioc 0 t) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using h2 t
  rw [Pi.sub_apply, ← integral_sub h1' h2', timeMeasure_def, ← nnvolume_def]
  exact eNorm_integral_le_lintegral_eNorm _

private lemma refined_grid_subinterval_le {n : ℕ} {τ : ℕ → ℝ≥0} {s t : ℝ≥0}
    {k : ℕ} (hkn : k < n)
    (hlt : (if k ≤ n then min (max (τ k) s) t else t) <
      (if k + 1 ≤ n then min (max (τ (k + 1)) s) t else t)) :
    τ k ≤ (if k ≤ n then min (max (τ k) s) t else t) ∧
      (if k + 1 ≤ n then min (max (τ (k + 1)) s) t else t) ≤ τ (k + 1) := by
  have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt hkn
  rw [ite_eq_left hkn.le, ite_eq_left hk1] at hlt ⊢
  have hηk_lt : min (max (τ k) s) t < t := hlt.trans_le (min_le_right _ _)
  have hηk_eq : min (max (τ k) s) t = max (τ k) s :=
    min_eq_left ((min_lt_iff.mp hηk_lt).resolve_right (lt_irrefl t)).le
  refine ⟨by rw [hηk_eq]; exact le_max_left _ _, min_le_of_left_le (max_le le_rfl ?_)⟩
  have hlt' : max (τ k) s < max (τ (k + 1)) s :=
    lt_of_not_ge fun hge ↦ hlt.not_ge (min_le_min_right t hge)
  exact le_of_not_ge fun hge ↦
    hlt'.not_ge (max_le (hge.trans (le_max_right _ _)) (le_max_right _ _))

private lemma singleGirsanovComplexExp_simpleHolding_step_factor {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {K : ℝ} {n : ℕ}
    {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} (hτ_mono : MonotoneOn τ (Set.Iic n))
    (hH_pred : IsStronglyPredictable ℱ (simpleHolding τ n a))
    (hH_bdd : ∀ r ω, |simpleHolding τ n a r ω| ≤ K) (θ : ℝ) {s t : ℝ≥0}
    (k : ℕ) (hk : k < n + 1) (ω : Ω) :
    let H := simpleHolding τ n a
    let Z₀ (u : ℝ≥0) (ω' : Ω) : ℝ :=
      Real.exp (simpleGains τ n a W u ω' - (1 / 2) * itoQuadVar H u ω')
    let η (j : ℕ) : ℝ≥0 := if j ≤ n then min (max (τ j) s) t else t
    let c (j : ℕ) (ω' : Ω) : ℝ := if j < n ∧ τ j ≤ η j then a j ω' else 0
    (Complex.exp (Complex.I * θ *
        ((W (η (k + 1)) ω - ∫ r in Ioc 0 (η (k + 1)), H r ω ∂nnvolume : ℝ) : ℂ) +
        (1 / 2 : ℂ) * θ ^ 2 * (η (k + 1))) * (Z₀ (η (k + 1)) ω : ℂ)) =
      (Complex.exp (Complex.I * θ *
          ((W (η k) ω - ∫ r in Ioc 0 (η k), H r ω ∂nnvolume : ℝ) : ℂ) +
          (1 / 2 : ℂ) * θ ^ 2 * (η k)) * (Z₀ (η k) ω : ℂ)) *
        Complex.exp (((c k ω : ℂ) + Complex.I * θ) * (W (η (k + 1)) ω - W (η k) ω : ℝ) -
          (1 / 2 : ℂ) * ((c k ω : ℂ) + Complex.I * θ) ^ 2 *
            (((η (k + 1) : ℝ) - (η k : ℝ) : ℝ) : ℂ)) := by
  intro H Z₀ η c
  have hη_mono : MonotoneOn η (Set.Iic (n + 1)) := fun i hi j hj hij ↦ by
    dsimp only [η]
    split_ifs with hi' hj'
    · exact min_le_min_right t (max_le_max_right s (hτ_mono hi' hj' hij))
    · exact min_le_right _ _
    · omega
    · exact le_rfl
  have hle : η k ≤ η (k + 1) := hη_mono (Nat.le_of_lt hk) hk (Nat.le_succ k)
  rcases eq_or_lt_of_le hle with heq | hlt
  · simp [heq]
  have hH_on (r : ℝ≥0) (hr : r ∈ Ioc (η k) (η (k + 1))) : H r ω = c k ω := by
    by_cases hkn : k < n
    · obtain ⟨hτk_le, hηk1_le⟩ := refined_grid_subinterval_le hkn hlt
      have hr_mem : r ∈ Ioc (τ k) (τ (k + 1)) := ⟨hτk_le.trans_lt hr.1, hr.2.trans hηk1_le⟩
      have hck : c k ω = a k ω := by dsimp only [c]; exact ite_eq_left ⟨hkn, hτk_le⟩
      rw [hck]; dsimp only [H]; exact simpleHolding_of_mem_Ioc hτ_mono hkn hr_mem ω
    · have hkn_eq : k = n := by omega
      have hck : c k ω = 0 := by simp [c, hkn]
      have hτn_lt : τ n < r := by
        have h1 := hr.1; dsimp only [η] at h1
        rw [hkn_eq, ite_eq_left le_rfl, min_lt_iff] at h1
        have h2 := hr.2; dsimp only [η] at h2; rw [hkn_eq, ite_eq_right (by omega)] at h2
        exact (le_max_left _ _).trans_lt (h1.resolve_right (not_lt_of_ge h2))
      rw [hck]; dsimp only [H]; rw [simpleHolding_def]
      exact sum_eq_zero fun j hj ↦ indicator_of_notMem (fun (hrj : r ∈ Ioc (τ j) (τ (j + 1))) ↦
        not_lt_of_ge (hrj.2.trans (hτ_mono (mem_range.mp hj) (Set.mem_Iic.mpr le_rfl)
          (mem_range.mp hj))) hτn_lt) _
  have hH_int (u : ℝ≥0) : IntegrableOn (fun r ↦ H r ω) (Ioc 0 u) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      ((((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) K
      (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hH_bdd r ω)
  have hH_sq_int (u : ℝ≥0) : IntegrableOn (fun r ↦ (H r ω) ^ 2) (Ioc 0 u) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      (((((hH_pred.pow 2).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) (K ^ 2)
      (.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hH_bdd r ω) 2)
  have hdrift : (∫ r in Ioc 0 (η (k + 1)), H r ω ∂nnvolume) -
      (∫ r in Ioc 0 (η k), H r ω ∂nnvolume) = c k ω * ((η (k + 1) : ℝ) - (η k : ℝ)) := by
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := η k)) hle,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hH_int (η k))
        ((hH_int (η (k + 1))).mono_set (Ioc_subset_Ioc_left (zero_le (a := η k)))),
      add_sub_cancel_left, setIntegral_congr_fun measurableSet_Ioc hH_on, setIntegral_const,
      smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hle, mul_comm]
  have hqv : itoQuadVar H (η (k + 1)) ω - itoQuadVar H (η k) ω =
      (c k ω) ^ 2 * ((η (k + 1) : ℝ) - (η k : ℝ)) := by
    rw [itoQuadVar_apply, itoQuadVar_apply, ← Ioc_union_Ioc_eq_Ioc (zero_le (a := η k)) hle,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hH_sq_int (η k))
        ((hH_sq_int (η (k + 1))).mono_set (Ioc_subset_Ioc_left (zero_le (a := η k)))),
      add_sub_cancel_left,
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [hH_on r hr],
      setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub hle, mul_comm]
  have hsg : simpleGains τ n a W (η (k + 1)) ω - simpleGains τ n a W (η k) ω =
      c k ω * (W (η (k + 1)) ω - W (η k) ω) := by
    rw [simpleGains_def, simpleGains_def, ← sum_sub_distrib]
    by_cases hkn : k < n
    · obtain ⟨hτk_le, hηk1_le⟩ := refined_grid_subinterval_le hkn hlt
      rw [sum_eq_single k (fun j hj hjk ↦ ?_) (fun h ↦ absurd (mem_range.mpr hkn) h)]
      · have hck : c k ω = a k ω := by dsimp only [c]; exact ite_eq_left ⟨hkn, hτk_le⟩
        rw [hck, min_eq_right hηk1_le, min_eq_left (hτk_le.trans hle),
          min_eq_right (hle.trans hηk1_le), min_eq_left hτk_le]; ring
      · have hj_lt : j < n := mem_range.mp hj
        rcases lt_or_gt_of_ne hjk with hlt' | hgt'
        · have hj1 : τ (j + 1) ≤ η k := (hτ_mono hj_lt (Nat.le_of_lt hkn) hlt').trans hτk_le
          have hj0 : τ j ≤ η k := (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j)).trans hj1
          rw [min_eq_left (hj1.trans hle), min_eq_left (hj0.trans hle),
            min_eq_left hj1, min_eq_left hj0, sub_self]
        · have hj0 : η (k + 1) ≤ τ j := hηk1_le.trans (hτ_mono hkn (Nat.le_of_lt hj_lt) hgt')
          have hj1 : η (k + 1) ≤ τ (j + 1) :=
            hj0.trans (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j))
          rw [min_eq_right hj1, min_eq_right hj0, min_eq_right (hle.trans hj1),
            min_eq_right (hle.trans hj0), sub_self, sub_self, mul_zero, sub_self]
    · have hkn_eq : k = n := by omega
      have hck : c k ω = 0 := by simp [c, hkn]
      have hτn_lt : τ n ≤ η k := by
        have h1 := hlt; dsimp only [η] at h1
        rw [hkn_eq, ite_eq_left le_rfl, ite_eq_right (by omega), min_lt_iff] at h1
        have h2 := h1.resolve_right (lt_irrefl t)
        dsimp only [η]; rw [hkn_eq, ite_eq_left le_rfl, min_eq_left h2.le]
        exact le_max_left _ _
      rw [hck, zero_mul]
      refine sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      have hj1 : τ (j + 1) ≤ η k :=
        (hτ_mono hj_lt (Set.mem_Iic.mpr le_rfl) hj_lt).trans hτn_lt
      have hj0 : τ j ≤ η k := (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j)).trans hj1
      rw [min_eq_left (hj1.trans hle), min_eq_left (hj0.trans hle),
        min_eq_left hj1, min_eq_left hj0, sub_self]
  dsimp only [Z₀]
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    mul_assoc, ← Complex.exp_add]
  congr 1
  have hdrift_c : ((∫ r in Ioc 0 (η (k + 1)), H r ω ∂nnvolume : ℝ) : ℂ) =
      (∫ r in Ioc 0 (η k), H r ω ∂nnvolume : ℝ) +
        (c k ω : ℂ) * (((η (k + 1) : ℝ) - (η k : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast eq_add_of_sub_eq' hdrift
  have hqv_c : (itoQuadVar H (η (k + 1)) ω : ℂ) =
      (itoQuadVar H (η k) ω : ℂ) +
        (c k ω : ℂ) ^ 2 * (((η (k + 1) : ℝ) - (η k : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast eq_add_of_sub_eq' hqv
  have hsg_c : (simpleGains τ n a W (η (k + 1)) ω : ℂ) =
      (simpleGains τ n a W (η k) ω : ℂ) +
        (c k ω : ℂ) * ((W (η (k + 1)) ω - W (η k) ω : ℝ) : ℂ) := by
    exact_mod_cast eq_add_of_sub_eq' hsg
  push_cast
  rw [hdrift_c, hqv_c, hsg_c]
  push_cast
  linear_combination (1 / 2 : ℂ) * (θ : ℂ) ^ 2 * ((η (k + 1) : ℝ) - (η k : ℝ)) * Complex.I_sq

private lemma stronglyMeasurable_singleGirsanovComplexExp_simpleGains {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {n : ℕ} {τ : ℕ → ℝ≥0}
    {a : ℕ → Ω → ℝ} (hW_sm : StronglyAdapted ℱ W) (hτ_mono : MonotoneOn τ (Set.Iic n))
    (ha_sm : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (hH_pred : IsStronglyPredictable ℱ (simpleHolding τ n a)) (θ : ℝ) (u : ℝ≥0) :
    StronglyMeasurable[ℱ u] (fun ω ↦ Complex.exp (Complex.I * θ *
        ((W u ω - ∫ r in Ioc 0 u, simpleHolding τ n a r ω ∂nnvolume : ℝ) : ℂ) +
        (1 / 2 : ℂ) * θ ^ 2 * u) *
      (Real.exp (simpleGains τ n a W u ω -
        (1 / 2) * itoQuadVar (simpleHolding τ n a) u ω) : ℂ)) := by
  let H := simpleHolding τ n a
  have hI : StronglyMeasurable[ℱ u] (fun ω ↦ ∫ r in Ioc 0 u, H r ω ∂nnvolume) := by
    have heq : (fun ω ↦ ∫ r in Ioc 0 u, H r ω ∂nnvolume) =
        itoCovariation H (1 : ℝ≥0 → Ω → ℝ) u := by ext ω; simp [itoCovariation_apply]
    rw [heq]
    exact (isStronglyPredictable_itoCovariation hH_pred
      isStronglyPredictable_const_one).stronglyAdapted u
  have hsg : StronglyMeasurable[ℱ u] (simpleGains τ n a W u) := by
    have heq : simpleGains τ n a W u = fun ω ↦ ∑ j ∈ range n,
        a j ω * (W (min (τ (j + 1)) u) ω - W (min (τ j) u) ω) := by
      ext ω; exact simpleGains_def τ n a W u ω
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
    have hj_lt : j < n := mem_range.mp hj
    by_cases hle : τ j ≤ u
    · exact ((ha_sm j hj_lt).mono (ℱ.mono hle)).mul
        (((hW_sm _).mono (ℱ.mono (min_le_right _ _))).sub
          ((hW_sm _).mono (ℱ.mono (min_le_right _ _))))
    · have hgt : u ≤ τ j := (lt_of_not_ge hle).le
      have hgt1 : u ≤ τ (j + 1) :=
        hgt.trans (hτ_mono (Nat.le_of_lt hj_lt) hj_lt (Nat.le_succ j))
      have h0 : (fun ω ↦ a j ω * (W (min (τ (j + 1)) u) ω - W (min (τ j) u) ω)) = 0 := by
        ext ω; rw [min_eq_right hgt1, min_eq_right hgt, sub_self, mul_zero]; rfl
      rw [h0]; exact stronglyMeasurable_const
  have hZ₀ : StronglyMeasurable[ℱ u]
      (fun ω ↦ Real.exp (simpleGains τ n a W u ω - (1 / 2) * itoQuadVar H u ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (hsg.sub (((isStronglyPredictable_itoQuadVar hH_pred).stronglyAdapted u).const_mul _))
  have harg : StronglyMeasurable[ℱ u] (fun ω ↦ Complex.I * θ *
      ((W u ω - ∫ r in Ioc 0 u, H r ω ∂nnvolume : ℝ) : ℂ) + (1 / 2 : ℂ) * θ ^ 2 * u) :=
    ((Complex.continuous_ofReal.comp_stronglyMeasurable ((hW_sm u).sub hI)).const_mul _).add
      stronglyMeasurable_const
  exact (Complex.continuous_exp.comp_stronglyMeasurable harg).mul
    (Complex.continuous_ofReal.comp_stronglyMeasurable hZ₀)

private lemma setIntegral_indepGirsanovComplexExp_commonGrid {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) {K : ℝ} (hK : 0 ≤ K) {n : ℕ}
    {ρ : ℕ → ℝ≥0} (hρ0 : ρ 0 = 0) (hρ_mono : Monotone ρ) {b : ι → ℕ → Ω → ℝ}
    (hb_sm : ∀ i j, j < n → StronglyMeasurable[ℱ (ρ j)] (b i j))
    (hb_bdd : ∀ i j ω, j < n → |b i j ω| ≤ K) (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let Hm (i : ι) := simpleHolding ρ n (b i)
    ∫ ω in A, indepGirsanovComplexExp B Hm
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (Hm i)) θ t ω ∂P =
      ∫ ω in A, indepGirsanovComplexExp B Hm
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (Hm i)) θ s ω ∂P := by
  classical
  intro Hm
  have := hB.isProbabilityMeasure
  let hW (i : ι) := hB.coord_isFilteredPreBrownianReal i
  have hb_L2 (i : ι) (j : ℕ) (hj : j < n) : MemLp (b i j) 2 P :=
    MemLp.of_bound ((hb_sm i j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hb_bdd i j ω hj)
  have hHm_bi (i : ι) : BrownianIntegrable ℱ P (Hm i) :=
    brownianIntegrable_simpleHolding (hb_sm i) (hb_L2 i)
  have hHm_bdd (i : ι) (r : ℝ≥0) (ω : Ω) : |Hm i r ω| ≤ K := by
    by_cases hex : ∃ j ∈ range n, r ∈ Ioc (ρ j) (ρ (j + 1))
    · obtain ⟨j, hj, hrj⟩ := hex
      dsimp only [Hm]
      rw [simpleHolding_of_mem_Ioc (hρ_mono.monotoneOn _) (mem_range.mp hj) hrj ω]
      exact hb_bdd i j ω (mem_range.mp hj)
    · rw [show Hm i r ω = 0 by
        dsimp only [Hm]; rw [simpleHolding_def]
        exact sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hrj ↦ hex ⟨j, hj, hrj⟩) _,
        abs_zero]; exact hK
  let Zm (i : ι) (u : ℝ≥0) (ω : Ω) : ℝ :=
    Real.exp (simpleGains ρ n (b i) (B i) u ω - (1 / 2) * itoQuadVar (Hm i) u ω)
  let M₀ (u : ℝ≥0) (ω : Ω) : ℂ := indepGirsanovComplexExp B Hm Zm θ u ω
  have hZ_eq : ∀ᵐ ω ∂P, ∀ (i : ι) (u : ℝ≥0), (hW i).stochasticExp (Hm i) u ω = Zm i u ω := by
    rw [ae_all_iff]; intro i
    have h1 := ((hW i).localItoIntegral_eq_itoIntegral_indist (hc i) (hHm_bi i)).trans
      ((hW i).itoIntegral_simpleHolding_indist (hc i) (hρ_mono.monotoneOn _) (hb_sm i)
        (hb_L2 i))
    filter_upwards [h1] with ω hω u; dsimp only [Zm]; rw [(hW i).stochasticExp_apply, hω u]
  have hM_congr (u : ℝ≥0) :
      ∫ ω in A, indepGirsanovComplexExp B Hm
          (fun i ↦ (hW i).stochasticExp (Hm i)) θ u ω ∂P =
        ∫ ω in A, M₀ u ω ∂P :=
    setIntegral_congr_ae (ℱ.le s A hA) (hZ_eq.mono fun ω hω _ ↦ by
      dsimp only [M₀, indepGirsanovComplexExp]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hω i u])
  rw [hM_congr t, hM_congr s]
  let η (j : ℕ) : ℝ≥0 := if j ≤ n then min (max (ρ j) s) t else t
  have hη_zero : η 0 = s := by simp [η, hρ0, hst]
  have hη_last : η (n + 1) = t := by simp [η]
  have hη_mono : MonotoneOn η (Set.Iic (n + 1)) := fun i hi j hj hij ↦ by
    dsimp only [η]
    split_ifs with hi' hj'
    · exact min_le_min_right t (max_le_max_right s (hρ_mono hij))
    · exact min_le_right _ _
    · omega
    · exact le_rfl
  let c (i : ι) (j : ℕ) (ω : Ω) : ℝ := if j < n ∧ ρ j ≤ η j then b i j ω else 0
  have hc_sm (i : ι) (j : ℕ) : StronglyMeasurable[ℱ (η j)] (c i j) := by
    by_cases hj : j < n ∧ ρ j ≤ η j
    · have : c i j = b i j := by ext ω; simp [c, hj]
      rw [this]; exact (hb_sm i j hj.1).mono (ℱ.mono hj.2)
    · have : c i j = 0 := by ext ω; simp [c, hj]
      rw [this]; exact stronglyMeasurable_const
  have hc_bdd (i : ι) (j : ℕ) (ω : Ω) : |c i j ω| ≤ K := by
    dsimp only [c]; split_ifs with hj
    · exact hb_bdd i j ω hj.1
    · simpa only [abs_zero] using hK
  have hM₀_sm (u : ℝ≥0) : StronglyMeasurable[ℱ u] (M₀ u) :=
    Finset.stronglyMeasurable_fun_prod _ fun i _ ↦
      stronglyMeasurable_singleGirsanovComplexExp_simpleGains
        (fun r ↦ ((hW i).adapted r).stronglyMeasurable)
        (hρ_mono.monotoneOn _) (hb_sm i) (hHm_bi i).isStronglyPredictable (θ i) u
  have hM₀_int (u : ℝ≥0) : Integrable (M₀ u) P := by
    have hqv : ∀ᵐ ω ∂P, multiItoQuadVar Hm u ω ≤ (Fintype.card ι : ℝ) * (K ^ 2 * (u : ℝ)) :=
      .of_forall fun ω ↦ by
        rw [multiItoQuadVar_apply]
        calc ∑ i : ι, itoQuadVar (Hm i) u ω
            ≤ ∑ _i : ι, K ^ 2 * (u : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              rw [itoQuadVar_apply]
              calc ∫ r in Ioc 0 u, (Hm i r ω) ^ 2 ∂nnvolume
                  ≤ ∫ _ in Ioc 0 u, K ^ 2 ∂nnvolume :=
                    setIntegral_mono_on
                      (IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
                        ((((((hHm_bi i).isStronglyPredictable.pow 2).mono
                          ℱ.predictable_le_prod).measurable.comp
                          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) (K ^ 2)
                        (.of_forall fun r ↦ by
                          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                          exact pow_le_pow_left₀ (abs_nonneg _) (hHm_bdd i r ω) 2))
                      (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                      measurableSet_Ioc fun r _ ↦ by
                        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHm_bdd i r ω) 2
                _ = K ^ 2 * (u : ℝ) := by
                    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
                      tsub_zero, ENNReal.coe_toReal, mul_comm]
          _ = (Fintype.card ι : ℝ) * (K ^ 2 * (u : ℝ)) := by simp
    have hL2 := lintegral_sq_norm_indepGirsanovComplexExp_le hB hc
      (fun i ↦ (hHm_bi i).locallyBrownianIntegrable) hqv θ
    have hmem : MemLp (indepGirsanovComplexExp B Hm
        (fun i ↦ (hW i).stochasticExp (Hm i)) θ u) 2 P := by
      rw [memLp_iff_eLpNorm_of_ne_zero (OfNat.ofNat_ne_zero 2),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
        ENNReal.ofNat_ne_top (indepGirsanovComplexExp_aestronglyMeasurable hB
          (fun i ↦ (hHm_bi i).locallyBrownianIntegrable) θ u),
        ENNReal.toReal_ofNat]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (lt_of_le_of_lt hL2 ENNReal.ofReal_lt_top).ne
    exact (hmem.integrable one_le_two).congr (hZ_eq.mono fun ω hω ↦ by
      dsimp only [M₀, indepGirsanovComplexExp]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hω i u])
  have hstep (j : ℕ) (hj : j < n + 1) :
      ∫ ω in A, M₀ (η (j + 1)) ω ∂P = ∫ ω in A, M₀ (η j) ω ∂P := by
    have hle : η j ≤ η (j + 1) := hη_mono (Nat.le_of_lt hj) hj (Nat.le_succ j)
    have hA_j : MeasurableSet[ℱ (η j)] A :=
      ℱ.mono (hη_zero ▸ hη_mono (Nat.zero_le _) (Nat.le_of_lt hj) (Nat.zero_le j)) A hA
    let Δt : ℝ≥0 := η (j + 1) - η j
    let ΔB (ω : Ω) (i : ι) : ℝ := B i (η (j + 1)) ω - B i (η j) ω
    have hΔB_m : Measurable ΔB := Measurable.of_eval fun i ↦
      (((hW i).adapted (η (j + 1))).mono (ℱ.le _) le_rfl).sub
        (((hW i).adapted (η j)).mono (ℱ.le _) le_rfl)
    let expFac (i : ι) (ω : Ω) : ℂ := Complex.exp (((c i j ω : ℂ) + Complex.I * θ i) *
      (ΔB ω i : ℂ) - (1 / 2 : ℂ) * ((c i j ω : ℂ) + Complex.I * θ i) ^ 2 * (Δt : ℂ))
    have hM_step (ω : Ω) : M₀ (η (j + 1)) ω = M₀ (η j) ω * ∏ i : ι, expFac i ω := by
      dsimp only [M₀, indepGirsanovComplexExp]
      have hfac (i : ι) :
          Complex.exp (Complex.I * θ i *
              ((B i (η (j + 1)) ω - ∫ r in Ioc 0 (η (j + 1)), Hm i r ω ∂nnvolume : ℝ) : ℂ) +
              (1 / 2 : ℂ) * (θ i) ^ 2 * (η (j + 1))) * (Zm i (η (j + 1)) ω : ℂ) =
            (Complex.exp (Complex.I * θ i *
              ((B i (η j) ω - ∫ r in Ioc 0 (η j), Hm i r ω ∂nnvolume : ℝ) : ℂ) +
              (1 / 2 : ℂ) * (θ i) ^ 2 * (η j)) * (Zm i (η j) ω : ℂ)) * expFac i ω := by
        simpa only [expFac, ΔB, Δt, NNReal.coe_sub hle] using
          singleGirsanovComplexExp_simpleHolding_step_factor (W := B i)
            (hρ_mono.monotoneOn _) (hHm_bi i).isStronglyPredictable (hHm_bdd i) (θ i) j hj ω
      simp_rw [hfac, Finset.prod_mul_distrib]
    let X₀ (ω : Ω) : ℂ := A.indicator (M₀ (η j)) ω
    have hX₀_sm : StronglyMeasurable[ℱ (η j)] X₀ := (hM₀_sm (η j)).indicator hA_j
    have hX₀_int : Integrable X₀ P := (hM₀_int (η j)).indicator (ℱ.le _ A hA_j)
    let f : (ℂ × (ι → ℝ)) × (ι → ℝ) → ℂ := fun ((y, cval), dW) ↦
      y * ∏ i : ι, Complex.exp (((cval i : ℂ) + Complex.I * θ i) * (dW i : ℂ) -
        (1 / 2 : ℂ) * ((cval i : ℂ) + Complex.I * θ i) ^ 2 * (Δt : ℂ))
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    have hXc_m : Measurable[ℱ (η j)] (fun ω ↦ (X₀ ω, fun i ↦ c i j ω)) := by
      have hc_pi : Measurable[ℱ (η j)] (fun ω i ↦ c i j ω) :=
        (@measurable_pi_iff Ω ι (fun _ ↦ ℝ) (ℱ (η j)) _ _).mpr
          fun i ↦ (hc_sm i j).measurable
      exact hX₀_sm.measurable.prodMk hc_pi
    have hcomp_eq : (fun ω ↦ f ((X₀ ω, fun i ↦ c i j ω), ΔB ω)) =
        fun ω ↦ X₀ ω * ∏ i : ι, expFac i ω := rfl
    have hint_prod : Integrable (fun ω ↦ X₀ ω * ∏ i : ι, expFac i ω) P := by
      let Bnd (i : ι) (ω : Ω) : ℝ :=
        Real.exp (K * |ΔB ω i| + (1 / 2) * (θ i) ^ 2 * (Δt : ℝ))
      have hBnd_ind : iIndepFun Bnd P :=
        (hB.2.2.2 hle).1.comp (fun i x ↦ Real.exp (K * |x| + (1 / 2) * (θ i) ^ 2 * (Δt : ℝ)))
          fun i ↦ (Real.continuous_exp.comp
            ((continuous_const.mul continuous_abs).add continuous_const)).measurable
      have hBnd_int (i : ι) : Integrable (Bnd i) P := by
        have hlaw := (hW i).hasLaw_sub_of_le hle
        have habs : Integrable (fun ω ↦ Real.exp (K * |ΔB ω i|)) P :=
          integrable_exp_mul_abs (hlaw.integrable_comp (integrable_exp_mul_gaussianReal K))
            (hlaw.integrable_comp (integrable_exp_mul_gaussianReal (-K)))
        refine (habs.mul_const (Real.exp ((1 / 2) * (θ i) ^ 2 * (Δt : ℝ)))).congr
          (.of_forall fun ω ↦ ?_)
        dsimp only [Bnd]; rw [Real.exp_add]
      have hBnd_prod_int : Integrable (fun ω ↦ ∏ i : ι, Bnd i ω) P := by
        classical
        have hsub (S : Finset ι) : Integrable (fun ω ↦ ∏ i ∈ S, Bnd i ω) P := by
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ihS =>
            simp_rw [Finset.prod_insert ha]
            have hpf : (∏ j ∈ S, Bnd j) = fun ω ↦ ∏ i ∈ S, Bnd i ω := by
              ext ω; simp [Finset.prod_apply]
            exact (hpf ▸ (iIndepFun.indepFun_finsetProd_of_notMem₀ hBnd_ind
              (fun i ↦ (hBnd_int i).aemeasurable) ha).symm).integrable_mul (hBnd_int a) ihS
        exact hsub Finset.univ
      have hind_X : IndepFun (fun ω ↦ ‖X₀ ω‖) (fun ω ↦ ∏ i : ι, Bnd i ω) P := by
        have hm_g : Measurable (fun y : ι → ℝ ↦
            ∏ i : ι, Real.exp (K * |y i| + (1 / 2) * (θ i) ^ 2 * (Δt : ℝ))) :=
          Finset.measurable_prod _ fun i _ ↦ (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_abs.comp (continuous_apply i))).add
              continuous_const)).measurable
        have h1 : Indep (MeasurableSpace.comap
            ((fun y : ι → ℝ ↦ ∏ i : ι, Real.exp (K * |y i| + (1 / 2) * (θ i) ^ 2 * (Δt : ℝ))) ∘
              ΔB) inferInstance) (ℱ (η j)) P :=
          indep_of_indep_of_le_left (hB.2.2.2 hle).2
            (by rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hm_g.comap_le)
        exact (IndepFun_iff_Indep _ _ P).mpr
          (indep_of_indep_of_le_right h1 hX₀_sm.norm.measurable.comap_le).symm
      have haesm : AEStronglyMeasurable (fun ω ↦ X₀ ω * ∏ i : ι, expFac i ω) P := by
        rw [← hcomp_eq]
        exact (hf_cont.measurable.comp
          ((hXc_m.mono (ℱ.le _) le_rfl).prodMk hΔB_m)).aestronglyMeasurable
      refine (hind_X.integrable_mul hX₀_int.norm hBnd_prod_int).mono' haesm (.of_forall fun ω ↦ ?_)
      rw [Pi.mul_apply, norm_mul, norm_prod]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      gcongr with i
      dsimp only [expFac, Bnd]
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (((c i j ω : ℂ) + Complex.I * θ i) * (ΔB ω i : ℂ) -
          (1 / 2 : ℂ) * ((c i j ω : ℂ) + Complex.I * θ i) ^ 2 * (Δt : ℂ)).re =
          c i j ω * ΔB ω i - (1 / 2) * ((c i j ω) ^ 2 - (θ i) ^ 2) * (Δt : ℝ) := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im, sq]
        ring
      rw [hre]
      have h1 : c i j ω * ΔB ω i ≤ K * |ΔB ω i| := (le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc_bdd i j ω) (abs_nonneg _))
      linarith [show (0 : ℝ) ≤ (1 / 2) * (c i j ω) ^ 2 * (Δt : ℝ) by positivity]
    have hce := condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le (η j)) hXc_m hΔB_m
      (hB.2.2.2 hle).2 hf_cont.stronglyMeasurable (hcomp_eq ▸ hint_prod)
    have hcond_eq : P[fun ω ↦ X₀ ω * ∏ i : ι, expFac i ω | ℱ (η j)] =ᵐ[P] X₀ := by
      rw [← hcomp_eq]; refine hce.trans (.of_forall fun ω ↦ ?_)
      dsimp only
      have hf_y : Continuous fun y : ι → ℝ ↦ f ((X₀ ω, fun i ↦ c i j ω), y) := by
        change Continuous (f ∘ fun y : ι → ℝ ↦ ((X₀ ω, fun i ↦ c i j ω), y))
        exact hf_cont.comp (continuous_const.prodMk continuous_id)
      have hmap : ∫ y, f ((X₀ ω, fun i ↦ c i j ω), y) ∂(P.map ΔB) =
          ∫ ω', f ((X₀ ω, fun i ↦ c i j ω), ΔB ω') ∂P :=
        integral_map hΔB_m.aemeasurable hf_y.aestronglyMeasurable
      rw [hmap]
      let c₀ : ι → ℝ := fun i ↦ c i j ω
      let g (i : ι) (dW : ℝ) : ℂ := Complex.exp (((c₀ i : ℂ) + Complex.I * θ i) * (dW : ℂ) -
        (1 / 2 : ℂ) * ((c₀ i : ℂ) + Complex.I * θ i) ^ 2 * (Δt : ℂ))
      have hsplit : (fun ω' ↦ f ((X₀ ω, c₀), ΔB ω')) =
          fun ω' ↦ X₀ ω * ∏ i : ι, g i (ΔB ω' i) := rfl
      rw [hsplit, integral_const_mul, (hB.2.2.2 hle).1.integral_fun_prod_comp
        (fun i ↦ ((measurable_pi_apply i).comp hΔB_m).aemeasurable)
        (fun i ↦ (by fun_prop : Continuous (g i)).aestronglyMeasurable)]
      have hfac1 (i : ι) : ∫ ω', g i (ΔB ω' i) ∂P = 1 := by
        have hlaw := (hW i).hasLaw_sub_of_le hle
        have hm_sub : Measurable (B i (η (j + 1)) - B i (η j)) :=
          (((hW i).adapted _).mono (ℱ.le _) le_rfl).sub
            (((hW i).adapted _).mono (ℱ.le _) le_rfl)
        rw [show (fun ω' ↦ g i (ΔB ω' i)) = fun ω' ↦ g i ((B i (η (j + 1)) - B i (η j)) ω')
            from rfl,
          ← integral_map hm_sub.aemeasurable
            (by fun_prop : Continuous (g i)).aestronglyMeasurable,
          hlaw.map_eq]
        let z : ℂ := (c₀ i : ℂ) + Complex.I * θ i
        have hpull : (fun dW : ℝ ↦ g i dW) = fun dW : ℝ ↦
            Complex.exp (-(1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ)) * Complex.exp (z * (dW : ℂ)) := by
          ext dW; dsimp only [g, z]; rw [← Complex.exp_add]; congr 1; ring
        rw [hpull, integral_const_mul]
        have hmgf : ∫ dW : ℝ, Complex.exp (z * (dW : ℂ)) ∂gaussianReal 0 Δt =
            Complex.exp ((1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ)) := by
          have h := complexMGF_id_gaussianReal (μ := 0) (v := Δt) z
          simp only [complexMGF, id_eq, Complex.ofReal_zero, mul_zero, zero_add] at h
          rw [h]; congr 1; simp only [Δt]; ring
        rw [hmgf, ← Complex.exp_add, show -(1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ) +
          (1 / 2 : ℂ) * z ^ 2 * (Δt : ℂ) = 0 by ring, Complex.exp_zero]
      rw [Finset.prod_congr rfl fun i _ ↦ hfac1 i, Finset.prod_const_one, mul_one]
    have hA_fin : (fun ω ↦ A.indicator (M₀ (η (j + 1))) ω) =
        fun ω ↦ X₀ ω * ∏ i : ι, expFac i ω := by
      ext ω; by_cases hω : ω ∈ A <;> simp [X₀, hω, hM_step]
    rw [← integral_indicator (ℱ.le _ A hA_j), ← integral_indicator (ℱ.le s A hA), hA_fin]
    calc ∫ ω, X₀ ω * ∏ i : ι, expFac i ω ∂P
        = ∫ ω, P[fun ω' ↦ X₀ ω' * ∏ i : ι, expFac i ω' | ℱ (η j)] ω ∂P :=
          (integral_condExp (ℱ.le (η j))).symm
      _ = ∫ ω, X₀ ω ∂P := integral_congr_ae hcond_eq
  have hind (m : ℕ) (hm : m ≤ n + 1) : ∫ ω in A, M₀ (η m) ω ∂P = ∫ ω in A, M₀ s ω ∂P := by
    induction m with
    | zero => rw [hη_zero]
    | succ m ih => rw [hstep m hm, ih (Nat.le_of_succ_le hm)]
  simpa only [hη_last] using hind (n + 1) le_rfl

private lemma exists_seq_tendsto_ae_commonGrid' {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {I Q D : ι → ℝ≥0 → ℕ → Ω → ℝ} {Ilim Qlim Dlim : ι → ℝ≥0 → Ω → ℝ}
    {s t : ℝ≥0}
    (hI : ∀ i, ∀ u ∈ ({s, t} : Finset ℝ≥0), TendstoInMeasure P (fun m ↦ I i u m) atTop (Ilim i u))
    (hQ : ∀ i, ∀ u ∈ ({s, t} : Finset ℝ≥0), TendstoInMeasure P (fun m ↦ Q i u m) atTop (Qlim i u))
    (hD : ∀ i, ∀ u ∈ ({s, t} : Finset ℝ≥0), TendstoInMeasure P (fun m ↦ D i u m) atTop (Dlim i u)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∀ i, ∀ u ∈ ({s, t} : Finset ℝ≥0),
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ I i u (ψ n) ω) atTop (𝓝 (Ilim i u ω))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ Q i u (ψ n) ω) atTop (𝓝 (Qlim i u ω))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ D i u (ψ n) ω) atTop (𝓝 (Dlim i u ω)))) := by
  classical
  cases nonempty_fintype ι
  have hfin (S : Finset (ι × ℝ≥0)) (hS : ∀ p ∈ S, p.2 ∈ ({s, t} : Finset ℝ≥0)) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ p ∈ S,
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ I p.1 p.2 (ψ n) ω) atTop (𝓝 (Ilim p.1 p.2 ω))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ Q p.1 p.2 (ψ n) ω) atTop (𝓝 (Qlim p.1 p.2 ω))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n ↦ D p.1 p.2 (ψ n) ω) atTop (𝓝 (Dlim p.1 p.2 ω))) := by
    induction S using Finset.induction with
    | empty => exact ⟨id, strictMono_id, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert p S hp ih =>
      obtain ⟨ψ₀, hψ₀, hS₀⟩ := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      have hp2 : p.2 ∈ ({s, t} : Finset ℝ≥0) := hS p (Finset.mem_insert_self p S)
      obtain ⟨φ₁, hφ₁, hI'⟩ := ((hI p.1 p.2 hp2).comp hψ₀.tendsto_atTop).exists_seq_tendsto_ae
      obtain ⟨φ₂, hφ₂, hQ'⟩ :=
        (((hQ p.1 p.2 hp2).comp hψ₀.tendsto_atTop).comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
      obtain ⟨φ₃, hφ₃, hD'⟩ :=
        ((((hD p.1 p.2 hp2).comp hψ₀.tendsto_atTop).comp hφ₁.tendsto_atTop).comp
          hφ₂.tendsto_atTop).exists_seq_tendsto_ae
      let φ := φ₁ ∘ φ₂ ∘ φ₃
      have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
      refine ⟨ψ₀ ∘ φ, hψ₀.comp hφ, fun q hq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · refine ⟨hI'.mono fun _ h ↦ h.comp (hφ₂.comp hφ₃).tendsto_atTop,
          hQ'.mono fun _ h ↦ h.comp hφ₃.tendsto_atTop, hD'⟩
      · obtain ⟨h1, h2, h3⟩ := hS₀ q hqS
        exact ⟨h1.mono fun _ h ↦ h.comp hφ.tendsto_atTop,
          h2.mono fun _ h ↦ h.comp hφ.tendsto_atTop,
          h3.mono fun _ h ↦ h.comp hφ.tendsto_atTop⟩
  obtain ⟨ψ, hψ, hres⟩ :=
    hfin ((Finset.univ : Finset ι).product ({s, t} : Finset ℝ≥0)) fun p hp ↦
      (Finset.mem_product.mp hp).2
  exact ⟨ψ, hψ, fun i u hu ↦ hres (i, u) (Finset.mem_product.mpr ⟨Finset.mem_univ i, hu⟩)⟩

private lemma setIntegral_indepGirsanovComplexExp_transfer {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Hm : ℕ → ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ} (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {M : ℝ} (hHm_bi : ∀ m i, BrownianIntegrable ℱ P (Hm m i))
    (hH_bi : ∀ i, BrownianIntegrable ℱ P (H i))
    (hHm_qv : ∀ m, ∀ᵐ ω ∂P, multiItoQuadVar (Hm m) t ω ≤ M)
    (hL2 : ∀ i, ∀ u : ℝ≥0, u ≤ t → Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m i) - Function.uncurry (H i)) 2 ((timeMeasure u).prod P)) atTop
      (𝓝 0))
    (A : Set Ω)
    (heq_m : ∀ m, ∫ ω in A, indepGirsanovComplexExp B (Hm m)
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (Hm m i)) θ t ω ∂P =
      ∫ ω in A, indepGirsanovComplexExp B (Hm m)
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (Hm m i)) θ s ω ∂P) :
    ∫ ω in A, indepGirsanovComplexExp B H
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ t ω ∂P =
      ∫ ω in A, indepGirsanovComplexExp B H
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ s ω ∂P := by
  classical
  have := hB.isProbabilityMeasure
  let hW (i : ι) := hB.coord_isFilteredPreBrownianReal i
  have hle_t {u : ℝ≥0} (hu : u ∈ ({s, t} : Finset ℝ≥0)) : u ≤ t := by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hst
    · rw [Finset.mem_singleton.mp hu']
  have hI_meas (i : ι) (u : ℝ≥0) (hu : u ∈ ({s, t} : Finset ℝ≥0)) :
      TendstoInMeasure P (fun m ↦ (hW i).itoIntegral (Hm m i) u) atTop
        ((hW i).itoIntegral (H i) u) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
      ((hL2 i u (hle_t hu)).congr fun m ↦ ?_)
    change eLpNorm (Function.uncurry (Hm m i - H i)) 2 _ = _
    rw [← (hW i).eLpNorm_itoIntegral_eq (hc i) ((hHm_bi m i).sub (hH_bi i)) u]
    exact eLpNorm_congr_ae
      (((hW i).itoIntegral_sub_indist (hc i) (hHm_bi m i) (hH_bi i)).ae_eq_eval u)
  have hQ_meas (i : ι) (u : ℝ≥0) (hu : u ∈ ({s, t} : Finset ℝ≥0)) :
      TendstoInMeasure P (fun m ω ↦ itoQuadVar (Hm m i) u ω) atTop
        (fun ω ↦ itoQuadVar (H i) u ω) :=
    tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun m ↦ (hHm_bi m i).memLp_timeMeasure u) ((hH_bi i).memLp_timeMeasure u)
      (hL2 i u (hle_t hu))
  have hD_meas (i : ι) (u : ℝ≥0) (hu : u ∈ ({s, t} : Finset ℝ≥0)) :
      TendstoInMeasure P (fun m ω ↦ ∫ r in Ioc 0 u, Hm m i r ω ∂nnvolume) atTop
        (fun ω ↦ ∫ r in Ioc 0 u, H i r ω ∂nnvolume) :=
    tendstoInMeasure_integral_Ioc_of_tendsto_eLpNorm
      (fun m ↦ hHm_bi m i) (hH_bi i) (hL2 i u (hle_t hu))
  obtain ⟨ψ, hψ, hconv⟩ := exists_seq_tendsto_ae_commonGrid' hI_meas hQ_meas hD_meas
  have hM_tend (u : ℝ≥0) (hu : u ∈ ({s, t} : Finset ℝ≥0)) :
      Tendsto (fun n ↦ ∫ ω in A, indepGirsanovComplexExp B (Hm (ψ n))
          (fun i ↦ (hW i).stochasticExp (Hm (ψ n) i)) θ u ω ∂P) atTop
        (𝓝 (∫ ω in A, indepGirsanovComplexExp B H
          (fun i ↦ (hW i).stochasticExp (H i)) θ u ω ∂P)) := by
    have hqv_u (n : ℕ) : ∀ᵐ ω ∂P, multiItoQuadVar (Hm (ψ n)) u ω ≤ M := by
      filter_upwards [ae_all_iff.mpr fun i ↦
          (hHm_bi (ψ n) i).locallyBrownianIntegrable.ae_integrableOn_sq,
        hHm_qv (ψ n)] with ω hsq hle
      refine le_trans ?_ hle
      simp only [multiItoQuadVar_apply, itoQuadVar_apply]
      exact Finset.sum_le_sum fun i _ ↦ setIntegral_mono_set (hsq i t)
        (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ hr ↦ Ioc_subset_Ioc_right (hle_t hu) hr)
    have hM_ae : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ indepGirsanovComplexExp B (Hm (ψ n))
          (fun i ↦ (hW i).stochasticExp (Hm (ψ n) i)) θ u ω) atTop
        (𝓝 (indepGirsanovComplexExp B H (fun i ↦ (hW i).stochasticExp (H i)) θ u ω)) := by
      have hall : ∀ᵐ ω ∂P, ∀ i : ι,
          Tendsto (fun n ↦ (hW i).itoIntegral (Hm (ψ n) i) u ω) atTop
            (𝓝 ((hW i).itoIntegral (H i) u ω)) ∧
          Tendsto (fun n ↦ itoQuadVar (Hm (ψ n) i) u ω) atTop (𝓝 (itoQuadVar (H i) u ω)) ∧
          Tendsto (fun n ↦ ∫ r in Ioc 0 u, Hm (ψ n) i r ω ∂nnvolume) atTop
            (𝓝 (∫ r in Ioc 0 u, H i r ω ∂nnvolume)) ∧
          (hW i).localItoIntegral (H i) u ω = (hW i).itoIntegral (H i) u ω ∧
          ∀ n, (hW i).localItoIntegral (Hm (ψ n) i) u ω = (hW i).itoIntegral (Hm (ψ n) i) u ω := by
        rw [ae_all_iff]; intro i
        obtain ⟨hIi, hQi, hDi⟩ := hconv i u hu
        filter_upwards [hIi, hQi, hDi,
          ((hW i).localItoIntegral_eq_itoIntegral_indist (hc i) (hH_bi i)).ae_eq_eval u,
          ae_all_iff.mpr fun n ↦ ((hW i).localItoIntegral_eq_itoIntegral_indist
            (hc i) (hHm_bi (ψ n) i)).ae_eq_eval u] with ω h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      filter_upwards [hall] with ω hω
      have hfac (i : ι) : Tendsto (fun n ↦
            Complex.exp (Complex.I * θ i *
              ((B i u ω - ∫ r in Ioc 0 u, Hm (ψ n) i r ω ∂nnvolume : ℝ) : ℂ) +
              (1 / 2 : ℂ) * (θ i) ^ 2 * u) *
            ((hW i).stochasticExp (Hm (ψ n) i) u ω : ℂ)) atTop
          (𝓝 (Complex.exp (Complex.I * θ i *
              ((B i u ω - ∫ r in Ioc 0 u, H i r ω ∂nnvolume : ℝ) : ℂ) +
              (1 / 2 : ℂ) * (θ i) ^ 2 * u) * ((hW i).stochasticExp (H i) u ω : ℂ))) := by
        obtain ⟨hIi, hQi, hDi, hHi, hHmi⟩ := hω i
        have hZ_tend : Tendsto (fun n ↦ (hW i).stochasticExp (Hm (ψ n) i) u ω) atTop
            (𝓝 ((hW i).stochasticExp (H i) u ω)) := by
          rw [(hW i).stochasticExp_apply, hHi]
          refine ((Real.continuous_exp.tendsto _).comp
            (hIi.sub (tendsto_const_nhds.mul hQi))).congr fun n ↦ ?_
          rw [(hW i).stochasticExp_apply, hHmi n]; rfl
        have hE_tend : Tendsto (fun n ↦ Complex.exp (Complex.I * θ i *
            ((B i u ω - ∫ r in Ioc 0 u, Hm (ψ n) i r ω ∂nnvolume : ℝ) : ℂ) +
            (1 / 2 : ℂ) * (θ i) ^ 2 * u)) atTop
            (𝓝 (Complex.exp (Complex.I * θ i *
              ((B i u ω - ∫ r in Ioc 0 u, H i r ω ∂nnvolume : ℝ) : ℂ) +
              (1 / 2 : ℂ) * (θ i) ^ 2 * u))) :=
          (Complex.continuous_exp.tendsto _).comp
            (((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp
              (tendsto_const_nhds.sub hDi)))).add tendsto_const_nhds)
        exact hE_tend.mul ((Complex.continuous_ofReal.tendsto _).comp hZ_tend)
      dsimp only [indepGirsanovComplexExp]
      clear hall
      induction (Finset.univ : Finset ι) using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hfac a).mul ih
    exact (tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le (E := ℂ) one_lt_two
      ENNReal.ofReal_ne_top
      (fun n ↦ indepGirsanovComplexExp_aestronglyMeasurable hB
        (fun i ↦ (hHm_bi (ψ n) i).locallyBrownianIntegrable) θ u)
      (fun n ↦ lintegral_sq_norm_indepGirsanovComplexExp_le hB hc
        (fun i ↦ (hHm_bi (ψ n) i).locallyBrownianIntegrable) (hqv_u n) θ)
      hM_ae).2.2 A
  refine tendsto_nhds_unique (hM_tend t (Finset.mem_insert_of_mem (Finset.mem_singleton_self t)))
    ((hM_tend s (Finset.mem_insert_self s _)).congr fun n ↦ (heq_m (ψ n)).symm)

private lemma abs_clamp_sub_le' {K x y : ℝ} (hK : 0 ≤ K) (hy : |y| ≤ K) :
    |max (-K) (min K x) - y| ≤ |x - y| := by
  rw [abs_le] at hy
  by_cases h1 : K ≤ x
  · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · push Not at h1; rw [min_eq_right h1.le]
    by_cases h2 : x ≤ -K
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · push Not at h2; rw [max_eq_right h2.le]

private lemma setIntegral_indepGirsanovComplexExp_of_bdd {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hpred : ∀ i, IsStronglyPredictable ℱ (H i)) {K : ℝ} (hK : 0 ≤ K)
    (hbdd : ∀ i u ω, |H i u ω| ≤ K)
    (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, indepGirsanovComplexExp B H
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ t ω ∂P =
      ∫ ω in A, indepGirsanovComplexExp B H
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ s ω ∂P := by
  classical
  have := hB.isProbabilityMeasure
  have hH_bi (i : ι) : BrownianIntegrable ℱ P (H i) := ⟨hpred i, fun _ ↦
    MemLp.of_bound ((hpred i).mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hbdd i p.1 p.2)⟩
  have happrox (i : ι) := (hH_bi i).exists_seq_simpleHolding_tendsto_eLpNorm
  choose nk τk ak _ _ hτk hak _ herrk using happrox
  let ak_cl (m : ℕ) (i : ι) (j : ℕ) (ω : Ω) : ℝ := max (-K) (min K (ak i m j ω))
  have hak_cl_meas (m : ℕ) (i : ι) (j : ℕ) (hj : j < nk i m) :
      StronglyMeasurable[ℱ (τk i m j)] (ak_cl m i j) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
      (hak i m j hj)
  have hak_cl_bdd (m : ℕ) (i : ι) (j : ℕ) (ω : Ω) (_ : j < nk i m) : |ak_cl m i j ω| ≤ K := by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hstep (m : ℕ) := refine_finite_simpleHoldings (ℱ := ℱ) t hK
    (fun i ↦ nk i m) (fun i ↦ τk i m) (fun i ↦ ak_cl m i)
    (fun i ↦ (hτk i m).monotoneOn) (fun i j hj ↦ hak_cl_meas m i j hj)
    (fun i j ω hj ↦ hak_cl_bdd m i j ω hj)
  choose N ρ b hρ_mono hρ0 hρt hb_meas hb_bdd hb_eq using hstep
  let Hm (m : ℕ) (i : ι) : ℝ≥0 → Ω → ℝ := simpleHolding (ρ m) (N m) (b m i)
  have hHm_bi (m : ℕ) (i : ι) : BrownianIntegrable ℱ P (Hm m i) :=
    brownianIntegrable_simpleHolding (hb_meas m i) fun j hj ↦
      MemLp.of_bound ((hb_meas m i j hj).mono (ℱ.le _)).aestronglyMeasurable K
        (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hb_bdd m i j ω hj)
  have hL2 (i : ι) (u : ℝ≥0) (hut : u ≤ t) :
      Tendsto (fun m ↦ eLpNorm
        (Function.uncurry (Hm m i) - Function.uncurry (H i)) 2 ((timeMeasure u).prod P))
        atTop (𝓝 0) := by
    have htm_le : (timeMeasure u).prod P ≤ (timeMeasure t).prod P :=
      Measure.prod_mono (by
        rw [timeMeasure_def, timeMeasure_def]
        exact Measure.restrict_mono (Ioc_subset_Ioc_right hut) le_rfl) le_rfl
    have herr_t : Tendsto (fun m ↦ eLpNorm
        (Function.uncurry (Hm m i) - Function.uncurry (H i)) 2 ((timeMeasure t).prod P))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herrk i t)
        (fun _ ↦ zero_le) fun m ↦ ?_
      have hnull : ((timeMeasure t).prod P) ((Ioc 0 t)ᶜ ×ˢ (univ : Set Ω)) = 0 := by
        rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
          compl_inter_self, measure_empty, zero_mul]
      have hbm : AEStronglyMeasurable (Function.uncurry (Hm m i) - Function.uncurry (H i))
          ((timeMeasure t).prod P) :=
        (((isStronglyPredictable_simpleHolding (hb_meas m i)).mono
          ℱ.predictable_le_prod).sub ((hpred i).mono ℱ.predictable_le_prod)).aestronglyMeasurable
      refine eLpNorm_mono_ae hbm ?_
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
      have hpIoc : p.1 ∈ Ioc 0 t := by simpa using hp
      change ‖Hm m i p.1 p.2 - H i p.1 p.2‖ ≤
        ‖simpleHolding (τk i m) (nk i m) (ak i m) p.1 p.2 - H i p.1 p.2‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp only [Hm]; rw [hb_eq m i p.1 hpIoc p.2]
      by_cases hex : ∃ j < nk i m, p.1 ∈ Ioc (τk i m j) (τk i m (j + 1))
      · obtain ⟨j, hj, hmem⟩ := hex
        rw [simpleHolding_of_mem_Ioc (hτk i m).monotoneOn hj hmem,
          simpleHolding_of_mem_Ioc (hτk i m).monotoneOn hj hmem]
        exact abs_clamp_sub_le' hK (hbdd i p.1 p.2)
      · push Not at hex
        have h0 (f : ℕ → Ω → ℝ) : simpleHolding (τk i m) (nk i m) f p.1 p.2 = 0 := by
          rw [simpleHolding_def]
          exact Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem (hex j (mem_range.mp hj)) _
        rw [h0, h0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr_t
      (fun _ ↦ bot_le) fun m ↦ eLpNorm_mono_measure _ htm_le
  have hqv (m : ℕ) :
      ∀ᵐ ω ∂P, multiItoQuadVar (Hm m) t ω ≤ (Fintype.card ι : ℝ) * (K ^ 2 * (t : ℝ)) :=
    .of_forall fun ω ↦ by
      rw [multiItoQuadVar_apply]
      calc ∑ i : ι, itoQuadVar (Hm m i) t ω
          ≤ ∑ _i : ι, K ^ 2 * (t : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hHm_bdd (r : ℝ≥0) : |Hm m i r ω| ≤ K := by
              by_cases hex : ∃ j ∈ range (N m), r ∈ Ioc (ρ m j) (ρ m (j + 1))
              · obtain ⟨j, hj, hrj⟩ := hex
                dsimp only [Hm]
                rw [simpleHolding_of_mem_Ioc ((hρ_mono m).monotoneOn _) (mem_range.mp hj) hrj ω]
                exact hb_bdd m i j ω (mem_range.mp hj)
              · rw [show Hm m i r ω = 0 by
                  dsimp only [Hm]; rw [simpleHolding_def]
                  exact sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hrj ↦ hex ⟨j, hj, hrj⟩) _,
                  abs_zero]; exact hK
            rw [itoQuadVar_apply]
            calc ∫ r in Ioc 0 t, (Hm m i r ω) ^ 2 ∂nnvolume
                ≤ ∫ _ in Ioc 0 t, K ^ 2 ∂nnvolume :=
                  setIntegral_mono_on
                    (IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
                      ((((((hHm_bi m i).isStronglyPredictable.pow 2).mono
                        ℱ.predictable_le_prod).measurable.comp
                        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)) (K ^ 2)
                      (.of_forall fun r ↦ by
                        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                        exact pow_le_pow_left₀ (abs_nonneg _) (hHm_bdd r) 2))
                    (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                    measurableSet_Ioc fun r _ ↦ by
                      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHm_bdd r) 2
              _ = K ^ 2 * (t : ℝ) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
                    tsub_zero, ENNReal.coe_toReal, mul_comm]
        _ = (Fintype.card ι : ℝ) * (K ^ 2 * (t : ℝ)) := by simp
  exact setIntegral_indepGirsanovComplexExp_transfer hB hc θ hst hHm_bi hH_bi hqv hL2 A
    (fun m ↦ setIntegral_indepGirsanovComplexExp_commonGrid hB hc hK (hρ0 m) (hρ_mono m)
      (fun i j hj ↦ hb_meas m i j hj) (fun i j ω hj ↦ hb_bdd m i j ω hj) θ hst hA)

/-- Martingale set-integral identity for `indepGirsanovComplexExp` under uniformly bounded
`multiItoQuadVar H t`. -/
theorem setIntegral_indepGirsanovComplexExp_of_multiItoQuadVar_le {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {M : ℝ}
    (hQM : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, multiItoQuadVar H u ω ≤ M) (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, indepGirsanovComplexExp B H
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ t ω ∂P =
      ∫ ω in A, indepGirsanovComplexExp B H
        (fun i ↦ (hB.coord_isFilteredPreBrownianReal i).stochasticExp (H i)) θ s ω ∂P := by
  have := hB.isProbabilityMeasure
  have hQ_coord (i : ι) (u : ℝ≥0) : ∀ᵐ ω ∂P, itoQuadVar (H i) u ω ≤ M :=
    (hQM u).mono fun ω hω ↦ by
      rw [multiItoQuadVar_apply] at hω
      exact le_trans (Finset.single_le_sum (f := fun j ↦ itoQuadVar (H j) u ω)
        (fun j _ ↦ itoQuadVar_nonneg (H j) u ω) (Finset.mem_univ i)) hω
  have hcl (i : ι) := brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (hH i) (hQ_coord i)
  let Hc (k : ℕ) (i : ι) (u : ℝ≥0) (ω : Ω) : ℝ := max (-(k : ℝ)) (min (k : ℝ) (H i u ω))
  refine setIntegral_indepGirsanovComplexExp_transfer (M := M) hB hc θ hst
    (fun k i ↦ (hcl i).2.2.1 k) (fun i ↦ (hcl i).1) (fun k ↦ ?_)
    (fun i u _ ↦ (hcl i).2.2.2.2 u) A
    (fun k ↦ setIntegral_indepGirsanovComplexExp_of_bdd hB hc (fun i ↦ (hcl i).2.1 k)
      (Nat.cast_nonneg k) (fun i u ω ↦ ((hcl i).2.2.2.1 k u ω).1) θ hst hA)
  filter_upwards [ae_all_iff.mpr fun i ↦ (hH i).ae_integrableOn_sq, hQM t] with ω hsq hqM
  refine le_trans ?_ hqM
  simp only [multiItoQuadVar_apply, itoQuadVar_apply]
  refine Finset.sum_le_sum fun i _ ↦ setIntegral_mono_on ((hsq i t).mono'
    (((((hcl i).2.1 k).pow 2).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hcl i).2.2.2.1 k r ω).2))
    (hsq i t) measurableSet_Ioc fun r _ ↦ sq_le_sq.mpr ((hcl i).2.2.2.1 k r ω).2

end ComplexGirsanovExp

end ProbabilityTheory

