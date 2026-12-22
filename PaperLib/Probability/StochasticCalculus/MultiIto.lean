module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Martingale.Local.Congruence

/-!
# Multidimensional Filtered-Brownian Itô Calculus and $p = 1$ BDG Inequality

This module develops multidimensional stochastic integration against a finite family of mutually
independent filtered Brownian motions (`ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`,
`ι : Type*` `[Fintype ι]`):

1. **Multidimensional Itô integrals and quadratic variation**:
   `ProbabilityTheory.indepMultiIto`, `ProbabilityTheory.multiLocalItoIntegral`, and
   `ProbabilityTheory.multiItoQuadVar`, with predictability, sample-path continuity, martingale
   and native local-martingale properties, stopping-time consistency, and global-to-local
   congruence.
2. **Cross-orthogonality and multidimensional Itô isometry**:
   for distinct coordinates `i ≠ j`, the product of one-dimensional Itô integrals is an
   `ℱ`-martingale (`martingale_itoIntegral_mul_of_ne`) with zero expectation
   (`integral_itoIntegral_mul_of_ne`) and zero conditional increment cross-product
   (`condExp_itoIntegral_sub_mul_of_ne`). Consequently `indepMultiIto` obeys the exact
   multidimensional Itô isometry (`integral_sq_indepMultiIto`,
   `integral_sq_indepMultiIto_sub`), compensated square martingale property
   (`martingale_sq_indepMultiIto_sub_quadVar`), and conditional quadratic-variation identity
   (`condExp_sq_indepMultiIto_sub`).
3. **Burkholder–Davis–Gundy $p = 1$ inequality**:
   dyadic hitting times and Lenglart's tail bound give
   `E[sup_{t ∈ [0, T]} |M_t|] ≤ 9 E[√⟨M⟩_T]` (`integral_sSup_abs_indepMultiIto_le_bdg`).

## Main declarations

* `ProbabilityTheory.indepMultiIto`, `ProbabilityTheory.multiLocalItoIntegral`,
  `ProbabilityTheory.multiItoQuadVar`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_itoIntegral_mul_of_ne`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_itoIntegral_mul_of_ne`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.condExp_itoIntegral_sub_mul_of_ne`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_sq_indepMultiIto`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_sq_indepMultiIto_sub`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_sq_indepMultiIto_sub_quadVar`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.condExp_sq_indepMultiIto_sub`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.integral_sSup_abs_indepMultiIto_le_bdg`

## References

* Chiara Amorino, Jacek Malecki, Radomyra Shevchenko, *Drift parameter estimation for
  interacting particle systems with singular repulsion*, arXiv:2610.20090 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Multidimensional Itô integrals and quadratic variation -/

section MultiItoDefs

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- Multidimensional `L²` Brownian Itô integral `∑ i, ∫₀^t H i s d(B i)_s`. -/
def indepMultiIto (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) t ω

/-- Function-level unfolding lemma for `ProbabilityTheory.indepMultiIto`. -/
theorem indepMultiIto_def (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) :
    indepMultiIto hB H =
      fun t ω ↦ ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) t ω := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.indepMultiIto`. -/
@[simp, grind =]
theorem indepMultiIto_apply (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    indepMultiIto hB H t ω =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) t ω := by rfl

/-- Multidimensional localized Brownian Itô integral `∑ i, ∫₀^t H i s d(B i)_s`. -/
def multiLocalItoIntegral (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (H i) t ω

/-- Function-level unfolding lemma for `ProbabilityTheory.multiLocalItoIntegral`. -/
theorem multiLocalItoIntegral_def (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) :
    multiLocalItoIntegral hB H =
      fun t ω ↦ ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (H i) t ω := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.multiLocalItoIntegral`. -/
@[simp, grind =]
theorem multiLocalItoIntegral_apply (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    multiLocalItoIntegral hB H t ω =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (H i) t ω := by rfl

/-- Multidimensional cumulative quadratic variation `∑ i, itoQuadVar (H i) t ω`. -/
def multiItoQuadVar (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : ι, itoQuadVar (H i) t ω

/-- Function-level unfolding lemma for `ProbabilityTheory.multiItoQuadVar`. -/
theorem multiItoQuadVar_def (H : ι → ℝ≥0 → Ω → ℝ) :
    multiItoQuadVar H = fun t ω ↦ ∑ i : ι, itoQuadVar (H i) t ω := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.multiItoQuadVar`. -/
@[simp, grind =]
theorem multiItoQuadVar_apply (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    multiItoQuadVar H t ω = ∑ i : ι, itoQuadVar (H i) t ω := by rfl

/-- `multiItoQuadVar H` vanishes identically at time `0`. -/
theorem multiItoQuadVar_zero_time (H : ι → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    multiItoQuadVar H 0 ω = 0 := by simp [multiItoQuadVar_apply]

/-- `multiItoQuadVar` of the zero integrand family vanishes identically. -/
@[simp]
theorem multiItoQuadVar_zero : multiItoQuadVar (0 : ι → ℝ≥0 → Ω → ℝ) = 0 := by
  ext t ω; simp [multiItoQuadVar_apply]

/-- Scaling the integrand family by `c` scales `multiItoQuadVar` by `c ^ 2`. -/
@[simp]
theorem multiItoQuadVar_const_mul (c : ℝ) (H : ι → ℝ≥0 → Ω → ℝ) :
    multiItoQuadVar (fun i t ω ↦ c * H i t ω) = fun t ω ↦ c ^ 2 * multiItoQuadVar H t ω := by
  ext t ω
  simp only [multiItoQuadVar_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [itoQuadVar_const_mul]

/-- `multiItoQuadVar` is nonnegative everywhere. -/
theorem multiItoQuadVar_nonneg (H : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ multiItoQuadVar H t ω :=
  Finset.sum_nonneg fun i _ ↦ itoQuadVar_nonneg (H i) t ω

/-- `multiItoQuadVar H` is strongly predictable whenever every coordinate `H i` is. -/
theorem isStronglyPredictable_multiItoQuadVar {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, IsStronglyPredictable ℱ (H i)) :
    IsStronglyPredictable ℱ (multiItoQuadVar H) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ∑ i : ι, itoQuadVar (H i) p.1 p.2)
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    isStronglyPredictable_itoQuadVar (hH i)

/-- Almost every sample path of `multiItoQuadVar H` is continuous on `ℝ≥0`. -/
theorem ae_continuous_multiItoQuadVar {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ multiItoQuadVar H t ω) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_continuous_itoQuadVar (hH i)] with ω hω
  exact continuous_finsetSum Finset.univ fun i _ ↦ hω i

/-- Almost every sample path of `multiItoQuadVar H` is monotone nondecreasing on `ℝ≥0`. -/
theorem ae_monotone_multiItoQuadVar {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ multiItoQuadVar H t ω) := by
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_monotone_itoQuadVar (hH i)] with ω hω _ _ hst
  exact Finset.sum_le_sum fun i _ ↦ hω i hst

/-- Stopping `multiItoQuadVar H` at any time `τ` is `P`-indistinguishable from
`multiItoQuadVar` of the stopped integrand family. -/
theorem stoppedProcess_multiItoQuadVar_indist {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (multiItoQuadVar H) τ ≡ᵐ[P]
      multiItoQuadVar (fun i (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H i t ω else 0) := by
  classical
  filter_upwards [ae_all_iff.mpr fun i ↦
    IsFilteredPreBrownianReal.stoppedProcess_itoQuadVar_indist (hH i) (τ := τ)] with ω hω t
  simp only [stoppedProcess, multiItoQuadVar_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa only [stoppedProcess] using hω i t

end MultiItoDefs

/-! ### Core multidimensional integral APIs -/

namespace IsFilteredIndepPreBrownian

section CoreAPI

private lemma martingale_finsetSum {κ Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    (s : Finset κ) {f : κ → ℝ≥0 → Ω → E} (hf : ∀ i ∈ s, Martingale (f i) ℱ P) :
    Martingale (∑ i ∈ s, f i) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using martingale_zero E ℱ P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}

/-- `hB.indepMultiIto H` is strongly predictable whenever every `H i` is `BrownianIntegrable`
and every `B i` has a.s. continuous paths. -/
theorem isStronglyPredictable_indepMultiIto (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
    IsStronglyPredictable ℱ (indepMultiIto hB H) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable
    (fun p : ℝ≥0 × Ω ↦ ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i) p.1 p.2)
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (hB.coord_isFilteredPreBrownianReal i).isStronglyPredictable_itoIntegral (hc i) (hH i)

/-- `hB.multiLocalItoIntegral H` is strongly predictable on any raw filtration `ℱ`. -/
theorem isStronglyPredictable_multiLocalItoIntegral (hB : IsFilteredIndepPreBrownian ℱ B P)
    (H : ι → ℝ≥0 → Ω → ℝ) :
    IsStronglyPredictable ℱ (multiLocalItoIntegral hB H) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable
    (fun p : ℝ≥0 × Ω ↦
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (H i) p.1 p.2)
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (hB.coord_isFilteredPreBrownianReal i).isStronglyPredictable_localItoIntegral (H i)

/-- Sample paths of `indepMultiIto hB H` are `P`-almost surely continuous. -/
theorem ae_continuous_indepMultiIto (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ indepMultiIto hB H t ω) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).ae_continuous_itoIntegral (hc i) (hH i)] with ω hω
  exact continuous_finsetSum Finset.univ fun i _ ↦ hω i

/-- Sample paths of `multiLocalItoIntegral hB H` are `P`-almost surely continuous. -/
theorem ae_continuous_multiLocalItoIntegral (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ multiLocalItoIntegral hB H t ω) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).ae_continuous_localItoIntegral (hc i) (hH i)] with ω hω
  exact continuous_finsetSum Finset.univ fun i _ ↦ hω i

/-- Each marginal `indepMultiIto hB H t` belongs to `L²(P)`. -/
theorem memLp_indepMultiIto (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (t : ℝ≥0) :
    MemLp (indepMultiIto hB H t) 2 P :=
  memLp_finsetSum Finset.univ fun i _ ↦
    (hB.coord_isFilteredPreBrownianReal i).memLp_itoIntegral (hc i) (hH i) t

/-- `indepMultiIto hB H` is an `(ℱ, P)`-martingale. -/
theorem martingale_indepMultiIto (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
    Martingale (indepMultiIto hB H) ℱ P := by
  have := hB.isProbabilityMeasure
  have hsum := martingale_finsetSum Finset.univ
    fun i (_ : i ∈ Finset.univ) ↦
      (hB.coord_isFilteredPreBrownianReal i).martingale_itoIntegral (hc i) (hH i)
  refine hsum.congr (hB.isStronglyPredictable_indepMultiIto hc hH).stronglyAdapted fun t ↦
    .of_forall fun ω ↦ ?_
  simp [indepMultiIto_apply, Finset.sum_apply]

/-- `indepMultiIto hB H` vanishes `P`-almost surely at time `0`. -/
theorem indepMultiIto_zero_time_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
    indepMultiIto hB H 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_zero_ae_eq (hc i) (hH i)] with ω hω
  simp [indepMultiIto_apply, Finset.sum_eq_zero fun i _ ↦ hω i]

/-- `multiLocalItoIntegral hB H` vanishes `P`-almost surely at time `0`. -/
theorem multiLocalItoIntegral_zero_time_ae_eq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    multiLocalItoIntegral hB H 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_zero_time_ae_eq (hc i) (hH i)]
    with ω hω
  simp [multiLocalItoIntegral_apply, Finset.sum_eq_zero fun i _ ↦ hω i]

/-- `indepMultiIto hB H t` has expectation `0`. -/
theorem integral_indepMultiIto_eq_zero (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (t : ℝ≥0) :
    ∫ ω, indepMultiIto hB H t ω ∂P = 0 := by
  have := hB.isProbabilityMeasure
  simp_rw [indepMultiIto_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((hB.coord_isFilteredPreBrownianReal i).martingale_itoIntegral (hc i) (hH i)).integrable t]
  exact Finset.sum_eq_zero fun i _ ↦
    (hB.coord_isFilteredPreBrownianReal i).integral_itoIntegral_eq_zero (hc i) (hH i) t

/-- Stopping-time consistency of `indepMultiIto`. -/
theorem stoppedProcess_indepMultiIto_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    stoppedProcess (indepMultiIto hB H) τ ≡ᵐ[P]
      indepMultiIto hB
        (fun i (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H i t ω else 0) := by
  classical
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_itoIntegral_indist (hc i) (hH i) hτ]
    with ω hω t
  simp only [stoppedProcess, indepMultiIto_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa only [stoppedProcess] using hω i t

/-- Stopping-time consistency of `multiLocalItoIntegral`. -/
theorem stoppedProcess_multiLocalItoIntegral_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    stoppedProcess (multiLocalItoIntegral hB H) τ ≡ᵐ[P]
      multiLocalItoIntegral hB
        (fun i (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H i t ω else 0) := by
  classical
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_localItoIntegral_indist (hc i) (hH i) hτ]
    with ω hω t
  simp only [stoppedProcess, multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa only [stoppedProcess] using hω i t

/-- Congruence between `multiLocalItoIntegral` and `indepMultiIto` when every coordinate
belongs to `BrownianIntegrable ℱ P`. -/
theorem multiLocalItoIntegral_eq_indepMultiIto_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
    multiLocalItoIntegral hB H ≡ᵐ[P] indepMultiIto hB H := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_itoIntegral_indist (hc i) (hH i)]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- Scalar homogeneity of `multiLocalItoIntegral` up to `P`-indistinguishability. -/
theorem multiLocalItoIntegral_const_mul_indist (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (c : ℝ)
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    multiLocalItoIntegral hB (fun i t ω ↦ c * H i t ω) ≡ᵐ[P]
      fun t ω ↦ c * multiLocalItoIntegral hB H t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_const_mul_indist (hc i) c (hH i)]
    with ω hω t
  simp only [multiLocalItoIntegral_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

/-- `multiLocalItoIntegral hB H` is a native `(ℱ, P)`-local martingale. -/
theorem locally_martingale_multiLocalItoIntegral (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (multiLocalItoIntegral hB H) P := by
  classical
  have := hB.isProbabilityMeasure
  choose τ hτ_loc hτ_mono hτ_pos hτ_bi using fun i ↦
    (hH i).exists_isLocalizingSequence_brownianIntegrable
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ Finset.univ.inf (fun i ↦ τ i n ω)
  have hlt_inf_iff {n : ℕ} {ω : Ω} {a : WithTop ℝ≥0} :
      a < σ n ω ↔ a < ⊤ ∧ ∀ i : ι, a < τ i n ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      constructor
      · intro h i; exact h.trans_le (Finset.inf_le (Finset.mem_univ i))
      · intro h
        by_cases hne : (Finset.univ : Finset ι).Nonempty
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i ↦ τ i n ω) hne
          have hinf : σ n ω = τ i₀ n ω :=
            le_antisymm (Finset.inf_le (Finset.mem_univ i₀))
              (Finset.le_inf fun i _ ↦ hi₀ i (Finset.mem_univ i))
          exact hinf.symm ▸ h i₀
        · have hempty : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          dsimp only [σ]; rw [hempty, Finset.inf_empty]; exact lt_top_iff_ne_top.mpr ha
  have hσ_stop (n : ℕ) : IsStoppingTime ℱ (σ n) := by
    intro t
    have heq : {ω | σ n ω ≤ (t : WithTop ℝ≥0)} = ⋃ i : ι, {ω | τ i n ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h; by_contra hno; push Not at hno
        exact (hlt_inf_iff.mpr ⟨WithTop.coe_lt_top t, hno⟩).not_ge h
      · rintro ⟨i, hi⟩; exact (Finset.inf_le (Finset.mem_univ i)).trans hi
    rw [heq]; exact MeasurableSet.iUnion fun i ↦ (hτ_loc i).isStoppingTime n t
  have hσ_mono : Monotone σ := fun _ _ hnm ω ↦
    Finset.le_inf fun i _ ↦ (Finset.inf_le (Finset.mem_univ i)).trans (hτ_mono i hnm ω)
  have hσ_pos (n : ℕ) (ω : Ω) : (0 : WithTop ℝ≥0) < σ n ω :=
    hlt_inf_iff.mpr ⟨WithTop.coe_lt_top 0, fun i ↦ hτ_pos i n ω⟩
  have hσ_top : ∀ᵐ ω ∂P, Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hτ_loc i).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    have hev : ∀ i : ι, ∀ᶠ n in atTop, a < τ i n ω := fun i ↦
      (tendsto_order.mp (hω i)).1 a ha
    filter_upwards [Filter.eventually_all.mpr hev] with n hn
    exact hlt_inf_iff.mpr ⟨ha, hn⟩
  have hσ_loc : IsLocalizingSequence ℱ σ P :=
    ⟨⟨hσ_stop, hσ_top⟩, .of_forall fun ω _ _ hnm ↦ hσ_mono hnm ω⟩
  have hHσ_bi (n : ℕ) (i : ι) : BrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then H i t ω else 0) := by
    have heq : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then H i t ω else 0) =
        fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then
          (if (t : WithTop ℝ≥0) ≤ τ i n ω then H i t ω else 0) else 0 := by
      ext t ω; by_cases h : (t : WithTop ℝ≥0) ≤ σ n ω
      · rw [ite_eq_left h, ite_eq_left h,
          ite_eq_left (h.trans (Finset.inf_le (f := fun j ↦ τ j n ω) (Finset.mem_univ i)))]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [heq]; exact (hτ_bi i n).ite_le (hσ_stop n)
  refine (hB.isStronglyPredictable_multiLocalItoIntegral H).isStronglyProgressive
    |>.locally_martingale_of_ae_stopped_eq hσ_loc
      (fun n ↦ hB.martingale_indepMultiIto hc (hHσ_bi n)) fun n t ↦ ?_
  filter_upwards [(hB.stoppedProcess_multiLocalItoIntegral_indist hc hH (hσ_stop n)).ae_eq_eval t,
    (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hHσ_bi n)).ae_eq_eval t]
    with ω hstop hloc
  rw [stoppedProcess_indicator_comm']
  change indepMultiIto hB _ t ω =
    {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator
      (stoppedProcess (multiLocalItoIntegral hB H) (σ n) t) ω
  rw [indicator_of_mem (hσ_pos n ω), hstop, hloc]

end CoreAPI

/-! ### Cross-orthogonality of independent Brownian Itô integrals -/

section CrossOrthogonality

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- Common-grid representation of two `L²` simple holdings on one strictly increasing grid. -/
private lemma exists_common_grid_simpleHolding
    {n₁ n₂ : ℕ} {τ₁ τ₂ : ℕ → ℝ≥0} {a₁ a₂ : ℕ → Ω → ℝ}
    (ha₁ : ∀ j < n₁, StronglyMeasurable[ℱ (τ₁ j)] (a₁ j))
    (ha₂ : ∀ j < n₂, StronglyMeasurable[ℱ (τ₂ j)] (a₂ j))
    (hL₁ : ∀ j < n₁, MemLp (a₁ j) 2 P) (hL₂ : ∀ j < n₂, MemLp (a₂ j) 2 P) :
    ∃ (n : ℕ) (σ : ℕ → ℝ≥0) (b₁ b₂ : ℕ → Ω → ℝ),
      σ 0 = 0 ∧ StrictMonoOn σ (Set.Iic n) ∧
      (∀ j < n, StronglyMeasurable[ℱ (σ j)] (b₁ j)) ∧
      (∀ j < n, StronglyMeasurable[ℱ (σ j)] (b₂ j)) ∧
      (∀ j < n, MemLp (b₁ j) 2 P) ∧ (∀ j < n, MemLp (b₂ j) 2 P) ∧
      (∀ t ω, simpleHolding σ n b₁ t ω = simpleHolding τ₁ n₁ a₁ t ω) ∧
      (∀ t ω, simpleHolding σ n b₂ t ω = simpleHolding τ₂ n₂ a₂ t ω) := by
  classical
  let S : Finset ℝ≥0 :=
    insert 0 (((Finset.range (n₁ + 1)).image τ₁) ∪ ((Finset.range (n₂ + 1)).image τ₂))
  let m : ℕ := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 _⟩
  let e : Fin m ↪o ℝ≥0 := S.orderEmbOfFin rfl
  let n : ℕ := m - 1
  let σ : ℕ → ℝ≥0 := fun j ↦ if h : j < m then e ⟨j, h⟩ else e ⟨n, by omega⟩
  have hσ_strict : StrictMonoOn σ (Set.Iic n) := by
    intro j hj k hk hjk
    have hj' : j < m := by simp only [Set.mem_Iic] at hj; omega
    have hk' : k < m := by simp only [Set.mem_Iic] at hk; omega
    simp only [σ, hj', hk', ↓reduceDIte]
    exact e.strictMono (Fin.mk_lt_mk.mpr hjk)
  have hσ0 : σ 0 = 0 := by
    have hmem0 : (0 : ℝ≥0) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self 0 _
    obtain ⟨k, hk⟩ := hmem0
    have hle0 : e ⟨0, hm_pos⟩ ≤ 0 := hk ▸ e.monotone (Nat.zero_le k.val)
    simp only [σ, hm_pos, ↓reduceDIte]
    exact le_antisymm hle0 zero_le
  have hσ_mem (x : ℝ≥0) (hx : x ∈ S) : ∃ j ≤ n, σ j = x := by
    have hx' : x ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨⟨j, hj⟩, rfl⟩ := hx'
    exact ⟨j, by omega, by simp [σ, hj]⟩
  have hcell_sub {r : ℕ} {ρ : ℕ → ℝ≥0} (hρ_mem : ∀ k ≤ r, ρ k ∈ S)
      {j : ℕ} (hj : j < n) {k : ℕ} (hk : k < r)
      (hpt : σ (j + 1) ∈ Ioc (ρ k) (ρ (k + 1))) :
      ρ k ≤ σ j ∧ Ioc (σ j) (σ (j + 1)) ⊆ Ioc (ρ k) (ρ (k + 1)) := by
    obtain ⟨p, hp, hσp⟩ := hσ_mem (ρ k) (hρ_mem k hk.le)
    have hlt_p : σ p < σ (j + 1) := hσp.symm ▸ hpt.1
    have hp_lt : p < j + 1 := by
      by_contra hge; push Not at hge
      exact hlt_p.not_ge
        (hσ_strict.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hp) hge)
    have hρ_le : ρ k ≤ σ j := by
      rw [← hσp]
      exact hσ_strict.monotoneOn (Set.mem_Iic.mpr hp) (Set.mem_Iic.mpr hj.le) (by omega)
    exact ⟨hρ_le, fun u hu ↦ ⟨hρ_le.trans_lt hu.1, hu.2.trans hpt.2⟩⟩
  let b₁ : ℕ → Ω → ℝ := fun j ω ↦ simpleHolding τ₁ n₁ a₁ (σ (j + 1)) ω
  let b₂ : ℕ → Ω → ℝ := fun j ω ↦ simpleHolding τ₂ n₂ a₂ (σ (j + 1)) ω
  have hb_props {r : ℕ} {ρ : ℕ → ℝ≥0} {c : ℕ → Ω → ℝ}
      (hρ_mem : ∀ k ≤ r, ρ k ∈ S)
      (hc_sm : ∀ k < r, StronglyMeasurable[ℱ (ρ k)] (c k))
      (hc_lp : ∀ k < r, MemLp (c k) 2 P) :
      (∀ j < n, StronglyMeasurable[ℱ (σ j)] (fun ω ↦ simpleHolding ρ r c (σ (j + 1)) ω)) ∧
      (∀ j < n, MemLp (fun ω ↦ simpleHolding ρ r c (σ (j + 1)) ω) 2 P) ∧
      (∀ t ω, simpleHolding σ n (fun j ω' ↦ simpleHolding ρ r c (σ (j + 1)) ω') t ω =
        simpleHolding ρ r c t ω) := by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun t ω ↦ ?_⟩
    · let _ : MeasurableSpace Ω := ℱ (σ j)
      simp only [simpleHolding_def]
      refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      by_cases hpt : σ (j + 1) ∈ Ioc (ρ k) (ρ (k + 1))
      · have hle := (hcell_sub hρ_mem hj hk' hpt).1
        have heq : (fun ω ↦ (Ioc (ρ k) (ρ (k + 1))).indicator (fun _ ↦ c k ω) (σ (j + 1))) =
            c k := funext fun ω ↦ indicator_of_mem hpt _
        rw [heq]; exact (hc_sm k hk').mono (ℱ.mono hle)
      · have heq : (fun ω ↦ (Ioc (ρ k) (ρ (k + 1))).indicator (fun _ ↦ c k ω) (σ (j + 1))) = 0 :=
          funext fun ω ↦ indicator_of_notMem hpt _
        rw [heq]; exact stronglyMeasurable_const
    · simp only [simpleHolding_def]
      refine memLp_finsetSum _ fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      by_cases hpt : σ (j + 1) ∈ Ioc (ρ k) (ρ (k + 1))
      · have heq : (fun ω ↦ (Ioc (ρ k) (ρ (k + 1))).indicator (fun _ ↦ c k ω) (σ (j + 1))) =
            c k := funext fun ω ↦ indicator_of_mem hpt _
        rw [heq]; exact hc_lp k hk'
      · have heq : (fun ω ↦ (Ioc (ρ k) (ρ (k + 1))).indicator (fun _ ↦ c k ω) (σ (j + 1))) = 0 :=
          funext fun ω ↦ indicator_of_notMem hpt _
        rw [heq]; exact MemLp.zero
    · by_cases ht_range : t ∈ Ioc (σ 0) (σ n)
      · obtain ⟨j, hj, htj⟩ := exists_lt_mem_Ioc_of_mem_Ioc ht_range
        rw [simpleHolding_of_mem_Ioc hσ_strict.monotoneOn hj htj]
        simp only [simpleHolding_def]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        have hiff : σ (j + 1) ∈ Ioc (ρ k) (ρ (k + 1)) ↔ t ∈ Ioc (ρ k) (ρ (k + 1)) := by
          constructor
          · intro hpt; exact (hcell_sub hρ_mem hj hk' hpt).2 htj
          · intro htρ
            obtain ⟨p, hp, hσp⟩ := hσ_mem (ρ k) (hρ_mem k hk'.le)
            obtain ⟨q, hq, hσq⟩ := hσ_mem (ρ (k + 1)) (hρ_mem (k + 1) hk')
            have hjp : p ≤ j := by
              by_contra hlt; push Not at hlt
              have hle : σ (j + 1) ≤ σ p :=
                hσ_strict.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hp) (by omega)
              exact (htj.2.trans hle).not_gt (hσp.symm ▸ htρ.1)
            have hqj : j + 1 ≤ q := by
              by_contra hlt; push Not at hlt
              have hle : σ q ≤ σ j :=
                hσ_strict.monotoneOn (Set.mem_Iic.mpr hq) (Set.mem_Iic.mpr hj.le) (by omega)
              exact (htρ.2.trans (hσq ▸ hle)).not_gt htj.1
            exact ⟨hσp ▸ hσ_strict (Set.mem_Iic.mpr hp) (Set.mem_Iic.mpr (by omega)) (by omega),
              hσq ▸ hσ_strict.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr hq) hqj⟩
        by_cases hpt : σ (j + 1) ∈ Ioc (ρ k) (ρ (k + 1))
        · rw [indicator_of_mem hpt, indicator_of_mem (hiff.mp hpt)]
        · rw [indicator_of_notMem hpt, indicator_of_notMem (mt hiff.mpr hpt)]
      · rw [simpleHolding_def]
        rw [Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem
          (fun (htj : t ∈ Ioc (σ j) (σ (j + 1))) ↦
            ht_range ⟨(hσ_strict.monotoneOn (Set.mem_Iic.mpr (Nat.zero_le _))
              (Set.mem_Iic.mpr (Finset.mem_range.mp hj).le) (Nat.zero_le _)).trans_lt htj.1,
              htj.2.trans (hσ_strict.monotoneOn
                (Set.mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
                (Set.mem_Iic.mpr le_rfl) (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))⟩) _]
        symm; rw [simpleHolding_def]
        refine Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (fun htρ ↦ ?_) _
        have hk' := Finset.mem_range.mp hk
        obtain ⟨q, hq, hσq⟩ := hσ_mem (ρ (k + 1)) (hρ_mem (k + 1) hk')
        have hq_le : ρ (k + 1) ≤ σ n :=
          hσq ▸ hσ_strict.monotoneOn (Set.mem_Iic.mpr hq) (Set.mem_Iic.mpr le_rfl) hq
        exact ht_range ⟨hσ0.symm ▸ zero_le.trans_lt htρ.1, htρ.2.trans hq_le⟩
  have hτ₁_mem : ∀ k ≤ n₁, τ₁ k ∈ S := fun k hk ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩))
  have hτ₂_mem : ∀ k ≤ n₂, τ₂ k ∈ S := fun k hk ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩))
  obtain ⟨hb₁_sm, hb₁_lp, hb₁_eq⟩ := hb_props hτ₁_mem ha₁ hL₁
  obtain ⟨hb₂_sm, hb₂_lp, hb₂_eq⟩ := hb_props hτ₂_mem ha₂ hL₂
  exact ⟨n, σ, b₁, b₂, hσ0, hσ_strict, hb₁_sm, hb₂_sm, hb₁_lp, hb₂_lp, hb₁_eq, hb₂_eq⟩

/-- Cross-orthogonality of `simpleGains` along distinct independent filtered Brownian coordinates
`i ≠ j` on a common monotone grid. -/
private lemma integral_simpleGains_mul_of_ne (hB : IsFilteredIndepPreBrownian ℱ B P)
    {i j : ι} (hij : i ≠ j) {n : ℕ} {σ : ℕ → ℝ≥0} {b₁ b₂ : ℕ → Ω → ℝ}
    (hσ : MonotoneOn σ (Set.Iic n))
    (hb₁ : ∀ k < n, StronglyMeasurable[ℱ (σ k)] (b₁ k))
    (hb₂ : ∀ k < n, StronglyMeasurable[ℱ (σ k)] (b₂ k))
    (hb₁_lp : ∀ k < n, MemLp (b₁ k) 2 P) (hb₂_lp : ∀ k < n, MemLp (b₂ k) 2 P) (t : ℝ≥0) :
    ∫ ω, simpleGains σ n b₁ (B i) t ω * simpleGains σ n b₂ (B j) t ω ∂P = 0 := by
  have := hB.isProbabilityMeasure
  have hBi := hB.coord_isFilteredPreBrownianReal i
  have hBj := hB.coord_isFilteredPreBrownianReal j
  let s : ℕ → ℝ≥0 := fun k ↦ min (σ k) t
  let c₁ : ℕ → Ω → ℝ := fun k ω ↦ if σ k ≤ t then b₁ k ω else 0
  let c₂ : ℕ → Ω → ℝ := fun k ω ↦ if σ k ≤ t then b₂ k ω else 0
  let d₁ : ℕ → Ω → ℝ := fun k ω ↦ B i (s (k + 1)) ω - B i (s k) ω
  let d₂ : ℕ → Ω → ℝ := fun k ω ↦ B j (s (k + 1)) ω - B j (s k) ω
  have hs_le {k : ℕ} (hk : k < n) : s k ≤ s (k + 1) :=
    min_le_min_right t
      (hσ (Set.mem_Iic.mpr hk.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hk)) (Nat.le_succ k))
  have hc_sm {a : ℕ → Ω → ℝ} (ha : ∀ k < n, StronglyMeasurable[ℱ (σ k)] (a k))
      {k : ℕ} (hk : k < n) :
      StronglyMeasurable[ℱ (s k)] (fun ω ↦ if σ k ≤ t then a k ω else 0) := by
    by_cases hkt : σ k ≤ t
    · rw [show (fun ω ↦ if σ k ≤ t then a k ω else 0) = a k by ext ω; simp [hkt],
        show s k = σ k from min_eq_left hkt]
      exact ha k hk
    · rw [show (fun ω ↦ if σ k ≤ t then a k ω else 0) = 0 by ext ω; simp [hkt]]
      exact stronglyMeasurable_const
  have hc_lp {a : ℕ → Ω → ℝ} (ha : ∀ k < n, MemLp (a k) 2 P) {k : ℕ} (hk : k < n) :
      MemLp (fun ω ↦ if σ k ≤ t then a k ω else 0) 2 P := by
    by_cases hkt : σ k ≤ t
    · simpa [hkt] using ha k hk
    · simp [hkt]
  have hterm_eq (r : ι) (a : ℕ → Ω → ℝ) (k : ℕ) (hk : k < n) (ω : Ω) :
      a k ω * (B r (s (k + 1)) ω - B r (s k) ω) =
        (if σ k ≤ t then a k ω else 0) * (B r (s (k + 1)) ω - B r (s k) ω) := by
    by_cases hkt : σ k ≤ t
    · simp [hkt]
    · have ht1 : t ≤ σ k := le_of_not_ge hkt
      have ht2 : t ≤ σ (k + 1) := ht1.trans
        (hσ (Set.mem_Iic.mpr hk.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hk)) (Nat.le_succ k))
      simp [s, hkt, min_eq_right ht1, min_eq_right ht2]
  have hprod_eq (ω : Ω) :
      simpleGains σ n b₁ (B i) t ω * simpleGains σ n b₂ (B j) t ω =
        ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          (c₁ k ω * d₁ k ω) * (c₂ l ω * d₂ l ω) := by
    simp only [simpleGains_def]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    dsimp only [c₁, c₂, d₁, d₂, s]
    rw [← hterm_eq i b₁ k (Finset.mem_range.mp hk) ω,
      ← hterm_eq j b₂ l (Finset.mem_range.mp hl) ω]
  have hd_lp {r : ι} {k : ℕ} (hk : k < n) :
      MemLp (fun ω ↦ B r (s (k + 1)) ω - B r (s k) ω) 2 P :=
    ((hB.coord_isFilteredPreBrownianReal r).hasLaw_sub_of_le (hs_le hk)).memLp
      (memLp_id_gaussianReal' 2 (by simp))
  have hcd_lp {r : ι} {c : ℕ → Ω → ℝ}
      (hc_s : ∀ k < n, StronglyMeasurable[ℱ (s k)] (c k))
      (hc_l : ∀ k < n, MemLp (c k) 2 P) {k : ℕ} (hk : k < n) :
      MemLp (fun ω ↦ c k ω * (B r (s (k + 1)) ω - B r (s k) ω)) 2 P :=
    (hB.coord_isFilteredPreBrownianReal r).memLp_mul_sub (hs_le hk) (hc_s k hk) (hc_l k hk)
  have hpair_int {k l : ℕ} (hk : k < n) (hl : l < n) :
      Integrable (fun ω ↦ (c₁ k ω * d₁ k ω) * (c₂ l ω * d₂ l ω)) P :=
    (hcd_lp (fun _ hm ↦ hc_sm hb₁ hm) (fun _ hm ↦ hc_lp hb₁_lp hm) hk).integrable_mul
      (hcd_lp (fun _ hm ↦ hc_sm hb₂ hm) (fun _ hm ↦ hc_lp hb₂_lp hm) hl)
  have hpair_zero {k l : ℕ} (hk : k < n) (hl : l < n) :
      ∫ ω, (c₁ k ω * d₁ k ω) * (c₂ l ω * d₂ l ω) ∂P = 0 := by
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have hs_kl : s (k + 1) ≤ s l := min_le_min_right t
        (hσ (Set.mem_Iic.mpr (Nat.succ_le_of_lt hk)) (Set.mem_Iic.mpr hl.le) hkl)
      have hleft_sm : StronglyMeasurable[ℱ (s l)] (fun ω ↦ c₁ k ω * d₁ k ω * c₂ l ω) := by
        have hm_d1 : StronglyMeasurable[ℱ (s (k + 1))] (d₁ k) := by
          let _ : MeasurableSpace Ω := ℱ (s (k + 1))
          exact ((hBi.adapted (s (k + 1))).sub
            ((hBi.adapted (s k)).mono (ℱ.mono (hs_le hk)) le_rfl)).stronglyMeasurable
        let _ : MeasurableSpace Ω := ℱ (s l)
        exact (((hc_sm hb₁ hk).mono (ℱ.mono ((hs_le hk).trans hs_kl))).mul
          (hm_d1.mono (ℱ.mono hs_kl))).mul (hc_sm hb₂ hl)
      have hind : IndepFun (fun ω ↦ c₁ k ω * d₁ k ω * c₂ l ω) (d₂ l) P :=
        (IndepFun_iff_Indep _ _ P).mpr
          (indep_of_indep_of_le_right (hBj.indep_sub (hs_le hl)) hleft_sm.measurable.comap_le).symm
      have hrew : (fun ω ↦ (c₁ k ω * d₁ k ω) * (c₂ l ω * d₂ l ω)) =
          fun ω ↦ (c₁ k ω * d₁ k ω * c₂ l ω) * d₂ l ω := by ext ω; ring
      rw [hrew, hind.integral_fun_mul_eq_mul_integral
        ((hleft_sm.mono (ℱ.le _)).aestronglyMeasurable) (hd_lp hl).aestronglyMeasurable]
      have hd2_zero : ∫ ω, d₂ l ω ∂P = 0 := by
        simp only [d₂]
        rw [integral_sub (hBj.integrable_eval _) (hBj.integrable_eval _),
          hBj.integral_eval, hBj.integral_eval, sub_self]
      rw [hd2_zero, mul_zero]
    · have hleft_sm : StronglyMeasurable[ℱ (s k)] (fun ω ↦ c₁ k ω * c₂ k ω) := by
        let _ : MeasurableSpace Ω := ℱ (s k)
        exact (hc_sm hb₁ hk).mul (hc_sm hb₂ hk)
      have hm_dd : Measurable[MeasurableSpace.comap
          (fun ω r ↦ B r (s (k + 1)) ω - B r (s k) ω) inferInstance] (fun ω ↦ d₁ k ω * d₂ k ω) := by
        have hf : Measurable (fun f : ι → ℝ ↦ f i * f j) :=
          (measurable_pi_apply i).mul (measurable_pi_apply j)
        exact hf.comp (comap_measurable (fun ω r ↦ B r (s (k + 1)) ω - B r (s k) ω))
      have hind : IndepFun (fun ω ↦ c₁ k ω * c₂ k ω) (fun ω ↦ d₁ k ω * d₂ k ω) P :=
        (IndepFun_iff_Indep _ _ P).mpr <|
          (indep_of_indep_of_le_right
            (indep_of_indep_of_le_left (hB.2.2.2 (hs_le hk)).2 hm_dd.comap_le)
            hleft_sm.measurable.comap_le).symm
      have hrew : (fun ω ↦ (c₁ k ω * d₁ k ω) * (c₂ k ω * d₂ k ω)) =
          fun ω ↦ (c₁ k ω * c₂ k ω) * (d₁ k ω * d₂ k ω) := by ext ω; ring
      rw [hrew, hind.integral_fun_mul_eq_mul_integral
        ((hleft_sm.mono (ℱ.le _)).aestronglyMeasurable)
        ((hd_lp hk).integrable_mul (hd_lp hk)).aestronglyMeasurable]
      have hind_ij : IndepFun (d₁ k) (d₂ k) P := (hB.2.2.2 (hs_le hk)).1.indepFun hij
      rw [hind_ij.integral_fun_mul_eq_mul_integral
        (hd_lp hk).aestronglyMeasurable (hd_lp hk).aestronglyMeasurable]
      have hd1_zero : ∫ ω, d₁ k ω ∂P = 0 := by
        simp only [d₁]
        rw [integral_sub (hBi.integrable_eval _) (hBi.integrable_eval _),
          hBi.integral_eval, hBi.integral_eval, sub_self]
      rw [hd1_zero, zero_mul, mul_zero]
    · have hs_lk : s (l + 1) ≤ s k := min_le_min_right t
        (hσ (Set.mem_Iic.mpr (Nat.succ_le_of_lt hl)) (Set.mem_Iic.mpr hk.le) hlk)
      have hleft_sm : StronglyMeasurable[ℱ (s k)] (fun ω ↦ c₁ k ω * (c₂ l ω * d₂ l ω)) := by
        have hm_d2 : StronglyMeasurable[ℱ (s (l + 1))] (d₂ l) := by
          let _ : MeasurableSpace Ω := ℱ (s (l + 1))
          exact ((hBj.adapted (s (l + 1))).sub
            ((hBj.adapted (s l)).mono (ℱ.mono (hs_le hl)) le_rfl)).stronglyMeasurable
        let _ : MeasurableSpace Ω := ℱ (s k)
        exact (hc_sm hb₁ hk).mul
          (((hc_sm hb₂ hl).mono (ℱ.mono ((hs_le hl).trans hs_lk))).mul
            (hm_d2.mono (ℱ.mono hs_lk)))
      have hind : IndepFun (fun ω ↦ c₁ k ω * (c₂ l ω * d₂ l ω)) (d₁ k) P :=
        (IndepFun_iff_Indep _ _ P).mpr <|
          (indep_of_indep_of_le_right (hBi.indep_sub (hs_le hk))
            hleft_sm.measurable.comap_le).symm
      have hrew : (fun ω ↦ (c₁ k ω * d₁ k ω) * (c₂ l ω * d₂ l ω)) =
          fun ω ↦ (c₁ k ω * (c₂ l ω * d₂ l ω)) * d₁ k ω := by ext ω; ring
      rw [hrew, hind.integral_fun_mul_eq_mul_integral
        ((hleft_sm.mono (ℱ.le _)).aestronglyMeasurable) (hd_lp hk).aestronglyMeasurable]
      have hd1_zero : ∫ ω, d₁ k ω ∂P = 0 := by
        simp only [d₁]
        rw [integral_sub (hBi.integrable_eval _) (hBi.integrable_eval _),
          hBi.integral_eval, hBi.integral_eval, sub_self]
      rw [hd1_zero, mul_zero]
  simp_rw [hprod_eq]
  rw [integral_finsetSum _ fun k hk ↦
    integrable_finsetSum _ fun l hl ↦ hpair_int (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [integral_finsetSum _ fun l hl ↦ hpair_int (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)]
  exact Finset.sum_eq_zero fun l hl ↦ hpair_zero (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)

/-- **Cross-orthogonality (expectation form)**: for distinct independent Brownian coordinates
`i ≠ j` and `BrownianIntegrable` integrands `H, K`,
`∫ ω, (I_i(H) t ω) * (I_j(K) t ω) ∂P = 0`. -/
theorem integral_itoIntegral_mul_of_ne (hB : IsFilteredIndepPreBrownian ℱ B P)
    {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {H K : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (t : ℝ≥0) :
    ∫ ω, (hB.coord_isFilteredPreBrownianReal i).itoIntegral H t ω *
      (hB.coord_isFilteredPreBrownianReal j).itoIntegral K t ω ∂P = 0 := by
  have := hB.isProbabilityMeasure
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hBi := hB.coord_isFilteredPreBrownianReal i
  have hBj := hB.coord_isFilteredPreBrownianReal j
  obtain ⟨n₁, τ₁, a₁, C₁, -, hτ₁, ha₁, hb₁, herr₁⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  obtain ⟨n₂, τ₂, a₂, C₂, -, hτ₂, ha₂, hb₂, herr₂⟩ := hK.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₁_lp (m k : ℕ) (hk : k < n₁ m) : MemLp (a₁ m k) 2 P :=
    MemLp.of_bound ((ha₁ m k hk).mono (ℱ.le _)).aestronglyMeasurable (C₁ m)
      (.of_forall fun ω ↦ hb₁ m k hk ω)
  have ha₂_lp (m k : ℕ) (hk : k < n₂ m) : MemLp (a₂ m k) 2 P :=
    MemLp.of_bound ((ha₂ m k hk).mono (ℱ.le _)).aestronglyMeasurable (C₂ m)
      (.of_forall fun ω ↦ hb₂ m k hk ω)
  have hlim1 : Tendsto (fun m ↦ eLpNorm (simpleGains (τ₁ m) (n₁ m) (a₁ m) (B i) t -
      hBi.itoIntegral H t) 2 P) atTop (𝓝 0) :=
    (hBi.isBrownianItoIntegral_itoIntegral hci hH).tendsto_simpleGains t n₁ τ₁ a₁
      (fun m ↦ (hτ₁ m).monotoneOn) ha₁ ha₁_lp (herr₁ t)
  have hlim2 : Tendsto (fun m ↦ eLpNorm (simpleGains (τ₂ m) (n₂ m) (a₂ m) (B j) t -
      hBj.itoIntegral K t) 2 P) atTop (𝓝 0) :=
    (hBj.isBrownianItoIntegral_itoIntegral hcj hK).tendsto_simpleGains t n₂ τ₂ a₂
      (fun m ↦ (hτ₂ m).monotoneOn) ha₂ ha₂_lp (herr₂ t)
  have hM1 (m : ℕ) : MemLp (simpleGains (τ₁ m) (n₁ m) (a₁ m) (B i) t) 2 P :=
    hBi.memLp_simpleGains (hτ₁ m).monotoneOn (ha₁ m) (ha₁_lp m) t
  have hM2 (m : ℕ) : MemLp (simpleGains (τ₂ m) (n₂ m) (a₂ m) (B j) t) 2 P :=
    hBj.memLp_simpleGains (hτ₂ m).monotoneOn (ha₂ m) (ha₂_lp m) t
  have hI1 : MemLp (hBi.itoIntegral H t) 2 P := hBi.memLp_itoIntegral hci hH t
  have hI2 : MemLp (hBj.itoIntegral K t) 2 P := hBj.memLp_itoIntegral hcj hK t
  have ht1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hM1 _ hI1).mpr hlim1
  have ht2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hM2 _ hI2).mpr hlim2
  have hinner_tendsto : Tendsto (fun m ↦ @inner ℝ _ _
      ((hM1 m).toLp (simpleGains (τ₁ m) (n₁ m) (a₁ m) (B i) t))
      ((hM2 m).toLp (simpleGains (τ₂ m) (n₂ m) (a₂ m) (B j) t))) atTop
      (𝓝 (@inner ℝ _ _ (hI1.toLp (hBi.itoIntegral H t)) (hI2.toLp (hBj.itoIntegral K t)))) :=
    ht1.inner ht2
  have hzero (m : ℕ) : @inner ℝ _ _
      ((hM1 m).toLp (simpleGains (τ₁ m) (n₁ m) (a₁ m) (B i) t))
      ((hM2 m).toLp (simpleGains (τ₂ m) (n₂ m) (a₂ m) (B j) t)) = 0 := by
    rw [L2.inner_def]
    have hae : (fun ω ↦ inner ℝ ((hM1 m).toLp _ ω) ((hM2 m).toLp _ ω)) =ᵐ[P]
        fun ω ↦ simpleGains (τ₁ m) (n₁ m) (a₁ m) (B i) t ω *
          simpleGains (τ₂ m) (n₂ m) (a₂ m) (B j) t ω := by
      filter_upwards [(hM1 m).coeFn_toLp, (hM2 m).coeFn_toLp] with ω h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    obtain ⟨n, σ, b₁, b₂, -, hσ, hb₁s, hb₂s, hb₁l, hb₂l, heq1, heq2⟩ :=
      exists_common_grid_simpleHolding (ha₁ m) (ha₂ m) (ha₁_lp m) (ha₂_lp m)
    have hg1 (ω : Ω) : simpleGains (τ₁ m) (n₁ m) (a₁ m) (B i) t ω = simpleGains σ n b₁ (B i) t ω :=
      simpleGains_congr_of_eq_on_Ioc (hτ₁ m).monotoneOn hσ.monotoneOn (B i) t ω fun u _ ↦
        (heq1 u ω).symm
    have hg2 (ω : Ω) : simpleGains (τ₂ m) (n₂ m) (a₂ m) (B j) t ω = simpleGains σ n b₂ (B j) t ω :=
      simpleGains_congr_of_eq_on_Ioc (hτ₂ m).monotoneOn hσ.monotoneOn (B j) t ω fun u _ ↦
        (heq2 u ω).symm
    simp_rw [hg1, hg2]
    exact integral_simpleGains_mul_of_ne hB hij hσ.monotoneOn hb₁s hb₂s hb₁l hb₂l t
  have hinner_zero : @inner ℝ _ _ (hI1.toLp (hBi.itoIntegral H t))
      (hI2.toLp (hBj.itoIntegral K t)) = 0 :=
    tendsto_nhds_unique hinner_tendsto (by simp_rw [hzero]; exact tendsto_const_nhds)
  rw [L2.inner_def] at hinner_zero
  have hae : (fun ω ↦ inner ℝ (hI1.toLp _ ω) (hI2.toLp _ ω)) =ᵐ[P]
      fun ω ↦ hBi.itoIntegral H t ω * hBj.itoIntegral K t ω := by
    filter_upwards [hI1.coeFn_toLp, hI2.coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  exact (integral_congr_ae hae).symm.trans hinner_zero

private lemma setIntegral_itoIntegral_sub_mul_of_ne (hB : IsFilteredIndepPreBrownian ℱ B P)
    {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {H K : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, ((hB.coord_isFilteredPreBrownianReal i).itoIntegral H t ω -
        (hB.coord_isFilteredPreBrownianReal i).itoIntegral H s ω) *
      ((hB.coord_isFilteredPreBrownianReal j).itoIntegral K t ω -
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral K s ω) ∂P = 0 := by
  classical
  have := hB.isProbabilityMeasure
  have hBi := hB.coord_isFilteredPreBrownianReal i
  have hBj := hB.coord_isFilteredPreBrownianReal j
  have hAm : MeasurableSet A := ℱ.le s A hA
  let τ : Ω → WithTop ℝ≥0 := A.piecewise (fun _ ↦ s) (fun _ ↦ t)
  have hτ : IsStoppingTime ℱ τ :=
    (isStoppingTime_const ℱ s).piecewise_of_le (isStoppingTime_const ℱ t)
      (i := s) (fun _ ↦ le_rfl) (fun _ ↦ WithTop.coe_le_coe.mpr hst) hA
  have hcut_ae (r : ι) (hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ B r t ω)) {G : ℝ≥0 → Ω → ℝ}
      (hG : BrownianIntegrable ℱ P G) :
      (hB.coord_isFilteredPreBrownianReal r).itoIntegral
        (G - fun (u : ℝ≥0) ω ↦ if (u : WithTop ℝ≥0) ≤ τ ω then G u ω else 0) t =ᵐ[P]
        A.indicator (fun ω ↦ (hB.coord_isFilteredPreBrownianReal r).itoIntegral G t ω -
          (hB.coord_isFilteredPreBrownianReal r).itoIntegral G s ω) := by
    filter_upwards [((hB.coord_isFilteredPreBrownianReal r).itoIntegral_sub_indist hcr hG
        (hG.ite_le hτ)).ae_eq_eval t,
      ((hB.coord_isFilteredPreBrownianReal r).stoppedProcess_itoIntegral_indist hcr hG
        hτ).ae_eq_eval t] with ω hsub hstop
    dsimp only [Pi.sub_apply] at hsub; rw [hsub, ← hstop]
    by_cases hω : ω ∈ A
    · have hτ_eq : τ ω = (s : WithTop ℝ≥0) := Set.piecewise_eq_of_mem _ _ _ hω
      rw [indicator_of_mem hω, stoppedProcess_eq_of_ge (hτ_eq ▸ WithTop.coe_le_coe.mpr hst),
        hτ_eq]; rfl
    · have hτ_eq : τ ω = (t : WithTop ℝ≥0) := Set.piecewise_eq_of_notMem _ _ _ hω
      rw [indicator_of_notMem hω, stoppedProcess_eq_of_le (hτ_eq ▸ le_rfl), sub_self]
  have hzero := hB.integral_itoIntegral_mul_of_ne hij hci hcj (hH.sub (hH.ite_le hτ))
    (hK.sub (hK.ite_le hτ)) t
  rw [← integral_indicator hAm, ← hzero]
  refine integral_congr_ae ?_
  filter_upwards [hcut_ae i hci hH, hcut_ae j hcj hK] with ω h1 h2
  rw [h1, h2]
  by_cases hω : ω ∈ A <;> simp [hω]

/-- **Conditional cross-orthogonality of independent Brownian Itô increments** (`s ≤ t`). -/
theorem condExp_itoIntegral_sub_mul_of_ne (hB : IsFilteredIndepPreBrownian ℱ B P)
    {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {H K : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ ((hB.coord_isFilteredPreBrownianReal i).itoIntegral H t ω -
        (hB.coord_isFilteredPreBrownianReal i).itoIntegral H s ω) *
      ((hB.coord_isFilteredPreBrownianReal j).itoIntegral K t ω -
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral K s ω) | ℱ s] =ᵐ[P] 0 := by
  have := hB.isProbabilityMeasure
  have hBi := hB.coord_isFilteredPreBrownianReal i
  have hBj := hB.coord_isFilteredPreBrownianReal j
  have hint : Integrable (fun ω ↦ (hBi.itoIntegral H t ω - hBi.itoIntegral H s ω) *
      (hBj.itoIntegral K t ω - hBj.itoIntegral K s ω)) P :=
    ((hBi.memLp_itoIntegral hci hH t).sub (hBi.memLp_itoIntegral hci hH s)).integrable_mul
      ((hBj.memLp_itoIntegral hcj hK t).sub (hBj.memLp_itoIntegral hcj hK s))
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hint
    (fun _ _ _ ↦ integrableOn_zero)
    (fun A hA _ ↦ by
      rw [integral_zero]
      exact (setIntegral_itoIntegral_sub_mul_of_ne hB hij hci hcj hH hK hst hA).symm)
    stronglyMeasurable_const.aestronglyMeasurable).symm

/-- **Cross-product martingale of independent Brownian Itô integrals**: for distinct coordinates
`i ≠ j`, `t ↦ I_i(H)_t * I_j(K)_t` is an `(ℱ, P)`-martingale. -/
theorem martingale_itoIntegral_mul_of_ne (hB : IsFilteredIndepPreBrownian ℱ B P)
    {i j : ι} (hij : i ≠ j)
    (hci : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hcj : ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {H K : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    Martingale (fun t ω ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral H t ω *
      (hB.coord_isFilteredPreBrownianReal j).itoIntegral K t ω) ℱ P := by
  have := hB.isProbabilityMeasure
  have hBi := hB.coord_isFilteredPreBrownianReal i
  have hBj := hB.coord_isFilteredPreBrownianReal j
  let M₁ := hBi.itoIntegral H
  let M₂ := hBj.itoIntegral K
  have hM₁ : Martingale M₁ ℱ P := hBi.martingale_itoIntegral hci hH
  have hM₂ : Martingale M₂ ℱ P := hBj.martingale_itoIntegral hcj hK
  refine ⟨fun t ↦ (hM₁.stronglyAdapted t).mul (hM₂.stronglyAdapted t), fun {s t} hst ↦ ?_⟩
  let D₁ := M₁ t - M₁ s
  let D₂ := M₂ t - M₂ s
  have hS₁ : MemLp (M₁ s) 2 P := hBi.memLp_itoIntegral hci hH s
  have hS₂ : MemLp (M₂ s) 2 P := hBj.memLp_itoIntegral hcj hK s
  have hD₁ : MemLp D₁ 2 P := (hBi.memLp_itoIntegral hci hH t).sub hS₁
  have hD₂ : MemLp D₂ 2 P := (hBj.memLp_itoIntegral hcj hK t).sub hS₂
  have hD₁0 : P[D₁ | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := ℱ s) (hM₁.integrable t) (hM₁.integrable s),
      hM₁.condExp_ae_eq hst] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM₁.stronglyAdapted s) (hM₁.integrable s)] at h1
    dsimp [D₁] at h1 ⊢; linarith
  have hD₂0 : P[D₂ | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := ℱ s) (hM₂.integrable t) (hM₂.integrable s),
      hM₂.condExp_ae_eq hst] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM₂.stronglyAdapted s) (hM₂.integrable s)] at h1
    dsimp [D₂] at h1 ⊢; linarith
  have hInt_ss : Integrable (M₁ s * M₂ s) P := hS₁.integrable_mul hS₂
  have hInt_sd : Integrable (M₁ s * D₂) P := hS₁.integrable_mul hD₂
  have hInt_ds : Integrable (M₂ s * D₁) P := hS₂.integrable_mul hD₁
  have hInt_dd : Integrable (D₁ * D₂) P := hD₁.integrable_mul hD₂
  have hdecomp : (fun ω ↦ M₁ t ω * M₂ t ω) =
      (M₁ s * M₂ s + M₁ s * D₂) + (M₂ s * D₁ + D₁ * D₂) := by
    ext ω; simp only [D₁, D₂, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; ring
  dsimp only [M₁, M₂] at hdecomp ⊢
  rw [hdecomp]
  have hself := condExp_of_stronglyMeasurable (ℱ.le s)
    ((hM₁.stronglyAdapted s).mul (hM₂.stronglyAdapted s)) hInt_ss
  have hdd_ae : P[D₁ * D₂ | ℱ s] =ᵐ[P] 0 :=
    hB.condExp_itoIntegral_sub_mul_of_ne hij hci hcj hH hK hst
  filter_upwards [condExp_add (m := ℱ s) (hInt_ss.add hInt_sd) (hInt_ds.add hInt_dd),
    condExp_add (m := ℱ s) hInt_ss hInt_sd, condExp_add (m := ℱ s) hInt_ds hInt_dd,
    condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hM₁.stronglyAdapted s) hInt_sd
      ((hM₂.integrable t).sub (hM₂.integrable s)),
    condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hM₂.stronglyAdapted s) hInt_ds
      ((hM₁.integrable t).sub (hM₁.integrable s)),
    hD₁0, hD₂0, hdd_ae] with ω h1 h2 h3 hp1 hp2 hz1 hz2 hdd
  simp only [Pi.add_apply, Pi.mul_apply] at h1 h2 h3 hp1 hp2 hdd ⊢
  rw [h1, h2, h3, hself, hp1, hp2, hz1, hz2, hdd]
  simp only [Pi.mul_apply, Pi.zero_apply]; ring

end CrossOrthogonality

/-! ### Multidimensional Itô isometry and compensated square martingale -/

section MultiIsometry

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}

/-- **Compensated square martingale** for the multidimensional Brownian Itô integral:
`t ↦ (indepMultiIto hB H t)^2 - multiItoQuadVar H t` is an `(ℱ, P)`-martingale. -/
theorem martingale_sq_indepMultiIto_sub_quadVar (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) :
    Martingale (fun t ω ↦ (indepMultiIto hB H t ω) ^ 2 - multiItoQuadVar H t ω) ℱ P := by
  classical
  have := hB.isProbabilityMeasure
  let I : ι → ℝ≥0 → Ω → ℝ := fun i ↦ (hB.coord_isFilteredPreBrownianReal i).itoIntegral (H i)
  have hdiag : Martingale (fun t ω ↦ ∑ i : ι, (I i t ω ^ 2 - itoQuadVar (H i) t ω)) ℱ P := by
    have hsum := martingale_finsetSum Finset.univ
      fun i (_ : i ∈ Finset.univ) ↦
        (hB.coord_isFilteredPreBrownianReal i).martingale_sq_itoIntegral_sub_itoQuadVar
          (hc i) (hH i)
    refine hsum.congr (fun t ↦ Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (((hB.coord_isFilteredPreBrownianReal i).martingale_itoIntegral (hc i)
        (hH i)).stronglyAdapted t |>.pow 2).sub
        ((isStronglyPredictable_itoQuadVar (hH i).isStronglyPredictable).stronglyAdapted t))
      fun t ↦ .of_forall fun ω ↦ by simp [I, Finset.sum_apply]
  have hoff : Martingale (fun t ω ↦
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, I i t ω * I j t ω) ℱ P := by
    have hinner (i : ι) : Martingale (fun t ω ↦
        ∑ j ∈ Finset.univ.erase i, I i t ω * I j t ω) ℱ P := by
      have hs := martingale_finsetSum (Finset.univ.erase i) fun j hj ↦
        hB.martingale_itoIntegral_mul_of_ne (Finset.ne_of_mem_erase hj).symm (hc i) (hc j)
          (hH i) (hH j)
      refine hs.congr (fun t ↦ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        (((hB.coord_isFilteredPreBrownianReal i).martingale_itoIntegral (hc i)
          (hH i)).stronglyAdapted t).mul
        (((hB.coord_isFilteredPreBrownianReal j).martingale_itoIntegral (hc j)
          (hH j)).stronglyAdapted t)) fun t ↦ .of_forall fun ω ↦ by simp [I, Finset.sum_apply]
    have hs := martingale_finsetSum Finset.univ
      fun i (_ : i ∈ Finset.univ) ↦ hinner i
    refine hs.congr (fun t ↦ Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (hinner i).stronglyAdapted t)
      fun t ↦ .of_forall fun ω ↦ by simp [Finset.sum_apply]
  have hM_sa : StronglyAdapted ℱ (fun t ω ↦
      (indepMultiIto hB H t ω) ^ 2 - multiItoQuadVar H t ω) := fun t ↦
    (((hB.martingale_indepMultiIto hc hH).stronglyAdapted t).pow 2).sub
      ((isStronglyPredictable_multiItoQuadVar fun i ↦ (hH i).isStronglyPredictable).stronglyAdapted
        t)
  refine (hdiag.add hoff).congr hM_sa fun t ↦ .of_forall fun ω ↦ ?_
  have hsplit : ∀ i : ι, ∑ j : ι, I i t ω * I j t ω =
      I i t ω * I i t ω + ∑ j ∈ Finset.univ.erase i, I i t ω * I j t ω := fun i ↦
    (Finset.add_sum_erase Finset.univ (fun j ↦ I i t ω * I j t ω) (Finset.mem_univ i)).symm
  have hsq : (∑ i : ι, I i t ω) ^ 2 = ∑ i : ι, ∑ j : ι, I i t ω * I j t ω := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp only [Pi.add_apply, indepMultiIto_apply, multiItoQuadVar_apply, Finset.sum_sub_distrib]
  change (∑ i : ι, I i t ω ^ 2 - ∑ i : ι, itoQuadVar (H i) t ω) +
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, I i t ω * I j t ω =
    (∑ i : ι, I i t ω) ^ 2 - ∑ i : ι, itoQuadVar (H i) t ω
  rw [hsq]; simp_rw [hsplit, Finset.sum_add_distrib, sq]
  ring

/-- `multiItoQuadVar H t` is `P`-integrable whenever every `H i` is `BrownianIntegrable`. -/
theorem integrable_multiItoQuadVar (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (t : ℝ≥0) :
    Integrable (multiItoQuadVar H t) P := by
  have hsq_int : Integrable (fun ω ↦ (indepMultiIto hB H t ω) ^ 2) P :=
    (hB.memLp_indepMultiIto hc hH t).integrable_sq
  have hsub := (hB.martingale_sq_indepMultiIto_sub_quadVar hc hH).integrable t
  have heq : multiItoQuadVar H t = fun ω ↦
      (indepMultiIto hB H t ω) ^ 2 -
        ((indepMultiIto hB H t ω) ^ 2 - multiItoQuadVar H t ω) := by ext ω; ring
  rw [heq]; exact hsq_int.sub hsub

/-- **Multidimensional Itô isometry**:
`∫ ω, (indepMultiIto hB H t ω) ^ 2 ∂P = ∫ ω, multiItoQuadVar H t ω ∂P`. -/
theorem integral_sq_indepMultiIto (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (t : ℝ≥0) :
    ∫ ω, (indepMultiIto hB H t ω) ^ 2 ∂P = ∫ ω, multiItoQuadVar H t ω ∂P := by
  have := hB.isProbabilityMeasure
  have hmart := hB.martingale_sq_indepMultiIto_sub_quadVar hc hH
  have hset := hmart.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [setIntegral_univ] at hset
  have h0 : ∫ ω, ((indepMultiIto hB H 0 ω) ^ 2 - multiItoQuadVar H 0 ω) ∂P = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hB.indepMultiIto_zero_time_ae_eq hc hH] with ω hω
    have hω' : indepMultiIto hB H 0 ω = 0 := hω
    rw [hω', multiItoQuadVar_zero_time]; ring
  rw [h0, integral_sub (hB.memLp_indepMultiIto hc hH t).integrable_sq
    (hB.integrable_multiItoQuadVar hc hH t)] at hset
  linarith

/-- **Conditional quadratic-variation identity** for increments of `indepMultiIto` (`s ≤ t`):
`P[(M t - M s)^2 | ℱ s] =ᵐ[P] P[QV t - QV s | ℱ s]`. -/
theorem condExp_sq_indepMultiIto_sub (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 2 | ℱ s] =ᵐ[P]
      P[fun ω ↦ multiItoQuadVar H t ω - multiItoQuadVar H s ω | ℱ s] := by
  have := hB.isProbabilityMeasure
  let M := indepMultiIto hB H
  let Q := multiItoQuadVar H
  have hM := hB.martingale_indepMultiIto hc hH
  have hMQ := hB.martingale_sq_indepMultiIto_sub_quadVar hc hH
  have hQ_sa := (isStronglyPredictable_multiItoQuadVar fun i ↦
    (hH i).isStronglyPredictable).stronglyAdapted
  have hQ_int (u : ℝ≥0) : Integrable (Q u) P := hB.integrable_multiItoQuadVar hc hH u
  let D := M t - M s
  have hS : MemLp (M s) 2 P := hB.memLp_indepMultiIto hc hH s
  have hD : MemLp D 2 P := (hB.memLp_indepMultiIto hc hH t).sub hS
  have hD0 : P[D | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := ℱ s) (hM.integrable t) (hM.integrable s),
      hM.condExp_ae_eq hst] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s) (hM.integrable s)] at h1
    dsimp [D] at h1 ⊢; linarith
  have hcross : P[M s * D | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hM.stronglyAdapted s)
      (hS.integrable_mul hD) ((hM.integrable t).sub (hM.integrable s)), hD0] with ω hp hz
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  have hMt : P[fun ω ↦ M t ω ^ 2 | ℱ s] =ᵐ[P]
      P[(fun ω ↦ M s ω ^ 2) + (2 : ℝ) • (M s * D) + fun ω ↦ D ω ^ 2 | ℱ s] := by
    rw [show (fun ω ↦ M t ω ^ 2) = (fun ω ↦ M s ω ^ 2) + (2 : ℝ) • (M s * D) + fun ω ↦ D ω ^ 2 by
      ext ω; dsimp [D]; ring]
  filter_upwards [hMt, condExp_add (m := ℱ s)
      (hS.integrable_sq.add ((hS.integrable_mul hD).smul (2 : ℝ))) hD.integrable_sq,
    condExp_add (m := ℱ s) hS.integrable_sq ((hS.integrable_mul hD).smul (2 : ℝ)),
    condExp_smul (μ := P) (2 : ℝ) (M s * D) (ℱ s), hcross,
    hMQ.condExp_ae_eq hst,
    MeasureTheory.condExp_sub (m := ℱ s) (hB.memLp_indepMultiIto hc hH t).integrable_sq
      (hQ_int t),
    MeasureTheory.condExp_sub (m := ℱ s) (hQ_int t) (hQ_int s)]
    with ω h0 h1 h2 h3 hcr hmq hsub1 hsub2
  have hMs2_ce : P[fun ω ↦ M s ω ^ 2 | ℱ s] = fun ω ↦ M s ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le s) ((hM.stronglyAdapted s).pow 2) hS.integrable_sq
  rw [hMs2_ce] at h2
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (hQ_sa s) (hQ_int s)] at hsub2
  change P[fun ω' ↦ indepMultiIto hB H t ω' ^ 2 - multiItoQuadVar H t ω' | ℱ s] ω = _ at hsub1
  change P[fun ω' ↦ multiItoQuadVar H t ω' - multiItoQuadVar H s ω' | ℱ s] ω = _ at hsub2
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M, Q, D]
    at h0 h1 h2 h3 hcr hmq hsub1 hsub2 ⊢
  linarith

/-- **Multidimensional increment Itô isometry** (`s ≤ t`):
`∫ ω, (M t ω - M s ω)^2 ∂P = ∫ ω, (QV t ω - QV s ω) ∂P`. -/
theorem integral_sq_indepMultiIto_sub (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 2 ∂P =
      ∫ ω, (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ∂P := by
  have := hB.isProbabilityMeasure
  calc ∫ ω, (indepMultiIto hB H t ω - indepMultiIto hB H s ω) ^ 2 ∂P
      = ∫ ω, P[fun ω' ↦ (indepMultiIto hB H t ω' - indepMultiIto hB H s ω') ^ 2 | ℱ s] ω
          ∂P := (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, P[fun ω' ↦ multiItoQuadVar H t ω' - multiItoQuadVar H s ω' | ℱ s] ω ∂P :=
        integral_congr_ae (hB.condExp_sq_indepMultiIto_sub hc hH hst)
    _ = ∫ ω, (multiItoQuadVar H t ω - multiItoQuadVar H s ω) ∂P := integral_condExp (ℱ.le s)

end MultiIsometry

/-! ### Burkholder–Davis–Gundy $p = 1$ inequality for multidimensional Itô integrals -/

section MultiBdgOne

private lemma lintegral_min_div_sq {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) =
      ENNReal.ofReal (8 * Real.sqrt x) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · have hzero : ∀ a ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (4 * min (0 : ℝ) (a ^ 2) / a ^ 2) = 0 := by
      intro a _; rw [min_eq_left (sq_nonneg a)]; simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero]; simp
  · have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hsplit : Ioi (0 : ℝ) = Ioc 0 (Real.sqrt x) ∪ Ioi (Real.sqrt x) :=
      (Ioc_union_Ioi_eq_Ioi hspos.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (Real.sqrt x)) (Ioi (Real.sqrt x)) :=
      Set.disjoint_left.mpr fun _ ha1 ha2 ↦ not_lt_of_ge ha1.2 ha2
    rw [hsplit, lintegral_union measurableSet_Ioi hdisj]
    have h1 : ∫⁻ a : ℝ in Ioc 0 (Real.sqrt x), ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) =
        ENNReal.ofReal (4 * Real.sqrt x) := by
      have hcon : ∀ a ∈ Ioc (0 : ℝ) (Real.sqrt x),
          ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) = ENNReal.ofReal 4 := by
        intro a ha
        have ha2 : a ^ 2 ≤ x := by
          have := pow_le_pow_left₀ ha.1.le ha.2 2
          rwa [Real.sq_sqrt hx] at this
        rw [min_eq_right ha2, mul_div_cancel_right₀ _ (pow_pos ha.1 2).ne']
      rw [setLIntegral_congr_fun measurableSet_Ioc hcon, setLIntegral_const,
        Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h2 : ∫⁻ a : ℝ in Ioi (Real.sqrt x), ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) =
        ENNReal.ofReal (4 * Real.sqrt x) := by
      have hcon : ∀ a ∈ Ioi (Real.sqrt x),
          ENNReal.ofReal (4 * min x (a ^ 2) / a ^ 2) =
            ENNReal.ofReal (4 * x * a ^ (-2 : ℝ)) := by
        intro a ha
        have ha2 : x ≤ a ^ 2 := by
          have := pow_le_pow_left₀ hspos.le ha.le 2
          rwa [Real.sq_sqrt hx] at this
        have ha_pos : 0 < a := hspos.trans ha
        rw [min_eq_left ha2]; congr 1
        rw [Real.rpow_neg ha_pos.le, Real.rpow_two, div_eq_mul_inv, mul_assoc]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcon]
      have hint :
          IntegrableOn (fun a : ℝ ↦ 4 * x * a ^ (-2 : ℝ)) (Ioi (Real.sqrt x)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hspos).const_mul (4 * x)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (hspos.trans ha).le _)),
        integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hspos]
      congr 1
      have hr : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [hr, Real.rpow_neg_one, neg_div, div_neg_eq_neg_div, div_one, neg_neg]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
      field_simp [hspos.ne']; linarith
    rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}

/-- **Burkholder–Davis–Gundy $p = 1$ inequality** for multidimensional Brownian Itô integrals
with explicit constant `9`:
`∫ ω, sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ∂P ≤
  9 * ∫ ω, Real.sqrt (multiItoQuadVar H T ω) ∂P`. -/
theorem integral_sSup_abs_indepMultiIto_le_bdg (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, BrownianIntegrable ℱ P (H i)) (T : ℝ≥0) :
    ∫ ω, sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) ∂P ≤
      9 * ∫ ω, Real.sqrt (multiItoQuadVar H T ω) ∂P := by
  classical
  have := hB.isProbabilityMeasure
  let M : ℝ≥0 → Ω → ℝ := indepMultiIto hB H
  let A : ℝ≥0 → Ω → ℝ := multiItoQuadVar H
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |M t ω|) '' Set.Icc 0 T)
  have hM_mart : Martingale M ℱ P := hB.martingale_indepMultiIto hc hH
  have hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω) := hB.ae_continuous_indepMultiIto hc hH
  have hS_lp : MemLp S 2 P :=
    hM_mart.memLp_sSup_abs_Icc hM_cont T (hB.memLp_indepMultiIto hc hH T)
  have hS_int : Integrable S P := (hS_lp.mono_exponent one_le_two).integrable le_rfl
  have hS_nonneg (ω : Ω) : 0 ≤ S ω :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hA_nonneg (t : ℝ≥0) (ω : Ω) : 0 ≤ A t ω := multiItoQuadVar_nonneg H t ω
  have hA_sm (t : ℝ≥0) : StronglyMeasurable[ℱ t] (A t) :=
    (isStronglyPredictable_multiItoQuadVar fun i ↦ (hH i).isStronglyPredictable).stronglyAdapted t
  have hAT_int : Integrable (A T) P := hB.integrable_multiItoQuadVar hc hH T
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (A T ω)) P :=
    (hAT_int.add (integrable_const (1 : ℝ))).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hAT_int.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [Real.sq_sqrt (hA_nonneg T ω), sq_nonneg (Real.sqrt (A T ω) - 1)])
  rcases eq_or_ne T 0 with rfl | hT0
  · have hS0 : S =ᵐ[P] 0 := by
      filter_upwards [hB.indepMultiIto_zero_time_ae_eq hc hH] with ω h0
      have h0' : M 0 ω = 0 := h0
      have himg : ((fun t : ℝ≥0 ↦ |M t ω|) '' Set.Icc 0 0) = {0} := by
        ext x; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨t, ht, hx⟩ ↦ hx ▸ by rw [le_antisymm ht.2 ht.1, h0', abs_zero],
          fun hx ↦ hx ▸ ⟨0, ⟨le_rfl, le_rfl⟩, by rw [h0', abs_zero]⟩⟩
      change sSup ((fun t : ℝ≥0 ↦ |M t ω|) '' Set.Icc 0 0) = 0
      rw [himg, csSup_singleton]
    rw [integral_congr_ae hS0]
    simp only [Pi.zero_apply, integral_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
  have hTpos : (0 : ℝ≥0) < T := pos_iff_ne_zero.mpr hT0
  have hA_cont_ae : ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) :=
    ae_continuous_multiItoQuadVar fun i ↦ (hH i).locallyBrownianIntegrable
  have hA_mono_ae : ∀ᵐ ω ∂P, Monotone (fun t ↦ A t ω) :=
    ae_monotone_multiItoQuadVar fun i ↦ (hH i).locallyBrownianIntegrable
  have htail (a : ℝ) (ha : 0 < a) :
      P {ω | a < S ω} ≤ P {ω | a ^ 2 ≤ A T ω} +
        ENNReal.ofReal (4 / a ^ 2) * ∫⁻ ω, ENNReal.ofReal (min (A T ω) (a ^ 2)) ∂P := by
    let g : ℕ → ℕ → ℝ≥0 := fun n k ↦ ((k : ℝ≥0) / (2 ^ n : ℝ≥0)) * T
    have hg0 (n : ℕ) : g n 0 = 0 := by simp [g]
    have hgN (n : ℕ) : g n (2 ^ n) = T := by apply NNReal.eq; dsimp only [g]; simp
    have hg_mono (n : ℕ) : StrictMonoOn (g n) (Set.Iic (2 ^ n)) := by
      intro i _ j _ hij
      have hlt : (i : ℝ≥0) < (j : ℝ≥0) := by exact_mod_cast hij
      exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt (by positivity)) hTpos
    let τ : ℕ → Ω → ℝ≥0 := fun n ω ↦
      if h : (Finset.filter (fun k ↦ a ^ 2 ≤ A (g n k) ω) (Finset.Iic (2 ^ n))).Nonempty
      then g n ((Finset.filter (fun k ↦ a ^ 2 ≤ A (g n k) ω) (Finset.Iic (2 ^ n))).min' h)
      else T
    have hτ_val (n : ℕ) (ω : Ω) : ∃ j ≤ 2 ^ n, τ n ω = g n j := by
      by_cases h : (Finset.filter (fun k ↦ a ^ 2 ≤ A (g n k) ω) (Finset.Iic (2 ^ n))).Nonempty
      · exact ⟨_, Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1, by simp [τ, h]⟩
      · exact ⟨2 ^ n, le_rfl, by simp [τ, h, hgN n]⟩
    have hτ_le_T (n : ℕ) (ω : Ω) : τ n ω ≤ T := by
      obtain ⟨j, hj, hτj⟩ := hτ_val n ω
      exact hτj ▸ hgN n ▸ (hg_mono n).monotoneOn (Set.mem_Iic.mpr hj) (Set.mem_Iic.mpr le_rfl) hj
    have hτ_le_iff (n i : ℕ) (hi : i ≤ 2 ^ n) (ω : Ω) :
        τ n ω ≤ g n i ↔ i = 2 ^ n ∨ ∃ k ≤ i, a ^ 2 ≤ A (g n k) ω := by
      by_cases hiN : i = 2 ^ n
      · subst hiN; rw [hgN n]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hτ_le_T n ω⟩
      · simp only [hiN, false_or]
        by_cases hne :
            (Finset.filter (fun k ↦ a ^ 2 ≤ A (g n k) ω) (Finset.Iic (2 ^ n))).Nonempty
        · simp only [τ, hne, ↓reduceDIte]
          set m := (Finset.filter (fun k ↦ a ^ 2 ≤ A (g n k) ω) (Finset.Iic (2 ^ n))).min' hne
          have hm_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          have hm_le : m ≤ 2 ^ n := Finset.mem_Iic.mp hm_mem.1
          refine ⟨fun hle ↦ ⟨m, le_of_not_gt fun hgt ↦
              hle.not_gt (hg_mono n (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr hm_le) hgt), hm_mem.2⟩,
            fun ⟨k, hki, hka⟩ ↦ (hg_mono n).monotoneOn (Set.mem_Iic.mpr hm_le) (Set.mem_Iic.mpr hi)
              ((Finset.min'_le _ k (Finset.mem_filter.mpr
                ⟨Finset.mem_Iic.mpr (hki.trans hi), hka⟩)).trans hki)⟩
        · simp only [τ, hne, ↓reduceDIte]
          have hlt : g n i < T := hgN n ▸ hg_mono n (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr le_rfl)
            (lt_of_le_of_ne hi hiN)
          exact ⟨fun hle ↦ (hlt.not_ge hle).elim, fun ⟨k, hki, hka⟩ ↦
            (hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hki.trans hi), hka⟩⟩).elim⟩
    have hτ_stop_grid (n i : ℕ) (hi : i ≤ 2 ^ n) :
        MeasurableSet[ℱ (g n i)] {ω | τ n ω ≤ g n i} := by
      have heq : {ω | τ n ω ≤ g n i} =
          if i = 2 ^ n then Set.univ else ⋃ k ∈ Finset.Iic i, {ω | a ^ 2 ≤ A (g n k) ω} := by
        ext ω; change τ n ω ≤ g n i ↔ _; rw [hτ_le_iff n i hi ω]
        by_cases hiN : i = 2 ^ n <;> simp [hiN]
      rw [heq]; by_cases hiN : i = 2 ^ n
      · simp [hiN]
      · simp only [hiN, ↓reduceIte]
        refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
        have hki : k ≤ i := Finset.mem_Iic.mp hk
        exact ℱ.mono ((hg_mono n).monotoneOn (Set.mem_Iic.mpr (hki.trans hi)) (Set.mem_Iic.mpr hi)
          hki) _ ((hA_sm (g n k)).measurable measurableSet_Ici)
    have hτ_stop (n : ℕ) : IsStoppingTime ℱ (fun ω ↦ (τ n ω : WithTop ℝ≥0)) := by
      intro u
      let J := Finset.filter (fun i ↦ g n i ≤ u) (Finset.Iic (2 ^ n))
      have hJ_ne : J.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr (Nat.zero_le _), hg0 n ▸ zero_le⟩⟩
      let i₀ := J.max' hJ_ne
      have hi₀_mem := Finset.mem_filter.mp (Finset.max'_mem J hJ_ne)
      have hi₀_le : i₀ ≤ 2 ^ n := Finset.mem_Iic.mp hi₀_mem.1
      have heq : {ω | (τ n ω : WithTop ℝ≥0) ≤ u} = {ω | τ n ω ≤ g n i₀} := by
        ext ω; simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe]
        refine ⟨fun hle ↦ ?_, fun hle ↦ hle.trans hi₀_mem.2⟩
        obtain ⟨j, hj, hτj⟩ := hτ_val n ω
        have hj_mem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hj, hτj ▸ hle⟩
        exact hτj ▸ (hg_mono n).monotoneOn (Set.mem_Iic.mpr hj) (Set.mem_Iic.mpr hi₀_le)
          (Finset.le_max' J j hj_mem)
      rw [heq]; exact ℱ.mono hi₀_mem.2 _ (hτ_stop_grid n i₀ hi₀_le)
    have hstep (n : ℕ) :
        P {ω | a < S ω} ≤ P {ω | a ^ 2 ≤ A T ω} +
          ENNReal.ofReal (4 / a ^ 2) * ENNReal.ofReal (∫ ω, A (τ n ω) ω ∂P) := by
      let τw : Ω → WithTop ℝ≥0 := fun ω ↦ (τ n ω : WithTop ℝ≥0)
      let Hτ : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ if (s : WithTop ℝ≥0) ≤ τw ω then H i s ω else 0
      have hHτ_bi (i : ι) : BrownianIntegrable ℱ P (Hτ i) := (hH i).ite_le (hτ_stop n)
      let Mτ : ℝ≥0 → Ω → ℝ := indepMultiIto hB Hτ
      let Sₙ : Ω → ℝ := fun ω ↦ sSup ((fun s ↦ |Mτ s ω|) '' Set.Icc 0 T)
      have hMτ_stop : stoppedProcess M τw ≡ᵐ[P] Mτ :=
        hB.stoppedProcess_indepMultiIto_indist hc hH (hτ_stop n)
      have hAτ_stop : stoppedProcess A τw ≡ᵐ[P] multiItoQuadVar Hτ :=
        stoppedProcess_multiItoQuadVar_indist (fun i ↦ (hH i).locallyBrownianIntegrable) τw
      have hSn_lp : MemLp Sₙ 2 P :=
        (hB.martingale_indepMultiIto hc hHτ_bi).memLp_sSup_abs_Icc
          (hB.ae_continuous_indepMultiIto hc hHτ_bi) T (hB.memLp_indepMultiIto hc hHτ_bi T)
      have hdoob : ∫ ω, Sₙ ω ^ 2 ∂P ≤ 4 * ∫ ω, A (τ n ω) ω ∂P := by
        have hd := (hB.martingale_indepMultiIto hc hHτ_bi).integral_sq_sSup_abs_Icc_le
          (hB.ae_continuous_indepMultiIto hc hHτ_bi) T (hB.memLp_indepMultiIto hc hHτ_bi T)
        rw [hB.integral_sq_indepMultiIto hc hHτ_bi T] at hd
        refine hd.trans_eq (congrArg (4 * ·) (integral_congr_ae ?_))
        filter_upwards [hAτ_stop.ae_eq_eval T] with ω hω
        rw [← hω, stoppedProcess_eq_of_ge (τ := τw) (WithTop.coe_le_coe.mpr (hτ_le_T n ω))]; rfl
      have hsub_ae : ({ω | a < S ω} : Set Ω) ≤ᵐ[P] ({ω | a ^ 2 ≤ A T ω} ∪ {ω | a < Sₙ ω}) := by
        filter_upwards [hA_mono_ae, hMτ_stop] with ω hmono hstop hSω
        by_cases hAT : a ^ 2 ≤ A T ω
        · exact Or.inl hAT
        · right
          have hτT : τ n ω = T := by
            by_cases hne : (Finset.filter (fun k ↦ a ^ 2 ≤ A (g n k) ω)
                (Finset.Iic (2 ^ n))).Nonempty
            · obtain ⟨k, hk⟩ := hne
              have hk' := Finset.mem_filter.mp hk
              have hleT : g n k ≤ T := hgN n ▸ (hg_mono n).monotoneOn
                (Set.mem_Iic.mpr (Finset.mem_Iic.mp hk'.1)) (Set.mem_Iic.mpr le_rfl)
                (Finset.mem_Iic.mp hk'.1)
              exact (hAT (hk'.2.trans (hmono hleT))).elim
            · simp [τ, hne]
          have hSn_eq : Sₙ ω = S ω := by
            dsimp only [Sₙ, S]; congr 1; ext x; simp only [Set.mem_image, Set.mem_Icc]
            refine ⟨fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, ?_⟩, fun ⟨s, hs, hx⟩ ↦ ⟨s, hs, ?_⟩⟩
            · have hs_le : (s : WithTop ℝ≥0) ≤ τw ω := WithTop.coe_le_coe.mpr (hτT ▸ hs.2)
              simpa only [← hstop s, stoppedProcess_eq_of_le hs_le] using hx
            · have hs_le : (s : WithTop ℝ≥0) ≤ τw ω := WithTop.coe_le_coe.mpr (hτT ▸ hs.2)
              simpa only [← hstop s, stoppedProcess_eq_of_le hs_le] using hx
          change a < Sₙ ω; rwa [hSn_eq]
      have hmarkov : P {ω | a < Sₙ ω} ≤
          ENNReal.ofReal (4 / a ^ 2) * ENNReal.ofReal (∫ ω, A (τ n ω) ω ∂P) := by
        have hinc : {ω | a < Sₙ ω} ⊆
            {ω | ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal (Sₙ ω ^ 2)} :=
          fun ω hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le hω.le 2)
        have hmk := mul_meas_ge_le_lintegral₀ (μ := P)
          (hSn_lp.integrable_sq.aemeasurable.ennreal_ofReal) (ENNReal.ofReal (a ^ 2))
        have hpos_e : ENNReal.ofReal (a ^ 2) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha)).ne'
        have hle1 : P {ω | a < Sₙ ω} ≤
            (ENNReal.ofReal (a ^ 2))⁻¹ * ∫⁻ ω, ENNReal.ofReal (Sₙ ω ^ 2) ∂P := by
          have hle' := mul_le_mul' (le_refl (ENNReal.ofReal (a ^ 2))⁻¹) hmk
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos_e ENNReal.ofReal_ne_top, one_mul] at hle'
          exact (measure_mono hinc).trans hle'
        rw [← ofReal_integral_eq_lintegral_ofReal hSn_lp.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)] at hle1
        refine hle1.trans ?_
        rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos ha),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / a ^ 2)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul := mul_le_mul_of_nonneg_left hdoob (inv_nonneg.mpr (sq_nonneg a))
        linarith [show (a ^ 2)⁻¹ * (4 * ∫ ω, A (τ n ω) ω ∂P) =
          4 / a ^ 2 * ∫ ω, A (τ n ω) ω ∂P by ring]
      exact ((measure_mono_ae hsub_ae).trans (measure_union_le _ _)).trans
        (add_le_add le_rfl hmarkov)
    have hAτ_tendsto : Tendsto (fun n ↦ ∫ ω, A (τ n ω) ω ∂P) atTop
        (𝓝 (∫ ω, min (A T ω) (a ^ 2) ∂P)) := by
      have hAτ_asm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ A (τ n ω) ω) P := by
        let Hτ : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦
          if (s : WithTop ℝ≥0) ≤ (τ n ω : WithTop ℝ≥0) then H i s ω else 0
        have hbi : ∀ i, BrownianIntegrable ℱ P (Hτ i) := fun i ↦ (hH i).ite_le (hτ_stop n)
        refine (hB.integrable_multiItoQuadVar hc hbi T).aestronglyMeasurable.congr ?_
        filter_upwards [(stoppedProcess_multiItoQuadVar_indist
            (fun i ↦ (hH i).locallyBrownianIntegrable) (fun ω ↦ (τ n ω : WithTop ℝ≥0))).ae_eq_eval
            T] with ω hω
        rw [← hω, stoppedProcess_eq_of_ge (τ := fun ω' ↦ (τ n ω' : WithTop ℝ≥0))
          (WithTop.coe_le_coe.mpr (hτ_le_T n ω))]; rfl
      refine tendsto_integral_of_dominated_convergence (A T) hAτ_asm hAT_int (fun n ↦ ?_) ?_
      · filter_upwards [hA_mono_ae] with ω hmono
        rw [Real.norm_of_nonneg (hA_nonneg (τ n ω) ω)]
        exact hmono (hτ_le_T n ω)
      · filter_upwards [hA_cont_ae, hA_mono_ae] with ω hcont hmono
        have hA_uc := isCompact_Icc.uniformContinuousOn_of_continuous
          (hcont.comp continuous_real_toNNReal).continuousOn (s := Set.Icc (0 : ℝ) T)
        by_cases hAT : A T ω < a ^ 2
        · rw [min_eq_left hAT.le]
          refine tendsto_const_nhds.congr fun n ↦ ?_; symm
          have hne : ¬ (Finset.filter (fun k ↦ a ^ 2 ≤ A (g n k) ω)
              (Finset.Iic (2 ^ n))).Nonempty := by
            rintro ⟨k, hk⟩
            have hk' := Finset.mem_filter.mp hk
            have hleT : g n k ≤ T := hgN n ▸ (hg_mono n).monotoneOn
              (Set.mem_Iic.mpr (Finset.mem_Iic.mp hk'.1)) (Set.mem_Iic.mpr le_rfl)
              (Finset.mem_Iic.mp hk'.1)
            linarith [hk'.2, hmono hleT, hAT]
          simp [τ, hne]
        · have hge : a ^ 2 ≤ A T ω := le_of_not_gt hAT
          rw [min_eq_right hge]
          refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
          obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hA_uc ε hε
          obtain ⟨n₀, hn₀⟩ :=
            exists_pow_lt_of_lt_one (div_pos hδpos (NNReal.coe_pos.mpr hTpos))
              (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨n₀, fun n hn ↦ ?_⟩
          have hne : (Finset.filter (fun k ↦ a ^ 2 ≤ A (g n k) ω)
              (Finset.Iic (2 ^ n))).Nonempty :=
            ⟨2 ^ n, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl, hgN n ▸ hge⟩⟩
          set m := (Finset.filter (fun k ↦ a ^ 2 ≤ A (g n k) ω) (Finset.Iic (2 ^ n))).min' hne
          have hm_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          have hm_le : m ≤ 2 ^ n := Finset.mem_Iic.mp hm_mem.1
          have hm_ge : a ^ 2 ≤ A (g n m) ω := hm_mem.2
          have hτ_eq : τ n ω = g n m := by simp [τ, hne, m]
          rw [hτ_eq]
          have hm_pos : 0 < m := by
            by_contra hm0; push Not at hm0
            have hm0' : m = 0 := Nat.eq_zero_of_le_zero hm0
            have hA0 : A (g n 0) ω = 0 := by simp [A, hg0 n]
            rw [hm0', hA0] at hm_ge
            linarith [sq_pos_of_pos ha]
          have hprev : A (g n (m - 1)) ω < a ^ 2 := by
            by_contra hge'; push Not at hge'
            have hle_min : m ≤ m - 1 := Finset.min'_le _ (m - 1) (Finset.mem_filter.mpr
              ⟨Finset.mem_Iic.mpr (by omega), hge'⟩)
            omega
          have hdist_t : dist (g n m : ℝ) (g n (m - 1) : ℝ) < δ := by
            have hsub : (g n m : ℝ) - (g n (m - 1) : ℝ) = (T : ℝ) * (2 ^ n : ℝ)⁻¹ := by
              have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
                simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
              simp only [g, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
                NNReal.coe_ofNat, hcast]
              field_simp; ring
            rw [Real.dist_eq, hsub, abs_of_nonneg (by positivity)]
            have hpow : (2 ^ n : ℝ)⁻¹ < δ / (T : ℝ) := by
              have hmon : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n₀ :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
              have hrew : (1 / 2 : ℝ) ^ n = (2 ^ n : ℝ)⁻¹ := by rw [one_div, inv_pow]
              linarith
            linarith [(lt_div_iff₀ (NNReal.coe_pos.mpr hTpos)).mp hpow]
          have htm_mem : (g n m : ℝ) ∈ Set.Icc (0 : ℝ) T :=
            ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (hgN n ▸ (hg_mono n).monotoneOn
              (Set.mem_Iic.mpr hm_le) (Set.mem_Iic.mpr le_rfl) hm_le)⟩
          have htm1_mem : (g n (m - 1) : ℝ) ∈ Set.Icc (0 : ℝ) T :=
            ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (hgN n ▸ (hg_mono n).monotoneOn
              (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega))⟩
          have hdiff := hδ _ htm_mem _ htm1_mem hdist_t
          simp only [Function.comp_apply, Real.toNNReal_coe] at hdiff
          rw [Real.dist_eq, abs_lt] at hdiff
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm_ge)]
          linarith
    have hlim_rhs : Tendsto (fun n ↦ P {ω | a ^ 2 ≤ A T ω} +
        ENNReal.ofReal (4 / a ^ 2) * ENNReal.ofReal (∫ ω, A (τ n ω) ω ∂P)) atTop
        (𝓝 (P {ω | a ^ 2 ≤ A T ω} +
          ENNReal.ofReal (4 / a ^ 2) * ENNReal.ofReal (∫ ω, min (A T ω) (a ^ 2) ∂P))) :=
      tendsto_const_nhds.add
        (ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp hAτ_tendsto)
          (Or.inr ENNReal.ofReal_ne_top))
    have hle_lim := ge_of_tendsto' hlim_rhs hstep
    have hmin_int : Integrable (fun ω ↦ min (A T ω) (a ^ 2)) P :=
      hAT_int.mono' (hAT_int.aestronglyMeasurable.inf aestronglyMeasurable_const)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (hA_nonneg T ω) (sq_nonneg a))]
          exact min_le_left _ _)
    rwa [ofReal_integral_eq_lintegral_ofReal hmin_int
      (.of_forall fun ω ↦ le_min (hA_nonneg T ω) (sq_nonneg a))] at hle_lim
  have hS_lint : ∫⁻ ω, ENNReal.ofReal (S ω) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (9 * Real.sqrt (A T ω)) ∂P := by
    rw [lintegral_eq_lintegral_meas_lt P (.of_forall hS_nonneg) hS_int.aemeasurable]
    have hstep1 : ∫⁻ a in Ioi (0 : ℝ), P {ω | a < S ω} ≤
        ∫⁻ a in Ioi (0 : ℝ), (P {ω | a ≤ Real.sqrt (A T ω)} +
          ENNReal.ofReal (4 / a ^ 2) * ∫⁻ ω, ENNReal.ofReal (min (A T ω) (a ^ 2)) ∂P) := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun a ha ↦ ?_)
      have hset : {ω | a ^ 2 ≤ A T ω} = {ω | a ≤ Real.sqrt (A T ω)} := by
        ext ω; simp only [Set.mem_ofPred_eq]; exact (Real.le_sqrt ha.le (hA_nonneg T ω)).symm
      simpa only [hset] using htail a ha
    refine hstep1.trans ?_
    have hm1 : Measurable fun a : ℝ ↦ P {ω | a ≤ Real.sqrt (A T ω)} :=
      Antitone.measurable fun _ _ hab ↦ measure_mono fun _ hω ↦ hab.trans hω
    rw [lintegral_add_left hm1]
    have hterm1 : ∫⁻ a in Ioi (0 : ℝ), P {ω | a ≤ Real.sqrt (A T ω)} =
        ∫⁻ ω, ENNReal.ofReal (Real.sqrt (A T ω)) ∂P :=
      (lintegral_eq_lintegral_meas_le P (.of_forall fun _ ↦ Real.sqrt_nonneg _)
        hsqrt_int.aemeasurable).symm
    have hterm2 : ∫⁻ a in Ioi (0 : ℝ),
        ENNReal.ofReal (4 / a ^ 2) * (∫⁻ ω, ENNReal.ofReal (min (A T ω) (a ^ 2)) ∂P) =
        ∫⁻ ω, ENNReal.ofReal (8 * Real.sqrt (A T ω)) ∂P := by
      have hpull (a : ℝ) (_ : a ∈ Ioi (0 : ℝ)) :
          ENNReal.ofReal (4 / a ^ 2) * (∫⁻ ω, ENNReal.ofReal (min (A T ω) (a ^ 2)) ∂P) =
            ∫⁻ ω, ENNReal.ofReal (4 * min (A T ω) (a ^ 2) / a ^ 2) ∂P := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / a ^ 2)]; congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hpull]
      have hprod_meas : AEMeasurable
          (fun p : ℝ × Ω ↦ ENNReal.ofReal (4 * min (A T p.2) (p.1 ^ 2) / p.1 ^ 2))
          ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
        have hA_meas : Measurable (A T) := ((hA_sm T).mono (ℱ.le T)).measurable
        exact (ENNReal.continuous_ofReal.measurable.comp
          (((measurable_const.mul ((hA_meas.comp measurable_snd).min
            (measurable_fst.pow_const 2))).div (measurable_fst.pow_const 2)))).aemeasurable
      rw [lintegral_lintegral_swap hprod_meas]
      exact lintegral_congr fun ω ↦ lintegral_min_div_sq (hA_nonneg T ω)
    have hm_sqrt : Measurable (fun ω ↦ ENNReal.ofReal (Real.sqrt (A T ω))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp ((hA_sm T).mono (ℱ.le T)).measurable)
    rw [hterm1, hterm2, ← lintegral_add_left hm_sqrt]
    refine (lintegral_congr fun ω ↦ ?_).le
    rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    congr 1; ring
  have hL := ofReal_integral_eq_lintegral_ofReal hS_int (.of_forall hS_nonneg)
  have hR := ofReal_integral_eq_lintegral_ofReal (hsqrt_int.const_mul 9)
    (.of_forall fun _ ↦ mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [← hL, ← hR, integral_const_mul] at hS_lint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ Real.sqrt_nonneg _))).mp hS_lint

end MultiBdgOne

end IsFilteredIndepPreBrownian

end ProbabilityTheory

end
end
