module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.ExponentialMartingale
public import PaperLib.Probability.StochasticCalculus.MultiIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Multidimensional Paul Lévy Martingale Characterization of Brownian Motion

This module proves the multidimensional Paul Lévy martingale characterization of independent
filtered Brownian motion (`ProbabilityTheory.IsFilteredIndepPreBrownian`) on arbitrary raw
filtrations without right-continuity or null-completion hypotheses, together with its canonical
corollary for row-orthonormal Itô integral transformations and concrete `[Nontrivial]` witnesses on
`MultiWienerSpace (Fin 2)`:

1. **Cross-martingale to joint complex Lévy exponential martingale
   (`ProbabilityTheory.martingale_jointLevyComplexExp_of_cross_martingale`)**:
   for an `ℱ`-adapted coordinate family `W : ι → ℝ≥0 → Ω → ℝ` (`[Fintype ι]`) with a.s.
   continuous paths, `W i 0 =ᵐ[P] 0`, each `W i` a square-integrable `ℱ`-martingale whose
   compensated square `W i ^ 2 - t` is an `ℱ`-martingale, and each cross-product `W i * W j`
   (`i ≠ j`) an `ℱ`-martingale, normalizing any nonzero linear combination `∑ i, θ i * W i` by
   `‖θ‖₂` reduces the claim to the one-dimensional Lévy exponential characterization.
2. **Joint complex Lévy exponential martingale to `IsFilteredIndepPreBrownian`
   (`ProbabilityTheory.isFilteredIndepPreBrownian_of_forall_martingale_jointLevyComplexExp`)**:
   specializing `θ` to coordinate multiples yields `IsFilteredPreBrownianReal` for every
   coordinate, while conditional Fourier inversion on `EuclideanSpace ℝ ι` (`Measure.ext_of_charFun`
   and `iIndepFun_iff_charFun_pi`) proves both mutual independence of the increment coordinates and
   independence of the increment vector from `ℱ s`.
3. **Full multidimensional Lévy characterization
   (`ProbabilityTheory.multidim_levy_characterization_tfae`,
   `ProbabilityTheory.isFilteredIndepPreBrownian_iff_martingale_cross`)**:
   equivalence between `IsFilteredIndepPreBrownian ℱ W P`, the joint complex Lévy exponential
   martingale family `∀ θ : ι → ℝ, Martingale (jointLevyComplexExp θ W) ℱ P`, and the
   square-integrable coordinate/cross-product martingale characterization, plus the direct
   `IsBrownianVector` criterion (`ProbabilityTheory.isBrownianVector_of_martingale_cross`).
4. **Row-orthonormal Itô integral transformation
   (`ProbabilityTheory.isFilteredIndepPreBrownian_of_rowOrthonormal_itoIntegral`)**:
   row-orthonormal strongly predictable Itô integrals against an independent filtered Brownian
   motion form a continuous independent filtered Brownian motion relative to the same filtration.
5. **Domain-authentic `[Nontrivial]` witnesses on `MultiWienerSpace (Fin 2)`**:
   orthogonal rotation of the canonical coordinate Brownian motions as a positive witness and
   duplicated coordinates `(W 0, W 0)` as a negative witness failing the cross-product martingale
   condition while satisfying all coordinatewise Brownian hypotheses.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_jointLevyComplexExp`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.toIsPreBrownianVector`
* `ProbabilityTheory.isFilteredIndepPreBrownian_of_forall_martingale_jointLevyComplexExp`
* `ProbabilityTheory.isFilteredIndepPreBrownian_iff_forall_martingale_jointLevyComplexExp`
* `ProbabilityTheory.isBrownianVector_of_forall_martingale_jointLevyComplexExp`
* `ProbabilityTheory.martingale_jointLevyComplexExp_of_cross_martingale`
* `ProbabilityTheory.multidim_levy_characterization_tfae`
* `ProbabilityTheory.isFilteredIndepPreBrownian_iff_martingale_cross`
* `ProbabilityTheory.forall_martingale_jointLevyComplexExp_iff_martingale_cross`
* `ProbabilityTheory.isBrownianVector_of_martingale_cross`
* `ProbabilityTheory.isFilteredIndepPreBrownian_of_rowOrthonormal_itoIntegral`
* `ProbabilityTheory.exists_nontrivial_multidim_levy_characterization`
* `ProbabilityTheory.exists_nontrivial_coord_brownian_not_isFilteredIndepPreBrownian`

## References

* F. Fatehi, Y. N. Kyrychko, K. B. Blyuss, *A new approach to simulating stochastic delayed
  systems*, arXiv:2305.04056 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Private martingale and Fourier-analytic helpers -/

section PrivateHelpers

private lemma norm_cexp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_im, sub_self, Real.exp_zero]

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

private lemma setIntegral_cexp_sub_eq_of_martingale_jointLevyComplexExp
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hadp : ∀ i, Adapted ℱ (W i))
    (hmart : ∀ θ : ι → ℝ, Martingale (jointLevyComplexExp θ W) ℱ P)
    (θ : ι → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, Complex.exp (Complex.I * ∑ i : ι, (θ i : ℂ) *
        ((W i t ω - W i s ω : ℝ) : ℂ)) ∂P =
      (P.real A : ℂ) * ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (θ i : ℂ) ^ 2 *
        (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
  have hmartθ := hmart θ
  have hW_sm (i : ι) (u : ℝ≥0) : StronglyMeasurable[ℱ u] (W i u) :=
    (hadp i u).stronglyMeasurable
  let f₀ : Ω → ℂ := A.indicator (fun _ ↦ (1 : ℂ))
  have hf₀_sm : StronglyMeasurable[ℱ s] f₀ := stronglyMeasurable_const.indicator hA
  let g (ω : Ω) : ℂ := Complex.exp (-(Complex.I * ∑ i : ι, (θ i : ℂ) * (W i s ω : ℂ) +
    (1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) * (t : ℂ)))
  have hg_sm : StronglyMeasurable[ℱ s] g :=
    Complex.continuous_exp.comp_stronglyMeasurable
      ((((Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (Complex.continuous_ofReal.comp_stronglyMeasurable (hW_sm i s)).const_mul _).const_mul _)
        |>.add stronglyMeasurable_const).neg)
  have hce_g : P[fun ω ↦ g ω * jointLevyComplexExp θ W t ω | ℱ s] =ᵐ[P]
      fun ω ↦ g ω * jointLevyComplexExp θ W s ω := by
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (ℱ.le s) hg_sm (hmartθ.integrable t)
      (Real.exp (-(1 / 2 * (∑ i : ι, θ i ^ 2) * (t : ℝ))))
      (.of_forall fun ω ↦ by
        dsimp only [g]; rw [Complex.norm_exp]; refine le_of_eq (congrArg Real.exp ?_)
        have hcast : -(Complex.I * ∑ i : ι, (θ i : ℂ) * (W i s ω : ℂ) +
            (1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) * (t : ℂ)) =
            -(Complex.I * ((∑ i : ι, θ i * W i s ω : ℝ) : ℂ) +
              ((1 / 2 * (∑ i : ι, θ i ^ 2) * (t : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
        rw [hcast, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, zero_add, Complex.ofReal_re])
    filter_upwards [hpull, hmartθ.condExp_ae_eq hst] with ω hp hm_ce
    dsimp only [ContinuousLinearMap.mul_apply'] at hp; rw [hp, hm_ce]
  let dW (ω : Ω) : ℂ :=
    Complex.exp (Complex.I * ∑ i : ι, (θ i : ℂ) * ((W i t ω - W i s ω : ℝ) : ℂ))
  have hdW_eq (ω : Ω) : dW ω = g ω * jointLevyComplexExp θ W t ω := by
    rw [jointLevyComplexExp_eq_exp]; dsimp only [dW, g]; rw [← Complex.exp_add]; congr 1
    simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]; ring
  have hrhs_eq (ω : Ω) : g ω * jointLevyComplexExp θ W s ω =
      Complex.exp (-(1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) *
        (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
    rw [jointLevyComplexExp_eq_exp]; dsimp only [g]; rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hdW_int : Integrable dW P := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun ω ↦ ?_)
    · exact (Complex.continuous_exp.comp_stronglyMeasurable ((Finset.stronglyMeasurable_fun_sum _
        fun i _ ↦ (Complex.continuous_ofReal.comp_stronglyMeasurable (((hW_sm i t).mono
          (ℱ.le t)).sub ((hW_sm i s).mono (ℱ.le s)))).const_mul _).const_mul _))
        |>.aestronglyMeasurable
    · dsimp only [dW]
      have hcast : Complex.I * ∑ i : ι, (θ i : ℂ) * ((W i t ω - W i s ω : ℝ) : ℂ) =
          Complex.I * ((∑ i : ι, θ i * (W i t ω - W i s ω) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, norm_cexp_I_mul_ofReal]
  have hce_dW : P[dW | ℱ s] =ᵐ[P]
      fun _ ↦ Complex.exp (-(1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) *
        (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
    rw [show dW = fun ω ↦ g ω * jointLevyComplexExp θ W t ω from funext hdW_eq]
    exact hce_g.trans (.of_forall hrhs_eq)
  have hce_prod := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    (ℱ.le s) hf₀_sm hdW_int 1 (.of_forall fun ω ↦ by
      dsimp only [f₀]; by_cases hω : ω ∈ A <;> simp [hω])
  calc ∫ ω in A, dW ω ∂P
      = ∫ ω, f₀ ω * dW ω ∂P := by
        rw [← integral_indicator (ℱ.le s A hA)]
        exact integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [f₀, hω])
    _ = ∫ ω, P[fun ω' ↦ f₀ ω' * dW ω' | ℱ s] ω ∂P := (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, f₀ ω * Complex.exp (-(1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hce_prod, hce_dW] with ω hp hd
        dsimp only [ContinuousLinearMap.mul_apply'] at hp; rw [hp, hd]
    _ = (∫ ω, f₀ ω ∂P) * Complex.exp (-(1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := integral_mul_const _ _
    _ = (P.real A : ℂ) * ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (θ i : ℂ) ^ 2 *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
        congr 1
        · dsimp only [f₀]
          rw [integral_indicator (ℱ.le s A hA), setIntegral_const, Complex.real_smul, mul_one]
        · rw [← Complex.exp_sum]; congr 1; simp [← Finset.mul_sum, ← Finset.sum_mul]

private lemma isFilteredIndepPreBrownian_multiWienerCoord (κ : Type*) [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) := by
  refine ⟨inferInstance, fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  refine indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst) ?_
  rintro A ⟨B, hB, rfl⟩
  have hm : @Measurable (MultiWienerSpace κ) (κ → ℝ)
      (⨆ k : κ, MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance)
      inferInstance (fun ω (k : κ) ↦ multiWienerCoord k t ω - multiWienerCoord k s ω) := by
    refine @measurable_pi_iff (MultiWienerSpace κ) _ _
      (⨆ k : κ, MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance) _ |>.mpr fun k ↦ ?_
    exact (comap_measurable (multiWienerCoord k t - multiWienerCoord k s)).mono
      (le_iSup (fun j : κ ↦ MeasurableSpace.comap
        (multiWienerCoord j t - multiWienerCoord j s) inferInstance) k) le_rfl
  exact hB.preimage hm

end PrivateHelpers

/-! ### Joint Lévy exponential martingale characterization -/

section JointLevyExponential

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}

/-- **Forward exponential martingale property**: for any filtered independent pre-Brownian motion
`W` relative to `ℱ` under `P`, `jointLevyComplexExp θ W` is a complex `(ℱ, P)`-martingale for
every frequency vector `θ : ι → ℝ`. -/
theorem IsFilteredIndepPreBrownian.martingale_jointLevyComplexExp
    (hW : IsFilteredIndepPreBrownian ℱ W P) (θ : ι → ℝ) :
    Martingale (jointLevyComplexExp θ W) ℱ P := by
  have := hW.isProbabilityMeasure
  refine ⟨stronglyAdapted_jointLevyComplexExp hW.2.2.1 θ, fun {s t} hst ↦ ?_⟩
  let D : Ω → ι → ℝ := fun ω i ↦ W i t ω - W i s ω
  have hDm_i (i : ι) : Measurable (fun ω ↦ D ω i) :=
    ((hW.2.2.1 i t).mono (ℱ.le t) le_rfl).sub ((hW.2.2.1 i s).mono (ℱ.le s) le_rfl)
  have hDm : Measurable D := Measurable.of_eval hDm_i
  let Y : Ω → ℂ := fun ω ↦
    Complex.exp (Complex.I * ∑ i : ι, (θ i : ℂ) * (D ω i : ℂ) +
      (1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) * ((t : ℝ) - s))
  have hYm : StronglyMeasurable[MeasurableSpace.comap D inferInstance] Y := by
    refine (Complex.continuous_exp.measurable.comp ?_).stronglyMeasurable
    have hD_comap : Measurable[MeasurableSpace.comap D inferInstance] D := comap_measurable D
    have hsum_m : Measurable[MeasurableSpace.comap D inferInstance]
        (fun ω ↦ ∑ i : ι, (θ i : ℂ) * (D ω i : ℂ)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply i).comp hD_comap)).const_mul _
    exact (hsum_m.const_mul _).add_const _
  have hYbnd : ∀ ω, ‖Y ω‖ ≤ Real.exp ((∑ i : ι, θ i ^ 2) * ((t : ℝ) - s) / 2) := fun ω ↦ by
    dsimp only [Y]
    have heq : Complex.I * ∑ i : ι, (θ i : ℂ) * (D ω i : ℂ) +
        (1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) * ((t : ℝ) - s) =
        Complex.I * ((∑ i : ι, θ i * D ω i : ℝ) : ℂ) +
          (((∑ i : ι, θ i ^ 2) * ((t : ℝ) - s) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add, le_refl]
  have hYint : Integrable Y P :=
    Integrable.of_bound (hYm.mono hDm.comap_le).aestronglyMeasurable
      (Real.exp ((∑ i : ι, θ i ^ 2) * ((t : ℝ) - s) / 2)) (.of_forall hYbnd)
  have hprod : jointLevyComplexExp θ W t = fun ω ↦ jointLevyComplexExp θ W s ω * Y ω := by
    ext ω
    simp only [jointLevyComplexExp_eq_exp, Y, D, ← Complex.exp_add]
    congr 1
    simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    (ℱ.le s) (stronglyAdapted_jointLevyComplexExp hW.2.2.1 θ s) hYint
    (Real.exp ((∑ i : ι, θ i ^ 2) * (s : ℝ) / 2))
    (.of_forall fun ω ↦ (norm_jointLevyComplexExp θ W s ω).le)
  have hindep : P[Y | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, Y ω ∂P :=
    condExp_indep_eq hDm.comap_le (ℱ.le s) hYm (hW.2.2.2 hst).2
  have hintY : ∫ ω, Y ω ∂P = 1 := by
    have hYeq : Y = fun ω ↦ Complex.exp ((1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) * ((t : ℝ) - s)) *
        ∏ i : ι, Complex.exp ((θ i : ℂ) * (D ω i : ℂ) * Complex.I) := by
      ext ω; simp only [Y, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1; simp_rw [← Finset.sum_mul, mul_comm _ Complex.I, mul_assoc]; ring
    rw [hYeq, integral_const_mul]
    have hprod_int := (hW.2.2.2 hst).1.integral_fun_prod_comp
      (fun i ↦ (hDm_i i).aemeasurable)
      (fun i ↦ (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((θ i : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable)
    rw [hprod_int]
    have hfac (i : ι) :
        ∫ ω, Complex.exp ((θ i : ℂ) * ((W i t ω - W i s ω : ℝ) : ℂ) * Complex.I) ∂P =
          Complex.exp (-(1 / 2 : ℂ) * (θ i : ℂ) ^ 2 * ((t : ℝ) - s)) := by
      have hlaw := (hW.coord_isFilteredPreBrownianReal i).hasLaw_sub_of_le hst
      have hcf :
          ∫ ω, Complex.exp ((θ i : ℂ) * ((W i t ω - W i s ω : ℝ) : ℂ) * Complex.I) ∂P =
            charFun (gaussianReal 0 (t - s)) (θ i) := by
        rw [← hlaw.map_eq, charFun_apply_real,
          integral_map (φ := W i t - W i s) (hDm_i i).aemeasurable (by fun_prop)]
        rfl
      rw [hcf, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_sub hst,
        Complex.ofReal_sub]
      congr 1; ring
    simp_rw [hfac, ← Complex.exp_sum, ← Complex.exp_add]
    convert Complex.exp_zero
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [hprod]
  filter_upwards [hpull, hindep] with ω h1 h2
  dsimp only [ContinuousLinearMap.mul_apply'] at h1
  simpa [h2, hintY] using h1

/-- **Joint exponential-martingale characterization (converse)**: on any probability space
`(Ω, mΩ, P)` and raw filtration `ℱ`, if each coordinate `W i` is `ℱ`-adapted with `W i 0 =ᵐ[P] 0`
and `jointLevyComplexExp θ W` is a complex `(ℱ, P)`-martingale for every `θ : ι → ℝ`, then
`IsFilteredIndepPreBrownian ℱ W P` (without requiring path continuity). -/
theorem isFilteredIndepPreBrownian_of_forall_martingale_jointLevyComplexExp
    [IsProbabilityMeasure P] (hadp : ∀ i, Adapted ℱ (W i)) (h0 : ∀ i, W i 0 =ᵐ[P] 0)
    (hmart : ∀ θ : ι → ℝ, Martingale (jointLevyComplexExp θ W) ℱ P) :
    IsFilteredIndepPreBrownian ℱ W P := by
  classical
  have hcoord (i : ι) : IsFilteredPreBrownianReal ℱ (W i) P := by
    refine (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp (hadp i) (h0 i)).mpr
      fun r ↦ ?_
    have hm := hmart (Function.update 0 i r)
    have heq : jointLevyComplexExp (Function.update 0 i r) W = levyComplexExp r (W i) := by
      ext t ω
      rw [jointLevyComplexExp_apply, Finset.prod_eq_single i
        (fun j _ hji ↦ by
          rw [Function.update_of_ne hji, Pi.zero_apply, levyComplexExp_zero_left]; rfl)
        (fun h ↦ absurd (Finset.mem_univ i) h), Function.update_self]
    rwa [heq] at hm
  refine ⟨inferInstance, fun i ↦ (hcoord i).toIsPreBrownianReal, hadp, fun s t hst ↦ ?_⟩
  let ΔW (ω : Ω) (i : ι) : ℝ := W i t ω - W i s ω
  have hΔW_i_m (i : ι) : Measurable (fun ω ↦ ΔW ω i) :=
    ((hadp i t).mono (ℱ.le t) le_rfl).sub ((hadp i s).mono (ℱ.le s) le_rfl)
  have hΔW_m : Measurable ΔW := Measurable.of_eval hΔW_i_m
  let Y (ω : Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 (ΔW ω)
  have hY_m : Measurable Y :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp hΔW_m
  have hchar (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (P.restrict A).map Y =
        (P A) • ((Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2)) := by
    have : IsFiniteMeasure ((P A) •
        ((Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2))) :=
      ⟨by simp [smul_apply]⟩
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
    ext θ
    have hL : charFun ((P.restrict A).map Y) θ =
        (P.real A : ℂ) * ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp i : ℝ) : ℂ) ^ 2 *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      rw [charFun_eq_integral_innerProbChar, integral_map hY_m.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      have hin (ω : Ω) : BoundedContinuousFunction.innerProbChar θ (Y ω) =
          Complex.exp (Complex.I * ∑ i : ι, ((θ.ofLp i : ℝ) : ℂ) * (ΔW ω i : ℂ)) := by
        rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply]
        have hsum : (∑ i : ι, inner ℝ ((Y ω).ofLp i) (θ.ofLp i)) = ∑ i : ι, θ.ofLp i * ΔW ω i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, Y]
        rw [hsum]; congr 1; push_cast; ring
      simp_rw [hin]
      exact setIntegral_cexp_sub_eq_of_martingale_jointLevyComplexExp hadp hmart θ.ofLp hst hA
    have hR : charFun ((P A) •
          ((Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2))) θ =
        (P.real A : ℂ) * ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp i : ℝ) : ℂ) ^ 2 *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      rw [charFun_eq_integral_innerProbChar, integral_smul_measure,
        integral_map (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
      change (P.real A : ℂ) * ∫ x : ι → ℝ, BoundedContinuousFunction.innerProbChar θ
          (WithLp.toLp 2 x) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)) = _
      have hin_pi (x : ι → ℝ) : BoundedContinuousFunction.innerProbChar θ (WithLp.toLp 2 x) =
          ∏ i : ι, Complex.exp (((θ.ofLp i : ℝ) : ℂ) * (x i : ℂ) * Complex.I) := by
        rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply, ← Complex.exp_sum]
        congr 1
        have hsum : (∑ i : ι, inner ℝ ((WithLp.toLp 2 x).ofLp i) (θ.ofLp i)) =
            ∑ i : ι, θ.ofLp i * x i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]
        rw [hsum]; push_cast; rw [Finset.sum_mul]
      simp_rw [hin_pi]
      have hprod_int := (iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 (t - s))
        (X := fun (_ : ι) x ↦ x) (fun _ ↦ aemeasurable_id)).integral_fun_prod_comp
        (fun i ↦ (measurable_pi_apply i).aemeasurable)
        (fun i ↦ (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (((θ.ofLp i : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable)
      rw [hprod_int]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hm_eq := integral_map
        (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s))
        (φ := fun f : ι → ℝ ↦ f i)
        (f := fun x : ℝ ↦ Complex.exp (((θ.ofLp i : ℝ) : ℂ) * (x : ℂ) * Complex.I))
        (measurable_pi_apply i).aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (((θ.ofLp i : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
      rw [← hm_eq,
        (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 (t - s)) i).map_eq,
        ← charFun_apply_real, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_sub hst,
        Complex.ofReal_sub]
      congr 1; ring
    rw [hL, hR]
  have hchar_univ : P.map Y = (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2) :=
    by simpa only [Measure.restrict_univ, measure_univ, one_smul] using
      hchar Set.univ MeasurableSet.univ
  have hchar_smul (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (P.restrict A).map Y = (P A) • (P.map Y) := by
    rw [hchar A hA, hchar_univ]
  have hof_m : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable
  have hΔW_smul (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (P.restrict A).map ΔW = (P A) • (P.map ΔW) := by
    have h1 := congrArg (Measure.map WithLp.ofLp) (hchar_smul A hA)
    rw [Measure.map_map hof_m hY_m, Measure.map_smul, Measure.map_map hof_m hY_m] at h1
    · exact h1
    · exact hof_m.aemeasurable
  refine ⟨?_, ?_⟩
  · rw [iIndepFun_iff_charFun_pi (fun i ↦ (hΔW_i_m i).aemeasurable)]
    intro θ
    have hL : charFun (P.map Y) θ = ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) *
        ((θ.ofLp i : ℝ) : ℂ) ^ 2 * (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      rw [charFun_eq_integral_innerProbChar, integral_map hY_m.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      have hin (ω : Ω) : BoundedContinuousFunction.innerProbChar θ (Y ω) =
          Complex.exp (Complex.I * ∑ i : ι, ((θ.ofLp i : ℝ) : ℂ) * (ΔW ω i : ℂ)) := by
        rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply]
        have hsum : (∑ i : ι, inner ℝ ((Y ω).ofLp i) (θ.ofLp i)) = ∑ i : ι, θ.ofLp i * ΔW ω i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, Y]
        rw [hsum]; congr 1; push_cast; ring
      simp_rw [hin]
      have hce := setIntegral_cexp_sub_eq_of_martingale_jointLevyComplexExp hadp hmart
        θ.ofLp hst MeasurableSet.univ
      simpa only [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] using hce
    rw [hL]
    refine Finset.prod_congr rfl fun i _ ↦ Eq.symm ?_
    change charFun (P.map (W i t - W i s)) (θ.ofLp i) = _
    rw [((hcoord i).hasLaw_sub_of_le hst).map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_sub hst,
      Complex.ofReal_sub]
    congr 1; ring
  · rw [Indep_iff]
    intro B' A hB' hA
    obtain ⟨Bs, hBs, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB'
    have h1 := congrArg (fun μ : Measure (ι → ℝ) ↦ μ Bs) (hΔW_smul A hA)
    simp only [Measure.map_apply hΔW_m hBs, Measure.restrict_apply (hBs.preimage hΔW_m),
      smul_apply, smul_eq_mul] at h1
    rw [h1, mul_comm]

/-- **Joint exponential-martingale equivalence**: an `ℱ`-adapted family `W : ι → ℝ≥0 → Ω → ℝ`
with `W i 0 =ᵐ[P] 0` on a probability space `(Ω, mΩ, P)` is `IsFilteredIndepPreBrownian ℱ W P`
if and only if `jointLevyComplexExp θ W` is a complex `(ℱ, P)`-martingale for all `θ : ι → ℝ`. -/
theorem isFilteredIndepPreBrownian_iff_forall_martingale_jointLevyComplexExp
    [IsProbabilityMeasure P] (hadp : ∀ i, Adapted ℱ (W i)) (h0 : ∀ i, W i 0 =ᵐ[P] 0) :
    IsFilteredIndepPreBrownian ℱ W P ↔
      ∀ θ : ι → ℝ, Martingale (jointLevyComplexExp θ W) ℱ P :=
  ⟨fun hW θ ↦ hW.martingale_jointLevyComplexExp θ,
    isFilteredIndepPreBrownian_of_forall_martingale_jointLevyComplexExp hadp h0⟩

end JointLevyExponential

private lemma isPreBrownianVector_of_finite {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) : IsPreBrownianVector W P := by
  cases nonempty_fintype ι
  classical
  have := hW.isProbabilityMeasure
  have h0 (i : ι) : W i 0 =ᵐ[P] 0 :=
    (hW.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero
  have hW_m (i : ι) (u : ℝ≥0) : Measurable (W i u) :=
    (hW.2.2.1 i u).mono (ℱ.le u) le_rfl
  have hW_path_m (i : ι) : Measurable (fun ω t ↦ W i t ω) := measurable_pi_iff.mpr (hW_m i)
  have hgrid : ∀ (M : ℕ) (t : Fin (M + 1) → ℝ≥0), Monotone t → ∀ (c : ι → Fin M → ℝ),
      ∫ ω, Complex.exp (Complex.I * ∑ k : Fin M, ∑ i : ι, (c i k : ℂ) *
        ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ)) ∂P =
      ∏ k : Fin M, ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (c i k : ℂ) ^ 2 *
        (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
    intro M
    induction M with
    | zero =>
      intro t _ c
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Complex.exp_zero,
        Finset.prod_empty, integral_const, probReal_univ, Complex.real_smul,
        Complex.ofReal_one, one_mul]
    | succ M ih =>
      intro t ht c
      let t' : Fin (M + 1) → ℝ≥0 := t ∘ Fin.castSucc
      have ht' : Monotone t' := fun a b hab ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hab)
      let c' : ι → Fin M → ℝ := fun i k ↦ c i k.castSucc
      let s : ℝ≥0 := t (Fin.last M).castSucc
      let u : ℝ≥0 := t (Fin.last M).succ
      have hsu : s ≤ u := ht (Fin.castSucc_le_succ (Fin.last M))
      let X (ω : Ω) : ℂ := Complex.exp (Complex.I * ∑ k : Fin M, ∑ i : ι, (c' i k : ℂ) *
        ((W i (t' k.succ) ω - W i (t' k.castSucc) ω : ℝ) : ℂ))
      let Y (ω : Ω) : ℂ := Complex.exp (Complex.I * ∑ i : ι, (c i (Fin.last M) : ℂ) *
        ((W i u ω - W i s ω : ℝ) : ℂ))
      have hsplit : (fun ω ↦ Complex.exp (Complex.I * ∑ k : Fin (M + 1), ∑ i : ι, (c i k : ℂ) *
          ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ))) = fun ω ↦ X ω * Y ω := by
        ext ω
        rw [Fin.sum_univ_castSucc, mul_add, Complex.exp_add]
        congr 1
      have hX_fs : Measurable[ℱ s] X := by
        refine Complex.continuous_exp.measurable.comp ((Finset.measurable_sum Finset.univ fun k _ ↦
          Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _)
        have hks : t' k.succ ≤ s :=
          ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k.succ))
        have hkc : t' k.castSucc ≤ s := (ht' (Fin.castSucc_le_succ k)).trans hks
        exact (Complex.continuous_ofReal.measurable.comp
          (((hW.2.2.1 i (t' k.succ)).mono (ℱ.mono hks) le_rfl).sub
            ((hW.2.2.1 i (t' k.castSucc)).mono (ℱ.mono hkc) le_rfl))).const_mul _
      let Δ (ω : Ω) (i : ι) : ℝ := W i u ω - W i s ω
      have hY_comap : Measurable[MeasurableSpace.comap Δ inferInstance] Y := by
        refine Complex.continuous_exp.measurable.comp ((Finset.measurable_sum Finset.univ fun i _ ↦
          (Complex.continuous_ofReal.measurable.comp
            ((measurable_pi_apply i).comp (comap_measurable Δ))).const_mul _).const_mul _)
      have hXY : IndepFun X Y P := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_right
          (indep_of_indep_of_le_left (hW.2.2.2 hsu).2.symm hX_fs.comap_le)
          hY_comap.comap_le
      have hX_m : Measurable X := hX_fs.mono (ℱ.le s) le_rfl
      have hY_m : Measurable Y := by
        refine Complex.continuous_exp.measurable.comp ((Finset.measurable_sum Finset.univ fun i _ ↦
          (Complex.continuous_ofReal.measurable.comp
            ((hW_m i u).sub (hW_m i s))).const_mul _).const_mul _)
      rw [hsplit, hXY.integral_fun_mul_eq_mul_integral hX_m.aestronglyMeasurable
        hY_m.aestronglyMeasurable, ih t' ht' c']
      have hY_int : ∫ ω, Y ω ∂P = ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) *
          (c i (Fin.last M) : ℂ) ^ 2 * (((u : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
        have hce := setIntegral_cexp_sub_eq_of_martingale_jointLevyComplexExp hW.2.2.1
          hW.martingale_jointLevyComplexExp (fun i ↦ c i (Fin.last M)) hsu MeasurableSet.univ
        simpa only [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] using hce
      rw [hY_int, Fin.prod_univ_castSucc]
      simp only [t', c', s, u, Function.comp_apply, Fin.succ_castSucc]
  have hfin_indep (J : Finset ℝ≥0) : iIndepFun (fun i ω (j : J) ↦ W i j.val ω) P := by
    let S : Finset ℝ≥0 := insert 0 J
    have hScard : S.card = (S.card - 1) + 1 :=
      (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, Finset.mem_insert_self 0 J⟩)).symm
    let M : ℕ := S.card - 1
    let e : Fin (M + 1) ≃o S := S.orderIsoOfFin hScard
    let t : Fin (M + 1) → ℝ≥0 := fun k ↦ (e k).val
    have ht_mono : Monotone t := fun a b hab ↦ e.monotone hab
    let k0 : Fin (M + 1) := e.symm ⟨0, Finset.mem_insert_self 0 J⟩
    have ht0 : t 0 = 0 := by
      have hle : t 0 ≤ t k0 := ht_mono (Fin.zero_le k0)
      have hk0 : t k0 = 0 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨0, Finset.mem_insert_self 0 J⟩)
      rw [hk0] at hle
      exact le_bot_iff.mp hle
    let kOf (j : J) : Fin (M + 1) := e.symm ⟨j.val, Finset.mem_insert_of_mem j.property⟩
    have hkOf_eq (j : J) : t (kOf j) = j.val :=
      congrArg Subtype.val (e.apply_symm_apply ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
    let X (i : ι) (ω : Ω) : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j : J ↦ W i j.val ω)
    have hX_m (i : ι) : Measurable (X i) :=
      (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun j ↦ hW_m i j.val)
    have hX_ind : iIndepFun X P := by
      rw [iIndepFun_iff_charFun_pi (fun i ↦ (hX_m i).aemeasurable)]
      intro θ
      let c (i : ι) (j : J) : ℝ := (θ.ofLp i).ofLp j
      let d (i : ι) (k : Fin M) : ℝ := ∑ j : J, if k.val < (kOf j).val then c i j else 0
      have hlin (c' : ι → J → ℝ) (d' : ι → Fin M → ℝ)
          (hd : ∀ i k, d' i k = ∑ j : J, if k.val < (kOf j).val then c' i j else 0) :
          ∫ ω, Complex.exp (Complex.I * ∑ i : ι, ∑ j : J, (c' i j : ℂ) * (W i j.val ω : ℂ)) ∂P =
            ∏ k : Fin M, ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (d' i k : ℂ) ^ 2 *
              (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
        have hae : (fun ω ↦ Complex.exp (Complex.I * ∑ i : ι, ∑ j : J,
              (c' i j : ℂ) * (W i j.val ω : ℂ))) =ᵐ[P]
            fun ω ↦ Complex.exp (Complex.I * ∑ k : Fin M, ∑ i : ι, (d' i k : ℂ) *
              ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ)) := by
          filter_upwards [ae_all_iff.mpr h0] with ω hω0
          congr 2
          have hcoord (i : ι) :
              (∑ j : J, (c' i j : ℂ) * (W i j.val ω : ℂ)) =
              ∑ k : Fin M, (d' i k : ℂ) *
                ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ) := by
            have htele (j : J) : (W i j.val ω : ℂ) = ∑ k : Fin M, if k.val < (kOf j).val then
                ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ) else 0 := by
              have hsub (m : ℕ) (hm : m ≤ M) :
                  (∑ k : Fin M, if k.val < m then
                    (W i (t k.succ) ω - W i (t k.castSucc) ω) else 0) =
                  W i (t ⟨m, Nat.lt_succ_of_le hm⟩) ω - W i (t 0) ω := by
                induction m with
                | zero => simp
                | succ m ihm =>
                  let km : Fin M := ⟨m, hm⟩
                  have hsplit (k : Fin M) :
                      (if k.val < m + 1 then W i (t k.succ) ω - W i (t k.castSucc) ω else 0) =
                        (if k.val < m then W i (t k.succ) ω - W i (t k.castSucc) ω else 0) +
                          if k = km then W i (t km.succ) ω - W i (t km.castSucc) ω else 0 := by
                    by_cases h1 : k.val < m
                    · have hne : k ≠ km := fun h ↦ h1.not_ge (congrArg Fin.val h).ge
                      simp [h1, Nat.lt_succ_of_lt h1, hne]
                    · by_cases h2 : k = km
                      · subst h2; simp [km]
                      · have hnot : ¬ k.val < m + 1 := by
                          intro hlt; exact h2 (Fin.ext (by dsimp [km]; omega))
                        simp [h1, h2, hnot]
                  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ite_true, ihm (Nat.le_of_lt hm)]
                  change W i (t ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩) ω - W i (t 0) ω +
                    (W i (t ⟨m + 1, Nat.lt_succ_of_le hm⟩) ω -
                      W i (t ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩) ω) = _
                  ring
              have h0W : W i (t 0) ω = 0 := by rw [ht0]; exact hω0 i
              have hreal := hsub (kOf j).val (Nat.le_of_lt_succ (kOf j).isLt)
              rw [show (⟨(kOf j).val, Nat.lt_succ_of_le (Nat.le_of_lt_succ (kOf j).isLt)⟩ :
                  Fin (M + 1)) = kOf j from Fin.ext rfl, hkOf_eq j, h0W, sub_zero] at hreal
              have hc : (W i j.val ω : ℂ) = ((∑ k : Fin M, if k.val < (kOf j).val then
                  (W i (t k.succ) ω - W i (t k.castSucc) ω) else 0 : ℝ) : ℂ) :=
                congrArg ((↑) : ℝ → ℂ) hreal.symm
              rw [hc]; push_cast
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              split_ifs <;> simp
            simp_rw [htele, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hd i k]; push_cast; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
          exact (Finset.sum_congr rfl fun i _ ↦ hcoord i).trans Finset.sum_comm
        rw [integral_congr_ae hae]
        exact hgrid M t ht_mono d'
      have hL : charFun (P.map (fun ω ↦ WithLp.toLp 2 (X · ω))) θ =
          ∏ i : ι, ∏ k : Fin M, Complex.exp (-(1 / 2 : ℂ) * (d i k : ℂ) ^ 2 *
            (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
        have hm_all : Measurable (fun ω ↦ WithLp.toLp 2 (X · ω)) :=
          (PiLp.continuous_toLp 2 (fun _ : ι ↦ EuclideanSpace ℝ J)).measurable.comp
            (measurable_pi_iff.mpr hX_m)
        rw [charFun_eq_integral_innerProbChar, integral_map hm_all.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
        have hin (ω : Ω) : BoundedContinuousFunction.innerProbChar θ (WithLp.toLp 2 (X · ω)) =
            Complex.exp (Complex.I * ∑ i : ι, ∑ j : J, (c i j : ℂ) * (W i j.val ω : ℂ)) := by
          rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply]
          have hsum (i : ι) :
              inner ℝ ((WithLp.toLp 2 (X · ω)).ofLp i) (θ.ofLp i) =
                  ∑ j : J, c i j * W i j.val ω := by
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, c, X]
          simp_rw [hsum]; congr 1; push_cast; ring
        simp_rw [hin]; rw [hlin c d fun _ _ ↦ rfl, Finset.prod_comm]
      have hR (i₀ : ι) : charFun (P.map (X i₀)) (θ i₀) =
          ∏ k : Fin M, Complex.exp (-(1 / 2 : ℂ) * (d i₀ k : ℂ) ^ 2 *
            (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
        rw [charFun_eq_integral_innerProbChar, integral_map (hX_m i₀).aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
        have hin (ω : Ω) : BoundedContinuousFunction.innerProbChar (θ i₀) (X i₀ ω) =
            Complex.exp (Complex.I * ∑ i : ι, ∑ j : J,
              ((Function.update (0 : ι → J → ℝ) i₀ (c i₀) i j : ℝ) : ℂ) *
                (W i j.val ω : ℂ)) := by
          rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply]
          have hsum : (∑ j : J, inner ℝ ((X i₀ ω).ofLp j) ((θ i₀).ofLp j)) =
              ∑ i : ι, ∑ j : J, Function.update (0 : ι → J → ℝ) i₀ (c i₀) i j * W i j.val ω := by
            rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Function.update_of_ne hi])
              (fun h ↦ absurd (Finset.mem_univ i₀) h), Function.update_self]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, c, X]
          rw [hsum]; congr 1; push_cast; ring
        simp_rw [hin]
        have hd_upd (i : ι) (k : Fin M) :
            Function.update (0 : ι → Fin M → ℝ) i₀ (d i₀) i k =
              ∑ j : J, if k.val < (kOf j).val then
                Function.update (0 : ι → J → ℝ) i₀ (c i₀) i j else 0 := by
          by_cases hi : i = i₀
          · subst hi; simp [d]
          · simp [Function.update_of_ne hi]
        rw [hlin _ _ hd_upd, Finset.prod_comm, Finset.prod_eq_single i₀
          (fun i _ hi ↦ Finset.prod_eq_one fun k _ ↦ by
            simp [Function.update_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ i₀) h), Function.update_self]
      rw [hL]
      exact Finset.prod_congr rfl fun i _ ↦ (hR i).symm
    have hof_m : Measurable (WithLp.ofLp : EuclideanSpace ℝ J → (J → ℝ)) :=
      measurable_pi_iff.mpr fun j ↦ (PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) j).measurable
    exact hX_ind.comp (fun _ ↦ WithLp.ofLp) (fun _ ↦ hof_m)
  refine ⟨fun i ↦ (hW.coord_isFilteredPreBrownianReal i).toIsPreBrownianReal, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hW_path_m i).aemeasurable)]
  let μ₁ : Measure (ι × ℝ≥0 → ℝ) :=
    (P.map (fun ω i t ↦ W i t ω)).map (Function.uncurry : (ι → ℝ≥0 → ℝ) → (ι × ℝ≥0 → ℝ))
  let μ₂ : Measure (ι × ℝ≥0 → ℝ) :=
    (Measure.pi fun i ↦ P.map (fun ω t ↦ W i t ω)).map
      (Function.uncurry : (ι → ℝ≥0 → ℝ) → (ι × ℝ≥0 → ℝ))
  have hunc_m : Measurable (Function.uncurry : (ι → ℝ≥0 → ℝ) → (ι × ℝ≥0 → ℝ)) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hcur_m : Measurable (Function.curry : (ι × ℝ≥0 → ℝ) → (ι → ℝ≥0 → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (i, t)
  have hμ_eq : μ₁ = μ₂ := by
    have : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff hunc_m.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.mpr hW_path_m).aemeasurable).mpr
        this)
    refine ext_of_generate_finite (measurableCylinders fun _ : ι × ℝ≥0 ↦ ℝ)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_)
      (by dsimp only [μ₁, μ₂]; simp [Measure.map_apply hunc_m MeasurableSet.univ])
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hs
    let J : Finset ℝ≥0 := I.image Prod.snd
    let proj (x : ι → J → ℝ) (p : I) : ℝ :=
      x p.val.1 ⟨p.val.2, Finset.mem_image_of_mem _ p.property⟩
    have hproj_m : Measurable proj := measurable_pi_iff.mpr fun p ↦
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hcyl_1 : μ₁ (MeasureTheory.cylinder I S) =
        (P.map (fun ω i (j : J) ↦ W i j.val ω)) (proj ⁻¹' S) := by
      dsimp only [μ₁]
      rw [Measure.map_map hunc_m (measurable_pi_iff.mpr hW_path_m),
        Measure.map_apply (hunc_m.comp (measurable_pi_iff.mpr hW_path_m))
          (MeasurableSet.cylinder I hS),
        Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          hW_m i j.val) (hS.preimage hproj_m)]
      rfl
    have hcyl_2 : μ₂ (MeasureTheory.cylinder I S) =
        (Measure.pi fun i ↦ P.map (fun ω (j : J) ↦ W i j.val ω)) (proj ⁻¹' S) := by
      have hm_pi : Measurable (fun (x : ι → ℝ≥0 → ℝ) (i : ι) (j : J) ↦ x i j.val) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply j.val).comp (measurable_pi_apply i)
      dsimp only [μ₂]
      rw [Measure.map_apply hunc_m (MeasurableSet.cylinder I hS)]
      have hpi_map : (Measure.pi fun i ↦ P.map (fun ω (j : J) ↦ W i j.val ω)) =
          (Measure.pi fun i ↦ P.map (fun ω t ↦ W i t ω)).map
            (fun x i (j : J) ↦ x i j.val) := by
        have hcomp (i : ι) : P.map (fun ω (j : J) ↦ W i j.val ω) =
            (P.map (fun ω t ↦ W i t ω)).map (fun f (j : J) ↦ f j.val) :=
          (Measure.map_map (measurable_pi_iff.mpr fun j : J ↦ measurable_pi_apply j.val)
            (hW_path_m i)).symm
        simp_rw [hcomp]; exact (Measure.pi_map_pi fun _ ↦
          (measurable_pi_iff.mpr fun j : J ↦ measurable_pi_apply j.val).aemeasurable).symm
      rw [hpi_map, Measure.map_apply hm_pi (hS.preimage hproj_m)]; rfl
    rw [hcyl_1, hcyl_2]
    exact congrArg (fun ν : Measure (ι → J → ℝ) ↦ ν (proj ⁻¹' S))
      ((hfin_indep J).map_fun_eq_pi_map fun i ↦
        (measurable_pi_iff.mpr fun j : J ↦ hW_m i j.val).aemeasurable)
  have hcur := congrArg (Measure.map (Function.curry : (ι × ℝ≥0 → ℝ) → (ι → ℝ≥0 → ℝ))) hμ_eq
  dsimp only [μ₁, μ₂] at hcur
  rw [Measure.map_map hcur_m hunc_m, Measure.map_map hcur_m hunc_m,
    show (Function.curry ∘ Function.uncurry : (ι → ℝ≥0 → ℝ) → (ι → ℝ≥0 → ℝ)) = id from rfl,
    Measure.map_id, Measure.map_id] at hcur
  exact hcur

/-- Every filtered independent pre-Brownian motion `W` relative to `ℱ` under `P` induces an
underlying independent pre-Brownian motion `IsPreBrownianVector W P`. -/
theorem IsFilteredIndepPreBrownian.toIsPreBrownianVector {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) : IsPreBrownianVector W P := by
  refine ⟨fun i ↦ (hW.coord_isFilteredPreBrownianReal i).toIsPreBrownianReal,
    iIndepFun_iff_finset.mpr fun s ↦ ?_⟩
  have hs : IsFilteredIndepPreBrownian ℱ (fun (i : s) ↦ W i.val) P := by
    refine ⟨hW.isProbabilityMeasure, fun i ↦ hW.2.1 i.val, fun i ↦ hW.2.2.1 i.val,
      fun a b hab ↦ ⟨?_, ?_⟩⟩
    · exact (hW.2.2.2 hab).1.precomp Subtype.val_injective
    · refine indep_of_indep_of_le_left (hW.2.2.2 hab).2 ?_
      rw [show (fun ω (i : s) ↦ W i.val b ω - W i.val a ω) =
          (fun (f : ι → ℝ) (i : s) ↦ f i.val) ∘ (fun ω i ↦ W i b ω - W i a ω) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).comap_le
  exact (isPreBrownianVector_of_finite hs).iIndepFun

/-- **Joint exponential-martingale criterion for `IsBrownianVector`**: an `ℱ`-adapted family `W`
with `P`-almost surely continuous sample paths, `W i 0 =ᵐ[P] 0`, and `jointLevyComplexExp θ W`
an `(ℱ, P)`-martingale for every `θ : ι → ℝ` is an independent Brownian motion. -/
theorem isBrownianVector_of_forall_martingale_jointLevyComplexExp
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hadp : ∀ i, Adapted ℱ (W i)) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (h0 : ∀ i, W i 0 =ᵐ[P] 0)
    (hmart : ∀ θ : ι → ℝ, Martingale (jointLevyComplexExp θ W) ℱ P) :
    IsBrownianVector W P :=
  ⟨(isFilteredIndepPreBrownian_of_forall_martingale_jointLevyComplexExp hadp h0
    hmart).toIsPreBrownianVector, hc⟩

/-! ### Multidimensional Lévy martingale characterization -/

section MultiLevyCharacterization

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}

/-- **Cross-martingale to joint complex Lévy exponential martingale**: if every coordinate `W i`
is an `ℱ`-adapted a.s.-continuous square-integrable martingale started at `0` with `W i ^ 2 - t`
an `ℱ`-martingale and every distinct cross-product `W i * W j` (`i ≠ j`) an `ℱ`-martingale, then
`jointLevyComplexExp θ W` is a complex `(ℱ, P)`-martingale for every `θ : ι → ℝ`. -/
theorem martingale_jointLevyComplexExp_of_cross_martingale
    [IsProbabilityMeasure P] (hadp : ∀ i, Adapted ℱ (W i))
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) (h0 : ∀ i, W i 0 =ᵐ[P] 0)
    (hM : ∀ i, Martingale (W i) ℱ P) (hL2 : ∀ i t, MemLp (W i t) 2 P)
    (hsq : ∀ i, Martingale (fun t ω ↦ W i t ω ^ 2 - (t : ℝ)) ℱ P)
    (hcross : ∀ i j, i ≠ j → Martingale (fun t ω ↦ W i t ω * W j t ω) ℱ P) :
    ∀ θ : ι → ℝ, Martingale (jointLevyComplexExp θ W) ℱ P := by
  classical
  intro θ
  by_cases hθ : ∑ i : ι, θ i ^ 2 = 0
  · have hθ_zero : ∀ i : ι, θ i = 0 := fun i ↦ by
      have hi : θ i ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (θ j)).mp hθ
        i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have heq : jointLevyComplexExp θ W = fun _ _ ↦ (1 : ℂ) := by
      ext t ω
      rw [jointLevyComplexExp_eq_exp]
      simp [hθ_zero]
    rw [heq]
    exact martingale_const ℱ P (1 : ℂ)
  · have hsum_pos : 0 < ∑ i : ι, θ i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hθ)
    let r : ℝ := Real.sqrt (∑ i : ι, θ i ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = ∑ i : ι, θ i ^ 2 := Real.sq_sqrt hsum_pos.le
    let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ (∑ i : ι, θ i * W i t ω) / r
    have hU_ad : Adapted ℱ U := fun t ↦
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hadp i t).const_mul (θ i)).div_const r
    have hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω) := by
      filter_upwards [ae_all_iff.mpr hc] with ω hω
      exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hω i)).div_const r
    have hU_0 : U 0 =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr h0] with ω hω
      simp only [U, Pi.zero_apply]
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [hω i, Pi.zero_apply, mul_zero], zero_div]
    have hU_M : Martingale U ℱ P := by
      have hsum := martingale_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
        (hM i).smul (θ i / r)
      refine hsum.congr hU_ad.stronglyAdapted fun t ↦ .of_forall fun ω ↦ ?_
      simp only [U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hU_L2 (t : ℝ≥0) : MemLp (U t) 2 P := by
      have heq : U t = fun ω ↦ r⁻¹ * ∑ i : ι, θ i * W i t ω := by
        ext ω; simp [U, div_eq_inv_mul]
      rw [heq]
      exact (memLp_finsetSum Finset.univ fun i _ ↦ (hL2 i t).const_mul (θ i)).const_mul r⁻¹
    have hU_sq : Martingale (fun t ω ↦ U t ω ^ 2 - (t : ℝ)) ℱ P := by
      let term : ι × ι → ℝ≥0 → Ω → ℝ := fun p ↦
        if hp : p.1 = p.2 then (θ p.1 * θ p.2 / r ^ 2) • (fun t ω ↦ W p.1 t ω ^ 2 - (t : ℝ))
        else (θ p.1 * θ p.2 / r ^ 2) • (fun t ω ↦ W p.1 t ω * W p.2 t ω)
      have hterm_mart (p : ι × ι) : Martingale (term p) ℱ P := by
        dsimp only [term]
        split_ifs with hp
        · exact (hsq p.1).smul _
        · exact (hcross p.1 p.2 hp).smul _
      have hU_sq_sa : StronglyAdapted ℱ (fun t ω ↦ U t ω ^ 2 - (t : ℝ)) := fun t ↦
        (((hU_ad t).pow_const 2).sub measurable_const).stronglyMeasurable
      refine (martingale_finsetSum Finset.univ fun p _ ↦ hterm_mart p).congr hU_sq_sa
        fun t ↦ .of_forall fun ω ↦ ?_
      simp only [Finset.sum_apply, Fintype.sum_prod_type]
      have hdiag : ∀ i : ι, ∑ j : ι, term (i, j) t ω =
          (θ i ^ 2 / r ^ 2) * (W i t ω ^ 2 - (t : ℝ)) +
            ∑ j ∈ Finset.univ.erase i, (θ i * θ j / r ^ 2) * (W i t ω * W j t ω) := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ term (i, j) t ω) (Finset.mem_univ i)]
        congr 1
        · simp [term, Pi.smul_apply, smul_eq_mul, sq]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [term, hne, Pi.smul_apply, smul_eq_mul]
      have halg : ∑ i : ι, ∑ j : ι, term (i, j) t ω =
          ((∑ i : ι, θ i * W i t ω) ^ 2 - r ^ 2 * (t : ℝ)) / r ^ 2 := by
        have hstep (i : ι) : ∑ j : ι, term (i, j) t ω =
            (∑ j : ι, (θ i * W i t ω) * (θ j * W j t ω) - θ i ^ 2 * (t : ℝ)) / r ^ 2 := by
          rw [hdiag i, ← Finset.add_sum_erase Finset.univ
            (fun j ↦ (θ i * W i t ω) * (θ j * W j t ω)) (Finset.mem_univ i)]
          have hsum_eq : ∑ j ∈ Finset.univ.erase i, (θ i * θ j / r ^ 2) * (W i t ω * W j t ω) =
              (∑ j ∈ Finset.univ.erase i, (θ i * W i t ω) * (θ j * W j t ω)) / r ^ 2 := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum_eq]; ring
        simp_rw [hstep, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hr_sq]
        congr 1; congr 1
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [halg]
      dsimp only [U]
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
      field_simp
    have hU_levy :=
      (forall_martingale_levyComplexExp_iff_martingale_and_sq_sub hU_ad hU_cont hU_0).mpr
        ⟨hU_M, hU_L2, hU_sq⟩ r
    refine hU_levy.congr (stronglyAdapted_jointLevyComplexExp hadp θ) fun t ↦ .of_forall fun ω ↦ ?_
    rw [levyComplexExp_apply, jointLevyComplexExp_eq_exp]
    congr 1
    have hc_r : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    have h1 : Complex.I * (r : ℂ) * (U t ω : ℂ) =
        Complex.I * ∑ i : ι, (θ i : ℂ) * (W i t ω : ℂ) := by
      dsimp only [U]
      push_cast
      rw [mul_assoc, mul_div_cancel₀ _ hc_r]
    have h2 : (1 / 2 : ℂ) * (r : ℂ) ^ 2 * (t : ℂ) =
        (1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) * (t : ℂ) := by
      have hcast : (r : ℂ) ^ 2 = ∑ i : ι, (θ i : ℂ) ^ 2 := by exact_mod_cast hr_sq
      rw [hcast]
    rw [h1, h2]

/-- **Multidimensional Lévy's Martingale Characterization (`List.TFAE`)**:
for an `ℱ`-adapted finite family `W : ι → ℝ≥0 → Ω → ℝ` on a probability space `(Ω, mΩ, P)` with
`P`-almost surely continuous coordinate sample paths and `W i 0 =ᵐ[P] 0`, the following three
conditions are equivalent on any raw filtration `ℱ`:
1. `IsFilteredIndepPreBrownian ℱ W P`;
2. `∀ θ : ι → ℝ, Martingale (jointLevyComplexExp θ W) ℱ P`;
3. every `W i` is a square-integrable `ℱ`-martingale with compensated square `W i ^ 2 - t` an
   `ℱ`-martingale, and every cross-product `W i * W j` (`i ≠ j`) is an `ℱ`-martingale. -/
theorem multidim_levy_characterization_tfae [IsProbabilityMeasure P]
    (hadp : ∀ i, Adapted ℱ (W i)) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (h0 : ∀ i, W i 0 =ᵐ[P] 0) :
    List.TFAE [
      IsFilteredIndepPreBrownian ℱ W P,
      ∀ θ : ι → ℝ, Martingale (jointLevyComplexExp θ W) ℱ P,
      (∀ i, Martingale (W i) ℱ P) ∧ (∀ i t, MemLp (W i t) 2 P) ∧
        (∀ i, Martingale (fun t ω ↦ W i t ω ^ 2 - (t : ℝ)) ℱ P) ∧
        (∀ i j, i ≠ j → Martingale (fun t ω ↦ W i t ω * W j t ω) ℱ P) ] := by
  tfae_have 1 → 3 := fun hW ↦
    ⟨fun i ↦ (hW.coord_isFilteredPreBrownianReal i).martingale,
      fun i t ↦ (hW.coord_isFilteredPreBrownianReal i).memLp_eval t (by simp),
      fun i ↦ (hW.coord_isFilteredPreBrownianReal i).martingale_sq_sub,
      fun _ _ hij ↦ hW.martingale_mul_of_ne hij⟩
  tfae_have 3 → 2 := fun ⟨hM, hL2, hsq, hcross⟩ ↦
    martingale_jointLevyComplexExp_of_cross_martingale hadp hc h0 hM hL2 hsq hcross
  tfae_have 2 → 1 :=
    isFilteredIndepPreBrownian_of_forall_martingale_jointLevyComplexExp hadp h0
  tfae_finish

/-- For an `ℱ`-adapted family `W` with `P`-a.s. continuous coordinate paths and `W i 0 =ᵐ[P] 0`,
`jointLevyComplexExp θ W` is an `(ℱ, P)`-martingale for all `θ : ι → ℝ` if and only if every
coordinate `W i` is a square-integrable `ℱ`-martingale with `W i ^ 2 - t` an `ℱ`-martingale and
every distinct cross-product `W i * W j` (`i ≠ j`) is an `ℱ`-martingale. -/
theorem forall_martingale_jointLevyComplexExp_iff_martingale_cross [IsProbabilityMeasure P]
    (hadp : ∀ i, Adapted ℱ (W i)) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    (h0 : ∀ i, W i 0 =ᵐ[P] 0) :
    (∀ θ : ι → ℝ, Martingale (jointLevyComplexExp θ W) ℱ P) ↔
      (∀ i, Martingale (W i) ℱ P) ∧ (∀ i t, MemLp (W i t) 2 P) ∧
      (∀ i, Martingale (fun t ω ↦ W i t ω ^ 2 - (t : ℝ)) ℱ P) ∧
      (∀ i j, i ≠ j → Martingale (fun t ω ↦ W i t ω * W j t ω) ℱ P) :=
  (multidim_levy_characterization_tfae hadp hc h0).out 2 3

end MultiLevyCharacterization

/-- **Multidimensional Lévy's Martingale Characterization of Filtered Brownian Motion**:
on a probability space `(Ω, mΩ, P)` with `P`-almost surely continuous coordinate paths
`hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)`, a finite family `W : ι → ℝ≥0 → Ω → ℝ` is an
independent filtered pre-Brownian motion relative to a raw filtration `ℱ` if and only if each
coordinate `W i` is `ℱ`-adapted, started at `0`, a square-integrable `ℱ`-martingale with
`W i ^ 2 - t` an `ℱ`-martingale, and every distinct pair `W i * W j` (`i ≠ j`) is an
`ℱ`-martingale. -/
theorem isFilteredIndepPreBrownian_iff_martingale_cross {ι Ω : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) :
    IsFilteredIndepPreBrownian ℱ W P ↔
      (∀ i, Adapted ℱ (W i)) ∧ (∀ i, W i 0 =ᵐ[P] 0) ∧
      (∀ i, Martingale (W i) ℱ P) ∧ (∀ i t, MemLp (W i t) 2 P) ∧
      (∀ i, Martingale (fun t ω ↦ W i t ω ^ 2 - (t : ℝ)) ℱ P) ∧
      (∀ i j, i ≠ j → Martingale (fun t ω ↦ W i t ω * W j t ω) ℱ P) := by
  cases nonempty_fintype ι
  constructor
  · intro hW
    have hrest := ((multidim_levy_characterization_tfae hW.2.2.1 hc
      (fun i ↦ (hW.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero)).out 1 3).mp hW
    exact ⟨hW.2.2.1, fun i ↦ (hW.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero, hrest⟩
  · rintro ⟨hadp, h0, hrest⟩
    exact ((multidim_levy_characterization_tfae hadp hc h0).out 3 1).mp hrest

/-- **Multidimensional Lévy Criterion for `IsBrownianVector`**: any finite family `W` of
`P`-almost surely continuous square-integrable `(ℱ, P)`-martingales with `W i 0 =ᵐ[P] 0`,
`W i ^ 2 - t` an `ℱ`-martingale, and `W i * W j` an `ℱ`-martingale for all `i ≠ j` is an
independent Brownian motion (`IsBrownianVector W P`). -/
theorem isBrownianVector_of_martingale_cross {ι Ω : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω)) (h0 : ∀ i, W i 0 =ᵐ[P] 0)
    (hM : ∀ i, Martingale (W i) ℱ P) (hL2 : ∀ i t, MemLp (W i t) 2 P)
    (hsq : ∀ i, Martingale (fun t ω ↦ W i t ω ^ 2 - (t : ℝ)) ℱ P)
    (hcross : ∀ i j, i ≠ j → Martingale (fun t ω ↦ W i t ω * W j t ω) ℱ P) :
    IsBrownianVector W P :=
  ⟨((isFilteredIndepPreBrownian_iff_martingale_cross hc).mpr
    ⟨fun i t ↦ ((hM i).stronglyAdapted t).measurable,
      h0, hM, hL2, hsq, hcross⟩).toIsPreBrownianVector, hc⟩

/-! ### Row-orthonormal Itô integral transformation -/

section RowOrthonormalIto

/-- **Row-orthonormal Itô integral transformation of independent Brownian motion**: given an
independent filtered Brownian motion `B : κ → ℝ≥0 → Ω → ℝ` with a.s. continuous paths and a
strongly predictable coefficient matrix `A : ι → κ → ℝ≥0 → Ω → ℝ` whose rows are everywhere
orthonormal (`∑ k, A i k s ω * A j k s ω = if i = j then 1 else 0`), the transformed process
`M i t ω := ∑ k, ∫₀^t A i k s d(B k)_s` is an independent filtered Brownian motion relative to
`ℱ` with `P`-almost surely continuous sample paths. -/
theorem isFilteredIndepPreBrownian_of_rowOrthonormal_itoIntegral
    {ι κ Ω : Type*} [Finite ι] [Fintype κ] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : κ → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (A : ι → κ → ℝ≥0 → Ω → ℝ) (hA_pred : ∀ i k, IsStronglyPredictable ℱ (A i k))
    (hA_orth : ∀ i j s ω, ∑ k : κ, A i k s ω * A j k s ω = if i = j then 1 else 0) :
    let M : ι → ℝ≥0 → Ω → ℝ :=
      fun i t ω ↦ ∑ k : κ, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (A i k) t ω
    IsFilteredIndepPreBrownian ℱ M P ∧ ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ M i t ω) := by
  classical
  have := hB.isProbabilityMeasure
  intro M
  have hM_eq (i : ι) : M i = indepMultiIto hB (A i) := by
    ext t ω; simp [M, indepMultiIto_apply]
  have hA_bdd (i : ι) (k : κ) (s : ℝ≥0) (ω : Ω) : |A i k s ω| ≤ 1 := by
    have hle : A i k s ω ^ 2 ≤ ∑ j : κ, A i j s ω * A i j s ω := by
      simpa only [sq] using
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (A i j s ω)) (Finset.mem_univ k)
    have hsq1 : A i k s ω ^ 2 ≤ 1 := by simpa [hA_orth i i s ω] using hle
    exact (sq_le_one_iff_abs_le_one _).mp hsq1
  have hA_bi (i : ι) (k : κ) : BrownianIntegrable ℱ P (A i k) :=
    brownianIntegrable_of_bound (hA_pred i k) (hA_bdd i k)
  have hM_cont (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦ M i t ω) := by
    simpa only [hM_eq i] using hB.ae_continuous_indepMultiIto hcB (hA_bi i)
  have hM_ad (i : ι) : Adapted ℱ (M i) := fun t ↦ by
    rw [hM_eq i]
    exact ((hB.martingale_indepMultiIto hcB (hA_bi i)).stronglyAdapted t).measurable
  have hM_0 (i : ι) : M i 0 =ᵐ[P] 0 := by
    simpa only [hM_eq i] using hB.indepMultiIto_zero_time_ae_eq hcB (hA_bi i)
  have hM_mart (i : ι) : Martingale (M i) ℱ P := by
    simpa only [hM_eq i] using hB.martingale_indepMultiIto hcB (hA_bi i)
  have hM_L2 (i : ι) (t : ℝ≥0) : MemLp (M i t) 2 P := by
    simpa only [hM_eq i] using hB.memLp_indepMultiIto hcB (hA_bi i) t
  have hA_mul_int (i j : ι) (k : κ) (t : ℝ≥0) (ω : Ω) :
      IntegrableOn (fun s ↦ A i k s ω * A j k s ω) (Set.Ioc 0 t) nnvolume := by
    have hm_i : Measurable (fun s : ℝ≥0 ↦ A i k s ω) :=
      ((hA_pred i k).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)
    have hm_j : Measurable (fun s : ℝ≥0 ↦ A j k s ω) :=
      ((hA_pred j k).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)
    exact IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      (hm_i.mul hm_j).aestronglyMeasurable 1
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hA_bdd i k s ω
        have h2 := hA_bdd j k s ω
        have h3 := abs_nonneg (A i k s ω)
        have h4 := abs_nonneg (A j k s ω)
        nlinarith)
  have hM_sq (i : ι) : Martingale (fun t ω ↦ M i t ω ^ 2 - (t : ℝ)) ℱ P := by
    have hqv (t : ℝ≥0) (ω : Ω) : multiItoQuadVar (A i) t ω = (t : ℝ) := by
      simp only [multiItoQuadVar_apply, itoQuadVar_apply]
      have hsq_int (k : κ) :
          Integrable (fun s ↦ A i k s ω ^ 2) (nnvolume.restrict (Set.Ioc 0 t)) := by
        have h : IntegrableOn (fun s ↦ A i k s ω * A i k s ω) (Set.Ioc 0 t) nnvolume :=
          hA_mul_int i i k t ω
        simp_rw [← sq] at h
        exact h
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hsq_int k]
      have hsum_one (s : ℝ≥0) : ∑ k : κ, A i k s ω ^ 2 = (1 : ℝ) := by
        simpa only [sq, ite_true] using hA_orth i i s ω
      simp_rw [hsum_one, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc,
        tsub_zero, ENNReal.coe_toReal]
    refine (hB.martingale_sq_indepMultiIto_sub_quadVar hcB (hA_bi i)).congr
      (fun t ↦ (((hM_ad i t).pow_const 2).sub measurable_const).stronglyMeasurable)
      fun t ↦ .of_forall fun ω ↦ ?_
    simp only [hM_eq i, hqv]
  have hM_cross (i j : ι) (hij : i ≠ j) : Martingale (fun t ω ↦ M i t ω * M j t ω) ℱ P := by
    let I (m : ι) (k : κ) := (hB.coord_isFilteredPreBrownianReal k).itoIntegral (A m k)
    have hdiag : Martingale (fun t ω ↦
        ∑ k : κ, (I i k t ω * I j k t ω - itoCovariation (A i k) (A j k) t ω)) ℱ P := by
      have hsum := martingale_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) ↦
        (hB.coord_isFilteredPreBrownianReal k).martingale_itoIntegral_mul_sub_itoCovariation
          (hcB k) (hA_bi i k) (hA_bi j k)
      refine hsum.congr (fun t ↦ Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        ((((hB.coord_isFilteredPreBrownianReal k).martingale_itoIntegral (hcB k)
          (hA_bi i k)).stronglyAdapted t).mul
          (((hB.coord_isFilteredPreBrownianReal k).martingale_itoIntegral (hcB k)
            (hA_bi j k)).stronglyAdapted t)).sub
          ((isStronglyPredictable_itoCovariation (hA_pred i k)
            (hA_pred j k)).stronglyAdapted t))
        fun t ↦ .of_forall fun ω ↦ by simp [I, Finset.sum_apply]
    have hoff : Martingale (fun t ω ↦
        ∑ k : κ, ∑ l ∈ Finset.univ.erase k, I i k t ω * I j l t ω) ℱ P := by
      have hinner (k : κ) :
          Martingale (fun t ω ↦ ∑ l ∈ Finset.univ.erase k, I i k t ω * I j l t ω) ℱ P := by
        have hs := martingale_finsetSum (Finset.univ.erase k) fun l hl ↦
          hB.martingale_itoIntegral_mul_of_ne (Finset.ne_of_mem_erase hl).symm (hcB k) (hcB l)
            (hA_bi i k) (hA_bi j l)
        refine hs.congr (fun t ↦ Finset.stronglyMeasurable_fun_sum (Finset.univ.erase k) fun l _ ↦
          (((hB.coord_isFilteredPreBrownianReal k).martingale_itoIntegral (hcB k)
            (hA_bi i k)).stronglyAdapted t).mul
            (((hB.coord_isFilteredPreBrownianReal l).martingale_itoIntegral (hcB l)
              (hA_bi j l)).stronglyAdapted t))
          fun t ↦ .of_forall fun ω ↦ by simp [I, Finset.sum_apply]
      have hs := martingale_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) ↦ hinner k
      refine hs.congr (fun t ↦ Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (hinner k).stronglyAdapted t) fun t ↦ .of_forall fun ω ↦ by simp [Finset.sum_apply]
    have hcov_zero (t : ℝ≥0) (ω : Ω) : ∑ k : κ, itoCovariation (A i k) (A j k) t ω = 0 := by
      simp only [itoCovariation_apply]
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hA_mul_int i j k t ω]
      have hsum_zero (s : ℝ≥0) : ∑ k : κ, A i k s ω * A j k s ω = 0 := by
        simpa only [ite_eq_right hij] using hA_orth i j s ω
      simp_rw [hsum_zero, integral_zero]
    refine (hdiag.add hoff).congr
      (fun t ↦ ((hM_ad i t).mul (hM_ad j t)).stronglyMeasurable)
      fun t ↦ .of_forall fun ω ↦ ?_
    have hsplit (k : κ) : ∑ l : κ, I i k t ω * I j l t ω =
        I i k t ω * I j k t ω + ∑ l ∈ Finset.univ.erase k, I i k t ω * I j l t ω :=
      (Finset.add_sum_erase Finset.univ (fun l ↦ I i k t ω * I j l t ω) (Finset.mem_univ k)).symm
    have hprod : M i t ω * M j t ω = ∑ k : κ, ∑ l : κ, I i k t ω * I j l t ω := by
      dsimp only [M, I]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    simp only [Pi.add_apply]
    rw [hprod]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith [hcov_zero t ω]
  exact ⟨((isFilteredIndepPreBrownian_iff_martingale_cross hM_cont).mpr
    ⟨hM_ad, hM_0, hM_mart, hM_L2, hM_sq, hM_cross⟩), hM_cont⟩

end RowOrthonormalIto

/-! ### Domain-authentic `[Nontrivial]` witnesses on `MultiWienerSpace (Fin 2)` -/

section Witnesses

/-- **Positive witness**: on the nontrivial two-dimensional product Wiener space
`MultiWienerSpace (Fin 2)`, the 45-degree orthogonal rotation
`V 0 = (W 0 + W 1) / √2`, `V 1 = (W 0 - W 1) / √2` of the canonical coordinate Brownian motions
satisfies all three equivalent conditions of the multidimensional Lévy characterization and
`IsBrownianVector V P`. -/
theorem exists_nontrivial_multidim_levy_characterization :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (V : Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ i, Adapted ℱ (V i)) ∧ (∀ i ω, Continuous (fun t ↦ V i t ω)) ∧
      (∀ i, V i 0 = 0) ∧
      IsFilteredIndepPreBrownian ℱ V P ∧ IsBrownianVector V P ∧
      (∀ θ : Fin 2 → ℝ, Martingale (jointLevyComplexExp θ V) ℱ P) ∧
      (∀ i, Martingale (V i) ℱ P) ∧ (∀ i t, MemLp (V i t) 2 P) ∧
      (∀ i, Martingale (fun t ω ↦ V i t ω ^ 2 - (t : ℝ)) ℱ P) ∧
      (∀ i j, i ≠ j → Martingale (fun t ω ↦ V i t ω * V j t ω) ℱ P) := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let W := multiWienerCoord (κ := Fin 2)
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hW : IsFilteredIndepPreBrownian ℱ W P := isFilteredIndepPreBrownian_multiWienerCoord (Fin 2)
  let r : ℝ := Real.sqrt 2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let V : Fin 2 → ℝ≥0 → Ω → ℝ
    | 0 => fun t ω ↦ (W 0 t ω + W 1 t ω) / r
    | 1 => fun t ω ↦ (W 0 t ω - W 1 t ω) / r
  have hV_ad (i : Fin 2) : Adapted ℱ (V i) := fun t ↦ by
    fin_cases i
    · exact ((adapted_multiWienerCoord 0 t).add (adapted_multiWienerCoord 1 t)).div_const r
    · exact ((adapted_multiWienerCoord 0 t).sub (adapted_multiWienerCoord 1 t)).div_const r
  have hV_cont (i : Fin 2) (ω : Ω) : Continuous (fun t ↦ V i t ω) := by
    fin_cases i
    · exact ((continuous_multiWienerCoord 0 ω).add (continuous_multiWienerCoord 1 ω)).div_const r
    · exact ((continuous_multiWienerCoord 0 ω).sub (continuous_multiWienerCoord 1 ω)).div_const r
  have hV_0 (i : Fin 2) : V i 0 = 0 := by
    ext ω; fin_cases i <;> simp [V, W]
  have hM0 : Martingale (W 0) ℱ P := (hW.coord_isFilteredPreBrownianReal 0).martingale
  have hM1 : Martingale (W 1) ℱ P := (hW.coord_isFilteredPreBrownianReal 1).martingale
  have hV_mart (i : Fin 2) : Martingale (V i) ℱ P := by
    fin_cases i
    · refine ((hM0.add hM1).smul r⁻¹).congr (hV_ad 0).stronglyAdapted fun t ↦ .of_forall fun ω ↦ ?_
      simp [V, div_eq_inv_mul]
    · refine ((hM0.sub hM1).smul r⁻¹).congr (hV_ad 1).stronglyAdapted fun t ↦ .of_forall fun ω ↦ ?_
      simp [V, div_eq_inv_mul]
  have hL0 (t : ℝ≥0) : MemLp (W 0 t) 2 P :=
    (hW.coord_isFilteredPreBrownianReal 0).memLp_eval t (by simp)
  have hL1 (t : ℝ≥0) : MemLp (W 1 t) 2 P :=
    (hW.coord_isFilteredPreBrownianReal 1).memLp_eval t (by simp)
  have hV_L2 (i : Fin 2) (t : ℝ≥0) : MemLp (V i t) 2 P := by
    fin_cases i
    · have heq : V 0 t = fun ω ↦ r⁻¹ * (W 0 t ω + W 1 t ω) := by
        ext ω; simp [V, div_eq_inv_mul]
      rw [heq]; exact ((hL0 t).add (hL1 t)).const_mul r⁻¹
    · have heq : V 1 t = fun ω ↦ r⁻¹ * (W 0 t ω - W 1 t ω) := by
        ext ω; simp [V, div_eq_inv_mul]
      rw [heq]; exact ((hL0 t).sub (hL1 t)).const_mul r⁻¹
  have hsq0 : Martingale (fun t ω ↦ W 0 t ω ^ 2 - (t : ℝ)) ℱ P :=
    (hW.coord_isFilteredPreBrownianReal 0).martingale_sq_sub
  have hsq1 : Martingale (fun t ω ↦ W 1 t ω ^ 2 - (t : ℝ)) ℱ P :=
    (hW.coord_isFilteredPreBrownianReal 1).martingale_sq_sub
  have hcr01 : Martingale (fun t ω ↦ W 0 t ω * W 1 t ω) ℱ P :=
    hW.martingale_mul_of_ne (by decide)
  have hV_sq (i : Fin 2) : Martingale (fun t ω ↦ V i t ω ^ 2 - (t : ℝ)) ℱ P := by
    have hsa : StronglyAdapted ℱ (fun t ω ↦ V i t ω ^ 2 - (t : ℝ)) := fun t ↦
      (((hV_ad i t).pow_const 2).sub measurable_const).stronglyMeasurable
    fin_cases i
    · refine (((hsq0.add hsq1).add (hcr01.smul 2)).smul (1 / 2 : ℝ)).congr hsa
        fun t ↦ .of_forall fun ω ↦ ?_
      dsimp only [V, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hne : r ≠ 0 := hr_pos.ne'
      rw [div_pow, hr_sq]; ring
    · refine (((hsq0.add hsq1).sub (hcr01.smul 2)).smul (1 / 2 : ℝ)).congr hsa
        fun t ↦ .of_forall fun ω ↦ ?_
      dsimp only [V, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [div_pow, hr_sq]; ring
  have hV_cross (i j : Fin 2) (hij : i ≠ j) : Martingale (fun t ω ↦ V i t ω * V j t ω) ℱ P := by
    have hsa : StronglyAdapted ℱ (fun t ω ↦ V i t ω * V j t ω) := fun t ↦
      ((hV_ad i t).mul (hV_ad j t)).stronglyMeasurable
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine ((hsq0.sub hsq1).smul (1 / 2 : ℝ)).congr hsa fun t ↦ .of_forall fun ω ↦ ?_
      dsimp only [V, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [div_mul_div_comm, ← sq, hr_sq]; ring
    · refine ((hsq0.sub hsq1).smul (1 / 2 : ℝ)).congr hsa fun t ↦ .of_forall fun ω ↦ ?_
      dsimp only [V, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [div_mul_div_comm, ← sq, hr_sq]; ring
    · exact absurd rfl hij
  have hV_filt : IsFilteredIndepPreBrownian ℱ V P :=
    (isFilteredIndepPreBrownian_iff_martingale_cross (fun i ↦ .of_forall (hV_cont i))).mpr
      ⟨hV_ad, fun i ↦ hV_0 i ▸ Filter.EventuallyEq.rfl, hV_mart, hV_L2, hV_sq, hV_cross⟩
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, V, hnt, hV_ad, hV_cont, hV_0, hV_filt,
    ⟨hV_filt.toIsPreBrownianVector, fun i ↦ .of_forall (hV_cont i)⟩,
    hV_filt.martingale_jointLevyComplexExp, hV_mart, hV_L2, hV_sq, hV_cross⟩

/-- **Negative witness**: on the same nontrivial two-dimensional Wiener space
`MultiWienerSpace (Fin 2)`, duplicating the first coordinate `X := (W 0, W 0)` yields a continuous
`ℱ`-adapted family started at `0` where every individual coordinate is a filtered Brownian motion
and a square-integrable martingale with `X i ^ 2 - t` a martingale, yet the cross-product
`X 0 * X 1 = (W 0)^2` fails the martingale condition, `jointLevyComplexExp θ X` fails to be a
martingale for every `θ`, and `X` is neither `IsFilteredIndepPreBrownian` nor
`IsBrownianVector`. -/
theorem exists_nontrivial_coord_brownian_not_isFilteredIndepPreBrownian :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (X : Fin 2 → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ (∀ i, Adapted ℱ (X i)) ∧ (∀ i ω, Continuous (fun t ↦ X i t ω)) ∧
      (∀ i, X i 0 = 0) ∧ (∀ i, IsFilteredPreBrownianReal ℱ (X i) P) ∧
      (∀ i, Martingale (X i) ℱ P) ∧ (∀ i t, MemLp (X i t) 2 P) ∧
      (∀ i, Martingale (fun t ω ↦ X i t ω ^ 2 - (t : ℝ)) ℱ P) ∧
      ¬ Martingale (fun t ω ↦ X 0 t ω * X 1 t ω) ℱ P ∧
      ¬ (∀ θ : Fin 2 → ℝ, Martingale (jointLevyComplexExp θ X) ℱ P) ∧
      ¬ IsFilteredIndepPreBrownian ℱ X P ∧ ¬ IsBrownianVector X P := by
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let X : Fin 2 → ℝ≥0 → Ω → ℝ := fun _ ↦ multiWienerCoord (κ := Fin 2) 0
  have hnt : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  have hB0 := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 2) 0
  have hX_ad (i : Fin 2) : Adapted ℱ (X i) := adapted_multiWienerCoord 0
  have hX_cont (i : Fin 2) (ω : Ω) : Continuous (fun t ↦ X i t ω) :=
    continuous_multiWienerCoord 0 ω
  have hX_0 (i : Fin 2) : X i 0 = 0 := by ext ω; exact multiWienerCoord_zero 0 ω
  have hnot_cross : ¬ Martingale (fun t ω ↦ X 0 t ω * X 1 t ω) ℱ P := by
    intro hcr
    have heq := hcr.setIntegral_eq (zero_le_one : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
    simp only [Measure.restrict_univ, X, ← sq] at heq
    have hint1 : ∫ ω, multiWienerCoord (κ := Fin 2) 0 1 ω ^ 2 ∂P = 1 := by
      have hsub := integral_pow_two_mul_sub_multiWienerCoord (κ := Fin 2) 0
        (zero_le_one : (0 : ℝ≥0) ≤ 1) 1
      simp only [multiWienerCoord_zero, sub_zero, mul_one, NNReal.coe_one, NNReal.coe_zero,
        pow_one, one_mul, Nat.reduceSub] at hsub
      have h1 : (Nat.doubleFactorial 1 : ℝ) = 1 := by
        have hp := Nat.doubleFactorial_eq_prod_odd 0
        simp only [mul_zero, zero_add, Finset.range_zero, Finset.prod_empty] at hp
        exact_mod_cast hp
      rw [h1] at hsub
      exact hsub
    have hint0 : ∫ ω, multiWienerCoord (κ := Fin 2) 0 0 ω ^ 2 ∂P = 0 := by
      simp [multiWienerCoord_zero]
    linarith
  have hnot_filt : ¬ IsFilteredIndepPreBrownian ℱ X P := fun hX ↦
    hnot_cross (hX.martingale_mul_of_ne (by decide : (0 : Fin 2) ≠ 1))
  have hnot_levy : ¬ (∀ θ : Fin 2 → ℝ, Martingale (jointLevyComplexExp θ X) ℱ P) := fun hm ↦
    hnot_filt (isFilteredIndepPreBrownian_of_forall_martingale_jointLevyComplexExp
      hX_ad (fun i ↦ hX_0 i ▸ Filter.EventuallyEq.rfl) hm)
  have hnot_indep : ¬ IsBrownianVector X P := by
    intro hX
    have hcov0 : cov[multiWienerCoord (κ := Fin 2) 0 1,
        multiWienerCoord (κ := Fin 2) 0 1; P] = 0 := by
      simpa [X] using hX.toIsPreBrownianVector.covariance_eval (0 : Fin 2) 1 1 1
    have hcov1 : cov[multiWienerCoord (κ := Fin 2) 0 1,
        multiWienerCoord (κ := Fin 2) 0 1; P] = 1 := by
      rw [covariance_self (hB0.memLp_eval (p := 2) 1 (by simp)).aemeasurable,
        (hB0.hasLaw_eval 1).variance_eq, variance_id_gaussianReal, NNReal.coe_one]
    exact one_ne_zero (hcov1.symm.trans hcov0)
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, X, hnt, hX_ad, hX_cont, hX_0, fun _ ↦ hB0,
    fun _ ↦ hB0.martingale, fun _ t ↦ hB0.memLp_eval t (by simp), fun _ ↦ hB0.martingale_sq_sub,
    hnot_cross, hnot_levy, hnot_filt, hnot_indep⟩

end Witnesses

end ProbabilityTheory

end
end
