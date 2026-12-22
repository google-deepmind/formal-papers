module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.ExponentialMartingale
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Linear Combinations of Independent Brownian Motions and Multidimensional Grid Exponentials

This module proves three foundational tools for multidimensional filtered Brownian calculus:

1. **Normalized linear combinations**: for `hB : IsFilteredIndepPreBrownian ℱ B P` and `α : ι → ℝ`
   with `∑ i, α i ^ 2 = 1`, `W := ∑ i, α i * B i` is `IsFilteredPreBrownianReal ℱ W P`, and its
   Itô integral `hW.itoIntegral H` is indistinguishable from
   `indepMultiIto hB (fun i s ω ↦ α i * H s ω)`.
2. **Pulling `L²` `ℱ u`-measurable prefactors inside Itô integrals over `(u, v]`**: extends
   `IsItoIntegral.indicator_Ioi_bdd_mul` from bounded to square-integrable prefactors whenever the
   product integrand is `BrownianIntegrable` and the product terminal value belongs to `L²(P)`.
3. **Multidimensional grid exponential representation**: every deterministic multidimensional
   exponential martingale `multiGridExp B τ θ n` on `[0, T]` equals `1 + indepMultiIto hB G T`
   almost surely for some coordinatewise `BrownianIntegrable ℱ P` family `G`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.linearCombination_isFilteredPreBrownianReal`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.itoIntegral_linearCombination_indist`
* `ProbabilityTheory.itoIntegral_indicator_Ioc_mul_ae_eq_of_memLp`
* `ProbabilityTheory.multiGridExp`, `ProbabilityTheory.multiGridExp_def`,
  `ProbabilityTheory.multiGridExp_apply`, `ProbabilityTheory.multiGridExp_zero`,
  `ProbabilityTheory.multiGridExp_succ`, `ProbabilityTheory.multiGridExp_pos`,
  `ProbabilityTheory.stronglyMeasurable_multiGridExp`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.memLp_two_multiGridExp`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.multiGridExp_eq_one_add_indepMultiIto`

## References

* Shaolin Ji, Shige Peng, Ying Peng, Xichuan Zhang, *A Novel Control Method for Solving
  High-Dimensional Hamiltonian Systems Through Deep Neural Networks*, arXiv:2111.02636 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Normalized Linear Combinations of Independent Brownian Motions -/

section LinearCombination

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- A normalized linear combination `W t ω = ∑ i, α i * B i t ω` (`∑ i, α i ^ 2 = 1`) of
independent filtered pre-Brownian motions is a one-dimensional filtered pre-Brownian motion. -/
theorem IsFilteredIndepPreBrownian.linearCombination_isFilteredPreBrownianReal
    (hB : IsFilteredIndepPreBrownian ℱ B P) {α : ι → ℝ} (hα : ∑ i : ι, α i ^ 2 = 1) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ ∑ i : ι, α i * B i t ω) P := by
  classical
  have := hB.isProbabilityMeasure
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i : ι, α i * B i t ω
  have hadp : Adapted ℱ W := fun t ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ (hB.2.2.1 i t).const_mul (α i)
  have h0 : W 0 =ᵐ[P] 0 := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    simp [W, hω]
  refine (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hadp h0).mpr fun θ ↦ ?_
  refine ⟨hadp.stronglyAdapted_levyComplexExp θ, fun {s t} hst ↦ ?_⟩
  let fY : ι → ℝ → ℂ := fun i x ↦
    Complex.exp (Complex.I * (θ * α i) * x + (1 / 2 : ℂ) * (θ * α i) ^ 2 * ((t : ℝ) - s))
  let Y : ι → Ω → ℂ := fun i ω ↦ fY i (B i t ω - B i s ω)
  let Z : Ω → ℂ := fun ω ↦ ∏ i : ι, Y i ω
  have hmInc_le : MeasurableSpace.comap (fun ω i ↦ B i t ω - B i s ω) inferInstance ≤ mΩ :=
    Measurable.comap_le (measurable_pi_iff.mpr fun i ↦
      ((hB.2.2.1 i t).mono (ℱ.le t) le_rfl).sub ((hB.2.2.1 i s).mono (ℱ.le s) le_rfl))
  have hY_cont (i : ι) : Continuous (fY i) := by
    dsimp only [fY]; fun_prop
  have hZm_inc :
      StronglyMeasurable[MeasurableSpace.comap (fun ω i ↦ B i t ω - B i s ω) inferInstance] Z := by
    let g : (ι → ℝ) → ℂ := fun x ↦ ∏ i : ι, fY i (x i)
    have hg : Continuous g := continuous_finsetProd Finset.univ fun i _ ↦
      (hY_cont i).comp (continuous_apply i)
    exact (hg.measurable.comp (comap_measurable fun ω i ↦ B i t ω - B i s ω)).stronglyMeasurable
  have hY_norm (i : ι) (ω : Ω) :
      ‖Y i ω‖ = Real.exp ((θ * α i) ^ 2 * ((t : ℝ) - s) / 2) := by
    dsimp only [Y, fY]
    have heq : Complex.I * (θ * α i) * ↑(B i t ω - B i s ω) +
        (1 / 2 : ℂ) * (θ * α i) ^ 2 * ((t : ℝ) - s) =
        Complex.I * (((θ * α i) * (B i t ω - B i s ω) : ℝ) : ℂ) +
          (((θ * α i) ^ 2 * ((t : ℝ) - s) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_exp]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add]
  have hZ_norm (ω : Ω) : ‖Z ω‖ = Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2) := by
    dsimp only [Z]
    rw [norm_prod]
    simp_rw [hY_norm, ← Real.exp_sum]
    congr 1
    have hsum_sq : ∑ i : ι, (θ * α i) ^ 2 = θ ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, hα, mul_one]
    simp_rw [mul_div_assoc, ← Finset.sum_mul, hsum_sq]
  have hZ_int : Integrable Z P :=
    Integrable.of_bound (hZm_inc.mono hmInc_le).aestronglyMeasurable
      (Real.exp (θ ^ 2 * ((t : ℝ) - s) / 2)) (.of_forall fun ω ↦ (hZ_norm ω).le)
  have hprod : levyComplexExp θ W t = fun ω ↦ levyComplexExp θ W s ω * Z ω := by
    ext ω
    simp only [levyComplexExp_apply, Z, Y, fY, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    have hA : ∑ i : ι, Complex.I * (θ * α i) * ↑(B i t ω - B i s ω) =
        Complex.I * θ * (W t ω - W s ω) := by
      dsimp only [W]; push_cast
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· - ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hB_sq : ∑ i : ι, (1 / 2 : ℂ) * (θ * α i) ^ 2 * ((t : ℝ) - s) =
        (1 / 2 : ℂ) * θ ^ 2 * ((t : ℝ) - s) := by
      have hsum_sq : ∑ i : ι, (α i : ℂ) ^ 2 = 1 := by exact_mod_cast hα
      rw [show (1 / 2 : ℂ) * θ ^ 2 * ((t : ℝ) - s) =
          (1 / 2 : ℂ) * θ ^ 2 * ((t : ℝ) - s) * 1 by ring, ← hsum_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_add_distrib, hA, hB_sq]; ring
  have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    (ℱ.le s) (hadp.stronglyAdapted_levyComplexExp θ s) hZ_int
    (Real.exp (θ ^ 2 * (s : ℝ) / 2)) (.of_forall fun ω ↦ (norm_levyComplexExp θ W s ω).le)
  have hindep : P[Z | ℱ s] =ᵐ[P] fun _ ↦ ∫ ω, Z ω ∂P :=
    condExp_indep_eq hmInc_le (ℱ.le s) hZm_inc (hB.2.2.2 hst).2
  have hind_Y : iIndepFun Y P :=
    (hB.2.2.2 hst).1.comp fY fun i ↦ (hY_cont i).measurable
  have hY_meas (i : ι) : AEStronglyMeasurable (Y i) P :=
    ((hY_cont i).measurable.comp (((hB.2.2.1 i t).mono (ℱ.le t) le_rfl).sub
      ((hB.2.2.1 i s).mono (ℱ.le s) le_rfl))).aestronglyMeasurable
  have hint_Y (i : ι) : ∫ ω, Y i ω ∂P = 1 := by
    have hlaw := (hB.coord_isFilteredPreBrownianReal i).hasLaw_sub_of_le hst
    have hDm : Measurable (B i t - B i s) :=
      ((hB.2.2.1 i t).mono (ℱ.le t) le_rfl).sub ((hB.2.2.1 i s).mono (ℱ.le s) le_rfl)
    have hYeq : Y i = fun ω ↦ Complex.exp ((1 / 2 : ℂ) * (θ * α i) ^ 2 * ((t : ℝ) - s)) *
        Complex.exp (((θ * α i : ℝ) : ℂ) * (B i t - B i s) ω * Complex.I) := by
      ext ω; simp only [Y, fY, Pi.sub_apply, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hYeq, integral_const_mul]
    have hcf : ∫ ω, Complex.exp (((θ * α i : ℝ) : ℂ) * (B i t - B i s) ω * Complex.I) ∂P =
        charFun (gaussianReal 0 (t - s)) (θ * α i) := by
      rw [← hlaw.map_eq, charFun_apply_real, integral_map hDm.aemeasurable (by fun_prop)]
    rw [hcf, charFun_gaussianReal, ← Complex.exp_add]
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_sub hst,
      Complex.ofReal_sub, Complex.ofReal_mul]
    convert Complex.exp_zero; ring
  have hint_Z : ∫ ω, Z ω ∂P = 1 := by
    dsimp only [Z]
    rw [hind_Y.integral_fun_prod_eq_prod_integral hY_meas]
    exact Finset.prod_eq_one fun i _ ↦ hint_Y i
  rw [hprod]
  filter_upwards [hpull, hindep] with ω h1 h2
  simpa [h2, hint_Z] using h1

/-- The Itô integral against a normalized linear combination `∑ i, α i * B i` is
indistinguishable from `indepMultiIto hB (fun i s ω ↦ α i * H s ω)`. -/
theorem IsFilteredIndepPreBrownian.itoIntegral_linearCombination_indist
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {α : ι → ℝ} (hα : ∑ i : ι, α i ^ 2 = 1) {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    (hB.linearCombination_isFilteredPreBrownianReal hα).itoIntegral H ≡ᵐ[P]
      indepMultiIto hB (fun i s ω ↦ α i * H s ω) := by
  have := hB.isProbabilityMeasure
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i : ι, α i * B i t ω
  let hW := hB.linearCombination_isFilteredPreBrownianReal hα
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := by
    filter_upwards [ae_all_iff.mpr hc] with ω hω
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hω i)
  have hHα (i : ι) : BrownianIntegrable ℱ P (fun s ω ↦ α i * H s ω) := hH.const_mul (α i)
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hcW hH)
    (hB.ae_continuous_indepMultiIto hc hHα)]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m) (.of_forall (hb m j hj))
  let f : ℕ → Ω → ℝ := fun m ↦ simpleGains (τ m) (n m) (a m) W t
  have hf_mem (m : ℕ) : MemLp (f m) 2 P := hW.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha₂ m) t
  have hHm_bi (m : ℕ) : BrownianIntegrable ℱ P (simpleHolding (τ m) (n m) (a m)) :=
    brownianIntegrable_simpleHolding (ha m) (ha₂ m)
  have ht₁ : Tendsto (fun m ↦ eLpNorm (f m - hW.itoIntegral H t) 2 P) atTop (𝓝 0) :=
    (hW.isBrownianItoIntegral_itoIntegral hcW hH).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t)
  have hsg_eq (m : ℕ) (ω : Ω) : f m ω = ∑ i : ι,
      simpleGains (τ m) (n m) (fun j ω' ↦ α i * a m j ω') (B i) t ω := by
    simp only [f, simpleGains_def, W]
    calc ∑ j ∈ range (n m), a m j ω *
          ((∑ i : ι, α i * B i (min (τ m (j + 1)) t) ω) -
            ∑ i : ι, α i * B i (min (τ m j) t) ω)
        = ∑ j ∈ range (n m), ∑ i : ι,
            (α i * a m j ω) * (B i (min (τ m (j + 1)) t) ω - B i (min (τ m j) t) ω) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : ι, ∑ j ∈ range (n m),
            (α i * a m j ω) * (B i (min (τ m (j + 1)) t) ω - B i (min (τ m j) t) ω) :=
          Finset.sum_comm
  have hm_ito_eq (m : ℕ) : f m =ᵐ[P]
      indepMultiIto hB (fun i s ω ↦ α i * simpleHolding (τ m) (n m) (a m) s ω) t := by
    have hcoord (i : ι) : (hB.coord_isFilteredPreBrownianReal i).itoIntegral
        (fun s ω ↦ α i * simpleHolding (τ m) (n m) (a m) s ω) t =ᵐ[P]
        simpleGains (τ m) (n m) (fun j ω' ↦ α i * a m j ω') (B i) t := by
      have hsh : (fun s ω ↦ α i * simpleHolding (τ m) (n m) (a m) s ω) =
          simpleHolding (τ m) (n m) (fun j ω' ↦ α i * a m j ω') := by
        ext s ω; simp only [simpleHolding_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hs : s ∈ Ioc (τ m j) (τ m (j + 1)) <;> simp [hs]
      rw [hsh]
      exact ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_simpleHolding_indist (hc i)
        (hτ m).monotoneOn (fun j hj ↦ (ha m j hj).const_mul (α i))
        (fun j hj ↦ (ha₂ m j hj).const_mul (α i))).ae_eq_eval t
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    rw [hsg_eq m ω, indepMultiIto_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hω i).symm
  have hI_mem : MemLp (indepMultiIto hB (fun i s ω ↦ α i * H s ω) t) 2 P :=
    hB.memLp_indepMultiIto hc hHα t
  have ht₂ : Tendsto (fun m ↦ eLpNorm
      (f m - indepMultiIto hB (fun i s ω ↦ α i * H s ω) t) 2 P) atTop (𝓝 0) := by
    have hdiff_ae (m : ℕ) : f m - indepMultiIto hB (fun i s ω ↦ α i * H s ω) t =ᵐ[P]
        indepMultiIto hB (fun i s ω ↦ α i * (simpleHolding (τ m) (n m) (a m) s ω - H s ω)) t := by
      have hsub (i : ι) :
          (hB.coord_isFilteredPreBrownianReal i).itoIntegral
              (fun s ω ↦ α i * simpleHolding (τ m) (n m) (a m) s ω) t -
            (hB.coord_isFilteredPreBrownianReal i).itoIntegral (fun s ω ↦ α i * H s ω) t =ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal i).itoIntegral
            (fun s ω ↦ α i * (simpleHolding (τ m) (n m) (a m) s ω - H s ω)) t := by
        have h1 := ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_sub_indist (hc i)
          ((hHm_bi m).const_mul (α i)) (hHα i)).symm.ae_eq_eval t
        have hlin : (fun s ω ↦ α i * simpleHolding (τ m) (n m) (a m) s ω) -
            (fun s ω ↦ α i * H s ω) =
            fun s ω ↦ α i * (simpleHolding (τ m) (n m) (a m) s ω - H s ω) := by
          ext s ω; simp only [Pi.sub_apply]; ring
        simpa only [hlin, Pi.sub_apply] using h1
      filter_upwards [hm_ito_eq m, ae_all_iff.mpr hsub] with ω hmω hsω
      change f m ω - indepMultiIto hB (fun i s ω ↦ α i * H s ω) t ω =
        indepMultiIto hB (fun i s ω ↦ α i * (simpleHolding (τ m) (n m) (a m) s ω - H s ω)) t ω
      rw [hmω, indepMultiIto_apply, indepMultiIto_apply, indepMultiIto_apply,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hsω i
    have heq (m : ℕ) : eLpNorm (f m - indepMultiIto hB (fun i s ω ↦ α i * H s ω) t) 2 P =
        eLpNorm (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure t).prod P) := by
      let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ simpleHolding (τ m) (n m) (a m) s ω - H s ω
      have hD_bi : BrownianIntegrable ℱ P D := (hHm_bi m).sub hH
      have hDα (i : ι) : BrownianIntegrable ℱ P (fun s ω ↦ α i * D s ω) := hD_bi.const_mul (α i)
      rw [eLpNorm_congr_ae (hdiff_ae m)]
      refine (eLpNorm_two_eq_iff_integral_sq_eq (hB.memLp_indepMultiIto hc hDα t)
        (hD_bi.memLp_timeMeasure t)).mpr ?_
      rw [hB.integral_sq_indepMultiIto hc hDα t]
      have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ Function.uncurry D p ^ 2)
          ((timeMeasure t).prod P) := (hD_bi.memLp_timeMeasure t).integrable_sq
      have hqv_eq : ∫ ω, multiItoQuadVar (fun i s ω' ↦ α i * D s ω') t ω ∂P =
          ∫ p, Function.uncurry D p ^ 2 ∂((timeMeasure t).prod P) := by
        have hqv_pt (ω : Ω) :
            multiItoQuadVar (fun i s ω' ↦ α i * D s ω') t ω = itoQuadVar D t ω := by
          simp only [multiItoQuadVar_apply, itoQuadVar_const_mul, ← Finset.sum_mul, hα, one_mul]
        simp_rw [hqv_pt, itoQuadVar_apply]
        change ∫ ω, ∫ s, Function.uncurry D (s, ω) ^ 2 ∂(nnvolume.restrict (Ioc 0 t)) ∂P = _
        rw [nnvolume_def, ← timeMeasure_def]
        exact (integral_prod_symm _ hsq_prod).symm
      exact hqv_eq
    exact (herr t).congr' (.of_forall fun m ↦ (heq m).symm)
  exact ae_eq_of_tendsto_eLpNorm_two hf_mem (hW.memLp_itoIntegral hcW hH t) hI_mem ht₁ ht₂

end LinearCombination

/-! ### 2. Pulling Square-Integrable Measurable Prefactors Out of Itô Integrals -/

section PullOutPrefactor

private lemma abs_clamp_sub_le (R : ℕ) (x : ℝ) :
    |max (-(R : ℝ)) (min (R : ℝ) x) - x| ≤ |x| := by
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  rcases le_total x (-(R : ℝ)) with h1 | h1
  · have hmin : min (R : ℝ) x = x := min_eq_right (h1.trans (by linarith))
    rw [hmin, max_eq_left h1, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total x (R : ℝ) with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
      exact abs_nonneg x
    · rw [min_eq_left h2, max_eq_right (by linarith : -(R : ℝ) ≤ R),
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith

private lemma tendsto_eLpNorm_two_of_tendsto_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : ℕ → α → ℝ} (hg : ∀ R, MemLp (g R) 2 μ)
    (htend : Tendsto (fun R ↦ ∫ x, g R x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun R ↦ eLpNorm (g R) 2 μ) atTop (𝓝 0) := by
  have heq (R : ℕ) : eLpNorm (g R) 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, g R x ^ 2 ∂μ)) := by
    have hnorm : ‖(hg R).toLp (g R)‖ ^ 2 = ∫ x, g R x ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ((hg R).coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [← ENNReal.ofReal_toReal (hg R).eLpNorm_ne_top, ← Lp.norm_toLp (g R) (hg R),
      ← hnorm, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [heq]
  have hsqrt : Tendsto (fun R ↦ Real.sqrt (∫ x, g R x ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htend
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt

private lemma isItoIntegral_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) :
    IsItoIntegral ℱ P W H (hW.itoIntegral H) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hH.isStronglyPredictable, hW.ae_continuous_itoIntegral hc hH, fun t ↦ ?_⟩
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m) (.of_forall (hb m j hj))
  refine ⟨n, τ, a, fun m ↦ (hτ m).monotoneOn, ha, fun ε hε ↦ ?_,
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      ((hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a
        (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t))⟩
  let δ : ℝ≥0∞ := min ε 1
  have hδ0 : δ ≠ 0 := (lt_min hε zero_lt_one).ne'
  have hδ_top : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hsq : Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
        ((timeMeasure t).prod P) ^ 2) atTop (𝓝 0) := by
    simpa only [sq, mul_zero] using ENNReal.Tendsto.mul (herr t) (Or.inr ENNReal.zero_ne_top)
      (herr t) (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hsq (Or.inr (ENNReal.inv_ne_top.mpr hδ0)))
    (fun _ ↦ zero_le) fun m ↦ ?_
  have hsub_sp : IsStronglyPredictable ℱ (fun s ω ↦ simpleHolding (τ m) (n m) (a m) s ω - H s ω) :=
    (brownianIntegrable_simpleHolding (ha m) (ha₂ m)).isStronglyPredictable.sub
      hH.isStronglyPredictable
  have hmeas : Measurable (fun p : ℝ≥0 × Ω ↦
      ‖simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2‖ₑ ^ 2) :=
    ((hsub_sp.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const 2
  have hle_set :
      P {ω | ε ≤ ∫⁻ s, ‖simpleHolding (τ m) (n m) (a m) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t} ≤
      P {ω | δ ≤ ∫⁻ s, ‖simpleHolding (τ m) (n m) (a m) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t} :=
    measure_mono fun _ hω ↦ (min_le_left ε 1).trans hω
  have hmarkov :
      δ * P {ω | δ ≤ ∫⁻ s, ‖simpleHolding (τ m) (n m) (a m) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t} ≤
      ∫⁻ ω, (∫⁻ s, ‖simpleHolding (τ m) (n m) (a m) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t) ∂P :=
    mul_meas_ge_le_lintegral₀ (hmeas.lintegral_prod_left').aemeasurable δ
  have hprod_eq :
      ∫⁻ ω, (∫⁻ s, ‖simpleHolding (τ m) (n m) (a m) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t) ∂P =
      eLpNorm (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
        ((timeMeasure t).prod P) ^ 2 := by
    have hsm : AEStronglyMeasurable
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2)
        ((timeMeasure t).prod P) :=
      (hsub_sp.mono ℱ.predictable_le_prod).aestronglyMeasurable
    rw [← lintegral_prod_symm _ hmeas.aemeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hsm]
    simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  calc P {ω | ε ≤ ∫⁻ s, ‖simpleHolding (τ m) (n m) (a m) s ω - H s ω‖ₑ ^ 2 ∂timeMeasure t}
      ≤ δ⁻¹ * (δ * P {ω | δ ≤ ∫⁻ s, ‖simpleHolding (τ m) (n m) (a m) s ω - H s ω‖ₑ ^ 2
          ∂timeMeasure t}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hδ0 hδ_top, one_mul]; exact hle_set
    _ ≤ δ⁻¹ * eLpNorm (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure t).prod P) ^ 2 := by
        rw [← hprod_eq]; exact mul_le_mul_right hmarkov _

/-- Pulling an `L²(P)` `ℱ u`-measurable prefactor `a` inside an Itô integral over `(u, v]`,
assuming the product integrand is `BrownianIntegrable ℱ P` and `a * (I(σ)_v - I(σ)_u) ∈ L²(P)`. -/
theorem itoIntegral_indicator_Ioc_mul_ae_eq_of_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W σ : ℝ≥0 → Ω → ℝ} {a : Ω → ℝ} {u v T : ℝ≥0}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (huv : u ≤ v) (hvT : v ≤ T)
    (ha_sm : StronglyMeasurable[ℱ u] a) (hσ : BrownianIntegrable ℱ P σ)
    (haσ : BrownianIntegrable ℱ P (fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω * σ s ω) s))
    (hRHS : MemLp (fun ω ↦ a ω * (hW.itoIntegral σ v ω - hW.itoIntegral σ u ω)) 2 P) :
    hW.itoIntegral (fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω * σ s ω) s) T =ᵐ[P]
      fun ω ↦ a ω * (hW.itoIntegral σ v ω - hW.itoIntegral σ u ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let aR : ℕ → Ω → ℝ := fun R ω ↦ max (-(R : ℝ)) (min (R : ℝ) (a ω))
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Ioc u v).indicator (fun _ ↦ a ω * σ s ω) s
  let GR : ℕ → ℝ≥0 → Ω → ℝ := fun R s ω ↦ (Ioc u v).indicator (fun _ ↦ aR R ω * σ s ω) s
  let ΔI : Ω → ℝ := fun ω ↦ hW.itoIntegral σ v ω - hW.itoIntegral σ u ω
  have haR_sm (R : ℕ) : StronglyMeasurable[ℱ u] (aR R) := by
    let _ : MeasurableSpace Ω := ℱ u
    exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf ha_sm)
  have haR_bdd (R : ℕ) (ω : Ω) : |aR R ω| ≤ (R : ℝ) :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R])
      (min_le_left _ _)⟩
  have hGR_bi (R : ℕ) : BrownianIntegrable ℱ P (GR R) := by
    have h1p : IsStronglyPredictable ℱ (fun s ω ↦ (Ioc u v).indicator (fun _ ↦ aR R ω) s) :=
      (brownianIntegrable_indicator_Ioc (P := P) (haR_sm R)
        (MemLp.of_bound ((haR_sm R).mono (ℱ.le u)).aestronglyMeasurable R
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using haR_bdd R ω))).isStronglyPredictable
    have htp : IsStronglyPredictable ℱ (GR R) := by
      rw [show GR R = fun s ω ↦ (Ioc u v).indicator (fun _ ↦ aR R ω) s * σ s ω by
        ext s ω; by_cases hs : s ∈ Ioc u v <;> simp [GR, hs]]
      exact h1p.mul hσ.isStronglyPredictable
    refine ⟨htp, fun S ↦ ((hσ.memLp S).const_mul (R : ℝ)).mono
      (htp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    change |(Ioc u v).indicator (fun _ ↦ aR R p.2 * σ p.1 p.2) p.1| ≤ |(R : ℝ) * σ p.1 p.2|
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    rw [abs_mul, abs_of_nonneg hR0]
    by_cases hs : p.1 ∈ Ioc u v
    · rw [indicator_of_mem hs, abs_mul]
      exact mul_le_mul_of_nonneg_right (haR_bdd R p.2) (abs_nonneg _)
    · rw [indicator_of_notMem hs, abs_zero]; positivity
  let σv : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ v then σ s ω else 0
  have hσv_ito : IsItoIntegral ℱ P W σv (hW.itoIntegral σv) :=
    isItoIntegral_itoIntegral hW hc (hσ.ite_le_const v)
  have hσv_ind := hW.itoIntegral_indicator_Iic_indist hc hσ v
  have hGR_eq (R : ℕ) : hW.itoIntegral (GR R) T =ᵐ[P] fun ω ↦ aR R ω * ΔI ω := by
    have h1 := hσv_ito.indicator_Ioi_bdd_mul hW (haR_sm R)
      ⟨R, fun ω ↦ by simpa [Real.norm_eq_abs] using haR_bdd R ω⟩
    have hGR_eq_Ioi : GR R = fun s ω ↦ (Ioi u).indicator (fun r ↦ aR R ω * σv r ω) s := by
      ext s ω; dsimp only [GR, σv]
      by_cases hs1 : u < s <;> by_cases hs2 : s ≤ v <;> simp [Set.mem_Ioc, Set.mem_Ioi, hs1, hs2]
    rw [← hGR_eq_Ioi] at h1
    have hind := isItoIntegral_unique hW (isItoIntegral_itoIntegral hW hc (hGR_bi R)) h1
    filter_upwards [hind.ae_eq_eval T, hσv_ind.ae_eq_eval T, hσv_ind.ae_eq_eval u] with ω hω hT hu
    have hmin_uT : min u T = u := min_eq_left (huv.trans hvT)
    have hmin_Tv : min T v = v := min_eq_right hvT
    have hmin_uv : min u v = u := min_eq_left huv
    dsimp only [ΔI]
    rw [hω, hmin_uT, hT, hu, hmin_Tv, hmin_uv]
  let f : ℕ → Ω → ℝ := fun R ↦ hW.itoIntegral (GR R) T
  have hf_lp (R : ℕ) : MemLp (f R) 2 P := hW.memLp_itoIntegral hc (hGR_bi R) T
  have hprod_ae (R : ℕ) : MemLp (fun q : ℝ≥0 × Ω ↦ (GR R q.1 q.2 - G q.1 q.2)) 2
      ((timeMeasure T).prod P) :=
    ((hGR_bi R).memLp_timeMeasure T).sub (haσ.memLp_timeMeasure T)
  have ht_L2 : Tendsto (fun R ↦ eLpNorm (f R - hW.itoIntegral G T) 2 P) atTop (𝓝 0) := by
    have heq (R : ℕ) : eLpNorm (f R - hW.itoIntegral G T) 2 P =
        eLpNorm (fun q : ℝ≥0 × Ω ↦ GR R q.1 q.2 - G q.1 q.2) 2 ((timeMeasure T).prod P) := by
      have hsub : f R - hW.itoIntegral G T =ᵐ[P] hW.itoIntegral (GR R - G) T :=
        (hW.itoIntegral_sub_indist hc (hGR_bi R) haσ).symm.ae_eq_eval T
      rw [eLpNorm_congr_ae hsub]
      exact hW.eLpNorm_itoIntegral_eq hc ((hGR_bi R).sub haσ) T
    simp_rw [heq]
    refine tendsto_eLpNorm_two_of_tendsto_integral_sq hprod_ae ?_
    rw [← integral_zero (μ := (timeMeasure T).prod P) (ℝ≥0 × Ω) ℝ]
    refine tendsto_integral_of_dominated_convergence (fun q : ℝ≥0 × Ω ↦ G q.1 q.2 ^ 2)
      (fun R ↦ ((hprod_ae R).aestronglyMeasurable.pow 2))
      (haσ.memLp_timeMeasure T).integrable_sq (fun R ↦ .of_forall fun q ↦ ?_)
      (.of_forall fun q ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (GR R q.1 q.2 - G q.1 q.2),
        ← sq_abs (G q.1 q.2)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      by_cases hq : q.1 ∈ Ioc u v
      · dsimp only [GR, G]
        rw [indicator_of_mem hq, indicator_of_mem hq, ← sub_mul, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_clamp_sub_le R (a q.2)) (abs_nonneg _)
      · dsimp only [GR, G]; rw [indicator_of_notMem hq, indicator_of_notMem hq, sub_self, abs_zero]
    · obtain ⟨N, hN⟩ := exists_nat_ge |a q.2|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun R hR ↦ ?_⟩)
      have habs : |a q.2| ≤ (R : ℝ) := hN.trans (Nat.cast_le.mpr hR)
      have ha_eq : aR R q.2 = a q.2 := by
        dsimp only [aR]
        rw [min_eq_right (abs_le.mp habs).2, max_eq_right (abs_le.mp habs).1]
      dsimp only [GR, G, Pi.zero_apply]
      by_cases hq : q.1 ∈ Ioc u v
      · rw [indicator_of_mem hq, indicator_of_mem hq, ha_eq, sub_self, zero_pow two_ne_zero]
      · rw [indicator_of_notMem hq, indicator_of_notMem hq, sub_self, zero_pow two_ne_zero]
  have ht_RHS : Tendsto (fun R ↦ eLpNorm (f R - fun ω ↦ a ω * ΔI ω) 2 P) atTop (𝓝 0) := by
    have hdiff_lp (R : ℕ) : MemLp (fun ω ↦ (aR R ω - a ω) * ΔI ω) 2 P :=
      ((hf_lp R).sub hRHS).ae_eq (by
        filter_upwards [hGR_eq R] with ω hω
        change f R ω - a ω * ΔI ω = (aR R ω - a ω) * ΔI ω
        dsimp only [f] at hω ⊢; rw [hω]; ring)
    have heq (R : ℕ) : eLpNorm (f R - fun ω ↦ a ω * ΔI ω) 2 P =
        eLpNorm (fun ω ↦ (aR R ω - a ω) * ΔI ω) 2 P := by
      refine eLpNorm_congr_ae ((hGR_eq R).mono fun ω hω ↦ ?_)
      change f R ω - a ω * ΔI ω = (aR R ω - a ω) * ΔI ω
      dsimp only [f] at hω ⊢; rw [hω]; ring
    simp_rw [heq]
    refine tendsto_eLpNorm_two_of_tendsto_integral_sq hdiff_lp ?_
    rw [← integral_zero (μ := P) Ω ℝ]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ (a ω * ΔI ω) ^ 2)
      (fun R ↦ ((hdiff_lp R).aestronglyMeasurable.pow 2)) hRHS.integrable_sq
      (fun R ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs ((aR R ω - a ω) * ΔI ω),
        ← sq_abs (a ω * ΔI ω)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_clamp_sub_le R (a ω)) (abs_nonneg _)
    · obtain ⟨N, hN⟩ := exists_nat_ge |a ω|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun R hR ↦ ?_⟩)
      have habs : |a ω| ≤ (R : ℝ) := hN.trans (Nat.cast_le.mpr hR)
      have ha_eq : aR R ω = a ω := by
        dsimp only [aR]
        rw [min_eq_right (abs_le.mp habs).2, max_eq_right (abs_le.mp habs).1]
      dsimp only [Pi.zero_apply]
      rw [ha_eq, sub_self, zero_mul, zero_pow two_ne_zero]
  exact ae_eq_of_tendsto_eLpNorm_two hf_lp (hW.memLp_itoIntegral hc haσ T) hRHS ht_L2 ht_RHS

end PullOutPrefactor

/-! ### 3. Multidimensional Grid Exponentials and Itô Integral Representation -/

section MultiGridExponential

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Multidimensional grid exponential martingale factor on a time grid `τ : ℕ → ℝ≥0` with
piecewise constant coefficient `θ : ℕ → ι → ℝ`. -/
def multiGridExp (B : ι → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (θ : ℕ → ι → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∏ j ∈ range n, ∏ i : ι,
    Real.exp (θ j i * (B i (τ (j + 1)) ω - B i (τ j) ω) -
      θ j i ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2)

/-- Definitional unfolding of `ProbabilityTheory.multiGridExp`. -/
theorem multiGridExp_def (B : ι → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (θ : ℕ → ι → ℝ) :
    multiGridExp B τ θ = fun n ω ↦ ∏ j ∈ range n, ∏ i : ι,
      Real.exp (θ j i * (B i (τ (j + 1)) ω - B i (τ j) ω) -
        θ j i ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.multiGridExp`. -/
@[simp, grind =]
theorem multiGridExp_apply (B : ι → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (θ : ℕ → ι → ℝ)
    (n : ℕ) (ω : Ω) :
    multiGridExp B τ θ n ω = ∏ j ∈ range n, ∏ i : ι,
      Real.exp (θ j i * (B i (τ (j + 1)) ω - B i (τ j) ω) -
        θ j i ^ 2 * ((τ (j + 1) : ℝ) - τ j) / 2) := by rfl

/-- At `n = 0`, `multiGridExp` equals `1`. -/
@[simp]
theorem multiGridExp_zero (B : ι → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (θ : ℕ → ι → ℝ) :
    multiGridExp B τ θ 0 = 1 := by
  ext ω; simp [multiGridExp_apply]

/-- Step recurrence for `multiGridExp B τ θ (n + 1)`. -/
theorem multiGridExp_succ (B : ι → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (θ : ℕ → ι → ℝ)
    (n : ℕ) (ω : Ω) :
    multiGridExp B τ θ (n + 1) ω = multiGridExp B τ θ n ω * ∏ i : ι,
      Real.exp (θ n i * (B i (τ (n + 1)) ω - B i (τ n) ω) -
        θ n i ^ 2 * ((τ (n + 1) : ℝ) - τ n) / 2) := by
  simp [multiGridExp_apply, Finset.prod_range_succ]

/-- `multiGridExp` is everywhere strictly positive. -/
theorem multiGridExp_pos (B : ι → ℝ≥0 → Ω → ℝ) (τ : ℕ → ℝ≥0) (θ : ℕ → ι → ℝ)
    (n : ℕ) (ω : Ω) : 0 < multiGridExp B τ θ n ω :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _

/-- Adaptedness of `multiGridExp B τ θ n` to `ℱ (τ n)` on any monotone grid `τ`. -/
theorem stronglyMeasurable_multiGridExp {B : ι → ℝ≥0 → Ω → ℝ}
    (hadp : ∀ i, Adapted ℱ (B i)) {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (θ : ℕ → ι → ℝ) (n : ℕ) : StronglyMeasurable[ℱ (τ n)] (multiGridExp B τ θ n) := by
  induction n with
  | zero => rw [multiGridExp_zero]; exact stronglyMeasurable_const
  | succ k ih =>
    have hstep : StronglyMeasurable[ℱ (τ (k + 1))] fun ω ↦ ∏ i : ι,
        Real.exp (θ k i * (B i (τ (k + 1)) ω - B i (τ k) ω) -
          θ k i ^ 2 * ((τ (k + 1) : ℝ) - τ k) / 2) := by
      let _ : MeasurableSpace Ω := ℱ (τ (k + 1))
      refine (Finset.measurable_prod Finset.univ fun i _ ↦ ?_).stronglyMeasurable
      exact Real.continuous_exp.measurable.comp
        ((((((hadp i (τ (k + 1))).sub
          ((hadp i (τ k)).mono (ℱ.mono (hτ (Nat.le_succ k))) le_rfl)).const_mul
            (θ k i)).sub_const _)))
    have hmul : multiGridExp B τ θ (k + 1) = fun ω ↦ multiGridExp B τ θ k ω * ∏ i : ι,
        Real.exp (θ k i * (B i (τ (k + 1)) ω - B i (τ k) ω) -
          θ k i ^ 2 * ((τ (k + 1) : ℝ) - τ k) / 2) :=
      funext (multiGridExp_succ B τ θ k)
    rw [hmul]
    exact (ih.mono (ℱ.mono (hτ (Nat.le_succ k)))).mul hstep

private lemma integrable_and_integral_exp_sub_gaussianReal (c : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ Real.exp (c * x - c ^ 2 * (v : ℝ) / 2)) (gaussianReal 0 v) ∧
      ∫ x, Real.exp (c * x - c ^ 2 * (v : ℝ) / 2) ∂gaussianReal 0 v = 1 := by
  have heq : (fun x : ℝ ↦ Real.exp (c * x - c ^ 2 * (v : ℝ) / 2)) =
      fun x ↦ Real.exp (-(c ^ 2 * (v : ℝ) / 2)) * Real.exp (c * x) := by
    ext x; rw [← Real.exp_add]; congr 1; ring
  rw [heq]; refine ⟨(integrable_exp_mul_gaussianReal c).const_mul _, ?_⟩
  rw [integral_const_mul]
  have hmgf : ∫ x, Real.exp (c * x) ∂gaussianReal 0 v = Real.exp ((v : ℝ) * c ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) c
  rw [hmgf, ← Real.exp_add, show -(c ^ 2 * (v : ℝ) / 2) + (v : ℝ) * c ^ 2 / 2 = 0 by ring,
    Real.exp_zero]

private lemma integrable_and_integral_prod_comp_sub (hB : IsFilteredIndepPreBrownian ℱ B P)
    {a b : ℝ≥0} (hab : a ≤ b) {g : ι → ℝ → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_int : ∀ i, Integrable (g i) (gaussianReal 0 (b - a))) :
    Integrable (fun ω ↦ ∏ i : ι, g i (B i b ω - B i a ω)) P ∧
      ∫ ω, ∏ i : ι, g i (B i b ω - B i a ω) ∂P =
        ∏ i : ι, ∫ x, g i x ∂gaussianReal 0 (b - a) := by
  classical
  have := hB.isProbabilityMeasure
  have hlaw (i : ι) : HasLaw (fun ω ↦ B i b ω - B i a ω) (gaussianReal 0 (b - a)) P :=
    (hB.coord_isFilteredPreBrownianReal i).hasLaw_sub_of_le hab
  have hgi (i : ι) : Integrable (fun ω ↦ g i (B i b ω - B i a ω)) P ∧
      ∫ ω, g i (B i b ω - B i a ω) ∂P = ∫ x, g i x ∂gaussianReal 0 (b - a) := by
    refine ⟨(integrable_map_measure (hg_cont i).aestronglyMeasurable
      (hlaw i).aemeasurable).mp ((hlaw i).map_eq.symm ▸ hg_int i), ?_⟩
    rw [← integral_map (hlaw i).aemeasurable (hg_cont i).aestronglyMeasurable, (hlaw i).map_eq]
  have hind : iIndepFun (fun i ω ↦ g i (B i b ω - B i a ω)) P :=
    (hB.2.2.2 hab).1.comp g fun i ↦ (hg_cont i).measurable
  have hm (i : ι) : Measurable (fun ω ↦ g i (B i b ω - B i a ω)) :=
    (hg_cont i).measurable.comp (((hB.2.2.1 i b).mono (ℱ.le b) le_rfl).sub
      ((hB.2.2.1 i a).mono (ℱ.le a) le_rfl))
  have hint_prod (s : Finset ι) : Integrable (fun ω ↦ ∏ i ∈ s, g i (B i b ω - B i a ω)) P := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have hEq : (fun ω ↦ ∏ i ∈ insert j s, g i (B i b ω - B i a ω)) =
          fun ω ↦ g j (B j b ω - B j a ω) * ∏ i ∈ s, g i (B i b ω - B i a ω) :=
        funext fun _ ↦ Finset.prod_insert hj
      have hfun : (∏ i ∈ s, fun ω ↦ g i (B i b ω - B i a ω)) =
          fun ω ↦ ∏ i ∈ s, g i (B i b ω - B i a ω) := funext fun ω ↦ Finset.prod_apply ω s _
      rw [hEq]
      exact (by rw [← hfun]; exact (hind.indepFun_finsetProd_of_notMem hm hj).symm :
        IndepFun _ _ P).integrable_mul (hgi j).1 ih
  refine ⟨hint_prod Finset.univ, ?_⟩
  rw [hind.integral_fun_prod_eq_prod_integral fun i ↦ (hm i).aestronglyMeasurable]
  exact Finset.prod_congr rfl fun i _ ↦ (hgi i).2

private def stepExp (B : ι → ℝ≥0 → Ω → ℝ) (v : ι → ℝ) (a b : ℝ≥0) (ω : Ω) : ℝ :=
  ∏ i : ι, Real.exp (v i * (B i b ω - B i a ω) - v i ^ 2 * ((b : ℝ) - (a : ℝ)) / 2)

private lemma stepExp_self (B : ι → ℝ≥0 → Ω → ℝ) (v : ι → ℝ) (a : ℝ≥0) (ω : Ω) :
    stepExp B v a a ω = 1 := by simp [stepExp]

private lemma stepExp_zero (B : ι → ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (ω : Ω) :
    stepExp B 0 a b ω = 1 := by simp [stepExp]

private lemma stepExp_sq (B : ι → ℝ≥0 → Ω → ℝ) (v : ι → ℝ) (a b : ℝ≥0) (ω : Ω) :
    stepExp B v a b ω ^ 2 =
      Real.exp ((∑ i : ι, v i ^ 2) * ((b : ℝ) - (a : ℝ))) * stepExp B (fun i ↦ 2 * v i) a b ω := by
  simp only [stepExp, ← Finset.prod_pow, Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private lemma measurable_stepExp_comap (B : ι → ℝ≥0 → Ω → ℝ) (v : ι → ℝ) (a b : ℝ≥0) :
    Measurable[MeasurableSpace.comap (fun ω i ↦ B i b ω - B i a ω) inferInstance]
      (stepExp B v a b) :=
  (continuous_finsetProd Finset.univ fun i _ ↦ by fun_prop :
    Continuous fun x : ι → ℝ ↦
      ∏ i : ι, Real.exp (v i * x i - v i ^ 2 * ((b : ℝ) - (a : ℝ)) / 2)).measurable.comp
    (comap_measurable fun ω i ↦ B i b ω - B i a ω)

private lemma stronglyMeasurable_stepExp (hB : IsFilteredIndepPreBrownian ℱ B P) (v : ι → ℝ)
    {a b : ℝ≥0} (hab : a ≤ b) : StronglyMeasurable[ℱ b] (stepExp B v a b) := by
  let _ : MeasurableSpace Ω := ℱ b
  have hm : Measurable (fun ω i ↦ B i b ω - B i a ω) :=
    measurable_pi_iff.mpr fun i ↦
      (hB.2.2.1 i b).sub ((hB.2.2.1 i a).mono (ℱ.mono hab) le_rfl)
  exact ((measurable_stepExp_comap B v a b).mono hm.comap_le le_rfl).stronglyMeasurable

private lemma integrable_stepExp_and_integral_eq_one (hB : IsFilteredIndepPreBrownian ℱ B P)
    (v : ι → ℝ) {a b : ℝ≥0} (hab : a ≤ b) :
    Integrable (stepExp B v a b) P ∧ ∫ ω, stepExp B v a b ω ∂P = 1 := by
  have h1 := integrable_and_integral_prod_comp_sub hB hab
    (g := fun i x ↦ Real.exp (v i * x - v i ^ 2 * ((b : ℝ) - (a : ℝ)) / 2)) (fun _ ↦ by fun_prop)
    fun i ↦ by rw [← NNReal.coe_sub hab]; exact (integrable_and_integral_exp_sub_gaussianReal _ _).1
  refine ⟨h1.1, h1.2.trans (Finset.prod_eq_one fun i _ ↦ ?_)⟩
  rw [← NNReal.coe_sub hab]; exact (integrable_and_integral_exp_sub_gaussianReal (v i) (b - a)).2

private lemma memLp_two_stepExp_and_integral_sq (hB : IsFilteredIndepPreBrownian ℱ B P)
    (v : ι → ℝ) {a b : ℝ≥0} (hab : a ≤ b) :
    MemLp (stepExp B v a b) 2 P ∧
      ∫ ω, stepExp B v a b ω ^ 2 ∂P = Real.exp ((∑ i : ι, v i ^ 2) * ((b : ℝ) - (a : ℝ))) := by
  have h2 := integrable_stepExp_and_integral_eq_one hB (fun i ↦ 2 * v i) hab
  have hsm : StronglyMeasurable (stepExp B v a b) :=
    (stronglyMeasurable_stepExp hB v hab).mono (ℱ.le b)
  have heq : (fun ω ↦ stepExp B v a b ω ^ 2) =
      fun ω ↦ Real.exp ((∑ i : ι, v i ^ 2) * ((b : ℝ) - (a : ℝ))) *
        stepExp B (fun i ↦ 2 * v i) a b ω := funext (stepExp_sq B v a b)
  have hint_sq : Integrable (fun ω ↦ stepExp B v a b ω ^ 2) P := by
    rw [heq]; exact h2.1.const_mul _
  refine ⟨(memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hint_sq, ?_⟩
  rw [heq, integral_const_mul, h2.2, mul_one]

private lemma brownianIntegrable_stochasticExp_mul_of_bdd {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K) :
    BrownianIntegrable ℱ P (fun s ω ↦ hW.stochasticExp H s ω * H s ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hHb p.1 p.2)⟩
  have hH_loc := hH_bi.locallyBrownianIntegrable
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ hW.stochasticExp H s ω * H s ω) :=
    (hW.isStronglyPredictable_stochasticExp hH_pred).mul hH_pred
  refine ⟨hpred, fun u ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def,
    memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable]
  have hqv (s : ℝ≥0) (hs : s ≤ u) : ∀ᵐ ω ∂P, itoQuadVar H s ω ≤ K ^ 2 * (u : ℝ) :=
    hH_loc.ae_integrableOn_sq.mono fun ω hsq ↦ by
      rw [itoQuadVar_apply]
      calc ∫ r in Ioc 0 s, (H r ω) ^ 2 ∂nnvolume
          ≤ ∫ _ in Ioc 0 s, K ^ 2 ∂nnvolume :=
            setIntegral_mono_on (hsq s)
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun r _ ↦ sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hHb r ω)
        _ = K ^ 2 * (s : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal, mul_comm]
        _ ≤ K ^ 2 * (u : ℝ) :=
            mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (sq_nonneg K)
  have hZ_lint (s : ℝ≥0) (hs : s ≤ u) :
      ∫⁻ ω, ‖hW.stochasticExp H s ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal (Real.exp (K ^ 2 * (u : ℝ))) := by
    have hmp := hW.memLp_stochasticExp_of_itoQuadVar_le hc hH_loc (hqv s hs) (p := 2) one_le_two
    have hmem2 : MemLp (hW.stochasticExp H s) 2 P := by
      simpa only [ENNReal.ofReal_ofNat] using hmp.1
    have hcongr : ∫⁻ ω, ‖hW.stochasticExp H s ω‖ₑ ^ (2 : ℝ) ∂P =
        ∫⁻ ω, ENNReal.ofReal ((hW.stochasticExp H s ω) ^ 2) ∂P := lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hW.stochasticExp_nonneg H s ω), ENNReal.rpow_two,
        ENNReal.ofReal_pow (hW.stochasticExp_nonneg H s ω) 2]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hmem2.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    have hbd : ∫ ω, (hW.stochasticExp H s ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (u : ℝ)) := by
      simpa [show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num] using hmp.2
    exact ENNReal.ofReal_le_ofReal hbd
  have hprod_lt : ∫⁻ q, ‖hW.stochasticExp H q.1 q.2 * H q.1 q.2‖ₑ ^ (2 : ℝ)
      ∂((timeMeasure u).prod P) < ∞ := by
    have hmeas_e : Measurable
        (fun q : ℝ≥0 × Ω ↦ ‖hW.stochasticExp H q.1 q.2 * H q.1 q.2‖ₑ ^ (2 : ℝ)) :=
      ((hpred.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const (2 : ℝ)
    rw [lintegral_prod _ hmeas_e.aemeasurable]
    have hae : ∀ᵐ s ∂timeMeasure u, s ∈ Ioc 0 u := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    have hle : ∫⁻ s, (∫⁻ ω, ‖hW.stochasticExp H s ω * H s ω‖ₑ ^ (2 : ℝ) ∂P) ∂timeMeasure u ≤
        ∫⁻ _s, ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (Real.exp (K ^ 2 * (u : ℝ)))
          ∂timeMeasure u := by
      refine lintegral_mono_ae (hae.mono fun s hs ↦ ?_)
      calc ∫⁻ ω, ‖hW.stochasticExp H s ω * H s ω‖ₑ ^ (2 : ℝ) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (K ^ 2) * ‖hW.stochasticExp H s ω‖ₑ ^ (2 : ℝ) ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ two_pos.le, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ bot_le
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
              sq_abs]
            exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hHb s ω))
        _ = ENNReal.ofReal (K ^ 2) * ∫⁻ ω, ‖hW.stochasticExp H s ω‖ₑ ^ (2 : ℝ) ∂P :=
            lintegral_const_mul _ (((hW.stronglyAdapted_stochasticExp hH_pred s).mono
              (ℱ.le s)).measurable.eNorm.pow_const _)
        _ ≤ ENNReal.ofReal (K ^ 2) * ENNReal.ofReal (Real.exp (K ^ 2 * (u : ℝ))) :=
            mul_le_mul_of_nonneg_left (hZ_lint s hs.2) bot_le
    refine hle.trans_lt ?_
    rw [lintegral_const, timeMeasure_def, Measure.restrict_apply_univ, ← nnvolume_def, nnvolume_Ioc,
      tsub_zero]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.coe_lt_top
  simpa only [ENNReal.toReal_ofNat, Function.uncurry_def] using
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hprod_lt.ne

private lemma itoIntegral_indicator_Ioc_eq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b) (r : ℝ) :
    ∀ s ∈ Ioc a b, hW.itoIntegral (fun u (_ : Ω) ↦ if u ∈ Ioc a b then r else 0) s =ᵐ[P]
      fun ω ↦ r * (W s ω - W a ω) := by
  intro s hs
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun u _ ↦ if u ∈ Ioc a b then r else 0
  let Hb : ℝ≥0 → Ω → ℝ := fun u _ ↦ if u ≤ b then r else 0
  let Ha : ℝ≥0 → Ω → ℝ := fun u _ ↦ if u ≤ a then r else 0
  let C : ℝ≥0 → Ω → ℝ := fun _ _ ↦ r
  have hOne_bi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hC_bi : BrownianIntegrable ℱ P C :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hHb_bi : BrownianIntegrable ℱ P Hb := hC_bi.ite_le_const b
  have hHa_bi : BrownianIntegrable ℱ P Ha := hC_bi.ite_le_const a
  have hH_eq : H = Hb - Ha := by
    ext u ω; simp only [H, Hb, Ha, Pi.sub_apply, Set.mem_Ioc]
    by_cases hua : u ≤ a
    · have hub : u ≤ b := hua.trans hab
      simp [hua, hub, not_lt_of_ge hua]
    · have hau : a < u := lt_of_not_ge hua
      by_cases hub : u ≤ b <;> simp [hua, hau, hub]
  have hsub := ((hW.itoIntegral_sub_indist hc hHb_bi hHa_bi).ae_eq_eval s).symm
  rw [← hH_eq] at hsub
  have hIb := (hW.itoIntegral_indicator_Iic_indist hc hC_bi b).ae_eq_eval s
  have hIa := (hW.itoIntegral_indicator_Iic_indist hc hC_bi a).ae_eq_eval s
  have hC_id (t : ℝ≥0) : hW.itoIntegral C t =ᵐ[P] fun ω ↦ r * W t ω := by
    have h1 : (fun u (ω : Ω) ↦ r * (1 : ℝ≥0 → Ω → ℝ) u ω) = C := by ext u ω; simp [C]
    have hm := (hW.itoIntegral_const_mul_indist hc hOne_bi r).ae_eq_eval t
    rw [h1] at hm
    filter_upwards [hm, (hW.itoIntegral_one_indist hc).ae_eq_eval t] with ω h1ω h2ω
    rw [h1ω, h2ω]
  filter_upwards [hsub, hIb, hIa, hC_id (min s b), hC_id (min s a)] with ω hsω hbω haω hcb hca
  change hW.itoIntegral H s ω = r * (W s ω - W a ω)
  have hb' : hW.itoIntegral Hb s ω = r * W (min s b) ω := by
    change hW.itoIntegral (fun u ω' ↦ if u ≤ b then C u ω' else 0) s ω = _; rw [hbω, hcb]
  have ha' : hW.itoIntegral Ha s ω = r * W (min s a) ω := by
    change hW.itoIntegral (fun u ω' ↦ if u ≤ a then C u ω' else 0) s ω = _; rw [haω, hca]
  rw [← hsω]; simp only [Pi.sub_apply]
  rw [hb', ha', min_eq_left hs.2, min_eq_right hs.1.le]; ring

private lemma itoQuadVar_indicator_Ioc_eq {Ω : Type*} (a b s : ℝ≥0)
    (has : a < s) (hsb : s ≤ b) (r : ℝ) (ω : Ω) :
    itoQuadVar (fun u (_ : Ω) ↦ if u ∈ Ioc a b then r else 0) s ω = r ^ 2 * ((s : ℝ) - a) := by
  rw [itoQuadVar_apply]
  have heq : (fun u : ℝ≥0 ↦ (if u ∈ Ioc a b then r else 0) ^ 2) =
      (Ioc a b).indicator (fun _ ↦ r ^ 2) := by
    ext u; by_cases hu : u ∈ Ioc a b <;> simp [hu]
  rw [heq, setIntegral_indicator measurableSet_Ioc]
  have hinter : Ioc 0 s ∩ Ioc a b = Ioc a s := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨a.coe_nonneg.trans_lt h1, h2⟩, h1, h2.trans hsb⟩⟩
  rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
    ENNReal.coe_toReal, NNReal.coe_sub has.le, mul_comm]

private lemma exists_indepMultiIto_mul_stepExp
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {a b T : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    {M : Ω → ℝ} (hM_sm : StronglyMeasurable[ℱ a] M) (hM_lp : MemLp M 2 P)
    {G₀ : ι → ℝ≥0 → Ω → ℝ} (hG₀ : ∀ i, BrownianIntegrable ℱ P (G₀ i))
    (hM_eq : M =ᵐ[P] fun ω ↦ 1 + indepMultiIto hB G₀ T ω) (v : ι → ℝ) :
    MemLp (fun ω ↦ M ω * stepExp B v a b ω) 2 P ∧
      ∃ G : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (G i)) ∧
        (fun ω ↦ M ω * stepExp B v a b ω) =ᵐ[P] fun ω ↦ 1 + indepMultiIto hB G T ω := by
  classical
  have := hB.isProbabilityMeasure
  let E : Ω → ℝ := stepExp B v a b
  have hE_lp := (memLp_two_stepExp_and_integral_sq hB v hab).1
  have hE_meas : Measurable[MeasurableSpace.comap (fun ω i ↦ B i b ω - B i a ω) inferInstance] E :=
    measurable_stepExp_comap B v a b
  have hind_ME : IndepFun M E P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le (hB.2.2.2 hab).2.symm hM_sm.measurable.comap_le hE_meas.comap_le
  have hind_ME_sq : IndepFun (fun ω ↦ M ω ^ 2) (fun ω ↦ E ω ^ 2) P :=
    hind_ME.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hME_sq_int : Integrable (fun ω ↦ (M ω * E ω) ^ 2) P := by
    have heq : (fun ω ↦ (M ω * E ω) ^ 2) = fun ω ↦ M ω ^ 2 * E ω ^ 2 := by ext ω; ring
    rw [heq]; exact hind_ME_sq.integrable_mul hM_lp.integrable_sq hE_lp.integrable_sq
  have hME_sm : StronglyMeasurable (fun ω ↦ M ω * E ω) :=
    (hM_sm.mono (ℱ.le a)).mul ((stronglyMeasurable_stepExp hB v hab).mono (ℱ.le b))
  have hME_lp : MemLp (fun ω ↦ M ω * E ω) 2 P :=
    (memLp_two_iff_integrable_sq hME_sm.aestronglyMeasurable).mpr hME_sq_int
  refine ⟨hME_lp, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact ⟨G₀, hG₀, hM_eq.mono fun ω hω ↦ by simp [stepExp_self, hω]⟩
  by_cases hv : v = 0
  · subst hv
    exact ⟨G₀, hG₀, hM_eq.mono fun ω hω ↦ by simp [stepExp_zero, hω]⟩
  have hsum_pos : 0 < ∑ i : ι, v i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := by
      by_contra hnot; apply hv; ext i; push Not at hnot; exact hnot i
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  let r : ℝ := Real.sqrt (∑ i : ι, v i ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hsum_pos
  have hr_sq : r ^ 2 = ∑ i : ι, v i ^ 2 := Real.sq_sqrt hsum_pos.le
  let α : ι → ℝ := fun i ↦ v i / r
  have hα : ∑ i : ι, α i ^ 2 = 1 := by
    simp only [α, div_pow, ← Finset.sum_div, ← hr_sq, div_self (sq_pos_of_pos hr).ne']
  have hrv (i : ι) : r * α i = v i := mul_div_cancel₀ (v i) hr.ne'
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i : ι, α i * B i t ω
  let hW := hB.linearCombination_isFilteredPreBrownianReal hα
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := by
    filter_upwards [ae_all_iff.mpr hc] with ω hω
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (hω i)
  let H : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ∈ Ioc a b then r else 0
  have hH_pred : IsStronglyPredictable ℱ H :=
    (Measurable.ite (ℱ.measurable_fst_predictable measurableSet_Ioc)
      measurable_const measurable_const).stronglyMeasurable
  have hH_bdd (s : ℝ≥0) (ω : Ω) : |H s ω| ≤ r := by
    dsimp only [H]; split_ifs <;> simp [abs_of_pos hr, hr.le]
  have hH_bi : BrownianIntegrable ℱ P H := ⟨hH_pred, fun _ ↦
    MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable r
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hH_bdd p.1 p.2)⟩
  let Hprod : ℝ≥0 → Ω → ℝ := fun s ω ↦ hW.stochasticExp H s ω * H s ω
  have hHprod_bi : BrownianIntegrable ℱ P Hprod :=
    brownianIntegrable_stochasticExp_mul_of_bdd hW hcW hH_pred hr.le hH_bdd
  have hHprod_zero {s : ℝ≥0} (hs : s ∉ Ioc a b) (ω : Ω) : Hprod s ω = 0 := by
    dsimp only [Hprod, H]; rw [ite_eq_right hs, mul_zero]
  have hW_sub_eq (s : ℝ≥0) (ω : Ω) :
      r * (W s ω - W a ω) = ∑ i : ι, v i * (B i s ω - B i a ω) := by
    dsimp only [W]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_sub]
      calc r * (α i * (B i s ω - B i a ω)) = (r * α i) * (B i s ω - B i a ω) := by ring
        _ = v i * (B i s ω - B i a ω) := by rw [hrv i]
  have hZ_eq_step (s : ℝ≥0) (hs : s ∈ Ioc a b) :
      hW.stochasticExp H s =ᵐ[P] stepExp B v a s := by
    have hloc := (hW.localItoIntegral_eq_itoIntegral_indist hcW hH_bi).ae_eq_eval s
    have hito := itoIntegral_indicator_Ioc_eq_sub hW hcW hab_lt.le r s hs
    filter_upwards [hloc, hito] with ω hl hi
    rw [hW.stochasticExp_apply, hl, hi, itoQuadVar_indicator_Ioc_eq a b s hs.1 hs.2 r ω,
      hW_sub_eq s ω, hr_sq, stepExp, ← Real.exp_sum]
    congr 1; rw [Finset.sum_sub_distrib]; congr 1
    simp_rw [mul_div_assoc, ← Finset.sum_mul]
    ring
  have hIto_b_eq : hW.itoIntegral Hprod T =ᵐ[P] fun ω ↦ E ω - 1 := by
    have hsde := (hW.stochasticExp_eq_one_add_localItoIntegral_indist hcW
      hH_bi.locallyBrownianIntegrable).ae_eq_eval b
    have hloc := (hW.localItoIntegral_eq_itoIntegral_indist hcW hHprod_bi).ae_eq_eval b
    have hcut := (hW.itoIntegral_indicator_Iic_indist hcW hHprod_bi b).ae_eq_eval T
    have hHprod_Iic : (fun s ω ↦ if s ≤ b then Hprod s ω else 0) = Hprod := by
      ext s ω; by_cases hs : s ≤ b
      · simp [hs]
      · simp [hs, hHprod_zero (fun h ↦ hs h.2)]
    rw [hHprod_Iic, min_eq_right hbT] at hcut
    filter_upwards [hsde, hloc, hcut, hZ_eq_step b ⟨hab_lt, le_rfl⟩] with ω h1 h2 h3 hZ
    change hW.stochasticExp H b ω = 1 + hW.localItoIntegral Hprod b ω at h1
    change hW.stochasticExp H b ω = E ω at hZ
    linarith [h1, h2, h3, hZ]
  have hIto_a_eq : hW.itoIntegral Hprod a =ᵐ[P] 0 := by
    have hcut := (hW.itoIntegral_indicator_Iic_indist hcW hHprod_bi a).ae_eq_eval a
    have hHprod_zero_a : (fun s ω ↦ if s ≤ a then Hprod s ω else 0) = 0 := by
      ext s ω; by_cases hs : s ≤ a
      · simp [hs, hHprod_zero (fun h ↦ not_lt_of_ge hs h.1)]
      · simp [hs]
    rw [hHprod_zero_a, min_self] at hcut
    filter_upwards [hcut, (hW.itoIntegral_zero_indist hcW).ae_eq_eval a] with ω h1 h0
    rw [← h1, h0]; rfl
  have hIto_T_eq : hW.itoIntegral Hprod b =ᵐ[P] hW.itoIntegral Hprod T := by
    have hcut := (hW.itoIntegral_indicator_Iic_indist hcW hHprod_bi b).ae_eq_eval T
    have hHprod_Iic : (fun s ω ↦ if s ≤ b then Hprod s ω else 0) = Hprod := by
      ext s ω; by_cases hs : s ≤ b <;> simp [hs, hHprod_zero]
    rw [hHprod_Iic, min_eq_right hbT] at hcut
    exact hcut.symm
  let MH : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Ioc a b).indicator (fun _ ↦ M ω * Hprod s ω) s
  have hMH_eq (s : ℝ≥0) (ω : Ω) : MH s ω = M ω * Hprod s ω := by
    dsimp only [MH]; by_cases hs : s ∈ Ioc a b
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs, hHprod_zero hs ω, mul_zero]
  have hMH_pred : IsStronglyPredictable ℱ MH := by
    let τ₁ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then a else b
    have h1p : IsStronglyPredictable ℱ (fun s ω ↦ (Ioc a b).indicator (fun _ ↦ M ω) s) := by
      rw [show (fun s ω ↦ (Ioc a b).indicator (fun _ ↦ M ω) s) = simpleHolding τ₁ 1 (fun _ ↦ M) by
        ext s ω; simp [simpleHolding_def, τ₁]]
      exact isStronglyPredictable_simpleHolding fun j hj ↦ by
        have : j = 0 := Nat.lt_one_iff.mp hj; subst this; simpa [τ₁] using hM_sm
    rw [show MH = fun s ω ↦ (Ioc a b).indicator (fun _ ↦ M ω) s * Hprod s ω by
      ext s ω; by_cases hs : s ∈ Ioc a b <;> simp [MH, hs]]
    exact h1p.mul hHprod_bi.isStronglyPredictable
  have hMH_bi : BrownianIntegrable ℱ P MH := by
    refine ⟨hMH_pred, fun S' ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def,
      memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hMH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable]
    let C : ℝ := (∫ ω, M ω ^ 2 ∂P) * (r ^ 2 * Real.exp (r ^ 2 * (b : ℝ)))
    have hC0 : 0 ≤ C := mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    have hlint_s (s : ℝ≥0) : ∫⁻ ω, ‖MH s ω‖ₑ ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal C := by
      by_cases hs : s ∈ Ioc a b
      · have hstep_lp := memLp_two_stepExp_and_integral_sq hB v hs.1.le
        have hstep_meas :
            Measurable[MeasurableSpace.comap (fun ω i ↦ B i s ω - B i a ω) inferInstance]
              (stepExp B v a s) := measurable_stepExp_comap B v a s
        have hind_s : IndepFun M (stepExp B v a s) P := by
          rw [IndepFun_iff_Indep]
          exact indep_of_indep_of_le (hB.2.2.2 hs.1.le).2.symm
            hM_sm.measurable.comap_le hstep_meas.comap_le
        have hind_s_sq : IndepFun (fun ω ↦ M ω ^ 2) (fun ω ↦ stepExp B v a s ω ^ 2) P :=
          hind_s.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        have hprod_int : Integrable (fun ω ↦ M ω ^ 2 * stepExp B v a s ω ^ 2) P :=
          hind_s_sq.integrable_mul hM_lp.integrable_sq hstep_lp.1.integrable_sq
        have hMH_sq_ae : (fun ω ↦ MH s ω ^ 2) =ᵐ[P]
            fun ω ↦ r ^ 2 * (M ω ^ 2 * stepExp B v a s ω ^ 2) :=
          (hZ_eq_step s hs).mono fun ω hZ ↦ by
            change MH s ω ^ 2 = r ^ 2 * (M ω ^ 2 * stepExp B v a s ω ^ 2)
            rw [hMH_eq s ω]; dsimp only [Hprod, H]; rw [ite_eq_left hs, hZ]; ring
        have hMH_sq_int : Integrable (fun ω ↦ MH s ω ^ 2) P :=
          (hprod_int.const_mul (r ^ 2)).congr hMH_sq_ae.symm
        have hMH_int_le : ∫ ω, MH s ω ^ 2 ∂P ≤ C := by
          have hmul_eq : ∫ ω, M ω ^ 2 * stepExp B v a s ω ^ 2 ∂P =
              (∫ ω, M ω ^ 2 ∂P) * ∫ ω, stepExp B v a s ω ^ 2 ∂P :=
            hind_s_sq.integral_mul_eq_mul_integral hM_lp.integrable_sq.aestronglyMeasurable
              hstep_lp.1.integrable_sq.aestronglyMeasurable
          rw [integral_congr_ae hMH_sq_ae, integral_const_mul, hmul_eq, hstep_lp.2, ← hr_sq]
          calc r ^ 2 * ((∫ ω, M ω ^ 2 ∂P) * Real.exp (r ^ 2 * ((s : ℝ) - a)))
              = (∫ ω, M ω ^ 2 ∂P) * (r ^ 2 * Real.exp (r ^ 2 * ((s : ℝ) - a))) := by ring
            _ ≤ C := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (by linarith [a.coe_nonneg, NNReal.coe_le_coe.mpr hs.2])
                  (sq_nonneg _))) (sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)
        have hcongr : ∫⁻ ω, ‖MH s ω‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal (MH s ω ^ 2) ∂P :=
          lintegral_congr fun ω ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
              ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hMH_sq_int
          (.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hMH_int_le
      · have h0 : ∀ ω, ‖MH s ω‖ₑ ^ (2 : ℝ) = 0 := fun ω ↦ by
          rw [hMH_eq s ω, hHprod_zero hs ω, mul_zero, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
        simp_rw [h0, lintegral_zero]; exact bot_le
    have hmeas_e : Measurable (fun q : ℝ≥0 × Ω ↦ ‖MH q.1 q.2‖ₑ ^ (2 : ℝ)) :=
      ((hMH_pred.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const (2 : ℝ)
    have hprod_lt : ∫⁻ q, ‖MH q.1 q.2‖ₑ ^ (2 : ℝ) ∂((timeMeasure S').prod P) < ∞ := by
      rw [lintegral_prod _ hmeas_e.aemeasurable]
      calc ∫⁻ s, ∫⁻ ω, ‖MH s ω‖ₑ ^ (2 : ℝ) ∂P ∂timeMeasure S'
          ≤ ∫⁻ _s, ENNReal.ofReal C ∂timeMeasure S' := lintegral_mono hlint_s
        _ = ENNReal.ofReal C * timeMeasure S' Set.univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    simpa only [ENNReal.toReal_ofNat, Function.uncurry_def] using
      ENNReal.rpow_lt_top_of_nonneg (by positivity) hprod_lt.ne
  have hRHS_lp : MemLp (fun ω ↦ M ω *
      (hW.itoIntegral Hprod b ω - hW.itoIntegral Hprod a ω)) 2 P := by
    have hae : (fun ω ↦ M ω * (hW.itoIntegral Hprod b ω - hW.itoIntegral Hprod a ω)) =ᵐ[P]
        fun ω ↦ M ω * E ω - M ω := by
      filter_upwards [hIto_T_eq, hIto_b_eq, hIto_a_eq] with ω hT hb ha
      rw [hT, hb, ha, Pi.zero_apply, sub_zero]; ring
    exact (hME_lp.sub hM_lp).ae_eq hae.symm
  have hpull := itoIntegral_indicator_Ioc_mul_ae_eq_of_memLp hW hcW hab_lt.le hbT
    hM_sm hHprod_bi hMH_bi hRHS_lp
  have hlin := (hB.itoIntegral_linearCombination_indist hc hα hMH_bi).ae_eq_eval T
  let G : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ G₀ i s ω + α i * MH s ω
  have hG_bi (i : ι) : BrownianIntegrable ℱ P (G i) :=
    ⟨(hG₀ i).isStronglyPredictable.add (hMH_bi.const_mul (α i)).isStronglyPredictable,
      fun S' ↦ ((hG₀ i).memLp S').add ((hMH_bi.const_mul (α i)).memLp S')⟩
  refine ⟨G, hG_bi, ?_⟩
  have hadd (i : ι) :=
    ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_add_indist (hc i)
      (hG₀ i) (hMH_bi.const_mul (α i))).ae_eq_eval T
  filter_upwards [hM_eq, hpull, hlin, hIto_T_eq, hIto_b_eq, hIto_a_eq,
    ae_all_iff.mpr hadd] with ω hMω hpω hlω hTω hbω haω haddω
  have hG_sum : indepMultiIto hB G T ω =
      indepMultiIto hB G₀ T ω + indepMultiIto hB (fun i s ω' ↦ α i * MH s ω') T ω := by
    simp only [indepMultiIto_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ haddω i
  rw [hG_sum, ← hlω, hpω, hTω, hbω, haω, Pi.zero_apply, sub_zero, hMω]
  ring

/-- Every multidimensional grid exponential `multiGridExp B τ θ n` belongs to `L²(P)`. -/
theorem IsFilteredIndepPreBrownian.memLp_two_multiGridExp
    (hB : IsFilteredIndepPreBrownian ℱ B P) {τ : ℕ → ℝ≥0} (hτ : Monotone τ)
    (θ : ℕ → ι → ℝ) (n : ℕ) : MemLp (multiGridExp B τ θ n) 2 P := by
  have := hB.isProbabilityMeasure
  induction n with
  | zero => simp only [multiGridExp_zero]; exact memLp_const 1
  | succ k ih =>
    have heq : multiGridExp B τ θ (k + 1) =
        fun ω ↦ multiGridExp B τ θ k ω * stepExp B (θ k) (τ k) (τ (k + 1)) ω :=
      funext (multiGridExp_succ B τ θ k)
    rw [heq]
    have hE_lp := (memLp_two_stepExp_and_integral_sq hB (θ k) (hτ (Nat.le_succ k))).1
    have hM_sm := stronglyMeasurable_multiGridExp hB.2.2.1 hτ θ k
    have hE_meas : Measurable[MeasurableSpace.comap
        (fun ω i ↦ B i (τ (k + 1)) ω - B i (τ k) ω) inferInstance]
        (stepExp B (θ k) (τ k) (τ (k + 1))) :=
      measurable_stepExp_comap B (θ k) (τ k) (τ (k + 1))
    have hind : IndepFun (multiGridExp B τ θ k) (stepExp B (θ k) (τ k) (τ (k + 1))) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le (hB.2.2.2 (hτ (Nat.le_succ k))).2.symm
        hM_sm.measurable.comap_le hE_meas.comap_le
    have hind_sq : IndepFun (fun ω ↦ multiGridExp B τ θ k ω ^ 2)
        (fun ω ↦ stepExp B (θ k) (τ k) (τ (k + 1)) ω ^ 2) P :=
      hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hint_sq : Integrable
        (fun ω ↦ (multiGridExp B τ θ k ω * stepExp B (θ k) (τ k) (τ (k + 1)) ω) ^ 2) P := by
      have hmul : (fun ω ↦ (multiGridExp B τ θ k ω * stepExp B (θ k) (τ k) (τ (k + 1)) ω) ^ 2) =
          fun ω ↦ multiGridExp B τ θ k ω ^ 2 * stepExp B (θ k) (τ k) (τ (k + 1)) ω ^ 2 := by
        ext ω; ring
      rw [hmul]; exact hind_sq.integrable_mul ih.integrable_sq hE_lp.integrable_sq
    have hsm : StronglyMeasurable
        (fun ω ↦ multiGridExp B τ θ k ω * stepExp B (θ k) (τ k) (τ (k + 1)) ω) :=
      (hM_sm.mono (ℱ.le _)).mul
        ((stronglyMeasurable_stepExp hB (θ k) (hτ (Nat.le_succ k))).mono (ℱ.le _))
    exact (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hint_sq

/-- **Multidimensional grid exponential Itô representation**: every deterministic multidimensional
grid exponential `multiGridExp B τ θ n` on `[0, T]` equals `1 + indepMultiIto hB G T` almost
surely for some coordinatewise `BrownianIntegrable ℱ P` family `G`. -/
theorem IsFilteredIndepPreBrownian.multiGridExp_eq_one_add_indepMultiIto
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {T : ℝ≥0} {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : Monotone τ) (hτ_le : τ n ≤ T)
    (θ : ℕ → ι → ℝ) :
    ∃ G : ι → ℝ≥0 → Ω → ℝ, (∀ i, BrownianIntegrable ℱ P (G i)) ∧
      multiGridExp B τ θ n =ᵐ[P] fun ω ↦ 1 + indepMultiIto hB G T ω := by
  have := hB.isProbabilityMeasure
  induction n with
  | zero =>
    refine ⟨0, fun _ ↦ ⟨stronglyMeasurable_const, fun _ ↦ memLp_const 0⟩, ?_⟩
    filter_upwards [ae_all_iff.mpr fun i ↦
      ((hB.coord_isFilteredPreBrownianReal i).itoIntegral_zero_indist (hc i)).ae_eq_eval T]
      with ω hω
    simp [indepMultiIto_apply, Finset.sum_eq_zero fun i _ ↦ hω i]
  | succ k ih =>
    obtain ⟨G₀, hG₀, hM₀⟩ := ih ((hτ (Nat.le_succ k)).trans hτ_le)
    have hstep := exists_indepMultiIto_mul_stepExp hB hc (hτ (Nat.le_succ k)) hτ_le
      (stronglyMeasurable_multiGridExp hB.2.2.1 hτ θ k)
      (hB.memLp_two_multiGridExp hτ θ k) hG₀ hM₀ (θ k)
    rcases hstep with ⟨_, G, hG, hEq⟩
    refine ⟨G, hG, ?_⟩
    simpa only [funext (multiGridExp_succ B τ θ k), stepExp] using hEq

end MultiGridExponential

end ProbabilityTheory

end
end
