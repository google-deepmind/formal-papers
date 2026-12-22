module

public import PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard
public import PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Uniqueness

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Multivariate Lipschitz SDEs: Picard Existence, $L^2$ Convergence, and Wiener Specialization

Constructs the multivariate Picard iteration `ProbabilityTheory.sdePicardIter` and limit process
`ProbabilityTheory.sdePicardSol` for stochastic differential equations on `EuclideanSpace ℝ ι`
driven by a finite family of filtered independent pre-Brownian motions `(W k)_{k ∈ κ}` on a general
filtered probability space `(Ω, ℱ, P)`:
$$dX_t = b(t, X_t)\,dt + \sum_{k \in \kappa} \sigma_{\cdot, k}(t, X_t)\,dW^{(k)}_t,
  \qquad X_0 = x_0,$$
proves uniform compact-horizon $L^2$ convergence, sample-path continuity, and strong solution
verification (`ProbabilityTheory.isMultiSDESolution_sdePicardSol`), and specializes to the canonical
product Wiener space `MultiWienerSpace κ`.

## Main declarations

* `ProbabilityTheory.sdePicardStep`, `ProbabilityTheory.sdePicardStep_def`,
  `ProbabilityTheory.sdePicardStep_apply`, `ProbabilityTheory.sdePicardIter`,
  `ProbabilityTheory.sdePicardIter_zero`, `ProbabilityTheory.sdePicardIter_succ`,
  `ProbabilityTheory.sdePicardSol`, `ProbabilityTheory.sdePicardSol_def`,
  `ProbabilityTheory.sdePicardSol_apply`: multivariate Picard operator, iterates, and limit.
* `ProbabilityTheory.isStronglyPredictable_sdePicardSol`,
  `ProbabilityTheory.sdePicardIter_regularity`,
  `ProbabilityTheory.ae_tendsto_sdePicardIter`,
  `ProbabilityTheory.ae_continuous_sdePicardSol`,
  `ProbabilityTheory.sdePicardSol_L2_and_tendsto`,
  `ProbabilityTheory.isMultiSDESolution_sdePicardSol`: regularity, a.s. path continuity, uniform
  compact-horizon $L^2$ convergence, and `IsMultiSDESolution` verification.
* `ProbabilityTheory.sdePicardSolMultiWiener`, `ProbabilityTheory.sdePicardSolMultiWiener_def`,
  `ProbabilityTheory.sdePicardSolMultiWiener_apply`,
  `ProbabilityTheory.isMultiSDESolution_sdePicardSolMultiWiener`,
  `ProbabilityTheory.indist_sdePicardSolMultiWiener`: canonical `MultiWienerSpace κ`
  specializations.

## References

* Shingyu Leung, *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov
  Exponent Computation in Stochastic Flows*, arXiv:2606.19681 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Private Analytic Convergence Helpers -/

section PicardHelpers

private lemma eLpNorm_two_toReal_sq_general {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div, ← ENNReal.toReal_rpow,
    ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hlin : (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P) = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [show (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℕ) ∂P) = ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P from
      lintegral_congr fun ω ↦ (ENNReal.rpow_two _).symm,
    hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma eLpNorm_two_toReal_eq_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) : (eLpNorm f 2 P).toReal = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  have := eLpNorm_two_toReal_sq_general hf
  simp only [Real.norm_eq_abs, sq_abs] at this; rw [← this, Real.sqrt_sq ENNReal.toReal_nonneg]

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, Real.sqrt (x ^ n) = (Real.sqrt x) ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_eq hx n, pow_succ]

private lemma tendsto_finset_sum_zero_ennreal {α : Type*} {s : Finset α} {f : α → ℕ → ℝ≥0∞}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) : Tendsto (fun m ↦ ∑ a ∈ s, f a m) atTop (𝓝 0) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    simpa only [add_zero] using (hf a (Finset.mem_cons_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

end PicardHelpers

/-! ### 2. Picard Operator, Iterates, and Limit Definition -/

section PicardDefs

variable {ι κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : EuclideanSpace ℝ ι)
  (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ)

/-- One multivariate Picard operator step mapping a process `Z` to
$t \mapsto x_0 + \int_0^t b(s, Z_s)\,ds + \sum_k \int_0^t \sigma_{\cdot,k}(s, Z_s)\,dW^{(k)}_s$. -/
def sdePicardStep (Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i : ι ↦ x₀ i + (∫ s in Set.Ioc 0 t, b s (Z s ω) i ∂nnvolume) +
    ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
      (fun s ω' ↦ σ s (Z s ω') i k) t ω

/-- Definitional unfolding of `ProbabilityTheory.sdePicardStep`. -/
theorem sdePicardStep_def (Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι) :
    sdePicardStep hW x₀ b σ Z = fun t ω ↦ WithLp.toLp 2 fun i : ι ↦
      x₀ i + (∫ s in Set.Ioc 0 t, b s (Z s ω) i ∂nnvolume) +
        ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ σ s (Z s ω') i k) t ω := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.sdePicardStep`. -/
@[simp, grind =]
theorem sdePicardStep_apply (Z : ℝ≥0 → Ω → EuclideanSpace ℝ ι) (t : ℝ≥0) (ω : Ω) (i : ι) :
    sdePicardStep hW x₀ b σ Z t ω i = x₀ i + (∫ s in Set.Ioc 0 t, b s (Z s ω) i ∂nnvolume) +
      ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun s ω' ↦ σ s (Z s ω') i k) t ω := rfl

/-- $n$-th Picard iterate for the multivariate SDE
$dX_t = b(t, X_t)\,dt + \sum_k \sigma_{\cdot, k}(t, X_t)\,dW^{(k)}_t$, $X_0 = x_0$. -/
def sdePicardIter : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ ι
  | 0, _, _ => x₀
  | n + 1, t, ω => sdePicardStep hW x₀ b σ (sdePicardIter n) t ω

/-- Base iterate `sdePicardIter ... 0` equals the constant initial vector `x₀`. -/
@[simp, grind =]
theorem sdePicardIter_zero (t : ℝ≥0) (ω : Ω) : sdePicardIter hW x₀ b σ 0 t ω = x₀ := rfl

/-- Recursive step identity for `sdePicardIter ... (n + 1)`. -/
@[simp, grind =]
theorem sdePicardIter_succ (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    sdePicardIter hW x₀ b σ (n + 1) t ω =
      sdePicardStep hW x₀ b σ (sdePicardIter hW x₀ b σ n) t ω := rfl

/-- Canonical Picard limit process `WithLp.toLp 2 (fun i ↦ limUnder atTop fun m ↦ X_m t ω i)`
for the multivariate Lipschitz SDE. -/
def sdePicardSol (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i : ι ↦ limUnder atTop fun m ↦ sdePicardIter hW x₀ b σ m t ω i

/-- Definitional unfolding of `ProbabilityTheory.sdePicardSol`. -/
theorem sdePicardSol_def : sdePicardSol hW x₀ b σ = fun t ω ↦ WithLp.toLp 2 fun i : ι ↦
    limUnder atTop fun m ↦ sdePicardIter hW x₀ b σ m t ω i := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.sdePicardSol`. -/
@[simp, grind =]
theorem sdePicardSol_apply (t : ℝ≥0) (ω : Ω) (i : ι) : sdePicardSol hW x₀ b σ t ω i =
    limUnder atTop fun m ↦ sdePicardIter hW x₀ b σ m t ω i := rfl

end PicardDefs

/-! ### 3. Picard Convergence, Continuity, and SDE Solution Verification -/

section PicardTheorems

private lemma isStronglyPredictable_sdePicardIter
    {ι κ Ω : Type*} [Finite ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : EuclideanSpace ℝ ι)
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (hb_cont : Continuous (Function.uncurry b)) (n : ℕ) (i : ι) :
    IsStronglyPredictable ℱ (fun t ω ↦ sdePicardIter hW x₀ b σ n t ω i) := by
  induction n generalizing i with
  | zero => simp only [sdePicardIter_zero]; exact stronglyMeasurable_const
  | succ m ih =>
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hZ_m : Measurable (Function.uncurry (sdePicardIter hW x₀ b σ m)) :=
      (isStronglyPredictable_euclideanSpace_of_coord ih).measurable
    have hpair : Measurable (fun p : ℝ≥0 × Ω ↦ (p.1, sdePicardIter hW x₀ b σ m p.1 p.2)) :=
      ℱ.measurable_fst_predictable.prodMk hZ_m
    have hb_pred : IsStronglyPredictable ℱ (fun t ω ↦ b t (sdePicardIter hW x₀ b σ m t ω) i) :=
      (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hb_cont).measurable.comp
        hpair).stronglyMeasurable
    have hrew : Function.uncurry (fun t ω ↦ sdePicardIter hW x₀ b σ (m + 1) t ω i) = fun p ↦
        x₀ i + (∫ s in Set.Ioc 0 p.1, b s (sdePicardIter hW x₀ b σ m s p.2) i ∂nnvolume) +
          ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ σ s (sdePicardIter hW x₀ b σ m s ω') i k) p.1 p.2 := by
      ext ⟨t, ω⟩; simp
    change StronglyMeasurable[ℱ.predictable] _
    rw [hrew]
    refine (stronglyMeasurable_const.add (isStronglyPredictable_integral_Ioc hb_pred)).add ?_
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      isStronglyPredictable_itoIntegral_any (hW.coord_isFilteredPreBrownianReal k) _

/-- Every coordinate of `sdePicardSol hW x₀ b σ` is strongly predictable with respect to `ℱ`. -/
theorem isStronglyPredictable_sdePicardSol
    {ι κ Ω : Type*} [Finite ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (hb_cont : Continuous (Function.uncurry b)) (i : ι) :
    IsStronglyPredictable ℱ (fun t ω ↦ sdePicardSol hW x₀ b σ t ω i) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact StronglyMeasurable.limUnder fun m ↦ isStronglyPredictable_sdePicardIter hW x₀ σ hb_cont m i

/-- Regularity and `BrownianIntegrable` properties of every Picard iterate
`sdePicardIter hW x₀ b σ n` under continuity and local spatial Lipschitz bounds. -/
theorem sdePicardIter_regularity
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : EuclideanSpace ℝ ι)
    {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hb_cont : Continuous (Function.uncurry b))
    (hσ_cont : ∀ i k, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i k)
    (hLip : ∀ T : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ ^ 2 + ∑ i, ∑ k, (σ t x i k - σ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2)
    (n : ℕ) :
    (∀ i : ι, IsStronglyPredictable ℱ (fun t ω ↦ sdePicardIter hW x₀ b σ n t ω i)) ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ sdePicardIter hW x₀ b σ n t ω)) ∧
    (∀ T : ℝ≥0, ∃ C ≥ 0, ∀ t ≤ T,
      MemLp (sdePicardIter hW x₀ b σ n t) 2 P ∧
      ∫ ω, ‖sdePicardIter hW x₀ b σ n t ω‖ ^ 2 ∂P ≤ C) ∧
    (∀ i : ι, BrownianIntegrable ℱ P (fun t ω ↦ b t (sdePicardIter hW x₀ b σ n t ω) i)) ∧
    (∀ i : ι, ∀ k : κ,
      BrownianIntegrable ℱ P (fun t ω ↦ σ t (sdePicardIter hW x₀ b σ n t ω) i k)) := by
  have := hW.isProbabilityMeasure
  induction n with
  | zero =>
    have hpred : ∀ i : ι, IsStronglyPredictable ℱ (fun t ω ↦ sdePicardIter hW x₀ b σ 0 t ω i) :=
      fun _ ↦ by simp only [sdePicardIter_zero]; exact stronglyMeasurable_const
    have hL2 : ∀ T : ℝ≥0, ∃ C ≥ 0, ∀ t ≤ T, MemLp (sdePicardIter hW x₀ b σ 0 t) 2 P ∧
        ∫ ω, ‖sdePicardIter hW x₀ b σ 0 t ω‖ ^ 2 ∂P ≤ C := fun _ ↦
      ⟨‖x₀‖ ^ 2, sq_nonneg _, fun _ _ ↦ ⟨memLp_const _, by simp⟩⟩
    obtain ⟨hbi_b, hbi_σ⟩ :=
      brownianIntegrable_b_sigma_of_uniform_L2 x₀ hb_cont hσ_cont hLip hpred hL2
    exact ⟨hpred, .of_forall fun _ ↦ continuous_const, hL2, hbi_b, hbi_σ⟩
  | succ m ih =>
    obtain ⟨_, _, _, hbi_bm, hbi_σm⟩ := ih
    have hpred (i : ι) : IsStronglyPredictable ℱ
        (fun t ω ↦ sdePicardIter hW x₀ b σ (m + 1) t ω i) :=
      isStronglyPredictable_sdePicardIter hW x₀ σ hb_cont (m + 1) i
    have hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ sdePicardIter hW x₀ b σ (m + 1) t ω) := by
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_integrableOn_and_continuous_integral_Ioc_general
          (hbi_bm i), ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
          (hW.coord_isFilteredPreBrownianReal k).ae_continuous_itoIntegral (hW_cont k) (hbi_σm i k)]
        with ω hωa hωi
      exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦
        (continuous_const.add (hωa i).2).add (continuous_finsetSum Finset.univ fun k _ ↦ hωi i k))
    have hito_coord (i : ι) : IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
        (fun t ω ↦ sdePicardIter hW x₀ b σ (m + 1) t ω i) (fun _ ↦ x₀ i)
        (fun t ω ↦ b t (sdePicardIter hW x₀ b σ m t ω) i)
        (fun k t ω ↦ σ t (sdePicardIter hW x₀ b σ m t ω) i k) :=
      isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _, hpred i,
        hcont.mono fun _ hω ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hω,
        fun t ↦ ((memLp_const _).add (memLp_and_integral_sq_integral_Ioc_le_general
          (hbi_bm i) t).1).add (memLp_finsetSum Finset.univ fun k _ ↦
            (hW.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hW_cont k) (hbi_σm i k) t),
        hbi_bm i, hbi_σm i, fun t ↦ .of_forall fun _ ↦ rfl⟩
    have hL2 : ∀ T : ℝ≥0, ∃ C ≥ 0, ∀ t ≤ T, MemLp (sdePicardIter hW x₀ b σ (m + 1) t) 2 P ∧
        ∫ ω, ‖sdePicardIter hW x₀ b σ (m + 1) t ω‖ ^ 2 ∂P ≤ C := fun T ↦ by
      let B (i : ι) : ℝ := 3 * (∫ _ : Ω, (x₀ i) ^ 2 ∂P) + 3 * (T : ℝ) * (∫ p, (b p.1
        (sdePicardIter hW x₀ b σ m p.1 p.2) i) ^ 2 ∂((timeMeasure T).prod P)) +
        3 * (Fintype.card κ : ℝ) * ∑ k : κ, ∫ p, (σ p.1 (sdePicardIter hW x₀ b σ m p.1 p.2) i k)
          ^ 2 ∂((timeMeasure T).prod P)
      refine ⟨∑ i : ι, B i, Finset.sum_nonneg fun i _ ↦ by dsimp [B]; positivity, fun t ht ↦
        ⟨memLp_euclideanSpace_of_coord fun i ↦ (hito_coord i).memLp_X t, ?_⟩⟩
      simp_rw [EuclideanSpace.real_norm_sq_eq]
      rw [integral_finsetSum Finset.univ fun i _ ↦ ((hito_coord i).memLp_X t).integrable_sq]
      exact Finset.sum_le_sum fun i _ ↦ (hito_coord i).integral_sq_le_of_le hW_cont ht
    obtain ⟨hbi_b, hbi_σ⟩ :=
      brownianIntegrable_b_sigma_of_uniform_L2 x₀ hb_cont hσ_cont hLip hpred hL2
    exact ⟨hpred, hcont, hL2, hbi_b, hbi_σ⟩

section PicardWork

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : EuclideanSpace ℝ ι)
  {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
  (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
  (hb_cont : Continuous (Function.uncurry b))
  (hσ_cont : ∀ i k, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i k)
  (hLip : ∀ T : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T, ∀ x y,
    ‖b t x - b t y‖ ^ 2 + ∑ i, ∑ k, (σ t x i k - σ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2)

include hW_cont hb_cont hσ_cont hLip in
private lemma isMultiItoProcess_sdePicardIter_succ (n : ℕ) (i : ι) :
    IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun t ω ↦ sdePicardIter hW x₀ b σ (n + 1) t ω i) (fun _ ↦ x₀ i)
      (fun t ω ↦ b t (sdePicardIter hW x₀ b σ n t ω) i)
      (fun k t ω ↦ σ t (sdePicardIter hW x₀ b σ n t ω) i k) := by
  have := hW.isProbabilityMeasure
  have h1 := sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip (n + 1)
  have h0 := sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip n
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _, h1.1 i,
    h1.2.1.mono fun _ hω ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hω, fun t ↦ by
      obtain ⟨_, _, hC⟩ := h1.2.2.1 t
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).comp_memLp' (hC t le_rfl).1,
    h0.2.2.2.1 i, h0.2.2.2.2 i, fun _ ↦ .of_forall fun _ ↦ rfl⟩

include hW_cont hb_cont hσ_cont hLip in
private lemma isMultiItoProcess_sdePicardIter_sub_zero (i : ι) :
    IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun t ω ↦ sdePicardIter hW x₀ b σ 1 t ω i - sdePicardIter hW x₀ b σ 0 t ω i) (fun _ ↦ 0)
      (fun t _ ↦ b t x₀ i) (fun k t _ ↦ σ t x₀ i k) := by
  have := hW.isProbabilityMeasure
  have h0 := sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip 0
  have h1 := isMultiItoProcess_sdePicardIter_succ hW x₀ hW_cont hb_cont hσ_cont hLip 0 i
  refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const _,
    h1.isStronglyPredictable_X.sub
      (by simp only [sdePicardIter_zero]; exact stronglyMeasurable_const),
    h1.ae_continuous_X.mono fun _ hω ↦ hω.sub (by
      simp only [sdePicardIter_zero]; exact continuous_const),
    fun t ↦ (h1.memLp_X t).sub (by simp only [sdePicardIter_zero]; exact memLp_const _),
    h0.2.2.2.1 i, h0.2.2.2.2 i, fun t ↦ .of_forall fun ω ↦ by
      simp only [sdePicardIter_succ, sdePicardStep_apply, sdePicardIter_zero, zero_add]; ring⟩

include hW_cont hb_cont hσ_cont hLip in
private lemma isMultiItoProcess_sdePicardIter_sub_succ (m : ℕ) (i : ι) :
    IsMultiItoProcess ℱ W P hW.coord_isFilteredPreBrownianReal
      (fun t ω ↦ sdePicardIter hW x₀ b σ (m + 2) t ω i - sdePicardIter hW x₀ b σ (m + 1) t ω i)
      (fun _ ↦ 0) (fun t ω ↦ b t (sdePicardIter hW x₀ b σ (m + 1) t ω) i -
        b t (sdePicardIter hW x₀ b σ m t ω) i)
      (fun k t ω ↦ σ t (sdePicardIter hW x₀ b σ (m + 1) t ω) i k -
        σ t (sdePicardIter hW x₀ b σ m t ω) i k) := by
  simpa only [sub_self] using IsMultiItoProcess.sub_coord hW hW_cont i
    (isMultiItoProcess_sdePicardIter_succ hW x₀ hW_cont hb_cont hσ_cont hLip (m + 1) i)
    (isMultiItoProcess_sdePicardIter_succ hW x₀ hW_cont hb_cont hσ_cont hLip m i)

include hW_cont hb_cont hσ_cont hLip in
private lemma integral_timeMeasure_b_sigma_diff_le {m : ℕ} {t T : ℝ≥0} (ht : t ≤ T)
    {L M₀ K : ℝ} (hL_nn : 0 ≤ L) (hL : ∀ s ≤ T, ∀ x y,
      ‖b s x - b s y‖ ^ 2 + ∑ i, ∑ k, (σ s x i k - σ s y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2)
    (ihm : ∀ s ≤ T, ∫ ω, ‖sdePicardIter hW x₀ b σ (m + 1) s ω -
      sdePicardIter hW x₀ b σ m s ω‖ ^ 2 ∂P ≤ M₀ * (K * (s : ℝ)) ^ m / (m.factorial : ℝ)) :
    (∀ i : ι, ∫ s, ((∫ ω, (b s (sdePicardIter hW x₀ b σ (m + 1) s ω) i -
          b s (sdePicardIter hW x₀ b σ m s ω) i) ^ 2 ∂P) +
        ∑ k : κ, ∫ ω, (σ s (sdePicardIter hW x₀ b σ (m + 1) s ω) i k -
          σ s (sdePicardIter hW x₀ b σ m s ω) i k) ^ 2 ∂P) ∂(timeMeasure t) ≤
        L * M₀ * K ^ m * (t : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) ∧
    (∫ s, (∑ i : ι, ((∫ ω, (b s (sdePicardIter hW x₀ b σ (m + 1) s ω) i -
          b s (sdePicardIter hW x₀ b σ m s ω) i) ^ 2 ∂P) +
        ∑ k : κ, ∫ ω, (σ s (sdePicardIter hW x₀ b σ (m + 1) s ω) i k -
          σ s (sdePicardIter hW x₀ b σ m s ω) i k) ^ 2 ∂P)) ∂(timeMeasure t) ≤
        L * M₀ * K ^ m * (t : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
  have := hW.isProbabilityMeasure
  have hm1 := sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip (m + 1)
  have hm0 := sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip m
  have hΔ (i : ι) := isMultiItoProcess_sdePicardIter_sub_succ hW x₀ hW_cont hb_cont hσ_cont hLip m i
  have ha_int (i : ι) : Integrable (fun s ↦ ∫ ω, (b s (sdePicardIter hW x₀ b σ (m + 1) s ω) i -
      b s (sdePicardIter hW x₀ b σ m s ω) i) ^ 2 ∂P) (timeMeasure t) :=
    ((hΔ i).brownianIntegrable_drift.memLp_timeMeasure t).integrable_sq.integral_prod_left
  have hd_int (i : ι) (k : κ) : Integrable (fun s ↦ ∫ ω,
      (σ s (sdePicardIter hW x₀ b σ (m + 1) s ω) i k -
        σ s (sdePicardIter hW x₀ b σ m s ω) i k) ^ 2 ∂P) (timeMeasure t) :=
    (((hΔ i).brownianIntegrable_diff k).memLp_timeMeasure t).integrable_sq.integral_prod_left
  have hdom : Integrable (fun s : ℝ≥0 ↦
      L * (M₀ * (K * (s : ℝ)) ^ m / (m.factorial : ℝ))) (timeMeasure t) := by
    rw [timeMeasure_eq_nnvolume_restrict]
    exact (by fun_prop : Continuous fun s : ℝ≥0 ↦
      L * (M₀ * (K * (s : ℝ)) ^ m / (m.factorial : ℝ))).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hrhs : ∫ s, (L * (M₀ * (K * (s : ℝ)) ^ m / (m.factorial : ℝ))) ∂(timeMeasure t) =
      L * M₀ * K ^ m * (t : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    rw [timeMeasure_eq_nnvolume_restrict]
    have heq : (∫ s in Set.Ioc 0 t, L * (M₀ * (K * (s : ℝ)) ^ m / (m.factorial : ℝ)) ∂nnvolume) =
        L * M₀ * K ^ m / (m.factorial : ℝ) * ∫ s in Set.Ioc 0 t, (s : ℝ) ^ m ∂nnvolume := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [mul_pow]; ring
    rw [heq, setIntegral_Ioc_coe_pow_nnvolume t m, Nat.factorial_succ, Nat.cast_mul]
    have hm1' : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨_, _, hC1⟩ := hm1.2.2.1 T; obtain ⟨_, _, hC0⟩ := hm0.2.2.1 T
  have hbound (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 t) :=
    integral_sq_drift_diff_sub_le (hL s (hs.2.trans ht))
      (fun i ↦ (hΔ i).brownianIntegrable_drift.isStronglyPredictable.stronglyAdapted s)
      (fun i k ↦ ((hΔ i).brownianIntegrable_diff k).isStronglyPredictable.stronglyAdapted s)
      ((hC1 s (hs.2.trans ht)).1.sub (hC0 s (hs.2.trans ht)).1)
  refine ⟨fun i ↦ (integral_mono_ae ((ha_int i).add (integrable_finsetSum Finset.univ fun k _ ↦
      hd_int i k)) hdom ?_).trans_eq hrhs,
    (integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ (ha_int i).add
      (integrable_finsetSum Finset.univ fun k _ ↦ hd_int i k)) hdom ?_).trans_eq hrhs⟩ <;>
    · rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      first
      | exact ((hbound s hs).1 i).trans (mul_le_mul_of_nonneg_left (ihm s (hs.2.trans ht)) hL_nn)
      | exact (hbound s hs).2.trans (mul_le_mul_of_nonneg_left (ihm s (hs.2.trans ht)) hL_nn)

include hW_cont hb_cont hσ_cont hLip in
private lemma sdePicardIter_diff_L2_le (T : ℝ≥0) :
    ∃ M₀ K : ℝ, 0 ≤ M₀ ∧ 0 ≤ K ∧ ∀ n : ℕ, ∀ t ≤ T,
      ∫ ω, ‖sdePicardIter hW x₀ b σ (n + 1) t ω - sdePicardIter hW x₀ b σ n t ω‖ ^ 2 ∂P ≤
        M₀ * (K * (t : ℝ)) ^ n / (n.factorial : ℝ) := by
  have := hW.isProbabilityMeasure
  obtain ⟨L, B₀, hL_nn, hB₀_nn, hL, hB₀, _⟩ := exists_growth_bound_Icc x₀ hb_cont hσ_cont hLip T
  let M₀ : ℝ := 3 * ((T : ℝ) + (Fintype.card κ : ℝ)) * B₀ * (T : ℝ)
  let K : ℝ := 3 * ((T : ℝ) + (Fintype.card κ : ℝ)) * L
  refine ⟨M₀, K, by positivity, by positivity, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro t ht
    have h0 := sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip 0
    have hsum_step := IsMultiItoProcess.integral_sum_sq_zero_init_le hW_cont
      (Z := fun s ω ↦ sdePicardIter hW x₀ b σ 1 s ω - sdePicardIter hW x₀ b σ 0 s ω)
      (isMultiItoProcess_sdePicardIter_sub_zero hW x₀ hW_cont hb_cont hσ_cont hLip) ht
    have hint_b (i : ι) : Integrable (fun s ↦ ∫ _ : Ω, (b s x₀ i) ^ 2 ∂P) (timeMeasure t) :=
      ((h0.2.2.2.1 i).memLp_timeMeasure t).integrable_sq.integral_prod_left
    have hint_σ (i : ι) (k : κ) :
        Integrable (fun s ↦ ∫ _ : Ω, (σ s x₀ i k) ^ 2 ∂P) (timeMeasure t) :=
      ((h0.2.2.2.2 i k).memLp_timeMeasure t).integrable_sq.integral_prod_left
    have hle_B : ∫ s, (∑ i : ι, ((∫ _ : Ω, (b s x₀ i) ^ 2 ∂P) +
          ∑ k : κ, ∫ _ : Ω, (σ s x₀ i k) ^ 2 ∂P)) ∂(timeMeasure t) ≤ B₀ * (t : ℝ) := by
      refine (integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ (hint_b i).add
        (integrable_finsetSum Finset.univ fun k _ ↦ hint_σ i k)) (integrable_const B₀) ?_).trans_eq
        (by rw [integral_const, Measure.real_def, timeMeasure_univ, ENNReal.coe_toReal,
          smul_eq_mul, mul_comm])
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [integral_const, probReal_univ, one_smul, Pi.add_apply]
      rw [Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq (b s x₀)]
      exact hB₀ s (hs.2.trans ht)
    refine hsum_step.trans ((mul_le_mul_of_nonneg_left hle_B (by positivity)).trans ?_)
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, M₀]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (by positivity)
  | succ m ihm =>
    intro t ht
    have hsum_step := IsMultiItoProcess.integral_sum_sq_zero_init_le hW_cont
      (Z := fun s ω ↦ sdePicardIter hW x₀ b σ (m + 2) s ω - sdePicardIter hW x₀ b σ (m + 1) s ω)
      (isMultiItoProcess_sdePicardIter_sub_succ hW x₀ hW_cont hb_cont hσ_cont hLip m) ht
    have hint_le := (integral_timeMeasure_b_sigma_diff_le hW x₀ hW_cont hb_cont hσ_cont hLip
      ht hL_nn hL ihm).2
    refine hsum_step.trans ((mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_)
    rw [show (3 * ((T : ℝ) + (Fintype.card κ : ℝ))) *
          (L * M₀ * K ^ m * (t : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        M₀ * (K ^ m * (t : ℝ) ^ m * (K * (t : ℝ))) / ((m + 1).factorial : ℝ) by
      dsimp only [K]; rw [pow_succ]; ring, ← mul_pow, ← pow_succ]

include hW_cont hb_cont hσ_cont hLip in
private lemma ae_tendstoUniformlyOn_sdePicardIter (T : ℝ≥0) (i : ι) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun m t ↦ sdePicardIter hW x₀ b σ m t ω i)
      (fun t ↦ sdePicardSol hW x₀ b σ t ω i) atTop (Set.Icc 0 T) := by
  have := hW.isProbabilityMeasure
  obtain ⟨L, _, hL_nn, _, hL, _, _⟩ := exists_growth_bound_Icc x₀ hb_cont hσ_cont hLip T
  obtain ⟨M₀, K, hM₀_nn, hK_nn, hdiff_le⟩ :=
    sdePicardIter_diff_L2_le hW x₀ hW_cont hb_cont hσ_cont hLip T
  let S (n : ℕ) (ω : Ω) : ℝ := sSup ((fun t ↦ |sdePicardIter hW x₀ b σ (n + 1) t ω i -
    sdePicardIter hW x₀ b σ n t ω i|) '' Set.Icc 0 T)
  have hS_lp (n : ℕ) : MemLp (S n) 2 P := match n with
    | 0 => (isMultiItoProcess_sdePicardIter_sub_zero hW x₀ hW_cont hb_cont hσ_cont hLip
        i).memLp_sSup_abs_Icc hW_cont T
    | m + 1 => (isMultiItoProcess_sdePicardIter_sub_succ hW x₀ hW_cont hb_cont hσ_cont hLip
        m i).memLp_sSup_abs_Icc hW_cont T
  have hcont_sub (n : ℕ) : ∀ᵐ ω ∂P, Continuous (fun t ↦
      sdePicardIter hW x₀ b σ (n + 1) t ω i - sdePicardIter hW x₀ b σ n t ω i) := match n with
    | 0 => (isMultiItoProcess_sdePicardIter_sub_zero hW x₀ hW_cont hb_cont hσ_cont hLip
        i).ae_continuous_X
    | m + 1 => (isMultiItoProcess_sdePicardIter_sub_succ hW x₀ hW_cont hb_cont hσ_cont hLip
        m i).ae_continuous_X
  let Csup : ℝ := 3 * ((T : ℝ) + 4 * (Fintype.card κ : ℝ)) * L * M₀ * (T : ℝ)
  have hCsup_nn : 0 ≤ Csup := by positivity
  have hS_L2 (m : ℕ) :
      ∫ ω, (S (m + 1) ω) ^ 2 ∂P ≤ Csup * ((K * (T : ℝ)) ^ m / (m.factorial : ℝ)) := by
    have hmax := (isMultiItoProcess_sdePicardIter_sub_succ hW x₀ hW_cont hb_cont hσ_cont hLip
      m i).integral_sq_sSup_zero_init_le hW_cont T
    have hint_le := (integral_timeMeasure_b_sigma_diff_le hW x₀ hW_cont hb_cont hσ_cont hLip
      le_rfl hL_nn hL (hdiff_le m)).1 i
    have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hnum_nn : 0 ≤ Csup * (K * (T : ℝ)) ^ m := by positivity
    calc ∫ ω, (S (m + 1) ω) ^ 2 ∂P
        ≤ (Csup * (K * (T : ℝ)) ^ m) / ((m + 1).factorial : ℝ) :=
          (hmax.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))).trans_eq
            (by dsimp only [Csup]; rw [pow_succ]; ring)
      _ ≤ (Csup * (K * (T : ℝ)) ^ m) / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hfac_le
      _ = Csup * ((K * (T : ℝ)) ^ m / (m.factorial : ℝ)) := by ring
  have hS_nn (n : ℕ) (ω : Ω) : 0 ≤ S n ω :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hL1_le (m : ℕ) : ∫ ω, S (m + 1) ω ∂P ≤ Real.sqrt Csup *
      ((Real.sqrt (K * (T : ℝ))) ^ m / Real.sqrt (m.factorial : ℝ)) := by
    have hlp := hS_lp (m + 1)
    have hle12 := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two (μ := P)
      (f := S (m + 1))
    have h1 := ENNReal.toReal_mono hlp.eLpNorm_ne_top (by simpa using hle12)
    rw [eLpNorm_one_eq_lintegral_eNorm hlp.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hlp.aestronglyMeasurable,
      show ∫ ω, ‖S (m + 1) ω‖ ∂P = ∫ ω, S (m + 1) ω ∂P from
        integral_congr_ae (.of_forall fun ω ↦ by simp [abs_of_nonneg (hS_nn (m + 1) ω)]),
      eLpNorm_two_toReal_eq_sqrt_sq hlp] at h1
    refine h1.trans ((Real.sqrt_le_sqrt (hS_L2 m)).trans_eq ?_)
    rw [Real.sqrt_mul hCsup_nn, Real.sqrt_div (by positivity), sqrt_pow_eq (by positivity)]
  have hsum_int : Summable (fun n : ℕ ↦ ∫ ω, S n ω ∂P) :=
    (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun ω ↦
      hS_nn (m + 1) ω) hL1_le ((summable_pow_div_sqrt_factorial (Real.sqrt_nonneg _)).mul_left _))
  have hlt_top : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (S n ω) ∂P < ∞ := by
    rw [lintegral_tsum fun n ↦ (hS_lp n).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
      show (fun n ↦ ∫⁻ ω, ENNReal.ofReal (S n ω) ∂P) = fun n ↦ ENNReal.ofReal (∫ ω, S n ω ∂P)
        from funext fun n ↦ (ofReal_integral_eq_lintegral_ofReal ((hS_lp n).integrable
          one_le_two) (.of_forall fun ω ↦ hS_nn n ω)).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun ω ↦ hS_nn n ω) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hae_sum : ∀ᵐ ω ∂P, Summable (fun n : ℕ ↦ S n ω) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦
      (hS_lp n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) hlt_top.ne] with ω hω
    refine summable_of_sum_le (fun n ↦ hS_nn n ω)
      (c := (∑' n : ℕ, ENNReal.ofReal (S n ω)).toReal) fun s ↦ ?_
    rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ ↦ hS_nn n ω),
      ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hS_nn n ω]
    exact ENNReal.toReal_mono hω.ne (sum_le_tsum s)
  filter_upwards [ae_all_iff.mpr hcont_sub, hae_sum] with ω hcont hsum
  let u (n : ℕ) (t : ℝ≥0) : ℝ := if n = 0 then x₀ i else
    sdePicardIter hW x₀ b σ n t ω i - sdePicardIter hW x₀ b σ (n - 1) t ω i
  let B (n : ℕ) : ℝ := if n = 0 then |x₀ i| else S (n - 1) ω
  have hsum_B : Summable B := (summable_nat_add_iff 1).mp (by simpa [B] using hsum)
  have hpw_B : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ‖u n t‖ ≤ B n := fun n t ht ↦ match n with
    | 0 => by simp [u, B, Real.norm_eq_abs]
    | k + 1 => by
      simp only [u, B, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact le_csSup (isCompact_Icc.image (hcont k).abs).bddAbove ⟨t, ht, rfl⟩
  have htu : TendstoUniformlyOn (fun m t ↦ ∑ n ∈ Finset.range (m + 1), u n t)
      (fun t ↦ ∑' n : ℕ, u n t) atTop (Set.Icc 0 T) :=
    fun v hv ↦ (tendsto_add_atTop_nat 1).eventually (tendstoUniformlyOn_tsum_nat hsum_B hpw_B v hv)
  have hrew : (fun m t ↦ ∑ n ∈ Finset.range (m + 1), u n t) =
      fun m t ↦ sdePicardIter hW x₀ b σ m t ω i := by
    ext m t; induction m with | zero => simp [u] | succ k ihk =>
      rw [Finset.sum_range_succ, ihk]; simp [u]
  rw [hrew] at htu; exact htu.congr_right fun t ht ↦ (htu.tendsto_at ht).limUnder_eq.symm

end PicardWork

section PicardPublic

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  (hW : IsFilteredIndepPreBrownian ℱ W P) (x₀ : EuclideanSpace ℝ ι)
  (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ)
  (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
  (hb_cont : Continuous (Function.uncurry b))
  (hσ_cont : ∀ i k, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i k)
  (hLip : ∀ T : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T, ∀ x y,
    ‖b t x - b t y‖ ^ 2 + ∑ i, ∑ k, (σ t x i k - σ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2)

include hW_cont hb_cont hσ_cont hLip in
/-- Almost everywhere on `Ω`, the Picard iterates `sdePicardIter hW x₀ b σ m t ω` converge
to `sdePicardSol hW x₀ b σ t ω` at every time `t ≤ T`. -/
theorem ae_tendsto_sdePicardIter (T : ℝ≥0) {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ sdePicardIter hW x₀ b σ m t ω)
      atTop (𝓝 (sdePicardSol hW x₀ b σ t ω)) := by
  filter_upwards [ae_all_iff.mpr fun i : ι ↦
      ae_tendstoUniformlyOn_sdePicardIter hW x₀ hW_cont hb_cont hσ_cont hLip T i] with ω hω
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ (hω i).tendsto_at ⟨zero_le, ht⟩)

include hW_cont hb_cont hσ_cont hLip in
/-- Almost every sample path of `sdePicardSol hW x₀ b σ` is continuous on `ℝ≥0`. -/
theorem ae_continuous_sdePicardSol :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ sdePicardSol hW x₀ b σ t ω) := by
  have hcoord (i : ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦ sdePicardSol hW x₀ b σ t ω i) := by
    filter_upwards [ae_all_iff.mpr fun n : ℕ ↦
        (sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip n).2.1,
      ae_all_iff.mpr fun k : ℕ ↦
        ae_tendstoUniformlyOn_sdePicardIter hW x₀ hW_cont hb_cont hσ_cont hLip (k : ℝ≥0) i]
      with ω hcont hunif
    rw [continuous_iff_continuousAt]
    intro t₀; obtain ⟨k, hk⟩ := exists_nat_gt t₀
    have hcont_on :
        ContinuousOn (fun t ↦ sdePicardSol hW x₀ b σ t ω i) (Set.Icc 0 (k : ℝ≥0)) :=
      (hunif k).continuousOn (.of_forall fun m ↦
        ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp (hcont m)).continuousOn)
    have hIcc : Set.Icc (0 : ℝ≥0) (k : ℝ≥0) = Set.Iic (k : ℝ≥0) := by ext s; simp
    rw [hIcc] at hcont_on; exact hcont_on.continuousAt (Iic_mem_nhds hk)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (continuous_pi fun i ↦ hω i)

include hW_cont hb_cont hσ_cont hLip in
/-- Uniform $L^2$ convergence of `sdePicardIter hW x₀ b σ m` to `sdePicardSol hW x₀ b σ` and
uniform $L^2$ bound on every compact horizon `[0, T]`. -/
theorem sdePicardSol_L2_and_tendsto (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ≤ T, MemLp (sdePicardSol hW x₀ b σ t) 2 P ∧
        ∫ ω, ‖sdePicardSol hW x₀ b σ t ω‖ ^ 2 ∂P ≤ C) ∧
      (∀ t ≤ T, Tendsto (fun m ↦ eLpNorm
        (fun ω ↦ sdePicardIter hW x₀ b σ m t ω - sdePicardSol hW x₀ b σ t ω) 2 P)
        atTop (𝓝 0)) ∧
      (Tendsto (fun m ↦ eLpNorm
        (fun p : ℝ≥0 × Ω ↦ sdePicardIter hW x₀ b σ m p.1 p.2 - sdePicardSol hW x₀ b σ p.1 p.2)
          2 ((timeMeasure T).prod P)) atTop (𝓝 0)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨M₀, K, hM₀_nn, hK_nn, hdiff_le⟩ :=
    sdePicardIter_diff_L2_le hW x₀ hW_cont hb_cont hσ_cont hLip T
  let r : ℝ := Real.sqrt (K * (T : ℝ))
  let f : ℕ → ℝ := fun n ↦ Real.sqrt M₀ * (r ^ n / Real.sqrt (n.factorial : ℝ))
  have hsum_f : Summable f := (summable_pow_div_sqrt_factorial (Real.sqrt_nonneg _)).mul_left _
  let S_bnd : ℝ := ‖x₀‖ + ∑' n : ℕ, f n
  have hS_nn : 0 ≤ S_bnd := add_nonneg (norm_nonneg _) (tsum_nonneg fun n ↦ by positivity)
  have hmem_iter (m : ℕ) (t : ℝ≥0) (ht : t ≤ T) : MemLp (sdePicardIter hW x₀ b σ m t) 2 P := by
    obtain ⟨_, _, hC⟩ := (sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip m).2.2.1 T
    exact (hC t ht).1
  have hdiff_eLp (n : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      eLpNorm (fun ω ↦ sdePicardIter hW x₀ b σ (n + 1) t ω -
        sdePicardIter hW x₀ b σ n t ω) 2 P ≤ ENNReal.ofReal (f n) := by
    have hmem : MemLp (fun ω ↦ sdePicardIter hW x₀ b σ (n + 1) t ω -
        sdePicardIter hW x₀ b σ n t ω) 2 P := (hmem_iter (n + 1) t ht).sub (hmem_iter n t ht)
    have hsingle : ∫ ω, ‖sdePicardIter hW x₀ b σ (n + 1) t ω -
        sdePicardIter hW x₀ b σ n t ω‖ ^ 2 ∂P ≤ M₀ * (K * (T : ℝ)) ^ n / (n.factorial : ℝ) := by
      refine (hdiff_le n t ht).trans ?_
      have hmono : (K * (t : ℝ)) ^ n ≤ (K * (T : ℝ)) ^ n := pow_le_pow_left₀ (mul_nonneg hK_nn
        t.coe_nonneg) (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hK_nn) n
      gcongr
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, ← Real.sqrt_sq ENNReal.toReal_nonneg,
      eLpNorm_two_toReal_sq_general hmem]
    refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt hsingle).trans_eq ?_)
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hM₀_nn, sqrt_pow_eq (by positivity)]
    dsimp only [f, r]; ring
  have htail_eLp (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      eLpNorm (fun ω ↦ sdePicardIter hW x₀ b σ m t ω - sdePicardSol hW x₀ b σ t ω) 2 P ≤
        ENNReal.ofReal (∑' n : ℕ, f (n + m)) := by
    have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun M ↦
        sdePicardIter hW x₀ b σ m t ω - sdePicardIter hW x₀ b σ (m + M) t ω)
        atTop (𝓝 (sdePicardIter hW x₀ b σ m t ω - sdePicardSol hW x₀ b σ t ω)) :=
      (ae_tendsto_sdePicardIter hW x₀ b σ hW_cont hb_cont hσ_cont hLip T ht).mono fun _ hω ↦
        tendsto_const_nhds.sub (hω.comp (by simpa only [add_comm] using tendsto_add_atTop_nat m))
    have hdiff_M (M : ℕ) : eLpNorm (fun ω ↦ sdePicardIter hW x₀ b σ m t ω -
        sdePicardIter hW x₀ b σ (m + M) t ω) 2 P ≤ ENNReal.ofReal (∑' n : ℕ, f (n + m)) := by
      have hrew : (fun ω ↦ sdePicardIter hW x₀ b σ m t ω -
          sdePicardIter hW x₀ b σ (m + M) t ω) = -(∑ n ∈ Finset.range M, fun ω ↦
          sdePicardIter hW x₀ b σ (m + n + 1) t ω - sdePicardIter hW x₀ b σ (m + n) t ω) := by
        ext ω i; simp only [Pi.neg_apply, Finset.sum_apply, PiLp.neg_apply, PiLp.sub_apply]
        have hmap := map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i) (fun n ↦
          sdePicardIter hW x₀ b σ (m + n + 1) t ω - sdePicardIter hW x₀ b σ (m + n) t ω)
          (Finset.range M)
        simp only [PiLp.projₗ_apply, PiLp.sub_apply, add_assoc] at hmap ⊢
        rw [hmap, Finset.sum_range_sub (fun k ↦ sdePicardIter hW x₀ b σ (m + k) t ω i) M]
        simp only [add_zero]; ring
      rw [hrew, eLpNorm_neg]
      refine (eLpNorm_sum_le one_le_two).trans ((Finset.sum_le_sum fun n _ ↦
        hdiff_eLp (m + n) ht).trans ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
      refine ENNReal.ofReal_le_ofReal ?_; simp_rw [add_comm m]
      exact Summable.sum_le_tsum (Finset.range M) (fun n _ ↦ by positivity)
        ((summable_nat_add_iff m).mpr hsum_f)
    exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun M ↦ ((hmem_iter m t ht).sub
      (hmem_iter (m + M) t ht)).aestronglyMeasurable) _ ((hmem_iter m t ht).aestronglyMeasurable.sub
        (((isStronglyPredictable_euclideanSpace_of_coord
          (isStronglyPredictable_sdePicardSol hW x₀ b σ hb_cont)).stronglyAdapted t).mono
            (ℱ.le t)).aestronglyMeasurable) hae_lim).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (.of_forall hdiff_M)))
  have htail_zero : Tendsto (fun m ↦ ∑' n : ℕ, f (n + m)) atTop (𝓝 0) := by
    simp_rw [show ∀ m : ℕ, (∑' n : ℕ, f (n + m)) = (∑' n : ℕ, f n) - ∑ n ∈ Finset.range m, f n
      from fun m ↦ by linarith [Summable.sum_add_tsum_nat_add m hsum_f]]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' n : ℕ, f n)).sub hsum_f.hasSum.tendsto_sum_nat
  have htail_enn : Tendsto (fun m ↦ ENNReal.ofReal (∑' n : ℕ, f (n + m))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htail_zero
  have hmem_sde (t : ℝ≥0) (ht : t ≤ T) : MemLp (sdePicardSol hW x₀ b σ t) 2 P ∧
      ∫ ω, ‖sdePicardSol hW x₀ b σ t ω‖ ^ 2 ∂P ≤ S_bnd ^ 2 := by
    have h0 := htail_eLp 0 ht; simp only [add_zero] at h0
    have heLp_le : eLpNorm (sdePicardSol hW x₀ b σ t) 2 P ≤ ENNReal.ofReal S_bnd := by
      have htri : eLpNorm (sdePicardSol hW x₀ b σ t) 2 P ≤ eLpNorm (fun _ : Ω ↦ x₀) 2 P +
          eLpNorm (fun ω ↦ x₀ - sdePicardSol hW x₀ b σ t ω) 2 P :=
        (by congr 1; ext ω; simp : eLpNorm (sdePicardSol hW x₀ b σ t) 2 P =
          eLpNorm ((fun _ : Ω ↦ x₀) - fun ω ↦ x₀ - sdePicardSol hW x₀ b σ t ω) 2 P).trans_le
          (eLpNorm_sub_le one_le_two)
      have hx0_le : eLpNorm (fun _ : Ω ↦ x₀) 2 P ≤ ENNReal.ofReal ‖x₀‖ := by
        rw [eLpNorm_const x₀ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
          ENNReal.one_rpow, mul_one, ← ofReal_norm]
      exact htri.trans ((add_le_add hx0_le h0).trans_eq
        (ENNReal.ofReal_add (norm_nonneg _) (tsum_nonneg fun _ ↦ by positivity)).symm)
    have hmem : MemLp (sdePicardSol hW x₀ b σ t) 2 P :=
      (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (heLp_le.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨hmem, ?_⟩
    have hsqrt_le : Real.sqrt (∫ ω, ‖sdePicardSol hW x₀ b σ t ω‖ ^ 2 ∂P) ≤ S_bnd := by
      rw [← eLpNorm_two_toReal_sq_general hmem, Real.sqrt_sq ENNReal.toReal_nonneg,
        ← ENNReal.toReal_ofReal hS_nn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
    rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  refine ⟨S_bnd ^ 2, sq_nonneg _, hmem_sde,
    fun t ht ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_enn
      (fun _ ↦ zero_le) fun m ↦ htail_eLp m ht, ?_⟩
  have hprod_le (m : ℕ) : eLpNorm (fun p : ℝ≥0 × Ω ↦ sdePicardIter hW x₀ b σ m p.1 p.2 -
      sdePicardSol hW x₀ b σ p.1 p.2) 2 ((timeMeasure T).prod P) ≤
      ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m)) := by
    have hsm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ sdePicardIter hW x₀ b σ m p.1 p.2 -
        sdePicardSol hW x₀ b σ p.1 p.2) ((timeMeasure T).prod P) := ((StronglyMeasurable.sub
      (isStronglyPredictable_euclideanSpace_of_coord fun i ↦
        isStronglyPredictable_sdePicardIter hW x₀ σ hb_cont m i)
      (isStronglyPredictable_euclideanSpace_of_coord
        (isStronglyPredictable_sdePicardSol hW x₀ b σ hb_cont))).mono
      ℱ.predictable_le_prod).aestronglyMeasurable
    have hpow2 : (eLpNorm (fun p : ℝ≥0 × Ω ↦ sdePicardIter hW x₀ b σ m p.1 p.2 -
        sdePicardSol hW x₀ b σ p.1 p.2) 2 ((timeMeasure T).prod P)) ^ (2 : ℝ) ≤
        (ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m))) ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top hsm,
        ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
        ENNReal.rpow_one, lintegral_prod _ (hsm.eNorm.pow_const (2 : ℝ))]
      refine (lintegral_mono_ae (g := fun _ ↦ (ENNReal.ofReal (∑' n : ℕ, f (n + m))) ^ (2 : ℝ))
        (by rw [timeMeasure_eq_nnvolume_restrict]; filter_upwards
          [ae_restrict_mem measurableSet_Ioc] with t ht
            have hsm_t : AEStronglyMeasurable (fun ω ↦
                sdePicardIter hW x₀ b σ m t ω - sdePicardSol hW x₀ b σ t ω) P :=
              ((hmem_iter m t ht.2).sub (hmem_sde t ht.2).1).aestronglyMeasurable
            have hle2 := ENNReal.rpow_le_rpow (htail_eLp m ht.2) (by norm_num : (0 : ℝ) ≤ 2)
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top
              hsm_t, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
              ENNReal.rpow_one] at hle2; exact hle2)).trans_eq ?_
      have ht_nn : 0 ≤ ∑' n : ℕ, f (n + m) := tsum_nonneg fun n ↦ by positivity
      rw [lintegral_const, timeMeasure_univ, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow ht_nn,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _),
        mul_pow, Real.sq_sqrt T.coe_nonneg, mul_comm (T : ℝ)]
    simpa only [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] using ENNReal.rpow_le_rpow hpow2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hprod_tendsto : Tendsto
      (fun m ↦ ENNReal.ofReal (Real.sqrt (T : ℝ) * ∑' n : ℕ, f (n + m))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa only [mul_zero] using htail_zero.const_mul (Real.sqrt (T : ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod_tendsto
    (fun _ ↦ zero_le) hprod_le

include hW_cont hb_cont hσ_cont hLip in
/-- `sdePicardSol hW x₀ b σ` satisfies `IsMultiSDESolution ℱ W P hW x₀ b σ`. -/
theorem isMultiSDESolution_sdePicardSol :
    IsMultiSDESolution ℱ W P hW x₀ b σ (sdePicardSol hW x₀ b σ) := by
  have := hW.isProbabilityMeasure
  have hpred := isStronglyPredictable_sdePicardSol hW x₀ b σ hb_cont
  have hcont := ae_continuous_sdePicardSol hW x₀ b σ hW_cont hb_cont hσ_cont hLip
  have hmem (t : ℝ≥0) : MemLp (sdePicardSol hW x₀ b σ t) 2 P := by
    obtain ⟨_, _, hC, _, _⟩ := sdePicardSol_L2_and_tendsto hW x₀ b σ hW_cont hb_cont hσ_cont hLip t
    exact (hC t le_rfl).1
  obtain ⟨hbi_b, hbi_σ⟩ := brownianIntegrable_b_sigma_of_uniform_L2 x₀ hb_cont hσ_cont hLip hpred
    fun T ↦ by
      obtain ⟨C, hC_nn, hC, _, _⟩ :=
        sdePicardSol_L2_and_tendsto hW x₀ b σ hW_cont hb_cont hσ_cont hLip T
      exact ⟨C, hC_nn, hC⟩
  refine isMultiSDESolution_iff.mpr ⟨hpred, hcont, hmem, hbi_b, hbi_σ, fun t i ↦ ?_⟩
  obtain ⟨_, _, _, htend_pt, htend_prod⟩ :=
    sdePicardSol_L2_and_tendsto hW x₀ b σ hW_cont hb_cont hσ_cont hLip t
  obtain ⟨L, hL_nn, hL⟩ := hLip t
  have hsc : Tendsto (fun m ↦ ENNReal.ofReal (Real.sqrt L) * eLpNorm
      (fun p : ℝ≥0 × Ω ↦ sdePicardIter hW x₀ b σ m p.1 p.2 - sdePicardSol hW x₀ b σ p.1 p.2) 2
      ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul htend_prod (Or.inr ENNReal.ofReal_ne_top)
  have hb_prod_tendsto : Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ b p.1 (sdePicardIter hW x₀ b σ m p.1 p.2) i -
        b p.1 (sdePicardSol hW x₀ b σ p.1 p.2) i) 2 ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsc (fun _ ↦ zero_le)
      fun m ↦ eLpNorm_timeMeasure_le_of_sq_le hL_nn ((((sdePicardIter_regularity hW x₀ hW_cont
        hb_cont hσ_cont hLip m).2.2.2.1 i).isStronglyPredictable.sub
        (hbi_b i).isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
        fun s hs ω ↦ ?_
    have h1 : (b s (sdePicardIter hW x₀ b σ m s ω) i - b s (sdePicardSol hW x₀ b σ s ω) i) ^ 2 ≤
        ‖b s (sdePicardIter hW x₀ b σ m s ω) - b s (sdePicardSol hW x₀ b σ s ω)‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using sq_le_sq.mpr ((PiLp.norm_apply_le (b s
        (sdePicardIter hW x₀ b σ m s ω) - b s (sdePicardSol hW x₀ b σ s ω)) i).trans
        (le_abs_self _))
    exact h1.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hL s hs.2 _ _))
  have hσ_prod_tendsto (k : κ) : Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ σ p.1 (sdePicardIter hW x₀ b σ m p.1 p.2) i k -
        σ p.1 (sdePicardSol hW x₀ b σ p.1 p.2) i k) 2 ((timeMeasure t).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsc (fun _ ↦ zero_le) fun m ↦
      eLpNorm_timeMeasure_le_of_sq_le hL_nn ((((sdePicardIter_regularity hW x₀ hW_cont hb_cont
        hσ_cont hLip m).2.2.2.2 i k).isStronglyPredictable.sub
        (hbi_σ i k).isStronglyPredictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
        fun s hs ω ↦ ((Finset.single_le_sum (f := fun k' ↦ (σ s (sdePicardIter hW x₀ b σ m s ω) i
          k' - σ s (sdePicardSol hW x₀ b σ s ω) i k') ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun i' ↦ ∑ k' : κ, (σ s
            (sdePicardIter hW x₀ b σ m s ω) i' k' - σ s (sdePicardSol hW x₀ b σ s ω) i' k') ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))).trans
          ((le_add_of_nonneg_left (sq_nonneg _)).trans (hL s hs.2 _ _))
  have hlim1 : Tendsto (fun m ↦ eLpNorm (fun ω ↦
      sdePicardIter hW x₀ b σ (m + 1) t ω i - sdePicardSol hW x₀ b σ t ω i) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((htend_pt t le_rfl).comp (tendsto_add_atTop_nat 1)) (fun _ ↦ zero_le) fun m ↦ ?_
    obtain ⟨_, _, hC⟩ :=
      (sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip (m + 1)).2.2.1 t
    refine eLpNorm_mono_ae ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).comp_memLp'
      ((hC t le_rfl).1.sub (hmem t)) |>.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
      (sdePicardIter hW x₀ b σ (m + 1) t ω - sdePicardSol hW x₀ b σ t ω) i
  have hlim2 : Tendsto (fun m ↦ eLpNorm (fun ω ↦
      sdePicardIter hW x₀ b σ (m + 1) t ω i -
        (x₀ i + (∫ s in Set.Ioc 0 t, b s (sdePicardSol hW x₀ b σ s ω) i ∂nnvolume) +
          ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ σ s (sdePicardSol hW x₀ b σ s ω') i k) t ω)) 2 P) atTop (𝓝 0) := by
    have hdrift_lim : Tendsto (fun m ↦ eLpNorm (fun ω ↦
        (∫ s in Set.Ioc 0 t, b s (sdePicardIter hW x₀ b σ m s ω) i ∂nnvolume) -
        (∫ s in Set.Ioc 0 t, b s (sdePicardSol hW x₀ b σ s ω) i ∂nnvolume)) 2 P) atTop (𝓝 0) := by
      have hsc_t : Tendsto (fun m ↦ ENNReal.ofReal (Real.sqrt (t : ℝ)) * eLpNorm
          (fun p : ℝ≥0 × Ω ↦ b p.1 (sdePicardIter hW x₀ b σ m p.1 p.2) i -
            b p.1 (sdePicardSol hW x₀ b σ p.1 p.2) i) 2 ((timeMeasure t).prod P)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hb_prod_tendsto
          (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsc_t
        (fun _ ↦ zero_le) fun m ↦ ?_
      have hm_b := (sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip m).2.2.2.1 i
      have hdiff_bi : BrownianIntegrable ℱ P (fun s ω ↦
          b s (sdePicardIter hW x₀ b σ m s ω) i - b s (sdePicardSol hW x₀ b σ s ω) i) :=
        hm_b.sub (hbi_b i)
      obtain ⟨hdiff_lp, hdiff_le⟩ := memLp_and_integral_sq_integral_Ioc_le_general hdiff_bi t
      have hae : (fun ω ↦ (∫ s in Set.Ioc 0 t, b s (sdePicardIter hW x₀ b σ m s ω) i ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, b s (sdePicardSol hW x₀ b σ s ω) i ∂nnvolume)) =ᵐ[P] fun ω ↦
          ∫ s in Set.Ioc 0 t, (b s (sdePicardIter hW x₀ b σ m s ω) i -
            b s (sdePicardSol hW x₀ b σ s ω) i) ∂nnvolume := by
        filter_upwards [ae_integrableOn_and_continuous_integral_Ioc_general hm_b,
          ae_integrableOn_and_continuous_integral_Ioc_general (hbi_b i)] with ω h1 h2
        rw [← integral_sub (h1.1 t) (h2.1 t)]
      have htm : MemLp (fun p : ℝ≥0 × Ω ↦ b p.1 (sdePicardIter hW x₀ b σ m p.1 p.2) i -
          b p.1 (sdePicardSol hW x₀ b σ p.1 p.2) i) 2 ((timeMeasure t).prod P) :=
        hdiff_bi.memLp_timeMeasure t
      rw [eLpNorm_congr_ae hae, ← ENNReal.ofReal_toReal hdiff_lp.eLpNorm_ne_top,
        eLpNorm_two_toReal_eq_sqrt_sq hdiff_lp, ← ENNReal.ofReal_toReal htm.eLpNorm_ne_top,
        eLpNorm_two_toReal_eq_sqrt_sq htm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← Real.sqrt_mul t.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hdiff_le)
    have hito_lim (k : κ) : Tendsto (fun m ↦ eLpNorm (fun ω ↦
        (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ σ s (sdePicardIter hW x₀ b σ m s ω') i k) t ω -
        (hW.coord_isFilteredPreBrownianReal k).itoIntegral
          (fun s ω' ↦ σ s (sdePicardSol hW x₀ b σ s ω') i k) t ω) 2 P) atTop (𝓝 0) := by
      refine (hσ_prod_tendsto k).congr fun m ↦ ?_
      have hm_σ := (sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip m).2.2.2.2 i k
      exact ((hW.coord_isFilteredPreBrownianReal k).eLpNorm_itoIntegral_eq (hW_cont k)
        (hm_σ.sub (hbi_σ i k)) t).symm.trans (eLpNorm_congr_ae (((hW.coord_isFilteredPreBrownianReal
        k).itoIntegral_sub_indist (hW_cont k) hm_σ (hbi_σ i k)).ae_eq_eval t))
    have hsum_lim : Tendsto (fun m ↦ eLpNorm (fun ω ↦
          (∫ s in Set.Ioc 0 t, b s (sdePicardIter hW x₀ b σ m s ω) i ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, b s (sdePicardSol hW x₀ b σ s ω) i ∂nnvolume)) 2 P +
        ∑ k : κ, eLpNorm (fun ω ↦
          (hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ σ s (sdePicardIter hW x₀ b σ m s ω') i k) t ω -
          (hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ σ s (sdePicardSol hW x₀ b σ s ω') i k) t ω) 2 P) atTop (𝓝 0) := by
      simpa only [add_zero] using
        hdrift_lim.add (tendsto_finset_sum_zero_ennreal fun k _ ↦ hito_lim k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hrew : (fun ω ↦ sdePicardIter hW x₀ b σ (m + 1) t ω i -
        (x₀ i + (∫ s in Set.Ioc 0 t, b s (sdePicardSol hW x₀ b σ s ω) i ∂nnvolume) +
          ∑ k : κ, (hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ σ s (sdePicardSol hW x₀ b σ s ω') i k) t ω)) =
        (fun ω ↦ (∫ s in Set.Ioc 0 t, b s (sdePicardIter hW x₀ b σ m s ω) i ∂nnvolume) -
          (∫ s in Set.Ioc 0 t, b s (sdePicardSol hW x₀ b σ s ω) i ∂nnvolume)) +
        ∑ k : κ, fun ω ↦ (hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ σ s (sdePicardIter hW x₀ b σ m s ω') i k) t ω -
          (hW.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ σ s (sdePicardSol hW x₀ b σ s ω') i k) t ω := by
      ext ω; simp only [sdePicardIter_succ, sdePicardStep_apply, Pi.add_apply,
        Finset.sum_apply, Finset.sum_sub_distrib]; ring
    rw [hrew]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add_right (eLpNorm_sum_le one_le_two) _)
  exact ae_eq_of_tendsto_eLpNorm_two (fun m ↦ by
      obtain ⟨_, _, hC⟩ := (sdePicardIter_regularity hW x₀ hW_cont hb_cont hσ_cont hLip
        (m + 1)).2.2.1 t
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).comp_memLp' (hC t le_rfl).1)
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) i).comp_memLp' (hmem t))
    (((memLp_const _).add (memLp_and_integral_sq_integral_Ioc_le_general (hbi_b i) t).1).add
      (memLp_finsetSum Finset.univ fun k _ ↦
        (hW.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hW_cont k) (hbi_σ i k) t))
    hlim1 hlim2

end PicardPublic

end PicardTheorems

/-! ### 4. Specialization to Canonical Product Wiener Space `MultiWienerSpace κ` -/

section MultiWienerSDE

/-- Canonical Picard solution `sdePicardSol` specialized to `MultiWienerSpace κ`. -/
def sdePicardSolMultiWiener {ι κ : Type*} [Fintype κ] (x₀ : EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : EuclideanSpace ℝ ι :=
  sdePicardSol isFilteredIndepPreBrownian_multiWienerCoord x₀ b σ t ω

/-- Definitional unfolding of `ProbabilityTheory.sdePicardSolMultiWiener`. -/
theorem sdePicardSolMultiWiener_def {ι κ : Type*} [Fintype κ] (x₀ : EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ) :
    sdePicardSolMultiWiener x₀ b σ =
      sdePicardSol isFilteredIndepPreBrownian_multiWienerCoord x₀ b σ := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.sdePicardSolMultiWiener`. -/
@[simp, grind =]
theorem sdePicardSolMultiWiener_apply {ι κ : Type*} [Fintype κ] (x₀ : EuclideanSpace ℝ ι)
    (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) (i : ι) :
    sdePicardSolMultiWiener x₀ b σ t ω i =
      sdePicardSol isFilteredIndepPreBrownian_multiWienerCoord x₀ b σ t ω i := rfl

/-- `sdePicardSolMultiWiener x₀ b σ` solves the multivariate Lipschitz SDE on
`MultiWienerSpace κ`. -/
theorem isMultiSDESolution_sdePicardSolMultiWiener {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x₀ : EuclideanSpace ℝ ι) (b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (hb_cont : Continuous (Function.uncurry b))
    (hσ_cont : ∀ i k, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i k)
    (hLip : ∀ T : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ ^ 2 + ∑ i, ∑ k, (σ t x i k - σ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2) :
    IsMultiSDESolution (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) isFilteredIndepPreBrownian_multiWienerCoord x₀ b σ
      (sdePicardSolMultiWiener x₀ b σ) :=
  isMultiSDESolution_sdePicardSol isFilteredIndepPreBrownian_multiWienerCoord x₀ b σ
    (fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω) hb_cont hσ_cont hLip

/-- Any `IsMultiSDESolution` on `MultiWienerSpace κ` is indistinguishable from
`sdePicardSolMultiWiener x₀ b σ`. -/
theorem indist_sdePicardSolMultiWiener {ι κ : Type*} [Fintype ι] [Fintype κ]
    {x₀ : EuclideanSpace ℝ ι} {b : ℝ≥0 → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {σ : ℝ≥0 → EuclideanSpace ℝ ι → Matrix ι κ ℝ}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ ι}
    (hb_cont : Continuous (Function.uncurry b))
    (hσ_cont : ∀ i k, Continuous fun p : ℝ≥0 × EuclideanSpace ℝ ι ↦ σ p.1 p.2 i k)
    (hLip : ∀ T : ℝ≥0, ∃ L ≥ 0, ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ ^ 2 + ∑ i, ∑ k, (σ t x i k - σ t y i k) ^ 2 ≤ L * ‖x - y‖ ^ 2)
    (hX : IsMultiSDESolution (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) isFilteredIndepPreBrownian_multiWienerCoord x₀ b σ X) :
    X ≡ᵐ[multiWienerMeasure κ] sdePicardSolMultiWiener x₀ b σ :=
  hX.indist (hW := isFilteredIndepPreBrownian_multiWienerCoord)
    (fun k ↦ .of_forall fun ω ↦ continuous_multiWienerCoord k ω) hLip
    (isMultiSDESolution_sdePicardSolMultiWiener x₀ b σ hb_cont hσ_cont hLip)

end MultiWienerSDE

end ProbabilityTheory
