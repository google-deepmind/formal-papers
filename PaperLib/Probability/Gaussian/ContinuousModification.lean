module

public import PaperLib.Probability.StochasticProcess.Modification
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Euclidean
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Continuous Modifications and Path-Space Laws for Gaussian Processes

This module establishes the Kolmogorov–Chentsov continuous-modification theorem for Gaussian
processes on $\mathbb{R}^d$, constructs Borel probability laws on $C(\mathbb{R}^d, \mathbb{R})$
from locally Hölder-increment covariance kernels, proves finite-dimensional uniqueness of Gaussian
path-space measures on $C(T, \mathbb{R})$ for locally compact second-countable spaces $T$, and
characterizes pushforwards under scaled continuous pullbacks:

1. **Gaussian increment laws and higher even moments**: for any mean-covariance Gaussian process
   `X` (`ProbabilityTheory.IsMeanCovGaussianProcess`), each increment `X s - X t` has real
   Gaussian law `gaussianReal (m s - m t) (K s s + K t t - 2 * K s t).toNNReal`
   (`ProbabilityTheory.IsMeanCovGaussianProcess.hasLaw_sub`), all polynomial powers `|X s - X t|^n`
   are Bochner integrable (`ProbabilityTheory.IsMeanCovGaussianProcess.integrable_abs_sub_pow`),
   and when `m s = m t` the `2n`-th absolute moment equals
   `((K s s + K t t - 2 * K s t).toNNReal : ℝ)^n * (2n - 1)‼`
   (`ProbabilityTheory.IsMeanCovGaussianProcess.integral_abs_sub_pow_two_mul`).
2. **Continuous modifications and Borel path laws on `Fin d → ℝ`**: whenever a covariance kernel
   `K` satisfies a local increment bound `K u u + K v v - 2 * K u v ≤ C * dist u v ^ α` (`α > 0`,
   and in particular `α = 1`) on every compact cube `[-R, R]^d`, any centered Gaussian process with
   covariance `K` admits a measurable, everywhere continuous modification unique up to
   indistinguishability
   (`ProbabilityTheory.exists_continuous_modification_pi_real_of_cov_increment`), and `K` is
   realized as the covariance of a centered Gaussian Borel probability measure on
   `C(Fin d → ℝ, ℝ)` (`ProbabilityTheory.exists_continuousMap_law_of_isCovarianceKernel`).
3. **Uniqueness and scaled pullback invariance on `C(T, ℝ)`**: on any locally compact
   second-countable space `T`, the Borel probability law on `C(T, ℝ)` of a Gaussian process is
   uniquely determined by its mean and covariance
   (`ProbabilityTheory.eq_of_isMeanCovGaussianProcess_continuousMap`), and pushing forward along
   `ProbabilityTheory.continuousPullbackMap c f` (`γ ↦ c • (γ ∘ f)`) transforms `(m, K)` into
   `(s ↦ c * m (f s), (s₁, s₂) ↦ c ^ 2 * K (f s₁) (f s₂))`
   (`ProbabilityTheory.map_comp_continuousMap_of_isMeanCovGaussianProcess`).
4. **Concrete non-vacuity and boundary witnesses**: one-dimensional Brownian-type kernel
   `min (max (u 0) 0) (max (v 0) 0)` on `C(Fin 1 → ℝ, ℝ)` (with a.s. vanishing at `0` and
   Brownian scaling invariance), two-dimensional additive kernel on `C(Fin 2 → ℝ, ℝ)`, and the
   zero-dimensional boundary case on `C(Fin 0 → ℝ, ℝ)`.

## Main declarations

* `ProbabilityTheory.IsCovarianceKernel.increment_nonneg`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.hasLaw_sub`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.integrable_abs_sub_pow`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.integral_abs_sub_pow_two_mul_eq`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.integral_abs_sub_pow_two_mul`.
* `ProbabilityTheory.exists_continuous_modification_pi_real_of_cov_rpow_increment`,
  `ProbabilityTheory.exists_continuous_modification_pi_real_of_cov_increment`,
  `ProbabilityTheory.exists_continuousMap_law_of_isCovarianceKernel_rpow`,
  `ProbabilityTheory.exists_continuousMap_law_of_isCovarianceKernel`.
* `ProbabilityTheory.eq_of_isMeanCovGaussianProcess_continuousMap`,
  `ProbabilityTheory.continuousPullbackMap`, `ProbabilityTheory.continuousPullbackMap_def`,
  `ProbabilityTheory.continuousPullbackMap_apply`,
  `ProbabilityTheory.continuous_continuousPullbackMap`,
  `ProbabilityTheory.measurable_continuousPullbackMap`,
  `ProbabilityTheory.map_comp_continuousMap_of_isMeanCovGaussianProcess_of_mean`,
  `ProbabilityTheory.map_comp_continuousMap_of_isMeanCovGaussianProcess`.
* `ProbabilityTheory.exists_continuousMap_law_brownianPi_fin1`,
  `ProbabilityTheory.exists_continuousMap_law_additive_fin2`,
  `ProbabilityTheory.exists_continuousMap_law_const_fin0`,
  `ProbabilityTheory.map_scaling_brownianPi_fin1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Gaussian increment laws and higher even moments -/

section GaussianIncrementMoments

variable {T Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma covariance_congr_ae {μ : Measure Ω} {X X' Y Y' : Ω → ℝ}
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  simp only [covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h₁ h₂
  rw [h₁, h₂]

/-- Every covariance kernel satisfies the increment variance nonnegativity inequality
`0 ≤ K s s + K t t - 2 * K s t`. -/
theorem IsCovarianceKernel.increment_nonneg {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (s t : T) :
    0 ≤ K s s + K t t - 2 * K s t := by
  let P := gaussianProcessLaw (fun _ : T ↦ (0 : ℝ)) K hK
  have hX := isMeanCovGaussianProcess_gaussianProcessLaw (fun _ : T ↦ (0 : ℝ)) hK
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hs : MemLp (fun ω : T → ℝ ↦ ω s) 2 P :=
    (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht : MemLp (fun ω : T → ℝ ↦ ω t) 2 P :=
    (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hvar : Var[fun ω : T → ℝ ↦ ω s - ω t; P] = K s s + K t t - 2 * K s t := by
    rw [variance_fun_sub hs ht, hX.variance_eq s, hX.variance_eq t, hX.covariance_eq s t]
    ring
  exact hvar ▸ variance_nonneg _ P

/-- Every two-point increment `X s - X t` of a mean-covariance Gaussian process has real Gaussian
law `gaussianReal (m s - m t) (K s s + K t t - 2 * K s t).toNNReal`. -/
theorem IsMeanCovGaussianProcess.hasLaw_sub {X : T → Ω → ℝ} {m : T → ℝ} {K : T → T → ℝ}
    {P : Measure Ω} (hX : IsMeanCovGaussianProcess X m K P) (s t : T) :
    HasLaw (fun ω ↦ X s ω - X t ω)
      (gaussianReal (m s - m t) (K s s + K t t - 2 * K s t).toNNReal) P := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hsub : HasGaussianLaw (fun ω ↦ X s ω - X t ω) P :=
    hX.isGaussianProcess.hasGaussianLaw_fun_sub
  have hs : MemLp (X s) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht : MemLp (X t) 2 P := (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hmean : ∫ ω, (X s ω - X t ω) ∂P = m s - m t := by
    rw [integral_sub (hs.integrable one_le_two) (ht.integrable one_le_two),
      hX.integral_eq s, hX.integral_eq t]
  have hvar : Var[fun ω ↦ X s ω - X t ω; P] = K s s + K t t - 2 * K s t := by
    rw [variance_fun_sub hs ht, hX.variance_eq s, hX.variance_eq t, hX.covariance_eq s t]
    ring
  refine ⟨hsub.aemeasurable, ?_⟩
  rw [hsub.map_eq_gaussianReal, hmean, hvar]

/-- Every natural power `|X s - X t| ^ n` of an increment of a mean-covariance Gaussian process is
Bochner integrable. -/
theorem IsMeanCovGaussianProcess.integrable_abs_sub_pow {X : T → Ω → ℝ} {m : T → ℝ}
    {K : T → T → ℝ} {P : Measure Ω} (hX : IsMeanCovGaussianProcess X m K P) (s t : T) (n : ℕ) :
    Integrable (fun ω ↦ |X s ω - X t ω| ^ n) P := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hsub : HasGaussianLaw (fun ω ↦ X s ω - X t ω) P :=
    hX.isGaussianProcess.hasGaussianLaw_fun_sub
  simpa [Real.norm_eq_abs] using
    (hsub.memLp (ENNReal.natCast_ne_top n)).integrable_norm_pow'

/-- Whenever `m s = m t`, the `2 * n`-th absolute increment moment of a mean-covariance Gaussian
process equals `((K s s + K t t - 2 * K s t).toNNReal : ℝ) ^ n * Nat.doubleFactorial (2 * n - 1)`.
-/
theorem IsMeanCovGaussianProcess.integral_abs_sub_pow_two_mul_eq {X : T → Ω → ℝ} {m : T → ℝ}
    {K : T → T → ℝ} {P : Measure Ω} (hX : IsMeanCovGaussianProcess X m K P) {s t : T}
    (hm : m s = m t) (n : ℕ) :
    ∫ ω, |X s ω - X t ω| ^ (2 * n) ∂P =
      ((K s s + K t t - 2 * K s t).toNNReal : ℝ) ^ n *
        (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hsub : HasLaw (fun ω ↦ X s ω - X t ω)
      (gaussianReal 0 (K s s + K t t - 2 * K s t).toNNReal) P := by
    simpa [hm] using hX.hasLaw_sub s t
  have hcomp : (fun ω ↦ |X s ω - X t ω| ^ (2 * n)) =
      (fun y : ℝ ↦ (y - 0) ^ (2 * n)) ∘ fun ω ↦ X s ω - X t ω := by
    ext ω
    simp [pow_mul, sq_abs]
  rw [hcomp]
  exact (hsub.integral_comp (by fun_prop)).trans
    (TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 _ n)

/-- For a centered Gaussian process (`m = 0`), the `2 * n`-th absolute increment moment equals
`((K s s + K t t - 2 * K s t).toNNReal : ℝ) ^ n * Nat.doubleFactorial (2 * n - 1)`. -/
theorem IsMeanCovGaussianProcess.integral_abs_sub_pow_two_mul {X : T → Ω → ℝ} {K : T → T → ℝ}
    {P : Measure Ω} (hX : IsMeanCovGaussianProcess X 0 K P) (s t : T) (n : ℕ) :
    ∫ ω, |X s ω - X t ω| ^ (2 * n) ∂P =
      ((K s s + K t t - 2 * K s t).toNNReal : ℝ) ^ n *
        (Nat.doubleFactorial (2 * n - 1) : ℝ) :=
  hX.integral_abs_sub_pow_two_mul_eq (s := s) (t := t) rfl n

end GaussianIncrementMoments

/-! ### 2. Continuous modifications and Borel path laws on `Fin d → ℝ` -/

section GaussianContinuousModificationPiReal

private lemma isAEKolmogorovProcess_cube_of_bound
    {d : ℕ} (R : ℕ) {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : (Fin d → ℝ) → Ω → ℝ}
    (hmeas : ∀ u, AEStronglyMeasurable (X u) P)
    (hint : ∀ u v, (∀ i, u i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      (∀ i, v i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      Integrable (fun ω ↦ |X u ω - X v ω| ^ p) P)
    (hmom : ∀ u v, (∀ i, u i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      (∀ i, v i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      ∫ ω, |X u ω - X v ω| ^ p ∂P ≤ C * dist u v ^ q) :
    ∃ M_R : ℝ≥0, IsAEKolmogorovProcess
      (fun u : Fin d → Set.Icc (-(R : ℝ)) (R : ℝ) ↦ X (fun i ↦ (u i).val)) P p q M_R := by
  let X' : (Fin d → Set.Icc (-(R : ℝ)) (R : ℝ)) → Ω → ℝ :=
    fun u ↦ (hmeas (fun i ↦ (u i).val)).mk (X (fun i ↦ (u i).val))
  have hX'_ae u : X (fun i ↦ (u i).val) =ᵐ[P] X' u := (hmeas (fun i ↦ (u i).val)).ae_eq_mk
  refine ⟨C.toNNReal, X', IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun u ↦ (hmeas (fun i ↦ (u i).val)).stronglyMeasurable_mk.measurable) (fun u v ↦ ?_) hp hq,
    hX'_ae⟩
  let u' : Fin d → ℝ := fun i ↦ (u i).val
  let v' : Fin d → ℝ := fun i ↦ (v i).val
  have hu' : ∀ i, u' i ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := fun i ↦ (u i).property
  have hv' : ∀ i, v' i ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := fun i ↦ (v i).property
  have hcongr : (fun ω ↦ edist (X' u ω) (X' v ω) ^ p) =ᵐ[P]
      (fun ω ↦ ENNReal.ofReal (|X u' ω - X v' ω| ^ p)) := by
    filter_upwards [hX'_ae u, hX'_ae v] with ω h₁ h₂
    rw [← h₁, ← h₂, edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hed : edist u v = ENNReal.ofReal (dist u' v') := by
    rw [edist_dist]
    exact congrArg ENNReal.ofReal (le_antisymm
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u' v' i)
      ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u v i))
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint u' v' hu' hv')
      (.of_forall fun _ ↦ by positivity), hed, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq.le,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hmom u' v' hu' hv')

private lemma isMeanCovGaussianProcess_of_isModification
    {T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : T → Ω → ℝ} {m : T → ℝ} {K : T → T → ℝ}
    (hX : IsMeanCovGaussianProcess X m K P) (hXY : IsModification P X Y) :
    IsMeanCovGaussianProcess Y m K P := by
  refine ⟨hXY.isGaussianProcess hX.isGaussianProcess, fun t ↦ ?_, fun s t ↦ ?_⟩
  · rw [integral_congr_ae (hXY t).symm, hX.integral_eq t]
  · rw [covariance_congr_ae (hXY s).symm (hXY t).symm, hX.covariance_eq s t]

private lemma isGaussianProcess_eval_map_continuousMap
    {Ω T : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace T]
    {P : Measure Ω} {Φ : Ω → C(T, ℝ)} (hΦ_meas : Measurable Φ)
    (hΦ : IsGaussianProcess (fun t ω ↦ Φ ω t) P) :
    IsGaussianProcess (fun t (γ : C(T, ℝ)) ↦ γ t) (P.map Φ) where
  hasGaussianLaw I := by
    have hmI : Measurable (fun γ : C(T, ℝ) ↦ I.restrict (fun t ↦ γ t)) := by
      have heq : (fun γ : C(T, ℝ) ↦ I.restrict (fun t ↦ γ t)) = ContinuousMap.evalFinset I := by
        ext γ i
        simp
      rw [heq]
      exact ContinuousMap.measurable_evalFinset I
    refine ⟨hmI.aemeasurable, ?_⟩
    rw [Measure.map_map hmI hΦ_meas]
    exact (hΦ.hasGaussianLaw I).isGaussian_map

private lemma isMeanCovGaussianProcess_eval_map_continuousMap
    {Ω T : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace T]
    {P : Measure Ω} {Φ : Ω → C(T, ℝ)} {m : T → ℝ} {K : T → T → ℝ}
    (hΦ_meas : Measurable Φ)
    (hΦ : IsMeanCovGaussianProcess (fun t ω ↦ Φ ω t) m K P) :
    IsMeanCovGaussianProcess (fun t (γ : C(T, ℝ)) ↦ γ t) m K (P.map Φ) := by
  refine ⟨isGaussianProcess_eval_map_continuousMap hΦ_meas hΦ.isGaussianProcess,
    fun t ↦ ?_, fun s t ↦ ?_⟩
  · rw [integral_map hΦ_meas.aemeasurable
      (ContinuousMap.measurable_eval t).aestronglyMeasurable, hΦ.integral_eq t]
  · rw [covariance_map (ContinuousMap.measurable_eval s).aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aestronglyMeasurable hΦ_meas.aemeasurable]
    exact hΦ.covariance_eq s t

/-- **Kolmogorov–Chentsov Continuous Modification for Gaussian Processes on `Fin d → ℝ` (Hölder
increment exponent `α > 0`)**: if `X` is a centered Gaussian process on `Fin d → ℝ` whose
covariance kernel satisfies `K u u + K v v - 2 * K u v ≤ C * dist u v ^ α` on every compact cube
`[-R, R]^d`, then `X` admits a coordinatewise measurable, everywhere continuous modification `Y`,
unique up to `Indistinguishable P`. -/
theorem exists_continuous_modification_pi_real_of_cov_rpow_increment
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : (Fin d → ℝ) → Ω → ℝ} {K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {α : ℝ} (hα : 0 < α)
    (hX : IsMeanCovGaussianProcess X 0 K P)
    (hinc : ∀ R : ℕ, 1 ≤ R → ∃ C ≥ 0, ∀ u v : Fin d → ℝ,
      (∀ i, u i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      (∀ i, v i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      K u u + K v v - 2 * K u v ≤ C * dist u v ^ α) :
    ∃ Y : (Fin d → ℝ) → Ω → ℝ,
      IsModification P X Y ∧ (∀ u, Measurable (Y u)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ Z : (Fin d → ℝ) → Ω → ℝ, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hK : IsCovarianceKernel K := hX.isCovarianceKernel
  let m : ℕ := ⌊(d : ℝ) / α⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hd_lt_q : (d : ℝ) < (m : ℝ) * α := by
    have hlt : (d : ℝ) / α < (m : ℝ) := by
      push_cast [m]
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hα).mp hlt
  have hp_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (m : ℝ) * α := (Nat.cast_nonneg d).trans_lt hd_lt_q
  obtain ⟨Y, hmod, hmeasY, hcontY, _, _, huniqY⟩ :=
    exists_measurable_locallyHolder_modification_pi_real hd_lt_q fun R hR ↦ by
      obtain ⟨C, hC, hC_bound⟩ := hinc R hR
      let C' : ℝ := C ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ)
      have hC' : 0 ≤ C' := by positivity
      refine isAEKolmogorovProcess_cube_of_bound R hp_pos hq_pos hC'
        (fun u ↦ (hX.isGaussianProcess.aemeasurable u).aestronglyMeasurable)
        (fun u v _ _ ↦ by
          simp_rw [Real.rpow_natCast]
          exact hX.integrable_abs_sub_pow u v (2 * m))
        (fun u v hu hv ↦ ?_)
      have hmom_eq := hX.integral_abs_sub_pow_two_mul u v m
      have hnn : ((K u u + K v v - 2 * K u v).toNNReal : ℝ) = K u u + K v v - 2 * K u v :=
        Real.coe_toNNReal _ (hK.increment_nonneg u v)
      have hpow : (K u u + K v v - 2 * K u v) ^ m ≤ (C * dist u v ^ α) ^ m :=
        pow_le_pow_left₀ (hK.increment_nonneg u v) (hC_bound u v hu hv) m
      calc
        ∫ ω, |X u ω - X v ω| ^ ((2 * m : ℕ) : ℝ) ∂P
            = ∫ ω, |X u ω - X v ω| ^ (2 * m) ∂P := by simp_rw [Real.rpow_natCast]
        _ = ((K u u + K v v - 2 * K u v).toNNReal : ℝ) ^ m *
              (Nat.doubleFactorial (2 * m - 1) : ℝ) := hmom_eq
        _ = (K u u + K v v - 2 * K u v) ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) := by rw [hnn]
        _ ≤ (C * dist u v ^ α) ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
        _ = C' * dist u v ^ ((m : ℝ) * α) := by
            rw [mul_pow, ← Real.rpow_natCast (dist u v ^ α) m,
              ← Real.rpow_mul dist_nonneg α m, mul_comm α (m : ℝ)]
            dsimp [C']
            ring
  exact ⟨Y, hmod, hmeasY, hcontY, huniqY⟩

/-- **Kolmogorov–Chentsov Continuous Modification for Gaussian Processes on `Fin d → ℝ`**: if `X`
is a centered Gaussian process on `Fin d → ℝ` whose covariance kernel satisfies
`K u u + K v v - 2 * K u v ≤ C * dist u v` on every compact cube `[-R, R]^d`, then `X` admits a
coordinatewise measurable, everywhere continuous modification `Y`, unique up to
`Indistinguishable P`. -/
theorem exists_continuous_modification_pi_real_of_cov_increment
    {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : (Fin d → ℝ) → Ω → ℝ} {K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hX : IsMeanCovGaussianProcess X 0 K P)
    (hinc : ∀ R : ℕ, 1 ≤ R → ∃ C ≥ 0, ∀ u v : Fin d → ℝ,
      (∀ i, u i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      (∀ i, v i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      K u u + K v v - 2 * K u v ≤ C * dist u v) :
    ∃ Y : (Fin d → ℝ) → Ω → ℝ,
      IsModification P X Y ∧ (∀ u, Measurable (Y u)) ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ Z : (Fin d → ℝ) → Ω → ℝ, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) :=
  exists_continuous_modification_pi_real_of_cov_rpow_increment zero_lt_one hX fun R hR ↦ by
    obtain ⟨C, hC, hC_bound⟩ := hinc R hR
    exact ⟨C, hC, fun u v hu hv ↦ by simpa [Real.rpow_one] using hC_bound u v hu hv⟩

/-- **Existence of Centered Gaussian Borel Path Law on `C(Fin d → ℝ, ℝ)` (`α > 0`)**: every
covariance kernel `K` on `Fin d → ℝ` satisfying `K u u + K v v - 2 * K u v ≤ C * dist u v ^ α` on
each compact cube `[-R, R]^d` is realized by a Borel probability measure on `C(Fin d → ℝ, ℝ)`. -/
theorem exists_continuousMap_law_of_isCovarianceKernel_rpow
    {d : ℕ} {K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {α : ℝ} (hα : 0 < α) (hK : IsCovarianceKernel K)
    (hinc : ∀ R : ℕ, 1 ≤ R → ∃ C ≥ 0, ∀ u v : Fin d → ℝ,
      (∀ i, u i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      (∀ i, v i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      K u u + K v v - 2 * K u v ≤ C * dist u v ^ α) :
    ∃ μ : Measure C(Fin d → ℝ, ℝ),
      IsProbabilityMeasure μ ∧
      IsMeanCovGaussianProcess (fun t (γ : C(Fin d → ℝ, ℝ)) ↦ γ t) 0 K μ := by
  let P := gaussianProcessLaw (fun _ : Fin d → ℝ ↦ (0 : ℝ)) K hK
  have hX : IsMeanCovGaussianProcess (fun t (ω : (Fin d → ℝ) → ℝ) ↦ ω t) 0 K P :=
    isMeanCovGaussianProcess_gaussianProcessLaw (fun _ : Fin d → ℝ ↦ (0 : ℝ)) hK
  have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Y, hmod, hY_meas, hY_cont, _⟩ :=
    exists_continuous_modification_pi_real_of_cov_rpow_increment hα hX hinc
  have hY : IsMeanCovGaussianProcess Y 0 K P :=
    isMeanCovGaussianProcess_of_isModification hX hmod
  let Φ : ((Fin d → ℝ) → ℝ) → C(Fin d → ℝ, ℝ) := fun ω ↦ ⟨fun t ↦ Y t ω, hY_cont ω⟩
  have hΦ_meas : Measurable Φ :=
    (ContinuousMap.measurable_iff_eval_of_dense dense_univ).mpr fun t _ ↦ hY_meas t
  have _ : IsProbabilityMeasure (P.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  exact ⟨P.map Φ, inferInstance, isMeanCovGaussianProcess_eval_map_continuousMap hΦ_meas hY⟩

/-- **Existence of Centered Gaussian Borel Path Law on `C(Fin d → ℝ, ℝ)`**: every covariance kernel
`K` on `Fin d → ℝ` satisfying `K u u + K v v - 2 * K u v ≤ C * dist u v` on each compact cube
`[-R, R]^d` is realized by a Borel probability measure on `C(Fin d → ℝ, ℝ)`. -/
theorem exists_continuousMap_law_of_isCovarianceKernel
    {d : ℕ} {K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hK : IsCovarianceKernel K)
    (hinc : ∀ R : ℕ, 1 ≤ R → ∃ C ≥ 0, ∀ u v : Fin d → ℝ,
      (∀ i, u i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      (∀ i, v i ∈ Set.Icc (-(R : ℝ)) (R : ℝ)) →
      K u u + K v v - 2 * K u v ≤ C * dist u v) :
    ∃ μ : Measure C(Fin d → ℝ, ℝ),
      IsProbabilityMeasure μ ∧
      IsMeanCovGaussianProcess (fun t (γ : C(Fin d → ℝ, ℝ)) ↦ γ t) 0 K μ :=
  exists_continuousMap_law_of_isCovarianceKernel_rpow zero_lt_one hK fun R hR ↦ by
    obtain ⟨C, hC, hC_bound⟩ := hinc R hR
    exact ⟨C, hC, fun u v hu hv ↦ by simpa [Real.rpow_one] using hC_bound u v hu hv⟩

end GaussianContinuousModificationPiReal

/-! ### 3. Path-space uniqueness and scaled continuous pullback laws on `C(T, ℝ)` -/

section ContinuousMapPathLaws

/-- **Uniqueness of Gaussian Path-Space Measures on `C(T, ℝ)`**: on any locally compact
second-countable topological space `T`, two Borel probability measures on `C(T, ℝ)` under which
coordinate evaluation is a Gaussian process with the same mean function `m` and covariance kernel
`K` coincide. -/
theorem eq_of_isMeanCovGaussianProcess_continuousMap
    {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    {m : T → ℝ} {K : T → T → ℝ}
    {μ₁ μ₂ : Measure C(T, ℝ)}
    (h₁ : IsMeanCovGaussianProcess (fun t (γ : C(T, ℝ)) ↦ γ t) m K μ₁)
    (h₂ : IsMeanCovGaussianProcess (fun t (γ : C(T, ℝ)) ↦ γ t) m K μ₂) :
    μ₁ = μ₂ := by
  have _ : IsProbabilityMeasure μ₁ := h₁.isGaussianProcess.isProbabilityMeasure
  have hK : IsCovarianceKernel K := h₁.isCovarianceKernel
  let Ψ : C(T, ℝ) → (T → ℝ) := fun γ t ↦ γ t
  have hΨ_meas : Measurable Ψ := measurable_pi_iff.mpr fun t ↦ ContinuousMap.measurable_eval t
  have hmap₁ : μ₁.map Ψ = gaussianProcessLaw m K hK := by
    obtain ⟨_, h_eq⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
      (fun t ↦ ContinuousMap.measurable_eval t) h₁.isGaussianProcess
      h₁.integral_eq h₁.covariance_eq
    exact h_eq
  have hmap₂ : μ₂.map Ψ = gaussianProcessLaw m K hK := by
    obtain ⟨_, h_eq⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
      (fun t ↦ ContinuousMap.measurable_eval t) h₂.isGaussianProcess
      h₂.integral_eq h₂.covariance_eq
    exact h_eq
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun I ↦ ?_
  have hcomp : ContinuousMap.evalFinset I = I.restrict ∘ Ψ := by
    ext γ i
    simp [Ψ]
  rw [hcomp, ← Measure.map_map (Finset.measurable_restrict I) hΨ_meas,
    ← Measure.map_map (Finset.measurable_restrict I) hΨ_meas, hmap₁, hmap₂]

/-- Scaled pullback map `γ ↦ c • (γ ∘ φ)` on continuous real-valued functions induced by a
continuous map `φ : C(S, T)` and scalar `c : ℝ`. -/
def continuousPullbackMap {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    (c : ℝ) (φ : C(S, T)) (γ : C(T, ℝ)) : C(S, ℝ) :=
  c • γ.comp φ

/-- Definitional expansion of `ProbabilityTheory.continuousPullbackMap`. -/
theorem continuousPullbackMap_def {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    (c : ℝ) (φ : C(S, T)) (γ : C(T, ℝ)) :
    continuousPullbackMap c φ γ = c • γ.comp φ := by
  rw [continuousPullbackMap]

/-- Pointwise evaluation of `ProbabilityTheory.continuousPullbackMap`. -/
@[simp, grind =]
theorem continuousPullbackMap_apply {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    (c : ℝ) (φ : C(S, T)) (γ : C(T, ℝ)) (s : S) :
    continuousPullbackMap c φ γ s = c * γ (φ s) := by
  rw [continuousPullbackMap]
  simp

/-- `ProbabilityTheory.continuousPullbackMap c φ` is continuous with respect to the compact-open
topologies on `C(T, ℝ)` and `C(S, ℝ)`. -/
@[fun_prop]
theorem continuous_continuousPullbackMap {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    (c : ℝ) (φ : C(S, T)) :
    Continuous (continuousPullbackMap c φ) := by
  have heq : continuousPullbackMap c φ = ⇑(c • ContinuousMap.compCLM ℝ ℝ φ) := by
    ext γ s
    simp
  rw [heq]
  exact (c • ContinuousMap.compCLM ℝ ℝ φ).continuous

/-- `ProbabilityTheory.continuousPullbackMap c φ` is Borel-measurable. -/
@[fun_prop]
theorem measurable_continuousPullbackMap {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]
    (c : ℝ) (φ : C(S, T)) :
    Measurable (continuousPullbackMap c φ) :=
  (continuous_continuousPullbackMap c φ).measurable

/-- **Scaled Continuous Pullback of Gaussian Path Laws on `C(T, ℝ)` (General Mean)**: pushing
forward a Gaussian path measure `μT` on `C(T, ℝ)` with mean `m` and covariance `K` along
`ProbabilityTheory.continuousPullbackMap c φ` yields the unique Gaussian path measure `μS` on
`C(S, ℝ)` with mean `s ↦ c * m (φ s)` and covariance `(s₁, s₂) ↦ c ^ 2 * K (φ s₁) (φ s₂)`. -/
theorem map_comp_continuousMap_of_isMeanCovGaussianProcess_of_mean
    {T S : Type*} [TopologicalSpace T]
    [TopologicalSpace S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {m : T → ℝ} {K : T → T → ℝ} {c : ℝ} {φ : C(S, T)}
    {μT : Measure C(T, ℝ)} {μS : Measure C(S, ℝ)}
    (hμT : IsMeanCovGaussianProcess (fun t (γ : C(T, ℝ)) ↦ γ t) m K μT)
    (hμS : IsMeanCovGaussianProcess (fun s (γ : C(S, ℝ)) ↦ γ s)
      (fun s ↦ c * m (φ s)) (fun s₁ s₂ ↦ c ^ 2 * K (φ s₁) (φ s₂)) μS) :
    μT.map (continuousPullbackMap c φ) = μS := by
  let Ψ := continuousPullbackMap c φ
  have hΨ_meas : Measurable Ψ := measurable_continuousPullbackMap c φ
  have h_eval_Ψ : IsMeanCovGaussianProcess (fun s (γ : C(T, ℝ)) ↦ Ψ γ s)
      (fun s ↦ c * m (φ s)) (fun s₁ s₂ ↦ c ^ 2 * K (φ s₁) (φ s₂)) μT := by
    refine ⟨?_, fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩
    · simpa [Ψ] using (hμT.isGaussianProcess.comp_right φ).smul (fun _ : S ↦ c)
    · simp only [Ψ, continuousPullbackMap_apply]
      rw [integral_const_mul, hμT.integral_eq (φ s)]
    · simp only [Ψ, continuousPullbackMap_apply]
      rw [covariance_const_mul_left, covariance_const_mul_right, hμT.covariance_eq (φ s₁) (φ s₂)]
      ring
  exact eq_of_isMeanCovGaussianProcess_continuousMap
    (isMeanCovGaussianProcess_eval_map_continuousMap hΨ_meas h_eval_Ψ) hμS

/-- **Scaled Continuous Pullback of Centered Gaussian Path Laws on `C(T, ℝ)`**: pushing forward a
centered Gaussian path measure `μT` on `C(T, ℝ)` with covariance `K` along
`ProbabilityTheory.continuousPullbackMap c φ` yields the unique centered Gaussian path measure `μS`
on `C(S, ℝ)` with covariance `(s₁, s₂) ↦ c ^ 2 * K (φ s₁) (φ s₂)`. -/
theorem map_comp_continuousMap_of_isMeanCovGaussianProcess
    {T S : Type*} [TopologicalSpace T]
    [TopologicalSpace S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {K : T → T → ℝ} {c : ℝ} {φ : C(S, T)}
    {μT : Measure C(T, ℝ)} {μS : Measure C(S, ℝ)}
    (hμT : IsMeanCovGaussianProcess (fun t (γ : C(T, ℝ)) ↦ γ t) 0 K μT)
    (hμS : IsMeanCovGaussianProcess (fun s (γ : C(S, ℝ)) ↦ γ s) 0
      (fun s₁ s₂ ↦ c ^ 2 * K (φ s₁) (φ s₂)) μS) :
    μT.map (continuousPullbackMap c φ) = μS := by
  refine map_comp_continuousMap_of_isMeanCovGaussianProcess_of_mean hμT ?_
  simpa using hμS

end ContinuousMapPathLaws

/-! ### 4. Concrete non-vacuity and boundary witnesses -/

section ConcreteWitnesses

private lemma posPart_kernel_increment_le_abs (x y : ℝ) :
    min (max x 0) (max x 0) + min (max y 0) (max y 0) - 2 * min (max x 0) (max y 0) ≤
      |x - y| := by
  have h1 : min (max x 0) (max x 0) = max x 0 := min_self _
  have h2 : min (max y 0) (max y 0) = max y 0 := min_self _
  rw [h1, h2]
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · simp only [max_eq_right hx, max_eq_left hy, zero_add]
    have hmin : min 0 y = 0 := min_eq_left hy
    rw [hmin, abs_of_nonpos (by linarith)]
    linarith
  · simp only [max_eq_left hx, max_eq_right hy, add_zero]
    have hmin : min x 0 = 0 := min_eq_right hx
    rw [hmin, abs_of_nonneg (by linarith)]
    linarith
  · simp only [max_eq_left hx, max_eq_left hy]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hyx, abs_of_nonneg (by linarith)]
      linarith

private lemma isCovarianceKernel_posPart_min_coord {d : ℕ} (i : Fin d) :
    IsCovarianceKernel (fun u v : Fin d → ℝ ↦ min (max (u i) 0) (max (v i) 0)) := by
  have heq : (fun u v : Fin d → ℝ ↦ min (max (u i) 0) (max (v i) 0)) =
      fun u v : Fin d → ℝ ↦ min ((u i).toNNReal : ℝ) ((v i).toNNReal : ℝ) := by
    ext u v
    simp [Real.coe_toNNReal']
  rw [heq]
  exact isCovarianceKernel_min.comp (fun u : Fin d → ℝ ↦ (u i).toNNReal)

/-- **One-dimensional Brownian-type path law witness on `C(Fin 1 → ℝ, ℝ)`**: the kernel
`K u v = min (max (u 0) 0) (max (v 0) 0)` is realized by a Borel probability measure `μ` on
`C(Fin 1 → ℝ, ℝ)` with `cov[γ 1, γ 2; μ] = 1` and `μ`-a.e. vanishing at `0`. -/
theorem exists_continuousMap_law_brownianPi_fin1 :
    ∃ μ : Measure C(Fin 1 → ℝ, ℝ),
      IsProbabilityMeasure μ ∧
      IsMeanCovGaussianProcess (fun t (γ : C(Fin 1 → ℝ, ℝ)) ↦ γ t) 0
        (fun u v : Fin 1 → ℝ ↦ min (max (u 0) 0) (max (v 0) 0)) μ ∧
      cov[fun γ : C(Fin 1 → ℝ, ℝ) ↦ γ (fun _ ↦ 1),
        fun γ : C(Fin 1 → ℝ, ℝ) ↦ γ (fun _ ↦ 2); μ] = 1 ∧
      (∀ᵐ γ ∂μ, γ 0 = 0) := by
  obtain ⟨μ, hμ_prob, hμ⟩ := exists_continuousMap_law_of_isCovarianceKernel
    (isCovarianceKernel_posPart_min_coord (0 : Fin 1)) fun _ _ ↦
      ⟨1, zero_le_one, fun u v _ _ ↦ by
        rw [one_mul]
        exact (posPart_kernel_increment_le_abs (u 0) (v 0)).trans (dist_le_pi_dist u v 0)⟩
  have hzero : (fun γ : C(Fin 1 → ℝ, ℝ) ↦ γ 0) =ᵐ[μ] fun _ ↦ 0 := by
    have hlaw := hμ.hasLaw_eval (0 : Fin 1 → ℝ)
    have hK0 : min (max ((0 : Fin 1 → ℝ) 0) 0) (max ((0 : Fin 1 → ℝ) 0) 0) = 0 := by simp
    rw [hK0, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
    exact hlaw.ae_eq_of_dirac
  refine ⟨μ, hμ_prob, hμ, ?_, hzero⟩
  rw [hμ.covariance_eq]
  norm_num

/-- **Two-dimensional additive Gaussian field witness on `C(Fin 2 → ℝ, ℝ)`**: the sum kernel
`K u v = min (max (u 0) 0) (max (v 0) 0) + min (max (u 1) 0) (max (v 1) 0)` is realized by a
Borel probability measure `μ` on `C(Fin 2 → ℝ, ℝ)` with `Var[γ 1; μ] = 2`. -/
theorem exists_continuousMap_law_additive_fin2 :
    ∃ μ : Measure C(Fin 2 → ℝ, ℝ),
      IsProbabilityMeasure μ ∧
      IsMeanCovGaussianProcess (fun t (γ : C(Fin 2 → ℝ, ℝ)) ↦ γ t) 0
        (fun u v : Fin 2 → ℝ ↦
          min (max (u 0) 0) (max (v 0) 0) + min (max (u 1) 0) (max (v 1) 0)) μ ∧
      Var[fun γ : C(Fin 2 → ℝ, ℝ) ↦ γ (fun _ ↦ 1); μ] = 2 := by
  have hK : IsCovarianceKernel (fun u v : Fin 2 → ℝ ↦
      min (max (u 0) 0) (max (v 0) 0) + min (max (u 1) 0) (max (v 1) 0)) :=
    (isCovarianceKernel_posPart_min_coord (0 : Fin 2)).add
      (isCovarianceKernel_posPart_min_coord (1 : Fin 2))
  obtain ⟨μ, hμ_prob, hμ⟩ := exists_continuousMap_law_of_isCovarianceKernel hK fun _ _ ↦
    ⟨2, by positivity, fun u v _ _ ↦ by
      have h0 := (posPart_kernel_increment_le_abs (u 0) (v 0)).trans (dist_le_pi_dist u v 0)
      have h1 := (posPart_kernel_increment_le_abs (u 1) (v 1)).trans (dist_le_pi_dist u v 1)
      linarith⟩
  refine ⟨μ, hμ_prob, hμ, ?_⟩
  rw [hμ.variance_eq]
  norm_num

/-- **Zero-dimensional boundary witness on `C(Fin 0 → ℝ, ℝ)`**: for any `σ : ℝ`, the constant
kernel `σ ^ 2` on `Fin 0 → ℝ` is realized by a Borel probability measure `μ` on `C(Fin 0 → ℝ, ℝ)`
with `Var[γ Fin.elim0; μ] = σ ^ 2`. -/
theorem exists_continuousMap_law_const_fin0 (σ : ℝ) :
    ∃ μ : Measure C(Fin 0 → ℝ, ℝ),
      IsProbabilityMeasure μ ∧
      IsMeanCovGaussianProcess (fun t (γ : C(Fin 0 → ℝ, ℝ)) ↦ γ t) 0
        (fun _ _ : Fin 0 → ℝ ↦ σ ^ 2) μ ∧
      Var[fun γ : C(Fin 0 → ℝ, ℝ) ↦ γ Fin.elim0; μ] = σ ^ 2 := by
  obtain ⟨μ, hμ_prob, hμ⟩ := exists_continuousMap_law_of_isCovarianceKernel
    (isCovarianceKernel_const (sq_nonneg σ)) fun _ _ ↦
      ⟨0, le_rfl, fun _ _ _ _ ↦ by ring_nf; exact le_rfl⟩
  exact ⟨μ, hμ_prob, hμ, hμ.variance_eq Fin.elim0⟩

/-- **Brownian scaling self-similarity witness on `C(Fin 1 → ℝ, ℝ)`**: for any `c ≠ 0` and any
Borel probability measure `μ` realizing the centered Gaussian process with kernel
`K u v = min (max (u 0) 0) (max (v 0) 0)`, pushing `μ` forward by the rescaling map
`γ ↦ (u ↦ c⁻¹ * γ (fun i ↦ c ^ 2 * u i))` leaves `μ` invariant. -/
theorem map_scaling_brownianPi_fin1 {c : ℝ} (hc : c ≠ 0)
    {μ : Measure C(Fin 1 → ℝ, ℝ)}
    (hμ : IsMeanCovGaussianProcess (fun t (γ : C(Fin 1 → ℝ, ℝ)) ↦ γ t) 0
      (fun u v : Fin 1 → ℝ ↦ min (max (u 0) 0) (max (v 0) 0)) μ) :
    μ.map (continuousPullbackMap c⁻¹
      ⟨fun u i ↦ c ^ 2 * u i, by fun_prop⟩) = μ := by
  let φ : C(Fin 1 → ℝ, Fin 1 → ℝ) := ⟨fun u i ↦ c ^ 2 * u i, by fun_prop⟩
  have hkernel : (fun s₁ s₂ : Fin 1 → ℝ ↦
      c⁻¹ ^ 2 * min (max (φ s₁ 0) 0) (max (φ s₂ 0) 0)) =
      fun u v : Fin 1 → ℝ ↦ min (max (u 0) 0) (max (v 0) 0) := by
    ext u v
    have hmul_max (x : ℝ) : max (c ^ 2 * x) 0 = c ^ 2 * max x 0 := by
      rcases le_total x 0 with hx | hx
      · have hcx : c ^ 2 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hx
        simp [max_eq_right hx, max_eq_right hcx]
      · have hcx : 0 ≤ c ^ 2 * x := mul_nonneg (sq_nonneg c) hx
        simp [max_eq_left hx, max_eq_left hcx]
    have hmul_min (a b : ℝ) : min (c ^ 2 * a) (c ^ 2 * b) = c ^ 2 * min a b := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab, min_eq_left (mul_le_mul_of_nonneg_left hab (sq_nonneg c))]
      · rw [min_eq_right hba, min_eq_right (mul_le_mul_of_nonneg_left hba (sq_nonneg c))]
    change c⁻¹ ^ 2 * min (max (c ^ 2 * u 0) 0) (max (c ^ 2 * v 0) 0) = _
    rw [hmul_max (u 0), hmul_max (v 0), hmul_min, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc,
      one_pow, one_mul]
  have hμ' : IsMeanCovGaussianProcess (fun s (γ : C(Fin 1 → ℝ, ℝ)) ↦ γ s) 0
      (fun s₁ s₂ ↦ c⁻¹ ^ 2 * min (max (φ s₁ 0) 0) (max (φ s₂ 0) 0)) μ := by
    rw [hkernel]
    exact hμ
  exact map_comp_continuousMap_of_isMeanCovGaussianProcess hμ hμ'

end ConcreteWitnesses

end ProbabilityTheory
