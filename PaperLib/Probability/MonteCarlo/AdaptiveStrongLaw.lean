module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Martingale.AdaptiveStrongLaw
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Probability.Martingale.VanRyzin
import PaperLib.Probability.MonteCarlo.Ergodicity
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Adaptive Markov Chain Strong Law of Large Numbers

This module proves the adaptive Markov chain strong law of large numbers (Fort–Moulines–Priouret)
via small-set Doeblin minorization, the Poisson equation on the invariant support, and predictable
martingale-difference strong laws.

## Main declarations

* `ProbabilityTheory.sliceKernel`, `ProbabilityTheory.paramKernelPow`: parameterized Markov kernels
  `K(ϑ, ·)` and their measurable `m`-step iterates `(ϑ, x) ↦ (K_ϑ)^m(x, ·)`.
* `ProbabilityTheory.tvDist_pow_sliceKernel_invariant_le`: uniform small-set Doeblin geometric
  mixing toward the common invariant probability measure `π`.
* `ProbabilityTheory.poissonSolution`, `ProbabilityTheory.poissonSolution_eq_add_kernel`,
  `ProbabilityTheory.abs_poissonSolution_sub_le`: Poisson potential solving
  `(I - K_ϑ) U_ϑ = f - π(f)` on `S` together with uniform total-variation Lipschitz sensitivity
  in `ϑ`.
* `ProbabilityTheory.condExp_uncurry_ae_eq_integral_kernel`: conditional expectation identity for
  bounded measurable functions of `(Θ_k, X_{k+1})` given `ℱ_k`.
* `ProbabilityTheory.ae_tendsto_cesaro_adaptiveMarkov`,
  `ProbabilityTheory.ae_tendsto_cesaro_adaptiveMarkov_univ`: almost-sure Cesàro convergence for
  adaptive Markov chains under `∑ D_k / (k + 1) < ∞`.
* `ProbabilityTheory.exists_adaptiveMarkov_slln_bool_witness`,
  `ProbabilityTheory.exists_cesaro_diverge_when_harmonic_tv_diverges`: nontrivial positive and
  sharpness witnesses on `Bool`.

## References

* Isambi S. Mbalawata, Simo Särkkä, Matti Vihola, Heikki Haario, *Adaptive Metropolis Algorithm
  Using Variational Bayesian Adaptive Kalman Filter*, arXiv:1308.5875 (2013) (source licensed
  under CC BY 3.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Parameterized Kernel Powers and Joint Measurability -/

section ParamKernel

variable {Θ E : Type*} [MeasurableSpace Θ] [MeasurableSpace E]

/-- **Parameterized slice kernel**: fixes the parameter coordinate `ϑ : Θ` in a Markov transition
kernel `K : Kernel (Θ × E) E` to obtain the state-space transition kernel `K(ϑ, ·) : Kernel E E`.
-/
def sliceKernel (K : Kernel (Θ × E) E) (ϑ : Θ) : Kernel E E :=
  K.comap (Prod.mk ϑ) measurable_prodMk_left

/-- Definitional unfolding of `sliceKernel`. -/
theorem sliceKernel_def (K : Kernel (Θ × E) E) (ϑ : Θ) :
    sliceKernel K ϑ = K.comap (Prod.mk ϑ) measurable_prodMk_left := by rfl

/-- Pointwise evaluation of `sliceKernel`. -/
@[simp]
theorem sliceKernel_apply (K : Kernel (Θ × E) E) (ϑ : Θ) (x : E) :
    sliceKernel K ϑ x = K (ϑ, x) :=
  Kernel.comap_apply K measurable_prodMk_left x

instance instIsMarkovKernel_sliceKernel (K : Kernel (Θ × E) E) [IsMarkovKernel K] (ϑ : Θ) :
    IsMarkovKernel (sliceKernel K ϑ) := by
  rw [sliceKernel_def]
  infer_instance

/-- **Jointly measurable parameterized kernel power**: the `m`-step transition kernel
`(ϑ, x) ↦ (sliceKernel K ϑ ^ m) x` constructed inductively via kernel composition so that joint
measurability in `(ϑ, x)` holds without topological hypotheses. -/
def paramKernelPow (K : Kernel (Θ × E) E) (m : ℕ) : Kernel (Θ × E) E :=
  Nat.rec (Kernel.deterministic Prod.snd measurable_snd)
    (fun _ Q ↦ Q ∘ₖ ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ K)) m

/-- Definitional unfolding of `paramKernelPow`. -/
theorem paramKernelPow_def (K : Kernel (Θ × E) E) (m : ℕ) :
    paramKernelPow K m =
      Nat.rec (Kernel.deterministic Prod.snd measurable_snd)
        (fun _ Q ↦ Q ∘ₖ ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ K)) m := by rfl

/-- Zero-step evaluation of `paramKernelPow`. -/
@[simp]
theorem paramKernelPow_zero (K : Kernel (Θ × E) E) :
    paramKernelPow K 0 = Kernel.deterministic Prod.snd measurable_snd := by rfl

/-- Inductive step of `paramKernelPow`. -/
@[simp]
theorem paramKernelPow_succ (K : Kernel (Θ × E) E) (m : ℕ) :
    paramKernelPow K (m + 1) =
      paramKernelPow K m ∘ₖ ((Kernel.deterministic Prod.fst measurable_fst) ×ₖ K) := by rfl

instance instIsMarkovKernel_paramKernelPow (K : Kernel (Θ × E) E) [IsMarkovKernel K] (m : ℕ) :
    IsMarkovKernel (paramKernelPow K m) := by
  induction m with
  | zero => rw [paramKernelPow_zero]; infer_instance
  | succ m ih => rw [paramKernelPow_succ]; infer_instance

/-- Pointwise identification of `paramKernelPow K m (ϑ, x)` with `((sliceKernel K ϑ) ^ m) x`. -/
@[simp]
theorem paramKernelPow_apply (K : Kernel (Θ × E) E) [IsMarkovKernel K] (m : ℕ)
    (ϑ : Θ) (x : E) : paramKernelPow K m (ϑ, x) = ((sliceKernel K ϑ) ^ m) x := by
  induction m generalizing x with
  | zero =>
    rw [paramKernelPow_zero, pow_zero, Kernel.one_def, Kernel.id_apply,
      Kernel.deterministic_apply]
  | succ m ih =>
    rw [paramKernelPow_succ, Kernel.pow_add _ m 1, pow_one]
    ext B hB
    rw [Kernel.comp_apply' _ _ _ hB, Kernel.comp_apply' _ _ _ hB,
      Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod,
      lintegral_map' ((paramKernelPow K m).measurable_coe hB).aemeasurable
        measurable_prodMk_left.aemeasurable]
    simp only [ih, sliceKernel_apply]

/-- Joint strong measurability of `(ϑ, x) ↦ ∫ y, f y ∂((sliceKernel K ϑ ^ m) x)` for measurable
`f : E → ℝ`. -/
theorem stronglyMeasurable_integral_pow_sliceKernel (K : Kernel (Θ × E) E) [IsMarkovKernel K]
    (m : ℕ) {f : E → ℝ} (hf : Measurable f) :
    StronglyMeasurable (fun p : Θ × E ↦ ∫ y, f y ∂(((sliceKernel K p.1) ^ m) p.2)) := by
  have heq : (fun p : Θ × E ↦ ∫ y, f y ∂(((sliceKernel K p.1) ^ m) p.2)) =
      fun p : Θ × E ↦ ∫ y, f y ∂(paramKernelPow K m p) := by
    ext p
    rw [paramKernelPow_apply]
  rw [heq]
  exact hf.stronglyMeasurable.integral_kernel

end ParamKernel

/-! ### Small-Set Doeblin Geometric Mixing -/

section SmallSetMixing

variable {Θ E : Type*} [MeasurableSpace Θ] [MeasurableSpace E]

/-- A chain starting in an invariant measurable set `S` remains supported on `S` at all steps. -/
theorem pow_sliceKernel_apply_compl_eq_zero {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} (hS : MeasurableSet S) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    (ϑ : Θ) (m : ℕ) {x : E} (hx : x ∈ S) : ((sliceKernel K ϑ ^ m) x) Sᶜ = 0 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ hS.compl,
      Set.indicator_of_notMem (notMem_compl_iff.mpr hx)]
  | succ m ih =>
    rw [Kernel.pow_add _ m 1, pow_one, Kernel.comp_apply' _ _ _ hS.compl]
    have hae : (fun y ↦ ((sliceKernel K ϑ ^ m) y) Sᶜ) =ᵐ[sliceKernel K ϑ x] 0 :=
      (ae_iff.mpr (by rw [sliceKernel_apply]; exact hstay ϑ x hx)).mono fun y hy ↦ ih hy
    rw [lintegral_congr_ae hae]; simp

/-- One-step total-variation contraction for measures supported on the small minorization set `S`.
-/
theorem tvDist_sliceKernel_comp_le {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} {ε : ℝ} {ν : Measure E} {ϑ : Θ}
    (hdoeb : IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε ν)
    {μ₁ μ₂ : Measure E} [IsFiniteMeasure μ₁] (hμ : μ₁ Set.univ = μ₂ Set.univ)
    (hμ₁S : μ₁ Sᶜ = 0) (hμ₂S : μ₂ Sᶜ = 0) :
    tvDist ((sliceKernel K ϑ) ∘ₘ μ₁) ((sliceKernel K ϑ) ∘ₘ μ₂) ≤ (1 - ε) * tvDist μ₁ μ₂ := by
  have : IsFiniteMeasure μ₂ := ⟨hμ ▸ measure_lt_top μ₁ Set.univ⟩
  by_cases hSne : S.Nonempty
  · have hε1 : 0 ≤ 1 - ε := sub_nonneg.mpr (hdoeb.eps_le_one hSne)
    set κ : Kernel E E := sliceKernel K ϑ
    set σ : Measure E := μ₁ ⊓ μ₂
    have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ₁ inf_le_left
    set P : Measure E := μ₁ - σ
    set N : Measure E := μ₂ - σ
    have : IsFiniteMeasure P := isFiniteMeasure_of_le μ₁ Measure.sub_le
    have : IsFiniteMeasure N := isFiniteMeasure_of_le μ₂ Measure.sub_le
    have hPN_univ : P Set.univ = N Set.univ := sub_inf_univ_eq hμ
    have hPS : ∀ᵐ x ∂P, x ∈ S := ae_iff.mpr (measure_mono_null (fun _ hx ↦ hx)
      (le_antisymm ((Measure.sub_le (μ := μ₁) (ν := σ) Sᶜ).trans_eq hμ₁S) zero_le))
    have hNS : ∀ᵐ x ∂N, x ∈ S := ae_iff.mpr (measure_mono_null (fun _ hx ↦ hx)
      (le_antisymm ((Measure.sub_le (μ := μ₂) (ν := σ) Sᶜ).trans_eq hμ₂S) zero_le))
    have hμ₁_split : μ₁ = σ + P :=
      (Measure.sub_add_cancel_of_le (μ := μ₁) inf_le_left).symm.trans (add_comm P σ)
    have hμ₂_split : μ₂ = σ + N :=
      (Measure.sub_add_cancel_of_le (μ := μ₂) inf_le_right).symm.trans (add_comm N σ)
    have hetv : etvDist (κ ∘ₘ μ₁) (κ ∘ₘ μ₂) ≤ ENNReal.ofReal (1 - ε) * etvDist μ₁ μ₂ := by
      rw [etvDist_eq_two_mul_sub_inf_univ hμ, mul_left_comm]
      refine (etvDist_le_two_mul_iff (by simp [hμ])).mpr fun B hB ↦ ?_
      have hμ₁_eq : (κ ∘ₘ μ₁) B = (κ ∘ₘ σ) B + (κ ∘ₘ P) B := by
        rw [hμ₁_split, Measure.comp_add, _root_.add_apply]
      have hμ₂_eq : (κ ∘ₘ μ₂) B = (κ ∘ₘ σ) B + (κ ∘ₘ N) B := by
        rw [hμ₂_split, Measure.comp_add, _root_.add_apply]
      have hPN_le : (κ ∘ₘ P) B ≤ (κ ∘ₘ N) B + ENNReal.ofReal (1 - ε) * P Set.univ := by
        by_cases hP0 : P Set.univ = 0
        · simp [Measure.measure_univ_eq_zero.mp hP0]
        · rw [← ENNReal.mul_le_mul_iff_left hP0 (measure_ne_top P Set.univ)]
          calc
            (κ ∘ₘ P) B * P Set.univ = (∫⁻ x, κ x B ∂P) * N Set.univ := by
              rw [Measure.bind_apply hB κ.aemeasurable, hPN_univ]
            _ = ∫⁻ x, (κ x B * N Set.univ) ∂P := (lintegral_mul_const _ (κ.measurable_coe hB)).symm
            _ = ∫⁻ x, (∫⁻ _, κ x B ∂N) ∂P := by simp_rw [lintegral_const]
            _ ≤ ∫⁻ x, ((κ ∘ₘ N) B + ENNReal.ofReal (1 - ε) * N Set.univ) ∂P := by
              refine lintegral_mono_ae (hPS.mono fun x hxS ↦ ?_)
              calc
                ∫⁻ _, κ x B ∂N ≤ ∫⁻ x', (κ x' B + ENNReal.ofReal (1 - ε)) ∂N :=
                  lintegral_mono_ae (hNS.mono fun x' hx'S ↦
                    (etvDist_le_two_mul_iff (by simp)).mp (hdoeb.etvDist_le hxS hx'S) B hB)
                _ = (κ ∘ₘ N) B + ENNReal.ofReal (1 - ε) * N Set.univ := by
                  rw [lintegral_add_right _ measurable_const, lintegral_const,
                    Measure.bind_apply hB κ.aemeasurable]
            _ = ((κ ∘ₘ N) B + ENNReal.ofReal (1 - ε) * P Set.univ) * P Set.univ := by
              rw [lintegral_const, hPN_univ]
      rw [hμ₁_eq, hμ₂_eq, add_assoc]; gcongr
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (etvDist_ne_top μ₁ μ₂)) hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε1, ← tvDist, ← tvDist] at htr
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Set.compl_empty] at hμ₁S hμ₂S
    simp [Measure.measure_univ_eq_zero.mp hμ₁S, Measure.measure_univ_eq_zero.mp hμ₂S]

/-- **Uniform small-set Doeblin geometric mixing**: if `S` is `K`-invariant and `K(ϑ, ·)` is
uniformly minorized by `ε • π` on `S`, then `tvDist ((sliceKernel K ϑ ^ m) x) π ≤ 2 * (1 - ε)^m`
for all `ϑ`, `m`, and `x ∈ S`. -/
theorem tvDist_pow_sliceKernel_invariant_le {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} (hS : MeasurableSet S) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    {ε : ℝ} {π : Measure E} [IsProbabilityMeasure π] (hπS : π Sᶜ = 0)
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    (hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π)
    (ϑ : Θ) (m : ℕ) {x : E} (hx : x ∈ S) :
    tvDist ((sliceKernel K ϑ ^ m) x) π ≤ 2 * (1 - ε) ^ m := by
  have hε1 : 0 ≤ 1 - ε := sub_nonneg.mpr ((hdoeb ϑ).eps_le_one ⟨x, hx⟩)
  have hbound : ∀ n : ℕ, tvDist ((sliceKernel K ϑ ^ n) x) π ≤
      (1 - ε) ^ n * tvDist (Measure.dirac x) π := fun n ↦ by
    induction n with
    | zero => simp [Kernel.one_def, Kernel.id_apply]
    | succ n ih =>
      rw [Nat.add_comm n 1, Kernel.pow_add _ 1 n, pow_one, Kernel.comp_apply, pow_add, pow_one,
        mul_assoc]
      have hstep := tvDist_sliceKernel_comp_le (hdoeb ϑ)
        (μ₁ := (sliceKernel K ϑ ^ n) x) (μ₂ := π) (by simp)
        (pow_sliceKernel_apply_compl_eq_zero hS hstay ϑ n hx) hπS
      rw [(hinv ϑ).def] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hε1)
  have htv2 : tvDist (Measure.dirac x) π ≤ 2 := by
    have := tvDist_le_add (μ := Measure.dirac x) (ν := π)
    simp only [Measure.real, measure_univ, ENNReal.toReal_one] at this; linarith
  exact (hbound m).trans
    ((mul_le_mul_of_nonneg_left htv2 (pow_nonneg hε1 m)).trans_eq (mul_comm _ _))

end SmallSetMixing

/-! ### Poisson Equation Solution and Total-Variation Sensitivity -/

section PoissonSolution

variable {Θ E : Type*} [MeasurableSpace Θ] [MeasurableSpace E]

/-- **Poisson potential** for `f : E → ℝ` relative to the invariant probability measure `π` on the
small invariant set `S`: `U_ϑ(x) = ∑' m, ∫ y, (f y - ∫ z, f z ∂π) ∂(K_ϑ ^ m)(x)` for `x ∈ S`, and
`0` outside `S`. -/
def poissonSolution (K : Kernel (Θ × E) E) (π : Measure E) (S : Set E) (f : E → ℝ)
    (ϑ : Θ) (x : E) : ℝ :=
  S.indicator
    (fun y ↦ ∑' m : ℕ, ∫ w, (f w - ∫ z, f z ∂π) ∂(paramKernelPow K m (ϑ, y))) x

/-- Definitional unfolding of `poissonSolution`. -/
theorem poissonSolution_def (K : Kernel (Θ × E) E) (π : Measure E) (S : Set E) (f : E → ℝ)
    (ϑ : Θ) (x : E) :
    poissonSolution K π S f ϑ x =
      S.indicator
        (fun y ↦ ∑' m : ℕ, ∫ w, (f w - ∫ z, f z ∂π) ∂(paramKernelPow K m (ϑ, y))) x := by
  rfl

/-- Evaluation of `poissonSolution` at a state `x ∈ S`. -/
@[simp]
theorem poissonSolution_apply_of_mem {K : Kernel (Θ × E) E} {π : Measure E} {S : Set E}
    {f : E → ℝ} {ϑ : Θ} {x : E} (hx : x ∈ S) :
    poissonSolution K π S f ϑ x =
      ∑' m : ℕ, ∫ y, (f y - ∫ z, f z ∂π) ∂(paramKernelPow K m (ϑ, x)) :=
  Set.indicator_of_mem hx _

/-- Evaluation of `poissonSolution` outside `S`. -/
@[simp]
theorem poissonSolution_apply_of_notMem {K : Kernel (Θ × E) E} {π : Measure E} {S : Set E}
    {f : E → ℝ} {ϑ : Θ} {x : E} (hx : x ∉ S) :
    poissonSolution K π S f ϑ x = 0 :=
  Set.indicator_of_notMem hx _

/-- Joint strong measurability of `Function.uncurry (poissonSolution K π S f)` on `Θ × E`. -/
theorem stronglyMeasurable_uncurry_poissonSolution {K : Kernel (Θ × E) E} {π : Measure E}
    {S : Set E} (hS : MeasurableSet S) {f : E → ℝ} (hf : Measurable f) :
    StronglyMeasurable (Function.uncurry (poissonSolution K π S f)) := by
  have heq : Function.uncurry (poissonSolution K π S f) =
      (Prod.snd ⁻¹' S).indicator
        fun p : Θ × E ↦ ∑' m : ℕ, ∫ y, (f y - ∫ z, f z ∂π) ∂(paramKernelPow K m p) := by
    ext p
    classical simp [Function.uncurry, poissonSolution_def, Set.indicator_apply]
  rw [heq]
  exact (StronglyMeasurable.tsum fun m ↦
    (hf.sub_const _).stronglyMeasurable.integral_kernel).indicator (hS.preimage measurable_snd)

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : AEStronglyMeasurable g μ) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg C (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C := by
  simpa [Real.norm_eq_abs, probReal_univ] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private lemma tsum_lintegral_enorm_ne_top_of_geom {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : ℕ → α → ℝ} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hbdd : ∀ m y, |g m y| ≤ C * (1 - ε) ^ m) :
    ∑' m : ℕ, ∫⁻ y, ‖g m y‖ₑ ∂μ ≠ ∞ := by
  have hle : ∀ m : ℕ, ∫⁻ y, ‖g m y‖ₑ ∂μ ≤ ENNReal.ofReal (C * (1 - ε) ^ m) := fun m ↦
    (lintegral_mono fun y ↦ by
      simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hbdd m y)).trans_eq (by simp)
  have hsum := (summable_geometric_of_lt_one (sub_nonneg.mpr hε1) (sub_lt_self 1 hε)).mul_left C
  have hgeom : ∑' m : ℕ, ENNReal.ofReal (C * (1 - ε) ^ m) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg hC (pow_nonneg (sub_nonneg.mpr hε1) m)) hsum]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hgeom (tsum_le_tsum hle)

private lemma abs_sub_integral_le {π : Measure E} [IsProbabilityMeasure π]
    {f : E → ℝ} {C_f : ℝ} (hC : ∀ x, |f x| ≤ C_f) (y : E) :
    |f y - ∫ z, f z ∂π| ≤ 2 * C_f :=
  (abs_sub _ _).trans (by linarith [abs_integral_le_of_abs_le (μ := π) hC, hC y])

private lemma integral_sub_integral_eq_zero {π : Measure E} [IsProbabilityMeasure π]
    {f : E → ℝ} (hf : Measurable f) {C_f : ℝ} (hC : ∀ x, |f x| ≤ C_f) :
    ∫ y, (f y - ∫ z, f z ∂π) ∂π = 0 := by
  rw [integral_sub (integrable_of_abs_le (μ := π) hf.aestronglyMeasurable hC)
    (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]

private lemma abs_integral_pow_sliceKernel_sub_le {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} (hS : MeasurableSet S) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    {ε : ℝ} {π : Measure E} [IsProbabilityMeasure π] (hπS : π Sᶜ = 0)
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    (hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π)
    {f : E → ℝ} (hf : Measurable f) {C_f : ℝ} (hC : ∀ x, |f x| ≤ C_f)
    (ϑ : Θ) (m : ℕ) {x : E} (hx : x ∈ S) :
    |∫ y, (f y - ∫ z, f z ∂π) ∂(paramKernelPow K m (ϑ, x))| ≤ 4 * C_f * (1 - ε) ^ m := by
  rw [paramKernelPow_apply]
  have hdiff := abs_integral_sub_integral_le_mul_tvDist
    (α := (sliceKernel K ϑ ^ m) x) (β := π) (hf.sub_const _) (abs_sub_integral_le (π := π) hC)
  rw [integral_sub_integral_eq_zero hf hC, sub_zero] at hdiff
  have hmix := tvDist_pow_sliceKernel_invariant_le hS hstay hπS hinv hdoeb ϑ m hx
  have hC0 : 0 ≤ C_f := (abs_nonneg (f x)).trans (hC x)
  exact hdiff.trans ((mul_le_mul_of_nonneg_left hmix (by positivity)).trans_eq (by ring))

private lemma smallSet_nonempty_of_measure_compl_zero {S : Set E} {π : Measure E}
    [IsProbabilityMeasure π] (hπS : π Sᶜ = 0) : S.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h, Set.compl_empty, measure_univ] at hπS
  exact one_ne_zero hπS

private lemma summable_geom_sub_eps {S : Set E} {ε : ℝ} (hε : 0 < ε)
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hπS : π Sᶜ = 0) (hdoeb : IsSmallSetDoeblinMinorized κ S ε π) (C : ℝ) :
    Summable (fun m : ℕ ↦ C * (1 - ε) ^ m) :=
  (summable_geometric_of_lt_one (sub_nonneg.mpr
    (hdoeb.eps_le_one (smallSet_nonempty_of_measure_compl_zero hπS))) (sub_lt_self 1 hε)).mul_left C

private lemma summable_poisson_terms {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} (hS : MeasurableSet S) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπS : π Sᶜ = 0)
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    (hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π)
    {f : E → ℝ} (hf : Measurable f) {C_f : ℝ} (hC : ∀ x, |f x| ≤ C_f)
    (ϑ : Θ) {x : E} (hx : x ∈ S) :
    Summable (fun m : ℕ ↦ ∫ y, (f y - ∫ z, f z ∂π) ∂(paramKernelPow K m (ϑ, x))) :=
  Summable.of_norm_bounded (summable_geom_sub_eps hε hπS (hdoeb ϑ) (4 * C_f)) fun m ↦ by
    simpa [Real.norm_eq_abs] using
      abs_integral_pow_sliceKernel_sub_le hS hstay hπS hinv hdoeb hf hC ϑ m hx

private lemma poissonTerm_meas_bdd {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} (hS : MeasurableSet S) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    {ε : ℝ} {π : Measure E} [IsProbabilityMeasure π] (hπS : π Sᶜ = 0)
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    (hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π)
    {f : E → ℝ} (hf : Measurable f) {C_f : ℝ} (hC : ∀ x, |f x| ≤ C_f) (ϑ : Θ) :
    let g : ℕ → E → ℝ :=
      fun m ↦ S.indicator fun y ↦ ∫ w, (f w - ∫ z, f z ∂π) ∂(paramKernelPow K m (ϑ, y))
    (∀ m, Measurable (g m)) ∧ (∀ m y, |g m y| ≤ 4 * C_f * (1 - ε) ^ m) := by
  obtain ⟨x₀, hx₀⟩ := smallSet_nonempty_of_measure_compl_zero hπS
  have hC0 : 0 ≤ C_f := (abs_nonneg (f x₀)).trans (hC x₀)
  have hε1 : 0 ≤ 1 - ε := sub_nonneg.mpr ((hdoeb ϑ).eps_le_one ⟨x₀, hx₀⟩)
  refine ⟨fun m ↦ (((hf.sub_const _).stronglyMeasurable.integral_kernel
      (κ := paramKernelPow K m)).comp_measurable measurable_prodMk_left).measurable.indicator hS,
    fun m y ↦ ?_⟩
  by_cases hy : y ∈ S
  · dsimp only; rw [Set.indicator_of_mem hy]
    exact abs_integral_pow_sliceKernel_sub_le hS hstay hπS hinv hdoeb hf hC ϑ m hy
  · dsimp only; rw [Set.indicator_of_notMem hy, abs_zero]; positivity

/-- **Uniform sup-norm bound on the Poisson solution**: `|U_ϑ(x)| ≤ 4 * C_f / ε` everywhere. -/
theorem abs_poissonSolution_le {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} (hS : MeasurableSet S) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπS : π Sᶜ = 0)
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    (hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π)
    {f : E → ℝ} (hf : Measurable f) {C_f : ℝ} (hC : ∀ x, |f x| ≤ C_f)
    (ϑ : Θ) (x : E) : |poissonSolution K π S f ϑ x| ≤ 4 * C_f / ε := by
  have ⟨z⟩ : Nonempty E := nonempty_of_isProbabilityMeasure π
  have hC0 : 0 ≤ C_f := (abs_nonneg (f z)).trans (hC z)
  by_cases hx : x ∈ S
  · rw [poissonSolution_apply_of_mem hx]
    have htsum_val : ∑' m : ℕ, 4 * C_f * (1 - ε) ^ m = 4 * C_f / ε := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (sub_nonneg.mpr ((hdoeb ϑ).eps_le_one ⟨x, hx⟩))
        (sub_lt_self 1 hε), show (1 : ℝ) - (1 - ε) = ε by ring, div_eq_mul_inv]
    have hsum := summable_poisson_terms hS hstay hε hπS hinv hdoeb hf hC ϑ hx
    exact (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum
      (fun m ↦ abs_integral_pow_sliceKernel_sub_le hS hstay hπS hinv hdoeb hf hC ϑ m hx)
      (summable_geom_sub_eps hε hπS (hdoeb ϑ) (4 * C_f))).trans_eq htsum_val)
  · rw [poissonSolution_apply_of_notMem hx, abs_zero]; positivity

/-- **Poisson equation**: for every `x ∈ S`, `U_ϑ(x) - ∫ y, U_ϑ(y) ∂K(ϑ, x) = f x - ∫ f dπ`. -/
theorem poissonSolution_eq_add_kernel {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} (hS : MeasurableSet S) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπS : π Sᶜ = 0)
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    (hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π)
    {f : E → ℝ} (hf : Measurable f) {C_f : ℝ} (hC : ∀ x, |f x| ≤ C_f)
    (ϑ : Θ) {x : E} (hx : x ∈ S) :
    poissonSolution K π S f ϑ x - ∫ y, poissonSolution K π S f ϑ y ∂(K (ϑ, x)) =
      f x - ∫ z, f z ∂π := by
  let f₀ : E → ℝ := fun y ↦ f y - ∫ z, f z ∂π
  let g : ℕ → E → ℝ := fun m ↦ S.indicator fun y ↦ ∫ w, f₀ w ∂(paramKernelPow K m (ϑ, y))
  obtain ⟨hg_meas, hg_bdd⟩ := poissonTerm_meas_bdd hS hstay hπS hinv hdoeb hf hC ϑ
  have hC0 : 0 ≤ C_f := (abs_nonneg (f x)).trans (hC x)
  have hstay_ae : ∀ᵐ y ∂(K (ϑ, x)), y ∈ S := ae_iff.mpr (hstay ϑ x hx)
  have hU_ae : poissonSolution K π S f ϑ =ᵐ[K (ϑ, x)] fun y ↦ ∑' m, g m y :=
    hstay_ae.mono fun y hy ↦ by
      rw [poissonSolution_apply_of_mem hy]
      exact tsum_congr fun m ↦ by simp [g, Set.indicator_of_mem hy, f₀]
  have hint_swap : ∫ y, poissonSolution K π S f ϑ y ∂(K (ϑ, x)) =
      ∑' m : ℕ, ∫ y, g m y ∂(K (ϑ, x)) := by
    rw [integral_congr_ae hU_ae]
    exact integral_tsum (fun m ↦ (hg_meas m).aestronglyMeasurable)
      (tsum_lintegral_enorm_ne_top_of_geom (K (ϑ, x)) (by positivity) hε
        ((hdoeb ϑ).eps_le_one ⟨x, hx⟩) hg_bdd)
  have hterm : ∀ m : ℕ, ∫ y, g m y ∂(K (ϑ, x)) =
      ∫ w, f₀ w ∂(paramKernelPow K (m + 1) (ϑ, x)) := fun m ↦ by
    have h1 : (fun y ↦ g m y) =ᵐ[K (ϑ, x)] fun y ↦ ∫ w, f₀ w ∂((sliceKernel K ϑ ^ m) y) :=
      hstay_ae.mono fun y hy ↦ by simp [g, Set.indicator_of_mem hy, paramKernelPow_apply]
    rw [integral_congr_ae h1, ← sliceKernel_apply K ϑ x]
    have hpow : (sliceKernel K ϑ ^ m) ∘ₖ sliceKernel K ϑ = sliceKernel K ϑ ^ (m + 1) := by
      conv_lhs => rhs; rw [← pow_one (sliceKernel K ϑ)]
      rw [← Kernel.pow_add]
    have hint_f₀ : Integrable f₀ (((sliceKernel K ϑ ^ m) ∘ₖ sliceKernel K ϑ) x) :=
      integrable_of_abs_le (hf.sub_const _).aestronglyMeasurable (abs_sub_integral_le (π := π) hC)
    rw [← Kernel.integral_comp hint_f₀, hpow, paramKernelPow_apply]
  have h0 : ∫ w, f₀ w ∂(paramKernelPow K 0 (ϑ, x)) = f₀ x := by
    rw [paramKernelPow_apply, pow_zero, Kernel.one_def, Kernel.id_apply]
    exact integral_dirac' f₀ x (hf.sub_const _).stronglyMeasurable
  rw [hint_swap]; simp_rw [hterm]
  rw [poissonSolution_apply_of_mem hx,
    (summable_poisson_terms hS hstay hε hπS hinv hdoeb hf hC ϑ hx).tsum_eq_zero_add, h0]
  dsimp only [f₀]; ring

/-- **Zero stationary mean of the Poisson solution**: `∫ x, U_ϑ(x) ∂π = 0`. -/
theorem integral_poissonSolution_eq_zero {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} (hS : MeasurableSet S) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπS : π Sᶜ = 0)
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    (hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π)
    {f : E → ℝ} (hf : Measurable f) {C_f : ℝ} (hC : ∀ x, |f x| ≤ C_f)
    (ϑ : Θ) : ∫ x, poissonSolution K π S f ϑ x ∂π = 0 := by
  obtain ⟨x₀, hx₀⟩ := smallSet_nonempty_of_measure_compl_zero hπS
  have hC0 : 0 ≤ C_f := (abs_nonneg (f x₀)).trans (hC x₀)
  let f₀ : E → ℝ := fun y ↦ f y - ∫ z, f z ∂π
  let g : ℕ → E → ℝ := fun m ↦ S.indicator fun x ↦ ∫ y, f₀ y ∂(paramKernelPow K m (ϑ, x))
  obtain ⟨hg_meas, hg_bdd⟩ := poissonTerm_meas_bdd hS hstay hπS hinv hdoeb hf hC ϑ
  have hπ_ae : ∀ᵐ x ∂π, x ∈ S := by rwa [ae_iff]
  have hU_ae : poissonSolution K π S f ϑ =ᵐ[π] fun x ↦ ∑' m, g m x :=
    hπ_ae.mono fun x hx ↦ by
      rw [poissonSolution_apply_of_mem hx]
      exact tsum_congr fun m ↦ by simp [g, Set.indicator_of_mem hx, f₀]
  rw [integral_congr_ae hU_ae, integral_tsum (fun m ↦ (hg_meas m).aestronglyMeasurable)
    (tsum_lintegral_enorm_ne_top_of_geom π (by positivity) hε
      ((hdoeb ϑ).eps_le_one ⟨x₀, hx₀⟩) hg_bdd)]
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  have h1 : (fun x ↦ g m x) =ᵐ[π] fun x ↦ ∫ y, f₀ y ∂((sliceKernel K ϑ ^ m) x) :=
    hπ_ae.mono fun x hx ↦ by simp [g, Set.indicator_of_mem hx, paramKernelPow_apply]
  have hint_f₀ : Integrable f₀ (((sliceKernel K ϑ ^ m : Kernel E E) ∘ₘ π)) :=
    integrable_of_abs_le (hf.sub_const _).aestronglyMeasurable (abs_sub_integral_le hC)
  rw [integral_congr_ae h1, ← Measure.integral_bind (sliceKernel K ϑ ^ m).aemeasurable hint_f₀]
  change ∫ y, f₀ y ∂((sliceKernel K ϑ ^ m : Kernel E E) ∘ₘ π) = 0
  rw [((hinv ϑ).pow m).def]; exact integral_sub_integral_eq_zero hf hC

/-- **Total-variation Lipschitz sensitivity of the Poisson solution**: for any `ϑ₁, ϑ₂ : Θ`,
`x ∈ S`, and uniform one-step total-variation bound `∀ y ∈ S, tvDist (K (ϑ₁, y)) (K (ϑ₂, y)) ≤ D`,
`|U_{ϑ₁}(x) - U_{ϑ₂}(x)| ≤ (8 * C_f / ε^2) * D`. -/
theorem abs_poissonSolution_sub_le {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {S : Set E} (hS : MeasurableSet S) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) {π : Measure E} [IsProbabilityMeasure π] (hπS : π Sᶜ = 0)
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    (hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π)
    {f : E → ℝ} (hf : Measurable f) {C_f : ℝ} (hC : ∀ x, |f x| ≤ C_f)
    (ϑ₁ ϑ₂ : Θ) {x : E} (hx : x ∈ S) {D : ℝ}
    (hD : ∀ y ∈ S, tvDist (K (ϑ₁, y)) (K (ϑ₂, y)) ≤ D) :
    |poissonSolution K π S f ϑ₁ x - poissonSolution K π S f ϑ₂ x| ≤ (8 * C_f / ε ^ 2) * D := by
  have hC0 : 0 ≤ C_f := (abs_nonneg (f x)).trans (hC x)
  have hD0 : 0 ≤ D := tvDist_nonneg.trans (hD x hx)
  have hε1 : 0 ≤ 1 - ε := sub_nonneg.mpr ((hdoeb ϑ₁).eps_le_one ⟨x, hx⟩)
  let U₁ : E → ℝ := poissonSolution K π S f ϑ₁
  let U₂ : E → ℝ := poissonSolution K π S f ϑ₂
  let f₀ : E → ℝ := fun y ↦ f y - ∫ z, f z ∂π
  have hU₂_sm : StronglyMeasurable U₂ :=
    (stronglyMeasurable_uncurry_poissonSolution hS hf).comp_measurable measurable_prodMk_left
  have hU₂_bdd : ∀ y, |U₂ y| ≤ 4 * C_f / ε :=
    abs_poissonSolution_le hS hstay hε hπS hinv hdoeb hf hC ϑ₂
  have hU₂_int : ∀ (μ : Measure E) [IsProbabilityMeasure μ], Integrable U₂ μ := fun μ _ ↦
    integrable_of_abs_le hU₂_sm.aestronglyMeasurable hU₂_bdd
  let h : E → ℝ := S.indicator fun y ↦ (∫ w, U₂ w ∂(K (ϑ₂, y))) - (∫ w, U₂ w ∂(K (ϑ₁, y)))
  have hh_meas : Measurable h := by
    have heq : (fun y ↦ (∫ w, U₂ w ∂(K (ϑ₂, y))) - (∫ w, U₂ w ∂(K (ϑ₁, y)))) =
        fun y ↦ (∫ w, U₂ w ∂(sliceKernel K ϑ₂ y)) - (∫ w, U₂ w ∂(sliceKernel K ϑ₁ y)) := by
      ext y; simp [sliceKernel_apply]
    dsimp only [h]; rw [heq]
    exact (hU₂_sm.integral_kernel.sub hU₂_sm.integral_kernel).measurable.indicator hS
  have hh_bdd : ∀ y, |h y| ≤ (4 * C_f / ε) * D := fun y ↦ by
    dsimp only [h]
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      have htv := abs_integral_sub_integral_le_mul_tvDist hU₂_sm.measurable hU₂_bdd
        (α := K (ϑ₂, y)) (β := K (ϑ₁, y))
      rw [tvDist_comm] at htv
      exact htv.trans (mul_le_mul_of_nonneg_left (hD y hy) (by positivity))
    · rw [Set.indicator_of_notMem hy, abs_zero]; positivity
  have hh_int_π : ∫ y, h y ∂π = 0 := by
    have h1 : h =ᵐ[π] fun y ↦ (∫ w, U₂ w ∂(sliceKernel K ϑ₂ y)) -
        (∫ w, U₂ w ∂(sliceKernel K ϑ₁ y)) :=
      (ae_iff.mpr hπS).mono fun y hy ↦ by simp [h, Set.indicator_of_mem hy, sliceKernel_apply]
    have hint : ∀ ϑ, Integrable (fun y ↦ ∫ w, U₂ w ∂(sliceKernel K ϑ y)) π := fun ϑ ↦
      integrable_of_abs_le hU₂_sm.integral_kernel.aestronglyMeasurable
        (fun y ↦ abs_integral_le_of_abs_le hU₂_bdd)
    rw [integral_congr_ae h1, integral_sub (hint ϑ₂) (hint ϑ₁),
      ← Measure.integral_bind (sliceKernel K ϑ₂).aemeasurable
        (by rw [(hinv ϑ₂).def]; exact hU₂_int π),
      ← Measure.integral_bind (sliceKernel K ϑ₁).aemeasurable
        (by rw [(hinv ϑ₁).def]; exact hU₂_int π)]
    change (∫ w, U₂ w ∂(sliceKernel K ϑ₂ ∘ₘ π)) - ∫ w, U₂ w ∂(sliceKernel K ϑ₁ ∘ₘ π) = 0
    rw [(hinv ϑ₂).def, (hinv ϑ₁).def, sub_self]
  have htel : ∀ m : ℕ,
      (∫ y, f₀ y ∂(paramKernelPow K m (ϑ₁, x))) + (∫ y, h y ∂((sliceKernel K ϑ₁ ^ m) x)) =
      (∫ y, U₂ y ∂((sliceKernel K ϑ₁ ^ m) x)) - (∫ y, U₂ y ∂((sliceKernel K ϑ₁ ^ (m + 1)) x)) :=
    fun m ↦ by
      rw [paramKernelPow_apply]
      have hae : ∀ᵐ y ∂((sliceKernel K ϑ₁ ^ m) x), y ∈ S :=
        ae_iff.mpr (pow_sliceKernel_apply_compl_eq_zero hS hstay ϑ₁ m hx)
      have heq_ae : (fun y ↦ f₀ y + h y) =ᵐ[(sliceKernel K ϑ₁ ^ m) x]
          fun y ↦ U₂ y - ∫ w, U₂ w ∂(sliceKernel K ϑ₁ y) := hae.mono fun y hy ↦ by
        have hP2 := poissonSolution_eq_add_kernel hS hstay hε hπS hinv hdoeb hf hC ϑ₂ hy
        dsimp only [f₀, h, U₂]; rw [Set.indicator_of_mem hy, sliceKernel_apply]; linarith
      have hint_f₀ := integrable_of_abs_le (μ := (sliceKernel K ϑ₁ ^ m) x)
        (hf.sub_const _).aestronglyMeasurable (abs_sub_integral_le (π := π) hC)
      have hint_h := integrable_of_abs_le (μ := (sliceKernel K ϑ₁ ^ m) x)
        hh_meas.aestronglyMeasurable hh_bdd
      have hint_K1U2 : Integrable (fun y ↦ ∫ w, U₂ w ∂(sliceKernel K ϑ₁ y))
          ((sliceKernel K ϑ₁ ^ m) x) := integrable_of_abs_le
        hU₂_sm.integral_kernel.aestronglyMeasurable (fun y ↦ abs_integral_le_of_abs_le hU₂_bdd)
      rw [← integral_add hint_f₀ hint_h, integral_congr_ae heq_ae,
        integral_sub (hU₂_int _) hint_K1U2]
      have hcomp : ∫ y, (∫ w, U₂ w ∂(sliceKernel K ϑ₁ y)) ∂((sliceKernel K ϑ₁ ^ m) x) =
          ∫ w, U₂ w ∂((sliceKernel K ϑ₁ ^ (m + 1)) x) := by
        rw [Nat.add_comm m 1, Kernel.pow_add _ 1 m, pow_one]
        exact (Kernel.integral_comp (κ := sliceKernel K ϑ₁ ^ m) (η := sliceKernel K ϑ₁)
          (hU₂_int _)).symm
      rw [hcomp]
  have hsum_range : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, ∫ y, f₀ y ∂(paramKernelPow K m (ϑ₁, x))) +
        (∑ m ∈ Finset.range M, ∫ y, h y ∂((sliceKernel K ϑ₁ ^ m) x)) =
      U₂ x - ∫ y, U₂ y ∂((sliceKernel K ϑ₁ ^ M) x) := fun M ↦ by
    have h0 : ∫ y, U₂ y ∂((sliceKernel K ϑ₁ ^ 0) x) = U₂ x := by
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]; exact integral_dirac' U₂ x hU₂_sm
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ ↦ htel m,
      Finset.sum_range_sub' (fun m ↦ ∫ y, U₂ y ∂((sliceKernel K ϑ₁ ^ m) x)) M, h0]
  have hh_bound_m : ∀ m : ℕ,
      |∫ y, h y ∂((sliceKernel K ϑ₁ ^ m) x)| ≤ (8 * C_f / ε * D) * (1 - ε) ^ m := fun m ↦ by
    have h1 := abs_integral_sub_integral_le_mul_tvDist
      (α := (sliceKernel K ϑ₁ ^ m) x) (β := π) hh_meas hh_bdd
    rw [hh_int_π, sub_zero] at h1
    have h2 := tvDist_pow_sliceKernel_invariant_le hS hstay hπS hinv hdoeb ϑ₁ m hx
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have hh_summable : Summable (fun m : ℕ ↦ ∫ y, h y ∂((sliceKernel K ϑ₁ ^ m) x)) :=
    Summable.of_norm_bounded (summable_geom_sub_eps hε hπS (hdoeb ϑ₁) (8 * C_f / ε * D))
      (fun m ↦ by simpa [Real.norm_eq_abs] using hh_bound_m m)
  have hU₂_tail_zero : Tendsto (fun M : ℕ ↦ ∫ y, U₂ y ∂((sliceKernel K ϑ₁ ^ M) x))
      atTop (𝓝 0) := by
    have hle : ∀ M : ℕ,
        |∫ y, U₂ y ∂((sliceKernel K ϑ₁ ^ M) x)| ≤ (8 * C_f / ε) * (1 - ε) ^ M := fun M ↦ by
      have h1 := abs_integral_sub_integral_le_mul_tvDist
        (α := (sliceKernel K ϑ₁ ^ M) x) (β := π) hU₂_sm.measurable hU₂_bdd
      rw [integral_poissonSolution_eq_zero hS hstay hε hπS hinv hdoeb hf hC ϑ₂, sub_zero] at h1
      have h2 := tvDist_pow_sliceKernel_invariant_le hS hstay hπS hinv hdoeb ϑ₁ M hx
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
    exact squeeze_zero_norm (fun M ↦ by simpa [Real.norm_eq_abs] using hle M) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε1 (sub_lt_self 1 hε)).const_mul
        (8 * C_f / ε))
  have hlim_lhs : Tendsto (fun M : ℕ ↦
      (∑ m ∈ Finset.range M, ∫ y, f₀ y ∂(paramKernelPow K m (ϑ₁, x))) +
        ∑ m ∈ Finset.range M, ∫ y, h y ∂((sliceKernel K ϑ₁ ^ m) x))
      atTop (𝓝 (U₁ x + ∑' m : ℕ, ∫ y, h y ∂((sliceKernel K ϑ₁ ^ m) x))) := by
    have h1 :=
      (summable_poisson_terms hS hstay hε hπS hinv hdoeb hf hC ϑ₁ hx).hasSum.tendsto_sum_nat
    simpa only [U₁, poissonSolution_apply_of_mem hx] using h1.add hh_summable.hasSum.tendsto_sum_nat
  have heq_lim := tendsto_nhds_unique (hlim_lhs.congr hsum_range)
    (by simpa using tendsto_const_nhds.sub hU₂_tail_zero :
      Tendsto (fun M : ℕ ↦ U₂ x - ∫ y, U₂ y ∂((sliceKernel K ϑ₁ ^ M) x)) atTop (𝓝 (U₂ x)))
  have hdiff_eq : U₁ x - U₂ x = - ∑' m : ℕ, ∫ y, h y ∂((sliceKernel K ϑ₁ ^ m) x) := by linarith
  have htsum_geom : ∑' m : ℕ, (8 * C_f / ε * D) * (1 - ε) ^ m = (8 * C_f / ε ^ 2) * D := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hε1 (sub_lt_self 1 hε),
      show (1 : ℝ) - (1 - ε) = ε by ring]
    field_simp [hε.ne']
  rw [hdiff_eq, abs_neg]
  exact (norm_tsum_le_tsum_norm hh_summable.norm).trans
    ((hh_summable.norm.tsum_le_tsum hh_bound_m
      (summable_geom_sub_eps hε hπS (hdoeb ϑ₁) (8 * C_f / ε * D))).trans_eq htsum_geom)

end PoissonSolution

/-! ### Adaptive Conditional Expectation, Kronecker's Lemma, and Main SLLN -/

section AdaptiveSLLN

variable {Ω Θ E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Θ] [MeasurableSpace E]

/-- **Adaptive one-step conditional expectation identity**: if `X` and `Θ_proc` are `ℱ`-adapted
and the one-step conditional probabilities of `X (k + 1)` given `ℱ k` are given by
`K (Θ_proc k ω, X k ω)`, then for every bounded measurable `g : Θ × E → ℝ`,
`P[fun ω ↦ g (Θ_proc k ω, X (k + 1) ω) | ℱ k] =ᵐ[P] fun ω ↦ ∫ y, g (Θ_proc k ω, y) ∂K(...)`.
-/
theorem condExp_uncurry_ae_eq_integral_kernel
    {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (hX_meas : ∀ k, Measurable[ℱ k] (X k))
    {Θ_proc : ℕ → Ω → Θ} (hΘ_meas : ∀ k, Measurable[ℱ k] (Θ_proc k))
    (hstep : ∀ k ⦃A : Set E⦄, MeasurableSet A →
      P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (K (Θ_proc k ω, X k ω)).real A)
    (k : ℕ) {g : Θ × E → ℝ} (hg : Measurable g) {C_g : ℝ} (hg_bdd : ∀ p, |g p| ≤ C_g) :
    P[fun ω ↦ g (Θ_proc k ω, X (k + 1) ω) | ℱ k] =ᵐ[P]
      fun ω ↦ ∫ y, g (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω)) := by
  classical
  let Q : Kernel (Θ × E) (Θ × E) := (Kernel.deterministic Prod.fst measurable_fst) ×ₖ K
  have hRHS_sm : ∀ (φ : Θ × E → ℝ), Measurable φ →
      StronglyMeasurable[ℱ k] (fun ω ↦ ∫ y, φ (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) :=
    fun φ hφ ↦ by
      have heq : (fun ω ↦ ∫ y, φ (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) =
          fun ω ↦ ∫ z, φ z ∂(Q (Θ_proc k ω, X k ω)) := by
        ext ω; dsimp only [Q]
        rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
        exact (integral_map measurable_prodMk_left.aemeasurable hφ.aestronglyMeasurable).symm
      rw [heq]
      exact hφ.stronglyMeasurable.integral_kernel.comp_measurable ((hΘ_meas k).prodMk (hX_meas k))
  have hpair_meas : Measurable (fun ω ↦ (Θ_proc k ω, X (k + 1) ω)) :=
    ((hΘ_meas k).mono (ℱ.le k) le_rfl).prodMk ((hX_meas (k + 1)).mono (ℱ.le (k + 1)) le_rfl)
  have hLHS_int : ∀ (φ : Θ × E → ℝ), Measurable φ → ∀ C_φ, (∀ q, |φ q| ≤ C_φ) →
      Integrable (fun ω ↦ φ (Θ_proc k ω, X (k + 1) ω)) P := fun φ hφ _ hφ_bdd ↦
    integrable_of_abs_le (hφ.comp hpair_meas).aestronglyMeasurable fun ω ↦ hφ_bdd _
  have hRHS_int : ∀ (φ : Θ × E → ℝ), Measurable φ → ∀ C_φ, (∀ q, |φ q| ≤ C_φ) →
      Integrable (fun ω ↦ ∫ y, φ (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) P :=
    fun φ hφ _ hφ_bdd ↦ integrable_of_abs_le ((hRHS_sm φ hφ).mono (ℱ.le k)).aestronglyMeasurable
      fun ω ↦ abs_integral_le_of_abs_le fun y ↦ hφ_bdd _
  have hset_ind : ∀ (C : Set (Θ × E)), MeasurableSet C →
      ∀ (F : Set Ω), MeasurableSet[ℱ k] F →
        ∫ ω in F, (∫ y, C.indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, y)
          ∂(K (Θ_proc k ω, X k ω))) ∂P =
          ∫ ω in F, C.indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, X (k + 1) ω) ∂P := by
    intro C hC
    induction C, hC using MeasurableSpace.induction_on_inter
        generateFrom_prod.symm isPiSystem_prod with
    | empty => intro F _; simp
    | basic S hS =>
      rcases hS with ⟨B, hB, A, hA, rfl⟩
      intro F hF
      let F' : Set Ω := F ∩ (Θ_proc k ⁻¹' B)
      have hF' : MeasurableSet[ℱ k] F' := hF.inter (hB.preimage (hΘ_meas k))
      have hLHS_eq : (fun ω ↦ (B ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, X (k + 1) ω)) =
          (Θ_proc k ⁻¹' B).indicator (A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1)) := by
        ext ω; by_cases h1 : Θ_proc k ω ∈ B <;> by_cases h2 : X (k + 1) ω ∈ A <;> simp [h1, h2]
      have hRHS_eq : ∀ ω, (∫ y, (B ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, y)
            ∂(K (Θ_proc k ω, X k ω))) =
          (Θ_proc k ⁻¹' B).indicator (fun ω' ↦ (K (Θ_proc k ω', X k ω')).real A) ω := fun ω ↦ by
        by_cases h1 : Θ_proc k ω ∈ B
        · have hind : (fun y ↦ (B ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, y)) =
              A.indicator (fun _ ↦ (1 : ℝ)) := by ext y; by_cases h2 : y ∈ A <;> simp [h1, h2]
          rw [Set.indicator_of_mem (Set.mem_preimage.mpr h1), hind]; exact integral_indicator_one hA
        · have h0 : (fun y ↦ (B ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, y)) = 0 := by
            ext y; simp [h1]
          rw [Set.indicator_of_notMem (show ω ∉ Θ_proc k ⁻¹' B from h1), h0]; simp
      simp_rw [hRHS_eq]
      rw [hLHS_eq, setIntegral_indicator (ℱ.le k _ (hB.preimage (hΘ_meas k))),
        setIntegral_indicator (ℱ.le k _ (hB.preimage (hΘ_meas k)))]
      have hint_A : Integrable (A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1)) P :=
        integrable_of_abs_le (μ := P) (C := 1) ((measurable_const.indicator hA).comp
          ((hX_meas (k + 1)).mono (ℱ.le (k + 1)) le_rfl)).aestronglyMeasurable
          fun ω ↦ by rw [Function.comp_apply, Set.indicator_apply]; split_ifs <;> norm_num
      rw [← setIntegral_condExp (ℱ.le k) hint_A hF']
      exact setIntegral_congr_ae (ℱ.le k _ hF') ((hstep k hA).mono fun ω hω _ ↦ hω.symm)
    | compl t ht ih =>
      intro F hF
      have ht_ind_bdd : ∀ q, |t.indicator (fun _ ↦ (1 : ℝ)) q| ≤ 1 := fun q ↦ by
        rw [Set.indicator_apply]; split_ifs <;> norm_num
      have hcompl_eq : ∀ q, tᶜ.indicator (fun _ ↦ (1 : ℝ)) q =
          1 - t.indicator (fun _ ↦ (1 : ℝ)) q := fun q ↦ by by_cases hq : q ∈ t <;> simp [hq]
      have hRHS_sub : ∀ ω, (∫ y, tᶜ.indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, y)
            ∂(K (Θ_proc k ω, X k ω))) =
          1 - ∫ y, t.indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, y)
            ∂(K (Θ_proc k ω, X k ω)) := fun ω ↦ by
        simp_rw [hcompl_eq]
        have hint_t : Integrable (fun y ↦ t.indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, y))
            (K (Θ_proc k ω, X k ω)) := integrable_of_abs_le
          ((measurable_const.indicator ht).comp measurable_prodMk_left).aestronglyMeasurable
          fun y ↦ ht_ind_bdd _
        rw [integral_sub (integrable_const _) hint_t, integral_const, probReal_univ, smul_eq_mul,
          one_mul]
      simp_rw [hRHS_sub]
      rw [integral_sub (integrable_const _)
        (hRHS_int _ (measurable_const.indicator ht) 1 ht_ind_bdd).restrict]
      have hLHS_sub : (fun ω ↦ tᶜ.indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, X (k + 1) ω)) =
          fun ω ↦ 1 - t.indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, X (k + 1) ω) :=
        funext fun ω ↦ hcompl_eq _
      rw [hLHS_sub, integral_sub (integrable_const _)
        (hLHS_int _ (measurable_const.indicator ht) 1 ht_ind_bdd).restrict, ih F hF]
    | iUnion f hf_disj hf_meas ih =>
      intro F hF
      let S_n : ℕ → Θ × E → ℝ :=
        fun N p ↦ ∑ i ∈ Finset.range N, (f i).indicator (fun _ ↦ (1 : ℝ)) p
      have hSn_meas : ∀ N, Measurable (S_n N) := fun N ↦
        Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hf_meas i)
      have hdisj : ∀ {i₀ i p}, p ∈ f i₀ → i ≠ i₀ →
          (f i).indicator (fun _ ↦ (1 : ℝ)) p = 0 := fun hpi₀ hne ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hf_disj hne.symm) hpi₀) _
      have hSn_bdd : ∀ N p, |S_n N p| ≤ 1 := fun N p ↦ by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)]
        by_cases hp : ∃ i ∈ Finset.range N, p ∈ f i
        · obtain ⟨i₀, hi₀, hpi₀⟩ := hp; dsimp only [S_n]
          rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ hdisj hpi₀ hj) (fun h ↦ absurd hi₀ h)]
          simp [hpi₀]
        · push Not at hp; dsimp only [S_n]
          rw [Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hp i hi) _]; exact zero_le_one
      have hSn_lim : ∀ p, Tendsto (fun N ↦ S_n N p) atTop
          (𝓝 ((⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) p)) := fun p ↦ by
        by_cases hp : p ∈ ⋃ i, f i
        · obtain ⟨i₀, hpi₀⟩ := Set.mem_iUnion.mp hp; rw [Set.indicator_of_mem hp]
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i₀ + 1, fun N hN ↦ ?_⟩)
          dsimp only [S_n]
          rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ hdisj hpi₀ hj)
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
          simp [hpi₀]
        · rw [Set.indicator_of_notMem hp]
          have hp' : ∀ i, p ∉ f i := fun i hi ↦ hp (Set.mem_iUnion.mpr ⟨i, hi⟩)
          exact tendsto_const_nhds.congr fun N ↦
            (Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hp' i) _).symm
      have hSn_eq : ∀ N,
          ∫ ω in F, (∫ y, S_n N (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) ∂P =
            ∫ ω in F, S_n N (Θ_proc k ω, X (k + 1) ω) ∂P := fun N ↦ by
        have hind_bdd : ∀ i q, |(f i).indicator (fun _ ↦ (1 : ℝ)) q| ≤ 1 := fun i q ↦ by
          rw [Set.indicator_apply]; split_ifs <;> norm_num
        have hswap_R : ∀ ω, ∫ y, S_n N (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω)) =
            ∑ i ∈ Finset.range N, ∫ y, (f i).indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, y)
              ∂(K (Θ_proc k ω, X k ω)) := fun ω ↦ integral_finsetSum _ fun i _ ↦
          integrable_of_abs_le ((measurable_const.indicator (hf_meas i)).comp
            measurable_prodMk_left).aestronglyMeasurable fun y ↦ hind_bdd i _
        simp_rw [hswap_R]
        rw [integral_finsetSum _ fun i _ ↦
          (hRHS_int _ (measurable_const.indicator (hf_meas i)) 1 (hind_bdd i)).restrict]
        have hswap_L : (fun ω ↦ S_n N (Θ_proc k ω, X (k + 1) ω)) = fun ω ↦
            ∑ i ∈ Finset.range N, (f i).indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, X (k + 1) ω) :=
          rfl
        rw [hswap_L, integral_finsetSum _ fun i _ ↦
          (hLHS_int _ (measurable_const.indicator (hf_meas i)) 1 (hind_bdd i)).restrict]
        exact Finset.sum_congr rfl fun i _ ↦ ih i F hF
      have hDCT_R : Tendsto (fun N ↦
          ∫ ω in F, (∫ y, S_n N (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) ∂P) atTop
          (𝓝 (∫ ω in F, (∫ y, (⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, y)
            ∂(K (Θ_proc k ω, X k ω))) ∂P)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun N ↦ (((hRHS_sm _ (hSn_meas N)).mono (ℱ.le k)).aestronglyMeasurable).restrict)
          (integrable_const _) (fun N ↦ ae_of_all _ fun ω ↦ by
            simpa [Real.norm_eq_abs] using abs_integral_le_of_abs_le fun y ↦ hSn_bdd N _)
          (ae_of_all _ fun ω ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun N ↦ ((hSn_meas N).comp measurable_prodMk_left).aestronglyMeasurable)
            (integrable_const _) (fun N ↦ ae_of_all _ fun y ↦ by
              simpa [Real.norm_eq_abs] using hSn_bdd N _)
            (ae_of_all _ fun y ↦ hSn_lim _))
      have hDCT_L : Tendsto (fun N ↦ ∫ ω in F, S_n N (Θ_proc k ω, X (k + 1) ω) ∂P) atTop
          (𝓝 (∫ ω in F, (⋃ i, f i).indicator (fun _ ↦ (1 : ℝ)) (Θ_proc k ω, X (k + 1) ω) ∂P)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun N ↦ ((hSn_meas N).comp hpair_meas).aestronglyMeasurable.restrict)
          (integrable_const _) (fun N ↦ ae_of_all _ fun ω ↦ by
            simpa [Real.norm_eq_abs] using hSn_bdd N _)
          (ae_of_all _ fun ω ↦ hSn_lim _)
      exact tendsto_nhds_unique (hDCT_R.congr hSn_eq) hDCT_L
  have hset_sf : ∀ (s : SimpleFunc (Θ × E) ℝ) (F : Set Ω), MeasurableSet[ℱ k] F →
      ∫ ω in F, (∫ y, s (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) ∂P =
        ∫ ω in F, s (Θ_proc k ω, X (k + 1) ω) ∂P := fun s ↦ by
    induction s using SimpleFunc.induction with
    | @const c S hS =>
      intro F hF
      have hpc : (SimpleFunc.piecewise S hS (SimpleFunc.const _ c) (SimpleFunc.const _ 0) :
          Θ × E → ℝ) = fun p ↦ c * S.indicator (fun _ ↦ (1 : ℝ)) p := by
        ext p; by_cases hp : p ∈ S <;> simp [SimpleFunc.piecewise_apply, hp]
      simp_rw [hpc, integral_const_mul]; rw [hset_ind S hS F hF]
    | add hdisj ih1 ih2 =>
      intro F hF; rename_i s₁ s₂
      obtain ⟨C₁, hC₁⟩ := SimpleFunc.exists_forall_norm_le s₁
      obtain ⟨C₂, hC₂⟩ := SimpleFunc.exists_forall_norm_le s₂
      have hbd : ∀ (s : SimpleFunc (Θ × E) ℝ) C, (∀ q, ‖s q‖ ≤ C) → ∀ q, |s q| ≤ C :=
        fun s C h q ↦ by simpa [Real.norm_eq_abs] using h q
      have hs_int : ∀ (s : SimpleFunc (Θ × E) ℝ) C, (∀ q, ‖s q‖ ≤ C) → ∀ ω,
          Integrable (fun y ↦ s (Θ_proc k ω, y)) (K (Θ_proc k ω, X k ω)) := fun s C hC ω ↦
        integrable_of_abs_le (s.measurable.comp measurable_prodMk_left).aestronglyMeasurable
          fun y ↦ hbd s C hC _
      simp only [FunLike.coe_add, Pi.add_apply]
      have hrw : ∀ ω, ∫ y, (s₁ (Θ_proc k ω, y) + s₂ (Θ_proc k ω, y)) ∂(K (Θ_proc k ω, X k ω)) =
          (∫ y, s₁ (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) +
            ∫ y, s₂ (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω)) := fun ω ↦
        integral_add (hs_int s₁ C₁ hC₁ ω) (hs_int s₂ C₂ hC₂ ω)
      simp_rw [hrw]
      rw [integral_add (hRHS_int s₁ s₁.measurable C₁ (hbd s₁ C₁ hC₁)).restrict
          (hRHS_int s₂ s₂.measurable C₂ (hbd s₂ C₂ hC₂)).restrict,
        integral_add (hLHS_int s₁ s₁.measurable C₁ (hbd s₁ C₁ hC₁)).restrict
          (hLHS_int s₂ s₂.measurable C₂ (hbd s₂ C₂ hC₂)).restrict, ih1 F hF, ih2 F hF]
  have hset_g : ∀ (F : Set Ω), MeasurableSet[ℱ k] F →
      ∫ ω in F, (∫ y, g (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) ∂P =
        ∫ ω in F, g (Θ_proc k ω, X (k + 1) ω) ∂P := fun F hF ↦ by
    let s : ℕ → SimpleFunc (Θ × E) ℝ := SimpleFunc.approxOn g hg Set.univ 0 (Set.mem_univ 0)
    have hs_bdd : ∀ n p, ‖s n p‖ ≤ 2 * C_g := fun n p ↦ by
      have h1 := SimpleFunc.norm_approxOn_zero_le hg (Set.mem_univ (0 : ℝ)) p n
      have h2 : ‖g p‖ ≤ C_g := by simpa [Real.norm_eq_abs] using hg_bdd p
      linarith
    have hs_lim : ∀ p, Tendsto (fun n ↦ s n p) atTop (𝓝 (g p)) := fun p ↦
      SimpleFunc.tendsto_approxOn hg (Set.mem_univ (0 : ℝ)) (by simp)
    have hDCT_R : Tendsto (fun n ↦
        ∫ ω in F, (∫ y, s n (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) ∂P) atTop
        (𝓝 (∫ ω in F, (∫ y, g (Θ_proc k ω, y) ∂(K (Θ_proc k ω, X k ω))) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C_g)
        (fun n ↦ (((hRHS_sm (s n) (s n).measurable).mono (ℱ.le k)).aestronglyMeasurable).restrict)
        (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_integral_le_of_abs_le fun y ↦ by
            simpa [Real.norm_eq_abs] using hs_bdd n _)
        (ae_of_all _ fun ω ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C_g)
          (fun n ↦ ((s n).measurable.comp measurable_prodMk_left).aestronglyMeasurable)
          (integrable_const _) (fun n ↦ ae_of_all _ fun y ↦ hs_bdd n _)
          (ae_of_all _ fun y ↦ hs_lim _))
    have hDCT_L : Tendsto (fun n ↦ ∫ ω in F, s n (Θ_proc k ω, X (k + 1) ω) ∂P) atTop
        (𝓝 (∫ ω in F, g (Θ_proc k ω, X (k + 1) ω) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C_g)
        (fun n ↦ ((s n).measurable.comp hpair_meas).aestronglyMeasurable.restrict)
        (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ hs_bdd n _)
        (ae_of_all _ fun ω ↦ hs_lim _)
    exact tendsto_nhds_unique (hDCT_R.congr fun n ↦ hset_sf (s n) F hF) hDCT_L
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (hLHS_int g hg C_g hg_bdd)
    (fun F _ _ ↦ (hRHS_int g hg C_g hg_bdd).integrableOn)
    (fun F hF _ ↦ hset_g F hF) (hRHS_sm g hg).aestronglyMeasurable).symm

private lemma tendsto_inv_mul_sum_Icc_zero_of_summable_div_succ {d : ℕ → ℝ}
    (hd_nn : ∀ k, 0 ≤ d k) (hd_sum : Summable (fun k : ℕ ↦ d k / ((k : ℝ) + 1))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, d k) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hb1 : 0 < b 1 := by norm_num [b]
  have hb_mono : MonotoneOn b (Set.Ici 1) := fun i _ j _ hij ↦ Nat.cast_le.mpr hij
  have hsum_k : Summable (fun k : ℕ ↦ d k / b k) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (hd_nn (k + 1)) (by dsimp only [b]; positivity))
      (fun k ↦ ?_) (((summable_nat_add_iff 1).mpr hd_sum).mul_left 2)
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp only [b]; push_cast
    rw [← mul_div_assoc, div_le_div_iff₀ hk1 (by linarith)]
    nlinarith [hd_nn (k + 1)]
  exact Real.tendsto_inv_mul_sum_Icc_one_zero_of_summable_div hb1 hb_mono
    tendsto_natCast_atTop_atTop hsum_k

/-- **Adaptive Markov Chain Strong Law of Large Numbers (Fort–Moulines–Priouret)**:
for an adapted chain `(X_k, Θ_k)` whose conditional laws `K(Θ_k, X_k)` leave `S` invariant, share
an invariant probability measure `π` supported on `S`, satisfy uniform small-set Doeblin
minorization on `S` with `ε > 0`, and satisfy `∑_k D_k / (k + 1) < ∞` almost surely where
`D_k ≥ sup_{y ∈ S} tvDist(K(Θ_{k+1}, y), K(Θ_k, y))`, the Cesàro averages
`n⁻¹ * ∑_{k=1}^n f(X_k)` converge almost surely to `∫ f dπ` for every bounded measurable `f`. -/
theorem ae_tendsto_cesaro_adaptiveMarkov
    {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {π : Measure E} [IsProbabilityMeasure π] {S : Set E} (hS : MeasurableSet S)
    (hπS : π Sᶜ = 0) (hstay : ∀ ϑ x, x ∈ S → K (ϑ, x) Sᶜ = 0)
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    {ε : ℝ} (hε : 0 < ε)
    (hdoeb : ∀ ϑ, IsSmallSetDoeblinMinorized (sliceKernel K ϑ) S ε π)
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (hX_meas : ∀ k, Measurable[ℱ k] (X k))
    {Θ_proc : ℕ → Ω → Θ} (hΘ_meas : ∀ k, Measurable[ℱ k] (Θ_proc k))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω ∈ S)
    (hstep : ∀ k ⦃A : Set E⦄, MeasurableSet A →
      P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (K (Θ_proc k ω, X k ω)).real A)
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ k ω, 0 ≤ D k ω)
    (hD_bound : ∀ᵐ ω ∂P, ∀ k, ∀ y ∈ S,
      tvDist (K (Θ_proc (k + 1) ω, y)) (K (Θ_proc k ω, y)) ≤ D k ω)
    (hD_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ D k ω / ((k : ℝ) + 1)))
    {f : E → ℝ} (hf_meas : Measurable f) {C_f : ℝ} (hf_bdd : ∀ x, |f x| ≤ C_f) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (X k ω))
      atTop (𝓝 (∫ x, f x ∂π)) := by
  classical
  have hX_in_S : ∀ m : ℕ, ∀ᵐ ω ∂P, X m ω ∈ S := fun m ↦ by
    induction m with
    | zero => exact hX0
    | succ m ih =>
      have hae0 : P[Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (m + 1) | ℱ m] =ᵐ[P] 0 := by
        filter_upwards [hstep m hS.compl, ih] with ω hω hωS
        simp [hω, Measure.real, hstay (Θ_proc m ω) (X m ω) hωS]
      have hint_zero : ∫ ω, (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (m + 1)) ω ∂P = 0 := by
        rw [← integral_condExp (ℱ.le m) (f := Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (m + 1)),
          integral_congr_ae hae0]; simp
      have hint_ind : Integrable (Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ∘ X (m + 1)) P :=
        integrable_of_abs_le (μ := P) (C := 1) ((measurable_const.indicator hS.compl).comp
          ((hX_meas (m + 1)).mono (ℱ.le (m + 1)) le_rfl)).aestronglyMeasurable
          fun ω ↦ by rw [Function.comp_apply, Set.indicator_apply]; split_ifs <;> norm_num
      refine ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hint_ind).mp hint_zero).mono
        fun ω hω ↦ by by_contra hnot; simp [hnot] at hω
  let U : Θ → E → ℝ := poissonSolution K π S f
  have hU_sm : StronglyMeasurable (Function.uncurry U) :=
    stronglyMeasurable_uncurry_poissonSolution hS hf_meas
  have hU_bdd : ∀ ϑ x, |U ϑ x| ≤ 4 * C_f / ε :=
    abs_poissonSolution_le hS hstay hε hπS hinv hdoeb hf_meas hf_bdd
  have ⟨x₀⟩ : Nonempty E := nonempty_of_isProbabilityMeasure π
  have hC0 : 0 ≤ C_f := (abs_nonneg (f x₀)).trans (hf_bdd x₀)
  let Q : Kernel (Θ × E) (Θ × E) := (Kernel.deterministic Prod.fst measurable_fst) ×ₖ K
  let H : ℕ → Ω → ℝ := fun k ω ↦ ∫ y, U (Θ_proc k ω) y ∂(K (Θ_proc k ω, X k ω))
  have hH_meas : ∀ k, StronglyMeasurable[ℱ k] (H k) := fun k ↦ by
    have heq : H k = fun ω ↦ ∫ z, Function.uncurry U z ∂(Q (Θ_proc k ω, X k ω)) := by
      ext ω; dsimp only [H, Q]
      rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]
      exact (integral_map measurable_prodMk_left.aemeasurable
        hU_sm.measurable.aestronglyMeasurable).symm
    rw [heq]; exact hU_sm.integral_kernel.comp_measurable ((hΘ_meas k).prodMk (hX_meas k))
  have hH_bdd : ∀ k ω, |H k ω| ≤ 4 * C_f / ε := fun k ω ↦
    abs_integral_le_of_abs_le fun y ↦ hU_bdd _ y
  let e : ℕ → Ω → ℝ := fun i ω ↦
    match i with | 0 => 0 | j + 1 => U (Θ_proc j ω) (X (j + 1) ω) - H j ω
  have he_meas : ∀ j : ℕ, StronglyMeasurable[ℱ (j + 1)] (e (j + 1)) := fun j ↦
    (hU_sm.comp_measurable
      (((hΘ_meas j).mono (ℱ.mono (Nat.le_succ j)) le_rfl).prodMk (hX_meas (j + 1)))).sub
      ((hH_meas j).mono (ℱ.mono (Nat.le_succ j)))
  have he_bdd : ∀ j ω, |e (j + 1) ω| ≤ 8 * C_f / ε := fun j ω ↦ by
    have h1 := hU_bdd (Θ_proc j ω) (X (j + 1) ω)
    have h2 := hH_bdd j ω
    calc |e (j + 1) ω| = |U (Θ_proc j ω) (X (j + 1) ω) - H j ω| := rfl
      _ ≤ |U (Θ_proc j ω) (X (j + 1) ω)| + |H j ω| := abs_sub _ _
      _ ≤ 4 * C_f / ε + 4 * C_f / ε := add_le_add h1 h2
      _ = 8 * C_f / ε := by ring
  have he_L2 : ∀ j : ℕ, MemLp (e (j + 1)) 2 P := fun j ↦
    MemLp.of_bound ((he_meas j).mono (ℱ.le (j + 1))).aestronglyMeasurable (8 * C_f / ε)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using he_bdd j ω)
  have he_cond : ∀ j : ℕ, P[e (j + 1) | ℱ j] =ᵐ[P] 0 := fun j ↦ by
    have h1 := condExp_uncurry_ae_eq_integral_kernel hX_meas hΘ_meas hstep j hU_sm.measurable
      (fun p ↦ hU_bdd p.1 p.2)
    have hint1 : Integrable (fun ω ↦ Function.uncurry U (Θ_proc j ω, X (j + 1) ω)) P :=
      integrable_of_abs_le (μ := P) (hU_sm.comp_measurable
        (((hΘ_meas j).mono (ℱ.le j) le_rfl).prodMk
          ((hX_meas (j + 1)).mono (ℱ.le (j + 1)) le_rfl))).aestronglyMeasurable
        fun ω ↦ hU_bdd _ _
    have hint2 := integrable_of_abs_le (μ := P)
      ((hH_meas j).mono (ℱ.le j)).aestronglyMeasurable (hH_bdd j)
    refine (condExp_sub hint1 hint2 (ℱ j)).trans ?_
    filter_upwards [h1] with ω hω
    rw [condExp_of_stronglyMeasurable (ℱ.le j) (hH_meas j) hint2]
    dsimp only [Function.uncurry] at hω ⊢
    simp only [Pi.sub_apply, Pi.zero_apply, hω, H, sub_self]
  have he_var_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ j : ℕ, P[fun ω' ↦ (e (j + 1) ω') ^ 2 | ℱ j] ω ≤ C :=
    (ae_all_iff.mpr fun j ↦ (condExp_mono (he_L2 j).integrable_sq
      (integrable_const ((8 * C_f / ε) ^ 2))
      (ae_of_all _ fun ω' ↦ by
        have hlo : 0 ≤ e (j + 1) ω' + 8 * C_f / ε := by
          have := neg_abs_le (e (j + 1) ω'); linarith [he_bdd j ω']
        have hhi : e (j + 1) ω' ≤ 8 * C_f / ε := (le_abs_self _).trans (he_bdd j ω')
        nlinarith [he_bdd j ω'])).trans_eq (by rw [condExp_const (ℱ.le j)])).mono
      fun ω hω ↦ ⟨(8 * C_f / ε) ^ 2, hω⟩
  let Z : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hSLLN_e := ae_tendsto_inv_mul_sum_Icc_mul_zero (Z := Z) he_meas he_L2 he_cond he_var_bdd
    (fun _ ↦ stronglyMeasurable_const) (ae_of_all _ fun _ ↦ ⟨1, fun _ ↦ by norm_num [Z]⟩)
  filter_upwards [ae_all_iff.mpr hX_in_S, hD_bound, hD_sum, hSLLN_e]
    with ω hωS hωD hωDsum hωe
  have hωe' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, e k ω) atTop (𝓝 0) := by
    simpa [Z, one_mul] using hωe
  let r : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else U (Θ_proc k ω) (X k ω) - U (Θ_proc (k - 1) ω) (X k ω)
  let t : ℕ → ℝ := fun k ↦ if k = 0 then 0 else H (k - 1) ω - H k ω
  have hsplit_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (f (X k ω) - ∫ x, f x ∂π) =
      (∑ k ∈ Finset.Icc 1 n, e k ω) + (∑ k ∈ Finset.Icc 1 n, r k) +
        (∑ k ∈ Finset.Icc 1 n, t k) := fun n ↦ by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    cases k with
    | zero => simp at hk
    | succ j =>
      have hP := poissonSolution_eq_add_kernel hS hstay hε hπS hinv hdoeb hf_meas hf_bdd
        (Θ_proc (j + 1) ω) (hωS (j + 1))
      dsimp only [e, r, t, U, H]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      linarith
  have hr_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, r k) atTop (𝓝 0) := by
    let d : ℕ → ℝ := fun k ↦ if k = 0 then 0 else D (k - 1) ω
    have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ by
      dsimp only [d]; split_ifs; exacts [le_rfl, hD_nonneg (k - 1) ω]
    have hd_shift : Summable (fun j : ℕ ↦ d (j + 1) / (((j + 1 : ℕ) : ℝ) + 1)) :=
      Summable.of_nonneg_of_le (fun j ↦ div_nonneg (hd_nn (j + 1)) (by positivity)) (fun j ↦ by
        dsimp only [d]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact div_le_div_of_nonneg_left (hD_nonneg j ω) (by positivity) (by push_cast; linarith))
        hωDsum
    have hd_sum : Summable (fun k : ℕ ↦ d k / ((k : ℝ) + 1)) :=
      (summable_nat_add_iff 1).mp hd_shift
    have hlim_d : Tendsto (fun n : ℕ ↦
        (8 * C_f / ε ^ 2) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, d k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        Filter.Tendsto.const_mul (8 * C_f / ε ^ 2)
          (tendsto_inv_mul_sum_Icc_zero_of_summable_div_succ hd_nn hd_sum)
    refine squeeze_zero_norm (fun n ↦ ?_) hlim_d
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm)) (by positivity)
    cases k with
    | zero => simp at hk
    | succ j =>
      dsimp only [r, d]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [abs_sub_comm]
      exact abs_poissonSolution_sub_le hS hstay hε hπS hinv hdoeb hf_meas hf_bdd
        (Θ_proc j ω) (Θ_proc (j + 1) ω) (hωS (j + 1)) fun y hy ↦ by
          rw [tvDist_comm]; exact hωD j y hy
  have ht_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, t k) atTop (𝓝 0) := by
    have ht_eq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, t k = H 0 ω - H n ω := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        dsimp only [t]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        ring
    refine squeeze_zero_norm (fun n ↦ ?_) (by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (8 * C_f / ε))
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg n), ht_eq n, mul_comm]
    have hH_diff : |H 0 ω - H n ω| ≤ 8 * C_f / ε := by
      calc |H 0 ω - H n ω| ≤ |H 0 ω| + |H n ω| := abs_sub _ _
        _ ≤ 4 * C_f / ε + 4 * C_f / ε := add_le_add (hH_bdd 0 ω) (hH_bdd n ω)
        _ = 8 * C_f / ε := by ring
    exact mul_le_mul_of_nonneg_right hH_diff (by positivity)
  have hzero : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (f (X k ω) - ∫ x, f x ∂π)) atTop (𝓝 0) := by
    simpa [hsplit_sum, mul_add, add_assoc] using (hωe'.add hr_lim).add ht_lim
  refine (by simpa using hzero.add_const (∫ x, f x ∂π) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (f (X k ω) - ∫ x, f x ∂π)) +
      ∫ x, f x ∂π) atTop (𝓝 (∫ x, f x ∂π))).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp [hn0]; ring

/-- **Adaptive Markov Chain Strong Law of Large Numbers (global Doeblin form)**:
specialization of `ProbabilityTheory.ae_tendsto_cesaro_adaptiveMarkov` to `S = Set.univ`. -/
theorem ae_tendsto_cesaro_adaptiveMarkov_univ
    {K : Kernel (Θ × E) E} [IsMarkovKernel K]
    {π : Measure E} [IsProbabilityMeasure π]
    (hinv : ∀ ϑ, (sliceKernel K ϑ).Invariant π)
    {ε : ℝ} (hε : 0 < ε)
    (hdoeb : ∀ ϑ, IsDoeblinMinorized (sliceKernel K ϑ) ε π)
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (hX_meas : ∀ k, Measurable[ℱ k] (X k))
    {Θ_proc : ℕ → Ω → Θ} (hΘ_meas : ∀ k, Measurable[ℱ k] (Θ_proc k))
    (hstep : ∀ k ⦃A : Set E⦄, MeasurableSet A →
      P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (K (Θ_proc k ω, X k ω)).real A)
    {D : ℕ → Ω → ℝ} (hD_nonneg : ∀ k ω, 0 ≤ D k ω)
    (hD_bound : ∀ᵐ ω ∂P, ∀ k, ∀ y : E,
      tvDist (K (Θ_proc (k + 1) ω, y)) (K (Θ_proc k ω, y)) ≤ D k ω)
    (hD_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ D k ω / ((k : ℝ) + 1)))
    {f : E → ℝ} (hf_meas : Measurable f) {C_f : ℝ} (hf_bdd : ∀ x, |f x| ≤ C_f) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (X k ω))
      atTop (𝓝 (∫ x, f x ∂π)) :=
  ae_tendsto_cesaro_adaptiveMarkov MeasurableSet.univ (by simp)
    (fun _ _ _ ↦ by simp) hinv hε
    (fun ϑ ↦ (hdoeb ϑ).isSmallSetDoeblinMinorized_univ)
    hX_meas hΘ_meas (ae_of_all _ fun _ ↦ mem_univ _) hstep hD_nonneg
    (hD_bound.mono fun _ h k y _ ↦ h k y) hD_sum hf_meas hf_bdd

end AdaptiveSLLN

/-! ### Nontrivial Positive and Sharpness Witnesses on Bool -/

section BoolWitnesses

private def boolUniformMeasure : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := ⟨by
  simp only [boolUniformMeasure, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

private def boolFlipKernel {Θ : Type*} [MeasurableSpace Θ] (q : Θ → ℝ)
    (hq : Measurable q) : Kernel (Θ × Bool) Bool where
  toFun p :=
    ENNReal.ofReal (1 - q p.1) • Measure.dirac p.2 + ENNReal.ofReal (q p.1) • Measure.dirac (!p.2)
  measurable' := Measure.measurable_of_measurable_coe _ fun B _ ↦ by
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub (hq.comp measurable_fst))).mul
      ((Measurable.of_discrete (f := fun x : Bool ↦ Measure.dirac x B)).comp
        measurable_snd)).add ((ENNReal.measurable_ofReal.comp (hq.comp measurable_fst)).mul
      ((Measurable.of_discrete (f := fun x : Bool ↦ Measure.dirac (!x) B)).comp measurable_snd))

private lemma isMarkovKernel_boolFlipKernel {Θ : Type*} [MeasurableSpace Θ] {q : Θ → ℝ}
    (hq : Measurable q) (hq0 : ∀ ϑ, 0 ≤ q ϑ) (hq1 : ∀ ϑ, q ϑ ≤ 1) :
    IsMarkovKernel (boolFlipKernel q hq) := ⟨fun ⟨ϑ, _⟩ ↦ ⟨by
  simp only [boolFlipKernel, Kernel.coe_mk, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hq1 ϑ)) (hq0 ϑ), sub_add_cancel, ENNReal.ofReal_one]⟩⟩

private lemma invariant_sliceKernel_boolFlipKernel {Θ : Type*} [MeasurableSpace Θ] {q : Θ → ℝ}
    (hq : Measurable q) (hq0 : ∀ ϑ, 0 ≤ q ϑ) (hq1 : ∀ ϑ, q ϑ ≤ 1) (ϑ : Θ) :
    (sliceKernel (boolFlipKernel q hq) ϑ).Invariant boolUniformMeasure := by
  have := isProbabilityMeasure_boolUniformMeasure
  rw [Kernel.Invariant]
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton b)
    (sliceKernel (boolFlipKernel q hq) ϑ).aemeasurable]
  have hsum : ENNReal.ofReal (1 - q ϑ) + ENNReal.ofReal (q ϑ) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hq1 ϑ)) (hq0 ϑ), sub_add_cancel, ENNReal.ofReal_one]
  cases b
  · have h1 : 2⁻¹ * ENNReal.ofReal (1 - q ϑ) + 2⁻¹ * ENNReal.ofReal (q ϑ) = 2⁻¹ := by
      rw [← mul_add, hsum, mul_one]
    simpa [boolUniformMeasure, sliceKernel_apply, boolFlipKernel,
      Measure.dirac_apply' _ (measurableSet_singleton _)] using h1
  · have h1 : 2⁻¹ * ENNReal.ofReal (q ϑ) + 2⁻¹ * ENNReal.ofReal (1 - q ϑ) = 2⁻¹ := by
      rw [← mul_add, add_comm, hsum, mul_one]
    simpa [boolUniformMeasure, sliceKernel_apply, boolFlipKernel,
      Measure.dirac_apply' _ (measurableSet_singleton _)] using h1

private lemma isDoeblinMinorized_sliceKernel_boolFlipKernel {Θ : Type*} [MeasurableSpace Θ]
    {q : Θ → ℝ} (hq : Measurable q) (hq_lo : ∀ ϑ, 1 / 4 ≤ q ϑ)
    (hq_hi : ∀ ϑ, q ϑ ≤ 3 / 4) (ϑ : Θ) :
    IsDoeblinMinorized (sliceKernel (boolFlipKernel q hq) ϑ) (1 / 2) boolUniformMeasure := by
  rw [isDoeblinMinorized_iff]
  refine ⟨by norm_num, isProbabilityMeasure_boolUniformMeasure, fun x B _ ↦ ?_⟩
  have hq1 : ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (1 - q ϑ) :=
    ENNReal.ofReal_le_ofReal (by linarith [hq_hi ϑ])
  have hq2 : ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (q ϑ) := ENNReal.ofReal_le_ofReal (hq_lo ϑ)
  have hhalf : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  simp only [boolUniformMeasure, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    sliceKernel_apply, boolFlipKernel, Kernel.coe_mk]
  rw [mul_add, ← mul_assoc, ← mul_assoc, hhalf]
  cases x
  · simp only [Bool.not_false]; gcongr
  · simp only [Bool.not_true]
    rw [add_comm (ENNReal.ofReal (1 / 4) * Measure.dirac false B)]; gcongr

private lemma tvDist_boolFlipKernel_le {Θ : Type*} [MeasurableSpace Θ] {q : Θ → ℝ}
    (hq : Measurable q) (hq0 : ∀ ϑ, 0 ≤ q ϑ) (hq1 : ∀ ϑ, q ϑ ≤ 1) (ϑ₁ ϑ₂ : Θ) (y : Bool) :
    tvDist (boolFlipKernel q hq (ϑ₁, y)) (boolFlipKernel q hq (ϑ₂, y)) ≤ 2 * |q ϑ₁ - q ϑ₂| := by
  have : IsMarkovKernel (boolFlipKernel q hq) := isMarkovKernel_boolFlipKernel hq hq0 hq1
  have hle (a b : Θ) (B : Set Bool) : boolFlipKernel q hq (a, y) B ≤
      boolFlipKernel q hq (b, y) B + ENNReal.ofReal |q a - q b| := by
    classical
    simp only [boolFlipKernel, Kernel.coe_mk, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := B)), Set.indicator_apply,
      Pi.one_apply]
    split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add]
    · rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hq1 a)) (hq0 a), sub_add_cancel,
        ← ENNReal.ofReal_add (sub_nonneg.mpr (hq1 b)) (hq0 b), sub_add_cancel]; exact le_self_add
    · rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hq1 b)) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (q a - q b)])
    · rw [← ENNReal.ofReal_add (hq0 b) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (q a - q b)])
    · exact bot_le
  have hetv : etvDist (boolFlipKernel q hq (ϑ₁, y)) (boolFlipKernel q hq (ϑ₂, y)) ≤
      ENNReal.ofReal (2 * |q ϑ₁ - q ϑ₂|) :=
    (etvDist_le_of_forall_le_add (fun B _ ↦ hle ϑ₁ ϑ₂ B) fun B _ ↦ by
      simpa [abs_sub_comm] using hle ϑ₂ ϑ₁ B).trans_eq
      (by rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), two_mul])
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private def boolTrajStep {Θ : Type*} [MeasurableSpace Θ] (K : Kernel (Θ × Bool) Bool)
    (θ : ℕ → Bool → Θ) (k : ℕ) : Kernel (Π _i : Finset.Iic k, Bool) Bool :=
  K.comap (fun u ↦ (θ k (u ⟨k, Finset.mem_Iic.2 le_rfl⟩), u ⟨k, Finset.mem_Iic.2 le_rfl⟩))
    ((Measurable.of_discrete.comp (measurable_pi_apply _)).prodMk (measurable_pi_apply _))

private lemma measurable_piLE_eval (k : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ Bool) k] (fun ω ↦ ω k) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply (⟨k, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic k)).comp
    (comap_measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) k))

private lemma condExp_traj_boolTrajStep {Θ : Type*} [MeasurableSpace Θ]
    (K : Kernel (Θ × Bool) Bool) (θ : ℕ → Bool → Θ)
    [∀ k, IsMarkovKernel (boolTrajStep K θ k)] (k : ℕ) {A : Set Bool} (hA : MeasurableSet A) :
    let P : Measure (ℕ → Bool) := Kernel.traj (boolTrajStep K θ) 0 (fun _ ↦ false)
    P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ (fun ω ↦ ω (k + 1)) | Filtration.piLE k] =ᵐ[P]
      fun ω ↦ (K (θ k (ω k), ω k)).real A := by
  intro P; classical
  have hint : Integrable (A.indicator (fun _ ↦ (1 : ℝ)) ∘ fun ω : ℕ → Bool ↦ ω (k + 1)) P :=
    integrable_of_abs_le (μ := P) (C := 1) ((measurable_const.indicator hA).comp
      (measurable_pi_apply (k + 1))).aestronglyMeasurable
      fun ω ↦ by rw [Function.comp_apply, Set.indicator_apply]; split_ifs <;> norm_num
  refine (Kernel.condExp_traj (Nat.zero_le k) hint).trans (.of_forall fun ω ↦ ?_)
  change ∫ y : ℕ → Bool, A.indicator (fun _ ↦ (1 : ℝ)) (y (k + 1))
      ∂(Kernel.traj (boolTrajStep K θ) k (Preorder.frestrictLe k ω)) = (K (θ k (ω k), ω k)).real A
  rw [← integral_map (measurable_pi_apply (k + 1)).aemeasurable
      (measurable_const.indicator hA).aestronglyMeasurable,
    ← Kernel.map_apply _ (measurable_pi_apply (k + 1)), Kernel.map_traj_succ_self,
    integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, boolTrajStep,
    Kernel.comap_apply]; rfl

/-- **Positive witness on `Bool`**: there exist an adaptive Markov transition kernel `K` on `Bool`
with genuine parameter dependence, a common invariant probability measure `π`, uniform global
Doeblin minorization (`ε = 1 / 2`), a state-dependent parameter process `(Θ_k)`, summable
harmonic total-variation increments `∑ D_k / (k + 1) < ∞`, and a non-constant bounded observable
`f` whose Cesàro averages converge almost surely to `∫ f dπ`. -/
theorem exists_adaptiveMarkov_slln_bool_witness :
    ∃ (K : Kernel (ℝ × Bool) Bool) (π : Measure Bool) (ε : ℝ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool)
      (Θ_proc : ℕ → (ℕ → Bool) → ℝ) (D : ℕ → (ℕ → Bool) → ℝ)
      (f : Bool → ℝ) (C_f : ℝ),
      IsMarkovKernel K ∧ IsProbabilityMeasure π ∧ (∀ ϑ, (sliceKernel K ϑ).Invariant π) ∧
      0 < ε ∧ (∀ ϑ, IsDoeblinMinorized (sliceKernel K ϑ) ε π) ∧
      sliceKernel K 0 ≠ sliceKernel K 1 ∧
      IsProbabilityMeasure P ∧ (∀ k, Measurable[ℱ k] (X k)) ∧
      (∀ k, Measurable[ℱ k] (Θ_proc k)) ∧ (∃ ω₁ ω₂, Θ_proc 0 ω₁ ≠ Θ_proc 0 ω₂) ∧
      (∀ k ⦃A : Set Bool⦄, MeasurableSet A →
        P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
          fun ω ↦ (K (Θ_proc k ω, X k ω)).real A) ∧
      (∀ k ω, 0 ≤ D k ω) ∧
      (∀ᵐ ω ∂P, ∀ k, ∀ y : Bool, tvDist (K (Θ_proc (k + 1) ω, y)) (K (Θ_proc k ω, y)) ≤ D k ω) ∧
      (∀ᵐ ω ∂P, Summable (fun k ↦ D k ω / ((k : ℝ) + 1))) ∧
      Measurable f ∧ (∀ x, |f x| ≤ C_f) ∧ (∃ x₁ x₂, f x₁ ≠ f x₂) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (X k ω))
        atTop (𝓝 (∫ x, f x ∂π))) := by
  have := isProbabilityMeasure_boolUniformMeasure
  let q : ℝ → ℝ := fun ϑ ↦ 1 / 4 + (1 / 4) / (1 + |ϑ|)
  have hq_meas : Measurable q :=
    measurable_const.add (measurable_const.div (measurable_const.add continuous_abs.measurable))
  have hq_lo : ∀ ϑ, 1 / 4 ≤ q ϑ := fun ϑ ↦ by
    dsimp only [q]; linarith [show 0 ≤ (1 / 4 : ℝ) / (1 + |ϑ|) by positivity]
  have hq_hi : ∀ ϑ, q ϑ ≤ 3 / 4 := fun ϑ ↦ by
    dsimp only [q]
    linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 4) (le_add_of_nonneg_right (abs_nonneg ϑ))]
  have hq0 : ∀ ϑ, 0 ≤ q ϑ := fun ϑ ↦ by linarith [hq_lo ϑ]
  have hq1 : ∀ ϑ, q ϑ ≤ 1 := fun ϑ ↦ by linarith [hq_hi ϑ]
  let K : Kernel (ℝ × Bool) Bool := boolFlipKernel q hq_meas
  have : IsMarkovKernel K := isMarkovKernel_boolFlipKernel hq_meas hq0 hq1
  let θ : ℕ → Bool → ℝ := fun k b ↦ if b then (k : ℝ) else (k : ℝ) + 1
  have : ∀ k, IsMarkovKernel (boolTrajStep K θ k) := fun _ ↦ Kernel.IsMarkovKernel.comap _ _
  let P : Measure (ℕ → Bool) := Kernel.traj (boolTrajStep K θ) 0 (fun _ ↦ false)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) := Filtration.piLE
  let X : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
  let Θ_proc : ℕ → (ℕ → Bool) → ℝ := fun k ω ↦ θ k (X k ω)
  let D : ℕ → (ℕ → Bool) → ℝ := fun k _ ↦ 2 / ((k : ℝ) + 1)
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hX_meas : ∀ k, Measurable[ℱ k] (X k) := measurable_piLE_eval
  have hΘ_meas : ∀ k, Measurable[ℱ k] (Θ_proc k) :=
    fun k ↦ (Measurable.of_discrete (f := θ k)).comp (hX_meas k)
  have hstep : ∀ k ⦃A : Set Bool⦄, MeasurableSet A →
      P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (K (Θ_proc k ω, X k ω)).real A := fun k _ hA ↦ condExp_traj_boolTrajStep K θ k hA
  have hinv := invariant_sliceKernel_boolFlipKernel hq_meas hq0 hq1
  have hdoeb := isDoeblinMinorized_sliceKernel_boolFlipKernel hq_meas hq_lo hq_hi
  have hne : sliceKernel K 0 ≠ sliceKernel K 1 := fun h ↦ by
    have hv := congrArg (fun μ : Measure Bool ↦ (μ {false}).toReal)
      (congrFun (congrArg DFunLike.coe h) false)
    simp [K, sliceKernel_apply, boolFlipKernel, q] at hv; norm_num at hv
  have hD_bound : ∀ᵐ ω ∂P, ∀ k, ∀ y : Bool,
      tvDist (K (Θ_proc (k + 1) ω, y)) (K (Θ_proc k ω, y)) ≤ D k ω :=
    ae_of_all _ fun ω k y ↦ (tvDist_boolFlipKernel_le hq_meas hq0 hq1 _ _ y).trans (by
      have hbd : ∀ {ϑ : ℝ}, (k : ℝ) ≤ ϑ →
          1 / 4 ≤ q ϑ ∧ q ϑ ≤ 1 / 4 + (1 / 4) / ((k : ℝ) + 1) := fun {ϑ} hϑ ↦
        ⟨hq_lo ϑ, add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by positivity) (by rw [abs_of_nonneg ((Nat.cast_nonneg k).trans hϑ)]; linarith))⟩
      obtain ⟨hl1, hu1⟩ := hbd (ϑ := Θ_proc (k + 1) ω)
        (by dsimp only [Θ_proc, θ, X]; push_cast; split_ifs <;> linarith)
      obtain ⟨hl0, hu0⟩ := hbd (ϑ := Θ_proc k ω)
        (by dsimp only [Θ_proc, θ, X]; split_ifs <;> linarith)
      have hd : |q (Θ_proc (k + 1) ω) - q (Θ_proc k ω)| ≤ (1 / 4) / ((k : ℝ) + 1) :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have h1 : (1 / 4 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc 2 * |q (Θ_proc (k + 1) ω) - q (Θ_proc k ω)| ≤ 2 * (1 / ((k : ℝ) + 1)) := by linarith
        _ = D k ω := by dsimp only [D]; ring)
  have hD_sum : ∀ᵐ ω ∂P, Summable (fun k ↦ D k ω / ((k : ℝ) + 1)) := ae_of_all _ fun _ ↦
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
      2).congr fun k ↦ by dsimp only [D]; rw [div_div, ← sq]; push_cast; ring
  have hf_bdd : ∀ x, |f x| ≤ (1 : ℝ) := fun x ↦ by cases x <;> norm_num [f]
  exact ⟨K, boolUniformMeasure, 1 / 2, ℱ, P, X, Θ_proc, D, f, 1, inferInstance,
    isProbabilityMeasure_boolUniformMeasure, hinv, by norm_num, hdoeb, hne, inferInstance,
    hX_meas, hΘ_meas, ⟨fun _ ↦ false, fun _ ↦ true, by norm_num [Θ_proc, θ, X]⟩,
    hstep, fun _ _ ↦ by dsimp only [D]; positivity, hD_bound, hD_sum, Measurable.of_discrete,
    hf_bdd, ⟨false, true, by norm_num [f]⟩,
    ae_tendsto_cesaro_adaptiveMarkov_univ hinv (by norm_num) hdoeb hX_meas hΘ_meas hstep
      (fun _ _ ↦ by dsimp only [D]; positivity) hD_bound hD_sum Measurable.of_discrete hf_bdd⟩

/-- **Sharpness witness on `Bool`**: if `∑ D_k / (k + 1) < ∞` fails, all other assumptions of
`ae_tendsto_cesaro_adaptiveMarkov_univ` can hold while the Cesàro averages diverge a.s. -/
theorem exists_cesaro_diverge_when_harmonic_tv_diverges :
    ∃ (K : Kernel (Bool × Bool) Bool) (π : Measure Bool) (ε : ℝ)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (P : Measure (ℕ → Bool)) (X : ℕ → (ℕ → Bool) → Bool)
      (Θ_proc : ℕ → (ℕ → Bool) → Bool) (D : ℕ → (ℕ → Bool) → ℝ)
      (f : Bool → ℝ) (C_f : ℝ),
      IsMarkovKernel K ∧ IsProbabilityMeasure π ∧ (∀ ϑ, (sliceKernel K ϑ).Invariant π) ∧
      0 < ε ∧ (∀ ϑ, IsDoeblinMinorized (sliceKernel K ϑ) ε π) ∧
      sliceKernel K false ≠ sliceKernel K true ∧
      IsProbabilityMeasure P ∧ (∀ k, Measurable[ℱ k] (X k)) ∧
      (∀ k, Measurable[ℱ k] (Θ_proc k)) ∧ (∃ ω₁ ω₂, Θ_proc 0 ω₁ ≠ Θ_proc 0 ω₂) ∧
      (∀ k ⦃A : Set Bool⦄, MeasurableSet A →
        P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
          fun ω ↦ (K (Θ_proc k ω, X k ω)).real A) ∧
      (∀ k ω, 0 ≤ D k ω) ∧
      (∀ᵐ ω ∂P, ∀ k, ∀ y : Bool, tvDist (K (Θ_proc (k + 1) ω, y)) (K (Θ_proc k ω, y)) ≤ D k ω) ∧
      (∀ᵐ ω ∂P, ¬ Summable (fun k ↦ D k ω / ((k : ℝ) + 1))) ∧
      Measurable f ∧ (∀ x, |f x| ≤ C_f) ∧ (∃ x₁ x₂, f x₁ ≠ f x₂) ∧
      (∀ᵐ ω ∂P, ∀ L : ℝ,
        ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (X k ω)) atTop (𝓝 L)) := by
  let q : Bool → ℝ := fun ϑ ↦ if ϑ then 3 / 4 else 1 / 4
  have hq0 : ∀ ϑ, 0 ≤ q ϑ := fun ϑ ↦ by cases ϑ <;> norm_num [q]
  have hq1 : ∀ ϑ, q ϑ ≤ 1 := fun ϑ ↦ by cases ϑ <;> norm_num [q]
  let K : Kernel (Bool × Bool) Bool := boolFlipKernel q Measurable.of_discrete
  have : IsMarkovKernel K := isMarkovKernel_boolFlipKernel Measurable.of_discrete hq0 hq1
  let regime : ℕ → Bool := fun k ↦ decide ((Nat.log 2 (k + 1) / 3) % 2 = 1)
  let θ : ℕ → Bool → Bool := fun k x ↦ if regime k then !x else x
  have : ∀ k, IsMarkovKernel (boolTrajStep K θ k) := fun _ ↦ Kernel.IsMarkovKernel.comap _ _
  let P : Measure (ℕ → Bool) := Kernel.traj (boolTrajStep K θ) 0 (fun _ ↦ false)
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) := Filtration.piLE
  let X : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
  let Θ_proc : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ θ k (X k ω)
  let D : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 1
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hX_meas : ∀ k, Measurable[ℱ k] (X k) := measurable_piLE_eval
  have hΘ_meas : ∀ k, Measurable[ℱ k] (Θ_proc k) :=
    fun k ↦ (Measurable.of_discrete (f := θ k)).comp (hX_meas k)
  have hstep : ∀ k ⦃A : Set Bool⦄, MeasurableSet A →
      P[A.indicator (fun _ ↦ (1 : ℝ)) ∘ X (k + 1) | ℱ k] =ᵐ[P]
        fun ω ↦ (K (Θ_proc k ω, X k ω)).real A := fun k _ hA ↦ condExp_traj_boolTrajStep K θ k hA
  have hinv := invariant_sliceKernel_boolFlipKernel Measurable.of_discrete hq0 hq1
  have hdoeb := isDoeblinMinorized_sliceKernel_boolFlipKernel (q := q) Measurable.of_discrete
    (fun ϑ ↦ by cases ϑ <;> norm_num [q]) (fun ϑ ↦ by cases ϑ <;> norm_num [q])
  have hne : sliceKernel K false ≠ sliceKernel K true := fun h ↦ by
    have hv := congrArg (fun μ : Measure Bool ↦ (μ {false}).toReal)
      (congrFun (congrArg DFunLike.coe h) false)
    simp [K, sliceKernel_apply, boolFlipKernel, q] at hv; norm_num at hv
  have hD_bound : ∀ᵐ ω ∂P, ∀ k, ∀ y : Bool,
      tvDist (K (Θ_proc (k + 1) ω, y)) (K (Θ_proc k ω, y)) ≤ D k ω :=
    ae_of_all _ fun ω k y ↦ (tvDist_boolFlipKernel_le Measurable.of_discrete hq0 hq1 _ _ y).trans
      (by have : |q (Θ_proc (k + 1) ω) - q (Θ_proc k ω)| ≤ 1 / 2 := by
            cases Θ_proc (k + 1) ω <;> cases Θ_proc k ω <;> norm_num [q]
          dsimp only [D]; linarith)
  have hD_nsum : ∀ᵐ ω ∂P, ¬ Summable (fun k ↦ D k ω / ((k : ℝ) + 1)) :=
    ae_of_all _ fun _ hs ↦ Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp
      (hs.congr fun k ↦ by dsimp only [D]; push_cast; ring))
  have hK_true : ∀ k x, (K (θ k x, x)).real {true} = if regime k then (3 / 4 : ℝ) else 1 / 4 :=
    fun k x ↦ by cases hr : regime k <;> cases x <;>
      simp [K, boolFlipKernel, θ, q, hr, Measure.real] <;> norm_num
  let μ : ℕ → ℝ := fun i ↦ match i with | 0 => 0 | k + 1 => if regime k then 3 / 4 else 1 / 4
  let e : ℕ → (ℕ → Bool) → ℝ := fun i ω ↦
    match i with | 0 => 0 | k + 1 => f (X (k + 1) ω) - μ (k + 1)
  have he_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)) := fun k ↦
    (((Measurable.of_discrete (f := f)).comp (hX_meas (k + 1))).sub
      measurable_const).stronglyMeasurable
  have he_bdd : ∀ k ω, |e (k + 1) ω| ≤ 1 := fun k ω ↦ by
    dsimp only [e, μ, f]; cases X (k + 1) ω <;> cases regime k <;> norm_num
  have he_L2 : ∀ k, MemLp (e (k + 1)) 2 P := fun k ↦
    MemLp.of_bound ((he_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using he_bdd k ω)
  have he_cond : ∀ k, P[e (k + 1) | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    have hf_ind : f = ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) := by
      ext b; cases b <;> simp [f]
    have hint1 : Integrable (f ∘ X (k + 1)) P :=
      integrable_of_abs_le (μ := P) (C := 1)
        (((Measurable.of_discrete (f := f)).comp (hX_meas (k + 1))).mono (ℱ.le (k + 1))
          le_rfl).aestronglyMeasurable
        fun ω ↦ by dsimp only [Function.comp_apply, f]; split_ifs <;> norm_num
    have hst := hstep k (measurableSet_singleton true); rw [← hf_ind] at hst
    refine (condExp_sub hint1 (integrable_const (μ (k + 1))) (ℱ k)).trans ?_
    filter_upwards [hst] with ω hω
    dsimp only [Pi.sub_apply, Pi.zero_apply]; rw [hω, condExp_const (ℱ.le k)]
    dsimp only [Θ_proc, X, μ]; rw [hK_true, sub_self]
  have he_var_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k, P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω ≤ C :=
    (ae_all_iff.mpr fun k ↦ (condExp_mono (he_L2 k).integrable_sq (integrable_const ((1 : ℝ) ^ 2))
      (ae_of_all _ fun ω' ↦ sq_le_sq.mpr (by simpa using he_bdd k ω'))).trans_eq
      (by rw [condExp_const (ℱ.le k)]; simp)).mono fun ω hω ↦ ⟨1, hω⟩
  let Z : ℕ → (ℕ → Bool) → ℝ := fun _ _ ↦ 1
  have hSLLN := ae_tendsto_inv_mul_sum_Icc_mul_zero (Z := Z) he_meas he_L2 he_cond he_var_bdd
    (fun _ ↦ stronglyMeasurable_const) (ae_of_all _ fun _ ↦ ⟨1, fun _ ↦ by norm_num [Z]⟩)
  have hblock : ∀ m k, k ∈ Finset.Ico (2 ^ (3 * m)) (2 ^ (3 * (m + 1))) →
      μ k = if m % 2 = 1 then (3 / 4 : ℝ) else 1 / 4 := fun m k hk ↦ by
    obtain ⟨hka, hkb⟩ := Finset.mem_Ico.mp hk
    have ha1 : 1 ≤ 2 ^ (3 * m) := Nat.one_le_pow _ _ (by norm_num)
    have hdiv_log : Nat.log 2 k / 3 = m := by
      have := (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr hka
      have := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hkb; omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [μ, regime, hdiv_log]
  have hdiv : ∀ᵐ ω ∂P, ∀ L : ℝ,
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f (X k ω)) atTop (𝓝 L) := by
    refine hSLLN.mono fun ω hω L hL ↦ ?_
    have hμ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, μ k) atTop (𝓝 L) := by
      have hω' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (f (X k ω) - μ k))
          atTop (𝓝 0) := by
        refine hω.congr fun n ↦ ?_; congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by have := (Finset.mem_Icc.mp hx).1; omega⟩
        simp [e, Z]
      simpa [Finset.sum_sub_distrib, mul_sub] using hL.sub hω'
    let b : ℕ → ℕ := fun m ↦ 2 ^ (3 * (m + 1)) - 1
    have hb_top : Tendsto b atTop atTop := tendsto_atTop_mono (fun m : ℕ ↦ by
      have : 3 * (m + 1) < 2 ^ (3 * (m + 1)) := Nat.lt_two_pow_self
      change m ≤ 2 ^ (3 * (m + 1)) - 1; omega) tendsto_id
    have hb_sum : ∀ m, let A := (2 ^ (3 * m) : ℝ)
        ((b m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (b m), μ k) =
          (8 * A - 1)⁻¹ * ((∑ k ∈ Finset.Ico 1 (2 ^ (3 * m)), μ k) +
            7 * A * (if m % 2 = 1 then (3 / 4 : ℝ) else 1 / 4)) := fun m ↦ by
      have ha1 : 1 ≤ 2 ^ (3 * m) := Nat.one_le_pow _ _ (by norm_num)
      have hb1 : 1 ≤ 2 ^ (3 * (m + 1)) := Nat.one_le_pow _ _ (by norm_num)
      have hpow : 2 ^ (3 * (m + 1)) = 8 * 2 ^ (3 * m) := by
        rw [show 3 * (m + 1) = 3 * m + 3 by ring, pow_add]; norm_num; ring
      have hb_cast : (b m : ℝ) = 8 * (2 ^ (3 * m) : ℝ) - 1 := by
        dsimp only [b]; rw [Nat.cast_sub hb1, hpow]; push_cast; ring
      have h2 : 2 ^ (3 * m) ≤ Order.succ (b m) := by
        rw [Order.succ_eq_add_one]; dsimp only [b]; omega
      have hsucc : Order.succ (b m) = 2 ^ (3 * (m + 1)) := by
        rw [Order.succ_eq_add_one]; dsimp only [b]; omega
      rw [hb_cast, ← Finset.Ico_succ_right_eq_Icc 1 (b m), ← Finset.sum_Ico_consecutive μ ha1 h2,
        hsucc, Finset.sum_congr rfl fun k hk ↦ hblock m k hk, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, show 2 ^ (3 * (m + 1)) - 2 ^ (3 * m) = 7 * 2 ^ (3 * m) by omega]
      push_cast; ring
    have hμ01 : ∀ k, 0 ≤ μ k ∧ μ k ≤ 1 := fun k ↦ by
      cases k with
      | zero => dsimp only [μ]; norm_num
      | succ j => dsimp only [μ]; split_ifs <;> norm_num
    have hA_pos : ∀ m, (0 : ℝ) < 8 * (2 ^ (3 * m) : ℝ) - 1 := fun m ↦ by
      have : (1 : ℝ) ≤ (2 ^ (3 * m) : ℝ) := by exact_mod_cast Nat.one_le_pow (3 * m) 2 (by norm_num)
      linarith
    have hhi : 21 / 32 ≤ L := by
      refine ge_of_tendsto (hμ_lim.comp (hb_top.comp (tendsto_atTop_mono
        (fun N : ℕ ↦ by change N ≤ 2 * N + 1; omega) tendsto_id :
          Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop))) (eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
      dsimp only [Function.comp_apply]
      rw [hb_sum, ite_eq_left_iff.mpr (by omega), le_inv_mul_iff₀ (hA_pos _)]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.Ico 1 (2 ^ (3 * (2 * N + 1)))) ↦ (hμ01 k).1]
    have hlo : L ≤ 11 / 32 := by
      refine le_of_tendsto (hμ_lim.comp (hb_top.comp (tendsto_atTop_mono
        (fun N : ℕ ↦ by change N ≤ 2 * (N + 1); omega) tendsto_id :
          Tendsto (fun N : ℕ ↦ 2 * (N + 1)) atTop atTop))) (eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
      dsimp only [Function.comp_apply]
      rw [hb_sum, ite_eq_right_iff.mpr (by omega), inv_mul_le_iff₀ (hA_pos _)]
      have ha1 : 1 ≤ 2 ^ (3 * (2 * (N + 1))) := Nat.one_le_pow _ _ (by norm_num)
      have hhead :=
        Finset.sum_le_sum (s := Finset.Ico 1 (2 ^ (3 * (2 * (N + 1))))) fun k _ ↦ (hμ01 k).2
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub ha1, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one] at hhead
      linarith
    linarith
  exact ⟨K, boolUniformMeasure, 1 / 2, ℱ, P, X, Θ_proc, D, f, 1, inferInstance,
    isProbabilityMeasure_boolUniformMeasure, hinv, by norm_num, hdoeb, hne, inferInstance,
    hX_meas, hΘ_meas, ⟨fun _ ↦ false, fun _ ↦ true, by
      dsimp only [Θ_proc, θ, X]; cases regime 0 <;> simp⟩,
    hstep, fun _ _ ↦ by dsimp only [D]; positivity, hD_bound, hD_nsum, Measurable.of_discrete,
    fun x ↦ by cases x <;> norm_num [f], ⟨false, true, by norm_num [f]⟩, hdiv⟩

end BoolWitnesses

end ProbabilityTheory
