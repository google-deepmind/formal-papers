module

public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.ExponentialMartingale

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.HypoellipticDiffusion.ItoProductRule
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Multi-Dimensional Girsanov Theorem, Path-Law Pushforward, and Cameron–Martin Formula

Building on `PaperLib.Probability.StochasticCalculus.MultiGirsanov.ExponentialMartingale`, this
submodule proves the full multi-dimensional Girsanov drift-transformation theorem on
`MultiWienerSpace κ` (`[Fintype κ]`), the path-space pushforward identity to `multiWienerMeasure κ`,
the deterministic Cameron–Martin Radon–Nikodym specialization (for general deterministic `L²` drifts
via Itô integrals, smooth `C¹` drifts via integration by parts, and constant drifts), and a
`[Nontrivial]` two-coordinate separation witness:

1. **Joint complex Lévy martingale and coordinate Brownian motions**: Bayes' rule converts
   `setIntegral_jointLevyComplexExp_mul_min_of_bdd_on_Ioc` into the `(multiWienerFiltration κ, Q)`-
   martingale property of `jointLevyComplexExp θ W^H` for every `θ : κ → ℝ`, giving
   `IsFilteredPreBrownianReal` and `IsBrownianReal` for each `multiGirsanovDrift H T k`.
2. **Joint increment independence across coordinates and time grids**: backward induction over any
   monotone grid factors the joint Fourier transform across `(k, j) : κ × Fin M`, proving mutual
   independence of all coordinate increments under `multiGirsanovMeasure H T`.
3. **Continuous coordinatewise path map and pushforward to `multiWienerMeasure κ`**: restricting
   `u ↦ W^{H, k}_{n + u} - W^{H, k}_n` to `[0, 1]` on each `[n, n + 1]` defines a measurable map
   `MultiWienerSpace κ → MultiWienerSpace κ` whose pushforward of `multiGirsanovMeasure H T` equals
   `multiWienerMeasure κ`.
4. **Deterministic Cameron–Martin formula and `Fin 2` witness**: explicit multi-dimensional
   Cameron–Martin formulas and a concrete `[Nontrivial]` witness on `MultiWienerSpace (Fin 2)` with
   constant drift `(1, -1)` on `[0, 1]`.

## Main declarations

* `ProbabilityTheory.martingale_jointLevyComplexExp_multiGirsanovDrift_of_bdd_on_Ioc`,
  `ProbabilityTheory.isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc`,
  `ProbabilityTheory.setIntegral_cexp_grid_sub_multiGirsanovDrift_of_bdd_on_Ioc`,
  `ProbabilityTheory.iIndepFun_grid_sub_multiGirsanovDrift_of_bdd_on_Ioc`,
  `ProbabilityTheory.iIndepFun_sub_multiGirsanovDrift_of_bdd_on_Ioc`.
* `ProbabilityTheory.singleWienerOfContinuous`, `ProbabilityTheory.multiWienerOfContinuous`,
  `ProbabilityTheory.iIndepFun_multiWienerOfContinuous_drift`,
  `ProbabilityTheory.map_multiGirsanovDrift_eq_multiWienerMeasure`.
* `ProbabilityTheory.brownianIntegrable_deterministic`,
  `ProbabilityTheory.multiStochasticExp_deterministic_ae_eq`,
  `ProbabilityTheory.multiStochasticExp_contDiff_deterministic_ae_eq`,
  `ProbabilityTheory.multiStochasticExp_const_indist`,
  `ProbabilityTheory.multiGirsanovDrift_const`,
  `ProbabilityTheory.exists_multiWiener_fin2_girsanov_witness`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Multi-Dimensional Girsanov Theorem and Joint Increment Independence -/

section MultiGirsanovTheorem

private lemma norm_cexp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_im, sub_self, Real.exp_zero]

/-- **Joint complex Lévy exponential martingale under `multiGirsanovMeasure H T`**: for every
`θ : κ → ℝ`, `jointLevyComplexExp θ (multiGirsanovDrift H T)` is a complex
`(multiWienerFiltration κ, multiGirsanovMeasure H T)`-martingale. -/
theorem martingale_jointLevyComplexExp_multiGirsanovDrift_of_bdd_on_Ioc {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K) (θ : κ → ℝ) :
    Martingale (jointLevyComplexExp θ (multiGirsanovDrift H T))
      (multiWienerFiltration κ) (multiGirsanovMeasure H T) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH hbdd
  have hmart := (martingale_multiStochasticExp_of_bdd_on_Ioc hH T hbdd).1
  have hZT_int : Integrable (multiStochasticExp H T) P := by
    simpa only [min_self] using hmart.integrable T
  have hadp (k : κ) : Adapted ℱ (multiGirsanovDrift H T k) := fun t ↦
    (stronglyAdapted_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T k t).measurable
  have hlevy_sm : StronglyAdapted ℱ (jointLevyComplexExp θ (multiGirsanovDrift H T)) :=
    stronglyAdapted_jointLevyComplexExp hadp θ
  have hlevy_int_Q (u : ℝ≥0) :
      Integrable (jointLevyComplexExp θ (multiGirsanovDrift H T) u) Q :=
    integrable_jointLevyComplexExp hadp θ u
  have hbayes (u : ℝ≥0) {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet[ℱ u] A) :
      ∫ ω in A, jointLevyComplexExp θ (multiGirsanovDrift H T) u ω ∂Q =
        ∫ ω in A, jointLevyComplexExp θ (multiGirsanovDrift H T) u ω *
          (multiStochasticExp H (min u T) ω : ℂ) ∂P := by
    rw [setIntegral_multiGirsanovMeasure_eq (fun k ↦ (hH k).isStronglyPredictable) T
      (ℱ.le u A hA)]
    let B : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    have hpull := condExp_stronglyMeasurable_bilin_of_bound B (ℱ.le u) (hlevy_sm u) hZT_int
      (Real.exp ((∑ k : κ, (θ k) ^ 2) * (u : ℝ) / 2))
      (.of_forall fun ω ↦ le_of_eq (norm_jointLevyComplexExp θ (multiGirsanovDrift H T) u ω))
    have hcond_Z : P[multiStochasticExp H T | ℱ u] =ᵐ[P] multiStochasticExp H (min u T) := by
      have hmax : min (max u T) T = T := min_eq_right (le_max_right u T)
      simpa only [hmax] using hmart.condExp_ae_eq (le_max_left u T)
    have hint_prod : Integrable (fun ω ↦ multiStochasticExp H T ω •
        jointLevyComplexExp θ (multiGirsanovDrift H T) u ω) P :=
      (hZT_int.const_mul (Real.exp ((∑ k : κ, (θ k) ^ 2) * (u : ℝ) / 2))).mono'
        (hZT_int.aestronglyMeasurable.smul
          ((hlevy_sm u).mono (ℱ.le u)).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (multiStochasticExp_nonneg H T ω),
            norm_jointLevyComplexExp θ (multiGirsanovDrift H T) u ω, mul_comm])
    rw [← setIntegral_condExp (ℱ.le u) hint_prod hA]
    refine setIntegral_congr_ae (ℱ.le u A hA) ?_
    filter_upwards [hpull, hcond_Z] with ω hp hcZ _
    dsimp only [B, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at hp
    rw [hp, hcZ, Complex.real_smul, mul_comm]
  refine ⟨hlevy_sm, fun {s t} hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hlevy_int_Q t)
    (fun A _ _ ↦ (hlevy_int_Q s).integrableOn) (fun A hA _ ↦ ?_)
    (hlevy_sm s).aestronglyMeasurable).symm
  rw [hbayes s hA, hbayes t (ℱ.mono hst A hA)]
  exact (setIntegral_jointLevyComplexExp_mul_min_of_bdd_on_Ioc hH hbdd θ hst hA).symm

/-- **Multi-dimensional Girsanov Theorem (coordinatewise Brownian motions)**: under
`multiGirsanovMeasure H T`, each coordinate `multiGirsanovDrift H T k` is a filtered pre-Brownian
motion relative to `multiWienerFiltration κ` and a continuous Brownian motion (`IsBrownianReal`). -/
theorem isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K) (k : κ) :
    IsFilteredPreBrownianReal (multiWienerFiltration κ) (multiGirsanovDrift H T k)
        (multiGirsanovMeasure H T) ∧
      IsBrownianReal (multiGirsanovDrift H T k) (multiGirsanovMeasure H T) := by
  classical
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH hbdd
  have hadp : Adapted (multiWienerFiltration κ) (multiGirsanovDrift H T k) := fun t ↦
    (stronglyAdapted_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T k t).measurable
  have h0 : multiGirsanovDrift H T k 0 =ᵐ[Q] 0 := .of_forall (multiGirsanovDrift_zero H T k)
  have hfilt :
      IsFilteredPreBrownianReal (multiWienerFiltration κ) (multiGirsanovDrift H T k) Q := by
    refine (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp hadp h0).mpr fun r ↦ ?_
    have hm := martingale_jointLevyComplexExp_multiGirsanovDrift_of_bdd_on_Ioc hH hbdd
      (Function.update 0 k r)
    have heq : jointLevyComplexExp (Function.update 0 k r) (multiGirsanovDrift H T) =
        levyComplexExp r (multiGirsanovDrift H T k) := by
      ext t ω
      rw [jointLevyComplexExp_apply, Finset.prod_eq_single k
        (fun j _ hjk ↦ by
          rw [Function.update_of_ne hjk, Pi.zero_apply, levyComplexExp_zero_left]; rfl)
        (fun h ↦ absurd (Finset.mem_univ k) h), Function.update_self]
    rwa [heq] at hm
  exact ⟨hfilt, ⟨hfilt.toIsPreBrownianReal,
    .of_forall (continuous_multiGirsanovDrift_of_bdd_on_Ioc
      (fun j ↦ (hH j).isStronglyPredictable) hbdd k)⟩⟩

/-- **Joint increment characteristic function across coordinates and time grid under
`multiGirsanovMeasure H T`**: for any monotone time grid `t : Fin (M + 1) → ℝ≥0`, any coefficients
`c : κ → Fin M → ℝ`, and any `A ∈ multiWienerFiltration κ (t 0)`, the joint Fourier transform of
the increments `W^{H, k}_{t_{j+1}} - W^{H, k}_{t_j}` on `A` factors completely across coordinates
and time intervals. -/
theorem setIntegral_cexp_grid_sub_multiGirsanovDrift_of_bdd_on_Ioc {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K)
    {M : ℕ} {t : Fin (M + 1) → ℝ≥0} (ht : Monotone t) (c : κ → Fin M → ℝ)
    {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet[multiWienerFiltration κ (t 0)] A) :
    ∫ ω in A, Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M, (c k j : ℂ) *
        ((multiGirsanovDrift H T k (t j.succ) ω -
          multiGirsanovDrift H T k (t j.castSucc) ω : ℝ) : ℂ)) ∂(multiGirsanovMeasure H T) =
      ((multiGirsanovMeasure H T).real A : ℂ) * ∏ j : Fin M, ∏ k : κ,
        Complex.exp (-(1 / 2 : ℂ) * (c k j : ℂ) ^ 2 *
          (((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ)) := by
  let Q := multiGirsanovMeasure H T
  let ℱ := multiWienerFiltration κ
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH hbdd
  have hW_sm (k : κ) (u : ℝ≥0) : StronglyMeasurable[ℱ u] (multiGirsanovDrift H T k u) :=
    stronglyAdapted_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T k u
  induction M with
  | zero =>
    simp [Finset.univ_eq_empty]
  | succ M ih =>
    let t' : Fin (M + 1) → ℝ≥0 := fun j ↦ t j.castSucc
    have ht' : Monotone t' := fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    let c' : κ → Fin M → ℝ := fun k j ↦ c k j.castSucc
    have hih := ih ht' c' hA
    let s : ℝ≥0 := t (Fin.last M).castSucc
    let u : ℝ≥0 := t (Fin.last M).succ
    have hsu : s ≤ u := ht (Fin.castSucc_le_succ _)
    let θ : κ → ℝ := fun k ↦ c k (Fin.last M)
    have hmart := martingale_jointLevyComplexExp_multiGirsanovDrift_of_bdd_on_Ioc hH hbdd θ
    have hA_s : MeasurableSet[ℱ s] A := ℱ.mono (ht (Fin.zero_le _)) A hA
    let f₀ (ω : MultiWienerSpace κ) : ℂ := A.indicator (fun ω' ↦
      Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M, (c' k j : ℂ) *
        ((multiGirsanovDrift H T k (t' j.succ) ω' -
          multiGirsanovDrift H T k (t' j.castSucc) ω' : ℝ) : ℂ))) ω
    have hf₀_sm : StronglyMeasurable[ℱ s] f₀ := by
      refine (Complex.continuous_exp.comp_stronglyMeasurable ?_).indicator hA_s
      refine (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ?_).const_mul _
      have h1 : StronglyMeasurable[ℱ s] (multiGirsanovDrift H T k (t' j.succ)) :=
        (hW_sm k _).mono (ℱ.mono (ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.succ))))
      have h0 : StronglyMeasurable[ℱ s] (multiGirsanovDrift H T k (t' j.castSucc)) :=
        (hW_sm k _).mono (ℱ.mono (ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.castSucc))))
      exact (Complex.continuous_ofReal.comp_stronglyMeasurable (h1.sub h0)).const_mul _
    have hf₀_norm (ω : MultiWienerSpace κ) : ‖f₀ ω‖ ≤ 1 := by
      dsimp only [f₀]
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        have hcast : Complex.I * ∑ k : κ, ∑ j : Fin M, (c' k j : ℂ) *
            ((multiGirsanovDrift H T k (t' j.succ) ω -
              multiGirsanovDrift H T k (t' j.castSucc) ω : ℝ) : ℂ) =
            Complex.I * ((∑ k : κ, ∑ j : Fin M, c' k j *
              (multiGirsanovDrift H T k (t' j.succ) ω -
                multiGirsanovDrift H T k (t' j.castSucc) ω) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, norm_cexp_I_mul_ofReal]
      · rw [Set.indicator_of_notMem hω, norm_zero]; exact zero_le_one
    let g (ω : MultiWienerSpace κ) : ℂ :=
      Complex.exp (-(Complex.I * ∑ k : κ, (θ k : ℂ) *
        (multiGirsanovDrift H T k s ω : ℂ) + (1 / 2 : ℂ) * (∑ k : κ, (θ k : ℂ) ^ 2) * (u : ℂ)))
    have hg_sm : StronglyMeasurable[ℱ s] g := by
      refine Complex.continuous_exp.comp_stronglyMeasurable ?_
      exact (((Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        (Complex.continuous_ofReal.comp_stronglyMeasurable (hW_sm k s)).const_mul _).const_mul _)
        |>.add stronglyMeasurable_const).neg
    have hce_g : Q[fun ω ↦ g ω * jointLevyComplexExp θ (multiGirsanovDrift H T) u ω | ℱ s] =ᵐ[Q]
        fun ω ↦ g ω * jointLevyComplexExp θ (multiGirsanovDrift H T) s ω := by
      have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
        (ℱ.le s) hg_sm (hmart.integrable u) (Real.exp (-(1 / 2 * (∑ k : κ, θ k ^ 2) * (u : ℝ))))
        (.of_forall fun ω ↦ by
          dsimp only [g]; rw [Complex.norm_exp]
          refine le_of_eq (congrArg Real.exp ?_)
          have hcast : -(Complex.I * ∑ k : κ, (θ k : ℂ) * (multiGirsanovDrift H T k s ω : ℂ) +
              (1 / 2 : ℂ) * (∑ k : κ, (θ k : ℂ) ^ 2) * (u : ℂ)) =
              -(Complex.I * ((∑ k : κ, θ k * multiGirsanovDrift H T k s ω : ℝ) : ℂ) +
                ((1 / 2 * (∑ k : κ, θ k ^ 2) * (u : ℝ) : ℝ) : ℂ)) := by
            push_cast; rfl
          rw [hcast, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
            Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, zero_add, Complex.ofReal_re])
      filter_upwards [hpull, hmart.condExp_ae_eq hsu] with ω hp hm_ce
      dsimp only [ContinuousLinearMap.mul_apply'] at hp
      rw [hp, hm_ce]
    have hlhs_eq (ω : MultiWienerSpace κ) :
        g ω * jointLevyComplexExp θ (multiGirsanovDrift H T) u ω =
          Complex.exp (Complex.I * ∑ k : κ, (θ k : ℂ) *
            ((multiGirsanovDrift H T k u ω - multiGirsanovDrift H T k s ω : ℝ) : ℂ)) := by
      rw [jointLevyComplexExp_eq_exp]
      dsimp only [g]
      rw [← Complex.exp_add]
      congr 1
      simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
      ring
    have hrhs_eq (ω : MultiWienerSpace κ) :
        g ω * jointLevyComplexExp θ (multiGirsanovDrift H T) s ω =
          Complex.exp (-(1 / 2 : ℂ) * (∑ k : κ, (θ k : ℂ) ^ 2) *
            (((u : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      rw [jointLevyComplexExp_eq_exp]
      dsimp only [g]
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    let dLast (ω : MultiWienerSpace κ) : ℂ :=
      Complex.exp (Complex.I * ∑ k : κ, (θ k : ℂ) *
        ((multiGirsanovDrift H T k u ω - multiGirsanovDrift H T k s ω : ℝ) : ℂ))
    have hdLast_int : Integrable dLast Q :=
      Integrable.of_bound (by
        refine (Complex.continuous_exp.comp_stronglyMeasurable ?_).aestronglyMeasurable
        exact ((Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
          (Complex.continuous_ofReal.comp_stronglyMeasurable
            (((hW_sm k u).mono (ℱ.le u)).sub
              ((hW_sm k s).mono (ℱ.le s)))).const_mul _).const_mul _)) 1
        (.of_forall fun ω ↦ by
          dsimp only [dLast]
          have hcast : Complex.I * ∑ k : κ, (θ k : ℂ) *
              ((multiGirsanovDrift H T k u ω - multiGirsanovDrift H T k s ω : ℝ) : ℂ) =
              Complex.I * ((∑ k : κ, θ k *
                (multiGirsanovDrift H T k u ω - multiGirsanovDrift H T k s ω) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hcast, norm_cexp_I_mul_ofReal])
    have hce_dLast : Q[dLast | ℱ s] =ᵐ[Q]
        fun _ ↦ Complex.exp (-(1 / 2 : ℂ) * (∑ k : κ, (θ k : ℂ) ^ 2) *
          (((u : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      have hdLast_eq : dLast = fun ω ↦ g ω * jointLevyComplexExp θ (multiGirsanovDrift H T) u ω :=
        funext fun ω ↦ (hlhs_eq ω).symm
      rw [hdLast_eq]
      exact hce_g.trans (.of_forall hrhs_eq)
    have hce_prod := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (ℱ.le s) hf₀_sm hdLast_int 1 (.of_forall hf₀_norm)
    have hsum_split (ω : MultiWienerSpace κ) :
        A.indicator (fun ω' ↦ Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin (M + 1), (c k j : ℂ) *
          ((multiGirsanovDrift H T k (t j.succ) ω' -
            multiGirsanovDrift H T k (t j.castSucc) ω' : ℝ) : ℂ))) ω =
          f₀ ω * dLast ω := by
      by_cases hω : ω ∈ A
      · simp only [f₀, dLast, Set.indicator_of_mem hω, ← Complex.exp_add]
        congr 1
        simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib, mul_add]
        rfl
      · simp [f₀, hω]
    calc ∫ ω in A, Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin (M + 1), (c k j : ℂ) *
            ((multiGirsanovDrift H T k (t j.succ) ω -
              multiGirsanovDrift H T k (t j.castSucc) ω : ℝ) : ℂ)) ∂Q
        = ∫ ω, f₀ ω * dLast ω ∂Q := by
          rw [← integral_indicator (ℱ.le _ A hA)]; exact integral_congr_ae (.of_forall hsum_split)
      _ = ∫ ω, Q[fun ω' ↦ f₀ ω' * dLast ω' | ℱ s] ω ∂Q := (integral_condExp (ℱ.le s)).symm
      _ = ∫ ω, f₀ ω * Complex.exp (-(1 / 2 : ℂ) * (∑ k : κ, (θ k : ℂ) ^ 2) *
            (((u : ℝ) - (s : ℝ) : ℝ) : ℂ)) ∂Q := by
          refine integral_congr_ae ?_
          filter_upwards [hce_prod, hce_dLast] with ω hp hd
          dsimp only [ContinuousLinearMap.mul_apply'] at hp
          rw [hp, hd]
      _ = (∫ ω in A, Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M, (c' k j : ℂ) *
            ((multiGirsanovDrift H T k (t' j.succ) ω -
              multiGirsanovDrift H T k (t' j.castSucc) ω : ℝ) : ℂ)) ∂Q) *
            Complex.exp (-(1 / 2 : ℂ) * (∑ k : κ, (θ k : ℂ) ^ 2) *
              (((u : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
          rw [integral_mul_const, integral_indicator (ℱ.le _ A hA)]
      _ = ((Q.real A : ℂ) * ∏ j : Fin M, ∏ k : κ,
            Complex.exp (-(1 / 2 : ℂ) * (c' k j : ℂ) ^ 2 *
              (((t' j.succ : ℝ) - (t' j.castSucc : ℝ) : ℝ) : ℂ))) *
            ∏ k : κ, Complex.exp (-(1 / 2 : ℂ) * (θ k : ℂ) ^ 2 *
              (((u : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
          rw [hih]; congr 1
          rw [← Complex.exp_sum]
          congr 1; simp [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (Q.real A : ℂ) * ∏ j : Fin (M + 1), ∏ k : κ,
            Complex.exp (-(1 / 2 : ℂ) * (c k j : ℂ) ^ 2 *
              (((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ)) := by
          rw [mul_assoc, Fin.prod_univ_castSucc]; rfl

private lemma charFun_map_toLp_multiWienerSpace_eq {ι : Type*} [Fintype ι] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (θ : PiLp 2 (fun _ : ι ↦ ℝ)) :
    charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun i ↦ Y i ω))) θ =
      ∫ ω, Complex.exp (Complex.I * ∑ i : ι, ((θ.ofLp i : ℝ) : ℂ) * (Y i ω : ℂ)) ∂P := by
  have hm : Measurable (fun ω ↦ WithLp.toLp 2 (fun i ↦ Y i ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hY)
  rw [charFun_eq_integral_innerProbChar, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [BoundedContinuousFunction.innerProbChar_apply]
  have hre : ⟪WithLp.toLp 2 (fun i ↦ Y i ω), θ⟫_ℝ = ∑ i : ι, θ.ofLp i * Y i ω := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]
  rw [hre]; congr 1; push_cast; ring

/-- **Joint increment independence across coordinates and a monotone time grid under
`multiGirsanovMeasure H T`**: for any monotone `t : Fin (M + 1) → ℝ≥0`, the increments
`(k, j) ↦ (ω ↦ multiGirsanovDrift H T k (t j.succ) ω - multiGirsanovDrift H T k (t j.castSucc) ω)`
are mutually independent under `multiGirsanovMeasure H T`. -/
theorem iIndepFun_grid_sub_multiGirsanovDrift_of_bdd_on_Ioc {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K)
    {M : ℕ} {t : Fin (M + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun (p : κ × Fin M) (ω : MultiWienerSpace κ) ↦
        multiGirsanovDrift H T p.1 (t p.2.succ) ω - multiGirsanovDrift H T p.1 (t p.2.castSucc) ω)
      (multiGirsanovMeasure H T) := by
  classical
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH hbdd
  let Δ (p : κ × Fin M) (ω : MultiWienerSpace κ) : ℝ :=
    multiGirsanovDrift H T p.1 (t p.2.succ) ω - multiGirsanovDrift H T p.1 (t p.2.castSucc) ω
  have hΔ_m (p : κ × Fin M) : Measurable (Δ p) :=
    ((stronglyAdapted_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T p.1
      (t p.2.succ)).mono ((multiWienerFiltration κ).le _)).measurable.sub
      ((stronglyAdapted_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T p.1
        (t p.2.castSucc)).mono ((multiWienerFiltration κ).le _)).measurable
  rw [iIndepFun_iff_charFun_pi (fun p ↦ (hΔ_m p).aemeasurable)]
  intro θ
  rw [charFun_map_toLp_multiWienerSpace_eq Δ hΔ_m θ]
  have hcf_all :
      ∫ ω, Complex.exp (Complex.I * ∑ p : κ × Fin M, ((θ.ofLp p : ℝ) : ℂ) * (Δ p ω : ℂ)) ∂Q =
        ∏ j : Fin M, ∏ k : κ, Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp (k, j) : ℝ) : ℂ) ^ 2 *
          (((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ)) := by
    have hsum (ω : MultiWienerSpace κ) :
        (∑ p : κ × Fin M, ((θ.ofLp p : ℝ) : ℂ) * (Δ p ω : ℂ)) =
          ∑ k : κ, ∑ j : Fin M, ((θ.ofLp (k, j) : ℝ) : ℂ) * (Δ (k, j) ω : ℂ) :=
      Fintype.sum_prod_type _
    simp_rw [hsum]
    have hA := setIntegral_cexp_grid_sub_multiGirsanovDrift_of_bdd_on_Ioc hH hbdd ht
      (fun k j ↦ θ.ofLp (k, j)) (A := Set.univ) MeasurableSet.univ
    change ∫ ω in Set.univ, Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M,
        ((θ.ofLp (k, j) : ℝ) : ℂ) * (Δ (k, j) ω : ℂ)) ∂Q =
      (Q.real Set.univ : ℂ) * ∏ j : Fin M, ∏ k : κ,
        Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp (k, j) : ℝ) : ℂ) ^ 2 *
          (((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ)) at hA
    rwa [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] at hA
  have hcf_one (p : κ × Fin M) :
      charFun (Q.map (Δ p)) (θ.ofLp p) =
        Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp p : ℝ) : ℂ) ^ 2 *
          (((t p.2.succ : ℝ) - (t p.2.castSucc : ℝ) : ℝ) : ℂ)) := by
    have hlaw : HasLaw (Δ p) (gaussianReal 0 (t p.2.succ - t p.2.castSucc)) Q :=
      (isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc hH hbdd p.1).1.hasLaw_sub_of_le
        (ht (Fin.castSucc_le_succ p.2))
    rw [hlaw.map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul,
      NNReal.coe_sub (ht (Fin.castSucc_le_succ _))]
    congr 1; push_cast; ring
  rw [hcf_all]
  have hrhs : (∏ p : κ × Fin M, charFun (Q.map (Δ p)) (θ p)) =
      ∏ p : κ × Fin M, Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp p : ℝ) : ℂ) ^ 2 *
        (((t p.2.succ : ℝ) - (t p.2.castSucc : ℝ) : ℝ) : ℂ)) :=
    Finset.prod_congr rfl fun p _ ↦ hcf_one p
  rw [hrhs, Fintype.prod_prod_type, Finset.prod_comm]

/-- **Joint independence of coordinate Brownian increments under `multiGirsanovMeasure H T`**:
for any `s ≤ t`, `(k ↦ (ω ↦ multiGirsanovDrift H T k t ω - multiGirsanovDrift H T k s ω))` is
mutually independent across `k : κ` under `multiGirsanovMeasure H T`. -/
theorem iIndepFun_sub_multiGirsanovDrift_of_bdd_on_Ioc {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K)
    {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun (k : κ) (ω : MultiWienerSpace κ) ↦
        multiGirsanovDrift H T k t ω - multiGirsanovDrift H T k s ω)
      (multiGirsanovMeasure H T) := by
  let g : Fin 2 → ℝ≥0 := ![s, t]
  have hg : Monotone g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  have hind := iIndepFun_grid_sub_multiGirsanovDrift_of_bdd_on_Ioc hH hbdd hg
  exact hind.precomp (g := fun k : κ ↦ (k, (0 : Fin 1))) fun _ _ h ↦ congrArg Prod.fst h

end MultiGirsanovTheorem

/-! ### Section 2: Continuous Coordinatewise Path Map and Pushforward Law -/

section PathPushforward

/-- Convert a pathwise-continuous process `B : ℝ≥0 → Ω → ℝ` into a `SingleWienerSpace`-valued
random path `ℕ → C(unitInterval, ℝ)` by restricting `u ↦ B (n + u) ω - B n ω` to `[0, 1]` on each
integer interval `[n, n + 1]`. -/
def singleWienerOfContinuous {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (ω : Ω) : SingleWienerSpace := fun n ↦
  unitIntervalRestrict (fun t ω' ↦ B ((n : ℝ≥0) + t) ω' - B (n : ℝ≥0) ω')
    (fun ω' ↦ ((hcont ω').comp (continuous_const.add continuous_id)).sub continuous_const) ω

/-- Definitional unfolding lemma for `ProbabilityTheory.singleWienerOfContinuous`. -/
theorem singleWienerOfContinuous_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) :
    singleWienerOfContinuous B hcont = fun ω (n : ℕ) ↦
      unitIntervalRestrict (fun t ω' ↦ B ((n : ℝ≥0) + t) ω' - B (n : ℝ≥0) ω')
        (fun ω' ↦ ((hcont ω').comp (continuous_const.add continuous_id)).sub continuous_const)
        ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.singleWienerOfContinuous`. -/
@[simp]
theorem singleWienerOfContinuous_apply {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (ω : Ω) (n : ℕ) (u : unitInterval) :
    singleWienerOfContinuous B hcont ω n u =
      B ((n : ℝ≥0) + unitInterval.toNNReal u) ω - B (n : ℝ≥0) ω :=
  unitIntervalRestrict_apply _ _ ω u

/-- Evaluating `gluedWienerProcess t` on `singleWienerOfContinuous B hcont ω` recovers
`B t ω - B 0 ω` identically for all `t : ℝ≥0` and `ω : Ω`. -/
@[simp]
theorem gluedWienerProcess_singleWienerOfContinuous {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (t : ℝ≥0) (ω : Ω) :
    gluedWienerProcess t (singleWienerOfContinuous B hcont ω) = B t ω - B 0 ω := by
  let K : ℕ := ⌊(t : ℝ)⌋₊
  have htK : (K : ℝ≥0) ≤ t := NNReal.coe_le_coe.mp (Nat.floor_le t.coe_nonneg)
  have htK1 : t ≤ (K : ℝ≥0) + 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    exact (Nat.lt_floor_add_one (t : ℝ)).le
  rw [gluedWienerProcess_eq_on_Icc K (show t ∈ Set.Icc (K : ℝ≥0) ((K : ℝ≥0) + 1) from ⟨htK, htK1⟩)]
  have h1 : unitInterval.toNNReal 1 = 1 := by ext; rfl
  have h0 : unitInterval.toNNReal 0 = 0 := by ext; rfl
  have hstep (k : ℕ) :
      singleWienerOfContinuous B hcont ω k 1 - singleWienerOfContinuous B hcont ω k 0 =
        B ((k + 1 : ℕ) : ℝ≥0) ω - B (k : ℝ≥0) ω := by
    rw [singleWienerOfContinuous_apply, singleWienerOfContinuous_apply, h1, h0, add_zero,
      Nat.cast_add_one]
    ring
  let uRem : unitInterval :=
    ⟨(t : ℝ) - (K : ℝ), ⟨sub_nonneg.mpr (NNReal.coe_le_coe.mpr htK),
      sub_le_iff_le_add'.mpr (by exact_mod_cast htK1)⟩⟩
  have huRem : (K : ℝ≥0) + unitInterval.toNNReal uRem = t :=
    NNReal.eq (by change (K : ℝ) + ((t : ℝ) - (K : ℝ)) = (t : ℝ); ring)
  have hrem :
      singleWienerOfContinuous B hcont ω K uRem - singleWienerOfContinuous B hcont ω K 0 =
        B t ω - B (K : ℝ≥0) ω := by
    rw [singleWienerOfContinuous_apply, singleWienerOfContinuous_apply, huRem, h0, add_zero]
    ring
  simp_rw [hstep, Finset.sum_range_sub (fun k ↦ B (k : ℝ≥0) ω)]
  change B (K : ℝ≥0) ω - B ((0 : ℕ) : ℝ≥0) ω +
      (singleWienerOfContinuous B hcont ω K uRem - singleWienerOfContinuous B hcont ω K 0) =
    B t ω - B 0 ω
  rw [hrem, Nat.cast_zero]; ring

/-- Measurability of `singleWienerOfContinuous B hcont` into `SingleWienerSpace`. -/
@[fun_prop]
theorem measurable_singleWienerOfContinuous {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (fun t ↦ B t ω))
    (hmeas : ∀ t, Measurable (B t)) :
    Measurable (singleWienerOfContinuous B hcont) :=
  measurable_pi_iff.mpr fun n ↦
    measurable_unitIntervalRestrict _ fun t ↦ (hmeas ((n : ℝ≥0) + t)).sub (hmeas (n : ℝ≥0))

/-- Coordinatewise continuous path map sending a family of pathwise-continuous processes
`B : κ → ℝ≥0 → Ω → ℝ` to `MultiWienerSpace κ`. -/
def multiWienerOfContinuous {κ Ω : Type*} (B : κ → ℝ≥0 → Ω → ℝ)
    (hcont : ∀ k ω, Continuous (fun t ↦ B k t ω)) (ω : Ω) : MultiWienerSpace κ :=
  fun k ↦ singleWienerOfContinuous (B k) (hcont k) ω

/-- Definitional unfolding lemma for `ProbabilityTheory.multiWienerOfContinuous`. -/
theorem multiWienerOfContinuous_def {κ Ω : Type*} (B : κ → ℝ≥0 → Ω → ℝ)
    (hcont : ∀ k ω, Continuous (fun t ↦ B k t ω)) :
    multiWienerOfContinuous B hcont = fun ω k ↦ singleWienerOfContinuous (B k) (hcont k) ω := rfl

/-- Pointwise evaluation of `ProbabilityTheory.multiWienerOfContinuous`. -/
@[simp, grind =]
theorem multiWienerOfContinuous_apply {κ Ω : Type*} (B : κ → ℝ≥0 → Ω → ℝ)
    (hcont : ∀ k ω, Continuous (fun t ↦ B k t ω)) (ω : Ω) (k : κ) :
    multiWienerOfContinuous B hcont ω k = singleWienerOfContinuous (B k) (hcont k) ω := rfl

/-- Evaluating `multiWienerCoord k t` on `multiWienerOfContinuous B hcont ω` recovers
`B k t ω - B k 0 ω`. -/
@[simp]
theorem multiWienerCoord_multiWienerOfContinuous {κ Ω : Type*} (B : κ → ℝ≥0 → Ω → ℝ)
    (hcont : ∀ k ω, Continuous (fun t ↦ B k t ω)) (k : κ) (t : ℝ≥0) (ω : Ω) :
    multiWienerCoord k t (multiWienerOfContinuous B hcont ω) = B k t ω - B k 0 ω :=
  gluedWienerProcess_singleWienerOfContinuous (B k) (hcont k) t ω

/-- Measurability of `multiWienerOfContinuous B hcont` into `MultiWienerSpace κ`. -/
@[fun_prop]
theorem measurable_multiWienerOfContinuous {κ Ω : Type*} [MeasurableSpace Ω]
    {B : κ → ℝ≥0 → Ω → ℝ} (hcont : ∀ k ω, Continuous (fun t ↦ B k t ω))
    (hmeas : ∀ k t, Measurable (B k t)) :
    Measurable (multiWienerOfContinuous B hcont) :=
  measurable_pi_iff.mpr fun k ↦ measurable_singleWienerOfContinuous (hcont k) (hmeas k)

private lemma sum_indicator_Ico_sub_eq {a b M : ℕ} (hab : a ≤ b) (hbM : b ≤ M) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range M, if a ≤ j ∧ j < b then f (j + 1) - f j else 0) = f b - f a := by
  have hsplit : (Finset.range M).filter (fun j ↦ a ≤ j ∧ j < b) = Finset.Ico a b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans_le hbM, h⟩⟩
  rw [← Finset.sum_filter, hsplit]
  have hIco : Finset.Ico a b = (Finset.range (b - a)).map ⟨(a + ·), add_right_injective a⟩ := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨haj, hjb⟩ ↦ ⟨j - a, by omega, by omega⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩; omega
  rw [hIco, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have htele := Finset.sum_range_sub (fun i ↦ f (a + i)) (b - a)
  have heq : (∑ i ∈ Finset.range (b - a), (f (a + i + 1) - f (a + i))) =
      ∑ i ∈ Finset.range (b - a), (f (a + (i + 1)) - f (a + i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_assoc]
  rw [heq, htele, Nat.add_sub_of_le hab, Nat.add_zero]

private lemma measurable_multiGirsanovDrift {κ : Type*}
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k)) (T : ℝ≥0)
    (k : κ) (t : ℝ≥0) :
    Measurable (multiGirsanovDrift H T k t) :=
  ((stronglyAdapted_multiGirsanovDrift hH T k t).mono
    ((multiWienerFiltration κ).le t)).measurable

private lemma iIndepFun_evalFinset_multiWienerOfContinuous_drift {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K)
    (hcont : ∀ k ω, Continuous (fun t ↦ multiGirsanovDrift H T k t ω))
    (N : ℕ) (J : Finset unitInterval) :
    iIndepFun (fun (p : κ × Fin N) (ω : MultiWienerSpace κ) ↦
        ContinuousMap.evalFinset J (multiWienerOfContinuous (multiGirsanovDrift H T) hcont ω p.1
          p.2.val))
      (multiGirsanovMeasure H T) := by
  classical
  let Q := multiGirsanovMeasure H T
  let Φ := multiWienerOfContinuous (multiGirsanovDrift H T) hcont
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH hbdd
  have hW_m := measurable_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T
  let X (p : κ × Fin N) (ω : MultiWienerSpace κ) : PiLp 2 (fun _ : J ↦ ℝ) :=
    WithLp.toLp 2 (fun u : J ↦ Φ ω p.1 p.2.val u.val)
  have hX_m (p : κ × Fin N) : Measurable (X p) := by
    refine (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun u ↦ ?_)
    have heval : (fun ω ↦ Φ ω p.1 p.2.val u.val) =
        fun ω ↦ multiGirsanovDrift H T p.1 ((p.2.val : ℝ≥0) + unitInterval.toNNReal u.val) ω -
          multiGirsanovDrift H T p.1 (p.2.val : ℝ≥0) ω := by
      ext ω; simp [Φ]
    rw [heval]
    exact (hW_m p.1 _).sub (hW_m p.1 _)
  have heq_eval :
      (fun (p : κ × Fin N) (ω : MultiWienerSpace κ) ↦
        ContinuousMap.evalFinset J (Φ ω p.1 p.2.val)) =
      fun p ↦ (WithLp.ofLp (p := 2) (V := J → ℝ)) ∘ X p := by
    ext p ω u; simp [X, ContinuousMap.evalFinset_apply]
  have hind_X : iIndepFun X Q := by
    rw [iIndepFun_iff_charFun_pi (fun p ↦ (hX_m p).aemeasurable)]
    intro θ
    let S : Finset ℝ≥0 :=
      (Finset.range (N + 1)).image (fun n : ℕ ↦ (n : ℝ≥0)) ∪
        ((Finset.range N).product J).image
          (fun p : ℕ × unitInterval ↦ (p.1 : ℝ≥0) + unitInterval.toNNReal p.2)
    have h0_mem : (0 : ℝ≥0) ∈ S :=
      Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), Nat.cast_zero⟩)
    obtain ⟨M, hS_card⟩ : ∃ M : ℕ, S.card = M + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨0, h0_mem⟩)
    let g : Fin (M + 1) → ℝ≥0 := S.orderEmbOfFin hS_card
    have hg_strict : StrictMono g := (S.orderEmbOfFin hS_card).strictMono
    have h_img_g : ∀ x ∈ S, ∃ i : Fin (M + 1), g i = x := fun x hx ↦ by
      have hx' : x ∈ Set.range (S.orderEmbOfFin hS_card) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact hx'
    let idx (x : ℝ≥0) (hx : x ∈ S) : Fin (M + 1) := (h_img_g x hx).choose
    have hidx (x : ℝ≥0) (hx : x ∈ S) : g (idx x hx) = x := (h_img_g x hx).choose_spec
    have h_nat_mem (n : ℕ) (hn : n ≤ N) : (n : ℝ≥0) ∈ S :=
      Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)
    have h_pt_mem (n : Fin N) (u : J) : (n.val : ℝ≥0) + unitInterval.toNNReal u.val ∈ S :=
      Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(n.val, u.val),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr n.isLt, u.property⟩, rfl⟩)
    let aIdx (n : Fin N) : Fin (M + 1) := idx (n.val : ℝ≥0) (h_nat_mem n.val n.isLt.le)
    let bIdx (n : Fin N) (u : J) : Fin (M + 1) :=
      idx ((n.val : ℝ≥0) + unitInterval.toNNReal u.val) (h_pt_mem n u)
    let a1Idx (n : Fin N) : Fin (M + 1) :=
        idx ((n.val + 1 : ℕ) : ℝ≥0) (h_nat_mem (n.val + 1) n.isLt)
    have hga (n : Fin N) : g (aIdx n) = (n.val : ℝ≥0) :=
        hidx (n.val : ℝ≥0) (h_nat_mem n.val n.isLt.le)
    have hgb (n : Fin N) (u : J) : g (bIdx n u) = (n.val : ℝ≥0) + unitInterval.toNNReal u.val :=
      hidx ((n.val : ℝ≥0) + unitInterval.toNNReal u.val) (h_pt_mem n u)
    have hga1 (n : Fin N) : g (a1Idx n) = ((n.val + 1 : ℕ) : ℝ≥0) :=
      hidx ((n.val + 1 : ℕ) : ℝ≥0) (h_nat_mem (n.val + 1) n.isLt)
    have h_step_le (n : Fin N) (u : J) : aIdx n ≤ bIdx n u ∧ bIdx n u ≤ a1Idx n := by
      refine ⟨hg_strict.le_iff_le.mp ?_, hg_strict.le_iff_le.mp ?_⟩
      · rw [hga, hgb]; exact le_self_add
      · rw [hgb, hga1, Nat.cast_add_one]
        exact add_le_add_right
          (show unitInterval.toNNReal u.val ≤
              1 from NNReal.coe_le_coe.mp u.val.property.2) (n.val : ℝ≥0)
    let w (n : Fin N) (u : J) (j : Fin M) : ℝ :=
      if (aIdx n).val ≤ j.val ∧ j.val < (bIdx n u).val then 1 else 0
    have hΦ_sum (k : κ) (n : Fin N) (u : J) (ω : MultiWienerSpace κ) :
        Φ ω k n.val u.val = ∑ j : Fin M, w n u j *
          (multiGirsanovDrift H T k (g j.succ) ω -
            multiGirsanovDrift H T k (g j.castSucc) ω) := by
      let fExt (i : ℕ) : ℝ :=
        if hi : i ≤ M then multiGirsanovDrift H T k (g ⟨i, Nat.lt_succ_of_le hi⟩) ω else 0
      have hterm (j : Fin M) :
          w n u j *
              (multiGirsanovDrift H T k (g j.succ) ω -
                multiGirsanovDrift H T k (g j.castSucc) ω) =
            if (aIdx n).val ≤ j.val ∧
                j.val < (bIdx n u).val then fExt (j.val + 1) - fExt j.val else 0 := by
        dsimp only [w]
        split_ifs with h
        · rw [one_mul]; dsimp only [fExt]
          rw [dite_eq_left (Nat.succ_le_of_lt j.isLt), dite_eq_left j.isLt.le]; rfl
        · rw [zero_mul]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range
        (fun j ↦ if (aIdx n).val ≤ j ∧ j < (bIdx n u).val then fExt (j + 1) - fExt j else 0),
        sum_indicator_Ico_sub_eq (h_step_le n u).1 (Nat.le_of_lt_succ (bIdx n u).isLt)]
      dsimp only [fExt]
      rw [dite_eq_left (Nat.le_of_lt_succ (bIdx n u).isLt),
        dite_eq_left (Nat.le_of_lt_succ (aIdx n).isLt)]
      have hb_eq : (⟨(bIdx n u).val, Nat.lt_succ_of_le (Nat.le_of_lt_succ (bIdx n u).isLt)⟩ :
          Fin (M + 1)) = bIdx n u := Fin.ext rfl
      have ha_eq : (⟨(aIdx n).val, Nat.lt_succ_of_le (Nat.le_of_lt_succ (aIdx n).isLt)⟩ :
          Fin (M + 1)) = aIdx n := Fin.ext rfl
      rw [hb_eq, ha_eq, hgb, hga]
      dsimp only [Φ]
      rw [multiWienerOfContinuous_apply, singleWienerOfContinuous_apply]
    let C (k : κ) (n : Fin N) (j : Fin M) : ℝ :=
      ∑ u : J, (θ.ofLp (k, n)).ofLp u * w n u j
    have hC_zero_outside (k : κ) (n : Fin N) (j : Fin M)
        (hj : ¬ ((aIdx n).val ≤ j.val ∧ j.val < (a1Idx n).val)) : C k n j = 0 := by
      dsimp only [C]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hw0 : w n u j = 0 := by
        dsimp only [w]
        exact ite_eq_right_iff.mpr fun h ↦
          absurd ⟨h.1, lt_of_lt_of_le h.2 (h_step_le n u).2⟩ hj
      rw [hw0, mul_zero]
    have hC_disj_sq (k : κ) (j : Fin M) :
        (∑ n : Fin N, C k n j) ^ 2 = ∑ n : Fin N, (C k n j) ^ 2 := by
      by_cases hex : ∃ n : Fin N, (aIdx n).val ≤ j.val ∧ j.val < (a1Idx n).val
      · obtain ⟨n₀, hn₀⟩ := hex
        have huniq (n : Fin N) (hn : n ≠ n₀) : C k n j = 0 := by
          refine hC_zero_outside k n j fun h ↦ ?_
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hn) with hlt | hgt
          · have hle_idx : a1Idx n ≤ aIdx n₀ := by
              refine hg_strict.le_iff_le.mp ?_
              rw [hga1, hga]
              exact_mod_cast (Nat.succ_le_of_lt hlt : n.val + 1 ≤ n₀.val)
            exact (lt_of_lt_of_le h.2 hle_idx).not_ge hn₀.1
          · have hle_idx : a1Idx n₀ ≤ aIdx n := by
              refine hg_strict.le_iff_le.mp ?_
              rw [hga1, hga]
              exact_mod_cast (Nat.succ_le_of_lt hgt : n₀.val + 1 ≤ n.val)
            exact (lt_of_lt_of_le hn₀.2 hle_idx).not_ge h.1
        rw [Finset.sum_eq_single n₀ (fun n _ hn ↦ huniq n hn)
            (fun h ↦ absurd (Finset.mem_univ n₀) h),
          Finset.sum_eq_single n₀ (fun n _ hn ↦ by rw [huniq n hn, zero_pow two_ne_zero])
            (fun h ↦ absurd (Finset.mem_univ n₀) h)]
      · rw [Finset.sum_eq_zero fun n _ ↦ hC_zero_outside k n j (fun h ↦ hex ⟨n, h⟩),
          Finset.sum_eq_zero fun n _ ↦ by
            rw [hC_zero_outside k n j (fun h ↦ hex ⟨n, h⟩), zero_pow two_ne_zero],
          zero_pow two_ne_zero]
    have hinner_p (p : κ × Fin N) (ω : MultiWienerSpace κ) :
        ⟪X p ω, θ.ofLp p⟫_ℝ = ∑ j : Fin M, C p.1 p.2 j *
          (multiGirsanovDrift H T p.1 (g j.succ) ω -
            multiGirsanovDrift H T p.1 (g j.castSucc) ω) := by
      have h1 : ⟪X p ω, θ.ofLp p⟫_ℝ = ∑ u : J, (θ.ofLp p).ofLp u * Φ ω p.1 p.2.val u.val := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun u _ ↦ by simp [X, RCLike.inner_apply]
      rw [h1]
      simp_rw [hΦ_sum p.1 p.2, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [C, Finset.sum_mul, mul_assoc]
    have hcf_joint :
        charFun (Q.map (fun ω ↦ WithLp.toLp 2 (fun p : κ × Fin N ↦ X p ω))) θ =
          ∏ j : Fin M, ∏ k : κ, Complex.exp (-(1 / 2 : ℂ) *
            ((∑ n : Fin N, C k n j : ℝ) : ℂ) ^ 2 *
            (((g j.succ : ℝ) - (g j.castSucc : ℝ) : ℝ) : ℂ)) := by
      have hm_all : Measurable (fun ω ↦ WithLp.toLp 2 (fun p : κ × Fin N ↦ X p ω)) :=
        (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr hX_m)
      rw [charFun_eq_integral_innerProbChar, integral_map hm_all.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      have hint_eq : (fun ω ↦ (BoundedContinuousFunction.innerProbChar θ)
            (WithLp.toLp 2 (fun p : κ × Fin N ↦ X p ω))) =
          fun ω ↦ Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M,
            ((∑ n : Fin N, C k n j : ℝ) : ℂ) *
            ((multiGirsanovDrift H T k (g j.succ) ω -
              multiGirsanovDrift H T k (g j.castSucc) ω : ℝ) : ℂ)) := by
        ext ω
        rw [BoundedContinuousFunction.innerProbChar_apply]
        have hre : ⟪WithLp.toLp 2 (fun p : κ × Fin N ↦ X p ω), θ⟫_ℝ =
            ∑ k : κ, ∑ j : Fin M, (∑ n : Fin N, C k n j) *
              (multiGirsanovDrift H T k (g j.succ) ω -
                multiGirsanovDrift H T k (g j.castSucc) ω) := by
          rw [PiLp.inner_apply]
          simp_rw [hinner_p]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ∑ n : Fin N, C k n j *
              (multiGirsanovDrift H T k (g j.succ) ω - multiGirsanovDrift H T k (g j.castSucc) ω) =
            (∑ n : Fin N, C k n j) *
              (multiGirsanovDrift H T k (g j.succ) ω - multiGirsanovDrift H T k (g j.castSucc) ω)
          exact (Finset.sum_mul Finset.univ (fun n ↦ C k n j) _).symm
        rw [hre]; congr 1; push_cast; ring
      simp_rw [hint_eq]
      have hgrid := setIntegral_cexp_grid_sub_multiGirsanovDrift_of_bdd_on_Ioc hH hbdd
        hg_strict.monotone (fun k j ↦ ∑ n : Fin N, C k n j) (A := Set.univ) MeasurableSet.univ
      change ∫ ω in Set.univ, Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M,
          ((∑ n : Fin N, C k n j : ℝ) : ℂ) *
            ((multiGirsanovDrift H T k (g j.succ) ω -
              multiGirsanovDrift H T k (g j.castSucc) ω : ℝ) : ℂ)) ∂Q =
        (Q.real Set.univ : ℂ) * _ at hgrid
      rwa [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] at hgrid
    have hcf_marg (p : κ × Fin N) :
        charFun (Q.map (X p)) (θ p) =
          ∏ j : Fin M, Complex.exp (-(1 / 2 : ℂ) * (C p.1 p.2 j : ℂ) ^ 2 *
            (((g j.succ : ℝ) - (g j.castSucc : ℝ) : ℝ) : ℂ)) := by
      rw [charFun_eq_integral_innerProbChar, integral_map (hX_m p).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      let c_p (k : κ) (j : Fin M) : ℝ := if k = p.1 then C p.1 p.2 j else 0
      have hint_eq : (fun ω ↦ (BoundedContinuousFunction.innerProbChar (θ p)) (X p ω)) =
          fun ω ↦ Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M, (c_p k j : ℂ) *
            ((multiGirsanovDrift H T k (g j.succ) ω -
              multiGirsanovDrift H T k (g j.castSucc) ω : ℝ) : ℂ)) := by
        ext ω
        rw [BoundedContinuousFunction.innerProbChar_apply]
        change Complex.exp (↑⟪X p ω, θ.ofLp p⟫_ℝ * Complex.I) = _
        rw [hinner_p p ω]
        have hsum_k : (∑ k : κ, ∑ j : Fin M, (c_p k j : ℂ) *
            ((multiGirsanovDrift H T k (g j.succ) ω -
              multiGirsanovDrift H T k (g j.castSucc) ω : ℝ) : ℂ)) =
            ∑ j : Fin M, (C p.1 p.2 j : ℂ) *
              ((multiGirsanovDrift H T p.1 (g j.succ) ω -
                multiGirsanovDrift H T p.1 (g j.castSucc) ω : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single p.1]
          · exact Finset.sum_congr rfl fun j _ ↦ by simp [c_p]
          · intro k _ hk; exact Finset.sum_eq_zero fun j _ ↦ by simp [c_p, hk]
          · intro h; exact absurd (Finset.mem_univ p.1) h
        rw [hsum_k]; congr 1; push_cast; ring
      simp_rw [hint_eq]
      have hgrid := setIntegral_cexp_grid_sub_multiGirsanovDrift_of_bdd_on_Ioc hH hbdd
        hg_strict.monotone c_p (A := Set.univ) MeasurableSet.univ
      change ∫ ω in Set.univ, Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M, (c_p k j : ℂ) *
          ((multiGirsanovDrift H T k (g j.succ) ω -
            multiGirsanovDrift H T k (g j.castSucc) ω : ℝ) : ℂ)) ∂Q =
        (Q.real Set.univ : ℂ) * _ at hgrid
      rw [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] at hgrid
      rw [hgrid]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_eq_single p.1]
      · simp [c_p]
      · intro k _ hk; simp [c_p, hk]
      · intro h; exact absurd (Finset.mem_univ p.1) h
    rw [hcf_joint]
    have hrhs : (∏ p : κ × Fin N, charFun (Q.map (X p)) (θ p)) =
        ∏ j : Fin M, ∏ p : κ × Fin N, Complex.exp (-(1 / 2 : ℂ) * (C p.1 p.2 j : ℂ) ^ 2 *
          (((g j.succ : ℝ) - (g j.castSucc : ℝ) : ℝ) : ℂ)) := by
      rw [← Finset.prod_comm]
      exact Finset.prod_congr rfl fun p _ ↦ hcf_marg p
    rw [hrhs]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_sum]
    congr 1
    rw [← Complex.ofReal_pow, hC_disj_sq k j, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Complex.ofReal_pow]
  have hind_comp := hind_X.comp (fun _ ↦ WithLp.ofLp (p := 2) (V := J → ℝ))
    (fun _ ↦ (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ)).measurable)
  change iIndepFun (fun (p : κ × Fin N) (ω : MultiWienerSpace κ) ↦
    ContinuousMap.evalFinset J (Φ ω p.1 p.2.val)) Q
  rwa [heq_eval]

/-- **Mutual independence of all coordinate-interval drifted paths `(k, n) ↦ Φ ω k n` under
`multiGirsanovMeasure H T`**: the `C(unitInterval, ℝ)`-valued random paths
`u ↦ W^{H, k}_{n + u} - W^{H, k}_n` are mutually independent across `(k, n) : κ × ℕ` under
`multiGirsanovMeasure H T`. -/
theorem iIndepFun_multiWienerOfContinuous_drift {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K)
    (hcont : ∀ k ω, Continuous (fun t ↦ multiGirsanovDrift H T k t ω)) :
    iIndepFun (fun (p : κ × ℕ) (ω : MultiWienerSpace κ) ↦
        multiWienerOfContinuous (multiGirsanovDrift H T) hcont ω p.1 p.2)
      (multiGirsanovMeasure H T) := by
  classical
  let Q := multiGirsanovMeasure H T
  let Φ := multiWienerOfContinuous (multiGirsanovDrift H T) hcont
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH hbdd
  have hW_m := measurable_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T
  have hΦ_m (p : κ × ℕ) : Measurable (fun ω ↦ Φ ω p.1 p.2) :=
    (measurable_pi_apply p.2).comp
      ((measurable_pi_apply p.1).comp (measurable_multiWienerOfContinuous hcont hW_m))
  let cylSet : Set (Set C(unitInterval, ℝ)) :=
    {E | ∃ (J : Finset unitInterval) (B : Set (J → ℝ)),
      MeasurableSet B ∧ E = ContinuousMap.evalFinset J ⁻¹' B}
  have hcyl_pi : IsPiSystem cylSet := by
    rintro _ ⟨J₁, B₁, hB₁, rfl⟩ _ ⟨J₂, B₂, hB₂, rfl⟩ _
    let J := J₁ ∪ J₂
    let r₁ : (J → ℝ) → (J₁ → ℝ) := fun f u ↦ f ⟨u.val, Finset.mem_union_left J₂ u.property⟩
    let r₂ : (J → ℝ) → (J₂ → ℝ) := fun f u ↦ f ⟨u.val, Finset.mem_union_right J₁ u.property⟩
    have hr₁ : Measurable r₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hr₂ : Measurable r₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    refine ⟨J, r₁ ⁻¹' B₁ ∩ r₂ ⁻¹' B₂, (hr₁ hB₁).inter (hr₂ hB₂), ?_⟩
    ext γ
    have he1 : r₁ (ContinuousMap.evalFinset J γ) = ContinuousMap.evalFinset J₁ γ := by
      ext u; simp [r₁, ContinuousMap.evalFinset_apply]
    have he2 : r₂ (ContinuousMap.evalFinset J γ) = ContinuousMap.evalFinset J₂ γ := by
      ext u; simp [r₂, ContinuousMap.evalFinset_apply]
    simp [he1, he2]
  have hcyl_gen :
      (ContinuousMap.measurableSpace : MeasurableSpace C(unitInterval, ℝ)) =
        MeasurableSpace.generateFrom cylSet := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ, iSup_le_iff]
      rintro ⟨u, -⟩ _ ⟨A, hA, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{u},
        (fun f : ({u} : Finset unitInterval) → ℝ ↦ f ⟨u, Finset.mem_singleton_self u⟩) ⁻¹' A,
        (measurable_pi_apply _) hA, ?_⟩
      ext γ; simp [ContinuousMap.evalFinset_apply]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨J, B, hB, rfl⟩
      exact (ContinuousMap.measurable_evalFinset J) hB
  let π (p : κ × ℕ) : Set (Set (MultiWienerSpace κ)) :=
    (Set.preimage fun ω ↦ Φ ω p.1 p.2) '' cylSet
  have hπ_pi (p : κ × ℕ) : IsPiSystem (π p) := by
    rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩ hne
    have hE_ne : (E₁ ∩ E₂).Nonempty := by
      obtain ⟨ω, h1, h2⟩ := hne; exact ⟨Φ ω p.1 p.2, h1, h2⟩
    exact ⟨E₁ ∩ E₂, hcyl_pi E₁ hE₁ E₂ hE₂ hE_ne, rfl⟩
  have hπ_gen (p : κ × ℕ) :
      MeasurableSpace.comap (fun ω ↦ Φ ω p.1 p.2) ContinuousMap.measurableSpace =
        MeasurableSpace.generateFrom (π p) := by
    rw [hcyl_gen, MeasurableSpace.comap_generateFrom]
  rw [iIndepFun_iff_iIndep]
  refine iIndepSets.iIndep (fun p ↦ (hΦ_m p).comap_le) π hπ_pi hπ_gen ?_
  rw [iIndepSets_iff]
  intro s f hf
  have hex (p : κ × ℕ) :
      ∃ (J : Finset unitInterval) (B : Set (J → ℝ)), MeasurableSet B ∧
        (p ∈ s → f p = (fun ω ↦ ContinuousMap.evalFinset J (Φ ω p.1 p.2)) ⁻¹' B) := by
    by_cases hp : p ∈ s
    · obtain ⟨E, ⟨J, B, hB, rfl⟩, hfp⟩ := hf p hp
      exact ⟨J, B, hB, fun _ ↦ hfp.symm⟩
    · exact ⟨∅, Set.univ, MeasurableSet.univ, fun h ↦ absurd h hp⟩
  choose Jf Bf hBf_m hfp_eq using hex
  let J : Finset unitInterval := s.biUnion Jf
  let N : ℕ := (s.sup Prod.snd) + 1
  have hp_lt_N {p : κ × ℕ} (hp : p ∈ s) : p.2 < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp)
  have hind_NJ := iIndepFun_evalFinset_multiWienerOfContinuous_drift hH hbdd hcont N J
  let emb (p : s) : κ × Fin N := (p.val.1, ⟨p.val.2, hp_lt_N p.property⟩)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨k₁, n₁⟩, h₁⟩ ⟨⟨k₂, n₂⟩, h₂⟩ h
    have hk : k₁ = k₂ := congrArg Prod.fst h
    have hn : n₁ = n₂ := congrArg (fun x : κ × Fin N ↦ x.2.val) h
    subst hk hn; rfl
  have hind_s := hind_NJ.precomp hemb_inj
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_s
  let B' (p : s) : Set (J → ℝ) :=
    (fun g : J → ℝ ↦ fun u : Jf p.val ↦ g ⟨u.val, Finset.mem_biUnion.mpr ⟨p.val, p.property,
        u.property⟩⟩) ⁻¹'
      Bf p.val
  have hB'_m (p : s) : MeasurableSet (B' p) :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) (hBf_m p.val)
  have hpre_eq (p : s) :
      f p.val = (fun ω ↦ ContinuousMap.evalFinset J (Φ ω p.val.1 p.val.2)) ⁻¹' B' p := by
    rw [hfp_eq p.val p.property]
    ext ω
    change ContinuousMap.evalFinset (Jf p.val) (Φ ω p.val.1 p.val.2) ∈ Bf p.val ↔
      (fun u : Jf p.val ↦ ContinuousMap.evalFinset J (Φ ω p.val.1 p.val.2)
        ⟨u.val, Finset.mem_biUnion.mpr ⟨p.val, p.property, u.property⟩⟩) ∈ Bf p.val
    have hev : (fun u : Jf p.val ↦ ContinuousMap.evalFinset J (Φ ω p.val.1 p.val.2)
          ⟨u.val, Finset.mem_biUnion.mpr ⟨p.val, p.property, u.property⟩⟩) =
        ContinuousMap.evalFinset (Jf p.val) (Φ ω p.val.1 p.val.2) := by
      ext u; simp [ContinuousMap.evalFinset_apply]
    rw [hev]
  have hinter_eq : (⋂ p ∈ s, f p) =
      ⋂ p ∈ (Finset.univ : Finset s),
        (fun ω ↦ ContinuousMap.evalFinset J (Φ ω (emb p).1 (emb p).2.val)) ⁻¹' B' p := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Subtype.forall]
    exact forall_congr' fun p ↦ forall_congr' fun hp ↦ by rw [hpre_eq ⟨p, hp⟩]
  have hprod_eq : (∏ p ∈ (Finset.univ : Finset s),
        Q ((fun ω ↦ ContinuousMap.evalFinset J (Φ ω (emb p).1 (emb p).2.val)) ⁻¹' B' p)) =
      ∏ p ∈ s, Q (f p) := by
    rw [← Finset.prod_attach s]
    exact Finset.prod_congr rfl fun p _ ↦ congrArg Q (hpre_eq p).symm
  rw [hinter_eq, hind_s Finset.univ (fun p _ ↦ hB'_m p), hprod_eq]

/-- **Pushforward of `multiGirsanovMeasure H T` to `multiWienerMeasure κ`**: under boundedness of
`H` on `(0, T] × Ω`, pushing forward `multiGirsanovMeasure H T` along the continuous coordinatewise
drifted path map `multiWienerOfContinuous (multiGirsanovDrift H T) hcont` recovers the canonical
product Wiener measure `multiWienerMeasure κ`. -/
theorem map_multiGirsanovDrift_eq_multiWienerMeasure {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K)
    (hcont : ∀ k ω, Continuous (fun t ↦ multiGirsanovDrift H T k t ω) :=
      fun k ↦ continuous_multiGirsanovDrift_of_bdd_on_Ioc
        (fun j ↦ (hH j).isStronglyPredictable) hbdd k) :
    (multiGirsanovMeasure H T).map (multiWienerOfContinuous (multiGirsanovDrift H T) hcont) =
      multiWienerMeasure κ := by
  let Q := multiGirsanovMeasure H T
  let Φ := multiWienerOfContinuous (multiGirsanovDrift H T) hcont
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH hbdd
  have hW_m := measurable_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T
  have hΦ_m : Measurable Φ := measurable_multiWienerOfContinuous hcont hW_m
  let Z (p : κ × ℕ) (ω : MultiWienerSpace κ) : C(unitInterval, ℝ) := Φ ω p.1 p.2
  have hZ_m (p : κ × ℕ) : Measurable (Z p) :=
    (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp hΦ_m)
  have hZ_ind : iIndepFun Z Q := iIndepFun_multiWienerOfContinuous_drift hH hbdd hcont
  have hZ_law (p : κ × ℕ) : Q.map (Z p) = stdWienerMeasure := by
    have hpre_k : IsPreBrownianReal (multiGirsanovDrift H T p.1) Q :=
      (isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc hH hbdd p.1).2.toIsPreBrownianReal
    have hshift : IsPreBrownianReal
        (fun t ω ↦ multiGirsanovDrift H T p.1 ((p.2 : ℝ≥0) + t) ω -
          multiGirsanovDrift H T p.1 (p.2 : ℝ≥0) ω) Q :=
      hpre_k.shift (p.2 : ℝ≥0)
    exact (hasLaw_unitIntervalRestrict_stdWienerMeasure hshift
      (fun ω ↦ ((hcont p.1 ω).comp (continuous_const.add continuous_id)).sub
        continuous_const)).map_eq
  have hcomp : Φ = (MeasurableEquiv.curry κ ℕ C(unitInterval, ℝ)) ∘ (fun ω p ↦ Z p ω) := rfl
  change Q.map Φ = multiWienerMeasure κ
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry κ ℕ C(unitInterval, ℝ)).measurable
      (measurable_pi_iff.mpr hZ_m),
    hZ_ind.map_fun_eq_infinitePi_map hZ_m]
  simp_rw [hZ_law]
  rw [Measure.infinitePi_map_curry (fun _ _ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))),
    ← stdWienerInfinitePi_def, Measure.infinitePi_eq_pi, multiWienerMeasure_def]

end PathPushforward

/-! ### Section 3: Deterministic Cameron–Martin Specialization and `Fin 2` Witness -/

section CameronMartinAndWitness

/-- Every deterministic function `h : ℝ≥0 → ℝ` in `MemLp · 2 (timeMeasure T)` for all `T : ℝ≥0`
lifts to a `BrownianIntegrable` integrand `(t, _) ↦ h t` on any finite-measure filtered space. -/
theorem brownianIntegrable_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {h : ℝ≥0 → ℝ}
    (hh_meas : Measurable h) (hh_L2 : ∀ T : ℝ≥0, MemLp h 2 (timeMeasure T)) :
    BrownianIntegrable ℱ P (fun t _ ↦ h t) :=
  brownianIntegrable_fst hh_meas hh_L2

/-- **Deterministic Cameron–Martin Radon–Nikodym formula (general `L²` form)**: for deterministic
measurable drifts `h : κ → ℝ≥0 → ℝ` with `h k ∈ L²(timeMeasure t)` for all `t`, the
multi-dimensional Doléans–Dade density `multiStochasticExp (fun k s _ ↦ h k s) T` equals
$$\exp\!\left(\sum_{k \in \kappa} \int_0^T h_k(s) \, \mathrm{d}W^{(k)}_s
  - \frac{1}{2} \sum_{k \in \kappa} \int_0^T h_k(s)^2 \, \mathrm{d}s\right)$$
almost surely under `multiWienerMeasure κ`. -/
theorem multiStochasticExp_deterministic_ae_eq {κ : Type*} [Fintype κ]
    {h : κ → ℝ≥0 → ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_L2 : ∀ k (T : ℝ≥0), MemLp (h k) 2 (timeMeasure T)) (T : ℝ≥0) :
    multiStochasticExp (fun k s (_ : MultiWienerSpace κ) ↦ h k s) T =ᵐ[multiWienerMeasure κ]
      fun ω ↦ Real.exp (multiItoIntegral (fun k s _ ↦ h k s) T ω -
        (1 / 2) * ∑ k : κ, ∫ s in Set.Ioc 0 T, (h k s) ^ 2 ∂nnvolume) := by
  let P := multiWienerMeasure κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hbi (k : κ) : BrownianIntegrable (multiWienerFiltration κ) P (fun s _ ↦ h k s) :=
    brownianIntegrable_fst (hh_meas k) (hh_L2 k)
  have hall_L : ∀ᵐ ω ∂P, ∀ k : κ,
      (hW k).localItoIntegral (fun s _ ↦ h k s) T ω = (hW k).itoIntegral (fun s _ ↦ h k s) T ω :=
    ae_all_iff.mpr fun k ↦
      ((hW k).localItoIntegral_eq_itoIntegral_indist (hc k) (hbi k)).ae_eq_eval T
  filter_upwards [hall_L] with ω hω
  rw [multiStochasticExp_apply, multiItoIntegral_apply]
  have hprod : (∏ k : κ, (hW k).stochasticExp (fun s _ ↦ h k s) T ω) =
      ∏ k : κ, Real.exp ((hW k).itoIntegral (fun s _ ↦ h k s) T ω -
        (1 / 2) * ∫ s in Set.Ioc 0 T, (h k s) ^ 2 ∂nnvolume) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [(hW k).stochasticExp_apply, hω k, itoQuadVar_apply]
  rw [hprod, ← Real.exp_sum]; congr 1; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma itoIntegral_contDiff_deterministic_ae_eq {κ : Type*} [Fintype κ]
    (k : κ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (T : ℝ≥0) :
    (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral
        (fun s (_ : MultiWienerSpace κ) ↦ φ (s : ℝ)) T =ᵐ[multiWienerMeasure κ]
      fun ω ↦ φ (T : ℝ) * multiWienerCoord k T ω -
        ∫ s in Set.Ioc 0 T, deriv φ (s : ℝ) * multiWienerCoord k s ω ∂nnvolume := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hbi : BrownianIntegrable ℱ P (fun s (_ : MultiWienerSpace κ) ↦ φ (s : ℝ)) :=
    brownianIntegrable_of_local_bound
      (StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hφ_cont.comp NNReal.continuous_coe))
      fun S ↦ by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hφ_cont.continuousOn (s := Set.Icc 0 (S : ℝ)))
        exact ⟨M, fun t ht _ ↦ by
          simpa only [Real.norm_eq_abs] using hM (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩⟩
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT_pos
  · filter_upwards [hW.itoIntegral_zero_ae_eq hc hbi] with ω h0; simp [h0]
  have hT_real : (0 : ℝ) < T := by exact_mod_cast hT_pos
  let τ (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) * T / (m + 1)
  let a (m j : ℕ) (_ : MultiWienerSpace κ) : ℝ := φ (τ m j : ℝ)
  have hτ_mono (m : ℕ) : Monotone (τ m) := fun i j hij ↦ by dsimp only [τ]; gcongr
  have hτ0 (m : ℕ) : τ m 0 = 0 := by simp [τ]
  have hτ_end (m : ℕ) : τ m (m + 1) = T := by
    ext
    simp only [τ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have ha_sm (m j : ℕ) (_ : j < m + 1) : StronglyMeasurable[ℱ (τ m j)] (a m j) :=
    stronglyMeasurable_const
  have ha_L2 (m j : ℕ) (_ : j < m + 1) : MemLp (a m j) 2 P := memLp_const _
  have herr : Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - φ (p.1 : ℝ)) 2
      ((timeMeasure T).prod P)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    let rε : ℝ := if ε = ⊤ then 1 else ε.toReal / (2 * Real.sqrt T + 1)
    have hrε_pos : 0 < rε := by
      dsimp only [rε]; split_ifs with htop
      · exact zero_lt_one
      · exact div_pos (ENNReal.toReal_pos hε.ne' htop) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
        (s := Set.Icc 0 (T : ℝ))) rε hrε_pos
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hae_Ioc : ∀ᵐ p : ℝ≥0 × MultiWienerSpace κ ∂((timeMeasure T).prod P),
        p.1 ∈ Set.Ioc 0 T :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (by rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc)
    have hpt_bd : ∀ᵐ p : ℝ≥0 × MultiWienerSpace κ ∂((timeMeasure T).prod P),
        ‖simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - φ (p.1 : ℝ)‖ ≤ rε := by
      filter_upwards [hae_Ioc] with ⟨s, ω⟩ hs
      have hs' : s ∈ Set.Ioc (τ m 0) (τ m (m + 1)) := by rwa [hτ0 m, hτ_end m]
      obtain ⟨j, hj, hsj⟩ := exists_lt_mem_Ioc_of_mem_Ioc hs'
      change ‖simpleHolding (τ m) (m + 1) (a m) s ω - φ (s : ℝ)‖ ≤ rε
      rw [simpleHolding_of_mem_Ioc ((hτ_mono m).monotoneOn _) hj hsj]
      have hdist : dist (τ m j : ℝ) (s : ℝ) < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hsj.1))]
        have hstep : (τ m (j + 1) : ℝ) - (τ m j : ℝ) = (T : ℝ) / ((m : ℝ) + 1) := by
          simp only [τ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
            NNReal.coe_one, Nat.cast_add, Nat.cast_one]; ring
        have hmesh : (T : ℝ) / ((m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : (T : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
          have h2 : (N : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm.trans (Nat.le_succ m)
          nlinarith
        linarith [NNReal.coe_le_coe.mpr hsj.2]
      exact (hδ (τ m j : ℝ) ⟨(τ m j).coe_nonneg,
          NNReal.coe_le_coe.mpr ((hτ_mono m hj.le).trans_eq (hτ_end m))⟩
        (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ hdist).le
    have hmeas_diff : AEStronglyMeasurable
        (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - φ (p.1 : ℝ))
        ((timeMeasure T).prod P) :=
      (((brownianIntegrable_simpleHolding (ha_sm m) (ha_L2 m)).sub hbi).memLp_timeMeasure
        T).aestronglyMeasurable
    have hle_const :
        eLpNorm (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - φ (p.1 : ℝ)) 2 ((timeMeasure T).prod P) ≤
        eLpNorm (fun _ : ℝ≥0 × MultiWienerSpace κ ↦ rε) 2 ((timeMeasure T).prod P) :=
      eLpNorm_mono_ae hmeas_diff
        (hpt_bd.mono fun _ hp ↦ hp.trans (by rw [Real.norm_eq_abs, abs_of_pos hrε_pos]))
    refine hle_const.trans ?_
    rw [eLpNorm_const' rε (by norm_num) (by norm_num), ← Set.univ_prod_univ, Measure.prod_prod,
      timeMeasure_univ, measure_univ, mul_one, Real.eNorm_eq_ofReal hrε_pos.le]
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact le_top
    · rw [← ENNReal.ofReal_coe_nnreal, ENNReal.toReal_ofNat,
        ENNReal.ofReal_rpow_of_nonneg T.coe_nonneg (by positivity),
        ← ENNReal.ofReal_mul hrε_pos.le, ← Real.sqrt_eq_rpow]
      have hle_real : rε * Real.sqrt (T : ℝ) ≤ ε.toReal := by
        dsimp only [rε]; rw [ite_eq_right htop]
        have h2 : (ε.toReal / (2 * Real.sqrt (T : ℝ) + 1)) * Real.sqrt (T : ℝ) ≤
            (ε.toReal / (2 * Real.sqrt (T : ℝ) + 1)) * (2 * Real.sqrt (T : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (T : ℝ)])
            (div_nonneg ENNReal.toReal_nonneg (by positivity))
        rwa [div_mul_cancel₀ _ (by positivity)] at h2
      exact (ENNReal.ofReal_le_ofReal hle_real).trans_eq (ENNReal.ofReal_toReal htop)
  have hL2_lim := (hW.isBrownianItoIntegral_itoIntegral hc hbi).tendsto_simpleGains T
    (fun m ↦ m + 1) τ a (fun m ↦ (hτ_mono m).monotoneOn _) ha_sm ha_L2 herr
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL2_lim).exists_seq_tendsto_ae
  have hpt_lim (ω : MultiWienerSpace κ) :
      Tendsto (fun m ↦ simpleGains (τ m) (m + 1) (a m) (multiWienerCoord k) T ω) atTop
        (𝓝 (φ (T : ℝ) * multiWienerCoord k T ω -
          ∫ s in Set.Ioc 0 T, deriv φ (s : ℝ) * multiWienerCoord k s ω ∂nnvolume)) := by
    let Wω (u : ℝ) : ℝ := multiWienerCoord k u.toNNReal ω
    have hWω_cont : Continuous Wω :=
      (continuous_multiWienerCoord k ω).comp continuous_real_toNNReal
    have hsbp (m : ℕ) :
        simpleGains (τ m) (m + 1) (a m) (multiWienerCoord k) T ω =
          φ (T : ℝ) * multiWienerCoord k T ω -
            ∑ j ∈ Finset.range (m + 1),
              (φ (τ m (j + 1) : ℝ) - φ (τ m j : ℝ)) * multiWienerCoord k (τ m (j + 1)) ω := by
      have hgains : simpleGains (τ m) (m + 1) (a m) (multiWienerCoord k) T ω =
          ∑ j ∈ Finset.range (m + 1), φ (τ m j : ℝ) *
            (multiWienerCoord k (τ m (j + 1)) ω - multiWienerCoord k (τ m j) ω) := by
        rw [simpleGains_def]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : τ m (j + 1) ≤ T :=
          (hτ_mono m (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans_eq (hτ_end m)
        rw [min_eq_left hj1, min_eq_left ((hτ_mono m (Nat.le_succ j)).trans hj1)]
      rw [hgains]
      have htele : ∀ n : ℕ,
          (∑ j ∈ Finset.range n, φ (τ m j : ℝ) *
            (multiWienerCoord k (τ m (j + 1)) ω - multiWienerCoord k (τ m j) ω)) =
          φ (τ m n : ℝ) * multiWienerCoord k (τ m n) ω -
            φ (τ m 0 : ℝ) * multiWienerCoord k (τ m 0) ω -
            ∑ j ∈ Finset.range n,
              (φ (τ m (j + 1) : ℝ) - φ (τ m j : ℝ)) * multiWienerCoord k (τ m (j + 1)) ω := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
      rw [htele (m + 1), hτ_end m, hτ0 m, multiWienerCoord_zero, mul_zero, sub_zero]
    simp_rw [hsbp]
    have hint_eq : ∫ s in Set.Ioc 0 T, deriv φ (s : ℝ) * multiWienerCoord k s ω ∂nnvolume =
        ∫ u in (0 : ℝ)..(T : ℝ), deriv φ u * Wω u := by
      rw [intervalIntegral.integral_of_le T.coe_nonneg]
      have hmap := map_coe_nnvolume
      have h1 : ∫ u in Set.Ioc (0 : ℝ) (T : ℝ), deriv φ u * Wω u =
          ∫ u in Set.Ioc (0 : ℝ) (T : ℝ), deriv φ u * Wω u
            ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
        rw [hmap, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]
      rw [h1, setIntegral_map measurableSet_Ioc
        (f := fun u : ℝ ↦ deriv φ u * Wω u) (hφ'_cont.mul hWω_cont).aestronglyMeasurable
        NNReal.continuous_coe.aemeasurable]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp [Wω]
    rw [hint_eq]
    refine tendsto_const_nhds.sub ?_
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨Cφ', hCφ'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image hφ'_cont
      |>.isBounded.exists_norm_le
    let K' : ℝ := max Cφ' 0 + 1
    have hK'_pos : 0 < K' := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hWω_cont.continuousOn
        (s := Set.Icc (0 : ℝ) T)) (ε / (2 * K' * T)) (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hmesh : (T : ℝ) / ((m : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (T : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
      have h2 : (N : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm.trans (Nat.le_succ m)
      nlinarith
    have hsum_int :
        (∑ j ∈ Finset.range (m + 1),
          (φ (τ m (j + 1) : ℝ) - φ (τ m j : ℝ)) * multiWienerCoord k (τ m (j + 1)) ω) =
        ∑ j ∈ Finset.range (m + 1),
          ∫ u in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv φ u * Wω (τ m (j + 1) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_deriv_eq_sub (fun u _ ↦ (hφ.differentiable one_ne_zero) u)
            (hφ'_cont.intervalIntegrable _ _)]
        simp [Wω]
    have hsplit : (∫ u in (0 : ℝ)..(T : ℝ), deriv φ u * Wω u) =
        ∑ j ∈ Finset.range (m + 1),
          ∫ u in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv φ u * Wω u := by
      rw [show (0 : ℝ) = (τ m 0 : ℝ) by simp [hτ0 m],
        show (T : ℝ) = (τ m (m + 1) : ℝ) by simp [hτ_end m]]
      exact (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j ↦ (τ m j : ℝ)) (f := fun u ↦ deriv φ u * Wω u)
        fun j _ ↦ (hφ'_cont.mul hWω_cont).intervalIntegrable _ _).symm
    rw [Real.dist_eq, hsum_int, hsplit, ← Finset.sum_sub_distrib]
    have hcell (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
        |(∫ u in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv φ u * Wω (τ m (j + 1) : ℝ)) -
          ∫ u in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv φ u * Wω u| ≤
        (ε / (2 * T)) * ((τ m (j + 1) : ℝ) - (τ m j : ℝ)) := by
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      have hj_le : (τ m j : ℝ) ≤ (τ m (j + 1) : ℝ) := by exact_mod_cast hτ_mono m (Nat.le_succ j)
      have hint_sub := (intervalIntegral.integral_sub (μ := (volume : Measure ℝ))
        (a := (τ m j : ℝ)) (b := (τ m (j + 1) : ℝ))
        (f := fun u ↦ deriv φ u * Wω (τ m (j + 1) : ℝ)) (g := fun u ↦ deriv φ u * Wω u)
        ((hφ'_cont.mul continuous_const).intervalIntegrable (μ := (volume : Measure ℝ)) _ _)
        ((hφ'_cont.mul hWω_cont).intervalIntegrable (μ := (volume : Measure ℝ)) _ _)).symm
      rw [hint_sub, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hj_le)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [Set.uIoc_of_le hj_le] at hu
      have hj1_T : (τ m (j + 1) : ℝ) ≤ T := by
        rw [← hτ_end m]; exact_mod_cast hτ_mono m hj_lt
      have hu_Icc : u ∈ Set.Icc (0 : ℝ) T :=
        ⟨(τ m j).coe_nonneg.trans hu.1.le, hu.2.trans hj1_T⟩
      have hj1_Icc : (τ m (j + 1) : ℝ) ∈ Set.Icc (0 : ℝ) T :=
        ⟨(τ m (j + 1)).coe_nonneg, hj1_T⟩
      have hdist : dist (τ m (j + 1) : ℝ) u < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
        have hstep : (τ m (j + 1) : ℝ) - (τ m j : ℝ) = (T : ℝ) / ((m : ℝ) + 1) := by
          simp only [τ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
            NNReal.coe_one, Nat.cast_add, Nat.cast_one]; ring
        linarith [hu.1, hstep, hmesh]
      have hW_diff : |Wω (τ m (j + 1) : ℝ) - Wω u| ≤ ε / (2 * K' * T) := by
        have hdist_lt := hδ _ hj1_Icc _ hu_Icc hdist
        rw [Real.dist_eq] at hdist_lt
        exact hdist_lt.le
      have hφ'_bd : |deriv φ u| ≤ K' := by
        have h1 : ‖deriv φ u‖ ≤ Cφ' := hCφ' (deriv φ u) ⟨u, hu_Icc, rfl⟩
        rw [Real.norm_eq_abs] at h1; linarith [le_max_left Cφ' 0]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      calc |deriv φ u| * |Wω (τ m (j + 1) : ℝ) - Wω u|
          ≤ K' * (ε / (2 * K' * T)) := mul_le_mul hφ'_bd hW_diff (abs_nonneg _) hK'_pos.le
        _ = ε / (2 * T) := by field_simp
    calc |∑ j ∈ Finset.range (m + 1),
          ((∫ u in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv φ u * Wω (τ m (j + 1) : ℝ)) -
            ∫ u in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv φ u * Wω u)|
        ≤ ∑ j ∈ Finset.range (m + 1),
          |(∫ u in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv φ u * Wω (τ m (j + 1) : ℝ)) -
            ∫ u in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv φ u * Wω u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (m + 1), (ε / (2 * T)) * ((τ m (j + 1) : ℝ) - (τ m j : ℝ)) :=
          Finset.sum_le_sum hcell
      _ = (ε / (2 * T)) * ((τ m (m + 1) : ℝ) - (τ m 0 : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (τ m j : ℝ))]
      _ = ε / 2 := by rw [hτ_end m, hτ0 m, NNReal.coe_zero, sub_zero]; field_simp
      _ < ε := half_lt_self hε
  filter_upwards [hψ_ae] with ω hω_L2
  exact tendsto_nhds_unique hω_L2 ((hpt_lim ω).comp hψ_mono.tendsto_atTop)

/-- **Deterministic `C¹` Cameron–Martin integration-by-parts formula**: for `C¹` deterministic
drifts `φ : κ → ℝ → ℝ`, `multiStochasticExp (fun k s _ ↦ φ k s) T` equals
$$\exp\!\left(\sum_{k \in \kappa} \Bigl(\varphi_k(T)\,W^{(k)}_T
  - \int_0^T \varphi_k'(s)\,W^{(k)}_s\,\mathrm{d}s\Bigr)
  - \frac{1}{2}\sum_{k \in \kappa} \int_0^T \varphi_k(s)^2\,\mathrm{d}s\right)$$
almost surely under `multiWienerMeasure κ`. -/
theorem multiStochasticExp_contDiff_deterministic_ae_eq {κ : Type*} [Fintype κ]
    {φ : κ → ℝ → ℝ} (hφ : ∀ k, ContDiff ℝ 1 (φ k)) (T : ℝ≥0) :
    multiStochasticExp (fun k (s : ℝ≥0) (_ : MultiWienerSpace κ) ↦ φ k (s : ℝ)) T =ᵐ[
        multiWienerMeasure κ]
      fun ω ↦ Real.exp ((∑ k : κ, (φ k (T : ℝ) * multiWienerCoord k T ω -
          ∫ s in Set.Ioc 0 T, deriv (φ k) (s : ℝ) * multiWienerCoord k s ω ∂nnvolume)) -
        (1 / 2) * ∑ k : κ, ∫ s in Set.Ioc 0 T, (φ k (s : ℝ)) ^ 2 ∂nnvolume) := by
  have hh_cont (k : κ) : Continuous (fun s : ℝ≥0 ↦ φ k (s : ℝ)) :=
    (hφ k).continuous.comp NNReal.continuous_coe
  have hh_L2 (k : κ) (S : ℝ≥0) : MemLp (fun s : ℝ≥0 ↦ φ k (s : ℝ)) 2 (timeMeasure S) := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := S)).image (hh_cont k))
      |>.isBounded.exists_norm_le
    refine MemLp.of_bound (hh_cont k).aestronglyMeasurable (max C 0) ?_
    have hae : ∀ᵐ s ∂timeMeasure S, s ∈ Set.Ioc 0 S := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hae] with s hs
    exact (hC (φ k (s : ℝ)) ⟨s, ⟨zero_le, hs.2⟩, rfl⟩).trans (le_max_left C 0)
  have hdet := multiStochasticExp_deterministic_ae_eq (κ := κ)
    (fun k ↦ (hh_cont k).measurable) hh_L2 T
  have hall_ibp : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ k : κ,
      (isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k).itoIntegral
          (fun s _ ↦ φ k (s : ℝ)) T ω =
        φ k (T : ℝ) * multiWienerCoord k T ω -
          ∫ s in Set.Ioc 0 T, deriv (φ k) (s : ℝ) * multiWienerCoord k s ω ∂nnvolume :=
    ae_all_iff.mpr fun k ↦ itoIntegral_contDiff_deterministic_ae_eq k (hφ k) T
  filter_upwards [hdet, hall_ibp] with ω hd hi
  rw [hd, multiItoIntegral_apply]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ hi k

/-- **Constant-drift Cameron–Martin formula**: for a constant drift vector `c : κ → ℝ`,
`multiStochasticExp (fun k _ _ ↦ c k)` is indistinguishable under `multiWienerMeasure κ` from
`fun t ω ↦ Real.exp ((∑ k, c k * multiWienerCoord k t ω) - (1 / 2) * (∑ k, c k ^ 2) * t)`. -/
theorem multiStochasticExp_const_indist {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    multiStochasticExp (fun k _ (_ : MultiWienerSpace κ) ↦ c k) ≡ᵐ[multiWienerMeasure κ]
      fun t ω ↦ Real.exp ((∑ k : κ, c k * multiWienerCoord k t ω) -
        (1 / 2) * (∑ k : κ, (c k) ^ 2) * (t : ℝ)) := by
  have hall : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ (k : κ) (t : ℝ≥0),
      (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (fun _ _ ↦ c k) t ω =
        exponentialMartingale (c k) (multiWienerCoord k) t ω :=
    ae_all_iff.mpr fun k ↦
      (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp_const_indist
        (.of_forall (continuous_multiWienerCoord k)) (c k)
  filter_upwards [hall] with ω hω t
  rw [multiStochasticExp_apply]
  have hprod : (∏ k : κ,
        (isFilteredPreBrownianReal_multiWienerCoord k).stochasticExp (fun _ _ ↦ c k) t ω) =
      ∏ k : κ, Real.exp (c k * multiWienerCoord k t ω - ((1 / 2) * (c k) ^ 2) * (t : ℝ)) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [hω k t, exponentialMartingale_def]; congr 1; ring
  rw [hprod, ← Real.exp_sum]; congr 1
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Explicit formula for `multiGirsanovDrift` with a constant drift vector `c : κ → ℝ`. -/
theorem multiGirsanovDrift_const {κ : Type*} (c : κ → ℝ) (T : ℝ≥0) (k : κ) (t : ℝ≥0)
    (ω : MultiWienerSpace κ) :
    multiGirsanovDrift (fun j _ (_ : MultiWienerSpace κ) ↦ c j) T k t ω =
      multiWienerCoord k t ω - c k * (min t T : ℝ) := by
  rw [multiGirsanovDrift_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
    tsub_zero, ENNReal.coe_toReal, NNReal.coe_min, mul_comm]

/-- **Canonical `[Nontrivial]` two-coordinate witness on `MultiWienerSpace (Fin 2)`**:
for the constant drift `c = ![1, -1]` over horizon `T = 1` on `MultiWienerSpace (Fin 2)`, `Q` is a
probability measure mutually absolutely continuous with `multiWienerMeasure (Fin 2)`, both drifted
coordinates are continuous filtered Brownian motions under `Q` with mutually independent increments
whose path pushforward recovers `multiWienerMeasure (Fin 2)`, the terminal density equals
`exp (W^{(0)}_1 - W^{(1)}_1 - 1)` a.s., and neither drifted/original coordinate is pre-Brownian
under the opposite measure. -/
theorem exists_multiWiener_fin2_girsanov_witness :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    let c : Fin 2 → ℝ := ![1, -1]
    let H : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun k _ _ ↦ c k
    let P := multiWienerMeasure (Fin 2)
    let Q := multiGirsanovMeasure H 1
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    (∀ k : Fin 2, IsFilteredPreBrownianReal (multiWienerFiltration (Fin 2))
      (multiGirsanovDrift H 1 k) Q ∧ IsBrownianReal (multiGirsanovDrift H 1 k) Q) ∧
    (∀ {s t : ℝ≥0}, s ≤ t →
      iIndepFun (fun (k : Fin 2) ω ↦ multiGirsanovDrift H 1 k t ω - multiGirsanovDrift H 1 k s ω)
        Q) ∧
    (∃ hcont : ∀ (k : Fin 2) ω, Continuous (fun t ↦ multiGirsanovDrift H 1 k t ω),
      Q.map (multiWienerOfContinuous (multiGirsanovDrift H 1) hcont) = P) ∧
    (multiStochasticExp H 1 =ᵐ[P] fun ω ↦
      Real.exp (multiWienerCoord 0 1 ω - multiWienerCoord 1 1 ω - 1)) ∧
    (∀ k : Fin 2, ¬ IsPreBrownianReal (multiGirsanovDrift H 1 k) P) ∧
    (∀ k : Fin 2, ¬ IsPreBrownianReal (multiWienerCoord k) Q) := by
  let c : Fin 2 → ℝ := ![1, -1]
  let H : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun k _ _ ↦ c k
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let Q := multiGirsanovMeasure H 1
  have hnt : Nontrivial (MultiWienerSpace (Fin 2)) :=
    ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0,
      fun _ _ ↦ ContinuousMap.const unitInterval 1, fun h ↦ by
        have h01 := congrArg (fun ω : MultiWienerSpace (Fin 2) ↦ ω 0 0 0) h; norm_num at h01⟩
  have hH_loc (k : Fin 2) : LocallyBrownianIntegrable ℱ P (H k) :=
    ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const (c k)⟩).locallyBrownianIntegrable
  have hbdd : ∀ (k : Fin 2), ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ ω, |H k s ω| ≤ 1 := by
    intro k _ _ _; fin_cases k <;> simp [H, c]
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH_loc hbdd
  have hQP : Q ≪ P := multiGirsanovMeasure_absolutelyContinuous H 1
  have hPQ : P ≪ Q :=
    absolutelyContinuous_multiGirsanovMeasure (fun k ↦ (hH_loc k).isStronglyPredictable) 1
  have hBM (k : Fin 2) := isFilteredPreBrownianReal_multiGirsanovDrift_of_bdd_on_Ioc hH_loc hbdd k
  have hcont (k : Fin 2) :=
    continuous_multiGirsanovDrift_of_bdd_on_Ioc (fun j ↦ (hH_loc j).isStronglyPredictable) hbdd k
  have hmap : Q.map (multiWienerOfContinuous (multiGirsanovDrift H 1) hcont) = P :=
    map_multiGirsanovDrift_eq_multiWienerMeasure hH_loc hbdd hcont
  have hZ_ae : multiStochasticExp H 1 =ᵐ[P] fun ω ↦
      Real.exp (multiWienerCoord 0 1 ω - multiWienerCoord 1 1 ω - 1) := by
    refine ((multiStochasticExp_const_indist c).ae_eq_eval 1).mono fun ω hω ↦ ?_
    rw [hω]; refine congrArg Real.exp ?_; simp [Fin.sum_univ_two, c]; ring
  have hmean_zero_of_pre {μ : Measure (MultiWienerSpace (Fin 2))}
      {X : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} (hX : IsPreBrownianReal X μ) :
      ∫ ω, X 1 ω ∂μ = 0 := by
    have hlaw := hX.hasLaw_eval 1
    have hid := integral_map hlaw.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [← hid, hlaw.map_eq, integral_id_gaussianReal]
  have hc_ne_zero (k : Fin 2) : c k ≠ 0 := by fin_cases k <;> simp [c]
  have hnot_P (k : Fin 2) : ¬ IsPreBrownianReal (multiGirsanovDrift H 1 k) P := by
    intro hP
    have hm0 := hmean_zero_of_pre hP
    have hWk_pre : IsPreBrownianReal (multiWienerCoord k) P :=
      (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal
    have hWk_int : Integrable (multiWienerCoord k 1) P :=
      ((hWk_pre.hasLaw_eval 1).memLp (memLp_id_gaussianReal 1)).integrable le_rfl
    have hdrift_eq : multiGirsanovDrift H 1 k 1 = fun ω ↦ multiWienerCoord k 1 ω - c k := by
      ext ω; simpa [H] using multiGirsanovDrift_const c 1 k 1 ω
    rw [hdrift_eq, integral_sub hWk_int (integrable_const (c k)), hmean_zero_of_pre hWk_pre,
      integral_const, probReal_univ, one_smul, zero_sub, neg_eq_zero] at hm0
    exact hc_ne_zero k hm0
  have hnot_Q (k : Fin 2) : ¬ IsPreBrownianReal (multiWienerCoord k) Q := by
    intro hQ
    have hm0 := hmean_zero_of_pre hQ
    have hWQ_pre : IsPreBrownianReal (multiGirsanovDrift H 1 k) Q := (hBM k).1.toIsPreBrownianReal
    have hWQ_int : Integrable (multiGirsanovDrift H 1 k 1) Q :=
      ((hWQ_pre.hasLaw_eval 1).memLp (memLp_id_gaussianReal 1)).integrable le_rfl
    have hW_eq : multiWienerCoord k 1 = fun ω ↦ multiGirsanovDrift H 1 k 1 ω + c k := by
      ext ω; linarith [show multiGirsanovDrift H 1 k 1 ω = multiWienerCoord k 1 ω - c k by
        simpa [H] using multiGirsanovDrift_const c 1 k 1 ω]
    rw [hW_eq, integral_add hWQ_int (integrable_const (c k)), hmean_zero_of_pre hWQ_pre,
      integral_const, probReal_univ, one_smul, zero_add] at hm0
    exact hc_ne_zero k hm0
  exact ⟨hnt, hQ_prob, hQP, hPQ, hBM,
    fun hst ↦ iIndepFun_sub_multiGirsanovDrift_of_bdd_on_Ioc hH_loc hbdd hst,
    ⟨hcont, hmap⟩, hZ_ae, hnot_P, hnot_Q⟩

end CameronMartinAndWitness

end ProbabilityTheory

end
