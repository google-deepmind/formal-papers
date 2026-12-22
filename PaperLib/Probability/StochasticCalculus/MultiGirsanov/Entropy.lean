module

public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Novikov
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Multi-Dimensional Girsanov Path Law, Relative Entropy, and Pinsker Inequalities

Building on the multi-dimensional Novikov criterion in
`PaperLib.Probability.StochasticCalculus.MultiGirsanov.Novikov`, this module proves joint
increment independence and canonical path-space pushforward invariance under `multiGirsanovMeasure`,
computes the exact Kullback–Leibler divergence (relative entropy) between `multiGirsanovMeasure H T`
and `multiWienerMeasure κ`, and derives Cameron–Martin relative entropies, Donsker–Varadhan
variational bounds, Pinsker total-variation inequalities, and a two-coordinate witness.

## Main declarations

* `ProbabilityTheory.setIntegral_cexp_grid_sub_multiGirsanovDrift_of_novikov`,
  `ProbabilityTheory.iIndepFun_grid_sub_multiGirsanovDrift_of_novikov`,
  `ProbabilityTheory.iIndepFun_sub_multiGirsanovDrift_of_novikov`,
  `ProbabilityTheory.map_multiGirsanovDrift_eq_multiWienerMeasure_of_novikov`.
* `ProbabilityTheory.llr_multiGirsanovMeasure`,
  `ProbabilityTheory.klDiv_multiGirsanovMeasure_eq`,
  `ProbabilityTheory.klDiv_multiGirsanovMeasure_ne_top_iff`,
  `ProbabilityTheory.klDiv_multiGirsanovMeasure_eq_of_integrable`,
  `ProbabilityTheory.toReal_klDiv_multiGirsanovMeasure_eq`,
  `ProbabilityTheory.klDiv_multiGirsanovMeasure_eq_of_bdd_on_Ioc`,
  `ProbabilityTheory.klDiv_multiGirsanovMeasure_deterministic_eq`,
  `ProbabilityTheory.klDiv_multiGirsanovMeasure_const_eq`,
  `ProbabilityTheory.integral_sub_log_integral_exp_le_multiGirsanov_entropy`,
  `ProbabilityTheory.integral_mul_measureReal_sub_le_multiGirsanov_entropy`,
  `ProbabilityTheory.etvDist_sq_multiGirsanovMeasure_le`,
  `ProbabilityTheory.tvDist_sq_multiGirsanovMeasure_le`,
  `ProbabilityTheory.measureReal_sub_sq_multiGirsanovMeasure_le`,
  `ProbabilityTheory.exists_multiWiener_fin2_girsanov_entropy_witness`.

## References

* Bo Yuan, Qinsheng Zhang, Yongxin Chen, *An optimal control approach to particle filtering on
  Lie groups*, arXiv:2212.02324 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset InformationTheory MeasureTheory ProbabilityTheory
  Set Topology TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Section 1: Joint Increment Independence and Path-Space Pushforward Law -/

section MultiNovikovPathLaw

private lemma norm_cexp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_im, sub_self, Real.exp_zero]

private lemma tendsto_setIntegral_of_norm_le_eq_integral {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → α → E} {g : α → E}
    {u : ℕ → α → ℝ} {v : α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : AEStronglyMeasurable g μ) (hu : ∀ n, Integrable (u n) μ) (hv : Integrable v μ)
    (hfb : ∀ n, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ u n ω) (hgb : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ v ω)
    (hfl : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hul : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 (v ω)))
    (hint : ∀ n, ∫ ω, u n ω ∂μ = ∫ ω, v ω ∂μ) (s : Set α) :
    Tendsto (fun n ↦ ∫ ω in s, f n ω ∂μ) atTop (𝓝 (∫ ω in s, g ω ∂μ)) := by
  have h0 : Tendsto (fun n ↦ ∫ ω, ‖f n ω - g ω‖ ∂μ) atTop (𝓝 0) :=
    tendsto_integral_norm_of_norm_le_of_tendsto_integral (.of_forall fun n ↦ (hf n).sub hg)
      (.of_forall fun n ↦ (hu n).add hv) (hv.add hv)
      (.of_forall fun n ↦ (hfb n).mp (hgb.mono fun _ h2 h1 ↦
        (norm_sub_le _ _).trans (add_le_add h1 h2)))
      (hfl.mono fun ω h ↦ by simpa only [sub_self] using h.sub_const (g ω))
      (hul.mono fun _ h ↦ h.add tendsto_const_nhds)
      (tendsto_const_nhds.congr fun n ↦ by
        simp only [Pi.add_apply, integral_add hv hv, integral_add (hu n) hv, hint n])
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
  have hfi : Integrable (f n) μ := (hu n).mono' (hf n) (hfb n)
  have hgi : Integrable g μ := hv.mono' hg hgb
  rw [← integral_sub hfi.integrableOn hgi.integrableOn]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (hfi.sub hgi).norm (.of_forall fun _ ↦ norm_nonneg _))

/-- **Joint increment characteristic function across coordinates and time grid under
`multiGirsanovMeasure H T` (Novikov)**: for any monotone grid `t : Fin (M + 1) → ℝ≥0`,
coefficients `c : κ → Fin M → ℝ`, and `A ∈ multiWienerFiltration κ (t 0)`, the joint Fourier
transform of `W^{H, k}_{t_{j+1}} - W^{H, k}_{t_j}` on `A` factors across coordinates and time
intervals. -/
theorem setIntegral_cexp_grid_sub_multiGirsanovDrift_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    {M : ℕ} {t : Fin (M + 1) → ℝ≥0} (ht : Monotone t) (c : κ → Fin M → ℝ)
    {A : Set (MultiWienerSpace κ)} (hA : MeasurableSet[multiWienerFiltration κ (t 0)] A) :
    ∫ ω in A, Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M, (c k j : ℂ) *
        ((multiGirsanovDrift H T k (t j.succ) ω -
          multiGirsanovDrift H T k (t j.castSucc) ω : ℝ) : ℂ)) ∂(multiGirsanovMeasure H T) =
      ((multiGirsanovMeasure H T).real A : ℂ) * ∏ j : Fin M, ∏ k : κ,
        Complex.exp (-(1 / 2 : ℂ) * (c k j : ℂ) ^ 2 *
          (((t j.succ : ℝ) - (t j.castSucc : ℝ) : ℝ) : ℂ)) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  have hAm : MeasurableSet A := ℱ.le (t 0) A hA
  let G : ℕ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
    fun n k r ω ↦ max (-(n : ℝ)) (min (n : ℝ) (H k r ω))
  obtain ⟨hG_loc, hG_abs, hdrift_ae, ψ, hψ, hZ_ae⟩ :=
    exists_seq_tendsto_ae_clamp_multiStochasticExp hH
      (integrable_multiQuadVar_of_novikov hH hNov) {T}
  have hZ_ae_T : ∀ᵐ ω ∂P, Tendsto (fun j ↦ multiStochasticExp (G (ψ j)) T ω) atTop
      (𝓝 (multiStochasticExp H T ω)) := by
    simpa only [min_self] using hZ_ae T (Finset.mem_singleton_self T)
  have hQ_eq (F : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
      (hF : ∀ k, IsStronglyPredictable ℱ (F k)) :
      ((multiGirsanovMeasure F T).real A : ℂ) =
        ∫ ω in A, (multiStochasticExp F T ω : ℂ) ∂P := by
    rw [← setIntegral_one_eq_measureReal,
      setIntegral_multiGirsanovMeasure_eq (fun k ↦ hF k) T hAm,
      integral_complex_ofReal]
    simp only [smul_eq_mul, mul_one]; rfl
  let f (F : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (ω : MultiWienerSpace κ) : ℂ :=
    Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M, (c k j : ℂ) *
      ((multiGirsanovDrift F T k (t j.succ) ω -
        multiGirsanovDrift F T k (t j.castSucc) ω : ℝ) : ℂ)) *
      (multiStochasticExp F T ω : ℂ)
  have hf_norm (F : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) (ω : MultiWienerSpace κ) :
      ‖f F ω‖ = multiStochasticExp F T ω := by
    dsimp only [f]
    have hcast : Complex.I * ∑ k : κ, ∑ j : Fin M, (c k j : ℂ) *
        ((multiGirsanovDrift F T k (t j.succ) ω -
          multiGirsanovDrift F T k (t j.castSucc) ω : ℝ) : ℂ) =
        Complex.I * ((∑ k : κ, ∑ j : Fin M, c k j *
          (multiGirsanovDrift F T k (t j.succ) ω -
            multiGirsanovDrift F T k (t j.castSucc) ω) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [norm_mul, hcast, norm_cexp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (multiStochasticExp_nonneg F T ω)]
  have hf_meas (F : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
      (hF : ∀ k, IsStronglyPredictable ℱ (F k)) : AEStronglyMeasurable (f F) P := by
    have hW_m (k : κ) (u : ℝ≥0) : Measurable (multiGirsanovDrift F T k u) :=
      ((stronglyAdapted_multiGirsanovDrift hF T k u).mono (ℱ.le u)).measurable
    have hexp_m : Measurable (fun ω ↦ Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M,
        (c k j : ℂ) * ((multiGirsanovDrift F T k (t j.succ) ω -
          multiGirsanovDrift F T k (t j.castSucc) ω : ℝ) : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        ((Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦
          (Complex.continuous_ofReal.measurable.comp
            ((hW_m k _).sub (hW_m k _))).const_mul _).const_mul _)
    have hZ_m : Measurable (fun ω ↦ (multiStochasticExp F T ω : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((stronglyAdapted_multiStochasticExp hF T).mono (ℱ.le T)).measurable
    exact (hexp_m.mul hZ_m).aestronglyMeasurable
  have hu_int (j : ℕ) : Integrable (multiStochasticExp (G (ψ j)) T) P := by
    simpa only [min_self] using ((martingale_multiStochasticExp_of_bdd_on_Ioc (hG_loc (ψ j)) T
      fun k r _ ω ↦ hG_abs (ψ j) k r ω).1.integrable T)
  have hulim_int : Integrable (multiStochasticExp H T) P :=
    (integrable_and_integral_le_one_multiStochasticExp hH T).1
  have hint_eq (j : ℕ) :
      ∫ ω, multiStochasticExp (G (ψ j)) T ω ∂P = ∫ ω, multiStochasticExp H T ω ∂P := by
    rw [(martingale_multiStochasticExp_of_bdd_on_Ioc (hG_loc (ψ j)) T
        fun k r _ ω ↦ hG_abs (ψ j) k r ω).2,
      integral_multiStochasticExp_eq_one_of_novikov hH hNov]
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun j ↦ f (G (ψ j)) ω) atTop (𝓝 (f H ω)) := by
    filter_upwards [ae_all_iff.mpr hdrift_ae, hZ_ae_T] with ω hd_k hZ_tend
    have hE_tend : Tendsto (fun j ↦ Complex.exp (Complex.I * ∑ k : κ, ∑ j' : Fin M, (c k j' : ℂ) *
        ((multiGirsanovDrift (G (ψ j)) T k (t j'.succ) ω -
          multiGirsanovDrift (G (ψ j)) T k (t j'.castSucc) ω : ℝ) : ℂ))) atTop
        (𝓝 (Complex.exp (Complex.I * ∑ k : κ, ∑ j' : Fin M, (c k j' : ℂ) *
          ((multiGirsanovDrift H T k (t j'.succ) ω -
            multiGirsanovDrift H T k (t j'.castSucc) ω : ℝ) : ℂ)))) := by
      refine (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul ?_)
      exact tendsto_finsetSum Finset.univ fun k _ ↦
        tendsto_finsetSum Finset.univ fun j' _ ↦ tendsto_const_nhds.mul
          ((Complex.continuous_ofReal.tendsto _).comp
            (((hd_k k (t j'.succ)).comp hψ.tendsto_atTop).sub
              ((hd_k k (t j'.castSucc)).comp hψ.tendsto_atTop)))
    exact hE_tend.mul ((Complex.continuous_ofReal.tendsto _).comp hZ_tend)
  have htend_lhs :
      Tendsto (fun j ↦ ∫ ω in A, f (G (ψ j)) ω ∂P) atTop (𝓝 (∫ ω in A, f H ω ∂P)) :=
    tendsto_setIntegral_of_norm_le_eq_integral
      (fun j ↦ hf_meas (G (ψ j)) fun k ↦ (hG_loc (ψ j) k).isStronglyPredictable)
      (hf_meas H fun k ↦ (hH k).isStronglyPredictable) hu_int hulim_int
      (fun j ↦ .of_forall fun ω ↦ (hf_norm (G (ψ j)) ω).le)
      (.of_forall fun ω ↦ (hf_norm H ω).le) hae_lim hZ_ae_T hint_eq A
  have htend_mass :
      Tendsto (fun j ↦ ∫ ω in A, (multiStochasticExp (G (ψ j)) T ω : ℂ) ∂P) atTop
        (𝓝 (∫ ω in A, (multiStochasticExp H T ω : ℂ) ∂P)) := by
    simp_rw [integral_complex_ofReal]
    exact (Complex.continuous_ofReal.tendsto _).comp <|
      tendsto_setIntegral_of_norm_le_eq_integral (fun j ↦ (hu_int j).aestronglyMeasurable)
        hulim_int.aestronglyMeasurable hu_int hulim_int
        (fun j ↦ .of_forall fun ω ↦ by rw [Real.norm_of_nonneg (multiStochasticExp_nonneg _ _ _)])
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (multiStochasticExp_nonneg _ _ _)])
        hZ_ae_T hZ_ae_T hint_eq A
  have hstep (j : ℕ) :
      ∫ ω in A, f (G (ψ j)) ω ∂P =
        (∫ ω in A, (multiStochasticExp (G (ψ j)) T ω : ℂ) ∂P) *
          ∏ j' : Fin M, ∏ k : κ, Complex.exp (-(1 / 2 : ℂ) * (c k j' : ℂ) ^ 2 *
            (((t j'.succ : ℝ) - (t j'.castSucc : ℝ) : ℝ) : ℂ)) := by
    have hbdd_eq := setIntegral_cexp_grid_sub_multiGirsanovDrift_of_bdd_on_Ioc (T := T)
      (hG_loc (ψ j)) (fun k r _ ω ↦ hG_abs (ψ j) k r ω) ht c hA
    rw [setIntegral_multiGirsanovMeasure_eq (fun k ↦ (hG_loc (ψ j) k).isStronglyPredictable)
        T hAm,
      hQ_eq (G (ψ j)) (fun k ↦ (hG_loc (ψ j) k).isStronglyPredictable)] at hbdd_eq
    simpa only [f, G, Complex.real_smul, mul_comm (multiStochasticExp (G (ψ j)) T _ : ℂ)]
      using hbdd_eq
  rw [setIntegral_multiGirsanovMeasure_eq (fun k ↦ (hH k).isStronglyPredictable) T hAm,
    hQ_eq H (fun k ↦ (hH k).isStronglyPredictable)]
  have hlhs_eq : (∫ ω in A, multiStochasticExp H T ω •
      Complex.exp (Complex.I * ∑ k : κ, ∑ j : Fin M, (c k j : ℂ) *
        ((multiGirsanovDrift H T k (t j.succ) ω -
          multiGirsanovDrift H T k (t j.castSucc) ω : ℝ) : ℂ)) ∂P) =
      ∫ ω in A, f H ω ∂P :=
    setIntegral_congr_fun hAm fun ω _ ↦ by simp only [f, Complex.real_smul, mul_comm]
  rw [hlhs_eq]
  exact tendsto_nhds_unique htend_lhs ((htend_mass.mul_const _).congr fun j ↦ (hstep j).symm)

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
`multiGirsanovMeasure H T` (Novikov)**: for any monotone `t : Fin (M + 1) → ℝ≥0`, the increments
`(k, j) ↦ (ω ↦ multiGirsanovDrift H T k (t j.succ) ω - multiGirsanovDrift H T k (t j.castSucc) ω)`
are mutually independent under `multiGirsanovMeasure H T`. -/
theorem iIndepFun_grid_sub_multiGirsanovDrift_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    {M : ℕ} {t : Fin (M + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun (p : κ × Fin M) (ω : MultiWienerSpace κ) ↦
        multiGirsanovDrift H T p.1 (t p.2.succ) ω - multiGirsanovDrift H T p.1 (t p.2.castSucc) ω)
      (multiGirsanovMeasure H T) := by
  classical
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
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
    have hA := setIntegral_cexp_grid_sub_multiGirsanovDrift_of_novikov hH hNov ht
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
      (isFilteredPreBrownianReal_multiGirsanovDrift_of_novikov hH hNov p.1).1.hasLaw_sub_of_le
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

/-- **Joint independence of coordinate Brownian increments under `multiGirsanovMeasure H T`
(Novikov)**: for any `s ≤ t`,
`(k ↦ (ω ↦ multiGirsanovDrift H T k t ω - multiGirsanovDrift H T k s ω))` is mutually independent
across `k : κ` under `multiGirsanovMeasure H T`. -/
theorem iIndepFun_sub_multiGirsanovDrift_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun (k : κ) (ω : MultiWienerSpace κ) ↦
        multiGirsanovDrift H T k t ω - multiGirsanovDrift H T k s ω)
      (multiGirsanovMeasure H T) := by
  let g : Fin 2 → ℝ≥0 := ![s, t]
  have hg : Monotone g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  have hind := iIndepFun_grid_sub_multiGirsanovDrift_of_novikov hH hNov hg
  exact hind.precomp (g := fun k : κ ↦ (k, (0 : Fin 1))) fun _ _ h ↦ congrArg Prod.fst h

/-- **Pushforward of `multiGirsanovMeasure H T` to `multiWienerMeasure κ` under Novikov's
condition**: when `multiGirsanovDrift H T` has continuous sample paths everywhere, pushing
forward `multiGirsanovMeasure H T` along `multiWienerOfContinuous (multiGirsanovDrift H T) hcont`
recovers `multiWienerMeasure κ`. -/
theorem map_multiGirsanovDrift_eq_multiWienerMeasure_of_novikov {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    (hcont : ∀ k ω, Continuous (fun t ↦ multiGirsanovDrift H T k t ω)) :
    (multiGirsanovMeasure H T).map
        (multiWienerOfContinuous (multiGirsanovDrift H T) hcont) =
      multiWienerMeasure κ := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let Q := multiGirsanovMeasure H T
  let Φ := multiWienerOfContinuous (multiGirsanovDrift H T) hcont
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hW_m (k : κ) (t : ℝ≥0) : Measurable (multiGirsanovDrift H T k t) :=
    ((stronglyAdapted_multiGirsanovDrift (fun j ↦ (hH j).isStronglyPredictable) T k t).mono
      (ℱ.le t)).measurable
  have hΦ_m : Measurable Φ := measurable_multiWienerOfContinuous hcont hW_m
  let G : ℕ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
    fun n k r ω ↦ max (-(n : ℝ)) (min (n : ℝ) (H k r ω))
  obtain ⟨hG_loc, hG_abs, _, ψ, hψ, hZ_ae⟩ :=
    exists_seq_tendsto_ae_clamp_multiStochasticExp hH
      (integrable_multiQuadVar_of_novikov hH hNov) {T}
  have hZ_ae_T : ∀ᵐ ω ∂P, Tendsto (fun j ↦ multiStochasticExp (G (ψ j)) T ω) atTop
      (𝓝 (multiStochasticExp H T ω)) := by
    simpa only [min_self] using hZ_ae T (Finset.mem_singleton_self T)
  have hcont_n (n : ℕ) : ∀ k ω, Continuous (fun t ↦ multiGirsanovDrift (G n) T k t ω) :=
    continuous_multiGirsanovDrift_of_bdd_on_Ioc (fun k ↦ (hG_loc n k).isStronglyPredictable)
      fun k r _ ω ↦ hG_abs n k r ω
  let Φ_n (n : ℕ) := multiWienerOfContinuous (multiGirsanovDrift (G n) T) (hcont_n n)
  have hΦn_m (n : ℕ) : Measurable (Φ_n n) :=
    measurable_multiWienerOfContinuous (hcont_n n) fun k t ↦
      ((stronglyAdapted_multiGirsanovDrift (fun j ↦ (hG_loc n j).isStronglyPredictable) T k t).mono
        (ℱ.le t)).measurable
  have hmap_n (n : ℕ) : (multiGirsanovMeasure (G n) T).map (Φ_n n) = P :=
    map_multiGirsanovDrift_eq_multiWienerMeasure (hG_loc n)
      (fun k r _ ω ↦ hG_abs n k r ω) (hcont_n n)
  have h1 : LocallyBrownianIntegrable ℱ P 1 :=
    ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ memLp_const (1 : ℝ)⟩
  have hΦ_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Φ_n n ω) atTop (𝓝 (Φ ω)) := by
    have hL1 (k : κ) : ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ ∫ r in Set.Ioc 0 T, |G n k r ω - H k r ω| ∂nnvolume) atTop (𝓝 0) := by
      filter_upwards [(hH k).ae_integrableOn_mul h1] with ω hInt
      have hInt_T : IntegrableOn (fun r ↦ H k r ω) (Set.Ioc 0 T) nnvolume := by simpa using hInt T
      rw [show (0 : ℝ) = ∫ _ in Set.Ioc 0 T, (0 : ℝ) ∂nnvolume by simp]
      refine tendsto_integral_of_dominated_convergence (fun r ↦ 2 * |H k r ω|)
        (fun n ↦ (((((hG_loc n k).isStronglyPredictable.sub
          (hH k).isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).norm).aestronglyMeasurable)
        (hInt_T.norm.const_mul 2) (fun n ↦ .of_forall fun r ↦ ?_) (.of_forall fun r ↦ ?_)
      · rw [Real.norm_eq_abs, abs_abs]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hle : |G n k r ω| ≤ |H k r ω| :=
          abs_le.mpr ⟨le_max_of_le_right
              (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hn0) (neg_abs_le _)),
            max_le ((neg_nonpos.mpr hn0).trans (abs_nonneg _))
              ((min_le_right _ _).trans (le_abs_self _))⟩
        linarith [abs_sub (G n k r ω) (H k r ω)]
      · obtain ⟨N, hN⟩ := exists_nat_ge |H k r ω|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hle := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
        dsimp only [G]; rw [min_eq_right hle.2, max_eq_right hle.1, sub_self, abs_zero]
    have hall_int : ∀ᵐ ω ∂P, ∀ k : κ,
        IntegrableOn (fun r ↦ H k r ω) (Set.Ioc 0 T) nnvolume :=
      ae_all_iff.mpr fun k ↦ ((hH k).ae_integrableOn_mul h1).mono fun ω hω ↦ by simpa using hω T
    filter_upwards [ae_all_iff.mpr hL1, hall_int] with ω hω hInt
    rw [tendsto_pi_nhds]; intro k
    rw [tendsto_pi_nhds]; intro m
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(hω k).eventually (gt_mem_nhds (by positivity : 0 < ε / 2))] with n hn
    rw [ContinuousMap.dist_lt_iff_of_nonempty]
    intro u
    have hdiff_le (v : ℝ≥0) :
        |(∫ r in Set.Ioc 0 (min v T), G n k r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 (min v T), H k r ω ∂nnvolume)| ≤
        ∫ r in Set.Ioc 0 T, |G n k r ω - H k r ω| ∂nnvolume := by
      have hmG : Measurable (fun r : ℝ≥0 ↦ G n k r ω) :=
        (((hG_loc n k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))
      have hmH : Measurable (fun r : ℝ≥0 ↦ H k r ω) :=
        (((hH k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))
      have hG_int : IntegrableOn (fun r ↦ G n k r ω) (Set.Ioc 0 (min v T)) nnvolume :=
        IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
          hmG.aestronglyMeasurable (n : ℝ) (.of_forall fun r ↦ hG_abs n k r ω)
      have hH_int : IntegrableOn (fun r ↦ H k r ω) (Set.Ioc 0 (min v T)) nnvolume :=
        (hInt k).mono_set (Set.Ioc_subset_Ioc_right (min_le_right v T))
      have hsub_int : IntegrableOn (fun r ↦ |G n k r ω - H k r ω|) (Set.Ioc 0 T) nnvolume := by
        refine ((hInt k).norm.const_mul 2).mono' (hmG.sub hmH).norm.aestronglyMeasurable
          (.of_forall fun r ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hle : |G n k r ω| ≤ |H k r ω| :=
          abs_le.mpr ⟨le_max_of_le_right
              (le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hn0) (neg_abs_le _)),
            max_le ((neg_nonpos.mpr hn0).trans (abs_nonneg _))
              ((min_le_right _ _).trans (le_abs_self _))⟩
        linarith [abs_sub (G n k r ω) (H k r ω), Real.norm_eq_abs (H k r ω)]
      rw [← integral_sub hG_int hH_int]
      calc |∫ r in Set.Ioc 0 (min v T), (G n k r ω - H k r ω) ∂nnvolume|
          ≤ ∫ r in Set.Ioc 0 (min v T), |G n k r ω - H k r ω| ∂nnvolume := by
            simp only [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ r in Set.Ioc 0 T, |G n k r ω - H k r ω| ∂nnvolume :=
            setIntegral_mono_set hsub_int (.of_forall fun _ ↦ abs_nonneg _)
              (.of_forall (Set.Ioc_subset_Ioc_right (min_le_right v T)))
    rw [Real.dist_eq]
    have hrew : Φ_n n ω k m u - Φ ω k m u =
        ((∫ r in Set.Ioc 0 (min (m : ℝ≥0) T), G n k r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 (min (m : ℝ≥0) T), H k r ω ∂nnvolume)) -
        ((∫ r in Set.Ioc 0 (min ((m : ℝ≥0) + unitInterval.toNNReal u) T), G n k r ω ∂nnvolume) -
          (∫ r in Set.Ioc 0 (min ((m : ℝ≥0) + unitInterval.toNNReal u) T), H k r ω ∂nnvolume)) := by
      simp only [Φ_n, Φ, multiWienerOfContinuous_apply, singleWienerOfContinuous_apply,
        multiGirsanovDrift_apply]
      ring
    rw [hrew]
    calc |((∫ r in Set.Ioc 0 (min (m : ℝ≥0) T), G n k r ω ∂nnvolume) -
            (∫ r in Set.Ioc 0 (min (m : ℝ≥0) T), H k r ω ∂nnvolume)) -
          ((∫ r in Set.Ioc 0 (min ((m : ℝ≥0) + unitInterval.toNNReal u) T), G n k r ω ∂nnvolume) -
            (∫ r in Set.Ioc 0 (min ((m : ℝ≥0) + unitInterval.toNNReal u) T), H k r ω ∂nnvolume))|
        ≤ |(∫ r in Set.Ioc 0 (min (m : ℝ≥0) T), G n k r ω ∂nnvolume) -
            (∫ r in Set.Ioc 0 (min (m : ℝ≥0) T), H k r ω ∂nnvolume)| +
          |(∫ r in Set.Ioc 0 (min ((m : ℝ≥0) + unitInterval.toNNReal u) T), G n k r ω ∂nnvolume) -
            (∫ r in Set.Ioc 0 (min ((m : ℝ≥0) + unitInterval.toNNReal u) T), H k r ω ∂nnvolume)| :=
          abs_sub _ _
      _ ≤ (∫ r in Set.Ioc 0 T, |G n k r ω - H k r ω| ∂nnvolume) +
            (∫ r in Set.Ioc 0 T, |G n k r ω - H k r ω| ∂nnvolume) :=
          add_le_add (hdiff_le _) (hdiff_le _)
      _ < ε / 2 + ε / 2 := add_lt_add hn hn
      _ = ε := add_halves ε
  have : IsProbabilityMeasure (Q.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine congrArg FiniteMeasure.toMeasure
    (FiniteMeasure.ext_of_forall_integral_eq (μ := ⟨Q.map Φ, inferInstance⟩)
      (ν := ⟨P, inferInstance⟩) fun F ↦ ?_)
  change ∫ η, F η ∂(Q.map Φ) = ∫ η, F η ∂P
  let fn (j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    F (Φ_n (ψ j) ω) * multiStochasticExp (G (ψ j)) T ω
  let flim (ω : MultiWienerSpace κ) : ℝ := F (Φ ω) * multiStochasticExp H T ω
  have hfn_sm (j : ℕ) : AEStronglyMeasurable (fn j) P :=
    ((F.continuous.measurable.comp (hΦn_m (ψ j))).mul
      (((stronglyAdapted_multiStochasticExp (fun k ↦ (hG_loc (ψ j) k).isStronglyPredictable)
        T).mono (ℱ.le T)).measurable)).aestronglyMeasurable
  have hflim_sm : AEStronglyMeasurable flim P :=
    ((F.continuous.measurable.comp hΦ_m).mul
      (((stronglyAdapted_multiStochasticExp (fun k ↦ (hH k).isStronglyPredictable)
        T).mono (ℱ.le T)).measurable)).aestronglyMeasurable
  have hu_int (j : ℕ) : Integrable (fun ω ↦ ‖F‖ * multiStochasticExp (G (ψ j)) T ω) P := by
    simpa only [min_self] using ((martingale_multiStochasticExp_of_bdd_on_Ioc (hG_loc (ψ j)) T
      fun k r _ ω ↦ hG_abs (ψ j) k r ω).1.integrable T).const_mul ‖F‖
  have hv_int : Integrable (fun ω ↦ ‖F‖ * multiStochasticExp H T ω) P :=
    (integrable_and_integral_le_one_multiStochasticExp hH T).1.const_mul ‖F‖
  have hu_eq (j : ℕ) :
      ∫ ω, ‖F‖ * multiStochasticExp (G (ψ j)) T ω ∂P =
        ∫ ω, ‖F‖ * multiStochasticExp H T ω ∂P := by
    rw [integral_const_mul, integral_const_mul,
      (martingale_multiStochasticExp_of_bdd_on_Ioc (hG_loc (ψ j)) T
        fun k r _ ω ↦ hG_abs (ψ j) k r ω).2,
      integral_multiStochasticExp_eq_one_of_novikov hH hNov]
  have htend := tendsto_setIntegral_of_norm_le_eq_integral hfn_sm hflim_sm hu_int hv_int
    (fun j ↦ .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multiStochasticExp_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (multiStochasticExp_nonneg _ _ _))
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (multiStochasticExp_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (multiStochasticExp_nonneg _ _ _))
    (by filter_upwards [hΦ_ae, hZ_ae_T] with ω hΦω hZω
        exact ((F.continuous.tendsto _).comp (hΦω.comp hψ.tendsto_atTop)).mul hZω)
    (hZ_ae_T.mono fun _ h ↦ tendsto_const_nhds.mul h) hu_eq Set.univ
  have hstep (j : ℕ) : ∫ ω in Set.univ, fn j ω ∂P = ∫ η, F η ∂P := by
    have hm : ∫ η, F η ∂P =
        ∫ η, F η ∂Measure.map (Φ_n (ψ j)) (multiGirsanovMeasure (G (ψ j)) T) := by
      rw [hmap_n (ψ j)]
    rw [setIntegral_univ, hm,
      integral_map (hΦn_m (ψ j)).aemeasurable F.continuous.aestronglyMeasurable,
      ← setIntegral_univ (μ := multiGirsanovMeasure (G (ψ j)) T),
      setIntegral_multiGirsanovMeasure_eq (fun k ↦ (hG_loc (ψ j) k).isStronglyPredictable)
        T MeasurableSet.univ, setIntegral_univ]
    exact show ∫ ω, fn j ω ∂P = ∫ ω, _ ∂P from integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [fn]; rw [smul_eq_mul, mul_comm])
  have hlim_eq : ∫ ω in Set.univ, flim ω ∂P = ∫ η, F η ∂(Q.map Φ) := by
    rw [setIntegral_univ, integral_map hΦ_m.aemeasurable F.continuous.aestronglyMeasurable,
      ← setIntegral_univ (μ := Q),
      setIntegral_multiGirsanovMeasure_eq (fun k ↦ (hH k).isStronglyPredictable)
        T MeasurableSet.univ, setIntegral_univ]
    exact show ∫ ω, flim ω ∂P = ∫ ω, _ ∂P from integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [flim]; rw [smul_eq_mul, mul_comm])
  rw [← hlim_eq]
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun j ↦ (hstep j).symm)

end MultiNovikovPathLaw

/-! ### Section 3: Girsanov Relative Entropy Identity, Cameron–Martin Entropy, and Pinsker Bounds -/

section GirsanovEntropy

/-- **Log-likelihood ratio of `multiGirsanovMeasure H T` with respect to `multiWienerMeasure κ`**:
`llr (multiGirsanovMeasure H T) (multiWienerMeasure κ)` equals
`∑ k, (hW k).localItoIntegral (H k) T - (1 / 2) * multiQuadVar H T` almost surely under
`multiWienerMeasure κ`. -/
theorem llr_multiGirsanovMeasure {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    (T : ℝ≥0) :
    llr (multiGirsanovMeasure H T) (multiWienerMeasure κ) =ᵐ[multiWienerMeasure κ]
      fun ω ↦ (∑ k : κ,
        (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (H k) T ω) -
        (1 / 2) * multiQuadVar H T ω := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  let f : MultiWienerSpace κ → ℝ := fun ω ↦
    (∑ k : κ, (hW k).localItoIntegral (H k) T ω) - (1 / 2) * multiQuadVar H T ω
  have hf_meas : Measurable f := by
    have hsum : Measurable (fun ω ↦ ∑ k : κ, (hW k).localItoIntegral (H k) T ω) :=
      (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        ((hW k).isStronglyPredictable_localItoIntegral (H k)).stronglyAdapted T).mono
        (ℱ.le T) |>.measurable
    have hqv : Measurable (multiQuadVar H T) :=
      ((isStronglyPredictable_multiQuadVar (fun k ↦ (hH k).isStronglyPredictable)).stronglyAdapted
        T).mono (ℱ.le T) |>.measurable
    exact hsum.sub (hqv.const_mul _)
  have hQ_eq : multiGirsanovMeasure H T =
      P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (f ω))) := by
    rw [multiGirsanovMeasure_def, girsanovMeasure_def]
    congr 1; ext ω
    rw [multiStochasticExp_apply]
    have hprod : (∏ k : κ, (hW k).stochasticExp (H k) T ω) = Real.exp (f ω) := by
      have hfac (k : κ) : (hW k).stochasticExp (H k) T ω =
          Real.exp ((hW k).localItoIntegral (H k) T ω - (1 / 2) * itoQuadVar (H k) T ω) :=
        (hW k).stochasticExp_apply (H k) T ω
      simp_rw [hfac, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← multiQuadVar_apply]
      rfl
    rw [hprod]
  rw [hQ_eq]
  exact llr_withDensity_exp hf_meas.aemeasurable

private lemma brownianIntegrable_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {F G : ℝ≥0 → Ω → ℝ}
    (hF : BrownianIntegrable ℱ P F) (hG : BrownianIntegrable ℱ P G) :
    BrownianIntegrable ℱ P (F - G) :=
  ⟨hF.isStronglyPredictable.sub hG.isStronglyPredictable,
    fun t ↦ (hF.memLp t).sub (hG.memLp t)⟩

private lemma itoIntegral_eq_girsanovDrift_itoIntegral_add_itoCovariation_of_bdd
    {κ : Type*} [Fintype κ] {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    (k : κ) {F : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hF_pred : IsStronglyPredictable (multiWienerFiltration κ) F)
    {K : ℝ} (hK0 : 0 ≤ K) (hFb : ∀ s ω, |F s ω| ≤ K) :
    (fun ω ↦ (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral F T ω)
      =ᵐ[multiGirsanovMeasure H T]
      fun ω ↦ (isFilteredPreBrownianReal_multiGirsanovDrift_of_novikov hH hNov k).1.itoIntegral
        F T ω + itoCovariation F (H k) T ω := by
  classical
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hQP : Q ≪ P := multiGirsanovMeasure_absolutelyContinuous H T
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  obtain ⟨hWH, hWH_bm⟩ := isFilteredPreBrownianReal_multiGirsanovDrift_of_novikov hH hNov k
  have hcQ : ∀ᵐ ω ∂Q, Continuous (fun t ↦ multiGirsanovDrift H T k t ω) := hWH_bm.cont
  have hF_bi_P : BrownianIntegrable ℱ P F := brownianIntegrable_of_bound hF_pred hFb
  have hF_bi_Q : BrownianIntegrable ℱ Q F := brownianIntegrable_of_bound hF_pred hFb
  obtain ⟨N, τ, a, _, hτ, ha, hb, herr⟩ :=
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := P) hF_pred hK0 hFb
  let τ' (m j : ℕ) : ℝ≥0 := min (τ m j) T
  let a' (m j : ℕ) (ω : MultiWienerSpace κ) : ℝ := if τ m j ≤ T then a m j ω else 0
  have hτ' (m : ℕ) : MonotoneOn (τ' m) (Set.Iic (N m)) :=
    fun _ hi _ hj hij ↦ min_le_min_right T (hτ m hi hj hij)
  have ha' (m j : ℕ) (hj : j < N m) : StronglyMeasurable[ℱ (τ' m j)] (a' m j) := by
    by_cases hjt : τ m j ≤ T
    · have ha_eq : a' m j = a m j := funext fun ω ↦ ite_eq_left hjt
      rw [ha_eq]
      change StronglyMeasurable[ℱ (min (τ m j) T)] (a m j)
      rw [min_eq_left hjt]; exact ha m j hj
    · have ha_eq : a' m j = 0 := funext fun ω ↦ ite_eq_right hjt
      rw [ha_eq]; exact stronglyMeasurable_zero
  have hb' (m j : ℕ) (hj : j < N m) (ω : MultiWienerSpace κ) : |a' m j ω| ≤ K := by
    dsimp only [a']; split_ifs
    · exact hb m j hj ω
    · rw [abs_zero]; exact hK0
  let Gm (m : ℕ) : ℝ≥0 → MultiWienerSpace κ → ℝ := simpleHolding (τ' m) (N m) (a' m)
  have hGm_bdd (m : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : |Gm m s ω| ≤ K := by
    by_cases hex : ∃ j < N m, s ∈ Set.Ioc (τ' m j) (τ' m (j + 1))
    · obtain ⟨j, hj, hsj⟩ := hex
      dsimp only [Gm]; rw [simpleHolding_of_mem_Ioc (hτ' m) hj hsj]; exact hb' m j hj ω
    · rw [show Gm m s ω = 0 by
        dsimp only [Gm]; rw [simpleHolding_def]
        exact Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (fun hsj ↦ hex ⟨j, Finset.mem_range.mp hj, hsj⟩) _,
        abs_zero]
      exact hK0
  have hGm_bi_P (m : ℕ) : BrownianIntegrable ℱ P (Gm m) :=
    brownianIntegrable_of_bound (isStronglyPredictable_simpleHolding (ha' m)) (hGm_bdd m)
  have hGm_bi_Q (m : ℕ) : BrownianIntegrable ℱ Q (Gm m) :=
    brownianIntegrable_of_bound (isStronglyPredictable_simpleHolding (ha' m)) (hGm_bdd m)
  have hhold_eq (m : ℕ) {u : ℝ≥0} (hu0 : 0 < u) (ω : MultiWienerSpace κ) :
      Gm m u ω = if u ≤ T then simpleHolding (τ m) (N m) (a m) u ω else 0 := by
    dsimp only [Gm]
    have ha'_eq : simpleHolding (τ' m) (N m) (a' m) u ω = simpleHolding (τ' m) (N m) (a m) u ω := by
      simp only [simpleHolding_def, τ', a']; refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hjT : τ m j ≤ T
      · simp [hjT]
      · have hTj := le_of_not_ge hjT
        simp [hjT, min_eq_right hTj, min_eq_right
          (hTj.trans ((hτ m) (Finset.mem_range.mp hj).le
            (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (Nat.le_succ j)))]
    rw [ha'_eq, simpleHolding_def, simpleHolding_def]
    by_cases huT : u ≤ T
    · rw [ite_eq_left huT]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem_iff : u ∈ Set.Ioc (min (τ m j) T) (min (τ m (j + 1)) T) ↔
          u ∈ Set.Ioc (τ m j) (τ m (j + 1)) := by
        simp only [Set.mem_Ioc, min_lt_iff, le_min_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1.resolve_right (not_lt_of_ge huT), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2, huT⟩⟩
      by_cases hmem : u ∈ Set.Ioc (τ m j) (τ m (j + 1))
      · rw [Set.indicator_of_mem (hmem_iff.mpr hmem), Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hmem), Set.indicator_of_notMem hmem]
    · rw [ite_eq_right huT]
      exact Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
        (fun h ↦ huT ((Set.mem_Ioc.mp h).2.trans (min_le_right _ _))) _
  have htime_eq :
      timeMeasure T = Measure.comap NNReal.toReal (volume.restrict (Set.Ioc 0 ↑T)) := by
    have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
    ext s hs
    rw [timeMeasure_def, Measure.restrict_apply hs, hemb.comap_apply, hemb.comap_apply,
      Measure.restrict_apply (hemb.measurableSet_image.mpr hs),
      Set.image_inter NNReal.coe_injective]
    congr 2; ext x; simp
  have herr_P : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Gm m) - Function.uncurry F) 2 ((timeMeasure T).prod P))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr T)
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hnull : ((timeMeasure T).prod P)
        ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set (MultiWienerSpace κ))) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty, zero_mul]
    have haesm : AEStronglyMeasurable (Function.uncurry (Gm m) - Function.uncurry F)
        ((timeMeasure T).prod P) := by
      rw [htime_eq]
      exact (((hGm_bi_P m).memLp T).sub (hF_bi_P.memLp T)).aestronglyMeasurable
    refine eLpNorm_mono_ae haesm
      (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun p hp ↦ ?_)
    have hpIoc : p.1 ∈ Set.Ioc 0 T := by simpa using hp
    change ‖Gm m p.1 p.2 - F p.1 p.2‖ ≤
      ‖simpleHolding (τ m) (N m) (a m) p.1 p.2 - F p.1 p.2‖
    rw [hhold_eq m hpIoc.1 p.2, ite_eq_left hpIoc.2]
  have hcP : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hI_P_meas : TendstoInMeasure P (fun m ↦ hW.itoIntegral (Gm m) T) atTop
      (hW.itoIntegral F T) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) (herr_P.congr fun m ↦ ?_)
    change eLpNorm (Function.uncurry (Gm m - F)) 2 _ = _
    rw [← hW.eLpNorm_itoIntegral_eq hcP (brownianIntegrable_sub (hGm_bi_P m) hF_bi_P) T]
    exact eLpNorm_congr_ae (((hW.itoIntegral_sub_indist hcP (hGm_bi_P m) hF_bi_P)).ae_eq_eval T)
  have hG_meas : TendstoInMeasure ((timeMeasure T).prod P)
      (fun m p ↦ Gm m p.1 p.2) atTop (Function.uncurry F) :=
    tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) herr_P
  obtain ⟨φ₁, hφ₁, hP_ae⟩ := hI_P_meas.exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hprod_P_ae⟩ := (hG_meas.comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
  let ψ := φ₁ ∘ φ₂
  have hprod_ac : (timeMeasure T).prod Q ≪ (timeMeasure T).prod P := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [Measure.prod_apply hs] at h0 ⊢
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at h0 ⊢
    exact h0.mono fun t ht ↦ hQP ht
  have hprod_Q_ae : ∀ᵐ p ∂((timeMeasure T).prod Q),
      Tendsto (fun m ↦ Gm (ψ m) p.1 p.2) atTop (𝓝 (F p.1 p.2)) :=
    hprod_ac hprod_P_ae
  have herr_Q : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Gm (ψ m)) - Function.uncurry F) 2 ((timeMeasure T).prod Q))
      atTop (𝓝 0) := by
    let ν := (timeMeasure T).prod Q
    have hdiff_mem (m : ℕ) :
        MemLp (Function.uncurry (Gm (ψ m)) - Function.uncurry F) 2 ν := by
      dsimp only [ν]; rw [htime_eq]
      exact ((hGm_bi_Q (ψ m)).memLp T).sub (hF_bi_Q.memLp T)
    have hsq : Tendsto (fun m ↦ ∫ p, (Gm (ψ m) p.1 p.2 - F p.1 p.2) ^ 2 ∂ν) atTop (𝓝 0) := by
      rw [← integral_zero (ℝ≥0 × MultiWienerSpace κ) ℝ]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * K) ^ 2)
        (fun m ↦ (hdiff_mem m).aestronglyMeasurable.pow 2)
        (integrable_const _) (fun m ↦ .of_forall fun p ↦ ?_)
        (hprod_Q_ae.mono fun p hp ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by linarith [abs_sub (Gm (ψ m) p.1 p.2) (F p.1 p.2),
            hGm_bdd (ψ m) p.1 p.2, hFb p.1 p.2]) 2
      · have hp' : Tendsto (fun n ↦ (Gm (ψ n) p.1 p.2 - F p.1 p.2) ^ 2) atTop (𝓝 0) := by
          simpa only [sub_self, zero_pow (OfNat.ofNat_ne_zero 2)] using
            (hp.sub (tendsto_const_nhds (x := F p.1 p.2))).pow 2
        exact hp'
    have hrew (m : ℕ) : eLpNorm
        (Function.uncurry (Gm (ψ m)) - Function.uncurry F) 2 ν =
        (ENNReal.ofReal (∫ p, (Gm (ψ m) p.1 p.2 - F p.1 p.2) ^ 2 ∂ν)) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
        (hdiff_mem m).aestronglyMeasurable, ENNReal.toReal_ofNat]
      congr 1
      change (∫⁻ x, ‖(Function.uncurry (Gm (ψ m)) - Function.uncurry F) x‖ₑ ^ (2 : ℝ) ∂ν) =
        ENNReal.ofReal (∫ p, ((Function.uncurry (Gm (ψ m)) - Function.uncurry F) p) ^ 2 ∂ν)
      rw [ofReal_integral_eq_lintegral_ofReal (hdiff_mem m).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ⟨s, ω⟩ ↦ ?_
      change ‖Gm (ψ m) s ω - F s ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((Gm (ψ m) s ω - F s ω) ^ 2)
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    rw [show (fun m ↦ eLpNorm (Function.uncurry (Gm (ψ m)) - Function.uncurry F) 2 ν) =
      fun m ↦ (ENNReal.ofReal (∫ p, (Gm (ψ m) p.1 p.2 - F p.1 p.2) ^ 2 ∂ν)) ^ (1 / (2 : ℝ))
      from funext hrew]
    simpa only [Function.comp_def,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp
        (ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp hsq))
  have hI_Q_meas : TendstoInMeasure Q (fun m ↦ hWH.itoIntegral (Gm (ψ m)) T) atTop
      (hWH.itoIntegral F T) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) (herr_Q.congr fun m ↦ ?_)
    change eLpNorm (Function.uncurry (Gm (ψ m) - F)) 2 _ = _
    rw [← hWH.eLpNorm_itoIntegral_eq hcQ (brownianIntegrable_sub (hGm_bi_Q (ψ m)) hF_bi_Q) T]
    exact eLpNorm_congr_ae
      (((hWH.itoIntegral_sub_indist hcQ (hGm_bi_Q (ψ m)) hF_bi_Q)).ae_eq_eval T)
  obtain ⟨φ₃, hφ₃, hQ_ae⟩ := hI_Q_meas.exists_seq_tendsto_ae
  let φ := ψ ∘ φ₃
  have hsimple_P : ∀ᵐ ω ∂Q, ∀ m : ℕ,
      hW.itoIntegral (Gm (φ m)) T ω =
        simpleGains (τ' (φ m)) (N (φ m)) (a' (φ m)) (multiWienerCoord k) T ω :=
    ae_all_iff.mpr fun m ↦ hQP ((hW.itoIntegral_simpleHolding_indist hcP (hτ' (φ m)) (ha' (φ m))
      fun j hj ↦ MemLp.of_bound ((ha' (φ m) j hj).mono (ℱ.le _)).aestronglyMeasurable
        K (.of_forall (hb' (φ m) j hj))).ae_eq_eval T)
  have hsimple_Q : ∀ᵐ ω ∂Q, ∀ m : ℕ,
      hWH.itoIntegral (Gm (φ m)) T ω =
        simpleGains (τ' (φ m)) (N (φ m)) (a' (φ m)) (multiGirsanovDrift H T k) T ω :=
    ae_all_iff.mpr fun m ↦ (hWH.itoIntegral_simpleHolding_indist hcQ (hτ' (φ m)) (ha' (φ m))
      fun j hj ↦ MemLp.of_bound ((ha' (φ m) j hj).mono (ℱ.le _)).aestronglyMeasurable
        K (.of_forall (hb' (φ m) j hj))).ae_eq_eval T
  have hH_loc_Q : LocallyBrownianIntegrable ℱ Q (H k) :=
    ⟨(hH k).isStronglyPredictable, hQP (hH k).ae_memLp⟩
  have hfub : ∀ᵐ ω ∂Q, ∀ᵐ s ∂(timeMeasure T),
      Tendsto (fun m ↦ Gm (φ m) s ω) atTop (𝓝 (F s ω)) :=
    (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_Q_ae)).mono
      fun ω hω ↦ hω.mono fun s hs ↦ hs.comp hφ₃.tendsto_atTop
  filter_upwards [hQP hP_ae, hQ_ae, hsimple_P, hsimple_Q, hfub,
    hH_loc_Q.ae_integrableOn_mul (⟨stronglyMeasurable_const,
      .of_forall fun _ _ ↦ memLp_const (1 : ℝ)⟩ : LocallyBrownianIntegrable ℱ Q 1)]
    with ω hPω hQω hsP hsQ hs_ae hHint
  have hHint_T : IntegrableOn (fun s ↦ H k s ω) (Set.Ioc 0 T) nnvolume := by simpa using hHint T
  have hgain_diff (m : ℕ) :
      hW.itoIntegral (Gm (φ m)) T ω - hWH.itoIntegral (Gm (φ m)) T ω =
        itoCovariation (Gm (φ m)) (H k) T ω := by
    rw [hsP m, hsQ m, simpleGains_def, simpleGains_def, ← Finset.sum_sub_distrib]
    have hterm (j : ℕ) (hj : j ∈ Finset.range (N (φ m))) :
        a' (φ m) j ω * (multiWienerCoord k (min (τ' (φ m) (j + 1)) T) ω -
          multiWienerCoord k (min (τ' (φ m) j) T) ω) -
        a' (φ m) j ω * (multiGirsanovDrift H T k (min (τ' (φ m) (j + 1)) T) ω -
          multiGirsanovDrift H T k (min (τ' (φ m) j) T) ω) =
        ∫ s in Set.Ioc 0 T,
          (Set.Ioc (τ' (φ m) j) (τ' (φ m) (j + 1))).indicator
            (fun r ↦ a' (φ m) j ω * H k r ω) s ∂nnvolume := by
      have h1 : min (τ' (φ m) (j + 1)) T = τ' (φ m) (j + 1) := min_eq_left (min_le_right _ _)
      have h0 : min (τ' (φ m) j) T = τ' (φ m) j := min_eq_left (min_le_right _ _)
      rw [h1, h0, multiGirsanovDrift_apply, multiGirsanovDrift_apply, h1, h0]
      have hstep : τ' (φ m) j ≤ τ' (φ m) (j + 1) :=
        (hτ' (φ m)) (Finset.mem_range.mp hj).le (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
          (Nat.le_succ j)
      have hsplit : (∫ s in Set.Ioc 0 (τ' (φ m) (j + 1)), H k s ω ∂nnvolume) -
          (∫ s in Set.Ioc 0 (τ' (φ m) j), H k s ω ∂nnvolume) =
          ∫ s in Set.Ioc (τ' (φ m) j) (τ' (φ m) (j + 1)), H k s ω ∂nnvolume := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ τ' (φ m) j) hstep,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hHint_T.mono_set (Set.Ioc_subset_Ioc_right (min_le_right _ _)))
            (hHint_T.mono_set (Set.Ioc_subset_Ioc (zero_le : 0 ≤ τ' (φ m) j) (min_le_right _ _)))]
        ring
      rw [setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc,
        max_eq_right (zero_le : 0 ≤ τ' (φ m) j), min_eq_right (min_le_right _ _),
        integral_const_mul, ← mul_sub, ← hsplit]
      ring
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ fun j _ ↦ ?_, itoCovariation_apply]
    · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp only [Gm]; rw [simpleHolding_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Set.indicator_apply]
    · refine ((integrableOn_indicator_iff
          (s := Set.Ioc (τ' (φ m) j) (τ' (φ m) (j + 1))) measurableSet_Ioc.nullMeasurableSet).mpr
        (IntegrableOn.mono_set (hHint_T.norm.const_mul K) Set.inter_subset_right)).mono'
        ?_.aestronglyMeasurable (.of_forall fun s ↦ ?_)
      · exact (((((hH k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).const_mul _).indicator
          measurableSet_Ioc).aestronglyMeasurable
      · simp only [Set.indicator_apply, Real.norm_eq_abs]; split_ifs
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb' (φ m) j (Finset.mem_range.mp ‹_›) ω)
            (abs_nonneg _)
        · simp
  have hcov_lim : Tendsto (fun m ↦ itoCovariation (Gm (φ m)) (H k) T ω) atTop
      (𝓝 (itoCovariation F (H k) T ω)) := by
    simp_rw [itoCovariation_apply]
    have hs_ae' : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)),
        Tendsto (fun m ↦ Gm (φ m) s ω) atTop (𝓝 (F s ω)) := by
      rwa [timeMeasure_def, ← nnvolume_def] at hs_ae
    refine tendsto_integral_of_dominated_convergence (fun s ↦ K * |H k s ω|)
      (fun m ↦ ((((Gm (φ m) |> fun g ↦ (hGm_bi_Q (φ m)).isStronglyPredictable).mono
        ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)).mul
        (((hH k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      (hHint_T.norm.const_mul K) (fun m ↦ .of_forall fun s ↦ ?_)
      (hs_ae'.mono fun s hs ↦ hs.mul tendsto_const_nhds)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hGm_bdd (φ m) s ω) (abs_nonneg _)
  have hdiff_lim := (hPω.comp (hφ₂.comp hφ₃).tendsto_atTop).sub hQω
  have heq_lim := tendsto_nhds_unique hdiff_lim (hcov_lim.congr fun m ↦ (hgain_diff m).symm)
  linarith

private lemma localItoIntegral_eq_girsanovDrift_itoIntegral_add_itoCovariation
    {κ : Type*} [Fintype κ] {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    {F : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hF : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (F k))
    (hF_P : Integrable (multiQuadVar F T) (multiWienerMeasure κ))
    (hF_Q : Integrable (multiQuadVar F T) (multiGirsanovMeasure H T)) (k : κ) :
    (fun ω ↦ (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral (F k) T ω)
      =ᵐ[multiGirsanovMeasure H T]
      fun ω ↦ (isFilteredPreBrownianReal_multiGirsanovDrift_of_novikov hH hNov k).1.itoIntegral
        (horizonRestrict T F k) T ω + itoCovariation (F k) (H k) T ω := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hQP : Q ≪ P := multiGirsanovMeasure_absolutelyContinuous H T
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcP : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  obtain ⟨hWH, hWH_bm⟩ := isFilteredPreBrownianReal_multiGirsanovDrift_of_novikov hH hNov k
  have hcQ : ∀ᵐ ω ∂Q, Continuous (fun t ↦ multiGirsanovDrift H T k t ω) := hWH_bm.cont
  have hF_loc_Q_all (j : κ) : LocallyBrownianIntegrable ℱ Q (F j) :=
    ⟨(hF j).isStronglyPredictable, hQP (hF j).ae_memLp⟩
  have hH_loc_Q : LocallyBrownianIntegrable ℱ Q (H k) :=
    ⟨(hH k).isStronglyPredictable, hQP (hH k).ae_memLp⟩
  let FT := horizonRestrict T F
  have hFT_bi_P : BrownianIntegrable ℱ P (FT k) :=
    brownianIntegrable_horizonRestrict_of_integrable hF hF_P k
  have hFT_bi_Q : BrownianIntegrable ℱ Q (FT k) :=
    brownianIntegrable_horizonRestrict_of_integrable hF_loc_Q_all hF_Q k
  let Fn (n : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
    max (-(n : ℝ)) (min (n : ℝ) (FT k s ω))
  have hFn_pred (n : ℕ) : IsStronglyPredictable ℱ (Fn n) :=
    (measurable_const.sup
      (measurable_const.inf hFT_bi_P.isStronglyPredictable.measurable)).stronglyMeasurable
  have hFn_abs (n : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace κ) :
      |Fn n s ω| ≤ (n : ℝ) ∧ |Fn n s ω| ≤ |FT k s ω| := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ha0 := abs_nonneg (FT k s ω)
    exact ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith) (neg_abs_le _)),
        max_le (by linarith) ((min_le_right _ _).trans (le_abs_self _))⟩⟩
  have hFn_bi_P (n : ℕ) : BrownianIntegrable ℱ P (Fn n) :=
    brownianIntegrable_of_bound (hFn_pred n) fun s ω ↦ (hFn_abs n s ω).1
  have hFn_bi_Q (n : ℕ) : BrownianIntegrable ℱ Q (Fn n) :=
    brownianIntegrable_of_bound (hFn_pred n) fun s ω ↦ (hFn_abs n s ω).1
  have hstep_ae : ∀ᵐ ω ∂Q, ∀ n : ℕ,
      hW.itoIntegral (Fn n) T ω = hWH.itoIntegral (Fn n) T ω + itoCovariation (Fn n) (H k) T ω :=
    ae_all_iff.mpr fun n ↦ itoIntegral_eq_girsanovDrift_itoIntegral_add_itoCovariation_of_bdd
      hH hNov k (hFn_pred n) (Nat.cast_nonneg n) (fun s ω ↦ (hFn_abs n s ω).1)
  have hI_P_meas : TendstoInMeasure P (fun n ↦ hW.itoIntegral (Fn n) T) atTop
      (hW.itoIntegral (FT k) T) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
      ((tendsto_eLpNorm_clamp_horizonRestrict (μ := P) T T k hFT_bi_P).congr fun n ↦ ?_)
    have hfun : (fun s ω ↦ max (-(n : ℝ)) (min (n : ℝ) (FT k s ω))) = Fn n := rfl
    change eLpNorm (Function.uncurry (fun s ω ↦ max (-(n : ℝ)) (min (n : ℝ) (FT k s ω))) -
      Function.uncurry (FT k)) 2 _ = _
    rw [hfun]
    change eLpNorm (Function.uncurry (Fn n - FT k)) 2 _ = _
    rw [← hW.eLpNorm_itoIntegral_eq hcP (brownianIntegrable_sub (hFn_bi_P n) hFT_bi_P) T]
    exact eLpNorm_congr_ae (((hW.itoIntegral_sub_indist hcP (hFn_bi_P n) hFT_bi_P)).ae_eq_eval T)
  have hI_Q_meas : TendstoInMeasure Q (fun n ↦ hWH.itoIntegral (Fn n) T) atTop
      (hWH.itoIntegral (FT k) T) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
      ((tendsto_eLpNorm_clamp_horizonRestrict (μ := Q) T T k hFT_bi_Q).congr fun n ↦ ?_)
    have hfun : (fun s ω ↦ max (-(n : ℝ)) (min (n : ℝ) (FT k s ω))) = Fn n := rfl
    change eLpNorm (Function.uncurry (fun s ω ↦ max (-(n : ℝ)) (min (n : ℝ) (FT k s ω))) -
      Function.uncurry (FT k)) 2 _ = _
    rw [hfun]
    change eLpNorm (Function.uncurry (Fn n - FT k)) 2 _ = _
    rw [← hWH.eLpNorm_itoIntegral_eq hcQ (brownianIntegrable_sub (hFn_bi_Q n) hFT_bi_Q) T]
    exact eLpNorm_congr_ae (((hWH.itoIntegral_sub_indist hcQ (hFn_bi_Q n) hFT_bi_Q)).ae_eq_eval T)
  obtain ⟨φ₁, hφ₁, hP_ae⟩ := hI_P_meas.exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hQ_ae⟩ := (hI_Q_meas.comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
  let φ := φ₁ ∘ φ₂
  have hloc_P : (fun ω ↦ hW.localItoIntegral (F k) T ω) =ᵐ[Q] hW.itoIntegral (FT k) T :=
    hQP ((localItoIntegral_min_ae_eq_itoIntegral_horizonRestrict hF k hFT_bi_P T).mono
      fun ω hω ↦ by simpa only [min_self] using hω)
  filter_upwards [hloc_P, hQP hP_ae, hQ_ae, hstep_ae, (hF_loc_Q_all k).ae_integrableOn_sq,
    hH_loc_Q.ae_integrableOn_sq, (hF_loc_Q_all k).ae_integrableOn_mul hH_loc_Q]
    with ω hlocω hPω hQω hstepω hFsq hHsq hFH
  have hcov_lim : Tendsto (fun m ↦ itoCovariation (Fn (φ m)) (H k) T ω) atTop
      (𝓝 (itoCovariation (F k) (H k) T ω)) := by
    rw [itoCovariation_apply, ← integral_indicator measurableSet_Ioc]
    simp_rw [itoCovariation_apply, ← integral_indicator measurableSet_Ioc]
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ (Set.Ioc 0 T).indicator (fun r ↦ |F k r ω * H k r ω|) s)
      (fun m ↦ (((((hFn_pred (φ m)).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).mul
        (((hH k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))).indicator
          measurableSet_Ioc).aestronglyMeasurable)
      ((integrable_indicator_iff measurableSet_Ioc).mpr (hFH T).norm)
      (fun m ↦ .of_forall fun s ↦ ?_) (.of_forall fun s ↦ ?_)
    · by_cases hs : s ∈ Set.Ioc 0 T
      · simp only [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((hFn_abs (φ m) s ω).2.trans
            (by rw [show FT k s ω = if s ∈ Set.Ioc 0 T then F k s ω else 0 from rfl,
              ite_eq_left hs]))
          (abs_nonneg _)
      · simp [Set.indicator_of_notMem hs]
    · by_cases hs : s ∈ Set.Ioc 0 T
      · simp only [Set.indicator_of_mem hs]
        obtain ⟨N, hN⟩ := exists_nat_ge |F k s ω|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        have hmφ : m ≤ φ m := (hφ₁.comp hφ₂).id_le m
        have hle' := abs_le.mp (hN.trans (Nat.cast_le.mpr (hm.trans hmφ)))
        have hFT_eq : FT k s ω = F k s ω := ite_eq_left hs
        have hFn_eq : Fn (φ m) s ω = F k s ω := by
          dsimp only [Fn]; rw [hFT_eq, min_eq_right hle'.2, max_eq_right hle'.1]
        dsimp only; rw [hFn_eq]
      · simp [Set.indicator_of_notMem hs]
  have hstep_lim : Tendsto (fun m ↦ hW.itoIntegral (Fn (φ m)) T ω) atTop
      (𝓝 (hWH.itoIntegral (FT k) T ω + itoCovariation (F k) (H k) T ω)) :=
    (hQω.add hcov_lim).congr fun m ↦ (hstepω (φ m)).symm
  rw [hlocω]
  exact tendsto_nhds_unique (hPω.comp hφ₂.tendsto_atTop) hstep_lim

/-- **Multi-dimensional Girsanov relative entropy identity**: for any `LocallyBrownianIntegrable`
drift `H = (H k)_{k : κ}` satisfying Novikov's condition at horizon `T`, the Kullback–Leibler
divergence `klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ)` equals
`∫⁻ ω, ENNReal.ofReal ((1 / 2) * multiQuadVar H T ω) ∂(multiGirsanovMeasure H T)`. -/
theorem klDiv_multiGirsanovMeasure_eq {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ)) :
    klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ) =
      ∫⁻ ω, ENNReal.ofReal ((1 / 2) * multiQuadVar H T ω) ∂(multiGirsanovMeasure H T) := by
  classical
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  have hQP : Q ≪ P := multiGirsanovMeasure_absolutelyContinuous H T
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  choose hWH hWH_bm using fun k ↦ isFilteredPreBrownianReal_multiGirsanovDrift_of_novikov hH hNov k
  have hcQ (k : κ) : ∀ᵐ ω ∂Q, Continuous (fun t ↦ multiGirsanovDrift H T k t ω) := (hWH_bm k).cont
  have hqv_meas : Measurable (multiQuadVar H T) :=
    ((isStronglyPredictable_multiQuadVar (fun k ↦ (hH k).isStronglyPredictable)).stronglyAdapted
      T).mono (ℱ.le T) |>.measurable
  by_cases hInt : Integrable (multiQuadVar H T) Q
  · have hH_loc_Q (k : κ) : LocallyBrownianIntegrable ℱ Q (H k) :=
      ⟨(hH k).isStronglyPredictable, hQP (hH k).ae_memLp⟩
    have hHT_bi_Q (k : κ) : BrownianIntegrable ℱ Q (horizonRestrict T H k) :=
      brownianIntegrable_horizonRestrict_of_integrable hH_loc_Q hInt k
    have hdecomp : ∀ᵐ ω ∂Q, ∀ k : κ,
        (hW k).localItoIntegral (H k) T ω =
          (hWH k).itoIntegral (horizonRestrict T H k) T ω + itoQuadVar (H k) T ω :=
      ae_all_iff.mpr fun k ↦
        (localItoIntegral_eq_girsanovDrift_itoIntegral_add_itoCovariation hH hNov hH
          (integrable_multiQuadVar_of_novikov hH hNov) hInt k).mono fun ω hω ↦ by
          simpa only [itoCovariation_self] using hω
    have hllr_Q : llr Q P =ᵐ[Q] fun ω ↦
        (∑ k : κ, (hWH k).itoIntegral (horizonRestrict T H k) T ω) +
          (1 / 2) * multiQuadVar H T ω := by
      filter_upwards [hQP (llr_multiGirsanovMeasure hH T), hdecomp] with ω hllr hd
      rw [hllr]
      have hsum : (∑ k : κ, (hW k).localItoIntegral (H k) T ω) =
          (∑ k : κ, (hWH k).itoIntegral (horizonRestrict T H k) T ω) + multiQuadVar H T ω := by
        rw [multiQuadVar_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hd k
      rw [hsum]; ring
    have hI_int (k : κ) : Integrable ((hWH k).itoIntegral (horizonRestrict T H k) T) Q :=
      ((hWH k).memLp_itoIntegral (hcQ k) (hHT_bi_Q k) T).integrable one_le_two
    have hllr_int : Integrable (llr Q P) Q :=
      ((integrable_finsetSum _ fun k _ ↦ hI_int k).add (hInt.const_mul (1 / 2))).congr
        hllr_Q.symm
    have hllr_integral : ∫ ω, llr Q P ω ∂Q = ∫ ω, (1 / 2) * multiQuadVar H T ω ∂Q := by
      rw [integral_congr_ae hllr_Q,
        integral_add (integrable_finsetSum _ fun k _ ↦ hI_int k) (hInt.const_mul (1 / 2)),
        integral_finsetSum _ fun k _ ↦ hI_int k,
        Finset.sum_eq_zero fun k _ ↦ (hWH k).integral_itoIntegral_eq_zero (hcQ k) (hHT_bi_Q k) T,
        zero_add]
    have hne_top : klDiv Q P ≠ ∞ := klDiv_ne_top hQP hllr_int
    have htoReal : (klDiv Q P).toReal = ∫ ω, (1 / 2) * multiQuadVar H T ω ∂Q := by
      rw [toReal_klDiv hQP hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
        hllr_integral]
    rw [← ENNReal.ofReal_toReal hne_top, htoReal,
      ofReal_integral_eq_lintegral_ofReal (hInt.const_mul (1 / 2))
        (.of_forall fun ω ↦ mul_nonneg (by norm_num) (multiQuadVar_nonneg H T ω))]
  · have htop : ∫⁻ ω, ENNReal.ofReal ((1 / 2) * multiQuadVar H T ω) ∂Q = ⊤ := by
      by_contra hne
      have hhalf : Integrable (fun ω ↦ (1 / 2) * multiQuadVar H T ω) Q :=
        (lintegral_ofReal_ne_top_iff_integrable
          (hqv_meas.const_mul (1 / 2)).aestronglyMeasurable
          (.of_forall fun ω ↦ mul_nonneg (by norm_num) (multiQuadVar_nonneg H T ω))).mp hne
      exact hInt ((hhalf.const_mul 2).congr (.of_forall fun ω ↦ by dsimp only; ring))
    rw [htop]
    rcases isEmpty_or_nonempty κ with h_empty | h_nonempty
    · have h0 : multiQuadVar H T = 0 := by ext ω; simp [multiQuadVar_apply]
      exact absurd (by rw [h0]; exact integrable_zero _ _ _) hInt
    obtain ⟨σ, hσ_stop, hσ_top, hσ_qv⟩ := exists_stopping_tendsto_top_itoQuadVar_le hH T
    let Hn : ℕ → κ → ℝ≥0 → MultiWienerSpace κ → ℝ :=
      fun n k s ω ↦ if (s : WithTop ℝ≥0) ≤ σ n ω then H k s ω else 0
    have hHn_loc (n : ℕ) (k : κ) : LocallyBrownianIntegrable ℱ P (Hn n k) :=
      (hH k).ite_le (hσ_stop n)
    have hHn_bound (n : ℕ) : ∀ᵐ ω ∂P,
        multiQuadVar (Hn n) T ω ≤ (Fintype.card κ : ℝ) * (n + 1 : ℝ) := by
      filter_upwards [ae_all_iff.mpr (hσ_qv n)] with ω hω
      rw [multiQuadVar_apply]
      calc ∑ k : κ, itoQuadVar (Hn n k) T ω
          ≤ ∑ _ : κ, (n + 1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hω k
        _ = (Fintype.card κ : ℝ) * (n + 1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hHn_P (n : ℕ) : Integrable (multiQuadVar (Hn n) T) P :=
      (integrable_const ((Fintype.card κ : ℝ) * (n + 1 : ℝ))).mono'
        (((isStronglyPredictable_multiQuadVar
          (fun k ↦ (hHn_loc n k).isStronglyPredictable)).stronglyAdapted T).mono
          (ℱ.le T)).aestronglyMeasurable
        (Filter.Eventually.mono (hHn_bound n) fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (multiQuadVar_nonneg _ T ω)]; exact hω)
    have hHn_Q (n : ℕ) : Integrable (multiQuadVar (Hn n) T) Q :=
      (integrable_const ((Fintype.card κ : ℝ) * (n + 1 : ℝ))).mono'
        (((isStronglyPredictable_multiQuadVar
          (fun k ↦ (hHn_loc n k).isStronglyPredictable)).stronglyAdapted T).mono
          (ℱ.le T)).aestronglyMeasurable
        (Filter.Eventually.mono (hQP (hHn_bound n)) fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (multiQuadVar_nonneg _ T ω)]; exact hω)
    have hHn_Nov (n : ℕ) :
        Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar (Hn n) T ω)) P :=
      (integrable_const (Real.exp ((1 / 2) * ((Fintype.card κ : ℝ) * (n + 1 : ℝ))))).mono'
        (Real.continuous_exp.measurable.comp
          ((((isStronglyPredictable_multiQuadVar
            (fun k ↦ (hHn_loc n k).isStronglyPredictable)).stronglyAdapted T).mono
            (ℱ.le T)).measurable.const_mul _)).aestronglyMeasurable
        (Filter.Eventually.mono (hHn_bound n) fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (by norm_num)))
    have hstep_le (n : ℕ) :
        ENNReal.ofReal ((1 / 2) * ∫ ω, multiQuadVar (Hn n) T ω ∂Q) ≤ klDiv Q P := by
      let fn : MultiWienerSpace κ → ℝ := fun ω ↦
        (∑ k : κ, (hW k).localItoIntegral (Hn n k) T ω) - (1 / 2) * multiQuadVar (Hn n) T ω
      have hHn_loc_Q (k : κ) : LocallyBrownianIntegrable ℱ Q (Hn n k) :=
        ⟨(hHn_loc n k).isStronglyPredictable, hQP (hHn_loc n k).ae_memLp⟩
      have hHTn_bi_Q (k : κ) : BrownianIntegrable ℱ Q (horizonRestrict T (Hn n) k) :=
        brownianIntegrable_horizonRestrict_of_integrable hHn_loc_Q (hHn_Q n) k
      have hcov_self (k : κ) (ω : MultiWienerSpace κ) :
          itoCovariation (Hn n k) (H k) T ω = itoQuadVar (Hn n k) T ω := by
        rw [itoCovariation_apply, itoQuadVar_apply]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        dsimp only [Hn]; split_ifs <;> ring
      have hfn_Q : fn =ᵐ[Q] fun ω ↦
          (∑ k : κ, (hWH k).itoIntegral (horizonRestrict T (Hn n) k) T ω) +
            (1 / 2) * multiQuadVar (Hn n) T ω := by
        have hall := ae_all_iff.mpr fun k ↦
          localItoIntegral_eq_girsanovDrift_itoIntegral_add_itoCovariation hH hNov (hHn_loc n)
            (hHn_P n) (hHn_Q n) k
        filter_upwards [hall] with ω hω
        dsimp only [fn]
        have hsum : (∑ k : κ, (hW k).localItoIntegral (Hn n k) T ω) =
            (∑ k : κ, (hWH k).itoIntegral (horizonRestrict T (Hn n) k) T ω) +
              multiQuadVar (Hn n) T ω := by
          rw [multiQuadVar_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hω k, hcov_self k ω]
        rw [hsum]; ring
      have hIn_int (k : κ) :
          Integrable ((hWH k).itoIntegral (horizonRestrict T (Hn n) k) T) Q :=
        ((hWH k).memLp_itoIntegral (hcQ k) (hHTn_bi_Q k) T).integrable one_le_two
      have hfn_int_Q : Integrable fn Q :=
        ((integrable_finsetSum _ fun k _ ↦ hIn_int k).add ((hHn_Q n).const_mul (1 / 2))).congr
          hfn_Q.symm
      have hfn_integral_Q : ∫ ω, fn ω ∂Q = (1 / 2) * ∫ ω, multiQuadVar (Hn n) T ω ∂Q := by
        rw [integral_congr_ae hfn_Q,
          integral_add (integrable_finsetSum _ fun k _ ↦ hIn_int k) ((hHn_Q n).const_mul (1 / 2)),
          integral_finsetSum _ fun k _ ↦ hIn_int k,
          Finset.sum_eq_zero fun k _ ↦ (hWH k).integral_itoIntegral_eq_zero (hcQ k) (hHTn_bi_Q k) T,
          zero_add, integral_const_mul]
      have hexp_eq : (fun ω ↦ Real.exp (fn ω)) = multiStochasticExp (Hn n) T := by
        ext ω; rw [multiStochasticExp_apply]
        have hfac (k : κ) : (hW k).stochasticExp (Hn n k) T ω =
            Real.exp ((hW k).localItoIntegral (Hn n k) T ω -
              (1 / 2) * itoQuadVar (Hn n k) T ω) :=
          (hW k).stochasticExp_apply (Hn n k) T ω
        simp_rw [hfac, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← multiQuadVar_apply]; rfl
      have hexp_int_P : Integrable (fun ω ↦ Real.exp (fn ω)) P := by
        rw [hexp_eq]
        exact (integrable_and_integral_le_one_multiStochasticExp (hHn_loc n) T).1
      have hlog_P : Real.log (∫ ω, Real.exp (fn ω) ∂P) = 0 := by
        rw [hexp_eq, integral_multiStochasticExp_eq_one_of_novikov (hHn_loc n) (hHn_Nov n),
          Real.log_one]
      have hdv := ofReal_integral_sub_log_integral_exp_le_klDiv hfn_int_Q hexp_int_P
      rwa [hfn_integral_Q, hlog_P, sub_zero] at hdv
    have hqv_lim_Q : ∀ᵐ ω ∂Q,
        Tendsto (fun n ↦ ENNReal.ofReal ((1 / 2) * multiQuadVar (Hn n) T ω)) atTop
          (𝓝 (ENNReal.ofReal ((1 / 2) * multiQuadVar H T ω))) := by
      filter_upwards [hQP hσ_top] with ω htopω
      refine (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul ?_)
      refine tendsto_const_nhds.congr'
        ((htopω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T))).mono fun n hn ↦ ?_)
      simp only [multiQuadVar_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [itoQuadVar_apply, itoQuadVar_apply]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [Hn]; rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hn.le)]
    have hfatou : ⊤ ≤ klDiv Q P := by
      calc (⊤ : ℝ≥0∞)
          = ∫⁻ ω, ENNReal.ofReal ((1 / 2) * multiQuadVar H T ω) ∂Q := htop.symm
        _ = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal ((1 / 2) * multiQuadVar (Hn n) T ω))
              atTop ∂Q :=
            lintegral_congr_ae (hqv_lim_Q.mono fun _ h ↦ h.liminf_eq.symm)
        _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((1 / 2) * multiQuadVar (Hn n) T ω) ∂Q)
              atTop :=
            lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp
              ((((isStronglyPredictable_multiQuadVar
                (fun k ↦ (hHn_loc n k).isStronglyPredictable)).stronglyAdapted T).mono
                (ℱ.le T)).measurable.const_mul _)
        _ = liminf (fun n ↦ ENNReal.ofReal ((1 / 2) * ∫ ω, multiQuadVar (Hn n) T ω ∂Q))
              atTop := by
            refine liminf_congr (.of_forall fun n ↦ ?_)
            rw [← ofReal_integral_eq_lintegral_ofReal ((hHn_Q n).const_mul (1 / 2))
              (.of_forall fun ω ↦ mul_nonneg (by norm_num) (multiQuadVar_nonneg _ T ω)),
              integral_const_mul]
        _ ≤ liminf (fun _ : ℕ ↦ klDiv Q P) atTop := liminf_le_liminf (.of_forall hstep_le)
        _ = klDiv Q P := liminf_const (b := klDiv Q P)
    exact top_le_iff.mp hfatou

/-- **Finiteness characterization of multi-dimensional Girsanov relative entropy**: under Novikov's
condition at horizon `T`, `klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ) ≠ ⊤` if and
only if `Integrable (multiQuadVar H T) (multiGirsanovMeasure H T)`. -/
theorem klDiv_multiGirsanovMeasure_ne_top_iff {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ)) :
    klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ) ≠ ⊤ ↔
      Integrable (multiQuadVar H T) (multiGirsanovMeasure H T) := by
  let Q := multiGirsanovMeasure H T
  have hqv_meas : Measurable (multiQuadVar H T) :=
    ((isStronglyPredictable_multiQuadVar (fun k ↦ (hH k).isStronglyPredictable)).stronglyAdapted
      T).mono ((multiWienerFiltration κ).le T) |>.measurable
  rw [klDiv_multiGirsanovMeasure_eq hH hNov, lintegral_ofReal_ne_top_iff_integrable
    (hqv_meas.const_mul (1 / 2)).aestronglyMeasurable
    (.of_forall fun ω ↦ mul_nonneg (by norm_num) (multiQuadVar_nonneg H T ω))]
  refine ⟨fun h ↦ (h.const_mul 2).congr (.of_forall fun ω ↦ by dsimp only; ring),
    fun h ↦ h.const_mul (1 / 2)⟩

/-- **Bochner-integral Girsanov relative entropy identity**: under Novikov's condition and
`Integrable (multiQuadVar H T) (multiGirsanovMeasure H T)`, the relative entropy equals
`ENNReal.ofReal ((1 / 2) * ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T))`. -/
theorem klDiv_multiGirsanovMeasure_eq_of_integrable {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    (hInt : Integrable (multiQuadVar H T) (multiGirsanovMeasure H T)) :
    klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ) =
      ENNReal.ofReal ((1 / 2) * ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T)) := by
  rw [klDiv_multiGirsanovMeasure_eq hH hNov,
    ← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul (1 / 2))
      (.of_forall fun ω ↦ mul_nonneg (by norm_num) (multiQuadVar_nonneg H T ω)),
    integral_const_mul]

/-- **Real-valued Girsanov relative entropy identity**: under Novikov's condition and
`Integrable (multiQuadVar H T) (multiGirsanovMeasure H T)`,
`(klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ)).toReal` equals
`(1 / 2) * ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T)`. -/
theorem toReal_klDiv_multiGirsanovMeasure_eq {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    (hInt : Integrable (multiQuadVar H T) (multiGirsanovMeasure H T)) :
    (klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ)).toReal =
      (1 / 2) * ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T) := by
  rw [klDiv_multiGirsanovMeasure_eq_of_integrable hH hNov hInt,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (integral_nonneg fun ω ↦ multiQuadVar_nonneg H T ω))]

private lemma novikov_and_integrable_multiQuadVar_of_bdd_on_Ioc {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K) :
    Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω)) (multiWienerMeasure κ) ∧
      Integrable (multiQuadVar H T) (multiGirsanovMeasure H T) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let Q := multiGirsanovMeasure H T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure hH hbdd
  let M : ℝ := (Fintype.card κ : ℝ) * (max K 0) ^ 2 * (T : ℝ)
  have hqv_le (ω : MultiWienerSpace κ) : multiQuadVar H T ω ≤ M := by
    rw [multiQuadVar_apply]
    have hterm (k : κ) : itoQuadVar (H k) T ω ≤ (max K 0) ^ 2 * (T : ℝ) := by
      rw [itoQuadVar_apply]
      by_cases hsq : IntegrableOn (fun s ↦ (H k s ω) ^ 2) (Set.Ioc 0 T) nnvolume
      · calc ∫ s in Set.Ioc 0 T, (H k s ω) ^ 2 ∂nnvolume
            ≤ ∫ _ in Set.Ioc 0 T, (max K 0) ^ 2 ∂nnvolume :=
              setIntegral_mono_on hsq
                (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                measurableSet_Ioc fun s hs ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) ((hbdd k s hs ω).trans (le_max_left _ _)) 2
          _ = (max K 0) ^ 2 * (T : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
                tsub_zero, ENNReal.coe_toReal, mul_comm]
      · rw [integral_undef hsq]
        exact mul_nonneg (sq_nonneg _) T.coe_nonneg
    calc ∑ k : κ, itoQuadVar (H k) T ω
        ≤ ∑ _ : κ, (max K 0) ^ 2 * (T : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = M := by simp [M, nsmul_eq_mul, mul_assoc]
  have hqv_meas : Measurable (multiQuadVar H T) :=
    ((isStronglyPredictable_multiQuadVar (fun k ↦ (hH k).isStronglyPredictable)).stronglyAdapted
      T).mono (ℱ.le T) |>.measurable
  refine ⟨Integrable.of_bound (Real.continuous_exp.measurable.comp
      (hqv_meas.const_mul _)).aestronglyMeasurable
      (Real.exp ((1 / 2) * M)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hqv_le ω) (by norm_num))),
    Integrable.of_bound hqv_meas.aestronglyMeasurable M (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (multiQuadVar_nonneg H T ω)]; exact hqv_le ω)⟩

/-- **Girsanov relative entropy for drifts bounded on `(0, T] × Ω`**: when each `H k` is
`LocallyBrownianIntegrable` and uniformly bounded on `(0, T]`,
`klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ)` is finite and equals
`ENNReal.ofReal ((1 / 2) * ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T))`. -/
theorem klDiv_multiGirsanovMeasure_eq_of_bdd_on_Ioc {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0} {K : ℝ} (hbdd : ∀ k, ∀ s ∈ Set.Ioc 0 T, ∀ ω, |H k s ω| ≤ K) :
    klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ) =
      ENNReal.ofReal ((1 / 2) * ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T)) := by
  obtain ⟨hNov, hInt⟩ := novikov_and_integrable_multiQuadVar_of_bdd_on_Ioc hH hbdd
  exact klDiv_multiGirsanovMeasure_eq_of_integrable hH hNov hInt

/-- **Cameron–Martin relative entropy for deterministic `L²` drifts**: for any measurable
deterministic functions `h : κ → ℝ≥0 → ℝ` with `∀ k t, MemLp (h k) 2 (timeMeasure t)`,
`klDiv (multiGirsanovMeasure (fun k s _ ↦ h k s) T) (multiWienerMeasure κ)` equals
`ENNReal.ofReal ((1 / 2) * ∑ k : κ, ∫ s in Set.Ioc 0 T, (h k s) ^ 2 ∂nnvolume)`. -/
theorem klDiv_multiGirsanovMeasure_deterministic_eq {κ : Type*} [Fintype κ]
    (h : κ → ℝ≥0 → ℝ) (hm : ∀ k, Measurable (h k))
    (hL2 : ∀ k (t : ℝ≥0), MemLp (h k) 2 (timeMeasure t)) (T : ℝ≥0) :
    let H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ := fun k s _ ↦ h k s
    klDiv (multiGirsanovMeasure H T) (multiWienerMeasure κ) =
      ENNReal.ofReal ((1 / 2) * ∑ k : κ, ∫ s in Set.Ioc 0 T, (h k s) ^ 2 ∂nnvolume) := by
  intro H
  let P := multiWienerMeasure κ
  let Q := multiGirsanovMeasure H T
  have hloc : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) P (H k) := fun k ↦
    (brownianIntegrable_deterministic (ℱ := multiWienerFiltration κ) (P := P)
      (hm k) (hL2 k)).locallyBrownianIntegrable
  let E : ℝ := ∑ k : κ, ∫ s in Set.Ioc 0 T, (h k s) ^ 2 ∂nnvolume
  have hqv_eq (ω : MultiWienerSpace κ) : multiQuadVar H T ω = E := by
    rw [multiQuadVar_apply]
    exact Finset.sum_congr rfl fun k _ ↦ itoQuadVar_apply (H k) T ω
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω)) P :=
    (integrable_const (Real.exp ((1 / 2) * E))).congr
      (.of_forall fun ω ↦ by dsimp only; rw [hqv_eq])
  have : IsProbabilityMeasure Q := isProbabilityMeasure_multiGirsanovMeasure_of_novikov hloc hNov
  have hInt : Integrable (multiQuadVar H T) Q :=
    (integrable_const E).congr (.of_forall fun ω ↦ (hqv_eq ω).symm)
  rw [klDiv_multiGirsanovMeasure_eq_of_integrable hloc hNov hInt]
  simp_rw [hqv_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl

/-- **Cameron–Martin relative entropy for constant drifts**: for any `c : κ → ℝ` and `T : ℝ≥0`,
`klDiv (multiGirsanovMeasure (fun k _ _ ↦ c k) T) (multiWienerMeasure κ)` equals
`ENNReal.ofReal ((1 / 2) * (∑ k : κ, (c k) ^ 2) * (T : ℝ))`. -/
theorem klDiv_multiGirsanovMeasure_const_eq {κ : Type*} [Fintype κ] (c : κ → ℝ) (T : ℝ≥0) :
    klDiv (multiGirsanovMeasure (fun k _ _ ↦ c k) T) (multiWienerMeasure κ) =
      ENNReal.ofReal ((1 / 2) * (∑ k : κ, (c k) ^ 2) * (T : ℝ)) := by
  simpa only [Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, setIntegral_const,
    smul_eq_mul, mul_comm (T : ℝ), ← Finset.sum_mul, mul_assoc] using
    klDiv_multiGirsanovMeasure_deterministic_eq
      (fun k _ ↦ c k) (fun _ ↦ measurable_const) (fun k _ ↦ memLp_const (c k)) T

/-- **Donsker–Varadhan path-space variational bound (`ℝ≥0∞` form)**: under Novikov's condition at
horizon `T`, for any path functional `f : MultiWienerSpace κ → ℝ` with
`Integrable f (multiGirsanovMeasure H T)` and
`Integrable (fun ω ↦ exp (f ω)) (multiWienerMeasure κ)`,
`ENNReal.ofReal (∫ ω, f ω ∂Q - Real.log (∫ ω, exp (f ω) ∂P)) ≤
  ∫⁻ ω, ENNReal.ofReal ((1 / 2) * multiQuadVar H T ω) ∂Q`. -/
theorem ofReal_integral_sub_log_integral_exp_le_multiGirsanov_entropy {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    {f : MultiWienerSpace κ → ℝ} (hf : Integrable f (multiGirsanovMeasure H T))
    (hef : Integrable (fun ω ↦ Real.exp (f ω)) (multiWienerMeasure κ)) :
    ENNReal.ofReal (∫ ω, f ω ∂(multiGirsanovMeasure H T) -
        Real.log (∫ ω, Real.exp (f ω) ∂(multiWienerMeasure κ))) ≤
      ∫⁻ ω, ENNReal.ofReal ((1 / 2) * multiQuadVar H T ω) ∂(multiGirsanovMeasure H T) := by
  have : IsProbabilityMeasure (multiGirsanovMeasure H T) :=
    isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  rw [← klDiv_multiGirsanovMeasure_eq hH hNov]
  exact ofReal_integral_sub_log_integral_exp_le_klDiv hf hef

/-- **Donsker–Varadhan path-space variational bound (`ℝ` form)**: when
`Integrable (multiQuadVar H T) (multiGirsanovMeasure H T)` also holds,
`∫ ω, f ω ∂Q - Real.log (∫ ω, exp (f ω) ∂P) ≤ (1 / 2) * ∫ ω, multiQuadVar H T ω ∂Q`. -/
theorem integral_sub_log_integral_exp_le_multiGirsanov_entropy {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    (hInt : Integrable (multiQuadVar H T) (multiGirsanovMeasure H T))
    {f : MultiWienerSpace κ → ℝ} (hf : Integrable f (multiGirsanovMeasure H T))
    (hef : Integrable (fun ω ↦ Real.exp (f ω)) (multiWienerMeasure κ)) :
    ∫ ω, f ω ∂(multiGirsanovMeasure H T) -
        Real.log (∫ ω, Real.exp (f ω) ∂(multiWienerMeasure κ)) ≤
      (1 / 2) * ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T) := by
  have hle := ofReal_integral_sub_log_integral_exp_le_multiGirsanov_entropy hH hNov hf hef
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul (1 / 2))
    (.of_forall fun ω ↦ mul_nonneg (by norm_num) (multiQuadVar_nonneg H T ω)),
    integral_const_mul] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun ω ↦ multiQuadVar_nonneg H T ω))).mp hle

/-- **Girsanov event entropy–energy inequality**: for any measurable path event
`s : Set (MultiWienerSpace κ)` and any `t : ℝ`,
`t * Q.real s - (exp t - 1) * P.real s ≤ (1 / 2) * ∫ ω, multiQuadVar H T ω ∂Q`. -/
theorem integral_mul_measureReal_sub_le_multiGirsanov_entropy {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω))
      (multiWienerMeasure κ))
    (hInt : Integrable (multiQuadVar H T) (multiGirsanovMeasure H T))
    (s : Set (MultiWienerSpace κ)) (t : ℝ) :
    t * (multiGirsanovMeasure H T).real s -
        (Real.exp t - 1) * (multiWienerMeasure κ).real s ≤
      (1 / 2) * ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T) := by
  have : IsProbabilityMeasure (multiGirsanovMeasure H T) :=
    isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hle := ofReal_mul_measureReal_sub_le_klDiv
    (μ := multiGirsanovMeasure H T) (ν := multiWienerMeasure κ) (s := s) (t := t)
  rw [klDiv_multiGirsanovMeasure_eq_of_integrable hH hNov hInt] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun ω ↦ multiQuadVar_nonneg H T ω))).mp hle

/-- **Pinsker's total-variation inequality for Girsanov measures (`ℝ≥0∞` form)**:
`etvDist (multiGirsanovMeasure H T) (multiWienerMeasure κ) ^ 2 ≤
  2 * ∫⁻ ω, ENNReal.ofReal ((1 / 2) * multiQuadVar H T ω) ∂(multiGirsanovMeasure H T)`. -/
theorem etvDist_sq_multiGirsanovMeasure_le {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω)) (multiWienerMeasure κ)) :
    etvDist (multiGirsanovMeasure H T) (multiWienerMeasure κ) ^ 2 ≤
      2 * ∫⁻ ω, ENNReal.ofReal ((1 / 2) * multiQuadVar H T ω) ∂(multiGirsanovMeasure H T) := by
  have : IsProbabilityMeasure (multiGirsanovMeasure H T) :=
    isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  rw [← klDiv_multiGirsanovMeasure_eq hH hNov]; exact etvDist_sq_le_two_mul_klDiv

/-- **Pinsker's total-variation inequality for Girsanov measures (`ℝ` form)**:
`(tvDist (multiGirsanovMeasure H T) (multiWienerMeasure κ)) ^ 2 ≤
  ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T)`. -/
theorem tvDist_sq_multiGirsanovMeasure_le {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω)) (multiWienerMeasure κ))
    (hInt : Integrable (multiQuadVar H T) (multiGirsanovMeasure H T)) :
    (tvDist (multiGirsanovMeasure H T) (multiWienerMeasure κ)) ^ 2 ≤
      ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T) := by
  have : IsProbabilityMeasure (multiGirsanovMeasure H T) :=
    isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hetv := etvDist_sq_multiGirsanovMeasure_le hH hNov
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul (1 / 2))
    (.of_forall fun ω ↦ mul_nonneg (by norm_num) (multiQuadVar_nonneg H T ω)),
    integral_const_mul] at hetv
  have htv_eq : (etvDist (multiGirsanovMeasure H T) (multiWienerMeasure κ) ^ 2).toReal =
      (tvDist (multiGirsanovMeasure H T) (multiWienerMeasure κ)) ^ 2 := by
    rw [ENNReal.toReal_pow, ← ofReal_tvDist, ENNReal.toReal_ofReal tvDist_nonneg]
  rw [← htv_eq]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal
      (mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ multiQuadVar_nonneg H T ω)),
    ← mul_assoc, mul_one_div_cancel (by norm_num), one_mul] at htoReal

/-- **Pinsker event probability deviation bound for Girsanov measures**: for every measurable path
event `s : Set (MultiWienerSpace κ)`,
`4 * (Q.real s - P.real s) ^ 2 ≤ ∫ ω, multiQuadVar H T ω ∂Q`. -/
theorem measureReal_sub_sq_multiGirsanovMeasure_le {κ : Type*} [Fintype κ]
    {H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k))
    {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H T ω)) (multiWienerMeasure κ))
    (hInt : Integrable (multiQuadVar H T) (multiGirsanovMeasure H T))
    {s : Set (MultiWienerSpace κ)} (hs : MeasurableSet s) :
    4 * ((multiGirsanovMeasure H T).real s - (multiWienerMeasure κ).real s) ^ 2 ≤
      ∫ ω, multiQuadVar H T ω ∂(multiGirsanovMeasure H T) := by
  have : IsProbabilityMeasure (multiGirsanovMeasure H T) :=
    isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have h2 := two_mul_sq_measureReal_sub_le_klDiv
    (μ := multiGirsanovMeasure H T) (ν := multiWienerMeasure κ) hs
  rw [klDiv_multiGirsanovMeasure_eq_of_integrable hH hNov hInt] at h2
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun ω ↦ multiQuadVar_nonneg H T ω))).mp h2
  linarith

/-- **Canonical two-coordinate Girsanov relative-entropy and Pinsker witness**: on
`MultiWienerSpace (Fin 2)` (which is `[Nontrivial]`) with constant drift `c = ![1, -1]` and
horizon `T = 1`, `klDiv (multiGirsanovMeasure H 1) (multiWienerMeasure (Fin 2)) = ENNReal.ofReal 1`
(hence `1` in `ℝ`), while `multiQuadVar H 1 ω = 2` everywhere and `tvDist Q P ≤ √2`. -/
theorem exists_multiWiener_fin2_girsanov_entropy_witness :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
      ∃ (H : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ),
        (∀ k, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
          (multiWienerMeasure (Fin 2)) (H k)) ∧
        IsProbabilityMeasure (multiGirsanovMeasure H 1) ∧
        (∀ ω, multiQuadVar H 1 ω = 2) ∧
        klDiv (multiGirsanovMeasure H 1) (multiWienerMeasure (Fin 2)) = ENNReal.ofReal 1 ∧
        (klDiv (multiGirsanovMeasure H 1) (multiWienerMeasure (Fin 2))).toReal = 1 ∧
        (tvDist (multiGirsanovMeasure H 1) (multiWienerMeasure (Fin 2))) ^ 2 ≤ 2 := by
  have hnt : Nontrivial (MultiWienerSpace (Fin 2)) :=
    ⟨⟨fun _ _ ↦ ContinuousMap.const unitInterval 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ by have h01 : (0 : ℝ) = 1 := congrArg (fun ω ↦ ω 0 0 0) h; norm_num at h01⟩⟩
  let c : Fin 2 → ℝ := ![1, -1]
  let H : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun k _ _ ↦ c k
  have hH : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) (H k) := fun k ↦
    (brownianIntegrable_deterministic (measurable_const : Measurable (fun _ : ℝ≥0 ↦ c k))
      fun _ ↦ memLp_const (c k)).locallyBrownianIntegrable
  have hsum_sq : (∑ k : Fin 2, (c k) ^ 2) = 2 := by rw [Fin.sum_univ_two]; norm_num [c]
  have hqv : ∀ ω, multiQuadVar H 1 ω = 2 := fun ω ↦ by
    rw [multiQuadVar_apply]
    simp only [H, itoQuadVar_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal, NNReal.coe_one, one_mul, hsum_sq]
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiQuadVar H 1 ω))
      (multiWienerMeasure (Fin 2)) :=
    (integrable_const (Real.exp ((1 / 2) * 2))).congr (.of_forall fun ω ↦ by dsimp only; rw [hqv])
  have hProb : IsProbabilityMeasure (multiGirsanovMeasure H 1) :=
    isProbabilityMeasure_multiGirsanovMeasure_of_novikov hH hNov
  have hInt : Integrable (multiQuadVar H 1) (multiGirsanovMeasure H 1) :=
    (integrable_const 2).congr (.of_forall fun ω ↦ (hqv ω).symm)
  have hkl : klDiv (multiGirsanovMeasure H 1) (multiWienerMeasure (Fin 2)) = ENNReal.ofReal 1 := by
    simpa only [hsum_sq, NNReal.coe_one, mul_one, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0)]
      using klDiv_multiGirsanovMeasure_const_eq c 1
  have htv := tvDist_sq_multiGirsanovMeasure_le hH hNov hInt
  rw [show (fun ω ↦ multiQuadVar H 1 ω) = fun _ ↦ (2 : ℝ) from funext hqv,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at htv
  exact ⟨hnt, H, hH, hProb, hqv, hkl, by rw [hkl, ENNReal.toReal_ofReal zero_le_one], htv⟩
end GirsanovEntropy
end ProbabilityTheory
end
