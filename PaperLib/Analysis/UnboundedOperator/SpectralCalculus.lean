/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley.Spectral
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic

import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Spectral Projection-Valued Measure and Unbounded Borel Functional Calculus

This module constructs the spectral projection-valued measure `LinearPMap.spectralPVM` of an
unbounded self-adjoint partial linear map `A : H →ₗ.[ℂ] H` on a complex Hilbert space `H` by
pushing forward the spectral measure of its unitary Cayley transform `A.cayley` along
`Complex.inverseCayleyCoord`, establishes domain, norm, quadratic-form, and resolvent
representations (including spectral positivity and negative-real resolvents for nonnegative
operators), and develops the unbounded Borel functional calculus `LinearPMap.borelFunc` for real
Borel measurable functions together with its pushforward spectral mapping theorem.

## Main declarations

* `LinearPMap.spectralPVM`, `LinearPMap.spectralPVM_def`: the real-line spectral projection-valued
  measure via `Complex.inverseCayleyCoord` pushforward of `A.cayley.spectralPVM`.
* `LinearPMap.nonnegResolventSymbol`, `LinearPMap.nonnegResolventSymbol_apply`,
  `LinearPMap.spectralPVM_resolvent`, `LinearPMap.IsNonnegative.spectralPVM_resolvent_neg_ofReal`:
  spectral-integral representation of the resolvent at nonreal and negative real parameters.
* `LinearPMap.mem_domain_iff_integrable_sq`, `LinearPMap.norm_sq_apply_eq_integral`,
  `LinearPMap.inner_self_apply_eq_integral`, `LinearPMap.spectralProj_Icc_mem_domain`,
  `LinearPMap.tendsto_spectralProj_Icc`: domain, norm, quadratic-form, and spectral-cutoff
  characterizations.
* `LinearPMap.IsNonnegative.neg_ofReal_mem_continuousResolventSet`,
  `LinearPMap.IsNonnegative.norm_resolvent_neg_ofReal_le`,
  `LinearPMap.IsNonnegative.neg_resolvent_neg_ofReal_nonneg`,
  `LinearPMap.IsNonnegative.spectralPVM_proj_Iio_zero`,
  `LinearPMap.IsNonnegative.spectralPVM_ae_nonneg`: negative-real resolvent bounds and spectral
  positivity for nonnegative self-adjoint operators.
* `LinearPMap.borelFuncDomain`, `LinearPMap.borelFunc`, `LinearPMap.dense_borelFunc_domain`,
  `LinearPMap.tendsto_borelFunc_apply`, `LinearPMap.norm_sq_borelFunc_apply`,
  `LinearPMap.inner_borelFunc_self`, `LinearPMap.isSelfAdjoint_borelFunc`,
  `LinearPMap.isNonnegative_borelFunc`, `LinearPMap.borelFunc_congr_ae`, `LinearPMap.borelFunc_id`,
  `LinearPMap.borelFunc_eq_integral_of_bdd`, `LinearPMap.spectralProj_Icc_mem_borelFunc_domain`,
  `LinearPMap.borelFunc_resolvent`, `LinearPMap.spectralPVM_borelFunc`: unbounded Borel functional
  calculus and its pushforward spectral measure.
* `LinearPMap.borelFunc_zero`, `LinearPMap.borelFunc_zero_euclideanSpace`: concrete witnesses on
  `EuclideanSpace ℂ (Fin 2)`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VIII.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265 (2012),
  Chapters 4–5 and 13.
* Monica Conti, Lorenzo Liverani, Vittorino Pata, *On the Moore-Gibson-Thompson equation with
  memory with nonconvex kernels*, arXiv:2106.12391 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Auxiliary projection-valued measure lemmas -/

section PVMAux

variable {X : Type*} [MeasurableSpace X]

private lemma pvm_diag_zero (P : ProjValMeasure X H) : P.diag 0 = 0 :=
  Measure.measure_univ_eq_zero.mp (by simp)

private lemma pvm_diag_smul (P : ProjValMeasure X H) (c : ℂ) (x : H) :
    P.diag (c • x) = (‖c‖ₑ ^ 2) • P.diag x := by
  refine Measure.ext fun B hB ↦ ?_
  rw [← P.enorm_sq_proj_apply B hB, ContinuousLinearMap.map_smul, eNorm_smul, mul_pow,
    P.enorm_sq_proj_apply B hB, _root_.smul_apply, smul_eq_mul]

private lemma pvm_diag_add_le (P : ProjValMeasure X H) (x y : H) :
    P.diag (x + y) ≤ (2 : ℝ≥0∞) • P.diag x + (2 : ℝ≥0∞) • P.diag y := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [← P.enorm_sq_proj_apply B hB, ContinuousLinearMap.map_add, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, ← P.enorm_sq_proj_apply B hB x,
    ← P.enorm_sq_proj_apply B hB y, smul_eq_mul, smul_eq_mul]
  have hreal : ‖P.proj B hB x + P.proj B hB y‖ ^ 2 ≤
      2 * ‖P.proj B hB x‖ ^ 2 + 2 * ‖P.proj B hB y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (P.proj B hB x) (P.proj B hB y)) 2
    nlinarith [sq_nonneg (‖P.proj B hB x‖ - ‖P.proj B hB y‖)]
  have hof := ENNReal.ofReal_le_ofReal hreal
  simpa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_add (mul_nonneg zero_le_two (sq_nonneg _))
      (mul_nonneg zero_le_two (sq_nonneg _)),
    ENNReal.ofReal_mul zero_le_two] using hof

private lemma pvm_integral_zero (P : ProjValMeasure X H) : P.integral 0 = 0 := by simp

private lemma pvm_integral_add (P : ProjValMeasure X H) (f g : BoundedBorelFunction X) :
    P.integral (f + g) = P.integral f + P.integral g := by simp

private lemma pvm_integral_sub (P : ProjValMeasure X H) (f g : BoundedBorelFunction X) :
    P.integral (f - g) = P.integral f - P.integral g := by simp

private lemma pvm_integral_smul (P : ProjValMeasure X H) (c : ℂ) (f : BoundedBorelFunction X) :
    P.integral (c • f) = c • P.integral f := by simp

private lemma pvm_diag_proj (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B) (x : H) :
    P.diag (P.proj B hB x) = (P.diag x).restrict B := by
  refine Measure.ext fun C hC ↦ ?_
  rw [← P.enorm_sq_proj_apply C hC, ← mul_apply_eq_comp, P.proj_inter C B hC hB,
    P.enorm_sq_proj_apply, Measure.restrict_apply hC]

private lemma pvm_diag_integral (P : ProjValMeasure X H) (f : BoundedBorelFunction X) (x : H) :
    P.diag (P.integral f x) = (P.diag x).withDensity (fun u ↦ ‖f u‖ₑ ^ 2) := by
  refine Measure.ext fun B hB ↦ ?_
  have hmul : P.proj B hB * P.integral f = P.integral (BoundedBorelFunction.indicator B hB f) := by
    rw [← P.integral_indicator hB, ← map_mul]; congr 1; ext u; by_cases hu : u ∈ B <;> simp [hu]
  rw [← P.enorm_sq_proj_apply B hB, ← mul_apply_eq_comp, hmul, withDensity_apply _ hB]
  have hsq : ‖P.integral (BoundedBorelFunction.indicator B hB f) x‖ ^ 2 =
      ∫ u in B, ‖f u‖ ^ 2 ∂(P.diag x) := by
    rw [P.norm_sq_integral_apply, ← integral_indicator hB]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by by_cases hu : u ∈ B <;> simp [hu])
  have hint : IntegrableOn (fun u ↦ ‖f u‖ ^ 2) B (P.diag x) :=
    (Integrable.of_bound (f.measurable.norm.pow_const 2).aestronglyMeasurable (‖f‖ ^ 2)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm u) 2)).integrableOn
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hsq,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact setLIntegral_congr_fun hB fun u _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma isSelfAdjoint_pvm_integral (P : ProjValMeasure X H) (f : BoundedBorelFunction X)
    (hf : ∀ u, star (f u) = f u) : IsSelfAdjoint (P.integral f) := by
  change star (P.integral f) = P.integral f; rw [← map_star]; congr 1; ext u; exact hf u

private lemma integrable_sq_of_lintegral_indicator_le (μ : Measure ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) {S : ℕ → Set ℝ} (hS : ∀ n, MeasurableSet (S n))
    (hmonoS : Monotone S) (hcov : ∀ r : ℝ, ∃ n, r ∈ S n) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbd : ∀ n : ℕ, ∫⁻ r, ENNReal.ofReal ((S n).indicator (fun r ↦ (g r) ^ 2) r) ∂μ ≤ C) :
    Integrable (fun r : ℝ ↦ (g r) ^ 2) μ := by
  let F : ℕ → ℝ → ℝ≥0∞ := fun n r ↦ ENNReal.ofReal ((S n).indicator (fun r ↦ (g r) ^ 2) r)
  have hmono : Monotone F := fun m n hmn r ↦ ENNReal.ofReal_le_ofReal <| by
    by_cases hm : r ∈ S m
    · simp [hm, hmonoS hmn hm]
    · simp [hm, Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _)]
  have hsup : (fun r ↦ ENNReal.ofReal ((g r) ^ 2)) = fun r ↦ ⨆ n : ℕ, F n r := by
    ext r; refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨N, hN⟩ := hcov r; exact le_iSup_of_le N (by simp [F, hN])
    · by_cases hr : r ∈ S n <;> simp [hr, sq_nonneg]
  have hfin : ∫⁻ r, ENNReal.ofReal ((g r) ^ 2) ∂μ < ⊤ := by
    rw [hsup, lintegral_iSup (f := F)
      (fun n ↦ ((hg.pow_const 2).indicator (hS n)).ennreal_ofReal) hmono]
    exact (iSup_le hbd).trans_lt hC.lt_top
  exact ⟨(hg.pow_const 2).aestronglyMeasurable,
    by simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (sq_nonneg _)] using hfin⟩

private lemma cauchySeq_integral_cutoff (P : ProjValMeasure ℝ H) (x : H) {g : ℝ → ℝ}
    (hg : Measurable g) (hint : Integrable (fun r : ℝ ↦ (g r) ^ 2) (P.diag x))
    (sym : ℕ → BoundedBorelFunction ℝ)
    (hsym : ∀ n r, sym n r = if |g r| ≤ (n : ℝ) then (g r : ℂ) else 0) :
    CauchySeq fun n : ℕ ↦ P.integral (sym n) x := by
  let S : ℕ → Set ℝ := fun n ↦ {r : ℝ | (n : ℝ) < |g r|}
  have hS : ∀ n, MeasurableSet (S n) := fun _ ↦
    measurableSet_Ioi.preimage (continuous_abs.measurable.comp hg)
  have htail : Tendsto (fun n : ℕ ↦ ∫ r, (S n).indicator (fun r : ℝ ↦ (g r) ^ 2) r ∂(P.diag x))
      atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ ↦ (S n).indicator (fun r : ℝ ↦ (g r) ^ 2)) (f := fun _ : ℝ ↦ (0 : ℝ))
      (bound := fun r : ℝ ↦ (g r) ^ 2) (μ := P.diag x)
      (fun n ↦ ((hg.pow_const 2).indicator (hS n)).aestronglyMeasurable) hint
      (fun n ↦ Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) r)]
        by_cases hr : r ∈ S n <;> simp [hr, sq_nonneg])
      (Eventually.of_forall fun r ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |g r|
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          have hr : r ∉ S n := not_lt.mpr (hN.trans (Nat.cast_le.mpr hn)); simp [hr])
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm, show P.integral (sym m) x - P.integral (sym n) x =
      P.integral (sym m - sym n) x by rw [pvm_integral_sub, _root_.sub_apply]]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  rw [P.norm_sq_integral_apply]
  have hle : ∫ r, ‖(sym m - sym n) r‖ ^ 2 ∂(P.diag x) ≤
      ∫ r, (S N).indicator (fun r : ℝ ↦ (g r) ^ 2) r ∂(P.diag x) := by
    refine integral_mono
      (Integrable.of_bound
        (((sym m - sym n).measurable.norm).pow_const 2).aestronglyMeasurable
        (‖sym m - sym n‖ ^ 2) (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((sym m - sym n).norm_coe_le_norm r) 2))
      (hint.indicator (hS N)) fun r ↦ ?_
    by_cases hN' : |g r| ≤ (N : ℝ)
    · have hm' := hN'.trans (Nat.cast_le.mpr hm); have hn' := hN'.trans (Nat.cast_le.mpr hn)
      have hnot : r ∉ S N := not_lt.mpr hN'; simp [hsym, hm', hn', hnot]
    · have hmem : r ∈ S N := lt_of_not_ge hN'
      simp only [Set.indicator_of_mem hmem, _root_.sub_apply, hsym]
      split_ifs <;> simp [Complex.norm_real, sq_nonneg]
  have hNN := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun r ↦
    Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) r)] at hNN
  exact hle.trans_lt hNN

private lemma tendsto_pvm_proj_iUnion_univ (P : ProjValMeasure ℝ H) {S : ℕ → Set ℝ}
    (hS : ∀ n, MeasurableSet (S n)) (hcov : ∀ r : ℝ, ∃ N, ∀ n ≥ N, r ∈ S n) (x : H) :
    Tendsto (fun n : ℕ ↦ P.proj (S n) (hS n) x) atTop (𝓝 x) := by
  have hlim : Tendsto (fun n : ℕ ↦ P.integral (BoundedBorelFunction.indicator (S n) (hS n) 1) x)
      atTop (𝓝 (P.integral 1 x)) :=
    P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) x
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ S n <;> simp [hr])
      (Eventually.of_forall fun r ↦ by
        obtain ⟨N, hN⟩ := hcov r
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by simp [hN n hn])
  simpa only [P.integral_indicator, map_one, one_apply_eq_self] using hlim

end PVMAux

/-! ### Spectral projection-valued measure -/

section SpectralPVM

private def cayleyVal (r : ℝ) : ℂ := ((r : ℂ) - I) / ((r : ℂ) + I)

private lemma cayleyVal_denom_ne_zero (r : ℝ) : (r : ℂ) + I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this

private lemma norm_cayleyVal (r : ℝ) : ‖cayleyVal r‖ = 1 := by
  rw [cayleyVal, norm_div]
  exact TauCeti.norm_sub_I_div_norm_add_I_ofReal r

/-- The **spectral projection-valued measure** on `ℝ` of a self-adjoint partial linear map `A`,
obtained by pushing forward the spectral measure of its unitary Cayley transform `A.cayley`
along `Complex.inverseCayleyCoord`. -/
def spectralPVM (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : ProjValMeasure ℝ H :=
  have := hA.isStarNormal_cayley
  A.cayley.spectralPVM.map (fun u ↦ Complex.inverseCayleyCoord (u : ℂ))
    (Complex.measurable_inverseCayleyCoord.comp measurable_subtypeVal)

/-- Explicit pushforward definition of `LinearPMap.spectralPVM`. -/
theorem spectralPVM_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    have := hA.isStarNormal_cayley
    A.spectralPVM hA = A.cayley.spectralPVM.map (fun u ↦ Complex.inverseCayleyCoord (u : ℂ))
      (Complex.measurable_inverseCayleyCoord.comp measurable_subtypeVal) := (rfl)

private lemma cayley_spectralPVM_ae_ne_one {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    have := hA.isStarNormal_cayley
    ∀ᶠ u : _root_.spectrum ℂ A.cayley in A.cayley.spectralPVM.ae, (u : ℂ) ≠ 1 := by
  have := hA.isStarNormal_cayley
  exact (A.cayley.spectralPVM.proj_eq_zero_iff_compl_mem_ae (Subtype.val ⁻¹' {1})
    (measurable_subtypeVal (measurableSet_singleton 1))).mp
    (spectralPVM_cayley_proj_preimage_singleton_one_eq_zero hA.neg_I_mem_continuousResolventSet)

/-- The bounded Borel resolvent symbol `λ ↦ (-t - max(λ, 0))⁻¹` for `t > 0`, agreeing with
`(-t - λ)⁻¹` on `[0, ∞)`. -/
def nonnegResolventSymbol (t : ℝ) (ht : 0 < t) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (-(t : ℂ) - ((max r 0 : ℝ) : ℂ))⁻¹)
    ((measurable_const.sub
      (Complex.continuous_ofReal.measurable.comp (measurable_id.max measurable_const))).inv)
    ⟨t⁻¹, inv_nonneg.mpr ht.le, fun r ↦ by
      rw [norm_inv]; refine inv_anti₀ ht ?_
      have hre : t ≤ |(-(t : ℂ) - ((max r 0 : ℝ) : ℂ)).re| := by
        simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
        rw [abs_of_nonpos (by linarith [le_max_right r 0])]; linarith [le_max_right r 0]
      exact hre.trans (Complex.abs_re_le_norm _)⟩

@[simp]
theorem nonnegResolventSymbol_apply (t : ℝ) (ht : 0 < t) (r : ℝ) :
    nonnegResolventSymbol t ht r = (-(t : ℂ) - ((max r 0 : ℝ) : ℂ))⁻¹ :=
  BoundedBorelFunction.ofFunction_apply ..

/-- **Resolvent representation via the spectral PVM.** For every nonreal scalar `z`, integrating
`λ ↦ (z - λ)⁻¹` against `A.spectralPVM hA` recovers `A.resolvent z`. -/
theorem spectralPVM_resolvent {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {z : ℂ} (hz : z.im ≠ 0) :
    (A.spectralPVM hA).integral (BoundedBorelFunction.resolventSymbol z hz) = A.resolvent z := by
  have := hA.isStarNormal_cayley
  set U := A.cayley; set P := U.spectralPVM
  have hnorm (u : _root_.spectrum ℂ U) : ‖(u : ℂ)‖ = 1 := by
    simpa [Metric.mem_sphere] using spectrum.subset_circle_of_unitary hA.cayley_mem_unitary
        u.property
  have hden (u : _root_.spectrum ℂ U) : (z - I) - (z + I) * (u : ℂ) ≠ 0 := by
    intro h0
    have hn : ‖z - I‖ = ‖z + I‖ := by
      simpa [norm_mul, hnorm u] using congrArg norm (sub_eq_zero.mp h0)
    have hns : Complex.normSq (z - I) = Complex.normSq (z + I) := by
      rw [← Complex.sq_norm, ← Complex.sq_norm, hn]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im] at hns
    exact hz (by nlinarith)
  let wSym : BoundedBorelFunction (_root_.spectrum ℂ U) :=
    BoundedBorelFunction.ofContinuousMap ⟨fun u ↦ ((z - I) - (z + I) * (u : ℂ))⁻¹,
      (continuous_const.sub (continuous_const.mul continuous_subtypeVal)).inv₀ hden⟩
  let W : H →L[ℂ] H := P.integral wSym
  let Rz : H →L[ℂ] H := (A.spectralPVM hA).integral (BoundedBorelFunction.resolventSymbol z hz)
  have hid : P.integral U.spectrumId = U := by
    rw [ContinuousLinearMap.integral_spectralPVM]; exact U.borelCalculus_spectrumId
  have hRz_eq : Rz = P.integral (BoundedBorelFunction.compStarAlgHom'
      (fun u : _root_.spectrum ℂ U ↦ Complex.inverseCayleyCoord (u : ℂ))
      (Complex.measurable_inverseCayleyCoord.comp measurable_subtypeVal)
      (BoundedBorelFunction.resolventSymbol z hz)) :=
    ProjValMeasure.integral_map P _ _ _
  have hInv (u : _root_.spectrum ℂ U) (hu1 : (u : ℂ) ≠ 1) :
      (z - (Complex.inverseCayleyCoord (u : ℂ) : ℂ))⁻¹ =
        (1 - (u : ℂ)) / ((z - I) - (z + I) * (u : ℂ)) := by
    have h1u : 1 - (u : ℂ) ≠ 0 := sub_ne_zero.mpr hu1.symm
    rw [Complex.ofReal_inverseCayleyCoord (hnorm u),
      show z - I * (1 + (u : ℂ)) / (1 - (u : ℂ)) =
        ((z - I) - (z + I) * (u : ℂ)) / (1 - (u : ℂ)) by field_simp [h1u]; ring, inv_div]
  have h1 : (1 - U) * W = Rz := by
    rw [show (1 - U) * W = P.integral ((1 - U.spectrumId) * wSym) by
        rw [map_mul, pvm_integral_sub, map_one, hid], hRz_eq]
    refine P.integral_congr_ae (by
      filter_upwards [cayley_spectralPVM_ae_ne_one hA] with u hu1
      simp [wSym, hInv u hu1, div_eq_mul_inv])
  have h2 : (I • (1 + U)) * W = z • Rz - 1 := by
    rw [show (I • (1 + U)) * W = P.integral ((I • (1 + U.spectrumId)) * wSym) by
          rw [map_mul, pvm_integral_smul, pvm_integral_add, map_one, hid],
      show z • Rz - 1 = P.integral (z • BoundedBorelFunction.compStarAlgHom'
          (fun u : _root_.spectrum ℂ U ↦ Complex.inverseCayleyCoord (u : ℂ))
          (Complex.measurable_inverseCayleyCoord.comp measurable_subtypeVal)
          (BoundedBorelFunction.resolventSymbol z hz) - 1) by
          rw [pvm_integral_sub, pvm_integral_smul, map_one, ← hRz_eq]]
    refine P.integral_congr_ae (by
      filter_upwards [cayley_spectralPVM_ae_ne_one hA] with u hu1
      refine mul_right_cancel₀ (hden u) ?_
      simp only [_root_.mul_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
        _root_.one_apply, ContinuousLinearMap.spectrumId_apply,
        BoundedBorelFunction.compStarAlgHom'_apply, BoundedBorelFunction.resolventSymbol_apply,
        BoundedBorelFunction.ofContinuousMap_apply, wSym, ContinuousMap.coe_mk, hInv u hu1,
        div_eq_mul_inv, smul_eq_mul]
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (hden u), sub_mul, one_mul, mul_assoc z,
        mul_assoc (1 - (u : ℂ)), inv_mul_cancel₀ (hden u)]
      ring)
  ext x
  have hgraph : (Rz x, z • Rz x - x) ∈ A.graph :=
    (mem_graph_iff_exists_cayley hA.neg_I_mem_continuousResolventSet).mpr ⟨W x, Prod.ext
      (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T x) h1)
      (by simpa using congrArg (fun T : H →L[ℂ] H ↦ T x) h2)⟩
  obtain ⟨y, hy1, hy2⟩ := A.mem_graph_iff.mp hgraph
  have hsol := A.resolvent_smul_sub_apply (hA.mem_continuousResolventSet_of_im_ne_zero hz) y
  rw [hy1, hy2, sub_sub_cancel] at hsol; exact hsol.symm

end SpectralPVM

/-! ### Domain, norm, and quadratic-form characterizations -/

section DomainCharacterization

private lemma neg_I_im_ne_zero : (-I).im ≠ 0 := by simp

private def idCutSymbol (R : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun r : ℝ ↦ if r ∈ Set.Icc (-R) R then (r : ℂ) else 0)
    (Complex.continuous_ofReal.measurable.ite measurableSet_Icc measurable_const)
    ⟨max R 0, le_max_right _ _, fun r ↦ by
      split_ifs with hr
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_le.mpr hr).trans (le_max_left _ _)
      · simp⟩

private lemma idCutSymbol_apply (R r : ℝ) :
    idCutSymbol R r = if r ∈ Set.Icc (-R) R then (r : ℂ) else 0 :=
  BoundedBorelFunction.ofFunction_apply ..

private lemma spectralProj_Icc_mem_domain_aux {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (R : ℝ)
    (x : H) :
    ∃ hdom : (A.spectralPVM hA).proj (Set.Icc (-R) R) measurableSet_Icc x ∈ A.domain,
      A ⟨(A.spectralPVM hA).proj (Set.Icc (-R) R) measurableSet_Icc x, hdom⟩ =
        (A.spectralPVM hA).integral (idCutSymbol R) x := by
  set P := A.spectralPVM hA
  set y : H := -I • P.proj (Set.Icc (-R) R) measurableSet_Icc x - P.integral (idCutSymbol R) x
  have heq : P.proj (Set.Icc (-R) R) measurableSet_Icc =
      P.integral (BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero) *
        ((-I) • P.proj (Set.Icc (-R) R) measurableSet_Icc - P.integral (idCutSymbol R)) := by
    rw [show P.integral (BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero) *
          ((-I) • P.proj (Set.Icc (-R) R) measurableSet_Icc - P.integral (idCutSymbol R)) =
        P.integral (BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero *
          ((-I) • BoundedBorelFunction.indicator (Set.Icc (-R) R) measurableSet_Icc 1 -
            idCutSymbol R)) by
        rw [map_mul, pvm_integral_sub, pvm_integral_smul, P.integral_indicator],
      ← P.integral_indicator measurableSet_Icc]
    congr 1; ext r; by_cases hr : r ∈ Set.Icc (-R) R
    · have hne : -I - (r : ℂ) ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp at this
      simpa [idCutSymbol_apply, hr] using (inv_mul_cancel₀ hne).symm
    · simp [idCutSymbol_apply, hr]
  have hP : P.proj (Set.Icc (-R) R) measurableSet_Icc x = A.resolvent (-I) y := by
    rw [← spectralPVM_resolvent hA neg_I_im_ne_zero]
    simpa [y] using congrArg (fun T : H →L[ℂ] H ↦ T x) heq
  have hdom : P.proj (Set.Icc (-R) R) measurableSet_Icc x ∈ A.domain :=
    hP ▸ resolvent_mem_domain hA.neg_I_mem_continuousResolventSet y
  refine ⟨hdom, ?_⟩
  rw [show (⟨P.proj (Set.Icc (-R) R) measurableSet_Icc x, hdom⟩ : A.domain) =
      ⟨A.resolvent (-I) y, resolvent_mem_domain hA.neg_I_mem_continuousResolventSet y⟩ from
        Subtype.ext hP,
    apply_resolvent hA.neg_I_mem_continuousResolventSet y, ← hP]; simp [y]

/-- Every compact spectral cutoff `P([-R, R]) x` belongs to `A.domain`. -/
theorem spectralProj_Icc_mem_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (R : ℝ) (x : H) :
    (A.spectralPVM hA).proj (Set.Icc (-R) R) measurableSet_Icc x ∈ A.domain :=
  (spectralProj_Icc_mem_domain_aux hA R x).1

private lemma integral_idCutSymbol_eq_proj_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (R : ℝ)
    (x : A.domain) :
    (A.spectralPVM hA).integral (idCutSymbol R) (x : H) =
      (A.spectralPVM hA).proj (Set.Icc (-R) R) measurableSet_Icc (A x) := by
  set P := A.spectralPVM hA; set v : H := -I • (x : H) - A x
  have hx : (x : H) = A.resolvent (-I) v :=
    (resolvent_smul_sub_apply hA.neg_I_mem_continuousResolventSet x).symm
  have hsym : idCutSymbol R * BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero =
      BoundedBorelFunction.indicator (Set.Icc (-R) R) measurableSet_Icc 1 *
        (-1 - I • BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero) := by
    ext r; by_cases hr : r ∈ Set.Icc (-R) R
    · have hne : -I - (r : ℂ) ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp at this
      simp only [_root_.mul_apply, idCutSymbol_apply, hr, ↓reduceIte,
        BoundedBorelFunction.resolventSymbol_apply, BoundedBorelFunction.indicator_apply,
        Set.indicator_of_mem hr, _root_.one_apply, _root_.sub_apply, _root_.neg_apply,
        _root_.smul_apply, smul_eq_mul, one_mul]
      field_simp [hne]; ring
    · simp [idCutSymbol_apply, hr]
  have hop :
      P.integral (idCutSymbol R) *
          P.integral (BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero) =
        P.proj (Set.Icc (-R) R) measurableSet_Icc * (-1 - I • A.resolvent (-I)) := by
    rw [← map_mul, hsym, map_mul, P.integral_indicator,
      show P.integral (-1 - I • BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero) =
        -1 - I • A.resolvent (-I) by rw [← spectralPVM_resolvent hA neg_I_im_ne_zero]; simp [P]]
  have hv : (-1 - I • A.resolvent (-I)) v = A x := by
    rw [_root_.sub_apply, _root_.neg_apply, one_apply_eq_self, _root_.smul_apply, ← hx]
    simp only [v]; module
  calc P.integral (idCutSymbol R) (x : H)
      = (P.proj (Set.Icc (-R) R) measurableSet_Icc * (-1 - I • A.resolvent (-I))) v := by
          rw [← hop, hx, ← spectralPVM_resolvent hA neg_I_im_ne_zero, mul_apply_eq_comp]
    _ = P.proj (Set.Icc (-R) R) measurableSet_Icc (A x) := by rw [mul_apply_eq_comp, hv]

/-- Spectral cutoffs `P([-n, n]) x` converge strongly to `x` as `n → ∞`. -/
theorem tendsto_spectralProj_Icc {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (x : H) :
    Tendsto (fun n : ℕ ↦ (A.spectralPVM hA).proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc x)
      atTop (𝓝 x) :=
  tendsto_pvm_proj_iUnion_univ (A.spectralPVM hA) (fun _ ↦ measurableSet_Icc)
    (fun r ↦ let ⟨N, hN⟩ := exists_nat_ge |r|
      ⟨N, fun n hn ↦ show r ∈ Set.Icc (-(n : ℝ)) n from abs_le.mp (hN.trans (Nat.cast_le.mpr hn))⟩)
    x

/-- **Domain characterization via the spectral PVM.** A vector `x` lies in `A.domain` if and only
if `λ ↦ λ ^ 2` is integrable with respect to the diagonal measure `(A.spectralPVM hA).diag x`. -/
theorem mem_domain_iff_integrable_sq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (x : H) :
    x ∈ A.domain ↔ Integrable (fun r : ℝ ↦ r ^ 2) ((A.spectralPVM hA).diag x) := by
  set P := A.spectralPVM hA
  constructor
  · intro hx
    refine integrable_sq_of_lintegral_indicator_le (P.diag x) measurable_id
      (S := fun n : ℕ ↦ Set.Icc (-(n : ℝ)) n) (fun _ ↦ measurableSet_Icc)
      (fun m n hmn r hr ↦ by
        have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (fun r ↦ let ⟨N, hN⟩ := exists_nat_ge |r|; ⟨N, abs_le.mp hN⟩)
      (ENNReal.pow_ne_top (a := ‖A ⟨x, hx⟩‖ₑ) eNorm_ne_top (n := 2)) fun n ↦ ?_
    have hsq : ∫ r, (Set.Icc (-(n : ℝ)) n).indicator (fun r : ℝ ↦ r ^ 2) r ∂(P.diag x) =
        ‖P.proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc (A ⟨x, hx⟩)‖ ^ 2 := by
      rw [← integral_idCutSymbol_eq_proj_apply hA n ⟨x, hx⟩, P.norm_sq_integral_apply]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ Set.Icc (-(n : ℝ)) n <;> simp [idCutSymbol_apply, hr])
    rw [← ofReal_integral_eq_lintegral_ofReal
        (((continuous_pow 2).integrableOn_Icc (μ := P.diag x)).integrable_indicator
          measurableSet_Icc)
        (Eventually.of_forall fun r ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) r),
      hsq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact pow_le_pow_left (by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (P.norm_proj_apply_le ..)) 2
  · intro hint
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_integral_cutoff P x measurable_id
      hint (fun n ↦ idCutSymbol n) fun n r ↦ by simp [idCutSymbol_apply, abs_le]
    exact mem_domain_of_mem_graph (hA.isClosed.mem_of_tendsto
      ((tendsto_spectralProj_Icc hA x).prodMk_nhds hy)
      (Eventually.of_forall fun n ↦ by
        obtain ⟨hdom, happ⟩ := spectralProj_Icc_mem_domain_aux hA n x
        exact A.mem_graph_iff.mpr ⟨⟨_, hdom⟩, rfl, happ⟩))

/-- **Vector norm identity for an unbounded self-adjoint operator:**
`‖A x‖ ^ 2 = ∫ λ, λ ^ 2 ∂((A.spectralPVM hA).diag x)` for every `x ∈ A.domain`. -/
theorem norm_sq_apply_eq_integral {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (x : A.domain) :
    ‖A x‖ ^ 2 = ∫ r : ℝ, r ^ 2 ∂((A.spectralPVM hA).diag (x : H)) := by
  set P := A.spectralPVM hA
  refine tendsto_nhds_unique (((tendsto_spectralProj_Icc hA (A x)).norm).pow 2) <|
    (tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ ↦ (Set.Icc (-(n : ℝ)) n).indicator (fun r : ℝ ↦ r ^ 2))
      (f := fun r : ℝ ↦ r ^ 2) (bound := fun r : ℝ ↦ r ^ 2) (μ := P.diag (x : H))
      (fun n ↦ ((measurable_id.pow_const 2).indicator measurableSet_Icc).aestronglyMeasurable)
      ((mem_domain_iff_integrable_sq hA (x : H)).mp x.property)
      (fun n ↦ Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) r)]
        by_cases hr : r ∈ Set.Icc (-(n : ℝ)) n <;> simp [hr, sq_nonneg])
      (Eventually.of_forall fun r ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |r|
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          simp [abs_le.mp (hN.trans (Nat.cast_le.mpr hn))])).congr fun n ↦ by
      rw [← integral_idCutSymbol_eq_proj_apply hA n x, P.norm_sq_integral_apply]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ Set.Icc (-(n : ℝ)) n <;> simp [idCutSymbol_apply, hr])

/-- **Quadratic-form identity for an unbounded self-adjoint operator:**
`⟪x, A x⟫_ℂ = ∫ λ, (λ : ℂ) ∂((A.spectralPVM hA).diag x)` for every `x ∈ A.domain`. -/
theorem inner_self_apply_eq_integral {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (x : A.domain) :
    ⟪(x : H), A x⟫_ℂ = ∫ r : ℝ, (r : ℂ) ∂((A.spectralPVM hA).diag (x : H)) := by
  set P := A.spectralPVM hA
  refine tendsto_nhds_unique
    (Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds (tendsto_spectralProj_Icc hA (A x))) <|
    (tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ ↦ fun r : ℝ ↦ idCutSymbol n r)
      (f := fun r : ℝ ↦ (r : ℂ)) (bound := fun r : ℝ ↦ 1 + r ^ 2) (μ := P.diag (x : H))
      (fun n ↦ (idCutSymbol n).measurable.aestronglyMeasurable)
      ((integrable_const 1).add ((mem_domain_iff_integrable_sq hA (x : H)).mp x.property))
      (fun n ↦ Eventually.of_forall fun r ↦ by
        rw [idCutSymbol_apply]; split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [sq_nonneg (|r| - 1), sq_abs r]
        · rw [norm_zero]; positivity)
      (Eventually.of_forall fun r ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |r|
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          simp [idCutSymbol_apply, abs_le.mp (hN.trans (Nat.cast_le.mpr hn))])).congr fun n ↦ by
      rw [← integral_idCutSymbol_eq_proj_apply hA n x, P.integral_diag_eq_inner_integral]

end DomainCharacterization

/-! ### Nonnegative self-adjoint operators -/

section Nonnegative

omit [CompleteSpace H] in
private lemma IsNonnegative.mul_norm_le_neg_smul_sub {A : H →ₗ.[ℂ] H} (hA_nn : A.IsNonnegative)
    {t : ℝ} (x : A.domain) : t * ‖(x : H)‖ ≤ ‖-(t : ℂ) • (x : H) - A x‖ := by
  have h := hA_nn.mul_norm_le_norm_sub_smul (-t) x
  rw [show (0 : ℝ) - (-t) = t by ring,
    show A x - (RCLike.ofReal (-t) : ℂ) • (x : H) = -(-(t : ℂ) • (x : H) - A x) by
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_neg]; module, norm_neg] at h
  exact h

/-- Every strictly negative real number lies in the continuous resolvent set of a nonnegative
self-adjoint operator. -/
theorem IsNonnegative.neg_ofReal_mem_continuousResolventSet {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) {t : ℝ} (ht : 0 < t) :
    -(t : ℂ) ∈ A.continuousResolventSet :=
  hA.mem_continuousResolventSet_of_norm_le ht fun x ↦ hA_nn.mul_norm_le_neg_smul_sub x

/-- For a nonnegative self-adjoint operator `A` and `t > 0`, `‖A.resolvent (-t)‖ ≤ t⁻¹`. -/
theorem IsNonnegative.norm_resolvent_neg_ofReal_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {t : ℝ} (ht : 0 < t) : ‖A.resolvent (-(t : ℂ))‖ ≤ t⁻¹ :=
  hA.norm_resolvent_le_of_norm_le ht fun x ↦ hA_nn.mul_norm_le_neg_smul_sub x

/-- For a nonnegative self-adjoint operator `A` and `t > 0`, `-A.resolvent (-t) = (A + t I)⁻¹`
is a bounded positive self-adjoint operator. -/
theorem IsNonnegative.neg_resolvent_neg_ofReal_nonneg {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {t : ℝ} (ht : 0 < t) : 0 ≤ -A.resolvent (-(t : ℂ)) := by
  have hz := hA_nn.neg_ofReal_mem_continuousResolventSet hA ht
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨((hA.isSelfAdjoint_resolvent hz (by simp)).neg).isSymmetric, fun y ↦ ?_⟩
  set x : A.domain := ⟨A.resolvent (-(t : ℂ)) y, resolvent_mem_domain hz y⟩
  have hinner : ⟪(-A.resolvent (-(t : ℂ))) y, y⟫_ℂ =
      (t : ℂ) * ⟪(x : H), (x : H)⟫_ℂ + ⟪(x : H), A x⟫_ℂ := by
    rw [_root_.neg_apply, show A.resolvent (-(t : ℂ)) y = (x : H) from rfl,
      ← smul_sub_apply_resolvent hz y, inner_neg_left, inner_sub_right, inner_smul_right]; ring
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hinner, RCLike.re_to_complex, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← RCLike.re_to_complex]
  exact add_nonneg (mul_nonneg ht.le inner_self_nonneg) (hA_nn.re_inner_nonneg x)

/-- The spectral projection-valued measure of a nonnegative self-adjoint operator vanishes on
`(-∞, 0)`. -/
theorem IsNonnegative.spectralPVM_proj_Iio_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) : (A.spectralPVM hA).proj (Set.Iio 0) measurableSet_Iio = 0 := by
  set P := A.spectralPVM hA
  let s : ℕ → Set ℝ := fun n ↦ Set.Icc (-(n + 1 : ℝ)) (-(1 / (n + 1 : ℝ)))
  have hs : ∀ n, MeasurableSet (s n) := fun _ ↦ measurableSet_Icc
  have hunion : (⋃ n : ℕ, s n) = Set.Iio 0 := by
    ext r; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Iio, s]; constructor
    · rintro ⟨n, -, hr⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · intro hr; obtain ⟨n₁, hn₁⟩ := exists_nat_ge (-r); obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((-r)⁻¹)
      set m : ℕ := max n₁ n₂
      refine ⟨m, by have : (n₁ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_left _ _); linarith, ?_⟩
      have h2 : (n₂ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_right _ _)
      have hinv : 1 / ((m : ℝ) + 1) < -r := by
        rw [one_div]; exact (inv_lt_comm₀ (neg_pos.mpr hr) (by positivity)).mp (by linarith)
      linarith
  rw [P.proj_congr hunion.symm measurableSet_Iio (MeasurableSet.iUnion hs)]
  refine P.proj_iUnion_eq_zero s hs fun n ↦ ?_; ext x
  have hsub : s n ⊆ Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) := fun r hr ↦
    ⟨hr.1, by linarith [hr.2, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
  have hdom : P.proj (s n) (hs n) x ∈ A.domain := by
    rw [show P.proj (s n) (hs n) x =
      P.proj (Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) measurableSet_Icc (P.proj (s n) (hs n) x) by
      rw [← mul_apply_eq_comp, P.proj_mul_eq_right_of_subset hsub (hs n) measurableSet_Icc]]
    exact spectralProj_Icc_mem_domain hA (n + 1 : ℝ) (P.proj (s n) (hs n) x)
  have hre_nn : 0 ≤ ∫ r : ℝ, r ∂((P.diag x).restrict (s n)) := by
    have h := hA_nn.re_inner_nonneg ⟨P.proj (s n) (hs n) x, hdom⟩
    rw [inner_self_apply_eq_integral hA, RCLike.re_to_complex, integral_complex_ofReal,
      Complex.ofReal_re, pvm_diag_proj (A.spectralPVM hA) (hs n) x] at h
    exact h
  have hle : ∫ r : ℝ, r ∂((P.diag x).restrict (s n)) ≤
      ∫ _ : ℝ, (-(1 / (n + 1 : ℝ))) ∂((P.diag x).restrict (s n)) :=
    integral_mono_ae (continuous_id.integrableOn_Icc (μ := P.diag x)) (integrable_const _)
      ((ae_restrict_mem (hs n)).mono fun _ hr ↦ hr.2)
  rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
    ← P.norm_sq_proj_apply (s n) (hs n) x] at hle
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖P.proj (s n) (hs n) x‖]))

/-- For a nonnegative self-adjoint operator `A`, `λ ≥ 0` holds `A.spectralPVM`-almost everywhere. -/
theorem IsNonnegative.spectralPVM_ae_nonneg {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) : ∀ᶠ r in (A.spectralPVM hA).ae, 0 ≤ r := by
  have hmem := ((A.spectralPVM hA).proj_eq_zero_iff_compl_mem_ae (Set.Iio 0) measurableSet_Iio).mp
    (hA_nn.spectralPVM_proj_Iio_zero hA)
  rwa [Set.compl_Iio] at hmem

/-- **Negative-real resolvent representation.** For a nonnegative self-adjoint operator `A` and
`t > 0`, integrating `nonnegResolventSymbol t ht` against `A.spectralPVM hA` recovers
`A.resolvent (-t)`. -/
theorem IsNonnegative.spectralPVM_resolvent_neg_ofReal {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) {t : ℝ} (ht : 0 < t) :
    (A.spectralPVM hA).integral (nonnegResolventSymbol t ht) = A.resolvent (-(t : ℂ)) := by
  set P := A.spectralPVM hA; set R : H →L[ℂ] H := P.integral (nonnegResolventSymbol t ht)
  have hfactor : R = A.resolvent (-I) * (1 + ((t : ℂ) - I) • R) := by
    rw [← spectralPVM_resolvent hA neg_I_im_ne_zero]
    change P.integral (nonnegResolventSymbol t ht) = _
    rw [show P.integral (BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero) *
          (1 + ((t : ℂ) - I) • P.integral (nonnegResolventSymbol t ht)) =
        P.integral (BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero *
          (1 + ((t : ℂ) - I) • nonnegResolventSymbol t ht)) by
        rw [map_mul, pvm_integral_add, map_one, pvm_integral_smul]]
    refine P.integral_congr_ae (by
      filter_upwards [hA_nn.spectralPVM_ae_nonneg hA] with r hr
      have h1 : -I - (r : ℂ) ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp at this
      have h2 : -(t : ℂ) - (r : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      simp only [_root_.mul_apply, _root_.add_apply, _root_.one_apply, _root_.smul_apply,
        BoundedBorelFunction.resolventSymbol_apply, nonnegResolventSymbol_apply, max_eq_left hr,
        smul_eq_mul]
      field_simp [h1, h2]; ring)
  ext x; set w : H := x + ((t : ℂ) - I) • R x
  have hRx : R x = A.resolvent (-I) w := by
    simpa [w] using congrArg (fun T : H →L[ℂ] H ↦ T x) hfactor
  have hdom : R x ∈ A.domain := hRx ▸ resolvent_mem_domain hA.neg_I_mem_continuousResolventSet w
  have hAx : A ⟨R x, hdom⟩ = -(t : ℂ) • R x - x := by
    rw [show (⟨R x, hdom⟩ : A.domain) =
        ⟨A.resolvent (-I) w, resolvent_mem_domain hA.neg_I_mem_continuousResolventSet w⟩ from
          Subtype.ext hRx,
      apply_resolvent hA.neg_I_mem_continuousResolventSet w, ← hRx]
    simp only [w, sub_smul]; module
  have hsol :=
    A.resolvent_smul_sub_apply (hA_nn.neg_ofReal_mem_continuousResolventSet hA ht) ⟨R x, hdom⟩
  rw [hAx, sub_sub_cancel] at hsol; exact hsol.symm

end Nonnegative

/-! ### Unbounded Borel functional calculus -/

section BorelFunc

private lemma truncate_ofReal_apply {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) (r : ℝ) :
    BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ) r =
      if |f r| ≤ (n : ℝ) then (f r : ℂ) else 0 := by
  simp [BoundedBorelFunction.truncate_apply, Set.indicator_apply]

/-- Domain submodule `{x | Integrable (fun λ ↦ (f λ)^2) (diag x)}` of `borelFunc A hA f hf`. -/
def borelFuncDomain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) : Submodule ℂ H where
  carrier := {x : H | Integrable (fun r : ℝ ↦ (f r) ^ 2) ((A.spectralPVM hA).diag x)}
  zero_mem' := by change Integrable _ _; rw [pvm_diag_zero]; exact integrable_zero_measure
  add_mem' {x y} hx hy := ((hx.smul_measure (ENNReal.ofNat_ne_top (n := 2))).add_measure
    (hy.smul_measure (ENNReal.ofNat_ne_top (n := 2)))).mono_measure (pvm_diag_add_le _ x y)
  smul_mem' c {x} hx := by
    change Integrable _ _
    rw [pvm_diag_smul]; exact hx.smul_measure (ENNReal.pow_ne_top eNorm_ne_top)

@[simp]
theorem mem_borelFuncDomain_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (x : H) :
    x ∈ borelFuncDomain A hA f ↔
      Integrable (fun r : ℝ ↦ (f r) ^ 2) ((A.spectralPVM hA).diag x) := (Iff.rfl)

private lemma cauchySeq_truncate_ofReal_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) {x : H} (hx : x ∈ borelFuncDomain A hA f) :
    CauchySeq fun n : ℕ ↦ (A.spectralPVM hA).integral
      (BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)) x :=
  cauchySeq_integral_cutoff (A.spectralPVM hA) x hf hx
    (fun n ↦ BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ))
    (truncate_ofReal_apply hf)

/-- The **unbounded Borel functional calculus** `f(A)` of a self-adjoint operator `A` for a real
Borel measurable function `f : ℝ → ℝ`, with domain `{x | Integrable (fun λ ↦ (f λ)^2) (diag x)}`
and action defined as the strong limit of the truncated spectral integrals `∫_{|f| ≤ n} f dP_A`. -/
def borelFunc (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (hf : Measurable f) :
    H →ₗ.[ℂ] H where
  domain := borelFuncDomain A hA f
  toFun :=
    { toFun := fun x ↦
        limUnder atTop fun n : ℕ ↦ (A.spectralPVM hA).integral
          (BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
            (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)) x
      map_add' := fun x y ↦ by
        obtain ⟨lx, hlx⟩ :=
            cauchySeq_tendsto_of_complete (cauchySeq_truncate_ofReal_apply hA hf x.property)
        obtain ⟨ly, hly⟩ :=
            cauchySeq_tendsto_of_complete (cauchySeq_truncate_ofReal_apply hA hf y.property)
        rw [Submodule.coe_add, hlx.limUnder_eq, hly.limUnder_eq,
          ((hlx.add hly).congr fun n ↦
            (ContinuousLinearMap.map_add _ (x : H) (y : H)).symm).limUnder_eq]
      map_smul' := fun c x ↦ by
        obtain ⟨lx, hlx⟩ :=
            cauchySeq_tendsto_of_complete (cauchySeq_truncate_ofReal_apply hA hf x.property)
        rw [Submodule.coe_smul, hlx.limUnder_eq, RingHom.id_apply,
          ((hlx.const_smul c).congr fun n ↦
            (ContinuousLinearMap.map_smul _ c (x : H)).symm).limUnder_eq] }

/-- Explicit domain submodule of `borelFunc A hA f hf`. -/
theorem borelFunc_domain (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (hf : Measurable f) :
    (borelFunc A hA f hf).domain = borelFuncDomain A hA f := (rfl)

@[simp]
theorem mem_borelFunc_domain_iff {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (x : H) :
    x ∈ (borelFunc A hA f hf).domain ↔
      Integrable (fun r : ℝ ↦ (f r) ^ 2) ((A.spectralPVM hA).diag x) := (Iff.rfl)

/-- Explicit strong-limit formula for `borelFunc A hA f hf x`. -/
theorem borelFunc_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (x : (borelFunc A hA f hf).domain) :
    borelFunc A hA f hf x =
      limUnder atTop fun n : ℕ ↦ (A.spectralPVM hA).integral
        (BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
          (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)) (x : H) :=
  (rfl)

/-- On `dom(f(A))`, the truncated spectral integrals converge strongly to `f(A) x`. -/
theorem tendsto_borelFunc_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (x : (borelFunc A hA f hf).domain) :
    Tendsto (fun n : ℕ ↦ (A.spectralPVM hA).integral
      (BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)) (x : H))
      atTop (𝓝 (borelFunc A hA f hf x)) := by
  obtain ⟨l, hl⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_truncate_ofReal_apply hA hf x.property)
  rw [borelFunc_apply, hl.limUnder_eq]; exact hl

/-- Vector norm identity for the unbounded Borel functional calculus:
`‖f(A) x‖ ^ 2 = ∫ λ, (f λ) ^ 2 ∂((A.spectralPVM hA).diag x)`. -/
theorem norm_sq_borelFunc_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (x : (borelFunc A hA f hf).domain) :
    ‖borelFunc A hA f hf x‖ ^ 2 =
      ∫ r : ℝ, (f r) ^ 2 ∂((A.spectralPVM hA).diag (x : H)) := by
  set P := A.spectralPVM hA
  let cut : ℕ → BoundedBorelFunction ℝ := fun n ↦
    BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)
  refine tendsto_nhds_unique (((tendsto_borelFunc_apply hA hf x).norm).pow 2) <|
    (tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ ↦ fun r : ℝ ↦ ‖cut n r‖ ^ 2)
      (f := fun r : ℝ ↦ (f r) ^ 2) (bound := fun r : ℝ ↦ (f r) ^ 2) (μ := P.diag (x : H))
      (fun n ↦ ((cut n).measurable.norm.pow_const 2).aestronglyMeasurable)
          x.property
      (fun n ↦ Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), truncate_ofReal_apply hf]
        split_ifs <;> simp [sq_nonneg])
      (Eventually.of_forall fun r ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |f r|
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          simp [cut, truncate_ofReal_apply hf, hN.trans (Nat.cast_le.mpr hn)])).congr fun n ↦
      (P.norm_sq_integral_apply _ _).symm

/-- Quadratic-form identity for the unbounded Borel functional calculus:
`⟪x, f(A) x⟫_ℂ = ∫ λ, (f λ : ℂ) ∂((A.spectralPVM hA).diag x)`. -/
theorem inner_borelFunc_self {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (x : (borelFunc A hA f hf).domain) :
    ⟪(x : H), borelFunc A hA f hf x⟫_ℂ =
      ∫ r : ℝ, (f r : ℂ) ∂((A.spectralPVM hA).diag (x : H)) := by
  set P := A.spectralPVM hA
  let cut : ℕ → BoundedBorelFunction ℝ := fun n ↦
    BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)
  refine tendsto_nhds_unique
    (Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds (tendsto_borelFunc_apply hA hf x)) <|
    (tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ ↦ fun r : ℝ ↦ cut n r)
      (f := fun r : ℝ ↦ (f r : ℂ)) (bound := fun r : ℝ ↦ 1 + (f r) ^ 2) (μ := P.diag (x : H))
      (fun n ↦ (cut n).measurable.aestronglyMeasurable)
      ((integrable_const 1).add x.property)
      (fun n ↦ Eventually.of_forall fun r ↦ by
        rw [truncate_ofReal_apply hf]; split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [sq_nonneg (|f r| - 1), sq_abs (f r)]
        · rw [norm_zero]; positivity)
      (Eventually.of_forall fun r ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |f r|
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
          simp [cut, truncate_ofReal_apply hf, hN.trans (Nat.cast_le.mpr hn)])).congr fun n ↦
      P.integral_diag_eq_inner_integral _ _

private lemma proj_abs_le_mem_borelFunc_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ)
    (hS : MeasurableSet {r : ℝ | |f r| ≤ (n : ℝ)}) (x : H) :
    ∃ hmem : (A.spectralPVM hA).proj {r : ℝ | |f r| ≤ (n : ℝ)} hS x ∈
        (borelFunc A hA f hf).domain,
      borelFunc A hA f hf ⟨(A.spectralPVM hA).proj {r : ℝ | |f r| ≤ (n : ℝ)} hS x, hmem⟩ =
        (A.spectralPVM hA).integral
          (BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
            (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)) x := by
  set S : Set ℝ := {r : ℝ | |f r| ≤ (n : ℝ)}
  set P := A.spectralPVM hA
  have hmem : P.proj S hS x ∈ (borelFunc A hA f hf).domain := by
    rw [mem_borelFunc_domain_iff, pvm_diag_proj _ hS]
    refine Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2)
      ((ae_restrict_mem hS).mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hr 2)
  refine ⟨hmem, tendsto_nhds_unique (tendsto_borelFunc_apply hA hf ⟨_, hmem⟩)
    (tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ ?_)⟩
  rw [← mul_apply_eq_comp, ← P.integral_indicator hS, ← map_mul]
  congr 2; ext r; by_cases hr : r ∈ S
  · have hrm : |f r| ≤ (m : ℝ) := hr.trans (Nat.cast_le.mpr hm)
    have hrn : |f r| ≤ (n : ℝ) := hr
    simp [truncate_ofReal_apply hf, hr, hrm, hrn]
  · have hrn : ¬ |f r| ≤ (n : ℝ) := hr
    simp [truncate_ofReal_apply hf, hr, hrn]

/-- If `f` is bounded on `[-R, R]`, then the spectral cutoff `P([-R, R]) x` belongs to
`dom(f(A))`. -/
theorem spectralProj_Icc_mem_borelFunc_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) {R : ℝ} (hbd : ∃ M : ℝ, ∀ r ∈ Set.Icc (-R) R, |f r| ≤ M)
    (x : H) :
    (A.spectralPVM hA).proj (Set.Icc (-R) R) measurableSet_Icc x ∈
      (borelFunc A hA f hf).domain := by
  obtain ⟨M, hM⟩ := hbd
  rw [mem_borelFunc_domain_iff, pvm_diag_proj _ measurableSet_Icc]
  exact Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (max M 0 ^ 2)
    ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hM r hr).trans (le_max_left _ _)) 2)

/-- The domain of `borelFunc A hA f hf` is dense in `H`. -/
theorem dense_borelFunc_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) : Dense ((borelFunc A hA f hf).domain : Set H) := by
  let S : ℕ → Set ℝ := fun n ↦ {r : ℝ | |f r| ≤ (n : ℝ)}
  have hS : ∀ n, MeasurableSet (S n) := fun _ ↦
    measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  exact fun x ↦ mem_closure_of_tendsto
    (tendsto_pvm_proj_iUnion_univ (A.spectralPVM hA) hS
      (fun r ↦ let ⟨N, hN⟩ := exists_nat_ge |f r|
        ⟨N, fun n hn ↦ show r ∈ S n from hN.trans (Nat.cast_le.mpr hn)⟩) x)
    (Eventually.of_forall fun n ↦ (proj_abs_le_mem_borelFunc_domain hA hf n (hS n) x).1)

/-- **Self-adjointness of the unbounded Borel functional calculus.** For every real measurable
function `f : ℝ → ℝ`, `f(A)` is self-adjoint. -/
theorem isSelfAdjoint_borelFunc {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) : IsSelfAdjoint (borelFunc A hA f hf) := by
  set P := A.spectralPVM hA; set B := borelFunc A hA f hf
  let cut : ℕ → BoundedBorelFunction ℝ := fun n ↦
    BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)
  have hsaCut (n : ℕ) : IsSelfAdjoint (P.integral (cut n)) :=
    isSelfAdjoint_pvm_integral P _ fun r ↦ by rw [truncate_ofReal_apply hf]; split_ifs <;> simp
  have hsym : B.IsFormalAdjoint B := fun x y ↦ by
    have h1 := Tendsto.inner (𝕜 := ℂ) (tendsto_borelFunc_apply hA hf x)
      (tendsto_const_nhds (x := (y : H)))
    have h2 := Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (x : H)))
      (tendsto_borelFunc_apply hA hf y)
    have heq : (fun n : ℕ ↦ ⟪P.integral (cut n) (x : H), (y : H)⟫_ℂ) =
        fun n : ℕ ↦ ⟪(x : H), P.integral (cut n) (y : H)⟫_ℂ :=
      funext fun n ↦ (hsaCut n).isSymmetric (x : H) (y : H)
    exact tendsto_nhds_unique (heq ▸ h1) h2
  let S : ℕ → Set ℝ := fun n ↦ {r : ℝ | |f r| ≤ (n : ℝ)}
  have hS : ∀ n, MeasurableSet (S n) := fun _ ↦
    measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
  have hdense : Dense (B.domain : Set H) := dense_borelFunc_domain hA hf
  have hle : B ≤ B† := hsym.le_adjoint hdense
  have hdom : B.domain = B†.domain := by
    refine le_antisymm hle.1 fun y hy ↦ ?_
    set z : H := B† ⟨y, hy⟩
    have hcut_eq (n : ℕ) : P.integral (cut n) y = P.proj (S n) (hS n) z := by
      refine ext_inner_right ℂ fun v ↦ ?_
      obtain ⟨hv, hBv⟩ := proj_abs_le_mem_borelFunc_domain hA hf n (hS n) v
      calc ⟪P.integral (cut n) y, v⟫_ℂ
          = ⟪y, B ⟨P.proj (S n) (hS n) v, hv⟩⟫_ℂ := by rw [hBv]; exact (hsaCut n).isSymmetric y v
        _ = ⟪P.proj (S n) (hS n) z, v⟫_ℂ := by
            rw [← adjoint_isFormalAdjoint hdense ⟨y, hy⟩ ⟨_, hv⟩]
            exact ((P.isSelfAdjoint_proj (S n) (hS n)).isSymmetric z v).symm
    rw [mem_borelFunc_domain_iff]
    refine integrable_sq_of_lintegral_indicator_le (P.diag y) hf hS
      (fun m n hmn r (hr : |f r| ≤ (m : ℝ)) ↦ hr.trans (Nat.cast_le.mpr hmn))
      (fun r ↦ exists_nat_ge |f r|)
      (ENNReal.pow_ne_top (a := ‖z‖ₑ) eNorm_ne_top (n := 2)) fun n ↦ ?_
    have hsq : ∫ r, (S n).indicator (fun r : ℝ ↦ (f r) ^ 2) r ∂(P.diag y) =
        ‖P.proj (S n) (hS n) z‖ ^ 2 := by
      rw [← hcut_eq n, P.norm_sq_integral_apply]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by
        by_cases hr : r ∈ S n
        · have hr' : |f r| ≤ (n : ℝ) := hr; simp [cut, truncate_ofReal_apply hf, hr, hr']
        · have hr' : ¬ |f r| ≤ (n : ℝ) := hr; simp [cut, truncate_ofReal_apply hf, hr, hr'])
    have hint : Integrable ((S n).indicator (fun r : ℝ ↦ (f r) ^ 2)) (P.diag y) :=
      Integrable.of_bound ((hf.pow_const 2).indicator (hS n)).aestronglyMeasurable ((n : ℝ) ^ 2)
        (Eventually.of_forall fun r ↦ by
          by_cases hr : r ∈ S n
          · rw [Set.indicator_of_mem hr, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hr 2
          · simp [hr])
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun r ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) r),
      hsq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact pow_le_pow_left (by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (P.norm_proj_apply_le ..)) 2
  rw [LinearPMap.isSelfAdjoint_def]; exact (eq_of_le_of_domain_eq hle hdom).symm

/-- If `f ≥ 0` almost everywhere for `A.spectralPVM hA`, then `borelFunc A hA f hf` is
nonnegative. -/
theorem isNonnegative_borelFunc {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ᶠ r in (A.spectralPVM hA).ae, 0 ≤ f r) :
    (borelFunc A hA f hf).IsNonnegative := by
  rw [isNonnegative_iff]; intro x
  rw [inner_borelFunc_self hA hf x, RCLike.re_to_complex, integral_complex_ofReal,
    Complex.ofReal_re]
  exact integral_nonneg_of_ae ((A.spectralPVM hA).ae_diag_of_ae (x : H) hf_nn)

/-- Two real measurable symbols agreeing `A.spectralPVM`-almost everywhere define the same
unbounded Borel functional calculus operator. -/
theorem borelFunc_congr_ae {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfg : f =ᶠ[(A.spectralPVM hA).ae] g) :
    borelFunc A hA f hf = borelFunc A hA g hg := by
  set P := A.spectralPVM hA
  have hdom : (borelFunc A hA f hf).domain = (borelFunc A hA g hg).domain := by
    ext x; simp only [mem_borelFunc_domain_iff]
    exact integrable_congr ((P.ae_diag_of_ae x hfg).mono fun r hr ↦ by dsimp only; rw [hr])
  refine LinearPMap.ext hdom fun x hx1 hx2 ↦ ?_
  have heq :
      (fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)) x) =
      fun n : ℕ ↦ P.integral (BoundedBorelFunction.truncate (fun r : ℝ ↦ (g r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hg) (n : ℝ)) x := funext fun n ↦
    congrArg (fun T : H →L[ℂ] H ↦ T x) (P.integral_congr_ae <| by
      filter_upwards [hfg] with r hr
      simp only [truncate_ofReal_apply hf, truncate_ofReal_apply hg, hr])
  have h1 := tendsto_borelFunc_apply hA hf ⟨x, hx1⟩
  rw [heq] at h1; exact tendsto_nhds_unique h1 (tendsto_borelFunc_apply hA hg ⟨x, hx2⟩)

/-- The unbounded Borel functional calculus of the identity function recovers `A`. -/
theorem borelFunc_id {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    borelFunc A hA id measurable_id = A := by
  have hdom : (borelFunc A hA id measurable_id).domain = A.domain := by
    ext x; rw [mem_borelFunc_domain_iff]; exact (mem_domain_iff_integrable_sq hA x).symm
  refine LinearPMap.ext hdom fun x hx1 hx2 ↦ ?_
  exact tendsto_nhds_unique
    ((tendsto_borelFunc_apply hA measurable_id ⟨x, hx1⟩).congr fun n ↦ by
      rw [← integral_idCutSymbol_eq_proj_apply hA n ⟨x, hx2⟩]
      congr 2; ext r
      rw [truncate_ofReal_apply measurable_id, idCutSymbol_apply]
      simp only [id_eq, Set.mem_Icc, abs_le])
    (tendsto_spectralProj_Icc hA (A ⟨x, hx2⟩))

/-- For a bounded real measurable function `f`, `borelFunc A hA f hf` agrees with the everywhere
defined bounded spectral integral `∫ f dP_A`. -/
theorem borelFunc_eq_integral_of_bdd {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ r : ℝ, |f r| ≤ M) :
    borelFunc A hA f hf =
      ((A.spectralPVM hA).integral (BoundedBorelFunction.ofFunction (fun r ↦ (f r : ℂ))
        (Complex.continuous_ofReal.measurable.comp hf)
        ⟨M, hM, fun r ↦ by simpa [Complex.norm_real] using hfM r⟩)).toLinearMap.toPMap ⊤ := by
  have hdom : (borelFunc A hA f hf).domain = ⊤ := by
    ext x; simp only [mem_borelFunc_domain_iff, Submodule.mem_top, iff_true]
    exact Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfM r) 2)
  refine LinearPMap.ext hdom fun x hx _ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_ge M
  exact tendsto_nhds_unique (tendsto_borelFunc_apply hA hf ⟨x, hx⟩)
    (tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
      congr 2; ext r
      simp [truncate_ofReal_apply hf, (hfM r).trans (hN.trans (Nat.cast_le.mpr hn))])

/-- Resolvent of `borelFunc A hA f hf` at any nonreal scalar `z`. -/
theorem borelFunc_resolvent {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) {z : ℂ} (hz : z.im ≠ 0) :
    (borelFunc A hA f hf).resolvent z =
      (A.spectralPVM hA).integral
        (BoundedBorelFunction.compStarAlgHom' f hf
          (BoundedBorelFunction.resolventSymbol z hz)) := by
  set P := A.spectralPVM hA; set B := borelFunc A hA f hf
  have hB : IsSelfAdjoint B := isSelfAdjoint_borelFunc hA hf
  set g : BoundedBorelFunction ℝ :=
    BoundedBorelFunction.compStarAlgHom' f hf (BoundedBorelFunction.resolventSymbol z hz)
  set R : H →L[ℂ] H := P.integral g
  have hM (r : ℝ) : ‖(f r : ℂ) * (z - (f r : ℂ))⁻¹‖ ≤ 1 + ‖z‖ * |z.im|⁻¹ := by
    have hne : z - (f r : ℂ) ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp [hz] at this
    rw [show (f r : ℂ) * (z - (f r : ℂ))⁻¹ = z * (z - (f r : ℂ))⁻¹ - 1 by field_simp [hne]; ring]
    have hinv : ‖(z - (f r : ℂ))⁻¹‖ ≤ |z.im|⁻¹ := by
      rw [norm_inv]; refine inv_anti₀ (abs_pos.mpr hz) ?_
      simpa using Complex.abs_im_le_norm (z - (f r : ℂ))
    calc ‖z * (z - (f r : ℂ))⁻¹ - 1‖
        ≤ ‖z‖ * ‖(z - (f r : ℂ))⁻¹‖ + 1 := by
            simpa [norm_mul] using norm_sub_le (z * (z - (f r : ℂ))⁻¹) (1 : ℂ)
      _ ≤ 1 + ‖z‖ * |z.im|⁻¹ := by linarith [mul_le_mul_of_nonneg_left hinv (norm_nonneg z)]
  ext x
  have hdom : R x ∈ B.domain := by
    rw [mem_borelFunc_domain_iff, pvm_diag_integral P g x]
    have hint_bdd : Integrable (fun r : ℝ ↦ (f r) ^ 2 * ‖g r‖ ^ 2) (P.diag x) :=
      Integrable.of_bound
        ((hf.pow_const 2).mul (g.measurable.norm.pow_const 2)).aestronglyMeasurable
        ((1 + ‖z‖ * |z.im|⁻¹) ^ 2) (Eventually.of_forall fun r ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← sq_abs (f r),
            ← mul_pow, show |f r| * ‖g r‖ = ‖(f r : ℂ) * (z - (f r : ℂ))⁻¹‖ by simp [g]]
          exact pow_le_pow_left₀ (norm_nonneg _) (hM r) 2)
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul₀
      (g.measurable.eNorm.pow_const 2).aemeasurable ((hf.pow_const 2).eNorm).aemeasurable]
    have hEq : (fun a : ℝ ↦ ((fun r ↦ ‖g r‖ₑ ^ 2) * fun r ↦ ‖(f r) ^ 2‖ₑ) a) =
        fun r : ℝ ↦ ‖(f r) ^ 2 * ‖g r‖ ^ 2‖ₑ := by
      ext r; simp only [Pi.mul_apply, eNorm_mul, Real.eNorm_eq_ofReal (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]
    rw [hEq]; exact hint_bdd.hasFiniteIntegral
  let cut : ℕ → BoundedBorelFunction ℝ := fun n ↦
    BoundedBorelFunction.truncate (fun r : ℝ ↦ (f r : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf) (n : ℝ)
  have hlim : Tendsto (fun n : ℕ ↦ P.integral (cut n) (R x)) atTop (𝓝 (z • R x - x)) := by
    simp_rw [show ∀ n : ℕ, P.integral (cut n) (R x) = P.integral (cut n * g) x from
      fun n ↦ by rw [← mul_apply_eq_comp, ← map_mul]]
    rw [show z • R x - x = P.integral (z • g - 1) x by simp [R]]
    refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1 + ‖z‖ * |z.im|⁻¹) x
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun r ↦ by
        simp only [_root_.mul_apply, cut, truncate_ofReal_apply hf, g,
          BoundedBorelFunction.compStarAlgHom'_apply, BoundedBorelFunction.resolventSymbol_apply]
        split_ifs
        · exact hM r
        · rw [zero_mul, norm_zero]; positivity)
      (Eventually.of_forall fun r ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |f r|
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hr : |f r| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
        have hne : z - (f r : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp [hz] at this
        simp only [_root_.mul_apply, cut, truncate_ofReal_apply hf, hr, ↓reduceIte, g,
          BoundedBorelFunction.compStarAlgHom'_apply, BoundedBorelFunction.resolventSymbol_apply,
          _root_.sub_apply, _root_.smul_apply, _root_.one_apply, smul_eq_mul]
        field_simp [hne]; ring)
  have hBx : B ⟨R x, hdom⟩ = z • R x - x :=
    tendsto_nhds_unique (tendsto_borelFunc_apply hA hf ⟨R x, hdom⟩) hlim
  have hsol :=
    B.resolvent_smul_sub_apply (hB.mem_continuousResolventSet_of_im_ne_zero hz) ⟨R x, hdom⟩
  rw [hBx, sub_sub_cancel] at hsol; exact hsol

/-- **Spectral mapping theorem for PVMs.** The spectral projection-valued measure of
`borelFunc A hA f hf` is the pushforward `(A.spectralPVM hA).map f hf`. -/
theorem spectralPVM_borelFunc {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (borelFunc A hA f hf).spectralPVM (isSelfAdjoint_borelFunc hA hf) =
      (A.spectralPVM hA).map f hf := by
  set P := A.spectralPVM hA; set B := borelFunc A hA f hf
  have hB : IsSelfAdjoint B := isSelfAdjoint_borelFunc hA hf
  have := hB.isStarNormal_cayley
  set S1 : Set ℂ := Metric.sphere (0 : ℂ) 1
  have : CompactSpace S1 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let toCircle₁ : ℝ → S1 := fun r ↦ ⟨cayleyVal (f r), by simp [S1, norm_cayleyVal]⟩
  have htoCircle₁ : Measurable toCircle₁ :=
    (((Complex.continuous_ofReal.measurable.comp hf).sub measurable_const).div
      ((Complex.continuous_ofReal.measurable.comp hf).add measurable_const)).subtype_mk
  let toCircle₂ : _root_.spectrum ℂ B.cayley → S1 :=
    fun u ↦ ⟨(u : ℂ), spectrum.subset_circle_of_unitary hB.cayley_mem_unitary u.property⟩
  have htoCircle₂ : Measurable toCircle₂ := measurable_subtypeVal.subtype_mk
  let P₁ : ProjValMeasure S1 H := P.map toCircle₁ htoCircle₁
  let P₂ : ProjValMeasure S1 H := B.cayley.spectralPVM.map toCircle₂ htoCircle₂
  let Φ₁ : C(S1, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    P₁.integral.comp (BoundedBorelFunction.ofContinuousMap (X := S1))
  let Φ₂ : C(S1, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    P₂.integral.comp (BoundedBorelFunction.ofContinuousMap (X := S1))
  have hΦ : Φ₁ = Φ₂ := ContinuousMap.starAlgHom_ext_map_X
    (P₁.continuous_integral.comp
      (BoundedBorelFunction.isometry_ofContinuousMap (X := S1)).continuous)
    (P₂.continuous_integral.comp
      (BoundedBorelFunction.isometry_ofContinuousMap (X := S1)).continuous) (by
    have hBcay : B.cayley = P.integral (1 + (2 * I) •
        BoundedBorelFunction.compStarAlgHom' f hf
          (BoundedBorelFunction.resolventSymbol (-I) neg_I_im_ne_zero)) := by
      rw [pvm_integral_add, map_one, pvm_integral_smul,
        ← borelFunc_resolvent hA hf neg_I_im_ne_zero]
      ext x; simp [B, cayley_apply]
    have hleft : Φ₁ (Polynomial.toContinuousMapOnAlgHom S1 Polynomial.X) = B.cayley := by
      rw [StarAlgHom.comp_apply, ProjValMeasure.integral_map, hBcay]; congr 1; ext r
      have hd := cayleyVal_denom_ne_zero (f r)
      have hne : -I - (f r : ℂ) ≠ 0 := by intro h0; have := congrArg Complex.im h0; simp at this
      simp only [BoundedBorelFunction.compStarAlgHom'_apply,
        BoundedBorelFunction.ofContinuousMap_apply, Polynomial.toContinuousMapOnAlgHom_apply,
        Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Polynomial.eval_X,
        _root_.add_apply, _root_.one_apply, _root_.smul_apply,
        BoundedBorelFunction.resolventSymbol_apply, smul_eq_mul, toCircle₁, cayleyVal]
      field_simp [hd, hne]; ring
    have hright : Φ₂ (Polynomial.toContinuousMapOnAlgHom S1 Polynomial.X) = B.cayley := by
      rw [StarAlgHom.comp_apply, ProjValMeasure.integral_map,
        ContinuousLinearMap.integral_spectralPVM,
        show BoundedBorelFunction.compStarAlgHom' toCircle₂ htoCircle₂
            (BoundedBorelFunction.ofContinuousMap
              (Polynomial.toContinuousMapOnAlgHom S1 Polynomial.X)) =
          B.cayley.spectrumId by ext u; simp [toCircle₂, ContinuousLinearMap.spectrumId_apply],
        ContinuousLinearMap.borelCalculus_spectrumId]
    rw [hleft, hright])
  have hP12 : P₁ = P₂ := ProjValMeasure.ext_of_diag fun ξ ↦
    Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ by
      let gc : C(S1, ℂ) := g.toContinuousMap.realToRCLike ℂ
      have h3 : P₁.integral (BoundedBorelFunction.ofContinuousMap gc) =
          P₂.integral (BoundedBorelFunction.ofContinuousMap gc) := by
        simpa only [Φ₁, Φ₂, StarAlgHom.comp_apply] using DFunLike.congr_fun hΦ gc
      have hint : ∫ u, BoundedBorelFunction.ofContinuousMap gc u ∂(P₁.diag ξ) =
          ∫ u, BoundedBorelFunction.ofContinuousMap gc u ∂(P₂.diag ξ) := by
        rw [P₁.integral_diag_eq_inner_integral, h3, ← P₂.integral_diag_eq_inner_integral]
      simpa [gc, integral_complex_ofReal] using hint
  have hpush := congrArg (fun Q : ProjValMeasure S1 H ↦
    Q.map (fun u : S1 ↦ Complex.inverseCayleyCoord (u : ℂ))
      (Complex.measurable_inverseCayleyCoord.comp measurable_subtypeVal)) hP12
  rw [ProjValMeasure.map_map, ProjValMeasure.map_map] at hpush
  refine ProjValMeasure.ext fun S hS ↦ ?_
  have hproj := congrArg (fun Q : ProjValMeasure ℝ H ↦ Q.proj S hS) hpush
  simp only [ProjValMeasure.map_proj] at hproj
  rw [spectralPVM_def, ProjValMeasure.map_proj, ProjValMeasure.map_proj]
  exact (B.cayley.spectralPVM.proj_congr rfl _ _).trans <| hproj.symm.trans <|
    P.proj_congr (by ext r; simp [toCircle₁, cayleyVal, Complex.inverseCayleyCoord_cayley]) _
      (hf hS)

end BorelFunc

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Applying the unbounded Borel functional calculus of the identity symbol to the zero operator
on `H` recovers `0`. -/
theorem borelFunc_zero :
    borelFunc (0 : H →ₗ.[ℂ] H) isSelfAdjoint_zero id measurable_id = 0 :=
  borelFunc_id isSelfAdjoint_zero

/-- Concrete witness on the nontrivial complex Hilbert space `EuclideanSpace ℂ (Fin 2)`: the
unbounded Borel functional calculus of `id` on the zero operator is `0`, its spectral PVM vanishes
on `(-∞, 0)`, and `-1` lies in its continuous resolvent set with positive negated resolvent. -/
theorem borelFunc_zero_euclideanSpace :
    let E := EuclideanSpace ℂ (Fin 2)
    let Z : E →ₗ.[ℂ] E := 0
    borelFunc Z isSelfAdjoint_zero id measurable_id = Z ∧
      (Z.spectralPVM isSelfAdjoint_zero).proj (Set.Iio 0) measurableSet_Iio = 0 ∧
      (-(1 : ℂ) ∈ Z.continuousResolventSet ∧ 0 ≤ -Z.resolvent (-(1 : ℂ))) := by
  let E := EuclideanSpace ℂ (Fin 2)
  have hsa : IsSelfAdjoint (0 : E →ₗ.[ℂ] E) := isSelfAdjoint_zero
  have hnn : (0 : E →ₗ.[ℂ] E).IsNonnegative := isNonnegative_zero
  exact ⟨borelFunc_id hsa, hnn.spectralPVM_proj_Iio_zero hsa,
    by simpa using hnn.neg_ofReal_mem_continuousResolventSet hsa zero_lt_one,
    by simpa using hnn.neg_resolvent_neg_ofReal_nonneg hsa zero_lt_one⟩

end Witnesses

end LinearPMap

end
