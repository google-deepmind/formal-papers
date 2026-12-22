module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import PaperLib.Probability.FunctionalLimit.PathConvergence
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Two-Sided Fractional Brownian Motion on `ℝ` and Continuous Gaussian Modifications

This module establishes the global continuous Kolmogorov–Chentsov modification theorem on `ℝ`,
deduces the existence of everywhere-continuous centered Gaussian processes on `ℝ` from a power-law
increment variance bound, defines the two-sided fractional Brownian covariance kernel
`twoSidedFbmCov` on `ℝ` with its positive-semidefiniteness proof for `0 < H ≤ 1` and sharpness
failure at `H = 2`, introduces the predicate `IsTwoSidedFBM`, and develops its path-space API on
`C(ℝ, ℝ)` (canonical path map, path-law uniqueness, self-similarity, dyadic sub-power decay,
half-line independence at `H = 1 / 2`, and canonical continuous existence).

## Main declarations

* `ProbabilityTheory.exists_continuous_modification_real`,
  `ProbabilityTheory.IsAEKolmogorovProcess.exists_continuous_modification_real`: global
  everywhere-continuous modification on `ℝ` obtained by patching compact-interval
  Kolmogorov–Chentsov modifications on `[-n, n]`, unique up to `Indistinguishable P`.
* `ProbabilityTheory.exists_continuous_gaussianProcess_of_cov_bound`: existence of an
  everywhere-continuous centered Gaussian process on `(ℝ → ℝ, gaussianProcessLaw 0 K hK)` whenever
  the increment variance satisfies `K s s + K t t - 2 * K s t ≤ C * |s - t| ^ ε` (`C, ε > 0`).
* `ProbabilityTheory.twoSidedFbmCov`, `ProbabilityTheory.twoSidedFbmCov_def`,
  `ProbabilityTheory.twoSidedFbmCov_apply`, `ProbabilityTheory.twoSidedFbmCov_symm`,
  `ProbabilityTheory.twoSidedFbmCov_self`, `ProbabilityTheory.twoSidedFbmCov_zero_left`,
  `ProbabilityTheory.twoSidedFbmCov_zero_right`, `ProbabilityTheory.twoSidedFbmCov_neg`,
  `ProbabilityTheory.twoSidedFbmCov_scale`, `ProbabilityTheory.twoSidedFbmCov_coe_nnreal`,
  `ProbabilityTheory.twoSidedFbmCov_half`, `ProbabilityTheory.twoSidedFbmCov_one`:
  two-sided fractional Brownian covariance kernel on `ℝ` and its algebraic API.
* `ProbabilityTheory.isCovarianceKernel_twoSidedFbmCov`,
  `ProbabilityTheory.not_isCovarianceKernel_twoSidedFbmCov_two`: positive semidefiniteness of
  `twoSidedFbmCov H` on `ℝ` for `0 < H ≤ 1` and sharpness failure at `H = 2`.
* `ProbabilityTheory.IsTwoSidedFBM`,
  `ProbabilityTheory.IsTwoSidedFBM.isProbabilityMeasure`,
  `ProbabilityTheory.IsTwoSidedFBM.aemeasurable`,
  `ProbabilityTheory.IsTwoSidedFBM.integrable_eval`,
  `ProbabilityTheory.IsTwoSidedFBM.variance_eval`,
  `ProbabilityTheory.IsTwoSidedFBM.hasLaw_eval`,
  `ProbabilityTheory.IsTwoSidedFBM.eval_zero_ae_eq_zero`,
  `ProbabilityTheory.IsTwoSidedFBM.hasLaw_sub`,
  `ProbabilityTheory.IsTwoSidedFBM.integral_sub_sq`,
  `ProbabilityTheory.IsTwoSidedFBM.congr`,
  `ProbabilityTheory.IsTwoSidedFBM.isTwoSidedFBM_neg`,
  `ProbabilityTheory.IsTwoSidedFBM.isFractionalBrownianMotion_nnreal`:
  two-sided fractional Brownian motion predicate and distributional API.
* `ProbabilityTheory.IsTwoSidedFBM.pathMap`,
  `ProbabilityTheory.IsTwoSidedFBM.pathMap_def`,
  `ProbabilityTheory.IsTwoSidedFBM.pathMap_of_continuous`,
  `ProbabilityTheory.IsTwoSidedFBM.pathMap_apply_of_continuous`,
  `ProbabilityTheory.IsTwoSidedFBM.pathMap_of_not_continuous`,
  `ProbabilityTheory.IsTwoSidedFBM.ae_pathMap_apply`,
  `ProbabilityTheory.IsTwoSidedFBM.aemeasurable_pathMap`,
  `ProbabilityTheory.IsTwoSidedFBM.map_restrict_eq_gaussianProjectiveFamily`,
  `ProbabilityTheory.IsTwoSidedFBM.map_pathMap_eq`,
  `ProbabilityTheory.IsTwoSidedFBM.isTwoSidedFBM_scale`,
  `ProbabilityTheory.IsTwoSidedFBM.map_smul_pathMap_eq_map_comp_mul`:
  canonical `C(ℝ, ℝ)` path map, finite-dimensional and path-law uniqueness, and self-similarity.
* `ProbabilityTheory.IsTwoSidedFBM.ae_tendsto_div_two_pow_rpow`,
  `ProbabilityTheory.IsTwoSidedFBM.ae_tendsto_neg_div_two_pow_rpow`,
  `ProbabilityTheory.IsTwoSidedFBM.ae_forall_exists_sub_rpow_lt`:
  dyadic sub-power decay via Chebyshev and Borel–Cantelli, and unbounded negative excursion below
  power drifts on both half-lines.
* `ProbabilityTheory.IsTwoSidedFBM.indepFun_pos_neg_of_half`,
  `ProbabilityTheory.IsTwoSidedFBM.isBrownianReal_pos_of_half`,
  `ProbabilityTheory.IsTwoSidedFBM.isBrownianReal_neg_of_half`:
  independence of the positive and negative half-line processes at `H = 1 / 2` and identification
  with standard Brownian motions.
* `ProbabilityTheory.exists_continuous_isTwoSidedFBM`,
  `ProbabilityTheory.not_isTwoSidedFBM_zero`:
  existence of an everywhere-continuous two-sided fBM for every `0 < H ≤ 1` and a negative witness.

## References

* Arijit Chakrabarty, Manish Pandey, Sukrit Chakraborty, *Length of stationary Gaussian
  excursions*, arXiv:2111.13206 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Global continuous Kolmogorov–Chentsov modification on `ℝ` -/

section GlobalRealModification

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [MetricSpace E] [CompleteSpace E] [Nonempty E]

/-- **Global Continuous Kolmogorov–Chentsov Modification Theorem on `ℝ`**: if `X : ℝ → Ω → E`
satisfies the almost-everywhere Kolmogorov increment condition on every symmetric compact interval
`Set.Icc (-(n : ℝ)) n` (`n : ℕ`, `1 ≤ n`) with some exponents `p > 0`, `q > 1` and constant
`M : ℝ≥0`, then `X` admits a `P`-modification `Y : ℝ → Ω → E` whose sample paths are everywhere
continuous on `ℝ`, unique up to `Indistinguishable P` among `P`-almost surely continuous
modifications. -/
theorem exists_continuous_modification_real {X : ℝ → Ω → E}
    (hX : ∀ n : ℕ, 1 ≤ n →
      ∃ (p q : ℝ) (M : ℝ≥0), 1 < q ∧
        IsAEKolmogorovProcess (fun t : Icc (-(n : ℝ)) n ↦ X t) P p q M) :
    ∃ Y : ℝ → Ω → E, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ Y' : ℝ → Ω → E, IsModification P X Y' →
        (∀ᵐ ω ∂P, Continuous (Y' · ω)) → Y' ≡ᵐ[P] Y) := by
  classical
  have hstage (k : ℕ) : ∃ Yk : Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ) → Ω → E,
      IsModification P (fun t : Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ) ↦ X t) Yk ∧
        (∀ ω, Continuous (Yk · ω)) := by
    obtain ⟨p, q, M, hq, hXk⟩ := hX (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hab : -((k + 1 : ℕ) : ℝ) ≤ (k + 1 : ℕ) := by
      have hpos : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
      linarith
    exact ⟨hXk.holderModificationIcc hab hq,
      hXk.isModification_holderModificationIcc hab hq,
      hXk.continuous_holderModificationIcc hab hq⟩
  choose Yk hYk_mod hYk_cont using hstage
  have hmem_of_le {k m : ℕ} (hkm : k ≤ m) {t : ℝ}
      (ht : t ∈ Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ)) :
      t ∈ Icc (-((m + 1 : ℕ) : ℝ)) (m + 1 : ℕ) := by
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkm 1
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let Coh : Ω → Prop := fun ω ↦ ∀ k m : ℕ, ∀ hkm : k ≤ m, ∀ (t : ℝ)
      (ht : t ∈ Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ)),
      Yk k ⟨t, ht⟩ ω = Yk m ⟨t, hmem_of_le hkm ht⟩ ω
  have hcompat_all : ∀ᵐ ω ∂P, Coh ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun hkm ↦ by
      let incl : Icc (-((k + 1 : ℕ) : ℝ)) (k + 1 : ℕ) → Icc (-((m + 1 : ℕ) : ℝ)) (m + 1 : ℕ) :=
        fun t ↦ ⟨t.val, hmem_of_le hkm t.property⟩
      have hincl_cont : Continuous incl := Continuous.subtype_mk continuous_subtypeVal _
      have hmod_km := (hYk_mod k).symm.trans ((hYk_mod m).reindex incl)
      filter_upwards [hmod_km.indistinguishable_of_continuous (.of_forall (hYk_cont k))
        (.of_forall fun ω ↦ (hYk_cont m ω).comp hincl_cont)] with ω hω t ht
      exact hω ⟨t, ht⟩
  have hmem_ceil (t : ℝ) : t ∈ Icc (-((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) (⌈|t|⌉₊ + 1 : ℕ) := by
    have h1 : |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil |t|
    have h2 : (⌈|t|⌉₊ : ℝ) ≤ ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) := by norm_cast; omega
    have h3 := abs_le.mp (h1.trans h2)
    exact ⟨h3.1, h3.2⟩
  let x₀ : E := Classical.arbitrary E
  let Y : ℝ → Ω → E := fun t ω ↦
    if Coh ω then Yk ⌈|t|⌉₊ ⟨t, hmem_ceil t⟩ ω else x₀
  have hY_eq_stage (ω : Ω) (hω : Coh ω) (N : ℕ)
      (t : Icc (-((N + 1 : ℕ) : ℝ)) (N + 1 : ℕ)) :
      Y t.val ω = Yk N t ω := by
    simp only [Y, ite_eq_left hω]
    rcases le_total ⌈|t.val|⌉₊ N with hle | hge
    · exact hω ⌈|t.val|⌉₊ N hle t.val (hmem_ceil t.val)
    · exact (hω N ⌈|t.val|⌉₊ hge t.val t.property).symm
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    by_cases hω : Coh ω
    · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hon : ContinuousOn (Y · ω) (Icc (-((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) (⌈|t|⌉₊ + 1 : ℕ)) := by
        rw [continuousOn_iff_continuous_domRestrict,
          show (Icc (-((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) (⌈|t|⌉₊ + 1 : ℕ)).domRestrict (Y · ω) =
              fun s ↦ Yk ⌈|t|⌉₊ s ω from
            funext fun s ↦ hY_eq_stage ω hω ⌈|t|⌉₊ s]
        exact hYk_cont ⌈|t|⌉₊ ω
      have hlt : |t| < ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil |t|).trans_lt (by norm_cast; omega)
      have ht_mem : t ∈ Ioo (-((⌈|t|⌉₊ + 1 : ℕ) : ℝ)) (⌈|t|⌉₊ + 1 : ℕ) :=
        abs_lt.mp hlt
      exact hon.continuousAt (mem_of_superset (Ioo_mem_nhds ht_mem.1 ht_mem.2) Ioo_subset_Icc_self)
    · rw [show (Y · ω) = fun _ ↦ x₀ by ext; simp [Y, ite_eq_right hω]]
      exact continuous_const
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun t ↦ by
    filter_upwards [hYk_mod ⌈|t|⌉₊ ⟨t, hmem_ceil t⟩, hcompat_all] with ω hω_mod hω_coh
    simpa only [Y, ite_eq_left hω_coh] using hω_mod
  exact ⟨Y, hY_mod, hY_cont,
    fun _ hY' hY'c ↦ (hY'.symm.trans hY_mod).indistinguishable_of_continuous hY'c
      (.of_forall hY_cont)⟩

/-- Direct specialization of `exists_continuous_modification_real` when `X : ℝ → Ω → E` satisfies
`IsAEKolmogorovProcess X P p q M` globally on `ℝ` with `1 < q`. -/
theorem IsAEKolmogorovProcess.exists_continuous_modification_real
    {p q : ℝ} {M : ℝ≥0} {X : ℝ → Ω → E} (hX : IsAEKolmogorovProcess X P p q M) (hq : 1 < q) :
    ∃ Y : ℝ → Ω → E, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ Y' : ℝ → Ω → E, IsModification P X Y' →
        (∀ᵐ ω ∂P, Continuous (Y' · ω)) → Y' ≡ᵐ[P] Y) :=
  ProbabilityTheory.exists_continuous_modification_real fun n _ ↦
    ⟨p, q, M, hq, hX.restrict (Icc (-(n : ℝ)) n)⟩

end GlobalRealModification

/-! ### Continuous centered Gaussian process from a power-law increment variance bound -/

section ContinuousGaussianProcess

private lemma covariance_eq_of_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω hωf hωg
  rw [hωf, hωg]

private lemma integral_abs_rpow_gaussianReal_eq (v : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 v = stdGaussianAbsMoment p * (v : ℝ) ^ (p / 2) := by
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne',
      NNReal.coe_zero, Real.zero_rpow (half_pos hp).ne', mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) =
        fun x : ℝ ↦ (v : ℝ) ^ (p / 2) * |x| ^ p := funext fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg x),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v),
        show (1 / 2 : ℝ) * p = p / 2 by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]

/-- **Continuous Gaussian Process Realization on `ℝ`**: given a positive-semidefinite covariance
kernel `K : ℝ → ℝ → ℝ` whose increment variance satisfies a global power-law bound
`K s s + K t t - 2 * K s t ≤ C * |s - t| ^ ε` (`C > 0`, `ε > 0`), there exists an
everywhere-continuous centered Gaussian process `X : ℝ → (ℝ → ℝ) → ℝ` on
`(ℝ → ℝ, gaussianProcessLaw 0 K hK)` with covariance kernel `K`. -/
theorem exists_continuous_gaussianProcess_of_cov_bound {K : ℝ → ℝ → ℝ}
    (hK : IsCovarianceKernel K)
    (hbound : ∃ (C ε : ℝ), 0 < C ∧ 0 < ε ∧
      ∀ s t : ℝ, K s s + K t t - 2 * K s t ≤ C * |s - t| ^ ε) :
    ∃ X : ℝ → (ℝ → ℝ) → ℝ,
      IsGaussianProcess X (gaussianProcessLaw 0 K hK) ∧
      (∀ t : ℝ, ∫ ω, X t ω ∂gaussianProcessLaw 0 K hK = 0) ∧
      (∀ s t : ℝ, cov[X s, X t; gaussianProcessLaw 0 K hK] = K s t) ∧
      (∀ ω, Continuous (X · ω)) := by
  obtain ⟨C, ε, hC, hε, hK_bound⟩ := hbound
  set P : Measure (ℝ → ℝ) := gaussianProcessLaw 0 K hK
  have hgp : IsGaussianProcess (fun r (ω : ℝ → ℝ) ↦ ω r) P :=
    isGaussianProcess_eval_gaussianProcessLaw 0 K hK
  set p : ℝ := 4 / ε
  have hp : 0 < p := div_pos (by norm_num) hε
  have hp_half : 0 < p / 2 := half_pos hp
  set M_real : ℝ := stdGaussianAbsMoment p * C ^ (p / 2)
  have hM_nonneg : 0 ≤ M_real :=
    mul_nonneg (stdGaussianAbsMoment_nonneg p) (Real.rpow_nonneg hC.le _)
  have hkolm : IsAEKolmogorovProcess (fun t (ω : ℝ → ℝ) ↦ ω t) P p 2 M_real.toNNReal := by
    refine ⟨fun t ω ↦ ω t, IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun t ↦ measurable_pi_apply t) (fun s t ↦ ?_) hp two_pos,
      fun _ ↦ EventuallyEq.rfl⟩
    have hgauss : HasGaussianLaw (fun ω : ℝ → ℝ ↦ ω s - ω t) P := hgp.hasGaussianLaw_fun_sub
    have hmean : ∫ ω, (ω s - ω t) ∂P = 0 := by
      rw [integral_sub (hgp.hasGaussianLaw_eval s).integrable
          (hgp.hasGaussianLaw_eval t).integrable,
        integral_eval_gaussianProcessLaw 0 K hK s, integral_eval_gaussianProcessLaw 0 K hK t]
      simp
    have hvar : Var[fun ω : ℝ → ℝ ↦ ω s - ω t; P] = K s s + K t t - 2 * K s t := by
      change Var[(fun ω : ℝ → ℝ ↦ ω s) - (fun ω : ℝ → ℝ ↦ ω t); P] = _
      rw [variance_sub (hgp.hasGaussianLaw_eval s).memLp_two (hgp.hasGaussianLaw_eval t).memLp_two,
        variance_eval_gaussianProcessLaw 0 K hK s,
        variance_eval_gaussianProcessLaw 0 K hK t,
        covariance_eval_gaussianProcessLaw 0 K hK s t]
      ring
    have hvar_nonneg : 0 ≤ K s s + K t t - 2 * K s t := hvar ▸ variance_nonneg _ P
    set v : ℝ≥0 := (K s s + K t t - 2 * K s t).toNNReal
    have hv_coe : (v : ℝ) = K s s + K t t - 2 * K s t := Real.coe_toNNReal _ hvar_nonneg
    have hlaw : HasLaw (fun ω : ℝ → ℝ ↦ ω s - ω t) (gaussianReal 0 v) P :=
      ⟨hgauss.aemeasurable, by rw [hgauss.map_eq_gaussianReal, hmean, hvar]⟩
    have hint_real : ∫ ω, |ω s - ω t| ^ p ∂P ≤ M_real * dist s t ^ (2 : ℝ) := by
      have hcomp : ∫ ω, |ω s - ω t| ^ p ∂P = ∫ z, |z| ^ p ∂gaussianReal 0 v :=
        hlaw.integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)
      rw [hcomp, integral_abs_rpow_gaussianReal_eq v hp, hv_coe]
      have hpow_le : (K s s + K t t - 2 * K s t) ^ (p / 2) ≤
          C ^ (p / 2) * dist s t ^ (2 : ℝ) := by
        calc (K s s + K t t - 2 * K s t) ^ (p / 2)
            ≤ (C * |s - t| ^ ε) ^ (p / 2) :=
              Real.rpow_le_rpow hvar_nonneg (hK_bound s t) hp_half.le
          _ = C ^ (p / 2) * (|s - t| ^ ε) ^ (p / 2) :=
              Real.mul_rpow hC.le (Real.rpow_nonneg (abs_nonneg _) _)
          _ = C ^ (p / 2) * dist s t ^ (2 : ℝ) := by
              rw [← Real.rpow_mul (abs_nonneg _), Real.dist_eq,
                show ε * (p / 2) = 2 by simp only [p]; field_simp [hε.ne']; ring]
      calc stdGaussianAbsMoment p * (K s s + K t t - 2 * K s t) ^ (p / 2)
          ≤ stdGaussianAbsMoment p * (C ^ (p / 2) * dist s t ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (stdGaussianAbsMoment_nonneg p)
        _ = M_real * dist s t ^ (2 : ℝ) := by simp only [M_real]; ring
    have hg := hlaw.map_eq ▸ integrable_abs_rpow_gaussianReal v hp.le
    have hint_X : Integrable (fun ω : ℝ → ℝ ↦ |ω s - ω t| ^ p) P :=
      (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
    have hlint := ofReal_integral_eq_lintegral_ofReal hint_X
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    calc ∫⁻ ω, edist (ω s) (ω t) ^ p ∂P
        = ∫⁻ ω, ENNReal.ofReal (|ω s - ω t| ^ p) ∂P := lintegral_congr fun ω ↦ by
            rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      _ = ENNReal.ofReal (∫ ω, |ω s - ω t| ^ p ∂P) := hlint.symm
      _ ≤ ENNReal.ofReal (M_real * dist s t ^ (2 : ℝ)) := ENNReal.ofReal_le_ofReal hint_real
      _ = (M_real.toNNReal : ℝ≥0∞) * edist s t ^ (2 : ℝ) := by
            rw [ENNReal.ofReal_mul hM_nonneg,
              ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]
            rfl
  obtain ⟨X, hX_mod, hX_cont, _⟩ := hkolm.exists_continuous_modification_real one_lt_two
  refine ⟨X, hgp.congr hX_mod, fun t ↦ ?_, fun s t ↦ ?_, hX_cont⟩
  · rw [← integral_congr_ae (hX_mod t), integral_eval_gaussianProcessLaw 0 K hK t]; rfl
  · rw [← covariance_eq_of_ae_eq (hX_mod s) (hX_mod t),
      covariance_eval_gaussianProcessLaw 0 K hK s t]

end ContinuousGaussianProcess

/-! ### Two-sided fractional Brownian covariance kernel on `ℝ` -/

section TwoSidedFbmCovariance

/-- The **two-sided fractional Brownian motion covariance kernel** on `ℝ` with Hurst exponent
`H : ℝ`:
`twoSidedFbmCov H s t = (1 / 2) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H))`. -/
noncomputable def twoSidedFbmCov (H : ℝ) (s t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H))

/-- Definitional expansion of `twoSidedFbmCov`. -/
theorem twoSidedFbmCov_def (H : ℝ) :
    twoSidedFbmCov H = fun s t : ℝ ↦
      (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) :=
  rfl

/-- Pointwise evaluation formula for `twoSidedFbmCov`. -/
@[grind =]
theorem twoSidedFbmCov_apply (H : ℝ) (s t : ℝ) :
    twoSidedFbmCov H s t =
      (1 / 2 : ℝ) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) :=
  rfl

/-- Symmetry of the two-sided fractional Brownian covariance kernel. -/
theorem twoSidedFbmCov_symm (H s t : ℝ) : twoSidedFbmCov H s t = twoSidedFbmCov H t s := by
  simp only [twoSidedFbmCov_apply, abs_sub_comm]
  ring

/-- Diagonal value of `twoSidedFbmCov H`: for `H ≠ 0`, `twoSidedFbmCov H t t = |t| ^ (2 * H)`. -/
@[simp]
theorem twoSidedFbmCov_self {H : ℝ} (hH : H ≠ 0) (t : ℝ) :
    twoSidedFbmCov H t t = |t| ^ (2 * H) := by
  rw [twoSidedFbmCov_apply, sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH)]
  ring

/-- Left boundary value of `twoSidedFbmCov H`: for `H ≠ 0`, `twoSidedFbmCov H 0 t = 0`. -/
@[simp]
theorem twoSidedFbmCov_zero_left {H : ℝ} (hH : H ≠ 0) (t : ℝ) :
    twoSidedFbmCov H 0 t = 0 := by
  rw [twoSidedFbmCov_apply, abs_zero, sub_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH)]
  ring

/-- Right boundary value of `twoSidedFbmCov H`: for `H ≠ 0`, `twoSidedFbmCov H s 0 = 0`. -/
@[simp]
theorem twoSidedFbmCov_zero_right {H : ℝ} (hH : H ≠ 0) (s : ℝ) :
    twoSidedFbmCov H s 0 = 0 := by
  rw [twoSidedFbmCov_symm, twoSidedFbmCov_zero_left hH]

/-- Time-reversal invariance of `twoSidedFbmCov H`:
`twoSidedFbmCov H (-s) (-t) = twoSidedFbmCov H s t`. -/
theorem twoSidedFbmCov_neg (H s t : ℝ) :
    twoSidedFbmCov H (-s) (-t) = twoSidedFbmCov H s t := by
  simp only [twoSidedFbmCov_apply, abs_neg]
  rw [show -t - -s = -(t - s) by ring, abs_neg]

/-- Scaling homogeneity of `twoSidedFbmCov H`:
`twoSidedFbmCov H (c * s) (c * t) = |c| ^ (2 * H) * twoSidedFbmCov H s t`. -/
theorem twoSidedFbmCov_scale (H c s t : ℝ) :
    twoSidedFbmCov H (c * s) (c * t) = |c| ^ (2 * H) * twoSidedFbmCov H s t := by
  simp only [twoSidedFbmCov_apply, ← mul_sub, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  ring

/-- On nonnegative times `s, t : ℝ≥0`, `twoSidedFbmCov H` restricts to `fbmCov H`. -/
theorem twoSidedFbmCov_coe_nnreal (H : ℝ) (s t : ℝ≥0) :
    twoSidedFbmCov H (s : ℝ) (t : ℝ) = fbmCov H s t := by
  rw [twoSidedFbmCov_apply, fbmCov_apply, abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg]

/-- At Hurst exponent `H = 1 / 2`, `twoSidedFbmCov (1 / 2) s t` equals `min |s| |t|` when
`0 ≤ s * t` and `0` otherwise. -/
theorem twoSidedFbmCov_half (s t : ℝ) :
    twoSidedFbmCov (1 / 2) s t = if 0 ≤ s * t then min |s| |t| else 0 := by
  rw [twoSidedFbmCov_apply, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
    Real.rpow_one, Real.rpow_one]
  split_ifs with hst
  · rcases mul_nonneg_iff.mp hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [abs_of_nonneg hs, abs_of_nonneg ht]
      rcases le_total s t with h | h
      · rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonpos hs, abs_of_nonpos ht]
      rcases le_total s t with h | h
      · rw [min_eq_right (neg_le_neg h), abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [min_eq_left (neg_le_neg h), abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · have hneg : s * t < 0 := not_le.mp hst
    rcases mul_neg_iff.mp hneg with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [abs_of_pos hs, abs_of_neg ht, abs_of_neg (by linarith : t - s < 0)]; ring
    · rw [abs_of_neg hs, abs_of_pos ht, abs_of_pos (by linarith : 0 < t - s)]; ring

/-- At Hurst exponent `H = 1`, `twoSidedFbmCov 1` equals the rank-one linear kernel `s * t`. -/
@[simp]
theorem twoSidedFbmCov_one (s t : ℝ) : twoSidedFbmCov 1 s t = s * t := by
  rw [twoSidedFbmCov_apply, mul_one, Real.rpow_two, Real.rpow_two, Real.rpow_two,
    sq_abs, sq_abs, sq_abs]
  ring

/-! ### Positive semidefiniteness on `ℝ` via shifted increments of one-sided fBM -/

/-- **Positive semidefiniteness of the two-sided fractional Brownian covariance kernel**: for every
Hurst exponent `0 < H ≤ 1`, `twoSidedFbmCov H` is a positive-semidefinite covariance kernel on
`ℝ`. -/
theorem isCovarianceKernel_twoSidedFbmCov {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsCovarianceKernel (twoSidedFbmCov H) := by
  set hK := isCovarianceKernel_fbmCov hH0 hH1
  set P : Measure (ℝ≥0 → ℝ) := gaussianProcessLaw 0 (fbmCov H) hK
  have hgp : IsGaussianProcess (fun r (ω : ℝ≥0 → ℝ) ↦ ω r) P :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (fbmCov H) hK
  intro I
  set aReal : ℝ := ∑ t ∈ I, |t|
  have ha_nonneg : 0 ≤ aReal := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let a : ℝ≥0 := ⟨aReal, ha_nonneg⟩
  let shift (i : I) : ℝ≥0 :=
    ⟨i.val + aReal, by
      have hi : |i.val| ≤ aReal :=
        Finset.single_le_sum (f := fun x : ℝ ↦ |x|) (fun _ _ ↦ abs_nonneg _) i.property
      linarith [neg_le_abs i.val]⟩
  let Z (i : I) (ω : ℝ≥0 → ℝ) : ℝ := ω (shift i) - ω a
  have hZ (i : I) : MemLp (Z i) 2 P :=
    (hgp.hasGaussianLaw_eval (shift i)).memLp_two.sub (hgp.hasGaussianLaw_eval a).memLp_two
  have hcov (i j : I) : cov[Z i, Z j; P] = twoSidedFbmCov H i.val j.val := by
    have hsub := covariance_sub_sub
      (hgp.hasGaussianLaw_eval (shift i)).memLp_two (hgp.hasGaussianLaw_eval a).memLp_two
      (hgp.hasGaussianLaw_eval (shift j)).memLp_two (hgp.hasGaussianLaw_eval a).memLp_two
    change cov[(fun ω ↦ ω (shift i)) - (fun ω ↦ ω a),
      (fun ω ↦ ω (shift j)) - (fun ω ↦ ω a); P] = _
    rw [hsub,
      covariance_eval_gaussianProcessLaw 0 (fbmCov H) hK (shift i) (shift j),
      covariance_eval_gaussianProcessLaw 0 (fbmCov H) hK (shift i) a,
      covariance_eval_gaussianProcessLaw 0 (fbmCov H) hK a (shift j),
      covariance_eval_gaussianProcessLaw 0 (fbmCov H) hK a a,
      fbmCov_apply, fbmCov_apply, fbmCov_apply, fbmCov_self hH0.ne' a, twoSidedFbmCov_apply]
    have h1 : ((shift j : ℝ) - (shift i : ℝ)) = j.val - i.val := by
      change (j.val + aReal) - (i.val + aReal) = j.val - i.val; ring
    have h2 : ((a : ℝ) - (shift i : ℝ)) = -i.val := by
      change aReal - (i.val + aReal) = -i.val; ring
    have h3 : ((shift j : ℝ) - (a : ℝ)) = j.val := by
      change (j.val + aReal) - aReal = j.val; ring
    rw [h1, h2, h3, abs_neg]
    ring
  have hpsd := (isCovarianceKernel_covariance P hZ Finset.univ).submatrix
    (fun i : I ↦ (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset I)))
  have hmat :
      (Matrix.of fun u v : (Finset.univ : Finset I) ↦ cov[Z u.val, Z v.val; P]).submatrix
          (fun i : I ↦ ⟨i, Finset.mem_univ i⟩) (fun i : I ↦ ⟨i, Finset.mem_univ i⟩) =
        Matrix.of fun i j : I ↦ twoSidedFbmCov H i j := by
    ext i j
    exact hcov i j
  exact hmat ▸ hpsd

/-- **Sharpness witness**: at `H = 2` (outside `(0, 1]`), `twoSidedFbmCov 2` is not positive
semidefinite on `ℝ` (its restriction to `ℝ≥0` is `fbmCov 2`, which fails positive
semidefiniteness). -/
theorem not_isCovarianceKernel_twoSidedFbmCov_two :
    ¬ IsCovarianceKernel (twoSidedFbmCov 2) := fun hK ↦ by
  apply not_isCovarianceKernel_fbmCov_two
  have heq : fbmCov 2 = fun s t : ℝ≥0 ↦ twoSidedFbmCov 2 (s : ℝ) (t : ℝ) := by
    ext s t; exact (twoSidedFbmCov_coe_nnreal 2 s t).symm
  exact heq ▸ hK.comp (fun t : ℝ≥0 ↦ (t : ℝ))

end TwoSidedFbmCovariance

/-! ### Two-sided fractional Brownian motion predicate and distributional API -/

section IsTwoSidedFBMDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued stochastic process `B : ℝ → Ω → ℝ` on `(Ω, P)` is a **two-sided fractional
Brownian motion** with Hurst parameter `H : ℝ` if it is a centered Gaussian process on `ℝ` with
covariance kernel `twoSidedFbmCov H` and `P`-almost surely continuous sample paths. -/
structure IsTwoSidedFBM (H : ℝ) (B : ℝ → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop where
  /-- `B` is a Gaussian stochastic process under `P`. -/
  isGaussianProcess : IsGaussianProcess B P
  /-- `B t` has zero expectation under `P` for every `t : ℝ`. -/
  integral_eval : ∀ t : ℝ, ∫ ω, B t ω ∂P = 0
  /-- The covariance of `B s` and `B t` under `P` equals `twoSidedFbmCov H s t`. -/
  covariance_eval : ∀ s t : ℝ, cov[B s, B t; P] = twoSidedFbmCov H s t
  /-- Sample paths `t ↦ B t ω` are `P`-almost surely continuous on `ℝ`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (B · ω)

namespace IsTwoSidedFBM

variable {H : ℝ} {B C : ℝ → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of a two-sided fractional Brownian motion is a probability
measure. -/
theorem isProbabilityMeasure (hB : IsTwoSidedFBM H B P) : IsProbabilityMeasure P :=
  hB.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate `B t` of a two-sided fractional Brownian motion is `P`-a.e. measurable. -/
theorem aemeasurable (hB : IsTwoSidedFBM H B P) (t : ℝ) : AEMeasurable (B t) P :=
  hB.isGaussianProcess.aemeasurable t

/-- Each coordinate `B t` of a two-sided fractional Brownian motion is integrable under `P`. -/
theorem integrable_eval (hB : IsTwoSidedFBM H B P) (t : ℝ) : Integrable (B t) P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).integrable

/-- The variance of `B t` equals `|t| ^ (2 * H)` for `H ≠ 0`. -/
theorem variance_eval (hB : IsTwoSidedFBM H B P) (hH : H ≠ 0) (t : ℝ) :
    Var[B t; P] = |t| ^ (2 * H) := by
  rw [← covariance_self (hB.aemeasurable t), hB.covariance_eval t t, twoSidedFbmCov_self hH]

/-- Marginal Gaussian law of `B t` for `H ≠ 0`: `B t ∼ N(0, |t| ^ (2 * H))`. -/
theorem hasLaw_eval (hB : IsTwoSidedFBM H B P) (hH : H ≠ 0) (t : ℝ) :
    HasLaw (B t) (gaussianReal 0 ((|t| ^ (2 * H)).toNNReal)) P where
  aemeasurable := hB.aemeasurable t
  map_eq := by
    rw [(hB.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal, hB.integral_eval t,
      hB.variance_eval hH t]

/-- For `0 < H`, a two-sided fractional Brownian motion vanishes at `0` `P`-almost surely. -/
theorem eval_zero_ae_eq_zero (hB : IsTwoSidedFBM H B P) (hH : 0 < H) :
    ∀ᵐ ω ∂P, B 0 ω = 0 := by
  have hlaw := hB.hasLaw_eval hH.ne' 0
  rw [abs_zero, Real.zero_rpow (by positivity), Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

/-- Stationary Gaussian increment law for `H ≠ 0`: `B t - B s ∼ N(0, |t - s| ^ (2 * H))`. -/
theorem hasLaw_sub (hB : IsTwoSidedFBM H B P) (hH : H ≠ 0) (s t : ℝ) :
    HasLaw (B t - B s) (gaussianReal 0 ((|t - s| ^ (2 * H)).toNNReal)) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hgauss : HasGaussianLaw (B t - B s) P := hB.isGaussianProcess.hasGaussianLaw_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hmean : ∫ ω, (B t - B s) ω ∂P = 0 := by
    change ∫ ω, (B t ω - B s ω) ∂P = 0
    rw [integral_sub (hB.integrable_eval t) (hB.integrable_eval s), hB.integral_eval t,
      hB.integral_eval s, sub_self]
  have hvar : Var[B t - B s; P] = |t - s| ^ (2 * H) := by
    rw [variance_sub (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two, hB.variance_eval hH t,
      hB.variance_eval hH s, hB.covariance_eval t s, twoSidedFbmCov_symm, twoSidedFbmCov_apply]
    ring
  rw [hmean, hvar]

/-- Second increment moment `∫ ω, (B t ω - B s ω) ^ 2 ∂P = |t - s| ^ (2 * H)` (`H ≠ 0`). -/
theorem integral_sub_sq (hB : IsTwoSidedFBM H B P) (hH : H ≠ 0) (s t : ℝ) :
    ∫ ω, (B t ω - B s ω) ^ 2 ∂P = |t - s| ^ (2 * H) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hlaw := hB.hasLaw_sub hH s t
  have hvar :=
    variance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_sub (s := t) (t := s)).memLp_two
  have hmean : ∫ ω, (B t ω - B s ω) ∂P = 0 := by
    rw [integral_sub (hB.integrable_eval t) (hB.integrable_eval s), hB.integral_eval t,
      hB.integral_eval s, sub_self]
  have hvar_eq : Var[B t - B s; P] = |t - s| ^ (2 * H) := by
    rw [hlaw.variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)]
  simp only [Pi.pow_apply, Pi.sub_apply] at hvar
  rw [hvar_eq, hmean] at hvar
  linarith

/-- Any `P`-almost-surely continuous modification of a two-sided fractional Brownian motion is
again a two-sided fractional Brownian motion with the same Hurst parameter. -/
theorem congr (hB : IsTwoSidedFBM H B P) (hBC : IsModification P B C)
    (hC_cont : ∀ᵐ ω ∂P, Continuous (C · ω)) : IsTwoSidedFBM H C P where
  isGaussianProcess := hB.isGaussianProcess.congr hBC
  integral_eval t := by rw [← integral_congr_ae (hBC t), hB.integral_eval t]
  covariance_eval s t := by
    rw [← covariance_eq_of_ae_eq (hBC s) (hBC t), hB.covariance_eval s t]
  ae_continuous := hC_cont

/-- Time-reversal symmetry: if `B` is a two-sided fractional Brownian motion with Hurst parameter
`H`, then `(t, ω) ↦ B (-t) ω` is also a two-sided fractional Brownian motion with parameter `H`. -/
theorem isTwoSidedFBM_neg (hB : IsTwoSidedFBM H B P) :
    IsTwoSidedFBM H (fun t ω ↦ B (-t) ω) P where
  isGaussianProcess := hB.isGaussianProcess.comp_right Neg.neg
  integral_eval t := hB.integral_eval (-t)
  covariance_eval s t := by rw [hB.covariance_eval (-s) (-t), twoSidedFbmCov_neg]
  ae_continuous := hB.ae_continuous.mono fun _ hω ↦ hω.comp continuous_neg

/-- Restricting a two-sided fractional Brownian motion to `ℝ≥0` yields a one-sided fractional
Brownian motion (`IsFractionalBrownianMotion H`). -/
theorem isFractionalBrownianMotion_nnreal (hB : IsTwoSidedFBM H B P) :
    IsFractionalBrownianMotion H (fun s : ℝ≥0 ↦ B (s : ℝ)) P where
  isGaussianProcess := hB.isGaussianProcess.comp_right NNReal.toReal
  integral_eval s := hB.integral_eval s
  covariance_eval s t := by rw [hB.covariance_eval s t, twoSidedFbmCov_coe_nnreal]
  ae_continuous := hB.ae_continuous.mono fun _ hω ↦ hω.comp NNReal.continuous_coe

/-- Self-similarity of two-sided fractional Brownian motion: for every `c > 0`, the rescaled
process `(t, ω) ↦ c ^ (-H) * B (c * t) ω` is again a two-sided fractional Brownian motion with
the same Hurst parameter `H`. -/
theorem isTwoSidedFBM_scale (hB : IsTwoSidedFBM H B P) {c : ℝ} (hc : 0 < c) :
    IsTwoSidedFBM H (fun t ω ↦ c ^ (-H) * B (c * t) ω) P where
  isGaussianProcess :=
    (hB.isGaussianProcess.comp_right (c * ·)).smul (fun _ ↦ c ^ (-H))
  integral_eval t := by
    rw [integral_const_mul, hB.integral_eval (c * t), mul_zero]
  covariance_eval s t := by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      hB.covariance_eval (c * s) (c * t), twoSidedFbmCov_scale, abs_of_pos hc,
      ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc, ← Real.rpow_add hc,
      show -H + -H + 2 * H = 0 by ring, Real.rpow_zero, one_mul]
  ae_continuous :=
    hB.ae_continuous.mono fun _ hω ↦
      continuous_const.mul (hω.comp (continuous_const.mul continuous_id))

/-- Every finite-dimensional restriction of a two-sided fractional Brownian motion has law
`gaussianProjectiveFamily 0 (twoSidedFbmCov H) I`. -/
theorem map_restrict_eq_gaussianProjectiveFamily (hB : IsTwoSidedFBM H B P) (I : Finset ℝ) :
    P.map (fun ω ↦ I.restrict (B · ω)) = gaussianProjectiveFamily 0 (twoSidedFbmCov H) I := by
  let B' : ℝ → Ω → ℝ := fun t ↦ (hB.aemeasurable t).mk (B t)
  have hB'_meas : ∀ t, Measurable (B' t) := fun t ↦ (hB.aemeasurable t).measurable_mk
  have hmod : IsModification P B B' := fun t ↦ (hB.aemeasurable t).ae_eq_mk
  have hgp' : IsGaussianProcess B' P := hB.isGaussianProcess.congr hmod
  have hmean' : ∀ t, ∫ ω, B' t ω ∂P = (0 : ℝ → ℝ) t := fun t ↦ by
    rw [← integral_congr_ae (hmod t), hB.integral_eval t]; rfl
  have hcov' : ∀ s t, cov[B' s, B' t; P] = twoSidedFbmCov H s t := fun s t ↦ by
    rw [← covariance_eq_of_ae_eq (hmod s) (hmod t), hB.covariance_eval s t]
  obtain ⟨hK, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hB'_meas hgp' hmean' hcov'
  have hcomp : I.restrict ∘ (fun ω t ↦ B' t ω) = fun ω ↦ I.restrict (B' · ω) := rfl
  rw [hmod.map_restrict_eq I, ← hcomp,
    ← Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.mpr hB'_meas),
    hmap, map_restrict_gaussianProcessLaw]

end IsTwoSidedFBM

end IsTwoSidedFBMDef

/-! ### Canonical path-space map on `C(ℝ, ℝ)`, path-law uniqueness, and self-similarity -/

namespace IsTwoSidedFBM

section PathMapDef

variable {Ω : Type*}

/-- Canonical path-space realization `pathMap B : Ω → C(ℝ, ℝ)` of a real-valued process
`B : ℝ → Ω → ℝ`, returning the bundled continuous path `⟨B · ω, h⟩` whenever `t ↦ B t ω` is
continuous and `0` otherwise. -/
noncomputable def pathMap (B : ℝ → Ω → ℝ) (ω : Ω) : C(ℝ, ℝ) := by
  classical
  exact if h : Continuous (B · ω) then ⟨fun t ↦ B t ω, h⟩ else 0

/-- Evaluation of `pathMap` when the sample path `t ↦ B t ω` is continuous. -/
theorem pathMap_of_continuous {B : ℝ → Ω → ℝ} {ω : Ω} (h : Continuous (B · ω)) :
    pathMap B ω = ⟨fun t ↦ B t ω, h⟩ := by
  classical
  simp [pathMap, dite_eq_left h]

/-- Pointwise evaluation of `pathMap B ω` when the sample path `t ↦ B t ω` is continuous. -/
@[simp, grind =]
theorem pathMap_apply_of_continuous {B : ℝ → Ω → ℝ} {ω : Ω} (h : Continuous (B · ω)) (t : ℝ) :
    pathMap B ω t = B t ω := by
  rw [pathMap_of_continuous h, ContinuousMap.coe_mk]

/-- Evaluation of `pathMap` when the sample path `t ↦ B t ω` is not continuous. -/
theorem pathMap_of_not_continuous {B : ℝ → Ω → ℝ} {ω : Ω} (h : ¬ Continuous (B · ω)) :
    pathMap B ω = 0 := by
  classical
  simp [pathMap, dite_eq_right h]

/-- Explicit `dite` formula for `pathMap` under any decidability instance on path continuity. -/
theorem pathMap_def (B : ℝ → Ω → ℝ) (ω : Ω) [Decidable (Continuous (B · ω))] :
    pathMap B ω = if h : Continuous (B · ω) then ⟨fun t ↦ B t ω, h⟩ else 0 := by
  by_cases h : Continuous (B · ω)
  · rw [pathMap_of_continuous h, dite_eq_left h]
  · rw [pathMap_of_not_continuous h, dite_eq_right h]

end PathMapDef

section PathLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω}

/-- Outside a `P`-null set, `pathMap B ω` agrees pointwise everywhere on `ℝ` with `B · ω`. -/
theorem ae_pathMap_apply (hB : IsTwoSidedFBM H B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, pathMap B ω t = B t ω :=
  hB.ae_continuous.mono fun _ hω t ↦ pathMap_apply_of_continuous hω t

/-- The canonical path map `pathMap B : Ω → C(ℝ, ℝ)` of a two-sided fractional Brownian motion is
`P`-almost everywhere Borel measurable. -/
theorem aemeasurable_pathMap (hB : IsTwoSidedFBM H B P) : AEMeasurable (pathMap B) P := by
  rw [ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ]
  intro t _
  refine (hB.aemeasurable t).congr ?_
  filter_upwards [hB.ae_pathMap_apply] with ω hω
  exact (hω t).symm

/-- **Path-law uniqueness on `C(ℝ, ℝ)`**: any two two-sided fractional Brownian motions with the
same Hurst parameter `H` (possibly on different probability spaces) induce the exact same Borel
probability measure on `C(ℝ, ℝ)` via `pathMap`. -/
theorem map_pathMap_eq {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {B₁ : ℝ → Ω₁ → ℝ} {B₂ : ℝ → Ω₂ → ℝ}
    (hB₁ : IsTwoSidedFBM H B₁ P₁) (hB₂ : IsTwoSidedFBM H B₂ P₂) :
    P₁.map (pathMap B₁) = P₂.map (pathMap B₂) := by
  have : IsProbabilityMeasure P₁ := hB₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hB₂.isProbabilityMeasure
  have : IsFiniteMeasure (P₁.map (pathMap B₁)) :=
    Measure.isFiniteMeasure_map P₁ (pathMap B₁)
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]
  intro I
  rw [AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_evalFinset I).aemeasurable
      hB₁.aemeasurable_pathMap,
    AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_evalFinset I).aemeasurable
      hB₂.aemeasurable_pathMap]
  have h1 : ContinuousMap.evalFinset I ∘ pathMap B₁ =ᵐ[P₁] fun ω ↦ I.restrict (B₁ · ω) := by
    filter_upwards [hB₁.ae_pathMap_apply] with ω hω
    ext i
    simp only [Function.comp_apply, ContinuousMap.evalFinset_apply, Finset.restrict_def]
    exact hω i.val
  have h2 : ContinuousMap.evalFinset I ∘ pathMap B₂ =ᵐ[P₂] fun ω ↦ I.restrict (B₂ · ω) := by
    filter_upwards [hB₂.ae_pathMap_apply] with ω hω
    ext i
    simp only [Function.comp_apply, ContinuousMap.evalFinset_apply, Finset.restrict_def]
    exact hω i.val
  rw [Measure.map_congr h1, Measure.map_congr h2,
    hB₁.map_restrict_eq_gaussianProjectiveFamily I,
    hB₂.map_restrict_eq_gaussianProjectiveFamily I]

/-- **Path-space self-similarity on `C(ℝ, ℝ)`**: for every `c > 0`, the path law of
`ω ↦ (c ^ H) • pathMap B ω` on `C(ℝ, ℝ)` coincides with the path law of the time-rescaled path
`ω ↦ (pathMap B ω).comp (ContinuousMap.mulLeft c)`. -/
theorem map_smul_pathMap_eq_map_comp_mul (hB : IsTwoSidedFBM H B P) {c : ℝ} (hc : 0 < c) :
    P.map (fun ω ↦ (c ^ H) • pathMap B ω) =
      P.map (fun ω ↦ (pathMap B ω).comp (ContinuousMap.mulLeft c)) := by
  let Bc : ℝ → Ω → ℝ := fun t ω ↦ c ^ (-H) * B (c * t) ω
  have hBc : IsTwoSidedFBM H Bc P := hB.isTwoSidedFBM_scale hc
  have hlaw : P.map (pathMap B) = P.map (pathMap Bc) := hB.map_pathMap_eq hBc
  have hsmul_meas : Measurable (fun f : C(ℝ, ℝ) ↦ (c ^ H) • f) :=
    (continuous_const_smul (c ^ H)).measurable
  have hpush := congrArg (fun ν : Measure C(ℝ, ℝ) ↦ ν.map (fun f : C(ℝ, ℝ) ↦ (c ^ H) • f)) hlaw
  rw [AEMeasurable.map_map_of_aemeasurable hsmul_meas.aemeasurable hB.aemeasurable_pathMap,
    AEMeasurable.map_map_of_aemeasurable hsmul_meas.aemeasurable hBc.aemeasurable_pathMap] at hpush
  refine hpush.trans (Measure.map_congr ?_)
  filter_upwards [hB.ae_pathMap_apply, hBc.ae_pathMap_apply] with ω hωB hωBc
  ext t
  simp only [Function.comp_apply, smul_apply, smul_eq_mul,
    ContinuousMap.comp_apply, ContinuousMap.coe_mulLeft, hωBc t, hωB (c * t), Bc]
  rw [← mul_assoc, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, one_mul]

end PathLaw

/-! ### Dyadic sub-power decay and half-line independence at `H = 1 / 2` -/

section DyadicDecayAndHalf

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω}

/-- **Dyadic sub-power decay on the positive half-line**: for any `0 < H`,
`B (2 ^ n) ω / (2 ^ n) ^ (2 * H) → 0` as `n → ∞` for `P`-almost every `ω`. -/
theorem ae_tendsto_div_two_pow_rpow (hB : IsTwoSidedFBM H B P) (hH : 0 < H) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ B ((2 : ℝ) ^ n) ω / ((2 : ℝ) ^ n) ^ (2 * H)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hrate_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * H)) := Real.rpow_nonneg zero_le_two _
  have hrate_lt : (2 : ℝ) ^ (-(2 * H)) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by positivity))
  have hstep (k : ℕ) :
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        |B ((2 : ℝ) ^ n) ω / ((2 : ℝ) ^ n) ^ (2 * H)| < 1 / ((k : ℝ) + 1) := by
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let s (n : ℕ) : Set Ω := {ω | ε ≤ |B ((2 : ℝ) ^ n) ω / ((2 : ℝ) ^ n) ^ (2 * H)|}
    have hs_le (n : ℕ) :
        P (s n) ≤ ENNReal.ofReal ((ε ^ 2)⁻¹ * ((2 : ℝ) ^ (-(2 * H))) ^ n) := by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hd_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (2 * H) := Real.rpow_pos_of_pos h2n_pos _
      have hset : s n = {ω | ε * ((2 : ℝ) ^ n) ^ (2 * H) ≤
          |B ((2 : ℝ) ^ n) ω - P[B ((2 : ℝ) ^ n)]|} := by
        ext ω
        simp only [s, mem_ofPred_eq, hB.integral_eval ((2 : ℝ) ^ n), sub_zero,
          abs_div, abs_of_pos hd_pos, le_div_iff₀ hd_pos]
      rw [hset]
      refine (meas_ge_le_variance_div_sq
        (hB.isGaussianProcess.hasGaussianLaw_eval ((2 : ℝ) ^ n)).memLp_two
        (mul_pos hε hd_pos)).trans (le_of_eq ?_)
      congr 1
      rw [hB.variance_eval hH.ne' ((2 : ℝ) ^ n), abs_of_pos h2n_pos]
      have hpow : (((2 : ℝ) ^ n) ^ (2 * H))⁻¹ = ((2 : ℝ) ^ (-(2 * H))) ^ n := by
        rw [← Real.rpow_neg h2n_pos.le, ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_mul zero_le_two, mul_comm (n : ℝ) (-(2 * H)),
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      rw [← hpow]
      field_simp [hε.ne', hd_pos.ne']
    have hsumm : Summable fun n : ℕ ↦ (ε ^ 2)⁻¹ * ((2 : ℝ) ^ (-(2 * H))) ^ n :=
      (summable_geometric_of_lt_one hrate_nonneg hrate_lt).mul_left (ε ^ 2)⁻¹
    have htsum_ne_top : (∑' n : ℕ, P (s n)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
    exact hω.mono fun n hn ↦ not_le.mp hn
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hN n hn).trans hk

/-- **Dyadic sub-power decay on the negative half-line**: for any `0 < H`,
`B (-(2 ^ n)) ω / (2 ^ n) ^ (2 * H) → 0` as `n → ∞` for `P`-almost every `ω`. -/
theorem ae_tendsto_neg_div_two_pow_rpow (hB : IsTwoSidedFBM H B P) (hH : 0 < H) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ B (-((2 : ℝ) ^ n)) ω / ((2 : ℝ) ^ n) ^ (2 * H)) atTop (𝓝 0) :=
  hB.isTwoSidedFBM_neg.ae_tendsto_div_two_pow_rpow hH

/-- **Unbounded negative excursion below super-Gaussian power drifts on both half-lines**: for
`0 < H`, `a > 0`, and any `b : ℝ`, almost every sample path satisfies that
`b * B t ω - a * |t| ^ (2 * H)` attains arbitrarily negative values on both `[0, ∞)` and
`(-∞, 0]`. -/
theorem ae_forall_exists_sub_rpow_lt (hB : IsTwoSidedFBM H B P) (hH : 0 < H)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᵐ ω ∂P, ∀ M : ℝ,
      (∃ t ≥ 0, b * B t ω - a * |t| ^ (2 * H) < -M) ∧
        (∃ t ≤ 0, b * B t ω - a * |t| ^ (2 * H) < -M) := by
  have h1lt : (1 : ℝ) < (2 : ℝ) ^ (2 * H) := Real.one_lt_rpow one_lt_two (by positivity)
  have htend_pow : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n) ^ (2 * H)) atTop atTop := by
    have heq : (fun n : ℕ ↦ ((2 : ℝ) ^ n) ^ (2 * H)) = fun n : ℕ ↦ ((2 : ℝ) ^ (2 * H)) ^ n :=
      funext fun n ↦ by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
          mul_comm (n : ℝ) (2 * H), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    rw [heq]
    exact tendsto_pow_atTop_atTop_of_one_lt h1lt
  have haux : ∀ (f : ℕ → ℝ),
      Tendsto (fun n : ℕ ↦ f n / ((2 : ℝ) ^ n) ^ (2 * H)) atTop (𝓝 0) →
      ∀ M : ℝ, ∃ n : ℕ, b * f n - a * ((2 : ℝ) ^ n) ^ (2 * H) < -M := by
    intro f hf M
    have hlim : Tendsto (fun n : ℕ ↦ b * (f n / ((2 : ℝ) ^ n) ^ (2 * H)) - a) atTop (𝓝 (-a)) := by
      simpa using (hf.const_mul b).sub_const a
    have hev1 : ∀ᶠ n in atTop, b * (f n / ((2 : ℝ) ^ n) ^ (2 * H)) - a < -(a / 2) :=
      hlim.eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ n in atTop, (max 0 M + 1) / (a / 2) < ((2 : ℝ) ^ n) ^ (2 * H) :=
      htend_pow.eventually (eventually_gt_atTop _)
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    refine ⟨n, ?_⟩
    have hd_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (2 * H) := by positivity
    have hfactor : b * f n - a * ((2 : ℝ) ^ n) ^ (2 * H) =
        ((2 : ℝ) ^ n) ^ (2 * H) * (b * (f n / ((2 : ℝ) ^ n) ^ (2 * H)) - a) := by
      field_simp [hd_pos.ne']
    rw [hfactor]
    have hmul1 : ((2 : ℝ) ^ n) ^ (2 * H) * (b * (f n / ((2 : ℝ) ^ n) ^ (2 * H)) - a) <
        ((2 : ℝ) ^ n) ^ (2 * H) * (-(a / 2)) := mul_lt_mul_of_pos_left hn1 hd_pos
    have hmul2 : max 0 M + 1 < ((2 : ℝ) ^ n) ^ (2 * H) * (a / 2) :=
      (div_lt_iff₀ (half_pos ha)).mp hn2
    have hMle : M ≤ max 0 M := le_max_right 0 M
    linarith
  filter_upwards [hB.ae_tendsto_div_two_pow_rpow hH,
    hB.ae_tendsto_neg_div_two_pow_rpow hH] with ω hpos hneg M
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn⟩ := haux (fun n ↦ B ((2 : ℝ) ^ n) ω) hpos M
    refine ⟨(2 : ℝ) ^ n, by positivity, ?_⟩
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
  · obtain ⟨n, hn⟩ := haux (fun n ↦ B (-((2 : ℝ) ^ n)) ω) hneg M
    refine ⟨-((2 : ℝ) ^ n), by linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n], ?_⟩
    rwa [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]

/-- **Independence of positive and negative halves at `H = 1 / 2`**: for a two-sided Brownian
motion (`IsTwoSidedFBM (1 / 2) B P`), the positive half-line process `s ↦ B s` and the reflected
negative half-line process `s ↦ B (-s)` (`s : ℝ≥0`) are independent under `P`. -/
theorem indepFun_pos_neg_of_half (hB : IsTwoSidedFBM (1 / 2) B P) :
    IndepFun (fun ω (s : ℝ≥0) ↦ B (s : ℝ) ω) (fun ω (s : ℝ≥0) ↦ B (-(s : ℝ)) ω) P := by
  have hjoint : IsGaussianProcess
      (Sum.elim (fun (s : ℝ≥0) ω ↦ B (s : ℝ) ω) (fun (s : ℝ≥0) ω ↦ B (-(s : ℝ)) ω)) P := by
    have heq : Sum.elim (fun (s : ℝ≥0) ω ↦ B (s : ℝ) ω) (fun (s : ℝ≥0) ω ↦ B (-(s : ℝ)) ω) =
        B ∘ Sum.elim (fun s : ℝ≥0 ↦ (s : ℝ)) (fun s : ℝ≥0 ↦ -(s : ℝ)) := by
      ext (s | s) ω <;> rfl
    rw [heq]
    exact hB.isGaussianProcess.comp_right _
  refine hjoint.indepFun_of_covariance_eq_zero (fun s ↦ hB.aemeasurable s)
    (fun t ↦ hB.aemeasurable (-(t : ℝ))) fun s t ↦ ?_
  rw [hB.covariance_eval (s : ℝ) (-(t : ℝ)), twoSidedFbmCov_half]
  split_ifs with hst
  · have hmul0 : (s : ℝ) * (t : ℝ) = 0 :=
      le_antisymm (by linarith [hst]) (mul_nonneg s.coe_nonneg t.coe_nonneg)
    rcases mul_eq_zero.mp hmul0 with hs0 | ht0
    · rw [hs0, abs_zero, min_eq_left (abs_nonneg _)]
    · rw [ht0, neg_zero, abs_zero, min_eq_right (abs_nonneg _)]
  · rfl

/-- At `H = 1 / 2`, the positive half-line restriction `(s : ℝ≥0) ↦ B s` is a standard real
Brownian motion (`IsBrownianReal`). -/
theorem isBrownianReal_pos_of_half (hB : IsTwoSidedFBM (1 / 2) B P) :
    IsBrownianReal (fun s : ℝ≥0 ↦ B (s : ℝ)) P :=
  isBrownianReal_iff_isFractionalBrownianMotion_half.mpr hB.isFractionalBrownianMotion_nnreal

/-- At `H = 1 / 2`, the reflected negative half-line restriction `(s : ℝ≥0) ↦ B (-s)` is a
standard real Brownian motion (`IsBrownianReal`). -/
theorem isBrownianReal_neg_of_half (hB : IsTwoSidedFBM (1 / 2) B P) :
    IsBrownianReal (fun s : ℝ≥0 ↦ B (-(s : ℝ))) P :=
  hB.isTwoSidedFBM_neg.isBrownianReal_pos_of_half

end DyadicDecayAndHalf

end IsTwoSidedFBM

/-! ### Canonical existence and non-vacuity witness -/

section CanonicalTwoSidedFbmExistence

/-- **Existence of everywhere-continuous two-sided fractional Brownian motion**: for every Hurst
exponent `0 < H ≤ 1`, there exists an everywhere-continuous two-sided fractional Brownian motion
`B : ℝ → (ℝ → ℝ) → ℝ` on the canonical path space
`(ℝ → ℝ, gaussianProcessLaw 0 (twoSidedFbmCov H) _)`. -/
theorem exists_continuous_isTwoSidedFBM {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ∃ B : ℝ → (ℝ → ℝ) → ℝ,
      IsTwoSidedFBM H B
        (gaussianProcessLaw 0 (twoSidedFbmCov H) (isCovarianceKernel_twoSidedFbmCov hH0 hH1)) ∧
      (∀ ω, Continuous (B · ω)) := by
  have hbound : ∃ (C ε : ℝ), 0 < C ∧ 0 < ε ∧
      ∀ s t : ℝ, twoSidedFbmCov H s s + twoSidedFbmCov H t t - 2 * twoSidedFbmCov H s t ≤
        C * |s - t| ^ ε := by
    refine ⟨1, 2 * H, zero_lt_one, by positivity, fun s t ↦ le_of_eq ?_⟩
    rw [twoSidedFbmCov_self hH0.ne' s, twoSidedFbmCov_self hH0.ne' t, twoSidedFbmCov_apply,
      one_mul, abs_sub_comm s t]
    ring
  obtain ⟨B, hgp, hmean, hcov, hcont⟩ :=
    exists_continuous_gaussianProcess_of_cov_bound
      (isCovarianceKernel_twoSidedFbmCov hH0 hH1) hbound
  exact ⟨B, ⟨hgp, hmean, hcov, .of_forall hcont⟩, hcont⟩

/-- **Non-tautology witness**: for any nonzero Hurst parameter `H ≠ 0` and any measure `P` on a
measurable space `Ω` (in particular on `ℝ → ℝ`), the identically zero process is not a two-sided
fractional Brownian motion because `Var[0; P] = 0 ≠ 1 = twoSidedFbmCov H 1 1`. -/
theorem not_isTwoSidedFBM_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {H : ℝ} (hH : H ≠ 0)
    (P : Measure Ω) :
    ¬ IsTwoSidedFBM H (fun _ _ ↦ (0 : ℝ)) P := fun hB ↦ by
  have hvar := hB.variance_eval hH 1
  change Var[(0 : Ω → ℝ); P] = |(1 : ℝ)| ^ (2 * H) at hvar
  rw [variance_zero, abs_one, Real.one_rpow] at hvar
  exact zero_ne_one hvar

end CanonicalTwoSidedFbmExistence

end ProbabilityTheory
