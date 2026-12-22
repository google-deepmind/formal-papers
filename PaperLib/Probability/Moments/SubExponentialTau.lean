module

public import PaperLib.Probability.Moments.OrliczCondExp
public import PaperLib.Probability.Moments.SubPhiSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Probability.Concentration.SubWeibullBernstein
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Exponential Orlicz Equivalences and $\tau_{\varphi_1}$-Sub-Exponential Norms

Reusable theory extending `PaperLib.Probability.Moments.OrliczPsiNorm`,
`PaperLib.Probability.Moments.OrliczCondExp`, and
`PaperLib.Probability.Moments.SubPhiSpace`:

1. **Gaussian bilateral tail bound**: `(gaussianReal 0 1).real {x | t ≤ |x|} ≤ exp (-t ^ 2 / 2)`.
2. **Exponential-Orlicz / tail / $L^\alpha$ equivalence**: characterization of `MemOrliczPsi p X μ`
   (`p > 0`) via finite exponential moments `∫ exp (|X / K| ^ p) ≤ 2`, $p$-sub-exponential tails
   `μ.real {t ≤ |X|} ≤ 2 * exp (-(t / L) ^ p)`, and Gamma-type moment growth
   `∫ |X| ^ α ≤ 2 * M ^ α * Γ(α / p + 1)`, with sharp tail-to-Orlicz factor `3 ^ (1 / p)` and
   power homogeneity `psiOrliczNorm r (|X| ^ p) μ = (psiOrliczNorm (p * r) X μ) ^ p`.
3. **Huber functions and convex duality**: `phiInfty`, `phiOne`, monotonicity, continuity,
   convexity, quadratic-linear lower bound `(1 / 2) * min (t ^ 2) |t| ≤ phiOne t`, and exact
   Fenchel–Legendre duality `TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) phiInfty t = phiOne t`.
4. **The $\tau_{\varphi_1}$ norm and equivalence with `‖·‖_{\psi_1}`**: `HasTauPhiOne`,
   `eTauPhiOneNorm`, `tauPhiOneNorm`, `MemTauPhiOne`, bridge `eTauPhiOneNorm = subPhiENorm
   subgaussianGen 1`, centering property, triangle inequality, Pythagoras inequality for independent
   sums, equivalence bounds `tauPhiOneNorm X μ ≤ √2 * psiOrliczNorm 1 X μ` (`tauPhiOneConst`) and
   `eOrliczPsiNorm 1 X μ ≤ 5 * eTauPhiOneNorm X μ`, plus variance bound `∫ X^2 ≤ (τ_{φ_1}(X))^2`.
5. **Sub-exponential Bernstein average bound & witnesses**:
   `iIndepFun.measureReal_abs_mean_sub_ge_le_phiOne`, its `min`-form corollary, Rademacher
   exactness (`tauPhiOneNorm id rademacherMeasure = 1`), and non-centered / Pareto witnesses.

## Main declarations

* `ProbabilityTheory.gaussianReal_zero_one_abs_ge_le`,
  `ProbabilityTheory.eOrliczPsiNorm_le_coe_iff_integral_exp_le_two`,
  `ProbabilityTheory.rpow_moments_le_gamma_of_tail`,
  `ProbabilityTheory.eOrliczPsiNorm_le_rpow_three_mul_of_rpow_moments`,
  `ProbabilityTheory.psiOrliczNorm_le_rpow_three_mul_of_tail`,
  `ProbabilityTheory.memOrliczPsi_iff_tail_iff_rpow_moments`.
* `ProbabilityTheory.eOrliczPsiNorm_rpow_abs`, `ProbabilityTheory.memOrliczPsi_rpow_abs_iff`,
  `ProbabilityTheory.psiOrliczNorm_rpow_abs`.
* `ProbabilityTheory.phiInfty`, `ProbabilityTheory.phiOne`,
  `ProbabilityTheory.fenchelConjugate_phiInfty_eq_phiOne`,
  `ProbabilityTheory.one_half_min_sq_self_le_phiOne`, `ProbabilityTheory.convexOn_phiOne`.
* `ProbabilityTheory.HasTauPhiOne`, `ProbabilityTheory.eTauPhiOneNorm`,
  `ProbabilityTheory.tauPhiOneNorm`, `ProbabilityTheory.MemTauPhiOne`,
  `ProbabilityTheory.eTauPhiOneNorm_eq_subPhiENorm`,
  `ProbabilityTheory.tauPhiOneNorm_sum_sq_le`, `ProbabilityTheory.tauPhiOneNorm_sum_le_sqrt`,
  `ProbabilityTheory.integral_eq_zero_of_memTauPhiOne`.
* `ProbabilityTheory.tauPhiOneConst`, `ProbabilityTheory.tauPhiOneNorm_le_mul_psiOrliczNorm`,
  `ProbabilityTheory.eOrliczPsiNorm_one_le_five_mul_eTauPhiOneNorm`,
  `ProbabilityTheory.psiOrliczNorm_one_le_five_mul_tauPhiOneNorm`,
  `ProbabilityTheory.memTauPhiOne_iff_memOrliczPsi_one_and_integral_eq_zero`,
  `ProbabilityTheory.integral_sq_le_sq_tauPhiOneNorm`.
* `ProbabilityTheory.iIndepFun.measureReal_abs_mean_sub_ge_le_phiOne`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_mean_sub_ge_le_min`,
  `ProbabilityTheory.tauPhiOneNorm_id_rademacherMeasure`,
  `ProbabilityTheory.not_memTauPhiOne_const_one`,
  `ProbabilityTheory.not_memTauPhiOne_id_paretoMeasure`,
  `ProbabilityTheory.exists_nontrivial_memTauPhiOne_witness`,
  `ProbabilityTheory.exists_nontrivial_not_memTauPhiOne_witness`.

## References

* Krzysztof Zajkowski, *Concentration of norms of random vectors with independent
  $p$-sub-exponential coordinates*, arXiv:1909.06776 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Gaussian bilateral tail and $\psi_p$ moment-tail equivalence -/

section OrliczEquivalence

/-- **Bilateral Chernoff tail bound for the standard Gaussian**: for $t \ge 0$,
$(gaussianReal\,0\,1)_{\mathbb{R}}(\{x : |x| \ge t\}) \le \exp(-t^2 / 2)$. -/
theorem gaussianReal_zero_one_abs_ge_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | t ≤ |x|} ≤ Real.exp (-t ^ 2 / 2) := by
  have hQ : gaussianQ t ≤ (1 / 2) * Real.exp (-t ^ 2 / 2) :=
    gaussianQ_le_half_mul_exp_neg_sq_div_two ht
  have hnoAtom : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hci : (gaussianReal 0 1) (Set.Ici t) = (gaussianReal 0 1) (Set.Ioi t) := by
    have hss : Set.Ici t = Set.Ioi t ∪ ({t} : Set ℝ) := by
      ext x; simp [le_iff_lt_or_eq, or_comm]
    rw [hss, measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl))
      (measurableSet_singleton t), hnoAtom.measure_singleton t, add_zero]
  have hIic : (gaussianReal 0 1).real (Set.Iic (-t)) = (gaussianReal 0 1).real (Set.Ioi t) := by
    have hsym : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 :=
      IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp [integral_id_gaussianReal])
    have hmeas : (gaussianReal 0 1) (Set.Iic (-t)) = (gaussianReal 0 1) (Set.Ici t) := by
      conv_lhs => rw [← hsym, Measure.map_apply measurable_neg measurableSet_Iic]
      congr 1; ext x; simp
    simp [measureReal_def, hmeas, hci]
  have hsub : {x : ℝ | t ≤ |x|} = Set.Iic (-t) ∪ Set.Ici t := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs, le_neg]
    tauto
  have hciReal : (gaussianReal 0 1).real (Set.Ici t) = (gaussianReal 0 1).real (Set.Ioi t) := by
    simp [measureReal_def, hci]
  have hunion : (gaussianReal 0 1).real {x : ℝ | t ≤ |x|} ≤
      (gaussianReal 0 1).real (Set.Iic (-t)) + (gaussianReal 0 1).real (Set.Ici t) := by
    rw [hsub]; exact measureReal_union_le _ _
  rw [hIic, hciReal, ← gaussianQ_eq_measureReal_Ioi] at hunion
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {p K L M : ℝ}

/-- On a probability space, for `p > 0`, `K > 0`, and a.e.-strongly-measurable `X`,
`eOrliczPsiNorm p X μ ≤ ENNReal.ofReal K` holds iff `exp (|X / K| ^ p)` is integrable and has
expectation at most `2`. -/
theorem eOrliczPsiNorm_le_coe_iff_integral_exp_le_two [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hK : 0 < K) :
    eOrliczPsiNorm p X μ ≤ ENNReal.ofReal K ↔
      Integrable (fun ω ↦ Real.exp (|X ω / K| ^ p)) μ ∧
        ∫ ω, Real.exp (|X ω / K| ^ p) ∂μ ≤ 2 := by
  set k : ℝ≥0 := ⟨K, hK.le⟩
  have hkpos : 0 < k := NNReal.coe_pos.mp hK
  have hdiv : ∀ ω, |X ω / K| ^ p = (|X ω| / (k : ℝ)) ^ p := fun ω ↦ by
    rw [abs_div, abs_of_pos hK]; rfl
  have hmeas_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (|X ω / K| ^ p)) μ :=
    (((hX.norm.aemeasurable.div_const K).congr
      (ae_of_all _ fun ω ↦ by simp [abs_div, abs_of_pos hK])).pow_const p).exp.aestronglyMeasurable
  have heq : ∀ ω, ENNReal.ofReal (psiOrlicz p (|X ω| / (k : ℝ))) + 1 =
      ENNReal.ofReal (Real.exp (|X ω / K| ^ p)) := fun ω ↦ by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
      (psiOrlicz_nonneg p (div_nonneg (abs_nonneg _) k.coe_nonneg)) zero_le_one,
      psiOrlicz_def, ← hdiv ω, sub_add_cancel]
  have hlint : ∫⁻ ω, ENNReal.ofReal (psiOrlicz p (|X ω| / (k : ℝ))) ∂μ + 1 =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω / K| ^ p)) ∂μ := by
    rw [← measure_univ (μ := μ), ← one_mul (μ Set.univ), ← lintegral_const (1 : ℝ≥0∞)]
    simp_rw [← heq]
    exact (lintegral_add_right _ measurable_const).symm
  have hof : ENNReal.ofReal K = (k : ℝ≥0∞) := by
    rw [show K = (k : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
  rw [hof, eOrliczPsiNorm_le_coe_iff hp hX hkpos]
  refine ⟨fun hle ↦ ?_, fun ⟨hint, hle⟩ ↦ ?_⟩
  · have hlexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω / K| ^ p)) ∂μ ≤ 2 := by
      rw [← hlint]
      exact (add_le_add hle le_rfl).trans_eq one_add_one_eq_two
    have hint : Integrable (fun ω ↦ Real.exp (|X ω / K| ^ p)) μ :=
      ⟨hmeas_exp, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
        (Real.exp_pos _).le)).mpr (hlexp.trans_lt ENNReal.ofNat_lt_top)⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hmeas_exp]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hlexp)
  · have hlexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω / K| ^ p)) ∂μ ≤ 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_ofNat (n := 2))
    have hadd : ∫⁻ ω, ENNReal.ofReal (psiOrlicz p (|X ω| / (k : ℝ))) ∂μ + 1 ≤ 1 + 1 := by
      simpa only [hlint, one_add_one_eq_two] using hlexp
    exact ENNReal.le_of_add_le_add_right ENNReal.one_ne_top hadd

/-- For `p > 0` and a.e.-strongly-measurable `X ∈ L^{ψ_p}(μ)` with positive norm,
`exp (|X / psiOrliczNorm p X μ| ^ p)` is integrable with expectation at most `2`. -/
theorem integrable_exp_rpow_div_psiOrliczNorm_and_integral_le_two [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hmem : MemOrliczPsi p X μ)
    (hpos : 0 < psiOrliczNorm p X μ) :
    Integrable (fun ω ↦ Real.exp (|X ω / psiOrliczNorm p X μ| ^ p)) μ ∧
      ∫ ω, Real.exp (|X ω / psiOrliczNorm p X μ| ^ p) ∂μ ≤ 2 := by
  refine (eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX hp hpos).mp ?_
  rw [psiOrliczNorm_def, ENNReal.ofReal_toReal hmem]

/-- Characterization of `MemOrliczPsi p X μ` via existence of `K > 0` with
`∫ exp (|X / K| ^ p) ≤ 2`. -/
theorem memOrliczPsi_iff_exists_integral_exp_rpow_div_le_two [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) :
    MemOrliczPsi p X μ ↔
      ∃ K : ℝ, 0 < K ∧ Integrable (fun ω ↦ Real.exp (|X ω / K| ^ p)) μ ∧
        ∫ ω, Real.exp (|X ω / K| ^ p) ∂μ ≤ 2 := by
  refine ⟨fun hmem ↦ ?_, fun ⟨K, hK, hint, hle⟩ ↦ ?_⟩
  · set K : ℝ := max (psiOrliczNorm p X μ) 1
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hnorm : eOrliczPsiNorm p X μ ≤ ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_toReal hmem, ← psiOrliczNorm_def]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact ⟨K, hK, (eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX hp hK).mp hnorm⟩
  · rw [memOrliczPsi_iff_lt_top]
    exact ((eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX hp hK).mpr ⟨hint, hle⟩).trans_lt
      ENNReal.ofReal_lt_top

/-- From a $p$-sub-exponential tail `μ.real {t ≤ |X|} ≤ 2 * exp (-(t / L) ^ p)` (`L > 0, p > 0`),
every positive real moment `|X| ^ α` is integrable and bounded by `2 * L ^ α * Γ(α / p + 1)`. -/
theorem rpow_moments_le_gamma_of_tail (hX : AEMeasurable X μ) (hp : 0 < p) (hL : 0 < L)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t / L) ^ p))
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) :
    Integrable (fun ω ↦ |X ω| ^ α) μ ∧
      ∫ ω, |X ω| ^ α ∂μ ≤ 2 * L ^ α * Real.Gamma (α / p + 1) := by
  have hsw : HasSubWeibullTail X μ 2 L p :=
    (hasSubWeibullTail_iff_measureReal).mpr ⟨two_pos, hL, hp, htail⟩
  exact ⟨hsw.integrable_abs_rpow hX hα, hsw.integral_abs_rpow_le hX hα⟩

private lemma integral_exp_rpow_le_two_of_lintegral_term
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    {p c B r : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hBr : B * r ≤ 1 - r)
    (hterm_bd : ∀ k : ℕ, k ≠ 0 →
      ∫⁻ ω, ENNReal.ofReal ((|X ω / c| ^ p) ^ k / (Nat.factorial k : ℝ)) ∂μ ≤
        ENNReal.ofReal (B * r ^ k)) :
    Integrable (fun ω ↦ Real.exp (|X ω / c| ^ p)) μ ∧
      ∫ ω, Real.exp (|X ω / c| ^ p) ∂μ ≤ 2 := by
  have hsum_eq : ∀ ω, ENNReal.ofReal (Real.exp (|X ω / c| ^ p)) =
      ∑' k : ℕ, ENNReal.ofReal ((|X ω / c| ^ p) ^ k / (Nat.factorial k : ℝ)) := fun ω ↦ by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
    dsimp only
    exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (Real.summable_pow_div_factorial (|X ω / c| ^ p))
  have hterm_meas : ∀ k : ℕ, AEMeasurable
      (fun ω ↦ ENNReal.ofReal ((|X ω / c| ^ p) ^ k / (Nat.factorial k : ℝ))) μ := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable <|
      ((((hX.norm.aemeasurable.div_const c).congr (ae_of_all _ fun ω ↦ by
        simp [abs_div, abs_of_pos hc])).pow_const p).pow_const k).div_const _
  have hlint_term : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((|X ω / c| ^ p) ^ k / (Nat.factorial k : ℝ)) ∂μ ≤
        ENNReal.ofReal (if k = 0 then 1 else B * r ^ k) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [measure_univ]
    · rw [ite_eq_right hk]
      exact hterm_bd k hk
  have htail_summ : Summable (fun k : ℕ ↦ (B * r) * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (B * r)
  have hf_summ : Summable (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else B * r ^ k) := by
    rw [← summable_nat_add_iff 1]
    exact htail_summ.congr fun k ↦ by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ', mul_assoc]
  have hsum_real : (∑' k : ℕ, if k = 0 then (1 : ℝ) else B * r ^ k) ≤ 2 := by
    rw [hf_summ.tsum_eq_zero_add]
    have htail_eq : (∑' k : ℕ, if k + 1 = 0 then (1 : ℝ) else B * r ^ (k + 1)) =
        ∑' k : ℕ, (B * r) * r ^ k := tsum_congr fun k ↦ by
      simp [pow_succ', mul_assoc]
    have hgeom : (∑' k : ℕ, (B * r) * r ^ k) = (B * r) * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have hfrac : (B * r) * (1 - r)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (sub_pos.mpr hr1)]
      exact hBr
    simp only [ite_true]
    linarith [htail_eq, hgeom]
  have hlexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω / c| ^ p)) ∂μ ≤ 2 := by
    simp_rw [hsum_eq]
    rw [lintegral_tsum hterm_meas]
    calc ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal ((|X ω / c| ^ p) ^ k / (Nat.factorial k : ℝ)) ∂μ
        ≤ ∑' k : ℕ, ENNReal.ofReal (if k = 0 then (1 : ℝ) else B * r ^ k) :=
          tsum_le_tsum hlint_term
      _ = ENNReal.ofReal (∑' k : ℕ, if k = 0 then (1 : ℝ) else B * r ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity) hf_summ).symm
      _ ≤ 2 := by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hsum_real
  have hmeas_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (|X ω / c| ^ p)) μ :=
    (((hX.norm.aemeasurable.div_const c).congr
      (ae_of_all _ fun ω ↦ by simp [abs_div, abs_of_pos hc])).pow_const p).exp.aestronglyMeasurable
  refine ⟨⟨hmeas_exp, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
    (Real.exp_pos _).le)).mpr (hlexp.trans_lt ENNReal.ofNat_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hmeas_exp]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hlexp)

/-- Sharp transfer from Gamma-type $L^\alpha$ moment bounds to `eOrliczPsiNorm`:
if `∫ |X| ^ α ≤ 2 * M ^ α * Γ(α / p + 1)` for all `α > 0`, then
`eOrliczPsiNorm p X μ ≤ ENNReal.ofReal (3 ^ (1 / p) * M)`. -/
theorem eOrliczPsiNorm_le_rpow_three_mul_of_rpow_moments [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hM : 0 < M)
    (hmom : ∀ α : ℝ, 0 < α → Integrable (fun ω ↦ |X ω| ^ α) μ ∧
      ∫ ω, |X ω| ^ α ∂μ ≤ 2 * M ^ α * Real.Gamma (α / p + 1)) :
    eOrliczPsiNorm p X μ ≤ ENNReal.ofReal (3 ^ (1 / p) * M) := by
  set K : ℝ := 3 ^ (1 / p) * M
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hM
  rw [eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX hp hK]
  have hKp : K ^ p = 3 * M ^ p := by
    rw [mul_rpow (rpow_nonneg (by norm_num) _) hM.le, ← rpow_mul (by norm_num),
      one_div_mul_cancel hp.ne', rpow_one]
  refine integral_exp_rpow_le_two_of_lintegral_term (B := 2) (r := 1 / 3) hX hK
    zero_le_two (by norm_num) (by norm_num) (by norm_num) fun k hk ↦ ?_
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hα : 0 < (k : ℝ) * p := mul_pos hkpos hp
  have hfac : (Nat.factorial k : ℝ) = Real.Gamma ((k : ℝ) + 1) := by
    simpa [add_comm] using (Real.Gamma_nat_eq_factorial k).symm
  have hpt : ∀ ω, (|X ω / K| ^ p) ^ k / (Nat.factorial k : ℝ) =
      ((3 : ℝ) ^ k * (Nat.factorial k : ℝ) * M ^ ((k : ℝ) * p))⁻¹ *
        |X ω| ^ ((k : ℝ) * p) := fun ω ↦ by
    have h1 : (|X ω / K| ^ p) ^ k = |X ω| ^ ((k : ℝ) * p) / (K ^ p) ^ k := by
      rw [abs_div, abs_of_pos hK, Real.div_rpow (abs_nonneg _) hK.le, div_pow,
        ← Real.rpow_natCast (|X ω| ^ p) k, ← Real.rpow_mul (abs_nonneg _), mul_comm p k]
    rw [h1, hKp, mul_pow, show (M ^ p) ^ k = M ^ ((k : ℝ) * p) by
      rw [← Real.rpow_natCast (M ^ p), ← Real.rpow_mul hM.le, mul_comm p]]
    ring
  have hden_pos : 0 < (3 : ℝ) ^ k * (Nat.factorial k : ℝ) * M ^ ((k : ℝ) * p) := by positivity
  simp_rw [hpt]
  have hint_α := (hmom ((k : ℝ) * p) hα).1
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_α.const_mul _)
      (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbd := (hmom ((k : ℝ) * p) hα).2
  rw [show ((k : ℝ) * p) / p + 1 = (k : ℝ) + 1 by field_simp [hp.ne'], ← hfac] at hbd
  have hMpos : M ^ ((k : ℝ) * p) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
  have hFpos : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc ((3 : ℝ) ^ k * (Nat.factorial k : ℝ) * M ^ ((k : ℝ) * p))⁻¹ *
        ∫ ω, |X ω| ^ ((k : ℝ) * p) ∂μ
      ≤ ((3 : ℝ) ^ k * (Nat.factorial k : ℝ) * M ^ ((k : ℝ) * p))⁻¹ *
          (2 * M ^ ((k : ℝ) * p) * (Nat.factorial k : ℝ)) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hden_pos.le)
    _ = 2 * ((3 : ℝ) ^ k)⁻¹ := by field_simp [hMpos, hFpos]
    _ = 2 * (1 / 3 : ℝ) ^ k := by rw [one_div, inv_pow]

/-- Sharp tail-to-Orlicz bound (extending `PaperLib.Probability.Moments.OrliczPsiNorm`):
if `μ.real {t ≤ |X|} ≤ 2 * exp (-(t / L) ^ p)` for all `t ≥ 0` (`p > 0, L > 0`), then
`eOrliczPsiNorm p X μ ≤ ENNReal.ofReal (3 ^ (1 / p) * L)`. -/
theorem eOrliczPsiNorm_le_rpow_three_mul_of_tail [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hL : 0 < L)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t / L) ^ p)) :
    eOrliczPsiNorm p X μ ≤ ENNReal.ofReal (3 ^ (1 / p) * L) :=
  eOrliczPsiNorm_le_rpow_three_mul_of_rpow_moments hX hp hL
    fun _ hα ↦ rpow_moments_le_gamma_of_tail hX.aemeasurable hp hL htail hα

/-- Membership in $L^{\psi_p}(\mu)$ from a $2 \exp(-(t/L)^p)$ tail bound. -/
theorem memOrliczPsi_of_tail_rpow [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hL : 0 < L)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t / L) ^ p)) :
    MemOrliczPsi p X μ :=
  memOrliczPsi_iff_lt_top.mpr
    ((eOrliczPsiNorm_le_rpow_three_mul_of_tail hX hp hL htail).trans_lt ENNReal.ofReal_lt_top)

/-- Sharp real-valued Orlicz bound `psiOrliczNorm p X μ ≤ 3 ^ (1 / p) * L` from a
`2 * exp (-(t / L) ^ p)` tail bound. -/
theorem psiOrliczNorm_le_rpow_three_mul_of_tail [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hL : 0 < L)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t / L) ^ p)) :
    psiOrliczNorm p X μ ≤ 3 ^ (1 / p) * L := by
  rw [psiOrliczNorm_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hL.le)
    (eOrliczPsiNorm_le_rpow_three_mul_of_tail hX hp hL htail)

/-- **Three-way characterization of $p$-sub-exponential random variables (`p > 0`)**:
existence of `K > 0` with `∫ exp (|X / K| ^ p) ≤ 2`, existence of `L > 0` with tail
`μ.real {t ≤ |X|} ≤ 2 * exp (-(t / L) ^ p)`, and existence of `M > 0` with Gamma-type moment
growth `∫ |X| ^ α ≤ 2 * M ^ α * Γ(α / p + 1)` are equivalent. -/
theorem memOrliczPsi_iff_tail_iff_rpow_moments [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hp : 0 < p) :
    List.TFAE [
      ∃ K : ℝ, 0 < K ∧ Integrable (fun ω ↦ Real.exp (|X ω / K| ^ p)) μ ∧
        ∫ ω, Real.exp (|X ω / K| ^ p) ∂μ ≤ 2,
      ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 ≤ t → μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t / L) ^ p),
      ∃ M : ℝ, 0 < M ∧ ∀ α : ℝ, 0 < α → Integrable (fun ω ↦ |X ω| ^ α) μ ∧
        ∫ ω, |X ω| ^ α ∂μ ≤ 2 * M ^ α * Real.Gamma (α / p + 1)
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨K, hK, hint, hle⟩
    have hmem : MemOrliczPsi p X μ :=
      (memOrliczPsi_iff_exists_integral_exp_rpow_div_le_two hX hp).mpr ⟨K, hK, hint, hle⟩
    refine ⟨K, hK, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le (psiOrliczNorm_nonneg p X μ) with hzero | hpos
    · by_cases ht0 : t = 0
      · subst ht0
        have hexp0 : 2 * Real.exp (-(0 / K) ^ p) = 2 := by simp [hp.ne']
        have hμ1 : μ.real Set.univ = 1 := by simp [measureReal_def]
        linarith [measureReal_mono (μ := μ) (Set.subset_univ {ω | 0 ≤ |X ω|})]
      · have h0 := measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero hp hX hmem hzero.symm
          (lt_of_le_of_ne ht (Ne.symm ht0))
        rw [h0]; positivity
    · have hnorm_le : psiOrliczNorm p X μ ≤ K := by
        rw [psiOrliczNorm_def]
        exact ENNReal.toReal_le_of_le_ofReal hK.le
          ((eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX hp hK).mpr ⟨hint, hle⟩)
      refine (measureReal_abs_ge_le_of_memOrliczPsi hp hX hmem hpos ht).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
      exact Real.rpow_le_rpow (div_nonneg ht hK.le) (div_le_div_of_nonneg_left ht hpos hnorm_le)
        hp.le
  tfae_have 2 → 3 := fun ⟨L, hL, htail⟩ ↦
    ⟨L, hL, fun _ hα ↦ rpow_moments_le_gamma_of_tail hX.aemeasurable hp hL htail hα⟩
  tfae_have 3 → 1 := fun ⟨M, hM, hmom⟩ ↦
    ⟨3 ^ (1 / p) * M, mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hM,
      (eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX hp
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hM)).mp
        (eOrliczPsiNorm_le_rpow_three_mul_of_rpow_moments hX hp hM hmom)⟩
  tfae_finish

end OrliczEquivalence

/-! ### Power homogeneity of `ψ_p` Orlicz norms -/

section PowerHomogeneity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {p r : ℝ}

/-- Power scaling of the extended $\psi_r$ norm: for `p, r > 0` and a.e.-strongly-measurable `X`,
`eOrliczPsiNorm r (fun ω ↦ |X ω| ^ p) μ = (eOrliczPsiNorm (p * r) X μ) ^ p`. -/
theorem eOrliczPsiNorm_rpow_abs (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hr : 0 < r) :
    eOrliczPsiNorm r (fun ω ↦ |X ω| ^ p) μ = (eOrliczPsiNorm (p * r) X μ) ^ p := by
  have hXp : AEStronglyMeasurable (fun ω ↦ |X ω| ^ p) μ :=
    (hX.norm.aemeasurable.pow_const p).aestronglyMeasurable
  have hpr : 0 < p * r := mul_pos hp hr
  have hiff : ∀ c : ℝ≥0, 0 < c →
      (eOrliczPsiNorm r (fun ω ↦ |X ω| ^ p) μ ≤ ((c ^ p : ℝ≥0) : ℝ≥0∞) ↔
        eOrliczPsiNorm (p * r) X μ ≤ (c : ℝ≥0∞)) := fun c hc ↦ by
    rw [eOrliczPsiNorm_le_coe_iff hr hXp (NNReal.rpow_pos hc), eOrliczPsiNorm_le_coe_iff hpr hX hc]
    refine iff_of_eq (congrArg (· ≤ (1 : ℝ≥0∞)) (lintegral_congr fun ω ↦ ?_))
    congr 1; simp only [psiOrlicz_def]
    have hc_pos : (0 : ℝ) < (c : ℝ) := hc
    rw [NNReal.coe_rpow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
      ← Real.div_rpow (abs_nonneg _) hc_pos.le,
      ← Real.rpow_mul (div_nonneg (abs_nonneg _) hc_pos.le)]
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (eOrliczPsiNorm (p * r) X μ) ⊤ with htop | hfin
    · rw [htop, ENNReal.top_rpow_of_pos hp]; exact le_top
    · have hc_zero : eOrliczPsiNorm (p * r) X μ = 0 →
          eOrliczPsiNorm r (fun ω ↦ |X ω| ^ p) μ = 0 := fun h0 ↦ by
        rw [eOrliczPsiNorm_eq_zero_iff hr hXp]
        exact ((eOrliczPsiNorm_eq_zero_iff hpr hX).mp h0).mono fun ω hω ↦ by
          simp [hω, Real.zero_rpow hp.ne']
      rcases eq_or_ne (eOrliczPsiNorm (p * r) X μ) 0 with h0 | hne0
      · rw [hc_zero h0]; exact zero_le
      · set c : ℝ≥0 := (eOrliczPsiNorm (p * r) X μ).toNNReal
        have hc_pos : 0 < c := ENNReal.toNNReal_pos hne0 hfin
        have hle := (hiff c hc_pos).mpr (ENNReal.coe_toNNReal hfin).symm.le
        exact hle.trans_eq (by rw [ENNReal.coe_rpow_of_nonneg c hp.le, ENNReal.coe_toNNReal hfin])
  · rw [← ENNReal.le_rpow_inv_iff hp]
    rcases eq_or_ne (eOrliczPsiNorm r (fun ω ↦ |X ω| ^ p) μ) ⊤ with htop | hfin
    · rw [htop, ENNReal.top_rpow_of_pos (inv_pos.mpr hp)]; exact le_top
    · rcases eq_or_ne (eOrliczPsiNorm r (fun ω ↦ |X ω| ^ p) μ) 0 with h0 | hne0
      · have hae : (fun ω ↦ |X ω| ^ p) =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff hr hXp).mp h0
        have haeX : X =ᵐ[μ] 0 := hae.mono fun ω hω ↦ by
          dsimp only at hω; exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hω)
        rw [(eOrliczPsiNorm_eq_zero_iff hpr hX).mpr haeX]; exact zero_le
      · set d : ℝ≥0 := (eOrliczPsiNorm r (fun ω ↦ |X ω| ^ p) μ).toNNReal
        have hd_pos : 0 < d := ENNReal.toNNReal_pos hne0 hfin
        set c : ℝ≥0 := d ^ p⁻¹
        have hc_pos : 0 < c := NNReal.rpow_pos hd_pos
        have hcp : c ^ p = d := by
          rw [← NNReal.rpow_mul, inv_mul_cancel₀ hp.ne', NNReal.rpow_one]
        have hle := (hiff c hc_pos).mp (by rw [hcp, ENNReal.coe_toNNReal hfin])
        exact hle.trans_eq (by
          rw [ENNReal.coe_rpow_of_nonneg d (inv_nonneg.mpr hp.le), ENNReal.coe_toNNReal hfin])

/-- Membership equivalence `MemOrliczPsi r (|X| ^ p) μ ↔ MemOrliczPsi (p * r) X μ`. -/
theorem memOrliczPsi_rpow_abs_iff (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hr : 0 < r) :
    MemOrliczPsi r (fun ω ↦ |X ω| ^ p) μ ↔ MemOrliczPsi (p * r) X μ := by
  rw [memOrliczPsi_iff_lt_top, memOrliczPsi_iff_lt_top, eOrliczPsiNorm_rpow_abs hX hp hr]
  exact ⟨fun h ↦ lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos hp] at h; exact lt_irrefl _ h,
    fun h ↦ ENNReal.rpow_lt_top_of_nonneg hp.le h.ne⟩

/-- Real-valued power scaling `psiOrliczNorm r (|X| ^ p) μ = (psiOrliczNorm (p * r) X μ) ^ p`. -/
theorem psiOrliczNorm_rpow_abs (hX : AEStronglyMeasurable X μ) (hp : 0 < p) (hr : 0 < r) :
    psiOrliczNorm r (fun ω ↦ |X ω| ^ p) μ = (psiOrliczNorm (p * r) X μ) ^ p := by
  rw [psiOrliczNorm_def, psiOrliczNorm_def, eOrliczPsiNorm_rpow_abs hX hp hr,
    ENNReal.toReal_rpow]

end PowerHomogeneity

/-! ### Huber functions `phiInfty`, `phiOne`, and Fenchel conjugate -/

section HuberDuality

/-- The extended-real truncated quadratic function $\varphi_\infty(x) = x^2 / 2$ if $|x| \le 1$,
and $\top$ otherwise. -/
def phiInfty (x : ℝ) : EReal := if |x| ≤ 1 then ((x ^ 2 / 2 : ℝ) : EReal) else ⊤

lemma phiInfty_def (x : ℝ) : phiInfty x = if |x| ≤ 1 then ((x ^ 2 / 2 : ℝ) : EReal) else ⊤ := rfl

@[grind =] theorem phiInfty_zero : phiInfty 0 = 0 := by simp [phiInfty_def]

@[simp, grind =] theorem phiInfty_neg (x : ℝ) : phiInfty (-x) = phiInfty x := by
  simp [phiInfty_def, abs_neg]

@[simp] theorem phiInfty_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    phiInfty x = ((x ^ 2 / 2 : ℝ) : EReal) := by rw [phiInfty_def, ite_eq_left hx]

@[simp] theorem phiInfty_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : phiInfty x = ⊤ := by
  rw [phiInfty_def, ite_eq_right (not_le.mpr hx)]

/-- The Huber conjugate function $\varphi_1(t) = t^2 / 2$ for $|t| \le 1$,
and $|t| - 1 / 2$ for $|t| > 1$. -/
def phiOne (t : ℝ) : ℝ := if |t| ≤ 1 then t ^ 2 / 2 else |t| - 1 / 2

lemma phiOne_def (t : ℝ) : phiOne t = if |t| ≤ 1 then t ^ 2 / 2 else |t| - 1 / 2 := rfl

@[grind =] theorem phiOne_zero : phiOne 0 = 0 := by simp [phiOne_def]

@[simp, grind =] theorem phiOne_neg (t : ℝ) : phiOne (-t) = phiOne t := by
  simp [phiOne_def, abs_neg]

@[simp] theorem phiOne_abs (t : ℝ) : phiOne |t| = phiOne t := by simp [phiOne_def, sq_abs]

@[simp] theorem phiOne_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : phiOne t = t ^ 2 / 2 := by
  rw [phiOne_def, ite_eq_left ht]

@[simp] theorem phiOne_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) : phiOne t = |t| - 1 / 2 := by
  rw [phiOne_def, ite_eq_right (not_le.mpr ht)]

theorem phiOne_nonneg (t : ℝ) : 0 ≤ phiOne t := by
  by_cases ht : |t| ≤ 1
  · rw [phiOne_of_abs_le_one ht]; positivity
  · push Not at ht; rw [phiOne_of_one_lt_abs ht]; linarith

/-- Exact Fenchel–Legendre conjugate identity `TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
phiInfty t = (phiOne t : EReal)`. -/
theorem fenchelConjugate_phiInfty_eq_phiOne (t : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) phiInfty t = (phiOne t : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun x ↦ ?_
    by_cases hx : |x| ≤ 1
    · rw [LinearMap.mul_apply', phiInfty_of_abs_le_one hx, ← EReal.coe_sub]
      refine EReal.coe_le_coe_iff.mpr ?_
      by_cases ht : |t| ≤ 1
      · rw [phiOne_of_abs_le_one ht]
        nlinarith [sq_nonneg (x - t)]
      · push Not at ht; rw [phiOne_of_one_lt_abs ht]
        have h1 : x * t ≤ |x| * |t| := by simpa [← abs_mul] using le_abs_self (x * t)
        have h2 : (1 - |x|) * (|t| - (1 + |x|) / 2) ≥ 0 :=
          mul_nonneg (by linarith) (by linarith [abs_nonneg x])
        nlinarith [sq_abs x]
    · push Not at hx; rw [phiInfty_of_one_lt_abs hx]; simp
  · by_cases ht : |t| ≤ 1
    · rw [phiOne_of_abs_le_one ht]
      refine (TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) phiInfty t t).trans_eq' ?_
      rw [LinearMap.mul_apply', phiInfty_of_abs_le_one ht, ← EReal.coe_sub]
      congr 1; ring
    · push Not at ht; rw [phiOne_of_one_lt_abs ht]
      set sgn : ℝ := if 0 ≤ t then 1 else -1
      have hsgn_abs : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
      have hsgn_mul : sgn * t = |t| := by
        simp only [sgn]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      refine (TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) phiInfty sgn t).trans_eq' ?_
      rw [LinearMap.mul_apply', phiInfty_of_abs_le_one hsgn_abs.le, hsgn_mul,
        show sgn ^ 2 = 1 by rw [← sq_abs, hsgn_abs, one_pow], ← EReal.coe_sub]

/-- Quadratic-linear lower bound `(1 / 2) * min (t ^ 2) |t| ≤ phiOne t`. -/
theorem one_half_min_sq_self_le_phiOne (t : ℝ) : (1 / 2 : ℝ) * min (t ^ 2) |t| ≤ phiOne t := by
  by_cases ht : |t| ≤ 1
  · rw [phiOne_of_abs_le_one ht]
    have hmin : min (t ^ 2) |t| ≤ t ^ 2 := min_le_left _ _
    linarith
  · push Not at ht; rw [phiOne_of_one_lt_abs ht]
    have hmin : min (t ^ 2) |t| ≤ |t| := min_le_right _ _
    linarith

/-- Monotonicity of `phiOne` in `|t|`. -/
theorem phiOne_mono_abs {s t : ℝ} (hst : |s| ≤ |t|) : phiOne s ≤ phiOne t := by
  by_cases hs : |s| ≤ 1 <;> by_cases ht : |t| ≤ 1
  · rw [phiOne_of_abs_le_one hs, phiOne_of_abs_le_one ht, ← sq_abs s, ← sq_abs t]
    nlinarith [abs_nonneg s, abs_nonneg t]
  · push Not at ht; rw [phiOne_of_abs_le_one hs, phiOne_of_one_lt_abs ht, ← sq_abs s]
    nlinarith [sq_abs s, abs_nonneg s]
  · exfalso; linarith
  · push Not at hs ht; rw [phiOne_of_one_lt_abs hs, phiOne_of_one_lt_abs ht]; linarith

/-- Continuity of `phiOne`. -/
theorem continuous_phiOne : Continuous phiOne := by
  have heq : phiOne = fun t ↦ max (t ^ 2 / 2) (|t| - 1 / 2) -
      max (|t| - 1) 0 ^ 2 / 2 := by
    ext t
    have hmax : max (t ^ 2 / 2) (|t| - 1 / 2) = t ^ 2 / 2 :=
      max_eq_left (by rw [← sq_abs t]; nlinarith [sq_nonneg (|t| - 1)])
    rw [hmax]
    by_cases ht : |t| ≤ 1
    · rw [phiOne_of_abs_le_one ht, max_eq_right (by linarith)]; ring
    · push Not at ht
      rw [phiOne_of_one_lt_abs ht, max_eq_left (by linarith), ← sq_abs t]; ring
  rw [heq]
  fun_prop

/-- Convexity of `phiOne` on `ℝ` (as the pointwise supremum over `|z| ≤ 1` of affine functions). -/
theorem convexOn_phiOne : ConvexOn ℝ Set.univ phiOne := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [← EReal.coe_le_coe_iff, ← fenchelConjugate_phiInfty_eq_phiOne, smul_eq_mul]
  rw [TauCeti.fenchelConjugate_le_iff]
  intro z
  rw [LinearMap.mul_apply']
  by_cases hz : |z| ≤ 1
  · rw [phiInfty_of_abs_le_one hz]
    have hx := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) phiInfty z x
    have hy := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) phiInfty z y
    rw [LinearMap.mul_apply', phiInfty_of_abs_le_one hz,
      fenchelConjugate_phiInfty_eq_phiOne x, ← EReal.coe_sub] at hx
    rw [LinearMap.mul_apply', phiInfty_of_abs_le_one hz,
      fenchelConjugate_phiInfty_eq_phiOne y, ← EReal.coe_sub] at hy
    rw [← EReal.coe_sub]
    refine EReal.coe_le_coe_iff.mpr ?_
    have hx' := EReal.coe_le_coe_iff.mp hx
    have hy' := EReal.coe_le_coe_iff.mp hy
    nlinarith
  · push Not at hz; rw [phiInfty_of_one_lt_abs hz]; simp

/-- Restriction of `SubPhiSpace.subgaussianGen` to radius `lam₀ = 1` is `IsSubPhiConvex`. -/
theorem isSubPhiConvex_subgaussianGen_one : IsSubPhiConvex subgaussianGen 1 := by
  have hdom : subPhiDom 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext x; rw [mem_subPhiDom_iff, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
      abs_lt]; rfl
  refine ⟨zero_lt_one, fun x _ ↦ by simp, by simp,
    (continuous_pow 2 |>.div_const 2).continuousOn, ?_, fun x hx y hy hxy ↦ ?_,
    ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, fun _ _ _ ↦
      ⟨by simp [subgaussianGen_apply]; linarith, by simp [subgaussianGen_apply]; linarith⟩⟩⟩
  · rw [hdom]; exact ⟨convex_Ioo (-1) 1, fun x _ y _ a b ha hb hab ↦ by
      simp only [subgaussianGen_apply, smul_eq_mul]
      nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  · simp only [mem_subPhiPosDom_iff, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hx hy
    simp only [subgaussianGen_apply]; nlinarith [hx.1, hy.1]

/-- Restriction of `SubPhiSpace.subgaussianGen` to radius `lam₀ = 1` belongs to
$\mathrm{Conv}_2$. -/
theorem isConvOrder_subgaussianGen_one_two : IsConvOrder subgaussianGen 1 2 := by
  rw [isConvOrder_iff]
  have hdom : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / (2 : ℝ))) < 1} = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ico, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact ⟨fun ⟨hx, hs⟩ ↦ ⟨hx, by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]⟩,
      fun ⟨hx, hx1⟩ ↦ ⟨hx, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx hx1⟩⟩
  rw [hdom]
  refine ⟨convex_Ico 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ico, smul_eq_mul, subgaussianGen_apply, ← Real.sqrt_eq_rpow] at hx hy ⊢
  rw [Real.sq_sqrt (by nlinarith [hx.1, hy.1]), Real.sq_sqrt hx.1, Real.sq_sqrt hy.1]; linarith

end HuberDuality

/-! ### The $\tau_{\varphi_1}$ functional, $B(\phi)$ bridge, and Pythagoras -/

section TauPhiOne

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sub-exponential MGF witness predicate at parameter `K : ℝ`: `0 < K` and for every `t` with
`|K * t| ≤ 1`, `exp (t * X)` is integrable with `mgf X μ t ≤ exp ((K * t) ^ 2 / 2)`. -/
def HasTauPhiOne (X : Ω → ℝ) (K : ℝ) (μ : Measure Ω) : Prop :=
  0 < K ∧ ∀ t : ℝ, |K * t| ≤ 1 →
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧ mgf X μ t ≤ Real.exp ((K * t) ^ 2 / 2)

/-- Definitional expansion of `ProbabilityTheory.HasTauPhiOne`. -/
lemma hasTauPhiOne_def (X : Ω → ℝ) (K : ℝ) (μ : Measure Ω) :
    HasTauPhiOne X K μ = (0 < K ∧ ∀ t : ℝ, |K * t| ≤ 1 →
      Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧ mgf X μ t ≤ Real.exp ((K * t) ^ 2 / 2)) := rfl

@[simp, grind =]
theorem hasTauPhiOne_iff (X : Ω → ℝ) (K : ℝ) (μ : Measure Ω) :
    HasTauPhiOne X K μ ↔ 0 < K ∧ ∀ t : ℝ, |K * t| ≤ 1 →
      Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧ mgf X μ t ≤ Real.exp ((K * t) ^ 2 / 2) :=
  Iff.rfl

/-- Equivalence between `HasTauPhiOne X K μ` and `(cgf X μ t : EReal) ≤ phiInfty (K * t)`. -/
theorem hasTauPhiOne_iff_cgf_le_phiInfty {X : Ω → ℝ} {K : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    HasTauPhiOne X K μ ↔ 0 < K ∧ ∀ t : ℝ,
      (|K * t| ≤ 1 → Integrable (fun ω ↦ Real.exp (t * X ω)) μ) ∧
        (cgf X μ t : EReal) ≤ phiInfty (K * t) := by
  refine ⟨fun ⟨hK, h⟩ ↦ ⟨hK, fun t ↦ ⟨fun ht ↦ (h t ht).1, ?_⟩⟩,
    fun ⟨hK, h⟩ ↦ ⟨hK, fun t ht ↦ ⟨(h t).1 ht, ?_⟩⟩⟩
  · by_cases ht : |K * t| ≤ 1
    · rw [phiInfty_of_abs_le_one ht, EReal.coe_le_coe_iff, cgf]
      exact (Real.log_le_iff_le_exp (mgf_pos (h t ht).1)).mpr (h t ht).2
    · rw [phiInfty_of_one_lt_abs (not_le.mp ht)]; exact le_top
  · have hcgf := (h t).2
    rw [phiInfty_of_abs_le_one ht, EReal.coe_le_coe_iff, cgf] at hcgf
    have hpos : 0 < mgf X μ t := mgf_pos ((h t).1 ht)
    rwa [Real.log_le_iff_le_exp hpos] at hcgf

namespace HasTauPhiOne

lemma mono {X : Ω → ℝ} {K₁ K₂ : ℝ} {μ : Measure Ω} (h : HasTauPhiOne X K₁ μ) (hK : K₁ ≤ K₂) :
    HasTauPhiOne X K₂ μ := by
  refine ⟨h.1.trans_le hK, fun t ht ↦ ?_⟩
  have h1 : |K₁ * t| ≤ |K₂ * t| := by
    rw [abs_mul, abs_mul, abs_of_pos h.1, abs_of_pos (h.1.trans_le hK)]
    exact mul_le_mul_of_nonneg_right hK (abs_nonneg t)
  obtain ⟨hint, hmgf⟩ := h.2 t (h1.trans ht)
  refine ⟨hint, hmgf.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [← sq_abs (K₁ * t), ← sq_abs (K₂ * t)]
  nlinarith [abs_nonneg (K₁ * t), abs_nonneg (K₂ * t)]

lemma neg {X : Ω → ℝ} {K : ℝ} {μ : Measure Ω} (h : HasTauPhiOne X K μ) :
    HasTauPhiOne (-X) K μ := by
  refine ⟨h.1, fun t ht ↦ ?_⟩
  obtain ⟨hint, hmgf⟩ := h.2 (-t) (by simpa [mul_neg, abs_neg] using ht)
  refine ⟨by simpa [mul_neg, neg_mul] using hint, ?_⟩
  rw [mgf_neg]
  simpa [mul_neg] using hmgf

lemma congr {X Y : Ω → ℝ} {K : ℝ} {μ : Measure Ω} (h : HasTauPhiOne X K μ) (hXY : X =ᵐ[μ] Y) :
    HasTauPhiOne Y K μ :=
  ⟨h.1, fun t ht ↦ ⟨(h.2 t ht).1.congr (hXY.mono fun _ hω ↦ by simp [hω]),
    (mgf_congr hXY) ▸ (h.2 t ht).2⟩⟩

lemma aemeasurable {X : Ω → ℝ} {K : ℝ} {μ : Measure Ω} (h : HasTauPhiOne X K μ) :
    AEMeasurable X μ := by
  have ht : |K * K⁻¹| ≤ 1 := by rw [mul_inv_cancel₀ h.1.ne', abs_one]
  exact aemeasurable_of_aemeasurable_exp_mul (inv_ne_zero h.1.ne') (h.2 K⁻¹ ht).1.1.aemeasurable

lemma aestronglyMeasurable {X : Ω → ℝ} {K : ℝ} {μ : Measure Ω} (h : HasTauPhiOne X K μ) :
    AEStronglyMeasurable X μ := h.aemeasurable.aestronglyMeasurable

lemma integral_eq_zero {X : Ω → ℝ} {K : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : HasTauPhiOne X K μ) : ∫ ω, X ω ∂μ = 0 := by
  have hopen : IsOpen {t : ℝ | |K * t| < 1} :=
    isOpen_Iio.preimage ((continuous_const.mul continuous_id).abs)
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | |K * t| < 1} := by simp
  have h0_int : (0 : ℝ) ∈ interior (integrableExpSet X μ) :=
    interior_maximal
      (show {t : ℝ | |K * t| < 1} ⊆ integrableExpSet X μ from fun _ ht ↦ (h.2 _ ht.le).1)
      hopen h0_mem
  let g : ℝ → ℝ := (fun t ↦ Real.exp ((K * t) ^ 2 / 2)) - mgf X μ
  have hmin : IsLocalMin g 0 := by
    filter_upwards [hopen.mem_nhds h0_mem] with t (ht : |K * t| < 1)
    simpa [g] using (h.2 t ht.le).2
  have hder_phi : HasDerivAt (fun t : ℝ ↦ Real.exp ((K * t) ^ 2 / 2)) 0 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ (K * t) ^ 2 / 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul K).pow 2).div_const 2
    simpa using hd.exp
  exact neg_eq_zero.mp (hmin.hasDerivAt_eq_zero
    (by simpa [g] using hder_phi.sub (by simpa using hasDerivAt_mgf h0_int)))

end HasTauPhiOne

/-- Extended $\tau_{\varphi_1}$ norm:
$\inf\{K > 0 : \ln\mathbb{E}[e^{t X}] \le \varphi_\infty(Kt)\}$. -/
def eTauPhiOneNorm (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : HasTauPhiOne X K μ), (K : ℝ≥0∞)

lemma eTauPhiOneNorm_def (X : Ω → ℝ) (μ : Measure Ω) :
    eTauPhiOneNorm X μ = ⨅ (K : ℝ≥0) (_ : HasTauPhiOne X K μ), (K : ℝ≥0∞) := rfl

/-- Real-valued $\tau_{\varphi_1}$ norm. -/
def tauPhiOneNorm (X : Ω → ℝ) (μ : Measure Ω) : ℝ := (eTauPhiOneNorm X μ).toReal

lemma tauPhiOneNorm_def (X : Ω → ℝ) (μ : Measure Ω) :
    tauPhiOneNorm X μ = (eTauPhiOneNorm X μ).toReal := rfl

/-- Finiteness predicate for `eTauPhiOneNorm`. -/
def MemTauPhiOne (X : Ω → ℝ) (μ : Measure Ω) : Prop := eTauPhiOneNorm X μ ≠ ⊤

lemma memTauPhiOne_def (X : Ω → ℝ) (μ : Measure Ω) :
    MemTauPhiOne X μ = (eTauPhiOneNorm X μ ≠ ⊤) := rfl

@[simp, grind =]
theorem memTauPhiOne_iff {X : Ω → ℝ} {μ : Measure Ω} :
    MemTauPhiOne X μ ↔ eTauPhiOneNorm X μ ≠ ⊤ := Iff.rfl

theorem memTauPhiOne_iff_lt_top {X : Ω → ℝ} {μ : Measure Ω} :
    MemTauPhiOne X μ ↔ eTauPhiOneNorm X μ < ⊤ := lt_top_iff_ne_top.symm

theorem tauPhiOneNorm_nonneg (X : Ω → ℝ) (μ : Measure Ω) : 0 ≤ tauPhiOneNorm X μ :=
  ENNReal.toReal_nonneg

lemma eTauPhiOneNorm_le_of_hasTauPhiOne {X : Ω → ℝ} {K : ℝ≥0} {μ : Measure Ω}
    (h : HasTauPhiOne X K μ) : eTauPhiOneNorm X μ ≤ (K : ℝ≥0∞) :=
  iInf₂_le K h

/-- Exact equality `eTauPhiOneNorm X μ = subPhiENorm subgaussianGen 1 X μ`. -/
theorem eTauPhiOneNorm_eq_subPhiENorm (X : Ω → ℝ) (μ : Measure Ω) :
    eTauPhiOneNorm X μ = subPhiENorm subgaussianGen 1 X μ := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (subPhiENorm subgaussianGen 1 X μ) ⊤ with htop | hfin
    · rw [htop]; exact le_top
    · have hmgf := hasSubPhiMGF_of_subPhiENorm_lt_top isSubPhiConvex_subgaussianGen_one.lam₀_pos
        isSubPhiConvex_subgaussianGen_one.map_zero isSubPhiConvex_subgaussianGen_one.continuousOn
        (lt_top_iff_ne_top.mpr hfin)
      set τ₀ : ℝ≥0 := (subPhiENorm subgaussianGen 1 X μ).toNNReal
      have hτ₀_coe : (τ₀ : ℝ≥0∞) = subPhiENorm subgaussianGen 1 X μ := ENNReal.coe_toNNReal hfin
      rw [← hτ₀_coe]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hK_has : HasTauPhiOne X ((τ₀ + ε : ℝ≥0) : ℝ) μ := by
        refine ⟨NNReal.coe_pos.mpr (add_pos_of_nonneg_of_pos zero_le hε), fun t ht ↦ ?_⟩
        rcases eq_or_lt_of_le (zero_le (a := τ₀)) with hτ0 | hτpos
        · obtain ⟨hint, hle⟩ := hmgf.1 hτ0.symm t
          refine ⟨hint, hle.trans ?_⟩
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by positivity)
        · have hlt1 : ENNReal.ofReal (|t| * (τ₀ : ℝ)) < 1 := by
            have h1 : (τ₀ : ℝ) < (τ₀ + ε : ℝ≥0) := by exact_mod_cast lt_add_of_pos_right τ₀ hε
            rcases eq_or_lt_of_le (abs_nonneg t) with ht0 | htpos
            · rw [← ht0, zero_mul, ENNReal.ofReal_zero]; exact zero_lt_one
            · rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
              calc |t| * (τ₀ : ℝ) < |t| * ((τ₀ + ε : ℝ≥0) : ℝ) := mul_lt_mul_of_pos_left h1 htpos
                _ = |((τ₀ + ε : ℝ≥0) : ℝ) * t| := by
                    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), mul_comm]
                _ ≤ 1 := ht
          obtain ⟨hint, hle⟩ := hmgf.2 hτpos t hlt1
          refine ⟨hint, hle.trans (Real.exp_le_exp.mpr ?_)⟩
          rw [subgaussianGen_apply, NNReal.coe_add]
          have hsq : (τ₀ : ℝ) ^ 2 ≤ ((τ₀ : ℝ) + ε) ^ 2 := by
            nlinarith [τ₀.coe_nonneg, ε.coe_nonneg]
          have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
          linarith [show (t * (τ₀ : ℝ)) ^ 2 = t ^ 2 * (τ₀ : ℝ) ^ 2 by ring,
            show (((τ₀ : ℝ) + ε) * t) ^ 2 = t ^ 2 * ((τ₀ : ℝ) + ε) ^ 2 by ring]
      exact (eTauPhiOneNorm_le_of_hasTauPhiOne hK_has).trans_eq (ENNReal.coe_add _ _)
  · refine le_iInf₂ fun K hK ↦ subPhiENorm_le_of_hasSubPhiMGF ?_
    refine ⟨fun h0 ↦ absurd h0 (NNReal.coe_pos.mp hK.1).ne', fun _ t ht ↦ ?_⟩
    have ht' : |(K : ℝ) * t| ≤ 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at ht
      rw [abs_mul, abs_of_nonneg K.coe_nonneg, mul_comm]; exact ht.le
    obtain ⟨hint, hmgf⟩ := hK.2 t ht'
    exact ⟨hint, hmgf.trans_eq (by simp [subgaussianGen_apply, mul_comm])⟩

@[simp, grind =]
theorem eTauPhiOneNorm_zero (μ : Measure Ω) [IsProbabilityMeasure μ] :
    eTauPhiOneNorm (0 : Ω → ℝ) μ = 0 := by
  rw [eTauPhiOneNorm_eq_subPhiENorm, subPhiENorm_zero]

@[simp, grind =]
theorem tauPhiOneNorm_zero (μ : Measure Ω) [IsProbabilityMeasure μ] :
    tauPhiOneNorm (0 : Ω → ℝ) μ = 0 := by simp [tauPhiOneNorm_def]

@[simp, grind =]
theorem eTauPhiOneNorm_neg (X : Ω → ℝ) (μ : Measure Ω) :
    eTauPhiOneNorm (-X) μ = eTauPhiOneNorm X μ := by
  rw [eTauPhiOneNorm_eq_subPhiENorm, eTauPhiOneNorm_eq_subPhiENorm,
    subPhiENorm_neg (fun x _ ↦ by simp)]

@[simp, grind =]
theorem tauPhiOneNorm_neg (X : Ω → ℝ) (μ : Measure Ω) :
    tauPhiOneNorm (-X) μ = tauPhiOneNorm X μ := by simp [tauPhiOneNorm_def]

theorem eTauPhiOneNorm_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    eTauPhiOneNorm X μ = eTauPhiOneNorm Y μ := by
  rw [eTauPhiOneNorm_eq_subPhiENorm, eTauPhiOneNorm_eq_subPhiENorm, subPhiENorm_congr hXY]

theorem tauPhiOneNorm_congr_ae {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    tauPhiOneNorm X μ = tauPhiOneNorm Y μ := by
  simp [tauPhiOneNorm_def, eTauPhiOneNorm_congr_ae hXY]

theorem eTauPhiOneNorm_const_mul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    eTauPhiOneNorm (fun ω ↦ c * X ω) μ = ENNReal.ofReal |c| * eTauPhiOneNorm X μ := by
  rw [eTauPhiOneNorm_eq_subPhiENorm, eTauPhiOneNorm_eq_subPhiENorm,
    subPhiENorm_const_mul (fun x _ ↦ by simp)]

theorem tauPhiOneNorm_const_mul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    tauPhiOneNorm (fun ω ↦ c * X ω) μ = |c| * tauPhiOneNorm X μ := by
  rw [tauPhiOneNorm_def, eTauPhiOneNorm_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), tauPhiOneNorm_def]

theorem eTauPhiOneNorm_add_le (X Y : Ω → ℝ) (μ : Measure Ω) :
    eTauPhiOneNorm (fun ω ↦ X ω + Y ω) μ ≤ eTauPhiOneNorm X μ + eTauPhiOneNorm Y μ := by
  rw [eTauPhiOneNorm_eq_subPhiENorm, eTauPhiOneNorm_eq_subPhiENorm, eTauPhiOneNorm_eq_subPhiENorm]
  exact subPhiENorm_add_le isSubPhiConvex_subgaussianGen_one

theorem tauPhiOneNorm_add_le {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : MemTauPhiOne X μ) (hY : MemTauPhiOne Y μ) :
    tauPhiOneNorm (fun ω ↦ X ω + Y ω) μ ≤ tauPhiOneNorm X μ + tauPhiOneNorm Y μ := by
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX, hY⟩) (eTauPhiOneNorm_add_le X Y μ)
  rwa [ENNReal.toReal_add hX hY] at hto

theorem eTauPhiOneNorm_eq_zero_iff (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    eTauPhiOneNorm X μ = 0 ↔ X =ᵐ[μ] 0 := by
  rw [eTauPhiOneNorm_eq_subPhiENorm]
  exact subPhiENorm_eq_zero_iff isSubPhiConvex_subgaussianGen_one.lam₀_pos
    isSubPhiConvex_subgaussianGen_one.map_zero isSubPhiConvex_subgaussianGen_one.continuousOn

theorem tauPhiOneNorm_eq_zero_iff {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : MemTauPhiOne X μ) : tauPhiOneNorm X μ = 0 ↔ X =ᵐ[μ] 0 := by
  rw [tauPhiOneNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hX, eTauPhiOneNorm_eq_zero_iff]

theorem integral_eq_zero_of_memTauPhiOne {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : MemTauPhiOne X μ) : ∫ ω, X ω ∂μ = 0 := by
  rw [memTauPhiOne_iff_lt_top, eTauPhiOneNorm_eq_subPhiENorm] at hX
  exact integral_eq_zero_of_subPhiENorm_lt_top isSubPhiConvex_subgaussianGen_one hX

/-- **Pythagoras inequality for `eTauPhiOneNorm`**: for independent `X i`,
`(eTauPhiOneNorm (∑ i ∈ s, X i) μ) ^ 2 ≤ ∑ i ∈ s, (eTauPhiOneNorm (X i) μ) ^ 2`. -/
theorem eTauPhiOneNorm_sum_sq_le {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) (s : Finset ι) :
    (eTauPhiOneNorm (fun ω ↦ ∑ i ∈ s, X i ω) μ) ^ 2 ≤
      ∑ i ∈ s, (eTauPhiOneNorm (X i) μ) ^ 2 := by
  simp_rw [eTauPhiOneNorm_eq_subPhiENorm]
  exact subPhiENorm_sum_sq_le isSubPhiConvex_subgaussianGen_one isConvOrder_subgaussianGen_one_two
    h_indep s

/-- Real-valued **Pythagoras inequality for `tauPhiOneNorm`**. -/
theorem tauPhiOneNorm_sum_sq_le {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) (s : Finset ι)
    (hmem : ∀ i ∈ s, MemTauPhiOne (X i) μ) :
    MemTauPhiOne (fun ω ↦ ∑ i ∈ s, X i ω) μ ∧
      (tauPhiOneNorm (fun ω ↦ ∑ i ∈ s, X i ω) μ) ^ 2 ≤
        ∑ i ∈ s, (tauPhiOneNorm (X i) μ) ^ 2 := by
  have hsum_fin : ∑ i ∈ s, (eTauPhiOneNorm (X i) μ) ^ 2 < ⊤ :=
    ENNReal.sum_lt_top.mpr fun i hi ↦ ENNReal.pow_lt_top (memTauPhiOne_iff_lt_top.mp (hmem i hi))
  have hsq := eTauPhiOneNorm_sum_sq_le h_indep s
  have hfin : MemTauPhiOne (fun ω ↦ ∑ i ∈ s, X i ω) μ := by
    rw [memTauPhiOne_iff_lt_top]
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hpow_top : (eTauPhiOneNorm (fun ω ↦ ∑ i ∈ s, X i ω) μ) ^ 2 = ⊤ := by simp [htop]
    rw [hpow_top] at hsq
    exact (lt_of_le_of_lt hsq hsum_fin).false
  refine ⟨hfin, ?_⟩
  have hto := ENNReal.toReal_mono hsum_fin.ne hsq
  rw [ENNReal.toReal_pow, ← tauPhiOneNorm_def, ENNReal.toReal_sum
    (fun i hi ↦ ENNReal.pow_ne_top (hmem i hi))] at hto
  simpa [ENNReal.toReal_pow, ← tauPhiOneNorm_def] using hto

/-- Square-root form of Pythagoras:
`tauPhiOneNorm (∑ i ∈ s, X i) μ ≤ √(∑ i ∈ s, tauPhiOneNorm (X i) μ ^ 2)`. -/
theorem tauPhiOneNorm_sum_le_sqrt {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) (s : Finset ι)
    (hmem : ∀ i ∈ s, MemTauPhiOne (X i) μ) :
    tauPhiOneNorm (fun ω ↦ ∑ i ∈ s, X i ω) μ ≤
      √(∑ i ∈ s, (tauPhiOneNorm (X i) μ) ^ 2) :=
  Real.le_sqrt_of_sq_le (tauPhiOneNorm_sum_sq_le h_indep s hmem).2

end TauPhiOne

/-! ### Norm equivalence between `tauPhiOneNorm` and `psiOrliczNorm 1` -/

section Equivalence

/-- Universal constant `tauPhiOneConst = √2 > 1` relating `tauPhiOneNorm` to `psiOrliczNorm 1`. -/
def tauPhiOneConst : ℝ := Real.sqrt 2

lemma tauPhiOneConst_def : tauPhiOneConst = Real.sqrt 2 := rfl

theorem tauPhiOneConst_pos : 0 < tauPhiOneConst := Real.sqrt_pos.mpr zero_lt_two

theorem one_lt_tauPhiOneConst : 1 < tauPhiOneConst := by
  rw [tauPhiOneConst_def, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

private lemma exp_sub_exp_neg_sub_two_mul_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp x - Real.exp (-x) - 2 * x := by
  have hmono : MonotoneOn (fun u : ℝ ↦ Real.exp u - Real.exp (-u) - 2 * u) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u _ ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp t - Real.exp (-t) - 2 * t)
        (Real.exp u + Real.exp (-u) - 2) u :=
      (((Real.hasDerivAt_exp u).fun_sub
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).fun_sub
        ((hasDerivAt_id u).const_mul 2)).congr_deriv (by ring)
    rw [hd.deriv]
    have hmul : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hprod := mul_nonneg (sq_nonneg (Real.exp u - 1)) (Real.exp_pos (-u)).le
    nlinarith
  simpa using hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hx) hx

private lemma exp_sub_one_sub_le_exp_abs_sub_one_sub {y : ℝ} :
    Real.exp y - 1 - y ≤ Real.exp |y| - 1 - |y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · have hx : 0 ≤ -y := neg_nonneg.mpr hy
    have h1 := exp_sub_exp_neg_sub_two_mul_nonneg hx
    rw [neg_neg] at h1
    rw [abs_of_nonpos hy]
    linarith

private lemma exp_mul_sub_one_sub_le_sq_mul {θ u : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hu : 0 ≤ u) :
    Real.exp (θ * u) - 1 - θ * u ≤ θ ^ 2 * (Real.exp u - 1 - u) := by
  let G : ℝ → ℝ := fun v ↦ θ * (Real.exp v - 1) - (Real.exp (θ * v) - 1)
  have hG_deriv : ∀ v, HasDerivAt G (θ * (Real.exp v - Real.exp (θ * v))) v := fun v ↦ by
    have h1 := ((Real.hasDerivAt_exp v).sub_const 1).const_mul θ
    have h2 := ((Real.hasDerivAt_exp (θ * v)).comp v
      ((hasDerivAt_id v).const_mul θ)).sub_const 1
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hG_mono : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun v hv ↦ ?_
    rw [(hG_deriv v).deriv]
    exact mul_nonneg hθ0 (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (by nlinarith [Set.mem_Ici.mp (interior_subset hv)])))
  have hG_nonneg : ∀ v, 0 ≤ v → 0 ≤ G v := fun v hv ↦ by
    simpa [G] using hG_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hv) hv
  let F : ℝ → ℝ := fun v ↦ θ ^ 2 * (Real.exp v - 1 - v) - (Real.exp (θ * v) - 1 - θ * v)
  have hF_deriv : ∀ v, HasDerivAt F (θ * G v) v := fun v ↦ by
    have h1 := (((Real.hasDerivAt_exp v).sub_const 1).fun_sub (hasDerivAt_id v)).const_mul (θ ^ 2)
    have h2 := (((Real.hasDerivAt_exp (θ * v)).comp v
      ((hasDerivAt_id v).const_mul θ)).sub_const 1).fun_sub ((hasDerivAt_id v).const_mul θ)
    exact (h1.fun_sub h2).congr_deriv (by dsimp [G]; ring)
  have hF_mono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun v hv ↦ ?_
    rw [(hF_deriv v).deriv]
    exact mul_nonneg hθ0 (hG_nonneg v (Set.mem_Ici.mp (interior_subset hv)))
  simpa [F] using hF_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hu) hu

private lemma one_add_sq_div_two_le_avg_exp (y : ℝ) :
    1 + y ^ 2 / 2 ≤ (Real.exp y + Real.exp (-y)) / 2 := by
  have hpt : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp x + Real.exp (-x) - 2 - x ^ 2 := fun x hx ↦ by
    have h2 : MonotoneOn (fun v : ℝ ↦ Real.exp v + Real.exp (-v) - 2 - v ^ 2) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun v hv ↦ ?_
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp t + Real.exp (-t) - 2 - t ^ 2)
          (Real.exp v - Real.exp (-v) - 2 * v) v :=
        ((((Real.hasDerivAt_exp v).fun_add
          ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v))).sub_const 2).fun_sub
          (hasDerivAt_pow 2 v)).congr_deriv (by ring)
      rw [hd.deriv]
      exact exp_sub_exp_neg_sub_two_mul_nonneg (Set.mem_Ici.mp (interior_subset hv))
    have h0 := h2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hx) hx
    norm_num at h0
    linarith
  rcases le_total 0 y with hy | hy
  · linarith [hpt y hy]
  · have hneg := hpt (-y) (neg_nonneg.mpr hy)
    rw [neg_neg, neg_sq, add_comm (Real.exp (-y))] at hneg
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Direct $\tau_{\varphi_1}$ witness for centered `X` with `psiOrliczNorm 1 X μ ≤ B`:
`HasTauPhiOne X (tauPhiOneConst * B) μ`. -/
theorem hasTauPhiOne_tauPhiOneConst_mul_of_psiOrliczNorm_le [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ)
    (hint0 : ∫ ω, X ω ∂μ = 0) {B : ℝ} (hB : 0 < B) (hle : psiOrliczNorm 1 X μ ≤ B) :
    HasTauPhiOne X (tauPhiOneConst * B) μ := by
  have hK : 0 < tauPhiOneConst * B := mul_pos tauPhiOneConst_pos hB
  have heB : eOrliczPsiNorm 1 X μ ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hmem, ← psiOrliczNorm_def]
    exact ENNReal.ofReal_le_ofReal hle
  obtain ⟨hint_exp, hle_exp⟩ :=
    (eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX zero_lt_one hB).mp heB
  have hX_int : Integrable X μ := hmem.integrable zero_lt_one hX
  refine ⟨hK, fun t ht ↦ ?_⟩
  set θ : ℝ := |t| * B
  have hθ0 : 0 ≤ θ := mul_nonneg (abs_nonneg t) hB.le
  have hθ1 : θ ≤ 1 := by
    have h1 : |t| * (tauPhiOneConst * B) ≤ 1 := by
      rwa [mul_comm |t|, ← abs_of_pos hK, ← abs_mul]
    nlinarith [one_lt_tauPhiOneConst]
  have hpt : ∀ ω, Real.exp (t * X ω) ≤
      1 + t * X ω + θ ^ 2 * (Real.exp (|X ω / B| ^ (1 : ℝ)) - 1) := fun ω ↦ by
    have h1 := exp_sub_one_sub_le_exp_abs_sub_one_sub (y := t * X ω)
    have h2 : Real.exp |t * X ω| - 1 - |t * X ω| ≤
        θ ^ 2 * (Real.exp (|X ω| / B) - 1 - |X ω| / B) := by
      rw [show |t * X ω| = θ * (|X ω| / B) by rw [abs_mul]; dsimp [θ]; field_simp [hB.ne']]
      exact exp_mul_sub_one_sub_le_sq_mul hθ0 hθ1 (div_nonneg (abs_nonneg _) hB.le)
    have h3 : Real.exp (|X ω| / B) - 1 - |X ω| / B ≤ Real.exp (|X ω / B| ^ (1 : ℝ)) - 1 := by
      rw [Real.rpow_one, abs_div, abs_of_pos hB]
      linarith [div_nonneg (abs_nonneg (X ω)) hB.le]
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg θ)]
  have hint_t : Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
    refine hint_exp.mono' (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.rpow_one, abs_div, abs_of_pos hB]
    have hle' : t * X ω ≤ |t| * |X ω| := by simpa [← abs_mul] using le_abs_self (t * X ω)
    calc t * X ω ≤ θ * (|X ω| / B) := by refine hle'.trans_eq ?_; dsimp [θ]; field_simp [hB.ne']
      _ ≤ 1 * (|X ω| / B) := mul_le_mul_of_nonneg_right hθ1 (div_nonneg (abs_nonneg _) hB.le)
      _ = |X ω| / B := one_mul _
  refine ⟨hint_t, ?_⟩
  have hint1 : Integrable (fun ω ↦ 1 + t * X ω) μ :=
    (integrable_const (1 : ℝ)).add (hX_int.const_mul t)
  have hint2 : Integrable (fun ω ↦ θ ^ 2 * (Real.exp (|X ω / B| ^ (1 : ℝ)) - 1)) μ :=
    (hint_exp.sub (integrable_const (1 : ℝ))).const_mul (θ ^ 2)
  have hint_mono := integral_mono hint_t (hint1.add hint2) hpt
  dsimp only [Pi.add_apply] at hint_mono
  rw [integral_add hint1 hint2, integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ t * X ω)
      (integrable_const _) (hX_int.const_mul t),
    integral_const, smul_eq_mul, show μ.real Set.univ = 1 by simp [measureReal_def], one_mul,
    integral_const_mul, hint0, mul_zero, add_zero, integral_const_mul,
    integral_sub (f := fun ω ↦ Real.exp (|X ω / B| ^ (1 : ℝ))) (g := fun _ ↦ (1 : ℝ))
      hint_exp (integrable_const _),
    integral_const, smul_eq_mul, show μ.real Set.univ = 1 by simp [measureReal_def],
    one_mul] at hint_mono
  have hsub_le : θ ^ 2 * (∫ ω, Real.exp (|X ω / B| ^ (1 : ℝ)) ∂μ - 1) ≤ θ ^ 2 := by
    nlinarith [sq_nonneg θ]
  calc mgf X μ t = ∫ ω, Real.exp (t * X ω) ∂μ := rfl
    _ ≤ 1 + θ ^ 2 := hint_mono.trans (by linarith)
    _ ≤ Real.exp (θ ^ 2) := by linarith [Real.add_one_le_exp (θ ^ 2)]
    _ = Real.exp ((tauPhiOneConst * B * t) ^ 2 / 2) := by
        congr 1; dsimp [θ]
        rw [tauPhiOneConst_def]
        simp only [mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; ring

/-- **Upper equivalence bound**: for centered `X ∈ L^{ψ_1}(μ)`,
`MemTauPhiOne X μ ∧ tauPhiOneNorm X μ ≤ tauPhiOneConst * psiOrliczNorm 1 X μ`. -/
theorem tauPhiOneNorm_le_mul_psiOrliczNorm [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ) (hint0 : ∫ ω, X ω ∂μ = 0) :
    MemTauPhiOne X μ ∧ tauPhiOneNorm X μ ≤ tauPhiOneConst * psiOrliczNorm 1 X μ := by
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 X μ) with hzero | hpos
  · have hae : X =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_one hX).mp
      ((ENNReal.toReal_eq_zero_iff _).mp hzero.symm |>.resolve_right hmem)
    rw [← hzero, mul_zero]
    have h0 : eTauPhiOneNorm X μ = 0 := (eTauPhiOneNorm_eq_zero_iff X μ).mpr hae
    exact ⟨by simp [memTauPhiOne_iff, h0], by simp [tauPhiOneNorm_def, h0]⟩
  · have hhas := hasTauPhiOne_tauPhiOneConst_mul_of_psiOrliczNorm_le hX hmem hint0 hpos le_rfl
    set K : ℝ≥0 := ⟨tauPhiOneConst * psiOrliczNorm 1 X μ,
      mul_nonneg tauPhiOneConst_pos.le hpos.le⟩
    have hle : eTauPhiOneNorm X μ ≤ (K : ℝ≥0∞) := eTauPhiOneNorm_le_of_hasTauPhiOne hhas
    refine ⟨memTauPhiOne_iff_lt_top.mpr (hle.trans_lt ENNReal.coe_lt_top), ?_⟩
    rw [tauPhiOneNorm_def]
    rw [show (K : ℝ≥0∞) = ENNReal.ofReal (tauPhiOneConst * psiOrliczNorm 1 X μ) from
      ENNReal.ofReal_coe_nnreal.symm] at hle
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg tauPhiOneConst_pos.le hpos.le) hle

/-- **Reverse equivalence bound**: `eOrliczPsiNorm 1 X μ ≤ 5 * eTauPhiOneNorm X μ` on every
probability space. -/
theorem eOrliczPsiNorm_one_le_five_mul_eTauPhiOneNorm [IsProbabilityMeasure μ]
    (X : Ω → ℝ) : eOrliczPsiNorm 1 X μ ≤ 5 * eTauPhiOneNorm X μ := by
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
    eTauPhiOneNorm_def]
  refine le_iInf₂ fun K hK ↦ (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num))
    (Or.inl ENNReal.ofNat_ne_top)).mpr ?_
  rw [mul_comm]
  have hKpos : 0 < (K : ℝ) := hK.1
  have hc_pos : 0 < 5 * (K : ℝ) := by positivity
  have hX : AEStronglyMeasurable X μ := hK.aestronglyMeasurable
  rw [show (5 : ℝ≥0∞) * (K : ℝ≥0∞) = ENNReal.ofReal (5 * (K : ℝ)) by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat (n := 5),
      ← ENNReal.ofReal_mul (by positivity)]]
  rw [eOrliczPsiNorm_le_coe_iff_integral_exp_le_two hX zero_lt_one hc_pos]
  have ht1 : |(K : ℝ) * (K : ℝ)⁻¹| ≤ 1 := by rw [mul_inv_cancel₀ hKpos.ne', abs_one]
  have ht2 : |(K : ℝ) * (-(K : ℝ)⁻¹)| ≤ 1 := by
    rw [mul_neg, mul_inv_cancel₀ hKpos.ne', abs_neg, abs_one]
  obtain ⟨hint_pos, hmgf_pos⟩ := hK.2 (K : ℝ)⁻¹ ht1
  obtain ⟨hint_neg, hmgf_neg⟩ := hK.2 (-(K : ℝ)⁻¹) ht2
  have hmgf_pos' : mgf X μ (K : ℝ)⁻¹ ≤ Real.exp (1 / 2) := by
    simpa [mul_inv_cancel₀ hKpos.ne'] using hmgf_pos
  have hmgf_neg' : mgf X μ (-(K : ℝ)⁻¹) ≤ Real.exp (1 / 2) := by
    simpa [mul_neg, mul_inv_cancel₀ hKpos.ne'] using hmgf_neg
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  refine integral_exp_rpow_le_two_of_lintegral_term (B := 2 * Real.exp (1 / 2)) (r := 1 / 5)
    hX hc_pos (by positivity) (by norm_num) (by norm_num) (by linarith) fun k hk ↦ ?_
  have hpt : ∀ ω, (|X ω / (5 * (K : ℝ))| ^ (1 : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤
      (1 / 5 : ℝ) ^ k * (Real.exp ((K : ℝ)⁻¹ * X ω) + Real.exp (-(K : ℝ)⁻¹ * X ω)) := fun ω ↦ by
    rw [Real.rpow_one, abs_div, abs_of_pos hc_pos,
      show |X ω| / (5 * (K : ℝ)) = (1 / 5 : ℝ) * (|X ω| / (K : ℝ)) by ring,
      mul_pow, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpow := Real.pow_div_factorial_le_exp (|X ω| / (K : ℝ))
      (div_nonneg (abs_nonneg _) hKpos.le) k
    rcases le_total 0 (X ω) with hω | hω
    · exact hpow.trans (by
        rw [abs_of_nonneg hω, div_eq_inv_mul]; linarith [Real.exp_pos (-(K : ℝ)⁻¹ * X ω)])
    · exact hpow.trans (by
        rw [abs_of_nonpos hω, div_eq_inv_mul, mul_neg, neg_mul]
        linarith [Real.exp_pos ((K : ℝ)⁻¹ * X ω)])
  have hrhs_int : Integrable (fun ω ↦
      (1 / 5 : ℝ) ^ k * (Real.exp ((K : ℝ)⁻¹ * X ω) + Real.exp (-(K : ℝ)⁻¹ * X ω))) μ :=
    (hint_pos.add hint_neg).const_mul _
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt ω)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int (ae_of_all _ fun _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_add hint_pos hint_neg]
  exact (mul_le_mul_of_nonneg_left (add_le_add hmgf_pos' hmgf_neg') (by positivity)).trans_eq
    (by ring)

/-- Membership transfer `MemTauPhiOne X μ → MemOrliczPsi 1 X μ`. -/
theorem memOrliczPsi_one_of_memTauPhiOne [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemTauPhiOne X μ) : MemOrliczPsi 1 X μ := by
  rw [memOrliczPsi_iff_lt_top]
  exact (eOrliczPsiNorm_one_le_five_mul_eTauPhiOneNorm X).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (memTauPhiOne_iff_lt_top.mp hX))

/-- Real-valued reverse equivalence bound: `psiOrliczNorm 1 X μ ≤ 5 * tauPhiOneNorm X μ`. -/
theorem psiOrliczNorm_one_le_five_mul_tauPhiOneNorm [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemTauPhiOne X μ) : psiOrliczNorm 1 X μ ≤ 5 * tauPhiOneNorm X μ := by
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hX)
    (eOrliczPsiNorm_one_le_five_mul_eTauPhiOneNorm X)
  simpa [psiOrliczNorm_def, tauPhiOneNorm_def] using hto

/-- Exact characterization `MemTauPhiOne X μ ↔ MemOrliczPsi 1 X μ ∧ ∫ X = 0`. -/
theorem memTauPhiOne_iff_memOrliczPsi_one_and_integral_eq_zero [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) :
    MemTauPhiOne X μ ↔ MemOrliczPsi 1 X μ ∧ ∫ ω, X ω ∂μ = 0 :=
  ⟨fun h ↦ ⟨memOrliczPsi_one_of_memTauPhiOne h, integral_eq_zero_of_memTauPhiOne h⟩,
    fun ⟨hmem, hint0⟩ ↦ (tauPhiOneNorm_le_mul_psiOrliczNorm hX hmem hint0).1⟩

/-- Second-moment upper bound: for `X ∈ MemTauPhiOne`, `∫ X^2 ∂μ ≤ (tauPhiOneNorm X μ) ^ 2`. -/
theorem integral_sq_le_sq_tauPhiOneNorm [IsProbabilityMeasure μ]
    (hX : MemTauPhiOne X μ) : ∫ ω, X ω ^ 2 ∂μ ≤ (tauPhiOneNorm X μ) ^ 2 := by
  have hmem1 : MemOrliczPsi 1 X μ := memOrliczPsi_one_of_memTauPhiOne hX
  have hX_meas : AEStronglyMeasurable X μ := by
    obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, HasTauPhiOne X K μ := by
      by_contra hnone
      push Not at hnone
      have htop : eTauPhiOneNorm X μ = ⊤ := by
        rw [eTauPhiOneNorm_def]
        exact iInf_eq_top.mpr fun K ↦ iInf_eq_top.mpr fun hK ↦ absurd hK (hnone K)
      exact hX htop
    exact hK.aestronglyMeasurable
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ := (hmem1.memLp zero_lt_one hX_meas 2).integrable_sq
  suffices hK_sq : ∀ K : ℝ≥0, HasTauPhiOne X K μ → ∫ ω, X ω ^ 2 ∂μ ≤ (K : ℝ) ^ 2 by
    rcases eq_or_lt_of_le (tauPhiOneNorm_nonneg X μ) with hzero | _
    · have hae : X =ᵐ[μ] 0 := (tauPhiOneNorm_eq_zero_iff hX).mp hzero.symm
      have hae2 : (fun ω ↦ X ω ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := hae.mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hae2, integral_zero, ← hzero, sq, mul_zero]
    · have hle_all : ∀ ε : ℝ, 0 < ε → ∫ ω, X ω ^ 2 ∂μ ≤ (tauPhiOneNorm X μ + ε) ^ 2 := by
        intro ε hε
        set bound : ℝ≥0 := ⟨tauPhiOneNorm X μ + ε, add_nonneg (tauPhiOneNorm_nonneg X μ) hε.le⟩
        have hlt : eTauPhiOneNorm X μ < (bound : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hX, ← tauPhiOneNorm_def]
          exact ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos
            (tauPhiOneNorm_nonneg X μ) hε) |>.mpr (lt_add_of_pos_right _ hε)
        rw [eTauPhiOneNorm_def] at hlt
        obtain ⟨K, hK_lt⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hK, hK_lt'⟩ := iInf_lt_iff.mp hK_lt
        have hK_le : (K : ℝ) ≤ tauPhiOneNorm X μ + ε :=
          NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp hK_lt').le
        exact (hK_sq K hK).trans (pow_le_pow_left₀ K.coe_nonneg hK_le 2)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set ε : ℝ := min 1 (δ / (2 * tauPhiOneNorm X μ + 1))
      have hε0 : 0 < ε := lt_min zero_lt_one
        (div_pos hδ (by linarith [tauPhiOneNorm_nonneg X μ]))
      have h1 : ε ≤ 1 := min_le_left _ _
      have h2 : ε * (2 * tauPhiOneNorm X μ + 1) ≤ δ :=
        (le_div_iff₀ (by linarith [tauPhiOneNorm_nonneg X μ])).mp (min_le_right _ _)
      nlinarith [hle_all ε hε0]
  intro K hK
  have hKpos : 0 < (K : ℝ) := hK.1
  have hbd : ∀ t : ℝ, 0 < t → (K : ℝ) * t ≤ 1 →
      ∫ ω, X ω ^ 2 ∂μ ≤ (Real.exp ((K : ℝ) ^ 2 * t ^ 2 / 2) - 1) / (t ^ 2 / 2) := by
    intro t ht hKt
    have ht1 : |(K : ℝ) * t| ≤ 1 := by rwa [abs_of_nonneg (mul_nonneg hKpos.le ht.le)]
    have ht2 : |(K : ℝ) * (-t)| ≤ 1 := by rwa [mul_neg, abs_neg]
    obtain ⟨hint_p, hmgf_p⟩ := hK.2 t ht1
    obtain ⟨hint_n, hmgf_n⟩ := hK.2 (-t) ht2
    have hpt : ∀ ω, 1 + (t ^ 2 / 2) * X ω ^ 2 ≤
        (Real.exp (t * X ω) + Real.exp (-t * X ω)) / 2 := fun ω ↦ by
      have h := one_add_sq_div_two_le_avg_exp (t * X ω)
      rw [← neg_mul] at h
      nlinarith [show (t * X ω) ^ 2 / 2 = (t ^ 2 / 2) * X ω ^ 2 by ring]
    have hint_lhs : Integrable (fun ω ↦ 1 + (t ^ 2 / 2) * X ω ^ 2) μ :=
      (integrable_const _).add (hX2_int.const_mul _)
    have hint_rhs : Integrable (fun ω ↦ (Real.exp (t * X ω) + Real.exp (-t * X ω)) / 2) μ :=
      (hint_p.add hint_n).div_const 2
    have him := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ (t ^ 2 / 2) * X ω ^ 2)
        (integrable_const _) (hX2_int.const_mul _),
      integral_const, smul_eq_mul, show μ.real Set.univ = 1 by simp [measureReal_def], one_mul,
      integral_const_mul, integral_div, integral_add (f := fun ω ↦ Real.exp (t * X ω))
        (g := fun ω ↦ Real.exp (-t * X ω)) hint_p hint_n] at him
    have havg : (∫ ω, Real.exp (t * X ω) ∂μ + ∫ ω, Real.exp (-t * X ω) ∂μ) / 2 ≤
        Real.exp ((K : ℝ) ^ 2 * t ^ 2 / 2) := by
      rw [show ((K : ℝ) * t) ^ 2 / 2 = (K : ℝ) ^ 2 * t ^ 2 / 2 by ring] at hmgf_p
      rw [show ((K : ℝ) * (-t)) ^ 2 / 2 = (K : ℝ) ^ 2 * t ^ 2 / 2 by ring] at hmgf_n
      change (∫ ω, Real.exp (t * X ω) ∂μ) ≤ _ at hmgf_p
      change (∫ ω, Real.exp (-t * X ω) ∂μ) ≤ _ at hmgf_n
      linarith [hmgf_p, hmgf_n]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlim : Tendsto (fun t : ℝ ↦ (Real.exp ((K : ℝ) ^ 2 * t ^ 2 / 2) - 1) / (t ^ 2 / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((K : ℝ) ^ 2)) := by
    have hder : HasDerivAt (fun u : ℝ ↦ Real.exp ((K : ℝ) ^ 2 * u)) ((K : ℝ) ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((K : ℝ) ^ 2)).exp
    have hsl := hder.tendsto_slope_zero_right
    have hu : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      have hcont : Continuous (fun t : ℝ ↦ t ^ 2 / 2) := (continuous_pow 2).div_const 2
      have hten : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact ⟨hten.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ Set.mem_Ioi.mpr (by positivity)⟩
    refine (hsl.comp hu).congr' (eventually_nhdsWithin_of_forall fun t (_ : 0 < t) ↦ ?_)
    dsimp only [Function.comp_def, slope]
    rw [zero_add, mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div, ← mul_div_assoc]
  refine ge_of_tendsto hlim ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds (inv_pos.mpr hKpos)] with t ht ht0
  refine hbd t ht0 ?_
  calc (K : ℝ) * t ≤ (K : ℝ) * (K : ℝ)⁻¹ := mul_le_mul_of_nonneg_left ht.le hKpos.le
    _ = 1 := mul_inv_cancel₀ hKpos.ne'

end Equivalence

/-! ### Sub-exponential Bernstein average inequality and separation witnesses -/

section BernsteinAndWitnesses

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_exp_mul_finset_sum {ι : Type*} [IsProbabilityMeasure μ]
    {Z : ι → Ω → ℝ} (h_indep : iIndepFun Z μ) (h_meas : ∀ i, AEMeasurable (Z i) μ)
    {s : Finset ι} {u : ℝ} (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (u * Z i ω)) μ) :
    Integrable (fun ω ↦ Real.exp (u * ∑ i ∈ s, Z i ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi, Pi.add_apply, Finset.sum_apply] using
      (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi).symm.integrable_exp_mul_add
        (h_int i (Finset.mem_insert_self _ _))
        (by simpa [Finset.sum_apply] using ih fun j hj ↦ h_int j (Finset.mem_insert_of_mem hj))

/-- **Sub-exponential Bernstein inequality for averages (`phiOne` form)**:
for `n > 0` independent sub-exponential variables `X : Fin n → Ω → ℝ` with
`∀ i, psiOrliczNorm 1 (X i) μ ≤ K` and `t ≥ 0`,
`μ.real {ω | t ≤ |(1 / n) * ∑ i, (X i ω - ∫ X i)|} ≤ 2 * exp (-n * phiOne (t / (2 * √2 * K)))`.
-/
theorem iIndepFun.measureReal_abs_mean_sub_ge_le_phiOne [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (hmem : ∀ i, MemOrliczPsi 1 (X i) μ)
    {K t : ℝ} (hle : ∀ i, psiOrliczNorm 1 (X i) μ ≤ K) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
      2 * Real.exp (-(n : ℝ) * phiOne (t / (2 * tauPhiOneConst * K))) := by
  have hK0 : 0 ≤ K := (psiOrliczNorm_nonneg 1 (X ⟨0, hn⟩) μ).trans (hle ⟨0, hn⟩)
  rcases hK0.eq_or_lt with rfl | hKpos
  · rw [mul_zero, div_zero, phiOne_zero, mul_zero, Real.exp_zero, mul_one]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp [measureReal_def])
  · set Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
    set τ : ℝ := 2 * tauPhiOneConst * K
    have hτ : 0 < τ := mul_pos (mul_pos zero_lt_two tauPhiOneConst_pos) hKpos
    have hY_indep : iIndepFun Y μ :=
      h_indep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) fun _ ↦ measurable_id.sub_const _
    have hY_has : ∀ i : Fin n, HasTauPhiOne (Y i) τ μ := fun i ↦ by
      obtain ⟨hYi_mem, hYi_le⟩ := psiOrliczNorm_sub_integral_le_two_mul le_rfl (hX i) (hmem i)
      have hYi_mean : ∫ ω, Y i ω ∂μ = 0 := by
        have hXi_int : Integrable (X i) μ := (hmem i).integrable zero_lt_one (hX i)
        rw [show Y i = fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ from rfl,
          integral_sub hXi_int (integrable_const _), integral_const, smul_eq_mul,
          show μ.real Set.univ = 1 by simp [measureReal_def], one_mul, sub_self]
      have hYi_meas : AEStronglyMeasurable (Y i) μ := (hX i).sub aestronglyMeasurable_const
      refine (hasTauPhiOne_tauPhiOneConst_mul_of_psiOrliczNorm_le hYi_meas hYi_mem hYi_mean
        (by positivity) (hYi_le.trans (mul_le_mul_of_nonneg_left (hle i) zero_le_two))).mono
        (le_of_eq (by ring))
    have hbound : ∀ (Z : Fin n → Ω → ℝ), iIndepFun Z μ →
        (∀ i, HasTauPhiOne (Z i) τ μ) →
        μ.real {ω | t ≤ (1 / (n : ℝ)) * ∑ i : Fin n, Z i ω} ≤
          Real.exp (-(n : ℝ) * phiOne (t / τ)) := fun Z hZ_ind hZ_has ↦ by
      set v : ℝ := min (t / τ) 1
      set u : ℝ := (n : ℝ) * v / τ
      have hv0 : 0 ≤ v := le_min (div_nonneg ht hτ.le) zero_le_one
      have hv1 : v ≤ 1 := min_le_right _ _
      have hu0 : 0 ≤ u := by positivity
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hint_Z : ∀ i : Fin n,
          Integrable (fun ω ↦ Real.exp (u * ((1 / (n : ℝ)) * Z i ω))) μ ∧
            mgf (Z i) μ (u * (1 / (n : ℝ))) ≤ Real.exp (v ^ 2 / 2) := fun i ↦ by
        have harg : |τ * (u * (1 / (n : ℝ)))| ≤ 1 := by
          have heq : τ * (u * (1 / (n : ℝ))) = v := by dsimp [u]; field_simp [hτ.ne', hn0]
          rw [heq, abs_of_nonneg hv0]; exact hv1
        obtain ⟨hinti, hmgfi⟩ := (hZ_has i).2 (u * (1 / (n : ℝ))) harg
        refine ⟨hinti.congr (ae_of_all _ fun ω ↦ by simp only [mul_assoc]),
          hmgfi.trans_eq (by congr 1; dsimp [u]; field_simp [hτ.ne', hn0])⟩
      have hZ_meas : ∀ i : Fin n, AEMeasurable (Z i) μ := fun i ↦ (hZ_has i).aemeasurable
      have hind_scaled : iIndepFun (fun i ω ↦ (1 / (n : ℝ)) * Z i ω) μ :=
        hZ_ind.comp (fun _ x ↦ (1 / (n : ℝ)) * x) fun _ ↦ measurable_const_mul _
      have hint_sum :
          Integrable (fun ω ↦ Real.exp (u * ((1 / (n : ℝ)) * ∑ i : Fin n, Z i ω))) μ := by
        have hprod := integrable_exp_mul_finset_sum hind_scaled
          (fun i ↦ (hZ_meas i).const_mul _) (s := (Finset.univ : Finset (Fin n))) (u := u)
          fun i _ ↦ (hint_Z i).1
        refine hprod.congr (ae_of_all _ fun ω ↦ by simp only [Finset.mul_sum])
      have hmgf_sum : mgf (fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, Z i ω) μ u ≤
          Real.exp ((n : ℝ) * (v ^ 2 / 2)) := by
        rw [show (fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, Z i ω) =
          fun ω ↦ ∑ i : Fin n, (1 / (n : ℝ)) * Z i ω from funext fun ω ↦ Finset.mul_sum _ _ _]
        have hmgf_prod := hind_scaled.mgf_sum₀ (fun i ↦ (hZ_meas i).const_mul _)
          Finset.univ (t := u)
        rw [show (∑ i : Fin n, fun ω ↦ (1 / (n : ℝ)) * Z i ω) =
          fun ω ↦ ∑ i : Fin n, (1 / (n : ℝ)) * Z i ω from by ext ω; simp] at hmgf_prod
        rw [hmgf_prod]
        calc ∏ i : Fin n, mgf (fun ω ↦ (1 / (n : ℝ)) * Z i ω) μ u
            = ∏ i : Fin n, mgf (Z i) μ (u * (1 / (n : ℝ))) :=
              Finset.prod_congr rfl fun i _ ↦ by rw [mgf_const_mul, mul_comm (1 / (n : ℝ)) u]
          _ ≤ ∏ _i : Fin n, Real.exp (v ^ 2 / 2) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦ (hint_Z i).2
          _ = Real.exp ((n : ℝ) * (v ^ 2 / 2)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_natCast_mul]
      have hcher := measure_ge_le_exp_mul_mgf t hu0 hint_sum
      have hphi_eq : v * (t / τ) - v ^ 2 / 2 = phiOne (t / τ) := by
        rw [phiOne_def, abs_of_nonneg (div_nonneg ht hτ.le)]
        by_cases hle1 : t / τ ≤ 1
        · rw [ite_eq_left hle1, show v = t / τ from min_eq_left hle1]; ring
        · rw [ite_eq_right hle1, show v = 1 from min_eq_right (not_le.mp hle1).le]; ring
      refine hcher.trans ?_
      refine (mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add, ← hphi_eq]
      congr 1; dsimp [u]; field_simp [hτ.ne', hn0]; ring
    have hpos_tail := hbound Y hY_indep hY_has
    have hneg_tail := hbound (fun i ω ↦ -(Y i ω))
      (hY_indep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) fun i ↦ (hY_has i).neg
    have hset : {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, Y i ω|} =
        {ω | t ≤ (1 / (n : ℝ)) * ∑ i : Fin n, Y i ω} ∪
          {ω | t ≤ (1 / (n : ℝ)) * ∑ i : Fin n, -(Y i ω)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib, mul_neg]
      exact le_abs
    suffices h : μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, Y i ω|} ≤
        2 * Real.exp (-(n : ℝ) * phiOne (t / τ)) by simpa [Y] using h
    calc μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, Y i ω|}
        = μ.real ({ω | t ≤ (1 / (n : ℝ)) * ∑ i : Fin n, Y i ω} ∪
            {ω | t ≤ (1 / (n : ℝ)) * ∑ i : Fin n, -(Y i ω)}) := by rw [hset]
      _ ≤ μ.real {ω | t ≤ (1 / (n : ℝ)) * ∑ i : Fin n, Y i ω} +
            μ.real {ω | t ≤ (1 / (n : ℝ)) * ∑ i : Fin n, -(Y i ω)} := measureReal_union_le _ _
      _ ≤ Real.exp (-(n : ℝ) * phiOne (t / τ)) + Real.exp (-(n : ℝ) * phiOne (t / τ)) :=
          add_le_add hpos_tail hneg_tail
      _ = 2 * Real.exp (-(n : ℝ) * phiOne (t / τ)) := (two_mul _).symm

/-- **Sub-exponential Bernstein inequality for averages (`min` form)**:
for `n > 0` independent sub-exponential variables `X` with `∀ i, psiOrliczNorm 1 (X i) μ ≤ K` and
`t ≥ 0`, `μ.real {ω | t ≤ |(1/n) * ∑ i, (X i ω - ∫ X i)|} ≤ 2 * exp (-(n / 2) * min (u^2) u)`
where `u = t / (2 * tauPhiOneConst * K)`. -/
theorem iIndepFun.measureReal_abs_mean_sub_ge_le_min [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (hmem : ∀ i, MemOrliczPsi 1 (X i) μ)
    {K t : ℝ} (hle : ∀ i, psiOrliczNorm 1 (X i) μ ≤ K) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
      2 * Real.exp (-(n : ℝ) / 2 * min ((t / (2 * tauPhiOneConst * K)) ^ 2)
        (t / (2 * tauPhiOneConst * K))) := by
  have hK0 : 0 ≤ K := (psiOrliczNorm_nonneg 1 (X ⟨0, hn⟩) μ).trans (hle ⟨0, hn⟩)
  have hu0 : 0 ≤ t / (2 * tauPhiOneConst * K) := div_nonneg ht (by positivity [tauPhiOneConst_pos])
  refine (h_indep.measureReal_abs_mean_sub_ge_le_phiOne hn hX hmem hle ht).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have hphi := one_half_min_sq_self_le_phiOne (t / (2 * tauPhiOneConst * K))
  rw [abs_of_nonneg hu0] at hphi
  nlinarith

/-- Exact $\tau_{\varphi_1}$ norm of a Rademacher random variable:
`tauPhiOneNorm id TauCeti.Probability.rademacherMeasure = 1`. -/
theorem tauPhiOneNorm_id_rademacherMeasure :
    MemTauPhiOne id TauCeti.Probability.rademacherMeasure ∧
      tauPhiOneNorm id TauCeti.Probability.rademacherMeasure = 1 := by
  have hhas1 : HasTauPhiOne id 1 TauCeti.Probability.rademacherMeasure := by
    refine ⟨zero_lt_one, fun t _ ↦
      ⟨TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure t, ?_⟩⟩
    rw [TauCeti.Probability.mgf_id_rademacherMeasure t, one_mul]
    exact Real.cosh_le_exp_half_sq t
  have hle1 : eTauPhiOneNorm id TauCeti.Probability.rademacherMeasure ≤ 1 :=
    eTauPhiOneNorm_le_of_hasTauPhiOne (K := 1) hhas1
  have hmem : MemTauPhiOne id TauCeti.Probability.rademacherMeasure :=
    memTauPhiOne_iff_lt_top.mpr (hle1.trans_lt ENNReal.one_lt_top)
  have hreal_le : tauPhiOneNorm id TauCeti.Probability.rademacherMeasure ≤ 1 := by
    rw [tauPhiOneNorm_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
  have hsq_ge : (1 : ℝ) ≤ (tauPhiOneNorm id TauCeti.Probability.rademacherMeasure) ^ 2 := by
    have hsq := integral_sq_le_sq_tauPhiOneNorm hmem
    simpa [TauCeti.Probability.integral_pow_rademacherMeasure 2] using hsq
  have hge1 : (1 : ℝ) ≤ tauPhiOneNorm id TauCeti.Probability.rademacherMeasure := by
    nlinarith [tauPhiOneNorm_nonneg id TauCeti.Probability.rademacherMeasure]
  exact ⟨hmem, le_antisymm hreal_le hge1⟩

/-- Negative witness: constant `1` on any probability space is not in `MemTauPhiOne`. -/
theorem not_memTauPhiOne_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ MemTauPhiOne (fun _ : Ω ↦ (1 : ℝ)) μ := fun h ↦ by
  have h0 := integral_eq_zero_of_memTauPhiOne h
  simp only [integral_const, smul_eq_mul, show μ.real Set.univ = 1 by simp [measureReal_def],
    mul_one] at h0
  exact one_ne_zero h0

/-- Negative witness: heavy-tailed Pareto variables fail `MemTauPhiOne`. -/
theorem not_memTauPhiOne_id_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ¬ MemTauPhiOne id (paretoMeasure t r) := fun h ↦ by
  have : IsProbabilityMeasure (paretoMeasure t r) := isProbabilityMeasure_paretoMeasure ht hr
  exact not_memOrliczPsi_id_paretoMeasure ht hr zero_lt_one (memOrliczPsi_one_of_memTauPhiOne h)

/-- Nontrivial centered witness inside `MemTauPhiOne` (`rademacherMeasure`). -/
theorem exists_nontrivial_memTauPhiOne_witness :
    ∃ X : ℝ → ℝ, MemTauPhiOne X TauCeti.Probability.rademacherMeasure ∧
      tauPhiOneNorm X TauCeti.Probability.rademacherMeasure = 1 :=
  ⟨id, tauPhiOneNorm_id_rademacherMeasure⟩

/-- Nontrivial witness failing `MemTauPhiOne` (heavy-tailed `paretoMeasure`). -/
theorem exists_nontrivial_not_memTauPhiOne_witness :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (X : ℝ → ℝ), ¬ MemTauPhiOne X μ :=
  ⟨paretoMeasure 1 2, isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two,
    id, not_memTauPhiOne_id_paretoMeasure zero_lt_one zero_lt_two⟩

end BernsteinAndWitnesses

end ProbabilityTheory
