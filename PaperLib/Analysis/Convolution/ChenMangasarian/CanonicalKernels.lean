module

public import PaperLib.Analysis.Convolution.ChenMangasarian.AbsSmoothing
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Canonical Chen–Mangasarian Smoothing Kernels and Closed-Form Convolutions

This module formalizes the six canonical symmetric Chen–Mangasarian smoothing densities and
evaluates their first absolute moments, half-line cumulative integrals, and closed-form
convolutions with $|x|$:

1. **Positivity helper**: any symmetric smoothing density that is antitone on $[0, \infty)$ is
   strictly positive at $0$ (`MeasureTheory.IsSymmetricSmoothingDensity.pos_at_zero_of_antitone`).
2. **Compactly supported polynomial kernels on $[-1, 1]$**: `MeasureTheory.triweightKernel`,
   `MeasureTheory.biweightKernel`, and `MeasureTheory.epanechnikovKernel`, with support
   `(-1, 1)`, closed support `[-1, 1]`, first moments $35/128$, $5/16$, $3/8$, and piecewise
   polynomial closed forms for $\phi_{\rho_i}(\mu, x)$.
3. **Standard Gaussian kernel**: `ProbabilityTheory.gaussianPDFReal 0 1`, with first moment
   $\sqrt{2/\pi}$, half-line integral $\mathrm{erf}(S/\sqrt{2})/2$, and closed form
   $x\,\mathrm{erf}(x/(\sqrt{2}\mu)) + \sqrt{2/\pi}\,\mu\,e^{-x^2/(2\mu^2)}$.
4. **Standard logistic kernel**: `TauCeti.Probability.logisticPDFReal 0 1`, identified with the
   derivative of `Real.sigmoid`, with first moment $2\log 2$, half-line integral
   $\frac{1}{2}\tanh(S/2) = \frac{1 - e^{-S}}{2(1 + e^{-S})}$, and softplus-sum closed form
   $\mu(\log(1 + e^{-x/\mu}) + \log(1 + e^{x/\mu}))$.
5. **Algebraic ($\sqrt{2}$-rescaled Student-$t_2$) kernel**: `MeasureTheory.algebraicKernel`,
   defined by $2 / (x^2 + 4)^{3/2}$ (a $\sqrt{2}$-rescaling of the standard Student-$t_2$ density
   $(x^2 + 2)^{-3/2}$), with first moment $2$, half-line integral $\frac{S}{2\sqrt{S^2 + 4}}$,
   and closed form $\sqrt{4\mu^2 + x^2}$.

## Main declarations

- `MeasureTheory.IsSymmetricSmoothingDensity.pos_at_zero_of_antitone`,
  `MeasureTheory.triweightKernel`, `MeasureTheory.biweightKernel`,
  `MeasureTheory.epanechnikovKernel`, `MeasureTheory.algebraicKernel`,
  `MeasureTheory.gaussianPDFReal_zero_one_apply`,
  `MeasureTheory.continuous_gaussianPDFReal_zero_one`,
  `MeasureTheory.antitoneOn_gaussianPDFReal_zero_one_Ici`,
  `MeasureTheory.logisticPDFReal_zero_one_apply`,
  `MeasureTheory.logisticPDFReal_zero_one_eq_deriv_sigmoid`,
  `MeasureTheory.continuous_logisticPDFReal_zero_one`,
  `MeasureTheory.antitoneOn_logisticPDFReal_zero_one_Ici`,
  `MeasureTheory.isSymmetricSmoothingDensity_triweightKernel`,
  `MeasureTheory.isSymmetricSmoothingDensity_biweightKernel`,
  `MeasureTheory.isSymmetricSmoothingDensity_epanechnikovKernel`,
  `MeasureTheory.isSymmetricSmoothingDensity_gaussianPDFReal_zero_one`,
  `MeasureTheory.isSymmetricSmoothingDensity_logisticPDFReal_zero_one`,
  `MeasureTheory.isSymmetricSmoothingDensity_algebraicKernel`,
  `MeasureTheory.cmFirstMoment_triweightKernel`, `MeasureTheory.cmFirstMoment_biweightKernel`,
  `MeasureTheory.cmFirstMoment_epanechnikovKernel`, `MeasureTheory.cmFirstMoment_gaussianPDFReal`,
  `MeasureTheory.cmFirstMoment_logisticPDFReal`, `MeasureTheory.cmFirstMoment_algebraicKernel`,
  `MeasureTheory.two_mul_setIntegral_Icc_triweightKernel`,
  `MeasureTheory.two_mul_setIntegral_Icc_biweightKernel`,
  `MeasureTheory.two_mul_setIntegral_Icc_epanechnikovKernel`,
  `MeasureTheory.two_mul_setIntegral_Icc_gaussianPDFReal`,
  `MeasureTheory.two_mul_setIntegral_Icc_logisticPDFReal`,
  `MeasureTheory.two_mul_setIntegral_Icc_logisticPDFReal_eq_exp`,
  `MeasureTheory.two_mul_setIntegral_Icc_algebraicKernel`,
  `MeasureTheory.two_mul_setIntegral_Icc_algebraicKernel_eq_sqrt`,
  `MeasureTheory.cmAbsSmooth_triweightKernel_eq`, `MeasureTheory.cmAbsSmooth_biweightKernel_eq`,
  `MeasureTheory.cmAbsSmooth_epanechnikovKernel_eq`, `MeasureTheory.cmAbsSmooth_gaussianPDFReal_eq`,
  `MeasureTheory.cmAbsSmooth_logisticPDFReal_eq`, `MeasureTheory.cmAbsSmooth_algebraicKernel_eq`.

## References

* Jan Harold Alcantara, Chieu Thanh Nguyen, Takayuki Okuno, Akiko Takeda, Jein-Shan Chen,
  *Unified Smoothing Approach for Best Hyperparameter Selection Problem Using a Bilevel
  Optimization Strategy*, arXiv:2110.12630 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology

/-! ### Section 1: Positivity Helper and Shared Integral Infrastructure -/

section Helpers

namespace IsSymmetricSmoothingDensity

/-- Any symmetric smoothing density that is antitone on $[0, \infty)$ is strictly positive at
$0$. -/
theorem pos_at_zero_of_antitone {ρ : ℝ → ℝ} (hρ : IsSymmetricSmoothingDensity ρ)
    (hanti : AntitoneOn ρ (Ici 0)) : 0 < ρ 0 := by
  by_contra hle
  have h0 : ρ 0 = 0 := le_antisymm (not_lt.mp hle) (hρ.isFirstMomentDensity.nonneg 0)
  have hzero : EqOn ρ 0 (Ici 0) := fun x hx ↦
    le_antisymm ((hanti (le_refl 0) hx hx).trans_eq h0) (hρ.isFirstMomentDensity.nonneg x)
  have hint : ∫ x in Ici (0 : ℝ), ρ x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ici hzero]
    simp
  linarith [hρ.integral_Ici_zero]

end IsSymmetricSmoothingDensity

private lemma integrable_of_integrableOn_Ioi_of_even {f : ℝ → ℝ}
    (heven : ∀ x : ℝ, f (-x) = f x) (hf : IntegrableOn f (Ioi 0)) : Integrable f volume := by
  have hf_neg : IntegrableOn (fun x : ℝ ↦ f (-x)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hm : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [hm.integrableOn_map_iff]
    simp_rw [Function.comp_def, neg_neg, neg_preimage, neg_Iic, neg_zero]
    rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hf_Iic : IntegrableOn f (Iic 0) :=
    hf_neg.congr_fun (fun x _ ↦ heven x) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hf_Iic, hf⟩

private lemma integral_of_even_eq_two_mul_Ioi {f : ℝ → ℝ} (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have heq : f = fun x : ℝ ↦ f |x| := funext fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, heven x]
  conv_lhs => rw [heq]
  exact integral_comp_abs

private def unitBallPolyKernel (c : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if |x| ≤ 1 then c * (1 - x ^ 2) ^ k else 0

private lemma unitBallPolyKernel_eq_max_pow (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    unitBallPolyKernel c k x = c * (max (1 - x ^ 2) 0) ^ k := by
  rw [unitBallPolyKernel]
  split_ifs with hx
  · have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [max_eq_left (sub_nonneg.mpr hsq)]
  · have hsq : 1 < x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x, not_le.mp hx]
    rw [max_eq_right (sub_nonpos.mpr hsq.le), zero_pow (Nat.one_le_iff_ne_zero.mp hk), mul_zero]

private lemma continuous_unitBallPolyKernel (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Continuous (unitBallPolyKernel c k) := by
  have heq : unitBallPolyKernel c k = fun x : ℝ ↦ c * (max (1 - x ^ 2) 0) ^ k :=
    funext (unitBallPolyKernel_eq_max_pow c hk)
  rw [heq]
  fun_prop

private lemma antitoneOn_unitBallPolyKernel_Ici {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    AntitoneOn (unitBallPolyKernel c k) (Ici 0) := fun x hx y _ hxy ↦ by
  rw [unitBallPolyKernel_eq_max_pow c hk x, unitBallPolyKernel_eq_max_pow c hk y]
  have hsq : x ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [mem_Ici.mp hx]) hxy
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hsq 1) le_rfl) k) hc.le

private lemma support_unitBallPolyKernel {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    Function.support (unitBallPolyKernel c k) = Ioo (-1 : ℝ) 1 := by
  ext x
  rw [Function.mem_support, unitBallPolyKernel_eq_max_pow c hk, mem_Ioo]
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  constructor
  · intro hne
    have hpos : 0 < max (1 - x ^ 2) 0 := by
      by_contra hle
      exact hne (by rw [le_antisymm (not_lt.mp hle) (le_max_right _ _), zero_pow hk0, mul_zero])
    have h1 : x ^ 2 < 1 := by
      rcases lt_max_iff.mp hpos with h | h
      · linarith
      · exact absurd h (lt_irrefl 0)
    exact abs_lt.mp (by nlinarith [sq_abs x, abs_nonneg x])
  · intro ⟨hlo, hhi⟩
    have hpos : 0 < 1 - x ^ 2 := by nlinarith
    exact mul_ne_zero hc.ne' (pow_ne_zero k (by rw [max_eq_left hpos.le]; exact hpos.ne'))

private lemma tsupport_unitBallPolyKernel {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    tsupport (unitBallPolyKernel c k) = Icc (-1 : ℝ) 1 := by
  rw [tsupport, support_unitBallPolyKernel hc hk, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

private lemma unitBallPolyKernel_integrable {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (unitBallPolyKernel c k) volume ∧
      Integrable (fun x : ℝ ↦ |x| * unitBallPolyKernel c k x) volume := by
  have hnonneg : ∀ x : ℝ, 0 ≤ unitBallPolyKernel c k x := fun x ↦ by
    rw [unitBallPolyKernel_eq_max_pow c hk]
    exact mul_nonneg hc.le (pow_nonneg (le_max_right _ _) k)
  have hsupp : unitBallPolyKernel c k = (Icc (-1 : ℝ) 1).indicator (unitBallPolyKernel c k) := by
    ext x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, unitBallPolyKernel, ite_eq_right (mt abs_le.mp hx)]
  have hint : Integrable (unitBallPolyKernel c k) volume := by
    rw [hsupp]
    exact (continuous_unitBallPolyKernel c hk).continuousOn.integrableOn_Icc.integrable_indicator
      measurableSet_Icc
  have hint_abs : Integrable (fun x : ℝ ↦ |x| * unitBallPolyKernel c k x) volume := by
    refine hint.mono' ((continuous_abs.aestronglyMeasurable).mul hint.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hnonneg x)]
    by_cases hx : |x| ≤ 1
    · exact mul_le_of_le_one_left (hnonneg x) hx
    · rw [unitBallPolyKernel, ite_eq_right hx, mul_zero]
  exact ⟨hint, hint_abs⟩

private lemma isSymmetricSmoothingDensity_unitBallPolyKernel {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : 1 ≤ k) {G : ℝ → ℝ} (hG0 : G 0 = 0) (hG1 : G 1 = 1 / 2)
    (hGd : ∀ s : ℝ, HasDerivAt G (c * (1 - s ^ 2) ^ k) s) :
    IsSymmetricSmoothingDensity (unitBallPolyKernel c k) := by
  have heven : ∀ x : ℝ, unitBallPolyKernel c k (-x) = unitBallPolyKernel c k x := fun x ↦ by
    simp only [unitBallPolyKernel, abs_neg, neg_sq]
  have hnonneg : ∀ x : ℝ, 0 ≤ unitBallPolyKernel c k x := fun x ↦ by
    rw [unitBallPolyKernel_eq_max_pow c hk]
    exact mul_nonneg hc.le (pow_nonneg (le_max_right _ _) k)
  obtain ⟨hint, hint_abs⟩ := unitBallPolyKernel_integrable hc hk
  have hint_Ioi : ∫ x in Ioi (0 : ℝ), unitBallPolyKernel c k x = 1 / 2 := by
    rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.integrableOn.mono_set Ioc_subset_Ioi_self)
        (hint.integrableOn.mono_set (Ioi_subset_Ioi zero_le_one))]
    have hzero : ∫ x in Ioi (1 : ℝ), unitBallPolyKernel c k x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [unitBallPolyKernel, ite_eq_right (by linarith [mem_Ioi.mp hx, le_abs_self x])]
    have h01 : ∫ x in Ioc (0 : ℝ) 1, unitBallPolyKernel c k x =
        ∫ x in (0 : ℝ)..1, c * (1 - x ^ 2) ^ k := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [unitBallPolyKernel, ite_eq_left (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)]
    have hftc : ∫ x in (0 : ℝ)..1, c * (1 - x ^ 2) ^ k = G 1 - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hGd x)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [hzero, add_zero, h01, hftc, hG1, hG0, sub_zero]
  have hint_eq : ∫ x : ℝ, unitBallPolyKernel c k x = 1 := by
    rw [integral_of_even_eq_two_mul_Ioi heven, hint_Ioi]
    norm_num
  exact isSymmetricSmoothingDensity_iff.mpr
    ⟨isFirstMomentDensity_iff.mpr ⟨hint, hnonneg, hint_eq, hint_abs⟩, heven⟩

private lemma cmFirstMoment_unitBallPolyKernel {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    cmFirstMoment (unitBallPolyKernel c k) = c / (k + 1) := by
  have heven : ∀ x : ℝ, |(-x)| * unitBallPolyKernel c k (-x) = |x| * unitBallPolyKernel c k x :=
    fun x ↦ by simp only [abs_neg, unitBallPolyKernel, neg_sq]
  obtain ⟨_, hint_abs⟩ := unitBallPolyKernel_integrable hc hk
  rw [cmFirstMoment_apply, integral_of_even_eq_two_mul_Ioi heven,
    (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_abs.integrableOn.mono_set Ioc_subset_Ioi_self)
      (hint_abs.integrableOn.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hzero : ∫ x in Ioi (1 : ℝ), |x| * unitBallPolyKernel c k x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [unitBallPolyKernel, ite_eq_right (by linarith [mem_Ioi.mp hx, le_abs_self x]), mul_zero]
  have h01 : ∫ x in Ioc (0 : ℝ) 1, |x| * unitBallPolyKernel c k x =
      ∫ x in (0 : ℝ)..1, c * x * (1 - x ^ 2) ^ k := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [abs_of_pos hx.1, unitBallPolyKernel, ite_eq_left (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)]
    ring
  let F : ℝ → ℝ := fun x ↦ -(c / (2 * ((k : ℝ) + 1))) * (1 - x ^ 2) ^ (k + 1)
  have hF : ∀ x : ℝ, HasDerivAt F (c * x * (1 - x ^ 2) ^ k) x := fun x ↦ by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
      convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x) using 1
      ring
    have hpow := (hsub.pow (k + 1)).const_mul (-(c / (2 * ((k : ℝ) + 1))))
    convert hpow using 1
    have hkp1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hkp1]
  have hftc : ∫ x in (0 : ℝ)..1, c * x * (1 - x ^ 2) ^ k = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hzero, add_zero, h01, hftc]
  dsimp only [F]
  have hkp1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_sub]
  norm_num [one_pow]
  field_simp [hkp1]

private lemma two_mul_setIntegral_Icc_unitBallPolyKernel {c : ℝ} {k : ℕ}
    (hk : 1 ≤ k) {G : ℝ → ℝ} (hG0 : G 0 = 0) (hG1 : G 1 = 1 / 2)
    (hGd : ∀ s : ℝ, HasDerivAt G (c * (1 - s ^ 2) ^ k) s) {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, unitBallPolyKernel c k s = if S ≤ 1 then 2 * G S else 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS]
  split_ifs with hS1
  · have hcongr : ∫ s in (0 : ℝ)..S, unitBallPolyKernel c k s =
        ∫ s in (0 : ℝ)..S, c * (1 - s ^ 2) ^ k :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hS] at hs
        rw [unitBallPolyKernel, ite_eq_left (abs_le.mpr ⟨by linarith [hs.1], hs.2.trans hS1⟩)]
    have hftc : ∫ s in (0 : ℝ)..S, c * (1 - s ^ 2) ^ k = G S - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hGd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 S)
    rw [hcongr, hftc, hG0, sub_zero]
  · have hS1_lt : 1 < S := not_le.mp hS1
    have hsplit : (∫ s in (0 : ℝ)..S, unitBallPolyKernel c k s) =
        (∫ s in (0 : ℝ)..1, unitBallPolyKernel c k s) +
          ∫ s in (1 : ℝ)..S, unitBallPolyKernel c k s :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_unitBallPolyKernel c hk).intervalIntegrable 0 1)
        ((continuous_unitBallPolyKernel c hk).intervalIntegrable 1 S)).symm
    have h01 : ∫ s in (0 : ℝ)..1, unitBallPolyKernel c k s = 1 / 2 := by
      have hcongr : ∫ s in (0 : ℝ)..1, unitBallPolyKernel c k s =
          ∫ s in (0 : ℝ)..1, c * (1 - s ^ 2) ^ k :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le zero_le_one] at hs
          rw [unitBallPolyKernel, ite_eq_left (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hGd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 1), hG1, hG0, sub_zero]
    have h1S : ∫ s in (1 : ℝ)..S, unitBallPolyKernel c k s = 0 := by
      rw [intervalIntegral.integral_of_le hS1_lt.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [unitBallPolyKernel, ite_eq_right (by linarith [hs.1, le_abs_self s])]
    rw [hsplit, h01, h1S, add_zero]
    norm_num

private lemma cmAbsSmooth_unitBallPolyKernel_eq {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    {G P : ℝ → ℝ} (hG0 : G 0 = 0) (hG1 : G 1 = 1 / 2)
    (hGd : ∀ s : ℝ, HasDerivAt G (c * (1 - s ^ 2) ^ k) s)
    (hPeven : ∀ u : ℝ, P (-u) = P u) (hP0 : P 0 = c / (k + 1)) (hP1 : P 1 = 1)
    (hPd : ∀ u : ℝ, HasDerivAt P (2 * G u) u) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth (unitBallPolyKernel c k) μ x = if |x| ≤ μ then μ * P (x / μ) else |x| := by
  have hρ := isSymmetricSmoothingDensity_unitBallPolyKernel hc hk hG0 hG1 hGd
  have hPcont : Continuous P := continuous_iff_continuousAt.mpr fun u ↦ (hPd u).continuousAt
  let g : ℝ → ℝ := fun y ↦ if |y| ≤ μ then μ * P (y / μ) else |y|
  have heven : ∀ y : ℝ, g (-y) = g y := fun y ↦ by
    dsimp only [g]
    rw [abs_neg, neg_div, hPeven]
  have hg0 : g 0 = cmFirstMoment (unitBallPolyKernel c k) * μ := by
    dsimp only [g]
    rw [abs_zero, ite_eq_left hμ.le, zero_div, hP0, cmFirstMoment_unitBallPolyKernel hc hk,
      mul_comm]
  have hcont_g : Continuous g := by
    refine Continuous.if_le (continuous_const.mul (hPcont.comp (continuous_id.div_const μ)))
      continuous_abs continuous_abs continuous_const fun y hy ↦ ?_
    have hy_div : |y / μ| = 1 := by rw [abs_div, abs_of_pos hμ, hy, div_self hμ.ne']
    rcases abs_eq zero_le_one |>.mp hy_div with h1 | h1
    · rw [h1, hP1, mul_one, hy]
    · rw [show y / μ = -1 from h1, hPeven 1, hP1, mul_one, hy]
  have hderiv_poly : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ μ * P (t / μ)) (2 * G (y / μ)) y :=
    fun y ↦ by
      have hd := ((hPd (y / μ)).comp y ((hasDerivAt_id' y).div_const μ)).const_mul μ
      have hfun : (fun y ↦ μ * (P ∘ fun x ↦ x / μ) y) = fun t ↦ μ * P (t / μ) := rfl
      rw [hfun] at hd
      convert hd using 1
      field_simp [hμ.ne']
  have hderiv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt g (2 * ∫ s in Icc (0 : ℝ) (y / μ), unitBallPolyKernel c k s) y := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    rw [two_mul_setIntegral_Icc_unitBallPolyKernel hk hG0 hG1 hGd (div_pos hy0 hμ).le]
    rcases lt_trichotomy y μ with hlt | rfl | hgt
    · rw [ite_eq_left ((div_le_one hμ).mpr hlt.le)]
      refine (hderiv_poly y).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hy0 hlt] with t ht
      dsimp only [g]
      rw [ite_eq_left (abs_le.mpr ⟨by linarith [ht.1, hμ], ht.2.le⟩)]
    · rw [div_self hμ.ne', ite_eq_left le_rfl, hG1, mul_one_div, div_self two_ne_zero]
      have hleft : HasDerivWithinAt g 1 (Iic y) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ y * P (t / y)) 1 y := by
          simpa [div_self hy0.ne', hG1] using hderiv_poly y
        refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Icc_mem_nhdsLE hy0] with t ht
          dsimp only [g]
          rw [ite_eq_left (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)]
        · dsimp only [g]
          rw [ite_eq_left (abs_le.mpr ⟨by linarith, le_rfl⟩)]
      have hright : HasDerivWithinAt g 1 (Ici y) y := by
        refine (hasDerivAt_id' y).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
        · dsimp only [g]
          have hty : y ≤ t := mem_Ici.mp ht
          rcases eq_or_lt_of_le hty with rfl | hlt_t
          · rw [ite_eq_left (abs_le.mpr ⟨by linarith, le_rfl⟩), div_self hy0.ne', hP1, mul_one]
          · rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le hlt_t (le_abs_self t))),
              abs_of_pos (hy0.trans hlt_t)]
        · dsimp only [g]
          rw [ite_eq_left (abs_le.mpr ⟨by linarith, le_rfl⟩), div_self hy0.ne', hP1, mul_one]
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rw [ite_eq_right (not_le.mpr ((one_lt_div hμ).mpr hgt))]
      refine (hasDerivAt_id' y).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      have ht0 : 0 < t := hμ.trans (mem_Ioi.mp ht)
      dsimp only [g]
      rw [ite_eq_right (not_le.mpr (lt_of_lt_of_le (mem_Ioi.mp ht) (le_abs_self t))),
        abs_of_pos ht0]
  exact hρ.cmAbsSmooth_eq_of_hasDerivAt hμ heven hg0 hcont_g.continuousOn hderiv x

end Helpers

/-! ### Section 2: Compactly Supported Polynomial Kernels -/

section PolynomialKernels

/-- Symmetric triweight probability density
$\rho_1(x) = \frac{35}{32}(1 - x^2)^3 \mathbf{1}_{|x| \le 1}$ supported on $[-1, 1]$. -/
def triweightKernel (x : ℝ) : ℝ := if |x| ≤ 1 then (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 else 0

/-- Definitional formula for `MeasureTheory.triweightKernel`. -/
theorem triweightKernel_def :
    triweightKernel = fun x : ℝ ↦ if |x| ≤ 1 then (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 else 0 := by rfl

/-- Pointwise evaluation of `MeasureTheory.triweightKernel`. -/
@[simp, grind =]
theorem triweightKernel_apply (x : ℝ) :
    triweightKernel x = if |x| ≤ 1 then (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 else 0 := by rfl

private lemma triweightKernel_eq_unitBallPolyKernel :
    triweightKernel = unitBallPolyKernel (35 / 32) 3 := rfl

/-- Global continuity of `triweightKernel`. -/
theorem continuous_triweightKernel : Continuous triweightKernel := by
  rw [triweightKernel_eq_unitBallPolyKernel]
  exact continuous_unitBallPolyKernel (35 / 32) (by norm_num)

/-- Monotone decay of `triweightKernel` on $[0, \infty)$. -/
theorem antitoneOn_triweightKernel_Ici : AntitoneOn triweightKernel (Ici 0) := by
  rw [triweightKernel_eq_unitBallPolyKernel]
  exact antitoneOn_unitBallPolyKernel_Ici (by norm_num) (by norm_num)

/-- Open support `Function.support triweightKernel = (-1, 1)`. -/
theorem support_triweightKernel : Function.support triweightKernel = Ioo (-1 : ℝ) 1 := by
  rw [triweightKernel_eq_unitBallPolyKernel]
  exact support_unitBallPolyKernel (by norm_num) (by norm_num)

/-- Topological support `tsupport triweightKernel = [-1, 1]`. -/
theorem tsupport_triweightKernel : tsupport triweightKernel = Icc (-1 : ℝ) 1 := by
  rw [triweightKernel_eq_unitBallPolyKernel]
  exact tsupport_unitBallPolyKernel (by norm_num) (by norm_num)

private def triweightG (s : ℝ) : ℝ :=
  (35 / 32 : ℝ) * (s - s ^ 3 + 3 / 5 * s ^ 5 - 1 / 7 * s ^ 7)

private lemma triweightG_zero : triweightG 0 = 0 := by norm_num [triweightG]

private lemma triweightG_one : triweightG 1 = 1 / 2 := by norm_num [triweightG]

private lemma hasDerivAt_triweightG (s : ℝ) :
    HasDerivAt triweightG ((35 / 32 : ℝ) * (1 - s ^ 2) ^ 3) s := by
  have hd := (((((hasDerivAt_id' s).fun_sub (hasDerivAt_pow 3 s)).fun_add
    ((hasDerivAt_pow 5 s).const_mul (3 / 5 : ℝ))).fun_sub
      ((hasDerivAt_pow 7 s).const_mul (1 / 7 : ℝ))).const_mul (35 / 32 : ℝ))
  rw [show triweightG = fun y ↦
      (35 / 32 : ℝ) * (y - y ^ 3 + 3 / 5 * y ^ 5 - 1 / 7 * y ^ 7) from rfl]
  convert hd using 1
  ring

/-- `triweightKernel` is a symmetric smoothing density. -/
theorem isSymmetricSmoothingDensity_triweightKernel :
    IsSymmetricSmoothingDensity triweightKernel := by
  rw [triweightKernel_eq_unitBallPolyKernel]
  exact isSymmetricSmoothingDensity_unitBallPolyKernel (by norm_num) (by norm_num)
    triweightG_zero triweightG_one hasDerivAt_triweightG

/-- First absolute moment $\kappa(\rho_1) = 35 / 128$. -/
theorem cmFirstMoment_triweightKernel : cmFirstMoment triweightKernel = 35 / 128 := by
  rw [triweightKernel_eq_unitBallPolyKernel,
    cmFirstMoment_unitBallPolyKernel (by norm_num) (by norm_num)]
  norm_num

/-- Half-line cumulative integral of `triweightKernel` for $S \ge 0$. -/
theorem two_mul_setIntegral_Icc_triweightKernel {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, triweightKernel s =
      if S ≤ 1 then (35 / 16 : ℝ) * (S - S ^ 3 + 3 / 5 * S ^ 5 - 1 / 7 * S ^ 7) else 1 := by
  rw [triweightKernel_eq_unitBallPolyKernel,
    two_mul_setIntegral_Icc_unitBallPolyKernel (by norm_num)
      triweightG_zero triweightG_one hasDerivAt_triweightG hS]
  split_ifs
  · dsimp only [triweightG]; ring
  · rfl

/-- Closed-form triweight smoothing $\phi_{\rho_1}(\mu, x)$ for $\mu > 0$. -/
theorem cmAbsSmooth_triweightKernel_eq {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth triweightKernel μ x =
      if |x| ≤ μ then
        -(5 : ℝ) * x ^ 8 / (128 * μ ^ 7) + 7 * x ^ 6 / (32 * μ ^ 5) -
          35 * x ^ 4 / (64 * μ ^ 3) + 35 * x ^ 2 / (32 * μ) + 35 * μ / 128
      else |x| := by
  let P : ℝ → ℝ := fun u ↦
    -(5 / 128 : ℝ) * u ^ 8 + 7 / 32 * u ^ 6 - 35 / 64 * u ^ 4 + 35 / 32 * u ^ 2 + 35 / 128
  have hPd : ∀ u : ℝ, HasDerivAt P (2 * triweightG u) u := fun u ↦ by
    have hd := (((((hasDerivAt_pow 8 u).const_mul (-(5 / 128 : ℝ))).fun_add
      ((hasDerivAt_pow 6 u).const_mul (7 / 32 : ℝ))).fun_sub
        ((hasDerivAt_pow 4 u).const_mul (35 / 64 : ℝ))).fun_add
          ((hasDerivAt_pow 2 u).const_mul (35 / 32 : ℝ))).add_const (35 / 128 : ℝ)
    convert hd using 1
    dsimp only [triweightG]
    ring
  rw [triweightKernel_eq_unitBallPolyKernel,
    cmAbsSmooth_unitBallPolyKernel_eq (by norm_num) (by norm_num)
      triweightG_zero triweightG_one hasDerivAt_triweightG
      (fun u ↦ by dsimp only [P]; ring) (by norm_num [P]) (by norm_num [P]) hPd hμ x]
  split_ifs
  · dsimp only [P]
    field_simp [hμ.ne']
  · rfl

/-- Symmetric biweight (quartic) probability density
$\rho_2(x) = \frac{15}{16}(1 - x^2)^2 \mathbf{1}_{|x| \le 1}$ supported on $[-1, 1]$. -/
def biweightKernel (x : ℝ) : ℝ := if |x| ≤ 1 then (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2 else 0

/-- Definitional formula for `MeasureTheory.biweightKernel`. -/
theorem biweightKernel_def :
    biweightKernel = fun x : ℝ ↦ if |x| ≤ 1 then (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2 else 0 := by rfl

/-- Pointwise evaluation of `MeasureTheory.biweightKernel`. -/
@[simp, grind =]
theorem biweightKernel_apply (x : ℝ) :
    biweightKernel x = if |x| ≤ 1 then (15 / 16 : ℝ) * (1 - x ^ 2) ^ 2 else 0 := by rfl

private lemma biweightKernel_eq_unitBallPolyKernel :
    biweightKernel = unitBallPolyKernel (15 / 16) 2 := rfl

/-- Global continuity of `biweightKernel`. -/
theorem continuous_biweightKernel : Continuous biweightKernel := by
  rw [biweightKernel_eq_unitBallPolyKernel]
  exact continuous_unitBallPolyKernel (15 / 16) (by norm_num)

/-- Monotone decay of `biweightKernel` on $[0, \infty)$. -/
theorem antitoneOn_biweightKernel_Ici : AntitoneOn biweightKernel (Ici 0) := by
  rw [biweightKernel_eq_unitBallPolyKernel]
  exact antitoneOn_unitBallPolyKernel_Ici (by norm_num) (by norm_num)

/-- Open support `Function.support biweightKernel = (-1, 1)`. -/
theorem support_biweightKernel : Function.support biweightKernel = Ioo (-1 : ℝ) 1 := by
  rw [biweightKernel_eq_unitBallPolyKernel]
  exact support_unitBallPolyKernel (by norm_num) (by norm_num)

/-- Topological support `tsupport biweightKernel = [-1, 1]`. -/
theorem tsupport_biweightKernel : tsupport biweightKernel = Icc (-1 : ℝ) 1 := by
  rw [biweightKernel_eq_unitBallPolyKernel]
  exact tsupport_unitBallPolyKernel (by norm_num) (by norm_num)

private def biweightG (s : ℝ) : ℝ := (15 / 16 : ℝ) * (s - 2 / 3 * s ^ 3 + 1 / 5 * s ^ 5)

private lemma biweightG_zero : biweightG 0 = 0 := by norm_num [biweightG]

private lemma biweightG_one : biweightG 1 = 1 / 2 := by norm_num [biweightG]

private lemma hasDerivAt_biweightG (s : ℝ) :
    HasDerivAt biweightG ((15 / 16 : ℝ) * (1 - s ^ 2) ^ 2) s := by
  have hd := ((((hasDerivAt_id' s).fun_sub ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ))).fun_add
    ((hasDerivAt_pow 5 s).const_mul (1 / 5 : ℝ))).const_mul (15 / 16 : ℝ))
  rw [show biweightG = fun y ↦ (15 / 16 : ℝ) * (y - 2 / 3 * y ^ 3 + 1 / 5 * y ^ 5) from rfl]
  convert hd using 1
  ring

/-- `biweightKernel` is a symmetric smoothing density. -/
theorem isSymmetricSmoothingDensity_biweightKernel :
    IsSymmetricSmoothingDensity biweightKernel := by
  rw [biweightKernel_eq_unitBallPolyKernel]
  exact isSymmetricSmoothingDensity_unitBallPolyKernel (by norm_num) (by norm_num)
    biweightG_zero biweightG_one hasDerivAt_biweightG

/-- First absolute moment $\kappa(\rho_2) = 5 / 16$. -/
theorem cmFirstMoment_biweightKernel : cmFirstMoment biweightKernel = 5 / 16 := by
  rw [biweightKernel_eq_unitBallPolyKernel,
    cmFirstMoment_unitBallPolyKernel (by norm_num) (by norm_num)]
  norm_num

/-- Half-line cumulative integral of `biweightKernel` for $S \ge 0$. -/
theorem two_mul_setIntegral_Icc_biweightKernel {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, biweightKernel s =
      if S ≤ 1 then (15 / 8 : ℝ) * (S - 2 / 3 * S ^ 3 + 1 / 5 * S ^ 5) else 1 := by
  rw [biweightKernel_eq_unitBallPolyKernel,
    two_mul_setIntegral_Icc_unitBallPolyKernel (by norm_num)
      biweightG_zero biweightG_one hasDerivAt_biweightG hS]
  split_ifs
  · dsimp only [biweightG]; ring
  · rfl

/-- Closed-form biweight smoothing $\phi_{\rho_2}(\mu, x)$ for $\mu > 0$. -/
theorem cmAbsSmooth_biweightKernel_eq {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth biweightKernel μ x =
      if |x| ≤ μ then
        x ^ 6 / (16 * μ ^ 5) - 5 * x ^ 4 / (16 * μ ^ 3) + 15 * x ^ 2 / (16 * μ) + 5 * μ / 16
      else |x| := by
  let P : ℝ → ℝ := fun u ↦
    (1 / 16 : ℝ) * u ^ 6 - 5 / 16 * u ^ 4 + 15 / 16 * u ^ 2 + 5 / 16
  have hPd : ∀ u : ℝ, HasDerivAt P (2 * biweightG u) u := fun u ↦ by
    have hd := ((((hasDerivAt_pow 6 u).const_mul (1 / 16 : ℝ)).fun_sub
      ((hasDerivAt_pow 4 u).const_mul (5 / 16 : ℝ))).fun_add
        ((hasDerivAt_pow 2 u).const_mul (15 / 16 : ℝ))).add_const (5 / 16 : ℝ)
    convert hd using 1
    dsimp only [biweightG]
    ring
  rw [biweightKernel_eq_unitBallPolyKernel,
    cmAbsSmooth_unitBallPolyKernel_eq (by norm_num) (by norm_num)
      biweightG_zero biweightG_one hasDerivAt_biweightG
      (fun u ↦ by dsimp only [P]; ring) (by norm_num [P]) (by norm_num [P]) hPd hμ x]
  split_ifs
  · dsimp only [P]
    field_simp [hμ.ne']
  · rfl

/-- Symmetric Epanechnikov probability density
$\rho_3(x) = \frac{3}{4}(1 - x^2)\mathbf{1}_{|x| \le 1}$ supported on $[-1, 1]$. -/
def epanechnikovKernel (x : ℝ) : ℝ := if |x| ≤ 1 then (3 / 4 : ℝ) * (1 - x ^ 2) else 0

/-- Definitional formula for `MeasureTheory.epanechnikovKernel`. -/
theorem epanechnikovKernel_def :
    epanechnikovKernel = fun x : ℝ ↦ if |x| ≤ 1 then (3 / 4 : ℝ) * (1 - x ^ 2) else 0 := by rfl

/-- Pointwise evaluation of `MeasureTheory.epanechnikovKernel`. -/
@[simp, grind =]
theorem epanechnikovKernel_apply (x : ℝ) :
    epanechnikovKernel x = if |x| ≤ 1 then (3 / 4 : ℝ) * (1 - x ^ 2) else 0 := by rfl

private lemma epanechnikovKernel_eq_unitBallPolyKernel :
    epanechnikovKernel = unitBallPolyKernel (3 / 4) 1 := by
  ext x; simp [epanechnikovKernel, unitBallPolyKernel]

/-- Global continuity of `epanechnikovKernel`. -/
theorem continuous_epanechnikovKernel : Continuous epanechnikovKernel := by
  rw [epanechnikovKernel_eq_unitBallPolyKernel]
  exact continuous_unitBallPolyKernel (3 / 4) (by norm_num)

/-- Monotone decay of `epanechnikovKernel` on $[0, \infty)$. -/
theorem antitoneOn_epanechnikovKernel_Ici : AntitoneOn epanechnikovKernel (Ici 0) := by
  rw [epanechnikovKernel_eq_unitBallPolyKernel]
  exact antitoneOn_unitBallPolyKernel_Ici (by norm_num) (by norm_num)

/-- Open support `Function.support epanechnikovKernel = (-1, 1)`. -/
theorem support_epanechnikovKernel : Function.support epanechnikovKernel = Ioo (-1 : ℝ) 1 := by
  rw [epanechnikovKernel_eq_unitBallPolyKernel]
  exact support_unitBallPolyKernel (by norm_num) (by norm_num)

/-- Topological support `tsupport epanechnikovKernel = [-1, 1]`. -/
theorem tsupport_epanechnikovKernel : tsupport epanechnikovKernel = Icc (-1 : ℝ) 1 := by
  rw [epanechnikovKernel_eq_unitBallPolyKernel]
  exact tsupport_unitBallPolyKernel (by norm_num) (by norm_num)

private def epanechnikovG (s : ℝ) : ℝ := (3 / 4 : ℝ) * (s - s ^ 3 / 3)

private lemma epanechnikovG_zero : epanechnikovG 0 = 0 := by norm_num [epanechnikovG]

private lemma epanechnikovG_one : epanechnikovG 1 = 1 / 2 := by norm_num [epanechnikovG]

private lemma hasDerivAt_epanechnikovG (s : ℝ) :
    HasDerivAt epanechnikovG ((3 / 4 : ℝ) * (1 - s ^ 2) ^ 1) s := by
  have hd := ((hasDerivAt_id' s).fun_sub ((hasDerivAt_pow 3 s).div_const 3)).const_mul (3 / 4 : ℝ)
  rw [show epanechnikovG = fun y ↦ (3 / 4 : ℝ) * (y - y ^ 3 / 3) from rfl]
  convert hd using 1
  ring

/-- `epanechnikovKernel` is a symmetric smoothing density. -/
theorem isSymmetricSmoothingDensity_epanechnikovKernel :
    IsSymmetricSmoothingDensity epanechnikovKernel := by
  rw [epanechnikovKernel_eq_unitBallPolyKernel]
  exact isSymmetricSmoothingDensity_unitBallPolyKernel (by norm_num) (by norm_num)
    epanechnikovG_zero epanechnikovG_one hasDerivAt_epanechnikovG

/-- First absolute moment $\kappa(\rho_3) = 3 / 8$. -/
theorem cmFirstMoment_epanechnikovKernel : cmFirstMoment epanechnikovKernel = 3 / 8 := by
  rw [epanechnikovKernel_eq_unitBallPolyKernel,
    cmFirstMoment_unitBallPolyKernel (by norm_num) (by norm_num)]
  norm_num

/-- Half-line cumulative integral of `epanechnikovKernel` for $S \ge 0$. -/
theorem two_mul_setIntegral_Icc_epanechnikovKernel {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, epanechnikovKernel s =
      if S ≤ 1 then (3 / 2 : ℝ) * (S - S ^ 3 / 3) else 1 := by
  rw [epanechnikovKernel_eq_unitBallPolyKernel,
    two_mul_setIntegral_Icc_unitBallPolyKernel (by norm_num)
      epanechnikovG_zero epanechnikovG_one hasDerivAt_epanechnikovG hS]
  split_ifs
  · dsimp only [epanechnikovG]; ring
  · rfl

/-- Closed-form Epanechnikov smoothing $\phi_{\rho_3}(\mu, x)$ for $\mu > 0$. -/
theorem cmAbsSmooth_epanechnikovKernel_eq {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth epanechnikovKernel μ x =
      if |x| ≤ μ then -(x ^ 4) / (8 * μ ^ 3) + 3 * x ^ 2 / (4 * μ) + 3 * μ / 8 else |x| := by
  let P : ℝ → ℝ := fun u ↦ -(1 / 8 : ℝ) * u ^ 4 + 3 / 4 * u ^ 2 + 3 / 8
  have hPd : ∀ u : ℝ, HasDerivAt P (2 * epanechnikovG u) u := fun u ↦ by
    have hd := (((hasDerivAt_pow 4 u).const_mul (-(1 / 8 : ℝ))).fun_add
      ((hasDerivAt_pow 2 u).const_mul (3 / 4 : ℝ))).add_const (3 / 8 : ℝ)
    convert hd using 1
    dsimp only [epanechnikovG]
    ring
  rw [epanechnikovKernel_eq_unitBallPolyKernel,
    cmAbsSmooth_unitBallPolyKernel_eq (by norm_num) (by norm_num)
      epanechnikovG_zero epanechnikovG_one hasDerivAt_epanechnikovG
      (fun u ↦ by dsimp only [P]; ring) (by norm_num [P]) (by norm_num [P]) hPd hμ x]
  split_ifs
  · dsimp only [P]
    field_simp [hμ.ne']
  · rfl

end PolynomialKernels

/-! ### Section 3: Standard Gaussian Kernel -/

section GaussianKernel

/-- Pointwise evaluation of the standard Gaussian density
`ProbabilityTheory.gaussianPDFReal 0 1`. -/
theorem gaussianPDFReal_zero_one_apply (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]

/-- Global continuity of the standard Gaussian density. -/
theorem continuous_gaussianPDFReal_zero_one :
    Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
  have heq : ProbabilityTheory.gaussianPDFReal 0 1 =
      fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext gaussianPDFReal_zero_one_apply
  rw [heq]
  fun_prop

/-- Monotone decay of `ProbabilityTheory.gaussianPDFReal 0 1` on $[0, \infty)$. -/
theorem antitoneOn_gaussianPDFReal_zero_one_Ici :
    AntitoneOn (ProbabilityTheory.gaussianPDFReal 0 1) (Ici 0) :=
  TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1

/-- The standard Gaussian density is a symmetric smoothing density. -/
theorem isSymmetricSmoothingDensity_gaussianPDFReal_zero_one :
    IsSymmetricSmoothingDensity (ProbabilityTheory.gaussianPDFReal 0 1) := by
  have hint_abs :
      Integrable (fun x : ℝ ↦ |x| * ProbabilityTheory.gaussianPDFReal 0 1 x) volume := by
    have h1 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := fun x : ℝ ↦ |x|)).mp
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
    simpa only [smul_eq_mul, mul_comm] using h1
  exact isSymmetricSmoothingDensity_iff.mpr
    ⟨isFirstMomentDensity_iff.mpr ⟨ProbabilityTheory.integrable_gaussianPDFReal 0 1,
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero, hint_abs⟩,
      TauCeti.Probability.gaussianPDFReal_zero_neg 1⟩

/-- First absolute moment of the standard Gaussian density: $\kappa(\rho_4) = \sqrt{2/\pi}$. -/
theorem cmFirstMoment_gaussianPDFReal :
    cmFirstMoment (ProbabilityTheory.gaussianPDFReal 0 1) = √(2 / Real.pi) := by
  rw [cmFirstMoment_apply]
  have h := TauCeti.Probability.integral_abs_gaussianReal 1
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  simp only [smul_eq_mul, NNReal.coe_one, mul_one] at h
  simpa only [mul_comm] using h

/-- Half-line cumulative integral of the standard Gaussian density for $S \ge 0$:
$2 \int_0^S \rho_4(s)\,\mathrm{d}s = \mathrm{erf}(S/\sqrt{2})$. -/
theorem two_mul_setIntegral_Icc_gaussianPDFReal {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, ProbabilityTheory.gaussianPDFReal 0 1 s =
      TauCeti.Real.erf (S / √2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
    TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) 0 S]
  simp only [sub_zero, NNReal.coe_one, mul_one, zero_div, TauCeti.Real.erf_zero]
  ring

/-- Closed-form Gaussian smoothing $\phi_{\rho_4}(\mu, x)$ for $\mu > 0$. -/
theorem cmAbsSmooth_gaussianPDFReal_eq {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth (ProbabilityTheory.gaussianPDFReal 0 1) μ x =
      x * TauCeti.Real.erf (x / (√2 * μ)) +
        √(2 / Real.pi) * μ * Real.exp (-x ^ 2 / (2 * μ ^ 2)) := by
  let g : ℝ → ℝ := fun y ↦
    y * TauCeti.Real.erf (y / (√2 * μ)) + √(2 / Real.pi) * μ * Real.exp (-y ^ 2 / (2 * μ ^ 2))
  have heven : ∀ y : ℝ, g (-y) = g y := fun y ↦ by
    dsimp only [g]
    rw [neg_div, TauCeti.Real.erf_neg, neg_sq]
    ring
  have hg0 : g 0 = cmFirstMoment (ProbabilityTheory.gaussianPDFReal 0 1) * μ := by
    dsimp only [g]
    rw [zero_div, TauCeti.Real.erf_zero, zero_mul, zero_add, zero_pow two_ne_zero, neg_zero,
      zero_div, Real.exp_zero, mul_one, cmFirstMoment_gaussianPDFReal]
  have hcont : Continuous g := by fun_prop
  have hderiv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt g (2 * ∫ s in Icc (0 : ℝ) (y / μ), ProbabilityTheory.gaussianPDFReal 0 1 s) y := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    rw [two_mul_setIntegral_Icc_gaussianPDFReal (div_pos hy0 hμ).le, div_div, mul_comm μ √2]
    have herf : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf (t / (√2 * μ)))
        (2 / √Real.pi * Real.exp (-(y / (√2 * μ)) ^ 2) * (√2 * μ)⁻¹) y := by
      have hd := (TauCeti.Real.hasDerivAt_erf (y / (√2 * μ))).comp y
        ((hasDerivAt_id' y).div_const (√2 * μ))
      exact hd.congr_deriv (by ring)
    have h1 := (hasDerivAt_id' y).fun_mul herf
    have h2 : HasDerivAt (fun t : ℝ ↦ √(2 / Real.pi) * μ * Real.exp (-t ^ 2 / (2 * μ ^ 2)))
        (√(2 / Real.pi) * μ * (Real.exp (-y ^ 2 / (2 * μ ^ 2)) * (-(2 * y) / (2 * μ ^ 2)))) y := by
      have hexp := Real.hasDerivAt_exp (-y ^ 2 / (2 * μ ^ 2)) |>.comp y
        (((hasDerivAt_pow 2 y).fun_neg).div_const (2 * μ ^ 2))
      have hmul := hexp.const_mul (√(2 / Real.pi) * μ)
      have hfun : (fun x ↦ √(2 / Real.pi) * μ *
          (Real.exp ∘ fun t ↦ -t ^ 2 / (2 * μ ^ 2)) x) =
          fun t ↦ √(2 / Real.pi) * μ * Real.exp (-t ^ 2 / (2 * μ ^ 2)) := rfl
      rw [hfun] at hmul
      convert hmul using 1
      ring
    convert h1.fun_add h2 using 1
    have hsq2 : (y / (√2 * μ)) ^ 2 = y ^ 2 / (2 * μ ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have hsq_coeff : 2 / √Real.pi * (√2 * μ)⁻¹ = √(2 / Real.pi) / μ := by
      rw [Real.sqrt_div zero_le_two]
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr two_pos, hμ.ne']
      linarith [Real.mul_self_sqrt zero_le_two]
    rw [hsq2, show 2 / √Real.pi * Real.exp (-(y ^ 2 / (2 * μ ^ 2))) * (√2 * μ)⁻¹ =
        (2 / √Real.pi * (√2 * μ)⁻¹) * Real.exp (-y ^ 2 / (2 * μ ^ 2)) by rw [neg_div]; ring,
      hsq_coeff]
    field_simp [hμ.ne']
    ring
  exact isSymmetricSmoothingDensity_gaussianPDFReal_zero_one.cmAbsSmooth_eq_of_hasDerivAt hμ heven
    hg0 hcont.continuousOn hderiv x

end GaussianKernel

/-! ### Section 4: Standard Logistic Kernel -/

section LogisticKernel

/-- Pointwise evaluation of the standard logistic density
`TauCeti.Probability.logisticPDFReal 0 1`. -/
theorem logisticPDFReal_zero_one_apply (x : ℝ) :
    TauCeti.Probability.logisticPDFReal 0 1 x = Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by
  rw [TauCeti.Probability.logisticPDFReal_of_pos zero_lt_one, sub_zero, div_one, one_mul]

/-- Identification of `TauCeti.Probability.logisticPDFReal 0 1` with the derivative
$\sigma(x)(1 - \sigma(x))$ of `Real.sigmoid`. -/
theorem logisticPDFReal_zero_one_eq_deriv_sigmoid (x : ℝ) :
    TauCeti.Probability.logisticPDFReal 0 1 x = Real.sigmoid x * (1 - Real.sigmoid x) := by
  rw [TauCeti.Probability.logisticPDFReal_eq_sigmoid zero_lt_one, sub_zero, div_one, div_one]

/-- Global continuity of the standard logistic density. -/
theorem continuous_logisticPDFReal_zero_one :
    Continuous (TauCeti.Probability.logisticPDFReal 0 1) := by
  have heq : TauCeti.Probability.logisticPDFReal 0 1 =
      fun x : ℝ ↦ Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 :=
    funext logisticPDFReal_zero_one_apply
  rw [heq]
  exact (Real.continuous_exp.comp continuous_neg).div
    ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).pow 2)
    fun x ↦ pow_ne_zero 2 (add_pos one_pos (Real.exp_pos (-x))).ne'

private lemma logisticPDFReal_zero_one_pos (x : ℝ) :
    0 < TauCeti.Probability.logisticPDFReal 0 1 x :=
  TauCeti.Probability.logisticPDFReal_pos zero_lt_one 0 x

private lemma logisticPDFReal_zero_one_neg (x : ℝ) :
    TauCeti.Probability.logisticPDFReal 0 1 (-x) =
      TauCeti.Probability.logisticPDFReal 0 1 x := by
  rw [logisticPDFReal_zero_one_eq_deriv_sigmoid, logisticPDFReal_zero_one_eq_deriv_sigmoid,
    Real.sigmoid_neg]
  ring

/-- Monotone decay of `TauCeti.Probability.logisticPDFReal 0 1` on $[0, \infty)$. -/
theorem antitoneOn_logisticPDFReal_zero_one_Ici :
    AntitoneOn (TauCeti.Probability.logisticPDFReal 0 1) (Ici 0) := fun x hx y _ hxy ↦ by
  rw [logisticPDFReal_zero_one_eq_deriv_sigmoid, logisticPDFReal_zero_one_eq_deriv_sigmoid]
  have hx_half : (1 / 2 : ℝ) ≤ Real.sigmoid x := by
    simpa [Real.sigmoid_zero] using Real.sigmoid_le_iff.mpr hx
  have hxy_sig : Real.sigmoid x ≤ Real.sigmoid y := Real.sigmoid_le_iff.mpr hxy
  nlinarith

private lemma hasDerivAt_sigmoid_logisticPDFReal_zero_one (x : ℝ) :
    HasDerivAt Real.sigmoid (TauCeti.Probability.logisticPDFReal 0 1 x) x := by
  rw [logisticPDFReal_zero_one_eq_deriv_sigmoid]
  exact Real.hasDerivAt_sigmoid x

private lemma logisticPDFReal_zero_one_antideriv_Ioi :
    IntegrableOn (fun s : ℝ ↦ -s * TauCeti.Probability.logisticPDFReal 0 1 s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), -s * TauCeti.Probability.logisticPDFReal 0 1 s = -Real.log 2 := by
  let F : ℝ → ℝ := fun s ↦ s / (1 + Real.exp s) + Real.log (1 + Real.exp (-s))
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt F (-s * TauCeti.Probability.logisticPDFReal 0 1 s) s := fun s ↦ by
    have hden : 1 + Real.exp s ≠ 0 := (add_pos one_pos (Real.exp_pos s)).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ t / (1 + Real.exp t))
        ((1 * (1 + Real.exp s) - s * Real.exp s) / (1 + Real.exp s) ^ 2) s :=
      (hasDerivAt_id' s).fun_div ((Real.hasDerivAt_exp s).const_add 1) hden
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)))
        ((-Real.exp (-s)) / (1 + Real.exp (-s))) s := by
      have hexp := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_add 1
      dsimp only [Function.comp_def] at hexp
      exact (hexp.log (add_pos one_pos (Real.exp_pos (-s))).ne').congr_deriv (by ring)
    convert h1.fun_add h2 using 1
    rw [logisticPDFReal_zero_one_apply, Real.exp_neg]
    field_simp [(Real.exp_pos s).ne', hden]
    ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s / (1 + Real.exp s)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (g := fun s : ℝ ↦ 2 * Real.exp (-(s / 2)))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
        rw [Real.norm_of_nonneg (div_nonneg hs (by positivity))]
        have hexp : s ≤ 2 * Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
        calc s / (1 + Real.exp s) ≤ s / Real.exp s :=
              div_le_div_of_nonneg_left hs (Real.exp_pos s) (by linarith)
          _ ≤ (2 * Real.exp (s / 2)) / Real.exp s :=
              div_le_div_of_nonneg_right hexp (Real.exp_pos s).le
          _ = (2 * Real.exp (s / 2)) / (Real.exp (s / 2) * Real.exp (s / 2)) := by
              rw [← Real.exp_add, add_halves]
          _ = 2 * Real.exp (-(s / 2)) := by
              rw [Real.exp_neg]
              field_simp [(Real.exp_pos (s / 2)).ne']
      · have hhalf : Tendsto (fun s : ℝ ↦ -(s / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hhalf).const_mul (2 : ℝ)
    have h2 : Tendsto (fun s : ℝ ↦ Real.log (1 + Real.exp (-s))) atTop (𝓝 0) := by
      have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 + Real.exp (-s))) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp
          (by simpa using tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero)
      simpa [Real.log_one] using hlog
    simpa only [add_zero] using h1.add h2
  have hnonpos : ∀ s ∈ Ioi (0 : ℝ), -s * TauCeti.Probability.logisticPDFReal 0 1 s ≤ 0 :=
    fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mem_Ioi.mp hs).le)
      (logisticPDFReal_zero_one_pos s).le
  have hint := integrableOn_Ioi_deriv_of_nonpos' (fun s _ ↦ hF_deriv s) hnonpos hF_lim
  have hval := integral_Ioi_of_hasDerivAt_of_nonpos' (fun s _ ↦ hF_deriv s) hnonpos hF_lim
  have hF0 : F 0 = Real.log 2 := by
    dsimp only [F]
    norm_num [Real.exp_zero]
  rw [hF0, zero_sub] at hval
  exact ⟨hint, hval⟩

/-- The standard logistic density is a symmetric smoothing density. -/
theorem isSymmetricSmoothingDensity_logisticPDFReal_zero_one :
    IsSymmetricSmoothingDensity (TauCeti.Probability.logisticPDFReal 0 1) := by
  have hint : Integrable (TauCeti.Probability.logisticPDFReal 0 1) volume :=
    TauCeti.Probability.integrable_logisticPDFReal 0 1
  have hint_val : ∫ x : ℝ, TauCeti.Probability.logisticPDFReal 0 1 x = 1 := by
    rw [integral_of_even_eq_two_mul_Ioi logisticPDFReal_zero_one_neg,
      integral_Ioi_of_hasDerivAt_of_nonneg'
        (fun x _ ↦ hasDerivAt_sigmoid_logisticPDFReal_zero_one x)
        (fun x _ ↦ (logisticPDFReal_zero_one_pos x).le) Real.tendsto_sigmoid_atTop,
      Real.sigmoid_zero]
    norm_num
  have hint_abs_Ioi :
      IntegrableOn (fun s : ℝ ↦ |s| * TauCeti.Probability.logisticPDFReal 0 1 s) (Ioi 0) :=
    (logisticPDFReal_zero_one_antideriv_Ioi.1.neg).congr_fun (fun s hs ↦ by
      rw [Pi.neg_apply, abs_of_pos (mem_Ioi.mp hs)]
      ring) measurableSet_Ioi
  have hint_abs :
      Integrable (fun x : ℝ ↦ |x| * TauCeti.Probability.logisticPDFReal 0 1 x) volume :=
    integrable_of_integrableOn_Ioi_of_even (fun x ↦ by
      simp only [abs_neg, logisticPDFReal_zero_one_neg]) hint_abs_Ioi
  exact isSymmetricSmoothingDensity_iff.mpr
    ⟨isFirstMomentDensity_iff.mpr ⟨hint, TauCeti.Probability.logisticPDFReal_nonneg 0 1,
      hint_val, hint_abs⟩, logisticPDFReal_zero_one_neg⟩

/-- First absolute moment of the standard logistic density: $\kappa(\rho_5) = 2\log 2$. -/
theorem cmFirstMoment_logisticPDFReal :
    cmFirstMoment (TauCeti.Probability.logisticPDFReal 0 1) = 2 * Real.log 2 := by
  have heven : ∀ x : ℝ,
      |(-x)| * TauCeti.Probability.logisticPDFReal 0 1 (-x) =
        |x| * TauCeti.Probability.logisticPDFReal 0 1 x := fun x ↦ by
    simp only [abs_neg, logisticPDFReal_zero_one_neg]
  have hint_pos :
      ∫ s in Ioi (0 : ℝ), |s| * TauCeti.Probability.logisticPDFReal 0 1 s = Real.log 2 := by
    have hcongr : ∫ s in Ioi (0 : ℝ), |s| * TauCeti.Probability.logisticPDFReal 0 1 s =
        ∫ s in Ioi (0 : ℝ), -(-s * TauCeti.Probability.logisticPDFReal 0 1 s) :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [abs_of_pos (mem_Ioi.mp hs)]; ring
    rw [hcongr, integral_neg, logisticPDFReal_zero_one_antideriv_Ioi.2, neg_neg]
  rw [cmFirstMoment_apply, integral_of_even_eq_two_mul_Ioi heven, hint_pos]

private lemma tanh_half_eq_one_sub_exp_div (S : ℝ) :
    Real.tanh (S / 2) = (1 - Real.exp (-S)) / (1 + Real.exp (-S)) := by
  rw [Real.tanh_eq]
  have hexp1 : Real.exp (S / 2) = (Real.exp (-(S / 2)))⁻¹ := by
    rw [← Real.exp_neg, neg_neg]
  have hexp2 : Real.exp (-S) = Real.exp (-(S / 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [hexp1, hexp2]
  field_simp [(Real.exp_pos (-(S / 2))).ne']

/-- Half-line cumulative integral of the standard logistic density in exponential ratio form for
$S \ge 0$. -/
theorem two_mul_setIntegral_Icc_logisticPDFReal_eq_exp {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, TauCeti.Probability.logisticPDFReal 0 1 s =
      (1 - Real.exp (-S)) / (1 + Real.exp (-S)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_sigmoid_logisticPDFReal_zero_one s)
      (continuous_logisticPDFReal_zero_one.intervalIntegrable 0 S),
    Real.sigmoid_zero, Real.sigmoid_def]
  have hden : 1 + Real.exp (-S) ≠ 0 := (add_pos one_pos (Real.exp_pos (-S))).ne'
  field_simp [hden]
  ring

/-- Half-line cumulative integral of the standard logistic density in hyperbolic tangent form for
$S \ge 0$: $2 \int_0^S \rho_5(s)\,\mathrm{d}s = \tanh(S/2)$. -/
theorem two_mul_setIntegral_Icc_logisticPDFReal {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, TauCeti.Probability.logisticPDFReal 0 1 s = Real.tanh (S / 2) := by
  rw [two_mul_setIntegral_Icc_logisticPDFReal_eq_exp hS, tanh_half_eq_one_sub_exp_div]

/-- Closed-form logistic smoothing $\phi_{\rho_5}(\mu, x)$ for $\mu > 0$. -/
theorem cmAbsSmooth_logisticPDFReal_eq {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth (TauCeti.Probability.logisticPDFReal 0 1) μ x =
      μ * (Real.log (1 + Real.exp (-x / μ)) + Real.log (1 + Real.exp (x / μ))) := by
  let g : ℝ → ℝ := fun y ↦
    μ * (Real.log (1 + Real.exp (-y / μ)) + Real.log (1 + Real.exp (y / μ)))
  have heven : ∀ y : ℝ, g (-y) = g y := fun y ↦ by
    dsimp only [g]
    rw [neg_neg, neg_div, add_comm]
  have hg0 : g 0 = cmFirstMoment (TauCeti.Probability.logisticPDFReal 0 1) * μ := by
    dsimp only [g]
    rw [neg_zero, zero_div, Real.exp_zero, cmFirstMoment_logisticPDFReal]
    norm_num
    ring
  have hcont : Continuous g := by
    refine continuous_const.mul (Continuous.add ?_ ?_)
    · exact Real.continuousOn_log.comp_continuous (by fun_prop) fun y ↦
        (add_pos one_pos (Real.exp_pos (-y / μ))).ne'
    · exact Real.continuousOn_log.comp_continuous (by fun_prop) fun y ↦
        (add_pos one_pos (Real.exp_pos (y / μ))).ne'
  have hderiv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt g
        (2 * ∫ s in Icc (0 : ℝ) (y / μ), TauCeti.Probability.logisticPDFReal 0 1 s) y := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    rw [two_mul_setIntegral_Icc_logisticPDFReal_eq_exp (div_pos hy0 hμ).le]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t / μ)))
        ((-(1 / μ) * Real.exp (-y / μ)) / (1 + Real.exp (-y / μ))) y := by
      have hd := ((Real.hasDerivAt_exp (-y / μ)).comp y
        ((hasDerivAt_neg y).div_const μ)).const_add 1
      dsimp only [Function.comp_def] at hd
      exact (hd.log (add_pos one_pos (Real.exp_pos (-y / μ))).ne').congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (t / μ)))
        (((1 / μ) * Real.exp (y / μ)) / (1 + Real.exp (y / μ))) y := by
      have hd := ((Real.hasDerivAt_exp (y / μ)).comp y
        ((hasDerivAt_id' y).div_const μ)).const_add 1
      dsimp only [Function.comp_def] at hd
      exact (hd.log (add_pos one_pos (Real.exp_pos (y / μ))).ne').congr_deriv (by ring)
    convert (h1.fun_add h2).const_mul μ using 1
    have hexp_inv : Real.exp (y / μ) = (Real.exp (-y / μ))⁻¹ := by
      rw [neg_div, Real.exp_neg, inv_inv]
    rw [hexp_inv]
    have hpos1 : Real.exp (-y / μ) ≠ 0 := (Real.exp_pos (-y / μ)).ne'
    have hpos2 : 1 + Real.exp (-y / μ) ≠ 0 := (add_pos one_pos (Real.exp_pos (-y / μ))).ne'
    have hpos3 : 1 + (Real.exp (-y / μ))⁻¹ ≠ 0 := by positivity
    rw [neg_div]
    field_simp [hμ.ne', hpos1, hpos2, hpos3]
    ring
  exact isSymmetricSmoothingDensity_logisticPDFReal_zero_one.cmAbsSmooth_eq_of_hasDerivAt hμ heven
    hg0 hcont.continuousOn hderiv x

end LogisticKernel

/-! ### Section 5: Algebraic ($\sqrt{2}$-Rescaled Student-$t_2$) Kernel -/

section AlgebraicKernel

/-- Symmetric algebraic ($\sqrt{2}$-rescaled Student-$t_2$) probability density
$\rho_6(x) = \frac{2}{(x^2 + 4)^{3/2}}$ (rescaled from the standard Student-$t_2$ density
$(x^2 + 2)^{-3/2}$). -/
def algebraicKernel (x : ℝ) : ℝ := 2 / (x ^ 2 + 4) ^ ((3 : ℝ) / 2)

/-- Definitional formula for `MeasureTheory.algebraicKernel`. -/
theorem algebraicKernel_def :
    algebraicKernel = fun x : ℝ ↦ 2 / (x ^ 2 + 4) ^ ((3 : ℝ) / 2) := by rfl

/-- Pointwise evaluation of `MeasureTheory.algebraicKernel`. -/
@[simp, grind =]
theorem algebraicKernel_apply (x : ℝ) :
    algebraicKernel x = 2 / (x ^ 2 + 4) ^ ((3 : ℝ) / 2) := by rfl

private lemma algebraicKernel_eq_div_mul_sqrt (x : ℝ) :
    algebraicKernel x = 2 / ((x ^ 2 + 4) * √(x ^ 2 + 4)) := by
  rw [algebraicKernel_apply, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by positivity : 0 < x ^ 2 + 4), Real.rpow_one, Real.sqrt_eq_rpow]

/-- Global continuity of `algebraicKernel`. -/
theorem continuous_algebraicKernel : Continuous algebraicKernel := by
  have heq : algebraicKernel = fun x : ℝ ↦ 2 / ((x ^ 2 + 4) * √(x ^ 2 + 4)) :=
    funext algebraicKernel_eq_div_mul_sqrt
  rw [heq]
  exact continuous_const.div (by fun_prop) fun x ↦ by positivity

/-- Strict positivity of `algebraicKernel`. -/
theorem algebraicKernel_pos (x : ℝ) : 0 < algebraicKernel x := by
  rw [algebraicKernel_apply]
  positivity

private lemma algebraicKernel_neg (x : ℝ) : algebraicKernel (-x) = algebraicKernel x := by
  simp only [algebraicKernel_apply, neg_sq]

/-- Monotone decay of `algebraicKernel` on $[0, \infty)$. -/
theorem antitoneOn_algebraicKernel_Ici : AntitoneOn algebraicKernel (Ici 0) :=
  fun x hx y _ hxy ↦ by
    rw [algebraicKernel_apply, algebraicKernel_apply]
    have hsq : x ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [mem_Ici.mp hx]) hxy
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))

private lemma hasDerivAt_algebraicG (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (2 * √(t ^ 2 + 4))) (algebraicKernel s) s := by
  have hs4 : 0 < s ^ 2 + 4 := by positivity
  have hsqrt : HasDerivAt (fun t : ℝ ↦ 2 * √(t ^ 2 + 4)) (2 * s / √(s ^ 2 + 4)) s := by
    have hd := (HasDerivAt.sqrt ((hasDerivAt_pow 2 s).add_const 4) hs4.ne').const_mul 2
    convert hd using 1
    field_simp [(Real.sqrt_pos.mpr hs4).ne']
    ring
  have hquot := (hasDerivAt_id' s).fun_div hsqrt (by positivity : 2 * √(s ^ 2 + 4) ≠ 0)
  convert hquot using 1
  rw [algebraicKernel_eq_div_mul_sqrt]
  have hsq : √(s ^ 2 + 4) ^ 2 = s ^ 2 + 4 := Real.sq_sqrt hs4.le
  field_simp [(Real.sqrt_pos.mpr hs4).ne']
  nlinarith [hsq]

private lemma tendsto_algebraicG_atTop :
    Tendsto (fun s : ℝ ↦ s / (2 * √(s ^ 2 + 4))) atTop (𝓝 (1 / 2)) := by
  have hdiv : Tendsto (fun s : ℝ ↦ 1 + 4 / s ^ 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ ↦ 4 / s ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hlim : Tendsto (fun s : ℝ ↦ 1 / (2 * √(1 + 4 / s ^ 2))) atTop (𝓝 (1 / 2)) := by
    have hsqrt : Tendsto (fun s : ℝ ↦ √(1 + 4 / s ^ 2)) atTop (𝓝 1) := by
      have hcomp : Tendsto (fun s : ℝ ↦ √(1 + 4 / s ^ 2)) atTop (𝓝 √1) :=
        (Real.continuous_sqrt.continuousAt.tendsto).comp hdiv
      simpa only [Real.sqrt_one] using hcomp
    have hinv : Tendsto (fun s : ℝ ↦ (2 * √(1 + 4 / s ^ 2))⁻¹) atTop (𝓝 ((2 * 1)⁻¹)) :=
      (hsqrt.const_mul 2).inv₀ (by norm_num)
    simpa only [one_div, mul_one] using hinv
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hsq : √(s ^ 2 + 4) = s * √(1 + 4 / s ^ 2) := by
    rw [show s ^ 2 + 4 = s ^ 2 * (1 + 4 / s ^ 2) by field_simp [hs0.ne'],
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs0.le]
  rw [hsq]
  field_simp [hs0.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 1 + 4 / s ^ 2)).ne']

private lemma algebraicKernel_firstMoment_Ioi :
    IntegrableOn (fun s : ℝ ↦ s * algebraicKernel s) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s * algebraicKernel s = 1 := by
  let B : ℝ → ℝ := fun s ↦ -2 / √(s ^ 2 + 4)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (s * algebraicKernel s) s := fun s ↦ by
    have hs4 : 0 < s ^ 2 + 4 := by positivity
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 + 4)) (s / √(s ^ 2 + 4)) s := by
      convert HasDerivAt.sqrt ((hasDerivAt_pow 2 s).add_const 4) hs4.ne' using 1
      ring
    have hinv := (hasDerivAt_const s (-2 : ℝ)).fun_div hsqrt (Real.sqrt_pos.mpr hs4).ne'
    convert hinv using 1
    rw [algebraicKernel_eq_div_mul_sqrt]
    have hsq : √(s ^ 2 + 4) ^ 2 = s ^ 2 + 4 := Real.sq_sqrt hs4.le
    field_simp [(Real.sqrt_pos.mpr hs4).ne']
    rw [hsq]
    ring
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun s : ℝ ↦ 2 / s) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_id))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hle : s ≤ √(s ^ 2 + 4) := calc
      s = √(s ^ 2) := (Real.sqrt_sq hs0.le).symm
      _ ≤ √(s ^ 2 + 4) := Real.sqrt_le_sqrt (by linarith)
    dsimp only [B]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos two_pos,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    exact div_le_div_of_nonneg_left zero_le_two hs0 hle
  have hnonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ s * algebraicKernel s := fun s hs ↦
    mul_nonneg (mem_Ioi.mp hs).le (algebraicKernel_pos s).le
  have hint := integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hB_deriv s) hnonneg hB_lim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ ↦ hB_deriv s) hnonneg hB_lim
  have hB0 : B 0 = -1 := by
    dsimp only [B]
    rw [zero_pow two_ne_zero, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  rw [hB0, sub_neg_eq_add, zero_add] at hval
  exact ⟨hint, hval⟩

/-- `algebraicKernel` is a symmetric smoothing density. -/
theorem isSymmetricSmoothingDensity_algebraicKernel :
    IsSymmetricSmoothingDensity algebraicKernel := by
  have hint_Ioi : IntegrableOn algebraicKernel (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hasDerivAt_algebraicG s)
      (fun s _ ↦ (algebraicKernel_pos s).le) tendsto_algebraicG_atTop
  have hint : Integrable algebraicKernel volume :=
    integrable_of_integrableOn_Ioi_of_even algebraicKernel_neg hint_Ioi
  have hint_val : ∫ x : ℝ, algebraicKernel x = 1 := by
    rw [integral_of_even_eq_two_mul_Ioi algebraicKernel_neg,
      integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ ↦ hasDerivAt_algebraicG s)
        (fun s _ ↦ (algebraicKernel_pos s).le) tendsto_algebraicG_atTop,
      zero_div, sub_zero]
    norm_num
  have hint_abs_Ioi : IntegrableOn (fun s : ℝ ↦ |s| * algebraicKernel s) (Ioi 0) :=
    algebraicKernel_firstMoment_Ioi.1.congr_fun
      (fun s hs ↦ by rw [abs_of_pos (mem_Ioi.mp hs)]) measurableSet_Ioi
  have hint_abs : Integrable (fun x : ℝ ↦ |x| * algebraicKernel x) volume :=
    integrable_of_integrableOn_Ioi_of_even (fun x ↦ by
      simp only [abs_neg, algebraicKernel_neg]) hint_abs_Ioi
  exact isSymmetricSmoothingDensity_iff.mpr
    ⟨isFirstMomentDensity_iff.mpr ⟨hint, fun x ↦ (algebraicKernel_pos x).le, hint_val, hint_abs⟩,
      algebraicKernel_neg⟩

/-- First absolute moment of `algebraicKernel`: $\kappa(\rho_6) = 2$. -/
theorem cmFirstMoment_algebraicKernel : cmFirstMoment algebraicKernel = 2 := by
  have heven : ∀ x : ℝ, |(-x)| * algebraicKernel (-x) = |x| * algebraicKernel x := fun x ↦ by
    simp only [abs_neg, algebraicKernel_neg]
  have hint_pos : ∫ s in Ioi (0 : ℝ), |s| * algebraicKernel s = 1 := by
    have hcongr : ∫ s in Ioi (0 : ℝ), |s| * algebraicKernel s =
        ∫ s in Ioi (0 : ℝ), s * algebraicKernel s :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [abs_of_pos (mem_Ioi.mp hs)]
    rw [hcongr, algebraicKernel_firstMoment_Ioi.2]
  rw [cmFirstMoment_apply, integral_of_even_eq_two_mul_Ioi heven, hint_pos]
  norm_num

/-- Half-line cumulative integral of `algebraicKernel` for $S \ge 0$:
$2 \int_0^S \rho_6(s)\,\mathrm{d}s = \frac{S}{\sqrt{S^2 + 4}}$. -/
theorem two_mul_setIntegral_Icc_algebraicKernel {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, algebraicKernel s = S / √(S ^ 2 + 4) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_algebraicG s)
      (continuous_algebraicKernel.intervalIntegrable 0 S),
    zero_div, sub_zero]
  field_simp

/-- Half-line cumulative integral of `algebraicKernel` in radical form for $S \ge 0$:
$2 \int_0^S \rho_6(s)\,\mathrm{d}s = \sqrt{1 - \frac{4}{4 + S^2}}$. -/
theorem two_mul_setIntegral_Icc_algebraicKernel_eq_sqrt {S : ℝ} (hS : 0 ≤ S) :
    2 * ∫ s in Icc (0 : ℝ) S, algebraicKernel s = √(1 - 4 / (4 + S ^ 2)) := by
  rw [two_mul_setIntegral_Icc_algebraicKernel hS]
  have h1 : 0 ≤ S / √(S ^ 2 + 4) := div_nonneg hS (Real.sqrt_nonneg _)
  have h2 : 0 ≤ √(1 - 4 / (4 + S ^ 2)) := Real.sqrt_nonneg _
  refine (sq_eq_sq₀ h1 h2).mp ?_
  have hsub : 0 ≤ 1 - 4 / (4 + S ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith [sq_nonneg S]
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hsub]
  field_simp [(by positivity : 4 + S ^ 2 ≠ 0)]
  ring

/-- Closed-form algebraic smoothing $\phi_{\rho_6}(\mu, x) = \sqrt{4\mu^2 + x^2}$ for $\mu > 0$. -/
theorem cmAbsSmooth_algebraicKernel_eq {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth algebraicKernel μ x = √(4 * μ ^ 2 + x ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ √(4 * μ ^ 2 + y ^ 2)
  have heven : ∀ y : ℝ, g (-y) = g y := fun y ↦ by simp only [g, neg_sq]
  have hg0 : g 0 = cmFirstMoment algebraicKernel * μ := by
    dsimp only [g]
    rw [zero_pow two_ne_zero, add_zero, show 4 * μ ^ 2 = (2 * μ) ^ 2 by ring,
      Real.sqrt_sq (mul_pos two_pos hμ).le, cmFirstMoment_algebraicKernel]
  have hcont : Continuous g := by fun_prop
  have hderiv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt g (2 * ∫ s in Icc (0 : ℝ) (y / μ), algebraicKernel s) y := by
    intro y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    rw [two_mul_setIntegral_Icc_algebraicKernel (div_pos hy0 hμ).le]
    have hpos : 0 < 4 * μ ^ 2 + y ^ 2 := by positivity
    have hd := HasDerivAt.sqrt ((hasDerivAt_pow 2 y).const_add (4 * μ ^ 2)) hpos.ne'
    convert hd using 1
    have hsq : √((y / μ) ^ 2 + 4) = √(4 * μ ^ 2 + y ^ 2) / μ := by
      rw [show (y / μ) ^ 2 + 4 = (4 * μ ^ 2 + y ^ 2) / μ ^ 2 by field_simp [hμ.ne']; ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hμ.le]
    rw [hsq]
    field_simp [hμ.ne', (Real.sqrt_pos.mpr hpos).ne']
    ring
  exact isSymmetricSmoothingDensity_algebraicKernel.cmAbsSmooth_eq_of_hasDerivAt hμ heven hg0
    hcont.continuousOn hderiv x

end AlgebraicKernel

end MeasureTheory
