module

public import PaperLib.Statistics.TimeSeries.MMixing

import PaperLib.Probability.Moments.Rosenthal
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Moment Inequalities, Covariance Decay, and Autocovariance Summability for $M_p$-Mixing

This module develops real-valued $L^p$ seminorm and moment bridges, centered block-approximation
$L^q$ bounds, polynomial lag-covariance decay, absolute and signed summability of autocovariances,
uniform finite-subset $L^2(\mu)$ sum bounds, and the real-integral Rosenthal moment inequality on
$[2, \infty)$ for two-sided strictly stationary $M_p$-mixing time series, together with nontrivial
positive and negative autocovariance-summability witnesses.

## Main declarations

- `ProbabilityTheory.eLpNorm_toReal_eq_integral_rpow`,
  `ProbabilityTheory.integral_rpow_eq_eLpNorm_toReal_rpow`,
  `ProbabilityTheory.eLpNorm_toReal_add_le`, `ProbabilityTheory.eLpNorm_toReal_sub_le`,
  `ProbabilityTheory.eLpNorm_toReal_finsetSum_le`,
  `ProbabilityTheory.eLpNorm_two_toReal_eq_sqrt_integral_sq`,
  `ProbabilityTheory.integral_sq_eq_eLpNorm_two_toReal_sq`: real-valued $L^q(\mu)$ norm, moment,
  and Minkowski triangle-inequality bridges.
- `ProbabilityTheory.exists_rate_rpow_bound`,
  `ProbabilityTheory.IsMMixingFamily.eLpNorm_toReal_sub_centered_approx_le`: global $m^{-A}$ rate
  domination for $m \ge 1$ from $O(m^{-A})$ asymptotics and centered approximation $L^q(\mu)$ error
  bound $2 \varrho_m$.
- `ProbabilityTheory.IsIntStationary.abs_covariance_le_of_isMMixingWith`: lag-$h$ covariance decay
  $|\mathrm{Cov}_\mu(X_0, X_h)| \le C |h|^{-A}$ ($|h| \ge 3$) for strictly stationary $M_p$-mixing
  processes ($p \ge 2$) with $\varrho_m = O(m^{-A})$ ($A > 0$).
- `ProbabilityTheory.IsIntStationary.summable_abs_autocovariance_of_isMMixingWith`,
  `ProbabilityTheory.IsIntStationary.summable_autocovariance_of_isMMixingWith`,
  `ProbabilityTheory.IsIntStationary.integral_sum_sq_le_of_isMMixingWith`: absolute and signed
  summability of `ProbabilityTheory.autocovariance X μ` when $A > 1$, and uniform finite-subset
  $L^2(\mu)$ sum bound $\int (\sum_{t \in s} X_t)^2 \, d\mu \le (\sum_h |\gamma_X(h)|) |s|$.
- `ProbabilityTheory.exists_rosenthal_integral_rpow_sum_le`: universe-polymorphic real-integral
  Rosenthal moment inequality on $[2, \infty)$ for mutually independent centered $L^q(\mu)$ random
  variables.
- `ProbabilityTheory.exists_nontrivial_mMixing_summable_autocovariance`,
  `ProbabilityTheory.exists_nontrivial_stationary_not_summable_autocovariance`: positive and
  negative witnesses on `[Nontrivial]` probability spaces.

## References

* Nadezhda Gribkova, Mengqi Wang, Ričardas Zitikis, *Fundamentals of non-parametric statistical
  inference for integrated quantiles*, arXiv:2501.17722 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Real Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Real-Valued $L^p$ Norm, Moment, and Centered Approximation Lemmas -/

section LpAndCenteredApprox

/-- Real-valued $L^q(\mu)$ seminorm identity `(eLpNorm f (ofReal q) μ).toReal = (∫ |f|^q ∂μ)^(1/q)`
for any almost-everywhere strongly measurable real function and $q > 0$. -/
theorem eLpNorm_toReal_eq_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal = (∫ ω, |f ω| ^ q ∂μ) ^ (1 / q) := by
  have hlp := lpNorm_eq_integral_norm_rpow_toReal (p := ENNReal.ofReal q)
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hf
  rw [← toReal_eLpNorm, ENNReal.toReal_ofReal hq.le, ← one_div] at hlp
  simpa only [Real.norm_eq_abs] using hlp

/-- Real $q$-th absolute moment identity `∫ |f|^q ∂μ = ((eLpNorm f (ofReal q) μ).toReal)^q` for
$f \in L^q(\mu)$ and $q > 0$. -/
theorem integral_rpow_eq_eLpNorm_toReal_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) μ) :
    ∫ ω, |f ω| ^ q ∂μ = ((eLpNorm f (ENNReal.ofReal q) μ).toReal) ^ q := by
  have hnn : 0 ≤ ∫ ω, |f ω| ^ q ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [eLpNorm_toReal_eq_integral_rpow hq hf.aestronglyMeasurable, ← Real.rpow_mul hnn,
    one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Real-valued Minkowski subadditivity for `eLpNorm ... .toReal` on $L^p(\mu)$ ($1 \le p$). -/
theorem eLpNorm_toReal_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) (hg : MemLp g p μ) :
    (eLpNorm (fun ω ↦ f ω + g ω) p μ).toReal ≤
      (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal := by
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) (μ := μ) hp)
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at hto

/-- Real-valued Minkowski difference bound for `eLpNorm ... .toReal` on $L^p(\mu)$ ($1 \le p$). -/
theorem eLpNorm_toReal_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) (hg : MemLp g p μ) :
    (eLpNorm (fun ω ↦ f ω - g ω) p μ).toReal ≤
      (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal := by
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (f := f) (g := g) (μ := μ) hp)
  rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at hto

/-- Real-valued finite-sum Minkowski inequality for `eLpNorm ... .toReal` on $L^p(\mu)$
($1 \le p$). -/
theorem eLpNorm_toReal_finsetSum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, MemLp (F i) p μ) :
    (eLpNorm (fun ω ↦ ∑ i ∈ s, F i ω) p μ).toReal ≤ ∑ i ∈ s, (eLpNorm (F i) p μ).toReal := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have ha := hF a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, MemLp (F i) p μ := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [show (fun ω ↦ ∑ i ∈ insert a t, F i ω) = fun ω ↦ F a ω + ∑ i ∈ t, F i ω by
        ext ω; simp [Finset.sum_insert hat], Finset.sum_insert hat]
    exact (eLpNorm_toReal_add_le hp ha (memLp_finsetSum t ht)).trans (add_le_add le_rfl (ih ht))

/-- Real-valued $L^2(\mu)$ seminorm identity `(eLpNorm f 2 μ).toReal = √(∫ f^2 ∂μ)`. -/
theorem eLpNorm_two_toReal_eq_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = √(∫ ω, f ω ^ 2 ∂μ) := by
  have h2eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := eLpNorm_toReal_eq_integral_rpow (by norm_num : (0 : ℝ) < 2)
    (h2eq.symm ▸ hf).aestronglyMeasurable
  rw [h2eq, ← Real.sqrt_eq_rpow] at h
  exact h.trans (congrArg Real.sqrt (integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only; rw [Real.rpow_two, sq_abs])))

/-- Second-moment identity `∫ f^2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2` for $f \in L^2(\mu)$. -/
theorem integral_sq_eq_eLpNorm_two_toReal_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, f ω ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hf,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma abs_covariance_le_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    |cov[U, V; μ]| ≤ (eLpNorm U 2 μ).toReal * (eLpNorm V 2 μ).toReal := by
  have h2eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  let U₀ : Ω → ℝ := fun ω ↦ U ω - ∫ ω', U ω' ∂μ
  let V₀ : Ω → ℝ := fun ω ↦ V ω - ∫ ω', V ω' ∂μ
  have hU₀ : MemLp U₀ (ENNReal.ofReal 2) μ := h2eq.symm ▸ hU.sub (memLp_const (∫ ω', U ω' ∂μ))
  have hV₀ : MemLp V₀ (ENNReal.ofReal 2) μ := h2eq.symm ▸ hV.sub (memLp_const (∫ ω', V ω' ∂μ))
  have hhold := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hU₀ hV₀
  have habs : |cov[U, V; μ]| ≤ ∫ ω, ‖U₀ ω‖ * ‖V₀ ω‖ ∂μ :=
    abs_integral_le_integral_abs.trans_eq (integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only [U₀, V₀]; rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))
  have hsub_le : ∀ {W : Ω → ℝ}, MemLp W 2 μ →
      (∫ ω, ‖W ω - ∫ ω', W ω' ∂μ‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ (eLpNorm W 2 μ).toReal := by
    intro W hW
    have h1 : ∫ ω, ‖W ω - ∫ ω', W ω' ∂μ‖ ^ (2 : ℝ) ∂μ = Var[W; μ] := by
      rw [variance_eq_integral hW.aemeasurable]
      exact integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
    have h2 : Var[W; μ] ≤ (eLpNorm W 2 μ).toReal ^ 2 := by
      have hv := variance_eq_sub hW
      have hpi : ∫ ω, (W ^ 2) ω ∂μ = ∫ ω, W ω ^ 2 ∂μ := rfl
      rw [hpi, integral_sq_eq_eLpNorm_two_toReal_sq hW] at hv; linarith [sq_nonneg (∫ ω, W ω ∂μ)]
    rw [h1, ← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq ENNReal.toReal_nonneg)
  exact habs.trans (hhold.trans (mul_le_mul (hsub_le hU) (hsub_le hV)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) ENNReal.toReal_nonneg))

/-- Converts an asymptotic bound `ϱ =O[atTop] (m ↦ m ^ (-A))` on a sequence nonnegative for
$m \ge 1$ into a global constant $C \ge 0$ with $\varrho_m \le C m^{-A}$ for every $m \ge 1$. -/
theorem exists_rate_rpow_bound {ϱ : ℕ → ℝ} {A : ℝ}
    (hnn : ∀ m : ℕ, 1 ≤ m → 0 ≤ ϱ m) (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ϱ m ≤ C * (m : ℝ) ^ (-A) := by
  obtain ⟨c, hc⟩ := hO.bound; obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  let S := Finset.Icc 1 N; let B := S.fold max (max c 0) (fun m ↦ ϱ m / (m : ℝ) ^ (-A))
  have hB_ge_c : max c 0 ≤ B := by
    dsimp only [B]; induction S using Finset.induction with
    | empty => exact le_rfl
    | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih
  refine ⟨B, (le_max_right c 0).trans hB_ge_c, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ (-A) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  by_cases hmN : N ≤ m
  · have h := hN m hmN; rw [Real.norm_of_nonneg (hnn m hm), Real.norm_of_nonneg hm_pos.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_left c 0).trans hB_ge_c) hm_pos.le)
  · have hle : ϱ m / (m : ℝ) ^ (-A) ≤ B := by
      dsimp only [B]; have hmS : m ∈ S := Finset.mem_Icc.mpr ⟨hm, by omega⟩; revert hmS
      refine Finset.induction_on S (by simp) fun a s _ ih hmem ↦ ?_
      rw [Finset.fold_insert_idem]
      exact (Finset.mem_insert.mp hmem).elim (fun h ↦ h ▸ le_max_left _ _) fun hs ↦
        (ih hs).trans (le_max_right _ _)
    rwa [div_le_iff₀ hm_pos] at hle

/-- On a probability space, centering an $M_q$-mixing approximation $\Psi_t^{(m)}$ when
$\int X_t \, d\mu = 0$ incurs at most a factor of $2$ in the $L^q(\mu)$ approximation error:
$\|X_t - (\Psi_t^{(m)} - \int \Psi_t^{(m)} \, d\mu)\|_{L^q(\mu)} \le 2 \varrho_m$. -/
theorem IsMMixingFamily.eLpNorm_toReal_sub_centered_approx_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : ℝ} {X : ℤ → Ω → ℝ} {Ψ : ℕ → ℤ → Ω → ℝ} {ϱ : ℕ → ℝ}
    (hfam : IsMMixingFamily q X μ Ψ ϱ) {m : ℕ} (hm : 1 ≤ m) (t : ℤ)
    (hmean_t : ∫ ω, X t ω ∂μ = 0) :
    (eLpNorm (fun ω ↦ X t ω - (Ψ m t ω - ∫ ω', Ψ m t ω' ∂μ)) (ENNReal.ofReal q) μ).toReal ≤
      2 * ϱ m := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hfam.one_le_exponent
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hfam.one_le_exponent
  have hint_diff : |∫ ω', Ψ m t ω' ∂μ| ≤ ϱ m := by
    rw [show ∫ ω', Ψ m t ω' ∂μ = ∫ ω', (Ψ m t ω' - X t ω') ∂μ by
      rw [integral_sub ((hfam.memLp_approx hm t).integrable hq1)
        ((hfam.memLp_process t).integrable hq1), hmean_t, sub_zero]]
    have h1 := abs_integral_le_integral_abs (f := fun ω' ↦ Ψ m t ω' - X t ω') (μ := μ)
    have hmeas_diff : AEStronglyMeasurable (fun ω' ↦ X t ω' - Ψ m t ω') μ :=
      ((hfam.memLp_process t).sub (hfam.memLp_approx hm t)).aestronglyMeasurable
    have h2 : ∫ ω', |Ψ m t ω' - X t ω'| ∂μ =
        (eLpNorm (fun ω' ↦ X t ω' - Ψ m t ω') 1 μ).toReal := by
      have h := eLpNorm_toReal_eq_integral_rpow zero_lt_one hmeas_diff
      rw [ENNReal.ofReal_one, div_one] at h; simp only [Real.rpow_one] at h
      rw [h]; exact integral_congr_ae (.of_forall fun _ ↦ abs_sub_comm _ _)
    have h3 : (eLpNorm (fun ω' ↦ X t ω' - Ψ m t ω') 1 μ).toReal ≤
        (eLpNorm (fun ω' ↦ X t ω' - Ψ m t ω') (ENNReal.ofReal q) μ).toReal :=
      ENNReal.toReal_mono ((hfam.memLp_process t).sub (hfam.memLp_approx hm t)).eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le hq1)
    linarith [hfam.eLpNorm_toReal_le hm t]
  have hconst_le : (eLpNorm (fun _ : Ω ↦ ∫ ω', Ψ m t ω' ∂μ) (ENNReal.ofReal q) μ).toReal ≤ ϱ m := by
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.mpr hq_pos).ne' (NeZero.ne μ),
      measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    exact hint_diff
  rw [show (fun ω ↦ X t ω - (Ψ m t ω - ∫ ω', Ψ m t ω' ∂μ)) =
      fun ω ↦ (X t ω - Ψ m t ω) + (∫ ω', Ψ m t ω' ∂μ) by ext ω; ring]
  have htri := eLpNorm_toReal_add_le (f := fun ω ↦ X t ω - Ψ m t ω)
    (g := fun _ ↦ ∫ ω', Ψ m t ω' ∂μ) hq1
    ((hfam.memLp_process t).sub (hfam.memLp_approx hm t)) (memLp_const _)
  linarith [hfam.eLpNorm_toReal_le hm t]

end LpAndCenteredApprox

/-! ### 2. Lag Covariance Decay, Autocovariance Summability, and Finite-Set $L^2$ Bound -/

section CovarianceAndL2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Lag covariance decay under $M_p$-mixing**: if $X$ is strictly stationary and $M_p$-mixing
($p \ge 2$) with rate $\varrho_m = O(m^{-A})$ ($A > 0$), then there exists $C \ge 0$ such that
$|\mathrm{Cov}_\mu(X_0, X_h)| \le C |h|^{-A}$ for every nonzero lag $h \in \mathbb{Z}$ with
$3 \le |h|$. -/
theorem IsIntStationary.abs_covariance_le_of_isMMixingWith {X : ℤ → Ω → ℝ} {p A : ℝ}
    {ϱ : ℕ → ℝ} (hX : IsIntStationary X μ) (hmix : IsMMixingWith p X μ ϱ) (hp : 2 ≤ p)
    (hA : 0 < A) (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℤ, 3 ≤ h.natAbs → |cov[X 0, X h; μ]| ≤ C * |(h : ℝ)| ^ (-A) := by
  obtain ⟨Ψ, hfam⟩ := hmix
  have hfam2 : IsMMixingFamily 2 X μ Ψ ϱ := hfam.mono_exponent (by norm_num) hp
  have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_rate_rpow_bound (fun m hm ↦ hfam2.rate_nonneg hm) hO
  set M₂ := (eLpNorm (X 0) 2 μ).toReal
  refine ⟨(2 * M₂ + C₀) * C₀ * (4 : ℝ) ^ A, by positivity, fun h hh3 ↦ ?_⟩
  let m := (h.natAbs - 1) / 2; have hm1 : 1 ≤ m := by omega
  have hind : IndepFun (Ψ m 0) (Ψ m h) μ :=
    hfam2.indepFun_pair hm1 hm1 (by dsimp only [m]; rw [max_self, zero_sub, Int.natAbs_neg]; omega)
  have hX_mem2 : ∀ t : ℤ, MemLp (X t) 2 μ := fun t ↦ h2_eq ▸ hfam2.memLp_process t
  have hΨ_mem2 : ∀ t : ℤ, MemLp (Ψ m t) 2 μ := fun t ↦ h2_eq ▸ hfam2.memLp_approx hm1 t
  let D : ℤ → Ω → ℝ := fun t ω ↦ X t ω - Ψ m t ω
  have hD_mem2 : ∀ t : ℤ, MemLp (D t) 2 μ := fun t ↦ (hX_mem2 t).sub (hΨ_mem2 t)
  have hD_norm : ∀ t : ℤ, (eLpNorm (D t) 2 μ).toReal ≤ ϱ m := fun t ↦ by
    simpa only [h2_eq] using hfam2.eLpNorm_toReal_le hm1 t
  have hX_eq : ∀ t : ℤ, X t = Ψ m t + D t := fun t ↦ by ext ω; simp [D]
  have hcov_split : cov[X 0, X h; μ] = cov[Ψ m 0, D h; μ] + cov[D 0, X h; μ] := by
    conv_lhs => rw [hX_eq 0, hX_eq h]
    rw [covariance_add_left (hΨ_mem2 0) (hD_mem2 0) ((hΨ_mem2 h).add (hD_mem2 h)),
      covariance_add_right (hΨ_mem2 0) (hΨ_mem2 h) (hD_mem2 h),
      hind.covariance_eq_zero (hΨ_mem2 0) (hΨ_mem2 h), zero_add, ← hX_eq h]
  have hΨ0_norm : (eLpNorm (Ψ m 0) 2 μ).toReal ≤ M₂ + ϱ m := by
    rw [show Ψ m 0 = fun ω ↦ X 0 ω - D 0 ω by ext ω; simp [D]]
    linarith [eLpNorm_toReal_sub_le one_le_two (hX_mem2 0) (hD_mem2 0), hD_norm 0]
  have hXh_norm : (eLpNorm (X h) 2 μ).toReal = M₂ :=
    congrArg ENNReal.toReal ((hX.identDistrib_coord h).eLpNorm_eq 2)
  have hcov_le_rate : |cov[X 0, X h; μ]| ≤ (2 * M₂ + ϱ m) * ϱ m := by
    rw [hcov_split]
    have h1 := (abs_covariance_le_eLpNorm_two (hΨ_mem2 0) (hD_mem2 h)).trans
      (mul_le_mul hΨ0_norm (hD_norm h) ENNReal.toReal_nonneg
        (add_nonneg ENNReal.toReal_nonneg (hfam2.rate_nonneg hm1)))
    have h2 : |cov[D 0, X h; μ]| ≤ ϱ m * M₂ :=
      (abs_covariance_le_eLpNorm_two (hD_mem2 0) (hX_mem2 h)).trans
        (by rw [hXh_norm]; exact mul_le_mul_of_nonneg_right (hD_norm 0) ENNReal.toReal_nonneg)
    have := abs_add_le cov[Ψ m 0, D h; μ] cov[D 0, X h; μ]; nlinarith
  have hm_ge_quarter : |(h : ℝ)| / 4 ≤ (m : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, div_le_iff₀ (by norm_num)]
    have hm_nat : h.natAbs ≤ m * 4 := by dsimp only [m] at hm1 ⊢; omega
    exact_mod_cast hm_nat
  have habs_pos : 0 < |(h : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (by omega))
  have hrpow_cmp : (m : ℝ) ^ (-A) ≤ (4 : ℝ) ^ A * |(h : ℝ)| ^ (-A) := by
    have hdiv_pos : 0 < |(h : ℝ)| / 4 := by positivity
    have h1 : (m : ℝ) ^ (-A) ≤ (|(h : ℝ)| / 4) ^ (-A) := by
      rw [Real.rpow_neg (Nat.cast_nonneg m), Real.rpow_neg hdiv_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hdiv_pos A)
        (Real.rpow_le_rpow hdiv_pos.le hm_ge_quarter hA.le)
    refine h1.trans_eq ?_
    rw [Real.div_rpow habs_pos.le (by norm_num), div_eq_mul_inv,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv, mul_comm]
  have hϱ_le_C0 : ϱ m ≤ C₀ := (hC₀ m hm1).trans (mul_le_of_le_one_right hC₀_nn (by
    rw [Real.rpow_neg (Nat.cast_nonneg m)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hm1) hA.le)))
  calc |cov[X 0, X h; μ]| ≤ (2 * M₂ + ϱ m) * ϱ m := hcov_le_rate
    _ ≤ (2 * M₂ + C₀) * (C₀ * ((4 : ℝ) ^ A * |(h : ℝ)| ^ (-A))) :=
        mul_le_mul (by linarith) ((hC₀ m hm1).trans (mul_le_mul_of_nonneg_left hrpow_cmp hC₀_nn))
          (hfam2.rate_nonneg hm1) (by positivity)
    _ = (2 * M₂ + C₀) * C₀ * (4 : ℝ) ^ A * |(h : ℝ)| ^ (-A) := by ring

/-- **Absolute summability of autocovariances under $M_p$-mixing**: if $X$ is strictly stationary
and $M_p$-mixing ($p \ge 2$) with $\varrho_m = O(m^{-A})$ for $A > 1$, then
$\sum_{h \in \mathbb{Z}} |\gamma_X(h)| < \infty$. -/
theorem IsIntStationary.summable_abs_autocovariance_of_isMMixingWith {X : ℤ → Ω → ℝ} {p A : ℝ}
    {ϱ : ℕ → ℝ} (hX : IsIntStationary X μ) (hmix : IsMMixingWith p X μ ϱ) (hp : 2 ≤ p)
    (hA : 1 < A) (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    Summable (fun h : ℤ ↦ |autocovariance X μ h|) := by
  obtain ⟨C, _, hC⟩ := hX.abs_covariance_le_of_isMMixingWith hmix hp (by linarith) hO
  let S : Finset ℤ := Finset.Icc (-2) 2
  let g : ℤ → ℝ := fun h ↦ if h ∈ S then |autocovariance X μ h| else C * |(h : ℝ)| ^ (-A)
  have hg_summ : Summable g := ((summable_abs_int_rpow hA).mul_left C).congr_cofinite <|
    Filter.mem_of_superset S.finite_toSet.compl_mem_cofinite fun h hh ↦
      (ite_eq_right_iff.mpr fun hmem ↦ (hh hmem).elim).symm
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun h ↦ ?_) hg_summ
  dsimp only [g]; split_ifs with hhS
  · exact le_rfl
  · have hh3 : 3 ≤ h.natAbs := by simp only [S, Finset.mem_Icc] at hhS; omega
    rw [autocovariance_apply, covariance_comm]; exact hC h hh3

/-- Signed summability of `ProbabilityTheory.autocovariance X μ` under $M_p$-mixing ($p \ge 2$,
$A > 1$). -/
theorem IsIntStationary.summable_autocovariance_of_isMMixingWith {X : ℤ → Ω → ℝ} {p A : ℝ}
    {ϱ : ℕ → ℝ} (hX : IsIntStationary X μ) (hmix : IsMMixingWith p X μ ϱ) (hp : 2 ≤ p)
    (hA : 1 < A) (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    Summable (autocovariance X μ) :=
  (hX.summable_abs_autocovariance_of_isMMixingWith hmix hp hA hO).of_abs

/-- **Uniform finite-subset $L^2$ bound**: for a centered strictly stationary process $X$ that is
$M_p$-mixing ($p \ge 2$) with $\varrho_m = O(m^{-A})$ ($A > 1$), every finite index subset
$s \subset \mathbb{Z}$ satisfies
$\int (\sum_{t \in s} X_t)^2 \, d\mu \le (\sum_{h \in \mathbb{Z}} |\gamma_X(h)|) |s|$. -/
theorem IsIntStationary.integral_sum_sq_le_of_isMMixingWith {X : ℤ → Ω → ℝ} {p A : ℝ}
    {ϱ : ℕ → ℝ} (hX : IsIntStationary X μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hmix : IsMMixingWith p X μ ϱ) (hp : 2 ≤ p) (hA : 1 < A)
    (hO : ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) (s : Finset ℤ) :
    ∫ ω, (∑ t ∈ s, X t ω) ^ 2 ∂μ ≤ (∑' h : ℤ, |autocovariance X μ h|) * (s.card : ℝ) := by
  obtain ⟨Ψ, hfam⟩ := hmix
  have hX0_2 : MemLp (X 0) 2 μ := by
    have := (hfam.memLp_process 0).mono_exponent (ENNReal.ofReal_le_ofReal hp)
    rwa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at this
  have hws := hX.isWeaklyStationary hX0_2
  have hsum_abs := hX.summable_abs_autocovariance_of_isMMixingWith ⟨Ψ, hfam⟩ hp hA hO
  have hsum_mean : ∫ ω, (∑ t ∈ s, X t ω) ∂μ = 0 := by
    rw [integral_finsetSum s fun t _ ↦ (hws.memLp t).integrable one_le_two]
    exact Finset.sum_eq_zero fun t _ ↦ (hX.integral_eq t).trans hmean
  have hvar_eq : ∫ ω, (∑ t ∈ s, X t ω) ^ 2 ∂μ = Var[∑ t ∈ s, X t; μ] := by
    rw [show (∑ t ∈ s, X t) = fun ω ↦ ∑ t ∈ s, X t ω by ext ω; simp,
      variance_eq_integral (memLp_finsetSum s fun t _ ↦ hws.memLp t).aemeasurable,
      hsum_mean]; simp
  rw [hvar_eq, variance_sum' fun t _ ↦ hws.memLp t]
  calc ∑ t ∈ s, ∑ u ∈ s, cov[X t, X u; μ]
      ≤ ∑ t ∈ s, ∑ u ∈ s, |autocovariance X μ (t - u)| :=
        Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun u _ ↦ by
          rw [hws.cov_eq_autocovariance t u]; exact le_abs_self _
    _ ≤ ∑ _t ∈ s, ∑' h : ℤ, |autocovariance X μ h| := Finset.sum_le_sum fun t _ ↦ by
        have hcomp :=
          hsum_abs.comp_injective (fun _ _ hab ↦ by linarith : Injective (fun u ↦ t - u))
        exact (hcomp.sum_le_tsum s fun _ _ ↦ abs_nonneg _).trans_eq
          (Equiv.tsum_eq (Equiv.subLeft t) (fun h ↦ |autocovariance X μ h|))
    _ = (∑' h : ℤ, |autocovariance X μ h|) * (s.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end CovarianceAndL2

/-! ### 3. Real-Integral Rosenthal Moment Inequality on $[2, \infty)$ -/

section Rosenthal

/-- **Rosenthal $L^q$ moment inequality for $q \ge 2$** (derived from
`ProbabilityTheory.eLpNorm_sum_le_explicit_rosenthal`): for every $q \ge 2$, there exists a
strictly positive constant $C_{\mathrm{Ros}}(q) > 0$ depending only on $q$ such that for any
mutually independent centered $L^q(\mu)$ family $(Y_i)_{i \in s}$ on a probability space,
$\mathbb{E}[|\sum_{i \in s} Y_i|^q] \le C_{\mathrm{Ros}}(q) \bigl((\sum_{i \in s}
\mathbb{E}[Y_i^2])^{q / 2} + \sum_{i \in s} \mathbb{E}[|Y_i|^q]\bigr)$. -/
theorem exists_rosenthal_integral_rpow_sum_le.{u, v} {q : ℝ} (hq : 2 ≤ q) :
    ∃ C_Ros : ℝ, 0 < C_Ros ∧
      ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Y : ι → Ω → ℝ) (s : Finset ι),
        iIndepFun Y μ → (∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0) →
        (∀ i ∈ s, MemLp (Y i) (ENNReal.ofReal q) μ) →
        ∫ ω, |∑ i ∈ s, Y i ω| ^ q ∂μ ≤
          C_Ros * ((∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ) ^ (q / 2) +
            ∑ i ∈ s, ∫ ω, |Y i ω| ^ q ∂μ) := by
  let K := rosenthalExplicitConst * rosenthalOrderScale q
  have hK_pos : 0 < K := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hq)
  have hq_pos : 0 < q := by linarith
  refine ⟨K ^ q, Real.rpow_pos_of_pos hK_pos q, fun {Ω ι} _ μ _ Y s hind hmean hLp ↦ ?_⟩
  have h2_le_q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq
  have hL2 : ∀ i ∈ s, MemLp (Y i) 2 μ := fun i hi ↦ (hLp i hi).mono_exponent h2_le_q
  have hros := eLpNorm_sum_le_explicit_rosenthal hq hind hmean hLp
  rw [hind.eLpNorm_sum_two_eq hmean hL2] at hros
  set A₂ := ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ; set Aq := ∑ i ∈ s, ∫ ω, |Y i ω| ^ q ∂μ
  have hA₂_nn : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hAq_nn : 0 ≤ Aq := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity
  have heLp2 : ∑ i ∈ s, (eLpNorm (Y i) 2 μ) ^ (2 : ℝ) = ENNReal.ofReal A₂ := by
    dsimp only [A₂]; rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_sq_eq_eLpNorm_two_toReal_sq (hL2 i hi),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
      ENNReal.ofReal_toReal (hL2 i hi).eLpNorm_ne_top, ENNReal.rpow_two]
  have heLpq : ∑ i ∈ s, (eLpNorm (Y i) (ENNReal.ofReal q) μ) ^ q = ENNReal.ofReal Aq := by
    dsimp only [Aq]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_rpow_eq_eLpNorm_toReal_rpow hq_pos (hLp i hi),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le,
      ENNReal.ofReal_toReal (hLp i hi).eLpNorm_ne_top]
  rw [heLp2, heLpq, ENNReal.ofReal_rpow_of_nonneg hA₂_nn (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hAq_nn (by positivity), ← ENNReal.ofReal_max,
    ← ENNReal.ofReal_mul hK_pos.le] at hros
  have hmax_nn : 0 ≤ max (A₂ ^ (1 / 2 : ℝ)) (Aq ^ (1 / q)) :=
    le_max_of_le_left (Real.rpow_nonneg hA₂_nn _)
  have hto := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hros).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hK_pos.le hmax_nn))
  have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hto hq_pos.le
  rw [← integral_rpow_eq_eLpNorm_toReal_rpow hq_pos (memLp_finsetSum s hLp),
    Real.mul_rpow hK_pos.le hmax_nn] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hK_pos.le q))
  rcases max_cases (A₂ ^ (1 / 2 : ℝ)) (Aq ^ (1 / q)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax, ← Real.rpow_mul hA₂_nn, show (1 / 2 : ℝ) * q = q / 2 by ring]; linarith [hAq_nn]
  · rw [hmax, ← Real.rpow_mul hAq_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    linarith [Real.rpow_nonneg hA₂_nn (q / 2)]

end Rosenthal

/-! ### 4. Positive and Negative Autocovariance-Summability Witnesses -/

section Witnesses

private lemma isProbabilityMeasure_fairCoin_moments :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  ⟨by
    suffices (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 by simpa using this
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

private lemma longRunVariance_ar1_half_eq_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
    (hε_indep : iIndepFun ε P) (hε_wn : IsWhiteNoise ε 1 P)
    (hX_stat : IsIntStationary (causalLinearProcess (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) ε) P)
    (hsum_abs : Summable (fun h : ℤ ↦
      |autocovariance (causalLinearProcess (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) ε) P h|)) :
    longRunVariance (causalLinearProcess (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) ε) P = 4 := by
  let φ : ℝ := 1 / 2; have hφ_abs : |φ| < 1 := by norm_num [φ]
  let X := causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε
  have hψ1 : Summable (fun j : ℕ ↦ (j : ℝ) * |φ ^ j|) := by
    simpa [abs_pow] using
      summable_pow_mul_geometric_of_norm_lt_one 1 (r := |φ|) (by simpa using hφ_abs)
  have hψ0 := summable_abs_of_summable_nat_mul_abs hψ1
  have hX_ws : IsWeaklyStationary X P :=
    hX_stat.isWeaklyStationary (hε_wn.memLp_causalLinearProcess hψ0 0)
  have hX_mean0 : ∫ ω, X 0 ω ∂P = 0 := hε_wn.integral_causalLinearProcess_eq_zero hψ0 0
  let ψ_sum := ∑' j : ℕ, φ ^ j
  have hψ_sum_val : ψ_sum = 2 := by
    dsimp only [ψ_sum, φ]; rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hA_lim : Tendsto (fun n : ℕ ↦
      (∫ ω, (∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω) ^ 2 ∂P) / (n : ℝ))
      atTop (𝓝 (longRunVariance X P)) := by
    refine (hX_ws.tendsto_variance_sum_range_div hsum_abs).congr'
      ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    dsimp only
    have hvar_shift : Var[∑ k ∈ Finset.range n, X ((k : ℤ) + 1); P] =
        Var[∑ t ∈ Finset.range n, X (t : ℤ); P] := by
      rw [variance_sum' (X := fun k : ℕ ↦ X ((k : ℤ) + 1)) fun k _ ↦ hX_ws.memLp ((k : ℤ) + 1),
        variance_sum' (X := fun t : ℕ ↦ X (t : ℤ)) fun t _ ↦ hX_ws.memLp (t : ℤ)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hX_ws.cov_eq_autocovariance, hX_ws.cov_eq_autocovariance]; congr 1; ring
    have hmean_sum : ∫ ω, (∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω) ∂P = 0 := by
      rw [integral_finsetSum _ fun k _ ↦ (hX_ws.memLp _).integrable one_le_two]
      exact Finset.sum_eq_zero fun k _ ↦ (hX_stat.integral_eq _).trans hX_mean0
    have hfn : (∑ k ∈ Finset.range n, X ((k : ℤ) + 1)) =
        fun ω ↦ ∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω := by ext ω; simp
    rw [← hvar_shift, hfn, variance_eq_integral
      (memLp_finsetSum _ fun k _ ↦ hX_ws.memLp _).aemeasurable, hmean_sum]; simp
  have hB_eq : ∀ n : ℕ, 1 ≤ n →
      (∫ ω, (ψ_sum * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2 ∂P) / (n : ℝ) = 4 := by
    intro n hn1; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (fun ω ↦ (ψ_sum * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2) =
        fun ω ↦ ψ_sum ^ 2 * (∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2 by ext ω; ring,
      integral_const_mul, hψ_sum_val]
    have hmean_ε : ∫ ω, (∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ∂P = 0 := by
      rw [integral_finsetSum _ fun k _ ↦ (hε_wn.memLp _).integrable one_le_two]
      exact Finset.sum_eq_zero fun k _ ↦ hε_wn.integral_eq_zero _
    have hv_sum : Var[∑ k ∈ Finset.range n, fun ω ↦ ε ((k : ℤ) + 1) ω; P] =
        ∑ k ∈ Finset.range n, Var[fun ω ↦ ε ((k : ℤ) + 1) ω; P] :=
      IndepFun.variance_sum (fun k _ ↦ hε_wn.memLp _)
        fun i _ j _ hij ↦ hε_indep.indepFun (by omega : (i : ℤ) + 1 ≠ (j : ℤ) + 1)
    have hvar_ε : ∫ ω, (∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2 ∂P = (n : ℝ) := by
      have hv : Var[fun ω ↦ ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω; P] =
          ∫ ω, (∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2 ∂P := by
        rw [variance_eq_integral (memLp_finsetSum _ fun k _ ↦ hε_wn.memLp _).aemeasurable,
          hmean_ε]; simp
      rw [← hv, show (fun ω ↦ ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) =
          ∑ k ∈ Finset.range n, fun ω ↦ ε ((k : ℤ) + 1) ω by ext ω; simp, hv_sum]
      simp_rw [hε_wn.variance_eq ((_ : ℤ) + 1), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rw [hvar_ε]; field_simp [hn0]; norm_num
  have hbn_range : Tendsto (fun n : ℕ ↦
      (∫ ω, ((∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω) -
          ψ_sum * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 0) := by
    refine (hε_wn.tendsto_integral_partialSum_sub_sq hψ1).congr'
      ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    dsimp only; have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hIcc_eq : ∀ g : ℤ → ℝ, ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), g t =
        ∑ k ∈ Finset.range n, g ((k : ℤ) + 1) := fun g ↦
      Finset.sum_bij (fun t _ ↦ (t - 1).toNat)
        (fun t ht ↦ by simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by simp only [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun k hk ↦ ⟨(k : ℤ) + 1,
          by simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega, by omega⟩)
        (fun t ht ↦ by simp only [Finset.mem_Icc] at ht; congr 1; omega)
    rw [show (fun ω ↦ ((√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ),
          causalLinearProcess (fun k ↦ φ ^ k) ε t ω -
          (∑' j : ℕ, φ ^ j) * ((√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), ε t ω)) ^ 2) =
        fun ω ↦ ((∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω) -
          ψ_sum * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2 / (n : ℝ) by
      ext ω; dsimp only [X, ψ_sum]
      rw [hIcc_eq (fun t ↦ causalLinearProcess (fun k ↦ φ ^ k) ε t ω), hIcc_eq (fun t ↦ ε t ω),
        show (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n,
            causalLinearProcess (fun k ↦ φ ^ k) ε ((k : ℤ) + 1) ω -
          (∑' j : ℕ, φ ^ j) * ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) =
          (√(n : ℝ))⁻¹ * ((∑ k ∈ Finset.range n,
            causalLinearProcess (fun k ↦ φ ^ k) ε ((k : ℤ) + 1) ω) -
          (∑' j : ℕ, φ ^ j) * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) by ring,
        mul_pow, inv_pow, Real.sq_sqrt hn0.le, inv_mul_eq_div], integral_div]
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      (∫ ω, (∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω) ^ 2 ∂P) / (n : ℝ) - 4) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun n : ℕ ↦
        (∫ ω, ((∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω) -
            ψ_sum * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2 ∂P) / (n : ℝ) +
          4 * √((∫ ω, ((∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω) -
            ψ_sum * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2 ∂P) / (n : ℝ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        hbn_range.add (((Real.continuous_sqrt.tendsto 0).comp hbn_range).const_mul 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let U_n (ω : Ω) := ∑ k ∈ Finset.range n, X ((k : ℤ) + 1) ω
    let V_n (ω : Ω) := ψ_sum * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω
    let D_n (ω : Ω) := U_n ω - V_n ω
    have hU_Lp2 : MemLp U_n 2 P := memLp_finsetSum _ fun k _ ↦ hX_ws.memLp _
    have hV_Lp2 : MemLp V_n 2 P :=
      (memLp_finsetSum _ fun k _ ↦ hε_wn.memLp _).const_mul ψ_sum
    have hD_Lp2 : MemLp D_n 2 P := hU_Lp2.sub hV_Lp2
    nth_rw 1 [← hB_eq n hn1]; rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn0]
    have hint_sub : ∫ ω, U_n ω ^ 2 ∂P - ∫ ω, V_n ω ^ 2 ∂P =
        ∫ ω, D_n ω ^ 2 ∂P + 2 * ∫ ω, V_n ω * D_n ω ∂P := by
      have hVD_int : Integrable (fun ω ↦ 2 * (V_n ω * D_n ω)) P :=
        (hV_Lp2.integrable_mul hD_Lp2).const_mul 2
      rw [← integral_sub hU_Lp2.integrable_sq hV_Lp2.integrable_sq,
        show (fun ω ↦ U_n ω ^ 2 - V_n ω ^ 2) = fun ω ↦ D_n ω ^ 2 + 2 * (V_n ω * D_n ω) by
          ext ω; dsimp only [D_n]; ring,
        integral_add hD_Lp2.integrable_sq hVD_int, integral_const_mul]
    have hcs : |∫ ω, V_n ω * D_n ω ∂P| ≤ √(∫ ω, V_n ω ^ 2 ∂P) * √(∫ ω, D_n ω ^ 2 ∂P) := by
      have h2eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      have hh := integral_mul_norm_le_Lp_mul_Lq
        Real.HolderConjugate.two_two (h2eq.symm ▸ hV_Lp2) (h2eq.symm ▸ hD_Lp2)
      have hv_eq : ∫ ω, ‖V_n ω‖ ^ (2 : ℝ) ∂P = ∫ ω, V_n ω ^ 2 ∂P := integral_congr_ae
        (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
      have hd_eq : ∫ ω, ‖D_n ω‖ ^ (2 : ℝ) ∂P = ∫ ω, D_n ω ^ 2 ∂P := integral_congr_ae
        (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
      rw [hv_eq, hd_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hh
      exact (abs_integral_le_integral_abs.trans_eq (integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]))).trans hh
    have hV_val : √((∫ ω, V_n ω ^ 2 ∂P) / (n : ℝ)) = 2 := by
      change √((∫ ω, (ψ_sum * ∑ k ∈ Finset.range n, ε ((k : ℤ) + 1) ω) ^ 2 ∂P) / (n : ℝ)) = 2
      rw [hB_eq n hn1, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    have habs_tot : |∫ ω, D_n ω ^ 2 ∂P + 2 * ∫ ω, V_n ω * D_n ω ∂P| ≤
        ∫ ω, D_n ω ^ 2 ∂P + 2 * (√(∫ ω, V_n ω ^ 2 ∂P) * √(∫ ω, D_n ω ^ 2 ∂P)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul, abs_of_nonneg zero_le_two]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs zero_le_two)
    rw [hint_sub]; refine (div_le_div_of_nonneg_right habs_tot hn0.le).trans ?_
    rw [add_div, show 2 * (√(∫ ω, V_n ω ^ 2 ∂P) * √(∫ ω, D_n ω ^ 2 ∂P)) / (n : ℝ) =
        2 * √((∫ ω, V_n ω ^ 2 ∂P) / (n : ℝ)) * √((∫ ω, D_n ω ^ 2 ∂P) / (n : ℝ)) by
      rw [Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hsq := Real.mul_self_sqrt hn0.le
      field_simp [(Real.sqrt_pos.mpr hn0).ne', hn0.ne']; rw [sq, hsq], hV_val]
    dsimp only [D_n, U_n, V_n]; linarith
  have h4 := hdiff_lim.add (tendsto_const_nhds (x := (4 : ℝ)))
  rw [zero_add] at h4; exact tendsto_nhds_unique hA_lim (h4.congr fun n ↦ by ring)

/-- Positive witness: on a `[Nontrivial]` probability space, a causal AR(1) process with parameter
$\varphi = 1 / 2$ driven by i.i.d. Rademacher innovations is centered, strictly stationary, both
$M_2$- and $M_3$-mixing with rate $O(m^{-2})$, has strictly positive variance, long-run variance
$\nu^2 = 4$, and absolutely summable autocovariances. -/
theorem exists_nontrivial_mMixing_summable_autocovariance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℤ → Ω → ℝ) (ϱ : ℕ → ℝ),
      IsIntStationary X μ ∧ ∫ ω, X 0 ω ∂μ = 0 ∧ IsMMixingWith 2 X μ ϱ ∧
      IsMMixingWith 3 X μ ϱ ∧ (ϱ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-2 : ℝ)) ∧
      0 < Var[X 0; μ] ∧ longRunVariance X μ = 4 ∧
      Summable (fun h : ℤ ↦ |autocovariance X μ h|) := by
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure ν := isProbabilityMeasure_fairCoin_moments
  let P := Measure.infinitePi fun _ : ℤ ↦ ν
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ε : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ f (ω t)
  have hf : Measurable f := measurable_of_finite f
  have hε_meas : ∀ t : ℤ, Measurable (ε t) := fun t ↦ hf.comp (measurable_pi_apply t)
  have hε_indep : iIndepFun ε P :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ ν) (X := fun _ : ℤ ↦ f) (fun _ ↦ hf)
  have hε_ident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P := fun t ↦
    ⟨(hε_meas t).aemeasurable, (hε_meas 0).aemeasurable, by
      have hm : ∀ s, P.map (ε s) = ν.map f := fun s ↦ by
        change P.map (f ∘ fun ω : ℤ → Bool ↦ ω s) = ν.map f
        rw [← Measure.map_map hf (measurable_pi_apply s), Measure.infinitePi_map_eval]
      rw [hm t, hm 0]⟩
  have hfin : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  have hε_mean : ∫ ω, ε 0 ω ∂P = 0 := by
    change ∫ ω, f (ω 0) ∂P = 0
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable,
      Measure.infinitePi_map_eval, integral_add_measure .of_finite .of_finite,
      integral_smul_measure, integral_smul_measure]; simp [f]
  have hε_Lp3 : MemLp (ε 0) (ENNReal.ofReal 3) P := MemLp.of_bound
    (hε_meas 0).aestronglyMeasurable 1 (.of_forall fun ω ↦ by cases h : ω 0 <;> simp [ε, f, h])
  have hε_var : Var[ε 0; P] = 1 := by
    have h2 : MemLp (ε 0) 2 P := MemLp.of_bound (hε_meas 0).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by cases h : ω 0 <;> simp [ε, f, h])
    rw [variance_eq_integral h2.aemeasurable, hε_mean]
    simp [show ∀ ω : ℤ → Bool, ε 0 ω ^ 2 = 1 from fun ω ↦ by cases h : ω 0 <;> simp [ε, f, h]]
  let φ : ℝ := 1 / 2; have hφ_abs : |φ| < 1 := by norm_num [φ]
  let X := causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε
  let ϱ : ℕ → ℝ := fun m ↦ |φ| ^ (m + 1) / (1 - |φ|) * (eLpNorm (ε 0) (ENNReal.ofReal 3) P).toReal
  have hX_stat := isIntStationary_causalLinearProcess_pow (by norm_num : (1 : ℝ) ≤ 3) hφ_abs
    hε_meas hε_indep hε_ident hε_Lp3
  have hfam3 := isMMixingFamily_causalLinearProcess_pow (by norm_num : (2 : ℝ) ≤ 3) hφ_abs
    hε_meas hε_indep hε_ident hε_mean hε_Lp3
  have hX_mix3 : IsMMixingWith 3 X P ϱ := hfam3.isMMixingWith
  have hX_mix2 : IsMMixingWith 2 X P ϱ :=
    (hfam3.mono_exponent (by norm_num) (by norm_num)).isMMixingWith
  have hϱ_bigO := isBigO_ar1_mMixingRate_rpow hφ_abs ((eLpNorm (ε 0) (ENNReal.ofReal 3) P).toReal) 2
  have hε_wn : IsWhiteNoise ε 1 P := by
    have hLp2_t : ∀ t : ℤ, MemLp (ε t) 2 P := fun t ↦ MemLp.of_bound
      (hε_meas t).aestronglyMeasurable 1 (.of_forall fun ω ↦ by cases h : ω t <;> simp [ε, f, h])
    refine ⟨hLp2_t, fun t ↦ (hε_ident t).integral_eq.trans hε_mean,
      fun t ↦ (hε_ident t).variance_eq.trans hε_var,
      fun t s hts ↦ (hε_indep.indepFun hts).covariance_eq_zero (hLp2_t t) (hLp2_t s)⟩
  have hsumm : Summable (fun k : ℕ ↦ |φ ^ k|) := by
    simpa only [abs_pow] using summable_geometric_of_lt_one (abs_nonneg φ) hφ_abs
  have hX_mean0 : ∫ ω, X 0 ω ∂P = 0 := hε_wn.integral_causalLinearProcess_eq_zero hsumm 0
  have hvar_pos : 0 < Var[X 0; P] := by
    change 0 < Var[causalLinearProcess (fun k : ℕ ↦ φ ^ k) ε 0; P]
    rw [hε_wn.variance_causalLinearProcess_eq hsumm 0, one_mul]
    have h2 : Summable (fun k : ℕ ↦ (φ ^ k) ^ 2) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num [φ] : φ ^ 2 < 1)).congr
        fun k ↦ pow_right_comm φ 2 k
    have hle := h2.le_tsum 0 fun k _ ↦ sq_nonneg (φ ^ k)
    simp only [pow_zero, one_pow] at hle; linarith
  have hsum_abs :=
    hX_stat.summable_abs_autocovariance_of_isMMixingWith hX_mix2 le_rfl (by norm_num) hϱ_bigO
  exact ⟨ℤ → Bool, inferInstance, inferInstance, P, inferInstance, X, ϱ, hX_stat, hX_mean0,
    hX_mix2, hX_mix3, hϱ_bigO, hvar_pos,
    longRunVariance_ar1_half_eq_four hε_indep hε_wn hX_stat hsum_abs, hsum_abs⟩

/-- Negative witness: on a `[Nontrivial]` probability space, a constant-in-time Rademacher process
$X_t \equiv \xi$ is strictly stationary with unit variance, yet its autocovariance function is
identically $1$ and hence not summable over $\mathbb{Z}$. -/
theorem exists_nontrivial_stationary_not_summable_autocovariance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : ℤ → Ω → ℝ),
      IsIntStationary X μ ∧ Var[X 0; μ] = 1 ∧ ¬ Summable (autocovariance X μ) := by
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have : IsProbabilityMeasure ν := isProbabilityMeasure_fairCoin_moments
  let ξ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : ℤ → Bool → ℝ := fun _ b ↦ ξ b
  have hξ_meas : Measurable ξ := measurable_of_finite ξ
  have hfin : ∀ b : Bool, IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
  have hmean : ∫ b, ξ b ∂ν = 0 := by
    rw [integral_add_measure .of_finite .of_finite, integral_smul_measure, integral_smul_measure]
    simp [ξ]
  have hmem2 : MemLp ξ 2 ν :=
    MemLp.of_bound hξ_meas.aestronglyMeasurable 1 (.of_forall fun b ↦ by cases b <;> simp [ξ])
  have hvar : Var[X 0; ν] = 1 := by
    change Var[ξ; ν] = 1
    rw [variance_eq_integral hmem2.aemeasurable, hmean]
    have hsq : ∀ b : Bool, ξ b ^ 2 = 1 := fun b ↦ by cases b <;> norm_num [ξ]
    simp only [sub_zero, hsq, integral_const, smul_eq_mul, mul_one]
    exact probReal_univ
  have hpath_meas : Measurable (fun b (t : ℤ) ↦ X t b) := Measurable.of_eval fun _ ↦ hξ_meas
  have hstat : IsIntStationary X ν := ⟨fun _ ↦ hξ_meas.aemeasurable, measurable_intShift, by
    rw [Measure.map_map measurable_intShift hpath_meas]; rfl⟩
  have hacov : autocovariance X ν = fun _ : ℤ ↦ (1 : ℝ) := by
    ext h; rw [autocovariance_apply]; change cov[ξ, ξ; ν] = 1
    rw [covariance_self hmem2.aemeasurable]; exact hvar
  refine ⟨Bool, inferInstance, inferInstance, ν, inferInstance, X, hstat, hvar, ?_⟩
  rw [hacov]
  intro hs
  have hs_nat : Summable (fun _ : ℕ ↦ (1 : ℝ)) := hs.comp_injective Nat.cast_injective
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs_nat.tendsto_atTop_zero)

end Witnesses

end ProbabilityTheory
