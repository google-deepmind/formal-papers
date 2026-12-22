module

public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Marginal Probability Density of Order Statistics

This module defines the marginal probability density `ProbabilityTheory.orderStatMarginalPDFReal`
and `ProbabilityTheory.orderStatMarginalPDF` for the `k`-th order statistic (`0`-indexed) of `n`
independent identically distributed real random variables whose common law `μ` admits a Lebesgue
density `f`, proves that `(Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)` equals
`volume.withDensity (orderStatMarginalPDF n k (cdf μ) f)`, and establishes Lebesgue integrability
and unit total integral of the marginal density.

## Main declarations

* `ProbabilityTheory.orderStatMarginalPDFReal`, `ProbabilityTheory.orderStatMarginalPDFReal_def`,
  `ProbabilityTheory.orderStatMarginalPDFReal_of_lt`,
  `ProbabilityTheory.orderStatMarginalPDFReal_of_le`,
  `ProbabilityTheory.orderStatMarginalPDF`, `ProbabilityTheory.orderStatMarginalPDF_def`:
  real-valued and `ℝ≥0∞`-valued marginal density formulas for the `k`-th order statistic out of `n`.
* `ProbabilityTheory.orderStatMarginalPDFReal_nonneg`,
  `ProbabilityTheory.aemeasurable_orderStatMarginalPDFReal`,
  `ProbabilityTheory.aemeasurable_orderStatMarginalPDF`,
  `ProbabilityTheory.measurable_orderStatMarginalPDFReal`,
  `ProbabilityTheory.measurable_orderStatMarginalPDF`:
  nonnegativity and measurability API.
* `ProbabilityTheory.map_orderStatistic_pi_eq_withDensity`: exact Lebesgue density theorem for
  `(Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)`.
* `ProbabilityTheory.integrable_orderStatMarginalPDFReal`,
  `ProbabilityTheory.integral_orderStatMarginalPDFReal_eq_one`:
  integrability and unit integral of the order-statistic marginal density.

## References

* K. K. Anakha, V. M. Chacko, *Type I-Type II Mixture Censoring Scheme for Lifetime Data
  Analysis*, arXiv:2308.11660 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Marginal Density Definitions and Measurability -/

/-- Real-valued marginal probability density formula for the `k`-th (`0`-indexed) order statistic
of `n` i.i.d. observations with distribution function `F` and density `f`:
$(k + 1) \binom{n}{k + 1} F(x)^k (1 - F(x))^{n - k - 1} f(x)$ when $k < n$, and $0$ otherwise. -/
@[expose] noncomputable def orderStatMarginalPDFReal (n k : ℕ) (F f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if k < n then
    ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * F x ^ k * (1 - F x) ^ (n - k - 1) * f x
  else 0

/-- Unfolding formula for `ProbabilityTheory.orderStatMarginalPDFReal`. -/
theorem orderStatMarginalPDFReal_def (n k : ℕ) (F f : ℝ → ℝ) (x : ℝ) :
    orderStatMarginalPDFReal n k F f x =
      if k < n then
        ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * F x ^ k * (1 - F x) ^ (n - k - 1) * f x
      else 0 := rfl

/-- Evaluation of `ProbabilityTheory.orderStatMarginalPDFReal` for `k < n`. -/
theorem orderStatMarginalPDFReal_of_lt {n k : ℕ} (hk : k < n) (F f : ℝ → ℝ) (x : ℝ) :
    orderStatMarginalPDFReal n k F f x =
      ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * F x ^ k * (1 - F x) ^ (n - k - 1) * f x :=
  ite_eq_left hk

/-- Evaluation of `ProbabilityTheory.orderStatMarginalPDFReal` for `n ≤ k`. -/
@[simp]
theorem orderStatMarginalPDFReal_of_le {n k : ℕ} (hk : n ≤ k) (F f : ℝ → ℝ) (x : ℝ) :
    orderStatMarginalPDFReal n k F f x = 0 :=
  ite_eq_right (not_lt.mpr hk)

/-- `ℝ≥0∞`-valued marginal density for the `k`-th (`0`-indexed) order statistic of `n` i.i.d.
observations with distribution function `F` and density `f`. -/
@[expose] noncomputable def orderStatMarginalPDF (n k : ℕ) (F f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (orderStatMarginalPDFReal n k F f x)

/-- Unfolding formula for `ProbabilityTheory.orderStatMarginalPDF`. -/
theorem orderStatMarginalPDF_def (n k : ℕ) (F f : ℝ → ℝ) (x : ℝ) :
    orderStatMarginalPDF n k F f x = ENNReal.ofReal (orderStatMarginalPDFReal n k F f x) := rfl

/-- Nonnegativity of `ProbabilityTheory.orderStatMarginalPDFReal` when `0 ≤ F x ≤ 1` and
`0 ≤ f x`. -/
theorem orderStatMarginalPDFReal_nonneg (n k : ℕ) {F f : ℝ → ℝ} {x : ℝ}
    (hF0 : 0 ≤ F x) (hF1 : F x ≤ 1) (hf : 0 ≤ f x) :
    0 ≤ orderStatMarginalPDFReal n k F f x := by
  by_cases hk : k < n
  · rw [orderStatMarginalPDFReal_of_lt hk]
    have h1m : 0 ≤ 1 - F x := sub_nonneg.mpr hF1
    positivity
  · simp [not_lt.mp hk]

/-- Almost everywhere measurability of `ProbabilityTheory.orderStatMarginalPDFReal n k F f`. -/
theorem aemeasurable_orderStatMarginalPDFReal (n k : ℕ) {F f : ℝ → ℝ} {ν : Measure ℝ}
    (hF : AEMeasurable F ν) (hf : AEMeasurable f ν) :
    AEMeasurable (orderStatMarginalPDFReal n k F f) ν := by
  by_cases hk : k < n
  · have hfun : orderStatMarginalPDFReal n k F f =
        fun x ↦ ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * F x ^ k *
          (1 - F x) ^ (n - k - 1) * f x := by
      ext x
      exact orderStatMarginalPDFReal_of_lt hk F f x
    rw [hfun]
    exact ((((hF.pow_const k).const_mul _).mul
      ((aemeasurable_const.sub hF).pow_const (n - k - 1)))).mul hf
  · have hfun : orderStatMarginalPDFReal n k F f = fun _ ↦ 0 := by
      ext x
      exact orderStatMarginalPDFReal_of_le (not_lt.mp hk) F f x
    rw [hfun]
    exact aemeasurable_const

/-- Almost everywhere measurability of `ProbabilityTheory.orderStatMarginalPDF n k F f`. -/
theorem aemeasurable_orderStatMarginalPDF (n k : ℕ) {F f : ℝ → ℝ} {ν : Measure ℝ}
    (hF : AEMeasurable F ν) (hf : AEMeasurable f ν) :
    AEMeasurable (orderStatMarginalPDF n k F f) ν :=
  (aemeasurable_orderStatMarginalPDFReal n k hF hf).ennreal_ofReal

/-- Measurability of `ProbabilityTheory.orderStatMarginalPDFReal n k F f`. -/
@[fun_prop]
theorem measurable_orderStatMarginalPDFReal (n k : ℕ) {F f : ℝ → ℝ}
    (hF : Measurable F) (hf : Measurable f) :
    Measurable (orderStatMarginalPDFReal n k F f) := by
  by_cases hk : k < n
  · have hfun : orderStatMarginalPDFReal n k F f =
        fun x ↦ ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * F x ^ k *
          (1 - F x) ^ (n - k - 1) * f x := by
      ext x
      exact orderStatMarginalPDFReal_of_lt hk F f x
    rw [hfun]
    fun_prop
  · have hfun : orderStatMarginalPDFReal n k F f = fun _ ↦ 0 := by
      ext x
      exact orderStatMarginalPDFReal_of_le (not_lt.mp hk) F f x
    rw [hfun]
    exact measurable_const

/-- Measurability of `ProbabilityTheory.orderStatMarginalPDF n k F f`. -/
@[fun_prop]
theorem measurable_orderStatMarginalPDF (n k : ℕ) {F f : ℝ → ℝ}
    (hF : Measurable F) (hf : Measurable f) :
    Measurable (orderStatMarginalPDF n k F f) :=
  (measurable_orderStatMarginalPDFReal n k hF hf).ennreal_ofReal

/-! ### Telescoping Derivative and Marginal Density Theorem -/

private lemma measure_eq_withDensity_ofReal_of_absolutelyContinuous {M : Measure ℝ}
    [IsProbabilityMeasure M] {G g : ℝ → ℝ}
    (hGm : ∀ x, cdf M x = G x) (hgnn : 0 ≤ᵐ[volume] g)
    (hG_bot : Tendsto G atBot (𝓝 0))
    (hG_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval G a b)
    (hG_deriv : ∀ᵐ x, HasDerivAt G (g x) x) :
    M = volume.withDensity fun x ↦ ENNReal.ofReal (g x) := by
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hIic : ∀ b : ℝ, ν (Set.Iic b) = M (Set.Iic b) := by
    intro b
    have hUnion : Set.Iic b = ⋃ m : ℕ, Set.Ioc (b - (m : ℝ)) b := by
      ext x
      simp only [mem_Iic, mem_iUnion, mem_Ioc]
      constructor
      · intro hxb
        obtain ⟨m, hm⟩ := exists_nat_gt (b - x)
        exact ⟨m, by linarith, hxb⟩
      · rintro ⟨m, _, hxb⟩
        exact hxb
    have hmono : Monotone fun m : ℕ ↦ Set.Ioc (b - (m : ℝ)) b := fun _ _ hm ↦
      Set.Ioc_subset_Ioc_left (by gcongr)
    have hlim_ν : Tendsto (fun m : ℕ ↦ ν (Set.Ioc (b - (m : ℝ)) b)) atTop (𝓝 (ν (Set.Iic b))) :=
      by rw [hUnion]; exact tendsto_measure_iUnion_atTop hmono
    have hval : ∀ m : ℕ, ν (Set.Ioc (b - (m : ℝ)) b) = ENNReal.ofReal (G b - G (b - (m : ℝ))) := by
      intro m
      have hle : b - (m : ℝ) ≤ b := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have h_int : IntervalIntegrable g volume (b - (m : ℝ)) b :=
        (hG_ac (b - (m : ℝ)) b).intervalIntegrable_of_ae_hasDerivAt
          (hG_deriv.mono fun _ hx _ ↦ hx)
      have h_eq : ∫ x in (b - (m : ℝ))..b, g x = G b - G (b - (m : ℝ)) :=
        (hG_ac (b - (m : ℝ)) b).integral_eq_sub_of_ae_hasDerivAt
          (hG_deriv.mono fun _ hx _ ↦ hx)
      rw [withDensity_apply _ measurableSet_Ioc, ← h_eq, intervalIntegral.integral_of_le hle]
      exact (ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_iff_integrableOn_Ioc_of_le
        hle |>.mp h_int) (ae_restrict_of_ae hgnn)).symm
    have hsub_bot : Tendsto (fun m : ℕ ↦ b - (m : ℝ)) atTop atBot := by
      rw [tendsto_atBot]
      intro c
      obtain ⟨N, hN⟩ := exists_nat_gt (b - c)
      refine eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
      have hm_real : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    have hlim_G : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (G b - G (b - (m : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal (G b))) := by
      have ht := ((tendsto_const_nhds (x := G b)).sub (hG_bot.comp hsub_bot))
      rw [sub_zero] at ht
      exact ENNReal.continuous_ofReal.tendsto (G b) |>.comp ht
    have hlim_eq : ν (Set.Iic b) = ENNReal.ofReal (G b) :=
      tendsto_nhds_unique hlim_ν (hlim_G.congr fun m ↦ (hval m).symm)
    rw [hlim_eq, ← hGm b, ofReal_cdf M b]
  have hν_univ : ν Set.univ = 1 := by
    have hUnion : (Set.univ : Set ℝ) = ⋃ m : ℕ, Set.Iic (m : ℝ) := by
      ext x
      exact ⟨fun _ ↦ Set.mem_iUnion.mpr (exists_nat_ge x), fun _ ↦ Set.mem_univ x⟩
    have hmono : Monotone fun m : ℕ ↦ Set.Iic (m : ℝ) := fun _ _ hm ↦
      Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hm)
    have hlim_ν : Tendsto (fun m : ℕ ↦ ν (Set.Iic (m : ℝ))) atTop (𝓝 (ν Set.univ)) := by
      rw [hUnion]
      exact tendsto_measure_iUnion_atTop hmono
    have hlim_M : Tendsto (fun m : ℕ ↦ M (Set.Iic (m : ℝ))) atTop (𝓝 (M Set.univ)) := by
      rw [hUnion]
      exact tendsto_measure_iUnion_atTop hmono
    rw [measure_univ] at hlim_M
    exact tendsto_nhds_unique hlim_ν (hlim_M.congr fun m ↦ (hIic (m : ℝ)).symm)
  have _ : IsProbabilityMeasure ν := ⟨hν_univ⟩
  exact (Measure.ext_of_Iic M ν fun b ↦ (hIic b).symm)

private def orderStatCDFPoly (n k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (k + 1) n, (n.choose j : ℝ) * u ^ j * (1 - u) ^ (n - j)

private lemma contDiff_orderStatCDFPoly (n k : ℕ) : ContDiff ℝ 1 (orderStatCDFPoly n k) := by
  unfold orderStatCDFPoly
  refine ContDiff.sum fun j _ ↦ ?_
  exact ((contDiff_const.mul (contDiff_id.pow j)).mul
    ((contDiff_const.sub contDiff_id).pow (n - j)))

private lemma orderStatCDFPoly_zero {n k : ℕ} : orderStatCDFPoly n k 0 = 0 := by
  unfold orderStatCDFPoly
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_pos : j ≠ 0 := by
    rw [Finset.mem_Icc] at hj
    omega
  simp [hj_pos]

private lemma choose_mul_sub_nat {n j : ℕ} (hjn : j < n) :
    (n - j) * n.choose j = n * (n - 1).choose j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : (d + 1) * d.choose j = (d + 1).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq d j
  have h2 : (d + 1).choose (j + 1) * (j + 1) = (d + 1).choose j * (d + 1 - j) := by
    simpa [Nat.succ_sub_succ_eq_sub] using Nat.choose_succ_right_eq (d + 1) j
  rw [Nat.succ_sub_one]
  linarith [h1, h2]

private lemma choose_mul_nat {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) :
    j * n.choose j = n * (n - 1).choose (j - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simpa [mul_comm] using (Nat.add_one_mul_choose_eq d r).symm

private lemma hasDerivAt_orderStatCDFPoly {n k : ℕ} (hk : k < n) (u : ℝ) :
    HasDerivAt (orderStatCDFPoly n k)
      (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * u ^ k * (1 - u) ^ (n - k - 1)) u := by
  have hterm (j : ℕ) (hj : j ∈ Finset.Icc (k + 1) n) :
      HasDerivAt (fun t : ℝ ↦ (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j))
        ((n : ℝ) * ((n - 1).choose (j - 1) : ℝ) * u ^ (j - 1) * (1 - u) ^ (n - j) -
          (if j < n then (n : ℝ) * ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - j - 1)
            else 0)) u := by
    have hj_ge : 1 ≤ j := by
      rw [Finset.mem_Icc] at hj
      omega
    have hn_ge : 1 ≤ n := by omega
    have hpow1 : HasDerivAt (fun t : ℝ ↦ (n.choose j : ℝ) * t ^ j)
        ((n.choose j : ℝ) * ((j : ℝ) * u ^ (j - 1))) u := by
      simpa using ((hasDerivAt_pow j u).const_mul (n.choose j : ℝ))
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n - j))
        ((n - j : ℕ) * (1 - u) ^ (n - j - 1) * (-1)) u := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      exact (hasDerivAt_pow (n - j) (1 - u)).comp u hsub
    have hmul := hpow1.fun_mul h1
    refine hmul.congr_deriv ?_
    have hch_left : (j : ℝ) * (n.choose j : ℝ) = (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) := by
      exact_mod_cast choose_mul_nat hn_ge hj_ge
    by_cases hjn : j < n
    · simp only [hjn, ↓reduceIte]
      have hch_right :
          ((n - j : ℕ) : ℝ) * (n.choose j : ℝ) = (n : ℝ) * ((n - 1).choose j : ℝ) := by
        exact_mod_cast choose_mul_sub_nat hjn
      calc (n.choose j : ℝ) * ((j : ℝ) * u ^ (j - 1)) * (1 - u) ^ (n - j) +
            (n.choose j : ℝ) * u ^ j * (((n - j : ℕ) : ℝ) * (1 - u) ^ (n - j - 1) * (-1))
          = ((j : ℝ) * (n.choose j : ℝ)) * u ^ (j - 1) * (1 - u) ^ (n - j) -
              (((n - j : ℕ) : ℝ) * (n.choose j : ℝ)) * u ^ j * (1 - u) ^ (n - j - 1) := by
            ring
        _ = (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) * u ^ (j - 1) * (1 - u) ^ (n - j) -
              (n : ℝ) * ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - j - 1) := by
            rw [hch_left, hch_right]
    · simp only [hjn, ↓reduceIte]
      have hjeq : j = n := by
        rw [Finset.mem_Icc] at hj
        omega
      rw [hjeq, Nat.sub_self]
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero]
      calc (n.choose n : ℝ) * ((n : ℝ) * u ^ (n - 1)) * (1 - u) ^ 0
          = ((n : ℝ) * (n.choose n : ℝ)) * u ^ (n - 1) * (1 - u) ^ 0 := by ring
        _ = (n : ℝ) * ((n - 1).choose (n - 1) : ℝ) * u ^ (n - 1) * (1 - u) ^ 0 := by
            have hn_ch : (n : ℝ) * (n.choose n : ℝ) =
                (n : ℝ) * ((n - 1).choose (n - 1) : ℝ) := by
              exact_mod_cast choose_mul_nat hn_ge hn_ge
            rw [hn_ch]
  have hsum : HasDerivAt (orderStatCDFPoly n k) _ u := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  let b : ℕ → ℝ := fun r ↦
    (n : ℝ) * ((n - 1).choose r : ℝ) * u ^ r * (1 - u) ^ (n - 1 - r)
  have htele :
      ∑ j ∈ Finset.Icc (k + 1) n,
          ((n : ℝ) * ((n - 1).choose (j - 1) : ℝ) * u ^ (j - 1) * (1 - u) ^ (n - j) -
            if j < n then (n : ℝ) * ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - j - 1)
            else 0) =
        b k := by
    have h1 :
        ∑ j ∈ Finset.Icc (k + 1) n,
            (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) * u ^ (j - 1) * (1 - u) ^ (n - j) =
          ∑ r ∈ Finset.Icc k (n - 1), b r := by
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel r 1⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hexp : n - j = n - 1 - (j - 1) := by omega
        simp [b, hexp]
    have h2 :
        ∑ j ∈ Finset.Icc (k + 1) n,
            (if j < n then (n : ℝ) * ((n - 1).choose j : ℝ) * u ^ j * (1 - u) ^ (n - j - 1)
              else 0) =
          ∑ r ∈ Finset.Icc (k + 1) (n - 1), b r := by
      rw [← Finset.sum_filter]
      have hfil : (Finset.Icc (k + 1) n).filter (fun j ↦ j < n) = Finset.Icc (k + 1) (n - 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hfil]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hexp : n - r - 1 = n - 1 - r := by omega
      simp [b, hexp]
    rw [Finset.sum_sub_distrib, h1, h2]
    have hsplit : Finset.Icc k (n - 1) = insert k (Finset.Icc (k + 1) (n - 1)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not : k ∉ Finset.Icc (k + 1) (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hk_not]
    ring
  rw [htele]
  have hk_choose :
      (n : ℝ) * ((n - 1).choose k : ℝ) = ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) := by
    exact_mod_cast (choose_mul_nat (by omega : 1 ≤ n) (by omega : 1 ≤ k + 1)).symm
  dsimp [b]
  have hexp : n - 1 - k = n - k - 1 := by omega
  rw [hk_choose, hexp]

/-- **Lebesgue density of the `k`-th order statistic**: for `k : Fin n` and any real probability
measure `μ` presented by a nonnegative Lebesgue density `f`, the pushforward law of
`TauCeti.orderStatistic k` under the `n`-fold i.i.d. product measure is presented by
`orderStatMarginalPDF n k (cdf μ) f`. -/
theorem map_orderStatistic_pi_eq_withDensity {n : ℕ} (k : Fin n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k) =
      volume.withDensity fun x ↦ orderStatMarginalPDF n k (cdf μ) f x := by
  have _ : IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) :=
    (Measure.isProbabilityMeasure_map_iff (TauCeti.measurable_orderStatistic k).aemeasurable).mpr
      inferInstance
  let G : ℝ → ℝ := fun x ↦ orderStatCDFPoly n k (cdf μ x)
  let g : ℝ → ℝ := orderStatMarginalPDFReal n k (cdf μ) f
  have hGm : ∀ x, cdf ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) x = G x :=
    fun x ↦ by
      rw [TauCeti.Probability.cdf_map_orderStatistic_pi]
      rfl
  have hgnn : 0 ≤ᵐ[volume] g := by
    filter_upwards [hnn] with x hx
    exact orderStatMarginalPDFReal_nonneg n k (cdf_nonneg μ x) (cdf_le_one μ x) hx
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have hcont : Continuous (orderStatCDFPoly n k) := (contDiff_orderStatCDFPoly n k).continuous
    rw [show G = orderStatCDFPoly n k ∘ cdf μ from rfl]
    simpa [orderStatCDFPoly_zero] using (hcont.tendsto 0).comp (tendsto_cdf_atBot μ)
  have hG_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval G a b := fun a b ↦
    AbsolutelyContinuousOnInterval.comp_of_contDiffAt
      (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hnn a b)
      (φ := orderStatCDFPoly n k) fun _ _ ↦ (contDiff_orderStatCDFPoly n k).contDiffAt
  have hG_deriv : ∀ᵐ x, HasDerivAt G (g x) x := by
    filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hnn]
      with x hx
    have hpoly := (hasDerivAt_orderStatCDFPoly k.isLt (cdf μ x)).comp x hx
    refine hpoly.congr_deriv ?_
    dsimp [g]
    rw [orderStatMarginalPDFReal_of_lt k.isLt]
  simpa [orderStatMarginalPDF] using
    measure_eq_withDensity_ofReal_of_absolutelyContinuous hGm hgnn hG_bot hG_ac hG_deriv

private lemma lintegral_orderStatMarginalPDFReal_eq_one {n : ℕ} (k : Fin n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    ∫⁻ x, ENNReal.ofReal (orderStatMarginalPDFReal n k (cdf μ) f x) = 1 := by
  have hlaw := map_orderStatistic_pi_eq_withDensity k hμ hfm hnn
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) :=
    (Measure.isProbabilityMeasure_map_iff (TauCeti.measurable_orderStatistic k).aemeasurable).mpr
      inferInstance
  have huniv :
      (volume.withDensity fun x ↦ orderStatMarginalPDF n k (cdf μ) f x) Set.univ = 1 := by
    rw [← hlaw, measure_univ]
  simpa [orderStatMarginalPDF, withDensity_apply _ MeasurableSet.univ] using huniv

/-- The order-statistic marginal density `ProbabilityTheory.orderStatMarginalPDFReal n k (cdf μ) f`
is Lebesgue integrable whenever `μ` is a probability measure presented by a nonnegative density
`f`. -/
theorem integrable_orderStatMarginalPDFReal {n : ℕ} (k : Fin n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    Integrable (orderStatMarginalPDFReal n k (cdf μ) f) := by
  have hlint := lintegral_orderStatMarginalPDFReal_eq_one k hμ hfm hnn
  have hmeas : AEStronglyMeasurable (orderStatMarginalPDFReal n k (cdf μ) f) volume :=
    (aemeasurable_orderStatMarginalPDFReal n k (monotone_cdf μ).measurable.aemeasurable
      hfm).aestronglyMeasurable
  have hgnn : 0 ≤ᵐ[volume] orderStatMarginalPDFReal n k (cdf μ) f := by
    filter_upwards [hnn] with x hx
    exact orderStatMarginalPDFReal_nonneg n k (cdf_nonneg μ x) (cdf_le_one μ x) hx
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hcongr : (fun x ↦ ENNReal.ofReal ‖orderStatMarginalPDFReal n k (cdf μ) f x‖) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (orderStatMarginalPDFReal n k (cdf μ) f x) := by
    filter_upwards [hgnn] with x hx
    rw [Real.norm_of_nonneg hx]
  rw [lintegral_congr_ae hcongr, hlint]
  exact ENNReal.one_lt_top

/-- The order-statistic marginal density `ProbabilityTheory.orderStatMarginalPDFReal n k (cdf μ) f`
integrates to `1` over `ℝ`. -/
theorem integral_orderStatMarginalPDFReal_eq_one {n : ℕ} (k : Fin n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) :
    ∫ x, orderStatMarginalPDFReal n k (cdf μ) f x = 1 := by
  have hlint := lintegral_orderStatMarginalPDFReal_eq_one k hμ hfm hnn
  have hgnn : 0 ≤ᵐ[volume] orderStatMarginalPDFReal n k (cdf μ) f := by
    filter_upwards [hnn] with x hx
    exact orderStatMarginalPDFReal_nonneg n k (cdf_nonneg μ x) (cdf_le_one μ x) hx
  have hmeas := aemeasurable_orderStatMarginalPDFReal n k (monotone_cdf μ).measurable.aemeasurable
    hfm
  rw [integral_eq_lintegral_of_nonneg_ae hgnn hmeas.aestronglyMeasurable, hlint, ENNReal.toReal_one]

end ProbabilityTheory
