module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.HasLaw

/-!
# Maxima of Independent Exponential Random Variables and Rényi's Representation

Develops the distributional theory, Rényi spacing representation, exact harmonic-number
expectation, and asymptotic logarithmic scaling for maxima of finite independent identically
distributed families of exponential random variables:

1. **Finite maxima and Rényi spacing sums**: `ProbabilityTheory.finFamilyMax` for the pointwise
   maximum of a nonempty finite family of real-valued random variables, together with Rényi's
   weighted exponential sums `ProbabilityTheory.renyiExpSum` and `ProbabilityTheory.renyiExpSumRev`,
   measurability (`@[fun_prop]`), and reversal equivalence.
2. **Maximum CDF of i.i.d. exponentials**: `ProbabilityTheory.cdf_finFamilyMax_iid_expMeasure`
   showing that the maximum of `Q ≥ 1` independent `expMeasure r` variables (`0 < r`) has
   cumulative distribution function `t ↦ (1 - exp (-r * t)) ^ Q` on `[0, ∞)` and `0` on `(-∞, 0)`.
3. **Rényi's distributional representation**: `ProbabilityTheory.cdf_renyiExpSum_iid_expMeasure`,
   `ProbabilityTheory.hasLaw_finFamilyMax_eq_renyiExpSum`, and
   `ProbabilityTheory.hasLaw_finFamilyMax_eq_renyiExpSumRev`, proving by induction on `Q` via
   Fubini's theorem and the fundamental theorem of calculus that `finFamilyMax X` has the same law
   as `r⁻¹ * ∑ j : Fin Q, γ j / (j + 1)` and `r⁻¹ * ∑ j : Fin Q, γ j / (Q - j)` for i.i.d.
   unit-rate exponentials `γ`.
4. **Integrability and harmonic-number expectation**:
   `ProbabilityTheory.integrable_finFamilyMax_expMeasure`,
   `ProbabilityTheory.integral_finFamilyMax_expMeasure`
   (`∫ ω, finFamilyMax X ω ∂P = r⁻¹ * harmonic Q`), and
   `ProbabilityTheory.integral_finFamilyMax_expMeasure_eq_sum`.
5. **Logarithmic scaling and strict finite-sample gap**:
   `ProbabilityTheory.tendsto_harmonic_sub_log_eulerMascheroni`,
   `ProbabilityTheory.tendsto_const_mul_harmonic_sub_log`,
   `ProbabilityTheory.tendsto_const_mul_harmonic_div_log`,
   `ProbabilityTheory.lt_const_mul_harmonic_log_eulerMascheroni` (strict inequality
   `r⁻¹ * (log Q + γ) < r⁻¹ * harmonic Q` for all `Q ≥ 1`), and concrete benchmark and
   sharpness witnesses.

## Main declarations

* `ProbabilityTheory.finFamilyMax`, `ProbabilityTheory.finFamilyMax_def`,
  `ProbabilityTheory.finFamilyMax_apply`, `ProbabilityTheory.measurable_finFamilyMax`,
  `ProbabilityTheory.aemeasurable_finFamilyMax`, `ProbabilityTheory.le_finFamilyMax`,
  `ProbabilityTheory.finFamilyMax_le_iff`
* `ProbabilityTheory.renyiExpSum`, `ProbabilityTheory.renyiExpSum_def`,
  `ProbabilityTheory.renyiExpSum_apply`, `ProbabilityTheory.measurable_renyiExpSum`,
  `ProbabilityTheory.renyiExpSumRev`, `ProbabilityTheory.renyiExpSumRev_def`,
  `ProbabilityTheory.renyiExpSumRev_apply`, `ProbabilityTheory.measurable_renyiExpSumRev`,
  `ProbabilityTheory.renyiExpSumRev_eq_renyiExpSum_rev`
* `ProbabilityTheory.cdf_finFamilyMax_iid_expMeasure`
* `ProbabilityTheory.cdf_renyiExpSum_iid_expMeasure`,
  `ProbabilityTheory.cdf_renyiExpSumRev_iid_expMeasure`,
  `ProbabilityTheory.hasLaw_finFamilyMax_eq_renyiExpSum`,
  `ProbabilityTheory.hasLaw_finFamilyMax_eq_renyiExpSumRev`
* `ProbabilityTheory.integrable_finFamilyMax_expMeasure`,
  `ProbabilityTheory.integral_finFamilyMax_expMeasure`,
  `ProbabilityTheory.integral_finFamilyMax_expMeasure_eq_sum`
* `ProbabilityTheory.tendsto_harmonic_sub_log_eulerMascheroni`,
  `ProbabilityTheory.tendsto_const_mul_harmonic_sub_log`,
  `ProbabilityTheory.tendsto_const_mul_harmonic_div_log`,
  `ProbabilityTheory.lt_const_mul_harmonic_log_eulerMascheroni`,
  `ProbabilityTheory.lt_integral_finFamilyMax_expMeasure_log_eulerMascheroni`,
  `ProbabilityTheory.integral_finFamilyMax_expMeasure_one_witness`,
  `ProbabilityTheory.integral_finFamilyMax_expMeasure_two_witness`,
  `ProbabilityTheory.not_lt_const_mul_harmonic_log_eulerMascheroni_zero`

## References

* Jiancheng An, Qingqing Wu, Chau Yuen, *Scalable Channel Estimation and Reflection Optimization
  for Reconfigurable Intelligent Surface-Enhanced OFDM Systems*, arXiv:2110.12799 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Finite Maxima and Rényi Spacing Sums -/

section Defs

/-- Pointwise maximum of a nonempty finite family `X : Fin Q → Ω → ℝ` of real-valued functions. -/
@[expose]
def finFamilyMax {Ω : Type*} {Q : ℕ} [NeZero Q] (X : Fin Q → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun q ↦ X q ω)

/-- Unfolding lemma for `finFamilyMax`. -/
theorem finFamilyMax_def {Ω : Type*} {Q : ℕ} [NeZero Q] (X : Fin Q → Ω → ℝ) :
    finFamilyMax X = fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun q ↦ X q ω) := rfl

/-- Evaluation lemma for `finFamilyMax` at a sample point `ω`. -/
@[simp, grind =]
theorem finFamilyMax_apply {Ω : Type*} {Q : ℕ} [NeZero Q] (X : Fin Q → Ω → ℝ) (ω : Ω) :
    finFamilyMax X ω = Finset.univ.sup' Finset.univ_nonempty (fun q ↦ X q ω) := rfl

/-- Pointwise maximum of a finite family of measurable real-valued functions is measurable. -/
@[fun_prop]
theorem measurable_finFamilyMax {Ω : Type*} [MeasurableSpace Ω] {Q : ℕ} [NeZero Q]
    {X : Fin Q → Ω → ℝ} (hX : ∀ q, Measurable (X q)) :
    Measurable (finFamilyMax X) := by
  rw [finFamilyMax_def]
  simp_rw [Finset.sup'_univ_eq_ciSup]
  exact Measurable.iSup hX

/-- Pointwise maximum of a finite family of a.e. measurable real-valued functions is a.e.
measurable. -/
@[fun_prop]
theorem aemeasurable_finFamilyMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Q : ℕ} [NeZero Q]
    {X : Fin Q → Ω → ℝ} (hX : ∀ q, AEMeasurable (X q) P) :
    AEMeasurable (finFamilyMax X) P := by
  rw [finFamilyMax_def]
  simp_rw [Finset.sup'_univ_eq_ciSup]
  exact AEMeasurable.iSup hX

/-- Each coordinate `X q ω` is bounded above by `finFamilyMax X ω`. -/
theorem le_finFamilyMax {Ω : Type*} {Q : ℕ} [NeZero Q] (X : Fin Q → Ω → ℝ) (ω : Ω) (q : Fin Q) :
    X q ω ≤ finFamilyMax X ω :=
  Finset.le_sup' (fun q ↦ X q ω) (Finset.mem_univ q)

/-- The finite maximum `finFamilyMax X ω` is at most `t` if and only if every coordinate `X q ω`
is at most `t`. -/
theorem finFamilyMax_le_iff {Ω : Type*} {Q : ℕ} [NeZero Q]
    (X : Fin Q → Ω → ℝ) (ω : Ω) (t : ℝ) :
    finFamilyMax X ω ≤ t ↔ ∀ q : Fin Q, X q ω ≤ t := by
  simp [finFamilyMax_apply, Finset.sup'_le_iff]

/-- Rényi's forward weighted exponential spacing sum `∑ j : Fin Q, γ j ω / (j + 1)`. -/
@[expose]
def renyiExpSum {Ω : Type*} {Q : ℕ} (γ : Fin Q → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin Q, γ j ω / ((j : ℕ) + 1 : ℝ)

/-- Unfolding lemma for `renyiExpSum`. -/
theorem renyiExpSum_def {Ω : Type*} {Q : ℕ} (γ : Fin Q → Ω → ℝ) :
    renyiExpSum γ = fun ω ↦ ∑ j : Fin Q, γ j ω / ((j : ℕ) + 1 : ℝ) := rfl

/-- Evaluation lemma for `renyiExpSum` at a sample point `ω`. -/
@[simp, grind =]
theorem renyiExpSum_apply {Ω : Type*} {Q : ℕ} (γ : Fin Q → Ω → ℝ) (ω : Ω) :
    renyiExpSum γ ω = ∑ j : Fin Q, γ j ω / ((j : ℕ) + 1 : ℝ) := rfl

/-- Rényi's forward spacing sum of measurable real-valued functions is measurable. -/
@[fun_prop]
theorem measurable_renyiExpSum {Ω : Type*} [MeasurableSpace Ω] {Q : ℕ}
    {γ : Fin Q → Ω → ℝ} (hγ : ∀ j, Measurable (γ j)) :
    Measurable (renyiExpSum γ) := by
  rw [renyiExpSum_def]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (hγ j).div_const _

/-- Rényi's reverse-indexed weighted exponential spacing sum
`∑ j : Fin Q, γ j ω / (Q - j)`. -/
@[expose]
def renyiExpSumRev {Ω : Type*} {Q : ℕ} (γ : Fin Q → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin Q, γ j ω / ((Q - (j : ℕ) : ℕ) : ℝ)

/-- Unfolding lemma for `renyiExpSumRev`. -/
theorem renyiExpSumRev_def {Ω : Type*} {Q : ℕ} (γ : Fin Q → Ω → ℝ) :
    renyiExpSumRev γ = fun ω ↦ ∑ j : Fin Q, γ j ω / ((Q - (j : ℕ) : ℕ) : ℝ) := rfl

/-- Evaluation lemma for `renyiExpSumRev` at a sample point `ω`. -/
@[simp, grind =]
theorem renyiExpSumRev_apply {Ω : Type*} {Q : ℕ} (γ : Fin Q → Ω → ℝ) (ω : Ω) :
    renyiExpSumRev γ ω = ∑ j : Fin Q, γ j ω / ((Q - (j : ℕ) : ℕ) : ℝ) := rfl

/-- Rényi's reverse-indexed spacing sum of measurable real-valued functions is measurable. -/
@[fun_prop]
theorem measurable_renyiExpSumRev {Ω : Type*} [MeasurableSpace Ω] {Q : ℕ}
    {γ : Fin Q → Ω → ℝ} (hγ : ∀ j, Measurable (γ j)) :
    Measurable (renyiExpSumRev γ) := by
  rw [renyiExpSumRev_def]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (hγ j).div_const _

/-- Reversing the index order transforms `renyiExpSumRev γ` into `renyiExpSum (γ ∘ Fin.rev)`. -/
theorem renyiExpSumRev_eq_renyiExpSum_rev {Ω : Type*} {Q : ℕ}
    (γ : Fin Q → Ω → ℝ) (ω : Ω) :
    renyiExpSumRev γ ω = renyiExpSum (fun j ↦ γ (Fin.rev j)) ω := by
  rw [renyiExpSumRev_apply, renyiExpSum_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  rw [Fin.revPerm_apply, Fin.rev_rev]
  have hj : (j : ℕ) < Q := j.isLt
  have hsub : (Fin.rev j : ℕ) + 1 = Q - (j : ℕ) := by
    rw [Fin.val_rev]
    omega
  rw [← hsub]
  push_cast
  rfl

end Defs

/-! ### 2. Cumulative Distribution Function of Exponential Maxima -/

section CdfMax

/-- The cumulative distribution function of the maximum of `Q ≥ 1` independent identically
distributed `expMeasure r` random variables (`0 < r`) equals `(1 - exp (-r * t)) ^ Q` for
`0 ≤ t` and `0` for `t < 0`. -/
theorem cdf_finFamilyMax_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : ℕ} [NeZero Q] {r : ℝ} (hr : 0 < r)
    {X : Fin Q → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ q, HasLaw (X q) (expMeasure r) P) (t : ℝ) :
    cdf (P.map (finFamilyMax X)) t = if 0 ≤ t then (1 - Real.exp (-r * t)) ^ Q else 0 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [finFamilyMax_def, cdf_max_iid hind hlaw t, Fintype.card_fin, cdf_expMeasure_eq hr t]
  split_ifs with ht
  · rw [neg_mul]
  · exact zero_pow (NeZero.ne Q)

end CdfMax

/-! ### 3. Rényi's Distributional Representation -/

section RenyiRepresentation

private lemma cdf_renyiExpSum_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ (n : ℕ) {γ : Fin (n + 1) → Ω → ℝ}, iIndepFun γ P →
      (∀ j, HasLaw (γ j) (expMeasure 1) P) →
      ∀ t : ℝ, cdf (P.map (renyiExpSum γ)) t =
        if 0 ≤ t then (1 - Real.exp (-t)) ^ (n + 1) else 0
  | 0, γ, _hind, hlaw, t => by
    have hEq : renyiExpSum γ = γ 0 := by
      ext ω
      simp [renyiExpSum_apply]
    rw [hEq, (hlaw 0).map_eq, cdf_expMeasure_eq one_pos t]
    split_ifs <;> simp
  | n + 1, γ, hind, hlaw, t => by
    let γ' : Fin (n + 1) → Ω → ℝ := fun j ↦ γ j.castSucc
    let S : Ω → ℝ := renyiExpSum γ'
    let rY : ℝ := (n : ℝ) + 2
    have hrY : 0 < rY := by positivity
    let Y : Ω → ℝ := fun ω ↦ γ (Fin.last (n + 1)) ω / rY
    have hind' : iIndepFun γ' P := hind.precomp (Fin.castSucc_injective (n + 1))
    have hlaw' : ∀ j, HasLaw (γ' j) (expMeasure 1) P := fun j ↦ hlaw j.castSucc
    have ih := cdf_renyiExpSum_succ n hind' hlaw'
    have hS_aemeas : AEMeasurable S P := by
      rw [show S = ∑ j : Fin (n + 1), fun ω ↦ γ' j ω / ((j : ℕ) + 1 : ℝ) by
        ext ω
        simp [S, renyiExpSum_apply]]
      exact Finset.aemeasurable_sum Finset.univ fun j _ ↦ (hlaw' j).aemeasurable.div_const _
    have hY_law : HasLaw Y (expMeasure rY) P := by
      have hscale : (fun ω ↦ rY⁻¹ * γ (Fin.last (n + 1)) ω) = Y := by
        ext ω
        simp [Y, div_eq_inv_mul]
      have hmap := (hasLaw_map (measurable_const_mul rY⁻¹).aemeasurable).comp
        (hlaw (Fin.last (n + 1)))
      rw [expMeasure_map_const_mul (inv_pos.mpr hrY), one_div, inv_inv] at hmap
      simpa [Function.comp_def, hscale] using hmap
    have hSY_indep : IndepFun S Y P := by
      let f : Fin (n + 2) → Ω → ℝ := fun j ω ↦ γ j ω / ((j : ℕ) + 1 : ℝ)
      have hf_indep : iIndepFun f P :=
        hind.comp (fun j x ↦ x / ((j : ℕ) + 1 : ℝ)) fun j ↦ by fun_prop
      have hf_aemeas : ∀ j, AEMeasurable (f j) P := fun j ↦ (hlaw j).aemeasurable.div_const _
      have hnotmem : Fin.last (n + 1) ∉ Finset.univ.image Fin.castSucc := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj
        have hj_lt : (j : ℕ) < n + 1 := j.isLt
        have hval := congrArg Fin.val hj
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        omega
      have hindep_sum := hf_indep.indepFun_finsetSum_of_notMem₀ hf_aemeas hnotmem
      have hsum_eq : (∑ j ∈ Finset.univ.image Fin.castSucc, f j) = S := by
        ext ω
        rw [Finset.sum_apply,
          Finset.sum_image (fun a _ b _ hab ↦ Fin.castSucc_injective (n + 1) hab)]
        simp [S, renyiExpSum_apply, f, γ']
      have hlast_eq : f (Fin.last (n + 1)) = Y := by
        ext ω
        simp [f, Y, rY]
        ring
      rwa [hsum_eq, hlast_eq] at hindep_sum
    let μS : Measure ℝ := P.map S
    have _ : IsProbabilityMeasure μS :=
      (Measure.isProbabilityMeasure_map_iff hS_aemeas).mpr inferInstance
    have _ : IsProbabilityMeasure (expMeasure rY) := isProbabilityMeasure_expMeasure hrY
    have hsum_eq : renyiExpSum γ = fun ω ↦ S ω + Y ω := by
      ext ω
      rw [renyiExpSum_apply, Fin.sum_univ_castSucc]
      simp [S, renyiExpSum_apply, γ', Y, rY]
      ring
    have hpair : HasLaw (fun ω ↦ (S ω, Y ω)) (μS.prod (expMeasure rY)) P :=
      hSY_indep.hasLaw_prod (hasLaw_map hS_aemeas) hY_law
    have hsum_law : P.map (renyiExpSum γ) =
        (μS.prod (expMeasure rY)).map (fun z : ℝ × ℝ ↦ z.1 + z.2) := by
      rw [hsum_eq]
      have hcomp : (fun ω ↦ S ω + Y ω) = (fun z : ℝ × ℝ ↦ z.1 + z.2) ∘ (fun ω ↦ (S ω, Y ω)) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hpair.aemeasurable,
        hpair.map_eq]
    rw [cdf_eq_real, hsum_law, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    let A : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 + z.2 ≤ t}
    have hA_meas : MeasurableSet A :=
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    have hpre : (fun z : ℝ × ℝ ↦ z.1 + z.2) ⁻¹' Iic t = A := rfl
    rw [hpre, ← integral_indicator_one hA_meas]
    have hint_prod : Integrable (A.indicator (1 : ℝ × ℝ → ℝ))
        (μS.prod (expMeasure rY)) :=
      Integrable.indicator (integrable_const 1) hA_meas
    rw [integral_prod_symm _ hint_prod]
    have hinner : ∀ y : ℝ,
        (∫ x, A.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂μS) = cdf μS (t - y) := by
      intro y
      have hslice : (fun x : ℝ ↦ A.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
          (Iic (t - y)).indicator (1 : ℝ → ℝ) := by
        ext x
        simp only [A, Pi.one_apply, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic,
          le_sub_iff_add_le]
      rw [hslice, integral_indicator_one measurableSet_Iic, ← cdf_eq_real]
    simp_rw [hinner, integral_expMeasure_eq_integral_Ioi hrY, smul_eq_mul]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht]
      have hsub : Ioc 0 t ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
      have hzero : ∀ y ∈ Ioi (0 : ℝ), y ∉ Ioc 0 t →
          rY * Real.exp (-(rY * y)) * cdf μS (t - y) = 0 := by
        intro y hy hy_not
        simp only [mem_Ioi, mem_Ioc, not_and, not_le] at hy hy_not
        have hlt : t - y < 0 := sub_neg.mpr (hy_not hy)
        dsimp only [μS, S]
        rw [ih (t - y), ite_eq_right (not_le.mpr hlt), mul_zero]
      rw [← integral_indicator measurableSet_Ioi]
      have hind_eq : (Ioi (0 : ℝ)).indicator
          (fun y ↦ rY * Real.exp (-(rY * y)) * cdf μS (t - y)) =
          (Ioc 0 t).indicator
          (fun y ↦ rY * Real.exp (-(rY * y)) * cdf μS (t - y)) := by
        ext y
        by_cases hy_ioc : y ∈ Ioc 0 t
        · simp [hy_ioc, hsub hy_ioc]
        · by_cases hy_ioi : y ∈ Ioi (0 : ℝ)
          · simp [hy_ioi, hy_ioc, hzero y hy_ioi hy_ioc]
          · simp [hy_ioi, hy_ioc]
      rw [hind_eq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ht]
      have hcongr : EqOn
          (fun y ↦ rY * Real.exp (-(rY * y)) * cdf μS (t - y))
          (fun y ↦ rY * Real.exp (-y) * (Real.exp (-y) - Real.exp (-t)) ^ (n + 1))
          (uIcc 0 t) := by
        intro y hy
        rw [uIcc_of_le ht] at hy
        have hty : 0 ≤ t - y := sub_nonneg.mpr hy.2
        dsimp only [μS, S]
        rw [ih (t - y), ite_eq_left hty]
        have hexp1 : Real.exp (-(rY * y)) = Real.exp (-y) * (Real.exp (-y)) ^ (n + 1) := by
          have hpow : (Real.exp (-y)) ^ (n + 1) = Real.exp (-((n + 1 : ℕ) : ℝ) * y) := by
            rw [← exp_natCast_mul]
            ring_nf
          rw [hpow, ← Real.exp_add]
          congr 1
          simp [rY]
          ring
        have hexp2 : Real.exp (-y) * (1 - Real.exp (-(t - y))) =
            Real.exp (-y) - Real.exp (-t) := by
          rw [mul_sub, mul_one, ← Real.exp_add]
          congr 2
          ring
        calc
          rY * Real.exp (-(rY * y)) * (1 - Real.exp (-(t - y))) ^ (n + 1)
              = rY * Real.exp (-y) * ((Real.exp (-y)) ^ (n + 1) *
                  (1 - Real.exp (-(t - y))) ^ (n + 1)) := by
                rw [hexp1]
                ring
          _ = rY * Real.exp (-y) * (Real.exp (-y) * (1 - Real.exp (-(t - y)))) ^ (n + 1) := by
                rw [← mul_pow]
          _ = rY * Real.exp (-y) * (Real.exp (-y) - Real.exp (-t)) ^ (n + 1) := by
                rw [hexp2]
      rw [intervalIntegral.integral_congr hcongr]
      let F : ℝ → ℝ := fun y ↦ -(Real.exp (-y) - Real.exp (-t)) ^ (n + 2)
      have hF_deriv : ∀ y ∈ uIcc 0 t,
          HasDerivAt F (rY * Real.exp (-y) * (Real.exp (-y) - Real.exp (-t)) ^ (n + 1)) y := by
        intro y _
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - Real.exp (-t)) (-Real.exp (-y)) y := by
          simpa using ((hasDerivAt_neg y).exp.sub_const (Real.exp (-t)))
        have h2 : HasDerivAt (fun x : ℝ ↦ (Real.exp (-x) - Real.exp (-t)) ^ (n + 2))
            (((n + 2 : ℕ) : ℝ) * (Real.exp (-y) - Real.exp (-t)) ^ (n + 1) * (-Real.exp (-y))) y :=
          h1.pow (n + 2)
        convert h2.neg using 1
        simp [rY]
        ring
      have hcont : Continuous
          (fun y ↦ rY * Real.exp (-y) * (Real.exp (-y) - Real.exp (-t)) ^ (n + 1)) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 t)]
      simp [F]
    · rw [ite_eq_right ht]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      have hlt : t - y < 0 := by
        have hy0 : 0 < y := hy
        linarith
      dsimp only [μS, S]
      rw [ih (t - y), ite_eq_right (not_le.mpr hlt), mul_zero]

/-- The cumulative distribution function of Rényi's weighted exponential spacing sum
`renyiExpSum γ` for `Q ≥ 1` i.i.d. `expMeasure 1` random variables equals `(1 - exp (-t)) ^ Q`
for `0 ≤ t` and `0` for `t < 0`. -/
theorem cdf_renyiExpSum_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Q : ℕ) [NeZero Q] {γ : Fin Q → Ω → ℝ}
    (hind : iIndepFun γ P) (hlaw : ∀ j, HasLaw (γ j) (expMeasure 1) P) (t : ℝ) :
    cdf (P.map (renyiExpSum γ)) t = if 0 ≤ t then (1 - Real.exp (-t)) ^ Q else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne Q)
  exact cdf_renyiExpSum_succ n hind hlaw t

/-- The cumulative distribution function of Rényi's reverse-indexed weighted exponential spacing
sum `renyiExpSumRev γ` for `Q ≥ 1` i.i.d. `expMeasure 1` random variables equals
`(1 - exp (-t)) ^ Q` for `0 ≤ t` and `0` for `t < 0`. -/
theorem cdf_renyiExpSumRev_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Q : ℕ) [NeZero Q] {γ : Fin Q → Ω → ℝ}
    (hind : iIndepFun γ P) (hlaw : ∀ j, HasLaw (γ j) (expMeasure 1) P) (t : ℝ) :
    cdf (P.map (renyiExpSumRev γ)) t = if 0 ≤ t then (1 - Real.exp (-t)) ^ Q else 0 := by
  have hrev : renyiExpSumRev γ = renyiExpSum (fun j ↦ γ (Fin.rev j)) := by
    ext ω
    exact renyiExpSumRev_eq_renyiExpSum_rev γ ω
  rw [hrev]
  exact cdf_renyiExpSum_iid_expMeasure Q
    (hind.precomp Fin.rev_injective) (fun j ↦ hlaw (Fin.rev j)) t

/-- **Rényi's distributional representation (forward spacing form)**: the maximum of `Q ≥ 1` i.i.d.
exponential random variables of rate `r > 0` has the same law as `r⁻¹ * renyiExpSum γ`, where `γ`
is a family of `Q` i.i.d. unit-rate exponential random variables. -/
theorem hasLaw_finFamilyMax_eq_renyiExpSum {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Q : ℕ} [NeZero Q] {r : ℝ} (hr : 0 < r)
    {X : Fin Q → Ω → ℝ} (hXind : iIndepFun X P)
    (hXlaw : ∀ q, HasLaw (X q) (expMeasure r) P)
    {γ : Fin Q → Ω' → ℝ} (hγind : iIndepFun γ P')
    (hγlaw : ∀ j, HasLaw (γ j) (expMeasure 1) P') :
    HasLaw (finFamilyMax X) (P'.map (fun ω' ↦ r⁻¹ * renyiExpSum γ ω')) P := by
  have hmax_aemeas : AEMeasurable (finFamilyMax X) P := by
    simp_rw [finFamilyMax_def, Finset.sup'_univ_eq_ciSup]
    exact AEMeasurable.iSup fun q ↦ (hXlaw q).aemeasurable
  have hsum_aemeas : AEMeasurable (renyiExpSum γ) P' := by
    rw [show renyiExpSum γ = ∑ j : Fin Q, fun ω' ↦ γ j ω' / ((j : ℕ) + 1 : ℝ) by
      ext ω'
      simp [renyiExpSum_apply]]
    exact Finset.aemeasurable_sum Finset.univ fun j _ ↦ (hγlaw j).aemeasurable.div_const _
  have hscaled_aemeas : AEMeasurable (fun ω' ↦ r⁻¹ * renyiExpSum γ ω') P' :=
    hsum_aemeas.const_mul r⁻¹
  have _ : IsProbabilityMeasure (P.map (finFamilyMax X)) :=
    (Measure.isProbabilityMeasure_map_iff hmax_aemeas).mpr inferInstance
  have _ : IsProbabilityMeasure (P'.map (fun ω' ↦ r⁻¹ * renyiExpSum γ ω')) :=
    (Measure.isProbabilityMeasure_map_iff hscaled_aemeas).mpr inferInstance
  refine ⟨hmax_aemeas, Measure.eq_of_cdf _ _ ?_⟩
  ext t
  rw [cdf_finFamilyMax_iid_expMeasure hr hXind hXlaw t]
  have hmap_comp : P'.map (fun ω' ↦ r⁻¹ * renyiExpSum γ ω') =
      (P'.map (renyiExpSum γ)).map (fun x : ℝ ↦ r⁻¹ * x) := by
    have hcomp : (fun ω' ↦ r⁻¹ * renyiExpSum γ ω') = (fun x : ℝ ↦ r⁻¹ * x) ∘ renyiExpSum γ := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hsum_aemeas]
  rw [hmap_comp, cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun x : ℝ ↦ r⁻¹ * x) ⁻¹' Iic t = Iic (r * t) := by
    ext x
    simp only [mem_preimage, mem_Iic]
    exact inv_mul_le_iff₀ hr
  rw [hpre, ← cdf_eq_real, cdf_renyiExpSum_iid_expMeasure Q hγind hγlaw (r * t)]
  by_cases ht : 0 ≤ t
  · have hrt : 0 ≤ r * t := mul_nonneg hr.le ht
    rw [ite_eq_left ht, ite_eq_left hrt, neg_mul]
  · have hrt : ¬ (0 ≤ r * t) := fun h ↦ ht (nonneg_of_mul_nonneg_right h hr)
    rw [ite_eq_right ht, ite_eq_right hrt]

/-- **Rényi's distributional representation (reverse spacing form)**: the maximum of `Q ≥ 1` i.i.d.
exponential random variables of rate `r > 0` has the same law as `r⁻¹ * renyiExpSumRev γ`, where
`γ` is a family of `Q` i.i.d. unit-rate exponential random variables. -/
theorem hasLaw_finFamilyMax_eq_renyiExpSumRev {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Q : ℕ} [NeZero Q] {r : ℝ} (hr : 0 < r)
    {X : Fin Q → Ω → ℝ} (hXind : iIndepFun X P)
    (hXlaw : ∀ q, HasLaw (X q) (expMeasure r) P)
    {γ : Fin Q → Ω' → ℝ} (hγind : iIndepFun γ P')
    (hγlaw : ∀ j, HasLaw (γ j) (expMeasure 1) P') :
    HasLaw (finFamilyMax X) (P'.map (fun ω' ↦ r⁻¹ * renyiExpSumRev γ ω')) P := by
  have hrev_eq : (fun ω' ↦ r⁻¹ * renyiExpSumRev γ ω') =
      (fun ω' ↦ r⁻¹ * renyiExpSum (fun j ↦ γ (Fin.rev j)) ω') := by
    ext ω'
    rw [renyiExpSumRev_eq_renyiExpSum_rev]
  rw [hrev_eq]
  exact hasLaw_finFamilyMax_eq_renyiExpSum hr hXind hXlaw
    (hγind.precomp Fin.rev_injective) (fun j ↦ hγlaw (Fin.rev j))

end RenyiRepresentation

/-! ### 4. Integrability and Harmonic-Number Expectation -/

section Expectation

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i).add ih

/-- The finite maximum of `Q ≥ 1` exponential random variables of rate `r > 0` is Bochner
integrable. -/
theorem integrable_finFamilyMax_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : ℕ} [NeZero Q] {r : ℝ} (hr : 0 < r)
    {X : Fin Q → Ω → ℝ} (hlaw : ∀ q, HasLaw (X q) (expMeasure r) P) :
    Integrable (finFamilyMax X) P := by
  have hmax_aemeas : AEMeasurable (finFamilyMax X) P := by
    simp_rw [finFamilyMax_def, Finset.sup'_univ_eq_ciSup]
    exact AEMeasurable.iSup fun q ↦ (hlaw q).aemeasurable
  have hint_id : Integrable (fun x : ℝ ↦ x) (expMeasure r) := by
    simpa using integrable_pow_expMeasure hr 1
  have hint_q : ∀ q : Fin Q, Integrable (fun ω ↦ ‖X q ω‖) P := fun q ↦
    ((hlaw q).integrable_comp hint_id).norm
  have hint_sum : Integrable (fun ω ↦ ∑ q : Fin Q, ‖X q ω‖) P :=
    integrable_finset_sum_fun Finset.univ hint_q
  refine hint_sum.mono' hmax_aemeas.aestronglyMeasurable ?_
  filter_upwards [ae_pos_of_hasLaw_expMeasure (hlaw 0)] with ω h0
  have hnonneg : 0 ≤ finFamilyMax X ω := le_trans h0.le (le_finFamilyMax X ω 0)
  rw [Real.norm_of_nonneg hnonneg, finFamilyMax_apply, Finset.sup'_le_iff]
  intro q _
  exact (le_abs_self (X q ω)).trans
    (Finset.single_le_sum (fun q' _ ↦ abs_nonneg (X q' ω)) (Finset.mem_univ q))

/-- **Harmonic-number expectation of exponential maxima**: the expectation of the maximum of
`Q ≥ 1` independent identically distributed `expMeasure r` random variables (`0 < r`) equals
`r⁻¹ * harmonic Q`. -/
theorem integral_finFamilyMax_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : ℕ} [NeZero Q] {r : ℝ} (hr : 0 < r)
    {X : Fin Q → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ q, HasLaw (X q) (expMeasure r) P) :
    ∫ ω, finFamilyMax X ω ∂P = r⁻¹ * (harmonic Q : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let P' : Measure (Fin Q → ℝ) := Measure.pi fun _ : Fin Q ↦ expMeasure 1
  let γ : Fin Q → (Fin Q → ℝ) → ℝ := fun j ω' ↦ ω' j
  have hγind : iIndepFun γ P' :=
    iIndepFun_pi (μ := fun _ : Fin Q ↦ expMeasure 1) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ aemeasurable_id
  have hγlaw : ∀ j, HasLaw (γ j) (expMeasure 1) P' :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin Q ↦ expMeasure 1) j).hasLaw
  have hlaw_max := hasLaw_finFamilyMax_eq_renyiExpSum hr hind hlaw hγind hγlaw
  have hf_meas : Measurable (fun ω' ↦ r⁻¹ * renyiExpSum γ ω') := by fun_prop
  have hint_map : ∫ x, x ∂(P'.map fun ω' ↦ r⁻¹ * renyiExpSum γ ω') =
      ∫ ω', r⁻¹ * renyiExpSum γ ω' ∂P' := by
    simpa using integral_map hf_meas.aemeasurable aestronglyMeasurable_id
  rw [hlaw_max.integral_eq, hint_map, integral_const_mul]
  simp only [renyiExpSum_apply]
  have hint_id1 : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa using integrable_pow_expMeasure one_pos 1
  have hint_term : ∀ j : Fin Q, Integrable (fun ω' ↦ γ j ω' / ((j : ℕ) + 1 : ℝ)) P' := fun j ↦
    ((hγlaw j).integrable_comp hint_id1).div_const _
  have hsum_int :
      (∫ ω', ∑ j ∈ (Finset.univ : Finset (Fin Q)), γ j ω' / ((j : ℕ) + 1 : ℝ) ∂P') =
        ∑ j ∈ (Finset.univ : Finset (Fin Q)), ∫ ω', γ j ω' / ((j : ℕ) + 1 : ℝ) ∂P' := by
    induction (Finset.univ : Finset (Fin Q)) using Finset.induction_on with
    | empty => simp
    | insert q s hq ih =>
      simp_rw [Finset.sum_insert hq]
      rw [integral_add (hint_term q) (integrable_finset_sum_fun s hint_term), ih]
  rw [hsum_int]
  congr 1
  have hsum : (∑ j : Fin Q, ∫ ω', γ j ω' / ((j : ℕ) + 1 : ℝ) ∂P') =
      ∑ j : Fin Q, ((j : ℕ) + 1 : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_div, (hγlaw j).integral_eq, integral_id_expMeasure one_pos, inv_one, one_div]
  rw [hsum, harmonic, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rfl

/-- Equivalent reverse-index reciprocal sum formula for the expectation of the maximum of `Q ≥ 1`
i.i.d. `expMeasure r` random variables. -/
theorem integral_finFamilyMax_expMeasure_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : ℕ} [NeZero Q] {r : ℝ} (hr : 0 < r)
    {X : Fin Q → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ q, HasLaw (X q) (expMeasure r) P) :
    ∫ ω, finFamilyMax X ω ∂P = r⁻¹ * ∑ j : Fin Q, ((Q - (j : ℕ) : ℕ) : ℝ)⁻¹ := by
  rw [integral_finFamilyMax_expMeasure hr hind hlaw]
  congr 1
  have hsum : (∑ j : Fin Q, ((Q - (j : ℕ) : ℕ) : ℝ)⁻¹) =
      ∑ j : Fin Q, ((j : ℕ) + 1 : ℝ)⁻¹ := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    rw [Fin.revPerm_apply]
    have hj : (j : ℕ) < Q := j.isLt
    have hsub : (Fin.rev j : ℕ) + 1 = Q - (j : ℕ) := by
      rw [Fin.val_rev]
      omega
    rw [← hsub]
    push_cast
    rfl
  rw [hsum, harmonic, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rfl

end Expectation

/-! ### 5. Asymptotic Logarithmic Scaling and Strict Finite-Sample Gap -/

section Asymptotics

/-- The difference between the `Q`-th harmonic number and `log Q + γ` converges to `0` as
`Q → ∞`. -/
theorem tendsto_harmonic_sub_log_eulerMascheroni :
    Tendsto (fun Q : ℕ ↦ (harmonic Q : ℝ) - (Real.log Q + Real.eulerMascheroniConstant))
      atTop (𝓝 0) := by
  have h : (fun Q : ℕ ↦ (harmonic Q : ℝ) - (Real.log Q + Real.eulerMascheroniConstant)) =
      fun Q : ℕ ↦ ((harmonic Q : ℝ) - Real.log Q) - Real.eulerMascheroniConstant := by
    ext Q
    ring
  rw [h]
  simpa using Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant

/-- Rate-scaled difference `r⁻¹ * harmonic Q - r⁻¹ * (log Q + γ)` converges to `0` as
`Q → ∞`. -/
theorem tendsto_const_mul_harmonic_sub_log (r : ℝ) :
    Tendsto (fun Q : ℕ ↦
      r⁻¹ * (harmonic Q : ℝ) - r⁻¹ * (Real.log Q + Real.eulerMascheroniConstant))
      atTop (𝓝 0) := by
  have h : (fun Q : ℕ ↦
      r⁻¹ * (harmonic Q : ℝ) - r⁻¹ * (Real.log Q + Real.eulerMascheroniConstant)) =
      fun Q : ℕ ↦ r⁻¹ * ((harmonic Q : ℝ) - (Real.log Q + Real.eulerMascheroniConstant)) := by
    ext Q
    ring
  rw [h]
  simpa using (tendsto_const_nhds (x := r⁻¹)).mul tendsto_harmonic_sub_log_eulerMascheroni

/-- Relative asymptotic equivalence: for `0 < r`, the ratio
`(r⁻¹ * harmonic Q) / (r⁻¹ * (log Q + γ))` converges to `1` as `Q → ∞`. -/
theorem tendsto_const_mul_harmonic_div_log {r : ℝ} (hr : 0 < r) :
    Tendsto (fun Q : ℕ ↦
      (r⁻¹ * (harmonic Q : ℝ)) / (r⁻¹ * (Real.log Q + Real.eulerMascheroniConstant)))
      atTop (𝓝 1) := by
  have hdenom_top :
      Tendsto (fun Q : ℕ ↦ Real.log Q + Real.eulerMascheroniConstant) atTop atTop :=
    tendsto_atTop_add_const_right _ Real.eulerMascheroniConstant
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv_zero :
      Tendsto (fun Q : ℕ ↦ (Real.log Q + Real.eulerMascheroniConstant)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdenom_top
  have hrem_zero :
      Tendsto (fun Q : ℕ ↦
        ((harmonic Q : ℝ) - (Real.log Q + Real.eulerMascheroniConstant)) *
          (Real.log Q + Real.eulerMascheroniConstant)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_harmonic_sub_log_eulerMascheroni.mul hinv_zero
  have hlim :
      Tendsto (fun Q : ℕ ↦
        1 + ((harmonic Q : ℝ) - (Real.log Q + Real.eulerMascheroniConstant)) *
          (Real.log Q + Real.eulerMascheroniConstant)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hrem_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Q hQ
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hlog_nonneg : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have hdenom_pos : 0 < Real.log Q + Real.eulerMascheroniConstant :=
    add_pos_of_nonneg_of_pos hlog_nonneg (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have hr_inv : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  field_simp [hr_inv, hdenom_pos.ne']
  ring

/-- Strict finite-sample inequality: for every sample size `Q ≥ 1` and every rate `r > 0`,
`r⁻¹ * (log Q + γ) < r⁻¹ * harmonic Q`. -/
theorem lt_const_mul_harmonic_log_eulerMascheroni {Q : ℕ} (hQ : 1 ≤ Q) {r : ℝ} (hr : 0 < r) :
    r⁻¹ * (Real.log Q + Real.eulerMascheroniConstant) < r⁻¹ * (harmonic Q : ℝ) := by
  have hQ0 : Q ≠ 0 := by omega
  have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' Q
  rw [Real.eulerMascheroniSeq', ite_eq_right hQ0, lt_sub_iff_add_lt'] at hlt
  exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr hr)

/-- Strict finite-sample inequality for expected exponential maxima: for every sample size
`Q ≥ 1` and rate `r > 0`, `r⁻¹ * (log Q + γ) < ∫ ω, finFamilyMax X ω ∂P`. -/
theorem lt_integral_finFamilyMax_expMeasure_log_eulerMascheroni
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : ℕ} [NeZero Q] {r : ℝ} (hr : 0 < r) {X : Fin Q → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ q, HasLaw (X q) (expMeasure r) P) :
    r⁻¹ * (Real.log Q + Real.eulerMascheroniConstant) < ∫ ω, finFamilyMax X ω ∂P := by
  rw [integral_finFamilyMax_expMeasure hr hind hlaw]
  exact lt_const_mul_harmonic_log_eulerMascheroni (NeZero.one_le) hr

/-- Concrete benchmark witness at `Q = 1` and `r = 2` on `expMeasure 2`: the expected maximum
equals `1 / 2`, while the logarithmic approximation `(2 : ℝ)⁻¹ * (log 1 + γ)` is strictly
less than `1 / 3 < 1 / 2`. -/
theorem integral_finFamilyMax_expMeasure_one_witness :
    (∫ x, finFamilyMax (fun (_ : Fin 1) (y : ℝ) ↦ y) x ∂expMeasure 2) = 1 / 2 ∧
      (2 : ℝ)⁻¹ * (Real.log 1 + Real.eulerMascheroniConstant) < 1 / 3 ∧
      (1 / 3 : ℝ) < 1 / 2 := by
  have hr : (0 : ℝ) < 2 := by norm_num
  have _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure hr
  let X : Fin 1 → ℝ → ℝ := fun _ y ↦ y
  have hind : iIndepFun X (expMeasure 2) := by
    rw [iIndepFun_iff]
    intro s f hf
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨i, hi⟩
    · simp
    · have hs : s = {i} := by
        ext j
        simp [Subsingleton.elim j i, hi]
      subst hs
      simp
  have hlaw : ∀ q : Fin 1, HasLaw (X q) (expMeasure 2) (expMeasure 2) :=
    fun _ ↦ ⟨aemeasurable_id, Measure.map_id⟩
  have hint := integral_finFamilyMax_expMeasure hr hind hlaw
  have hharm : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
  rw [hharm, mul_one] at hint
  have hint' : (∫ x, finFamilyMax (fun (_ : Fin 1) (y : ℝ) ↦ y) x ∂expMeasure 2) = 1 / 2 := by
    simp only [X] at hint
    linarith
  refine ⟨hint', ?_, by norm_num⟩
  have hgamma : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  rw [Real.log_one, zero_add]
  linarith

/-- Concrete non-singleton benchmark witness at `Q = 2` and `r = 2` on the product space
`Measure.pi (fun _ : Fin 2 ↦ expMeasure 2)`: the expected maximum of two i.i.d. rate-`2`
exponential random variables equals `(2 : ℝ)⁻¹ * (1 + 1 / 2) = 3 / 4`. -/
theorem integral_finFamilyMax_expMeasure_two_witness :
    (∫ ω, finFamilyMax (fun (q : Fin 2) (y : Fin 2 → ℝ) ↦ y q) ω
      ∂Measure.pi (fun _ : Fin 2 ↦ expMeasure 2)) = 3 / 4 := by
  have hr : (0 : ℝ) < 2 := by norm_num
  have _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure hr
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ expMeasure 2
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun q y ↦ y q
  have hind : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ expMeasure 2) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ aemeasurable_id
  have hlaw : ∀ q : Fin 2, HasLaw (X q) (expMeasure 2) P :=
    fun q ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ expMeasure 2) q).hasLaw
  have hint := integral_finFamilyMax_expMeasure hr hind hlaw
  have hharm : (harmonic 2 : ℝ) = 3 / 2 := by
    rw [harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num
  rw [hharm] at hint
  simp only [P, X] at hint
  linarith

/-- Hypothesis-sharpness witness for `1 ≤ Q` at `Q = 0` and any `r > 0`: at `Q = 0`,
`r⁻¹ * harmonic 0 = 0` is strictly less than `r⁻¹ * (log 0 + γ) = r⁻¹ * γ`. -/
theorem not_lt_const_mul_harmonic_log_eulerMascheroni_zero {r : ℝ} (hr : 0 < r) :
    r⁻¹ * (harmonic 0 : ℝ) = 0 ∧
      r⁻¹ * (harmonic 0 : ℝ) < r⁻¹ * (Real.log 0 + Real.eulerMascheroniConstant) ∧
      ¬ (r⁻¹ * (Real.log 0 + Real.eulerMascheroniConstant) < r⁻¹ * (harmonic 0 : ℝ)) := by
  have hzero : r⁻¹ * (harmonic 0 : ℝ) = 0 := by
    simp only [harmonic_zero, Rat.cast_zero, mul_zero]
  have hlt : r⁻¹ * (harmonic 0 : ℝ) <
      r⁻¹ * (Real.log 0 + Real.eulerMascheroniConstant) := by
    rw [hzero, Real.log_zero, zero_add]
    have hgamma : 0 < Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    positivity
  exact ⟨hzero, hlt, not_lt.mpr hlt.le⟩

end Asymptotics

end ProbabilityTheory
