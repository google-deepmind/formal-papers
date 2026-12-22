module

public import PaperLib.Probability.Exchangeability.Symmetrization
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.Weighted

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weighted Exchangeability and Finite-Sample Covariate-Shift Coverage

This module formalizes weighted exchangeability of finite random families under covariate shift
and establishes the finite-sample marginal coverage theorem for weighted empirical quantiles
(R. J. Tibshirani, R. Foygel Barber, E. J. Candès, and A. Ramdas, *Conformal prediction under
covariate shift*, 2019).

## Main declarations

* `ProbabilityTheory.IsWeightedExchangeable`: a family `Z : Ω → Fin (n + 1) → α` is weighted
  exchangeable with weight function `w : α → ℝ≥0` under `P` when its joint law is given by
  density `z ↦ w (z (Fin.last n))` with respect to an exchangeable finite measure `μ₀` on
  `Fin (n + 1) → α`.
* `ProbabilityTheory.isWeightedExchangeable_of_indepFun_weighted`: independent observations
  `Z₀, ..., Z_{n-1} ~ P₀` paired with an independent test observation `Z_n ~ P₀.weighted w`
  satisfy `IsWeightedExchangeable Z w P`.
* `ProbabilityTheory.lintegral_comp_swap_last_eq`,
  `ProbabilityTheory.mul_measure_rel_permInvariant`: transposition invariance of weighted
  integrals and permutation-invariant relation averaging under `IsWeightedExchangeable`.
* `ProbabilityTheory.weightedEmpiricalQuantile`: extended-real `q`-quantile of the weighted
  empirical score distribution.
* `ProbabilityTheory.weightedConformal_coverage`: finite-sample marginal coverage guarantee
  `P {ω | (V (Z ω (Fin.last n)) : EReal) ≤ weightedEmpiricalQuantile ...} ≥ 1 - α₀` under
  weighted exchangeability.
* `ProbabilityTheory.exists_isWeightedExchangeable_twoPoint`: concrete non-degenerate witness of
  covariate-shifted weighted exchangeability on `Bool`.

## References

* Yurui Zheng, Ying Jin, *Prediction Sets for Counterfactual Decisions: Coverage, Optimality,
  and Conformal Prediction*, arXiv:2607.02206 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

section WeightedExchangeability

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A finite sequence of random elements `Z : Ω → Fin (n + 1) → α` is **weighted exchangeable**
with nonnegative weight function `w : α → ℝ≥0` under `P` if there exists an exchangeable finite
measure `μ₀` on `Fin (n + 1) → α` such that `P.map Z` has density `z ↦ w (z (Fin.last n))`
with respect to `μ₀`. -/
def IsWeightedExchangeable {n : ℕ} (Z : Ω → Fin (n + 1) → α) (w : α → ℝ≥0)
    (P : Measure Ω) : Prop :=
  ∃ μ₀ : Measure (Fin (n + 1) → α),
    IsFiniteMeasure μ₀ ∧ IsExchangeable id μ₀ ∧ AEMeasurable Z P ∧
      P.map Z = μ₀.withDensity (fun z ↦ (w (z (Fin.last n)) : ℝ≥0∞))

/-- Definitional characterization of `ProbabilityTheory.IsWeightedExchangeable`. -/
theorem isWeightedExchangeable_def {n : ℕ} (Z : Ω → Fin (n + 1) → α) (w : α → ℝ≥0)
    (P : Measure Ω) :
    IsWeightedExchangeable Z w P ↔
      ∃ μ₀ : Measure (Fin (n + 1) → α),
        IsFiniteMeasure μ₀ ∧ IsExchangeable id μ₀ ∧ AEMeasurable Z P ∧
          P.map Z = μ₀.withDensity (fun z ↦ (w (z (Fin.last n)) : ℝ≥0∞)) := by
  rfl

private lemma measurePreserving_pi_perm {ι : Type*} [Fintype ι] {β : Type*}
    [MeasurableSpace β] (ν : Measure β) [SigmaFinite ν] (σ : Equiv.Perm ι) :
    MeasurePreserving (fun z : ι → β ↦ fun i ↦ z (σ i))
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) := by
  refine ⟨Measurable.of_eval fun i ↦ measurable_pi_apply (σ i), (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : ι → β ↦ fun i ↦ z (σ i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i ↦ s (σ.symm i) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ by simpa using h (σ i)⟩
  rw [hpre, Measure.pi_pi,
    Fintype.prod_equiv σ.symm (fun i ↦ ν (s (σ.symm i))) (fun i ↦ ν (s i)) (fun _ ↦ rfl)]

/-- Independent calibration observations `Z₀, ..., Z_{n-1}` drawn from `P₀` together with an
independent test observation `Z_n` drawn from `P₀.weighted w` form a weighted exchangeable
family with weight function `w`. -/
theorem isWeightedExchangeable_of_indepFun_weighted {n : ℕ} (Z : Ω → Fin (n + 1) → α)
    {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {w : α → ℝ≥0} (hw : Measurable w)
    (hpos : 0 < ∫⁻ x, (w x : ℝ≥0∞) ∂P₀) (_hfin : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ ≠ ∞)
    (hindep : iIndepFun (fun i ω ↦ Z ω i) P)
    (hcal : ∀ i : Fin n, HasLaw (fun ω ↦ Z ω i.castSucc) P₀ P)
    (htest : HasLaw (fun ω ↦ Z ω (Fin.last n)) (P₀.weighted w) P) :
    IsWeightedExchangeable Z w P := by
  let c : ℝ≥0∞ := (∫⁻ x, (w x : ℝ≥0∞) ∂P₀)⁻¹
  let π₀ : Measure (Fin (n + 1) → α) := Measure.pi fun _ ↦ P₀
  let μ₀ : Measure (Fin (n + 1) → α) := c • π₀
  have hc_top : c ≠ ∞ := ENNReal.inv_ne_top.mpr hpos.ne'
  have hpi₀_prob : IsProbabilityMeasure π₀ := Measure.pi.instIsProbabilityMeasure _
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact hc_top.lt_top
  have hμ₀_exch : IsExchangeable id μ₀ := by
    intro σ
    have hmeas_perm : Measurable (fun z : Fin (n + 1) → α ↦ fun i ↦ z (σ i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
    have hmp := measurePreserving_pi_perm P₀ σ
    have hmap : Measure.map (fun z i ↦ z (σ i)) (c • π₀) = c • π₀ := by
      ext s hs
      rw [Measure.map_apply hmeas_perm hs, smul_apply, ← Measure.map_apply hmeas_perm hs,
        hmp.map_eq, smul_apply]
    simpa [μ₀] using hmap
  have hcoord_meas : ∀ i : Fin (n + 1), AEMeasurable (fun ω ↦ Z ω i) P := by
    intro i
    induction i using Fin.lastCases with
    | last => exact htest.aemeasurable
    | cast j => exact (hcal j).aemeasurable
  have hZ_meas : AEMeasurable Z P := aemeasurable_pi_iff.mpr hcoord_meas
  have hZ_pi : P.map Z = Measure.pi fun i ↦ P.map (fun ω ↦ Z ω i) :=
    (iIndepFun_iff_map_fun_eq_pi_map hcoord_meas).mp hindep
  refine ⟨μ₀, hμ₀_fin, hμ₀_exch, hZ_meas, ?_⟩
  rw [hZ_pi]
  refine Measure.pi_eq fun E hE ↦ ?_
  have hmeas_wlast : Measurable fun z : Fin (n + 1) → α ↦ (w (z (Fin.last n)) : ℝ≥0∞) :=
    hw.coe_nnreal_ennreal.comp (measurable_pi_apply (Fin.last n))
  have hind_meas : Measurable ((Set.univ.pi E).indicator
      fun z : Fin (n + 1) → α ↦ (w (z (Fin.last n)) : ℝ≥0∞)) :=
    Measurable.indicator hmeas_wlast (MeasurableSet.univ_pi hE)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hE),
    ← lintegral_indicator (MeasurableSet.univ_pi hE), lintegral_smul_measure]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P₀) (Fin.last n)).symm
  rw [← hmp.lintegral_comp hind_meas, lintegral_prod]
  · have hinner : ∀ x : α,
        (∫⁻ y : Fin n → α, ((Set.univ.pi E).indicator fun z ↦ (w (z (Fin.last n)) : ℝ≥0∞))
          ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) (Fin.last n)).symm (x, y))
          ∂(Measure.pi fun _ : Fin n ↦ P₀)) =
          (E (Fin.last n)).indicator (fun x' ↦ (w x' : ℝ≥0∞)) x *
            ∏ j : Fin n, P₀ (E j.castSucc) := by
      intro x
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) (Fin.last n)).symm
      have he_last : ∀ y : Fin n → α, (e (x, y)) (Fin.last n) = x := fun y ↦ by
        simp [e]
      have he_cast : ∀ (y : Fin n → α) (j : Fin n), (e (x, y)) j.castSucc = y j := fun y j ↦ by
        simp [e]
      have hmem_iff : ∀ y : Fin n → α,
          e (x, y) ∈ Set.univ.pi E ↔ x ∈ E (Fin.last n) ∧ y ∈ Set.univ.pi fun j ↦ E j.castSucc := by
        intro y
        simp only [Set.mem_univ_pi, Fin.forall_fin_succ', he_last, he_cast, and_comm]
      by_cases hx : x ∈ E (Fin.last n)
      · rw [indicator_of_mem hx]
        have hind_eq : (fun y : Fin n → α ↦
            ((Set.univ.pi E).indicator fun z ↦ (w (z (Fin.last n)) : ℝ≥0∞)) (e (x, y))) =
            (Set.univ.pi fun j : Fin n ↦ E j.castSucc).indicator (fun _ ↦ (w x : ℝ≥0∞)) := by
          ext y
          by_cases hy : y ∈ Set.univ.pi fun j : Fin n ↦ E j.castSucc
          · have hy' : e (x, y) ∈ Set.univ.pi E := (hmem_iff y).mpr ⟨hx, hy⟩
            rw [indicator_of_mem hy', indicator_of_mem hy, he_last]
          · have hy' : e (x, y) ∉ Set.univ.pi E := fun h ↦ hy ((hmem_iff y).mp h).2
            rw [indicator_of_notMem hy', indicator_of_notMem hy]
        rw [hind_eq, lintegral_indicator (MeasurableSet.univ_pi fun j : Fin n ↦ hE j.castSucc),
          setLIntegral_const, Measure.pi_pi (fun j : Fin n ↦ P₀) (fun j : Fin n ↦ E j.castSucc),
          mul_comm]
      · rw [indicator_of_notMem hx, zero_mul]
        rw [lintegral_congr fun y ↦ indicator_of_notMem (fun h ↦ hx ((hmem_iff y).mp h).1) _,
          lintegral_zero]
    simp_rw [hinner]
    have hind_w_meas : Measurable ((E (Fin.last n)).indicator fun x' : α ↦ (w x' : ℝ≥0∞)) :=
      Measurable.indicator hw.coe_nnreal_ennreal (hE (Fin.last n))
    rw [lintegral_mul_const _ hind_w_meas, lintegral_indicator (hE (Fin.last n))]
    calc c • ((∫⁻ x in E (Fin.last n), (w x : ℝ≥0∞) ∂P₀) * ∏ j : Fin n, P₀ (E j.castSucc))
        = (∏ j : Fin n, P₀ (E j.castSucc)) *
            (c * ∫⁻ x in E (Fin.last n), (w x : ℝ≥0∞) ∂P₀) := by
          rw [smul_eq_mul]; ring
      _ = (∏ i : Fin n, (P.map (fun ω ↦ Z ω i.castSucc)) (E i.castSucc)) *
            (P.map (fun ω ↦ Z ω (Fin.last n))) (E (Fin.last n)) := by
          congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [(hcal j).map_eq]
          · rw [htest.map_eq, Measure.weighted_apply P₀ w (hE (Fin.last n))]
      _ = ∏ i : Fin (n + 1), (P.map (fun ω ↦ Z ω i)) (E i) :=
          (Fin.prod_univ_castSucc fun i : Fin (n + 1) ↦ (P.map (fun ω ↦ Z ω i)) (E i)).symm
  · exact (hind_meas.comp hmp.measurable).aemeasurable

private lemma lintegral_swap_last_of_exch {n : ℕ} {μ₀ : Measure (Fin (n + 1) → α)}
    (hexch : IsExchangeable id μ₀) {w : α → ℝ≥0} (hw : Measurable w)
    {f : (Fin (n + 1) → α) → ℝ≥0∞} (hf : Measurable f) (j : Fin (n + 1)) :
    ∫⁻ z, f (fun k ↦ z (Equiv.swap j (Fin.last n) k)) * (w (z j) : ℝ≥0∞) ∂μ₀ =
      ∫⁻ z, f z * (w (z (Fin.last n)) : ℝ≥0∞) ∂μ₀ := by
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j (Fin.last n)
  let swapMap : (Fin (n + 1) → α) → (Fin (n + 1) → α) := fun z k ↦ z (τ k)
  have hswap_meas : Measurable swapMap :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (τ k)
  have hmap_swap : μ₀.map swapMap = μ₀ := (hexch τ).trans Measure.map_id
  have hw_meas : Measurable fun z : Fin (n + 1) → α ↦ (w (z (Fin.last n)) : ℝ≥0∞) :=
    hw.coe_nnreal_ennreal.comp (measurable_pi_apply (Fin.last n))
  calc ∫⁻ z, f (swapMap z) * (w (z j) : ℝ≥0∞) ∂μ₀
      = ∫⁻ z, (fun z' ↦ f z' * (w (z' (Fin.last n)) : ℝ≥0∞)) (swapMap z) ∂μ₀ :=
          lintegral_congr fun z ↦ by simp [swapMap, τ]
    _ = ∫⁻ z, f z * (w (z (Fin.last n)) : ℝ≥0∞) ∂(μ₀.map swapMap) :=
          (lintegral_map (hf.mul hw_meas) hswap_meas).symm
    _ = ∫⁻ z, f z * (w (z (Fin.last n)) : ℝ≥0∞) ∂μ₀ := by rw [hmap_swap]

private lemma lintegral_weight_coord_eq_univ {n : ℕ} {Z : Ω → Fin (n + 1) → α}
    {μ₀ : Measure (Fin (n + 1) → α)} (hexch : IsExchangeable id μ₀)
    {w : α → ℝ≥0} (hw : Measurable w) {P : Measure Ω} (hZ_meas : AEMeasurable Z P)
    (hdens : P.map Z = μ₀.withDensity (fun z ↦ (w (z (Fin.last n)) : ℝ≥0∞)))
    (j : Fin (n + 1)) :
    ∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀ = P univ := by
  have h1 := lintegral_swap_last_of_exch hexch hw (f := fun _ ↦ 1) measurable_const j
  simp only [one_mul] at h1
  rw [h1, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hdens,
    Measure.map_apply_of_aemeasurable hZ_meas MeasurableSet.univ, Set.preimage_univ]

/-- Transposition identity for weighted exchangeable random variables: for any measurable
function `f : (Fin (n + 1) → α) → ℝ≥0∞` and any index `j : Fin (n + 1)`, the weighted integral
against `μ₀` of `f (z ∘ swap j (Fin.last n)) * w (z j)` equals `∫⁻ ω, f (Z ω) ∂P`. -/
theorem lintegral_comp_swap_last_eq {n : ℕ} {Z : Ω → Fin (n + 1) → α} {w : α → ℝ≥0}
    (hw : Measurable w) {P : Measure Ω} (hwe : IsWeightedExchangeable Z w P)
    {f : (Fin (n + 1) → α) → ℝ≥0∞} (hf : Measurable f) (j : Fin (n + 1)) :
    ∃ μ₀ : Measure (Fin (n + 1) → α),
      IsFiniteMeasure μ₀ ∧ IsExchangeable id μ₀ ∧
      P.map Z = μ₀.withDensity (fun z ↦ (w (z (Fin.last n)) : ℝ≥0∞)) ∧
      (∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀ = P univ) ∧
      ∫⁻ z, f (fun k ↦ z (Equiv.swap j (Fin.last n) k)) * (w (z j) : ℝ≥0∞) ∂μ₀ =
        ∫⁻ ω, f (Z ω) ∂P := by
  obtain ⟨μ₀, hfin, hexch, hZ_meas, hdens⟩ := hwe
  have hw_meas : Measurable fun z : Fin (n + 1) → α ↦ (w (z (Fin.last n)) : ℝ≥0∞) :=
    hw.coe_nnreal_ennreal.comp (measurable_pi_apply (Fin.last n))
  have hP_int : ∫⁻ ω, f (Z ω) ∂P = ∫⁻ z, f z * (w (z (Fin.last n)) : ℝ≥0∞) ∂μ₀ := by
    rw [← lintegral_map' hf.aemeasurable hZ_meas, hdens,
      lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable hf.aemeasurable]
    exact lintegral_congr fun _ ↦ mul_comm _ _
  exact ⟨μ₀, hfin, hexch, hdens, lintegral_weight_coord_eq_univ hexch hw hZ_meas hdens j,
    (lintegral_swap_last_of_exch hexch hw hf j).trans hP_int.symm⟩

/-- Master transposition-averaging identity for permutation-invariant measurable functionals
`Q : (Fin (n + 1) → α) → β` and measurable relations `R : α → β → Prop` under weighted
exchangeability. -/
theorem mul_measure_rel_permInvariant {n : ℕ} {β : Type*} [MeasurableSpace β]
    {Z : Ω → Fin (n + 1) → α} {w : α → ℝ≥0} (hw : Measurable w)
    {P : Measure Ω} (hwe : IsWeightedExchangeable Z w P)
    {Q : (Fin (n + 1) → α) → β} (hQ_meas : Measurable Q)
    (hQ_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → α),
      Q (fun k ↦ z (σ k)) = Q z)
    {R : α → β → Prop} (hR : MeasurableSet {p : α × β | R p.1 p.2}) :
    ∃ μ₀ : Measure (Fin (n + 1) → α),
      IsFiniteMeasure μ₀ ∧ IsExchangeable id μ₀ ∧
      P.map Z = μ₀.withDensity (fun z ↦ (w (z (Fin.last n)) : ℝ≥0∞)) ∧
      (∀ j : Fin (n + 1), ∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀ = P univ) ∧
      ((n + 1 : ℕ) : ℝ≥0∞) * P {ω | R (Z ω (Fin.last n)) (Q (Z ω))} =
        ∫⁻ z, ∑ j : Fin (n + 1),
          {z' : Fin (n + 1) → α | R (z' j) (Q z')}.indicator
            (fun _ ↦ (w (z j) : ℝ≥0∞)) z ∂μ₀ := by
  obtain ⟨μ₀, hfin, hexch, hZ_meas, hdens⟩ := hwe
  have hS_meas : ∀ j : Fin (n + 1), MeasurableSet {z : Fin (n + 1) → α | R (z j) (Q z)} :=
    fun j ↦ hR.preimage ((measurable_pi_apply j).prodMk hQ_meas)
  let f₀ : (Fin (n + 1) → α) → ℝ≥0∞ :=
    {z' : Fin (n + 1) → α | R (z' (Fin.last n)) (Q z')}.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf₀_meas : Measurable f₀ := Measurable.indicator measurable_const (hS_meas (Fin.last n))
  have hP_eq : P {ω | R (Z ω (Fin.last n)) (Q (Z ω))} =
      ∫⁻ z, f₀ z * (w (z (Fin.last n)) : ℝ≥0∞) ∂μ₀ := by
    have hpre : {ω | R (Z ω (Fin.last n)) (Q (Z ω))} =
        Z ⁻¹' {z' : Fin (n + 1) → α | R (z' (Fin.last n)) (Q z')} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hZ_meas (hS_meas (Fin.last n)), hdens,
      withDensity_apply _ (hS_meas (Fin.last n)),
      ← lintegral_indicator (hS_meas (Fin.last n))]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : R (z (Fin.last n)) (Q z) <;> simp [f₀, hz]
  have hterm : ∀ j : Fin (n + 1),
      P {ω | R (Z ω (Fin.last n)) (Q (Z ω))} =
        ∫⁻ z, {z' : Fin (n + 1) → α | R (z' j) (Q z')}.indicator
          (fun _ ↦ (w (z j) : ℝ≥0∞)) z ∂μ₀ := by
    intro j
    rw [hP_eq, ← lintegral_swap_last_of_exch hexch hw hf₀_meas j]
    refine lintegral_congr fun z ↦ ?_
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j (Fin.last n)
    let z' : Fin (n + 1) → α := fun k ↦ z (τ k)
    change f₀ z' * (w (z j) : ℝ≥0∞) =
      {z'' : Fin (n + 1) → α | R (z'' j) (Q z'')}.indicator (fun _ ↦ (w (z j) : ℝ≥0∞)) z
    have hQeq : Q z' = Q z := hQ_perm τ z
    have hlast : z' (Fin.last n) = z j := by simp [z', τ]
    by_cases hz : R (z j) (Q z)
    · have hz' : z' ∈ {z'' : Fin (n + 1) → α | R (z'' (Fin.last n)) (Q z'')} := by
        change R (z' (Fin.last n)) (Q z')
        rwa [hlast, hQeq]
      have hz_mem : z ∈ {z'' : Fin (n + 1) → α | R (z'' j) (Q z'')} := hz
      rw [show f₀ z' = 1 from indicator_of_mem hz' _, indicator_of_mem hz_mem, one_mul]
    · have hz' : z' ∉ {z'' : Fin (n + 1) → α | R (z'' (Fin.last n)) (Q z'')} := by
        change ¬ R (z' (Fin.last n)) (Q z')
        rwa [hlast, hQeq]
      have hz_mem : z ∉ {z'' : Fin (n + 1) → α | R (z'' j) (Q z'')} := hz
      rw [show f₀ z' = 0 from indicator_of_notMem hz' _, indicator_of_notMem hz_mem, zero_mul]
  refine ⟨μ₀, hfin, hexch, hdens,
    fun j ↦ lintegral_weight_coord_eq_univ hexch hw hZ_meas hdens j, ?_⟩
  have hsum : ((n + 1 : ℕ) : ℝ≥0∞) * P {ω | R (Z ω (Fin.last n)) (Q (Z ω))} =
      ∑ j : Fin (n + 1), ∫⁻ z, {z' : Fin (n + 1) → α | R (z' j) (Q z')}.indicator
        (fun _ ↦ (w (z j) : ℝ≥0∞)) z ∂μ₀ := by
    rw [Finset.sum_congr rfl fun j _ ↦ (hterm j).symm, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
  rw [hsum]
  symm
  exact lintegral_finsetSum Finset.univ fun j _ ↦
    Measurable.indicator (hw.coe_nnreal_ennreal.comp (measurable_pi_apply j)) (hS_meas j)

end WeightedExchangeability

section WeightedQuantileCoverage

private lemma ereal_le_of_forall_gt_real {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  by_contra hlt
  obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real (not_le.mp hlt)
  exact not_le_of_gt hra (h r hbr)

/-- Extended-real weighted empirical quantile at coverage level `q ∈ [0, 1]` for weights
`w : Fin m → ℝ` and conformity scores `V : Fin m → ℝ`.
Returns `⊤ : EReal` when the defining set is empty. -/
noncomputable def weightedEmpiricalQuantile {m : ℕ} (w V : Fin m → ℝ) (q : ℝ) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) ''
    {r : ℝ | q * ∑ i : Fin m, w i ≤ ∑ i : Fin m, w i * (if V i ≤ r then 1 else 0)})

/-- Definitional equality for `ProbabilityTheory.weightedEmpiricalQuantile`. -/
theorem weightedEmpiricalQuantile_def {m : ℕ} (w V : Fin m → ℝ) (q : ℝ) :
    weightedEmpiricalQuantile w V q =
      sInf ((fun r : ℝ ↦ (r : EReal)) ''
        {r : ℝ | q * ∑ i : Fin m, w i ≤ ∑ i : Fin m, w i * (if V i ≤ r then 1 else 0)}) := by
  rfl

/-- `weightedEmpiricalQuantile` is invariant under arbitrary coordinate permutations. -/
theorem weightedEmpiricalQuantile_permInvariant {m : ℕ} (σ : Equiv.Perm (Fin m))
    (w V : Fin m → ℝ) (q : ℝ) :
    weightedEmpiricalQuantile (fun i ↦ w (σ i)) (fun i ↦ V (σ i)) q =
      weightedEmpiricalQuantile w V q := by
  simp only [weightedEmpiricalQuantile_def]
  congr 2; ext r
  simp only [mem_ofPred_eq]
  rw [Fintype.sum_equiv σ _ (fun i ↦ w i) (fun _ ↦ rfl),
    Fintype.sum_equiv σ _ (fun i ↦ w i * (if V i ≤ r then 1 else 0)) (fun _ ↦ rfl)]

/-- `weightedEmpiricalQuantile` equals a countable infimum over `ℚ`, giving measurability. -/
theorem weightedEmpiricalQuantile_eq_iInf_rat {m : ℕ} (w V : Fin m → ℝ) (q : ℝ) :
    weightedEmpiricalQuantile w V q =
      ⨅ r : ℚ, if q * ∑ i : Fin m, w i ≤
        ∑ i : Fin m, w i * (if V i ≤ (r : ℝ) then 1 else 0) then ((r : ℝ) : EReal) else ⊤ := by
  rw [weightedEmpiricalQuantile_def]
  set S : Set ℝ :=
    {r : ℝ | q * ∑ i : Fin m, w i ≤ ∑ i : Fin m, w i * (if V i ≤ r then 1 else 0)}
  refine le_antisymm ?_ ?_
  · refine le_iInf fun r ↦ ?_
    split_ifs with hr
    · exact sInf_le ⟨(r : ℝ), hr, rfl⟩
    · exact le_top
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ereal_le_of_forall_gt_real fun b hxb ↦ ?_
    have hxb' : x < b := EReal.coe_lt_coe_iff.mp hxb
    let U : Finset (Fin m) := Finset.univ.filter fun i ↦ x < V i
    let δ : ℝ := if hU : U.Nonempty then min (b - x) (U.inf' hU (fun i ↦ V i - x)) else b - x
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hU
      · refine lt_min (sub_pos.mpr hxb') ?_
        rw [Finset.lt_inf'_iff]
        intro i hi
        exact sub_pos.mpr (Finset.mem_filter.mp hi).2
      · exact sub_pos.mpr hxb'
    obtain ⟨r, hxr, hrδ⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ_pos)
    have hr_lt_b : (r : ℝ) < b := by
      have hδb : δ ≤ b - x := by
        dsimp [δ]
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      linarith
    have hrS : (r : ℝ) ∈ S := by
      have hsum : ∑ i : Fin m, w i * (if V i ≤ (r : ℝ) then 1 else 0) =
          ∑ i : Fin m, w i * (if V i ≤ x then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiff : V i ≤ (r : ℝ) ↔ V i ≤ x := by
          constructor
          · intro hVir
            by_contra hxi
            have hxi' : x < V i := lt_of_not_ge hxi
            have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi'⟩
            have hU_ne : U.Nonempty := ⟨i, hiU⟩
            have hδV : δ ≤ V i - x := by
              simp only [δ, hU_ne, ↓reduceDIte]
              exact (min_le_right _ _).trans (Finset.inf'_le (fun j ↦ V j - x) hiU)
            linarith
          · exact fun hVix ↦ hVix.trans hxr.le
        simp [hiff]
      change q * ∑ i : Fin m, w i ≤ ∑ i : Fin m, w i * (if V i ≤ (r : ℝ) then 1 else 0)
      rw [hsum]
      exact hx
    have hiInf_le : (⨅ r' : ℚ, if q * ∑ i : Fin m, w i ≤
        ∑ i : Fin m, w i * (if V i ≤ (r' : ℝ) then 1 else 0)
        then ((r' : ℝ) : EReal) else ⊤) ≤ ((r : ℝ) : EReal) := by
      refine (iInf_le (fun r' : ℚ ↦ if q * ∑ i : Fin m, w i ≤
        ∑ i : Fin m, w i * (if V i ≤ (r' : ℝ) then 1 else 0)
        then ((r' : ℝ) : EReal) else ⊤) r).trans ?_
      split_ifs with hr'
      · exact le_rfl
      · exact absurd hrS hr'
    exact hiInf_le.trans (EReal.coe_le_coe_iff.mpr hr_lt_b.le)

/-- `weightedEmpiricalQuantile` is measurable whenever the weights and scores are measurable. -/
@[fun_prop]
theorem measurable_weightedEmpiricalQuantile {β : Type*} [MeasurableSpace β] {m : ℕ}
    {w : β → Fin m → ℝ} {V : β → Fin m → ℝ}
    (hw : ∀ i, Measurable fun x ↦ w x i) (hV : ∀ i, Measurable fun x ↦ V x i) (q : ℝ) :
    Measurable fun x ↦ weightedEmpiricalQuantile (w x) (V x) q := by
  simp_rw [weightedEmpiricalQuantile_eq_iInf_rat]
  refine Measurable.iInf fun r ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  refine measurableSet_le ?_ ?_
  · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hw i)
  · refine Finset.measurable_sum _ fun i _ ↦ (hw i).mul ?_
    exact Measurable.ite (measurableSet_le (hV i) measurable_const)
      measurable_const measurable_const

/-- Pointwise weighted coverage of the empirical weighted quantile: for any nonnegative weights `w`,
any scores `V`, and any `q ≤ 1`, the total weight of indices with `(V i : EReal) ≤ Q_q` is at
least `q * ∑ i, w i`. -/
theorem sum_weighted_indicator_le_weightedEmpiricalQuantile {m : ℕ}
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (V : Fin m → ℝ) {q : ℝ} (hq : q ≤ 1) :
    q * ∑ i : Fin m, w i ≤
      ∑ i : Fin m, w i * (if (V i : EReal) ≤ weightedEmpiricalQuantile w V q then 1 else 0) := by
  by_cases hm : m = 0
  · subst hm; simp
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
  set S : Set ℝ :=
    {r : ℝ | q * ∑ i : Fin m, w i ≤ ∑ i : Fin m, w i * (if V i ≤ r then 1 else 0)}
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
    refine ⟨V i₀, ?_⟩
    have hall : ∑ i : Fin m, w i * (if V i ≤ V i₀ then 1 else 0) = ∑ i : Fin m, w i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hle
      · exact mul_one _
      · exact absurd (hi₀ i (Finset.mem_univ i)) hle
    change q * ∑ i : Fin m, w i ≤ ∑ i : Fin m, w i * (if V i ≤ V i₀ then 1 else 0)
    rw [hall]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ ↦ hw i) hq
  by_cases hS_bdd : BddBelow S
  · have hQ_eq : weightedEmpiricalQuantile w V q = ((sInf S : ℝ) : EReal) := by
      rw [weightedEmpiricalQuantile_def]
      refine le_antisymm ?_ ?_
      · refine ereal_le_of_forall_gt_real fun b hb ↦ ?_
        have hlt : sInf S < b := EReal.coe_lt_coe_iff.mp hb
        obtain ⟨x, hxS, hxb⟩ := exists_lt_of_csInf_lt hS_ne hlt
        exact (sInf_le (Set.mem_image_of_mem (fun r : ℝ ↦ (r : EReal)) hxS)).trans
          (EReal.coe_le_coe_iff.mpr hxb.le)
      · refine le_sInf ?_
        rintro _ ⟨x, hxS, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (csInf_le hS_bdd hxS)
    rw [hQ_eq]
    simp only [EReal.coe_le_coe_iff]
    set r₀ := sInf S
    let U : Finset (Fin m) := Finset.univ.filter fun i ↦ r₀ < V i
    let δ : ℝ := if hU : U.Nonempty then U.inf' hU (fun i ↦ V i - r₀) else 1
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hU
      · rw [Finset.lt_inf'_iff]
        intro i hi
        exact sub_pos.mpr (Finset.mem_filter.mp hi).2
      · exact zero_lt_one
    obtain ⟨r, hrS, hrr₀⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right r₀ hδ_pos)
    have hsum_eq : ∑ i : Fin m, w i * (if V i ≤ r then 1 else 0) =
        ∑ i : Fin m, w i * (if V i ≤ r₀ then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : V i ≤ r ↔ V i ≤ r₀ := by
        constructor
        · intro hVir
          by_contra hr₀i
          have hr₀i' : r₀ < V i := lt_of_not_ge hr₀i
          have hiU : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr₀i'⟩
          have hU_ne : U.Nonempty := ⟨i, hiU⟩
          have hδV : δ ≤ V i - r₀ := by
            simp only [δ, hU_ne, ↓reduceDIte]
            exact Finset.inf'_le (fun j ↦ V j - r₀) hiU
          linarith
        · exact fun hVir₀ ↦ hVir₀.trans (csInf_le hS_bdd hrS)
      simp [hiff]
    rw [← hsum_eq]
    exact hrS
  · have hQ_bot : weightedEmpiricalQuantile w V q = ⊥ := by
      rw [weightedEmpiricalQuantile_def]
      refine le_antisymm ?_ bot_le
      refine ereal_le_of_forall_gt_real fun b _ ↦ ?_
      have hex : ∃ x ∈ S, x < b := by
        by_contra hnot
        push Not at hnot
        exact hS_bdd ⟨b, fun x hx ↦ hnot x hx⟩
      obtain ⟨x, hxS, hxb⟩ := hex
      exact (sInf_le (Set.mem_image_of_mem (fun r : ℝ ↦ (r : EReal)) hxS)).trans
        (EReal.coe_le_coe_iff.mpr hxb.le)
    rw [hQ_bot]
    have hnot : ∀ i : Fin m, ¬ ((V i : EReal) ≤ ⊥) := fun i ↦ by simp
    simp only [hnot, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    by_contra hpos
    push Not at hpos
    have hsum_pos : 0 < ∑ i : Fin m, w i := by
      by_contra hle
      have hzero : ∑ i : Fin m, w i = 0 := le_antisymm (not_lt.mp hle)
        (Finset.sum_nonneg fun i _ ↦ hw i)
      rw [hzero, mul_zero] at hpos
      exact lt_irrefl _ hpos
    have hq_pos : 0 < q := by
      by_contra hqle
      have : q * ∑ i : Fin m, w i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hqle)
        (Finset.sum_nonneg fun i _ ↦ hw i)
      linarith
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ V Finset.univ_nonempty
    apply hS_bdd
    refine ⟨V i₀, fun r hrS ↦ ?_⟩
    by_contra hr_lt
    have hall_zero : ∑ i : Fin m, w i * (if V i ≤ r then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnotle : ¬ (V i ≤ r) :=
        not_le.mpr ((not_le.mp hr_lt).trans_le (hi₀ i (Finset.mem_univ i)))
      simp [hnotle]
    have hrS' : q * ∑ i : Fin m, w i ≤ ∑ i : Fin m, w i * (if V i ≤ r then 1 else 0) := hrS
    rw [hall_zero] at hrS'
    have : 0 < q * ∑ i : Fin m, w i := mul_pos hq_pos hsum_pos
    linarith

/-- **Weighted conformal prediction coverage theorem** (Tibshirani et al. 2019):
If `Z : Ω → Fin (n + 1) → α` is weighted exchangeable with nonnegative weight function `w` under
probability measure `P`, and `V : α → ℝ` is any measurable conformity score function, then for
every miscoverage level `α₀ ∈ [0, 1]`, the test conformity score `V (Z ω (Fin.last n))` is
dominated by the `(1 - α₀)`-weighted empirical quantile with probability at least `1 - α₀`. -/
theorem weightedConformal_coverage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {n : ℕ} {Z : Ω → Fin (n + 1) → α} {w : α → ℝ≥0} (hw : Measurable w)
    {P : Measure Ω} [IsProbabilityMeasure P] (hwe : IsWeightedExchangeable Z w P)
    {V : α → ℝ} (hV : Measurable V) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : α₀ ≤ 1) :
    ENNReal.ofReal (1 - α₀) ≤
      P {ω | (V (Z ω (Fin.last n)) : EReal) ≤
        weightedEmpiricalQuantile
          (fun j ↦ (w (Z ω j) : ℝ)) (fun j ↦ V (Z ω j)) (1 - α₀)} := by
  let Q : (Fin (n + 1) → α) → EReal := fun z ↦ weightedEmpiricalQuantile
    (fun j ↦ (w (z j) : ℝ)) (fun j ↦ V (z j)) (1 - α₀)
  have hQ_meas : Measurable Q :=
    measurable_weightedEmpiricalQuantile
      (fun j ↦ hw.coe_nnreal_real.comp (measurable_pi_apply j))
      (fun j ↦ hV.comp (measurable_pi_apply j)) (1 - α₀)
  have hQ_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → α),
      Q (fun k ↦ z (σ k)) = Q z :=
    fun σ z ↦ weightedEmpiricalQuantile_permInvariant σ (fun j ↦ (w (z j) : ℝ))
      (fun j ↦ V (z j)) (1 - α₀)
  let R : α → EReal → Prop := fun a b ↦ (V a : EReal) ≤ b
  have hR_meas : MeasurableSet {p : α × EReal | R p.1 p.2} :=
    measurableSet_le (measurable_coe_real_ereal.comp (hV.comp measurable_fst)) measurable_snd
  obtain ⟨μ₀, _, _, _, hw_int_univ, hmaster⟩ :=
    mul_measure_rel_permInvariant hw hwe hQ_meas hQ_perm hR_meas
  have hw_int_one : ∀ j : Fin (n + 1), ∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀ = 1 :=
    fun j ↦ (hw_int_univ j).trans measure_univ
  have hpointwise : ∀ z : Fin (n + 1) → α,
      ENNReal.ofReal (1 - α₀) * (∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞)) ≤
        ∑ j : Fin (n + 1),
          {z' : Fin (n + 1) → α | R (z' j) (Q z')}.indicator
            (fun _ ↦ (w (z j) : ℝ≥0∞)) z := by
    intro z
    have hreal := sum_weighted_indicator_le_weightedEmpiricalQuantile
      (w := fun j ↦ (w (z j) : ℝ)) (fun j ↦ (w (z j)).coe_nonneg)
      (fun j ↦ V (z j)) (q := 1 - α₀) (sub_le_self 1 hα₀)
    have h_ofReal := ENNReal.ofReal_le_ofReal hreal
    have hq_nonneg : 0 ≤ 1 - α₀ := sub_nonneg.mpr hα₁
    have hsum_nonneg1 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ (w (z j) : ℝ) :=
      fun j _ ↦ (w (z j)).coe_nonneg
    have hsum_nonneg2 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        0 ≤ (w (z j) : ℝ) * (if (V (z j) : EReal) ≤ Q z then 1 else 0) := by
      intro j _
      split_ifs
      · exact mul_nonneg (w (z j)).coe_nonneg zero_le_one
      · exact mul_nonneg (w (z j)).coe_nonneg le_rfl
    rw [ENNReal.ofReal_mul hq_nonneg, ENNReal.ofReal_sum_of_nonneg hsum_nonneg1,
      ENNReal.ofReal_sum_of_nonneg hsum_nonneg2] at h_ofReal
    have hL : (∑ j : Fin (n + 1), ENNReal.ofReal (w (z j) : ℝ)) =
        ∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞) :=
      Finset.sum_congr rfl fun j _ ↦ ENNReal.ofReal_coe_nnreal
    have hR' : (∑ j : Fin (n + 1),
        ENNReal.ofReal ((w (z j) : ℝ) * (if (V (z j) : EReal) ≤ Q z then 1 else 0))) =
        ∑ j : Fin (n + 1),
          {z' : Fin (n + 1) → α | R (z' j) (Q z')}.indicator
            (fun _ ↦ (w (z j) : ℝ≥0∞)) z := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : R (z j) (Q z)
      · have hj' : (V (z j) : EReal) ≤ Q z := hj
        simp [hj, hj']
      · have hj' : ¬ ((V (z j) : EReal) ≤ Q z) := hj
        simp [hj, hj']
    rwa [hL, hR'] at h_ofReal
  have hint_le : ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 - α₀) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * P {ω | R (Z ω (Fin.last n)) (Q (Z ω))} := by
    have hsum_w : (∑ j : Fin (n + 1), ∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀) =
        ∫⁻ z, ∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞) ∂μ₀ :=
      (lintegral_finsetSum Finset.univ fun j _ ↦
        hw.coe_nnreal_ennreal.comp (measurable_pi_apply j)).symm
    have hsum_meas : Measurable fun z : Fin (n + 1) → α ↦ ∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        hw.coe_nnreal_ennreal.comp (measurable_pi_apply j)
    calc ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 - α₀)
        = ENNReal.ofReal (1 - α₀) * ∑ j : Fin (n + 1), ∫⁻ z, (w (z j) : ℝ≥0∞) ∂μ₀ := by
          rw [Finset.sum_congr rfl fun j _ ↦ hw_int_one j, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one, mul_comm]
      _ = ENNReal.ofReal (1 - α₀) * ∫⁻ z, ∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞) ∂μ₀ := by
          rw [hsum_w]
      _ = ∫⁻ z, ENNReal.ofReal (1 - α₀) * (∑ j : Fin (n + 1), (w (z j) : ℝ≥0∞)) ∂μ₀ :=
          (lintegral_const_mul _ hsum_meas).symm
      _ ≤ ∫⁻ z, ∑ j : Fin (n + 1),
            {z' : Fin (n + 1) → α | R (z' j) (Q z')}.indicator
              (fun _ ↦ (w (z j) : ℝ≥0∞)) z ∂μ₀ :=
          lintegral_mono hpointwise
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * P {ω | R (Z ω (Fin.last n)) (Q (Z ω))} := hmaster.symm
  have hn_pos : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hn_top : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top (n + 1)
  calc ENNReal.ofReal (1 - α₀)
      = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 - α₀)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hn_pos hn_top, one_mul]
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (((n + 1 : ℕ) : ℝ≥0∞) *
        P {ω | R (Z ω (Fin.last n)) (Q (Z ω))}) := mul_le_mul_right hint_le _
    _ = P {ω | R (Z ω (Fin.last n)) (Q (Z ω))} := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hn_pos hn_top, one_mul]

/-- Non-degenerate witness: on `Bool` with non-constant covariate-shift weight `w false = 1`,
`w true = 2`, the product law `(P₀).prod (P₀.weighted w)` on `Fin 2 → Bool` satisfies
`IsWeightedExchangeable` with `w false ≠ w true`. -/
theorem exists_isWeightedExchangeable_twoPoint :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P) (w : Bool → ℝ≥0),
      w false ≠ w true ∧ IsWeightedExchangeable id w P := by
  let P₀ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    simp [P₀, ENNReal.inv_two_add_inv_two]
  let w : Bool → ℝ≥0 := fun b ↦ if b then 2 else 1
  have hw_meas : Measurable w := measurable_of_finite w
  have hint : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ = (2 : ℝ≥0∞)⁻¹ + 1 := by
    calc ∫⁻ x, (w x : ℝ≥0∞) ∂P₀
        = (2 : ℝ≥0∞)⁻¹ * (w false : ℝ≥0∞) + (2 : ℝ≥0∞)⁻¹ * (w true : ℝ≥0∞) := by
          simp [P₀, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
      _ = (2 : ℝ≥0∞)⁻¹ * 1 + (2 : ℝ≥0∞)⁻¹ * 2 := by simp [w]
      _ = (2 : ℝ≥0∞)⁻¹ + 1 := by
          rw [mul_one, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  have hpos : 0 < ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ := by
    rw [hint]
    exact zero_lt_one.trans_le le_add_self
  have hfin : ∫⁻ x, (w x : ℝ≥0∞) ∂P₀ ≠ ∞ := by
    rw [hint]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr (by norm_num), ENNReal.one_ne_top⟩
  let ν : Fin 2 → Measure Bool := fun i ↦ if i = 0 then P₀ else P₀.weighted w
  have hprob_w : IsProbabilityMeasure (P₀.weighted w) :=
    Measure.isProbabilityMeasure_weighted_iff.mpr ⟨hpos, hfin⟩
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ by
    dsimp [ν]; split_ifs <;> infer_instance
  let P : Measure (Fin 2 → Bool) := Measure.pi ν
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure ν
  have hindep : iIndepFun (fun i (z : Fin 2 → Bool) ↦ z i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i).aemeasurable)]
    have hid : (fun (z : Fin 2 → Bool) i ↦ z i) = id := rfl
    rw [hid, Measure.map_id]
    exact congrArg Measure.pi (funext fun i ↦ (measurePreserving_eval ν i).map_eq.symm)
  have hcal : ∀ i : Fin 1, HasLaw (fun z : Fin 2 → Bool ↦ z i.castSucc) P₀ P := by
    intro i
    fin_cases i
    refine ⟨(measurable_pi_apply 0).aemeasurable, ?_⟩
    simpa [P, ν] using (measurePreserving_eval ν 0).map_eq
  have htest : HasLaw (fun z : Fin 2 → Bool ↦ z (Fin.last 1)) (P₀.weighted w) P := by
    refine ⟨(measurable_pi_apply 1).aemeasurable, ?_⟩
    simpa [P, ν] using (measurePreserving_eval ν 1).map_eq
  refine ⟨P, hP_prob, w, by simp [w], ?_⟩
  exact isWeightedExchangeable_of_indepFun_weighted id hw_meas hpos hfin hindep hcal htest

end WeightedQuantileCoverage

end ProbabilityTheory
