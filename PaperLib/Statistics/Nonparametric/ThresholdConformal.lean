module

public import PaperLib.Probability.Exchangeability.WeightedExchangeability

/-!
# Monotone Threshold Weighted Conformal Calibration and Conservative Split Thresholds

This module develops finite-sample conformal calibration for general monotone, right-closed,
top-attaining threshold relations `R : α → ℝ≥0∞ → Prop` under weighted exchangeability:

1. **Full/oracle monotone threshold calibration**: Given a nonnegative weight function
   `w : α → ℝ≥0` and a monotone, right-closed, top-attaining threshold family `R : α → ℝ≥0∞ → Prop`,
   the calibrated threshold `ProbabilityTheory.calibratedThreshold w R α₀ z` achieves exact
   finite-sample coverage `≥ ENNReal.ofReal (1 - α₀)` under any weighted exchangeable family `Z`.
2. **Conservative split threshold calibration**: Omitting the test weight from the numerator while
   retaining `w (Z ω (Fin.last n))` in the denominator yields a test-outcome-free threshold
   `ProbabilityTheory.splitCalibratedThreshold w R α₀ z` that dominates
   `calibratedThreshold w R α₀ z` pointwise and inherits the exact finite-sample coverage bound
   `≥ ENNReal.ofReal (1 - α₀)`.

## Main declarations

* `ProbabilityTheory.weightedTotalMass`, `ProbabilityTheory.weightedTotalMass_zero`: total
  weighted mass `∑ j, w (z j)` in `ℝ≥0∞`.
* `ProbabilityTheory.calibratedThreshold`, `ProbabilityTheory.calibratedThreshold_zero`,
  `ProbabilityTheory.calibratedThreshold_mem`, `ProbabilityTheory.calibratedThreshold_le_iff`,
  `ProbabilityTheory.calibratedThreshold_permInvariant`,
  `ProbabilityTheory.measurable_calibratedThreshold`: full calibrated threshold, attainment,
  Galois characterization, permutation invariance, and Borel measurability.
* `ProbabilityTheory.splitCalibratedThreshold`, `ProbabilityTheory.splitCalibratedThreshold_congr`,
  `ProbabilityTheory.calibratedThreshold_le_splitCalibratedThreshold`,
  `ProbabilityTheory.measurable_splitCalibratedThreshold`: conservative test-outcome-free split
  threshold, congruence, pointwise dominance, and Borel measurability.
* `ProbabilityTheory.monotoneThreshold_weightedConformal_coverage`,
  `ProbabilityTheory.splitWeightedConformal_coverage`: finite-sample coverage theorems for full
  and conservative split monotone threshold calibration.

## References

* Yurui Zheng, Ying Jin, *Prediction Sets for Counterfactual Decisions: Coverage, Optimality,
  and Conformal Prediction*, arXiv:2607.02206 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

section CombinatorialDefs

variable {α : Type*}

/-- Total weighted mass of `(z₀, ..., z_{m-1})` under weight function `w : α → ℝ≥0`. -/
noncomputable def weightedTotalMass {m : ℕ} (w : α → ℝ≥0) (z : Fin m → α) : ℝ≥0∞ :=
  ∑ j : Fin m, (w (z j) : ℝ≥0∞)

/-- Definitional equality for `ProbabilityTheory.weightedTotalMass`. -/
theorem weightedTotalMass_def {m : ℕ} (w : α → ℝ≥0) (z : Fin m → α) :
    weightedTotalMass w z = ∑ j : Fin m, (w (z j) : ℝ≥0∞) := by
  rfl

/-- Total weighted mass vanishes on an empty sample (`m = 0`). -/
@[simp, grind =]
theorem weightedTotalMass_zero (w : α → ℝ≥0) (z : Fin 0 → α) :
    weightedTotalMass w z = 0 := by
  simp [weightedTotalMass_def]

/-- Total weighted mass is invariant under permutations of `Fin m`. -/
theorem weightedTotalMass_permInvariant {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : α → ℝ≥0)
    (z : Fin m → α) :
    weightedTotalMass w (fun k ↦ z (σ k)) = weightedTotalMass w z := by
  simp only [weightedTotalMass_def]
  exact Equiv.sum_comp σ fun j ↦ (w (z j) : ℝ≥0∞)

private lemma inf_monotone_rightClosed_mem {ι : Type*} (s : Finset ι)
    (u : ι → ℝ≥0∞) (P : ι → ℝ≥0∞ → Prop)
    (hP_mono : ∀ i {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → P i b₁ → P i b₂)
    (hP_rc : ∀ i {b : ℝ≥0∞}, (∀ r > b, P i r) → P i b)
    (hP_top : ∀ i, P i ⊤) (L : ℝ≥0∞) (hL : L ≤ ∑ i ∈ s, u i) :
    let q : ℝ≥0∞ := by
      classical
      exact sInf {b : ℝ≥0∞ | L ≤ ∑ i ∈ s, if P i b then u i else 0}
    L ≤ (by classical exact ∑ i ∈ s, if P i q then u i else 0) := by
  classical
  intro q
  by_cases hq_top : q = ⊤
  · simp only [hq_top, hP_top, ↓reduceIte]
    exact hL
  · let J : Finset ι := s.filter fun i ↦ ¬ P i q
    by_cases hJ : J = ∅
    · have hall : ∀ i ∈ s, P i q := fun i hi ↦ by
        by_contra hnot
        have hj : i ∈ J := Finset.mem_filter.mpr ⟨hi, hnot⟩
        rw [hJ] at hj
        exact Finset.notMem_empty i hj
      calc L ≤ ∑ i ∈ s, u i := hL
        _ = ∑ i ∈ s, if P i q then u i else 0 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            simp [hall i hi]
    · have hJ_ne : J.Nonempty := Finset.ne_empty_iff_nonempty.mp hJ
      have hbad_exists : ∀ i : ι, ∃ r : ℝ≥0∞, q < r ∧ (i ∈ J → ¬ P i r) := by
        intro i
        by_cases hi : i ∈ J
        · have hnot : ¬ P i q := (Finset.mem_filter.mp hi).2
          have hnot_all : ¬ (∀ r > q, P i r) := fun hall ↦ hnot (hP_rc i hall)
          push Not at hnot_all
          obtain ⟨r, hqr, hnr⟩ := hnot_all
          exact ⟨r, hqr, fun _ ↦ hnr⟩
        · exact ⟨⊤, lt_top_iff_ne_top.mpr hq_top, fun hmem ↦ False.elim (hi hmem)⟩
      choose r hqr hnr using hbad_exists
      let r₀ : ℝ≥0∞ := J.inf' hJ_ne r
      have hqr₀ : q < r₀ := (Finset.lt_inf'_iff hJ_ne).mpr fun i _ ↦ hqr i
      obtain ⟨b, hbS, hbr₀⟩ := sInf_lt_iff.mp hqr₀
      have hqb : q ≤ b := sInf_le hbS
      have hsum_eq : (∑ i ∈ s, if P i b then u i else 0) =
          ∑ i ∈ s, if P i q then u i else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        by_cases hiJ : i ∈ J
        · have hnotq : ¬ P i q := (Finset.mem_filter.mp hiJ).2
          have hbri : b < r i := hbr₀.trans_le (Finset.inf'_le r hiJ)
          have hnotb : ¬ P i b := fun hb ↦ hnr i hiJ (hP_mono i hbri.le hb)
          simp [hnotq, hnotb]
        · have hq_true : P i q := by
            by_contra hnot
            exact hiJ (Finset.mem_filter.mpr ⟨hi, hnot⟩)
          have hb_true : P i b := hP_mono i hqb hq_true
          simp [hq_true, hb_true]
      simp only [mem_ofPred_eq] at hbS
      rwa [← hsum_eq]

/-- Full/oracle calibrated extended-real threshold `b ∈ ℝ≥0∞` making the weighted empirical
coverage at least `1 - α₀` across all `m` samples `(z₀, ..., z_{m-1})`. -/
noncomputable def calibratedThreshold {m : ℕ} (w : α → ℝ≥0) (R : α → ℝ≥0∞ → Prop)
    (α₀ : ℝ) (z : Fin m → α) : ℝ≥0∞ := by
  classical
  exact sInf {b : ℝ≥0∞ | ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
    ∑ j : Fin m, if R (z j) b then (w (z j) : ℝ≥0∞) else 0}

/-- Definitional equality for `ProbabilityTheory.calibratedThreshold`. -/
theorem calibratedThreshold_def {m : ℕ} (w : α → ℝ≥0) (R : α → ℝ≥0∞ → Prop)
    (α₀ : ℝ) (z : Fin m → α) :
    calibratedThreshold w R α₀ z =
      (by
        classical
        exact sInf {b : ℝ≥0∞ | ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
          ∑ j : Fin m, if R (z j) b then (w (z j) : ℝ≥0∞) else 0}) := by
  rfl

/-- On an empty sample (`m = 0`), `calibratedThreshold` vanishes. -/
@[simp, grind =]
theorem calibratedThreshold_zero (w : α → ℝ≥0) (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (z : Fin 0 → α) :
    calibratedThreshold w R α₀ z = 0 := by
  classical
  simp [calibratedThreshold_def]

/-- The calibrated threshold `calibratedThreshold w R α₀ z` itself satisfies the weighted
empirical coverage inequality whenever `R` is monotone, right-closed, and attains `⊤`, and
`0 ≤ α₀`. -/
theorem calibratedThreshold_mem {m : ℕ} (w : α → ℝ≥0) {R : α → ℝ≥0∞ → Prop}
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (z : Fin m → α) :
    ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
      (by
        classical
        exact ∑ j : Fin m, if R (z j) (calibratedThreshold w R α₀ z)
          then (w (z j) : ℝ≥0∞) else 0) := by
  classical
  have hL : ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
      ∑ j ∈ (Finset.univ : Finset (Fin m)), (w (z j) : ℝ≥0∞) := by
    calc ENNReal.ofReal (1 - α₀) * weightedTotalMass w z
        ≤ 1 * weightedTotalMass w z :=
          mul_le_mul' (ENNReal.ofReal_le_one.mpr (sub_le_self 1 hα₀)) le_rfl
      _ = ∑ j ∈ (Finset.univ : Finset (Fin m)), (w (z j) : ℝ≥0∞) := by
          rw [one_mul, weightedTotalMass_def]
  exact inf_monotone_rightClosed_mem Finset.univ (fun j ↦ (w (z j) : ℝ≥0∞))
    (fun j b ↦ R (z j) b) (fun j ↦ hR_mono (z j)) (fun j ↦ hR_rc (z j))
    (fun j ↦ hR_top (z j)) (ENNReal.ofReal (1 - α₀) * weightedTotalMass w z) hL

/-- Galois characterization of `calibratedThreshold`: `calibratedThreshold w R α₀ z ≤ b`
holds if and only if `b` satisfies the weighted empirical coverage inequality. -/
theorem calibratedThreshold_le_iff {m : ℕ} (w : α → ℝ≥0) {R : α → ℝ≥0∞ → Prop}
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) (z : Fin m → α) (b : ℝ≥0∞) :
    calibratedThreshold w R α₀ z ≤ b ↔
      ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
        (by
          classical
          exact ∑ j : Fin m, if R (z j) b then (w (z j) : ℝ≥0∞) else 0) := by
  classical
  constructor
  · intro hle
    refine (calibratedThreshold_mem w hR_mono hR_rc hR_top hα₀ z).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases hj : R (z j) (calibratedThreshold w R α₀ z)
    · have hjb : R (z j) b := hR_mono (z j) hle hj
      simp [hj, hjb]
    · simp [hj]
  · intro hb
    exact sInf_le hb

/-- When `R (z j) 0` holds for every `j` and `0 ≤ α₀`, the calibrated threshold vanishes. -/
theorem calibratedThreshold_const_true {m : ℕ} (w : α → ℝ≥0) {R : α → ℝ≥0∞ → Prop}
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) {z : Fin m → α} (hz : ∀ j, R (z j) 0) :
    calibratedThreshold w R α₀ z = 0 := by
  classical
  refine le_antisymm (sInf_le ?_) zero_le
  simp only [mem_ofPred_eq, hz, ↓reduceIte, ← weightedTotalMass_def]
  exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (sub_le_self 1 hα₀)) le_rfl).trans_eq (one_mul _)

/-- `calibratedThreshold w R α₀` is invariant under permutations of `Fin m`. -/
theorem calibratedThreshold_permInvariant {m : ℕ} (σ : Equiv.Perm (Fin m))
    (w : α → ℝ≥0) (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (z : Fin m → α) :
    calibratedThreshold w R α₀ (fun k ↦ z (σ k)) = calibratedThreshold w R α₀ z := by
  classical
  have hsum : ∀ b,
      (∑ j : Fin m, if R (z (σ j)) b then (w (z (σ j)) : ℝ≥0∞) else 0) =
        ∑ j : Fin m, if R (z j) b then (w (z j) : ℝ≥0∞) else 0 :=
    fun b ↦ Equiv.sum_comp σ fun j ↦ if R (z j) b then (w (z j) : ℝ≥0∞) else 0
  simp only [calibratedThreshold_def, weightedTotalMass_permInvariant σ w z, hsum]

/-- Conservative test-free split calibrated threshold `b ∈ ℝ≥0∞` omitting the test weight from
the numerator while retaining `w (z (Fin.last n))` in the total denominator weight. -/
noncomputable def splitCalibratedThreshold {n : ℕ} (w : α → ℝ≥0) (R : α → ℝ≥0∞ → Prop)
    (α₀ : ℝ) (z : Fin (n + 1) → α) : ℝ≥0∞ := by
  classical
  exact sInf {b : ℝ≥0∞ | ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
    ∑ j : Fin n, if R (z j.castSucc) b then (w (z j.castSucc) : ℝ≥0∞) else 0}

/-- Definitional equality for `ProbabilityTheory.splitCalibratedThreshold`. -/
theorem splitCalibratedThreshold_def {n : ℕ} (w : α → ℝ≥0) (R : α → ℝ≥0∞ → Prop)
    (α₀ : ℝ) (z : Fin (n + 1) → α) :
    splitCalibratedThreshold w R α₀ z =
      (by
        classical
        exact sInf {b : ℝ≥0∞ | ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
          ∑ j : Fin n, if R (z j.castSucc) b then (w (z j.castSucc) : ℝ≥0∞) else 0}) := by
  rfl

/-- `splitCalibratedThreshold` depends on `z : Fin (n + 1) → α` only through the calibration
prefix `z ∘ Fin.castSucc` and the test weight `w (z (Fin.last n))` (in particular, it does not
depend on `R (z (Fin.last n)) b`). -/
theorem splitCalibratedThreshold_congr {n : ℕ} (w : α → ℝ≥0) (R : α → ℝ≥0∞ → Prop)
    (α₀ : ℝ) {z₁ z₂ : Fin (n + 1) → α}
    (hcal : ∀ j : Fin n, z₁ j.castSucc = z₂ j.castSucc)
    (hwlast : w (z₁ (Fin.last n)) = w (z₂ (Fin.last n))) :
    splitCalibratedThreshold w R α₀ z₁ = splitCalibratedThreshold w R α₀ z₂ := by
  classical
  have htot : weightedTotalMass w z₁ = weightedTotalMass w z₂ := by
    simp only [weightedTotalMass_def, Fin.sum_univ_castSucc, hcal, hwlast]
  have hnum : ∀ b,
      (∑ j : Fin n, if R (z₁ j.castSucc) b then (w (z₁ j.castSucc) : ℝ≥0∞) else 0) =
      (∑ j : Fin n, if R (z₂ j.castSucc) b then (w (z₂ j.castSucc) : ℝ≥0∞) else 0) :=
    fun b ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hcal j]
  simp only [splitCalibratedThreshold_def, htot, hnum]

/-- The conservative test-free split threshold `splitCalibratedThreshold w R α₀ z` dominates
`calibratedThreshold w R α₀ z` pointwise. -/
theorem calibratedThreshold_le_splitCalibratedThreshold {n : ℕ} (w : α → ℝ≥0)
    (R : α → ℝ≥0∞ → Prop) (α₀ : ℝ) (z : Fin (n + 1) → α) :
    calibratedThreshold w R α₀ z ≤ splitCalibratedThreshold w R α₀ z := by
  classical
  refine sInf_le_sInf fun b hb ↦ ?_
  change ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
    ∑ j : Fin n, if R (z j.castSucc) b then (w (z j.castSucc) : ℝ≥0∞) else 0 at hb
  change ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
    ∑ j : Fin (n + 1), if R (z j) b then (w (z j) : ℝ≥0∞) else 0
  have hle_sum :
      (∑ j : Fin n, if R (z j.castSucc) b then (w (z j.castSucc) : ℝ≥0∞) else 0) ≤
        ∑ j : Fin (n + 1), if R (z j) b then (w (z j) : ℝ≥0∞) else 0 := by
    rw [Fin.sum_univ_castSucc]
    exact le_self_add
  exact hb.trans hle_sum

end CombinatorialDefs

section MeasurabilityAndCoverage

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Total weighted mass is measurable whenever `w` is measurable. -/
@[fun_prop]
theorem measurable_weightedTotalMass {m : ℕ} {w : α → ℝ≥0} (hw : Measurable w) :
    Measurable (weightedTotalMass (m := m) w) :=
  Finset.measurable_sum Finset.univ fun j _ ↦ hw.coe_nnreal_ennreal.comp (measurable_pi_apply j)

/-- `calibratedThreshold w R α₀` is measurable whenever `w` is measurable and
`{p : α × ℝ≥0∞ | R p.1 p.2}` is measurable. -/
theorem measurable_calibratedThreshold {m : ℕ} {w : α → ℝ≥0} (hw : Measurable w)
    {R : α → ℝ≥0∞ → Prop} (hR_meas : MeasurableSet {p : α × ℝ≥0∞ | R p.1 p.2})
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    Measurable (calibratedThreshold (m := m) w R α₀) := by
  classical
  refine measurable_of_Iic fun b ↦ ?_
  have hpre : calibratedThreshold (m := m) w R α₀ ⁻¹' Set.Iic b =
      {z : Fin m → α | ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
        ∑ j : Fin m, if R (z j) b then (w (z j) : ℝ≥0∞) else 0} := by
    ext z
    exact calibratedThreshold_le_iff w hR_mono hR_rc hR_top hα₀ z b
  rw [hpre]
  have hL : Measurable fun z : Fin m → α ↦ ENNReal.ofReal (1 - α₀) * weightedTotalMass w z :=
    (measurable_weightedTotalMass hw).const_mul _
  have hR_sum : Measurable fun z : Fin m → α ↦
      ∑ j : Fin m, if R (z j) b then (w (z j) : ℝ≥0∞) else 0 := by
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hpred : MeasurableSet {z : Fin m → α | R (z j) b} := by
      change MeasurableSet ((fun z : Fin m → α ↦ (z j, b)) ⁻¹' {p : α × ℝ≥0∞ | R p.1 p.2})
      exact hR_meas.preimage ((measurable_pi_apply j).prodMk measurable_const)
    exact Measurable.ite hpred (hw.coe_nnreal_ennreal.comp (measurable_pi_apply j)) measurable_const
  exact measurableSet_le hL hR_sum

/-- **Monotone threshold weighted conformal coverage theorem**:
If `Z : Ω → Fin (n + 1) → α` is weighted exchangeable with weight function `w : α → ℝ≥0` under
probability measure `P`, and `R : α → ℝ≥0∞ → Prop` is a measurable, monotone, right-closed,
top-attaining threshold relation, then the calibrated threshold `calibratedThreshold w R α₀ (Z ω)`
achieves finite-sample coverage `P {ω | R (Z ω (Fin.last n)) (calibratedThreshold w R α₀ (Z ω))}
≥ ENNReal.ofReal (1 - α₀)`. -/
theorem monotoneThreshold_weightedConformal_coverage {n : ℕ} {Z : Ω → Fin (n + 1) → α}
    {w : α → ℝ≥0} (hw : Measurable w)
    {P : Measure Ω} [IsProbabilityMeasure P] (hwe : IsWeightedExchangeable Z w P)
    {R : α → ℝ≥0∞ → Prop} (hR_meas : MeasurableSet {p : α × ℝ≥0∞ | R p.1 p.2})
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    ENNReal.ofReal (1 - α₀) ≤
      P {ω | R (Z ω (Fin.last n)) (calibratedThreshold w R α₀ (Z ω))} := by
  classical
  let Q : (Fin (n + 1) → α) → ℝ≥0∞ := calibratedThreshold w R α₀
  have hQ_meas : Measurable Q :=
    measurable_calibratedThreshold hw hR_meas hR_mono hR_rc hR_top hα₀
  have hQ_perm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → α),
      Q (fun k ↦ z (σ k)) = Q z :=
    fun σ z ↦ calibratedThreshold_permInvariant σ w R α₀ z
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
    have hmem := calibratedThreshold_mem w hR_mono hR_rc hR_top hα₀ z
    have hR' : (∑ j : Fin (n + 1), if R (z j) (Q z) then (w (z j) : ℝ≥0∞) else 0) =
        ∑ j : Fin (n + 1),
          {z' : Fin (n + 1) → α | R (z' j) (Q z')}.indicator
            (fun _ ↦ (w (z j) : ℝ≥0∞)) z := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : R (z j) (Q z)
      · have hj' : z ∈ {z' : Fin (n + 1) → α | R (z' j) (Q z')} := hj
        simp [hj, hj']
      · have hj' : z ∉ {z' : Fin (n + 1) → α | R (z' j) (Q z')} := hj
        simp [hj, hj']
    rw [weightedTotalMass_def, hR'] at hmem
    exact hmem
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

/-- `splitCalibratedThreshold w R α₀` is measurable whenever `w` is measurable and
`{p : α × ℝ≥0∞ | R p.1 p.2}` is measurable. -/
theorem measurable_splitCalibratedThreshold {n : ℕ} {w : α → ℝ≥0} (hw : Measurable w)
    {R : α → ℝ≥0∞ → Prop} (hR_meas : MeasurableSet {p : α × ℝ≥0∞ | R p.1 p.2})
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) (α₀ : ℝ) :
    Measurable (splitCalibratedThreshold (n := n) w R α₀) := by
  classical
  refine measurable_of_Iic fun b ↦ ?_
  by_cases hb_top : b = ⊤
  · subst hb_top
    have huniv : splitCalibratedThreshold (n := n) w R α₀ ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext z
      simp
    rw [huniv]
    exact MeasurableSet.univ
  · have hcal_mem : ∀ z : Fin (n + 1) → α,
        splitCalibratedThreshold w R α₀ z ≤ b ↔
          ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
            ∑ j : Fin n, if R (z j.castSucc) b then (w (z j.castSucc) : ℝ≥0∞) else 0 := by
      intro z
      refine ⟨fun hle ↦ ?_, fun hb ↦ sInf_le hb⟩
      have hlt_top : splitCalibratedThreshold w R α₀ z < ⊤ :=
        hle.trans_lt (lt_top_iff_ne_top.mpr hb_top)
      obtain ⟨b₀, hb₀S, _⟩ := sInf_lt_iff.mp hlt_top
      simp only [mem_ofPred_eq] at hb₀S
      have hL : ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
          ∑ j ∈ (Finset.univ : Finset (Fin n)), (w (z j.castSucc) : ℝ≥0∞) :=
        hb₀S.trans (Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp)
      have hq := inf_monotone_rightClosed_mem (Finset.univ : Finset (Fin n))
        (fun j ↦ (w (z j.castSucc) : ℝ≥0∞)) (fun j b' ↦ R (z j.castSucc) b')
        (fun j ↦ hR_mono (z j.castSucc)) (fun j ↦ hR_rc (z j.castSucc))
        (fun j ↦ hR_top (z j.castSucc)) (ENNReal.ofReal (1 - α₀) * weightedTotalMass w z) hL
      dsimp only at hq
      rw [← splitCalibratedThreshold_def] at hq
      refine hq.trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hj : R (z j.castSucc) (splitCalibratedThreshold w R α₀ z)
      · have hjb : R (z j.castSucc) b := hR_mono (z j.castSucc) hle hj
        simp [hj, hjb]
      · simp [hj]
    have hpre : splitCalibratedThreshold (n := n) w R α₀ ⁻¹' Set.Iic b =
        {z : Fin (n + 1) → α | ENNReal.ofReal (1 - α₀) * weightedTotalMass w z ≤
          ∑ j : Fin n, if R (z j.castSucc) b then (w (z j.castSucc) : ℝ≥0∞) else 0} := by
      ext z
      exact hcal_mem z
    rw [hpre]
    have hL :
        Measurable fun z : Fin (n + 1) → α ↦ ENNReal.ofReal (1 - α₀) * weightedTotalMass w z :=
      (measurable_weightedTotalMass hw).const_mul _
    have hR_sum : Measurable fun z : Fin (n + 1) → α ↦
        ∑ j : Fin n, if R (z j.castSucc) b then (w (z j.castSucc) : ℝ≥0∞) else 0 := by
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hpred : MeasurableSet {z : Fin (n + 1) → α | R (z j.castSucc) b} := by
        change MeasurableSet
          ((fun z : Fin (n + 1) → α ↦ (z j.castSucc, b)) ⁻¹' {p : α × ℝ≥0∞ | R p.1 p.2})
        exact hR_meas.preimage ((measurable_pi_apply j.castSucc).prodMk measurable_const)
      exact Measurable.ite hpred
        (hw.coe_nnreal_ennreal.comp (measurable_pi_apply j.castSucc)) measurable_const
    exact measurableSet_le hL hR_sum

/-- **Conservative split weighted conformal coverage theorem**:
Omitting the test weight from the numerator produces a threshold depending only on the calibration
observations and the test weight that still achieves finite-sample coverage
`≥ ENNReal.ofReal (1 - α₀)`. -/
theorem splitWeightedConformal_coverage {n : ℕ} {Z : Ω → Fin (n + 1) → α}
    {w : α → ℝ≥0} (hw : Measurable w)
    {P : Measure Ω} [IsProbabilityMeasure P] (hwe : IsWeightedExchangeable Z w P)
    {R : α → ℝ≥0∞ → Prop} (hR_meas : MeasurableSet {p : α × ℝ≥0∞ | R p.1 p.2})
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) {α₀ : ℝ} (hα₀ : 0 ≤ α₀) :
    ENNReal.ofReal (1 - α₀) ≤
      P {ω | R (Z ω (Fin.last n)) (splitCalibratedThreshold w R α₀ (Z ω))} := by
  refine (monotoneThreshold_weightedConformal_coverage hw hwe hR_meas hR_mono hR_rc hR_top
    hα₀).trans (measure_mono fun ω hω ↦ ?_)
  exact hR_mono (Z ω (Fin.last n)) (calibratedThreshold_le_splitCalibratedThreshold w R α₀ (Z ω)) hω

end MeasurabilityAndCoverage

end ProbabilityTheory
