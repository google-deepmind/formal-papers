module

public import PaperLib.Analysis.ODE.RiccatiFlow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Lie--Trotter Riccati Splitting ODEs and Threshold Fixed Points

This module develops the damped Riccati differential equation
$\dot{c}_t = -2c_t^2 - c_t + r$, the fixed-point and geometric-summability dichotomy for the
threshold map $g(\tau) = \frac{1}{2b}\arctan\bigl(\frac{(1 - e^{-\tau})\alpha}{2b}\bigr)$, and
discrete-to-continuous $O(1/N)$ convergence for the sequential Lie--Trotter Riccati splitting.

## Main declarations

- **Damped Riccati ODE and asymptotic limit**:
  - `ODE.riccatiSplitMParam`, `ODE.riccatiSplitSol`, `ODE.riccatiSplitSolInfty`,
    `ODE.quarter_lt_riccatiSplitMParam`, `ODE.riccatiSplitSol_pos`,
    `ODE.riccatiSplitSolInfty_pos`, `ODE.tendsto_riccatiSplitSol_atTop`,
    `ODE.hasDerivAt_riccatiSplitSol`: closed-form solution $c_t > 0$ of
    $\dot{c}_t = -2c_t^2 - c_t + r$ and its positive limit $c_\infty = -1/4 + m > 0$ for $r > 0$.
- **Step-size threshold fixed point and summability converse**:
  - `ODE.arctanExpThresholdMap`, `ODE.exists_pos_fixedPoint_arctanExpThreshold`,
    `ODE.arctanExpThresholdIter`, `ODE.arctanExpThresholdIter_summable_of_gt`: strictly positive
    fixed point $\tau_\infty^* > 0$ when $b^2 < \alpha / 4$ and geometric summability converse when
    $\alpha / 4 < b^2$.
- **Sequential Lie--Trotter Riccati splitting**:
  - `ODE.riccatiSplitWSubstep`, `ODE.riccatiSplitStep`, `ODE.riccatiSplitIter`,
    `ODE.eventually_riccatiSplitIter_pos`, `ODE.tendsto_riccatiSplitIter`: sequential
    Lie--Trotter Riccati recursion, eventual substep positivity, and $O(1/N)$ convergence to
    `ODE.riccatiSplitSol (α / 2 + μ) c₀ t`.

## References

* Francesca Romana Crucinio, Sahani Pathiraja, *Preservation of Log-Concavity and Convergence of
  Wasserstein-Fisher-Rao Gradient Flows*, arXiv:2609.18118 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Topology Set Real

namespace ODE

/-! ### Damped Riccati ODE $\dot{c}_t = -2c_t^2 - c_t + r$ -/

/-- Characteristic exponent parameter $m = \sqrt{\frac{1}{2}(\frac{1}{8} + r)}$ for the damped
Riccati equation $\dot{c}_t = -2c_t^2 - c_t + r$. -/
@[expose] def riccatiSplitMParam (r : ℝ) : ℝ :=
  Real.sqrt ((1 / 2 : ℝ) * ((1 / 8 : ℝ) + r))

/-- Definitional unfolding lemma for `riccatiSplitMParam`. -/
theorem riccatiSplitMParam_def (r : ℝ) :
    riccatiSplitMParam r = Real.sqrt ((1 / 2 : ℝ) * ((1 / 8 : ℝ) + r)) :=
  rfl

/-- Strict lower bound $m > 1/4$ whenever $r > 0$. -/
theorem quarter_lt_riccatiSplitMParam {r : ℝ} (hr : 0 < r) : 1 / 4 < riccatiSplitMParam r := by
  rw [riccatiSplitMParam]
  refine Real.lt_sqrt_of_sq_lt ?_
  linarith

/-- Closed-form solution $c_t = -\frac{1}{4} + c_t^{\mathrm{hyp}}(m, c_0 + \frac{1}{4})$ of the
damped Riccati equation $\dot{c}_t = -2c_t^2 - c_t + r$ with initial value $c_0$. -/
@[expose] def riccatiSplitSol (r c₀ t : ℝ) : ℝ :=
  -(1 / 4 : ℝ) + riccatiWHypSol (riccatiSplitMParam r) (c₀ + 1 / 4) t

/-- Definitional unfolding lemma for `riccatiSplitSol`. -/
theorem riccatiSplitSol_def (r c₀ t : ℝ) :
    riccatiSplitSol r c₀ t =
      -(1 / 4 : ℝ) + riccatiWHypSol (riccatiSplitMParam r) (c₀ + 1 / 4) t :=
  rfl

/-- Initial condition of `riccatiSplitSol` at $t = 0$ whenever $r > -1/8$. -/
@[simp, grind =]
theorem riccatiSplitSol_zero {r : ℝ} (hr : -8⁻¹ < r) (c₀ : ℝ) :
    riccatiSplitSol r c₀ 0 = c₀ := by
  have hm : riccatiSplitMParam r ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [riccatiSplitSol_def, riccatiWHypSol_zero hm]
  ring

/-- Asymptotic equilibrium $c_\infty = -\frac{1}{4} + m$ of `riccatiSplitSol` as $t \to \infty$. -/
@[expose] def riccatiSplitSolInfty (r : ℝ) : ℝ :=
  -(1 / 4 : ℝ) + riccatiSplitMParam r

/-- Definitional unfolding lemma for `riccatiSplitSolInfty`. -/
theorem riccatiSplitSolInfty_def (r : ℝ) :
    riccatiSplitSolInfty r = -(1 / 4 : ℝ) + riccatiSplitMParam r :=
  rfl

/-- Global strict positivity $c_t > 0$ for all $t \ge 0$ when $c_0 > 0$ and $r > 0$. -/
theorem riccatiSplitSol_pos {r c₀ t : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r) (ht : 0 ≤ t) :
    0 < riccatiSplitSol r c₀ t := by
  rw [riccatiSplitSol_def]
  set m := riccatiSplitMParam r
  have hm : 1 / 4 < m := quarter_lt_riccatiSplitMParam hr
  have hm_pos : 0 < m := by linarith
  have hc1_pos : 0 < c₀ + 1 / 4 := by linarith
  rw [riccatiWHypSol_def]
  set E := Real.exp (-4 * m * t)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set A := m + (c₀ + 1 / 4)
  set B := m - (c₀ + 1 / 4)
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hden : 0 < A + E * B := by
    rcases le_total B 0 with hB | hB
    · have hid : A + E * B = (1 - E) * A + 2 * m * E := by
        dsimp [A, B]; ring
      have h1 : 0 ≤ (1 - E) * A := mul_nonneg (by linarith) hA_pos.le
      have h2 : 0 < 2 * m * E := by positivity
      linarith
    · have hEB : 0 ≤ E * B := mul_nonneg hE_pos.le hB
      linarith
  have hnum : (1 / 4 : ℝ) * (A + E * B) < m * (A - E * B) := by
    have hid : m * (A - E * B) - (1 / 4 : ℝ) * (A + E * B) =
        (m - 1 / 4) * (1 - E) * A + 2 * m * c₀ * E := by
      dsimp [A, B]; ring
    have h1 : 0 ≤ (m - 1 / 4) * (1 - E) * A :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hA_pos.le
    have h2 : 0 < 2 * m * c₀ * E := by positivity
    linarith
  have hdiv : 1 / 4 < m * ((A - E * B) / (A + E * B)) := by
    rw [mul_div_assoc', lt_div_iff₀ hden]
    exact hnum
  linarith

/-- Strict positivity of the asymptotic equilibrium $c_\infty > 0$ whenever $r > 0$. -/
theorem riccatiSplitSolInfty_pos {r : ℝ} (hr : 0 < r) : 0 < riccatiSplitSolInfty r := by
  have hm := quarter_lt_riccatiSplitMParam hr
  rw [riccatiSplitSolInfty_def]
  linarith

/-- Asymptotic convergence $\lim_{t \to \infty} c_t = c_\infty$ when $c_0 > 0$ and $r > 0$. -/
theorem tendsto_riccatiSplitSol_atTop {r c₀ : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r) :
    Tendsto (riccatiSplitSol r c₀) atTop (𝓝 (riccatiSplitSolInfty r)) := by
  set m := riccatiSplitMParam r
  have hm : 1 / 4 < m := quarter_lt_riccatiSplitMParam hr
  have hm_pos : 0 < m := by linarith
  have hA_ne : m + (c₀ + 1 / 4) ≠ 0 := by linarith
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-4 * m * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ (4 * m) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    refine (Filter.tendsto_congr fun t ↦ ?_).mp hcomp
    simp only [Function.comp_apply]
    ring_nf
  have hnum : Tendsto (fun t : ℝ ↦ (m + (c₀ + 1 / 4)) - (m - (c₀ + 1 / 4)) * Real.exp (-4 * m * t))
      atTop (𝓝 (m + (c₀ + 1 / 4))) := by
    simpa using tendsto_const_nhds.sub (hexp.const_mul (m - (c₀ + 1 / 4)))
  have hden : Tendsto (fun t : ℝ ↦ (m + (c₀ + 1 / 4)) + (m - (c₀ + 1 / 4)) * Real.exp (-4 * m * t))
      atTop (𝓝 (m + (c₀ + 1 / 4))) := by
    simpa using tendsto_const_nhds.add (hexp.const_mul (m - (c₀ + 1 / 4)))
  have hdiv : Tendsto
      (fun t : ℝ ↦ ((m + (c₀ + 1 / 4)) - (m - (c₀ + 1 / 4)) * Real.exp (-4 * m * t)) /
        ((m + (c₀ + 1 / 4)) + (m - (c₀ + 1 / 4)) * Real.exp (-4 * m * t)))
      atTop (𝓝 1) :=
    (hnum.div hden hA_ne).trans_eq (by rw [div_self hA_ne])
  have htot := (tendsto_const_nhds (x := -(1 / 4 : ℝ))).add (hdiv.const_mul m)
  refine (Filter.tendsto_congr fun t ↦ ?_).mp (htot.trans_eq ?_)
  · simp only [riccatiSplitSol_def, riccatiWHypSol_def, m]
    ring
  · simp only [riccatiSplitSolInfty_def, m]
    ring_nf

/-- Differential equation $\frac{d}{dt} c_t = -2 c_t^2 - c_t + r$ for `riccatiSplitSol` on
$[0, \infty)$. -/
theorem hasDerivAt_riccatiSplitSol {r c₀ t : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r) (ht : 0 ≤ t) :
    HasDerivAt (riccatiSplitSol r c₀)
      (-2 * (riccatiSplitSol r c₀ t) ^ 2 - riccatiSplitSol r c₀ t + r) t := by
  set m := riccatiSplitMParam r
  have hm : 1 / 4 < m := quarter_lt_riccatiSplitMParam hr
  have hm_pos : 0 < m := by linarith
  have hc1_pos : 0 < c₀ + 1 / 4 := by linarith
  have hhyp := (hasDerivAt_riccatiWHypSol hm_pos hc1_pos ht).const_add (-(1 / 4 : ℝ))
  have hm_sq : m ^ 2 = (1 / 2 : ℝ) * ((1 / 8 : ℝ) + r) :=
    Real.sq_sqrt (by linarith)
  convert hhyp using 1
  · ext x
    rfl
  · rw [riccatiSplitSol_def]
    set y := riccatiWHypSol m (c₀ + 1 / 4) t
    have hid : -2 * (-(1 / 4 : ℝ) + y) ^ 2 - (-(1 / 4 : ℝ) + y) + r = -2 * y ^ 2 + 2 * m ^ 2 := by
      linear_combination -2 * hm_sq
    rw [hid]

/-! ### Step-size threshold map fixed point and geometric summability converse -/

/-- Step-size threshold map
$g(\tau) = \frac{1}{2b}\arctan\bigl(\frac{(1 - e^{-\tau})\alpha}{2b}\bigr)$
governing uniform step-size admissibility in damped Riccati splitting. -/
@[expose] def arctanExpThresholdMap (b α τ : ℝ) : ℝ :=
  (1 / (2 * b)) * Real.arctan ((1 - Real.exp (-τ)) * α / (2 * b))

/-- Definitional unfolding lemma for `arctanExpThresholdMap`. -/
theorem arctanExpThresholdMap_def (b α τ : ℝ) :
    arctanExpThresholdMap b α τ = (1 / (2 * b)) * Real.arctan ((1 - Real.exp (-τ)) * α / (2 * b)) :=
  rfl

/-- Evaluating `arctanExpThresholdMap` at $\tau = 0$ yields $0$. -/
@[simp, grind =]
theorem arctanExpThresholdMap_zero (b α : ℝ) : arctanExpThresholdMap b α 0 = 0 := by
  simp [arctanExpThresholdMap]

/-- Existence of a strictly positive fixed point $\tau_\infty^* > 0$ with
$g(\tau_\infty^*) = \tau_\infty^*$ whenever $b > 0$ and $b^2 < \alpha / 4$. -/
theorem exists_pos_fixedPoint_arctanExpThreshold {b α : ℝ} (hb : 0 < b)
    (hcond : b ^ 2 < α / 4) :
    ∃ τStar > 0, arctanExpThresholdMap b α τStar = τStar := by
  set h : ℝ → ℝ := fun τ ↦ arctanExpThresholdMap b α τ - τ
  have hh_cont : Continuous h := by
    unfold h arctanExpThresholdMap
    fun_prop
  have hexp0 : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have hinner : HasDerivAt (fun τ : ℝ ↦ (1 - Real.exp (-τ)) * α / (2 * b))
      (α / (2 * b)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - Real.exp (-τ)) 1 0 := by
      simpa using hexp0.exp.const_sub 1
    simpa [mul_div_assoc] using (h1.mul_const α).div_const (2 * b)
  have hatan : HasDerivAt (fun τ : ℝ ↦ Real.arctan ((1 - Real.exp (-τ)) * α / (2 * b)))
      (α / (2 * b)) 0 := by
    have h0_eq : (0 : ℝ) = (1 - Real.exp (-(0 : ℝ))) * α / (2 * b) := by simp
    exact ((Real.hasDerivAt_arctan 0).comp_of_eq 0 hinner h0_eq).congr_deriv (by ring)
  have hh_deriv : HasDerivAt h (α / (4 * b ^ 2) - 1) 0 := by
    have hm := (hatan.const_mul (1 / (2 * b))).sub (hasDerivAt_id 0)
    refine (hm.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)).congr_deriv (by ring)
    simp [h, arctanExpThresholdMap]
  have hd_pos : 0 < α / (4 * b ^ 2) - 1 := by
    have h4b : 0 < 4 * b ^ 2 := by positivity
    rw [sub_pos, lt_div_iff₀ h4b]
    linarith
  have htend := Metric.tendsto_nhds.mp hh_deriv.tendsto_slope_zero ((α / (4 * b ^ 2) - 1) / 2)
    (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp htend)
  set τ₁ : ℝ := δ / 2
  have hτ₁_pos : 0 < τ₁ := by positivity
  have hτ₁_mem : τ₁ ∈ ({0} : Set ℝ)ᶜ := hτ₁_pos.ne'
  have hτ₁_dist : dist τ₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ₁_pos]
    dsimp [τ₁]
    linarith
  have hslope1 := hδ hτ₁_dist hτ₁_mem
  have hhτ₁_pos : 0 < h τ₁ := by
    have h0 : h 0 = 0 := by simp [h]
    rw [smul_eq_mul, zero_add, h0, sub_zero, inv_mul_eq_div, Real.dist_eq] at hslope1
    have h1 : (α / (4 * b ^ 2) - 1) / 2 < h τ₁ / τ₁ := by
      linarith [le_abs_self ((α / (4 * b ^ 2) - 1) - h τ₁ / τ₁),
        abs_sub_comm (h τ₁ / τ₁) (α / (4 * b ^ 2) - 1)]
    have hpos_div : 0 < h τ₁ / τ₁ := by linarith
    exact (div_pos_iff_of_pos_right hτ₁_pos).mp hpos_div
  set τ₂ : ℝ := max (τ₁ + 1) (π / (4 * b) + 1)
  have hτ₁₂ : τ₁ ≤ τ₂ := le_trans (by linarith) (le_max_left _ _)
  have hhτ₂_neg : h τ₂ < 0 := by
    have hpi : arctanExpThresholdMap b α τ₂ < π / (4 * b) := by
      rw [arctanExpThresholdMap]
      have hartan := Real.arctan_lt_pi_div_two ((1 - Real.exp (-τ₂)) * α / (2 * b))
      calc
        (1 / (2 * b)) * Real.arctan ((1 - Real.exp (-τ₂)) * α / (2 * b))
            < (1 / (2 * b)) * (π / 2) := mul_lt_mul_of_pos_left hartan (by positivity)
        _ = π / (4 * b) := by ring
    have hτ₂_gt : π / (4 * b) < τ₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    dsimp [h]
    linarith
  obtain ⟨τStar, hτStar_mem, hτStar_eq⟩ :=
    intermediate_value_Icc' hτ₁₂ hh_cont.continuousOn ⟨hhτ₂_neg.le, hhτ₁_pos.le⟩
  exact ⟨τStar, lt_of_lt_of_le hτ₁_pos hτStar_mem.1, sub_eq_zero.mp hτStar_eq⟩

/-- Recursive step-size sequence generated by iterating `arctanExpThresholdMap`. -/
@[expose] def arctanExpThresholdIter (b α τ₀ : ℝ) : ℕ → ℝ
  | 0 => τ₀
  | k + 1 => arctanExpThresholdMap b α (arctanExpThresholdIter b α τ₀ k)

/-- Base case of `arctanExpThresholdIter` at index `0`. -/
@[simp, grind =]
theorem arctanExpThresholdIter_zero (b α τ₀ : ℝ) : arctanExpThresholdIter b α τ₀ 0 = τ₀ :=
  rfl

/-- Recursive step of `arctanExpThresholdIter` at index `k + 1`. -/
@[simp, grind =]
theorem arctanExpThresholdIter_succ (b α τ₀ : ℝ) (k : ℕ) :
    arctanExpThresholdIter b α τ₀ (k + 1) =
      arctanExpThresholdMap b α (arctanExpThresholdIter b α τ₀ k) :=
  rfl

private theorem arctanExpThresholdMap_nonneg_and_le {b α τ : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hτ : 0 ≤ τ) :
    0 ≤ arctanExpThresholdMap b α τ ∧ arctanExpThresholdMap b α τ ≤ (α / (4 * b ^ 2)) * τ := by
  rw [arctanExpThresholdMap]
  have h1 : 0 ≤ 1 - Real.exp (-τ) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h2 : 1 - Real.exp (-τ) ≤ τ := by linarith [Real.add_one_le_exp (-τ)]
  have harg_nonneg : 0 ≤ (1 - Real.exp (-τ)) * α / (2 * b) := by positivity
  refine ⟨mul_nonneg (by positivity) (Real.arctan_nonneg.mpr harg_nonneg), ?_⟩
  calc
    (1 / (2 * b)) * Real.arctan ((1 - Real.exp (-τ)) * α / (2 * b))
        ≤ (1 / (2 * b)) * ((1 - Real.exp (-τ)) * α / (2 * b)) :=
      mul_le_mul_of_nonneg_left (Real.arctan_le_self harg_nonneg) (by positivity)
    _ ≤ (1 / (2 * b)) * (τ * α / (2 * b)) := by gcongr
    _ = (α / (4 * b ^ 2)) * τ := by ring

/-- Geometric decay and summability of `arctanExpThresholdIter` in the supercritical regime
$\alpha / 4 < b^2$, showing $\sum_{k=0}^\infty \tau_k \le \frac{\tau_0}{1 - \alpha / (4b^2)}$. -/
theorem arctanExpThresholdIter_summable_of_gt {b α τ₀ : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hcond : α / 4 < b ^ 2) (hτ₀ : 0 ≤ τ₀) :
    (∀ k, arctanExpThresholdIter b α τ₀ k ≤ (α / (4 * b ^ 2)) ^ k * τ₀) ∧
      Summable (arctanExpThresholdIter b α τ₀) ∧
      ∑' k, arctanExpThresholdIter b α τ₀ k ≤ τ₀ / (1 - α / (4 * b ^ 2)) := by
  set q : ℝ := α / (4 * b ^ 2)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h_ind : ∀ k, 0 ≤ arctanExpThresholdIter b α τ₀ k ∧
      arctanExpThresholdIter b α τ₀ k ≤ q ^ k * τ₀ := by
    intro k
    induction k with
    | zero => simp [hτ₀]
    | succ k ih =>
      obtain ⟨hnn, hle⟩ := arctanExpThresholdMap_nonneg_and_le hb hα ih.1
      refine ⟨hnn, ?_⟩
      calc
        arctanExpThresholdIter b α τ₀ (k + 1)
            = arctanExpThresholdMap b α (arctanExpThresholdIter b α τ₀ k) := rfl
        _ ≤ q * arctanExpThresholdIter b α τ₀ k := hle
        _ ≤ q * (q ^ k * τ₀) := mul_le_mul_of_nonneg_left ih.2 hq_nonneg
        _ = q ^ (k + 1) * τ₀ := by ring
  have hgeom_sum : Summable (fun k : ℕ ↦ q ^ k * τ₀) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_right τ₀
  have hτ_sum : Summable (arctanExpThresholdIter b α τ₀) :=
    Summable.of_nonneg_of_le (fun k ↦ (h_ind k).1) (fun k ↦ (h_ind k).2) hgeom_sum
  have htsum : ∑' k, arctanExpThresholdIter b α τ₀ k ≤ τ₀ / (1 - q) := by
    calc
      ∑' k, arctanExpThresholdIter b α τ₀ k
          ≤ ∑' k, q ^ k * τ₀ := hτ_sum.tsum_le_tsum (fun k ↦ (h_ind k).2) hgeom_sum
      _ = (∑' k, q ^ k) * τ₀ := tsum_mul_right
      _ = (1 - q)⁻¹ * τ₀ := by rw [tsum_geometric_of_lt_one hq_nonneg hq_lt]
      _ = τ₀ / (1 - q) := by ring
  exact ⟨fun k ↦ (h_ind k).2, hτ_sum, htsum⟩

/-! ### Sequential Lie--Trotter Riccati splitting recursion -/

/-- Exact Riccati substep $S_{\mathrm{W,curv}}(\tau, \mu, c)$ solving $\dot{c} = -2c^2 + \mu$
over duration $\tau$ from initial value $c$. -/
@[expose] def riccatiSplitWSubstep (τ μ c : ℝ) : ℝ :=
  if μ < 0 then riccatiWTanSol (Real.sqrt (-μ / 2)) c τ
  else if 0 < μ then riccatiWHypSol (Real.sqrt (μ / 2)) c τ
  else riccatiWZeroSol c τ

/-- Definitional unfolding lemma for `riccatiSplitWSubstep`. -/
theorem riccatiSplitWSubstep_def (τ μ c : ℝ) :
    riccatiSplitWSubstep τ μ c =
      if μ < 0 then riccatiWTanSol (Real.sqrt (-μ / 2)) c τ
      else if 0 < μ then riccatiWHypSol (Real.sqrt (μ / 2)) c τ
      else riccatiWZeroSol c τ :=
  rfl

/-- Evaluating `riccatiSplitWSubstep` at zero step size returns `c`. -/
@[simp]
theorem riccatiSplitWSubstep_zero_left (μ c : ℝ) : riccatiSplitWSubstep 0 μ c = c := by
  rw [riccatiSplitWSubstep]
  split_ifs with h1 h2
  · have hb : Real.sqrt (-μ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    exact riccatiWTanSol_zero hb c
  · have hb : Real.sqrt (μ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    exact riccatiWHypSol_zero hb c
  · exact riccatiWZeroSol_zero c

/-- Single step of the sequential Lie--Trotter Riccati splitting:
$\Phi_\tau(c) = (1 - e^{-\tau})\frac{\alpha}{2} + e^{-\tau} S_{\mathrm{W,curv}}(\tau, \mu, c)$. -/
@[expose] def riccatiSplitStep (τ α μ c : ℝ) : ℝ :=
  (1 - Real.exp (-τ)) * (α / 2) + Real.exp (-τ) * riccatiSplitWSubstep τ μ c

/-- Definitional unfolding lemma for `riccatiSplitStep`. -/
theorem riccatiSplitStep_def (τ α μ c : ℝ) :
    riccatiSplitStep τ α μ c =
      (1 - Real.exp (-τ)) * (α / 2) + Real.exp (-τ) * riccatiSplitWSubstep τ μ c :=
  rfl

/-- Evaluating `riccatiSplitStep` at zero step size returns `c`. -/
@[simp]
theorem riccatiSplitStep_zero_left (α μ c : ℝ) : riccatiSplitStep 0 α μ c = c := by
  simp [riccatiSplitStep]

/-- Sequential Lie--Trotter Riccati splitting iteration $c_k^{\mathrm{split}}$ starting from
$c_0$. -/
@[expose] def riccatiSplitIter (τ α μ c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | n + 1 => riccatiSplitStep τ α μ (riccatiSplitIter τ α μ c₀ n)

/-- Base case of `riccatiSplitIter` at index `0`. -/
@[simp, grind =]
theorem riccatiSplitIter_zero (τ α μ c₀ : ℝ) : riccatiSplitIter τ α μ c₀ 0 = c₀ :=
  rfl

/-- Recursive step of `riccatiSplitIter` at index `n + 1`. -/
@[simp, grind =]
theorem riccatiSplitIter_succ (τ α μ c₀ : ℝ) (n : ℕ) :
    riccatiSplitIter τ α μ c₀ (n + 1) =
      riccatiSplitStep τ α μ (riccatiSplitIter τ α μ c₀ n) :=
  rfl

/-- Iterating `riccatiSplitIter` at zero step size is constant. -/
@[simp]
theorem riccatiSplitIter_zero_left (α μ c₀ : ℝ) (n : ℕ) : riccatiSplitIter 0 α μ c₀ n = c₀ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

private theorem riccatiSplitIter_eq_rec (τ α μ c₀ : ℝ) (k : ℕ) :
    riccatiSplitIter τ α μ c₀ k = Nat.rec c₀ (fun _ prev ↦ riccatiSplitStep τ α μ prev) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

private theorem riccatiWTanSol_lipschitz_init {b cmin τ u v : ℝ} (hb : 0 < b) (hcmin : 0 < cmin)
    (hτ0 : 0 ≤ τ) (hτ : τ < riccatiWTanHorizon b cmin) (hu : cmin ≤ u) (hv : cmin ≤ v) :
    |riccatiWTanSol b u τ - riccatiWTanSol b v τ| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this hv hu (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · simp
  · set g : ℝ → ℝ := fun x ↦ riccatiWTanSol b x τ
    set g' : ℝ → ℝ := fun x ↦
      Real.cos (Real.arctan (x / b)) ^ 2 / Real.cos (Real.arctan (x / b) - 2 * b * τ) ^ 2
    have hg_deriv : ∀ x ∈ Icc u v, HasDerivAt g (g' x) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hcmin (le_trans hu hx.1)
      have hhor : riccatiWTanHorizon b cmin ≤ riccatiWTanHorizon b x := by
        rw [riccatiWTanHorizon_def, riccatiWTanHorizon_def]
        gcongr
        exact le_trans hu hx.1
      have h_mem : Real.arctan (x / b) - 2 * b * τ ∈ Ioo (-(π / 2)) (π / 2) := by
        rw [riccatiWTanHorizon_def] at hhor
        have hlt := lt_of_lt_of_le hτ hhor
        rw [riccatiWTanHorizon_def] at hlt
        have h1 : 2 * b * τ < Real.arctan (x / b) := by
          have := (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * b)).mpr hlt
          have h_eq : (1 / (2 * b)) * Real.arctan (x / b) * (2 * b) = Real.arctan (x / b) := by
            field_simp
          linarith
        have h2 : Real.arctan (x / b) < π / 2 := Real.arctan_lt_pi_div_two (x / b)
        have h3 : 0 ≤ 2 * b * τ := by positivity
        exact ⟨by linarith [Real.pi_pos], by linarith⟩
      have hcos1 : Real.cos (Real.arctan (x / b) - 2 * b * τ) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo h_mem).ne'
      have h1 : HasDerivAt (fun y : ℝ ↦ y / b) (1 / b) x := by
        simpa using (hasDerivAt_id x).div_const b
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.arctan (y / b) - 2 * b * τ)
          ((1 / (1 + (x / b) ^ 2)) * (1 / b)) x := by
        simpa using ((Real.hasDerivAt_arctan (x / b)).comp x h1).sub_const (2 * b * τ)
      have h3 := ((Real.hasDerivAt_tan hcos1).comp x h2).const_mul b
      refine (h3.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp [g']
      rw [Real.cos_arctan]
      have hsq : (1 / Real.sqrt (1 + (x / b) ^ 2)) ^ 2 = 1 / (1 + (x / b) ^ 2) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      rw [hsq]
      have hb_ne : b ≠ 0 := hb.ne'
      field_simp
    have hg_cont : ContinuousOn g (Icc u v) := fun x hx ↦
      (hg_deriv x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' huv_lt hg_cont
      (fun x hx ↦ hg_deriv x (Ioo_subset_Icc_self hx))
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hcmin (le_trans hu hξ.1.le)
    have hhor : riccatiWTanHorizon b cmin ≤ riccatiWTanHorizon b ξ := by
      rw [riccatiWTanHorizon_def, riccatiWTanHorizon_def]
      gcongr
      exact le_trans hu hξ.1.le
    have h0_lt : 0 < Real.arctan (ξ / b) - 2 * b * τ := by
      have hlt := lt_of_lt_of_le hτ hhor
      rw [riccatiWTanHorizon_def] at hlt
      have := (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * b)).mpr hlt
      have h_eq : (1 / (2 * b)) * Real.arctan (ξ / b) * (2 * b) = Real.arctan (ξ / b) := by
        field_simp
      linarith
    have hθ0_lt : Real.arctan (ξ / b) < π / 2 := Real.arctan_lt_pi_div_two _
    have hθ1_le : Real.arctan (ξ / b) - 2 * b * τ ≤ Real.arctan (ξ / b) := by
      have : 0 ≤ 2 * b * τ := by positivity
      linarith
    have hcos_le : Real.cos (Real.arctan (ξ / b)) ≤
        Real.cos (Real.arctan (ξ / b) - 2 * b * τ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0_lt.le (by linarith [Real.pi_pos]) hθ1_le
    have hcos0_pos : 0 < Real.cos (Real.arctan (ξ / b)) := Real.cos_arctan_pos _
    have hg'_le : |g' ξ| ≤ 1 := by
      dsimp [g']
      have hnonneg : 0 ≤ Real.cos (Real.arctan (ξ / b)) ^ 2 /
          Real.cos (Real.arctan (ξ / b) - 2 * b * τ) ^ 2 := by positivity
      rw [abs_of_nonneg hnonneg, div_le_one (sq_pos_of_pos (lt_of_lt_of_le hcos0_pos hcos_le))]
      gcongr
    have hvu_pos : 0 < v - u := sub_pos.mpr huv_lt
    have hdiff : g u - g v = -(v - u) * g' ξ := by
      rw [hslope]
      field_simp
      ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos hvu_pos, abs_sub_comm u v, abs_of_pos hvu_pos]
    exact mul_le_of_le_one_right hvu_pos.le hg'_le

private theorem riccatiWHypSol_lipschitz_init {b τ u v : ℝ} (hb : 0 < b) (hτ0 : 0 ≤ τ)
    (hu : 0 < u) (hv : 0 < v) :
    |riccatiWHypSol b u τ - riccatiWHypSol b v τ| ≤ |u - v| := by
  set E : ℝ := Real.exp (-2 * b * τ)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hE_sq : Real.exp (-4 * b * τ) = E ^ 2 := by
    rw [← exp_natCast_mul]
    ring_nf
  have hden_ge : ∀ x : ℝ, 0 < x → 2 * b * E ≤ (b + x) + E ^ 2 * (b - x) := by
    intro x hx
    have hid : (b + x) + E ^ 2 * (b - x) - 2 * b * E = b * (1 - E) ^ 2 + x * (1 - E ^ 2) := by ring
    have h1 : 0 ≤ b * (1 - E) ^ 2 := by positivity
    have h2 : 0 ≤ x * (1 - E ^ 2) := mul_nonneg hx.le (by nlinarith)
    linarith
  have hdu := hden_ge u hu
  have hdv := hden_ge v hv
  have h2bE_pos : 0 < 2 * b * E := by positivity
  have hdu_pos : 0 < (b + u) + E ^ 2 * (b - u) := lt_of_lt_of_le h2bE_pos hdu
  have hdv_pos : 0 < (b + v) + E ^ 2 * (b - v) := lt_of_lt_of_le h2bE_pos hdv
  have hprod_ge :
      4 * b ^ 2 * E ^ 2 ≤ ((b + u) + E ^ 2 * (b - u)) * ((b + v) + E ^ 2 * (b - v)) := by
    calc
      4 * b ^ 2 * E ^ 2 = (2 * b * E) * (2 * b * E) := by ring
      _ ≤ ((b + u) + E ^ 2 * (b - u)) * ((b + v) + E ^ 2 * (b - v)) :=
        mul_le_mul hdu hdv h2bE_pos.le hdu_pos.le
  have hdiff : riccatiWHypSol b u τ - riccatiWHypSol b v τ =
      (4 * b ^ 2 * E ^ 2 * (u - v)) /
        (((b + u) + E ^ 2 * (b - u)) * ((b + v) + E ^ 2 * (b - v))) := by
    rw [riccatiWHypSol_def, riccatiWHypSol_def, hE_sq]
    field_simp
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hdu_pos hdv_pos),
    abs_of_nonneg (by positivity : 0 ≤ 4 * b ^ 2 * E ^ 2)]
  calc
    4 * b ^ 2 * E ^ 2 * |u - v| /
        (((b + u) + E ^ 2 * (b - u)) * ((b + v) + E ^ 2 * (b - v)))
        ≤ 4 * b ^ 2 * E ^ 2 * |u - v| / (4 * b ^ 2 * E ^ 2) := by
      gcongr
    _ = |u - v| := by
      have hne : 4 * b ^ 2 * E ^ 2 ≠ 0 := by positivity
      field_simp

private theorem riccatiSplit_substep_and_step_props {α μ cmin τ u v : ℝ}
    (hτ0 : 0 ≤ τ) (hcmin : 0 < cmin)
    (hτ_tan : μ < 0 → τ < riccatiWTanHorizon (Real.sqrt (-μ / 2)) cmin)
    (hu : cmin ≤ u) (hv : cmin ≤ v) :
    0 < riccatiSplitWSubstep τ μ u ∧
      |riccatiSplitStep τ α μ u - riccatiSplitStep τ α μ v| ≤ |u - v| := by
  have hu_pos : 0 < u := lt_of_lt_of_le hcmin hu
  have hv_pos : 0 < v := lt_of_lt_of_le hcmin hv
  have hsub : 0 < riccatiSplitWSubstep τ μ u ∧
      |riccatiSplitWSubstep τ μ u - riccatiSplitWSubstep τ μ v| ≤ |u - v| := by
    rw [riccatiSplitWSubstep, riccatiSplitWSubstep]
    split_ifs with h1 h2
    · set b := Real.sqrt (-μ / 2)
      have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
      have hτ := hτ_tan h1
      have hhor : riccatiWTanHorizon b cmin ≤ riccatiWTanHorizon b u := by
        rw [riccatiWTanHorizon_def, riccatiWTanHorizon_def]; gcongr
      exact ⟨riccatiWTanSol_pos hb hu_pos hτ0 (lt_of_lt_of_le hτ hhor),
        riccatiWTanSol_lipschitz_init hb hcmin hτ0 hτ hu hv⟩
    · set b := Real.sqrt (μ / 2)
      have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
      exact ⟨riccatiWHypSol_pos hb hu_pos hτ0, riccatiWHypSol_lipschitz_init hb hτ0 hu_pos hv_pos⟩
    · have h1u : 1 ≤ 1 + 2 * u * τ := by nlinarith
      have h1v : 1 ≤ 1 + 2 * v * τ := by nlinarith
      have h1u_pos : 0 < 1 + 2 * u * τ := by linarith
      have h1v_pos : 0 < 1 + 2 * v * τ := by linarith
      refine ⟨riccatiWZeroSol_pos hu_pos hτ0, ?_⟩
      have hdiff : riccatiWZeroSol u τ - riccatiWZeroSol v τ =
          (u - v) / ((1 + 2 * u * τ) * (1 + 2 * v * τ)) := by
        rw [riccatiWZeroSol_def, riccatiWZeroSol_def]
        field_simp; ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos h1u_pos h1v_pos)]
      exact div_le_self (abs_nonneg _) (by nlinarith)
  refine ⟨hsub.1, ?_⟩
  have hdiff : riccatiSplitStep τ α μ u - riccatiSplitStep τ α μ v =
      Real.exp (-τ) * (riccatiSplitWSubstep τ μ u - riccatiSplitWSubstep τ μ v) := by
    rw [riccatiSplitStep, riccatiSplitStep]; ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (mul_le_mul hexp_le hsub.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem riccatiSplitWSubstep_deriv_and_bound {μ cmin B c τ : ℝ}
    (hcmin : 0 < cmin) (hc : c ∈ Icc cmin B)
    (hτ_tan : μ < 0 → τ ≤ riccatiWTanHorizon (Real.sqrt (-μ / 2)) (cmin / 2)) :
    ∀ ξ ∈ Icc 0 τ,
      HasDerivAt (fun s : ℝ ↦ riccatiSplitWSubstep s μ c)
        (-2 * (riccatiSplitWSubstep ξ μ c) ^ 2 + μ) ξ ∧
      |riccatiSplitWSubstep ξ μ c| ≤ max B (Real.sqrt (|μ| / 2)) := by
  intro ξ hξ
  have hξ0 : 0 ≤ ξ := hξ.1
  have hc_pos : 0 < c := lt_of_lt_of_le hcmin hc.1
  by_cases h1 : μ < 0
  · set b := Real.sqrt (-μ / 2)
    have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have hb2 : -2 * b ^ 2 = μ := by rw [Real.sq_sqrt (by linarith)]; ring
    have h_eq : ∀ s, riccatiSplitWSubstep s μ c = riccatiWTanSol b c s := fun s ↦ by
      simp [riccatiSplitWSubstep, h1, b]
    have hhor1 : riccatiWTanHorizon b (cmin / 2) < riccatiWTanHorizon b c := by
      rw [riccatiWTanHorizon_def, riccatiWTanHorizon_def]
      exact mul_lt_mul_of_pos_left (Real.arctan_strictMono
        (div_lt_div_of_pos_right (by linarith [hc.1]) hb)) (by positivity)
    have hξ_lt : ξ < riccatiWTanHorizon b c := lt_of_le_of_lt (le_trans hξ.2 (hτ_tan h1)) hhor1
    have hsol_pos := riccatiWTanSol_pos hb hc_pos hξ0 hξ_lt
    have h0_lt : 0 < Real.arctan (c / b) - 2 * b * ξ := by
      have hlt := hξ_lt
      rw [riccatiWTanHorizon_def] at hlt
      have := (mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * b)).mpr hlt
      have h_eq' : (1 / (2 * b)) * Real.arctan (c / b) * (2 * b) = Real.arctan (c / b) := by
        field_simp
      linarith
    have h2bξ : 0 ≤ 2 * b * ξ := by positivity
    have htan_le : Real.tan (Real.arctan (c / b) - 2 * b * ξ) ≤ Real.tan (Real.arctan (c / b)) :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.arctan_lt_pi_div_two (c / b)]⟩
        (Real.arctan_mem_Ioo _) (by linarith)
    have hsol_le : riccatiWTanSol b c ξ ≤ c := by
      rw [riccatiWTanSol_def]
      calc
        b * Real.tan (Real.arctan (c / b) - 2 * b * ξ)
            ≤ b * Real.tan (Real.arctan (c / b)) := mul_le_mul_of_nonneg_left htan_le hb.le
        _ = c := by rw [Real.tan_arctan, mul_div_cancel₀ _ hb.ne']
    refine ⟨?_, ?_⟩
    · convert hasDerivAt_riccatiWTanSol hb hc_pos hξ0 hξ_lt using 1
      · ext s; exact h_eq s
      · rw [h_eq ξ]; linarith
    · rw [h_eq ξ, abs_of_pos hsol_pos]
      exact le_trans (le_trans hsol_le hc.2) (le_max_left _ _)
  · by_cases h2 : 0 < μ
    · set b := Real.sqrt (μ / 2)
      have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
      have hb2 : 2 * b ^ 2 = μ := by rw [Real.sq_sqrt (by linarith)]; ring
      have h_eq : ∀ s, riccatiSplitWSubstep s μ c = riccatiWHypSol b c s := fun s ↦ by
        simp [riccatiSplitWSubstep, h1, h2, b]
      have hsol_pos := riccatiWHypSol_pos hb hc_pos hξ0
      have hexp_pos : 0 < Real.exp (-4 * b * ξ) := Real.exp_pos _
      have hexp_le : Real.exp (-4 * b * ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : 0 < (b + c) + Real.exp (-4 * b * ξ) * (b - c) := by
        rcases le_total c b with hcb | hbc
        · linarith [mul_nonneg hexp_pos.le (sub_nonneg.mpr hcb)]
        · have h1' : 1 * (b - c) ≤ Real.exp (-4 * b * ξ) * (b - c) :=
            mul_le_mul_of_nonpos_right hexp_le (sub_nonpos.mpr hbc)
          linarith
      have hsol_le : riccatiWHypSol b c ξ ≤ max b B := by
        rw [riccatiWHypSol_def, mul_div_assoc', div_le_iff₀ hden]
        set E := Real.exp (-4 * b * ξ)
        rcases le_total c b with hcb | hbc
        · have h2' : b * ((b + c) - E * (b - c)) ≤ b * ((b + c) + E * (b - c)) := by
            gcongr; linarith [mul_nonneg hexp_pos.le (sub_nonneg.mpr hcb)]
          exact le_trans h2' (mul_le_mul_of_nonneg_right (le_max_left _ _) hden.le)
        · have hid : c * ((b + c) + E * (b - c)) - b * ((b + c) - E * (b - c)) =
              (c - b) * (c + b) * (1 - E) := by ring
          have hpos : 0 ≤ (c - b) * (c + b) * (1 - E) :=
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hbc) (by linarith)) (by linarith)
          exact le_trans (by linarith)
            (mul_le_mul_of_nonneg_right (le_trans hc.2 (le_max_right _ _)) hden.le)
      refine ⟨?_, ?_⟩
      · convert hasDerivAt_riccatiWHypSol hb hc_pos hξ0 using 1
        · ext s; exact h_eq s
        · rw [h_eq ξ]; linarith
      · rw [h_eq ξ, abs_of_pos hsol_pos]
        have hb_le : b ≤ Real.sqrt (|μ| / 2) := Real.sqrt_le_sqrt (by gcongr; exact le_abs_self μ)
        exact le_trans hsol_le (max_le (le_trans hb_le (le_max_right _ _)) (le_max_left _ _))
    · have hμ0 : μ = 0 := by linarith
      have h_eq : ∀ s, riccatiSplitWSubstep s μ c = riccatiWZeroSol c s := fun s ↦ by
        simp [riccatiSplitWSubstep, h1, h2]
      have h1_ge : 1 ≤ 1 + 2 * c * ξ := by nlinarith
      have h1_pos : 0 < 1 + 2 * c * ξ := by linarith
      refine ⟨?_, ?_⟩
      · have hd := hasDerivAt_riccatiWZeroSol hc_pos hξ0
        refine hd.congr_of_eventuallyEq (.of_forall fun s ↦ h_eq s) |>.congr_deriv ?_
        rw [h_eq ξ, hμ0]
      · rw [h_eq ξ, riccatiWZeroSol_def, abs_div, abs_of_pos hc_pos, abs_of_pos h1_pos]
        exact le_trans (div_le_self hc_pos.le h1_ge) (le_trans hc.2 (le_max_left _ _))

private theorem riccatiSplitStep_local_error {α μ cmin B : ℝ} (hcmin : 0 < cmin) (hB : cmin ≤ B) :
    ∃ Mstep ≥ 0, ∀ {c τ : ℝ}, c ∈ Icc cmin B → 0 ≤ τ →
      (μ < 0 → τ ≤ riccatiWTanHorizon (Real.sqrt (-μ / 2)) (cmin / 2)) →
      |riccatiSplitStep τ α μ c - (c + τ * (-2 * c ^ 2 - c + (α / 2 + μ)))| ≤ Mstep * τ ^ 2 := by
  set Bw : ℝ := max B (Real.sqrt (|μ| / 2))
  have hB_nonneg : 0 ≤ B := le_trans hcmin.le hB
  have hBw_nonneg : 0 ≤ Bw := le_trans hB_nonneg (le_max_left _ _)
  set Mw : ℝ := 2 * Bw ^ 2 + |μ|
  set Mstep : ℝ := |α / 2| + Bw + 2 * Mw + 4 * Bw * Mw
  refine ⟨Mstep, by positivity, ?_⟩
  intro c τ hc hτ0 hτ_tan
  rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
  · simp
  · have hw_deriv := riccatiSplitWSubstep_deriv_and_bound hcmin hc hτ_tan
    set F : ℝ → ℝ := fun ξ ↦ riccatiSplitStep ξ α μ c
    set F' : ℝ → ℝ := fun ξ ↦
      Real.exp (-ξ) *
        (α / 2 - riccatiSplitWSubstep ξ μ c - 2 * (riccatiSplitWSubstep ξ μ c) ^ 2 + μ)
    set F'' : ℝ → ℝ := fun ξ ↦
      Real.exp (-ξ) * (-(α / 2 - riccatiSplitWSubstep ξ μ c -
        2 * (riccatiSplitWSubstep ξ μ c) ^ 2 + μ) +
        (-1 - 4 * riccatiSplitWSubstep ξ μ c) * (-2 * (riccatiSplitWSubstep ξ μ c) ^ 2 + μ))
    have hF_deriv : ∀ ξ ∈ Icc 0 τ, HasDerivAt F (F' ξ) ξ := by
      intro ξ hξ
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-ξ)) ξ := by
        simpa using (hasDerivAt_id ξ).neg.exp
      have h1 := ((hasDerivAt_id ξ).neg.exp.const_sub 1).mul_const (α / 2)
      have h2 := hexp.mul (hw_deriv ξ hξ).1
      refine ((h1.add h2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp [F']; ring
    have hF'_deriv : ∀ ξ ∈ Icc 0 τ, HasDerivAt F' (F'' ξ) ξ := by
      intro ξ hξ
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-ξ)) ξ := by
        simpa using (hasDerivAt_id ξ).neg.exp
      have hw := (hw_deriv ξ hξ).1
      have hpoly : HasDerivAt
          (fun s : ℝ ↦
            α / 2 - riccatiSplitWSubstep s μ c - 2 * (riccatiSplitWSubstep s μ c) ^ 2 + μ)
          ((-1 - 4 * riccatiSplitWSubstep ξ μ c) * (-2 * (riccatiSplitWSubstep ξ μ c) ^ 2 + μ)) ξ :=
        (((hw.const_sub (α / 2)).sub ((hw.pow 2).const_mul 2)).add_const μ).congr_deriv
          (by ring)
      refine (hexp.mul hpoly).congr_deriv ?_
      dsimp [F'']; ring
    have hF''_bound : ∀ ξ ∈ Icc 0 τ, |F'' ξ| ≤ Mstep := by
      intro ξ hξ
      have hexp_le : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hξ.1])
      have hwB := (hw_deriv ξ hξ).2
      set u := riccatiSplitWSubstep ξ μ c
      have hu'_le : |-2 * u ^ 2 + μ| ≤ Mw := by
        have h1 : |-2 * u ^ 2| = 2 * |u| ^ 2 := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow u 2]
        have h2 : |u| ^ 2 ≤ Bw ^ 2 := by gcongr
        linarith [abs_add_le (-2 * u ^ 2) μ]
      have hp1_le : |α / 2 - u - 2 * u ^ 2 + μ| ≤ |α / 2| + Bw + Mw := by
        have h_eq : α / 2 - u - 2 * u ^ 2 + μ = (α / 2 - u) + (-2 * u ^ 2 + μ) := by ring
        rw [h_eq]
        linarith [abs_add_le (α / 2 - u) (-2 * u ^ 2 + μ), abs_sub (α / 2) u]
      have hp2_le : |-1 - 4 * u| ≤ 1 + 4 * Bw := by
        have h1 : |4 * u| = 4 * |u| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [abs_sub (-1 : ℝ) (4 * u), abs_neg (1 : ℝ), (abs_one : |(1 : ℝ)| = 1)]
      dsimp [F'']
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h_in : |-(α / 2 - u - 2 * u ^ 2 + μ) + (-1 - 4 * u) * (-2 * u ^ 2 + μ)| ≤ Mstep := by
        have h1 : |-(α / 2 - u - 2 * u ^ 2 + μ)| ≤ |α / 2| + Bw + Mw := by rwa [abs_neg]
        have h2 : |(-1 - 4 * u) * (-2 * u ^ 2 + μ)| ≤ (1 + 4 * Bw) * Mw := by
          rw [abs_mul]; exact mul_le_mul hp2_le hu'_le (abs_nonneg _) (by positivity)
        have h3 := abs_add_le (-(α / 2 - u - 2 * u ^ 2 + μ)) ((-1 - 4 * u) * (-2 * u ^ 2 + μ))
        dsimp [Mstep]; linarith
      exact (mul_le_mul hexp_le h_in (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hmvt := second_deriv_mvt_bound hF_deriv hF'_deriv (by positivity) hF''_bound
      (left_mem_Icc.mpr hτ_pos.le) hτ_pos.le (by simpa using right_mem_Icc.mpr hτ_pos.le)
    have hF0 : F 0 = c := riccatiSplitStep_zero_left α μ c
    have hF'0 : F' 0 = -2 * c ^ 2 - c + (α / 2 + μ) := by
      simp only [F', neg_zero, Real.exp_zero, one_mul, riccatiSplitWSubstep_zero_left]
      ring
    have hsub : riccatiSplitStep τ α μ c - (c + τ * (-2 * c ^ 2 - c + (α / 2 + μ))) =
        F (0 + τ) - F 0 - τ * F' 0 := by
      rw [hF0, hF'0]; simp only [F, zero_add]; ring
    rw [hsub]
    exact hmvt

private theorem compact_pos_bounds {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_pos : ∀ s ∈ Icc 0 T, 0 < f s) :
    ∃ cmin > 0, ∃ cmax : ℝ, ∀ s ∈ Icc 0 T, cmin ≤ f s ∧ f s ≤ cmax := by
  have hne : (Icc 0 T).Nonempty := ⟨0, left_mem_Icc.mpr hT⟩
  obtain ⟨smin, hsmin_mem, hsmin⟩ := isCompact_Icc.exists_isMinOn hne hf_cont
  obtain ⟨smax, _, hsmax⟩ := isCompact_Icc.exists_isMaxOn hne hf_cont
  exact ⟨f smin, hf_pos smin hsmin_mem, f smax, fun s hs ↦ ⟨hsmin hs, hsmax hs⟩⟩

private theorem riccatiSplitIter_approx {α μ c₀ t : ℝ} (hα : 0 < α) (hc₀ : 0 < c₀) (ht0 : 0 ≤ t)
    (hη : μ < 0 → -μ / 2 < α / 4) :
    (∀ᶠ N : ℕ in atTop, ∀ k < N,
      0 < riccatiSplitIter (t / (N : ℝ)) α μ c₀ k ∧
      0 < riccatiSplitWSubstep (t / (N : ℝ)) μ (riccatiSplitIter (t / (N : ℝ)) α μ c₀ k)) ∧
    Tendsto (fun N : ℕ ↦ riccatiSplitIter (t / (N : ℝ)) α μ c₀ N) atTop
      (𝓝 (riccatiSplitSol (α / 2 + μ) c₀ t)) := by
  have hr : 0 < α / 2 + μ := by
    by_cases hlt : μ < 0
    · linarith [hη hlt]
    · linarith
  set r : ℝ := α / 2 + μ
  set m : ℝ := riccatiSplitMParam r
  have hm : 1 / 4 < m := quarter_lt_riccatiSplitMParam hr
  have hm_pos : 0 < m := by linarith
  have hc1_pos : 0 < c₀ + 1 / 4 := by linarith
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [zero_div, riccatiSplitIter_zero_left, riccatiSplitWSubstep_zero_left]
    refine ⟨Eventually.of_forall fun _ _ _ ↦ ⟨hc₀, hc₀⟩, ?_⟩
    rw [riccatiSplitSol_zero (by linarith)]
    exact tendsto_const_nhds
  · set y : ℝ → ℝ := fun s ↦ riccatiSplitSol r c₀ s
    set y' : ℝ → ℝ := fun s ↦ -2 * (y s) ^ 2 - y s + r
    set y'' : ℝ → ℝ := fun s ↦ (-4 * y s - 1) * y' s
    have hy_deriv : ∀ s ∈ Icc 0 t, HasDerivAt y (y' s) s := fun s hs ↦
      hasDerivAt_riccatiSplitSol hc₀ hr hs.1
    have hy_cont : ContinuousOn y (Icc 0 t) := fun s hs ↦
      (hy_deriv s hs).continuousAt.continuousWithinAt
    have hy_pos : ∀ s ∈ Icc 0 t, 0 < y s := fun s hs ↦
      riccatiSplitSol_pos hc₀ hr hs.1
    obtain ⟨cmin, hcmin_pos, B, hc_bounds⟩ := compact_pos_bounds ht_pos.le hy_cont hy_pos
    have h0_mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht_pos.le⟩
    have hB_ge : cmin ≤ B := le_trans (hc_bounds 0 h0_mem).1 (hc_bounds 0 h0_mem).2
    have hB_nn : 0 ≤ B := le_trans hcmin_pos.le hB_ge
    have hy'_deriv : ∀ s ∈ Icc 0 t, HasDerivAt y' (y'' s) s := by
      intro s hs
      have hd := (((hy_deriv s hs).pow 2).const_mul (-2)).sub (hy_deriv s hs)
      convert hd.add_const r using 1
      dsimp [y'', y']; ring
    set My : ℝ := (4 * B + 1) * (2 * B ^ 2 + B + |r|)
    have hy''_bound : ∀ s ∈ Icc 0 t, |y'' s| ≤ My := by
      intro s hs
      have hys_pos := hy_pos s hs
      have hys_le := (hc_bounds s hs).2
      have h1 : |-4 * y s - 1| ≤ 4 * B + 1 := by
        have h_eq : -4 * y s - 1 = -(4 * y s + 1) := by ring
        rw [h_eq, abs_neg, abs_of_pos (by linarith)]; linarith
      have h2 : |y' s| ≤ 2 * B ^ 2 + B + |r| := by
        dsimp [y']
        have ha1 : |-2 * (y s) ^ 2| = 2 * (y s) ^ 2 := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (sq_pos_of_pos hys_pos)]
        have ha2 : (y s) ^ 2 ≤ B ^ 2 := by gcongr
        linarith [abs_add_le (-2 * (y s) ^ 2 - y s) r,
          abs_sub (-2 * (y s) ^ 2) (y s), abs_of_pos hys_pos]
      dsimp [y'']; rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    obtain ⟨Mstep, hMstep_nonneg, hstep_err⟩ := riccatiSplitStep_local_error hcmin_pos hB_ge
    set τ₀ : ℝ := if μ < 0 then riccatiWTanHorizon (Real.sqrt (-μ / 2)) (cmin / 2) else 1
    have hτ₀_pos : 0 < τ₀ := by
      dsimp [τ₀]
      split_ifs with hlt
      · exact riccatiWTanHorizon_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
      · exact zero_lt_one
    have hτ_tan : ∀ {τ : ℝ}, τ < τ₀ → μ < 0 →
        τ < riccatiWTanHorizon (Real.sqrt (-μ / 2)) (cmin / 2) := fun hτ hlt ↦ by
      simpa [τ₀, hlt] using hτ
    have hnonexp : ∀ {τ u v : ℝ}, 0 ≤ τ → τ < τ₀ → cmin / 2 ≤ u → cmin / 2 ≤ v →
        |riccatiSplitStep τ α μ u - riccatiSplitStep τ α μ v| ≤ |u - v| :=
      fun hτ0 hτ_lt hu hv ↦
        (riccatiSplit_substep_and_step_props hτ0 (by positivity) (hτ_tan hτ_lt) hu hv).2
    have hloc_step : ∀ {s τ : ℝ}, s ∈ Icc 0 t → 0 ≤ τ → τ < τ₀ →
        |riccatiSplitStep τ α μ (y s) - (y s + τ * y' s)| ≤ Mstep * τ ^ 2 :=
      fun hs hτ0 hτ_lt ↦
        hstep_err (hc_bounds _ hs) hτ0 (fun hlt ↦ (hτ_tan hτ_lt hlt).le)
    have hy0 : y 0 = c₀ := riccatiSplitSol_zero (by linarith) c₀
    obtain ⟨h_ev, h_lim⟩ := discrete_ode_approx ht_pos hτ₀_pos hcmin_pos
      (by positivity) hMstep_nonneg hy0 hy_deriv hy'_deriv hy''_bound hc_bounds hnonexp hloc_step
    refine ⟨?_, ?_⟩
    · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_ev
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (t / τ₀)
      refine eventually_atTop.mpr ⟨max N₀ N₁, fun N hN k hk ↦ ?_⟩
      have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
      have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
      have hN_gt : t / τ₀ < (N : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN1)
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN_gt
      have hτ_lt : t / (N : ℝ) < τ₀ := by
        rw [div_lt_iff₀ hN_pos]
        have h := (div_lt_iff₀ hτ₀_pos).mp hN_gt
        linarith
      have hiter_ge : cmin / 2 ≤ riccatiSplitIter (t / (N : ℝ)) α μ c₀ k := by
        rw [riccatiSplitIter_eq_rec]; exact hN₀ N hN0 k hk.le
      have hsub_pos := (riccatiSplit_substep_and_step_props (α := α) (by positivity) (by positivity)
        (hτ_tan hτ_lt) hiter_ge hiter_ge).1
      exact ⟨lt_of_lt_of_le (by positivity) hiter_ge, hsub_pos⟩
    · refine (Filter.tendsto_congr fun N ↦ ?_).mp h_lim
      exact (riccatiSplitIter_eq_rec (t / (N : ℝ)) α μ c₀ N).symm

/-- Eventual strict positivity of every substep of the sequential Lie--Trotter Riccati splitting
for all sufficiently large $N$ whenever $\mu < 0 \implies -\mu / 2 < \alpha / 4$. -/
theorem eventually_riccatiSplitIter_pos {α μ c₀ t : ℝ} (hα : 0 < α) (hc₀ : 0 < c₀)
    (ht : 0 ≤ t) (hη : μ < 0 → -μ / 2 < α / 4) :
    ∀ᶠ N : ℕ in atTop, ∀ k < N,
      0 < riccatiSplitIter (t / (N : ℝ)) α μ c₀ k ∧
      0 < riccatiSplitWSubstep (t / (N : ℝ)) μ (riccatiSplitIter (t / (N : ℝ)) α μ c₀ k) :=
  (riccatiSplitIter_approx hα hc₀ ht hη).1

/-- Convergence of the $N$-step sequential Lie--Trotter Riccati splitting with step size $t / N$
to the continuous damped Riccati solution `ODE.riccatiSplitSol (α / 2 + μ) c₀ t`. -/
theorem tendsto_riccatiSplitIter {α μ c₀ t : ℝ} (hα : 0 < α) (hc₀ : 0 < c₀)
    (ht : 0 ≤ t) (hη : μ < 0 → -μ / 2 < α / 4) :
    Tendsto (fun N : ℕ ↦ riccatiSplitIter (t / (N : ℝ)) α μ c₀ N)
      atTop (𝓝 (riccatiSplitSol (α / 2 + μ) c₀ t)) :=
  (riccatiSplitIter_approx hα hc₀ ht hη).2

end ODE

end

end
