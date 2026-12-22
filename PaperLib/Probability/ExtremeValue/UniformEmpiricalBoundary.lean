module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.ExtremeValue.JaeschkeSupremum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Boundary Negligibility of the Standardized Uniform Empirical Process

This module proves finite-grid exponential Doob maximal inequalities and continuous-time Bennett
and sub-Gaussian tail bounds for the standardized empirical martingale process
$$M_n(x, t) = \frac{N_n(x, t) - n t}{1 - t} \qquad (t \in [0, 1)),$$
together with a factorial small-mean binomial tail bound, a deterministic reflection bound
between the right boundary $[1 - \delta, 1)$ and the left boundary $(0, \delta]$, and asymptotic
negligibility of the standardized uniform empirical process $W_n(x, t)$ on
$(0, \delta_n] \cup [1 - \delta_n, 1)$ for $\delta_n = (\log n)^4 / n$ at threshold
$\lambda_n = \sqrt{\frac{3}{2} \log \log n}$, all under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.empiricalMartingale`: the empirical martingale process
  $M_n(x, t) = (N_n(x, t) - n t) / (1 - t)$.

## Main results

* `PaperLib.ProbabilityTheory.exp_mul_measureReal_exists_empiricalMartingale_ge`: finite-grid
  exponential maximal inequality for $M_n(X, \cdot)$ on i.i.d. $\mathrm{Uniform}(0, 1)$ samples.
* `PaperLib.ProbabilityTheory.mgf_empiricalMartingale_le`: moment generating function bound
  $\mathbb{E}[\exp(\tau(1 - p) M_n(X, p))] \le \exp(n p (e^\tau - 1 - \tau))$.
* `PaperLib.ProbabilityTheory.measureReal_sup_empiricalMartingale_upper_le`,
  `PaperLib.ProbabilityTheory.measureReal_sup_empiricalMartingale_lower_le`: continuous-time
  Bennett upper and sub-Gaussian lower maximal bounds over $[0, p]$.
* `PaperLib.ProbabilityTheory.measureReal_count_ge_le_div_factorial`: factorial upper tail bound
  $P(k \le N_n(X, p)) \le (n p)^k / k!$.
* `PaperLib.ProbabilityTheory.stdUniformEmpiricalSup_right_le_left_reflect`: deterministic
  reflection reduction from $[1 - \delta, 1)$ to $(0, \delta]$.
* `PaperLib.ProbabilityTheory.tendsto_measureReal_stdUniformEmpiricalSup_boundary`: asymptotic
  negligibility of the standardized uniform empirical process on
  $(0, (\log n)^4 / n] \cup [1 - (\log n)^4 / n, 1)$ at threshold
  $\sqrt{\frac{3}{2} \log \log n}$.

## References

* D. Jaeschke, *The asymptotic distribution of the supremum of the standardized empirical
  distribution function on subintervals*, Ann. Statist. **7** (1979), no. 1, 108–115.
* G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*,
  Wiley Series in Probability and Mathematical Statistics, John Wiley & Sons, New York, 1986,
  Chapters 10 and 16.
* Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical
  process*, arXiv:2512.17674 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Empirical martingale definition and basic properties -/

/-- The standardized empirical martingale process
$M_n(x, t) = (N_n(x, t) - n t) / (1 - t)$ for $x \in \mathbb{R}^n$ and $t \in \mathbb{R}$. -/
def empiricalMartingale (n : ℕ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - (n : ℝ) * t) / (1 - t)

/-- At `n = 0`, `empiricalMartingale 0 x t = 0`. -/
@[simp]
theorem empiricalMartingale_zero (x : Fin 0 → ℝ) (t : ℝ) :
    empiricalMartingale 0 x t = 0 := by
  simp [empiricalMartingale]

/-- Multiplying `empiricalMartingale n x t` by `1 - t` recovers the centered empirical count
when `t ≠ 1`. -/
theorem one_sub_mul_empiricalMartingale {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : t ≠ 1) :
    (1 - t) * empiricalMartingale n x t =
      (∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - (n : ℝ) * t := by
  unfold empiricalMartingale
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp [h1]

/-- Measurability of `x ↦ empiricalMartingale n x t` for every `t : ℝ`. -/
@[fun_prop]
theorem measurable_empiricalMartingale (n : ℕ) (t : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ empiricalMartingale n x t) := by
  unfold empiricalMartingale
  refine ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).sub measurable_const).div_const _
  exact Measurable.ite (measurableSet_Iic.preimage (measurable_pi_apply i))
    measurable_const measurable_const

/-- Right-continuity of `t ↦ empiricalMartingale n x t` at every `t < 1`. -/
theorem continuousWithinAt_empiricalMartingale_Ici {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : t < 1) :
    ContinuousWithinAt (empiricalMartingale n x) (Set.Ici t) t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : empiricalMartingale 0 x = fun _ ↦ 0 := funext (empiricalMartingale_zero x)
    rw [h0]
    exact continuousWithinAt_const
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsum_eq : (fun u : ℝ ↦ ∑ i : Fin n, if x i ≤ u then (1 : ℝ) else 0) =
        fun u ↦ (n : ℝ) * empiricalCdfOfFintype x u := by
      ext u
      rw [empiricalCdfOfFintype_apply, Fintype.card_fin, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Set.indicator_apply]
    have hsum : ContinuousWithinAt
        (fun u : ℝ ↦ ∑ i : Fin n, if x i ≤ u then (1 : ℝ) else 0) (Set.Ici t) t := by
      rw [hsum_eq]
      exact continuousWithinAt_const.mul (continuousWithinAt_empiricalCdfOfFintype_Ici x t)
    have hnum : ContinuousWithinAt
        (fun u : ℝ ↦ (∑ i : Fin n, if x i ≤ u then (1 : ℝ) else 0) - (n : ℝ) * u)
        (Set.Ici t) t :=
      hsum.sub (continuousWithinAt_const.mul continuousWithinAt_id)
    have hden : ContinuousWithinAt (fun u : ℝ ↦ 1 - u) (Set.Ici t) t :=
      continuousWithinAt_const.sub continuousWithinAt_id
    exact hnum.div hden (sub_ne_zero.mpr ht.ne')

/-! ### 2. Private uniform-measure and product-measure utilities -/

private lemma uniformMeasure_zero_one_Iic {t : ℝ} (ht1 : t ≤ 1) :
    uniformMeasure 0 1 (Set.Iic t) = ENNReal.ofReal t := by
  have hset : Set.Iic t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 t := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, le_trans h2 ht1⟩⟩
  rw [uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, hset,
    Real.volume_Ioc, sub_zero]

private lemma uniformMeasure_zero_one_Ioi {t : ℝ} (ht0 : 0 ≤ t) :
    uniformMeasure 0 1 (Set.Ioi t) = ENNReal.ofReal (1 - t) := by
  have hset : Set.Ioi t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc t 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_lt ht0 h1, h2⟩⟩
  rw [uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, hset, Real.volume_Ioc]

private lemma uniformMeasure_zero_one_Ioc {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    uniformMeasure 0 1 (Set.Ioc a b) = ENNReal.ofReal (b - a) := by
  have hset : Set.Ioc a b ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc a b :=
    Set.inter_eq_left.mpr fun _ hu ↦ ⟨lt_of_le_of_lt ha0 hu.1, le_trans hu.2 hb1⟩
  rw [uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, hset, Real.volume_Ioc]

private lemma integrable_exp_mul_empiricalMartingale {n : ℕ} (θ t : ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ Real.exp (θ * empiricalMartingale n x t))
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := by
  refine Integrable.of_bound
    ((measurable_const.mul (measurable_empiricalMartingale n t)).exp.aestronglyMeasurable)
    (Real.exp (|θ| * (((n : ℝ) + (n : ℝ) * |t|) / |1 - t|)))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]; gcongr
  unfold empiricalMartingale; rw [abs_div]; gcongr
  calc |(∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - (n : ℝ) * t|
      ≤ |∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0| + |(n : ℝ) * t| := abs_sub _ _
    _ ≤ (∑ i : Fin n, |(if x i ≤ t then (1 : ℝ) else 0)|) + (n : ℝ) * |t| := by
        gcongr
        · exact Finset.abs_sum_le_sum_abs _ _
        · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    _ ≤ (∑ _i : Fin n, (1 : ℝ)) + (n : ℝ) * |t| := by gcongr with i; split_ifs <;> norm_num
    _ = (n : ℝ) + (n : ℝ) * |t| := by simp

private lemma integral_exp_step_indicator_Ioi {tk tm a : ℝ} (htk0 : 0 ≤ tk) (htkm : tk ≤ tm)
    (htm1 : tm ≤ 1) :
    ∫ u : ℝ, (if tk < u then Real.exp (if u ≤ tm then a else 0) else 0) ∂(uniformMeasure 0 1) =
      (tm - tk) * Real.exp a + (1 - tm) := by
  have hfun : (fun u : ℝ ↦ if tk < u then Real.exp (if u ≤ tm then a else 0) else 0) =
      fun u ↦ (Set.Ioc tk tm).indicator (fun _ ↦ Real.exp a) u +
        (Set.Ioi tm).indicator (fun _ ↦ (1 : ℝ)) u := by
    ext u; simp only [Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioi]
    by_cases h1 : tk < u
    · by_cases h2 : u ≤ tm <;> simp [h1, h2, not_lt.mpr, not_le.mp]
    · simp [h1, show ¬ tm < u from fun h ↦ h1 (lt_of_le_of_lt htkm h)]
  rw [hfun, integral_add ((integrable_const _).indicator measurableSet_Ioc)
      ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, Measure.real_def,
    Measure.real_def, uniformMeasure_zero_one_Ioc htk0 htm1,
    uniformMeasure_zero_one_Ioi (le_trans htk0 htkm),
    ENNReal.toReal_ofReal (sub_nonneg.mpr htkm), ENNReal.toReal_ofReal (sub_nonneg.mpr htm1)]

private lemma exp_convex_step_ge {q a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.exp (q * a) ≤ q * Real.exp a + (1 - q) := by
  have h1 : 1 + (1 - q) * a ≤ Real.exp ((1 - q) * a) := by
    linarith [Real.add_one_le_exp ((1 - q) * a)]
  have h2 : 1 + (-q * a) ≤ Real.exp (-q * a) := by linarith [Real.add_one_le_exp (-q * a)]
  have h3 : 1 ≤ q * Real.exp ((1 - q) * a) + (1 - q) * Real.exp (-q * a) := by nlinarith
  have hEq : Real.exp (q * a) * (q * Real.exp ((1 - q) * a) + (1 - q) * Real.exp (-q * a)) =
      q * Real.exp a + (1 - q) := by
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (q * a)) q, mul_assoc, ← Real.exp_add,
      ← mul_assoc, mul_comm (Real.exp (q * a)) (1 - q), mul_assoc, ← Real.exp_add,
      show q * a + (1 - q) * a = a by ring, show q * a + -q * a = 0 by ring, Real.exp_zero,
      mul_one]
  nlinarith [Real.exp_pos (q * a)]

/-! ### 3. Finite-grid exponential maximal inequality -/

private lemma exp_mul_measureReal_exists_empiricalMartingale_ge_pi
    {n m : ℕ} {t : Fin (m + 1) → ℝ} (ht_mono : Monotone t) (ht0 : ∀ j, 0 ≤ t j)
    (ht1 : t (Fin.last m) < 1) (θ c : ℝ) :
    Real.exp c * (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∃ j : Fin (m + 1), c ≤ θ * empiricalMartingale n x (t j)} ≤
      ∫ x : Fin n → ℝ, Real.exp (θ * empiricalMartingale n x (t (Fin.last m)))
        ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  let E : Set (Fin n → ℝ) := {x | ∃ j : Fin (m + 1), c ≤ θ * empiricalMartingale n x (t j)}
  let Ek : Fin (m + 1) → Set (Fin n → ℝ) := fun k ↦
    {x | (∀ j : Fin (m + 1), j < k → θ * empiricalMartingale n x (t j) < c) ∧
      c ≤ θ * empiricalMartingale n x (t k)}
  have hEk_meas : ∀ k : Fin (m + 1), MeasurableSet (Ek k) := fun k ↦ by
    have h1 : MeasurableSet
        {x : Fin n → ℝ | ∀ j : Fin (m + 1), j < k → θ * empiricalMartingale n x (t j) < c} := by
      rw [show {x : Fin n → ℝ | ∀ j : Fin (m + 1), j < k → θ * empiricalMartingale n x (t j) < c} =
        ⋂ j : {j : Fin (m + 1) // j < k},
          {x : Fin n → ℝ | θ * empiricalMartingale n x (t j.val) < c} by ext x; simp]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_lt (measurable_const.mul (measurable_empiricalMartingale n (t j.val)))
          measurable_const
    exact h1.inter (measurableSet_le measurable_const
      (measurable_const.mul (measurable_empiricalMartingale n (t k))))
  have hEk_disj : Pairwise (Function.onFun Disjoint Ek) := fun k₁ k₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt.mpr hx₁.2 (hx₂.1 k₁ hlt)
    · exact not_lt.mpr hx₂.2 (hx₁.1 k₂ hgt)
  have hE_eq : E = ⋃ k ∈ (Finset.univ : Finset (Fin (m + 1))), Ek k := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, E, Ek, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
    classical
    let S := Finset.univ.filter fun i : Fin (m + 1) ↦ c ≤ θ * empiricalMartingale n x (t i)
    have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    refine ⟨S.min' hSne, fun i hi ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2⟩
    by_contra hge; push Not at hge
    exact not_le.mpr hi (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩))
  have hstep : ∀ k : Fin (m + 1),
      Real.exp c * μ.real (Ek k) ≤
        ∫ x in Ek k, Real.exp (θ * empiricalMartingale n x (t (Fin.last m))) ∂μ := by
    intro k
    have htk0 : 0 ≤ t k := ht0 k
    have htkm : t k ≤ t (Fin.last m) := ht_mono (Fin.le_last k)
    have htk1 : t k < 1 := lt_of_le_of_lt htkm ht1
    let AS : Finset (Fin n) → Set (Fin n → ℝ) := fun S ↦
      {x | (∀ i ∈ S, x i ≤ t k) ∧ (∀ i ∉ S, t k < x i)}
    have hAS_meas : ∀ S : Finset (Fin n), MeasurableSet (AS S) := fun S ↦
      ((show {x : Fin n → ℝ | ∀ i ∈ S, x i ≤ t k} =
          ⋂ i ∈ S, {x : Fin n → ℝ | x i ≤ t k} by ext x; simp) ▸
        MeasurableSet.biInter S.countable_toSet fun i _ ↦
          measurableSet_le (measurable_pi_apply i) measurable_const).inter
      ((show {x : Fin n → ℝ | ∀ i ∉ S, t k < x i} =
          ⋂ i ∈ Sᶜ, {x : Fin n → ℝ | t k < x i} by ext x; simp) ▸
        MeasurableSet.biInter Sᶜ.countable_toSet fun i _ ↦
          measurableSet_lt measurable_const (measurable_pi_apply i))
    have hAS_disj : Pairwise (Function.onFun Disjoint AS) := fun S₁ S₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
      exact ⟨fun hi ↦ by by_contra h; exact not_lt.mpr (hx₁.1 i hi) (hx₂.2 i h),
        fun hi ↦ by by_contra h; exact not_lt.mpr (hx₂.1 i hi) (hx₁.2 i h)⟩
    have hEk_part : Ek k = ⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))), (Ek k ∩ AS S) := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      classical
      exact ⟨Finset.univ.filter fun i ↦ x i ≤ t k, hx, fun _ hi ↦ (Finset.mem_filter.mp hi).2,
        fun i hi ↦ lt_of_not_ge fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
    have hsub : ∀ S : Finset (Fin n),
        Real.exp c * μ.real (Ek k ∩ AS S) ≤
          ∫ x in Ek k ∩ AS S, Real.exp (θ * empiricalMartingale n x (t (Fin.last m))) ∂μ := by
      intro S
      by_cases hne : (Ek k ∩ AS S).Nonempty
      · rcases hne with ⟨x0, hx0E, hx0A⟩
        have hc_le : c ≤ θ * (((S.card : ℝ) - (n : ℝ) * t k) / (1 - t k)) := by
          have hcount : (∑ i : Fin n, if x0 i ≤ t k then (1 : ℝ) else 0) = (S.card : ℝ) := by
            have hcond : ∀ i : Fin n, (if x0 i ≤ t k then (1 : ℝ) else 0) =
                if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
              by_cases hi : i ∈ S
              · simp [hi, hx0A.1 i hi]
              · simp [hi, not_le.mpr (hx0A.2 i hi)]
            simp [hcond]
          simpa only [empiricalMartingale, hcount] using hx0E.2
        let p : Fin n → Prop := fun i ↦ i ∈ S
        let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p
        have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ uniformMeasure 0 1) p
        let pad : (Subtype p → ℝ) → (Fin n → ℝ) := fun y i ↦ if hi : p i then y ⟨i, hi⟩ else t k + 1
        let BS : Set (Subtype p → ℝ) := {y | pad y ∈ Ek k ∧ ∀ i : Subtype p, y i ≤ t k}
        have hBS_meas : MeasurableSet BS := by
          have hpad_meas : Measurable pad := measurable_pi_iff.mpr fun i ↦ by
            by_cases hi : p i
            · simp only [pad, dite_eq_left hi]; exact measurable_pi_apply (⟨i, hi⟩ : Subtype p)
            · simp only [pad, dite_eq_right hi]; exact measurable_const
          have h2 : MeasurableSet {y : Subtype p → ℝ | ∀ i, y i ≤ t k} := by
            rw [show {y : Subtype p → ℝ | ∀ i, y i ≤ t k} =
              ⋂ i : Subtype p, {y | y i ≤ t k} by ext y; simp]
            exact MeasurableSet.iInter fun i ↦
              measurableSet_le (measurable_pi_apply i) measurable_const
          exact ((hEk_meas k).preimage hpad_meas).inter h2
        have hmem_iff : ∀ x : Fin n → ℝ,
            x ∈ Ek k ∩ AS S ↔ (e x).1 ∈ BS ∧ ∀ i : {i : Fin n // ¬ p i}, t k < (e x).2 i := by
          intro x
          have hpad_eq : ∀ (j : Fin (m + 1)), j ≤ k → (∀ i : {i : Fin n // ¬ p i}, t k < x i.val) →
              empiricalMartingale n x (t j) = empiricalMartingale n (pad (e x).1) (t j) := by
            intro j hjk hgt; unfold empiricalMartingale; congr 2
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : p i
            · simp [pad, dite_eq_left hi, e, MeasurableEquiv.piEquivPiSubtypeProd]
            · have h1 : ¬ x i ≤ t j := not_le.mpr (lt_of_le_of_lt (ht_mono hjk) (hgt ⟨i, hi⟩))
              have h2 : ¬ pad (e x).1 i ≤ t j := by
                have := ht_mono hjk; simp only [pad, dite_eq_right hi]; linarith
              simp [h1, h2]
          refine ⟨fun ⟨hxE, hxA1, hxA2⟩ ↦ ?_, fun ⟨⟨hpadE, hle⟩, hgt⟩ ↦ ?_⟩
          · have hgt : ∀ i : {i : Fin n // ¬ p i}, t k < x i.val := fun i ↦ hxA2 i.val i.property
            exact ⟨⟨⟨fun j hjk ↦ by rw [← hpad_eq j hjk.le hgt]; exact hxE.1 j hjk,
              by rw [← hpad_eq k le_rfl hgt]; exact hxE.2⟩, fun i ↦ hxA1 i.val i.property⟩, hgt⟩
          · exact ⟨⟨fun j hjk ↦ by rw [hpad_eq j hjk.le hgt]; exact hpadE.1 j hjk,
              by rw [hpad_eq k le_rfl hgt]; exact hpadE.2⟩,
              fun i hi ↦ hle ⟨i, hi⟩, fun i hi ↦ hgt ⟨i, hi⟩⟩
        have hSc_set : {z : {i : Fin n // ¬ p i} → ℝ | ∀ i, t k < z i} =
            Set.univ.pi (fun _ : {i : Fin n // ¬ p i} ↦ Set.Ioi (t k)) := by ext z; simp
        have hSc_meas : MeasurableSet {z : {i : Fin n // ¬ p i} → ℝ | ∀ i, t k < z i} :=
          hSc_set ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
        let μS : Measure (Subtype p → ℝ) := Measure.pi fun _ : Subtype p ↦ uniformMeasure 0 1
        have hmeas_eq : μ.real (Ek k ∩ AS S) =
            μS.real BS * (1 - t k) ^ Fintype.card {i : Fin n // ¬ p i} := by
          rw [show Ek k ∩ AS S = e ⁻¹' (BS ×ˢ {z : {i : Fin n // ¬ p i} → ℝ | ∀ i, t k < z i}) by
              ext x; exact hmem_iff x,
            hmp.measureReal_preimage (hBS_meas.prod hSc_meas).nullMeasurableSet,
            Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
            hSc_set, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
            uniformMeasure_zero_one_Ioi htk0, ← ENNReal.ofReal_pow (sub_nonneg.mpr htk1.le),
            ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr htk1.le) _)]
          congr 2; dsimp only [μS]; convert rfl
        let a : ℝ := θ / (1 - t (Fin.last m))
        let pref : ℝ := Real.exp (θ * (((S.card : ℝ) - (n : ℝ) * t (Fin.last m)) /
            (1 - t (Fin.last m))))
        let g : ({i : Fin n // ¬ p i} → ℝ) → ℝ := fun z ↦ ∏ i : {i : Fin n // ¬ p i},
          if t k < z i then Real.exp (if z i ≤ t (Fin.last m) then a else 0) else 0
        have hint_eq :
            ∫ x in Ek k ∩ AS S, Real.exp (θ * empiricalMartingale n x (t (Fin.last m))) ∂μ =
              (pref * μS.real BS) *
                ∫ z, g z ∂(Measure.pi fun _ : {i : Fin n // ¬ p i} ↦ uniformMeasure 0 1) := by
          rw [← integral_indicator ((hEk_meas k).inter (hAS_meas S))]
          let Fprod : (Subtype p → ℝ) × ({i : Fin n // ¬ p i} → ℝ) → ℝ :=
            fun z ↦ (pref * BS.indicator (1 : (Subtype p → ℝ) → ℝ) z.1) * g z.2
          have hpoint : ∀ x : Fin n → ℝ, (Ek k ∩ AS S).indicator
              (fun x ↦ Real.exp (θ * empiricalMartingale n x (t (Fin.last m)))) x =
                Fprod (e x) := by
            intro x; dsimp only [Fprod]
            by_cases hx : x ∈ Ek k ∩ AS S
            · have hpair := (hmem_iff x).mp hx
              rw [Set.indicator_of_mem hx, Set.indicator_of_mem hpair.1, Pi.one_apply, mul_one]
              have hcount_tm : (∑ i : Fin n, if x i ≤ t (Fin.last m) then (1 : ℝ) else 0) =
                  (S.card : ℝ) + ∑ i : {i : Fin n // ¬ p i},
                    if (e x).2 i ≤ t (Fin.last m) then (1 : ℝ) else 0 := by
                rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) p]
                congr 1
                · have h1 : ∀ i ∈ Finset.univ.filter p,
                      (if x i ≤ t (Fin.last m) then (1 : ℝ) else 0) = 1 := fun i hi ↦ by
                    simp [le_trans (hx.2.1 i (Finset.mem_filter.mp hi).2) htkm]
                  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
                    show Finset.univ.filter p = S by ext i; simp [p]]
                · symm; exact Finset.sum_bij (fun i _ ↦ i.val)
                    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩)
                    (fun _ _ _ _ h ↦ Subtype.ext h)
                    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ ↦ rfl)
              have hg_val : g (e x).2 = Real.exp (∑ i : {i : Fin n // ¬ p i},
                  if (e x).2 i ≤ t (Fin.last m) then a else 0) := by
                rw [Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ by simp [hpair.2 i]
              rw [hg_val, ← Real.exp_add]; congr 1
              unfold empiricalMartingale; rw [hcount_tm]
              have hsum_a : (∑ i : {i : Fin n // ¬ p i},
                  if (e x).2 i ≤ t (Fin.last m) then a else 0) =
                  a * ∑ i : {i : Fin n // ¬ p i},
                    if (e x).2 i ≤ t (Fin.last m) then (1 : ℝ) else 0 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
              rw [hsum_a]; dsimp only [a]; ring
            · rw [Set.indicator_of_notMem hx]
              have hnot := (hmem_iff x).not.mp hx
              by_cases h1 : (e x).1 ∈ BS
              · have h2 : ¬ ∀ i : {i : Fin n // ¬ p i}, t k < (e x).2 i := fun h ↦ hnot ⟨h1, h⟩
                push Not at h2; rcases h2 with ⟨i₀, hi₀⟩
                dsimp only [g]
                rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [not_lt.mpr hi₀]), mul_zero]
              · rw [Set.indicator_of_notMem h1, mul_zero, zero_mul]
          rw [show (∫ x, (Ek k ∩ AS S).indicator
              (fun x ↦ Real.exp (θ * empiricalMartingale n x (t (Fin.last m)))) x ∂μ) =
              ∫ x, Fprod (e x) ∂μ from integral_congr_ae (Filter.Eventually.of_forall hpoint),
            hmp.integral_comp' Fprod]
          dsimp only [Fprod]
          rw [integral_prod_mul (f := fun y ↦ pref * BS.indicator (1 : (Subtype p → ℝ) → ℝ) y)
            (g := g), integral_const_mul, integral_indicator_one hBS_meas]
          congr 1; congr 2; dsimp only [μS]; convert rfl
        have hg_int :
            ∫ z, g z ∂(Measure.pi fun _ : {i : Fin n // ¬ p i} ↦ uniformMeasure 0 1) =
              ((t (Fin.last m) - t k) * Real.exp a + (1 - t (Fin.last m))) ^
                Fintype.card {i : Fin n // ¬ p i} := by
          rw [integral_fintype_prod_eq_prod
            (μ := fun _ : {i : Fin n // ¬ p i} ↦ uniformMeasure 0 1)
            (fun _ u ↦ if t k < u then Real.exp (if u ≤ t (Fin.last m) then a else 0) else 0)]
          simp_rw [integral_exp_step_indicator_Ioi htk0 htkm ht1.le]
          rw [Finset.prod_const, Finset.card_univ]
        let q : ℝ := (t (Fin.last m) - t k) / (1 - t k)
        have hfac : (1 - t k) * Real.exp (q * a) ≤
            (t (Fin.last m) - t k) * Real.exp a + (1 - t (Fin.last m)) := by
          rw [show (t (Fin.last m) - t k) * Real.exp a + (1 - t (Fin.last m)) =
              (1 - t k) * (q * Real.exp a + (1 - q)) by
            dsimp only [q]; field_simp [(sub_pos.mpr htk1).ne']; ring]
          exact mul_le_mul_of_nonneg_left
            (exp_convex_step_ge (div_nonneg (sub_nonneg.mpr htkm) (sub_pos.mpr htk1).le)
              ((div_le_one (sub_pos.mpr htk1)).mpr (by linarith)))
            (sub_pos.mpr htk1).le
        have hcard_c : (Fintype.card {i : Fin n // ¬ p i} : ℝ) = (n : ℝ) - (S.card : ℝ) := by
          have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
          have hsum_card : S.card + Fintype.card {i : Fin n // ¬ p i} = n := by
            have h1 : Fintype.card {i : Fin n // p i} = S.card := by
              rw [Fintype.card_subtype]; congr 1; ext i; simp [p]
            have h2 := Fintype.card_subtype_compl p; rw [Fintype.card_fin] at h2; omega
          have hcast : (S.card : ℝ) + (Fintype.card {i : Fin n // ¬ p i} : ℝ) = (n : ℝ) := by
            exact_mod_cast hsum_card
          linarith
        have hpref_mul : pref * (Real.exp (q * a)) ^ Fintype.card {i : Fin n // ¬ p i} =
            Real.exp (θ * (((S.card : ℝ) - (n : ℝ) * t k) / (1 - t k))) := by
          dsimp only [pref]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1
          rw [hcard_c]; dsimp only [q, a]
          field_simp [(sub_pos.mpr htk1).ne', (sub_pos.mpr ht1).ne']; ring
        rw [hint_eq, hg_int, hmeas_eq]
        calc Real.exp c * (μS.real BS * (1 - t k) ^ Fintype.card {i : Fin n // ¬ p i})
            ≤ Real.exp (θ * (((S.card : ℝ) - (n : ℝ) * t k) / (1 - t k))) *
                (μS.real BS * (1 - t k) ^ Fintype.card {i : Fin n // ¬ p i}) := by gcongr
          _ = (pref * μS.real BS) *
                ((1 - t k) * Real.exp (q * a)) ^ Fintype.card {i : Fin n // ¬ p i} := by
              rw [mul_pow, ← hpref_mul]; ring
          _ ≤ (pref * μS.real BS) *
                ((t (Fin.last m) - t k) * Real.exp a + (1 - t (Fin.last m))) ^
                  Fintype.card {i : Fin n // ¬ p i} :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (mul_nonneg (sub_pos.mpr htk1).le (Real.exp_pos _).le) hfac _)
                (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
    have hdisj_S :
        (↑(Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
          (fun S ↦ Ek k ∩ AS S) := fun _ _ _ _ hne ↦
      (hAS_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas_S : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), MeasurableSet (Ek k ∩ AS S) :=
      fun S _ ↦ (hEk_meas k).inter (hAS_meas S)
    rw [hEk_part, measureReal_biUnion_finset hdisj_S hmeas_S,
      integral_biUnion_finset Finset.univ hmeas_S hdisj_S
        (fun _ _ ↦ (integrable_exp_mul_empiricalMartingale θ (t (Fin.last m))).integrableOn),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun S _ ↦ hsub S
  have hdisj_k : (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint Ek :=
    fun _ _ _ _ hne ↦ hEk_disj hne
  have hmeas_k : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), MeasurableSet (Ek k) :=
    fun k _ ↦ hEk_meas k
  calc Real.exp c * μ.real E
      = ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))), Real.exp c * μ.real (Ek k) := by
        rw [hE_eq, measureReal_biUnion_finset hdisj_k hmeas_k, Finset.mul_sum]
    _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin (m + 1))),
          ∫ x in Ek k, Real.exp (θ * empiricalMartingale n x (t (Fin.last m))) ∂μ :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ∫ x in E, Real.exp (θ * empiricalMartingale n x (t (Fin.last m))) ∂μ := by
        rw [hE_eq, integral_biUnion_finset Finset.univ hmeas_k hdisj_k
          (fun _ _ ↦ (integrable_exp_mul_empiricalMartingale θ (t (Fin.last m))).integrableOn)]
    _ ≤ ∫ x, Real.exp (θ * empiricalMartingale n x (t (Fin.last m))) ∂μ :=
        setIntegral_le_integral (integrable_exp_mul_empiricalMartingale θ (t (Fin.last m)))
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

/-- **Finite-Grid Exponential Maximal Inequality**: for i.i.d. $\mathrm{Uniform}(0, 1)$ random
variables $X_0, \dots, X_{n-1}$, a monotone grid $0 \le t_0 \le \dots \le t_m < 1$, and any
$\theta, c \in \mathbb{R}$,
$$e^c P\bigl(\exists j,\; \theta M_n(X, t_j) \ge c\bigr)
  \le \mathbb{E}_P\bigl[\exp(\theta M_n(X, t_m))\bigr].$$ -/
theorem exp_mul_measureReal_exists_empiricalMartingale_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {t : Fin (m + 1) → ℝ} (ht_mono : Monotone t) (ht0 : ∀ j, 0 ≤ t j)
    (ht1 : t (Fin.last m) < 1) (θ c : ℝ) :
    Real.exp c * P.real
        {ω | ∃ j : Fin (m + 1), c ≤ θ * empiricalMartingale n (fun i ↦ X i ω) (t j)} ≤
      ∫ ω, Real.exp (θ * empiricalMartingale n (fun i ↦ X i ω) (t (Fin.last m))) ∂P := by
  have hpi : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) P :=
    hX_indep.hasLaw_pi hX_law
  let E : Set (Fin n → ℝ) := {x | ∃ j : Fin (m + 1), c ≤ θ * empiricalMartingale n x (t j)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ j : Fin (m + 1), {x : Fin n → ℝ | c ≤ θ * empiricalMartingale n x (t j)} by
      ext x; simp [E]]
    exact MeasurableSet.iUnion fun j ↦
      measurableSet_le measurable_const
        (measurable_const.mul (measurable_empiricalMartingale n (t j)))
  have hmeas_lhs : P.real
      {ω | ∃ j : Fin (m + 1), c ≤ θ * empiricalMartingale n (fun i ↦ X i ω) (t j)} =
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real E := by
    change P.real ((fun ω i ↦ X i ω) ⁻¹' E) = _
    rw [Measure.real_def, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hE_meas, hpi.map_eq]
  have hint_rhs :
      ∫ ω, Real.exp (θ * empiricalMartingale n (fun i ↦ X i ω) (t (Fin.last m))) ∂P =
        ∫ x : Fin n → ℝ, Real.exp (θ * empiricalMartingale n x (t (Fin.last m)))
          ∂(Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) :=
    hpi.integral_comp ((measurable_const.mul
      (measurable_empiricalMartingale n (t (Fin.last m)))).exp.aestronglyMeasurable)
  rw [hmeas_lhs, hint_rhs]
  exact exp_mul_measureReal_exists_empiricalMartingale_ge_pi ht_mono ht0 ht1 θ c

/-! ### 4. Moment generating function bound and continuous-time maximal tails -/

/-- **Moment Generating Function Bound for the Empirical Martingale**: for i.i.d.
$\mathrm{Uniform}(0, 1)$ variables $X_0, \dots, X_{n-1}$, $p \in [0, 1)$, and $\tau \in \mathbb{R}$,
$$\mathbb{E}_P[\exp(\tau (1 - p) M_n(X, p))] \le \exp(n p (e^\tau - 1 - \tau)).$$ -/
theorem mgf_empiricalMartingale_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) (τ : ℝ) :
    ∫ ω, Real.exp (τ * (1 - p) * empiricalMartingale n (fun i ↦ X i ω) p) ∂P ≤
      Real.exp ((n : ℝ) * p * (Real.exp τ - 1 - τ)) := by
  have hpi := hX_indep.hasLaw_pi hX_law
  have hmeas_f : Measurable
      (fun x : Fin n → ℝ ↦ Real.exp (τ * (1 - p) * empiricalMartingale n x p)) :=
    (measurable_const.mul (measurable_empiricalMartingale n p)).exp
  rw [show (fun ω ↦ Real.exp (τ * (1 - p) * empiricalMartingale n (fun i ↦ X i ω) p)) =
      (fun x : Fin n → ℝ ↦ Real.exp (τ * (1 - p) * empiricalMartingale n x p)) ∘
        (fun ω i ↦ X i ω) from rfl, hpi.integral_comp hmeas_f.aestronglyMeasurable]
  have hprod : (fun x : Fin n → ℝ ↦ Real.exp (τ * (1 - p) * empiricalMartingale n x p)) =
      fun x ↦ ∏ i : Fin n, Real.exp (τ * ((if x i ≤ p then (1 : ℝ) else 0) - p)) := by
    ext x
    rw [← Real.exp_sum, mul_assoc, one_sub_mul_empiricalMartingale x hp.2.ne,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hprod, integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ uniformMeasure 0 1)
    (fun _ u ↦ Real.exp (τ * ((if u ≤ p then (1 : ℝ) else 0) - p)))]
  have hsingle : ∫ u : ℝ, Real.exp (τ * ((if u ≤ p then (1 : ℝ) else 0) - p))
      ∂(uniformMeasure 0 1) = p * Real.exp (τ * (1 - p)) + (1 - p) * Real.exp (-τ * p) := by
    have hfun : (fun u : ℝ ↦ Real.exp (τ * ((if u ≤ p then (1 : ℝ) else 0) - p))) =
        fun u ↦ (Set.Iic p).indicator (fun _ ↦ Real.exp (τ * (1 - p))) u +
          (Set.Ioi p).indicator (fun _ ↦ Real.exp (-τ * p)) u := by
      ext u; simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioi]
      by_cases hu : u ≤ p <;> simp [hu, not_lt.mpr, not_le.mp, neg_mul]
    rw [hfun, integral_add ((integrable_const _).indicator measurableSet_Iic)
        ((integrable_const _).indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def,
      Measure.real_def, uniformMeasure_zero_one_Iic hp.2.le, uniformMeasure_zero_one_Ioi hp.1,
      ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le)]
  simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hone : p * Real.exp (τ * (1 - p)) + (1 - p) * Real.exp (-τ * p) ≤
      Real.exp (p * (Real.exp τ - 1 - τ)) := by
    have hfac : p * Real.exp (τ * (1 - p)) + (1 - p) * Real.exp (-τ * p) =
        Real.exp (-τ * p) * (1 + p * (Real.exp τ - 1)) := by
      rw [show Real.exp (τ * (1 - p)) = Real.exp (-τ * p) * Real.exp τ by
        rw [← Real.exp_add]; congr 1; ring]
      ring
    rw [hfac]
    calc Real.exp (-τ * p) * (1 + p * (Real.exp τ - 1))
        ≤ Real.exp (-τ * p) * Real.exp (p * (Real.exp τ - 1)) := by
          gcongr; linarith [Real.add_one_le_exp (p * (Real.exp τ - 1))]
      _ = Real.exp (p * (Real.exp τ - 1 - τ)) := by rw [← Real.exp_add]; congr 1; ring
  calc (p * Real.exp (τ * (1 - p)) + (1 - p) * Real.exp (-τ * p)) ^ n
      ≤ (Real.exp (p * (Real.exp τ - 1 - τ))) ^ n := pow_le_pow_left₀
        (add_nonneg (mul_nonneg hp.1 (Real.exp_pos _).le)
          (mul_nonneg (sub_nonneg.mpr hp.2.le) (Real.exp_pos _).le)) hone n
    _ = Real.exp ((n : ℝ) * p * (Real.exp τ - 1 - τ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma measureReal_exists_empiricalMartingale_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (θ c : ℝ) :
    P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) p, c < θ * empiricalMartingale n (fun i ↦ X i ω) t} ≤
      Real.exp (-c) *
        ∫ ω, Real.exp (θ * empiricalMartingale n (fun i ↦ X i ω) p) ∂P := by
  let grid : (r : ℕ) → Fin (2 ^ r + 1) → ℝ := fun r j ↦ p * (j.val : ℝ) / ((2 ^ r : ℕ) : ℝ)
  let F : ℕ → Set Ω := fun r ↦
    {ω | ∃ j : Fin (2 ^ r + 1), c ≤ θ * empiricalMartingale n (fun i ↦ X i ω) (grid r j)}
  have hsub : {ω | ∃ t ∈ Set.Icc (0 : ℝ) p, c < θ * empiricalMartingale n (fun i ↦ X i ω) t} ⊆
      ⋃ r : ℕ, F r := by
    rintro ω ⟨t, ht, hct⟩
    by_cases htp : t = p
    · refine Set.mem_iUnion.mpr ⟨0, Fin.last (2 ^ 0), ?_⟩
      rw [show grid 0 (Fin.last (2 ^ 0)) = p by simp [grid], ← htp]; exact hct.le
    · have hlt : t < p := lt_of_le_of_ne ht.2 htp
      have hcont : ContinuousWithinAt
          (fun u ↦ θ * empiricalMartingale n (fun i ↦ X i ω) u) (Set.Ici t) t :=
        continuousWithinAt_const.mul
          (continuousWithinAt_empiricalMartingale_Ici (fun i ↦ X i ω) (lt_trans hlt hp.2))
      rcases Metric.mem_nhdsWithin_iff.mp (hcont.eventually (Ioi_mem_nhds hct)) with ⟨ε, hε, hball⟩
      let δ : ℝ := min ε (p - t)
      have hδ : 0 < δ := lt_min hε (sub_pos.mpr hlt)
      obtain ⟨r, hr⟩ : ∃ r : ℕ, p / ((2 ^ r : ℕ) : ℝ) < δ :=
        ((tendsto_order.mp (tendsto_const_nhds.div_atTop (by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using
            tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))).2 δ hδ).exists
      have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      let jNat : ℕ := Nat.floor (t * ((2 ^ r : ℕ) : ℝ) / p) + 1
      have hfloor_le : (Nat.floor (t * ((2 ^ r : ℕ) : ℝ) / p) : ℝ) ≤ t * ((2 ^ r : ℕ) : ℝ) / p :=
        Nat.floor_le (div_nonneg (mul_nonneg ht.1 h2r_pos.le) hp.1.le)
      have ht_lt_u : t < p * (jNat : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
        rw [lt_div_iff₀ h2r_pos]
        have hlt_j : t * ((2 ^ r : ℕ) : ℝ) / p < (jNat : ℝ) := by
          simp only [jNat, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        have := (div_lt_iff₀ hp.1).mp hlt_j; linarith
      have hu_lt_td : p * (jNat : ℝ) / ((2 ^ r : ℕ) : ℝ) < t + δ := by
        have h1 : (jNat : ℝ) ≤ t * ((2 ^ r : ℕ) : ℝ) / p + 1 := by
          simp only [jNat, Nat.cast_add, Nat.cast_one]; linarith
        have h2 : p * (jNat : ℝ) / ((2 ^ r : ℕ) : ℝ) ≤ t + p / ((2 ^ r : ℕ) : ℝ) := by
          rw [div_le_iff₀ h2r_pos]
          have h3 := mul_le_mul_of_nonneg_left h1 hp.1.le
          have h4 : p * (t * ((2 ^ r : ℕ) : ℝ) / p + 1) = t * ((2 ^ r : ℕ) : ℝ) + p := by
            field_simp [hp.1.ne']
          have h5 : (t + p / ((2 ^ r : ℕ) : ℝ)) * ((2 ^ r : ℕ) : ℝ) =
              t * ((2 ^ r : ℕ) : ℝ) + p := by field_simp [h2r_pos.ne']
          linarith
        linarith
      have hj_le : jNat ≤ 2 ^ r := by
        have hu_lt_p : p * (jNat : ℝ) / ((2 ^ r : ℕ) : ℝ) < p := by
          linarith [min_le_right ε (p - t)]
        have hj_real : (jNat : ℝ) < ((2 ^ r : ℕ) : ℝ) := by
          have := (div_lt_iff₀ h2r_pos).mp hu_lt_p; nlinarith [hp.1]
        exact le_of_lt (Nat.cast_lt.mp hj_real)
      refine Set.mem_iUnion.mpr ⟨r, ⟨jNat, Nat.lt_succ_of_le hj_le⟩, (hball ⟨?_, ht_lt_u.le⟩).le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_lt_u)]
      linarith [min_le_left ε (p - t)]
  have hF_mono : Monotone F := fun r₁ r₂ hr ω ⟨j, hj⟩ ↦ by
    have hj_bound : j.val * 2 ^ (r₂ - r₁) < 2 ^ r₂ + 1 := by
      have h2 := Nat.mul_le_mul_right (2 ^ (r₂ - r₁)) (Nat.le_of_lt_succ j.isLt)
      rw [← pow_add, Nat.add_sub_of_le hr] at h2; exact Nat.lt_succ_of_le h2
    refine ⟨⟨j.val * 2 ^ (r₂ - r₁), hj_bound⟩, ?_⟩
    rwa [show grid r₂ ⟨j.val * 2 ^ (r₂ - r₁), hj_bound⟩ = grid r₁ j by
      dsimp only [grid]
      rw [Nat.cast_mul, show ((2 ^ r₂ : ℕ) : ℝ) = ((2 ^ r₁ : ℕ) : ℝ) * ((2 ^ (r₂ - r₁) : ℕ) : ℝ)
        by norm_cast; rw [← pow_add, Nat.add_sub_of_le hr]]
      field_simp [(by positivity : ((2 ^ r₁ : ℕ) : ℝ) ≠ 0),
        (by positivity : ((2 ^ (r₂ - r₁) : ℕ) : ℝ) ≠ 0)]]
  have hF_bound : ∀ r : ℕ, P.real (F r) ≤
      Real.exp (-c) * ∫ ω, Real.exp (θ * empiricalMartingale n (fun i ↦ X i ω) p) ∂P := fun r ↦ by
    have hmono_g : Monotone (grid r) := fun i j hij ↦ by
      dsimp only [grid]; have : (i.val : ℝ) ≤ (j.val : ℝ) :=
          Nat.cast_le.mpr hij; gcongr; exact hp.1.le
    have hglast : grid r (Fin.last (2 ^ r)) = p := by
      dsimp only [grid, Fin.val_last]; field_simp [(by positivity : ((2 ^ r : ℕ) : ℝ) ≠ 0)]
    have hdoob := exp_mul_measureReal_exists_empiricalMartingale_ge hX_indep hX_law hmono_g
      (fun j ↦ div_nonneg (mul_nonneg hp.1.le (Nat.cast_nonneg _)) (by positivity))
      (by rw [hglast]; exact hp.2) θ c
    rw [hglast] at hdoob
    have hmul := mul_le_mul_of_nonneg_left hdoob (Real.exp_pos (-c)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  exact le_trans (measureReal_mono hsub)
    (le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iUnion_atTop hF_mono)) (Filter.Eventually.of_forall hF_bound))

/-- **Continuous-Time Bennett Upper Maximal Bound**: for i.i.d. $\mathrm{Uniform}(0, 1)$ variables
$X_0, \dots, X_{n-1}$ with $n \ge 1$, $p \in (0, 1)$, and $x > 0$,
$$P\bigl(\exists t \in [0, p],\; M_n(X, t) > x\bigr)
  \le \exp\Bigl(-n p \, h\Bigl(\frac{(1 - p) x}{n p}\Bigr)\Bigr),$$
where $h(u) = (1 + u)\log(1 + u) - u$ is Bennett's rate function (`bennettRate`). -/
theorem measureReal_sup_empiricalMartingale_upper_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {p x : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 < x) :
    P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) p, x < empiricalMartingale n (fun i ↦ X i ω) t} ≤
      Real.exp (-((n : ℝ) * p) * bennettRate (((1 - p) * x) / ((n : ℝ) * p))) := by
  set μ : ℝ := (n : ℝ) * p
  set y : ℝ := (1 - p) * x
  have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hn) hp.1
  have hy : 0 < y := mul_pos (sub_pos.mpr hp.2) hx
  set τ : ℝ := Real.log (1 + y / μ)
  have hθ_pos : 0 < τ * (1 - p) :=
    mul_pos (Real.log_pos (by linarith [div_pos hy hμ])) (sub_pos.mpr hp.2)
  have hset : {ω | ∃ t ∈ Set.Icc (0 : ℝ) p, x < empiricalMartingale n (fun i ↦ X i ω) t} =
      {ω | ∃ t ∈ Set.Icc (0 : ℝ) p,
        τ * y < (τ * (1 - p)) * empiricalMartingale n (fun i ↦ X i ω) t} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨t, ht, h⟩
    · exact ⟨t, ht, by simpa [y, mul_assoc, mul_left_comm, mul_comm] using
        mul_lt_mul_of_pos_left h hθ_pos⟩
    · exact ⟨t, ht, lt_of_mul_lt_mul_left (by simpa [y, mul_assoc] using h) hθ_pos.le⟩
  rw [hset]
  calc P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) p,
          τ * y < (τ * (1 - p)) * empiricalMartingale n (fun i ↦ X i ω) t}
      ≤ Real.exp (-(τ * y)) *
          ∫ ω, Real.exp (τ * (1 - p) * empiricalMartingale n (fun i ↦ X i ω) p) ∂P :=
        measureReal_exists_empiricalMartingale_gt_le hX_indep hX_law hp (τ * (1 - p)) (τ * y)
    _ ≤ Real.exp (-(τ * y)) * Real.exp (μ * (Real.exp τ - 1 - τ)) :=
        mul_le_mul_of_nonneg_left
          (mgf_empiricalMartingale_le hX_indep hX_law ⟨hp.1.le, hp.2⟩ τ) (Real.exp_pos _).le
    _ = Real.exp (-μ * bennettRate (y / μ)) := by
        rw [← Real.exp_add]; congr 1
        have hrate := mul_sub_bennettPhi_log_one_add (u := y / μ) (by linarith [div_pos hy hμ])
        rw [bennettPhi_def] at hrate
        rw [← congr_arg (fun z ↦ -μ * z) hrate]
        change -(τ * y) + μ * (Real.exp τ - 1 - τ) = -μ * (τ * (y / μ) - (Real.exp τ - 1 - τ))
        field_simp [hμ.ne']; ring

private lemma exp_neg_sub_one_add_le_sq_div_two {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) - 1 + s ≤ s ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ (t ^ 2 / 2 - Real.exp (-t)) + (1 - t)
  have h1 : ∀ u : ℝ, HasDerivAt f (u + Real.exp (-u) - 1) u := fun u ↦ by
    have ha : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
      simpa using (hasDerivAt_pow 2 u).div_const 2
    have hb : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    have hc : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    simpa only [show u - -Real.exp (-u) + -1 = u + Real.exp (-u) - 1 by ring] using
      (ha.fun_sub hb).fun_add hc
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (h1 u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (h1 u).differentiableAt.differentiableWithinAt)
      fun u _ ↦ by rw [(h1 u).deriv]; linarith [Real.add_one_le_exp (-u)]
  have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
  dsimp only [f] at h0; simp only [neg_zero, Real.exp_zero, zero_pow two_ne_zero, zero_div] at h0
  linarith

/-- **Continuous-Time Sub-Gaussian Lower Maximal Bound**: for i.i.d. $\mathrm{Uniform}(0, 1)$
variables $X_0, \dots, X_{n-1}$ with $n \ge 1$, $p \in (0, 1)$, and $x > 0$,
$$P\bigl(\exists t \in [0, p],\; -M_n(X, t) > x\bigr)
  \le \exp\Bigl(-\frac{((1 - p) x)^2}{2 n p}\Bigr).$$ -/
theorem measureReal_sup_empiricalMartingale_lower_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {p x : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hx : 0 < x) :
    P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) p, x < -empiricalMartingale n (fun i ↦ X i ω) t} ≤
      Real.exp (-(((1 - p) * x) ^ 2) / (2 * ((n : ℝ) * p))) := by
  set μ : ℝ := (n : ℝ) * p
  set y : ℝ := (1 - p) * x
  have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hn) hp.1
  have hy : 0 < y := mul_pos (sub_pos.mpr hp.2) hx
  set s : ℝ := y / μ
  have hs : 0 < s := div_pos hy hμ
  have hfac_pos : 0 < s * (1 - p) := mul_pos hs (sub_pos.mpr hp.2)
  have hset : {ω | ∃ t ∈ Set.Icc (0 : ℝ) p, x < -empiricalMartingale n (fun i ↦ X i ω) t} =
      {ω | ∃ t ∈ Set.Icc (0 : ℝ) p,
        s * y < ((-s) * (1 - p)) * empiricalMartingale n (fun i ↦ X i ω) t} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨t, ht, h⟩
    · refine ⟨t, ht, ?_⟩
      have := mul_lt_mul_of_pos_left h hfac_pos
      have h1 : s * (1 - p) * x = s * y := by dsimp only [y]; ring
      have h2 : s * (1 - p) * -empiricalMartingale n (fun i ↦ X i ω) t =
          (-s * (1 - p)) * empiricalMartingale n (fun i ↦ X i ω) t := by ring
      linarith
    · refine ⟨t, ht, lt_of_mul_lt_mul_left ?_ hfac_pos.le⟩
      have h1 : s * (1 - p) * x = s * y := by dsimp only [y]; ring
      have h2 : s * (1 - p) * -empiricalMartingale n (fun i ↦ X i ω) t =
          (-s * (1 - p)) * empiricalMartingale n (fun i ↦ X i ω) t := by ring
      linarith
  rw [hset]
  calc P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) p,
          s * y < ((-s) * (1 - p)) * empiricalMartingale n (fun i ↦ X i ω) t}
      ≤ Real.exp (-(s * y)) *
          ∫ ω, Real.exp ((-s) * (1 - p) * empiricalMartingale n (fun i ↦ X i ω) p) ∂P :=
        measureReal_exists_empiricalMartingale_gt_le hX_indep hX_law hp ((-s) * (1 - p)) (s * y)
    _ ≤ Real.exp (-(s * y)) * Real.exp (μ * (Real.exp (-s) - 1 - -s)) :=
        mul_le_mul_of_nonneg_left
          (mgf_empiricalMartingale_le hX_indep hX_law ⟨hp.1.le, hp.2⟩ (-s)) (Real.exp_pos _).le
    _ = Real.exp (-(s * y) + μ * (Real.exp (-s) - 1 + s)) := by rw [← Real.exp_add, sub_neg_eq_add]
    _ ≤ Real.exp (-(s * y) + μ * (s ^ 2 / 2)) := by
        gcongr; exact exp_neg_sub_one_add_le_sq_div_two hs.le
    _ = Real.exp (-(y ^ 2) / (2 * μ)) := by congr 1; dsimp only [s]; field_simp [hμ.ne']; ring

/-! ### 5. Factorial upper tail for binomial counts -/

/-- **Factorial Upper Tail for Binomial Counts**: for i.i.d. $\mathrm{Uniform}(0, 1)$ random
variables $X_0, \dots, X_{n-1}$, $p \in [0, 1]$, and $k \in \mathbb{N}$,
$$P\Bigl(k \le \sum_{i=0}^{n-1} \mathbf{1}_{X_i \le p}\Bigr) \le \frac{(n p)^k}{k!}.$$ -/
theorem measureReal_count_ge_le_div_factorial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    P.real {ω | (k : ℝ) ≤ ∑ i : Fin n, if X i ω ≤ p then (1 : ℝ) else 0} ≤
      ((n : ℝ) * p) ^ k / (k.factorial : ℝ) := by
  have hpi := hX_indep.hasLaw_pi hX_law
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  let E : Set (Fin n → ℝ) := {x | (k : ℝ) ≤ ∑ i : Fin n, if x i ≤ p then (1 : ℝ) else 0}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (measurableSet_Iic.preimage (measurable_pi_apply i))
        measurable_const measurable_const)
  rw [show P.real {ω | (k : ℝ) ≤ ∑ i : Fin n, if X i ω ≤ p then (1 : ℝ) else 0} = μ.real E by
    change P.real ((fun ω i ↦ X i ω) ⁻¹' E) = _
    rw [Measure.real_def, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hE_meas, hpi.map_eq]]
  let subsets := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hsub : E ⊆ ⋃ S ∈ subsets,
      Set.univ.pi (fun i : Fin n ↦ if i ∈ S then Set.Iic p else Set.univ) := by
    intro x hx; classical
    let T := Finset.univ.filter fun i : Fin n ↦ x i ≤ p
    have hx' : (k : ℝ) ≤ (T.card : ℝ) := by simpa [E, T] using hx
    have hkT : k ≤ T.card := Nat.cast_le.mp hx'
    obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hkT
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩) fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hi h, Set.mem_Iic]
      exact (Finset.mem_filter.mp (hST hi)).2
    · simp [hi]
  have hterm : ∀ S ∈ subsets,
      μ.real (Set.univ.pi (fun i : Fin n ↦ if i ∈ S then Set.Iic p else Set.univ)) = p ^ k := by
    intro S hS
    rw [Measure.real_def, Measure.pi_pi]
    have hfactor : ∀ i : Fin n,
        uniformMeasure 0 1 (if i ∈ S then Set.Iic p else Set.univ) =
          if i ∈ S then ENNReal.ofReal p else 1 := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [hi, uniformMeasure_zero_one_Iic hp.2]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter, (Finset.mem_powersetCard.mp hS).2,
      ← ENNReal.ofReal_pow hp.1, ENNReal.toReal_ofReal (pow_nonneg hp.1 k)]
  calc μ.real E
      ≤ ∑ S ∈ subsets,
          μ.real (Set.univ.pi (fun i : Fin n ↦ if i ∈ S then Set.Iic p else Set.univ)) :=
        le_trans (measureReal_mono hsub (measure_ne_top μ _)) (measureReal_biUnion_finset_le _ _)
    _ = (n.choose k : ℝ) * p ^ k := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
    _ ≤ ((n : ℝ) * p) ^ k / (k.factorial : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), mul_pow]
        have hreal : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
          rw [mul_comm]
          exact_mod_cast
            (Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k)
        calc (n.choose k : ℝ) * p ^ k * (k.factorial : ℝ)
            = ((n.choose k : ℝ) * (k.factorial : ℝ)) * p ^ k := by ring
          _ ≤ (n : ℝ) ^ k * p ^ k := mul_le_mul_of_nonneg_right hreal (pow_nonneg hp.1 k)

/-! ### 6. Deterministic reflection bound for the right boundary -/

/-- **Deterministic Reflection Bound for the Right Boundary**: for $n \ge 1$,
$x \in \mathbb{R}^n$, $\delta \in (0, 1)$, and $t \in [1 - \delta, 1)$, if
$W_n(x, t) > \lambda$ then there exists $r \in (0, \delta]$ such that
$W_n(1 - x, r) > \lambda$. -/
theorem stdUniformEmpiricalSup_right_le_left_reflect
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    {δ t lam : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ico (1 - δ) 1)
    (hgt : lam < stdUniformEmpiricalProcess n x t) :
    ∃ r ∈ Set.Ioc (0 : ℝ) δ, lam < stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) r := by
  have hcont := continuousWithinAt_stdUniformEmpiricalProcess_Ici x
    ⟨lt_of_lt_of_le (sub_pos.mpr hδ.2) ht.1, ht.2⟩
  rcases Metric.mem_nhdsWithin_iff.mp (hcont.eventually (Ioi_mem_nhds hgt)) with ⟨ε, hε, hball⟩
  let η : ℝ := min ε (1 - t)
  have hη : 0 < η := lt_min hε (sub_pos.mpr ht.2)
  obtain ⟨s, hs_mem, hs_not_mem⟩ :=
    ((Set.Ioo_infinite (by linarith : t < t + η)).sdiff (Set.finite_range x)).nonempty
  have hs_lt_one : s < 1 := by linarith [hs_mem.2, min_le_right ε (1 - t)]
  have hs_dist : dist s t < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_mem.1)]; linarith [hs_mem.2, min_le_left ε (1 - t)]
  have hWs : lam < stdUniformEmpiricalProcess n x s := hball ⟨hs_dist, hs_mem.1.le⟩
  refine ⟨1 - s, ⟨sub_pos.mpr hs_lt_one, by linarith [hs_mem.1, ht.1]⟩, ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hW_eq : stdUniformEmpiricalProcess n (fun i ↦ 1 - x i) (1 - s) =
      stdUniformEmpiricalProcess n x s := by
    rw [stdUniformEmpiricalProcess_apply_of_pos hn, stdUniformEmpiricalProcess_apply_of_pos hn]
    have hcdf_sum :
        empiricalCdfOfFintype x s + empiricalCdfOfFintype (fun i ↦ 1 - x i) (1 - s) = 1 := by
      rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply, ← mul_add,
        ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin n,
          (Set.Iic s).indicator (1 : ℝ → ℝ) (x i) +
            (Set.Iic (1 - s)).indicator (1 : ℝ → ℝ) (1 - x i) = 1 := fun i ↦ by
        simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
        rcases lt_or_gt_of_ne (fun h ↦ hs_not_mem ⟨i, h⟩ : x i ≠ s) with hlt | hgt'
        · simp [hlt.le, show ¬ 1 - x i ≤ 1 - s by linarith]
        · simp [not_le.mpr hgt', show 1 - x i ≤ 1 - s by linarith]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)]
    rw [show empiricalCdfOfFintype (fun i ↦ 1 - x i) (1 - s) - (1 - s) =
        -(empiricalCdfOfFintype x s - s) by linarith,
      show (1 - s) * (1 - (1 - s)) = s * (1 - s) by ring, mul_neg, abs_neg]
  rwa [hW_eq]

/-! ### 7. Asymptotic boundary negligibility of the standardized empirical process -/

private lemma measurePreserving_one_sub_uniformMeasure :
    MeasurePreserving (fun u : ℝ ↦ 1 - u) (uniformMeasure 0 1) (uniformMeasure 0 1) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv
  have hvol : MeasurePreserving e volume volume := Measure.measurePreserving_sub_left volume (1 : ℝ)
  refine ⟨e.measurable, ?_⟩
  rw [show uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) by
    rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]]
  refine Measure.ext fun s hs ↦ ?_
  change (Measure.map e (volume.restrict (Set.Ioc (0 : ℝ) 1))) s = _
  rw [Measure.map_apply e.measurable hs, Measure.restrict_apply (e.measurable hs),
    Measure.restrict_apply hs,
    show e ⁻¹' s ∩ Set.Ioc (0 : ℝ) 1 = e ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1) by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico, e,
        Homeomorph.toMeasurableEquiv_coe, Homeomorph.subLeft_apply]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩,
    hvol.measure_preimage_equiv (s ∩ Set.Ico (0 : ℝ) 1), ← Measure.restrict_apply hs,
    Measure.restrict_congr_set Ico_ae_eq_Ioc, Measure.restrict_apply hs]

private lemma stdUniformEmpiricalProcess_eq_abs_count_sub {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (t : ℝ) :
    stdUniformEmpiricalProcess n x t =
      |(∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - (n : ℝ) * t| /
        Real.sqrt ((n : ℝ) * t * (1 - t)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [stdUniformEmpiricalProcess_apply_of_pos hn, empiricalCdfOfFintype_apply, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  rw [show (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i)) =
      ∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0 from
    Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator_apply],
    show Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - t) =
      ((∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - (n : ℝ) * t) / Real.sqrt (n : ℝ) by
      field_simp [hsqn, hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le],
    abs_div, abs_of_pos (Real.sqrt_pos.mpr hn_pos), div_div,
    show Real.sqrt ((n : ℝ) * t * (1 - t)) = Real.sqrt (n : ℝ) * Real.sqrt (t * (1 - t)) by
      rw [mul_assoc, Real.sqrt_mul hn_pos.le]]

private lemma measureReal_shell_le {n : ℕ} (hn : 1 ≤ n) {a lam : ℝ} (ha : 0 < a)
    (hp : 2 * a ≤ 1 / 8) (hlam : 0 < lam) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∃ t ∈ Set.Icc a (2 * a), lam < stdUniformEmpiricalProcess n x t} ≤
      Real.exp (-(lam ^ 2 / (8 * (1 + lam / (6 * Real.sqrt ((n : ℝ) * (2 * a))))))) +
        Real.exp (-lam ^ 2 / 8) := by
  set p : ℝ := 2 * a
  set μ : ℝ := (n : ℝ) * p
  set u₀ : ℝ := lam / (2 * Real.sqrt μ)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by linarith
  have hμ_pos : 0 < μ := mul_pos (Nat.cast_pos.mpr hn) hp0
  have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
  set xsh : ℝ := lam * Real.sqrt ((n : ℝ) * a * (1 - p))
  have hxsh_pos : 0 < xsh :=
    mul_pos hlam (Real.sqrt_pos.mpr (mul_pos (mul_pos (Nat.cast_pos.mpr hn) ha) (by linarith)))
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hsub : {x : Fin n → ℝ | ∃ t ∈ Set.Icc a p, lam < stdUniformEmpiricalProcess n x t} ⊆
      {x | ∃ t ∈ Set.Icc (0 : ℝ) p, xsh < empiricalMartingale n x t} ∪
      {x | ∃ t ∈ Set.Icc (0 : ℝ) p, xsh < -empiricalMartingale n x t} := by
    rintro x ⟨t, ht, hW⟩
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hp1
    rw [stdUniformEmpiricalProcess_eq_abs_count_sub hn x t] at hW
    have hden_pos : 0 < Real.sqrt ((n : ℝ) * t * (1 - t)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (Nat.cast_pos.mpr hn) ht0) (sub_pos.mpr ht1))
    have hden_ge : Real.sqrt ((n : ℝ) * a * (1 - p)) ≤ Real.sqrt ((n : ℝ) * t * (1 - t)) :=
      Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg n))
        (sub_le_sub_left ht.2 1) (by linarith) (mul_nonneg (Nat.cast_nonneg n) ht0.le))
    have hcount_lt : xsh < |(∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - (n : ℝ) * t| :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hden_ge hlam.le) ((lt_div_iff₀ hden_pos).mp hW)
    have hM_ge : |(∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - (n : ℝ) * t| ≤
        |empiricalMartingale n x t| := by
      rw [← one_sub_mul_empiricalMartingale x ht1.ne, abs_mul, abs_of_pos (sub_pos.mpr ht1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    rcases lt_abs.mp (lt_of_lt_of_le hcount_lt hM_ge) with hpos | hneg
    · exact Or.inl ⟨t, ⟨ht0.le, ht.2⟩, hpos⟩
    · exact Or.inr ⟨t, ⟨ht0.le, ht.2⟩, hneg⟩
  have hindep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin n, HasLaw (fun x : Fin n → ℝ ↦ x i) (uniformMeasure 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) i).map_eq⟩
  have hup := measureReal_sup_empiricalMartingale_upper_le hn hindep hlaw ⟨hp0, hp1⟩ hxsh_pos
  have hlo := measureReal_sup_empiricalMartingale_lower_le hn hindep hlaw ⟨hp0, hp1⟩ hxsh_pos
  set ysh : ℝ := (1 - p) * xsh
  have hysh_sq : (1 / 4 : ℝ) * lam ^ 2 * μ ≤ ysh ^ 2 := by
    rw [show ysh ^ 2 = ((1 - p) ^ 3 / 2) * lam ^ 2 * μ by
      dsimp only [ysh, xsh, μ, p]
      rw [mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) ha.le) (by linarith))]
      ring]
    have h3 : (1 / 4 : ℝ) ≤ (1 - p) ^ 3 / 2 := by nlinarith [sq_nonneg (1 - p)]
    nlinarith [mul_nonneg (sq_nonneg lam) hμ_pos.le]
  have hysh_ge : (1 / 2 : ℝ) * lam * Real.sqrt μ ≤ ysh := by
    have hsq : ((1 / 2 : ℝ) * lam * Real.sqrt μ) ^ 2 ≤ ysh ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hμ_pos.le]; linarith
    nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * lam * Real.sqrt μ by positivity,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) hxsh_pos.le]
  have hu₀_le : u₀ ≤ ysh / μ := by
    dsimp only [u₀]; rw [div_le_div_iff₀ (by positivity) hμ_pos]
    have hmul := mul_le_mul_of_nonneg_right hysh_ge (show 0 ≤ 2 * Real.sqrt μ by positivity)
    have hrew : (1 / 2 : ℝ) * lam * Real.sqrt μ * (2 * Real.sqrt μ) = lam * μ := by
      calc (1 / 2 : ℝ) * lam * Real.sqrt μ * (2 * Real.sqrt μ)
          = lam * (Real.sqrt μ * Real.sqrt μ) := by ring
        _ = lam * μ := by rw [Real.mul_self_sqrt hμ_pos.le]
    linarith
  have hrate_ge : u₀ ^ 2 / (2 * (1 + u₀ / 3)) ≤ bennettRate (ysh / μ) := by
    refine le_trans ?_ (bernstein_rate_le_bennettRate (le_trans (by positivity) hu₀_le))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hyμ_nn : 0 ≤ ysh / μ := div_nonneg (mul_nonneg (by linarith) hxsh_pos.le) hμ_pos.le
    have := mul_nonneg (sub_nonneg.mpr hu₀_le)
      (show 0 ≤ 2 * (ysh / μ + u₀) + 2 / 3 * u₀ * (ysh / μ) by positivity)
    linarith
  have hsimp : μ * (u₀ ^ 2 / (2 * (1 + u₀ / 3))) =
      lam ^ 2 / (8 * (1 + lam / (6 * Real.sqrt μ))) := by
    dsimp only [u₀]; rw [div_pow, mul_pow, Real.sq_sqrt hμ_pos.le]
    have hd1 : 0 < 1 + lam / (2 * Real.sqrt μ) / 3 := by positivity
    have hd2 : 0 < 1 + lam / (6 * Real.sqrt μ) := by positivity
    field_simp [hμ_pos.ne', hsq_pos.ne', hd1.ne', hd2.ne']; ring
  calc P.real {x : Fin n → ℝ | ∃ t ∈ Set.Icc a p, lam < stdUniformEmpiricalProcess n x t}
      ≤ P.real {x | ∃ t ∈ Set.Icc (0 : ℝ) p, xsh < empiricalMartingale n x t} +
        P.real {x | ∃ t ∈ Set.Icc (0 : ℝ) p, xsh < -empiricalMartingale n x t} :=
        le_trans (measureReal_mono hsub (measure_ne_top P _)) (measureReal_union_le _ _)
    _ ≤ Real.exp (-μ * bennettRate (ysh / μ)) + Real.exp (-ysh ^ 2 / (2 * μ)) := add_le_add hup hlo
    _ ≤ Real.exp (-(lam ^ 2 / (8 * (1 + lam / (6 * Real.sqrt μ))))) + Real.exp (-lam ^ 2 / 8) :=
        add_le_add (Real.exp_le_exp.mpr (by rw [← hsimp]; nlinarith))
          (Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))

private lemma measureReal_dyadic_shells_le {n J : ℕ} {a₀ B lam bound : ℝ}
    (hJ : 1 ≤ J) (hBJ : B ≤ a₀ * (2 : ℝ) ^ J) (hbound : 0 ≤ bound)
    (hstep : ∀ j ∈ (Finset.range J).filter (fun j ↦ a₀ * (2 : ℝ) ^ j ≤ B),
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∃ t ∈ Set.Icc (a₀ * (2 : ℝ) ^ j) (2 * (a₀ * (2 : ℝ) ^ j)),
          lam < stdUniformEmpiricalProcess n x t} ≤ bound) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∃ t ∈ Set.Icc a₀ B, lam < stdUniformEmpiricalProcess n x t} ≤
      (J : ℝ) * bound := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  let idx := (Finset.range J).filter (fun j ↦ a₀ * (2 : ℝ) ^ j ≤ B)
  have hsub : {x : Fin n → ℝ | ∃ t ∈ Set.Icc a₀ B, lam < stdUniformEmpiricalProcess n x t} ⊆
      ⋃ j ∈ idx, {x : Fin n → ℝ | ∃ t ∈ Set.Icc (a₀ * (2 : ℝ) ^ j) (2 * (a₀ * (2 : ℝ) ^ j)),
        lam < stdUniformEmpiricalProcess n x t} := by
    rintro x ⟨t, ht, hW⟩; classical
    let S := (Finset.range J).filter (fun j ↦ a₀ * (2 : ℝ) ^ j ≤ t)
    have hSne : S.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJ, by simpa using ht.1⟩⟩
    let j := S.max' hSne
    have hjS := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hjS.1, le_trans hjS.2 ht.2⟩) ⟨t, ⟨hjS.2, ?_⟩, hW⟩
    by_cases hsucc : j + 1 < J
    · have hgt : ¬ a₀ * (2 : ℝ) ^ (j + 1) ≤ t := fun h ↦
        Nat.not_succ_le_self j (Finset.le_max' S (j + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc, h⟩))
      rw [pow_succ'] at hgt; linarith
    · have hEq : j + 1 = J := by have := Finset.mem_range.mp hjS.1; omega
      have h2 : 2 * (a₀ * (2 : ℝ) ^ j) = a₀ * (2 : ℝ) ^ J := by rw [← hEq, pow_succ']; ring
      linarith [ht.2]
  calc P.real {x : Fin n → ℝ | ∃ t ∈ Set.Icc a₀ B, lam < stdUniformEmpiricalProcess n x t}
      ≤ ∑ j ∈ idx, P.real {x : Fin n → ℝ | ∃ t ∈ Set.Icc (a₀ * (2 : ℝ) ^ j)
          (2 * (a₀ * (2 : ℝ) ^ j)), lam < stdUniformEmpiricalProcess n x t} :=
        le_trans (measureReal_mono hsub (measure_ne_top P _)) (measureReal_biUnion_finset_le _ _)
    _ ≤ (idx.card : ℝ) * bound := by simpa using Finset.sum_le_sum hstep
    _ ≤ (J : ℝ) * bound := by
        gcongr
        exact_mod_cast (by simpa [Finset.card_range] using
          Finset.card_filter_le (Finset.range J) _ : idx.card ≤ J)

private lemma boundary_zone1_bound {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 16 ≤ lam)
    (ht1 : 1 / ((n : ℝ) * lam) ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) (1 / ((n : ℝ) * lam)),
          lam < stdUniformEmpiricalProcess n x t} ≤ 1 / lam := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam_pos : 0 < lam := by linarith
  set t₁ : ℝ := 1 / ((n : ℝ) * lam)
  have hsub1 : {x : Fin n → ℝ | ∃ t ∈ Set.Ioc (0 : ℝ) t₁, lam < stdUniformEmpiricalProcess n x t} ⊆
      {x : Fin n → ℝ | ((1 : ℕ) : ℝ) ≤ ∑ i : Fin n, if x i ≤ t₁ then (1 : ℝ) else 0} := by
    rintro x ⟨t, ⟨ht0, htt1⟩, hW⟩
    change ((1 : ℕ) : ℝ) ≤ _; rw [Nat.cast_one]
    by_contra hlt; push Not at hlt
    have hzero : ∀ i : Fin n, ¬ x i ≤ t₁ := fun i hi ↦ by
      have hle := Finset.single_le_sum (f := fun j : Fin n ↦ if x j ≤ t₁ then (1 : ℝ) else 0)
        (fun j _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i)
      simp only [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hle; linarith
    have hsum0 : (∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [show ¬ x i ≤ t from fun h ↦ hzero i (le_trans h htt1)]
    rw [stdUniformEmpiricalProcess_eq_abs_count_sub hn x t, hsum0,
      zero_sub, abs_neg, abs_of_pos (mul_pos hn_pos ht0)] at hW
    have hden_pos : 0 < Real.sqrt ((n : ℝ) * t * (1 - t)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos hn_pos ht0) (by linarith))
    have hnt_le : (n : ℝ) * t ≤ 1 / lam := by
      have := mul_le_mul_of_nonneg_left htt1 hn_pos.le
      have hrew : (n : ℝ) * t₁ = 1 / lam := by dsimp only [t₁]; field_simp [hn_pos.ne']
      linarith
    have hW_lt : (n : ℝ) * t / Real.sqrt ((n : ℝ) * t * (1 - t)) < lam := by
      rw [div_lt_iff₀ hden_pos]
      have hsq' : ((n : ℝ) * t) ^ 2 < (lam * Real.sqrt ((n : ℝ) * t * (1 - t))) ^ 2 := by
        rw [mul_pow lam, Real.sq_sqrt (mul_nonneg (mul_nonneg hn_pos.le ht0.le) (by linarith))]
        have hnt_pos : 0 < (n : ℝ) * t := mul_pos hn_pos ht0
        have h1t : 1 / 2 ≤ 1 - t := by linarith
        have hnt_lam : (n : ℝ) * t ≤ 1 := by
          have : (1 : ℝ) / lam ≤ 1 := (div_le_one hlam_pos).mpr (by linarith); linarith
        have hlam2 : 2 < lam ^ 2 * (1 - t) := by nlinarith
        nlinarith
      nlinarith [mul_nonneg hn_pos.le ht0.le, mul_nonneg hlam_pos.le hden_pos.le]
    linarith
  have hfact := measureReal_count_ge_le_div_factorial
    (iIndepFun_pi (μ := fun _ : Fin n ↦ uniformMeasure 0 1) fun _ ↦ aemeasurable_id)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) i).map_eq⟩)
    (p := t₁) ⟨by positivity, by linarith⟩ 1
  exact le_trans (measureReal_mono hsub1 (measure_ne_top P _))
    ((show ((n : ℝ) * t₁) ^ 1 / ((1 : ℕ).factorial : ℝ) = 1 / lam by
      dsimp only [t₁]; simp; field_simp [hn_pos.ne']) ▸ hfact)

private lemma boundary_zone2_bound {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 16 ≤ lam)
    (hinv : 1 / (n : ℝ) ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∃ t ∈ Set.Icc (1 / ((n : ℝ) * lam)) (1 / (n : ℝ)),
          lam < stdUniformEmpiricalProcess n x t} ≤
      1 / ((Nat.floor (Real.sqrt (lam / 2))).factorial : ℝ) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam_pos : 0 < lam := by linarith
  set t₁ : ℝ := 1 / ((n : ℝ) * lam)
  set k₂ : ℕ := Nat.floor (Real.sqrt (lam / 2))
  have hsub2 : {x : Fin n → ℝ | ∃ t ∈ Set.Icc t₁ (1 / (n : ℝ)),
        lam < stdUniformEmpiricalProcess n x t} ⊆
      {x : Fin n → ℝ | (k₂ : ℝ) ≤ ∑ i : Fin n, if x i ≤ 1 / (n : ℝ) then (1 : ℝ) else 0} := by
    rintro x ⟨t, ⟨ht1, ht2⟩, hW⟩; change (k₂ : ℝ) ≤ _
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
    rw [stdUniformEmpiricalProcess_eq_abs_count_sub hn x t] at hW
    have hden_pos : 0 < Real.sqrt ((n : ℝ) * t * (1 - t)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos hn_pos ht0) (by linarith))
    have hnt_ge : 1 / lam ≤ (n : ℝ) * t := by
      have := mul_le_mul_of_nonneg_left ht1 hn_pos.le
      have hrew : (n : ℝ) * t₁ = 1 / lam := by dsimp only [t₁]; field_simp [hn_pos.ne']
      linarith
    have hnt_le : (n : ℝ) * t ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht2 hn_pos.le; rwa [mul_one_div_cancel hn_pos.ne'] at this
    have hrad : Real.sqrt (lam / 2) ≤ lam * Real.sqrt ((n : ℝ) * t * (1 - t)) := by
      have hsq : Real.sqrt (lam / 2) ^ 2 ≤ (lam * Real.sqrt ((n : ℝ) * t * (1 - t))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow,
          Real.sq_sqrt (mul_nonneg (mul_nonneg hn_pos.le ht0.le) (by linarith))]
        have h1 : 1 ≤ lam * ((n : ℝ) * t) := by
          have := mul_le_mul_of_nonneg_left hnt_ge hlam_pos.le
          rwa [mul_one_div_cancel hlam_pos.ne'] at this
        have h1a : lam ≤ lam * (lam * ((n : ℝ) * t)) := by nlinarith
        nlinarith [show (1 / 2 : ℝ) ≤ 1 - t by linarith]
      nlinarith [Real.sqrt_nonneg (lam / 2), mul_nonneg hlam_pos.le hden_pos.le]
    have habs : Real.sqrt (lam / 2) <
        |(∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - (n : ℝ) * t| :=
      lt_of_le_of_lt hrad ((lt_div_iff₀ hden_pos).mp hW)
    have hsq_gt : 2 < Real.sqrt (lam / 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    have hcount_nn : 0 ≤ ∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
    have hpos_diff : Real.sqrt (lam / 2) <
        (∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) - (n : ℝ) * t :=
      (lt_abs.mp habs).resolve_right (by linarith)
    have hmono_count : (∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0) ≤
        ∑ i : Fin n, if x i ≤ 1 / (n : ℝ) then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun i _ ↦ by
        by_cases hi : x i ≤ t
        · have hle := le_trans hi ht2
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hle h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]; split_ifs <;> norm_num
    linarith [Nat.floor_le (Real.sqrt_nonneg (lam / 2)), mul_nonneg hn_pos.le ht0.le]
  have hfact := measureReal_count_ge_le_div_factorial
    (iIndepFun_pi (μ := fun _ : Fin n ↦ uniformMeasure 0 1) fun _ ↦ aemeasurable_id)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) i).map_eq⟩)
    (p := 1 / (n : ℝ)) ⟨by positivity, by linarith⟩ k₂
  exact le_trans (measureReal_mono hsub2 (measure_ne_top P _))
    ((show ((n : ℝ) * (1 / (n : ℝ))) ^ k₂ / (k₂.factorial : ℝ) = 1 / (k₂.factorial : ℝ) by
      rw [mul_one_div_cancel hn_pos.ne', one_pow]) ▸ hfact)

private lemma boundary_zone3_bound {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 16 ≤ lam)
    (h2lam : 2 * (lam ^ 2 / (n : ℝ)) ≤ 1 / 8) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∃ t ∈ Set.Icc (1 / (n : ℝ)) (lam ^ 2 / (n : ℝ)),
          lam < stdUniformEmpiricalProcess n x t} ≤
      ((2 * Nat.ceil lam + 1 : ℕ) : ℝ) * (2 * Real.exp (-lam / 10)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam_pos : 0 < lam := by linarith
  set J₃ : ℕ := 2 * Nat.ceil lam + 1
  have hBJ₃ : lam ^ 2 / (n : ℝ) ≤ (1 / (n : ℝ)) * (2 : ℝ) ^ J₃ := by
    have hlt2 : (Nat.ceil lam : ℝ) ≤ (2 : ℝ) ^ Nat.ceil lam := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil lam)).le
    have hsq : lam ^ 2 ≤ (2 : ℝ) ^ (2 * Nat.ceil lam) := by
      calc lam ^ 2 ≤ ((2 : ℝ) ^ Nat.ceil lam) ^ 2 := by nlinarith [Nat.le_ceil lam]
        _ = (2 : ℝ) ^ (2 * Nat.ceil lam) := by rw [← pow_mul, mul_comm]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (le_trans hsq (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))) hn_pos.le
  refine measureReal_dyadic_shells_le (by omega) hBJ₃ (by positivity) fun j hj ↦ ?_
  set a : ℝ := (1 / (n : ℝ)) * (2 : ℝ) ^ j
  have ha_le : a ≤ lam ^ 2 / (n : ℝ) := (Finset.mem_filter.mp hj).2
  have hsh := measureReal_shell_le hn (a := a) (by positivity) (by linarith) hlam_pos
  set μ : ℝ := (n : ℝ) * (2 * a)
  have hμ_ge : 2 ≤ μ := by
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hμ_eq : μ = 2 * (2 : ℝ) ^ j := by dsimp only [μ, a]; field_simp [hn_pos.ne']
    linarith
  have hsqμ : 1 ≤ Real.sqrt μ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hup_exp : -(lam ^ 2 / (8 * (1 + lam / (6 * Real.sqrt μ)))) ≤ -lam / 10 := by
    rw [neg_div, neg_le_neg_iff]
    have hden_le : 8 * (1 + lam / (6 * Real.sqrt μ)) ≤ 8 * (1 + lam / 6) := by
      have hdiv : lam / (6 * Real.sqrt μ) ≤ lam / 6 :=
        div_le_div_of_nonneg_left hlam_pos.le (by norm_num) (by linarith)
      linarith
    exact le_trans (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith)
      (div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) hden_le)
  calc (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
          {x : Fin n → ℝ | ∃ t ∈ Set.Icc a (2 * a), lam < stdUniformEmpiricalProcess n x t}
      ≤ Real.exp (-(lam ^ 2 / (8 * (1 + lam / (6 * Real.sqrt μ))))) + Real.exp (-lam ^ 2 / 8) := hsh
    _ ≤ Real.exp (-lam / 10) + Real.exp (-lam / 10) :=
        add_le_add (Real.exp_le_exp.mpr hup_exp) (Real.exp_le_exp.mpr (by nlinarith))
    _ = 2 * Real.exp (-lam / 10) := by ring

private lemma boundary_zone4_bound {n J₄ : ℕ} (hn : 1 ≤ n) (hJ₄ : 1 ≤ J₄)
    {δ lam : ℝ} (hlam : 16 ≤ lam) (hδ1 : 2 * δ ≤ 1 / 8)
    (hδJ : δ ≤ (lam ^ 2 / (n : ℝ)) * (2 : ℝ) ^ J₄) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | ∃ t ∈ Set.Icc (lam ^ 2 / (n : ℝ)) δ,
          lam < stdUniformEmpiricalProcess n x t} ≤
      (J₄ : ℝ) * (2 * Real.exp (-lam ^ 2 / 10)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam_pos : 0 < lam := by linarith
  refine measureReal_dyadic_shells_le hJ₄ hδJ (by positivity) fun j hj ↦ ?_
  set b : ℝ := (lam ^ 2 / (n : ℝ)) * (2 : ℝ) ^ j
  have hb_le : b ≤ δ := (Finset.mem_filter.mp hj).2
  have hsh := measureReal_shell_le hn (a := b) (by positivity) (by linarith) hlam_pos
  set μ : ℝ := (n : ℝ) * (2 * b)
  have hμ_ge : 2 * lam ^ 2 ≤ μ := by
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hμ_eq : μ = 2 * lam ^ 2 * (2 : ℝ) ^ j := by dsimp only [μ, b]; field_simp [hn_pos.ne']
    nlinarith [sq_nonneg lam]
  have hsqμ : lam ≤ Real.sqrt μ := by
    rw [← Real.sqrt_sq hlam_pos.le]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg lam])
  have hup_exp : -(lam ^ 2 / (8 * (1 + lam / (6 * Real.sqrt μ)))) ≤ -lam ^ 2 / 10 := by
    rw [neg_div, neg_le_neg_iff]
    have hfrac : lam / (6 * Real.sqrt μ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) (by linarith)
  calc (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
          {x : Fin n → ℝ | ∃ t ∈ Set.Icc b (2 * b), lam < stdUniformEmpiricalProcess n x t}
      ≤ Real.exp (-(lam ^ 2 / (8 * (1 + lam / (6 * Real.sqrt μ))))) + Real.exp (-lam ^ 2 / 8) := hsh
    _ ≤ Real.exp (-lam ^ 2 / 10) + Real.exp (-lam ^ 2 / 10) :=
        add_le_add (Real.exp_le_exp.mpr hup_exp)
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam]))
    _ = 2 * Real.exp (-lam ^ 2 / 10) := by ring

private lemma left_boundary_bound {n J₄ : ℕ} (hn : 1 ≤ n) (hJ₄ : 1 ≤ J₄)
    {δ lam : ℝ} (hlam : 16 ≤ lam) (hδ1 : 2 * δ ≤ 1 / 8)
    (hlam_le : lam ^ 2 / (n : ℝ) ≤ δ) (hδJ : δ ≤ (lam ^ 2 / (n : ℝ)) * (2 : ℝ) ^ J₄) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
          ∃ t ∈ Set.Ioc (0 : ℝ) δ, lam < stdUniformEmpiricalProcess n x t} ≤
      1 / lam + 1 / ((Nat.floor (Real.sqrt (lam / 2))).factorial : ℝ) +
        ((2 * Nat.ceil lam + 1 : ℕ) : ℝ) * (2 * Real.exp (-lam / 10)) +
        (J₄ : ℝ) * (2 * Real.exp (-lam ^ 2 / 10)) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv_le_lam2 : 1 / (n : ℝ) ≤ lam ^ 2 / (n : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  have ht1_le_half : 1 / ((n : ℝ) * lam) ≤ 1 / 2 := by
    have : 1 / ((n : ℝ) * lam) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    linarith
  let E₁ : Set (Fin n → ℝ) :=
    {x | ∃ t ∈ Set.Ioc (0 : ℝ) (1 / ((n : ℝ) * lam)), lam < stdUniformEmpiricalProcess n x t}
  let E₂ : Set (Fin n → ℝ) :=
    {x | ∃ t ∈ Set.Icc (1 / ((n : ℝ) * lam)) (1 / (n : ℝ)), lam < stdUniformEmpiricalProcess n x t}
  let E₃ : Set (Fin n → ℝ) :=
    {x | ∃ t ∈ Set.Icc (1 / (n : ℝ)) (lam ^ 2 / (n : ℝ)), lam < stdUniformEmpiricalProcess n x t}
  let E₄ : Set (Fin n → ℝ) :=
    {x | ∃ t ∈ Set.Icc (lam ^ 2 / (n : ℝ)) δ, lam < stdUniformEmpiricalProcess n x t}
  have hcover : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∃ t ∈ Set.Ioc (0 : ℝ) δ, lam < stdUniformEmpiricalProcess n x t} ⊆
      E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    rintro x ⟨_, t, ⟨ht0, htδ⟩, hW⟩
    by_cases h1 : t ≤ 1 / ((n : ℝ) * lam)
    · exact Or.inl (Or.inl (Or.inl ⟨t, ⟨ht0, h1⟩, hW⟩))
    · by_cases h2 : t ≤ 1 / (n : ℝ)
      · exact Or.inl (Or.inl (Or.inr ⟨t, ⟨le_of_not_ge h1, h2⟩, hW⟩))
      · by_cases h3 : t ≤ lam ^ 2 / (n : ℝ)
        · exact Or.inl (Or.inr ⟨t, ⟨le_of_not_ge h2, h3⟩, hW⟩)
        · exact Or.inr ⟨t, ⟨le_of_not_ge h3, htδ⟩, hW⟩
  have hP1 := boundary_zone1_bound hn hlam ht1_le_half
  have hP2 := boundary_zone2_bound hn hlam (by linarith)
  have hP3 := boundary_zone3_bound hn hlam (by linarith)
  have hP4 := boundary_zone4_bound hn hJ₄ hlam hδ1 hδJ
  have hu3 := measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃
  have hu2 := measureReal_union_le (μ := P) E₁ E₂
  have hu4 := measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃) E₄
  have hmono := measureReal_mono hcover (measure_ne_top P _)
  linarith

/-- **Boundary Negligibility of the Standardized Uniform Empirical Process**: with
$\delta_n = (\log n)^4 / n$ and $\lambda_n = \sqrt{\frac{3}{2} \log \log n}$, the probability
under $\mathrm{Uniform}(0, 1)^{\otimes n}$ that $W_n(x, t) > \lambda_n$ at some point in the
boundary region $(0, \delta_n] \cup [1 - \delta_n, 1)$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_measureReal_stdUniformEmpiricalSup_boundary :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {x : Fin n → ℝ | (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
          ∃ t ∈ Set.Ioc (0 : ℝ) ((Real.log (n : ℝ)) ^ 4 / (n : ℝ)) ∪
              Set.Ico (1 - (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) 1,
            Real.sqrt ((3 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) <
              stdUniformEmpiricalProcess n x t})
      atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ)) ^ 4 / (n : ℝ)
  let lam : ℕ → ℝ := fun n ↦ Real.sqrt ((3 / 2 : ℝ) * Real.log (Real.log (n : ℝ)))
  let B : ℕ → ℝ := fun n ↦
    2 * (1 / lam n + 1 / (Real.sqrt (lam n / 2) - 1) +
      (4 * lam n + 6) * Real.exp (-lam n / 10) +
      (16 * Real.log (Real.log (n : ℝ)) + 10) * (Real.log (n : ℝ)) ^ (-(3 / 20 : ℝ)))
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlam_top : Tendsto lam atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by norm_num) hloglog)
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero, δ] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hB_zero : Tendsto B atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ 1 / lam n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlam_top
    have ht2 : Tendsto (fun n ↦ 1 / (Real.sqrt (lam n / 2) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_div_const (by norm_num) hlam_top)).atTop_add
          tendsto_const_nhds)
    have ht3 : Tendsto (fun n ↦ (4 * lam n + 6) * Real.exp (-lam n / 10)) atTop (𝓝 0) := by
      have hu : Tendsto (fun n ↦ lam n / 10) atTop atTop :=
        Tendsto.atTop_div_const (by norm_num) hlam_top
      have hcomb : Tendsto (fun n ↦ 40 * ((lam n / 10) ^ 1 * Real.exp (-(lam n / 10))) +
          6 * Real.exp (-(lam n / 10))) atTop (𝓝 0) := by
        simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul 40).add
          ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hu).const_mul 6)
      exact hcomb.congr fun n ↦ by rw [pow_one, neg_div]; ring
    have ht4 : Tendsto (fun n : ℕ ↦
        (16 * Real.log (Real.log (n : ℝ)) + 10) * (Real.log (n : ℝ)) ^ (-(3 / 20 : ℝ)))
        atTop (𝓝 0) := by
      have hr : (0 : ℝ) < 3 / 20 := by norm_num
      have h1 : Tendsto
          (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ (3 / 20 : ℝ))
          atTop (𝓝 0) := ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp hlog
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Real.log (n : ℝ)) ^ (3 / 20 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hr).comp hlog)
      have hcomb : Tendsto (fun n : ℕ ↦
          16 * (Real.log (Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ (3 / 20 : ℝ)) +
          10 * (1 / (Real.log (n : ℝ)) ^ (3 / 20 : ℝ))) atTop (𝓝 0) := by
        simpa using (h1.const_mul 16).add (h0.const_mul 10)
      refine hcomb.congr' ((hlog.eventually_gt_atTop 0).mono fun n hln ↦ ?_)
      dsimp only; rw [Real.rpow_neg hln.le]; ring
    simpa only [add_zero, mul_zero, B] using (((ht1.add ht2).add ht3).add ht4).const_mul 2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hB_zero
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      (3 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (Real.log (n : ℝ)) ^ 4 := by
    have hrat : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hlog
    filter_upwards [(tendsto_order.mp hrat).2 (1 / 2) (by norm_num),
      hlog.eventually_ge_atTop 2] with n h1 h2
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ (1 / 2) * Real.log (n : ℝ) := by
      have := (div_lt_iff₀ (by linarith : 0 < Real.log (n : ℝ))).mp h1; linarith
    have hpow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by
      have : 1 ≤ Real.log (n : ℝ) ^ 3 := one_le_pow₀ (by linarith); nlinarith
    nlinarith
  filter_upwards [eventually_ge_atTop 1, hlam_top.eventually_ge_atTop 16,
      ((tendsto_order.mp hδ_zero).2 (1 / 16) (by norm_num)).mono fun _ h ↦ h.le,
      hlog.eventually_ge_atTop 2, hloglog.eventually_ge_atTop 1, hev_ratio]
    with n hn hlam hδ_le hln hll hrat
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hδ0 : 0 < δ n := div_pos (pow_pos hln_pos 4) (Nat.cast_pos.mpr hn)
  let LeftEvt : Set (Fin n → ℝ) :=
    {x | (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∃ t ∈ Set.Ioc (0 : ℝ) (δ n),
      lam n < stdUniformEmpiricalProcess n x t}
  let RightEvt : Set (Fin n → ℝ) :=
    {x | (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧ ∃ t ∈ Set.Ico (1 - δ n) 1,
      lam n < stdUniformEmpiricalProcess n x t}
  have hsplit : {x : Fin n → ℝ | (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∃ t ∈ Set.Ioc (0 : ℝ) (δ n) ∪ Set.Ico (1 - δ n) 1,
        lam n < stdUniformEmpiricalProcess n x t} ⊆ LeftEvt ∪ RightEvt := by
    rintro x ⟨hx, t, ht | ht, hW⟩
    · exact Or.inl ⟨hx, t, ht, hW⟩
    · exact Or.inr ⟨hx, t, ht, hW⟩
  let eRefl : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv
  have hright_sub : RightEvt ⊆ eRefl ⁻¹' LeftEvt := by
    rintro x ⟨hx, t, ht, hW⟩
    exact ⟨fun i ↦ show 0 < 1 - x i ∧ 1 - x i < 1 from
        ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩,
      stdUniformEmpiricalSup_right_le_left_reflect hn x ⟨hδ0, by linarith⟩ ht hW⟩
  have hright_le : P.real RightEvt ≤ P.real LeftEvt :=
    le_trans (measureReal_mono hright_sub (measure_ne_top P _)) (by
      rw [Measure.real_def, Measure.real_def,
        (measurePreserving_pi _ _ fun _ ↦
          measurePreserving_one_sub_uniformMeasure).measure_preimage_equiv LeftEvt])
  have hlam_sq : lam n ^ 2 = (3 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) :=
    Real.sq_sqrt (by positivity)
  let m₄ : ℕ := Nat.ceil (2 * Real.log (Real.log (n : ℝ)))
  let J₄ : ℕ := 4 * m₄ + 1
  have hδJ : δ n ≤ (lam n ^ 2 / (n : ℝ)) * (2 : ℝ) ^ J₄ := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he
    have h2m : Real.log (n : ℝ) ≤ (2 : ℝ) ^ m₄ := by
      have hm : 2 * Real.log (Real.log (n : ℝ)) ≤ (m₄ : ℝ) := Nat.le_ceil _
      calc Real.log (n : ℝ) = Real.exp (Real.log (Real.log (n : ℝ))) := (Real.exp_log hln_pos).symm
        _ ≤ Real.exp ((m₄ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (2 : ℝ) ^ m₄ := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    have hpow4 : (Real.log (n : ℝ)) ^ 4 ≤ (2 : ℝ) ^ J₄ :=
      le_trans (by simpa [← pow_mul, mul_comm] using pow_le_pow_left₀ hln_pos.le h2m 4)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) J₄]) (Nat.cast_nonneg n)
  have hleft := left_boundary_bound hn (by omega : 1 ≤ J₄) hlam (by linarith)
    (by rw [hlam_sq]; exact div_le_div_of_nonneg_right hrat (Nat.cast_nonneg n)) hδJ
  have hterm2 : 1 / ((Nat.floor (Real.sqrt (lam n / 2))).factorial : ℝ) ≤
      1 / (Real.sqrt (lam n / 2) - 1) := by
    have hsq_gt : 2 < Real.sqrt (lam n / 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    have hfl : Real.sqrt (lam n / 2) - 1 < (Nat.floor (Real.sqrt (lam n / 2)) : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.sqrt (lam n / 2))]
    have hfac : (Nat.floor (Real.sqrt (lam n / 2)) : ℝ) ≤
        ((Nat.floor (Real.sqrt (lam n / 2))).factorial : ℝ) := by
      exact_mod_cast Nat.self_le_factorial _
    exact one_div_le_one_div_of_le (by linarith) (le_trans hfl.le hfac)
  have hterm3 : ((2 * Nat.ceil (lam n) + 1 : ℕ) : ℝ) * (2 * Real.exp (-lam n / 10)) ≤
      (4 * lam n + 6) * Real.exp (-lam n / 10) := by
    have hc : (Nat.ceil (lam n) : ℝ) < lam n + 1 := Nat.ceil_lt_add_one (by linarith)
    have hcast : ((2 * Nat.ceil (lam n) + 1 : ℕ) : ℝ) ≤ 2 * lam n + 3 := by push_cast; linarith
    nlinarith [Real.exp_pos (-lam n / 10)]
  have hterm4 : (J₄ : ℝ) * (2 * Real.exp (-lam n ^ 2 / 10)) ≤
      (16 * Real.log (Real.log (n : ℝ)) + 10) * (Real.log (n : ℝ)) ^ (-(3 / 20 : ℝ)) := by
    have hc : (m₄ : ℝ) < 2 * Real.log (Real.log (n : ℝ)) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hJ4_le : (J₄ : ℝ) ≤ 8 * Real.log (Real.log (n : ℝ)) + 5 := by
      dsimp only [J₄]; push_cast; linarith
    rw [show Real.exp (-lam n ^ 2 / 10) = (Real.log (n : ℝ)) ^ (-(3 / 20 : ℝ)) by
      rw [Real.rpow_def_of_pos hln_pos, hlam_sq]; congr 1; ring]
    nlinarith [Real.rpow_pos_of_pos hln_pos (-(3 / 20 : ℝ))]
  calc P.real {x : Fin n → ℝ | (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
          ∃ t ∈ Set.Ioc (0 : ℝ) (δ n) ∪ Set.Ico (1 - δ n) 1,
            lam n < stdUniformEmpiricalProcess n x t}
      ≤ P.real LeftEvt + P.real RightEvt :=
        le_trans (measureReal_mono hsplit (measure_ne_top P _)) (measureReal_union_le _ _)
    _ ≤ B n := by dsimp only [B]; linarith

end PaperLib.ProbabilityTheory

end
end
