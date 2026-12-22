module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import PaperLib.NumberTheory.Multiplicative.Random.LindebergTail

/-!
# Logarithmic-Barrier Ballot Bound and Dyadic Barrier Moments

Probabilistic infrastructure for critical multiplicative chaos moment bounds, proved completely
under standard Lean axioms:

- logarithmic-barrier ballot inequality for independent mean-zero increments with uniform
  variance and bilateral exponential moment bounds;
- dyadic barrier moment reduction converting truncated first-moment bounds and exponential
  complement-tail bounds into fractional-moment bounds $\mathbb{E}[H^q] \ll ((1 - q)\sqrt{K})^{-q}$.

## Main results

- `PaperLib.RandomMultiplicative.logarithmic_barrier_ballot_bound`:
  ballot bound $\mathbb{P}(\forall k \le n, \sum_{j < k} \xi_j \le a + 2 \log(k + 1))
  \le C (a + 1) / \sqrt{n}$.
- `PaperLib.RandomMultiplicative.integral_rpow_le_of_barrier_family`:
  dyadic Hölder/Jensen reduction from barrier-truncated first-moment bounds to $q$-th moments.

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot
  cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi **8** (2020), e1,
  DOI: `10.1017/fmp.2019.7`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real

namespace PaperLib.RandomMultiplicative

/-! ### 3. Logarithmic-Barrier Ballot Theorem -/

private lemma abs_cube_le_six_exp_sum (x : ℝ) :
    |x| ^ 3 ≤ 6 * (Real.exp x + Real.exp (-x)) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ^ 3 ≤ 6 * Real.exp y := fun y hy ↦ by
    have h1 := Real.sum_le_exp_of_nonneg hy 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
    norm_num at h1
    nlinarith [sq_nonneg y]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [hnonneg x hx, Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]
    linarith [hnonneg (-x) (by linarith), Real.exp_pos x]

private lemma sum_Icc_rpow_neg_three_halves_le (J m : ℕ) (hJ : 2 ≤ J) :
    ∑ k ∈ Finset.Icc J m, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ 3 / Real.sqrt (J : ℝ) := by
  have hstep : ∀ k ∈ Finset.Icc J m,
      ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
        2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ) := fun k hk ↦ by
    have hk2 : 2 ≤ k := hJ.trans (Finset.mem_Icc.mp hk).1
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    set a := Real.sqrt ((k - 1 : ℕ) : ℝ)
    set b := Real.sqrt (k : ℝ)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hkm1_pos
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hk_pos
    have ha2 : a ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt hkm1_pos.le
    have hb2 : b ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by linarith
    have hb3 : (k : ℝ) ^ (3 / 2 : ℝ) = b ^ 3 := by
      rw [show b = (k : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow (k : ℝ),
        ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
      norm_num
    rw [hb3]
    have hident : 2 / a - 2 / b = 2 / (a * b * (a + b)) := by
      have hba : b - a = 1 / (a + b) := by
        rw [eq_div_iff (by positivity)]; linarith
      calc 2 / a - 2 / b = 2 * (b - a) / (a * b) := by field_simp [ha_pos.ne', hb_pos.ne']
        _ = 2 * (1 / (a + b)) / (a * b) := by rw [hba]
        _ = 2 / (a * b * (a + b)) := by
            have hab_ne : a + b ≠ 0 := by positivity
            field_simp [ha_pos.ne', hb_pos.ne', hab_ne]
    rw [hident, ← one_div, div_le_div_iff₀ (pow_pos hb_pos 3) (by positivity)]
    have hle : a * b * (a + b) ≤ 2 * b ^ 3 := by nlinarith
    linarith
  by_cases hJm : m < J
  · have hemp : Finset.Icc J m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  push Not at hJm
  have htelesc : ∀ r : ℕ, J ≤ r →
      ∑ k ∈ Finset.Icc J r, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) =
        2 / Real.sqrt ((J - 1 : ℕ) : ℝ) - 2 / Real.sqrt (r : ℝ) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      simp
    | succ s hs ih =>
      have hIcc : Finset.Icc J (s + 1) = insert (s + 1) (Finset.Icc J s) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : s + 1 ∉ Finset.Icc J s := by simp [Finset.mem_Icc]
      rw [hIcc, Finset.sum_insert hnot, ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hJm1_ge : (J : ℝ) / 2 ≤ ((J - 1 : ℕ) : ℝ) := by
    have h1 : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) (show 1 ≤ J by omega); simpa using this
    have hJ2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  have hsqrt_ratio : 2 / Real.sqrt ((J - 1 : ℕ) : ℝ) ≤ 3 / Real.sqrt (J : ℝ) := by
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
    have hJm1_pos : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < J - 1 by omega)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hJm1_pos) (Real.sqrt_pos.mpr hJpos)]
    have hsq : (2 * Real.sqrt (J : ℝ)) ^ 2 ≤ (3 * Real.sqrt ((J - 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hJpos.le, Real.sq_sqrt hJm1_pos.le]
      linarith
    nlinarith [Real.sqrt_nonneg (J : ℝ), Real.sqrt_nonneg ((J - 1 : ℕ) : ℝ)]
  calc ∑ k ∈ Finset.Icc J m, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹
      ≤ ∑ k ∈ Finset.Icc J m, (2 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 2 / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = 2 / Real.sqrt ((J - 1 : ℕ) : ℝ) - 2 / Real.sqrt (m : ℝ) := htelesc m hJm
    _ ≤ 2 / Real.sqrt ((J - 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ 2 / Real.sqrt (m : ℝ) := by positivity
        linarith
    _ ≤ 3 / Real.sqrt (J : ℝ) := hsqrt_ratio

private lemma sum_range_inv_add_two_sq_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / (((k : ℝ) + 2) ^ 2) ≤ 1 := by
  have hstep : ∀ k ∈ Finset.range m,
      (1 : ℝ) / (((k : ℝ) + 2) ^ 2) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k _ ↦ by
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [show 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) by
      field_simp [h1.ne', h2.ne']; ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have htelesc : ∀ r : ℕ, ∑ k ∈ Finset.range r, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
      1 - 1 / ((r : ℝ) + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc ∑ k ∈ Finset.range m, (1 : ℝ) / (((k : ℝ) + 2) ^ 2)
      ≤ ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
        Finset.sum_le_sum hstep
    _ = 1 - 1 / ((m : ℝ) + 1) := htelesc m
    _ ≤ 1 := by
        have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
        linarith

private lemma ballot_optional_stopping_gap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E₀ a : ℝ} (hE₀ : 0 < E₀) (ha : 0 ≤ a) {n m : ℕ}
    (hm_lt : m < n) {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun (fun j : Fin n ↦ ξ j.val) μ)
    (hmeas : ∀ j < n, Measurable (ξ j))
    (hexp_int : ∀ j < n, Integrable (fun ω ↦ Real.exp (ξ j ω)) μ ∧
      Integrable (fun ω ↦ Real.exp (-ξ j ω)) μ)
    (hmean : ∀ j < n, ∫ ω, ξ j ω ∂μ = 0)
    (hexp_bd : ∀ j < n, ∫ ω, Real.exp (ξ j ω) ∂μ ≤ E₀ ∧ ∫ ω, Real.exp (-ξ j ω) ∂μ ≤ E₀) :
    let u : ℕ → ℝ := fun k ↦ a + 2 * Real.log ((k : ℝ) + 1)
    let W : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, ξ j ω
    let A : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, W j ω ≤ u j}
    ∫ ω, (A m).indicator (fun ω ↦ u m - W m ω) ω ∂μ ≤
      a + 4 * Real.log 2 + 2 * E₀ + 6 * ∑ k ∈ Finset.Icc 1 m, μ.real (A k) / (k : ℝ) := by
  intro u W A
  let B : ℕ → Set Ω := fun k ↦ A k \ A (k + 1)
  have hW_meas : ∀ k ≤ n, Measurable (W k) := fun k hk ↦
    Finset.measurable_sum _ fun j hj ↦ hmeas j ((Finset.mem_range.mp hj).trans_le hk)
  have hA_meas : ∀ k ≤ n, MeasurableSet (A k) := fun k hk ↦ by
    have heq : A k = ⋂ j ∈ Finset.range (k + 1), {ω | W j ω ≤ u j} := by
      ext ω; simp [A, Finset.mem_range]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j hj ↦
      measurableSet_le (hW_meas j (by have := Finset.mem_range.mp hj; omega)) measurable_const
  have hB_meas : ∀ k < n, MeasurableSet (B k) := fun k hk ↦
    (hA_meas k hk.le).diff (hA_meas (k + 1) hk)
  have hA_zero : A 0 = Set.univ := by
    ext ω; simp [A, W, u, ha]
  have hA_anti : ∀ k, A (k + 1) ⊆ A k := fun k ω hω j hj ↦ hω j (hj.trans (Nat.le_succ k))
  have hξ_int3 : ∀ j < n, Integrable (fun ω ↦ |ξ j ω| ^ 3) μ := fun j hj ↦
    (((hexp_int j hj).1.add (hexp_int j hj).2).const_mul 6).mono'
      ((continuous_abs.measurable.comp (hmeas j hj)).pow_const 3).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact abs_cube_le_six_exp_sum (ξ j ω))
  have hξ_int1 : ∀ j < n, Integrable (ξ j) μ := fun j hj ↦
    ((hξ_int3 j hj).add (integrable_const 1)).mono' (hmeas j hj).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|ξ j ω| - 1), abs_nonneg (ξ j ω)])
  have hW_int : ∀ k ≤ n, Integrable (W k) μ := fun k hk ↦
    integrable_finsetSum _ fun j hj ↦ hξ_int1 j ((Finset.mem_range.mp hj).trans_le hk)
  -- Independence of A_k and ξ_k for k < n
  have hind_A_ξ : ∀ k < n, IndepFun ((A k).indicator (fun _ ↦ (1 : ℝ))) (ξ k) μ := fun k hk ↦ by
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < k
    let k₀ : Fin n := ⟨k, hk⟩
    have hk₀_not : k₀ ∉ S := by simp [S, k₀]
    have h1 := hind.indepFun_finset S {k₀} (Finset.disjoint_singleton_right.mpr hk₀_not)
      (fun j ↦ hmeas j.val j.isLt)
    let evalA : (S → ℝ) → ℝ := fun g ↦
      ({g : S → ℝ | ∀ r ≤ k, ∑ j : S with j.val.val < r, g j ≤ u r}).indicator
        (fun _ ↦ (1 : ℝ)) g
    have hevalA_meas : Measurable evalA := by
      refine measurable_const.indicator ?_
      have heq : {g : S → ℝ | ∀ r ≤ k, ∑ j : S with j.val.val < r, g j ≤ u r} =
          ⋂ r ∈ Finset.range (k + 1), {g : S → ℝ | ∑ j : S with j.val.val < r, g j ≤ u r} := by
        ext g; simp [Finset.mem_range]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun r _ ↦
        measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
          measurable_const
    have hcomp := h1.comp hevalA_meas
      (measurable_pi_apply (X := fun _ : ({k₀} : Finset (Fin n)) ↦ ℝ)
        ⟨k₀, Finset.mem_singleton_self k₀⟩)
    refine hcomp.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Function.comp_apply, evalA]
    have hiff : (∀ r ≤ k, ∑ j : S with j.val.val < r, ξ j.val.val ω ≤ u r) ↔ ω ∈ A k := by
      refine forall₂_congr fun r hr ↦ ?_
      have hsum_eq : ∑ j : S with j.val.val < r, ξ j.val.val ω = W r ω := by
        dsimp only [W]
        refine Finset.sum_nbij (fun j : S ↦ j.val.val) (fun j hj ↦ by
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun j₁ _ j₂ _ h ↦ Subtype.ext (Fin.ext h))
          (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
        have hi_lt_r : i < r := Finset.mem_range.mp hi
        have hi_lt_k : i < k := hi_lt_r.trans_le hr
        have hi_lt_n : i < n := hi_lt_k.trans hk
        refine ⟨⟨⟨i, hi_lt_n⟩, by simp [S, hi_lt_k]⟩, ?_, rfl⟩
        simp [hi_lt_r]
      rw [hsum_eq]
    by_cases hω : ω ∈ A k
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mpr hω)]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hiff.mp hω)]
  -- Pointwise optional stopping identity on Finset.range m
  have hopt_pt : ∀ ω, (A m).indicator (W m) ω +
        ∑ k ∈ Finset.range m, (B k).indicator (W (k + 1)) ω =
      ∑ j ∈ Finset.range m, (A j).indicator (fun _ ↦ (1 : ℝ)) ω * ξ j ω := fun ω ↦ by
    have hind_sum : ∀ r : ℕ, (A r).indicator (W r) ω +
          ∑ k ∈ Finset.range r, (B k).indicator (W (k + 1)) ω =
        ∑ j ∈ Finset.range r, (A j).indicator (fun _ ↦ (1 : ℝ)) ω * ξ j ω := by
      intro r
      induction r with
      | zero => simp [W]
      | succ r ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
        have hWsucc : W (r + 1) ω = W r ω + ξ r ω := by
          simp [W, Finset.sum_range_succ]
        by_cases hr : ω ∈ A r
        · by_cases hr1 : ω ∈ A (r + 1)
          · have hnotB : ω ∉ B r := fun h ↦ h.2 hr1
            simp [Set.indicator_of_mem hr, Set.indicator_of_mem hr1,
              Set.indicator_of_notMem hnotB, hWsucc]
            ring
          · have hB : ω ∈ B r := ⟨hr, hr1⟩
            simp [Set.indicator_of_mem hr, Set.indicator_of_notMem hr1,
              Set.indicator_of_mem hB, hWsucc]
            ring
        · have hr1 : ω ∉ A (r + 1) := fun h ↦ hr (hA_anti r h)
          have hnotB : ω ∉ B r := fun h ↦ hr h.1
          simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr1,
            Set.indicator_of_notMem hnotB]
    exact hind_sum m
  -- Expectation of RHS = 0
  have hopt_int : (∫ ω, (A m).indicator (W m) ω ∂μ) +
      ∑ k ∈ Finset.range m, ∫ ω, (B k).indicator (W (k + 1)) ω ∂μ = 0 := by
    have hstep1 : ∫ ω, ((A m).indicator (W m) ω +
        ∑ k ∈ Finset.range m, (B k).indicator (W (k + 1)) ω) ∂μ =
        (∫ ω, (A m).indicator (W m) ω ∂μ) +
          ∑ k ∈ Finset.range m, ∫ ω, (B k).indicator (W (k + 1)) ω ∂μ := by
      rw [integral_add ((hW_int m hm_lt.le).indicator (hA_meas m hm_lt.le))
        (integrable_finsetSum _ fun k hk ↦
          (hW_int (k + 1) (by have := Finset.mem_range.mp hk; omega)).indicator
            (hB_meas k ((Finset.mem_range.mp hk).trans hm_lt))),
        integral_finsetSum _ fun k hk ↦
          (hW_int (k + 1) (by have := Finset.mem_range.mp hk; omega)).indicator
            (hB_meas k ((Finset.mem_range.mp hk).trans hm_lt))]
    rw [← hstep1]
    have hcongr : (fun ω ↦ (A m).indicator (W m) ω +
        ∑ k ∈ Finset.range m, (B k).indicator (W (k + 1)) ω) =
        fun ω ↦ ∑ j ∈ Finset.range m, (A j).indicator (fun _ ↦ (1 : ℝ)) ω * ξ j ω :=
      funext hopt_pt
    rw [hcongr, integral_finsetSum _ fun j hj ↦ by
      have hjn : j < n := (Finset.mem_range.mp hj).trans hm_lt
      have heq : (fun ω ↦ (A j).indicator (fun _ ↦ (1 : ℝ)) ω * ξ j ω) =
          (A j).indicator (ξ j) := funext fun ω ↦ by
            by_cases h : ω ∈ A j <;> simp [h]
      rw [heq]
      exact (hξ_int1 j hjn).indicator (hA_meas j hjn.le)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j < n := (Finset.mem_range.mp hj).trans hm_lt
    have hm := (hind_A_ξ j hjn).integral_mul_eq_mul_integral
      ((measurable_const.indicator (hA_meas j hjn.le)).aestronglyMeasurable)
      (hmeas j hjn).aestronglyMeasurable
    simp only [Pi.mul_apply] at hm
    rw [hm, hmean j hjn, mul_zero]
  -- Upper bound on ∫ (u_m - W_m) * 1_{A_m}
  have hgap_bd : ∫ ω, (A m).indicator (fun ω ↦ u m - W m ω) ω ∂μ ≤
      a + 4 * Real.log 2 + 2 * E₀ + 6 * ∑ k ∈ Finset.Icc 1 m, μ.real (A k) / (k : ℝ) := by
    have hpart_prob : μ.real (A m) + ∑ k ∈ Finset.range m, μ.real (B k) = 1 := by
      have ht : ∀ r ≤ m, μ.real (A r) + ∑ k ∈ Finset.range r, μ.real (B k) = 1 := by
        intro r hr
        induction r with
        | zero => simp [hA_zero]
        | succ r ihr =>
          rw [Finset.sum_range_succ]
          have hBprob : μ.real (B r) = μ.real (A r) - μ.real (A (r + 1)) := by
            dsimp only [B]
            rw [measureReal_sdiff (hA_anti r) (hA_meas (r + 1) (by omega))]
          linarith [ihr (Nat.le_of_succ_le hr)]
      exact ht m le_rfl
    have hgap_eq : ∫ ω, (A m).indicator (fun ω ↦ u m - W m ω) ω ∂μ =
        u m * μ.real (A m) + ∑ k ∈ Finset.range m, ∫ ω, (B k).indicator (W (k + 1)) ω ∂μ := by
      have heq : (A m).indicator (fun ω ↦ u m - W m ω) =
          fun ω ↦ (A m).indicator (fun _ ↦ u m) ω - (A m).indicator (W m) ω :=
        funext fun ω ↦ by by_cases h : ω ∈ A m <;> simp [h]
      rw [heq, integral_sub ((integrable_const (u m)).indicator (hA_meas m hm_lt.le))
        ((hW_int m hm_lt.le).indicator (hA_meas m hm_lt.le)),
        integral_indicator (hA_meas m hm_lt.le), setIntegral_const, smul_eq_mul, mul_comm]
      linarith
    -- Pointwise bound on B_k: W(k+1) ≤ u_k + 4 log(k+2) + 2 exp(ξ_k) / (k+2)^2
    have hBk_bd : ∀ k ∈ Finset.range m,
        ∫ ω, (B k).indicator (W (k + 1)) ω ∂μ ≤
          (u k + 4 * Real.log ((k : ℝ) + 2)) * μ.real (B k) +
            2 * E₀ / (((k : ℝ) + 2) ^ 2) := fun k hk ↦ by
      have hkm : k < m := Finset.mem_range.mp hk
      have hkn : k < n := hkm.trans hm_lt
      have hpt : ∀ ω, (B k).indicator (W (k + 1)) ω ≤
          (B k).indicator (fun _ ↦ u k + 4 * Real.log ((k : ℝ) + 2)) ω +
            2 * Real.exp (ξ k ω) / (((k : ℝ) + 2) ^ 2) := fun ω ↦ by
        by_cases hω : ω ∈ B k
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
          have hWk : W k ω ≤ u k := hω.1 k le_rfl
          have hWsucc : W (k + 1) ω = W k ω + ξ k ω := by simp [W, Finset.sum_range_succ]
          have hξ_bd : ξ k ω ≤ 4 * Real.log ((k : ℝ) + 2) +
              2 * Real.exp (ξ k ω) / (((k : ℝ) + 2) ^ 2) := by
            by_cases hbig : ξ k ω ≤ 4 * Real.log ((k : ℝ) + 2)
            · linarith [show 0 ≤ 2 * Real.exp (ξ k ω) / (((k : ℝ) + 2) ^ 2) by positivity]
            · push Not at hbig
              have hhalf : Real.log (((k : ℝ) + 2) ^ 2) < ξ k ω / 2 := by
                rw [Real.log_pow]; push_cast; linarith
              have hexp1 : ((k : ℝ) + 2) ^ 2 < Real.exp (ξ k ω / 2) := by
                rwa [Real.log_lt_iff_lt_exp (by positivity)] at hhalf
              have hexp2 : ξ k ω / 2 ≤ Real.exp (ξ k ω / 2) := by
                linarith [Real.add_one_le_exp (ξ k ω / 2)]
              have hprod : ξ k ω * ((k : ℝ) + 2) ^ 2 ≤ 2 * Real.exp (ξ k ω) := by
                have hmul := mul_le_mul (by linarith : ξ k ω ≤ 2 * Real.exp (ξ k ω / 2))
                  hexp1.le (by positivity) (by positivity)
                have hsq : Real.exp (ξ k ω / 2) * Real.exp (ξ k ω / 2) = Real.exp (ξ k ω) := by
                  rw [← Real.exp_add]; ring_nf
                nlinarith
              have hdiv : ξ k ω ≤ 2 * Real.exp (ξ k ω) / (((k : ℝ) + 2) ^ 2) :=
                (le_div_iff₀ (by positivity)).mpr hprod
              have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
              linarith
          linarith
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_add]
          positivity
      have hint_r : Integrable (fun ω ↦
          (B k).indicator (fun _ ↦ u k + 4 * Real.log ((k : ℝ) + 2)) ω +
            2 * Real.exp (ξ k ω) / (((k : ℝ) + 2) ^ 2)) μ :=
        ((integrable_const _).indicator (hB_meas k hkn)).add
          (((hexp_int k hkn).1.const_mul 2).div_const _)
      calc ∫ ω, (B k).indicator (W (k + 1)) ω ∂μ
          ≤ ∫ ω, ((B k).indicator (fun _ ↦ u k + 4 * Real.log ((k : ℝ) + 2)) ω +
              2 * Real.exp (ξ k ω) / (((k : ℝ) + 2) ^ 2)) ∂μ :=
            integral_mono ((hW_int (k + 1) hkn).indicator (hB_meas k hkn)) hint_r hpt
        _ = (u k + 4 * Real.log ((k : ℝ) + 2)) * μ.real (B k) +
              2 * (∫ ω, Real.exp (ξ k ω) ∂μ) / (((k : ℝ) + 2) ^ 2) := by
            rw [integral_add ((integrable_const _).indicator (hB_meas k hkn))
              (((hexp_int k hkn).1.const_mul 2).div_const _),
              integral_indicator (hB_meas k hkn), setIntegral_const, smul_eq_mul, mul_comm,
              integral_div, integral_const_mul]
        _ ≤ (u k + 4 * Real.log ((k : ℝ) + 2)) * μ.real (B k) +
              2 * E₀ / (((k : ℝ) + 2) ^ 2) := by
            gcongr; exact (hexp_bd k hkn).1
    -- Summation by parts for log terms
    have hsum_log1 : 2 * Real.log ((m : ℝ) + 1) * μ.real (A m) +
        ∑ k ∈ Finset.range m, 2 * Real.log ((k : ℝ) + 1) * μ.real (B k) ≤
        2 * ∑ k ∈ Finset.Icc 1 m, μ.real (A k) / (k : ℝ) := by
      have ht : ∀ r ≤ m, 2 * Real.log ((r : ℝ) + 1) * μ.real (A r) +
          ∑ k ∈ Finset.range r, 2 * Real.log ((k : ℝ) + 1) * μ.real (B k) =
          ∑ k ∈ Finset.Icc 1 r,
            2 * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) * μ.real (A k) := by
        intro r hr
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ]
          have hBprob : μ.real (B r) = μ.real (A r) - μ.real (A (r + 1)) := by
            dsimp only [B]
            rw [measureReal_sdiff (hA_anti r) (hA_meas (r + 1) (by omega))]
          have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r + 1 ∉ Finset.Icc 1 r := by simp [Finset.mem_Icc]
          rw [hIcc, Finset.sum_insert hnot, ← ihr (Nat.le_of_succ_le hr), hBprob]
          push_cast
          ring
      rw [ht m le_rfl, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hlog_step : Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (k : ℝ) + 1) hk_pos)
        rw [Real.log_div (by positivity) hk_pos.ne'] at h1
        have h2 : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
        linarith
      calc 2 * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) * μ.real (A k)
          ≤ 2 * (1 / (k : ℝ)) * μ.real (A k) := by
            gcongr
        _ = 2 * (μ.real (A k) / (k : ℝ)) := by ring
    have hsum_log2 : ∑ k ∈ Finset.range m, 4 * Real.log ((k : ℝ) + 2) * μ.real (B k) ≤
        4 * Real.log 2 + 4 * ∑ k ∈ Finset.Icc 1 m, μ.real (A k) / (k : ℝ) := by
      have ht : ∀ r ≤ m, 4 * Real.log ((r : ℝ) + 2) * μ.real (A r) +
          ∑ k ∈ Finset.range r, 4 * Real.log ((k : ℝ) + 2) * μ.real (B k) =
          4 * Real.log 2 + ∑ k ∈ Finset.Icc 1 r,
            4 * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) * μ.real (A k) := by
        intro r hr
        induction r with
        | zero => simp [hA_zero]
        | succ r ihr =>
          rw [Finset.sum_range_succ]
          have hBprob : μ.real (B r) = μ.real (A r) - μ.real (A (r + 1)) := by
            dsimp only [B]
            rw [measureReal_sdiff (hA_anti r) (hA_meas (r + 1) (by omega))]
          have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r + 1 ∉ Finset.Icc 1 r := by simp [Finset.mem_Icc]
          rw [hIcc, Finset.sum_insert hnot]
          have hrec := ihr (Nat.le_of_succ_le hr)
          rw [hBprob]
          have hcast1 : ((r + 1 : ℕ) : ℝ) + 1 = (r : ℝ) + 2 := by push_cast; ring
          have hcast2 : ((r + 1 : ℕ) : ℝ) + 2 = (r : ℝ) + 3 := by push_cast; ring
          rw [hcast1, hcast2]
          linarith
      have hnn : 0 ≤ 4 * Real.log ((m : ℝ) + 2) * μ.real (A m) :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
          measureReal_nonneg
      have hsum_le : ∑ k ∈ Finset.Icc 1 m,
          4 * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) * μ.real (A k) ≤
          4 * ∑ k ∈ Finset.Icc 1 m, μ.real (A k) / (k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hlog_step : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / (k : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos
            (div_pos (by positivity : 0 < (k : ℝ) + 2) (by positivity : 0 < (k : ℝ) + 1))
          rw [Real.log_div (by positivity) (by positivity)] at h1
          have h2 : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
            field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
          have h3 : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hk_pos (by linarith)
          linarith
        calc 4 * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) * μ.real (A k)
            ≤ 4 * (1 / (k : ℝ)) * μ.real (A k) := by gcongr
          _ = 4 * (μ.real (A k) / (k : ℝ)) := by ring
      linarith [ht m le_rfl]
    have htail_sum : ∑ k ∈ Finset.range m, 2 * E₀ / (((k : ℝ) + 2) ^ 2) ≤ 2 * E₀ := by
      have heq : ∑ k ∈ Finset.range m, 2 * E₀ / (((k : ℝ) + 2) ^ 2) =
          2 * E₀ * ∑ k ∈ Finset.range m, (1 : ℝ) / (((k : ℝ) + 2) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heq]
      calc 2 * E₀ * ∑ k ∈ Finset.range m, (1 : ℝ) / (((k : ℝ) + 2) ^ 2)
          ≤ 2 * E₀ * 1 :=
            mul_le_mul_of_nonneg_left (sum_range_inv_add_two_sq_le m) (by positivity)
        _ = 2 * E₀ := mul_one _
    have hsum_Bk := Finset.sum_le_sum hBk_bd
    rw [Finset.sum_add_distrib] at hsum_Bk
    have hsplit_u : u m * μ.real (A m) +
        ∑ k ∈ Finset.range m, (u k + 4 * Real.log ((k : ℝ) + 2)) * μ.real (B k) =
        a * (μ.real (A m) + ∑ k ∈ Finset.range m, μ.real (B k)) +
          (2 * Real.log ((m : ℝ) + 1) * μ.real (A m) +
            ∑ k ∈ Finset.range m, 2 * Real.log ((k : ℝ) + 1) * μ.real (B k)) +
          ∑ k ∈ Finset.range m, 4 * Real.log ((k : ℝ) + 2) * μ.real (B k) := by
      simp only [u, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hgap_eq]
    have hsum_comb :
        u m * μ.real (A m) + ∑ k ∈ Finset.range m, ∫ ω, (B k).indicator (W (k + 1)) ω ∂μ ≤
        u m * μ.real (A m) +
          (∑ k ∈ Finset.range m, (u k + 4 * Real.log ((k : ℝ) + 2)) * μ.real (B k) +
            ∑ k ∈ Finset.range m, 2 * E₀ / (((k : ℝ) + 2) ^ 2)) := by
      linarith [hsum_Bk]
    rw [hpart_prob, mul_one] at hsplit_u
    linarith [hsum_comb, hsplit_u, hsum_log1, hsum_log2, htail_sum]
  exact hgap_bd

/-- **Logarithmic-barrier ballot bound:** given $0 < v_{\min} \le v_{\max}$ and $E_0 > 0$, there
exists a constant $C > 0$ depending only on $(v_{\min}, v_{\max}, E_0)$ such that for every
probability measure $\mu$, every $n \ge 1$, every independent sequence $\xi_0, \dots, \xi_{n-1}$
of mean-zero random variables with $\mathrm{Var}(\xi_j) \in [v_{\min}, v_{\max}]$ and
$\mathbb{E}[e^{\pm \xi_j}] \le E_0$, and every $a \ge 0$,
$$\mu\!\left(\forall k \le n,\; \sum_{j < k} \xi_j \le a + 2 \log(k + 1)\right)
  \le C \, \frac{a + 1}{\sqrt{n}}.$$ -/
theorem logarithmic_barrier_ballot_bound {v_min v_max E₀ : ℝ} (hv_min : 0 < v_min)
    (hv_max : v_min ≤ v_max) (hE₀ : 0 < E₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ), 1 ≤ n → ∀ (ξ : ℕ → Ω → ℝ),
      iIndepFun (fun j : Fin n ↦ ξ j.val) μ →
      (∀ j < n, Measurable (ξ j)) →
      (∀ j < n, Integrable (fun ω ↦ Real.exp (ξ j ω)) μ ∧
        Integrable (fun ω ↦ Real.exp (-ξ j ω)) μ) →
      (∀ j < n, ∫ ω, ξ j ω ∂μ = 0) →
      (∀ j < n, v_min ≤ ∫ ω, (ξ j ω) ^ 2 ∂μ ∧ ∫ ω, (ξ j ω) ^ 2 ∂μ ≤ v_max) →
      (∀ j < n, ∫ ω, Real.exp (ξ j ω) ∂μ ≤ E₀ ∧ ∫ ω, Real.exp (-ξ j ω) ∂μ ≤ E₀) →
      ∀ a : ℝ, 0 ≤ a →
        μ.real {ω | ∀ k ≤ n, ∑ j ∈ Finset.range k, ξ j ω ≤ a + 2 * Real.log ((k : ℝ) + 1)} ≤
          C * (a + 1) / Real.sqrt (n : ℝ) := by
  obtain ⟨V₀, hV₀_pos, hLind⟩ :=
    lindeberg_upper_tail_le hv_min hv_max (show 0 < 12 * E₀ by positivity)
  set c_v : ℝ := (2 / 25 : ℝ) * Real.sqrt (v_min / 2)
  have hc_v_pos : 0 < c_v := by positivity
  set J₀ : ℕ := max 2 (Nat.ceil ((450 / c_v) ^ 2))
  have hJ₀_ge2 : 2 ≤ J₀ := le_max_left _ _
  have hJ₀_coeff : 18 / (c_v * Real.sqrt (J₀ : ℝ)) ≤ 4 / 100 := by
    have h1 : (450 / c_v) ^ 2 ≤ (J₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have h2 : 450 / c_v ≤ Real.sqrt (J₀ : ℝ) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr h1
    rw [div_le_iff₀ (by positivity)]
    have h3 : 450 ≤ c_v * Real.sqrt (J₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hc_v_pos.le
      rwa [mul_div_cancel₀ _ hc_v_pos.ne'] at this
    linarith
  set N₀ : ℕ := max 24 (max (Nat.ceil (2 * V₀ / v_min)) (Nat.ceil (20000 / v_min)))
  have hN₀_ge24 : 24 ≤ N₀ := le_max_left _ _
  set K₁ : ℝ := (1 + 4 * Real.log 2 + 2 * E₀ + 6 * (J₀ : ℝ)) / c_v
  have hK₁_pos : 0 < K₁ := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  set C : ℝ := max (Real.sqrt (N₀ : ℝ)) (100 * K₁)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn ↦ ?_⟩
  -- Strong induction on n over all sequences ξ and barriers a on (Ω, μ)
  have hstrong : ∀ n : ℕ, 1 ≤ n →
      ∀ (ξ : ℕ → Ω → ℝ),
        iIndepFun (fun j : Fin n ↦ ξ j.val) μ →
        (∀ j < n, Measurable (ξ j)) →
        (∀ j < n, Integrable (fun ω ↦ Real.exp (ξ j ω)) μ ∧
          Integrable (fun ω ↦ Real.exp (-ξ j ω)) μ) →
        (∀ j < n, ∫ ω, ξ j ω ∂μ = 0) →
        (∀ j < n, v_min ≤ ∫ ω, (ξ j ω) ^ 2 ∂μ ∧ ∫ ω, (ξ j ω) ^ 2 ∂μ ≤ v_max) →
        (∀ j < n, ∫ ω, Real.exp (ξ j ω) ∂μ ≤ E₀ ∧ ∫ ω, Real.exp (-ξ j ω) ∂μ ≤ E₀) →
        ∀ a : ℝ, 0 ≤ a →
          μ.real {ω | ∀ k ≤ n, ∑ j ∈ Finset.range k, ξ j ω ≤ a + 2 * Real.log ((k : ℝ) + 1)} ≤
            C * (a + 1) / Real.sqrt (n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn ξ hind hmeas hexp_int hmean hvar hexp_bd a ha
      by_cases hn_small : n < N₀
      · have hle1 : μ.real {ω | ∀ k ≤ n,
            ∑ j ∈ Finset.range k, ξ j ω ≤ a + 2 * Real.log ((k : ℝ) + 1)} ≤ 1 :=
          measureReal_le_one
        have hsn_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N₀ : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hn_small.le)
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
        have hC_ge : Real.sqrt (N₀ : ℝ) ≤ C := le_max_left _ _
        calc μ.real _ ≤ 1 := hle1
          _ ≤ Real.sqrt (N₀ : ℝ) * (a + 1) / Real.sqrt (n : ℝ) := by
              rw [le_div_iff₀ hsn_pos]; nlinarith
          _ ≤ C * (a + 1) / Real.sqrt (n : ℝ) := by
              gcongr
      push Not at hn_small
      have hn_ge24 : 24 ≤ n := hN₀_ge24.trans hn_small
      set m : ℕ := n / 2
      have hm_ge1 : 1 ≤ m := by omega
      have hm_lt : m < n := by omega
      have hnm_ge : (n : ℝ) / 2 ≤ ((n - m : ℕ) : ℝ) := by
        have : n ≤ 2 * (n - m) := by omega
        have : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      let u : ℕ → ℝ := fun k ↦ a + 2 * Real.log ((k : ℝ) + 1)
      let W : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, ξ j ω
      let A : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, W j ω ≤ u j}
      let B : ℕ → Set Ω := fun k ↦ A k \ A (k + 1)
      have hW_meas : ∀ k ≤ n, Measurable (W k) := fun k hk ↦
        Finset.measurable_sum _ fun j hj ↦ hmeas j ((Finset.mem_range.mp hj).trans_le hk)
      have hA_meas : ∀ k ≤ n, MeasurableSet (A k) := fun k hk ↦ by
        have heq : A k = ⋂ j ∈ Finset.range (k + 1), {ω | W j ω ≤ u j} := by
          ext ω; simp [A, Finset.mem_range]
        rw [heq]
        exact Finset.measurableSet_biInter _ fun j hj ↦
          measurableSet_le (hW_meas j (by have := Finset.mem_range.mp hj; omega)) measurable_const
      have hB_meas : ∀ k < n, MeasurableSet (B k) := fun k hk ↦
        (hA_meas k hk.le).diff (hA_meas (k + 1) hk)
      have hA_zero : A 0 = Set.univ := by
        ext ω; simp [A, W, u, ha]
      have hA_anti : ∀ k, A (k + 1) ⊆ A k := fun k ω hω j hj ↦ hω j (hj.trans (Nat.le_succ k))
      have hξ_int3 : ∀ j < n, Integrable (fun ω ↦ |ξ j ω| ^ 3) μ := fun j hj ↦
        (((hexp_int j hj).1.add (hexp_int j hj).2).const_mul 6).mono'
          ((continuous_abs.measurable.comp (hmeas j hj)).pow_const 3).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact abs_cube_le_six_exp_sum (ξ j ω))
      have hξ_int1 : ∀ j < n, Integrable (ξ j) μ := fun j hj ↦
        ((hξ_int3 j hj).add (integrable_const 1)).mono' (hmeas j hj).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            simp only [Real.norm_eq_abs, Pi.add_apply]
            nlinarith [sq_nonneg (|ξ j ω| - 1), abs_nonneg (ξ j ω)])
      have hW_int : ∀ k ≤ n, Integrable (W k) μ := fun k hk ↦
        integrable_finsetSum _ fun j hj ↦ hξ_int1 j ((Finset.mem_range.mp hj).trans_le hk)
      -- Optional stopping gap bound
      have hgap_bd : ∫ ω, (A m).indicator (fun ω ↦ u m - W m ω) ω ∂μ ≤
          a + 4 * Real.log 2 + 2 * E₀ + 6 * ∑ k ∈ Finset.Icc 1 m, μ.real (A k) / (k : ℝ) :=
        ballot_optional_stopping_gap hE₀ ha hm_lt hind hmeas hexp_int hmean hexp_bd
      -- Bound ∑_{k=1}^m P(A_k)/k using IH for k ≥ J₀
      have hsum_Ak_bd : 6 * ∑ k ∈ Finset.Icc 1 m, μ.real (A k) / (k : ℝ) ≤
          6 * (J₀ : ℝ) + 18 * C * (a + 1) / Real.sqrt (J₀ : ℝ) := by
        have hsplit_set : Finset.Icc 1 m ⊆ Finset.Icc 1 (J₀ - 1) ∪ Finset.Icc J₀ m := by
          intro k hk; simp only [Finset.mem_Icc, Finset.mem_union] at hk ⊢; omega
        have hsum_le : ∑ k ∈ Finset.Icc 1 m, μ.real (A k) / (k : ℝ) ≤
            (∑ k ∈ Finset.Icc 1 (J₀ - 1), μ.real (A k) / (k : ℝ)) +
              ∑ k ∈ Finset.Icc J₀ m, μ.real (A k) / (k : ℝ) := by
          calc ∑ k ∈ Finset.Icc 1 m, μ.real (A k) / (k : ℝ)
              ≤ ∑ k ∈ Finset.Icc 1 (J₀ - 1) ∪ Finset.Icc J₀ m, μ.real (A k) / (k : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsplit_set fun k _ _ ↦
                  div_nonneg measureReal_nonneg (Nat.cast_nonneg k)
            _ = _ := Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
                simp only [Finset.mem_Icc] at h1 h2; omega)
        have hhead : ∑ k ∈ Finset.Icc 1 (J₀ - 1), μ.real (A k) / (k : ℝ) ≤ (J₀ : ℝ) := by
          calc ∑ k ∈ Finset.Icc 1 (J₀ - 1), μ.real (A k) / (k : ℝ)
              ≤ ∑ _k ∈ Finset.Icc 1 (J₀ - 1), (1 : ℝ) := Finset.sum_le_sum fun k hk ↦ by
                have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
                exact div_le_one_of_le₀ (measureReal_le_one.trans hk1) (by linarith)
            _ = ((Finset.Icc 1 (J₀ - 1)).card : ℝ) := by simp
            _ ≤ (J₀ : ℝ) := by
                rw [Nat.card_Icc]; exact_mod_cast (show J₀ - 1 + 1 - 1 ≤ J₀ by omega)
        have htail : ∑ k ∈ Finset.Icc J₀ m, μ.real (A k) / (k : ℝ) ≤
            3 * C * (a + 1) / Real.sqrt (J₀ : ℝ) := by
          have hpt : ∀ k ∈ Finset.Icc J₀ m,
              μ.real (A k) / (k : ℝ) ≤ C * (a + 1) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun k hk ↦ by
            have hk_ge : J₀ ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
            have hk_lt : k < n := hk_le.trans_lt hm_lt
            have hk_ge1 : 1 ≤ k := by omega
            have hind_k : iIndepFun (fun j : Fin k ↦ ξ j.val) μ :=
              hind.precomp (g := fun j : Fin k ↦ ⟨j.val, j.isLt.trans hk_lt⟩)
                (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            have hih_k := ih k hk_lt hk_ge1 ξ hind_k
              (fun j hj ↦ hmeas j (hj.trans hk_lt))
              (fun j hj ↦ hexp_int j (hj.trans hk_lt))
              (fun j hj ↦ hmean j (hj.trans hk_lt))
              (fun j hj ↦ hvar j (hj.trans hk_lt))
              (fun j hj ↦ hexp_bd j (hj.trans hk_lt)) a ha
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
            have hpow32 : Real.sqrt (k : ℝ) * (k : ℝ) = (k : ℝ) ^ (3 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_one_add' hk_pos.le (by norm_num)]
              norm_num
            calc μ.real (A k) / (k : ℝ)
                ≤ (C * (a + 1) / Real.sqrt (k : ℝ)) / (k : ℝ) :=
                  div_le_div_of_nonneg_right hih_k hk_pos.le
              _ = C * (a + 1) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                  rw [div_div, hpow32, div_eq_mul_inv]
          calc ∑ k ∈ Finset.Icc J₀ m, μ.real (A k) / (k : ℝ)
              ≤ ∑ k ∈ Finset.Icc J₀ m, C * (a + 1) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
                Finset.sum_le_sum hpt
            _ = C * (a + 1) * ∑ k ∈ Finset.Icc J₀ m, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                rw [← Finset.mul_sum]
            _ ≤ C * (a + 1) * (3 / Real.sqrt (J₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_three_halves_le J₀ m hJ₀_ge2)
                  (by positivity)
            _ = 3 * C * (a + 1) / Real.sqrt (J₀ : ℝ) := by ring
        have h6 : 6 * (3 * C * (a + 1) / Real.sqrt (J₀ : ℝ)) =
            18 * C * (a + 1) / Real.sqrt (J₀ : ℝ) := by ring
        linarith [hsum_le, hhead, htail, h6]
      -- Second half variance V₂ and Lindeberg bound
      let ξ₂ : Fin (n - m) → Ω → ℝ := fun j ω ↦ ξ (m + j.val) ω
      set V₂ : ℝ := ∑ j : Fin (n - m), ∫ ω, (ξ₂ j ω) ^ 2 ∂μ
      have hV₂_ge : (n : ℝ) * (v_min / 2) ≤ V₂ := by
        have h1 : ((n - m : ℕ) : ℝ) * v_min ≤ V₂ := by
          calc ((n - m : ℕ) : ℝ) * v_min = ∑ _j : Fin (n - m), v_min := by simp
            _ ≤ ∑ j : Fin (n - m), ∫ ω, (ξ₂ j ω) ^ 2 ∂μ :=
                Finset.sum_le_sum fun j _ ↦ (hvar (m + j.val) (by omega)).1
        nlinarith
      have hsV₂_ge : Real.sqrt (v_min / 2) * Real.sqrt (n : ℝ) ≤ Real.sqrt V₂ := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsV₂_pos : 0 < Real.sqrt V₂ :=
        lt_of_lt_of_le (by positivity : 0 < Real.sqrt (v_min / 2) * Real.sqrt (n : ℝ)) hsV₂_ge
      have hV₂_ge_V₀ : V₀ ≤ V₂ := by
        have h1 : 2 * V₀ / v_min ≤ (N₀ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 24 _))
        have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
        have h3 : 2 * V₀ ≤ (n : ℝ) * v_min := by
          have := mul_le_mul_of_nonneg_right (h1.trans h2) hv_min.le
          rwa [div_mul_cancel₀ _ hv_min.ne'] at this
        linarith
      have hV₂_ge_large : 10000 ≤ V₂ := by
        have h1 : 20000 / v_min ≤ (N₀ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 24 _))
        have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
        have h3 : 20000 ≤ (n : ℝ) * v_min := by
          have := mul_le_mul_of_nonneg_right (h1.trans h2) hv_min.le
          rwa [div_mul_cancel₀ _ hv_min.ne'] at this
        linarith
      -- Split A_n at u_m - W_m ≥ (2/25) * √V₂ vs < (2/25) * √V₂
      let E₁ : Set Ω := A m ∩ {ω | (2 / 25 : ℝ) * Real.sqrt V₂ ≤ u m - W m ω}
      let E₂ : Set Ω := A m ∩ {ω | ∑ j : Fin (n - m), ξ₂ j ω ≤ (1 / 10 : ℝ) * Real.sqrt V₂}
      have hAn_sub : A n ⊆ E₁ ∪ E₂ := by
        intro ω hω
        have hωm : ω ∈ A m := fun j hj ↦ hω j (hj.trans hm_lt.le)
        by_cases hgap : (2 / 25 : ℝ) * Real.sqrt V₂ ≤ u m - W m ω
        · exact Or.inl ⟨hωm, hgap⟩
        · push Not at hgap
          refine Or.inr ⟨hωm, ?_⟩
          have hWn : W n ω ≤ u n := hω n le_rfl
          have hdiff_W : ∑ j : Fin (n - m), ξ₂ j ω = W n ω - W m ω := by
            have h1 : W n ω = W m ω + ∑ j ∈ Finset.range (n - m), ξ (m + j) ω := by
              dsimp only [W]
              conv_lhs => rw [show n = m + (n - m) by omega]
              rw [Finset.sum_range_add]
            have h2 : ∑ j : Fin (n - m), ξ₂ j ω = ∑ j ∈ Finset.range (n - m), ξ (m + j) ω := by
              exact Fin.sum_univ_eq_sum_range (fun j ↦ ξ (m + j) ω) (n - m)
            linarith
          have hlog_ratio : 2 * Real.log ((n : ℝ) + 1) - 2 * Real.log ((m : ℝ) + 1) ≤ 2 := by
            have h1 : ((n : ℝ) + 1) / ((m : ℝ) + 1) ≤ 2 := by
              rw [div_le_iff₀ (by positivity)]
              have : n + 1 ≤ 2 * (m + 1) := by omega
              have : ((n + 1 : ℕ) : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at this
              linarith
            have h2 : Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1)) ≤ Real.log 2 :=
              Real.log_le_log (by positivity) h1
            rw [Real.log_div (by positivity) (by positivity)] at h2
            have hlog2 : Real.log 2 < 1 := by
              have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              simpa using Real.log_lt_log two_pos this
            linarith
          have hsV₂_ge100 : 100 ≤ Real.sqrt V₂ := by
            rw [Real.le_sqrt (by norm_num) (by linarith)]
            linarith
          change ∑ j : Fin (n - m), ξ₂ j ω ≤ (1 / 10 : ℝ) * Real.sqrt V₂
          rw [hdiff_W]
          dsimp only [u] at hWn hgap
          linarith
      -- Bound Term 1 by Markov
      have hE₁_bd : μ.real E₁ ≤ (K₁ + (4 / 100 : ℝ) * C) * (a + 1) / Real.sqrt (n : ℝ) := by
        have hE₁_meas : MeasurableSet E₁ :=
          (hA_meas m hm_lt.le).inter
            (measurableSet_le measurable_const (measurable_const.sub (hW_meas m hm_lt.le)))
        have hmarkov : (2 / 25 : ℝ) * Real.sqrt V₂ * μ.real E₁ ≤
            ∫ ω, (A m).indicator (fun ω ↦ u m - W m ω) ω ∂μ := by
          have hpt : ∀ ω, E₁.indicator (fun _ ↦ (2 / 25 : ℝ) * Real.sqrt V₂) ω ≤
              (A m).indicator (fun ω ↦ u m - W m ω) ω := fun ω ↦ by
            by_cases hω : ω ∈ E₁
            · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω.1]
              exact hω.2
            · rw [Set.indicator_of_notMem hω]
              by_cases hωm : ω ∈ A m
              · rw [Set.indicator_of_mem hωm]; linarith [hωm m le_rfl]
              · rw [Set.indicator_of_notMem hωm]
          calc (2 / 25 : ℝ) * Real.sqrt V₂ * μ.real E₁
              = ∫ ω, E₁.indicator (fun _ ↦ (2 / 25 : ℝ) * Real.sqrt V₂) ω ∂μ := by
                rw [integral_indicator hE₁_meas, setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ ω, (A m).indicator (fun ω ↦ u m - W m ω) ω ∂μ :=
                integral_mono ((integrable_const _).indicator hE₁_meas)
                  (((integrable_const (u m)).sub (hW_int m hm_lt.le)).indicator
                    (hA_meas m hm_lt.le)) hpt
        have hdenom_ge : c_v * Real.sqrt (n : ℝ) ≤ (2 / 25 : ℝ) * Real.sqrt V₂ := by
          dsimp only [c_v]; nlinarith
        have hnum_le : ∫ ω, (A m).indicator (fun ω ↦ u m - W m ω) ω ∂μ ≤
            (1 + 4 * Real.log 2 + 2 * E₀ + 6 * (J₀ : ℝ)) * (a + 1) +
              18 * C * (a + 1) / Real.sqrt (J₀ : ℝ) := by
          have h0 : 0 ≤ 4 * Real.log 2 + 2 * E₀ + 6 * (J₀ : ℝ) := by
            have : 0 < Real.log 2 := Real.log_pos one_lt_two
            positivity
          nlinarith [hgap_bd, hsum_Ak_bd]
        have h1 : c_v * Real.sqrt (n : ℝ) * μ.real E₁ ≤
            (1 + 4 * Real.log 2 + 2 * E₀ + 6 * (J₀ : ℝ)) * (a + 1) +
              18 * C * (a + 1) / Real.sqrt (J₀ : ℝ) := by
          have := mul_le_mul_of_nonneg_right hdenom_ge (measureReal_nonneg (μ := μ) (s := E₁))
          linarith
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
        rw [le_div_iff₀ hsn_pos]
        have h2 : μ.real E₁ * Real.sqrt (n : ℝ) ≤
            (K₁ + 18 * C / (c_v * Real.sqrt (J₀ : ℝ))) * (a + 1) := by
          have h3 : c_v * (μ.real E₁ * Real.sqrt (n : ℝ)) ≤
              c_v * ((K₁ + 18 * C / (c_v * Real.sqrt (J₀ : ℝ))) * (a + 1)) := by
            have heq : c_v * ((K₁ + 18 * C / (c_v * Real.sqrt (J₀ : ℝ))) * (a + 1)) =
                (1 + 4 * Real.log 2 + 2 * E₀ + 6 * (J₀ : ℝ)) * (a + 1) +
                  18 * C * (a + 1) / Real.sqrt (J₀ : ℝ) := by
              dsimp only [K₁]
              have hsJ0 : Real.sqrt (J₀ : ℝ) ≠ 0 :=
                (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (J₀ : ℝ))).ne'
              field_simp [hc_v_pos.ne', hsJ0]
            rw [heq]; linarith
          exact le_of_mul_le_mul_left h3 hc_v_pos
        have h4 : 18 * C / (c_v * Real.sqrt (J₀ : ℝ)) ≤ (4 / 100 : ℝ) * C := by
          calc 18 * C / (c_v * Real.sqrt (J₀ : ℝ))
              = (18 / (c_v * Real.sqrt (J₀ : ℝ))) * C := by ring
            _ ≤ (4 / 100 : ℝ) * C := mul_le_mul_of_nonneg_right hJ₀_coeff hC_pos.le
        exact h2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl h4) (by linarith))
      -- Bound Term 2 by independence + IH(m) + Lindeberg
      have hE₂_bd : μ.real E₂ ≤ (9425 / 10000 : ℝ) * C * (a + 1) / Real.sqrt (n : ℝ) := by
        let T₂ : Set Ω := {ω | ∑ j : Fin (n - m), ξ₂ j ω ≤ (1 / 10 : ℝ) * Real.sqrt V₂}
        have hT₂_meas : MeasurableSet T₂ :=
          measurableSet_le (Finset.measurable_sum _ fun j _ ↦ hmeas (m + j.val) (by omega))
            measurable_const
        -- Independence of A m and T₂
        have hind_split : μ.real E₂ = μ.real (A m) * μ.real T₂ := by
          let S₁ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < m
          let S₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ m ≤ j.val
          have hdisj : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
          have h1 := hind.indepFun_finset S₁ S₂ hdisj (fun j ↦ hmeas j.val j.isLt)
          let f₁ : (S₁ → ℝ) → ℝ := fun g ↦
            ({g : S₁ → ℝ | ∀ r ≤ m, ∑ j : S₁ with j.val.val < r, g j ≤ u r}).indicator
              (fun _ ↦ (1 : ℝ)) g
          let f₂ : (S₂ → ℝ) → ℝ := fun g ↦
            ({g : S₂ → ℝ | ∑ j : S₂, g j ≤ (1 / 10 : ℝ) * Real.sqrt V₂}).indicator
              (fun _ ↦ (1 : ℝ)) g
          have hf₁_meas : Measurable f₁ := by
            refine measurable_const.indicator ?_
            have heq : {g : S₁ → ℝ | ∀ r ≤ m, ∑ j : S₁ with j.val.val < r, g j ≤ u r} =
                ⋂ r ∈ Finset.range (m + 1),
                  {g : S₁ → ℝ | ∑ j : S₁ with j.val.val < r, g j ≤ u r} := by
              ext g; simp [Finset.mem_range]
            rw [heq]
            exact Finset.measurableSet_biInter _ fun r _ ↦
              measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
                measurable_const
          have hf₂_meas : Measurable f₂ :=
            measurable_const.indicator (measurableSet_le
              (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const)
          have hcomp := h1.comp hf₁_meas hf₂_meas
          have hind_ind : IndepFun ((A m).indicator (fun _ ↦ (1 : ℝ)))
              (T₂.indicator (fun _ ↦ (1 : ℝ))) μ := by
            refine hcomp.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
            · dsimp only [Function.comp_apply, f₁]
              have hiff : (∀ r ≤ m, ∑ j : S₁ with j.val.val < r, ξ j.val.val ω ≤ u r) ↔
                  ω ∈ A m := by
                refine forall₂_congr fun r hr ↦ ?_
                have hsum_eq : ∑ j : S₁ with j.val.val < r, ξ j.val.val ω = W r ω := by
                  dsimp only [W]
                  refine Finset.sum_nbij (fun j : S₁ ↦ j.val.val)
                    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                    (fun j₁ _ j₂ _ h ↦ Subtype.ext (Fin.ext h)) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
                  have hi_lt_r : i < r := Finset.mem_range.mp hi
                  refine ⟨⟨⟨i, by omega⟩, by simp [S₁]; omega⟩, ?_, rfl⟩
                  simp [hi_lt_r]
                rw [hsum_eq]
              by_cases hω : ω ∈ A m
              · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mpr hω)]
              · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hiff.mp hω)]
            · dsimp only [Function.comp_apply, f₂]
              have hsum_eq : ∑ j : S₂, ξ j.val.val ω = ∑ j : Fin (n - m), ξ₂ j ω := by
                refine Finset.sum_nbij (fun j : S₂ ↦ ⟨j.val.val - m, by
                    have := (Finset.mem_filter.mp j.property).2; have := j.val.isLt; omega⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun j₁ _ j₂ _ h ↦ by
                    have h1 := (Finset.mem_filter.mp j₁.property).2
                    have h2 := (Finset.mem_filter.mp j₂.property).2
                    have hval : j₁.val.val - m = j₂.val.val - m := congrArg Fin.val h
                    exact Subtype.ext (Fin.ext (by omega)))
                  (fun i _ ↦ ⟨⟨⟨m + i.val, by omega⟩, by simp [S₂]⟩, Finset.mem_univ _,
                    Fin.ext (by simp)⟩)
                  (fun j _ ↦ by
                    have h1 := (Finset.mem_filter.mp j.property).2
                    simp only [ξ₂, Nat.add_sub_cancel' h1])
              have hiff : (∑ j : S₂, ξ j.val.val ω ≤ (1 / 10 : ℝ) * Real.sqrt V₂) ↔ ω ∈ T₂ := by
                rw [hsum_eq]; rfl
              by_cases hω : ω ∈ T₂
              · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mpr hω)]
              · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hiff.mp hω)]
          have hprod_eq : (fun ω ↦ (A m).indicator (fun _ ↦ (1 : ℝ)) ω *
              T₂.indicator (fun _ ↦ (1 : ℝ)) ω) = E₂.indicator (fun _ ↦ (1 : ℝ)) := by
            funext ω
            have hE₂_eq : E₂ = A m ∩ T₂ := rfl
            rw [hE₂_eq]
            by_cases h1 : ω ∈ A m <;> by_cases h2 : ω ∈ T₂ <;>
              simp [Set.mem_inter_iff, h1, h2]
          have hmul := hind_ind.integral_mul_eq_mul_integral
            ((measurable_const.indicator (hA_meas m hm_lt.le)).aestronglyMeasurable)
            ((measurable_const.indicator hT₂_meas).aestronglyMeasurable)
          simp only [Pi.mul_apply] at hmul
          rw [hprod_eq, integral_indicator ((hA_meas m hm_lt.le).inter hT₂_meas),
            integral_indicator (hA_meas m hm_lt.le), integral_indicator hT₂_meas,
            setIntegral_const, setIntegral_const, setIntegral_const] at hmul
          simpa using hmul
        -- IH on m
        have hind_m : iIndepFun (fun j : Fin m ↦ ξ j.val) μ :=
          hind.precomp (g := fun j : Fin m ↦ ⟨j.val, j.isLt.trans hm_lt⟩)
            (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        have hAm_bd : μ.real (A m) ≤ C * (a + 1) / Real.sqrt (m : ℝ) :=
          ih m hm_lt hm_ge1 ξ hind_m
            (fun j hj ↦ hmeas j (hj.trans hm_lt))
            (fun j hj ↦ hexp_int j (hj.trans hm_lt))
            (fun j hj ↦ hmean j (hj.trans hm_lt))
            (fun j hj ↦ hvar j (hj.trans hm_lt))
            (fun j hj ↦ hexp_bd j (hj.trans hm_lt)) a ha
        -- Lindeberg on ξ₂
        have hind_2 : iIndepFun ξ₂ μ :=
          hind.precomp (g := fun j : Fin (n - m) ↦ (⟨m + j.val, by omega⟩ : Fin n))
            (fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hT₂_bd : μ.real T₂ ≤ 13 / 20 :=
          hLind μ (n - m) ξ₂ hind_2
            (fun j ↦ hmeas (m + j.val) (by omega))
            (fun j ↦ hξ_int3 (m + j.val) (by omega))
            (fun j ↦ hmean (m + j.val) (by omega))
            (fun j ↦ hvar (m + j.val) (by omega))
            (fun j ↦ by
              have h1 : Integrable (fun ω ↦ 6 * (Real.exp (ξ₂ j ω) + Real.exp (-ξ₂ j ω))) μ :=
                ((hexp_int (m + j.val) (by omega)).1.add
                  (hexp_int (m + j.val) (by omega)).2).const_mul 6
              calc ∫ ω, |ξ₂ j ω| ^ 3 ∂μ
                  ≤ ∫ ω, 6 * (Real.exp (ξ₂ j ω) + Real.exp (-ξ₂ j ω)) ∂μ :=
                    integral_mono (hξ_int3 (m + j.val) (by omega)) h1 fun ω ↦
                      abs_cube_le_six_exp_sum _
                _ = 6 * ((∫ ω, Real.exp (ξ₂ j ω) ∂μ) + ∫ ω, Real.exp (-ξ₂ j ω) ∂μ) := by
                    rw [integral_const_mul, integral_add (hexp_int (m + j.val) (by omega)).1
                      (hexp_int (m + j.val) (by omega)).2]
                _ ≤ 12 * E₀ := by
                    linarith [(hexp_bd (m + j.val) (by omega)).1,
                      (hexp_bd (m + j.val) (by omega)).2])
            hV₂_ge_V₀
        have hratio_sqrt : Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ) ≤ 145 / 100 := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
          have hsq : (n : ℝ) ≤ (145 / 100 : ℝ) ^ 2 * (m : ℝ) := by
            have hnm : n ≤ 2 * m + 1 := by omega
            have hm12 : 12 ≤ m := by omega
            have h1 : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hnm
            have h2 : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm12
            nlinarith
          have hsq' : (Real.sqrt (n : ℝ)) ^ 2 ≤ ((145 / 100 : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hm_pos.le]
            exact hsq
          nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg (m : ℝ)]
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
        have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm_ge1)
        rw [hind_split]
        calc μ.real (A m) * μ.real T₂
            ≤ (C * (a + 1) / Real.sqrt (m : ℝ)) * (13 / 20 : ℝ) :=
              mul_le_mul hAm_bd hT₂_bd measureReal_nonneg (by positivity)
          _ = (13 / 20 : ℝ) * (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) *
                (C * (a + 1) / Real.sqrt (n : ℝ)) := by
              field_simp [hsn_pos.ne', hsm_pos.ne']
          _ ≤ (13 / 20 : ℝ) * (145 / 100 : ℝ) * (C * (a + 1) / Real.sqrt (n : ℝ)) := by
              gcongr
          _ = (9425 / 10000 : ℝ) * C * (a + 1) / Real.sqrt (n : ℝ) := by ring
      -- Combine Term 1 + Term 2
      have hAn_le : μ.real (A n) ≤ μ.real E₁ + μ.real E₂ :=
        (measureReal_mono hAn_sub).trans (measureReal_union_le E₁ E₂)
      have hC_ge_K₁ : 100 * K₁ ≤ C := le_max_right _ _
      have hcoeff : K₁ + (4 / 100 : ℝ) * C + (9425 / 10000 : ℝ) * C ≤ C := by linarith
      calc μ.real (A n) ≤ μ.real E₁ + μ.real E₂ := hAn_le
        _ ≤ (K₁ + (4 / 100 : ℝ) * C) * (a + 1) / Real.sqrt (n : ℝ) +
              (9425 / 10000 : ℝ) * C * (a + 1) / Real.sqrt (n : ℝ) := add_le_add hE₁_bd hE₂_bd
        _ = (K₁ + (4 / 100 : ℝ) * C + (9425 / 10000 : ℝ) * C) * (a + 1) / Real.sqrt (n : ℝ) := by
            ring
        _ ≤ C * (a + 1) / Real.sqrt (n : ℝ) := by gcongr
  exact hstrong n hn

/-! ### 4. Dyadic Barrier Fractional-Moment Reduction -/

private lemma sum_dyadic_exp_le (N : ℕ) :
    ∑ r ∈ Finset.range N, ((2 : ℝ) ^ (r + 2)) * Real.exp (-((2 : ℝ) ^ r)) ≤ 120 := by
  have hpt : ∀ r : ℕ, ((2 : ℝ) ^ (r + 2)) * Real.exp (-((2 : ℝ) ^ r)) ≤
      24 * (1 / 2 : ℝ) ^ r := fun r ↦ by
    have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ one_le_two
    have hexp : ((2 : ℝ) ^ r) ^ 2 / 2 ≤ Real.exp ((2 : ℝ) ^ r) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h
      nlinarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc (2 : ℝ) ^ (r + 2) = 4 * (2 : ℝ) ^ r := by ring
      _ ≤ 24 * (1 / 2 : ℝ) ^ r * (((2 : ℝ) ^ r) ^ 2 / 2) := by
          have hcancel : (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r = 1 := by
            rw [← mul_pow]; norm_num
          calc 4 * (2 : ℝ) ^ r = 4 * 1 * (2 : ℝ) ^ r := by ring
            _ = 4 * ((1 / 2 : ℝ) ^ r * (2 : ℝ) ^ r) * (2 : ℝ) ^ r := by rw [hcancel]
            _ = 8 * ((1 / 2 : ℝ) ^ r * (((2 : ℝ) ^ r) ^ 2 / 2)) := by ring
            _ ≤ 24 * (1 / 2 : ℝ) ^ r * (((2 : ℝ) ^ r) ^ 2 / 2) := by
                have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r * (((2 : ℝ) ^ r) ^ 2 / 2) := by positivity
                linarith
      _ ≤ 24 * (1 / 2 : ℝ) ^ r * Real.exp ((2 : ℝ) ^ r) := by gcongr
  calc ∑ r ∈ Finset.range N, ((2 : ℝ) ^ (r + 2)) * Real.exp (-((2 : ℝ) ^ r))
      ≤ ∑ r ∈ Finset.range N, 24 * (1 / 2 : ℝ) ^ r := Finset.sum_le_sum fun r _ ↦ hpt r
    _ = 24 * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by rw [← Finset.mul_sum]
    _ = 24 * ((1 - (1 / 2 : ℝ) ^ N) / (1 - 1 / 2)) := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        congr 1; ring
    _ = 48 - 48 * (1 / 2 : ℝ) ^ N := by ring
    _ ≤ 120 := by
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
        linarith

/-- **Dyadic barrier fractional-moment lemma:** let $H \ge 0$ be measurable on a probability space
$(\Omega, \mu)$, let $K \ge 1$, $2/3 \le q < 1$ and $C_1, C_2 > 0$.
If for every $a \ge 1$ there is a measurable event $G$ with
$\int_G H \, d\mu \le C_1 (a + 1) / \sqrt{K}$ and $\mu(G^c) \le C_2 e^{-a}$, then $H^q$ is
integrable and
$$\int_\Omega H(\omega)^q \, d\mu(\omega)
  \le \bigl(4 C_1^q + 240 C_1^q C_2^{1 - q}\bigr) \left(\frac{1}{(1 - q) \sqrt{K}}\right)^q.$$ -/
theorem integral_rpow_le_of_barrier_family {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Ω → ℝ} (hH_meas : Measurable H) (hH_nn : ∀ ω, 0 ≤ H ω)
    {K q C₁ C₂ : ℝ} (hK : 1 ≤ K) (hq_lo : 2 / 3 ≤ q) (hq_hi : q < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hbarrier : ∀ a : ℝ, 1 ≤ a → ∃ G : Set Ω, MeasurableSet G ∧
      IntegrableOn H G μ ∧
      ∫ ω in G, H ω ∂μ ≤ C₁ * (a + 1) / Real.sqrt K ∧
      μ.real Gᶜ ≤ C₂ * Real.exp (-a)) :
    Integrable (fun ω ↦ (H ω) ^ q) μ ∧
      ∫ ω, (H ω) ^ q ∂μ ≤
        (4 * C₁ ^ q + 240 * C₁ ^ q * C₂ ^ (1 - q)) *
          (1 / ((1 - q) * Real.sqrt K)) ^ q := by
  have hq_pos : 0 < q := by linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have h1q_le1 : 1 - q ≤ 1 := by linarith
  have hsK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by linarith)
  let a : ℕ → ℝ := fun r ↦ (2 : ℝ) ^ r / (1 - q)
  have ha_ge1 : ∀ r : ℕ, 1 ≤ a r := fun r ↦ by
    dsimp only [a]
    rw [one_le_div h1q_pos]
    exact h1q_le1.trans (one_le_pow₀ one_le_two)
  choose G hG_meas hG_int hG_H hG_tail using fun r : ℕ ↦ hbarrier (a r) (ha_ge1 r)
  -- Disjoint decomposition: D 0 = G 0, D (r + 1) = G (r + 1) \ ⋃_{j ≤ r} G j
  let U : ℕ → Set Ω := fun r ↦ ⋃ j ∈ Finset.range (r + 1), G j
  let D : ℕ → Set Ω := fun r ↦ match r with
    | 0 => G 0
    | r + 1 => G (r + 1) \ U r
  have hU_meas : ∀ r, MeasurableSet (U r) := fun r ↦
    Finset.measurableSet_biUnion _ fun j _ ↦ hG_meas j
  have hD_meas : ∀ r, MeasurableSet (D r) := fun r ↦ by
    cases r with
    | zero => exact hG_meas 0
    | succ r => exact (hG_meas (r + 1)).diff (hU_meas r)
  have hD_sub_G : ∀ r, D r ⊆ G r := fun r ↦ by
    cases r with
    | zero => exact Subset.rfl
    | succ r => exact Set.sdiff_subset
  have hD_sub_Gc : ∀ r, D (r + 1) ⊆ (G r)ᶜ := fun r ω hω hGr ↦
    hω.2 (Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self r)) hGr)
  have hD_disj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.onFun, Set.disjoint_left]
      intro ω hωi hωj
      exact hωj.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) (hD_sub_G i hωi))
  have hD_union : (⋃ r : ℕ, D r) = ⋃ r : ℕ, G r := by
    ext ω; simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨r, hD_sub_G r hr⟩
    · intro h
      classical
      let r := Nat.find h
      have hr : ω ∈ G r := Nat.find_spec h
      refine ⟨r, ?_⟩
      cases hr0 : r with
      | zero => rwa [hr0] at hr
      | succ k =>
        refine ⟨by rwa [hr0] at hr, fun hU ↦ ?_⟩
        rw [Set.mem_iUnion₂] at hU
        obtain ⟨j, hj, hGj⟩ := hU
        have hj_lt : j < r := by rw [hr0]; exact Finset.mem_range.mp hj
        exact Nat.find_min h hj_lt hGj
  have hcompl_zero : μ (⋃ r : ℕ, D r)ᶜ = 0 := by
    rw [hD_union]
    have hle : ∀ r : ℕ, μ.real (⋃ j : ℕ, G j)ᶜ ≤ C₂ * Real.exp (-a r) := fun r ↦ by
      have hsub : (⋃ j : ℕ, G j)ᶜ ⊆ (G r)ᶜ :=
        Set.compl_subset_compl.mpr (Set.subset_iUnion G r)
      exact (measureReal_mono hsub).trans (hG_tail r)
    have hzero_real : μ.real (⋃ j : ℕ, G j)ᶜ = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      by_contra hpos
      push Not at hpos
      have hge : ∀ r : ℕ, (r : ℝ) ≤ a r := fun r ↦ by
        dsimp only [a]
        have h1 : (r : ℝ) ≤ (2 : ℝ) ^ r := by
          have : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
          exact_mod_cast this
        calc (r : ℝ) ≤ (2 : ℝ) ^ r := h1
          _ ≤ (2 : ℝ) ^ r / (1 - q) := le_div_self (by positivity) h1q_pos h1q_le1
      obtain ⟨r, hr⟩ := exists_nat_gt (Real.log (C₂ / μ.real (⋃ j : ℕ, G j)ᶜ))
      have h1 : C₂ / μ.real (⋃ j : ℕ, G j)ᶜ < Real.exp (a r) := by
        have h2 : Real.log (C₂ / μ.real (⋃ j : ℕ, G j)ᶜ) < a r := hr.trans_le (hge r)
        rwa [Real.log_lt_iff_lt_exp (div_pos hC₂ hpos)] at h2
      have h2 : C₂ * Real.exp (-a r) < μ.real (⋃ j : ℕ, G j)ᶜ := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        have := (div_lt_iff₀ hpos).mp h1
        linarith
      linarith [hle r]
    rw [Measure.real] at hzero_real
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right (measure_ne_top _ _)
  -- Helper: Hölder bound on a measurable subset E ⊆ G r
  have hpiece_bd : ∀ (r : ℕ) (E : Set Ω), MeasurableSet E → E ⊆ G r →
      ∫⁻ ω in E, ENNReal.ofReal ((H ω) ^ q) ∂μ ≤
        ENNReal.ofReal ((C₁ * (a r + 1) / Real.sqrt K) ^ q * (μ.real E) ^ (1 - q)) := by
    intro r E hE hEG
    have hconj : Real.HolderConjugate (1 / q) (1 / (1 - q)) :=
      Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hq_pos]; exact hq_hi, by
        field_simp [hq_pos.ne', h1q_pos.ne']; ring⟩
    have hmeas1 : AEMeasurable (fun ω ↦ ENNReal.ofReal ((H ω) ^ q)) (μ.restrict E) :=
      ((hH_meas.pow_const q).ennreal_ofReal).aemeasurable
    have hmeas2 : AEMeasurable (fun _ : Ω ↦ (1 : ℝ≥0∞)) (μ.restrict E) := aemeasurable_const
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict E) hconj hmeas1 hmeas2
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, one_div_one_div] at hholder
    have hpow1 : ∀ ω, (ENNReal.ofReal ((H ω) ^ q)) ^ (1 / q) = ENNReal.ofReal (H ω) := fun ω ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hH_nn ω) q) (by positivity),
        ← Real.rpow_mul (hH_nn ω), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    simp_rw [hpow1] at hholder
    have hH_intE : IntegrableOn H E μ := (hG_int r).mono_set hEG
    have hlint_H : ∫⁻ ω in E, ENNReal.ofReal (H ω) ∂μ = ENNReal.ofReal (∫ ω in E, H ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hH_intE (Eventually.of_forall hH_nn)).symm
    have hH_le : ∫ ω in E, H ω ∂μ ≤ C₁ * (a r + 1) / Real.sqrt K :=
      (setIntegral_mono_set (hG_int r) (Eventually.of_forall hH_nn)
        (Eventually.of_forall hEG)).trans (hG_H r)
    have hH_nn_int : 0 ≤ ∫ ω in E, H ω ∂μ := setIntegral_nonneg hE fun ω _ ↦ hH_nn ω
    have hmeasE : (∫⁻ _ω in E, (1 : ℝ≥0∞) ∂μ) = ENNReal.ofReal (μ.real E) := by
      rw [setLIntegral_one, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hlint_H, hmeasE] at hholder
    calc ∫⁻ ω in E, ENNReal.ofReal ((H ω) ^ q) ∂μ
        ≤ (ENNReal.ofReal (∫ ω in E, H ω ∂μ)) ^ q * (ENNReal.ofReal (μ.real E)) ^ (1 - q) :=
          hholder
      _ ≤ (ENNReal.ofReal (C₁ * (a r + 1) / Real.sqrt K)) ^ q *
            (ENNReal.ofReal (μ.real E)) ^ (1 - q) := by
          gcongr
      _ = ENNReal.ofReal ((C₁ * (a r + 1) / Real.sqrt K) ^ q * (μ.real E) ^ (1 - q)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
            ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg h1q_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
  -- Bound each piece D r explicitly in terms of ((1 - q) * √K)^(-q)
  set S_scale : ℝ := (1 / ((1 - q) * Real.sqrt K)) ^ q
  have hS_scale_pos : 0 < S_scale := by positivity
  have ha_plus_le : ∀ r : ℕ, a r + 1 ≤ (2 : ℝ) ^ (r + 1) / (1 - q) := fun r ↦ by
    dsimp only [a]
    have h1 : 1 ≤ (2 : ℝ) ^ r / (1 - q) := ha_ge1 r
    have h2 : (2 : ℝ) ^ (r + 1) / (1 - q) = (2 : ℝ) ^ r / (1 - q) + (2 : ℝ) ^ r / (1 - q) := by
      ring
    linarith
  have hpiece0 : ∫⁻ ω in D 0, ENNReal.ofReal ((H ω) ^ q) ∂μ ≤
      ENNReal.ofReal (4 * C₁ ^ q * S_scale) := by
    refine (hpiece_bd 0 (D 0) (hD_meas 0) (hD_sub_G 0)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmu1 : (μ.real (D 0)) ^ (1 - q) ≤ 1 := Real.rpow_le_one measureReal_nonneg
      measureReal_le_one h1q_pos.le
    have h1 : C₁ * (a 0 + 1) / Real.sqrt K ≤ 2 * C₁ * (1 / ((1 - q) * Real.sqrt K)) := by
      have h := ha_plus_le 0
      norm_num at h
      calc C₁ * (a 0 + 1) / Real.sqrt K
          ≤ C₁ * (2 / (1 - q)) / Real.sqrt K := by gcongr
        _ = 2 * C₁ * (1 / ((1 - q) * Real.sqrt K)) := by
            field_simp [h1q_pos.ne', hsK_pos.ne']
    have h2q : (2 : ℝ) ^ q ≤ 4 := by
      calc (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hq_hi.le
        _ = 2 := Real.rpow_one 2
        _ ≤ 4 := by norm_num
    calc (C₁ * (a 0 + 1) / Real.sqrt K) ^ q * (μ.real (D 0)) ^ (1 - q)
        ≤ (2 * C₁ * (1 / ((1 - q) * Real.sqrt K))) ^ q * 1 :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) h1 hq_pos.le) hmu1 (by positivity)
            (by positivity)
      _ = (2 : ℝ) ^ q * C₁ ^ q * S_scale := by
          rw [mul_one, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) hC₁.le]
      _ ≤ 4 * C₁ ^ q * S_scale := by gcongr
  have hpiece_succ : ∀ r : ℕ, ∫⁻ ω in D (r + 1), ENNReal.ofReal ((H ω) ^ q) ∂μ ≤
      ENNReal.ofReal (2 * C₁ ^ q * C₂ ^ (1 - q) * S_scale *
        (((2 : ℝ) ^ (r + 2)) * Real.exp (-((2 : ℝ) ^ r)))) := fun r ↦ by
    refine (hpiece_bd (r + 1) (D (r + 1)) (hD_meas (r + 1)) (hD_sub_G (r + 1))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : C₁ * (a (r + 1) + 1) / Real.sqrt K ≤
        (2 : ℝ) ^ (r + 2) * C₁ * (1 / ((1 - q) * Real.sqrt K)) := by
      have h := ha_plus_le (r + 1)
      calc C₁ * (a (r + 1) + 1) / Real.sqrt K
          ≤ C₁ * ((2 : ℝ) ^ (r + 2) / (1 - q)) / Real.sqrt K := by gcongr
        _ = (2 : ℝ) ^ (r + 2) * C₁ * (1 / ((1 - q) * Real.sqrt K)) := by
            field_simp [h1q_pos.ne', hsK_pos.ne']
    have h2 : μ.real (D (r + 1)) ≤ C₂ * Real.exp (-a r) :=
      (measureReal_mono (hD_sub_Gc r)).trans (hG_tail r)
    have h2rpow : (μ.real (D (r + 1))) ^ (1 - q) ≤ C₂ ^ (1 - q) * Real.exp (-((2 : ℝ) ^ r)) := by
      calc (μ.real (D (r + 1))) ^ (1 - q)
          ≤ (C₂ * Real.exp (-a r)) ^ (1 - q) :=
            Real.rpow_le_rpow measureReal_nonneg h2 h1q_pos.le
        _ = C₂ ^ (1 - q) * (Real.exp (-a r)) ^ (1 - q) :=
            Real.mul_rpow hC₂.le (Real.exp_pos _).le
        _ = C₂ ^ (1 - q) * Real.exp (-((2 : ℝ) ^ r)) := by
            rw [← Real.exp_mul]
            congr 2
            dsimp only [a]
            field_simp [h1q_pos.ne']
    have hpow_le : ((2 : ℝ) ^ (r + 2)) ^ q ≤ (2 : ℝ) ^ (r + 2) := by
      calc ((2 : ℝ) ^ (r + 2)) ^ q
          ≤ ((2 : ℝ) ^ (r + 2)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hq_hi.le
        _ = (2 : ℝ) ^ (r + 2) := Real.rpow_one _
    calc (C₁ * (a (r + 1) + 1) / Real.sqrt K) ^ q * (μ.real (D (r + 1))) ^ (1 - q)
        ≤ ((2 : ℝ) ^ (r + 2) * C₁ * (1 / ((1 - q) * Real.sqrt K))) ^ q *
            (C₂ ^ (1 - q) * Real.exp (-((2 : ℝ) ^ r))) :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) h1 hq_pos.le) h2rpow
            (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ (r + 2)) ^ q * C₁ ^ q * S_scale *
            (C₂ ^ (1 - q) * Real.exp (-((2 : ℝ) ^ r))) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hC₁.le]
      _ ≤ (2 : ℝ) ^ (r + 2) * C₁ ^ q * S_scale *
            (C₂ ^ (1 - q) * Real.exp (-((2 : ℝ) ^ r))) := by gcongr
      _ ≤ 2 * C₁ ^ q * C₂ ^ (1 - q) * S_scale *
            (((2 : ℝ) ^ (r + 2)) * Real.exp (-((2 : ℝ) ^ r))) := by
          have : (0 : ℝ) ≤ C₁ ^ q * C₂ ^ (1 - q) * S_scale *
              (((2 : ℝ) ^ (r + 2)) * Real.exp (-((2 : ℝ) ^ r))) := by positivity
          linarith
  -- Sum lintegrals over all r : ℕ
  have hlint_total : ∫⁻ ω, ENNReal.ofReal ((H ω) ^ q) ∂μ ≤
      ENNReal.ofReal ((4 * C₁ ^ q + 240 * C₁ ^ q * C₂ ^ (1 - q)) * S_scale) := by
    have hsplit_u : ∫⁻ ω, ENNReal.ofReal ((H ω) ^ q) ∂μ =
        ∫⁻ ω in ⋃ r : ℕ, D r, ENNReal.ofReal ((H ω) ^ q) ∂μ := by
      have hae : (⋃ r : ℕ, D r) =ᵐ[μ] Set.univ := by
        rw [ae_eq_univ]; exact hcompl_zero
      rw [setLIntegral_congr hae, Measure.restrict_univ]
    rw [hsplit_u, lintegral_iUnion hD_meas hD_disj]
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    obtain ⟨N, hN⟩ : ∃ N : ℕ, s ⊆ Finset.range (N + 1) := by
      refine ⟨s.sup id + 1, fun r hr ↦ Finset.mem_range.mpr ?_⟩
      have := Finset.le_sup (f := id) hr
      simp only [id_eq] at this
      omega
    calc ∑ r ∈ s, ∫⁻ ω in D r, ENNReal.ofReal ((H ω) ^ q) ∂μ
        ≤ ∑ r ∈ Finset.range (N + 1), ∫⁻ ω in D r, ENNReal.ofReal ((H ω) ^ q) ∂μ :=
          Finset.sum_le_sum_of_subset hN
      _ = (∫⁻ ω in D 0, ENNReal.ofReal ((H ω) ^ q) ∂μ) +
            ∑ r ∈ Finset.range N, ∫⁻ ω in D (r + 1), ENNReal.ofReal ((H ω) ^ q) ∂μ := by
          rw [Finset.sum_range_succ']
          ring
      _ ≤ ENNReal.ofReal (4 * C₁ ^ q * S_scale) +
            ∑ r ∈ Finset.range N, ENNReal.ofReal (2 * C₁ ^ q * C₂ ^ (1 - q) * S_scale *
              (((2 : ℝ) ^ (r + 2)) * Real.exp (-((2 : ℝ) ^ r)))) :=
          add_le_add hpiece0 (Finset.sum_le_sum fun r _ ↦ hpiece_succ r)
      _ = ENNReal.ofReal (4 * C₁ ^ q * S_scale +
            ∑ r ∈ Finset.range N, 2 * C₁ ^ q * C₂ ^ (1 - q) * S_scale *
              (((2 : ℝ) ^ (r + 2)) * Real.exp (-((2 : ℝ) ^ r)))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ by positivity),
            ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun r _ ↦ by positivity)]
      _ ≤ ENNReal.ofReal ((4 * C₁ ^ q + 240 * C₁ ^ q * C₂ ^ (1 - q)) * S_scale) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have hsum := sum_dyadic_exp_le N
          nlinarith [show 0 ≤ 2 * C₁ ^ q * C₂ ^ (1 - q) * S_scale by positivity]
  have hint_Hq : Integrable (fun ω ↦ (H ω) ^ q) μ := by
    refine ⟨(hH_meas.pow_const q).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun ω ↦ ‖(H ω) ^ q‖ₑ) = fun ω ↦ ENNReal.ofReal ((H ω) ^ q) := by
      funext ω
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hH_nn ω) q)]
    rw [hcongr]
    exact lt_of_le_of_lt hlint_total ENNReal.ofReal_lt_top
  refine ⟨hint_Hq, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_Hq (Eventually.of_forall fun ω ↦
      Real.rpow_nonneg (hH_nn ω) q)]
  exact hlint_total

end PaperLib.RandomMultiplicative

end

end
