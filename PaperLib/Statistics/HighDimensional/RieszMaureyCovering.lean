module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Top-$s$ Empirical Seminorm and Maurey Empirical Covering

Finite-distribution sub-Gaussian maximal inequalities, Rademacher $L^2$ maximal inequalities,
the top-$s$ empirical $\ell^2$ seminorm, and Maurey empirical covering bounds for $\sqrt{k} B_1^I$
with entropy $\log N \lesssim (k / \varepsilon^2) \log(3 m / s) \log(2 |I| + 1)$ avoiding
$\log m$ oversampling.

## Main declarations

- `PaperLib.sum_mul_topS_sq_le`: top-$s$ sub-Gaussian $L^2$ maximal inequality on finite
  probability spaces.
- `PaperLib.rademacher_expect_sup'_sq_le` and `PaperLib.rademacher_expect_sup'_sq_le_of_nonneg`:
  $L^2$ maximal inequalities for Rademacher sums.
- `PaperLib.topSSeminorm`: the top-$s$ empirical $\ell^2$ seminorm
  $\|z\|_{X, s} = \max_{|S| = s} (s^{-1} \sum_{i \in S} \langle X_i, z\rangle^2)^{1/2}$.
- `PaperLib.exists_maurey_net_topSSeminorm`: Maurey empirical covering bound for $\sqrt{k} B_1^I$
  in `topSSeminorm`.
- `PaperLib.exists_subset_net_topSSeminorm`: subset projection of a Maurey net at doubled radius.
-/

open scoped BigOperators NNReal
open Finset

public section

namespace PaperLib

/-! ### 1. Finite-Distribution Sub-Gaussian MGF and Top-$s$ Maximal Inequality -/

section SubGaussianMax

/-- Exponential moment bound for a real variable on a finite probability space with sub-Gaussian
MGF parameter `σsq > 0`: `∑ a, p a * exp (Y a ^ 2 / (4 * σsq)) ≤ 3`. -/
private lemma sum_mul_exp_sq_le_three {α : Type*} [Fintype α] {p Y : α → ℝ}
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) {σsq : ℝ} (hσ : 0 < σsq)
    (hmgf : ∀ t : ℝ, ∑ a, p a * Real.exp (t * Y a) ≤ Real.exp (t ^ 2 * σsq / 2)) :
    ∑ a, p a * Real.exp (Y a ^ 2 / (4 * σsq)) ≤ 3 := by
  let lam : ℝ := (4 * σsq)⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr (by positivity)
  have htail : ∀ t : ℝ, 0 ≤ t →
      ∑ a ∈ Finset.univ.filter (fun a ↦ t ≤ |Y a|), p a ≤
        2 * Real.exp (-(t ^ 2 / (2 * σsq))) := by
    intro t ht
    have h1 : Real.exp (t ^ 2 / σsq) *
        ∑ a ∈ Finset.univ.filter (fun a ↦ t ≤ |Y a|), p a ≤
        ∑ a, p a * (Real.exp ((t / σsq) * Y a) + Real.exp (-(t / σsq) * Y a)) := by
      rw [Finset.mul_sum]
      calc ∑ a ∈ Finset.univ.filter (fun a ↦ t ≤ |Y a|), Real.exp (t ^ 2 / σsq) * p a
          ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ t ≤ |Y a|),
              p a * (Real.exp ((t / σsq) * Y a) + Real.exp (-(t / σsq) * Y a)) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have hta : t ≤ |Y a| := (Finset.mem_filter.mp ha).2
            rw [mul_comm (Real.exp _)]
            refine mul_le_mul_of_nonneg_left ?_ (hp_nn a)
            rcases le_total 0 (Y a) with hy | hy
            · have hle : t ^ 2 / σsq ≤ (t / σsq) * Y a := by
                rw [abs_of_nonneg hy] at hta
                have : t * t ≤ t * Y a := mul_le_mul_of_nonneg_left hta ht
                rw [sq, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this hσ.le
              linarith [Real.exp_le_exp.mpr hle, Real.exp_pos (-(t / σsq) * Y a)]
            · have hle : t ^ 2 / σsq ≤ -(t / σsq) * Y a := by
                rw [abs_of_nonpos hy] at hta
                have : t * t ≤ t * (-Y a) := mul_le_mul_of_nonneg_left hta ht
                have h2 : t * t / σsq ≤ t * (-Y a) / σsq :=
                  div_le_div_of_nonneg_right this hσ.le
                convert h2 using 1 <;> ring
              linarith [Real.exp_le_exp.mpr hle, Real.exp_pos ((t / σsq) * Y a)]
        _ ≤ ∑ a, p a * (Real.exp ((t / σsq) * Y a) + Real.exp (-(t / σsq) * Y a)) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun a ↦
              mul_nonneg (hp_nn a) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have h2 : ∑ a, p a * (Real.exp ((t / σsq) * Y a) + Real.exp (-(t / σsq) * Y a)) ≤
        2 * Real.exp (t ^ 2 / (2 * σsq)) := by
      have hsplit : ∑ a, p a * (Real.exp ((t / σsq) * Y a) + Real.exp (-(t / σsq) * Y a)) =
          (∑ a, p a * Real.exp ((t / σsq) * Y a)) +
          (∑ a, p a * Real.exp ((-(t / σsq)) * Y a)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hsplit]
      have hp1 := hmgf (t / σsq)
      have hp2 := hmgf (-(t / σsq))
      have heq1 : (t / σsq) ^ 2 * σsq / 2 = t ^ 2 / (2 * σsq) := by
        field_simp [hσ.ne']
      have heq2 : (-(t / σsq)) ^ 2 * σsq / 2 = t ^ 2 / (2 * σsq) := by
        field_simp [hσ.ne']
      rw [heq1] at hp1; rw [heq2] at hp2
      linarith
    have h3 : Real.exp (t ^ 2 / σsq) *
        ∑ a ∈ Finset.univ.filter (fun a ↦ t ≤ |Y a|), p a ≤
        2 * Real.exp (t ^ 2 / (2 * σsq)) := h1.trans h2
    have hpos : 0 < Real.exp (t ^ 2 / σsq) := Real.exp_pos _
    rw [← le_div_iff₀' hpos] at h3
    refine h3.trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    field_simp [hσ.ne']
    ring
  rcases isEmpty_or_nonempty α with hEmpty | hNe
  · exfalso; simp [Finset.univ_eq_empty] at hp_sum
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |Y a|)
  have hM_ge : ∀ a, |Y a| ≤ M := fun a ↦ Finset.le_sup' (fun b ↦ |Y b|) (Finset.mem_univ a)
  have hM_nn : 0 ≤ M := (abs_nonneg (Y (Classical.arbitrary α))).trans (hM_ge _)
  let g : ℝ → ℝ := fun t ↦ 2 * lam * t * Real.exp (lam * t ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hint_left : ∀ a : α, IntervalIntegrable
      (Set.indicator (Set.Iic |Y a|) g) MeasureTheory.volume 0 |Y a| := fun a ↦
    (hg_cont.intervalIntegrable 0 |Y a|).congr fun t ht ↦ by
      rw [Set.uIoc_of_le (abs_nonneg _)] at ht
      exact (Set.indicator_of_mem ht.2 g).symm
  have hint_right : ∀ a : α, IntervalIntegrable
      (Set.indicator (Set.Iic |Y a|) g) MeasureTheory.volume |Y a| M := fun a ↦
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
      rw [Set.uIoc_of_le (hM_ge a)] at ht
      exact (Set.indicator_of_notMem (not_le.mpr ht.1) g).symm
  have hftc : ∀ a : α, Real.exp (lam * Y a ^ 2) - 1 =
      ∫ t in (0 : ℝ)..M, Set.indicator (Set.Iic |Y a|) g t := by
    intro a
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) |Y a|,
        HasDerivAt (fun x ↦ Real.exp (lam * x ^ 2)) (g t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ 2) (2 * lam * t) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_pow 2 t).const_mul lam)
      simpa [g, mul_comm, mul_left_comm, mul_assoc] using h1.exp
    have hint1 : IntervalIntegrable g MeasureTheory.volume 0 |Y a| :=
      hg_cont.intervalIntegrable _ _
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
    simp only [sq_abs, zero_pow two_ne_zero, mul_zero, Real.exp_zero] at hval
    rw [← hval]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_left a) (hint_right a)
    rw [← hsplit]
    have hleft : ∫ t in (0 : ℝ)..|Y a|, Set.indicator (Set.Iic |Y a|) g t =
        ∫ t in (0 : ℝ)..|Y a|, g t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le (abs_nonneg _)] at ht
      exact Set.indicator_of_mem ht.2 g
    have hright : ∫ t in |Y a|..M, Set.indicator (Set.Iic |Y a|) g t = 0 := by
      rw [← intervalIntegral.integral_zero (a := |Y a|) (b := M)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le (hM_ge a)] at ht
      exact Set.indicator_of_notMem (not_le.mpr ht.1) g
    rw [hleft, hright, add_zero]
  have hint_ind : ∀ a : α, IntervalIntegrable
      (fun t ↦ p a * Set.indicator (Set.Iic |Y a|) g t) MeasureTheory.volume 0 M := fun a ↦
    ((hint_left a).trans (hint_right a)).const_mul (p a)
  have hint_sum_and_eq : ∀ s : Finset α,
      IntervalIntegrable (fun t ↦ ∑ a ∈ s, p a * Set.indicator (Set.Iic |Y a|) g t)
        MeasureTheory.volume 0 M ∧
      (∑ a ∈ s, ∫ t in (0 : ℝ)..M, p a * Set.indicator (Set.Iic |Y a|) g t) =
        ∫ t in (0 : ℝ)..M, ∑ a ∈ s, p a * Set.indicator (Set.Iic |Y a|) g t := by
    let _ := Classical.decEq α
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      have hfn : (fun t ↦ ∑ b ∈ insert a s, p b * Set.indicator (Set.Iic |Y b|) g t) =
          (fun t ↦ p a * Set.indicator (Set.Iic |Y a|) g t +
            ∑ b ∈ s, p b * Set.indicator (Set.Iic |Y b|) g t) := by
        funext t; exact Finset.sum_insert ha
      rw [hfn, Finset.sum_insert ha]
      refine ⟨(hint_ind a).add ih.1, ?_⟩
      rw [intervalIntegral.integral_add (hint_ind a) ih.1, ih.2]
  have hsum_int := (hint_sum_and_eq Finset.univ).1
  have hsum_eq : ∑ a, p a * (Real.exp (lam * Y a ^ 2) - 1) =
      ∫ t in (0 : ℝ)..M, ∑ a, p a * Set.indicator (Set.Iic |Y a|) g t := by
    rw [← (hint_sum_and_eq Finset.univ).2]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hftc a, intervalIntegral.integral_const_mul]
  let rhs : ℝ → ℝ := fun t ↦ 4 * lam * t * Real.exp (-(lam * t ^ 2))
  have hrhs_cont : Continuous rhs := by fun_prop
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) M,
      ∑ a, p a * Set.indicator (Set.Iic |Y a|) g t ≤ rhs t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hg_nn : 0 ≤ g t := by
      dsimp only [g]; exact mul_nonneg (by positivity) (Real.exp_pos _).le
    have hrew : ∑ a, p a * Set.indicator (Set.Iic |Y a|) g t =
        g t * ∑ a ∈ Finset.univ.filter (fun a ↦ t ≤ |Y a|), p a := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : t ≤ |Y a|
      · simp [h, mul_comm]
      · simp [h]
    rw [hrew]
    calc g t * ∑ a ∈ Finset.univ.filter (fun a ↦ t ≤ |Y a|), p a
        ≤ g t * (2 * Real.exp (-(t ^ 2 / (2 * σsq)))) :=
          mul_le_mul_of_nonneg_left (htail t ht0) hg_nn
      _ = rhs t := by
          dsimp only [g, rhs]
          rw [show 2 * lam * t * Real.exp (lam * t ^ 2) * (2 * Real.exp (-(t ^ 2 / (2 * σsq)))) =
              4 * lam * t * (Real.exp (lam * t ^ 2) * Real.exp (-(t ^ 2 / (2 * σsq)))) by ring,
            ← Real.exp_add]
          congr 2
          dsimp only [lam]
          field_simp [hσ.ne']
          ring
  have hint_le : ∫ t in (0 : ℝ)..M, ∑ a, p a * Set.indicator (Set.Iic |Y a|) g t ≤
      ∫ t in (0 : ℝ)..M, rhs t :=
    intervalIntegral.integral_mono_on hM_nn hsum_int (hrhs_cont.intervalIntegrable 0 M) hpt
  have hrhs_val : ∫ t in (0 : ℝ)..M, rhs t = 2 * (1 - Real.exp (-(lam * M ^ 2))) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) M,
        HasDerivAt (fun x ↦ -2 * Real.exp (-(lam * x ^ 2))) (rhs t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(lam * x ^ 2)) (-(2 * lam * t)) t := by
        have h0 := ((hasDerivAt_pow 2 t).const_mul lam).neg
        convert h0 using 1
        ring
      have h2 := (h1.exp).const_mul (-2 : ℝ)
      convert h2 using 1
      dsimp only [rhs]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hrhs_cont.intervalIntegrable 0 M)]
    simp only [zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero]
    ring
  have hbound : ∑ a, p a * (Real.exp (lam * Y a ^ 2) - 1) ≤ 2 := by
    rw [hsum_eq]
    calc ∫ t in (0 : ℝ)..M, ∑ a, p a * Set.indicator (Set.Iic |Y a|) g t
        ≤ ∫ t in (0 : ℝ)..M, rhs t := hint_le
      _ = 2 * (1 - Real.exp (-(lam * M ^ 2))) := hrhs_val
      _ ≤ 2 := by linarith [Real.exp_pos (-(lam * M ^ 2))]
  have hrewrite : ∑ a, p a * Real.exp (Y a ^ 2 / (4 * σsq)) =
      (∑ a, p a * (Real.exp (lam * Y a ^ 2) - 1)) + 1 := by
    have : ∑ a, p a * (Real.exp (lam * Y a ^ 2) - 1) =
        (∑ a, p a * Real.exp (Y a ^ 2 / (4 * σsq))) - ∑ a, p a := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [lam]; rw [div_eq_inv_mul]; ring
    linarith [hp_sum]
  linarith

/-- **Top-$s$ maximal sub-Gaussian $L^2$ inequality**: for a finite probability distribution
`p` on `α` and variables `Y : Fin m → α → ℝ` with uniform sub-Gaussian MGF parameter `σsq > 0`,
for any `1 ≤ s ≤ m`, the expected top-$s$ mean square is at most `4 * σsq * log (3 * m / s)`. -/
theorem sum_mul_topS_sq_le {α : Type*} [Fintype α] {m s : ℕ}
    (hs : 0 < s) (hsm : s ≤ m) {p : α → ℝ} (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    {Y : Fin m → α → ℝ} {σsq : ℝ} (hσ : 0 < σsq)
    (hmgf : ∀ i : Fin m, ∀ t : ℝ,
      ∑ a, p a * Real.exp (t * Y i a) ≤ Real.exp (t ^ 2 * σsq / 2)) :
    let subs : Finset (Finset (Fin m)) := Finset.powersetCard s Finset.univ
    have hsubs : subs.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hsm)
    ∑ a, p a * subs.sup' hsubs (fun S ↦ (s : ℝ)⁻¹ * ∑ i ∈ S, Y i a ^ 2) ≤
      4 * σsq * Real.log (3 * (m : ℝ) / s) := by
  intro subs hsubs
  let lam : ℝ := (4 * σsq)⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr (by positivity)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hs hsm)
  let Z : α → ℝ := fun a ↦ subs.sup' hsubs (fun S ↦ (s : ℝ)⁻¹ * ∑ i ∈ S, Y i a ^ 2)
  have hexp_pt : ∀ a : α, Real.exp (lam * Z a) ≤
      (s : ℝ)⁻¹ * ∑ i : Fin m, Real.exp (lam * Y i a ^ 2) := by
    intro a
    obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup' hsubs
      (fun S ↦ (s : ℝ)⁻¹ * ∑ i ∈ S, Y i a ^ 2)
    have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS_mem).2
    have hZ_eq : Z a = (s : ℝ)⁻¹ * ∑ i ∈ S, Y i a ^ 2 := hS_eq
    rw [hZ_eq]
    have hjensen : Real.exp (∑ i ∈ S, ((s : ℝ)⁻¹) * (lam * Y i a ^ 2)) ≤
        ∑ i ∈ S, ((s : ℝ)⁻¹) * Real.exp (lam * Y i a ^ 2) :=
      convexOn_exp.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hs_pos.le)
        (by rw [Finset.sum_const, hS_card, nsmul_eq_mul, mul_inv_cancel₀ hs_pos.ne'])
        (fun _ _ ↦ Set.mem_univ _)
    have harg : lam * ((s : ℝ)⁻¹ * ∑ i ∈ S, Y i a ^ 2) =
        ∑ i ∈ S, (s : ℝ)⁻¹ * (lam * Y i a ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [harg]
    refine hjensen.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs_pos.le)
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ (Real.exp_pos _).le
  have hexp_avg : Real.exp (lam * ∑ a, p a * Z a) ≤ 3 * (m : ℝ) / s := by
    have hjensen : Real.exp (∑ a, p a * (lam * Z a)) ≤ ∑ a, p a * Real.exp (lam * Z a) :=
      convexOn_exp.map_sum_le (fun a _ ↦ hp_nn a) hp_sum (fun _ _ ↦ Set.mem_univ _)
    have harg : lam * ∑ a, p a * Z a = ∑ a, p a * (lam * Z a) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [harg]
    calc Real.exp (∑ a, p a * (lam * Z a))
        ≤ ∑ a, p a * Real.exp (lam * Z a) := hjensen
      _ ≤ ∑ a, p a * ((s : ℝ)⁻¹ * ∑ i : Fin m, Real.exp (lam * Y i a ^ 2)) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hexp_pt a) (hp_nn a)
      _ = (s : ℝ)⁻¹ * ∑ i : Fin m, ∑ a, p a * Real.exp (Y i a ^ 2 / (4 * σsq)) := by
          have hinner : ∀ a, p a * ((s : ℝ)⁻¹ * ∑ i : Fin m, Real.exp (lam * Y i a ^ 2)) =
              ∑ i : Fin m, (s : ℝ)⁻¹ * (p a * Real.exp (Y i a ^ 2 / (4 * σsq))) := fun a ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [lam]; rw [div_eq_inv_mul]; ring
          simp_rw [hinner]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ (s : ℝ)⁻¹ * ∑ _i : Fin m, (3 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs_pos.le)
          exact Finset.sum_le_sum fun i _ ↦
            sum_mul_exp_sq_le_three hp_nn hp_sum hσ (hmgf i)
      _ = 3 * (m : ℝ) / s := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_avg
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 4 * σsq)
  have hcancel : 4 * σsq * (lam * ∑ a, p a * Z a) = ∑ a, p a * Z a := by
    dsimp only [lam]; field_simp [hσ.ne']
  linarith

/-- Finite-distribution Hoeffding MGF lemma: for any finite probability distribution `p` on `β`
and `g : β → ℝ` bounded in `[-B, B]` with `0 ≤ B` and mean `μ_g = ∑ b, p b * g b`, we have
`∑ b, p b * exp (t * (g b - μ_g)) ≤ exp (t ^ 2 * B ^ 2 / 2)`. -/
private lemma hoeffding_mgf_finset {β : Type*} [Fintype β] {p g : β → ℝ}
    (hp_nn : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ b, g b ∈ Set.Icc (-B) B) (t : ℝ) :
    ∑ b, p b * Real.exp (t * (g b - ∑ b', p b' * g b')) ≤ Real.exp (t ^ 2 * B ^ 2 / 2) := by
  let _ : MeasurableSpace β := ⊤
  have hsum_enn : ∑ b : β, ENNReal.ofReal (p b) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hp_nn b), hp_sum, ENNReal.ofReal_one]
  let pmf : PMF β := PMF.ofFintype (fun b ↦ ENNReal.ofReal (p b)) hsum_enn
  let μ : MeasureTheory.Measure β := pmf.toMeasure
  have _ : MeasureTheory.IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure pmf
  have hint_eq : ∀ f : β → ℝ, ∫ b, f b ∂μ = ∑ b, p b * f b := fun f ↦ by
    rw [PMF.integral_eq_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [pmf, ENNReal.toReal_ofReal (hp_nn b), smul_eq_mul]
  have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := g)
    (a := -B) (b := B) (Measurable.aemeasurable (measurable_of_finite g))
    (MeasureTheory.ae_of_all μ hg)
  have hmgf := hsubG.mgf_le t
  rw [ProbabilityTheory.mgf, hint_eq] at hmgf
  simp only [hint_eq g] at hmgf
  refine hmgf.trans_eq ?_
  push_cast
  rw [Real.norm_of_nonneg (by linarith)]
  congr 1
  ring

/-- Uniform Rademacher MGF bound: `𝔼 ε : Fin m → ℤˣ, exp (t * ∑ i, z[ε i] * c i) ≤
exp (t ^ 2 * (∑ i, c i ^ 2) / 2)`. -/
private lemma rademacher_mgf_le {m : ℕ} (c : Fin m → ℝ) (t : ℝ) :
    (𝔼 ε : Fin m → ℤˣ, Real.exp (t * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * c i)) ≤
      Real.exp (t ^ 2 * (∑ i : Fin m, c i ^ 2) / 2) := by
  have hcard : (Fintype.card (Fin m → ℤˣ) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int]
    push_cast
    rfl
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hcard]
  have hprod : (∑ ε : Fin m → ℤˣ, Real.exp (t * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * c i)) =
      ∏ i : Fin m, (Real.exp (t * c i) + Real.exp (-(t * c i))) := by
    have h1 : ∀ ε : Fin m → ℤˣ,
        Real.exp (t * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * c i) =
        ∏ i : Fin m, Real.exp (t * (((ε i : ℤ) : ℝ) * c i)) := fun ε ↦ by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun i (s : ℤˣ) ↦ Real.exp (t * (((s : ℤ) : ℝ) * c i)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    norm_num
  have hpow : (2 : ℝ) ^ m = ∏ _i : Fin m, (2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, hpow, ← Finset.prod_div_distrib]
  have hcosh : ∀ i : Fin m,
      (Real.exp (t * c i) + Real.exp (-(t * c i))) / 2 ≤ Real.exp (t ^ 2 * c i ^ 2 / 2) := by
    intro i
    have h := hoeffding_mgf_finset (β := Bool) (p := fun _ ↦ (1 / 2 : ℝ))
      (g := fun b ↦ if b then c i else -(c i)) (fun _ ↦ by norm_num) (by simp)
      (abs_nonneg (c i))
      (fun b ↦ by cases b <;> simp [neg_abs_le, neg_le_abs, le_abs_self]) t
    rw [Fintype.sum_bool] at h
    have hmean : (1 / 2 : ℝ) * c i + (1 / 2 : ℝ) * -(c i) = 0 := by ring
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hmean, sub_zero, sq_abs] at h
    rw [mul_neg] at h
    linarith
  calc ∏ i : Fin m, (Real.exp (t * c i) + Real.exp (-(t * c i))) / 2
      ≤ ∏ i : Fin m, Real.exp (t ^ 2 * c i ^ 2 / 2) := by
        gcongr with i
        exact hcosh i
    _ = Real.exp (∑ i : Fin m, t ^ 2 * c i ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 * (∑ i : Fin m, c i ^ 2) / 2) := by
        congr 1; rw [← Finset.sum_div, Finset.mul_sum]

/-- **$L^2$ maximal inequality for finitely many Rademacher sums**:
if `A` is a nonempty finite index set and `∑ i, c a i ^ 2 ≤ σsq` for all `a ∈ A` with `0 < σsq`,
then `𝔼 ε, max_{a ∈ A} (∑ i, ε_i * c a i) ^ 2 ≤ 4 * σsq * log (3 * A.card)`. -/
theorem rademacher_expect_sup'_sq_le {ι : Type*} {m : ℕ}
    {A : Finset ι} (hA : A.Nonempty) (c : ι → Fin m → ℝ) {σsq : ℝ} (hσ : 0 < σsq)
    (hvar : ∀ a ∈ A, ∑ i : Fin m, c a i ^ 2 ≤ σsq) :
    (𝔼 ε : Fin m → ℤˣ, A.sup' hA fun a ↦ (∑ i : Fin m, ((ε i : ℤ) : ℝ) * c a i) ^ 2) ≤
      4 * σsq * Real.log (3 * (A.card : ℝ)) := by
  let _ := Classical.decEq ι
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  have hcard_pos : 0 < A.card := hA.card_pos
  let p : (Fin m → ℤˣ) → ℝ := fun _ ↦ ((Fintype.card (Fin m → ℤˣ) : ℝ))⁻¹
  have hp_nn : ∀ ε, 0 ≤ p ε := fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hp_sum : ∑ ε : Fin m → ℤˣ, p ε = 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let Y : Fin A.card → (Fin m → ℤˣ) → ℝ :=
    fun j ε ↦ ∑ i : Fin m, ((ε i : ℤ) : ℝ) * c (e j).val i
  have hmgf : ∀ j : Fin A.card, ∀ t : ℝ,
      ∑ ε : Fin m → ℤˣ, p ε * Real.exp (t * Y j ε) ≤ Real.exp (t ^ 2 * σsq / 2) := by
    intro j t
    have heq : ∑ ε : Fin m → ℤˣ, p ε * Real.exp (t * Y j ε) =
        𝔼 ε : Fin m → ℤˣ, Real.exp (t * Y j ε) := by
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, Finset.mul_sum]
    rw [heq]
    refine (rademacher_mgf_le (c (e j).val) t).trans (Real.exp_le_exp.mpr ?_)
    have hv := hvar (e j).val (e j).property
    nlinarith [sq_nonneg t]
  have hmain := sum_mul_topS_sq_le (m := A.card) (s := 1) Nat.one_pos hcard_pos hp_nn hp_sum
    hσ hmgf
  simp only [Nat.cast_one, inv_one, one_mul, div_one] at hmain
  have heq_lhs : (𝔼 ε : Fin m → ℤˣ,
      A.sup' hA fun a ↦ (∑ i : Fin m, ((ε i : ℤ) : ℝ) * c a i) ^ 2) =
      ∑ ε : Fin m → ℤˣ, p ε *
        (Finset.powersetCard 1 (Finset.univ : Finset (Fin A.card))).sup'
          (Finset.powersetCard_nonempty.mpr (by simpa using hcard_pos))
          (fun S ↦ ∑ j ∈ S, Y j ε ^ 2) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ congrArg (p ε * ·) ?_
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hA _ fun a ha ↦ ?_
      let j : Fin A.card := e.symm ⟨a, ha⟩
      have hmem : ({j} : Finset (Fin A.card)) ∈
          Finset.powersetCard 1 (Finset.univ : Finset (Fin A.card)) := by
        simp
      have hle := Finset.le_sup' (f := fun S : Finset (Fin A.card) ↦ ∑ i ∈ S, Y i ε ^ 2) hmem
      refine le_trans ?_ hle
      have hej : (e j).val = a := by simp [j]
      simp [Y, hej]
    · refine Finset.sup'_le _ _ fun S hS ↦ ?_
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
      have hle := Finset.le_sup'
        (f := fun a ↦ (∑ i : Fin m, ((ε i : ℤ) : ℝ) * c a i) ^ 2) (e j).property
      refine le_trans ?_ hle
      simp [Y]
  rw [heq_lhs]
  exact hmain

end SubGaussianMax

/-! ### 2. Top-$s$ Empirical Seminorm and Maurey Empirical Covering -/

section TopSMaurey

/-- The top-$s$ empirical $\ell^2$ seminorm associated to rows `X : Fin m → I → ℝ`:
`topSSeminorm X s hs hsm z = max_{|S| = s} (s⁻¹ * ∑ i ∈ S, (∑ j, z j * X i j) ^ 2)^{1/2}`. -/
noncomputable def topSSeminorm {I : Type*} [Fintype I] {m : ℕ}
    (X : Fin m → I → ℝ) (s : ℕ) (_hs : 0 < s) (hsm : s ≤ m) (z : I → ℝ) : ℝ :=
  let subs : Finset (Finset (Fin m)) := Finset.powersetCard s Finset.univ
  have hsubs : subs.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hsm)
  Real.sqrt (subs.sup' hsubs fun S ↦ (s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, z j * X i j) ^ 2)

lemma topSSeminorm_nonneg {I : Type*} [Fintype I] {m : ℕ}
    (X : Fin m → I → ℝ) (s : ℕ) (hs : 0 < s) (hsm : s ≤ m) (z : I → ℝ) :
    0 ≤ topSSeminorm X s hs hsm z :=
  Real.sqrt_nonneg _

lemma topSSeminorm_sq {I : Type*} [Fintype I] {m : ℕ}
    (X : Fin m → I → ℝ) (s : ℕ) (hs : 0 < s) (hsm : s ≤ m) (z : I → ℝ) :
    topSSeminorm X s hs hsm z ^ 2 =
      (Finset.powersetCard s (Finset.univ : Finset (Fin m))).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hsm))
        (fun S ↦ (s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, z j * X i j) ^ 2) := by
  dsimp only [topSSeminorm]
  refine Real.sq_sqrt ?_
  have hsubs : (Finset.powersetCard s (Finset.univ : Finset (Fin m))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hsm)
  obtain ⟨S, hS⟩ := hsubs
  exact (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
    (Finset.le_sup' (f := fun S ↦ (s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, z j * X i j) ^ 2) hS)

lemma topSSeminorm_sub_comm {I : Type*} [Fintype I] {m : ℕ}
    (X : Fin m → I → ℝ) (s : ℕ) (hs : 0 < s) (hsm : s ≤ m) (z w : I → ℝ) :
    topSSeminorm X s hs hsm (z - w) = topSSeminorm X s hs hsm (w - z) := by
  dsimp only [topSSeminorm]
  congr 1
  refine Finset.sup'_congr _ rfl fun S _ ↦ congrArg ((s : ℝ)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : ∑ j : I, (z - w) j * X i j = -(∑ j : I, (w - z) j * X i j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply]; ring
  rw [hneg, neg_sq]

lemma topSSeminorm_add_le {I : Type*} [Fintype I] {m : ℕ}
    (X : Fin m → I → ℝ) (s : ℕ) (hs : 0 < s) (hsm : s ≤ m) (u v : I → ℝ) :
    topSSeminorm X s hs hsm (u + v) ≤
      topSSeminorm X s hs hsm u + topSSeminorm X s hs hsm v := by
  have hnn : 0 ≤ topSSeminorm X s hs hsm u + topSSeminorm X s hs hsm v :=
    add_nonneg (topSSeminorm_nonneg X s hs hsm u) (topSSeminorm_nonneg X s hs hsm v)
  rw [← Real.sqrt_sq hnn]
  dsimp only [topSSeminorm]
  refine Real.sqrt_le_sqrt ?_
  have hsubs : (Finset.powersetCard s (Finset.univ : Finset (Fin m))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hsm)
  refine Finset.sup'_le hsubs _ fun S hS ↦ ?_
  set a : ℝ := Real.sqrt ((s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, u j * X i j) ^ 2)
  set b : ℝ := Real.sqrt ((s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, v j * X i j) ^ 2)
  have ha_le : a ≤ topSSeminorm X s hs hsm u :=
    Real.sqrt_le_sqrt (Finset.le_sup' (f := fun T ↦
      (s : ℝ)⁻¹ * ∑ i ∈ T, (∑ j : I, u j * X i j) ^ 2) hS)
  have hb_le : b ≤ topSSeminorm X s hs hsm v :=
    Real.sqrt_le_sqrt (Finset.le_sup' (f := fun T ↦
      (s : ℝ)⁻¹ * ∑ i ∈ T, (∑ j : I, v j * X i j) ^ 2) hS)
  have hab_sq : (s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, (u + v) j * X i j) ^ 2 ≤ (a + b) ^ 2 := by
    have hs_nn : (0 : ℝ) ≤ (s : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg s)
    have hcs : (∑ i ∈ S, (∑ j : I, u j * X i j) * (∑ j : I, v j * X i j)) ^ 2 ≤
        (∑ i ∈ S, (∑ j : I, u j * X i j) ^ 2) * (∑ i ∈ S, (∑ j : I, v j * X i j) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S _ _
    have hcross : (s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, u j * X i j) * (∑ j : I, v j * X i j) ≤
        a * b := by
      have hsq : ((s : ℝ)⁻¹ * ∑ i ∈ S,
          (∑ j : I, u j * X i j) * (∑ j : I, v j * X i j)) ^ 2 ≤ (a * b) ^ 2 := by
        rw [mul_pow, mul_pow,
          Real.sq_sqrt (mul_nonneg hs_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
          Real.sq_sqrt (mul_nonneg hs_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
        calc ((s : ℝ)⁻¹) ^ 2 *
              (∑ i ∈ S, (∑ j : I, u j * X i j) * (∑ j : I, v j * X i j)) ^ 2
            ≤ ((s : ℝ)⁻¹) ^ 2 *
              ((∑ i ∈ S, (∑ j : I, u j * X i j) ^ 2) *
                (∑ i ∈ S, (∑ j : I, v j * X i j) ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = ((s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, u j * X i j) ^ 2) *
              ((s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, v j * X i j) ^ 2) := by ring
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hexpand : ∑ i ∈ S, (∑ j : I, (u + v) j * X i j) ^ 2 =
        (∑ i ∈ S, (∑ j : I, u j * X i j) ^ 2) +
        2 * (∑ i ∈ S, (∑ j : I, u j * X i j) * (∑ j : I, v j * X i j)) +
        (∑ i ∈ S, (∑ j : I, v j * X i j) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlin : ∑ j : I, (u + v) j * X i j =
          (∑ j : I, u j * X i j) + (∑ j : I, v j * X i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.add_apply]; ring
      rw [hlin]; ring
    have ha2 : a ^ 2 = (s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, u j * X i j) ^ 2 :=
      Real.sq_sqrt (mul_nonneg hs_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hb2 : b ^ 2 = (s : ℝ)⁻¹ * ∑ i ∈ S, (∑ j : I, v j * X i j) ^ 2 :=
      Real.sq_sqrt (mul_nonneg hs_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [hexpand]
    nlinarith [ha2, hb2, hcross]
  refine hab_sq.trans ?_
  have hab_nn : 0 ≤ a + b := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact pow_le_pow_left₀ hab_nn (add_le_add ha_le hb_le) 2

lemma sum_sq_le_mul_topSSeminorm_sq {I : Type*} [Fintype I] {m : ℕ}
    (X : Fin m → I → ℝ) (s : ℕ) (hs : 0 < s) (hsm : s ≤ m)
    {S : Finset (Fin m)} (hScard : S.card ≤ s) (z : I → ℝ) :
    ∑ i ∈ S, (∑ j : I, z j * X i j) ^ 2 ≤ (s : ℝ) * topSSeminorm X s hs hsm z ^ 2 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hScard
    (by simpa using hsm : s ≤ (Finset.univ : Finset (Fin m)).card)
  have hTmem : T ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
  have hle : (s : ℝ)⁻¹ * ∑ i ∈ T, (∑ j : I, z j * X i j) ^ 2 ≤
      topSSeminorm X s hs hsm z ^ 2 := by
    rw [topSSeminorm_sq]
    exact Finset.le_sup' (f := fun U ↦ (s : ℝ)⁻¹ * ∑ i ∈ U, (∑ j : I, z j * X i j) ^ 2) hTmem
  calc ∑ i ∈ S, (∑ j : I, z j * X i j) ^ 2
      ≤ ∑ i ∈ T, (∑ j : I, z j * X i j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ sq_nonneg _
    _ = (s : ℝ) * ((s : ℝ)⁻¹ * ∑ i ∈ T, (∑ j : I, z j * X i j) ^ 2) := by
        field_simp [hs_pos.ne']
    _ ≤ (s : ℝ) * topSSeminorm X s hs hsm z ^ 2 :=
        mul_le_mul_of_nonneg_left hle hs_pos.le

/-- **Maurey empirical covering lemma in the top-$s$ seminorm**:
for rows `X : Fin m → I → ℝ` with `|X i j| ≤ 1`, `0 < k`, `0 < ε`, and `1 ≤ s ≤ m`, letting
`L = max 1 ⌈(4 * k / ε^2) * log (3 * m / s)⌉`, there is a finite set `C : Finset (I → ℝ)` of
cardinality at most `(2 * |I| + 1) ^ L` such that every `z` with `∑ j, |z j| ≤ √k` has some
`c ∈ C` within `topSSeminorm X s hs hsm (z - c) ≤ ε`. -/
theorem exists_maurey_net_topSSeminorm {I : Type*} [Fintype I] {m s : ℕ}
    (hs : 0 < s) (hsm : s ≤ m) {X : Fin m → I → ℝ} (hX : ∀ i j, |X i j| ≤ 1)
    {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    let L : ℕ := max 1 (Nat.ceil (4 * k / ε ^ 2 * Real.log (3 * (m : ℝ) / s)))
    ∃ C : Finset (I → ℝ), C.card ≤ (2 * Fintype.card I + 1) ^ L ∧
      ∀ z : I → ℝ, (∑ j : I, |z j|) ≤ Real.sqrt k →
        ∃ c ∈ C, topSSeminorm X s hs hsm (z - c) ≤ ε := by
  let _ := Classical.decEq I
  let _ := Classical.decEq (I → ℝ)
  intro L
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hL_pos_r : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  let atom : Option (Bool × I) → (I → ℝ)
    | none => 0
    | some (true, j) => fun j' ↦ if j' = j then Real.sqrt k else 0
    | some (false, j) => fun j' ↦ if j' = j then -(Real.sqrt k) else 0
  let avg : (Fin L → Option (Bool × I)) → (I → ℝ) :=
    fun f j' ↦ (L : ℝ)⁻¹ * ∑ ℓ : Fin L, atom (f ℓ) j'
  let C : Finset (I → ℝ) := Finset.univ.image avg
  refine ⟨C, ?_, ?_⟩
  · calc C.card ≤ (Finset.univ : Finset (Fin L → Option (Bool × I))).card :=
          Finset.card_image_le
      _ = (2 * Fintype.card I + 1) ^ L := by
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_option,
            Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  · intro z hz
    let q : Option (Bool × I) → ℝ
      | none => 1 - (∑ j : I, |z j|) / Real.sqrt k
      | some (true, j) => max (z j) 0 / Real.sqrt k
      | some (false, j) => max (-z j) 0 / Real.sqrt k
    have hq_nn : ∀ a, 0 ≤ q a := by
      rintro (_ | ⟨_ | _, j⟩)
      · dsimp only [q]; rw [sub_nonneg, div_le_one hsk_pos]; exact hz
      · dsimp only [q]; positivity
      · dsimp only [q]; positivity
    have hq_sum : ∑ a : Option (Bool × I), q a = 1 := by
      rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp only [q]
      have hpair : (∑ j : I, max (z j) 0 / Real.sqrt k) +
          (∑ j : I, max (-z j) 0 / Real.sqrt k) = (∑ j : I, |z j|) / Real.sqrt k := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← add_div]
        congr 1
        rcases le_total 0 (z j) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
      linarith
    have hq_mean : ∀ i : Fin m,
        ∑ a : Option (Bool × I), q a * (∑ j : I, atom a j * X i j) = ∑ j : I, z j * X i j := by
      intro i
      rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
      have h0 : q none * (∑ j : I, atom none j * X i j) = 0 := by simp [atom]
      have ht : ∑ j : I, q (some (true, j)) * (∑ j' : I, atom (some (true, j)) j' * X i j') =
          ∑ j : I, max (z j) 0 * X i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [atom, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, q]
        field_simp [hsk_pos.ne']
      have hf : ∑ j : I, q (some (false, j)) * (∑ j' : I, atom (some (false, j)) j' * X i j') =
          ∑ j : I, -(max (-z j) 0) * X i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [atom, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, q]
        field_simp [hsk_pos.ne']
      rw [h0, zero_add, ht, hf, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases le_total 0 (z j) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hatom_bdd : ∀ i : Fin m, ∀ a : Option (Bool × I),
        (∑ j : I, atom a j * X i j) ∈ Set.Icc (-(Real.sqrt k)) (Real.sqrt k) := by
      intro i a
      rcases a with _ | ⟨_ | _, j⟩
      · simp only [atom, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Set.mem_Icc]
        exact ⟨by linarith, hsk_pos.le⟩
      · simp only [atom, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Set.mem_Icc]
        have h1 := abs_le.mp (hX i j)
        exact ⟨by nlinarith, by nlinarith⟩
      · simp only [atom, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Set.mem_Icc]
        have h1 := abs_le.mp (hX i j)
        exact ⟨by nlinarith, by nlinarith⟩
    let P : (Fin L → Option (Bool × I)) → ℝ := fun f ↦ ∏ ℓ : Fin L, q (f ℓ)
    have hP_nn : ∀ f, 0 ≤ P f := fun f ↦ Finset.prod_nonneg fun ℓ _ ↦ hq_nn (f ℓ)
    have hP_sum : ∑ f : Fin L → Option (Bool × I), P f = 1 := by
      dsimp only [P]
      rw [← Fintype.prod_sum]
      simp [hq_sum]
    let Y : Fin m → (Fin L → Option (Bool × I)) → ℝ :=
      fun i f ↦ ∑ j : I, (z - avg f) j * X i j
    have hY_eq : ∀ i f, Y i f =
        -(L : ℝ)⁻¹ * ∑ ℓ : Fin L, ((∑ j : I, atom (f ℓ) j * X i j) - ∑ j : I, z j * X i j) := by
      intro i f
      dsimp only [Y, avg]
      have h1 : ∑ j : I, (z j - (L : ℝ)⁻¹ * ∑ ℓ : Fin L, atom (f ℓ) j) * X i j =
          (∑ j : I, z j * X i j) -
          (L : ℝ)⁻¹ * ∑ ℓ : Fin L, ∑ j : I, atom (f ℓ) j * X i j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        congr 2
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      rw [show (∑ j : I, (z - fun j' ↦ (L : ℝ)⁻¹ * ∑ ℓ : Fin L, atom (f ℓ) j') j * X i j) =
          ∑ j : I, (z j - (L : ℝ)⁻¹ * ∑ ℓ : Fin L, atom (f ℓ) j) * X i j from rfl, h1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hL_pos_r.ne']
      ring
    have hmgf : ∀ i : Fin m, ∀ t : ℝ,
        ∑ f : Fin L → Option (Bool × I), P f * Real.exp (t * Y i f) ≤
          Real.exp (t ^ 2 * (k / L) / 2) := by
      intro i t
      have hfactor : ∑ f : Fin L → Option (Bool × I), P f * Real.exp (t * Y i f) =
          ∏ _ℓ : Fin L, ∑ a : Option (Bool × I),
            q a * Real.exp ((-(t / L)) *
              ((∑ j : I, atom a j * X i j) - ∑ j : I, z j * X i j)) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        dsimp only [P]
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [hY_eq i f, ← Real.exp_sum]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      rw [hfactor]
      have hone : ∀ _ℓ : Fin L, ∑ a : Option (Bool × I),
          q a * Real.exp ((-(t / L)) *
            ((∑ j : I, atom a j * X i j) - ∑ j : I, z j * X i j)) ≤
          Real.exp ((-(t / L)) ^ 2 * (Real.sqrt k) ^ 2 / 2) := fun _ ↦ by
        have h := hoeffding_mgf_finset hq_nn hq_sum hsk_pos.le (hatom_bdd i) (-(t / L))
        simpa only [hq_mean i] using h
      calc ∏ _ℓ : Fin L, ∑ a : Option (Bool × I),
              q a * Real.exp ((-(t / L)) *
                ((∑ j : I, atom a j * X i j) - ∑ j : I, z j * X i j))
          ≤ ∏ _ℓ : Fin L, Real.exp ((-(t / L)) ^ 2 * (Real.sqrt k) ^ 2 / 2) := by
            gcongr with ℓ
            · exact fun _ _ ↦ Finset.sum_nonneg fun a _ ↦
                mul_nonneg (hq_nn a) (Real.exp_pos _).le
            · exact hone ℓ
        _ = Real.exp (t ^ 2 * (k / L) / 2) := by
            rw [← Real.exp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Real.sq_sqrt hk.le]
            congr 1
            field_simp [hL_pos_r.ne']
    have hexp_bound := sum_mul_topS_sq_le hs hsm hP_nn hP_sum (σsq := k / L)
      (div_pos hk hL_pos_r) hmgf
    have hL_ge : 4 * k / ε ^ 2 * Real.log (3 * (m : ℝ) / s) ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hbound_le : 4 * (k / L) * Real.log (3 * (m : ℝ) / s) ≤ ε ^ 2 := by
      have h1 : 4 * k * Real.log (3 * (m : ℝ) / s) ≤ ε ^ 2 * L := by
        have h2 := mul_le_mul_of_nonneg_left hL_ge (sq_nonneg ε)
        have h3 : ε ^ 2 * (4 * k / ε ^ 2 * Real.log (3 * (m : ℝ) / s)) =
            4 * k * Real.log (3 * (m : ℝ) / s) := by field_simp [hε.ne']
        linarith
      rw [show 4 * (k / L) * Real.log (3 * (m : ℝ) / s) =
          (4 * k * Real.log (3 * (m : ℝ) / s)) / L by ring, div_le_iff₀ hL_pos_r]
      linarith
    have hsum_sq_le : ∑ f : Fin L → Option (Bool × I),
        P f * topSSeminorm X s hs hsm (z - avg f) ^ 2 ≤ ε ^ 2 := by
      have heq : ∀ f, topSSeminorm X s hs hsm (z - avg f) ^ 2 =
          (Finset.powersetCard s (Finset.univ : Finset (Fin m))).sup'
            (Finset.powersetCard_nonempty.mpr (by simpa using hsm))
            (fun S ↦ (s : ℝ)⁻¹ * ∑ i ∈ S, Y i f ^ 2) := fun f ↦ topSSeminorm_sq X s hs hsm _
      simp_rw [heq]
      exact hexp_bound.trans hbound_le
    by_contra hnone
    push Not at hnone
    have hgt : ∀ f : Fin L → Option (Bool × I),
        ε ^ 2 < topSSeminorm X s hs hsm (z - avg f) ^ 2 := fun f ↦ by
      have h1 := hnone (avg f) (Finset.mem_image_of_mem avg (Finset.mem_univ f))
      nlinarith [topSSeminorm_nonneg X s hs hsm (z - avg f)]
    have hstrict : ε ^ 2 < ∑ f : Fin L → Option (Bool × I),
        P f * topSSeminorm X s hs hsm (z - avg f) ^ 2 := by
      have hne_pos : ∃ f : Fin L → Option (Bool × I), 0 < P f := by
        by_contra hall
        push Not at hall
        have h0 : ∑ f : Fin L → Option (Bool × I), P f = 0 :=
          Finset.sum_eq_zero fun f _ ↦ le_antisymm (hall f) (hP_nn f)
        linarith [hP_sum]
      obtain ⟨f0, hf0⟩ := hne_pos
      calc ε ^ 2 = ∑ f : Fin L → Option (Bool × I), P f * ε ^ 2 := by
            rw [← Finset.sum_mul, hP_sum, one_mul]
        _ < ∑ f : Fin L → Option (Bool × I), P f * topSSeminorm X s hs hsm (z - avg f) ^ 2 :=
            Finset.sum_lt_sum (fun f _ ↦ mul_le_mul_of_nonneg_left (hgt f).le (hP_nn f))
              ⟨f0, Finset.mem_univ f0, mul_lt_mul_of_pos_left (hgt f0) hf0⟩
    linarith

/-- Projecting a Maurey net into a nonempty finite subset `G ⊆ √k B_1^I` at the cost of
halving the net radius. -/
theorem exists_subset_net_topSSeminorm {I : Type*} [Fintype I] {m s : ℕ}
    (hs : 0 < s) (hsm : s ≤ m) {X : Fin m → I → ℝ} (hX : ∀ i j, |X i j| ≤ 1)
    {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    {G : Finset (I → ℝ)} (hG : G.Nonempty) (hG_l1 : ∀ z ∈ G, (∑ j : I, |z j|) ≤ Real.sqrt k) :
    let L : ℕ := max 1 (Nat.ceil (4 * k / (ε / 2) ^ 2 * Real.log (3 * (m : ℝ) / s)))
    ∃ (N : Finset (I → ℝ)) (π : (I → ℝ) → (I → ℝ)),
      N.Nonempty ∧ N ⊆ G ∧ N.card ≤ (2 * Fintype.card I + 1) ^ L ∧
      ∀ z ∈ G, π z ∈ N ∧ topSSeminorm X s hs hsm (z - π z) ≤ ε := by
  let _ := Classical.decEq (I → ℝ)
  intro L
  obtain ⟨C, hC_card, hC_cov⟩ := exists_maurey_net_topSSeminorm hs hsm hX hk (half_pos hε)
  let hit : (I → ℝ) → Prop := fun c ↦ ∃ g ∈ G, topSSeminorm X s hs hsm (g - c) ≤ ε / 2
  let _ := Classical.decPred hit
  let C_hit : Finset (I → ℝ) := C.filter hit
  let pick : (I → ℝ) → (I → ℝ) := fun c ↦
    if h : hit c then Classical.choose h else hG.choose
  let N : Finset (I → ℝ) := C_hit.image pick
  have hN_sub : N ⊆ G := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
    have hh : hit c := (Finset.mem_filter.mp hc).2
    simpa [pick, hh] using (Classical.choose_spec hh).1
  have hN_card : N.card ≤ (2 * Fintype.card I + 1) ^ L :=
    (Finset.card_image_le.trans (Finset.card_filter_le C hit)).trans hC_card
  have hcov : ∀ z ∈ G, ∃ w ∈ N, topSSeminorm X s hs hsm (z - w) ≤ ε := by
    intro z hz
    obtain ⟨c, hcC, hzc⟩ := hC_cov z (hG_l1 z hz)
    have hh : hit c := ⟨z, hz, hzc⟩
    have hc_hit : c ∈ C_hit := Finset.mem_filter.mpr ⟨hcC, hh⟩
    let w : I → ℝ := pick c
    have hwN : w ∈ N := Finset.mem_image_of_mem pick hc_hit
    have hwc : topSSeminorm X s hs hsm (w - c) ≤ ε / 2 := by
      simpa [w, pick, hh] using (Classical.choose_spec hh).2
    have htri : topSSeminorm X s hs hsm (z - w) ≤
        topSSeminorm X s hs hsm (z - c) + topSSeminorm X s hs hsm (w - c) := by
      rw [show z - w = (z - c) + (c - w) by abel]
      refine (topSSeminorm_add_le X s hs hsm (z - c) (c - w)).trans_eq ?_
      rw [topSSeminorm_sub_comm X s hs hsm c w]
    exact ⟨w, hwN, by linarith⟩
  obtain ⟨z0, hz0⟩ := hG
  obtain ⟨w0, hw0N, _⟩ := hcov z0 hz0
  let π : (I → ℝ) → (I → ℝ) := fun z ↦
    if h : z ∈ G then Classical.choose (hcov z h) else w0
  refine ⟨N, π, ⟨w0, hw0N⟩, hN_sub, hN_card, fun z hz ↦ ?_⟩
  simpa [π, hz] using Classical.choose_spec (hcov z hz)

end TopSMaurey

end PaperLib
