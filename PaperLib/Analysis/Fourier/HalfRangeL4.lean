module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.SineCosineSeries

/-!
# Half-Range Fourier Orthogonality, L4 Bound, and Completeness

This file develops the half-range cosine and sine calculus on `[0, 1]` for functions taking
values in real normed and inner product spaces:

* scalar orthogonality of `t ↦ Real.cos (k * π * t)` and `t ↦ Real.sin (k * π * t)` on `[0, 1]`;
* finite vector-valued cosine and sine polynomials (`MeasureTheory.cosinePoly` and
  `MeasureTheory.sinePoly`), their smoothness, derivatives, coefficient extraction, and Parseval
  identities on `[0, 1]`;
* a uniform `L^4` bound for vector-valued cosine polynomials with `O(1 / k)` coefficient decay,
  proved by an elementary cosine-product expansion and square-root telescoping estimates;
* pointwise completeness of the half-range cosine and sine systems for continuous functions on
  `[0, 1]` taking values in a real Hilbert space.

All results are proved under standard Lean axioms.
-/

open scoped InnerProductSpace

public section

namespace MeasureTheory

/-! ### Private utility lemmas -/

private theorem cos_mul_cos_eq (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private theorem sin_mul_sin_eq (x y : ℝ) :
    Real.sin x * Real.sin y = (Real.cos (x - y) - Real.cos (x + y)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

private theorem continuous_finset_sum_fun {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : E))
  | @insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) =
        fun t ↦ f a t + ∑ i ∈ s, f i t := by
      funext t
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum {ι E : Type*}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert x s, f i t) = fun t ↦ f x t + ∑ i ∈ s, f i t := by
      funext t
      exact Finset.sum_insert hx
    rw [hfun]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert x s hx ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert x s, f i t) = fun t ↦ f x t + ∑ i ∈ s, f i t := by
      funext t
      exact Finset.sum_insert hx
    rw [hfun,
      intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
        (intervalIntegrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert hx, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem range_succ_eq_insert_Icc (N : ℕ) :
    Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
  ext k
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

private def natDiff (j k : ℕ) : ℕ :=
  if k ≤ j then j - k else k - j

private theorem natDiff_eq_zero_iff (j k : ℕ) : natDiff j k = 0 ↔ j = k := by
  unfold natDiff
  split_ifs <;> omega

/-! ### Scalar orthogonality on `[0, 1]` -/

private theorem integral_cos_pi_eq_zero {k : ℕ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) = 0 := by
  have hk_ne : (k : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) Real.pi_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.sin (k * Real.pi * s) / ((k : ℝ) * Real.pi))
        (Real.cos (k * Real.pi * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * Real.pi * s) ((k : ℝ) * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi)
    convert hlin.sin.div_const ((k : ℝ) * Real.pi) using 1
    field_simp [hk_ne]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (k * Real.pi * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (k * Real.pi * t)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_nat_mul_pi]

/-- Half-range cosine modes of distinct frequencies are orthogonal on `[0, 1]`. -/
theorem integral_cos_pi_mul_cos_pi_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (0 : ℝ)..1, Real.cos (m * Real.pi * t) * Real.cos (n * Real.pi * t) = 0 := by
  wlog hlt : m < n generalizing m n
  · have hgt : n < m := lt_of_le_of_ne (not_lt.mp hlt) hmn.symm
    simpa [mul_comm] using this hmn.symm hgt
  have hsub : 0 < n - m := Nat.sub_pos_of_lt hlt
  have hadd : 0 < m + n := Nat.add_pos_right m (lt_of_le_of_lt (Nat.zero_le m) hlt)
  have hrew :
      (fun t : ℝ ↦ Real.cos (m * Real.pi * t) * Real.cos (n * Real.pi * t)) =
      fun t : ℝ ↦
        (Real.cos (((n - m : ℕ) : ℝ) * Real.pi * t) +
          Real.cos (((m + n : ℕ) : ℝ) * Real.pi * t)) / 2 := by
    funext t
    rw [cos_mul_cos_eq]
    congr 1
    have h1 : (m : ℝ) * Real.pi * t - (n : ℝ) * Real.pi * t =
        -(((n - m : ℕ) : ℝ) * Real.pi * t) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      ring
    have h2 : (m : ℝ) * Real.pi * t + (n : ℝ) * Real.pi * t =
        ((m + n : ℕ) : ℝ) * Real.pi * t := by
      rw [Nat.cast_add]
      ring
    rw [h1, Real.cos_neg, h2]
  have hc1 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (((n - m : ℕ) : ℝ) * Real.pi * t))
      volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (((n - m : ℕ) : ℝ) * Real.pi * t)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (((m + n : ℕ) : ℝ) * Real.pi * t))
      volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (((m + n : ℕ) : ℝ) * Real.pi * t)).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_div, intervalIntegral.integral_add hc1 hc2,
    integral_cos_pi_eq_zero hsub, integral_cos_pi_eq_zero hadd]
  norm_num

/-- Each positive-frequency half-range cosine mode has `L^2([0, 1])` norm squared `1 / 2`. -/
theorem integral_cos_pi_sq_pos {k : ℕ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) ^ 2 = 1 / 2 := by
  have h2k : 0 < 2 * k := by omega
  have hrew : (fun t : ℝ ↦ Real.cos (k * Real.pi * t) ^ 2) =
      fun t : ℝ ↦ (1 + Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * t)) / 2 := by
    funext t
    have hmul := cos_mul_cos_eq ((k : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi * t)
    have harg : (k : ℝ) * Real.pi * t + (k : ℝ) * Real.pi * t =
        ((2 * k : ℕ) : ℝ) * Real.pi * t := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [sq, hmul, sub_self, Real.cos_zero, harg]
  have hc : IntervalIntegrable (fun t : ℝ ↦ Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * t))
      volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (((2 * k : ℕ) : ℝ) * Real.pi * t)).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_div,
    intervalIntegral.integral_add intervalIntegrable_const hc,
    intervalIntegral.integral_const, integral_cos_pi_eq_zero h2k]
  norm_num

/-- Half-range sine modes of distinct frequencies are orthogonal on `[0, 1]`. -/
theorem integral_sin_pi_mul_sin_pi_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (0 : ℝ)..1, Real.sin (m * Real.pi * t) * Real.sin (n * Real.pi * t) = 0 := by
  wlog hlt : m < n generalizing m n
  · have hgt : n < m := lt_of_le_of_ne (not_lt.mp hlt) hmn.symm
    simpa [mul_comm] using this hmn.symm hgt
  have hsub : 0 < n - m := Nat.sub_pos_of_lt hlt
  have hadd : 0 < m + n := Nat.add_pos_right m (lt_of_le_of_lt (Nat.zero_le m) hlt)
  have hrew :
      (fun t : ℝ ↦ Real.sin (m * Real.pi * t) * Real.sin (n * Real.pi * t)) =
      fun t : ℝ ↦
        (Real.cos (((n - m : ℕ) : ℝ) * Real.pi * t) -
          Real.cos (((m + n : ℕ) : ℝ) * Real.pi * t)) / 2 := by
    funext t
    rw [sin_mul_sin_eq]
    congr 1
    have h1 : (m : ℝ) * Real.pi * t - (n : ℝ) * Real.pi * t =
        -(((n - m : ℕ) : ℝ) * Real.pi * t) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      ring
    have h2 : (m : ℝ) * Real.pi * t + (n : ℝ) * Real.pi * t =
        ((m + n : ℕ) : ℝ) * Real.pi * t := by
      rw [Nat.cast_add]
      ring
    rw [h1, Real.cos_neg, h2]
  have hc1 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (((n - m : ℕ) : ℝ) * Real.pi * t))
      volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (((n - m : ℕ) : ℝ) * Real.pi * t)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (((m + n : ℕ) : ℝ) * Real.pi * t))
      volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Real.cos (((m + n : ℕ) : ℝ) * Real.pi * t)).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_div, intervalIntegral.integral_sub hc1 hc2,
    integral_cos_pi_eq_zero hsub, integral_cos_pi_eq_zero hadd]
  norm_num

/-- Each positive-frequency half-range sine mode has `L^2([0, 1])` norm squared `1 / 2`. -/
theorem integral_sin_pi_sq {k : ℕ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) ^ 2 = 1 / 2 := by
  have hrew : (fun t : ℝ ↦ Real.sin (k * Real.pi * t) ^ 2) =
      fun t : ℝ ↦ 1 - Real.cos (k * Real.pi * t) ^ 2 := by
    funext t
    exact Real.sin_sq (k * Real.pi * t)
  have hc : IntervalIntegrable (fun t : ℝ ↦ Real.cos (k * Real.pi * t) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (k * Real.pi * t) ^ 2).intervalIntegrable _ _
  rw [hrew, intervalIntegral.integral_sub intervalIntegrable_const hc,
    intervalIntegral.integral_const, integral_cos_pi_sq_pos hk]
  norm_num

/-! ### Finite vector-valued cosine and sine polynomials -/

/-- Finite half-range cosine polynomial of degree `N` with coefficients `b : ℕ → E`. -/
noncomputable def cosinePoly {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (b : ℕ → E) (t : ℝ) : E :=
  ∑ k ∈ Finset.range (N + 1), Real.cos (k * Real.pi * t) • b k

/-- Function-level definitional expansion of `MeasureTheory.cosinePoly`. -/
theorem cosinePoly_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (b : ℕ → E) :
    cosinePoly N b = fun t ↦ ∑ k ∈ Finset.range (N + 1), Real.cos (k * Real.pi * t) • b k := by
  funext t
  unfold cosinePoly
  rfl

/-- Pointwise evaluation of `MeasureTheory.cosinePoly`. -/
@[simp]
theorem cosinePoly_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (b : ℕ → E) (t : ℝ) :
    cosinePoly N b t = ∑ k ∈ Finset.range (N + 1), Real.cos (k * Real.pi * t) • b k := by
  unfold cosinePoly
  rfl

/-- A finite half-range cosine polynomial is continuous. -/
theorem continuous_cosinePoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (b : ℕ → E) : Continuous (cosinePoly N b) := by
  rw [cosinePoly_def]
  exact continuous_finset_sum_fun _ fun k _ ↦ by fun_prop

/-- A finite half-range cosine polynomial is `C^n` for every smoothness order `n`. -/
theorem contDiff_cosinePoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (N : ℕ) (b : ℕ → E) : ContDiff ℝ n (cosinePoly N b) := by
  rw [cosinePoly_def]
  exact ContDiff.sum fun k _ ↦
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const

/-- Termwise derivative of a finite half-range cosine polynomial. -/
theorem hasDerivAt_cosinePoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (b : ℕ → E) (t : ℝ) :
    HasDerivAt (cosinePoly N b)
      (∑ k ∈ Finset.range (N + 1),
        (-((k : ℝ) * Real.pi * Real.sin (k * Real.pi * t))) • b k) t := by
  rw [cosinePoly_def]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * Real.pi * s) ((k : ℝ) * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * s))
      (-((k : ℝ) * Real.pi * Real.sin ((k : ℝ) * Real.pi * t))) t := by
    convert hlin.cos using 1
    ring
  simpa using hcos.smul_const (b k)

/-- Finite half-range sine polynomial of degree `N` with coefficients `a : ℕ → E`. -/
noncomputable def sinePoly {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a : ℕ → E) (t : ℝ) : E :=
  ∑ k ∈ Finset.Icc 1 N, Real.sin (k * Real.pi * t) • a k

/-- Function-level definitional expansion of `MeasureTheory.sinePoly`. -/
theorem sinePoly_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a : ℕ → E) :
    sinePoly N a = fun t ↦ ∑ k ∈ Finset.Icc 1 N, Real.sin (k * Real.pi * t) • a k := by
  funext t
  unfold sinePoly
  rfl

/-- Pointwise evaluation of `MeasureTheory.sinePoly`. -/
@[simp]
theorem sinePoly_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a : ℕ → E) (t : ℝ) :
    sinePoly N a t = ∑ k ∈ Finset.Icc 1 N, Real.sin (k * Real.pi * t) • a k := by
  unfold sinePoly
  rfl

/-- A finite half-range sine polynomial is continuous. -/
theorem continuous_sinePoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (a : ℕ → E) : Continuous (sinePoly N a) := by
  rw [sinePoly_def]
  exact continuous_finset_sum_fun _ fun k _ ↦ by fun_prop

/-- A finite half-range sine polynomial is `C^n` for every smoothness order `n`. -/
theorem contDiff_sinePoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (N : ℕ) (a : ℕ → E) : ContDiff ℝ n (sinePoly N a) := by
  rw [sinePoly_def]
  exact ContDiff.sum fun k _ ↦
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const

/-- Termwise derivative of a finite half-range sine polynomial. -/
theorem hasDerivAt_sinePoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (a : ℕ → E) (t : ℝ) :
    HasDerivAt (sinePoly N a)
      (∑ k ∈ Finset.Icc 1 N,
        ((k : ℝ) * Real.pi * Real.cos (k * Real.pi * t)) • a k) t := by
  rw [sinePoly_def]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * Real.pi * s) ((k : ℝ) * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * s))
      ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * t)) t := by
    convert hlin.sin using 1
    ring
  simpa using hsin.smul_const (a k)

/-- Every finite half-range sine polynomial vanishes at `0`. -/
theorem sinePoly_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a : ℕ → E) : sinePoly N a 0 = 0 := by
  simp

/-- Every finite half-range sine polynomial vanishes at `1`. -/
theorem sinePoly_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a : ℕ → E) : sinePoly N a 1 = 0 := by
  simp [Real.sin_nat_mul_pi]

/-- Parseval identity on `[0, 1]` for a finite vector-valued cosine polynomial. -/
theorem integral_norm_sq_cosinePoly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (b : ℕ → E) :
    ∫ t in (0 : ℝ)..1, ‖cosinePoly N b t‖ ^ 2 =
      ‖b 0‖ ^ 2 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, ‖b k‖ ^ 2 := by
  have hexp :
      (fun t : ℝ ↦ ‖cosinePoly N b t‖ ^ 2) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        (Real.cos (j * Real.pi * t) * Real.cos (k * Real.pi * t)) * ⟪b j, b k⟫_ℝ := by
    funext t
    rw [← real_inner_self_eq_norm_sq, cosinePoly_apply, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hexp, intervalIntegral_finset_sum]
  · have hinner : ∀ j ∈ Finset.range (N + 1),
        (∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range (N + 1),
          (Real.cos (j * Real.pi * t) * Real.cos (k * Real.pi * t)) * ⟪b j, b k⟫_ℝ) =
        (if j = 0 then (1 : ℝ) else 1 / 2) * ‖b j‖ ^ 2 := by
      intro j hj
      rw [intervalIntegral_finset_sum _ fun (k : ℕ) _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          (Real.cos (j * Real.pi * t) * Real.cos (k * Real.pi * t)) *
            ⟪b j, b k⟫_ℝ).intervalIntegrable _ _]
      rw [Finset.sum_eq_single j]
      · rw [intervalIntegral.integral_mul_const, real_inner_self_eq_norm_sq]
        split_ifs with h0
        · subst h0
          simp
        · have hsq :
              (fun t : ℝ ↦ Real.cos (j * Real.pi * t) * Real.cos (j * Real.pi * t)) =
              fun t : ℝ ↦ Real.cos (j * Real.pi * t) ^ 2 := by
            funext t
            ring
          rw [hsq, integral_cos_pi_sq_pos (Nat.pos_of_ne_zero h0)]
      · intro k _ hkj
        rw [intervalIntegral.integral_mul_const,
          integral_cos_pi_mul_cos_pi_eq_zero hkj.symm, zero_mul]
      · intro hnj
        exact absurd hj hnj
    rw [Finset.sum_congr rfl hinner, range_succ_eq_insert_Icc,
      Finset.sum_insert (by simp), Finset.mul_sum]
    simp only [↓reduceIte, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
    simp [hk0]
  · intro j _
    exact (continuous_finset_sum_fun _ fun k _ ↦ by fun_prop).intervalIntegrable _ _

/-- Parseval identity on `[0, 1]` for a finite vector-valued sine polynomial. -/
theorem integral_norm_sq_sinePoly {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (a : ℕ → E) :
    ∫ t in (0 : ℝ)..1, ‖sinePoly N a t‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, ‖a k‖ ^ 2 := by
  have hexp :
      (fun t : ℝ ↦ ‖sinePoly N a t‖ ^ 2) =
      fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (Real.sin (j * Real.pi * t) * Real.sin (k * Real.pi * t)) * ⟪a j, a k⟫_ℝ := by
    funext t
    rw [← real_inner_self_eq_norm_sq, sinePoly_apply, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hexp, intervalIntegral_finset_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral_finset_sum _ fun (k : ℕ) _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        (Real.sin (j * Real.pi * t) * Real.sin (k * Real.pi * t)) *
          ⟪a j, a k⟫_ℝ).intervalIntegrable _ _]
    rw [Finset.sum_eq_single j]
    · rw [intervalIntegral.integral_mul_const, real_inner_self_eq_norm_sq]
      have hsq :
          (fun t : ℝ ↦ Real.sin (j * Real.pi * t) * Real.sin (j * Real.pi * t)) =
          fun t : ℝ ↦ Real.sin (j * Real.pi * t) ^ 2 := by
        funext t
        ring
      rw [hsq, integral_sin_pi_sq (Finset.mem_Icc.mp hj).1]
    · intro k _ hkj
      rw [intervalIntegral.integral_mul_const,
        integral_sin_pi_mul_sin_pi_eq_zero hkj.symm, zero_mul]
    · intro hnj
      exact absurd hj hnj
  · intro j _
    exact (continuous_finset_sum_fun _ fun k _ ↦ by fun_prop).intervalIntegrable _ _

/-- `L^2([0, 1])` pairing between a finite cosine polynomial and the derivative of a finite sine
polynomial. -/
theorem integral_inner_cosinePoly_deriv_sinePoly
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (b a : ℕ → E) :
    ∫ t in (0 : ℝ)..1,
      ⟪cosinePoly N b t,
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi * Real.cos (k * Real.pi * t)) • a k⟫_ℝ =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪b k, a k⟫_ℝ := by
  have hexp :
      (fun t : ℝ ↦ ⟪cosinePoly N b t,
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi * Real.cos (k * Real.pi * t)) • a k⟫_ℝ) =
      fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (N + 1),
        (Real.cos (j * Real.pi * t) * Real.cos (k * Real.pi * t)) *
          ((k : ℝ) * Real.pi * ⟪b j, a k⟫_ℝ) := by
    funext t
    rw [cosinePoly_apply, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hexp, intervalIntegral_finset_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [intervalIntegral_finset_sum _ fun (j : ℕ) _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        (Real.cos (j * Real.pi * t) * Real.cos (k * Real.pi * t)) *
          ((k : ℝ) * Real.pi * ⟪b j, a k⟫_ℝ)).intervalIntegrable _ _]
    have hk_range : k ∈ Finset.range (N + 1) := by
      have := (Finset.mem_Icc.mp hk).2
      simp only [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single k]
    · rw [intervalIntegral.integral_mul_const]
      have hsq :
          (fun t : ℝ ↦ Real.cos (k * Real.pi * t) * Real.cos (k * Real.pi * t)) =
          fun t : ℝ ↦ Real.cos (k * Real.pi * t) ^ 2 := by
        funext t
        ring
      rw [hsq, integral_cos_pi_sq_pos (Finset.mem_Icc.mp hk).1]
    · intro j _ hjk
      rw [intervalIntegral.integral_mul_const,
        integral_cos_pi_mul_cos_pi_eq_zero hjk, zero_mul]
    · intro hnk
      exact absurd hk_range hnk
  · intro k _
    exact (continuous_finset_sum_fun _ fun j _ ↦ by fun_prop).intervalIntegrable _ _

/-- Projection of a finite cosine polynomial onto the `k`-th half-range cosine mode on `[0, 1]`. -/
theorem integral_cosinePoly_mul_cos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (N : ℕ) (b : ℕ → E) {k : ℕ} (hk : k ≤ N) :
    ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • cosinePoly N b t =
      if k = 0 then b 0 else (1 / 2 : ℝ) • b k := by
  have hexp :
      (fun t : ℝ ↦ Real.cos (k * Real.pi * t) • cosinePoly N b t) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (N + 1),
        (Real.cos (k * Real.pi * t) * Real.cos (j * Real.pi * t)) • b j := by
    funext t
    rw [cosinePoly_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  rw [hexp, intervalIntegral_finset_sum]
  · have hk_range : k ∈ Finset.range (N + 1) := by
      simp only [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single k]
    · rw [intervalIntegral.integral_smul_const]
      split_ifs with h0
      · subst h0
        simp
      · have hsq :
            (fun t : ℝ ↦ Real.cos (k * Real.pi * t) * Real.cos (k * Real.pi * t)) =
            fun t : ℝ ↦ Real.cos (k * Real.pi * t) ^ 2 := by
          funext t
          ring
        rw [hsq, integral_cos_pi_sq_pos (Nat.pos_of_ne_zero h0)]
    · intro j _ hjk
      rw [intervalIntegral.integral_smul_const,
        integral_cos_pi_mul_cos_pi_eq_zero hjk.symm, zero_smul]
    · intro hnk
      exact absurd hk_range hnk
  · intro j _
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (Real.cos (k * Real.pi * t) * Real.cos (j * Real.pi * t)) • b j).intervalIntegrable _ _

/-- Projection of a finite sine polynomial onto the `k`-th half-range sine mode on `[0, 1]`. -/
theorem integral_sinePoly_mul_sin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (N : ℕ) (a : ℕ → E) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • sinePoly N a t =
      (1 / 2 : ℝ) • a k := by
  have hexp :
      (fun t : ℝ ↦ Real.sin (k * Real.pi * t) • sinePoly N a t) =
      fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 N,
        (Real.sin (k * Real.pi * t) * Real.sin (j * Real.pi * t)) • a j := by
    funext t
    rw [sinePoly_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  rw [hexp, intervalIntegral_finset_sum]
  · have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk1, hkN⟩
    rw [Finset.sum_eq_single k]
    · rw [intervalIntegral.integral_smul_const]
      have hsq :
          (fun t : ℝ ↦ Real.sin (k * Real.pi * t) * Real.sin (k * Real.pi * t)) =
          fun t : ℝ ↦ Real.sin (k * Real.pi * t) ^ 2 := by
        funext t
        ring
      rw [hsq, integral_sin_pi_sq hk1]
    · intro j _ hjk
      rw [intervalIntegral.integral_smul_const,
        integral_sin_pi_mul_sin_pi_eq_zero hjk.symm, zero_smul]
    · intro hnk
      exact absurd hk_mem hnk
  · intro j _
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (Real.sin (k * Real.pi * t) * Real.sin (j * Real.pi * t)) • a j).intervalIntegrable _ _

/-! ### Uniform `L^4` bound from `O(1 / k)` cosine decay -/

private noncomputable def decayWeight (k : ℕ) : ℝ :=
  if k = 0 then 1 else 1 / (k : ℝ)

private theorem decayWeight_nonneg (k : ℕ) : 0 ≤ decayWeight k := by
  unfold decayWeight
  split_ifs
  · exact zero_le_one
  · positivity

private noncomputable def harmSum (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ)

private theorem one_le_harmSum {m : ℕ} (hm : 1 ≤ m) : 1 ≤ harmSum m := by
  unfold harmSum
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  calc
    (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) :=
      Finset.single_le_sum (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) (fun j _ ↦ by positivity) hmem

private theorem sum_inv_sq_le_two_sub_inv :
    ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne',
        div_le_div_iff₀ (sq_pos_of_pos hk1_pos) (mul_pos hk_pos hk1_pos)]
      push_cast
      nlinarith
    linarith

private theorem sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h := sum_inv_sq_le_two_sub_inv N hN
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private theorem harmSum_le_four_sqrt_sqrt (m : ℕ) :
    harmSum m ≤ 4 * Real.sqrt (Real.sqrt (m : ℝ)) := by
  induction m with
  | zero =>
    simp [harmSum]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hharm : harmSum (k + 1) = 1 / ((k + 1 : ℕ) : ℝ) + harmSum k := by
      unfold harmSum
      rw [hIcc, Finset.sum_insert (by simp)]
    rw [hharm]
    set a : ℝ := Real.sqrt (Real.sqrt ((k + 1 : ℕ) : ℝ))
    set b : ℝ := Real.sqrt (Real.sqrt (k : ℝ))
    have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
    have hba : b ≤ a := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k))
    have ha_ge_one : 1 ≤ a := by
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have h2 : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt h1
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h2
    have ha4 : a ^ 4 = ((k + 1 : ℕ) : ℝ) := by
      have hsq : a ^ 2 = Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc
        a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ = (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 := by rw [hsq]
        _ = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hb4 : b ^ 4 = (k : ℝ) := by
      have hsq : b ^ 2 = Real.sqrt (k : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc
        b ^ 4 = (b ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (k : ℝ)) ^ 2 := by rw [hsq]
        _ = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hdiff : a ^ 4 - b ^ 4 = 1 := by
      rw [ha4, hb4]
      push_cast
      ring
    have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
    have hb3 : b ^ 3 ≤ a ^ 3 := by nlinarith
    have hpoly : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * a ^ 3 := by
      nlinarith [sq_nonneg a, sq_nonneg b]
    have hstep1 : 1 ≤ 4 * a ^ 3 * (a - b) := by
      have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
      nlinarith
    have ha3_le : a ^ 3 ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [← ha4]
      nlinarith [sq_nonneg a]
    have hstep2 : 1 ≤ 4 * ((k + 1 : ℕ) : ℝ) * (a - b) := by nlinarith
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 4 * (a - b) := by
      rw [div_le_iff₀ hk1_pos]
      linarith
    linarith

private theorem sum_inv_mul_sqrt_le_three_sub :
    ∀ M : ℕ, 1 ≤ M →
      ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        3 - 2 / Real.sqrt (M : ℝ) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    set u : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
    set v : ℝ := Real.sqrt (k : ℝ)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hvu : v ≤ u := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hu2 : u ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hv2 : v ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hdiff : u ^ 2 - v ^ 2 = 1 := by
      rw [hu2, hv2]
      push_cast
      ring
    have hnum : v ≤ 2 * u ^ 2 * (u - v) := by
      have h1 : v * (u + v) ≤ 2 * u ^ 2 := by nlinarith
      have h2 : (u - v) * (u + v) = 1 := by nlinarith
      nlinarith
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * u) ≤ 2 / v - 2 / u := by
      rw [← hu2, div_sub_div _ _ hv_pos.ne' hu_pos.ne',
        div_le_div_iff₀ (mul_pos (sq_pos_of_pos hu_pos) hu_pos) (mul_pos hv_pos hu_pos)]
      nlinarith
    linarith

private theorem sum_inv_mul_sqrt_le_three (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 3 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have h := sum_inv_mul_sqrt_le_three_sub M hM
    have hpos : (0 : ℝ) ≤ 2 / Real.sqrt (M : ℝ) := by positivity
    linarith

private theorem sum_decayWeight_add_le (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      if j + k = m then decayWeight j * decayWeight k else 0) ≤
      (4 / (m : ℝ)) * harmSum m := by
  have hle_full :
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if j + k = m then decayWeight j * decayWeight k else 0) ≤
      ∑ j ∈ Finset.range (m + 1), decayWeight j * decayWeight (m - j) := by
    have hinner : ∀ j ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.range (N + 1),
          if j + k = m then decayWeight j * decayWeight k else 0) ≤
        if j ≤ m then decayWeight j * decayWeight (m - j) else 0 := by
      intro j _
      split_ifs with hjm
      · by_cases hmem : m - j ∈ Finset.range (N + 1)
        · rw [Finset.sum_eq_single (m - j)]
          · simp [Nat.add_sub_of_le hjm]
          · intro k _ hk
            have hne : j + k ≠ m := by omega
            simp [hne]
          · intro hnm
            exact absurd hmem hnm
        · rw [Finset.sum_eq_zero]
          · exact mul_nonneg (decayWeight_nonneg j) (decayWeight_nonneg (m - j))
          · intro k hk
            have hne : j + k ≠ m := by
              intro heq
              exact hmem (by rw [← heq, Nat.add_sub_cancel_left]; exact hk)
            simp [hne]
      · rw [Finset.sum_eq_zero]
        intro k _
        have hne : j + k ≠ m := by omega
        simp [hne]
    calc
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if j + k = m then decayWeight j * decayWeight k else 0)
          ≤ ∑ j ∈ Finset.range (N + 1),
            if j ≤ m then decayWeight j * decayWeight (m - j) else 0 :=
        Finset.sum_le_sum hinner
      _ = ∑ j ∈ (Finset.range (N + 1)).filter (· ≤ m),
            decayWeight j * decayWeight (m - j) := by
        rw [Finset.sum_filter]
      _ ≤ ∑ j ∈ Finset.range (m + 1), decayWeight j * decayWeight (m - j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦
          mul_nonneg (decayWeight_nonneg j) (decayWeight_nonneg (m - j))
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        omega
  have hsplit :
      (∑ j ∈ Finset.range (m + 1), decayWeight j * decayWeight (m - j)) =
      1 / (m : ℝ) + 1 / (m : ℝ) +
        ∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((j : ℝ) * ((m - j : ℕ) : ℝ)) := by
    have hset : Finset.range (m + 1) = insert 0 (insert m (Finset.Icc 1 (m - 1))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not : (0 : ℕ) ∉ insert m (Finset.Icc 1 (m - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hm_not : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert h0_not, Finset.sum_insert hm_not]
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    have h0term : decayWeight 0 * decayWeight (m - 0) = 1 / (m : ℝ) := by
      simp [decayWeight, hm0]
    have hmterm : decayWeight m * decayWeight (m - m) = 1 / (m : ℝ) := by
      simp [decayWeight, hm0]
    rw [h0term, hmterm]
    have hmid :
        (∑ j ∈ Finset.Icc 1 (m - 1), decayWeight j * decayWeight (m - j)) =
        ∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((j : ℝ) * ((m - j : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
      have hj0 : j ≠ 0 := by omega
      have hmj0 : m - j ≠ 0 := by omega
      simp [decayWeight, hj0, hmj0]
      ring
    rw [hmid]
    ring
  have hmid_le :
      (∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((j : ℝ) * ((m - j : ℕ) : ℝ))) ≤
      (2 / (m : ℝ)) * harmSum m := by
    have hpf : ∀ j ∈ Finset.Icc 1 (m - 1),
        (1 : ℝ) / ((j : ℝ) * ((m - j : ℕ) : ℝ)) =
        (1 / (m : ℝ)) * (1 / (j : ℝ) + 1 / ((m - j : ℕ) : ℝ)) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m - 1 := (Finset.mem_Icc.mp hj).2
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hsum_cast : (j : ℝ) + ((m - j : ℕ) : ℝ) = (m : ℝ) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      field_simp [hj_pos.ne', hmj_pos.ne', hm_pos.ne']
      linarith
    rw [Finset.sum_congr rfl hpf, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (j : ℝ)) ≤ harmSum m := by
      unfold harmSum
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ ↦ by positivity
      intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    have h2 : (∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - j : ℕ) : ℝ)) ≤ harmSum m := by
      have heq : (∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - j : ℕ) : ℝ)) =
          ∑ r ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (r : ℝ) := by
        refine Finset.sum_nbij' (fun j ↦ m - j) (fun r ↦ m - r) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro r hr; simp only [Finset.mem_Icc] at hr; omega
        · intro j _; rfl
      rw [heq]
      exact h1
    calc
      (1 / (m : ℝ)) *
          ((∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (j : ℝ)) +
            ∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - j : ℕ) : ℝ))
          ≤ (1 / (m : ℝ)) * (harmSum m + harmSum m) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = (2 / (m : ℝ)) * harmSum m := by ring
  have hH1 : 1 ≤ harmSum m := one_le_harmSum hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1m : 1 / (m : ℝ) ≤ (1 / (m : ℝ)) * harmSum m := by
    nlinarith [div_pos zero_lt_one hm_pos]
  have h4eq : (4 / (m : ℝ)) * harmSum m =
      (1 / (m : ℝ)) * harmSum m + (1 / (m : ℝ)) * harmSum m + (2 / (m : ℝ)) * harmSum m := by
    ring
  linarith

private theorem sum_decayWeight_shift_le (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (N + 1), decayWeight j * decayWeight (j + m)) ≤
      (2 / (m : ℝ)) * harmSum m := by
  rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have h0term : decayWeight 0 * decayWeight (0 + m) = 1 / (m : ℝ) := by
    simp [decayWeight, hm0]
  rw [h0term]
  have hpf : ∀ j ∈ Finset.Icc 1 N,
      decayWeight j * decayWeight (j + m) =
      (1 / (m : ℝ)) * (1 / (j : ℝ) - 1 / ((j + m : ℕ) : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj0 : j ≠ 0 := by omega
    have hjm0 : j + m ≠ 0 := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hjm_pos : (0 : ℝ) < ((j + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    simp only [decayWeight, hj0, hjm0, ↓reduceIte]
    field_simp [hj_pos.ne', hjm_pos.ne', hm_pos.ne']
    push_cast
    ring
  rw [Finset.sum_congr rfl hpf, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hshift :
      (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((j + m : ℕ) : ℝ)) =
      ∑ r ∈ Finset.Icc (1 + m) (N + m), (1 : ℝ) / (r : ℝ) := by
    refine Finset.sum_nbij' (fun j ↦ j + m) (fun r ↦ r - m) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro j _; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr; omega
    · intro j _; rfl
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 m ∪ Finset.Icc (1 + m) (N + m) := by
    intro j hj
    simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (1 + m) (N + m)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  have hle_union :
      (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) ≤
      harmSum m + ∑ r ∈ Finset.Icc (1 + m) (N + m), (1 : ℝ) / (r : ℝ) := by
    calc
      (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ))
          ≤ ∑ r ∈ Finset.Icc 1 m ∪ Finset.Icc (1 + m) (N + m), (1 : ℝ) / (r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ by positivity
      _ = harmSum m + ∑ r ∈ Finset.Icc (1 + m) (N + m), (1 : ℝ) / (r : ℝ) := by
        rw [Finset.sum_union hdisj, harmSum]
  have hdiff_le :
      (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) -
        (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((j + m : ℕ) : ℝ)) ≤ harmSum m := by
    rw [hshift]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hH1 : 1 ≤ harmSum m := one_le_harmSum hm
  have h1 : (1 / (m : ℝ)) *
      ((∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ)) -
        (∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((j + m : ℕ) : ℝ))) ≤
      (1 / (m : ℝ)) * harmSum m :=
    mul_le_mul_of_nonneg_left hdiff_le (by positivity)
  have h2 : 1 / (m : ℝ) ≤ (1 / (m : ℝ)) * harmSum m := by
    nlinarith [div_pos zero_lt_one hm_pos]
  have h2eq : (2 / (m : ℝ)) * harmSum m =
      (1 / (m : ℝ)) * harmSum m + (1 / (m : ℝ)) * harmSum m := by
    ring
  linarith

private theorem sum_decayWeight_diff_le (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      if natDiff j k = m then decayWeight j * decayWeight k else 0) ≤
      (4 / (m : ℝ)) * harmSum m := by
  have hsplit : ∀ j k : ℕ,
      (if natDiff j k = m then decayWeight j * decayWeight k else (0 : ℝ)) ≤
      (if k = j + m then decayWeight j * decayWeight k else 0) +
      (if j = k + m then decayWeight j * decayWeight k else 0) := by
    intro j k
    have hnn : 0 ≤ decayWeight j * decayWeight k :=
      mul_nonneg (decayWeight_nonneg j) (decayWeight_nonneg k)
    split_ifs with h1 h2 h3
    · linarith
    · linarith
    · linarith
    · exfalso
      unfold natDiff at h1
      split_ifs at h1 <;> omega
    · linarith
    · linarith
    · linarith
    · linarith
  have hsum_le :
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if natDiff j k = m then decayWeight j * decayWeight k else 0) ≤
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if k = j + m then decayWeight j * decayWeight k else 0) +
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if j = k + m then decayWeight j * decayWeight k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ hsplit j k
  have hfirst :
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if k = j + m then decayWeight j * decayWeight k else 0) ≤
      ∑ j ∈ Finset.range (N + 1), decayWeight j * decayWeight (j + m) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hmem : j + m ∈ Finset.range (N + 1)
    · rw [Finset.sum_eq_single (j + m)]
      · simp
      · intro k _ hk; simp [hk]
      · intro hnm; exact absurd hmem hnm
    · rw [Finset.sum_eq_zero]
      · exact mul_nonneg (decayWeight_nonneg j) (decayWeight_nonneg (j + m))
      · intro k hk
        have hne : k ≠ j + m := fun heq ↦ hmem (heq ▸ hk)
        simp [hne]
  have hsecond :
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if j = k + m then decayWeight j * decayWeight k else 0) ≤
      ∑ k ∈ Finset.range (N + 1), decayWeight k * decayWeight (k + m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hmem : k + m ∈ Finset.range (N + 1)
    · rw [Finset.sum_eq_single (k + m)]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · intro hnm; exact absurd hmem hnm
    · rw [Finset.sum_eq_zero]
      · exact mul_nonneg (decayWeight_nonneg k) (decayWeight_nonneg (k + m))
      · intro j hj
        have hne : j ≠ k + m := fun heq ↦ hmem (heq ▸ hj)
        simp [hne]
  have hshift := sum_decayWeight_shift_le N hm
  have h4eq : (4 / (m : ℝ)) * harmSum m =
      (2 / (m : ℝ)) * harmSum m + (2 / (m : ℝ)) * harmSum m := by
    ring
  linarith

private noncomputable def sqCosCoeff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (b : ℕ → E) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if j + k = m then ⟪b j, b k⟫_ℝ else 0) +
     (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if natDiff j k = m then ⟪b j, b k⟫_ℝ else 0))

private theorem norm_sq_cosinePoly_eq_cosinePoly
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (b : ℕ → E) (t : ℝ) :
    ‖cosinePoly N b t‖ ^ 2 = cosinePoly (2 * N) (sqCosCoeff N b) t := by
  have hcos_diff : ∀ j k : ℕ,
      Real.cos ((j : ℝ) * Real.pi * t - (k : ℝ) * Real.pi * t) =
      Real.cos ((natDiff j k : ℝ) * Real.pi * t) := by
    intro j k
    unfold natDiff
    split_ifs with hkj
    · rw [Nat.cast_sub hkj]
      ring_nf
    · have hjk : j ≤ k := le_of_not_ge hkj
      rw [Nat.cast_sub hjk]
      have harg : (j : ℝ) * Real.pi * t - (k : ℝ) * Real.pi * t =
          -(((k : ℝ) - (j : ℝ)) * Real.pi * t) := by ring
      rw [harg, Real.cos_neg]
  symm
  rw [cosinePoly_apply]
  simp only [smul_eq_mul, sqCosCoeff]
  have h1 : ∀ m ∈ Finset.range (2 * N + 1),
      Real.cos (m * Real.pi * t) *
        ((1 / 2 : ℝ) *
          ((∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
              if j + k = m then ⟪b j, b k⟫_ℝ else 0) +
           (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
              if natDiff j k = m then ⟪b j, b k⟫_ℝ else 0))) =
      (1 / 2 : ℝ) *
        ((Real.cos (m * Real.pi * t) *
            ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
              if j + k = m then ⟪b j, b k⟫_ℝ else 0) +
         (Real.cos (m * Real.pi * t) *
            ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
              if natDiff j k = m then ⟪b j, b k⟫_ℝ else 0)) := by
    intro m _
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hswap : ∀ (f : ℕ → ℕ → ℕ),
      (∀ j ∈ Finset.range (N + 1), ∀ k ∈ Finset.range (N + 1),
        f j k ∈ Finset.range (2 * N + 1)) →
      (∑ m ∈ Finset.range (2 * N + 1), Real.cos (m * Real.pi * t) *
        ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if f j k = m then ⟪b j, b k⟫_ℝ else 0) =
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        Real.cos ((f j k : ℝ) * Real.pi * t) * ⟪b j, b k⟫_ℝ := by
    intro f hf
    trans (∑ m ∈ Finset.range (2 * N + 1), ∑ j ∈ Finset.range (N + 1),
        ∑ k ∈ Finset.range (N + 1),
          if f j k = m then Real.cos (m * Real.pi * t) * ⟪b j, b k⟫_ℝ else 0)
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.sum_eq_single (f j k)]
      · simp
      · intro m _ hne; simp [hne.symm]
      · intro hnm; exact absurd (hf j hj k hk) hnm
  rw [hswap (fun j k ↦ j + k) (fun j hj k hk ↦ by
        simp only [Finset.mem_range] at hj hk ⊢; omega),
      hswap natDiff (fun j hj k hk ↦ by
        simp only [Finset.mem_range] at hj hk ⊢; unfold natDiff; split_ifs <;> omega),
      ← Finset.sum_add_distrib, Finset.mul_sum,
      ← real_inner_self_eq_norm_sq, cosinePoly_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← hcos_diff j k]
  have hadd_arg : (((j + k : ℕ) : ℝ)) * Real.pi * t =
      (j : ℝ) * Real.pi * t + (k : ℝ) * Real.pi * t := by
    rw [Nat.cast_add]; ring
  rw [hadd_arg]
  have hprod := cos_mul_cos_eq ((j : ℝ) * Real.pi * t) ((k : ℝ) * Real.pi * t)
  rw [← mul_assoc, hprod]
  ring

private theorem abs_sqCosCoeff_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (b : ℕ → E) {B : ℝ} (hB : 0 ≤ B)
    (hb0 : ‖b 0‖ ≤ B) (hbk : ∀ k ∈ Finset.Icc 1 N, ‖b k‖ ≤ B / (k : ℝ)) (m : ℕ) :
    |sqCosCoeff N b m| ≤
      (B ^ 2 / 2) *
        ((∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            if j + k = m then decayWeight j * decayWeight k else 0) +
         (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            if natDiff j k = m then decayWeight j * decayWeight k else 0)) := by
  have hbn : ∀ k ∈ Finset.range (N + 1), ‖b k‖ ≤ B * decayWeight k := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simpa [decayWeight] using hb0
    · have hk_mem : k ∈ Finset.Icc 1 N := by
        simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      simpa [decayWeight, hk0, div_eq_mul_inv] using hbk k hk_mem
  have hinner : ∀ j ∈ Finset.range (N + 1), ∀ k ∈ Finset.range (N + 1),
      |⟪b j, b k⟫_ℝ| ≤ B ^ 2 * (decayWeight j * decayWeight k) := by
    intro j hj k hk
    calc
      |⟪b j, b k⟫_ℝ| ≤ ‖b j‖ * ‖b k‖ := abs_real_inner_le_norm (b j) (b k)
      _ ≤ (B * decayWeight j) * (B * decayWeight k) :=
        mul_le_mul (hbn j hj) (hbn k hk) (norm_nonneg _)
          (mul_nonneg hB (decayWeight_nonneg j))
      _ = B ^ 2 * (decayWeight j * decayWeight k) := by ring
  have hbound : ∀ (P : ℕ → ℕ → Prop) [∀ j k, Decidable (P j k)],
      |∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if P j k then ⟪b j, b k⟫_ℝ else 0| ≤
      B ^ 2 * ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if P j k then decayWeight j * decayWeight k else 0 := by
    intro P _
    calc
      |∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if P j k then ⟪b j, b k⟫_ℝ else 0|
          ≤ ∑ j ∈ Finset.range (N + 1),
            |∑ k ∈ Finset.range (N + 1), if P j k then ⟪b j, b k⟫_ℝ else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            |if P j k then ⟪b j, b k⟫_ℝ else 0| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            if P j k then B ^ 2 * (decayWeight j * decayWeight k) else 0 := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
        split_ifs
        · exact hinner j hj k hk
        · simp
      _ = B ^ 2 * ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            if P j k then decayWeight j * decayWeight k else 0 := by
        simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  unfold sqCosCoeff
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 := hbound (fun j k ↦ j + k = m)
  have h2 := hbound (fun j k ↦ natDiff j k = m)
  have htri := abs_add_le
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      if j + k = m then ⟪b j, b k⟫_ℝ else 0)
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      if natDiff j k = m then ⟪b j, b k⟫_ℝ else 0)
  linarith

/-- Uniform `L^4([0, 1])` bound for vector-valued cosine polynomials with `O(1 / k)` coefficient
decay. -/
theorem integral_norm_cosinePoly_pow_four_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (N : ℕ) (b : ℕ → E) {B : ℝ}, 0 ≤ B → ‖b 0‖ ≤ B →
        (∀ k ∈ Finset.Icc 1 N, ‖b k‖ ≤ B / (k : ℝ)) →
        ∫ t in (0 : ℝ)..1, ‖cosinePoly N b t‖ ^ 4 ≤ C * B ^ 4 := by
  refine ⟨388, by norm_num, ?_⟩
  intro E _ _ N b B hB hb0 hbk
  set c : ℕ → ℝ := sqCosCoeff N b
  have hpow4 :
      (fun t : ℝ ↦ ‖cosinePoly N b t‖ ^ 4) =
      fun t : ℝ ↦ ‖cosinePoly (2 * N) c t‖ ^ 2 := by
    funext t
    rw [Real.norm_eq_abs, sq_abs, ← norm_sq_cosinePoly_eq_cosinePoly N b t]
    ring
  rw [hpow4, integral_norm_sq_cosinePoly]
  simp only [Real.norm_eq_abs, sq_abs]
  have hc0_abs : |c 0| ≤ 2 * B ^ 2 := by
    have hbase := abs_sqCosCoeff_le N b hB hb0 hbk 0
    have hadd0 :
        (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if j + k = 0 then decayWeight j * decayWeight k else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [decayWeight]
        · intro k _ hk; simp [hk]
        · intro h0; simp at h0
      · intro j _ hj
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hj]
      · intro h0; simp at h0
    have hdiff0 :
        (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if natDiff j k = 0 then decayWeight j * decayWeight k else 0) ≤ 3 := by
      have heq :
          (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            if natDiff j k = 0 then decayWeight j * decayWeight k else 0) =
          ∑ j ∈ Finset.range (N + 1), decayWeight j ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_eq_single j]
        · have h0 : natDiff j j = 0 := (natDiff_eq_zero_iff j j).mpr rfl
          simp [h0, sq]
        · intro k _ hkj
          have hne : natDiff j k ≠ 0 := fun h0 ↦ hkj ((natDiff_eq_zero_iff j k).mp h0).symm
          simp [hne]
        · intro hnj; exact absurd hj hnj
      rw [heq, range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
      have h0 : decayWeight 0 ^ 2 = 1 := by simp [decayWeight]
      have hrest :
          (∑ k ∈ Finset.Icc 1 N, decayWeight k ^ 2) =
          ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
        simp [decayWeight, hk0]
      rw [h0, hrest]
      linarith [sum_inv_sq_le_two N]
    have hB2 : 0 ≤ B ^ 2 / 2 := by positivity
    nlinarith
  have hc0_sq : c 0 ^ 2 ≤ 4 * B ^ 4 := by
    have h1 : c 0 ^ 2 = |c 0| ^ 2 := (sq_abs _).symm
    rw [h1]
    nlinarith [abs_nonneg (c 0)]
  have hcm_sq : ∀ m ∈ Finset.Icc 1 (2 * N),
      c m ^ 2 ≤ 256 * B ^ 4 * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hbase := abs_sqCosCoeff_le N b hB hb0 hbk m
    have hadd := sum_decayWeight_add_le N hm1
    have hdiff := sum_decayWeight_diff_le N hm1
    have hcm_abs : |c m| ≤ 4 * B ^ 2 * (harmSum m / (m : ℝ)) := by
      have hB2 : 0 ≤ B ^ 2 / 2 := by positivity
      have h8eq : (8 / (m : ℝ)) * harmSum m =
          (4 / (m : ℝ)) * harmSum m + (4 / (m : ℝ)) * harmSum m := by ring
      have hsum :
          (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
              if j + k = m then decayWeight j * decayWeight k else 0) +
          (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
              if natDiff j k = m then decayWeight j * decayWeight k else 0) ≤
          (8 / (m : ℝ)) * harmSum m := by linarith
      calc
        |c m| ≤ (B ^ 2 / 2) * ((8 / (m : ℝ)) * harmSum m) :=
          le_trans hbase (mul_le_mul_of_nonneg_left hsum hB2)
        _ = 4 * B ^ 2 * (harmSum m / (m : ℝ)) := by ring
    have hH : harmSum m ≤ 4 * Real.sqrt (Real.sqrt (m : ℝ)) := harmSum_le_four_sqrt_sqrt m
    have hcm_abs' : |c m| ≤ 16 * B ^ 2 * (Real.sqrt (Real.sqrt (m : ℝ)) / (m : ℝ)) := by
      have hdiv : harmSum m / (m : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (m : ℝ)) / (m : ℝ) :=
        div_le_div_of_nonneg_right hH hm_pos.le
      calc
        |c m| ≤ 4 * B ^ 2 * (harmSum m / (m : ℝ)) := hcm_abs
        _ ≤ 4 * B ^ 2 * (4 * Real.sqrt (Real.sqrt (m : ℝ)) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 16 * B ^ 2 * (Real.sqrt (Real.sqrt (m : ℝ)) / (m : ℝ)) := by ring
    have hsq_id :
        (Real.sqrt (Real.sqrt (m : ℝ)) / (m : ℝ)) ^ 2 =
        1 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      field_simp [hm_pos.ne', hsqrt_pos.ne']
      rw [Real.sq_sqrt hm_pos.le]
    have h1 : c m ^ 2 = |c m| ^ 2 := (sq_abs _).symm
    rw [h1]
    calc
      |c m| ^ 2 ≤ (16 * B ^ 2 * (Real.sqrt (Real.sqrt (m : ℝ)) / (m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcm_abs' 2
      _ = 256 * B ^ 4 * (Real.sqrt (Real.sqrt (m : ℝ)) / (m : ℝ)) ^ 2 := by ring
      _ = 256 * B ^ 4 * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by rw [hsq_id]
  have hsum_cm :
      (∑ m ∈ Finset.Icc 1 (2 * N), c m ^ 2) ≤ 768 * B ^ 4 := by
    calc
      (∑ m ∈ Finset.Icc 1 (2 * N), c m ^ 2)
          ≤ ∑ m ∈ Finset.Icc 1 (2 * N),
            256 * B ^ 4 * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) :=
        Finset.sum_le_sum hcm_sq
      _ = 256 * B ^ 4 *
          ∑ m ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [← Finset.mul_sum]
      _ ≤ 256 * B ^ 4 * 3 :=
        mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le_three (2 * N)) (by positivity)
      _ = 768 * B ^ 4 := by ring
  linarith

/-! ### Continuous completeness on `[0, 1]` -/

private theorem eqOn_Icc_of_ae_eq_Ioc {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 1)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 1))
    (hae : g₁ =ᵐ[volume.restrict (Set.Ioc 0 1)] g₂) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g₁ t = g₂ t := by
  intro t ht
  by_contra hne
  have hcont : ContinuousOn (fun x ↦ g₁ x - g₂ x) (Set.Icc 0 1) := hg₁.sub hg₂
  have hpos : 0 < |g₁ t - g₂ t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmem := Metric.continuousOn_iff.mp hcont t ht (|g₁ t - g₂ t|) hpos
  rcases hmem with ⟨δ, hδ, hball⟩
  set a : ℝ := max 0 (t - δ)
  set b : ℝ := min 1 (t + δ)
  have hab : a < b := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    simp only [a, b, max_lt_iff, lt_min_iff]
    constructor <;> constructor <;> linarith
  have hsub : Set.Ioo a b ⊆ {x | g₁ x ≠ g₂ x} ∩ Set.Ioc 0 1 := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx.1
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
    have hxdist : dist x t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right (0 : ℝ) (t - δ), hx.1]
      · linarith [min_le_right (1 : ℝ) (t + δ), hx.2]
    have hdiff := hball x hxIcc hxdist
    rw [Real.dist_eq] at hdiff
    have hxne : g₁ x ≠ g₂ x := by
      intro heq
      rw [heq, sub_self, zero_sub, abs_neg] at hdiff
      exact lt_irrefl _ hdiff
    exact ⟨hxne, hx0, hx1.le⟩
  have hvol_zero : volume ({x | g₁ x ≠ g₂ x} ∩ Set.Ioc (0 : ℝ) 1) = 0 := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hae
    simpa [Set.inter_comm] using hae
  have hIoo_zero : volume (Set.Ioo a b) = 0 := measure_mono_null hsub hvol_zero
  rw [Real.volume_Ioo] at hIoo_zero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hIoo_zero

private theorem eq_const_of_forall_pos_integral_cos_pi_eq_zero_real {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1))
    (h : ∀ k : ℕ, 0 < k → ∫ t in (0 : ℝ)..1, g t * Real.cos (k * Real.pi * t) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = g 0 := by
  set c : ℝ := ∫ t in (0 : ℝ)..1, g t
  set h_ext : ℝ → ℝ := fun t ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one t) - c
  have hh_cont : Continuous h_ext :=
    (hg.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun t ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t).property).sub continuous_const
  have hh_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, h_ext t = g t - c := by
    intro t ht
    simp [h_ext, Set.projIcc_of_mem zero_le_one ht]
  set G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, h_ext t
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (h_ext x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr fun x ↦ (hG_deriv x).continuousAt
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hG1 : G 1 = 0 := by
    have hcongr : ∫ t in (0 : ℝ)..1, h_ext t = ∫ t in (0 : ℝ)..1, (g t - c) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact hh_eq t ht
    change ∫ t in (0 : ℝ)..1, h_ext t = 0
    rw [hcongr, intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc (by norm_num))
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp [c]
  have hG_orth : ∀ k : ℕ, 0 < k →
      ∫ t in (0 : ℝ)..1, G t * Real.sin (k * Real.pi * (t - 0) / (1 - 0)) = 0 := by
    intro k hk
    have hk_ne : (k : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) Real.pi_ne_zero
    set v : ℝ → ℝ := fun t ↦ -(Real.cos (k * Real.pi * t) / ((k : ℝ) * Real.pi))
    have hv_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt v (Real.sin (k * Real.pi * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * Real.pi * s) ((k : ℝ) * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi)
      convert (hlin.cos.div_const ((k : ℝ) * Real.pi)).neg using 1
      field_simp [hk_ne]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hG_deriv t) hv_deriv (hh_cont.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (k * Real.pi * t)).intervalIntegrable 0 1)
    have hsin_eq :
        (∫ t in (0 : ℝ)..1, G t * Real.sin (k * Real.pi * (t - 0) / (1 - 0))) =
        ∫ t in (0 : ℝ)..1, G t * Real.sin (k * Real.pi * t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp
    rw [hsin_eq, hibp, hG1, hG0]
    have hrhs : ∫ t in (0 : ℝ)..1, h_ext t * v t = 0 := by
      have hcongr : (∫ t in (0 : ℝ)..1, h_ext t * v t) =
          -((1 / ((k : ℝ) * Real.pi)) *
            ∫ t in (0 : ℝ)..1, (g t - c) * Real.cos (k * Real.pi * t)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [hh_eq t ht]
        simp only [v]
        ring
      have hsub_eq : (∫ t in (0 : ℝ)..1, (g t - c) * Real.cos (k * Real.pi * t)) = 0 := by
        have hrew : (fun t : ℝ ↦ (g t - c) * Real.cos (k * Real.pi * t)) =
            fun t : ℝ ↦ g t * Real.cos (k * Real.pi * t) - c * Real.cos (k * Real.pi * t) := by
          funext t
          ring
        have hgcos : IntervalIntegrable (fun t : ℝ ↦ g t * Real.cos (k * Real.pi * t))
            volume 0 1 :=
          (hg.mul (by fun_prop : Continuous fun t : ℝ ↦
            Real.cos (k * Real.pi * t)).continuousOn).intervalIntegrable_of_Icc (by norm_num)
        have hccos : IntervalIntegrable (fun t : ℝ ↦ c * Real.cos (k * Real.pi * t))
            volume 0 1 :=
          (by fun_prop : Continuous fun t : ℝ ↦
            c * Real.cos (k * Real.pi * t)).intervalIntegrable 0 1
        rw [hrew, intervalIntegral.integral_sub hgcos hccos,
          h k hk, intervalIntegral.integral_const_mul, integral_cos_pi_eq_zero hk]
        ring
      rw [hcongr, hsub_eq, mul_zero, neg_zero]
    rw [hrhs]
    ring
  have hG_int : IntegrableOn G (Set.Ioc 0 1) :=
    (hG_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hG_ae : G =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (a := (0 : ℝ)) (b := 1) hG_int hG_orth
  have hG_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = 0 :=
    eqOn_Icc_of_ae_eq_Ioc hG_cont.continuousOn continuousOn_const hG_ae
  have hg_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = c := by
    intro t ht
    have hev : G =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact hG_zero x ⟨hx.1.le, hx.2.le⟩
    have hderiv0 : HasDerivAt G 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    have hval : h_ext t = 0 := (hG_deriv t).unique hderiv0
    rw [hh_eq t ⟨ht.1.le, ht.2.le⟩] at hval
    linarith
  have hg_ae : g =ᵐ[volume.restrict (Set.Ioc 0 1)] fun _ ↦ c := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    have hsub : {x : ℝ | ¬ g x = c} ∩ Set.Ioc (0 : ℝ) 1 ⊆ {(1 : ℝ)} := by
      intro x hx
      rcases lt_or_eq_of_le hx.2.2 with hlt | rfl
      · exact absurd (hg_Ioo x ⟨hx.2.1, hlt⟩) hx.1
      · exact Set.mem_singleton 1
    exact measure_mono_null hsub (by simp)
  have hg_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = c :=
    eqOn_Icc_of_ae_eq_Ioc hg continuousOn_const hg_ae
  intro t ht
  rw [hg_const t ht, hg_const 0 (by simp)]

/-- If a continuous function `f : ℝ → E` into a real Hilbert space is orthogonal on `[0, 1]` to
every positive-frequency half-range cosine mode, then `f` is constant on `[0, 1]`. -/
theorem eq_const_of_forall_pos_integral_cos_pi_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ k : ℕ, 0 < k → ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • f t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have hinner : ∀ v : E, ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪v, f t⟫_ℝ = ⟪v, f 0⟫_ℝ := by
    intro v
    set g : ℝ → ℝ := fun t ↦ ⟪v, f t⟫_ℝ
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (innerSL ℝ v).continuous.comp_continuousOn hf
    have hg_orth : ∀ k : ℕ, 0 < k →
        ∫ t in (0 : ℝ)..1, g t * Real.cos (k * Real.pi * t) = 0 := by
      intro k hk
      have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (k * Real.pi * t) • f t) volume 0 1 :=
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (k * Real.pi * t)).continuousOn.smul
          hf).intervalIntegrable_of_Icc (by norm_num)
      have hcomm := (innerSL ℝ v).intervalIntegral_comp_comm hint
      have h0 : innerSL ℝ v (∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • f t) = 0 := by
        rw [h k hk, map_zero]
      rw [← hcomm] at h0
      convert h0 using 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    exact eq_const_of_forall_pos_integral_cos_pi_eq_zero_real hg_cont hg_orth
  intro t ht
  have h0 : ⟪f t - f 0, f t - f 0⟫_ℝ = 0 := by
    rw [inner_sub_right, hinner (f t - f 0) t ht, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- If a continuous function `f : ℝ → E` into a real Hilbert space is orthogonal on `[0, 1]` to
every positive-frequency half-range sine mode, then `f` vanishes identically on `[0, 1]`. -/
theorem eq_zero_of_forall_pos_integral_sin_pi_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ k : ℕ, 0 < k → ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • f t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  have hinner : ∀ v : E, ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪v, f t⟫_ℝ = 0 := by
    intro v
    set g : ℝ → ℝ := fun t ↦ ⟪v, f t⟫_ℝ
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (innerSL ℝ v).continuous.comp_continuousOn hf
    have hg_int : IntegrableOn g (Set.Ioc 0 1) :=
      (hg_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hg_orth : ∀ k : ℕ, 0 < k →
        ∫ t in (0 : ℝ)..1, g t * Real.sin (k * Real.pi * (t - 0) / (1 - 0)) = 0 := by
      intro k hk
      have hint : IntervalIntegrable (fun t : ℝ ↦ Real.sin (k * Real.pi * t) • f t) volume 0 1 :=
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (k * Real.pi * t)).continuousOn.smul
          hf).intervalIntegrable_of_Icc (by norm_num)
      have hcomm := (innerSL ℝ v).intervalIntegral_comp_comm hint
      have h0 : innerSL ℝ v (∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • f t) = 0 := by
        rw [h k hk, map_zero]
      rw [← hcomm] at h0
      convert h0 using 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [sub_zero, sub_zero, div_one, map_smul, smul_eq_mul, mul_comm]
      rfl
    have hae := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
      (a := (0 : ℝ)) (b := 1) hg_int hg_orth
    exact eqOn_Icc_of_ae_eq_Ioc hg_cont continuousOn_const hae
  intro t ht
  exact inner_self_eq_zero.mp (hinner (f t) t ht)

end MeasureTheory
