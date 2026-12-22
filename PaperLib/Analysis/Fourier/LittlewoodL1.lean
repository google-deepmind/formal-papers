module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# McGehee–Pigno–Smith $L^1$ Lower Bound for Exponential Sums

This file proves the McGehee–Pigno–Smith (1981) $L^1$ lower bound for finite exponential sums
(resolving Littlewood's $L^1$ conjecture and establishing the sharp Hardy-type inequality):
for any strictly increasing sequence of integer frequencies $m_0 < m_1 < \dots < m_{S-1}$ and
complex coefficients $c_0, \dots, c_{S-1}$,
$$\frac{1}{60} \sum_{j=0}^{S-1} \frac{\|c_j\|}{j + 1}
  \le \frac{1}{2\pi} \int_0^{2\pi}
    \left\| \sum_{j=0}^{S-1} c_j e^{i m_j \theta} \right\| \, d\theta.$$

The proof follows the dyadic test-function construction of McGehee, Pigno, and Smith (1981)
using nonpositive-frequency analytic conjugates of trigonometric polynomial approximations
to the block moduli $\|f_k\|$, under standard Lean axioms.

## Main Definitions and Theorems

* `PaperLib.Fourier.expSum`: Finite trigonometric polynomial $\sum_{n \in S} c_n e^{i n \theta}$.
* `PaperLib.Fourier.integral_exp_int_mul_I`: Orthogonality of $e^{i k \theta}$ over $[0, 2\pi]$.
* `PaperLib.Fourier.fourierCoeff_expSum`: Extraction of Fourier coefficients of `expSum`.
* `PaperLib.Fourier.parseval_expSum`: Parseval's identity for `expSum`.
* `PaperLib.Fourier.mcgehee_pigno_smith_l1_lower_bound`: The McGehee–Pigno–Smith $L^1$ lower bound
  for strictly ordered frequency sequences.
* `PaperLib.Fourier.mcgehee_pigno_smith_l1_lower_bound_finset`: Finset-indexed form via
  `orderEmbOfFin`.
* `PaperLib.Fourier.mcgehee_pigno_smith_l1_lower_bound_rev`: Reverse-ordered finset form obtained
  by reflection $\theta \mapsto -\theta$.

## References

* O. C. McGehee, L. Pigno, and B. Smith, *Hardy's inequality and the $L^1$ norm of exponential
  sums*, Annals of Mathematics **113** (1981), 613–618.
-/

public section

namespace PaperLib.Fourier

open scoped BigOperators
open Complex Real MeasureTheory intervalIntegral

/-- Finite exponential sum (trigonometric polynomial)
$\sum_{n \in S} c_n e^{i n \theta}$ on $\mathbb{R}$. -/
noncomputable def expSum (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ S, c n * Complex.exp ((n : ℂ) * θ * Complex.I)

/-- Unapplied definitional equation for `expSum`. -/
theorem expSum_def :
    expSum = fun (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) ↦
      ∑ n ∈ S, c n * Complex.exp ((n : ℂ) * θ * Complex.I) := by
  rfl

/-- Evaluation formula for `expSum`. -/
@[simp]
theorem expSum_apply (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) :
    expSum S c θ = ∑ n ∈ S, c n * Complex.exp ((n : ℂ) * θ * Complex.I) := by
  rfl

/-- Every finite exponential sum is continuous in $\theta$. -/
@[fun_prop]
theorem continuous_expSum (S : Finset ℤ) (c : ℤ → ℂ) : Continuous (expSum S c) := by
  rw [expSum_def]
  fun_prop

/-- Every finite exponential sum is $2\pi$-periodic. -/
theorem expSum_add_two_pi (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) :
    expSum S c (θ + 2 * Real.pi) = expSum S c θ := by
  simp only [expSum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  have h1 : (n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (n : ℂ) * θ * Complex.I + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Negating the angle negates all frequencies of an exponential sum. -/
theorem expSum_neg_arg (S : Finset ℤ) (c : ℤ → ℂ) (θ : ℝ) :
    expSum S c (-θ) = expSum (S.image Neg.neg) (fun n ↦ c (-n)) θ := by
  simp only [expSum_apply]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [neg_neg, Int.cast_neg, Complex.ofReal_neg]
  congr 2; ring

private theorem intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {s : Finset ι} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    have hft : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun θ ↦ ∑ i ∈ t, f i θ) volume a b := by
      convert IntervalIntegrable.sum t hft using 1
      ext θ
      simp
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x t)) hsum, ih hft]

private theorem norm_cexp_int_mul_I (k : ℤ) (θ : ℝ) :
    ‖Complex.exp ((k : ℂ) * θ * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : ((k : ℂ) * (θ : ℂ) * Complex.I).re = 0 := by simp [mul_assoc]
  rw [hre, Real.exp_zero]

private theorem norm_cexp_neg_int_mul_I (k : ℤ) (θ : ℝ) :
    ‖Complex.exp (-(k : ℂ) * θ * Complex.I)‖ = 1 := by
  have : -(k : ℂ) * (θ : ℂ) * Complex.I = ((-k : ℤ) : ℂ) * (θ : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, norm_cexp_int_mul_I]

private theorem conj_cexp_int_mul_I (k : ℤ) (θ : ℝ) :
    starRingEnd ℂ (Complex.exp ((k : ℂ) * θ * Complex.I)) =
      Complex.exp (-(k : ℂ) * θ * Complex.I) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_assoc]

/-- Orthogonality of integer harmonics $e^{i k \theta}$ over $[0, 2\pi]$. -/
theorem integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hck : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hfun : (fun θ : ℝ ↦ Complex.exp ((k : ℂ) * θ * Complex.I)) =
        (fun θ : ℝ ↦ Complex.exp (((k : ℂ) * Complex.I) * θ)) := by
      ext θ; congr 1; ring
    rw [hfun, integral_exp_mul_complex hck]
    have htop : ((k : ℂ) * Complex.I) * (2 * Real.pi : ℝ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [htop, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Extraction of the $m$-th Fourier coefficient of a finite exponential sum. -/
theorem fourierCoeff_expSum (S : Finset ℤ) (c : ℤ → ℂ) (m : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          expSum S c θ * Complex.exp (-(m : ℂ) * θ * Complex.I) =
      if m ∈ S then c m else 0 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hrew : (fun θ : ℝ ↦ expSum S c θ * Complex.exp (-(m : ℂ) * θ * Complex.I)) =
      fun θ : ℝ ↦ ∑ n ∈ S, c n * Complex.exp (((n - m : ℤ) : ℂ) * θ * Complex.I) := by
    ext θ
    simp only [expSum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrew, intervalIntegral_finset_sum (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
  have hsum :
      (∑ n ∈ S, c n * if n - m = 0 then (2 * Real.pi : ℂ) else 0) =
        (if m ∈ S then c m else 0) * (2 * Real.pi : ℂ) := by
    simp_rw [sub_eq_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp
  rw [hsum]
  field_simp [hpi]

/-- Parseval's identity for finite exponential sums on $[0, 2\pi]$. -/
theorem parseval_expSum (S : Finset ℤ) (c : ℤ → ℂ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum S c θ‖ ^ 2 =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hC : (((2 * Real.pi : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum S c θ‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ S, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← intervalIntegral.integral_ofReal]
    have hnorm : (fun θ : ℝ ↦ ((‖expSum S c θ‖ ^ 2 : ℝ) : ℂ)) =
        fun θ : ℝ ↦ ∑ n ∈ S, ∑ k ∈ S,
          (c n * starRingEnd ℂ (c k)) * Complex.exp (((n - k : ℤ) : ℂ) * θ * Complex.I) := by
      ext θ
      have hsq : ((‖expSum S c θ‖ ^ 2 : ℝ) : ℂ) =
          expSum S c θ * starRingEnd ℂ (expSum S c θ) := by
        push_cast; exact (Complex.mul_conj' (expSum S c θ)).symm
      rw [hsq, expSum_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, conj_cexp_int_mul_I]
      calc c n * Complex.exp ((n : ℂ) * θ * Complex.I) *
            (starRingEnd ℂ (c k) * Complex.exp (-(k : ℂ) * θ * Complex.I))
          = (c n * starRingEnd ℂ (c k)) *
            (Complex.exp ((n : ℂ) * θ * Complex.I) *
              Complex.exp (-(k : ℂ) * θ * Complex.I)) := by ring
        _ = (c n * starRingEnd ℂ (c k)) *
            Complex.exp (((n - k : ℤ) : ℂ) * θ * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hnorm, intervalIntegral_finset_sum]
    · have hinner_int : ∀ n ∈ S,
          ∫ θ in (0 : ℝ)..2 * Real.pi,
              ∑ k ∈ S, (c n * starRingEnd ℂ (c k)) *
                Complex.exp (((n - k : ℤ) : ℂ) * θ * Complex.I) =
            ∑ k ∈ S, ∫ θ in (0 : ℝ)..2 * Real.pi,
              (c n * starRingEnd ℂ (c k)) *
                Complex.exp (((n - k : ℤ) : ℂ) * θ * Complex.I) := fun n _ ↦
        intervalIntegral_finset_sum (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [Finset.sum_congr rfl hinner_int]
      simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      have hinner : ∀ n ∈ S,
          (∑ k ∈ S, c n * starRingEnd ℂ (c k) *
            if n - k = 0 then (2 * Real.pi : ℂ) else 0) =
            ((‖c n‖ ^ 2 : ℝ) : ℂ) * (2 * Real.pi : ℂ) := by
        intro n hn
        simp_rw [sub_eq_zero, mul_ite, mul_zero]
        have hswap : ∀ k ∈ S,
            (if n = k then c n * starRingEnd ℂ (c k) * (2 * Real.pi : ℂ) else 0) =
            (if k = n then c n * starRingEnd ℂ (c k) * (2 * Real.pi : ℂ) else 0) := by
          intro k _; by_cases h : n = k <;> simp [h, eq_comm]
        rw [Finset.sum_congr rfl hswap, Finset.sum_ite_eq' S n,
          ite_eq_left_iff.mpr (fun h ↦ absurd hn h), Complex.mul_conj']
        push_cast; rfl
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← mul_assoc,
        mul_comm ((2 * Real.pi : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hpi, mul_one]
      push_cast; rfl
    · intro n _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  exact Complex.ofReal_injective hC

/-! ### Elementary Analytic Inequalities -/

private theorem norm_exp_neg_sub_one_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) * z)
  have hderiv : ∀ t : ℝ, HasDerivAt γ (-z * Complex.exp (-(t : ℂ) * z)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * z) (-z) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.neg.mul_const z)
    simpa [γ, mul_comm] using h1.cexp
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ ‖z‖ := by
    intro t ht
    rw [(hderiv t).deriv, norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-(t : ℂ) * z).re ≤ 0 := by
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      nlinarith [ht.1]
    calc ‖z‖ * Real.exp (-(t : ℂ) * z).re ≤ ‖z‖ * Real.exp 0 := by gcongr
      _ = ‖z‖ := by simp
  simpa [γ] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

private theorem exp_neg_mul_le {α x : ℝ} (hα : 0 ≤ α) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-α * x) ≤ 1 - α * Real.exp (-α) * x := by
  have h1 : α * x + 1 ≤ Real.exp (α * x) := Real.add_one_le_exp (α * x)
  have h2 : α * x * Real.exp (-(α * x)) ≤ (Real.exp (α * x) - 1) * Real.exp (-(α * x)) := by
    nlinarith [Real.exp_pos (-(α * x))]
  have h3 : (Real.exp (α * x) - 1) * Real.exp (-(α * x)) = 1 - Real.exp (-(α * x)) := by
    rw [sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp (-α) ≤ Real.exp (-(α * x)) := Real.exp_le_exp.mpr (by nlinarith)
  have h5 : α * x * Real.exp (-α) ≤ α * x * Real.exp (-(α * x)) :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hα hx0)
  have h6 : -(α * x) = -α * x := by ring
  have h7 : α * Real.exp (-α) * x = α * x * Real.exp (-α) := by ring
  rw [← h6, h7]
  linarith

private theorem cs_avg_mul_le {p q : ℝ → ℝ} {A B : ℝ}
    (hp : Continuous p) (hq : Continuous q) (hA : 0 < A) (hB : 0 < B)
    (hAp : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (p θ) ^ 2 ≤ A ^ 2)
    (hBq : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (q θ) ^ 2 ≤ B ^ 2) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, p θ * q θ ≤ A * B := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpt : ∀ θ : ℝ, 2 / (A * B) * (p θ * q θ) ≤ (p θ) ^ 2 / A ^ 2 + (q θ) ^ 2 / B ^ 2 := by
    intro θ
    have hexp : (p θ / A - q θ / B) ^ 2 =
        (p θ) ^ 2 / A ^ 2 + (q θ) ^ 2 / B ^ 2 - 2 / (A * B) * (p θ * q θ) := by
      field_simp [hA.ne', hB.ne']; ring
    linarith [sq_nonneg (p θ / A - q θ / B)]
  have hint :
      ∫ θ in (0 : ℝ)..2 * Real.pi, 2 / (A * B) * (p θ * q θ) ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi, ((p θ) ^ 2 / A ^ 2 + (q θ) ^ 2 / B ^ 2) :=
    intervalIntegral.integral_mono_on hpi.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun θ _ ↦ hpt θ)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_div] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpi.le)
  have h1 : ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (p θ) ^ 2) / A ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hA)).mpr hAp
  have h2 : ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (q θ) ^ 2) / B ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hB)).mpr hBq
  have h3 : 2 / (A * B) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, p θ * q θ) ≤ 2 := by
    have heq1 : (2 * Real.pi)⁻¹ * (2 / (A * B) * ∫ θ in (0 : ℝ)..2 * Real.pi, p θ * q θ) =
        2 / (A * B) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, p θ * q θ) := by ring
    have heq2 : (2 * Real.pi)⁻¹ *
          ((∫ θ in (0 : ℝ)..2 * Real.pi, (p θ) ^ 2) / A ^ 2 +
            (∫ θ in (0 : ℝ)..2 * Real.pi, (q θ) ^ 2) / B ^ 2) =
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (p θ) ^ 2) / A ^ 2 +
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (q θ) ^ 2) / B ^ 2 := by ring
    linarith
  have hAB : 0 < A * B := mul_pos hA hB
  nlinarith [div_mul_cancel₀ (2 : ℝ) hAB.ne']

/-! ### Trigonometric Polynomial Approximation & Analytic Majorant -/

private theorem sum_neg_Icc {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℤ → α) :
    ∑ n ∈ Finset.Icc (-(M : ℤ)) M, f (-n) = ∑ n ∈ Finset.Icc (-(M : ℤ)) M, f n := by
  refine Finset.sum_nbij Neg.neg ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ (fun _ _ ↦ rfl)
  · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
  · intro y hy
    refine ⟨-y, ?_, neg_neg y⟩
    simp only [Finset.mem_coe, Finset.mem_Icc] at hy ⊢; omega

private theorem sum_neg_Ico {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℤ → α) :
    ∑ n ∈ Finset.Ico (-(M : ℤ)) 0, f (-n) = ∑ n ∈ Finset.Ioc (0 : ℤ) M, f n := by
  refine Finset.sum_nbij Neg.neg ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ (fun _ _ ↦ rfl)
  · intro n hn; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hn ⊢; omega
  · intro y hy
    refine ⟨-y, ?_, neg_neg y⟩
    simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_Ioc] at hy ⊢; omega

private theorem trig_poly_approx {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (a : ℤ → ℂ),
      (∀ n, a (-n) = starRingEnd ℂ (a n)) ∧
      ∀ θ : ℝ, |(expSum (Finset.Icc (-(M : ℤ)) M) a θ).re - g θ| < ε := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hperC : Function.Periodic (fun θ : ℝ ↦ (g θ : ℂ)) (2 * Real.pi) := fun θ ↦ by simp [hper θ]
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hperC.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hg)⟩
  have hmem : G ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier
    (2 * Real.pi)))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  rcases hmem ε hε with ⟨p, hp, hdist⟩
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hp
  rcases hp with ⟨b, rfl⟩
  let M : ℕ := b.support.sup Int.natAbs
  have hsub : b.support ⊆ Finset.Icc (-(M : ℤ)) M := fun n hn ↦ by
    have := Finset.le_sup (f := Int.natAbs) hn; rw [Finset.mem_Icc]; constructor <;> omega
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hp_eq : ∀ θ : ℝ,
      (b.sum fun n c ↦ c • AddCircle.fourier (T := 2 * Real.pi) n) (θ : AddCircle (2 * Real.pi)) =
        expSum (Finset.Icc (-(M : ℤ)) M) b θ := by
    intro θ
    rw [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, expSum_apply]
    have hsum :
        (∑ n ∈ b.support, (b n • AddCircle.fourier (T :=
          2 * Real.pi) n) (θ : AddCircle (2 * Real.pi))) =
          ∑ n ∈ b.support, b n * Complex.exp ((n : ℂ) * θ * Complex.I) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [smul_apply, smul_eq_mul, AddCircle.fourier_coe_apply]
      congr 2; push_cast; field_simp [hpi]
    rw [hsum]
    exact Finset.sum_subset hsub fun n _ hn ↦ by rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
  let a : ℤ → ℂ := fun n ↦ (2 : ℂ)⁻¹ * (b n + starRingEnd ℂ (b (-n)))
  refine ⟨M, a, fun n ↦ ?_, fun θ ↦ ?_⟩
  · simp only [a, map_mul, map_inv₀, map_ofNat, map_add, neg_neg, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    ring
  · have ha_eq :
        expSum (Finset.Icc (-(M : ℤ)) M) a θ =
          ((expSum (Finset.Icc (-(M : ℤ)) M) b θ).re : ℂ) := by
      rw [expSum_apply, expSum_apply]
      have hsplit :
          (∑ n ∈ Finset.Icc (-(M : ℤ)) M, a n * Complex.exp ((n : ℂ) * θ * Complex.I)) =
            (2 : ℂ)⁻¹ *
              ((∑ n ∈ Finset.Icc (-(M : ℤ)) M, b n * Complex.exp ((n : ℂ) * θ * Complex.I)) +
                ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
                  starRingEnd ℂ (b (-n)) * Complex.exp ((n : ℂ) * θ * Complex.I)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by simp only [a]; ring
      have hconj_sum :
          (∑ n ∈ Finset.Icc (-(M : ℤ)) M,
              starRingEnd ℂ (b (-n)) * Complex.exp ((n : ℂ) * θ * Complex.I)) =
            starRingEnd ℂ
              (∑ n ∈ Finset.Icc (-(M : ℤ)) M, b n * Complex.exp ((n : ℂ) * θ * Complex.I)) := by
        rw [map_sum,
          ← sum_neg_Icc M (fun n ↦ starRingEnd ℂ (b n * Complex.exp ((n : ℂ) * θ * Complex.I)))]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_mul, conj_cexp_int_mul_I]; congr 2; push_cast; ring
      rw [hsplit, hconj_sum, Complex.add_conj]
      push_cast; ring
    rw [ha_eq, Complex.ofReal_re]
    have hre_le :
        |(expSum (Finset.Icc (-(M : ℤ)) M) b θ).re - g θ| ≤
          ‖expSum (Finset.Icc (-(M : ℤ)) M) b θ - (g θ : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (expSum (Finset.Icc (-(M : ℤ)) M) b θ - (g θ : ℂ))
    have hpt_lt : ‖expSum (Finset.Icc (-(M : ℤ)) M) b θ - (g θ : ℂ)‖ < ε := by
      have hG : G (θ : AddCircle (2 * Real.pi)) = (g θ : ℂ) := rfl
      rw [← hp_eq θ, ← hG, ← dist_eq_norm, dist_comm]
      exact (ContinuousMap.dist_apply_le_dist (θ : AddCircle (2 * Real.pi))).trans_lt hdist
    exact hre_le.trans_lt hpt_lt

private theorem exists_nonpos_analytic_majorant {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) {A : ℝ} (hA : 0 < A)
    (hL2 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2 ≤ A ^ 2) :
    ∃ (M : ℕ) (d : ℤ → ℂ),
      (∀ θ : ℝ, ‖f θ‖ ≤ (expSum (Finset.Icc (-(M : ℤ)) 0) d θ).re) ∧
      (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum (Finset.Icc (-(M : ℤ)) 0) d θ‖ ^ 2 ≤
        ((9 / 5) * A) ^ 2 := by
  let ε : ℝ := A / 8
  have hε : 0 < ε := by positivity
  rcases trig_poly_approx hf.norm (fun θ ↦ by simp [hper θ]) hε with ⟨M, a, ha_sym, happrox⟩
  let uCoeff : ℤ → ℂ := fun n ↦ if n = 0 then a 0 + (ε : ℂ) else a n
  let d : ℤ → ℂ := fun n ↦ if n = 0 then a 0 + (ε : ℂ) else 2 * a n
  have ha0_real : starRingEnd ℂ (a 0) = a 0 := by simpa using (ha_sym 0).symm
  have h0L : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) 0 := by rw [Finset.mem_Icc]; omega
  have herase : (Finset.Icc (-(M : ℤ)) 0).erase 0 = Finset.Ico (-(M : ℤ)) 0 := by
    ext n; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hunion : Finset.Icc (-(M : ℤ)) M =
      insert 0 (Finset.Ico (-(M : ℤ)) 0 ∪ Finset.Ioc (0 : ℤ) M) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ico (-(M : ℤ)) 0) (Finset.Ioc (0 : ℤ) M) := by
    rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Ico] at h1; rw [Finset.mem_Ioc] at h2
    omega
  have h0notin : (0 : ℤ) ∉ Finset.Ico (-(M : ℤ)) 0 ∪ Finset.Ioc (0 : ℤ) M := by
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
  have hs_real : ∀ θ : ℝ,
      starRingEnd ℂ (expSum (Finset.Icc (-(M : ℤ)) M) a θ) =
        expSum (Finset.Icc (-(M : ℤ)) M) a θ := by
    intro θ
    rw [expSum_apply, map_sum,
      ← sum_neg_Icc M (fun n ↦ a n * Complex.exp ((n : ℂ) * θ * Complex.I))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, conj_cexp_int_mul_I, ← ha_sym n]; congr 2; push_cast; ring
  have hu_eq : ∀ θ : ℝ,
      expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ =
        expSum (Finset.Icc (-(M : ℤ)) M) a θ + (ε : ℂ) := by
    intro θ
    have h0M : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := by rw [Finset.mem_Icc]; omega
    simp only [expSum_apply, uCoeff]
    rw [← Finset.add_sum_erase _ _ h0M, ← Finset.add_sum_erase _ (fun n ↦ a n * _) h0M]
    simp only [↓reduceIte, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    have hrest :
        (∑ x ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
            (if x = 0 then a 0 + (ε : ℂ) else a x) * Complex.exp ((x : ℂ) * θ * Complex.I)) =
          ∑ x ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
            a x * Complex.exp ((x : ℂ) * θ * Complex.I) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hx))]
    rw [hrest]; ring
  have hh_re : ∀ θ : ℝ,
      (expSum (Finset.Icc (-(M : ℤ)) 0) d θ).re =
        (expSum (Finset.Icc (-(M : ℤ)) M) a θ).re + ε := by
    intro θ
    have hh_split :
        expSum (Finset.Icc (-(M : ℤ)) 0) d θ =
          (a 0 + (ε : ℂ)) +
            2 * ∑ n ∈ Finset.Ico (-(M : ℤ)) 0, a n * Complex.exp ((n : ℂ) * θ * Complex.I) := by
      rw [expSum_apply, ← Finset.add_sum_erase _ _ h0L, herase]
      simp only [d, ↓reduceIte, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_assoc]
    have hconj_part :
        starRingEnd ℂ
            (∑ n ∈ Finset.Ico (-(M : ℤ)) 0, a n * Complex.exp ((n : ℂ) * θ * Complex.I)) =
          ∑ n ∈ Finset.Ioc (0 : ℤ) M, a n * Complex.exp ((n : ℂ) * θ * Complex.I) := by
      rw [map_sum, ← sum_neg_Ico M (fun n ↦ a n * Complex.exp ((n : ℂ) * θ * Complex.I))]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, conj_cexp_int_mul_I, ← ha_sym n]; congr 2; push_cast; ring
    have hu_split :
        expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ =
          (a 0 + (ε : ℂ)) +
            (∑ n ∈ Finset.Ico (-(M : ℤ)) 0, a n * Complex.exp ((n : ℂ) * θ * Complex.I)) +
            ∑ n ∈ Finset.Ioc (0 : ℤ) M, a n * Complex.exp ((n : ℂ) * θ * Complex.I) := by
      rw [hu_eq, expSum_apply, hunion, Finset.sum_insert h0notin, Finset.sum_union hdisj]
      simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]; ring
    have hadd_conj :
        expSum (Finset.Icc (-(M : ℤ)) 0) d θ +
            starRingEnd ℂ (expSum (Finset.Icc (-(M : ℤ)) 0) d θ) =
          2 * expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ := by
      rw [hh_split, map_add, map_add, ha0_real, Complex.conj_ofReal, map_mul, map_ofNat,
        hconj_part, hu_split]; ring
    have hre := congrArg Complex.re hadd_conj
    simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, hu_eq, Complex.ofReal_re] at hre
    linarith
  refine ⟨M, d, fun θ ↦ by rw [hh_re θ]; linarith [(abs_lt.mp (happrox θ)).1], ?_⟩
  rw [parseval_expSum]
  have hparseval_u := parseval_expSum (Finset.Icc (-(M : ℤ)) M) uCoeff
  have hd_sum :
      (∑ n ∈ Finset.Icc (-(M : ℤ)) 0, ‖d n‖ ^ 2) =
        ‖a 0 + (ε : ℂ)‖ ^ 2 + 4 * ∑ n ∈ Finset.Ico (-(M : ℤ)) 0, ‖a n‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ h0L, herase, Finset.mul_sum]
    simp only [d, ↓reduceIte]; congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), norm_mul, Complex.norm_ofNat]; ring
  have hu_sum :
      (∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖uCoeff n‖ ^ 2) =
        ‖a 0 + (ε : ℂ)‖ ^ 2 + 2 * ∑ n ∈ Finset.Ico (-(M : ℤ)) 0, ‖a n‖ ^ 2 := by
    rw [hunion, Finset.sum_insert h0notin, Finset.sum_union hdisj]
    simp only [uCoeff, ↓reduceIte]
    have hneg :
        (∑ n ∈ Finset.Ico (-(M : ℤ)) 0, ‖if n = 0 then a 0 + (ε : ℂ) else a n‖ ^ 2) =
          ∑ n ∈ Finset.Ico (-(M : ℤ)) 0, ‖a n‖ ^ 2 :=
      Finset.sum_congr rfl fun n hn ↦ by
        rw [Finset.mem_Ico] at hn; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    have hpos :
        (∑ n ∈ Finset.Ioc (0 : ℤ) M, ‖if n = 0 then a 0 + (ε : ℂ) else a n‖ ^ 2) =
          ∑ n ∈ Finset.Ico (-(M : ℤ)) 0, ‖a n‖ ^ 2 := by
      rw [← sum_neg_Ico M (fun n ↦ ‖if n = 0 then a 0 + (ε : ℂ) else a n‖ ^ 2)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ha_sym n, Complex.norm_conj]
    rw [hneg, hpos]; ring
  have hh_le_2u :
      (∑ n ∈ Finset.Icc (-(M : ℤ)) 0, ‖d n‖ ^ 2) ≤
        2 * ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖uCoeff n‖ ^ 2 := by
    rw [hd_sum, hu_sum]; nlinarith [sq_nonneg ‖a 0 + (ε : ℂ)‖]
  have hu_pt : ∀ θ : ℝ, ‖expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ‖ ^ 2 ≤
      ‖f θ‖ ^ 2 + 4 * ε * ‖f θ‖ + 4 * ε ^ 2 := by
    intro θ
    have him : (expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ).im = 0 := by
      have hconj_u : starRingEnd ℂ (expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ) =
          expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ := by
        rw [hu_eq, map_add, hs_real, Complex.conj_ofReal]
      have := congrArg Complex.im hconj_u; simp only [Complex.conj_im] at this; linarith
    have hre_nonneg : 0 ≤ (expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ).re := by
      rw [hu_eq, Complex.add_re, Complex.ofReal_re]
      linarith [(abs_lt.mp (happrox θ)).1, norm_nonneg (f θ)]
    have hre_le : (expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ).re ≤ ‖f θ‖ + 2 * ε := by
      rw [hu_eq, Complex.add_re, Complex.ofReal_re]; linarith [(abs_lt.mp (happrox θ)).2]
    rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, sq]
    nlinarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hL1_f : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ≤ A := by
    have h1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (1 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        inv_mul_cancel₀ hpi.ne']
    simpa using cs_avg_mul_le hf.norm continuous_const hA zero_lt_one hL2 h1
  have hu_int :
      (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ‖ ^ 2 ≤
        A ^ 2 + 4 * ε * A + 4 * ε ^ 2 := by
    have hmono :
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum (Finset.Icc (-(M : ℤ)) M) uCoeff θ‖ ^ 2 ≤
          ∫ θ in (0 : ℝ)..2 * Real.pi, (‖f θ‖ ^ 2 + 4 * ε * ‖f θ‖ + 4 * ε ^ 2) :=
      intervalIntegral.integral_mono_on hpi.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun θ _ ↦ hu_pt θ)
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpi.le)
    have hsplit :
        (2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, (‖f θ‖ ^ 2 + 4 * ε * ‖f θ‖ + 4 * ε ^ 2) =
          ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2) +
            4 * ε * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖) + 4 * ε ^ 2 := by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]; field_simp [hpi.ne']
    rw [hsplit] at hmul; nlinarith [hε]
  have hfinal : 2 * (A ^ 2 + 4 * ε * A + 4 * ε ^ 2) ≤ ((9 / 5) * A) ^ 2 := by
    dsimp only [ε]; nlinarith [sq_nonneg A]
  linarith [hh_le_2u, hparseval_u, hu_int, hfinal]

/-! ### Nonpositive-Frequency Trigonometric Polynomials & Exponential Vanishing -/

private def IsNonposTrigPoly (p : ℝ → ℂ) : Prop :=
  ∃ (S : Finset ℤ) (a : ℤ → ℂ), (∀ n ∈ S, n ≤ 0) ∧ p = expSum S a

private theorem isNonposTrigPoly_const (c : ℂ) : IsNonposTrigPoly (fun _ ↦ c) :=
  ⟨{0}, fun _ ↦ c, fun n hn ↦ by simp only [Finset.mem_singleton] at hn; omega,
    by ext θ; simp [expSum_apply]⟩

private theorem isNonposTrigPoly_smul (c : ℂ) {p : ℝ → ℂ} (hp : IsNonposTrigPoly p) :
    IsNonposTrigPoly (fun θ ↦ c * p θ) := by
  rcases hp with ⟨S, a, hS, rfl⟩
  exact ⟨S, fun n ↦ c * a n, hS, by ext θ; simp [expSum_apply, Finset.mul_sum, mul_assoc]⟩

private theorem isNonposTrigPoly_add {p q : ℝ → ℂ}
    (hp : IsNonposTrigPoly p) (hq : IsNonposTrigPoly q) :
    IsNonposTrigPoly (fun θ ↦ p θ + q θ) := by
  classical
  rcases hp with ⟨S₁, a₁, hS₁, rfl⟩
  rcases hq with ⟨S₂, a₂, hS₂, rfl⟩
  refine ⟨S₁ ∪ S₂, fun n ↦ (if n ∈ S₁ then a₁ n else 0) + (if n ∈ S₂ then a₂ n else 0), ?_, ?_⟩
  · intro n hn; rcases Finset.mem_union.mp hn with h | h
    · exact hS₁ n h
    · exact hS₂ n h
  · ext θ
    simp only [expSum_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left]
      · exact Finset.sum_congr rfl fun n hn ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
      · intro n _ hn; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_mul]
    · rw [← Finset.sum_subset Finset.subset_union_right]
      · exact Finset.sum_congr rfl fun n hn ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
      · intro n _ hn; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_mul]

private theorem isNonposTrigPoly_mul {p q : ℝ → ℂ}
    (hp : IsNonposTrigPoly p) (hq : IsNonposTrigPoly q) :
    IsNonposTrigPoly (fun θ ↦ p θ * q θ) := by
  classical
  rcases hp with ⟨S₁, a₁, hS₁, rfl⟩
  rcases hq with ⟨S₂, a₂, hS₂, rfl⟩
  let S := (S₁ ×ˢ S₂).image (fun x ↦ x.1 + x.2)
  let a : ℤ → ℂ := fun k ↦ ∑ x ∈ (S₁ ×ˢ S₂).filter (fun x ↦ x.1 + x.2 = k), a₁ x.1 * a₂ x.2
  refine ⟨S, a, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    linarith [hS₁ x.1 h1, hS₂ x.2 h2]
  · ext θ
    simp only [expSum_apply, a, Finset.sum_mul]
    have hfib :
        (∑ k ∈ S, ∑ x ∈ (S₁ ×ˢ S₂).filter (fun x ↦ x.1 + x.2 = k),
            a₁ x.1 * a₂ x.2 * Complex.exp ((k : ℂ) * θ * Complex.I)) =
          ∑ x ∈ S₁ ×ˢ S₂, a₁ x.1 * a₂ x.2 * Complex.exp (((x.1 +
            x.2 : ℤ) : ℂ) * θ * Complex.I) := by
      have h1 :
          (∑ k ∈ S, ∑ x ∈ (S₁ ×ˢ S₂).filter (fun x ↦ x.1 + x.2 = k),
              a₁ x.1 * a₂ x.2 * Complex.exp ((k : ℂ) * θ * Complex.I)) =
            ∑ k ∈ S, ∑ x ∈ (S₁ ×ˢ S₂).filter (fun x ↦ x.1 + x.2 = k),
              a₁ x.1 * a₂ x.2 * Complex.exp (((x.1 + x.2 : ℤ) : ℂ) * θ * Complex.I) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x hx ↦ by
          rw [(Finset.mem_filter.mp hx).2]
      rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem _ hx) _
    rw [hfib, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc a₁ n * Complex.exp ((n : ℂ) * θ * Complex.I) *
          (a₂ m * Complex.exp ((m : ℂ) * θ * Complex.I))
        = a₁ n * a₂ m * (Complex.exp ((n : ℂ) * θ * Complex.I) *
            Complex.exp ((m : ℂ) * θ * Complex.I)) := by ring
      _ = a₁ n * a₂ m * Complex.exp (((n + m : ℤ) : ℂ) * θ * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring

private theorem isNonposTrigPoly_pow {p : ℝ → ℂ} (hp : IsNonposTrigPoly p) (d : ℕ) :
    IsNonposTrigPoly (fun θ ↦ (p θ) ^ d) := by
  induction d with
  | zero => simpa using isNonposTrigPoly_const 1
  | succ d ih => simpa [pow_succ'] using isNonposTrigPoly_mul hp ih

private theorem isNonposTrigPoly_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IsNonposTrigPoly (f i)) :
    IsNonposTrigPoly (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNonposTrigPoly_const 0
  | @insert x t hx ih =>
    have heq : (fun θ ↦ ∑ i ∈ insert x t, f i θ) = fun θ ↦ f x θ + ∑ i ∈ t, f i θ := by
      ext θ; exact Finset.sum_insert hx
    rw [heq]
    exact isNonposTrigPoly_add (hf x (Finset.mem_insert_self x t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_expSum_mul_nonpos_eq_zero {T : Finset ℤ} {b : ℤ → ℂ} {m₀ : ℤ}
    (hT : ∀ n ∈ T, n < m₀) {p : ℝ → ℂ} (hp : IsNonposTrigPoly p) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        expSum T b θ * p θ * Complex.exp (-(m₀ : ℂ) * θ * Complex.I) = 0 := by
  rcases hp with ⟨S, a, hS, rfl⟩
  have hrew :
      (fun θ : ℝ ↦ expSum T b θ * expSum S a θ * Complex.exp (-(m₀ : ℂ) * θ * Complex.I)) =
        fun θ : ℝ ↦ ∑ n ∈ T, ∑ k ∈ S,
          (b n * a k) * Complex.exp (((n + k - m₀ : ℤ) : ℂ) * θ * Complex.I) := by
    ext θ
    simp only [expSum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc b n * Complex.exp ((n : ℂ) * θ * Complex.I) *
          (a k * Complex.exp ((k : ℂ) * θ * Complex.I)) *
          Complex.exp (-(m₀ : ℂ) * θ * Complex.I)
        = (b n * a k) * (Complex.exp ((n : ℂ) * θ * Complex.I) *
            Complex.exp ((k : ℂ) * θ * Complex.I) *
            Complex.exp (-(m₀ : ℂ) * θ * Complex.I)) := by ring
      _ = (b n * a k) * Complex.exp (((n + k - m₀ : ℤ) : ℂ) * θ * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hrew, intervalIntegral_finset_sum
    (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [intervalIntegral_finset_sum (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
  have hne : n + k - m₀ ≠ 0 := by have := hT n hn; have := hS k hk; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

private theorem integral_expSum_mul_cexp_nonpos_eq_zero {T : Finset ℤ} {b : ℤ → ℂ} {m₀ : ℤ}
    (hT : ∀ n ∈ T, n < m₀) {p : ℝ → ℂ} (hp : IsNonposTrigPoly p) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        expSum T b θ * Complex.exp (p θ) * Complex.exp (-(m₀ : ℂ) * θ * Complex.I) = 0 := by
  have hp_cont : Continuous p := by rcases hp with ⟨S, a, _, rfl⟩; exact continuous_expSum S a
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hp_cont.continuousOn (s := Set.Icc (0 : ℝ) (2 * Real.pi)))
  obtain ⟨Cq, hCq⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_expSum T b).continuousOn (s := Set.Icc (0 : ℝ) (2 * Real.pi)))
  let M' : ℝ := max M 0
  let Cq' : ℝ := max Cq 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  let P : ℕ → ℝ → ℂ := fun N θ ↦ ∑ d ∈ Finset.range N, (p θ) ^ d / (d.factorial : ℂ)
  let F : ℕ → ℝ → ℂ := fun N θ ↦
    expSum T b θ * P N θ * Complex.exp (-(m₀ : ℂ) * θ * Complex.I)
  have hF_int_zero : ∀ N : ℕ, ∫ θ in (0 : ℝ)..2 * Real.pi, F N θ = 0 := fun N ↦ by
    refine integral_expSum_mul_nonpos_eq_zero hT
      (isNonposTrigPoly_finset_sum (Finset.range N) _ fun d _ ↦ ?_)
    have heq : (fun θ ↦ (p θ) ^ d / (d.factorial : ℂ)) =
        fun θ ↦ ((d.factorial : ℂ)⁻¹) * (p θ) ^ d := by ext θ; ring
    rw [heq]; exact isNonposTrigPoly_smul _ (isNonposTrigPoly_pow hp d)
  have hsum_exp : HasSum (fun d : ℕ ↦ M' ^ d / (d.factorial : ℝ)) (Real.exp M') := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp M'
  have hF_bound : ∀ N : ℕ, ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖F N θ‖ ≤ Cq' * Real.exp M' := by
    intro N θ hθ
    rw [Set.uIoc_of_le hpi] at hθ
    have hθIcc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := Set.Ioc_subset_Icc_self hθ
    have hP_le : ‖P N θ‖ ≤ Real.exp M' := by
      calc ‖P N θ‖
          ≤ ∑ d ∈ Finset.range N, ‖(p θ) ^ d / (d.factorial : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.range N, M' ^ d / (d.factorial : ℝ) := by
            refine Finset.sum_le_sum fun d _ ↦ ?_
            rw [norm_div, norm_pow, Complex.norm_natCast]
            have hp_le : ‖p θ‖ ≤ M' := (hM θ hθIcc).trans (le_max_left M 0)
            gcongr
        _ ≤ Real.exp M' := sum_le_hasSum (Finset.range N) (fun _ _ ↦ by positivity) hsum_exp
    calc ‖F N θ‖ = ‖expSum T b θ‖ * ‖P N θ‖ * ‖Complex.exp (-(m₀ : ℂ) * θ * Complex.I)‖ := by
            simp only [F, norm_mul]
      _ = ‖expSum T b θ‖ * ‖P N θ‖ := by rw [norm_cexp_neg_int_mul_I, mul_one]
      _ ≤ Cq' * Real.exp M' :=
            mul_le_mul ((hCq θ hθIcc).trans (le_max_left Cq 0)) hP_le (norm_nonneg _)
              (le_max_right Cq 0)
  have htend := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ Cq' * Real.exp M')
    (Filter.Eventually.of_forall fun N ↦
      (show Continuous (F N) by dsimp only [F, P]; fun_prop).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun θ hθ ↦ hF_bound N θ hθ)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun θ _ ↦ by
      have hhas : HasSum (fun d : ℕ ↦ (p θ) ^ d / (d.factorial : ℂ)) (Complex.exp (p θ)) := by
        rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (p θ)
      exact (tendsto_const_nhds.mul hhas.tendsto_sum_nat).mul tendsto_const_nhds)
  have hzero : Filter.Tendsto (fun N ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F N θ)
      Filter.atTop (nhds (0 : ℂ)) := by
    simp_rw [hF_int_zero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique htend hzero

/-! ### Dyadic Blocks, Unit Sign, and Geometric Sums -/

private def blockStart (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, 4 ^ i

private theorem blockStart_succ (k : ℕ) : blockStart (k + 1) = blockStart k + 4 ^ k := by
  simp [blockStart, Finset.sum_range_succ]

private theorem three_mul_blockStart_add_one (k : ℕ) : 3 * blockStart k + 1 = 4 ^ k := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih => rw [blockStart_succ, pow_succ]; omega

private theorem blockStart_mono : Monotone blockStart :=
  monotone_nat_of_le_succ fun k ↦ by rw [blockStart_succ]; exact Nat.le_add_right _ _

private theorem le_blockStart_succ (S : ℕ) : S ≤ blockStart (S + 1) := by
  induction S with
  | zero => simp [blockStart]
  | succ S ih =>
    rw [blockStart_succ]
    have : 1 ≤ 4 ^ (S + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

private noncomputable def unitSign (z : ℂ) : ℂ :=
  if z = 0 then 0 else z / (‖z‖ : ℂ)

private theorem norm_unitSign_le_one (z : ℂ) : ‖unitSign z‖ ≤ 1 := by
  unfold unitSign
  split_ifs with hz
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private theorem mul_conj_unitSign (z : ℂ) :
    z * starRingEnd ℂ (unitSign z) = (‖z‖ : ℂ) := by
  unfold unitSign
  split_ifs with hz
  · subst hz; simp
  · rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj', sq]
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hn]

private theorem exp_one_sixth_le_two : Real.exp (1 / 6 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 < 64 := by linarith [Real.exp_one_lt_d9]
  have hpow : (Real.exp (1 / 6 : ℝ)) ^ 6 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  by_contra h; push Not at h
  have h2 : (2 : ℝ) ^ 6 < (Real.exp (1 / 6 : ℝ)) ^ 6 := by gcongr
  norm_num at h2; linarith

private theorem geom_sum_inv_two_le (l r : ℕ) :
    ∑ t ∈ Finset.Ioc l r, ((2 : ℝ)⁻¹) ^ t ≤ ((2 : ℝ)⁻¹) ^ l := by
  by_cases hlr : l ≤ r
  · have hsum : ∀ n, l ≤ n →
        (∑ t ∈ Finset.Ioc l n, ((2 : ℝ)⁻¹) ^ t) + ((2 : ℝ)⁻¹) ^ n = ((2 : ℝ)⁻¹) ^ l := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hln ih =>
        have hIoc : Finset.Ioc l (n + 1) = insert (n + 1) (Finset.Ioc l n) := by
          ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Ioc l n := by simp only [Finset.mem_Ioc]; omega
        rw [hIoc, Finset.sum_insert hnot, pow_succ]
        linarith
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ r := by positivity
    linarith [hsum r hlr]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

private theorem geom_sum_inv_four_le (k r : ℕ) :
    ∑ l ∈ Finset.Icc k r, ((4 : ℝ)⁻¹) ^ l ≤ (4 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ k := by
  by_cases hkr : k ≤ r
  · have hsum : ∀ n, k ≤ n →
        (∑ l ∈ Finset.Icc k n, ((4 : ℝ)⁻¹) ^ l) + (1 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ n =
          (4 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ k := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp; ring
      | succ n hkn ih =>
        have hIcc : Finset.Icc k (n + 1) = insert (n + 1) (Finset.Icc k n) := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc k n := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnot, pow_succ]
        linarith
    have hnonneg : (0 : ℝ) ≤ (1 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ r := by positivity
    linarith [hsum r hkr]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-! ### Main Theorems -/

/-- The McGehee–Pigno–Smith (1981) $L^1$ lower bound for exponential sums with strictly
increasing integer frequencies (Littlewood's $L^1$ conjecture / Hardy-type inequality). -/
theorem mcgehee_pigno_smith_l1_lower_bound {S : ℕ} {m : Fin S → ℤ} (hm : StrictMono m)
    (c : Fin S → ℂ) :
    (1 / 60 : ℝ) * (∑ j : Fin S, ‖c j‖ / ((j.val : ℝ) + 1)) ≤
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖∑ j : Fin S, c j * Complex.exp ((m j : ℂ) * θ * Complex.I)‖ := by
  classical
  let r : ℕ := S
  let B : ℕ → Finset (Fin S) := fun k ↦
    Finset.univ.filter fun j : Fin S ↦ blockStart k ≤ j.val ∧ j.val < blockStart (k + 1)
  have hB_card : ∀ k : ℕ, (B k).card ≤ 4 ^ k := fun k ↦ by
    rw [← Finset.card_image_of_injective (B k) Fin.val_injective]
    have hsub : (B k).image Fin.val ⊆ Finset.Ico (blockStart k) (blockStart (k + 1)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
    calc ((B k).image Fin.val).card
        ≤ (Finset.Ico (blockStart k) (blockStart (k + 1))).card := Finset.card_le_card hsub
      _ = 4 ^ k := by rw [Nat.card_Ico, blockStart_succ, Nat.add_sub_cancel_left]
  have hB_index : ∀ {k : ℕ} {j : Fin S}, j ∈ B k → (4 : ℝ) ^ k ≤ 3 * ((j.val : ℝ) + 1) := by
    intro k j hj
    have hle := (Finset.mem_filter.mp hj).2.1
    have h3 := three_mul_blockStart_add_one k
    exact_mod_cast (by omega : 4 ^ k ≤ 3 * (j.val + 1))
  have hB_lt : ∀ {l k : ℕ}, l < k → ∀ {j₁ j₂ : Fin S}, j₁ ∈ B l → j₂ ∈ B k → m j₁ < m j₂ := by
    intro l k hlk j₁ j₂ h1 h2
    have hlt_val : j₁.val < j₂.val :=
      lt_of_lt_of_le (Finset.mem_filter.mp h1).2.2
        ((blockStart_mono (Nat.succ_le_of_lt hlk)).trans (Finset.mem_filter.mp h2).2.1)
    exact hm (Fin.lt_def.mpr hlt_val)
  have hB_disj : ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ → ∀ {j₁ j₂ : Fin S}, j₁ ∈ B k₁ → j₂ ∈ B k₂ →
      m j₁ ≠ m j₂ := by
    intro k₁ k₂ hne j₁ j₂ h1 h2
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hB_lt h h1 h2).ne
    · exact (hB_lt h h2 h1).ne'
  have hB_cover : ∀ j : Fin S, ∃ k ∈ Finset.range (r + 1), j ∈ B k := by
    intro j
    have hex : ∃ k : ℕ, j.val < blockStart (k + 1) :=
      ⟨r, lt_of_lt_of_le j.isLt (le_blockStart_succ S)⟩
    let k := Nat.find hex
    have hk_le : k ≤ r := Nat.find_min' hex (lt_of_lt_of_le j.isLt (le_blockStart_succ S))
    have hk_ge : blockStart k ≤ j.val := by
      cases hk : k with
      | zero => simp [blockStart]
      | succ k' => have := Nat.find_min hex (by omega : k' < k); omega
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le),
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hk_ge, Nat.find_spec hex⟩⟩
  let fFreq : ℕ → Finset ℤ := fun k ↦ (B k).image m
  let fCoeff : ℕ → ℤ → ℂ := fun k n ↦
    if h : ∃ j ∈ B k, m j = n then ((4 : ℂ) ^ k)⁻¹ * unitSign (c h.choose) else 0
  let f : ℕ → ℝ → ℂ := fun k ↦ expSum (fFreq k) (fCoeff k)
  have hfCoeff_at : ∀ (k : ℕ) {j : Fin S}, j ∈ B k →
      fCoeff k (m j) = ((4 : ℂ) ^ k)⁻¹ * unitSign (c j) := by
    intro k j hj
    have hex : ∃ j' ∈ B k, m j' = m j := ⟨j, hj, rfl⟩
    simp only [fCoeff, hex, ↓reduceDIte]
    rw [hm.injective hex.choose_spec.2]
  have hf_sum : ∀ (k : ℕ) (θ : ℝ),
      f k θ = ∑ j ∈ B k, (((4 : ℂ) ^ k)⁻¹ * unitSign (c j)) *
        Complex.exp ((m j : ℂ) * θ * Complex.I) := fun k θ ↦ by
    simp only [f, fFreq, expSum_apply]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hm.injective h)]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hfCoeff_at k hj]
  have hf_norm_le_one : ∀ (k : ℕ) (θ : ℝ), ‖f k θ‖ ≤ 1 := by
    intro k θ
    rw [hf_sum k θ]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    calc ‖∑ j ∈ B k, (((4 : ℂ) ^ k)⁻¹ * unitSign (c j)) *
            Complex.exp ((m j : ℂ) * θ * Complex.I)‖
        ≤ ∑ j ∈ B k, ‖(((4 : ℂ) ^ k)⁻¹ * unitSign (c j)) *
            Complex.exp ((m j : ℂ) * θ * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ B k, ((4 : ℝ) ^ k)⁻¹ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
            norm_cexp_int_mul_I, mul_one]
          calc ((4 : ℝ) ^ k)⁻¹ * ‖unitSign (c j)‖
              ≤ ((4 : ℝ) ^ k)⁻¹ * 1 := by gcongr; exact norm_unitSign_le_one _
            _ = ((4 : ℝ) ^ k)⁻¹ := mul_one _
      _ = ((B k).card : ℝ) * ((4 : ℝ) ^ k)⁻¹ := by simp
      _ ≤ ((4 : ℝ) ^ k) * ((4 : ℝ) ^ k)⁻¹ := by gcongr; exact_mod_cast hB_card k
      _ = 1 := mul_inv_cancel₀ h4pos.ne'
  have hf_L2 : ∀ k : ℕ,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f k θ‖ ^ 2 ≤ (((2 : ℝ)⁻¹) ^ k) ^ 2 := by
    intro k
    rw [parseval_expSum, Finset.sum_image (fun _ _ _ _ h ↦ hm.injective h)]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    calc ∑ j ∈ B k, ‖fCoeff k (m j)‖ ^ 2
        ≤ ∑ _j ∈ B k, (((4 : ℝ) ^ k)⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [hfCoeff_at k hj, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          calc ((4 : ℝ) ^ k)⁻¹ * ‖unitSign (c j)‖
              ≤ ((4 : ℝ) ^ k)⁻¹ * 1 := by gcongr; exact norm_unitSign_le_one _
            _ = ((4 : ℝ) ^ k)⁻¹ := mul_one _
      _ = ((B k).card : ℝ) * (((4 : ℝ) ^ k)⁻¹) ^ 2 := by simp
      _ ≤ ((4 : ℝ) ^ k) * (((4 : ℝ) ^ k)⁻¹) ^ 2 := by gcongr; exact_mod_cast hB_card k
      _ = (((2 : ℝ)⁻¹) ^ k) ^ 2 := by
          have h42 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          rw [sq, ← mul_assoc, mul_inv_cancel₀ h4pos.ne', one_mul, h42, mul_inv, inv_pow, sq]
  have hh_exists : ∀ k : ℕ, ∃ (M : ℕ) (d : ℤ → ℂ),
      (∀ θ : ℝ, ‖f k θ‖ ≤ (expSum (Finset.Icc (-(M : ℤ)) 0) d θ).re) ∧
      (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum (Finset.Icc (-(M : ℤ)) 0) d θ‖ ^ 2 ≤
        ((9 / 5) * ((2 : ℝ)⁻¹) ^ k) ^ 2 := fun k ↦
    exists_nonpos_analytic_majorant (continuous_expSum _ _)
      (fun θ ↦ expSum_add_two_pi _ _ θ) (by positivity) (hf_L2 k)
  let Mk : ℕ → ℕ := fun k ↦ (hh_exists k).choose
  let dk : ℕ → ℤ → ℂ := fun k ↦ (hh_exists k).choose_spec.choose
  let h : ℕ → ℝ → ℂ := fun k ↦ expSum (Finset.Icc (-(Mk k : ℤ)) 0) (dk k)
  have hh_re_ge : ∀ (k : ℕ) (θ : ℝ), ‖f k θ‖ ≤ (h k θ).re :=
    fun k ↦ (hh_exists k).choose_spec.choose_spec.1
  have hh_L2 : ∀ k : ℕ,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖h k θ‖ ^ 2 ≤
        ((9 / 5) * ((2 : ℝ)⁻¹) ^ k) ^ 2 :=
    fun k ↦ (hh_exists k).choose_spec.choose_spec.2
  have hh_nonpos : ∀ k : ℕ, IsNonposTrigPoly (h k) := fun k ↦
    ⟨Finset.Icc (-(Mk k : ℤ)) 0, dk k, fun n hn ↦ (Finset.mem_Icc.mp hn).2, rfl⟩
  let α : ℝ := 1 / 6
  have hα_pos : 0 < α := by norm_num [α]
  let F : ℕ → ℝ → ℂ := Nat.rec (f 0) (fun k Fk θ ↦
    Fk θ * Complex.exp (-(α : ℂ) * h (k + 1) θ) + f (k + 1) θ)
  have hF_zero : ∀ θ : ℝ, F 0 θ = f 0 θ := fun _ ↦ rfl
  have hF_succ : ∀ (k : ℕ) (θ : ℝ),
      F (k + 1) θ = F k θ * Complex.exp (-(α : ℂ) * h (k + 1) θ) + f (k + 1) θ :=
    fun _ _ ↦ rfl
  have hF_cont : ∀ k : ℕ, Continuous (F k) := by
    intro k; induction k with
    | zero => exact continuous_expSum _ _
    | succ k ih =>
      have hh_c : Continuous (h (k + 1)) := continuous_expSum _ _
      have hf_c : Continuous (f (k + 1)) := continuous_expSum _ _
      change Continuous (fun θ ↦ F k θ * Complex.exp (-(α : ℂ) * h (k + 1) θ) + f (k + 1) θ)
      fun_prop
  have hF_bound : ∀ (k : ℕ) (θ : ℝ), ‖F k θ‖ ≤ Real.exp α / α := by
    intro k θ; induction k with
    | zero =>
      rw [hF_zero]
      have h1 : (1 : ℝ) ≤ Real.exp α / α :=
        (one_le_div hα_pos).mpr (by linarith [Real.add_one_le_exp α])
      exact (hf_norm_le_one 0 θ).trans h1
    | succ k ih =>
      rw [hF_succ]
      have hexp_le : ‖Complex.exp (-(α : ℂ) * h (k + 1) θ)‖ ≤
          1 - α * Real.exp (-α) * ‖f (k + 1) θ‖ := by
        rw [Complex.norm_exp, show (-(α : ℂ) * h (k + 1) θ).re = -α * (h (k + 1) θ).re by simp]
        exact (Real.exp_le_exp.mpr (by nlinarith [hh_re_ge (k + 1) θ])).trans
          (exp_neg_mul_le hα_pos.le (norm_nonneg _) (hf_norm_le_one (k + 1) θ))
      have hprod : ‖F k θ * Complex.exp (-(α : ℂ) * h (k + 1) θ)‖ ≤
          Real.exp α / α * (1 - α * Real.exp (-α) * ‖f (k + 1) θ‖) := by
        rw [norm_mul]; exact mul_le_mul ih hexp_le (norm_nonneg _) (by positivity)
      have hcancel : Real.exp α / α * (1 - α * Real.exp (-α) * ‖f (k + 1) θ‖) +
          ‖f (k + 1) θ‖ = Real.exp α / α := by
        have hmul : Real.exp α * Real.exp (-α) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        field_simp [hα_pos.ne']
        calc Real.exp α * (1 - α * Real.exp (-α) * ‖f (k + 1) θ‖) + α * ‖f (k + 1) θ‖
            = Real.exp α - α * ‖f (k + 1) θ‖ * (Real.exp α * Real.exp (-α)) +
                α * ‖f (k + 1) θ‖ := by ring
          _ = Real.exp α := by rw [hmul]; ring
      linarith [norm_add_le (F k θ * Complex.exp (-(α : ℂ) * h (k + 1) θ)) (f (k + 1) θ)]
  have hF_le_12 : ∀ θ : ℝ, ‖F r θ‖ ≤ 12 := fun θ ↦
    (hF_bound r θ).trans (by dsimp only [α]; linarith [exp_one_sixth_le_two])
  have hF_unroll : ∀ (k : ℕ) (θ : ℝ),
      F k θ = ∑ l ∈ Finset.range (k + 1),
        f l θ * Complex.exp (-(α : ℂ) * ∑ t ∈ Finset.Ioc l k, h t θ) := by
    intro k θ; induction k with
    | zero => simp [hF_zero]
    | succ k ih =>
      rw [hF_succ, ih, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, Complex.exp_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      have hIoc : Finset.Ioc l (k + 1) = insert (k + 1) (Finset.Ioc l k) := by
        ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotin : k + 1 ∉ Finset.Ioc l k := by simp only [Finset.mem_Ioc]; omega
      rw [hIoc, Finset.sum_insert hnotin]; ring
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
  have hcoeff_re : ∀ j : Fin S,
      (1 / 5 : ℝ) * (‖c j‖ / ((j.val : ℝ) + 1)) ≤
        (c j * starRingEnd ℂ
          ((2 * Real.pi : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I))).re := by
    intro j
    rcases hB_cover j with ⟨k, hk_range, hjB⟩
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
    let g : ℕ → ℝ → ℂ := fun l θ ↦ Complex.exp (-(α : ℂ) * ∑ t ∈ Finset.Ioc l r, h t θ)
    let E : ℕ → ℝ → ℂ := fun l θ ↦ g l θ - 1
    have hg_cont : ∀ l : ℕ, Continuous (g l) := fun l ↦ by
      have hh_c : ∀ t, Continuous (h t) := fun t ↦ continuous_expSum _ _
      dsimp only [g]; fun_prop
    have hFC_split :
        (2 * Real.pi : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) =
          ∑ l ∈ Finset.range (r + 1),
            (2 * Real.pi : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi,
                f l θ * g l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) := by
      have hFr_eq :
          (fun θ ↦ F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) =
            fun θ ↦ ∑ l ∈ Finset.range (r + 1),
              f l θ * g l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) := by
        ext θ; rw [hF_unroll r θ, Finset.sum_mul]
      rw [hFr_eq, intervalIntegral_finset_sum, Finset.mul_sum]
      intro l _
      have hf_c : Continuous (f l) := continuous_expSum _ _
      have hg_c : Continuous (g l) := hg_cont l
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hFC_ge :
        (2 * Real.pi : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) =
          ∑ l ∈ Finset.Icc k r,
            (2 * Real.pi : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi,
                f l θ * g l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) := by
      have hrange_eq : Finset.range (r + 1) = Finset.range k ∪ Finset.Icc k r := by
        ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hrange_disj : Disjoint (Finset.range k) (Finset.Icc k r) := by
        rw [Finset.disjoint_left]; intro l h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
      rw [hFC_split, hrange_eq, Finset.sum_union hrange_disj]
      have h0 :
          (∑ l ∈ Finset.range k,
              (2 * Real.pi : ℂ)⁻¹ *
                ∫ θ in (0 : ℝ)..2 * Real.pi,
                  f l θ * g l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hlk : l < k := Finset.mem_range.mp hl
        have hfreq : ∀ n ∈ fFreq l, n < m j := fun n hn ↦ by
          rcases Finset.mem_image.mp hn with ⟨j', hj', rfl⟩; exact hB_lt hlk hj' hjB
        have hp_np : IsNonposTrigPoly (fun θ ↦ -(α : ℂ) * ∑ t ∈ Finset.Ioc l r, h t θ) :=
          isNonposTrigPoly_smul _ (isNonposTrigPoly_finset_sum _ _ fun t _ ↦ hh_nonpos t)
        rw [integral_expSum_mul_cexp_nonpos_eq_zero (b := fCoeff l) hfreq hp_np, mul_zero]
      rw [h0, zero_add]
    let err : ℂ := ∑ l ∈ Finset.Icc k r,
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          f l θ * E l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)
    have hFC_main_err :
        (2 * Real.pi : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) =
          ((4 : ℂ) ^ k)⁻¹ * unitSign (c j) + err := by
      rw [hFC_ge]
      have hterm : ∀ l ∈ Finset.Icc k r,
          (2 * Real.pi : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi,
                f l θ * g l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) =
            ((2 * Real.pi : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi, f l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) +
            ((2 * Real.pi : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi,
                f l θ * E l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) := by
        intro l _
        have hf_c : Continuous (f l) := continuous_expSum _ _
        have hE_c : Continuous (E l) := (hg_cont l).sub continuous_const
        have hadd :
            (fun θ ↦ f l θ * g l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) =
              fun θ ↦ f l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) +
                f l θ * E l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) := by
          ext θ; dsimp only [E]; ring
        rw [hadd, intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _), mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      have hmain_term : ∀ l ∈ Finset.Icc k r,
          (2 * Real.pi : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi,
                f l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I) =
            if l = k then ((4 : ℂ) ^ k)⁻¹ * unitSign (c j) else 0 := by
        intro l _
        rw [fourierCoeff_expSum]
        by_cases hlk : l = k
        · subst hlk
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_image_of_mem m hjB) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hfCoeff_at l hjB]
        · have hnot : m j ∉ fFreq l := fun hmem ↦ by
            rcases Finset.mem_image.mp hmem with ⟨j', hj', hmj'⟩
            exact hB_disj hlk hj' hjB hmj'
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hlk)]
      rw [Finset.sum_congr rfl hmain_term, Finset.sum_ite_eq' (Finset.Icc k r) k,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hkr⟩) h)]
    have herr_term : ∀ l ∈ Finset.Icc k r,
        ‖(2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            f l θ * E l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)‖ ≤
          (9 / 5 : ℝ) * α * ((4 : ℝ)⁻¹) ^ l := by
      intro l _
      have hE_pt : ∀ θ : ℝ, ‖E l θ‖ ≤ α * ∑ t ∈ Finset.Ioc l r, ‖h t θ‖ := by
        intro θ
        let z : ℂ := (α : ℂ) * ∑ t ∈ Finset.Ioc l r, h t θ
        have hz_re : 0 ≤ z.re := by
          simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.re_sum]
          exact mul_nonneg hα_pos.le (Finset.sum_nonneg fun t _ ↦
            (norm_nonneg (f t θ)).trans (hh_re_ge t θ))
        rw [show E l θ = Complex.exp (-z) - 1 by simp only [E, g, z, neg_mul]]
        calc ‖Complex.exp (-z) - 1‖ ≤ ‖z‖ := norm_exp_neg_sub_one_le hz_re
          _ = α * ‖∑ t ∈ Finset.Ioc l r, h t θ‖ := by
              simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
          _ ≤ α * ∑ t ∈ Finset.Ioc l r, ‖h t θ‖ := by gcongr; exact norm_sum_le _ _
      have hf_c : Continuous (f l) := continuous_expSum _ _
      have hh_c : ∀ t, Continuous (h t) := fun t ↦ continuous_expSum _ _
      have hnorm_int :
          ‖∫ θ in (0 : ℝ)..2 * Real.pi,
              f l θ * E l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)‖ ≤
            ∫ θ in (0 : ℝ)..2 * Real.pi, α * ∑ t ∈ Finset.Ioc l r, ‖f l θ‖ * ‖h t θ‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le hpi_pos.le ?_
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        refine Filter.Eventually.of_forall fun θ _ ↦ ?_
        rw [norm_mul, norm_mul, norm_cexp_neg_int_mul_I, mul_one]
        calc ‖f l θ‖ * ‖E l θ‖
            ≤ ‖f l θ‖ * (α * ∑ t ∈ Finset.Ioc l r, ‖h t θ‖) :=
              mul_le_mul_of_nonneg_left (hE_pt θ) (norm_nonneg _)
          _ = α * ∑ t ∈ Finset.Ioc l r, ‖f l θ‖ * ‖h t θ‖ := by
              rw [← mul_assoc, mul_comm ‖f l θ‖ α, mul_assoc, Finset.mul_sum]
      have hsum_int :
          (2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi, α * ∑ t ∈ Finset.Ioc l r, ‖f l θ‖ * ‖h t θ‖ =
            α * ∑ t ∈ Finset.Ioc l r,
              (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f l θ‖ * ‖h t θ‖ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral_finset_sum (fun t _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _),
          ← mul_assoc, mul_comm ((2 * Real.pi)⁻¹), mul_assoc, Finset.mul_sum]
      have hpair : ∀ t ∈ Finset.Ioc l r,
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f l θ‖ * ‖h t θ‖ ≤
            ((2 : ℝ)⁻¹) ^ l * ((9 / 5) * ((2 : ℝ)⁻¹) ^ t) := fun t _ ↦
        cs_avg_mul_le hf_c.norm (hh_c t).norm (by positivity) (by positivity) (hf_L2 l) (hh_L2 t)
      calc ‖(2 * Real.pi : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi,
                f l θ * E l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)‖
          = (2 * Real.pi)⁻¹ *
              ‖∫ θ in (0 : ℝ)..2 * Real.pi,
                f l θ * E l θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)‖ := by
            rw [norm_mul, norm_inv, hnorm_pi]
        _ ≤ (2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi, α * ∑ t ∈ Finset.Ioc l r, ‖f l θ‖ * ‖h t θ‖ :=
            mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hpi_pos.le)
        _ = α * ∑ t ∈ Finset.Ioc l r,
              (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f l θ‖ * ‖h t θ‖ := hsum_int
        _ ≤ α * ∑ t ∈ Finset.Ioc l r, ((2 : ℝ)⁻¹) ^ l * ((9 / 5) * ((2 : ℝ)⁻¹) ^ t) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpair) hα_pos.le
        _ = (9 / 5 : ℝ) * α * ((2 : ℝ)⁻¹) ^ l * ∑ t ∈ Finset.Ioc l r, ((2 : ℝ)⁻¹) ^ t := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (9 / 5 : ℝ) * α * ((2 : ℝ)⁻¹) ^ l * ((2 : ℝ)⁻¹) ^ l := by
            gcongr; exact geom_sum_inv_two_le l r
        _ = (9 / 5 : ℝ) * α * ((4 : ℝ)⁻¹) ^ l := by rw [mul_assoc, ← mul_pow]; norm_num
    have herr_norm : ‖err‖ ≤ (2 / 5 : ℝ) * ((4 : ℝ)⁻¹) ^ k := by
      calc ‖err‖ ≤ ∑ l ∈ Finset.Icc k r, (9 / 5 : ℝ) * α * ((4 : ℝ)⁻¹) ^ l :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum herr_term)
        _ = (9 / 5 : ℝ) * α * ∑ l ∈ Finset.Icc k r, ((4 : ℝ)⁻¹) ^ l := by rw [← Finset.mul_sum]
        _ ≤ (9 / 5 : ℝ) * α * ((4 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ k) := by
            gcongr; exact geom_sum_inv_four_le k r
        _ = (2 / 5 : ℝ) * ((4 : ℝ)⁻¹) ^ k := by dsimp only [α]; ring
    rw [hFC_main_err]
    have hprod :
        c j * starRingEnd ℂ (((4 : ℂ) ^ k)⁻¹ * unitSign (c j) + err) =
          ((((4 : ℝ)⁻¹) ^ k * ‖c j‖ : ℝ) : ℂ) + c j * starRingEnd ℂ err := by
      rw [map_add, map_mul, map_inv₀, map_pow, map_ofNat, mul_add]
      congr 1
      calc c j * (((4 : ℂ) ^ k)⁻¹ * starRingEnd ℂ (unitSign (c j)))
          = ((4 : ℂ) ^ k)⁻¹ * (c j * starRingEnd ℂ (unitSign (c j))) := by ring
        _ = ((4 : ℂ) ^ k)⁻¹ * (‖c j‖ : ℂ) := by rw [mul_conj_unitSign]
        _ = ((((4 : ℝ)⁻¹) ^ k * ‖c j‖ : ℝ) : ℂ) := by push_cast; rw [inv_pow]
    rw [hprod, Complex.add_re, Complex.ofReal_re]
    have herr_re : -((2 / 5 : ℝ) * ((4 : ℝ)⁻¹) ^ k * ‖c j‖) ≤ (c j * starRingEnd ℂ err).re := by
      have h1 : |(c j * starRingEnd ℂ err).re| ≤ ‖c j‖ * ((2 / 5 : ℝ) * ((4 : ℝ)⁻¹) ^ k) := by
        calc |(c j * starRingEnd ℂ err).re|
            ≤ ‖c j * starRingEnd ℂ err‖ := Complex.abs_re_le_norm _
          _ = ‖c j‖ * ‖err‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ ‖c j‖ * ((2 / 5 : ℝ) * ((4 : ℝ)⁻¹) ^ k) :=
              mul_le_mul_of_nonneg_left herr_norm (norm_nonneg _)
      linarith [(abs_le.mp h1).1]
    have hinv_ge : (1 / 3 : ℝ) * ((j.val : ℝ) + 1)⁻¹ ≤ ((4 : ℝ)⁻¹) ^ k := by
      rw [inv_pow, one_div, ← mul_inv]
      exact inv_anti₀ (by positivity) (hB_index hjB)
    have hmul : (1 / 3 : ℝ) * (‖c j‖ / ((j.val : ℝ) + 1)) ≤ ((4 : ℝ)⁻¹) ^ k * ‖c j‖ := by
      have h1 := mul_le_mul_of_nonneg_right hinv_ge (norm_nonneg (c j))
      calc (1 / 3 : ℝ) * (‖c j‖ / ((j.val : ℝ) + 1))
          = (1 / 3 : ℝ) * ((j.val : ℝ) + 1)⁻¹ * ‖c j‖ := by ring
        _ ≤ ((4 : ℝ)⁻¹) ^ k * ‖c j‖ := h1
    linarith
  let H : ℝ → ℂ := fun θ ↦ ∑ j : Fin S, c j * Complex.exp ((m j : ℂ) * θ * Complex.I)
  have hH_cont : Continuous H := by dsimp only [H]; fun_prop
  have hFr_c : Continuous (F r) := hF_cont r
  have hpair_eq :
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, H θ * starRingEnd ℂ (F r θ) =
        ∑ j : Fin S, c j * starRingEnd ℂ
          ((2 * Real.pi : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi,
              F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) := by
    have hrew :
        (fun θ ↦ H θ * starRingEnd ℂ (F r θ)) =
          fun θ ↦ ∑ j : Fin S,
            c j * starRingEnd ℂ (F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) := by
      ext θ
      simp only [H, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (-(m j : ℂ) * (θ : ℂ) * Complex.I) =
          (m j : ℂ) * (θ : ℂ) * Complex.I := by simp [mul_assoc]
      rw [hconj]; ring
    rw [hrew, intervalIntegral_finset_sum
        (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have hint_f : IntervalIntegrable
        (fun θ : ℝ ↦ F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hconj_int :
        ∫ θ in (0 : ℝ)..2 * Real.pi,
            starRingEnd ℂ (F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) =
          starRingEnd ℂ
            (∫ θ in (0 : ℝ)..2 * Real.pi,
              F r θ * Complex.exp (-(m j : ℂ) * θ * Complex.I)) := by
      simpa [Complex.conjCLE_apply] using
        Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_f
    rw [hconj_int, map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]; ring
  have hLHS_le :
      (1 / 5 : ℝ) * (∑ j : Fin S, ‖c j‖ / ((j.val : ℝ) + 1)) ≤
        ((2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, H θ * starRingEnd ℂ (F r θ)).re := by
    rw [hpair_eq, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hcoeff_re j
  have hRHS_bound :
      ((2 * Real.pi : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, H θ * starRingEnd ℂ (F r θ)).re ≤
        12 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H θ‖) := by
    have hint_le :
        ‖∫ θ in (0 : ℝ)..2 * Real.pi, H θ * starRingEnd ℂ (F r θ)‖ ≤
          12 * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H θ‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hpi_pos.le ?_
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      refine Filter.Eventually.of_forall fun θ _ ↦ ?_
      rw [norm_mul, Complex.norm_conj]
      linarith [mul_le_mul_of_nonneg_left (hF_le_12 θ) (norm_nonneg (H θ))]
    calc ((2 * Real.pi : ℂ)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, H θ * starRingEnd ℂ (F r θ)).re
        ≤ (2 * Real.pi)⁻¹ *
            ‖∫ θ in (0 : ℝ)..2 * Real.pi, H θ * starRingEnd ℂ (F r θ)‖ := by
          simpa [norm_mul, norm_inv, hnorm_pi] using
            Complex.re_le_norm ((2 * Real.pi : ℂ)⁻¹ *
              ∫ θ in (0 : ℝ)..2 * Real.pi, H θ * starRingEnd ℂ (F r θ))
      _ ≤ (2 * Real.pi)⁻¹ * (12 * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H θ‖) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi_pos.le)
      _ = 12 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖H θ‖) := by ring
  linarith

/-- Finset-indexed form of the McGehee–Pigno–Smith $L^1$ lower bound via `Finset.orderEmbOfFin`. -/
theorem mcgehee_pigno_smith_l1_lower_bound_finset (S : Finset ℤ) (c : ℤ → ℂ) :
    (1 / 60 : ℝ) *
        (∑ j : Fin S.card, ‖c (S.orderEmbOfFin rfl j)‖ / ((j.val : ℝ) + 1)) ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum S c θ‖ := by
  let e : Fin S.card ↪o ℤ := S.orderEmbOfFin rfl
  have hmain := mcgehee_pigno_smith_l1_lower_bound e.strictMono (fun j ↦ c (e j))
  have hsum_eq : ∀ θ : ℝ,
      (∑ j : Fin S.card, c (e j) * Complex.exp ((e j : ℂ) * θ * Complex.I)) = expSum S c θ := by
    intro θ; rw [expSum_apply]
    refine Finset.sum_nbij e (fun j _ ↦ S.orderEmbOfFin_mem rfl j)
      (fun _ _ _ _ h ↦ e.injective h) ?_ (fun _ _ ↦ rfl)
    intro n hn
    rcases (Finset.range_orderEmbOfFin S rfl).symm ▸ hn with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_univ j, rfl⟩
  simpa [e, hsum_eq] using hmain

/-- Reverse-ordered finset form of the McGehee–Pigno–Smith $L^1$ lower bound, obtained by
reflecting $\theta \mapsto -\theta$ (negating all frequencies). -/
theorem mcgehee_pigno_smith_l1_lower_bound_rev (S : Finset ℤ) (c : ℤ → ℂ) :
    (1 / 60 : ℝ) * (∑ n ∈ S, ‖c n‖ / (({k ∈ S | n ≤ k}.card : ℝ))) ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum S c θ‖ := by
  let S' : Finset ℤ := S.image Neg.neg
  let c' : ℤ → ℂ := fun n ↦ c (-n)
  have hfin := mcgehee_pigno_smith_l1_lower_bound_finset S' c'
  have hint_eq :
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum S' c' θ‖ =
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖expSum S c θ‖ := by
    have hfun : (fun θ : ℝ ↦ ‖expSum S' c' θ‖) = fun θ : ℝ ↦ ‖expSum S c (2 * Real.pi - θ)‖ := by
      ext θ
      have h1 : expSum S' c' θ = expSum S c (-θ) := (expSum_neg_arg S c θ).symm
      have h2 : expSum S c (2 * Real.pi - θ) = expSum S c (-θ) := by
        simpa [sub_eq_add_neg, add_comm] using expSum_add_two_pi S c (-θ)
      rw [h1, h2]
    rw [hfun]
    simpa using intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ ‖expSum S c θ‖) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  let e' : Fin S'.card ↪o ℤ := S'.orderEmbOfFin rfl
  have hcard_eq : ∀ j : Fin S'.card, ({k ∈ S | -(e' j) ≤ k}.card : ℕ) = j.val + 1 := by
    intro j
    have h1 : ({k ∈ S | -(e' j) ≤ k}).card = ({m ∈ S' | m ≤ e' j}).card := by
      refine Finset.card_nbij Neg.neg ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, S'] at hk ⊢
        exact ⟨Finset.mem_image_of_mem _ hk.1, by omega⟩
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, S'] at hm
        rcases Finset.mem_image.mp hm.1 with ⟨k, hk, rfl⟩
        exact ⟨k, by simp only [Finset.mem_coe, Finset.mem_filter]; exact ⟨hk, by omega⟩, rfl⟩
    have h2 : ({m ∈ S' | m ≤ e' j}).card =
        (Finset.univ.filter fun i : Fin S'.card ↦ i ≤ j).card := by
      refine (Finset.card_nbij e' ?_ (fun _ _ _ _ h ↦ e'.injective h) ?_).symm
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨S'.orderEmbOfFin_mem rfl i, e'.monotone hi⟩
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter] at hm
        have hmem : m ∈ Set.range e' := by rw [Finset.range_orderEmbOfFin]; exact hm.1
        rcases hmem with ⟨i, rfl⟩
        have hle : i ≤ j := e'.le_iff_le.mp hm.2
        exact ⟨i, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact hle, rfl⟩
    have h3 : (Finset.univ.filter fun i : Fin S'.card ↦ i ≤ j).card =
        (Finset.range (j.val + 1)).card := by
      refine Finset.card_nbij Fin.val ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_iff_val_le_val, Finset.mem_range] at hi ⊢; omega
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_range] at hx
        exact ⟨⟨x, lt_of_lt_of_le hx j.isLt⟩, by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.le_iff_val_le_val]; omega, rfl⟩
    rw [h1, h2, h3, Finset.card_range]
  have hsum_lhs :
      (∑ j : Fin S'.card, ‖c' (e' j)‖ / ((j.val : ℝ) + 1)) =
        ∑ n ∈ S, ‖c n‖ / (({k ∈ S | n ≤ k}.card : ℝ)) := by
    refine Finset.sum_nbij (fun j ↦ -(e' j)) ?_ (fun _ _ _ _ h ↦ e'.injective (neg_inj.mp h)) ?_ ?_
    · intro j _
      rcases Finset.mem_image.mp (S'.orderEmbOfFin_mem rfl j) with ⟨n, hn, hne⟩
      have : -(e' j) = n := by dsimp only [e']; omega
      rw [this]; exact hn
    · intro n hn
      have hmem : -n ∈ Set.range e' := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ hn
      rcases hmem with ⟨j, hj⟩
      exact ⟨j, Finset.mem_univ j, by dsimp only; omega⟩
    · intro j _; simp only [c']; rw [hcard_eq j]; push_cast; rfl
  rw [hint_eq] at hfin
  rw [← hsum_lhs]
  exact hfin

end PaperLib.Fourier
