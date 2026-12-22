module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.NonlinearKineticDecoupling.NestedCongruencing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bourgain–Demeter–Guth Vinogradov Mean Value Theorem

This module formalizes the Vinogradov mean value system, the Weyl exponential sum, its exact
Parseval mean-value identity on the unit cube `[0, 1]^k`, base cases under standard Lean axioms
and lower-bound
sharpness obstructions, and the complete proof under standard Lean axioms of the
Bourgain–Demeter–Guth (2016) main
conjecture resolution via `p`-adic nested efficient congruencing together with its unconditional
corollaries.

1. **Definitions and (under standard Lean axioms) API**:
   `MeasureTheory.vinogradovCount` counts pairs `(x, y) ∈ {1, ..., N}^s × {1, ..., N}^s` with
   matching power sums up to degree `k`; `MeasureTheory.vinogradovCritical` gives the critical
   exponent `k(k + 1) / 2`; `MeasureTheory.weylExponentialSum` is the degree-`k` Weyl exponential
   sum `∑_{n=1}^N e(∑_{j=1}^k α_j n^j)`. We establish monotonicity in `N`, antitonicity in `k`,
   continuity and trivial bounds for the Weyl sum, and the exact Parseval identity
   `MeasureTheory.integral_norm_weylExponentialSum_pow_eq_vinogradovCount`.
2. **Base cases (under standard Lean axioms)**:
   exact evaluations at `s = 1` (`MeasureTheory.vinogradovCount_one`) and `s = 2` for `k ≥ 2`
   (`MeasureTheory.vinogradovCount_two`, `MeasureTheory.vinogradovCount_two_le`), and the degree-1
   upper bound (`MeasureTheory.vinogradovCount_deg_one_le`).
3. **Sharpness (under standard Lean axioms) obstructions**:
   diagonal lower bound `N^s ≤ J_{s, k}(N)` (`MeasureTheory.pow_le_vinogradovCount`), Cauchy–Schwarz
   major-arc lower bound `N^{2s - k(k+1)/2} / s^k ≤ J_{s, k}(N)`
   (`MeasureTheory.majorArc_le_vinogradovCount`), necessity of the diagonal term in the subcritical
   regime (`MeasureTheory.not_vinogradovCount_le_supercritical_only`), necessity of the major-arc
   term in the supercritical regime (`MeasureTheory.not_vinogradovCount_le_subcritical_only`), and
   impossibility of any negative `ε` savings (`MeasureTheory.not_bourgainDemeterGuth_of_neg_eps`).
4. **Bourgain–Demeter–Guth theorem and corollaries**:
   `MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue` (Bourgain–Demeter–Guth 2016, Theorem 1.1)
   and its specializations to the critical, subcritical, and supercritical regimes, the Weyl
   exponential sum mean-value estimates, and the quadratic, cubic, and quartic critical exponents.

## Main declarations

- `MeasureTheory.vinogradovCount`, `MeasureTheory.vinogradovCritical`,
  `MeasureTheory.weylExponentialSum`,
  `MeasureTheory.integral_norm_weylExponentialSum_pow_eq_vinogradovCount`.
- `MeasureTheory.vinogradovCount_one`, `MeasureTheory.vinogradovCount_two`,
  `MeasureTheory.vinogradovCount_two_le`, `MeasureTheory.vinogradovCount_deg_one_le`.
- `MeasureTheory.pow_le_vinogradovCount`, `MeasureTheory.majorArc_le_vinogradovCount`,
  `MeasureTheory.not_exists_vinogradovCount_le_supercritical`,
  `MeasureTheory.not_vinogradovCount_le_supercritical_only`,
  `MeasureTheory.not_exists_vinogradovCount_le_subcritical`,
  `MeasureTheory.not_vinogradovCount_le_subcritical_only`,
  `MeasureTheory.not_bourgainDemeterGuth_of_neg_eps`.
- `MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue`.
- `MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue_critical`,
  `MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue_subcritical`,
  `MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue_supercritical`,
  `MeasureTheory.bourgainDemeterGuth_weylExponentialSum_meanValue`,
  `MeasureTheory.bourgainDemeterGuth_weylExponentialSum_critical`,
  `MeasureTheory.bourgainDemeterGuth_vinogradov_quadratic_critical`,
  `MeasureTheory.bourgainDemeterGuth_vinogradov_cubic_critical`,
  `MeasureTheory.bourgainDemeterGuth_vinogradov_quartic_critical`.
-/

@[expose] public section

namespace MeasureTheory

/-! ### Section 1: Vinogradov Count, Critical Exponent, and Weyl Exponential Sums -/

/-- The Vinogradov solution count `J_{s, k}(N)`: the number of pairs
`(x, y) ∈ (Fin s → Fin N) × (Fin s → Fin N)` such that
`∑ i : Fin s, (x i + 1)^(j + 1) = ∑ i : Fin s, (y i + 1)^(j + 1)` for every `j : Fin k`. -/
def vinogradovCount (s k N : ℕ) : ℕ :=
  (Finset.univ.filter fun p : (Fin s → Fin N) × (Fin s → Fin N) ↦
    ∀ j : Fin k,
      ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
        ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)).card

/-- Definitional unfolding of `vinogradovCount`. -/
theorem vinogradovCount_def (s k N : ℕ) :
    vinogradovCount s k N =
      (Finset.univ.filter fun p : (Fin s → Fin N) × (Fin s → Fin N) ↦
        ∀ j : Fin k,
          ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
            ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)).card :=
  rfl

/-- The critical exponent `k(k + 1) / 2` in the degree-`k` Vinogradov mean value system. -/
def vinogradovCritical (k : ℕ) : ℕ :=
  k * (k + 1) / 2

/-- Definitional unfolding of `vinogradovCritical`. -/
theorem vinogradovCritical_def (k : ℕ) : vinogradovCritical k = k * (k + 1) / 2 :=
  rfl

/-- The degree-`k` Weyl exponential sum
`∑_{n=1}^N exp(2πi ∑_{j=1}^k α_j n^j)` evaluated at `α : Fin k → ℝ`. -/
noncomputable def weylExponentialSum (k N : ℕ) (α : Fin k → ℝ) : ℂ :=
  ∑ n : Fin N,
    Complex.exp
      (2 * Real.pi * Complex.I *
        (∑ j : Fin k, (α j : ℂ) * (((n : ℕ) + 1 : ℂ) ^ ((j : ℕ) + 1))))

/-- Definitional unfolding of `weylExponentialSum`. -/
theorem weylExponentialSum_def (k N : ℕ) (α : Fin k → ℝ) :
    weylExponentialSum k N α =
      ∑ n : Fin N,
        Complex.exp
          (2 * Real.pi * Complex.I *
            (∑ j : Fin k, (α j : ℂ) * (((n : ℕ) + 1 : ℂ) ^ ((j : ℕ) + 1)))) :=
  rfl

/-- At degree `k = 0`, the Vinogradov critical exponent is `0`. -/
@[simp]
theorem vinogradovCritical_zero : vinogradovCritical 0 = 0 := rfl

/-- At degree `k = 1`, the Vinogradov critical exponent is `1`. -/
@[simp]
theorem vinogradovCritical_one : vinogradovCritical 1 = 1 := rfl

/-- At degree `k = 2`, the Vinogradov critical exponent is `3`. -/
@[simp]
theorem vinogradovCritical_two : vinogradovCritical 2 = 3 := rfl

/-- At degree `k = 3`, the Vinogradov critical exponent is `6`. -/
@[simp]
theorem vinogradovCritical_three : vinogradovCritical 3 = 6 := rfl

/-- At degree `k = 4`, the Vinogradov critical exponent is `10`. -/
@[simp]
theorem vinogradovCritical_four : vinogradovCritical 4 = 10 := rfl

/-- Exact doubling identity `2 * vinogradovCritical k = k * (k + 1)`. -/
theorem two_mul_vinogradovCritical (k : ℕ) : 2 * vinogradovCritical k = k * (k + 1) := by
  rw [vinogradovCritical_def]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- Step recurrence `vinogradovCritical (k + 1) = vinogradovCritical k + (k + 1)`. -/
theorem vinogradovCritical_succ (k : ℕ) :
    vinogradovCritical (k + 1) = vinogradovCritical k + (k + 1) := by
  have h1 := two_mul_vinogradovCritical (k + 1)
  have h2 := two_mul_vinogradovCritical k
  nlinarith

/-- The sum of the degrees `1, 2, ..., k` equals `vinogradovCritical k`. -/
theorem sum_fin_add_one_eq_vinogradovCritical (k : ℕ) :
    ∑ j : Fin k, ((j : ℕ) + 1) = vinogradovCritical k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, vinogradovCritical_succ]

/-- Positivity of the critical exponent for every positive degree `k ≥ 1`. -/
theorem vinogradovCritical_pos {k : ℕ} (hk : 1 ≤ k) : 0 < vinogradovCritical k := by
  have h := two_mul_vinogradovCritical k
  have hk2 : 2 ≤ k * (k + 1) := by nlinarith
  omega

/-- With `s = 0` variables, there is a unique empty solution pair: `J_{0, k}(N) = 1`. -/
@[simp]
theorem vinogradovCount_zero_left (k N : ℕ) : vinogradovCount 0 k N = 1 := by
  rw [vinogradovCount_def, Finset.filter_true_of_mem (by simp)]
  simp

/-- At degree `k = 0` (no equations), all pairs of `s`-tuples count: `J_{s, 0}(N) = N^{2s}`. -/
@[simp]
theorem vinogradovCount_zero_degree (s N : ℕ) : vinogradovCount s 0 N = N ^ (2 * s) := by
  rw [vinogradovCount_def, Finset.filter_true_of_mem (by simp), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add, two_mul]

/-- At range `N = 1`, there is a unique solution pair: `J_{s, k}(1) = 1`. -/
@[simp]
theorem vinogradovCount_one_right (s k : ℕ) : vinogradovCount s k 1 = 1 := by
  rw [vinogradovCount_def,
    Finset.filter_true_of_mem (fun p _ j ↦ by rw [Subsingleton.elim p.1 p.2])]
  simp

/-- Trivial upper bound `J_{s, k}(N) ≤ N^{2s}` from counting all pairs of `s`-tuples. -/
theorem vinogradovCount_le_pow (s k N : ℕ) : vinogradovCount s k N ≤ N ^ (2 * s) := by
  rw [vinogradovCount_def]
  calc
    (Finset.univ.filter _).card ≤ (Finset.univ : Finset ((Fin s → Fin N) × (Fin s → Fin N))).card :=
      Finset.card_filter_le _ _
    _ = N ^ (2 * s) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ← pow_add, two_mul]

/-- Monotonicity of `J_{s, k}(N)` in the range parameter `N`. -/
theorem vinogradovCount_mono_right {s k N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    vinogradovCount s k N₁ ≤ vinogradovCount s k N₂ := by
  rw [vinogradovCount_def, vinogradovCount_def]
  let f : (Fin s → Fin N₁) × (Fin s → Fin N₁) → (Fin s → Fin N₂) × (Fin s → Fin N₂) :=
    fun p ↦ (fun i ↦ Fin.castLE hN (p.1 i), fun i ↦ Fin.castLE hN (p.2 i))
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro j
    simpa [f] using hp j
  · intro p _ q _ hpq
    ext i
    · simpa [f] using congr_arg Fin.val (congr_fun (congr_arg Prod.fst hpq) i)
    · simpa [f] using congr_arg Fin.val (congr_fun (congr_arg Prod.snd hpq) i)

/-- Antitonicity of `J_{s, k}(N)` in the degree `k`: adding higher-degree equations only
reduces the number of solutions. -/
theorem vinogradovCount_anti_degree {s k₁ k₂ N : ℕ} (hk : k₁ ≤ k₂) :
    vinogradovCount s k₂ N ≤ vinogradovCount s k₁ N := by
  rw [vinogradovCount_def, vinogradovCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact fun j ↦ hp (Fin.castLE hk j)

/-- The empty Weyl exponential sum (`N = 0`) vanishes identically. -/
@[simp]
theorem weylExponentialSum_zero_right (k : ℕ) (α : Fin k → ℝ) :
    weylExponentialSum k 0 α = 0 := by
  simp [weylExponentialSum_def]

/-- At zero phase `α = 0`, the Weyl exponential sum evaluates to `N`. -/
@[simp]
theorem weylExponentialSum_zero (k N : ℕ) : weylExponentialSum k N 0 = (N : ℂ) := by
  simp [weylExponentialSum_def]

/-- The degree-`k` Weyl exponential sum is continuous in the phase vector `α : Fin k → ℝ`. -/
theorem continuous_weylExponentialSum (k N : ℕ) : Continuous (weylExponentialSum k N) := by
  unfold weylExponentialSum
  fun_prop

/-- Trivial triangle-inequality bound `‖weylExponentialSum k N α‖ ≤ N`. -/
theorem norm_weylExponentialSum_le (k N : ℕ) (α : Fin k → ℝ) :
    ‖weylExponentialSum k N α‖ ≤ N := by
  rw [weylExponentialSum_def]
  refine (norm_sum_le _ _).trans_eq ?_
  have hterm : ∀ n : Fin N,
      ‖Complex.exp
          (2 * Real.pi * Complex.I *
            (∑ j : Fin k, (α j : ℂ) * (((n : ℕ) + 1 : ℂ) ^ ((j : ℕ) + 1))))‖ = 1 := by
    intro n
    have harg :
        2 * Real.pi * Complex.I *
            (∑ j : Fin k, (α j : ℂ) * (((n : ℕ) + 1 : ℂ) ^ ((j : ℕ) + 1))) =
          ((2 * Real.pi *
              ∑ j : Fin k, α j * (((n : ℕ) + 1 : ℝ) ^ ((j : ℕ) + 1)) : ℝ) : ℂ) *
            Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  simp [hterm]

/-! ### Section 2: standard Lean axioms Parseval Identity and Exact Base Cases -/

private lemma integral_Icc_exp_two_pi_I_mul_int (m : ℤ) :
    ∫ t in Set.Icc (0 : ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (m : ℂ)) =
      if m = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hm]
    have hEq :
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (m : ℂ))) =
          fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) := by
      ext t
      congr 1
      simp only [c]
      ring
    rw [hEq]
    have hderiv :
        ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
            (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul c
      have h2 := (h1.cexp).div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume 0 1 := by
      have hcont : Continuous (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) := by fun_prop
      exact hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp c = 1 := by
      have hc1 : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]
        ring
      rw [hc1]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hexp1, div_eq_mul_inv]

private lemma integral_pi_Icc_prod_exp (k : ℕ) (m : Fin k → ℤ) :
    ∫ α in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
      ∏ j : Fin k, Complex.exp (2 * Real.pi * Complex.I * (α j : ℂ) * (m j : ℂ)) =
      if ∀ j : Fin k, m j = 0 then (1 : ℂ) else 0 := by
  have hpi :
      (volume : Measure (Fin k → ℝ)).restrict
          (Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)) =
        Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi (μ := fun _ : Fin k ↦ (volume : Measure ℝ))
      (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)
  rw [hpi, integral_fintype_prod_eq_prod
    (f := fun j (t : ℝ) ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (m j : ℂ)))]
  simp_rw [integral_Icc_exp_two_pi_I_mul_int]
  by_cases h : ∀ j : Fin k, m j = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma norm_weylExponentialSum_pow_eq_sum_prod (s k N : ℕ) (α : Fin k → ℝ) :
    ((‖weylExponentialSum k N α‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ p : (Fin s → Fin N) × (Fin s → Fin N),
        ∏ j : Fin k,
          Complex.exp
            (2 * Real.pi * Complex.I * (α j : ℂ) *
              (((((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
                ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) : ℤ) : ℂ))) := by
  let e : Fin N → ℂ := fun n ↦
    Complex.exp
      (2 * Real.pi * Complex.I *
        (∑ j : Fin k, (α j : ℂ) * (((n : ℕ) + 1 : ℂ) ^ ((j : ℕ) + 1))))
  have he_conj : ∀ n : Fin N,
      starRingEnd ℂ (e n) =
        Complex.exp
          (-(2 * Real.pi * Complex.I *
            (∑ j : Fin k, (α j : ℂ) * (((n : ℕ) + 1 : ℂ) ^ ((j : ℕ) + 1))))) := by
    intro n
    simp only [e, ← Complex.exp_conj]
    congr 1
    simp [map_mul, map_sum, map_pow, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hnorm :
      ((‖weylExponentialSum k N α‖ ^ (2 * s) : ℝ) : ℂ) =
        (weylExponentialSum k N α) ^ s * (starRingEnd ℂ (weylExponentialSum k N α)) ^ s := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow]
  rw [hnorm]
  have h1 :
      (weylExponentialSum k N α) ^ s = ∑ x : Fin s → Fin N, ∏ i : Fin s, e (x i) := by
    rw [weylExponentialSum_def, Fintype.sum_pow]
  have h2 :
      (starRingEnd ℂ (weylExponentialSum k N α)) ^ s =
        ∑ y : Fin s → Fin N, ∏ i : Fin s, starRingEnd ℂ (e (y i)) := by
    rw [weylExponentialSum_def, map_sum, Fintype.sum_pow]
  rw [h1, h2, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [he_conj, e, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ)]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring_nf
  simp only [Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Exact Parseval / mean-value identity** for the degree-`k` Weyl exponential sum: the
`2s`-th moment over the unit cube `[0, 1]^k` equals the Vinogradov solution count `J_{s, k}(N)`. -/
theorem integral_norm_weylExponentialSum_pow_eq_vinogradovCount (s k N : ℕ) :
    ∫ α in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
      ‖weylExponentialSum k N α‖ ^ (2 * s) = (vinogradovCount s k N : ℝ) := by
  apply Complex.ofReal_injective
  let S : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  rw [← integral_complex_ofReal]
  simp_rw [norm_weylExponentialSum_pow_eq_sum_prod]
  rw [integral_finsetSum]
  · simp_rw [integral_pi_Icc_prod_exp]
    rw [vinogradovCount_def, Finset.card_filter, Nat.cast_sum (R := ℝ), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hiff :
        (∀ j : Fin k,
          (((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
            ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ)) = 0) ↔
          (∀ j : Fin k,
            ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
              ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)) := by
      constructor <;> intro h j
      · exact Int.ofNat.inj (sub_eq_zero.mp (h j))
      · rw [h j, sub_self]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp
  · intro p _
    have hcont :
        Continuous (fun α : Fin k → ℝ ↦
          ∏ j : Fin k,
            Complex.exp
              (2 * Real.pi * Complex.I * (α j : ℂ) *
                (((((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
                  ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) : ℤ) : ℂ)))) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_compact hS_compact

/-- **Base case (under standard Lean axioms) `s = 1`**: for any degree `k ≥ 1`, only diagonal pairs
satisfy the
degree-`1` equation, so `J_{1, k}(N) = N`. -/
theorem vinogradovCount_one {k : ℕ} (hk : 1 ≤ k) (N : ℕ) : vinogradovCount 1 k N = N := by
  rw [vinogradovCount_def]
  have hfilter :
      (Finset.univ.filter fun p : (Fin 1 → Fin N) × (Fin 1 → Fin N) ↦
        ∀ j : Fin k,
          ∑ i : Fin 1, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
            ∑ i : Fin 1, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)) =
        Finset.univ.image (fun n : Fin N ↦ (fun _ : Fin 1 ↦ n, fun _ : Fin 1 ↦ n)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      have h0 := h ⟨0, hk⟩
      simp only [Fin.sum_univ_one, zero_add, pow_one, Nat.add_right_cancel_iff] at h0
      refine ⟨x 0, ?_⟩
      ext i
      · fin_cases i; rfl
      · fin_cases i; exact h0
    · rintro ⟨n, hxy⟩ j
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      rfl
  rw [hfilter, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact congr_fun (congr_arg Prod.fst hab) 0

/-- **Base case (under standard Lean axioms) `s = 2`**: for any degree `k ≥ 2`, matching sums and
sums of squares
forces `{x_1, x_2} = {y_1, y_2}` as multisets, giving `J_{2, k}(N) = 2 N^2 - N`. -/
theorem vinogradovCount_two {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    vinogradovCount 2 k N = 2 * N ^ 2 - N := by
  rw [vinogradovCount_def]
  let A : Finset ((Fin 2 → Fin N) × (Fin 2 → Fin N)) :=
    Finset.univ.filter fun p ↦ p.1 = p.2
  let B : Finset ((Fin 2 → Fin N) × (Fin 2 → Fin N)) :=
    Finset.univ.filter fun p ↦ p.1 0 = p.2 1 ∧ p.1 1 = p.2 0
  have hS :
      (Finset.univ.filter fun p : (Fin 2 → Fin N) × (Fin 2 → Fin N) ↦
        ∀ j : Fin k,
          ∑ i : Fin 2, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
            ∑ i : Fin 2, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)) = A ∪ B := by
    ext ⟨x, y⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h1 := h ⟨0, by omega⟩
      have h2 := h ⟨1, hk⟩
      simp only [Fin.sum_univ_two, zero_add, pow_one] at h1 h2
      have h1z :
          ((x 0 : ℕ) : ℤ) + ((x 1 : ℕ) : ℤ) = ((y 0 : ℕ) : ℤ) + ((y 1 : ℕ) : ℤ) := by
        omega
      have h2z :
          (((x 0 : ℕ) + 1 : ℤ)) ^ 2 + (((x 1 : ℕ) + 1 : ℤ)) ^ 2 =
            (((y 0 : ℕ) + 1 : ℤ)) ^ 2 + (((y 1 : ℕ) + 1 : ℤ)) ^ 2 := by
        exact_mod_cast h2
      have hprod :
          (((x 0 : ℕ) : ℤ) - ((y 0 : ℕ) : ℤ)) * (((x 0 : ℕ) : ℤ) - ((y 1 : ℕ) : ℤ)) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hprod with h00 | h01
      · left
        ext i
        fin_cases i
        · change (x 0 : ℕ) = (y 0 : ℕ); omega
        · change (x 1 : ℕ) = (y 1 : ℕ); omega
      · right
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · rintro (rfl | ⟨h0, h1⟩) j
      · rfl
      · simp only [Fin.sum_univ_two, h0, h1, add_comm]
  have hA : A.card = N ^ 2 := by
    have hAimg : A = Finset.univ.image (fun x : Fin 2 → Fin N ↦ (x, x)) := by
      ext ⟨x, y⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨x, by simp [h]⟩
      · rintro ⟨z, hz⟩
        have h1 : z = x := congr_arg Prod.fst hz
        have h2 : z = y := congr_arg Prod.snd hz
        exact h1.symm.trans h2
    rw [hAimg, Finset.card_image_of_injective _ (fun _ _ h ↦ congr_arg Prod.fst h),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hB : B.card = N ^ 2 := by
    let g : (Fin 2 → Fin N) → (Fin 2 → Fin N) × (Fin 2 → Fin N) :=
      fun x ↦ (x, ![x 1, x 0])
    have hBimg : B = Finset.univ.image g := by
      ext ⟨x, y⟩
      simp only [B, g, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨x, Prod.ext rfl ?_⟩
        ext i
        fin_cases i
        · simp [h1]
        · simp [h0]
      · rintro ⟨z, hz⟩
        have h1 : z = x := congr_arg Prod.fst hz
        have h2 : ![z 1, z 0] = y := congr_arg Prod.snd hz
        subst h1; subst h2
        simp
    rw [hBimg, Finset.card_image_of_injective _ (fun _ _ h ↦ congr_arg Prod.fst h),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hAB : (A ∩ B).card = N := by
    let d : Fin N → (Fin 2 → Fin N) × (Fin 2 → Fin N) :=
      fun n ↦ (fun _ ↦ n, fun _ ↦ n)
    have hABimg : A ∩ B = Finset.univ.image d := by
      ext ⟨x, y⟩
      simp only [A, B, d, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨rfl, h0, _⟩
        refine ⟨x 0, Prod.ext ?_ ?_⟩ <;> (ext i; fin_cases i <;> simp [h0])
      · rintro ⟨n, hn⟩
        have h1 : (fun _ : Fin 2 ↦ n) = x := congr_arg Prod.fst hn
        have h2 : (fun _ : Fin 2 ↦ n) = y := congr_arg Prod.snd hn
        subst h1; subst h2
        simp
    rw [hABimg, Finset.card_image_of_injective _ (fun _ _ h ↦ congr_fun (congr_arg Prod.fst h) 0),
      Finset.card_univ, Fintype.card_fin]
  rw [hS]
  have hunion := Finset.card_union_add_card_inter A B
  rw [hA, hB, hAB] at hunion
  omega

/-- Real-valued quadratic bound `J_{2, k}(N) ≤ 2 N^2` for `k ≥ 2`. -/
theorem vinogradovCount_two_le {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    (vinogradovCount 2 k N : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
  rw [vinogradovCount_two hk N]
  have hnat : 2 * N ^ 2 - N ≤ 2 * N ^ 2 := Nat.sub_le _ _
  exact_mod_cast hnat

/-- **Under standard Lean axioms, degree-`1` upper bound**: for any `s ≥ 1`, fixing `x` and the
last `s - 1`
coordinates of `y` uniquely determines `y_0`, so `J_{s, 1}(N) ≤ N^{2s - 1}`. -/
theorem vinogradovCount_deg_one_le {s : ℕ} (hs : 1 ≤ s) (N : ℕ) :
    vinogradovCount s 1 N ≤ N ^ (2 * s - 1) := by
  rw [vinogradovCount_def]
  let i₀ : Fin s := ⟨0, hs⟩
  let proj :
      (Fin s → Fin N) × (Fin s → Fin N) →
        (Fin s → Fin N) × ({i : Fin s // i ≠ i₀} → Fin N) :=
    fun p ↦ (p.1, fun i ↦ p.2 i.val)
  have hinj :
      Set.InjOn proj
        (Finset.univ.filter fun p : (Fin s → Fin N) × (Fin s → Fin N) ↦
          ∀ j : Fin 1,
            ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
              ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have h1 : p.1 = q.1 := by simpa [proj] using congr_arg Prod.fst hpq
    have h2 : ∀ i : Fin s, i ≠ i₀ → p.2 i = q.2 i := fun i hi ↦ by
      simpa [proj] using congr_fun (congr_arg Prod.snd hpq) ⟨i, hi⟩
    have hsum_p := hp 0
    have hsum_q := hq 0
    simp only [Fin.val_zero, zero_add, pow_one] at hsum_p hsum_q
    rw [h1] at hsum_p
    have hsum_eq :
        ∑ i : Fin s, ((p.2 i : ℕ) + 1) = ∑ i : Fin s, ((q.2 i : ℕ) + 1) :=
      hsum_p.symm.trans hsum_q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_eq
    have herase :
        ∑ i ∈ Finset.univ.erase i₀, ((p.2 i : ℕ) + 1) =
          ∑ i ∈ Finset.univ.erase i₀, ((q.2 i : ℕ) + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [h2 i (Finset.ne_of_mem_erase hi)]
    rw [herase] at hsum_eq
    have hi₀ : p.2 i₀ = q.2 i₀ := Fin.ext (by omega)
    refine Prod.ext h1 (funext fun i ↦ ?_)
    by_cases hi : i = i₀
    · exact hi ▸ hi₀
    · exact h2 i hi
  calc
    (Finset.univ.filter _).card
      ≤ (Finset.univ : Finset ((Fin s → Fin N) × ({i : Fin s // i ≠ i₀} → Fin N))).card :=
        Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = N ^ (2 * s - 1) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_unique, ← pow_add]
        congr 1
        omega

/-! ### Section 3: standard Lean axioms Lower Bounds and Sharpness Counterexamples -/

/-- **Diagonal lower bound**: the diagonal pairs `(x, x)` contribute `N^s` solutions, so
`N^s ≤ J_{s, k}(N)` for all `s, k, N`. -/
theorem pow_le_vinogradovCount (s k N : ℕ) : N ^ s ≤ vinogradovCount s k N := by
  rw [vinogradovCount_def]
  have hcard :
      (Finset.univ : Finset (Fin s → Fin N)).card ≤
        (Finset.univ.filter fun p : (Fin s → Fin N) × (Fin s → Fin N) ↦
          ∀ j : Fin k,
            ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
              ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x : Fin s → Fin N ↦ (x, x)) ?_ ?_
    · intro x _
      simp
    · intro x _ y _ h
      exact congr_arg Prod.fst h
  simpa [Fintype.card_fun, Fintype.card_fin] using hcard

/-- **Cauchy–Schwarz / major-arc lower bound**: for all `s ≥ 1`, `N ≥ 1`, and any degree `k`,
`N^{2s - k(k + 1) / 2} / s^k ≤ J_{s, k}(N)`. -/
theorem majorArc_le_vinogradovCount {s k N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) :
    (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ)) / (s : ℝ) ^ k ≤
      (vinogradovCount s k N : ℝ) := by
  let B := (j : Fin k) → Fin (s * N ^ ((j : ℕ) + 1))
  have hpos_sum :
      ∀ (x : Fin s → Fin N) (j : Fin k),
        1 ≤ ∑ i : Fin s, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) := by
    intro x j
    calc
      1 ≤ s := hs
      _ = ∑ _i : Fin s, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin s, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) :=
        Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hle_sum :
      ∀ (x : Fin s → Fin N) (j : Fin k),
        ∑ i : Fin s, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) ≤ s * N ^ ((j : ℕ) + 1) := by
    intro x j
    calc
      ∑ i : Fin s, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1)
        ≤ ∑ _i : Fin s, N ^ ((j : ℕ) + 1) :=
          Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (x i).isLt _
      _ = s * N ^ ((j : ℕ) + 1) := by simp
  let Φ : (Fin s → Fin N) → B := fun x j ↦
    ⟨(∑ i : Fin s, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1)) - 1, by
      have h1 := hpos_sum x j
      have h2 := hle_sum x j
      omega⟩
  have hΦ_eq :
      ∀ x y : Fin s → Fin N,
        Φ x = Φ y ↔
          ∀ j : Fin k,
            ∑ i : Fin s, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) =
              ∑ i : Fin s, ((y i : ℕ) + 1) ^ ((j : ℕ) + 1) := by
    intro x y
    constructor
    · intro h j
      have hj := congr_arg Fin.val (congr_fun h j)
      have hx := hpos_sum x j
      have hy := hpos_sum y j
      dsimp [Φ] at hj
      omega
    · intro h
      ext j
      simp [Φ, h j]
  let fiber : B → Finset (Fin s → Fin N) := fun b ↦ Finset.univ.filter fun x ↦ Φ x = b
  have hsum_card : ∑ b : B, (fiber b).card = N ^ s := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Φ)
      (s := (Finset.univ : Finset (Fin s → Fin N))) (t := (Finset.univ : Finset B))
      (fun x _ ↦ Finset.mem_univ (Φ x))
    simpa [fiber, Fintype.card_fun, Fintype.card_fin] using h.symm
  have hsum_sq : ∑ b : B, (fiber b).card ^ 2 = vinogradovCount s k N := by
    rw [vinogradovCount_def]
    have hdisj :
        ((Finset.univ : Finset B) : Set B).PairwiseDisjoint (fun b ↦ fiber b ×ˢ fiber b) := by
      intro b₁ _ b₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [fiber, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp₁ hp₂
      exact hne (hp₁.1.symm.trans hp₂.1)
    have hbiUnion :
        (Finset.univ : Finset B).biUnion (fun b ↦ fiber b ×ˢ fiber b) =
          Finset.univ.filter fun p : (Fin s → Fin N) × (Fin s → Fin N) ↦
            ∀ j : Fin k,
              ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
                ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) := by
      ext ⟨x, y⟩
      simp only [fiber, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_filter, ← hΦ_eq]
      constructor
      · rintro ⟨b, hx, hy⟩
        exact hx.trans hy.symm
      · intro h
        exact ⟨Φ y, h, rfl⟩
    rw [← hbiUnion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.card_product, sq]
  have hcardB : Fintype.card B = s ^ k * N ^ (vinogradovCritical k) := by
    simp only [B, Fintype.card_pi, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Finset.prod_pow_eq_pow_sum, sum_fin_add_one_eq_vinogradovCritical]
  have hcs :
      (∑ b : B, ((fiber b).card : ℝ)) ^ 2 ≤
        (Fintype.card B : ℝ) * ∑ b : B, ((fiber b).card : ℝ) ^ 2 := by
    simpa [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset B))
        (f := fun b ↦ ((fiber b).card : ℝ)))
  have hsum_card_r : ∑ b : B, ((fiber b).card : ℝ) = (N : ℝ) ^ s := by
    exact_mod_cast hsum_card
  have hsum_sq_r : ∑ b : B, ((fiber b).card : ℝ) ^ 2 = (vinogradovCount s k N : ℝ) := by
    exact_mod_cast hsum_sq
  have hcardB_r : (Fintype.card B : ℝ) = (s : ℝ) ^ k * (N : ℝ) ^ (vinogradovCritical k) := by
    exact_mod_cast hcardB
  rw [hsum_card_r, hsum_sq_r, hcardB_r] at hcs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hs
  have hden_pos : (0 : ℝ) < (s : ℝ) ^ k * (N : ℝ) ^ (vinogradovCritical k) :=
    mul_pos (pow_pos hspos k) (pow_pos hNpos _)
  have hlhs :
      (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ)) / (s : ℝ) ^ k =
        ((N : ℝ) ^ s) ^ 2 / ((s : ℝ) ^ k * (N : ℝ) ^ (vinogradovCritical k)) := by
    rw [Real.rpow_sub hNpos, show (2 * s : ℝ) = ((2 * s : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, Real.rpow_natCast, pow_mul', div_div, mul_comm ((N : ℝ) ^ _)]
  rw [hlhs, div_le_iff₀ hden_pos]
  linarith

private lemma exists_nat_rpow_gt {η : ℝ} (hη : 0 < η) (M : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ M < (N : ℝ) ^ η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max M 1 ^ η⁻¹))
  refine ⟨N, ?_, ?_⟩
  · have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast h1.le
  · have hM1 : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hlt : max M 1 ^ η⁻¹ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hM1.le _) hlt hη
    rw [← Real.rpow_mul hM1.le, inv_mul_cancel₀ hη.ne', Real.rpow_one] at hpow
    exact lt_of_le_of_lt (le_max_left M 1) hpow

private lemma not_forall_rpow_le_mul_rpow {a b : ℝ} (hab : b < a) (M : ℝ) :
    ¬∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ a ≤ M * (N : ℝ) ^ b := by
  intro hall
  obtain ⟨N, hN, hNgt⟩ := exists_nat_rpow_gt (sub_pos.mpr hab) M
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hle := hall N hN
  have hexp : (N : ℝ) ^ a = (N : ℝ) ^ (a - b) * (N : ℝ) ^ b := by
    rw [← Real.rpow_add hNpos, sub_add_cancel]
  rw [hexp] at hle
  exact not_lt_of_ge (le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hNpos b)) hNgt

private lemma mul_rpow_add_rpow_le_two_mul {N : ℕ} (hN : 1 ≤ N) {C ε a b : ℝ}
    (hC : 0 ≤ C) (hba : b ≤ a) :
    C * (N : ℝ) ^ ε * ((N : ℝ) ^ a + (N : ℝ) ^ b) ≤ 2 * C * (N : ℝ) ^ (a + ε) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hdom : (N : ℝ) ^ b ≤ (N : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le hN1 hba
  have hmul :
      C * (N : ℝ) ^ ε * ((N : ℝ) ^ a + (N : ℝ) ^ b) ≤
        C * (N : ℝ) ^ ε * ((N : ℝ) ^ a + (N : ℝ) ^ a) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl hdom)
      (mul_nonneg hC (Real.rpow_nonneg hNpos.le _))
  rw [Real.rpow_add hNpos]
  linarith

/-- **Quantitative subcritical obstruction**: whenever `ε < vinogradovCritical k - s`, no uniform
bound `J_{s, k}(N) ≤ C N^ε N^{2s - k(k+1)/2}` holds for all `N ≥ 1`. -/
theorem not_exists_vinogradovCount_le_supercritical {s k : ℕ} {ε : ℝ}
    (hε : ε < (vinogradovCritical k : ℝ) - (s : ℝ)) :
    ¬∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤
        C * (N : ℝ) ^ ε * (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ)) := by
  rintro ⟨C, hC⟩
  refine not_forall_rpow_le_mul_rpow (a := (s : ℝ))
    (b := ε + ((2 * s : ℝ) - (vinogradovCritical k : ℝ))) (by linarith) C fun N hN ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hlow : (N : ℝ) ^ (s : ℝ) ≤ (vinogradovCount s k N : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast pow_le_vinogradovCount s k N
  rw [Real.rpow_add hNpos, ← mul_assoc]
  exact hlow.trans (hC N hN)

/-- **Necessity of the diagonal term `N^s` in the subcritical regime**: for `s < k(k + 1) / 2`,
the Bourgain–Demeter–Guth upper bound fails if the diagonal term `N^s` is omitted. -/
theorem not_vinogradovCount_le_supercritical_only {s k : ℕ} (hs : s < vinogradovCritical k) :
    ¬∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤
        C * (N : ℝ) ^ ε * (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ)) := by
  intro hall
  have hgap : (1 : ℝ) ≤ (vinogradovCritical k : ℝ) - (s : ℝ) := by
    have : s + 1 ≤ vinogradovCritical k := hs
    have hcast : (s : ℝ) + 1 ≤ (vinogradovCritical k : ℝ) := by exact_mod_cast this
    linarith
  exact not_exists_vinogradovCount_le_supercritical (ε := (1 / 2 : ℝ)) (by linarith)
    (hall (1 / 2) (by norm_num))

/-- **Quantitative supercritical obstruction**: whenever `1 ≤ s` and
`ε < s - vinogradovCritical k`, no uniform bound `J_{s, k}(N) ≤ C N^ε N^s` holds for all
`N ≥ 1`. -/
theorem not_exists_vinogradovCount_le_subcritical {s k : ℕ} (hs : 1 ≤ s) {ε : ℝ}
    (hε : ε < (s : ℝ) - (vinogradovCritical k : ℝ)) :
    ¬∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤ C * (N : ℝ) ^ ε * (N : ℝ) ^ (s : ℝ) := by
  rintro ⟨C, hC⟩
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hs
  refine not_forall_rpow_le_mul_rpow (a := (2 * s : ℝ) - (vinogradovCritical k : ℝ))
    (b := ε + (s : ℝ)) (by linarith) (C * (s : ℝ) ^ k) fun N hN ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have h1 := (div_le_iff₀ (pow_pos hspos k)).mp
    ((majorArc_le_vinogradovCount (k := k) hs hN).trans (hC N hN))
  rw [Real.rpow_add hNpos]
  linarith

/-- **Necessity of the major-arc term `N^{2s - k(k + 1) / 2}` in the supercritical regime**: for
`k(k + 1) / 2 < s`, the Bourgain–Demeter–Guth upper bound fails if the supercritical term is
omitted. -/
theorem not_vinogradovCount_le_subcritical_only {s k : ℕ} (hs : vinogradovCritical k < s) :
    ¬∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤ C * (N : ℝ) ^ ε * (N : ℝ) ^ (s : ℝ) := by
  intro hall
  have hs1 : 1 ≤ s := by omega
  have hgap : (1 : ℝ) ≤ (s : ℝ) - (vinogradovCritical k : ℝ) := by
    have : vinogradovCritical k + 1 ≤ s := hs
    have hcast : (vinogradovCritical k : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast this
    linarith
  exact not_exists_vinogradovCount_le_subcritical hs1 (ε := (1 / 2 : ℝ)) (by linarith)
    (hall (1 / 2) (by norm_num))

/-- **Sharpness of the `N^ε` loss**: for every `s ≥ 1`, every degree `k`, and every `ε < 0`, the
Bourgain–Demeter–Guth upper bound fails uniformly over `N ≥ 1`. -/
theorem not_bourgainDemeterGuth_of_neg_eps {s k : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : ε < 0) :
    ¬∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤
        C * (N : ℝ) ^ ε *
          ((N : ℝ) ^ (s : ℝ) + (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ))) := by
  rintro ⟨C, hCpos, hC⟩
  by_cases hcrit : s ≤ vinogradovCritical k
  · have hcast : (s : ℝ) ≤ (vinogradovCritical k : ℝ) := by exact_mod_cast hcrit
    refine not_forall_rpow_le_mul_rpow (a := (s : ℝ)) (b := (s : ℝ) + ε) (by linarith)
      (2 * C) fun N hN ↦ ?_
    have hlow : (N : ℝ) ^ (s : ℝ) ≤ (vinogradovCount s k N : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast pow_le_vinogradovCount s k N
    exact (hlow.trans (hC N hN)).trans
      (mul_rpow_add_rpow_le_two_mul hN hCpos.le (by linarith))
  · have hcrit' : vinogradovCritical k ≤ s := Nat.le_of_not_ge hcrit
    have hcast : (vinogradovCritical k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcrit'
    have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hs
    refine not_forall_rpow_le_mul_rpow (a := (2 * s : ℝ) - (vinogradovCritical k : ℝ))
      (b := (2 * s : ℝ) - (vinogradovCritical k : ℝ) + ε) (by linarith)
      (2 * C * (s : ℝ) ^ k) fun N hN ↦ ?_
    have h1 := (div_le_iff₀ (pow_pos hspos k)).mp
      ((majorArc_le_vinogradovCount (k := k) hs hN).trans (hC N hN))
    have h2 :
        C * (N : ℝ) ^ ε *
            ((N : ℝ) ^ (s : ℝ) + (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ))) ≤
          2 * C * (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ) + ε) := by
      rw [add_comm ((N : ℝ) ^ (s : ℝ))]
      exact mul_rpow_add_rpow_le_two_mul hN hCpos.le (by linarith)
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hspos.le k))
    linarith

/-! ### Section 4: Bourgain–Demeter–Guth Theorem and Corollaries -/

private lemma vinogradovCount_critical_bound {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount (vinogradovCritical k) k N : ℝ) ≤
        C * (N : ℝ) ^ ((vinogradovCritical k : ℝ) + ε) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, zero_lt_one, fun N hN ↦ ?_⟩
    rw [vinogradovCritical_one, vinogradovCount_one le_rfl, one_mul, Nat.cast_one]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) + ε) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hε])
  have hk2 : 2 ≤ k := by omega
  obtain ⟨p, hkp', hp⟩ := Nat.exists_infinite_primes (k + 1)
  have hkp : k < p := by omega
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp1
  set q : ℕ := k * (k + 1)
  set s₀ : ℕ := vinogradovCritical k
  have hq_pos : 0 < q := Nat.mul_pos hk (Nat.succ_pos k)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hεq : 0 < ε / (q : ℝ) := by positivity
  obtain ⟨C₀, hC₀_pos, hD⟩ :=
    @padicDecouplingConst_bound p k ⟨hp.ne_zero⟩ hp hk hkp (ε / (q : ℝ)) hεq
  refine ⟨(C₀ * (p : ℝ) ^ (ε / (q : ℝ))) ^ q * (p : ℝ) ^ ((s₀ : ℝ) + ε),
    by positivity, fun N hN ↦ ?_⟩
  set m : ℕ := Nat.log p N + 1
  have hN_le_pm : N ≤ p ^ m := (Nat.lt_pow_succ_log_self hp.one_lt N).le
  have hpm_le_pN : p ^ m ≤ p * N := by
    dsimp only [m]; rw [pow_succ']
    exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p (by omega))
  have hpm_le_pN_r : (p : ℝ) ^ m ≤ (p : ℝ) * (N : ℝ) := by exact_mod_cast hpm_le_pN
  have h1 : (vinogradovCount s₀ k N : ℝ) ≤ (vinogradovCount s₀ k (p ^ m) : ℝ) := by
    exact_mod_cast vinogradovCount_mono_right hN_le_pm
  have h2 : (vinogradovCount s₀ k (p ^ m) : ℝ) ≤
      @padicDecouplingConst p k (m + 1) ⟨hp.ne_zero⟩ ^ q * ((p ^ m : ℕ) : ℝ) ^ s₀ := by
    dsimp only [s₀, q]
    rw [vinogradovCritical_def, vinogradovCount_def]
    exact @vinogradovPowerSumCount_le_padicDecoupling p k m ⟨hp.ne_zero⟩ hp hk2 hkp
  have h3 : @padicDecouplingConst p k (m + 1) ⟨hp.ne_zero⟩ ^ q ≤
      (C₀ * (p : ℝ) ^ ((ε / (q : ℝ)) * ((m + 1 : ℕ) : ℝ))) ^ q :=
    pow_le_pow_left₀ (@padicDecouplingConst_nonneg p k (m + 1) ⟨hp.ne_zero⟩) (hD (m + 1)) q
  have h4 : (C₀ * (p : ℝ) ^ ((ε / (q : ℝ)) * ((m + 1 : ℕ) : ℝ))) ^ q *
        ((p ^ m : ℕ) : ℝ) ^ s₀ =
      (C₀ * (p : ℝ) ^ (ε / (q : ℝ))) ^ q * ((p : ℝ) ^ m) ^ ((s₀ : ℝ) + ε) := by
    have hr1 : (p : ℝ) ^ ((ε / (q : ℝ)) * ((m + 1 : ℕ) : ℝ)) =
        (p : ℝ) ^ (ε / (q : ℝ)) * (p : ℝ) ^ ((ε / (q : ℝ)) * (m : ℝ)) := by
      rw [← Real.rpow_add hp0]; congr 1; push_cast; ring
    have hr2 : ((p : ℝ) ^ ((ε / (q : ℝ)) * (m : ℝ))) ^ q = ((p : ℝ) ^ m) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast (p : ℝ) m,
        ← Real.rpow_mul hp0.le]
      congr 1; field_simp [hq_ne]
    have hr3 : ((p ^ m : ℕ) : ℝ) ^ s₀ = ((p : ℝ) ^ m) ^ (s₀ : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_natCast]
    have hr4 : ((p : ℝ) ^ m) ^ ε * ((p : ℝ) ^ m) ^ (s₀ : ℝ) =
        ((p : ℝ) ^ m) ^ ((s₀ : ℝ) + ε) := by
      rw [← Real.rpow_add (pow_pos hp0 m), add_comm]
    rw [hr1, ← mul_assoc, mul_pow, hr2, hr3, mul_assoc, hr4]
  have h5 : ((p : ℝ) ^ m) ^ ((s₀ : ℝ) + ε) ≤
      (p : ℝ) ^ ((s₀ : ℝ) + ε) * (N : ℝ) ^ ((s₀ : ℝ) + ε) := by
    rw [← Real.mul_rpow hp0.le (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow (pow_nonneg hp0.le m) hpm_le_pN_r (by positivity)
  calc (vinogradovCount s₀ k N : ℝ)
      ≤ (vinogradovCount s₀ k (p ^ m) : ℝ) := h1
    _ ≤ @padicDecouplingConst p k (m + 1) ⟨hp.ne_zero⟩ ^ q *
          ((p ^ m : ℕ) : ℝ) ^ s₀ := h2
    _ ≤ (C₀ * (p : ℝ) ^ ((ε / (q : ℝ)) * ((m + 1 : ℕ) : ℝ))) ^ q *
          ((p ^ m : ℕ) : ℝ) ^ s₀ := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (C₀ * (p : ℝ) ^ (ε / (q : ℝ))) ^ q * ((p : ℝ) ^ m) ^ ((s₀ : ℝ) + ε) := h4
    _ ≤ (C₀ * (p : ℝ) ^ (ε / (q : ℝ))) ^ q *
          ((p : ℝ) ^ ((s₀ : ℝ) + ε) * (N : ℝ) ^ ((s₀ : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = (C₀ * (p : ℝ) ^ (ε / (q : ℝ))) ^ q * (p : ℝ) ^ ((s₀ : ℝ) + ε) *
          (N : ℝ) ^ ((s₀ : ℝ) + ε) := by ring

/-- **Bourgain–Demeter–Guth Vinogradov Mean Value Theorem (2016).** For every `s ≥ 1`, every
degree `k ≥ 1`, and every `ε > 0`, there exists a constant `C > 0` such that for all `N ≥ 1`,
`J_{s, k}(N) ≤ C N^ε (N^s + N^{2s - k(k + 1) / 2})`.

Reference: J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's
mean value theorem for degrees higher than three*, Ann. of Math. 184 (2016), no. 2, 633–682,
Theorem 1.1; proved here via `p`-adic nested efficient congruencing (Wooley, *Ann. of Math.* 189,
2019). -/
theorem bourgainDemeterGuth_vinogradovMeanValue {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤
        C * (N : ℝ) ^ ε *
          ((N : ℝ) ^ (s : ℝ) + (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ))) := by
  set s₀ : ℕ := vinogradovCritical k
  have hs₀_pos : 0 < s₀ := vinogradovCritical_pos hk
  have hs₀_rpos : (0 : ℝ) < (s₀ : ℝ) := Nat.cast_pos.mpr hs₀_pos
  obtain ⟨C₀, hC₀_pos, hcrit⟩ := vinogradovCount_critical_bound hk hε
  let S : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1)
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hInt_pow : ∀ (m N : ℕ),
      IntegrableOn (fun α : Fin k → ℝ ↦ ‖weylExponentialSum k N α‖ ^ (2 * m)) S
        volume :=
    fun m N ↦
      ((continuous_weylExponentialSum k N).norm.pow (2 * m)).continuousOn.integrableOn_compact
        hS_compact
  by_cases hsub : s ≤ s₀
  · set w₁ : ℝ := (s : ℝ) / (s₀ : ℝ)
    set w₂ : ℝ := ((s₀ - s : ℕ) : ℝ) / (s₀ : ℝ)
    have hw₁0 : 0 ≤ w₁ := (div_pos (Nat.cast_pos.mpr hs) hs₀_rpos).le
    have hw₂0 : 0 ≤ w₂ := by positivity
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hsub, div_self hs₀_rpos.ne']
    have hw₁_le1 : w₁ ≤ 1 := (div_le_one hs₀_rpos).mpr (by exact_mod_cast hsub)
    refine ⟨C₀ ^ w₁, Real.rpow_pos_of_pos hC₀_pos w₁, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set T : ℝ := (vinogradovCount s₀ k N : ℝ)
    have hT_pos : 0 < T := by
      have h1 : 1 ≤ N ^ s₀ := Nat.one_le_pow s₀ N (by omega)
      dsimp only [T]
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (h1.trans (pow_le_vinogradovCount s₀ k N))
    have h1_int : ∫ _α in S, (1 : ℝ) = 1 := by
      simpa [S, vinogradovCount_zero_left] using
        integral_norm_weylExponentialSum_pow_eq_vinogradovCount 0 k 1
    have hpoint : ∀ α : Fin k → ℝ,
        ‖weylExponentialSum k N α‖ ^ (2 * s) * T ^ w₂ ≤
          w₁ * ‖weylExponentialSum k N α‖ ^ (2 * s₀) + w₂ * T := by
      intro α
      have hy := Real.geom_mean_le_arith_mean2_weighted hw₁0 hw₂0
        (pow_nonneg (norm_nonneg (weylExponentialSum k N α)) (2 * s₀)) hT_pos.le hw_sum
      have hexp : (‖weylExponentialSum k N α‖ ^ (2 * s₀)) ^ w₁ =
          ‖weylExponentialSum k N α‖ ^ (2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast]
        congr 1; dsimp only [w₁]; push_cast; field_simp [hs₀_rpos.ne']
      rwa [hexp] at hy
    have hconst_int : ∫ _α in S, (w₂ * T) = w₂ * T := by
      rw [show (fun _ : Fin k → ℝ ↦ w₂ * T) = fun _ ↦ (w₂ * T) * 1 by ext; ring,
        integral_const_mul, h1_int, mul_one]
    have hmono := integral_mono ((hInt_pow s N).mul_const (T ^ w₂))
      (((hInt_pow s₀ N).const_mul w₁).add
        (continuous_const.continuousOn.integrableOn_compact hS_compact))
      hpoint
    dsimp only [Pi.add_apply] at hmono
    rw [integral_mul_const, integral_norm_weylExponentialSum_pow_eq_vinogradovCount,
      integral_add ((hInt_pow s₀ N).const_mul w₁)
        (continuous_const.continuousOn.integrableOn_compact hS_compact),
      integral_const_mul, integral_norm_weylExponentialSum_pow_eq_vinogradovCount,
      hconst_int] at hmono
    have hJ_le_Tw1 : (vinogradovCount s k N : ℝ) ≤ T ^ w₁ := by
      have hT_split : w₁ * T + w₂ * T = T ^ w₁ * T ^ w₂ := by
        rw [← add_mul, hw_sum, one_mul, ← Real.rpow_add hT_pos, hw_sum, Real.rpow_one]
      rw [hT_split] at hmono
      exact le_of_mul_le_mul_right hmono (Real.rpow_pos_of_pos hT_pos w₂)
    have hexp_le : ((s₀ : ℝ) + ε) * w₁ ≤ (s : ℝ) + ε := by
      have h1 : ((s₀ : ℝ) + ε) * w₁ = (s : ℝ) + ε * w₁ := by
        dsimp only [w₁]; field_simp [hs₀_rpos.ne']
      have h2 : ε * w₁ ≤ ε := mul_le_of_le_one_right hε.le hw₁_le1
      linarith only [h1, h2]
    calc (vinogradovCount s k N : ℝ)
        ≤ T ^ w₁ := hJ_le_Tw1
      _ ≤ (C₀ * (N : ℝ) ^ ((s₀ : ℝ) + ε)) ^ w₁ :=
          Real.rpow_le_rpow hT_pos.le (hcrit N hN) hw₁0
      _ = C₀ ^ w₁ * (N : ℝ) ^ (((s₀ : ℝ) + ε) * w₁) := by
          rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hN_pos.le _),
            ← Real.rpow_mul hN_pos.le]
      _ ≤ C₀ ^ w₁ * (N : ℝ) ^ ((s : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 hexp_le)
            (Real.rpow_nonneg hC₀_pos.le _)
      _ = C₀ ^ w₁ * (N : ℝ) ^ ε * (N : ℝ) ^ (s : ℝ) := by
          rw [Real.rpow_add hN_pos]; ring
      _ ≤ C₀ ^ w₁ * (N : ℝ) ^ ε *
            ((N : ℝ) ^ (s : ℝ) + (N : ℝ) ^ ((2 * s : ℝ) - (s₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (Real.rpow_nonneg hN_pos.le _))
            (by positivity)
  · have hsup : s₀ ≤ s := by omega
    refine ⟨C₀, hC₀_pos, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpoint : ∀ α : Fin k → ℝ,
        ‖weylExponentialSum k N α‖ ^ (2 * s) ≤
          (N : ℝ) ^ (2 * (s - s₀)) * ‖weylExponentialSum k N α‖ ^ (2 * s₀) := by
      intro α
      have hsplit : 2 * s = 2 * (s - s₀) + 2 * s₀ := by omega
      rw [hsplit, pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_weylExponentialSum_le k N α) _)
        (pow_nonneg (norm_nonneg _) _)
    have hmono := integral_mono (hInt_pow s N)
      ((hInt_pow s₀ N).const_mul ((N : ℝ) ^ (2 * (s - s₀)))) hpoint
    rw [integral_const_mul, integral_norm_weylExponentialSum_pow_eq_vinogradovCount,
      integral_norm_weylExponentialSum_pow_eq_vinogradovCount] at hmono
    calc (vinogradovCount s k N : ℝ)
        ≤ (N : ℝ) ^ (2 * (s - s₀)) * (vinogradovCount s₀ k N : ℝ) := hmono
      _ ≤ (N : ℝ) ^ (2 * (s - s₀)) * (C₀ * (N : ℝ) ^ ((s₀ : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_left (hcrit N hN) (pow_nonneg hN_pos.le _)
      _ = C₀ * (N : ℝ) ^ ε * (N : ℝ) ^ ((2 * s : ℝ) - (s₀ : ℝ)) := by
          rw [← Real.rpow_natCast (N : ℝ) (2 * (s - s₀)),
            show (N : ℝ) ^ ((2 * (s - s₀) : ℕ) : ℝ) *
                (C₀ * (N : ℝ) ^ ((s₀ : ℝ) + ε)) =
              C₀ * ((N : ℝ) ^ ((2 * (s - s₀) : ℕ) : ℝ) *
                (N : ℝ) ^ ((s₀ : ℝ) + ε)) by ring,
            ← Real.rpow_add hN_pos, mul_assoc, ← Real.rpow_add hN_pos]
          congr 2
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hsup]; ring
      _ ≤ C₀ * (N : ℝ) ^ ε *
            ((N : ℝ) ^ (s : ℝ) + (N : ℝ) ^ ((2 * s : ℝ) - (s₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (Real.rpow_nonneg hN_pos.le _))
            (by positivity)

/-- **Subcritical Bourgain–Demeter–Guth estimate**: for `1 ≤ s ≤ k(k + 1) / 2` and `ε > 0`,
the diagonal term dominates and `J_{s, k}(N) ≤ C N^{s + ε}` for all `N ≥ 1`. -/
theorem bourgainDemeterGuth_vinogradovMeanValue_subcritical {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hcrit : s ≤ vinogradovCritical k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤ C * (N : ℝ) ^ ((s : ℝ) + ε) := by
  obtain ⟨C, hCpos, hC⟩ := bourgainDemeterGuth_vinogradovMeanValue hs hk hε
  have hcast : (s : ℝ) ≤ (vinogradovCritical k : ℝ) := by exact_mod_cast hcrit
  refine ⟨2 * C, by linarith, fun N hN ↦ ?_⟩
  exact (hC N hN).trans (mul_rpow_add_rpow_le_two_mul hN hCpos.le (by linarith))

/-- **Critical Bourgain–Demeter–Guth estimate**: at `s = k(k + 1) / 2` for `k ≥ 1` and `ε > 0`,
`J_{k(k + 1) / 2, k}(N) ≤ C N^{k(k + 1) / 2 + ε}` for all `N ≥ 1`. -/
theorem bourgainDemeterGuth_vinogradovMeanValue_critical {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount (vinogradovCritical k) k N : ℝ) ≤
        C * (N : ℝ) ^ ((vinogradovCritical k : ℝ) + ε) :=
  bourgainDemeterGuth_vinogradovMeanValue_subcritical (vinogradovCritical_pos hk) hk le_rfl hε

/-- **Supercritical Bourgain–Demeter–Guth estimate**: for `k ≥ 1`, `s ≥ k(k + 1) / 2`, and
`ε > 0`, the major-arc term dominates and `J_{s, k}(N) ≤ C N^{2s - k(k + 1) / 2 + ε}` for all
`N ≥ 1`. -/
theorem bourgainDemeterGuth_vinogradovMeanValue_supercritical {s k : ℕ} (hk : 1 ≤ k)
    (hcrit : vinogradovCritical k ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount s k N : ℝ) ≤
        C * (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ) + ε) := by
  have hs : 1 ≤ s := le_trans (vinogradovCritical_pos hk) hcrit
  obtain ⟨C, hCpos, hC⟩ := bourgainDemeterGuth_vinogradovMeanValue hs hk hε
  have hcast : (vinogradovCritical k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hcrit
  refine ⟨2 * C, by linarith, fun N hN ↦ ?_⟩
  have h1 := hC N hN
  rw [add_comm ((N : ℝ) ^ (s : ℝ))] at h1
  exact h1.trans (mul_rpow_add_rpow_le_two_mul hN hCpos.le (by linarith))

/-- **Analytic Weyl exponential sum mean-value bound**: the `L^{2s}` moment of the degree-`k`
Weyl exponential sum over `[0, 1]^k` satisfies the sharp Bourgain–Demeter–Guth estimate. -/
theorem bourgainDemeterGuth_weylExponentialSum_meanValue {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ α in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
        ‖weylExponentialSum k N α‖ ^ (2 * s) ≤
        C * (N : ℝ) ^ ε *
          ((N : ℝ) ^ (s : ℝ) + (N : ℝ) ^ ((2 * s : ℝ) - (vinogradovCritical k : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := bourgainDemeterGuth_vinogradovMeanValue hs hk hε
  refine ⟨C, hCpos, fun N hN ↦ ?_⟩
  rw [integral_norm_weylExponentialSum_pow_eq_vinogradovCount]
  exact hC N hN

/-- **Critical `L^{k(k + 1)}` Weyl exponential sum bound**: for every `k ≥ 1` and `ε > 0`, the
`k(k + 1)`-th moment of `weylExponentialSum k N` over `[0, 1]^k` is `O_{k, ε}(N^{k(k+1)/2 + ε})`. -/
theorem bourgainDemeterGuth_weylExponentialSum_critical {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ α in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1),
        ‖weylExponentialSum k N α‖ ^ (k * (k + 1)) ≤
        C * (N : ℝ) ^ ((vinogradovCritical k : ℝ) + ε) := by
  obtain ⟨C, hCpos, hC⟩ := bourgainDemeterGuth_vinogradovMeanValue_critical hk hε
  refine ⟨C, hCpos, fun N hN ↦ ?_⟩
  rw [← two_mul_vinogradovCritical k, integral_norm_weylExponentialSum_pow_eq_vinogradovCount]
  exact hC N hN

/-- **Quadratic critical Vinogradov estimate (`k = 2, s = 3`)**: for every `ε > 0`,
`J_{3, 2}(N) ≤ C N^{3 + ε}` for all `N ≥ 1`. -/
theorem bourgainDemeterGuth_vinogradov_quadratic_critical {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount 3 2 N : ℝ) ≤ C * (N : ℝ) ^ (3 + ε) := by
  simpa using bourgainDemeterGuth_vinogradovMeanValue_critical (k := 2) (by decide) hε

/-- **Cubic critical Vinogradov estimate (`k = 3, s = 6`)**: for every `ε > 0`,
`J_{6, 3}(N) ≤ C N^{6 + ε}` for all `N ≥ 1`. -/
theorem bourgainDemeterGuth_vinogradov_cubic_critical {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount 6 3 N : ℝ) ≤ C * (N : ℝ) ^ (6 + ε) := by
  simpa using bourgainDemeterGuth_vinogradovMeanValue_critical (k := 3) (by decide) hε

/-- **Quartic critical Vinogradov estimate (`k = 4, s = 10`)**: for every `ε > 0`,
`J_{10, 4}(N) ≤ C N^{10 + ε}` for all `N ≥ 1`. -/
theorem bourgainDemeterGuth_vinogradov_quartic_critical {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (vinogradovCount 10 4 N : ℝ) ≤ C * (N : ℝ) ^ (10 + ε) := by
  simpa using bourgainDemeterGuth_vinogradovMeanValue_critical (k := 4) (by decide) hε

end MeasureTheory
