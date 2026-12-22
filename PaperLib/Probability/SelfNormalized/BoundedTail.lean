module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.SelfNormalized.TruncatedScale

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Exponentially Tilted Second-Moment Bounds and Bounded-Increment Completion

Reusable concentration, completion, and exponential-tilting infrastructure for independent bounded
real random variables:

1. **Exponentially tilted second-moment bounds** for independent centered bounded sums:
   `ProbabilityTheory.integral_exp_sum_bounded_le`,
   `ProbabilityTheory.integral_sq_mul_exp_sum_bounded_le`, and
   `ProbabilityTheory.measureReal_sum_ge_bounded_le_tilted`.
2. **Completion inequality** comparing the maximum of nonempty partial sums with the terminal sum:
   `ProbabilityTheory.bounded_completion_bound`.
3. **Exponentially tilted product measures and Berry–Esseen interval bounds** supporting
   Cramér and quadratic tilting in `BoundedMaximal.lean`.

## Main declarations

- `ProbabilityTheory.integral_exp_sum_bounded_le`
- `ProbabilityTheory.integral_sq_mul_exp_sum_bounded_le`
- `ProbabilityTheory.measureReal_sum_ge_bounded_le_tilted`
- `ProbabilityTheory.bounded_completion_bound`
-/

@[expose] public section

open Finset Filter MeasureTheory Set PaperLib.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Elementary exponential and Gaussian-tail helpers -/

section ElemBounds

private lemma exp_le_one_add_add_e_mul_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + Real.exp 1 * u ^ 2 := by
  have h := Real.exp_bound hu (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, zero_add, pow_one, Nat.cast_ofNat, sq_abs] at h
  have habs := (abs_le.mp h).2
  have he : (3 / 4 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h34 : ((Nat.succ 2 : ℕ) : ℝ) / ((Nat.succ 1 * 1 : ℕ) * 2) = 3 / 4 := by norm_num
  rw [h34] at habs
  nlinarith [sq_nonneg u]

private lemma abs_mul_exp_sub_le {u : ℝ} (hu : |u| ≤ 1) :
    |u * Real.exp u - u| ≤ Real.exp 1 * u ^ 2 := by
  have h := Real.exp_bound hu (n := 1) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, zero_add, pow_one] at h
  have h2 : ((Nat.succ 1 : ℕ) : ℝ) / ((Nat.succ 0 * 1 : ℕ) * 1) = 2 := by norm_num
  rw [h2] at h
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [show u * Real.exp u - u = u * (Real.exp u - 1) by ring, abs_mul]
  calc |u| * |Real.exp u - 1| ≤ |u| * (|u| * 2) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg u)
    _ = 2 * u ^ 2 := by rw [← sq_abs u]; ring
    _ ≤ Real.exp 1 * u ^ 2 := mul_le_mul_of_nonneg_right h2e (sq_nonneg u)

end ElemBounds

/-! ### 1. Exponentially tilted second-moment bounds for bounded independent sums -/

section TiltedSecondMoment

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma bounded_mgf_single_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hmeas : AEMeasurable Z P) (hmean : ∫ ω, Z ω ∂P = 0)
    {M : ℝ} (hM : 0 < M) (hbd : ∀ ω, |Z ω| ≤ M) {s : ℝ} (hs : 0 ≤ s) (hsM : s * M ≤ 1) :
    ∫ ω, Real.exp (s * Z ω) ∂P ≤ Real.exp (Real.exp 1 * s ^ 2 * ∫ ω, Z ω ^ 2 ∂P) := by
  have hs_inv : s ≤ 1 / M := (le_div_iff₀ hM).mpr hsM
  have hsZ : ∀ ω, |s * Z ω| ≤ 1 := fun ω ↦ by
    rw [abs_mul, abs_of_nonneg hs]
    calc s * |Z ω| ≤ (1 / M) * |Z ω| := mul_le_mul_of_nonneg_right hs_inv (abs_nonneg _)
      _ = |Z ω| / M := by ring
      _ ≤ 1 := (div_le_one hM).mpr (hbd ω)
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hmeas.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbd ω)
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P :=
    Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd ω) 2)
  have hexp_int : Integrable (fun ω ↦ Real.exp (s * Z ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp_aemeasurable (hmeas.const_mul s)).aestronglyMeasurable
      (Real.exp 1) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (abs_le.mp (hsZ ω)).2)
  have hmono : ∫ ω, Real.exp (s * Z ω) ∂P ≤
      ∫ ω, ((1 : ℝ) + s * Z ω + Real.exp 1 * s ^ 2 * Z ω ^ 2) ∂P := by
    refine integral_mono hexp_int
      (((integrable_const (1 : ℝ)).add (hZ_int.const_mul s)).add (hZ2_int.const_mul _)) fun ω ↦ ?_
    linarith [exp_le_one_add_add_e_mul_sq (hsZ ω),
      show Real.exp 1 * (s * Z ω) ^ 2 = Real.exp 1 * s ^ 2 * Z ω ^ 2 by ring]
  have hrhs : ∫ ω, ((1 : ℝ) + s * Z ω + Real.exp 1 * s ^ 2 * Z ω ^ 2) ∂P =
      1 + Real.exp 1 * s ^ 2 * ∫ ω, Z ω ^ 2 ∂P := by
    have h12 : Integrable (fun ω ↦ (1 : ℝ) + s * Z ω) P :=
      (integrable_const (1 : ℝ)).add (hZ_int.const_mul s)
    rw [integral_add h12 (hZ2_int.const_mul _),
      integral_add (integrable_const (1 : ℝ)) (hZ_int.const_mul s), integral_const, probReal_univ,
      one_smul, integral_const_mul, hmean, mul_zero, add_zero, integral_const_mul]
  rw [hrhs] at hmono
  exact hmono.trans (by
    have := Real.add_one_le_exp (Real.exp 1 * s ^ 2 * ∫ ω, Z ω ^ 2 ∂P)
    linarith)

/-- Moment generating function bound for independent centered bounded random variables:
if `Z : Fin m → Ω → ℝ` are mutually independent, centered (`∫ Z i = 0`), bounded by `|Z i| ≤ M`
with `0 < M`, and `0 ≤ s` satisfies `s * M ≤ 1`, then with `v = ∑ i, ∫ Z i ^ 2 ∂P`,
`∫ ω, exp (s * ∑ i, Z i ω) ∂P ≤ exp (e * s ^ 2 * v)`. -/
theorem integral_exp_sum_bounded_le {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {Z : Fin m → Ω → ℝ} (hind : iIndepFun Z P)
    (hmeas : ∀ i, AEMeasurable (Z i) P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {M : ℝ} (hM : 0 < M) (hbd : ∀ i ω, |Z i ω| ≤ M) {s : ℝ} (hs : 0 ≤ s) (hsM : s * M ≤ 1) :
    ∫ ω, Real.exp (s * ∑ i, Z i ω) ∂P ≤
      Real.exp (Real.exp 1 * s ^ 2 * ∑ i, ∫ ω, Z i ω ^ 2 ∂P) := by
  have hprod_eq : (fun ω ↦ Real.exp (s * ∑ i, Z i ω)) =
      fun ω ↦ ∏ i : Fin m, (fun x : ℝ ↦ Real.exp (s * x)) (Z i ω) := by
    ext ω; rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod_eq, hind.integral_fun_prod_comp (f := fun _ x ↦ Real.exp (s * x)) hmeas
    (fun _ ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)]
  calc ∏ i : Fin m, ∫ ω, Real.exp (s * Z i ω) ∂P
      ≤ ∏ i : Fin m, Real.exp (Real.exp 1 * s ^ 2 * ∫ ω, Z i ω ^ 2 ∂P) :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
          (fun i _ ↦ bounded_mgf_single_le (hmeas i) (hmean i) hM (hbd i) hs hsM)
    _ = Real.exp (∑ i : Fin m, Real.exp 1 * s ^ 2 * ∫ ω, Z i ω ^ 2 ∂P) := (Real.exp_sum _ _).symm
    _ = Real.exp (Real.exp 1 * s ^ 2 * ∑ i : Fin m, ∫ ω, Z i ω ^ 2 ∂P) := by
        rw [← Finset.mul_sum]

private lemma abs_integral_mul_exp_bounded_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hmeas : AEMeasurable Z P) (hmean : ∫ ω, Z ω ∂P = 0)
    {M : ℝ} (hM : 0 < M) (hbd : ∀ ω, |Z ω| ≤ M) {s : ℝ} (hs : 0 ≤ s) (hsM : s * M ≤ 1) :
    |∫ ω, Z ω * Real.exp (s * Z ω) ∂P| ≤ Real.exp 2 * s * ∫ ω, Z ω ^ 2 ∂P := by
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hmeas.aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbd ω)
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P :=
    Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd ω) 2)
  have hf_int : Integrable (fun ω ↦ Z ω * Real.exp (s * Z ω)) P :=
    Integrable.of_bound
      (hmeas.mul (Real.continuous_exp.measurable.comp_aemeasurable
        (hmeas.const_mul s))).aestronglyMeasurable
      (M * Real.exp 1) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |s * Z ω| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hs]
          exact (mul_le_mul_of_nonneg_left (hbd ω) hs).trans hsM
        exact mul_le_mul (hbd ω) (Real.exp_le_exp.mpr (abs_le.mp h1).2)
          (Real.exp_nonneg _) hM.le)
  have hsub : ∫ ω, Z ω * Real.exp (s * Z ω) ∂P = ∫ ω, (Z ω * Real.exp (s * Z ω) - Z ω) ∂P := by
    rw [integral_sub hf_int hZ_int, hmean, sub_zero]
  rw [hsub]
  calc |∫ ω, (Z ω * Real.exp (s * Z ω) - Z ω) ∂P|
      ≤ ∫ ω, |Z ω * Real.exp (s * Z ω) - Z ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, Real.exp 1 * s * Z ω ^ 2 ∂P := by
        refine integral_mono (hf_int.sub hZ_int).abs (hZ2_int.const_mul _) fun ω ↦ ?_
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · simp
        · have h1 : |s * Z ω| ≤ 1 := by
            rw [abs_mul, abs_of_pos hs_pos]
            exact (mul_le_mul_of_nonneg_left (hbd ω) hs_pos.le).trans hsM
          have hmul := abs_mul_exp_sub_le h1
          rw [show s * Z ω * Real.exp (s * Z ω) - s * Z ω =
              s * (Z ω * Real.exp (s * Z ω) - Z ω) by ring, abs_mul, abs_of_pos hs_pos] at hmul
          exact ((le_div_iff₀' hs_pos).mpr hmul).trans_eq (by field_simp [hs_pos.ne'])
    _ = Real.exp 1 * s * ∫ ω, Z ω ^ 2 ∂P := integral_const_mul _ _
    _ ≤ Real.exp 2 * s * ∫ ω, Z ω ^ 2 ∂P :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hs)
          (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Exponentially tilted second-moment bound for independent centered bounded random variables:
with `v = ∑ i, ∫ Z i ^ 2 ∂P` and `0 ≤ s`, `s * M ≤ 1`,
`∫ (∑ i, Z i) ^ 2 * exp (s * ∑ i, Z i) ≤ (e^2 * v + e^4 * s^2 * v^2) * exp (e * s^2 * v)`. -/
theorem integral_sq_mul_exp_sum_bounded_le {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {Z : Fin m → Ω → ℝ} (hind : iIndepFun Z P)
    (hmeas : ∀ i, AEMeasurable (Z i) P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {M : ℝ} (hM : 0 < M) (hbd : ∀ i ω, |Z i ω| ≤ M) {s : ℝ} (hs : 0 ≤ s) (hsM : s * M ≤ 1) :
    let v := ∑ i, ∫ ω, Z i ω ^ 2 ∂P
    ∫ ω, (∑ i, Z i ω) ^ 2 * Real.exp (s * ∑ i, Z i ω) ∂P ≤
      (Real.exp 2 * v + Real.exp 4 * s ^ 2 * v ^ 2) * Real.exp (Real.exp 1 * s ^ 2 * v) := by
  intro v
  have hprod_le : ∀ S : Finset (Fin m),
      ∏ k ∈ S, ∫ ω, Real.exp (s * Z k ω) ∂P ≤ Real.exp (Real.exp 1 * s ^ 2 * v) := fun S ↦
    calc ∏ k ∈ S, ∫ ω, Real.exp (s * Z k ω) ∂P
        ≤ ∏ k ∈ S, Real.exp (Real.exp 1 * s ^ 2 * ∫ ω, Z k ω ^ 2 ∂P) :=
          Finset.prod_le_prod₀
            (fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
            (fun k _ ↦ bounded_mgf_single_le (hmeas k) (hmean k) hM (hbd k) hs hsM)
      _ = Real.exp (∑ k ∈ S, Real.exp 1 * s ^ 2 * ∫ ω, Z k ω ^ 2 ∂P) := (Real.exp_sum _ _).symm
      _ = Real.exp (Real.exp 1 * s ^ 2 * ∑ k ∈ S, ∫ ω, Z k ω ^ 2 ∂P) := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (Real.exp 1 * s ^ 2 * v) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (by positivity))
  have hterm_int : ∀ i j : Fin m,
      Integrable (fun ω ↦ Z i ω * Z j ω * Real.exp (s * ∑ k, Z k ω)) P := fun i j ↦ by
    refine Integrable.of_bound
      (((hmeas i).mul (hmeas j)).mul (Real.continuous_exp.measurable.comp_aemeasurable
        ((Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeas k).const_mul s))).aestronglyMeasurable
      (M ^ 2 * Real.exp (m : ℝ)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsum_le : s * ∑ k : Fin m, Z k ω ≤ (m : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ k : Fin m, s * Z k ω ≤ ∑ _k : Fin m, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ (abs_le.mp <| by
              rw [abs_mul, abs_of_nonneg hs]
              exact (mul_le_mul_of_nonneg_left (hbd k ω) hs).trans hsM).2
        _ = (m : ℝ) := by simp
    exact mul_le_mul (by nlinarith [hbd i ω, hbd j ω, abs_nonneg (Z i ω), abs_nonneg (Z j ω)])
      (Real.exp_le_exp.mpr hsum_le) (Real.exp_nonneg _) (sq_nonneg M)
  have hexpand : ∫ ω, (∑ i, Z i ω) ^ 2 * Real.exp (s * ∑ k, Z k ω) ∂P =
      ∑ i : Fin m, ∑ j : Fin m, ∫ ω, Z i ω * Z j ω * Real.exp (s * ∑ k, Z k ω) ∂P := by
    have hfun : (fun ω ↦ (∑ i, Z i ω) ^ 2 * Real.exp (s * ∑ k, Z k ω)) =
        fun ω ↦ ∑ i : Fin m, ∑ j : Fin m, Z i ω * Z j ω * Real.exp (s * ∑ k, Z k ω) := by
      ext ω; rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    rw [hfun, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hterm_int i j
  have hdiag : ∀ i : Fin m,
      ∫ ω, Z i ω * Z i ω * Real.exp (s * ∑ k, Z k ω) ∂P ≤
        Real.exp 2 * (∫ ω, Z i ω ^ 2 ∂P) * Real.exp (Real.exp 1 * s ^ 2 * v) := by
    intro i
    let f : Fin m → ℝ → ℝ := fun k x ↦ if k = i then x ^ 2 * Real.exp (s * x) else Real.exp (s * x)
    have hf_eq : (fun ω ↦ Z i ω * Z i ω * Real.exp (s * ∑ k, Z k ω)) =
        fun ω ↦ ∏ k : Fin m, f k (Z k ω) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hpo : ∏ k ∈ Finset.univ.erase i, f k (Z k ω) =
          ∏ k ∈ Finset.univ.erase i, Real.exp (s * Z k ω) :=
        Finset.prod_congr rfl fun k hk ↦ by simp only [f, Finset.ne_of_mem_erase hk, ↓reduceIte]
      rw [hpo]; simp only [f, ↓reduceIte]; ring
    rw [hf_eq, hind.integral_fun_prod_comp hmeas fun k ↦ by
      by_cases hk : k = i
      · simp only [f, hk, ↓reduceIte]
        exact ((continuous_pow 2).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable
      · simp only [f, hk, ↓reduceIte]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hpo : ∏ k ∈ Finset.univ.erase i, ∫ ω, f k (Z k ω) ∂P =
        ∏ k ∈ Finset.univ.erase i, ∫ ω, Real.exp (s * Z k ω) ∂P :=
      Finset.prod_congr rfl fun k hk ↦ by simp only [f, Finset.ne_of_mem_erase hk, ↓reduceIte]
    rw [hpo]; simp only [f, ↓reduceIte]
    have hZi2_int : Integrable (fun ω ↦ Z i ω ^ 2) P :=
      Integrable.of_bound ((hmeas i).pow_const 2).aestronglyMeasurable (M ^ 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd i ω) 2)
    have hfi_le : ∫ ω, Z i ω ^ 2 * Real.exp (s * Z i ω) ∂P ≤
        Real.exp 2 * ∫ ω, Z i ω ^ 2 ∂P := by
      have hfi_int : Integrable (fun ω ↦ Z i ω ^ 2 * Real.exp (s * Z i ω)) P := by
        refine Integrable.mono' (hZi2_int.const_mul (Real.exp 1))
          (((hmeas i).pow_const 2).mul (Real.continuous_exp.measurable.comp_aemeasurable
            ((hmeas i).const_mul s))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
        have h1 : |s * Z i ω| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hs]
          exact (mul_le_mul_of_nonneg_left (hbd i ω) hs).trans hsM
        linarith [mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (abs_le.mp h1).2) (sq_nonneg (Z i ω))]
      have h1 : ∫ ω, Z i ω ^ 2 * Real.exp (s * Z i ω) ∂P ≤
          ∫ ω, Real.exp 1 * Z i ω ^ 2 ∂P :=
        integral_mono hfi_int (hZi2_int.const_mul _) fun ω ↦ by
          have h1 : |s * Z i ω| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hs]
            exact (mul_le_mul_of_nonneg_left (hbd i ω) hs).trans hsM
          linarith [mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (abs_le.mp h1).2) (sq_nonneg (Z i ω))]
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num))
        (integral_nonneg fun _ ↦ sq_nonneg _))
    exact mul_le_mul hfi_le (hprod_le (Finset.univ.erase i))
      (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)
      (mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hoff : ∀ i j : Fin m, i ≠ j →
      ∫ ω, Z i ω * Z j ω * Real.exp (s * ∑ k, Z k ω) ∂P ≤
        Real.exp 4 * s ^ 2 * (∫ ω, Z i ω ^ 2 ∂P) * (∫ ω, Z j ω ^ 2 ∂P) *
          Real.exp (Real.exp 1 * s ^ 2 * v) := by
    intro i j hij
    let f : Fin m → ℝ → ℝ := fun k x ↦
      if k = i ∨ k = j then x * Real.exp (s * x) else Real.exp (s * x)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hf_eq : (fun ω ↦ Z i ω * Z j ω * Real.exp (s * ∑ k, Z k ω)) =
        fun ω ↦ ∏ k : Fin m, f k (Z k ω) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ hj_mem]
      have hpo : ∏ k ∈ (Finset.univ.erase i).erase j, f k (Z k ω) =
          ∏ k ∈ (Finset.univ.erase i).erase j, Real.exp (s * Z k ω) :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp only [f, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk),
            Finset.ne_of_mem_erase hk, or_self, ↓reduceIte]
      rw [hpo]; simp only [f, true_or, or_true, ↓reduceIte]; ring
    rw [hf_eq, hind.integral_fun_prod_comp hmeas fun k ↦ by
      by_cases hk : k = i ∨ k = j
      · simp only [f, hk, ↓reduceIte]
        exact (continuous_id.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable
      · simp only [f, hk, ↓reduceIte]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj_mem]
    have hpo : ∏ k ∈ (Finset.univ.erase i).erase j, ∫ ω, f k (Z k ω) ∂P =
        ∏ k ∈ (Finset.univ.erase i).erase j, ∫ ω, Real.exp (s * Z k ω) ∂P :=
      Finset.prod_congr rfl fun k hk ↦ by
        simp only [f, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk),
          Finset.ne_of_mem_erase hk, or_self, ↓reduceIte]
    rw [hpo]; simp only [f, true_or, or_true, ↓reduceIte]
    have hprod_ij : (∫ ω, Z i ω * Real.exp (s * Z i ω) ∂P) *
        (∫ ω, Z j ω * Real.exp (s * Z j ω) ∂P) ≤
        Real.exp 4 * s ^ 2 * (∫ ω, Z i ω ^ 2 ∂P) * (∫ ω, Z j ω ^ 2 ∂P) := by
      have habs := mul_le_mul
        (abs_integral_mul_exp_bounded_le (hmeas i) (hmean i) hM (hbd i) hs hsM)
        (abs_integral_mul_exp_bounded_le (hmeas j) (hmean j) hM (hbd j) hs hsM)
        (abs_nonneg _)
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) hs) (integral_nonneg fun _ ↦ sq_nonneg _))
      have he4 : Real.exp 2 * Real.exp 2 = Real.exp 4 := by rw [← Real.exp_add]; norm_num
      calc (∫ ω, Z i ω * Real.exp (s * Z i ω) ∂P) * (∫ ω, Z j ω * Real.exp (s * Z j ω) ∂P)
          ≤ |(∫ ω, Z i ω * Real.exp (s * Z i ω) ∂P) * (∫ ω, Z j ω * Real.exp (s * Z j ω) ∂P)| :=
            le_abs_self _
        _ = |∫ ω, Z i ω * Real.exp (s * Z i ω) ∂P| * |∫ ω, Z j ω * Real.exp (s * Z j ω) ∂P| :=
            abs_mul _ _
        _ ≤ (Real.exp 2 * s * ∫ ω, Z i ω ^ 2 ∂P) * (Real.exp 2 * s * ∫ ω, Z j ω ^ 2 ∂P) := habs
        _ = Real.exp 4 * s ^ 2 * (∫ ω, Z i ω ^ 2 ∂P) * (∫ ω, Z j ω ^ 2 ∂P) := by rw [← he4]; ring
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hprod_ij
      (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hprod_le _)
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
          (integral_nonneg fun _ ↦ sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)))
  rw [hexpand]
  have hsum_bd : ∑ i : Fin m, ∑ j : Fin m, ∫ ω, Z i ω * Z j ω * Real.exp (s * ∑ k, Z k ω) ∂P ≤
      ∑ i : Fin m, ∑ j : Fin m,
        ((if i = j then Real.exp 2 * (∫ ω, Z i ω ^ 2 ∂P) else 0) +
          Real.exp 4 * s ^ 2 * (∫ ω, Z i ω ^ 2 ∂P) * (∫ ω, Z j ω ^ 2 ∂P)) *
          Real.exp (Real.exp 1 * s ^ 2 * v) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hnn : 0 ≤ Real.exp 4 * s ^ 2 * (∫ ω, Z i ω ^ 2 ∂P) * (∫ ω, Z i ω ^ 2 ∂P) *
          Real.exp (Real.exp 1 * s ^ 2 * v) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
          (integral_nonneg fun _ ↦ sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _))
          (Real.exp_nonneg _)
      linarith [hdiag i]
    · simp only [hij, ↓reduceIte, zero_add]; exact hoff i j hij
  refine hsum_bd.trans_eq ?_
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin m, ∑ j : Fin m,
      (if i = j then Real.exp 2 * (∫ ω, Z i ω ^ 2 ∂P) else 0) *
        Real.exp (Real.exp 1 * s ^ 2 * v) =
      Real.exp 2 * v * Real.exp (Real.exp 1 * s ^ 2 * v) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  have h2 : ∑ i : Fin m, ∑ j : Fin m,
      Real.exp 4 * s ^ 2 * (∫ ω, Z i ω ^ 2 ∂P) * (∫ ω, Z j ω ^ 2 ∂P) *
        Real.exp (Real.exp 1 * s ^ 2 * v) =
      Real.exp 4 * s ^ 2 * v ^ 2 * Real.exp (Real.exp 1 * s ^ 2 * v) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    change (Real.exp 4 * s ^ 2 * v * v) * Real.exp (Real.exp 1 * s ^ 2 * v) = _
    ring
  rw [h1, h2]

/-- Second-moment tilted tail bound for independent centered bounded random variables:
for `0 < u`, `0 ≤ s`, `s * M ≤ 1`, with `v = ∑ i, ∫ Z i ^ 2 ∂P`,
`P.real {ω | u ≤ ∑ i, Z i ω} ≤ (exp (-(s * u)) / u ^ 2) * (e^2 * v + e^4 * s^2 * v^2) *`
`exp (e * s^2 * v)`. -/
theorem measureReal_sum_ge_bounded_le_tilted {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {Z : Fin m → Ω → ℝ} (hind : iIndepFun Z P)
    (hmeas : ∀ i, AEMeasurable (Z i) P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {M : ℝ} (hM : 0 < M) (hbd : ∀ i ω, |Z i ω| ≤ M)
    {s u : ℝ} (hs : 0 ≤ s) (hsM : s * M ≤ 1) (hu : 0 < u) :
    let v := ∑ i, ∫ ω, Z i ω ^ 2 ∂P
    P.real {ω | u ≤ ∑ i, Z i ω} ≤
      (Real.exp (-(s * u)) / u ^ 2) * (Real.exp 2 * v + Real.exp 4 * s ^ 2 * v ^ 2) *
        Real.exp (Real.exp 1 * s ^ 2 * v) := by
  intro v
  let g : Ω → ℝ := fun ω ↦ (∑ i, Z i ω) ^ 2 * Real.exp (s * ∑ i, Z i ω)
  have hg_int : Integrable g P := by
    refine Integrable.of_bound
      (((Finset.aemeasurable_fun_sum _ fun i _ ↦ hmeas i).pow_const 2).mul
        (Real.continuous_exp.measurable.comp_aemeasurable
          ((Finset.aemeasurable_fun_sum _ fun i _ ↦ hmeas i).const_mul s))).aestronglyMeasurable
      (((m : ℝ) * M) ^ 2 * Real.exp (m : ℝ)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    have hsum_abs : |∑ i : Fin m, Z i ω| ≤ (m : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun i _ ↦ hbd i ω).trans_eq (by simp)
    have hsum_s : s * ∑ i : Fin m, Z i ω ≤ (m : ℝ) := by
      have : s * ∑ i : Fin m, Z i ω ≤ s * ((m : ℝ) * M) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsum_abs) hs
      nlinarith
    exact mul_le_mul
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2)
      (Real.exp_le_exp.mpr hsum_s) (Real.exp_nonneg _) (sq_nonneg _)
  have hsub : {ω | u ≤ ∑ i, Z i ω} ⊆ {ω | u ^ 2 * Real.exp (s * u) ≤ g ω} := fun ω hω ↦
    mul_le_mul (pow_le_pow_left₀ hu.le hω 2)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hs))
      (Real.exp_nonneg _) (sq_nonneg _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
    hg_int (u ^ 2 * Real.exp (s * u))
  have hc_pos : 0 < u ^ 2 * Real.exp (s * u) := mul_pos (sq_pos_of_pos hu) (Real.exp_pos _)
  have h1 : P.real {ω | u ≤ ∑ i, Z i ω} ≤ (∫ ω, g ω ∂P) / (u ^ 2 * Real.exp (s * u)) := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans hmarkov
  have h2 := integral_sq_mul_exp_sum_bounded_le hind hmeas hmean hM hbd hs hsM
  calc P.real {ω | u ≤ ∑ i, Z i ω}
      ≤ (∫ ω, g ω ∂P) / (u ^ 2 * Real.exp (s * u)) := h1
    _ ≤ ((Real.exp 2 * v + Real.exp 4 * s ^ 2 * v ^ 2) * Real.exp (Real.exp 1 * s ^ 2 * v)) /
          (u ^ 2 * Real.exp (s * u)) :=
        div_le_div_of_nonneg_right h2 hc_pos.le
    _ = (Real.exp (-(s * u)) / u ^ 2) * (Real.exp 2 * v + Real.exp 4 * s ^ 2 * v ^ 2) *
          Real.exp (Real.exp 1 * s ^ 2 * v) := by
        rw [Real.exp_neg]; field_simp [hu.ne', (Real.exp_pos (s * u)).ne']

end TiltedSecondMoment

/-! ### 2. Completion inequality for i.i.d. partial-sum maxima -/

section CompletionBound

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma iid_tail_ge_quarter {P : Measure Ω} [IsProbabilityMeasure P]
    {k r : ℕ} (hrk : r ≤ k) {B : ℕ → Ω → ℝ} (hind : iIndepFun B P)
    (hident : ∀ j, IdentDistrib (B j) (B 0) P P)
    (hint3 : Integrable (fun ω ↦ |B 0 ω| ^ 3) P) (hvar : 0 < Var[B 0; P]) :
    let a := 2 * (k : ℝ) * |P[B 0]| + 432 * (∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P) / Var[B 0; P]
    (1 / 4 : ℝ) ≤ P.real {ω | -a ≤ ∑ i ∈ Finset.range r, B i ω} := by
  intro a
  have hB0_aem : AEMeasurable (B 0) P := (hident 0).aemeasurable_fst
  have hB_aem : ∀ j, AEMeasurable (B j) P := fun j ↦ (hident j).aemeasurable_fst
  have hB0_int1 : Integrable (B 0) P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono' hB0_aem.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt |B 0 ω| 1 with hle | hgt
    · linarith [pow_nonneg (abs_nonneg (B 0 ω)) 3]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
  have hB0_int2 : Integrable (fun ω ↦ B 0 ω ^ 2) P := by
    refine ((integrable_const (1 : ℝ)).add hint3).mono'
      (hB0_aem.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    rw [← sq_abs]
    rcases le_or_gt |B 0 ω| 1 with hle | hgt
    · nlinarith [pow_nonneg (abs_nonneg (B 0 ω)) 3, abs_nonneg (B 0 ω)]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 2 ≤ 3)]
  have hm3_nn : 0 ≤ ∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P :=
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have ha_nn : 0 ≤ a := add_nonneg (by positivity) (div_nonneg (by positivity) hvar.le)
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have huniv : {ω | -a ≤ ∑ i ∈ Finset.range 0, B i ω} = Set.univ := by ext ω; simp [ha_nn]
    rw [huniv, probReal_univ]; norm_num
  · have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hrmu : (r : ℝ) * |P[B 0]| ≤ a / 2 := by
      have h1 : (r : ℝ) * |P[B 0]| ≤ (k : ℝ) * |P[B 0]| :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrk) (abs_nonneg _)
      have h2 : 0 ≤ 432 * (∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P) / Var[B 0; P] :=
        div_nonneg (by positivity) hvar.le
      dsimp only [a]; linarith
    set σ := Real.sqrt Var[B 0; P]
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
    have hsq_r_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_real_pos
    have hsub_ge : {ω | -(a / 2) ≤ ∑ i ∈ Finset.range r, (B i ω - P[B 0])} ⊆
        {ω | -a ≤ ∑ i ∈ Finset.range r, B i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hω ⊢
      have := le_abs_self (P[B 0])
      have := neg_abs_le (P[B 0])
      nlinarith
    refine le_trans ?_ (measureReal_mono hsub_ge)
    rcases le_or_gt (σ * Real.sqrt (r : ℝ)) (a / 4) with hsmall | hlarge
    · have ha_pos : 0 < a := by nlinarith [mul_pos hσ_pos hsq_r_pos]
      let Y : ℕ → Ω → ℝ := fun i ω ↦ B i ω - P[B 0]
      have hY_ind : iIndepFun Y P := by
        simpa [Y, Function.comp_def] using
          hind.comp (fun _ (u : ℝ) ↦ u - P[B 0]) (fun _ ↦ measurable_sub_const _)
      have hY_aem : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hB_aem i).sub_const _
      have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P :=
        fun i ↦ (hident i).comp (measurable_sub_const _)
      have hY0_int2 : Integrable (fun ω ↦ Y 0 ω ^ 2) P := by
        have : (fun ω ↦ Y 0 ω ^ 2) = fun ω ↦ B 0 ω ^ 2 - 2 * P[B 0] * B 0 ω + P[B 0] ^ 2 := by
          ext ω; dsimp [Y]; ring
        rw [this]; exact (hB0_int2.sub (hB0_int1.const_mul _)).add (integrable_const _)
      have hY_int2 : ∀ i, Integrable (fun ω ↦ Y i ω ^ 2) P := fun i ↦
        ((hY_ident i).comp (u := fun u : ℝ ↦ u ^ 2) (measurable_id.pow_const 2)).integrable_iff.mpr
          hY0_int2
      have hY_int1 : ∀ i, Integrable (Y i) P := fun i ↦
        (hY_ident i).integrable_iff.mpr (hB0_int1.sub (integrable_const _))
      have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
        rw [(hY_ident i).integral_eq]; dsimp [Y]
        rw [integral_sub hB0_int1 (integrable_const _), integral_const, probReal_univ, one_smul,
          sub_self]
      have hY_sq : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = Var[B 0; P] := fun i ↦ by
        have hid : ∫ ω, Y i ω ^ 2 ∂P = ∫ ω, Y 0 ω ^ 2 ∂P := by
          simpa only [Function.comp_apply] using
            ((hY_ident i).comp (u := fun u : ℝ ↦ u ^ 2) (measurable_id.pow_const 2)).integral_eq
        exact hid.trans (variance_eq_integral hB0_aem).symm
      have hprod_int : ∀ i j : ℕ, Integrable (fun ω ↦ Y i ω * Y j ω) P := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simpa [sq] using hY_int2 i
        · exact (hY_ind.indepFun hij).integrable_mul (hY_int1 i) (hY_int1 j)
      have hsum_sq_int : Integrable (fun ω ↦ (∑ i ∈ Finset.range r, Y i ω) ^ 2) P := by
        have hexp : (fun ω ↦ (∑ i ∈ Finset.range r, Y i ω) ^ 2) =
            fun ω ↦ ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, Y i ω * Y j ω := by
          ext ω; rw [sq, Finset.sum_mul_sum]
        rw [hexp]
        exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j
      have hsum_sq : ∫ ω, (∑ i ∈ Finset.range r, Y i ω) ^ 2 ∂P = (r : ℝ) * Var[B 0; P] := by
        have hexp : (fun ω ↦ (∑ i ∈ Finset.range r, Y i ω) ^ 2) =
            fun ω ↦ ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, Y i ω * Y j ω := by
          ext ω; rw [sq, Finset.sum_mul_sum]
        rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
        have hinner : ∀ i ∈ Finset.range r,
            ∫ ω, ∑ j ∈ Finset.range r, Y i ω * Y j ω ∂P = Var[B 0; P] := fun i hi ↦ by
          rw [integral_finsetSum _ fun j _ ↦ hprod_int i j, Finset.sum_eq_single i]
          · simpa [sq] using hY_sq i
          · intro j _ hji
            rw [(hY_ind.indepFun hji.symm).integral_fun_mul_eq_mul_integral
              (hY_aem i).aestronglyMeasurable (hY_aem j).aestronglyMeasurable,
              hY_mean i, zero_mul]
          · intro hi'; exact absurd hi hi'
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcompl_sub : {ω | -(a / 2) ≤ ∑ i ∈ Finset.range r, Y i ω}ᶜ ⊆
          {ω | (a / 2) ^ 2 ≤ (∑ i ∈ Finset.range r, Y i ω) ^ 2} := by
        intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢; nlinarith
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hsum_sq_int ((a / 2) ^ 2)
      have hcompl_le : P.real {ω | -(a / 2) ≤ ∑ i ∈ Finset.range r, Y i ω}ᶜ ≤ 1 / 4 := by
        have hm1 : (a / 2) ^ 2 * P.real {ω | -(a / 2) ≤ ∑ i ∈ Finset.range r, Y i ω}ᶜ ≤
            (r : ℝ) * Var[B 0; P] :=
          calc (a / 2) ^ 2 * P.real {ω | -(a / 2) ≤ ∑ i ∈ Finset.range r, Y i ω}ᶜ
              ≤ (a / 2) ^ 2 * P.real {ω | (a / 2) ^ 2 ≤ (∑ i ∈ Finset.range r, Y i ω) ^ 2} :=
                mul_le_mul_of_nonneg_left (measureReal_mono hcompl_sub) (sq_nonneg _)
            _ ≤ ∫ ω, (∑ i ∈ Finset.range r, Y i ω) ^ 2 ∂P := hmarkov
            _ = (r : ℝ) * Var[B 0; P] := hsum_sq
        have hσr_sq : (r : ℝ) * Var[B 0; P] ≤ (a / 4) ^ 2 := by
          have := pow_le_pow_left₀ (mul_nonneg hσ_pos.le hsq_r_pos.le) hsmall 2
          rw [mul_pow, Real.sq_sqrt hvar.le, Real.sq_sqrt hr_real_pos.le, mul_comm] at this
          exact this
        nlinarith [sq_pos_of_pos (half_pos ha_pos)]
      have hS_nm : NullMeasurableSet {ω | -(a / 2) ≤ ∑ i ∈ Finset.range r, Y i ω} P :=
        (Finset.aemeasurable_fun_sum _ fun i _ ↦ hY_aem i).nullMeasurable
          (measurableSet_le measurable_const measurable_id)
      have hadd := measureReal_add_measureReal_compl₀ hS_nm (μ := P)
      rw [probReal_univ] at hadd; linarith
    · have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind hident hint3 hvar hr_pos
      have hbdd : BddAbove (Set.range fun x : ℝ ↦
          |P.real {ω | (σ * Real.sqrt (r : ℝ))⁻¹ *
            ∑ j ∈ Finset.range r, (B j ω - P[B 0]) ≤ x} - cdf (gaussianReal 0 1) x|) := by
        refine ⟨2, ?_⟩; rintro _ ⟨x, rfl⟩
        have h1 : P.real {ω | (σ * Real.sqrt (r : ℝ))⁻¹ *
            ∑ j ∈ Finset.range r, (B j ω - P[B 0]) ≤ x} ≤ 1 := measureReal_le_one
        have h2 : 0 ≤ P.real {ω | (σ * Real.sqrt (r : ℝ))⁻¹ *
            ∑ j ∈ Finset.range r, (B j ω - P[B 0]) ≤ x} := ENNReal.toReal_nonneg
        rw [abs_le]; constructor <;> linarith [cdf_nonneg (gaussianReal 0 1) x,
          cdf_le_one (gaussianReal 0 1) x]
      have hbe0 : |P.real {ω | (σ * Real.sqrt (r : ℝ))⁻¹ *
            ∑ j ∈ Finset.range r, (B j ω - P[B 0]) ≤ 0} - cdf (gaussianReal 0 1) 0| ≤
          27 * (∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P) / (σ ^ 3 * Real.sqrt (r : ℝ)) :=
        (le_csSup hbdd ⟨0, rfl⟩).trans hbe
      have herr_le : 27 * (∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P) / (σ ^ 3 * Real.sqrt (r : ℝ)) ≤ 1 / 4 := by
        have ha_ge : 432 * (∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P) / σ ^ 2 ≤ a := by
          dsimp only [a, σ]; rw [Real.sq_sqrt hvar.le]
          linarith [mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) (abs_nonneg (P[B 0]))]
        have ha_le4 : a ≤ 4 * (σ * Real.sqrt (r : ℝ)) := by linarith
        have h2 : 432 * (∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P) ≤ 4 * (σ ^ 3 * Real.sqrt (r : ℝ)) := by
          have := (div_le_iff₀ (sq_pos_of_pos hσ_pos)).mp (ha_ge.trans ha_le4)
          nlinarith
        rw [div_le_iff₀ (mul_pos (pow_pos hσ_pos 3) hsq_r_pos)]; linarith
      have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
        have := gaussianQ_eq_one_sub_cdf 0; rw [gaussianQ_zero] at this; linarith
      have h0_sub : {ω | (σ * Real.sqrt (r : ℝ))⁻¹ *
            ∑ j ∈ Finset.range r, (B j ω - P[B 0]) ≤ 0}ᶜ ⊆
          {ω | -(a / 2) ≤ ∑ j ∈ Finset.range r, (B j ω - P[B 0])} := by
        intro ω hω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        have hpos : 0 < ∑ j ∈ Finset.range r, (B j ω - P[B 0]) :=
          pos_of_mul_pos_right hω (inv_nonneg.mpr (mul_pos hσ_pos hsq_r_pos).le)
        linarith
      have hS0_nm : NullMeasurableSet {ω | (σ * Real.sqrt (r : ℝ))⁻¹ *
            ∑ j ∈ Finset.range r, (B j ω - P[B 0]) ≤ 0} P :=
        ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hB_aem i).sub_const _).const_mul _
          ).nullMeasurable (measurableSet_le measurable_id measurable_const)
      have hadd := measureReal_add_measureReal_compl₀ hS0_nm (μ := P)
      rw [probReal_univ] at hadd
      have hle : P.real {ω | (σ * Real.sqrt (r : ℝ))⁻¹ *
            ∑ j ∈ Finset.range r, (B j ω - P[B 0]) ≤ 0} ≤ 3 / 4 := by
        linarith [(abs_le.mp hbe0).2]
      exact (by linarith : (1 / 4 : ℝ) ≤ P.real _ᶜ).trans (measureReal_mono h0_sub)

/-- **Completion inequality**: for i.i.d. real random variables `B 0, ..., B (k - 1)` with
`1 ≤ k`, integrable third absolute moment, positive variance `τ² = Var[B 0; P]`, and
`a = 2 * k * |E[B 0]| + 432 * E[|B 0 - E[B 0]|^3] / τ²`, every `b : ℝ` satisfies
`P.real {ω | b ≤ walkPrefixMax B k ω} ≤ 4 * P.real {ω | b - a ≤ walkSum B k ω}`. -/
theorem bounded_completion_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (hk : 1 ≤ k) {B : ℕ → Ω → ℝ} (hind : iIndepFun B P)
    (hident : ∀ j, IdentDistrib (B j) (B 0) P P)
    (hint3 : Integrable (fun ω ↦ |B 0 ω| ^ 3) P) (hvar : 0 < Var[B 0; P]) (b : ℝ) :
    let a := 2 * (k : ℝ) * |P[B 0]| + 432 * (∫ ω, |B 0 ω - P[B 0]| ^ 3 ∂P) / Var[B 0; P]
    P.real {ω | b ≤ walkPrefixMax B k ω} ≤ 4 * P.real {ω | b - a ≤ walkSum B k ω} := by
  intro a
  have hB_aem : ∀ j, AEMeasurable (B j) P := fun j ↦ (hident j).aemeasurable_fst
  let hitSet : ℕ → Set Ω := fun j ↦
    {ω | b ≤ walkSum B j ω ∧ ∀ m ∈ Finset.Ico 1 j, walkSum B m ω < b}
  let tailSet : ℕ → Set Ω := fun j ↦ {ω | -a ≤ ∑ i ∈ Finset.Ico j k, B i ω}
  have hhit_nm : ∀ j ∈ Finset.Icc 1 k, NullMeasurableSet (hitSet j) P := fun j _ ↦ by
    have h1 : NullMeasurableSet {ω | b ≤ walkSum B j ω} P :=
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ hB_aem i).nullMeasurable
        (measurableSet_le measurable_const measurable_id)
    have h2 : NullMeasurableSet {ω | ∀ m ∈ Finset.Ico 1 j, walkSum B m ω < b} P := by
      have : {ω | ∀ m ∈ Finset.Ico 1 j, walkSum B m ω < b} =
          ⋂ m ∈ (Finset.Ico 1 j : Set ℕ), {ω | walkSum B m ω < b} := by ext ω; simp
      rw [this]
      exact NullMeasurableSet.biInter (Set.to_countable _) fun m _ ↦
        (Finset.aemeasurable_fun_sum _ fun i _ ↦ hB_aem i).nullMeasurable
          (measurableSet_lt measurable_id measurable_const)
    exact h1.inter h2
  have htail_nm : ∀ j ∈ Finset.Icc 1 k, NullMeasurableSet (tailSet j) P := fun j _ ↦
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ hB_aem i).nullMeasurable
      (measurableSet_le measurable_const measurable_id)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ) hitSet := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω₁ hω₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hω₁.1, hω₂.2 j₁ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hj₁).1, hlt⟩)]
    · linarith [hω₂.1, hω₁.2 j₂ (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hj₂).1, hgt⟩)]
  have hunion_eq : {ω | b ≤ walkPrefixMax B k ω} = ⋃ j ∈ Finset.Icc 1 k, hitSet j := by
    ext ω
    rw [Set.mem_ofPred_eq, le_walkPrefixMax_iff B hk ω b, Set.mem_iUnion₂]
    constructor
    · intro ⟨j₀, hj₀, hge⟩
      classical
      let S := (Finset.Icc 1 k).filter (fun j ↦ b ≤ walkSum B j ω)
      have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hge⟩⟩
      refine ⟨S.min' hS_ne, (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).1,
        (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2, fun m hm ↦ ?_⟩
      by_contra hnot
      push Not at hnot
      have hm_in : m ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hm).1,
          (Finset.mem_Ico.mp hm).2.le.trans
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).1).2⟩, hnot⟩
      exact absurd (Finset.mem_Ico.mp hm).2 (not_lt.mpr (Finset.min'_le S m hm_in))
    · rintro ⟨j, hj, hge, _⟩; exact ⟨j, hj, hge⟩
  have hsub_end : (⋃ j ∈ Finset.Icc 1 k, hitSet j ∩ tailSet j) ⊆
      {ω | b - a ≤ walkSum B k ω} := by
    intro ω hω
    rcases Set.mem_iUnion₂.mp hω with ⟨j, hj, hhit, htail⟩
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hsplit : walkSum B k ω = walkSum B j ω + ∑ i ∈ Finset.Ico j k, B i ω := by
      rw [walkSum_def, walkSum_def]
      exact (Finset.sum_range_add_sum_Ico (fun i ↦ B i ω) hj_le).symm
    change b - a ≤ walkSum B k ω
    rw [hsplit]
    have h1 : b ≤ walkSum B j ω := hhit.1
    have h2 : -a ≤ ∑ i ∈ Finset.Ico j k, B i ω := htail
    linarith
  have hind_ht : ∀ j ∈ Finset.Icc 1 k,
      P.real (hitSet j ∩ tailSet j) = P.real (hitSet j) * P.real (tailSet j) := by
    intro j _
    have hdisj_idx : Disjoint (Finset.range j) (Finset.Ico j k) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
    have hind_blocks : IndepFun (fun ω (i : Finset.range j) ↦ B i.val ω)
        (fun ω (i : Finset.Ico j k) ↦ B i.val ω) P :=
      hind.indepFun_finset₀ (Finset.range j) (Finset.Ico j k) hdisj_idx (fun i ↦ hB_aem i)
    let A : Set ((Finset.range j) → ℝ) :=
      {x | b ≤ (∑ i : Finset.range j, x i) ∧
        ∀ m ∈ Finset.Ico 1 j, (∑ i : Finset.range j with i.val < m, x i) < b}
    let C : Set ((Finset.Ico j k) → ℝ) := {y | -a ≤ ∑ i : Finset.Ico j k, y i}
    have hA_meas : MeasurableSet A := by
      have h1 : MeasurableSet {x : (Finset.range j) → ℝ | b ≤ ∑ i : Finset.range j, x i} :=
        measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      have h2 : MeasurableSet {x : (Finset.range j) → ℝ |
          ∀ m ∈ Finset.Ico 1 j, (∑ i : Finset.range j with i.val < m, x i) < b} := by
        have : {x : (Finset.range j) → ℝ |
            ∀ m ∈ Finset.Ico 1 j, (∑ i : Finset.range j with i.val < m, x i) < b} =
            ⋂ m ∈ (Finset.Ico 1 j : Set ℕ),
              {x : (Finset.range j) → ℝ | (∑ i : Finset.range j with i.val < m, x i) < b} := by
          ext x; simp
        rw [this]
        exact MeasurableSet.biInter (Set.to_countable _) fun m _ ↦
          measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
            measurable_const
      exact h1.inter h2
    have hC_meas : MeasurableSet C :=
      measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    have hhit_pre : hitSet j = (fun ω (i : Finset.range j) ↦ B i.val ω) ⁻¹' A := by
      ext ω
      simp only [hitSet, Set.mem_preimage, Set.mem_ofPred_eq, A, walkSum_def]
      have hsumj : ∑ i : Finset.range j, B i.val ω = ∑ i ∈ Finset.range j, B i ω :=
        Finset.sum_attach (Finset.range j) (fun i ↦ B i ω)
      rw [hsumj]
      refine and_congr Iff.rfl (forall₂_congr fun m hm ↦ ?_)
      have hmj : m < j := (Finset.mem_Ico.mp hm).2
      have hsum_m : ∑ i : Finset.range j with i.val < m, B i.val ω =
          ∑ i ∈ Finset.range m, B i ω :=
        Finset.sum_nbij (fun i ↦ i.val)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans hmj)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_m]
    have htail_pre : tailSet j = (fun ω (i : Finset.Ico j k) ↦ B i.val ω) ⁻¹' C := by
      ext ω; simp only [tailSet, Set.mem_preimage, Set.mem_ofPred_eq, C]
      have hsum : ∑ i : Finset.Ico j k, B i.val ω = ∑ i ∈ Finset.Ico j k, B i ω :=
        Finset.sum_attach (Finset.Ico j k) (fun i ↦ B i ω)
      rw [hsum]
    rw [hhit_pre, htail_pre]
    have h := hind_blocks.measure_inter_preimage_eq_mul A C hA_meas hC_meas
    simp only [measureReal_def, h, ENNReal.toReal_mul]
  have htail_eq : ∀ j ∈ Finset.Icc 1 k,
      P.real (tailSet j) = P.real {ω | -a ≤ ∑ i ∈ Finset.range (k - j), B i ω} := by
    intro j hj
    have hj_le : j ≤ k := (Finset.mem_Icc.mp hj).2
    let e : Fin (k - j) ≃ Finset.Ico j k :=
      { toFun := fun r ↦ ⟨j + r.val, Finset.mem_Ico.mpr ⟨Nat.le_add_right j r.val, by omega⟩⟩
        invFun := fun i ↦ ⟨i.val - j, by have := Finset.mem_Ico.mp i.property; omega⟩
        left_inv := fun r ↦ Fin.ext (by dsimp; omega)
        right_inv := fun i ↦ Subtype.ext (by dsimp; have := Finset.mem_Ico.mp i.property; omega) }
    have hid_vec : IdentDistrib (fun ω (r : Fin (k - j)) ↦ B (j + r.val) ω)
        (fun ω (r : Fin (k - j)) ↦ B r.val ω) P P := by
      refine ⟨AEMeasurable.of_eval fun r ↦ hB_aem _, AEMeasurable.of_eval fun r ↦ hB_aem _, ?_⟩
      have hind1 : iIndepFun (fun (r : Fin (k - j)) ω ↦ B (j + r.val) ω) P :=
        hind.precomp (fun _ _ h ↦ Fin.ext (by omega))
      have hind2 : iIndepFun (fun (r : Fin (k - j)) ω ↦ B r.val ω) P :=
        hind.precomp (fun _ _ h ↦ Fin.ext h)
      rw [hind1.map_fun_eq_pi_map (fun r ↦ hB_aem _), hind2.map_fun_eq_pi_map (fun r ↦ hB_aem _)]
      congr 1; funext r
      exact (hident (j + r.val)).map_eq.trans (hident r.val).map_eq.symm
    have hid_sum : IdentDistrib (fun ω ↦ ∑ r : Fin (k - j), B (j + r.val) ω)
        (fun ω ↦ ∑ r : Fin (k - j), B r.val ω) P P :=
      hid_vec.comp (u := fun x : Fin (k - j) → ℝ ↦ ∑ r : Fin (k - j), x r)
        (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r)
    have hsum1 : tailSet j = (fun ω ↦ ∑ r : Fin (k - j), B (j + r.val) ω) ⁻¹' Set.Ici (-a) := by
      ext ω; simp only [tailSet, Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
      have h1 : ∑ r : Fin (k - j), B (j + r.val) ω = ∑ i ∈ Finset.Ico j k, B i ω := by
        rw [← Finset.sum_attach (Finset.Ico j k) (fun i ↦ B i ω)]
        exact Fintype.sum_equiv e (fun r ↦ B (j + r.val) ω) (fun i ↦ B i.val ω) fun _ ↦ rfl
      rw [h1]
    have hsum2 : {ω | -a ≤ ∑ i ∈ Finset.range (k - j), B i ω} =
        (fun ω ↦ ∑ r : Fin (k - j), B r.val ω) ⁻¹' Set.Ici (-a) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ B i ω) (k - j)]
    rw [hsum1, hsum2, measureReal_def, measureReal_def, hid_sum.measure_mem_eq measurableSet_Ici]
  have hsum_ge : (1 / 4 : ℝ) * P.real {ω | b ≤ walkPrefixMax B k ω} ≤
      P.real {ω | b - a ≤ walkSum B k ω} := by
    have hdisj_ae : Set.Pairwise (Finset.Icc 1 k : Set ℕ) (Function.onFun (AEDisjoint P) hitSet) :=
      fun j₁ hj₁ j₂ hj₂ hne ↦ (hdisj hj₁ hj₂ hne).aedisjoint
    have hdisj_inter_ae : Set.Pairwise (Finset.Icc 1 k : Set ℕ)
        (Function.onFun (AEDisjoint P) fun j ↦ hitSet j ∩ tailSet j) :=
      fun j₁ hj₁ j₂ hj₂ hne ↦
        ((hdisj hj₁ hj₂ hne).mono Set.inter_subset_left Set.inter_subset_left).aedisjoint
    calc (1 / 4 : ℝ) * P.real {ω | b ≤ walkPrefixMax B k ω}
        = (1 / 4 : ℝ) * P.real (⋃ j ∈ Finset.Icc 1 k, hitSet j) := by rw [hunion_eq]
      _ = (1 / 4 : ℝ) * ∑ j ∈ Finset.Icc 1 k, P.real (hitSet j) := by
          rw [measureReal_biUnion_finset₀ hdisj_ae (fun j hj ↦ hhit_nm j hj)]
      _ = ∑ j ∈ Finset.Icc 1 k, P.real (hitSet j) * (1 / 4 : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.Icc 1 k, P.real (hitSet j) * P.real (tailSet j) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [htail_eq j hj]
          exact iid_tail_ge_quarter (Nat.sub_le k j) hind hident hint3 hvar
      _ = ∑ j ∈ Finset.Icc 1 k, P.real (hitSet j ∩ tailSet j) :=
          Finset.sum_congr rfl fun j hj ↦ (hind_ht j hj).symm
      _ = P.real (⋃ j ∈ Finset.Icc 1 k, hitSet j ∩ tailSet j) :=
          (measureReal_biUnion_finset₀ hdisj_inter_ae
            (fun j hj ↦ (hhit_nm j hj).inter (htail_nm j hj))).symm
      _ ≤ P.real {ω | b - a ≤ walkSum B k ω} := measureReal_mono hsub_end
  linarith

end CompletionBound

/-! ### 3. Exponentially tilted product measures and Berry–Esseen interval bounds -/

section TiltingAPI

private lemma integrable_exp_of_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bd : ∀ x, |φ x| ≤ M) :
    Integrable (fun x ↦ Real.exp (φ x)) μ :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp hφ_meas).aestronglyMeasurable
    (Real.exp M) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hφ_bd x)).2)

private lemma integral_exp_pos_of_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bd : ∀ x, |φ x| ≤ M) :
    0 < ∫ x, Real.exp (φ x) ∂μ :=
  (Real.exp_pos (-M)).trans_le <|
    (by simp : Real.exp (-M) = ∫ _x, Real.exp (-M) ∂μ).trans_le
      (integral_mono (integrable_const _) (integrable_exp_of_abs_le hφ_meas hφ_bd) fun x ↦
        Real.exp_le_exp.mpr (abs_le.mp (hφ_bd x)).1)

/-- Exponentially tilted probability measure `μ.withDensity (fun x ↦ exp (φ x) / Z)` is a
probability measure whenever `φ` is bounded and measurable. -/
theorem isProbabilityMeasure_expTilted {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bd : ∀ x, |φ x| ≤ M) :
    let Z := ∫ x, Real.exp (φ x) ∂μ
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (φ x) / Z)) := by
  intro Z
  have hφ_int := integrable_exp_of_abs_le (μ := μ) hφ_meas hφ_bd
  have hZ_pos : 0 < Z := integral_exp_pos_of_abs_le hφ_meas hφ_bd
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hφ_int.div_const Z)
      (Eventually.of_forall fun x ↦ div_nonneg (Real.exp_nonneg _) hZ_pos.le),
    integral_div, div_self hZ_pos.ne', ENNReal.ofReal_one]

/-- Product of `k` exponentially tilted copies equals the product measure tilted by
`exp (∑ i, φ (x i)) / Z ^ k`. -/
theorem pi_expTilted_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (k : ℕ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bd : ∀ x, |φ x| ≤ M) :
    let Z := ∫ x, Real.exp (φ x) ∂μ
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (φ x) / Z)
    Measure.pi (fun _ : Fin k ↦ ν) =
      (Measure.pi (fun _ : Fin k ↦ μ)).withDensity
        (fun x : Fin k → ℝ ↦ ENNReal.ofReal (Real.exp (∑ i, φ (x i)) / Z ^ k)) := by
  intro Z ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_expTilted hφ_meas hφ_bd
  have hφ_int := integrable_exp_of_abs_le (μ := μ) hφ_meas hφ_bd
  have hZ_pos : 0 < Z := integral_exp_pos_of_abs_le hφ_meas hφ_bd
  refine Measure.pi_eq (μ := fun _ : Fin k ↦ ν) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod_dens : ∀ x : Fin k → ℝ,
      ENNReal.ofReal (Real.exp (∑ i, φ (x i)) / Z ^ k) =
        ∏ i : Fin k, ENNReal.ofReal (Real.exp (φ (x i)) / Z) := fun x ↦ by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ div_nonneg (Real.exp_nonneg _) hZ_pos.le)]
    congr 1
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
  have hind_prod : ∀ x : Fin k → ℝ,
      (Set.univ.pi s).indicator (fun x ↦ ENNReal.ofReal (Real.exp (∑ i, φ (x i)) / Z ^ k)) x =
        ∏ i : Fin k, (s i).indicator (fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, hprod_dens]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hx i trivial)
          (fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z))).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind_prod]
  have hf_int : ∀ i : Fin k, Integrable
      ((s i).indicator fun u ↦ Real.exp (φ u) / Z) μ := fun i ↦
    (hφ_int.div_const Z).indicator (hs i)
  have hind_ofReal : ∀ x : Fin k → ℝ,
      (∏ i : Fin k, (s i).indicator (fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)) (x i)) =
        ENNReal.ofReal (∏ i : Fin k, (s i).indicator (fun u ↦ Real.exp (φ u) / Z) (x i)) := by
    intro x
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ div_nonneg (Real.exp_nonneg _) hZ_pos.le) _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hxi : x i ∈ s i <;> simp [hxi]
  simp_rw [hind_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf_int)
    (Eventually.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ div_nonneg (Real.exp_nonneg _) hZ_pos.le) _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
      integral_nonneg fun _ ↦
        Set.indicator_nonneg (fun _ _ ↦ div_nonneg (Real.exp_nonneg _) hZ_pos.le) _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hf_int i)
    (Eventually.of_forall fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ div_nonneg (Real.exp_nonneg _) hZ_pos.le) _)]
  have h1 : ∀ u, ENNReal.ofReal ((s i).indicator (fun u ↦ Real.exp (φ u) / Z) u) =
      (s i).indicator (fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)) u := fun u ↦ by
    by_cases hu : u ∈ s i <;> simp [hu]
  simp_rw [h1]
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]

/-- Change-of-measure formula on `Fin k → ℝ` for any measurable set `A` under
exponential tilting. -/
theorem pi_measureReal_eq_expTilted {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (k : ℕ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bd : ∀ x, |φ x| ≤ M)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    let Z := ∫ x, Real.exp (φ x) ∂μ
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (φ x) / Z)
    (Measure.pi (fun _ : Fin k ↦ μ)).real A =
      Z ^ k * ∫ x in A, Real.exp (-(∑ i, φ (x i))) ∂(Measure.pi (fun _ : Fin k ↦ ν)) := by
  intro Z ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_expTilted hφ_meas hφ_bd
  have hZ_pos : 0 < Z := integral_exp_pos_of_abs_le hφ_meas hφ_bd
  rw [pi_expTilted_eq_withDensity k hφ_meas hφ_bd]
  let w : (Fin k → ℝ) → ℝ≥0 := fun x ↦ (Real.exp (∑ i, φ (x i)) / Z ^ k).toNNReal
  have hw_eq : (fun x : Fin k → ℝ ↦ ENNReal.ofReal (Real.exp (∑ i, φ (x i)) / Z ^ k)) =
      fun x ↦ (w x : ℝ≥0∞) := by ext x; rfl
  have hw_meas : Measurable w :=
    ((Real.continuous_exp.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ hφ_meas.comp (measurable_pi_apply i))).div_const
        (Z ^ k)).real_toNNReal
  rw [hw_eq, setIntegral_withDensity_eq_setIntegral_smul₀ hw_meas.aemeasurable _ hA]
  have hcancel : (fun x : Fin k → ℝ ↦ (w x : ℝ) • Real.exp (-(∑ i, φ (x i)))) =
      fun _ ↦ (Z ^ k)⁻¹ := by
    ext x
    have hnn : 0 ≤ Real.exp (∑ i, φ (x i)) / Z ^ k :=
      div_nonneg (Real.exp_nonneg _) (pow_nonneg hZ_pos.le k)
    change (w x : ℝ) * Real.exp (-(∑ i, φ (x i))) = (Z ^ k)⁻¹
    rw [show (w x : ℝ) = Real.exp (∑ i, φ (x i)) / Z ^ k from Real.coe_toNNReal _ hnn,
      Real.exp_neg, div_eq_mul_inv, mul_assoc, mul_comm (Z ^ k)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  change (Measure.pi (fun _ : Fin k ↦ μ)).real A =
    Z ^ k * ∫ x in A, (w x : ℝ) • Real.exp (-(∑ i, φ (x i))) ∂Measure.pi (fun _ : Fin k ↦ μ)
  rw [hcancel, setIntegral_const, smul_eq_mul, ← mul_assoc, mul_comm (Z ^ k), mul_assoc,
    mul_inv_cancel₀ (pow_pos hZ_pos k).ne', mul_one]

/-- Single-coordinate expectation formula under exponential tilting. -/
theorem integral_expTilted {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bd : ∀ x, |φ x| ≤ M) (g : ℝ → ℝ) :
    let Z := ∫ x, Real.exp (φ x) ∂μ
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (φ x) / Z)
    ∫ x, g x ∂ν = (∫ x, Real.exp (φ x) * g x ∂μ) / Z := by
  intro Z ν
  have hZ_pos : 0 < Z := integral_exp_pos_of_abs_le hφ_meas hφ_bd
  let w : ℝ → ℝ≥0 := fun x ↦ (Real.exp (φ x) / Z).toNNReal
  have hw_eq : (fun x ↦ ENNReal.ofReal (Real.exp (φ x) / Z)) = fun x ↦ (w x : ℝ≥0∞) := by
    ext x; rfl
  have hw_meas : Measurable w :=
    ((Real.continuous_exp.measurable.comp hφ_meas).div_const Z).real_toNNReal
  dsimp only [ν]
  rw [hw_eq, integral_withDensity_eq_integral_smul hw_meas]
  have hfun : (fun x ↦ (w x : ℝ) • g x) = fun x ↦ (Real.exp (φ x) * g x) / Z := by
    ext x
    have hnn : 0 ≤ Real.exp (φ x) / Z := div_nonneg (Real.exp_nonneg _) hZ_pos.le
    change (w x : ℝ) * g x = (Real.exp (φ x) * g x) / Z
    rw [show (w x : ℝ) = Real.exp (φ x) / Z from Real.coe_toNNReal _ hnn, div_mul_eq_mul_div]
  change ∫ x, (w x : ℝ) • g x ∂μ = _
  rw [hfun, integral_div]

/-- Variance lower bound under bounded exponential tilting `|φ| ≤ M`:
`exp (-2 * M) * Var[id; μ] ≤ Var[id; ν]`. -/
theorem variance_expTilted_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M B0 : ℝ} (hφ_bd : ∀ x, |φ x| ≤ M)
    (hsupp : ∀ᵐ x ∂μ, |x| ≤ B0) :
    let Z := ∫ x, Real.exp (φ x) ∂μ
    let ν := μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (φ x) / Z)
    Real.exp (-2 * M) * Var[id; μ] ≤ Var[id; ν] := by
  intro Z ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_expTilted hφ_meas hφ_bd
  have hφ_int := integrable_exp_of_abs_le (μ := μ) hφ_meas hφ_bd
  have hZ_le : Z ≤ Real.exp M :=
    (integral_mono hφ_int (integrable_const _) fun x ↦
      Real.exp_le_exp.mpr (abs_le.mp (hφ_bd x)).2).trans_eq (by simp)
  have hZ_pos : 0 < Z := integral_exp_pos_of_abs_le hφ_meas hφ_bd
  have hdens_ge : ∀ x, Real.exp (-2 * M) * Z ≤ Real.exp (φ x) := fun x ↦
    calc Real.exp (-2 * M) * Z ≤ Real.exp (-2 * M) * Real.exp M :=
          mul_le_mul_of_nonneg_left hZ_le (Real.exp_nonneg _)
      _ = Real.exp (-M) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (φ x) := Real.exp_le_exp.mpr (abs_le.mp (hφ_bd x)).1
  set c := ∫ x, x ∂ν
  set B1 := max B0 0
  have hid_int1 : Integrable (fun x : ℝ ↦ x) μ :=
    Integrable.of_bound aestronglyMeasurable_id B1
      (hsupp.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx.trans (le_max_left _ _))
  have hid_int2 : Integrable (fun x : ℝ ↦ (x - c) ^ 2) μ :=
    Integrable.of_bound ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
      ((B1 + |c|) ^ 2) (hsupp.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub x c).trans (add_le_add (hx.trans (le_max_left _ _)) le_rfl)) 2)
  have hvar_μ_le : Var[id; μ] ≤ ∫ x, (x - c) ^ 2 ∂μ := by
    rw [variance_eq_integral aemeasurable_id]
    set m0 := ∫ y, y ∂μ
    have h2 : Integrable (fun x : ℝ ↦ (x - m0) ^ 2) μ :=
      Integrable.of_bound ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
        ((B1 + |m0|) ^ 2) (hsupp.mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add (hx.trans (le_max_left _ _)) le_rfl)) 2)
    have h3 : Integrable (fun x : ℝ ↦ x - m0) μ := hid_int1.sub (integrable_const _)
    have hexp : ∫ x, (x - c) ^ 2 ∂μ = (∫ x, (x - m0) ^ 2 ∂μ) + (m0 - c) ^ 2 := by
      have h1 : (fun x : ℝ ↦ (x - c) ^ 2) =
          fun x ↦ (x - m0) ^ 2 + 2 * (m0 - c) * (x - m0) + (m0 - c) ^ 2 := by ext x; ring
      have h23 : Integrable (fun x : ℝ ↦ (x - m0) ^ 2 + 2 * (m0 - c) * (x - m0)) μ :=
        h2.add (h3.const_mul _)
      rw [h1, integral_add h23 (integrable_const _), integral_add h2 (h3.const_mul _),
        integral_const_mul, integral_sub hid_int1 (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self, mul_zero, add_zero, integral_const, probReal_univ,
        one_smul]
    change ∫ x, (x - m0) ^ 2 ∂μ ≤ _
    linarith [sq_nonneg (m0 - c)]
  have hvar_ν : Var[id; ν] = (∫ x, Real.exp (φ x) * (x - c) ^ 2 ∂μ) / Z := by
    rw [variance_eq_integral aemeasurable_id]
    exact integral_expTilted hφ_meas hφ_bd (fun x ↦ (x - c) ^ 2)
  rw [hvar_ν, le_div_iff₀ hZ_pos]
  calc Real.exp (-2 * M) * Var[id; μ] * Z
      ≤ Real.exp (-2 * M) * (∫ x, (x - c) ^ 2 ∂μ) * Z :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hvar_μ_le (Real.exp_nonneg _)) hZ_pos.le
    _ = ∫ x, (Real.exp (-2 * M) * Z) * (x - c) ^ 2 ∂μ := by rw [integral_const_mul]; ring
    _ ≤ ∫ x, Real.exp (φ x) * (x - c) ^ 2 ∂μ := by
        refine integral_mono (hid_int2.const_mul _) ?_ fun x ↦
          mul_le_mul_of_nonneg_right (hdens_ge x) (sq_nonneg _)
        refine Integrable.mono' (hid_int2.const_mul (Real.exp M))
          ((Real.continuous_exp.measurable.comp hφ_meas).mul
            ((continuous_id.sub continuous_const).pow 2).measurable).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp (hφ_bd x)).2) (sq_nonneg _)

/-- Berry–Esseen interval probability bound for a `k`-fold i.i.d. product measure `Measure.pi ν`. -/
theorem pi_interval_prob_le_berryEsseen {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {k : ℕ} (hk : 1 ≤ k) {B0 : ℝ} (hν_supp : ∀ᵐ u ∂ν, |u| ≤ B0)
    (hν_var_pos : 0 < Var[id; ν]) {δ : ℝ} (hδ : 0 < δ) (u0 : ℝ) :
    let Pν := Measure.pi (fun _ : Fin k ↦ ν)
    let σν := Real.sqrt ((k : ℝ) * Var[id; ν])
    Pν.real {y : Fin k → ℝ | u0 ≤ ∑ i, y i ∧ ∑ i, y i < u0 + δ} ≤
      δ / σν + 54 * ((k : ℝ) * ∫ u, |u - ν[id]| ^ 3 ∂ν) / σν ^ 3 := by
  intro Pν σν
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hσν_pos : 0 < σν := Real.sqrt_pos.mpr (mul_pos hk_pos hν_var_pos)
  set B1 := max B0 0
  set mν : ℝ := ν[id]
  let W : ℕ → (Fin k → ℝ) → ℝ := fun j y ↦ if h : j < k then y ⟨j, h⟩ - mν else 0
  have hW_eq : ∀ j (hj : j < k), W j = fun y ↦ y ⟨j, hj⟩ - mν := fun j hj ↦ by
    ext y; simp only [W, hj, ↓reduceDIte]
  have hW_aem : ∀ j < k, AEMeasurable (W j) Pν := fun j hj ↦ by
    rw [hW_eq j hj]
    exact ((measurable_pi_apply (⟨j, hj⟩ : Fin k)).sub_const _).aemeasurable
  have hW_ind : iIndepFun ((Finset.range k).restrict W) Pν := by
    have hind_pi : iIndepFun (fun (i : Fin k) (y : Fin k → ℝ) ↦ y i - mν) Pν :=
      iIndepFun_pi (X := fun _ (u : ℝ) ↦ u - mν)
        (fun _ ↦ (measurable_id.sub_const _).aemeasurable)
    have heq : (Finset.range k).restrict W =
        fun j : Finset.range k ↦
          (fun (y : Fin k → ℝ) ↦ y ⟨j.val, Finset.mem_range.mp j.property⟩ - mν) := by
      funext j
      change W j.val = _
      exact hW_eq j.val (Finset.mem_range.mp j.property)
    rw [heq]
    exact hind_pi.precomp (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))
  have hmp_coord : ∀ i : Fin k, MeasurePreserving (fun y : Fin k → ℝ ↦ y i) Pν ν :=
    fun i ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ ν) i
  have hW_int3 : ∀ j < k, Integrable (fun y ↦ |W j y| ^ 3) Pν := fun j hj ↦ by
    rw [hW_eq j hj]
    have hci : Integrable (fun u : ℝ ↦ |u - mν| ^ 3) ν :=
      Integrable.of_bound ((continuous_id.sub continuous_const).abs.pow 3).aestronglyMeasurable
        ((B1 + |mν|) ^ 3) (hν_supp.mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add (hu.trans (le_max_left _ _)) le_rfl)) 3)
    exact (hmp_coord ⟨j, hj⟩).integrable_comp_of_integrable hci
  have hW_mean : ∀ j < k, ∫ y, W j y ∂Pν = 0 := fun j hj ↦ by
    rw [hW_eq j hj]
    have hcomp : ∫ y : Fin k → ℝ, (y ⟨j, hj⟩ - mν) ∂Pν = ∫ u : ℝ, (u - mν) ∂ν := by
      have hm := integral_map (μ := Pν) (φ := fun y : Fin k → ℝ ↦ y ⟨j, hj⟩)
        (f := fun u : ℝ ↦ u - mν) (measurable_pi_apply _).aemeasurable
        (continuous_id.sub continuous_const).aestronglyMeasurable
      rw [(hmp_coord ⟨j, hj⟩).map_eq] at hm
      exact hm.symm
    rw [hcomp]
    have hν_int1 : Integrable (fun u : ℝ ↦ u) ν :=
      Integrable.of_bound aestronglyMeasurable_id B1
        (hν_supp.mono fun u hu ↦ by rw [Real.norm_eq_abs]; exact hu.trans (le_max_left _ _))
    rw [integral_sub hν_int1 (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self mν
  have hW_sq : ∀ j < k, ∫ y, W j y ^ 2 ∂Pν = Var[id; ν] := fun j hj ↦ by
    rw [hW_eq j hj]
    have hcomp : ∫ y : Fin k → ℝ, (y ⟨j, hj⟩ - mν) ^ 2 ∂Pν = ∫ u : ℝ, (u - mν) ^ 2 ∂ν := by
      have hm := integral_map (μ := Pν) (φ := fun y : Fin k → ℝ ↦ y ⟨j, hj⟩)
        (f := fun u : ℝ ↦ (u - mν) ^ 2) (measurable_pi_apply _).aemeasurable
        ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
      rw [(hmp_coord ⟨j, hj⟩).map_eq] at hm
      exact hm.symm
    rw [hcomp, variance_eq_integral aemeasurable_id]
    rfl
  have hW_B : ∑ j ∈ Finset.range k, ∫ y, W j y ^ 2 ∂Pν = (k : ℝ) * Var[id; ν] := by
    rw [Finset.sum_congr rfl fun j hj ↦ hW_sq j (Finset.mem_range.mp hj), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  have hW_B_pos : 0 < ∑ j ∈ Finset.range k, ∫ y, W j y ^ 2 ∂Pν :=
    hW_B.symm ▸ mul_pos hk_pos hν_var_pos
  have hW_cube_sum : ∑ j ∈ Finset.range k, ∫ y, |W j y| ^ 3 ∂Pν =
      (k : ℝ) * ∫ u, |u - mν| ^ 3 ∂ν := by
    have hterm : ∀ j ∈ Finset.range k, ∫ y, |W j y| ^ 3 ∂Pν = ∫ u, |u - mν| ^ 3 ∂ν := fun j hj ↦ by
      rw [hW_eq j (Finset.mem_range.mp hj)]
      have hm := integral_map (μ := Pν) (φ := fun y : Fin k → ℝ ↦ y ⟨j, Finset.mem_range.mp hj⟩)
        (f := fun u : ℝ ↦ |u - mν| ^ 3) (measurable_pi_apply _).aemeasurable
        ((continuous_id.sub continuous_const).abs.pow 3).aestronglyMeasurable
      rw [(hmp_coord ⟨j, Finset.mem_range.mp hj⟩).map_eq] at hm
      exact hm.symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set z2 := (u0 + δ - (k : ℝ) * mν) / σν
  set z_lo := (u0 - δ - (k : ℝ) * mν) / σν
  have hsum_W : ∀ y : Fin k → ℝ,
      ∑ j ∈ Finset.range k, W j y = (∑ i : Fin k, y i) - (k : ℝ) * mν := fun y ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [W, Fin.isLt, ↓reduceDIte, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let S_std : (Fin k → ℝ) → ℝ := fun y ↦ σν⁻¹ * ∑ j ∈ Finset.range k, W j y
  have hsub_diff : {y : Fin k → ℝ | u0 ≤ ∑ i, y i ∧ ∑ i, y i < u0 + δ} ⊆
      {y : Fin k → ℝ | S_std y ≤ z2} \ {y : Fin k → ℝ | S_std y ≤ z_lo} := by
    intro y ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, S_std, hsum_W, z2, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) hσν_pos.le
    · simp only [Set.mem_ofPred_eq, not_le, S_std, hsum_W, z_lo, inv_mul_eq_div]
      exact div_lt_div_of_pos_right (by linarith) hσν_pos
  have hsub_le : {y : Fin k → ℝ | S_std y ≤ z_lo} ⊆ {y : Fin k → ℝ | S_std y ≤ z2} :=
    fun _ hy ↦ hy.trans (div_le_div_of_nonneg_right (by linarith) hσν_pos.le)
  have hmeas_zlo : MeasurableSet {y : Fin k → ℝ | S_std y ≤ z_lo} :=
    measurableSet_le ((Finset.measurable_sum _ fun j hj ↦ by
      rw [hW_eq j (Finset.mem_range.mp hj)]
      exact (measurable_pi_apply _).sub_const _).const_mul _) measurable_const
  have hP_diff : Pν.real {y : Fin k → ℝ | u0 ≤ ∑ i, y i ∧ ∑ i, y i < u0 + δ} ≤
      Pν.real {y : Fin k → ℝ | S_std y ≤ z2} - Pν.real {y : Fin k → ℝ | S_std y ≤ z_lo} :=
    (measureReal_mono hsub_diff).trans_eq (measureReal_sdiff hsub_le hmeas_zlo)
  have hbe_z2 := abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hW_aem hW_ind hW_int3 hW_mean hW_B_pos z2
  have hbe_zlo := abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hW_aem hW_ind hW_int3 hW_mean hW_B_pos z_lo
  simp only [hW_B, hW_cube_sum] at hbe_z2 hbe_zlo
  change |Pν.real {y | S_std y ≤ z2} - cdf (gaussianReal 0 1) z2| ≤ _ at hbe_z2
  change |Pν.real {y | S_std y ≤ z_lo} - cdf (gaussianReal 0 1) z_lo| ≤ _ at hbe_zlo
  have hcdf_diff : cdf (gaussianReal 0 1) z2 - cdf (gaussianReal 0 1) z_lo ≤ δ / σν := by
    have h1 : cdf (gaussianReal 0 1) z2 - cdf (gaussianReal 0 1) z_lo =
        gaussianQ z_lo - gaussianQ z2 := by
      rw [gaussianQ_eq_one_sub_cdf z_lo, gaussianQ_eq_one_sub_cdf z2]; ring
    rw [h1, gaussianQ_eq_half_sub_intervalIntegral z_lo, gaussianQ_eq_half_sub_intervalIntegral z2]
    have hle : z_lo ≤ z2 := div_le_div_of_nonneg_right (by linarith) hσν_pos.le
    have hsub_int : (1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ u in (0 : ℝ)..z_lo, Real.exp (-u ^ 2 / 2)) -
        (1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..z2, Real.exp (-u ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in z_lo..z2, Real.exp (-u ^ 2 / 2) := by
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) volume 0 z_lo :=
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) volume z_lo z2 :=
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).intervalIntegrable _ _
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hfactor : (1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ u in (0 : ℝ)..z_lo, Real.exp (-u ^ 2 / 2)) -
          (1 / 2 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..z2, Real.exp (-u ^ 2 / 2)) =
          (Real.sqrt (2 * Real.pi))⁻¹ * ((∫ u in (0 : ℝ)..z2, Real.exp (-u ^ 2 / 2)) -
            ∫ u in (0 : ℝ)..z_lo, Real.exp (-u ^ 2 / 2)) := by ring
      rw [hfactor]; congr 1; linarith
    rw [hsub_int]
    have hint_le : ∫ u in z_lo..z2, Real.exp (-u ^ 2 / 2) ≤ z2 - z_lo := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hle
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).intervalIntegrable _ _)
        intervalIntegrable_const (fun u _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using h
    have hsp_ge2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_two (by positivity)]; linarith [Real.pi_gt_three]
    have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [one_div, inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) two_pos]; exact hsp_ge2
    have hz_diff : z2 - z_lo = 2 * (δ / σν) := by dsimp only [z2, z_lo]; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in z_lo..z2, Real.exp (-u ^ 2 / 2)
        ≤ (1 / 2) * (z2 - z_lo) :=
          mul_le_mul hinv_le hint_le
            (intervalIntegral.integral_nonneg hle fun _ _ ↦ Real.exp_nonneg _) (by norm_num)
      _ = δ / σν := by rw [hz_diff]; ring
  have hrpow : ((k : ℝ) * Var[id; ν]) ^ (-(3 / 2 : ℝ)) = (σν ^ 3)⁻¹ := by
    have hpos : 0 < (k : ℝ) * Var[id; ν] := mul_pos hk_pos hν_var_pos
    rw [show (-(3 / 2 : ℝ)) = (1 / 2 : ℝ) * (-3 : ℝ) by ring, Real.rpow_mul hpos.le,
      ← Real.sqrt_eq_rpow]
    change σν ^ (-3 : ℝ) = (σν ^ 3)⁻¹
    rw [Real.rpow_neg hσν_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow] at hbe_z2 hbe_zlo
  have h1 := (abs_le.mp hbe_z2).2
  have h2 := (abs_le.mp hbe_zlo).1
  have halg : 2 * (27 * (σν ^ 3)⁻¹ * ((k : ℝ) * ∫ u, |u - mν| ^ 3 ∂ν)) =
      54 * ((k : ℝ) * ∫ u, |u - mν| ^ 3 ∂ν) / σν ^ 3 := by ring
  linarith

/-- Geometric slab integral bound on `{t ≤ ∑ y_i}` under a probability measure `Pν`. -/
theorem setIntegral_exp_slab_le {k : ℕ} {Pν : Measure (Fin k → ℝ)} [IsProbabilityMeasure Pν]
    {t lam A : ℝ} (hlam : 0 < lam)
    (hslab : ∀ j : ℕ,
      Pν.real {y : Fin k → ℝ | t + (j : ℝ) * lam⁻¹ ≤ ∑ i, y i ∧
        ∑ i, y i < t + ((j + 1 : ℕ) : ℝ) * lam⁻¹} ≤ A) :
    ∫ y in {y : Fin k → ℝ | t ≤ ∑ i, y i},
      Real.exp (-(lam * ((∑ i, y i) - t))) ∂Pν ≤ (Real.exp 1 / (Real.exp 1 - 1)) * A := by
  let S : ℕ → Set (Fin k → ℝ) := fun j ↦
    {y : Fin k → ℝ | t + (j : ℝ) * lam⁻¹ ≤ ∑ i, y i ∧
      ∑ i, y i < t + ((j + 1 : ℕ) : ℝ) * lam⁻¹}
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦
    (measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).inter
    (measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro j₁ j₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt) : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ)) hinv.le
      linarith [hy₁.2, hy₂.1]
    · have := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hgt) : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ)) hinv.le
      linarith [hy₂.2, hy₁.1]
  have hunion : {y : Fin k → ℝ | t ≤ ∑ i, y i} = ⋃ j : ℕ, S j := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · intro hy
      set r := lam * ((∑ i, y i) - t)
      have hr : 0 ≤ r := mul_nonneg hlam.le (sub_nonneg.mpr hy)
      refine ⟨⌊r⌋₊, ?_, ?_⟩
      · have h2 := mul_le_mul_of_nonneg_right (Nat.floor_le hr) (inv_pos.mpr hlam).le
        have hr_inv : r * lam⁻¹ = (∑ i, y i) - t := by dsimp only [r]; field_simp [hlam.ne']
        linarith
      · have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one r) (inv_pos.mpr hlam)
        have hr_inv : r * lam⁻¹ = (∑ i, y i) - t := by dsimp only [r]; field_simp [hlam.ne']
        push_cast; linarith
    · rintro ⟨j, hj1, _⟩; linarith [mul_nonneg (Nat.cast_nonneg j) (inv_pos.mpr hlam).le]
  have hint_on : IntegrableOn (fun y : Fin k → ℝ ↦ Real.exp (-(lam * ((∑ i, y i) - t))))
      (⋃ j : ℕ, S j) Pν := by
    refine Integrable.of_bound
      ((Real.continuous_exp.measurable.comp (((Finset.measurable_sum _ fun i _ ↦
        measurable_pi_apply i).sub_const t).const_mul lam).neg).aestronglyMeasurable) 1 ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.iUnion hS_meas)] with y hy
    rw [← hunion] at hy
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hdiff_nn : 0 ≤ (∑ i, y i) - t := sub_nonneg.mpr hy
    exact Real.exp_le_one_iff.mpr (by nlinarith [hlam.le])
  rw [hunion, integral_iUnion hS_meas hS_disj hint_on]
  have hterm_le : ∀ j : ℕ,
      ∫ y in S j, Real.exp (-(lam * ((∑ i, y i) - t))) ∂Pν ≤ (Real.exp (-1)) ^ j * A := by
    intro j
    have hpt : ∀ y ∈ S j, Real.exp (-(lam * ((∑ i, y i) - t))) ≤ (Real.exp (-1)) ^ j := by
      intro y hy
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hsub : (j : ℝ) * lam⁻¹ ≤ (∑ i, y i) - t := by linarith [hy.1]
      have h2 := mul_le_mul_of_nonneg_left hsub hlam.le
      rw [show lam * ((j : ℝ) * lam⁻¹) = (j : ℝ) by field_simp [hlam.ne']] at h2
      linarith
    have hmono : ∫ y in S j, Real.exp (-(lam * ((∑ i, y i) - t))) ∂Pν ≤
        ∫ _y in S j, (Real.exp (-1)) ^ j ∂Pν :=
      setIntegral_mono_on (hint_on.mono_set (Set.subset_iUnion S j))
        (integrable_const _).integrableOn (hS_meas j) hpt
    rw [setIntegral_const, smul_eq_mul] at hmono
    exact hmono.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hslab j) (pow_nonneg (Real.exp_nonneg _) j))
  have hsumm_rhs : Summable (fun j : ℕ ↦ (Real.exp (-1)) ^ j * A) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_right A
  have hsumm_lhs : Summable (fun j : ℕ ↦ ∫ y in S j, Real.exp (-(lam * ((∑ i, y i) - t))) ∂Pν) :=
    (hasSum_integral_iUnion hS_meas hS_disj hint_on).summable
  calc ∑' j : ℕ, ∫ y in S j, Real.exp (-(lam * ((∑ i, y i) - t))) ∂Pν
      ≤ ∑' j : ℕ, (Real.exp (-1)) ^ j * A := hsumm_lhs.tsum_le_tsum hterm_le hsumm_rhs
    _ = (∑' j : ℕ, (Real.exp (-1)) ^ j) * A := tsum_mul_right
    _ = (1 - Real.exp (-1))⁻¹ * A := by
        rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))]
    _ = (Real.exp 1 / (Real.exp 1 - 1)) * A := by
        congr 1
        have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsub_ne : Real.exp 1 - 1 ≠ 0 := by linarith
        rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne', hsub_ne]

end TiltingAPI

end ProbabilityTheory
