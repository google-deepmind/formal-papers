module

public import PaperLib.NumberTheory.RiemannHypothesis.DensityHypothesis

import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.InghamContour
import PaperLib.NumberTheory.LFunctions.InghamDichotomy
import PaperLib.NumberTheory.LSeries.DirichletConvexity
import PaperLib.NumberTheory.LSeries.HybridLargeSieve
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Log

/-!
# Family Log-Power Zero-Density Estimate Near $\sigma = 1$

This module establishes, under standard Lean axioms, a family log-power zero-density theorem for
primitive nonprincipal Dirichlet $L$-functions near the line $\sigma = 1$:
there exist $B_1 \in \mathbb{N}$ and $C > 0$ such that for all $Q \ge 1$,
$99/100 \le \sigma \le 1$, and $T \ge 1$,
$$\sum_{1 \le q \le Q} \sum_{\substack{\chi \bmod q \\ \chi \text{ primitive},\, \chi \ne 1}}
  N(\sigma, T, \chi)
  \le C (\log(Q T + 2))^{B_1} (Q^2 T)^{5(1 - \sigma)}.$$

The proof combines:
1. Pointwise critical-line convexity
(`PaperLib.DirichletCharacter.exists_norm_LFunction_half_add_mul_I_le`)
   with the Gaussian zero-detection contour shift
   (`DirichletCharacter.norm_ingham_contour_left_integral_le_of_ne_one`) to eliminate Type II zeros
   completely for $\sigma \ge 99/100$ and large $R = Q^2 T$.
2. Dyadic decomposition of the Type I mollified Dirichlet polynomial together with
  `PaperLib.LargeSieve.largeValues_dyadic_divisorBound_le`, which raises each block $(M, 2M]$ to a
  power
   $k \in \{1, 2, 3, 4\}$ with $R \le M^k \le R^{21/10}$ and applies Gallagher's discrete
   $1$-separated hybrid multiplicative large sieve.
3. Unit-band zero-count multiplicity bounds
   (`DirichletCharacter.exists_dirichletZeroCount_unit_band_le`) via parity splitting on
   $\lfloor \mathrm{Im}\,\rho \rfloor$.

## Main declarations

- `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum`,
  `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum_def`: total zero-density sum over all
  nonprincipal primitive Dirichlet characters of conductor at most $Q$.
- `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum_nonneg`,
  `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum_eq_zero_of_one_le`,
  `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum_anti_sigma`,
  `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum_mono_T`: basic monotonicity and
  boundary API.
- `PaperLib.DirichletCharacter.exists_familyPrimitiveZeroDensitySum_highSigma_le`: family log-power
  zero-density bound for $99/100 \le \sigma \le 1$.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Finset MeasureTheory DirichletCharacter PaperLib

namespace PaperLib.DirichletCharacter

/-! ### Section 1: Family primitive zero-density sum and basic API -/

/-- Total number of zeros (counted with multiplicity) of `L(s, χ)` in the rectangle
`σ ≤ Re s < 1`, `|Im s| ≤ T`, summed over all nonprincipal primitive Dirichlet characters `χ` of
conductor `1 ≤ q ≤ Q`. -/
noncomputable def familyPrimitiveZeroDensitySum (Q : ℕ) (σ T : ℝ) : ℝ :=
  ∑ q ∈ (Icc 1 Q).attach,
    ∑ χ ∈ @Finset.filter (DirichletCharacter ℂ q.val) (fun χ ↦ χ.IsPrimitive ∧ χ ≠ 1)
        (Classical.decPred _) (univ : Finset (DirichletCharacter ℂ q.val)),
      (@zeroDensityCount q.val ⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩ χ σ T : ℝ)

/-- Definitional expansion of `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum`. -/
theorem familyPrimitiveZeroDensitySum_def (Q : ℕ) (σ T : ℝ) :
    familyPrimitiveZeroDensitySum Q σ T =
      ∑ q ∈ (Icc 1 Q).attach,
        ∑ χ ∈ @Finset.filter (DirichletCharacter ℂ q.val) (fun χ ↦ χ.IsPrimitive ∧ χ ≠ 1)
            (Classical.decPred _) (univ : Finset (DirichletCharacter ℂ q.val)),
          (@zeroDensityCount q.val ⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩ χ σ T : ℝ) := by
  rfl

/-- `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum` is nonnegative. -/
theorem familyPrimitiveZeroDensitySum_nonneg (Q : ℕ) (σ T : ℝ) :
    0 ≤ familyPrimitiveZeroDensitySum Q σ T := by
  classical
  rw [familyPrimitiveZeroDensitySum_def]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum` vanishes for `σ ≥ 1`. -/
theorem familyPrimitiveZeroDensitySum_eq_zero_of_one_le (Q : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) (T : ℝ) :
    familyPrimitiveZeroDensitySum Q σ T = 0 := by
  classical
  rw [familyPrimitiveZeroDensitySum_def]
  refine sum_eq_zero fun q _ ↦ sum_eq_zero fun χ _ ↦ ?_
  have : NeZero q.val := ⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩
  simp [zeroDensityCount_eq_zero_of_one_le χ hσ T]

/-- `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum` is antitone in `σ`. -/
theorem familyPrimitiveZeroDensitySum_anti_sigma (Q : ℕ) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (T : ℝ) :
    familyPrimitiveZeroDensitySum Q σ₂ T ≤ familyPrimitiveZeroDensitySum Q σ₁ T := by
  classical
  rw [familyPrimitiveZeroDensitySum_def, familyPrimitiveZeroDensitySum_def]
  refine sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ ?_
  have : NeZero q.val := ⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩
  exact Nat.cast_le.mpr (zeroDensityCount_anti_sigma χ hσ)

/-- `PaperLib.DirichletCharacter.familyPrimitiveZeroDensitySum` is monotone in `T`. -/
theorem familyPrimitiveZeroDensitySum_mono_T (Q : ℕ) (σ : ℝ) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    familyPrimitiveZeroDensitySum Q σ T₁ ≤ familyPrimitiveZeroDensitySum Q σ T₂ := by
  classical
  rw [familyPrimitiveZeroDensitySum_def, familyPrimitiveZeroDensitySum_def]
  refine sum_le_sum fun q _ ↦ sum_le_sum fun χ _ ↦ ?_
  have : NeZero q.val := ⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩
  exact Nat.cast_le.mpr (zeroDensityCount_mono_T χ hT)

private lemma exists_familyPrimitiveZeroDensitySum_trivial_le :
    ∃ C > 0, ∀ (Q : ℕ) (σ T : ℝ),
      1 ≤ Q → 0 < σ → 1 ≤ T →
        familyPrimitiveZeroDensitySum Q σ T ≤
          C * ((Q : ℝ) ^ 2 * T) * Real.log ((Q : ℝ) * (T + 4)) := by
  obtain ⟨C, hC, hbd⟩ := exists_zeroDensitySum_le_log
  refine ⟨C, hC, fun Q σ T hQ hσ hT ↦ ?_⟩
  classical
  rw [familyPrimitiveZeroDensitySum_def]
  have hcard : (((Icc 1 Q).attach).card : ℝ) = (Q : ℝ) := by
    rw [card_attach, Nat.card_Icc]; simp
  calc _ ≤ ∑ _q ∈ (Icc 1 Q).attach, C * (Q : ℝ) * T * Real.log ((Q : ℝ) * (T + 4)) := by
        refine sum_le_sum fun q _ ↦ ?_
        have : NeZero q.val := ⟨Nat.ne_of_gt (mem_Icc.mp q.property).1⟩
        have hq_lo : 1 ≤ q.val := (mem_Icc.mp q.property).1
        have hq_hi : q.val ≤ Q := (mem_Icc.mp q.property).2
        have hsub : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q.val)).filter
            (fun χ ↦ χ.IsPrimitive ∧ χ ≠ 1), (zeroDensityCount χ σ T : ℝ)) ≤
            zeroDensitySum q.val σ T := by
          rw [zeroDensitySum_def]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
        have hlog_mono : Real.log ((q.val : ℝ) * (T + 4)) ≤ Real.log ((Q : ℝ) * (T + 4)) := by
          refine Real.log_le_log (by positivity) ?_
          have hq_le : (q.val : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hq_hi
          nlinarith
        have hlog_nn : 0 ≤ Real.log ((q.val : ℝ) * (T + 4)) := by
          have hq1 : (1 : ℝ) ≤ (q.val : ℝ) := Nat.one_le_cast.mpr hq_lo
          exact Real.log_nonneg (by nlinarith)
        have hq_le : (q.val : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hq_hi
        calc _ ≤ zeroDensitySum q.val σ T := by convert hsub
          _ ≤ C * (q.val : ℝ) * T * Real.log ((q.val : ℝ) * (T + 4)) := hbd q.val σ T hσ hT
          _ ≤ C * (Q : ℝ) * T * Real.log ((Q : ℝ) * (T + 4)) := by gcongr
    _ = C * ((Q : ℝ) ^ 2 * T) * Real.log ((Q : ℝ) * (T + 4)) := by
        rw [sum_const, nsmul_eq_mul, hcard]; ring

/-! ### Section 2: Zero detection without Type II zeros -/

private lemma cpow_neg_mul_cpow_eq_div_cpow_neg {n : ℕ} (hn : 1 ≤ n) {Y : ℝ} (hY : 0 < Y)
    (w : ℂ) :
    (n : ℂ) ^ (-w) * (Y : ℂ) ^ w = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-w) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_pos : 0 < (n : ℝ) / Y := div_pos hn_pos hY
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hdiv_ne : (((n : ℝ) / Y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdiv_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hY_ne,
    Complex.cpow_def_of_ne_zero hdiv_ne, ← Complex.exp_add, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hY.le,
    ← Complex.ofReal_log hdiv_pos.le, Real.log_div hn_pos.ne' hY.ne']
  congr 1; push_cast; ring

private lemma ingham_right_line_expansion {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {X Y₁ : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y₁) {Y : ℝ} (hY : 1 ≤ Y) {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.re) :
    (2 * (Real.pi : ℂ))⁻¹ *
        (∫ t : ℝ,
          χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
              ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      inghamSmoothingWeight Y⁻¹ +
        (∑ n ∈ Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)) +
        ∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0 := by
  have hY_pos : 0 < Y := by linarith
  let w : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * Complex.I
  let K : ℝ → ℂ := fun t ↦ (Complex.exp (w t ^ 2) / w t) * (Y : ℂ) ^ w t
  let a : ℕ → ℂ := fun n ↦
    (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) * χ n
  let F : ℕ → ℝ → ℂ := fun n t ↦ if X < n then a n * (n : ℂ) ^ (-(ρ + w t)) * K t else 0
  have hK_int : Integrable K := by
    simpa only [K, w, Complex.ofReal_ofNat] using
      integrable_gaussianMellinKernel hY_pos (c := 2) (by norm_num)
  have hK_bd : ∀ t : ℝ, ‖K t‖ ≤ (Real.exp 4 * Y ^ 2 / 2) * Real.exp (-t ^ 2) := fun t ↦ by
    have h := norm_gaussianMellinKernel_le hY_pos (c := 2) (by norm_num) t
    simpa only [K, w, Complex.ofReal_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ 2 = 4 by norm_num, Real.rpow_two] using h
  have hF_bd : ∀ n : ℕ, ∀ t : ℝ,
      ‖F n t‖ ≤ (if X < n then
        (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-t ^ 2) else 0) := by
    intro n t
    by_cases hn : X < n
    · have hn1 : 1 ≤ n := by omega
      have hre : (ρ + w t).re = ρ.re + 2 := by simp [w]
      have ha_bd : ‖a n‖ ≤ (n : ℝ) := by
        dsimp only [a]; rw [norm_mul]
        exact (mul_le_mul (norm_inghamCoeff_divisor_part_le X n) (χ.norm_le_one n)
          (norm_nonneg _) (Nat.cast_nonneg _)).trans
          (by rw [mul_one]; exact Nat.cast_le.mpr (Nat.card_divisors_le_self n))
      have hnp : ‖(n : ℂ) ^ (-(ρ + w t))‖ ≤ (n : ℝ) ^ (-5 / 2 : ℝ) := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1), Complex.neg_re, hre]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        calc (n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + (-5 / 2 : ℝ)) := (Real.rpow_add hnpos _ _).symm
          _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
          _ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hnpos.le _
      simp only [F, hn, ↓reduceIte, norm_mul]
      calc ‖a n‖ * ‖(n : ℂ) ^ (-(ρ + w t))‖ * ‖K t‖
          ≤ ((n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ)) * ((Real.exp 4 * Y ^ 2 / 2) * Real.exp (-t ^ 2)) :=
            mul_le_mul (mul_le_mul ha_bd hnp (norm_nonneg _) (Nat.cast_nonneg n))
              (hK_bd t) (norm_nonneg _) (by positivity)
        _ = (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-t ^ 2) := by
            rw [hpow_eq]; ring
    · simp only [F, hn, ↓reduceIte, norm_zero, le_refl]
  have hw_cont : Continuous w := by fun_prop
  have hK_cont : Continuous K :=
    (Continuous.div (Complex.continuous_exp.comp (hw_cont.pow 2)) hw_cont fun t h0 ↦ by
      have := congrArg Complex.re h0; simp [w] at this).mul
      (continuous_iff_continuousAt.mpr fun t ↦
        (DifferentiableAt.const_cpow differentiableAt_id
          (Or.inl (Complex.ofReal_ne_zero.mpr hY_pos.ne'))).continuousAt.comp hw_cont.continuousAt)
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦ by
    by_cases hn : X < n
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hF_eq : F n = fun t ↦ a n * (n : ℂ) ^ (-(ρ + w t)) * K t := funext fun t ↦ by
        simp only [F, hn, ↓reduceIte]
      rw [hF_eq]
      refine (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)).mul hK_cont
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hn_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    · simp only [F, hn, ↓reduceIte]; exact continuous_const
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    have hgauss : Integrable fun t : ℝ ↦
        (if X < n then (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0) *
          Real.exp (-t ^ 2) := by
      simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    refine hgauss.mono' (hF_cont n).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have h1 := hF_bd n t; split_ifs at h1 ⊢ <;> simpa using h1
  have hgauss_val : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hF_sum_norm : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ := by
    have hmaj : Summable fun n : ℕ ↦
        (Real.exp 4 * Y ^ 2 / 2 * Real.sqrt Real.pi) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hmaj
    by_cases hn : X < n
    · have hgauss_int : Integrable fun t : ℝ ↦
          ((Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * Real.exp (-t ^ 2) := by
        simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
      calc ∫ t : ℝ, ‖F n t‖
          ≤ ∫ t : ℝ, ((Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
              Real.exp (-t ^ 2) :=
            MeasureTheory.integral_mono (hF_int n).norm hgauss_int fun t ↦ by
              have h1 := hF_bd n t; simp only [hn, ↓reduceIte] at h1; exact h1
        _ = (Real.exp 4 * Y ^ 2 / 2 * Real.sqrt Real.pi) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [MeasureTheory.integral_const_mul, hgauss_val]; ring
    · simp only [F, hn, ↓reduceIte, norm_zero, MeasureTheory.integral_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hpt : ∀ t : ℝ,
      χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) * K t =
        K t + ∑' n : ℕ, F n t := fun t ↦ by
    have hre : 1 < (ρ + w t).re := by simp [w]; linarith
    have hL_eq : χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) =
        1 + ∑' n : ℕ, if X < n then a n * (n : ℂ) ^ (-(ρ + w t)) else 0 :=
      eq_add_of_sub_eq' (by
        simpa only [add_comm (1 : ℂ), a] using
          LFunction_mul_truncatedMoebiusMollifier_sub_one_eq χ hX hre)
    rw [hL_eq, add_mul, one_mul]; congr 1; rw [← tsum_mul_right]
    exact tsum_congr fun n ↦ by dsimp only [F]; split_ifs <;> simp
  have htsum_int : Integrable fun t : ℝ ↦ ∑' n : ℕ, F n t := by
    let S_32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
    have hS32_sum : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    have hL_cont : Continuous fun t : ℝ ↦ χ.LFunction (ρ + w t) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hne : ρ + w t ≠ 1 := fun h ↦ by
          have hre := congrArg Complex.re h
          simp only [w, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.one_re] at hre
          linarith
        exact ContinuousAt.comp (g := χ.LFunction)
          (differentiableAt_LFunction χ _ (.inl hne)).continuousAt
          (continuous_const.add hw_cont).continuousAt
    have hM_cont : Continuous fun t : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w t) := by
      have hfn : (fun t : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w t)) = fun t ↦
          ∑ m ∈ Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-(ρ + w t)) :=
        funext fun t ↦ truncatedMoebiusMollifier_def χ X (ρ + w t)
      rw [hfn]
      refine continuous_finsetSum _ fun m hm ↦ ?_
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(mem_Icc.mp hm).1])
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    have hsum_cont : Continuous fun t : ℝ ↦ ∑' n : ℕ, F n t := by
      rw [show (fun t : ℝ ↦ ∑' n : ℕ, F n t) =
          fun t ↦ χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) * K t - K t from
        funext fun t ↦ eq_sub_of_add_eq' (hpt t).symm]
      exact ((hL_cont.mul hM_cont).mul hK_cont).sub hK_cont
    have hdom_int : Integrable fun t : ℝ ↦
        (Real.exp 4 * Y ^ 2 / 2 * S_32) * Real.exp (-t ^ 2) := by
      simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    refine hdom_int.mono' hsum_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have hterm_bd : ∀ n : ℕ, ‖F n t‖ ≤
        (Real.exp 4 * Y ^ 2 / 2 * Real.exp (-t ^ 2)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun n ↦ by
      have h1 := hF_bd n t; split_ifs at h1
      · exact h1.trans_eq (by ring)
      · exact h1.trans (by positivity)
    have hsumm_t : Summable fun n : ℕ ↦ ‖F n t‖ :=
      (hS32_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
    calc ‖∑' n : ℕ, F n t‖ ≤ ∑' n : ℕ, ‖F n t‖ := norm_tsum_le_tsum_norm hsumm_t
      _ ≤ ∑' n : ℕ, (Real.exp 4 * Y ^ 2 / 2 * Real.exp (-t ^ 2)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          hsumm_t.tsum_le_tsum hterm_bd (hS32_sum.mul_left _)
      _ = (Real.exp 4 * Y ^ 2 / 2 * S_32) * Real.exp (-t ^ 2) := by rw [tsum_mul_left]; ring
  have hexchange : ∑' n : ℕ, ∫ t : ℝ, F n t = ∫ t : ℝ, ∑' n : ℕ, F n t :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hterm_eq : ∀ n : ℕ, (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F n t) =
      if X < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0 := fun n ↦ by
    by_cases hn : X < n
    · have hn1 : 1 ≤ n := by omega
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hF_rw : (fun t : ℝ ↦ F n t) = fun t ↦
          (a n * (n : ℂ) ^ (-ρ)) *
            ((Complex.exp (w t ^ 2) / w t) * (((n : ℝ) / Y : ℝ) : ℂ) ^ (-w t)) := funext fun t ↦ by
        simp only [F, hn, ↓reduceIte, K]
        rw [show -(ρ + w t) = -ρ + (-w t) by ring, Complex.cpow_add _ _ hn_ne,
          ← cpow_neg_mul_cpow_eq_div_cpow_neg hn1 hY_pos (w t)]
        ring
      rw [hF_rw, MeasureTheory.integral_const_mul, inghamCoeff_def, inghamSmoothingWeight_def]
      simp only [hn, ↓reduceIte, a, w]; ring
    · simp only [F, hn, ↓reduceIte, MeasureTheory.integral_zero, mul_zero]
  have htsum_int_summ : Summable fun n : ℕ ↦ (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F n t) :=
    (hF_sum_norm.of_norm_bounded fun n ↦
      MeasureTheory.norm_integral_le_integral_norm (F n)).mul_left _
  let c : ℕ → ℂ := fun n ↦ inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)
  have hc_summ : Summable fun n : ℕ ↦ if X < n then c n else 0 := htsum_int_summ.congr hterm_eq
  have hfin_summ : Summable fun n : ℕ ↦ if n ∈ Ioc X Y₁ then c n else 0 :=
    summable_of_ne_finset_zero (s := Ioc X Y₁) fun _ h ↦ by simp [h]
  have hsplit_pt : ∀ n : ℕ,
      (if X < n then c n else 0) =
        (if n ∈ Ioc X Y₁ then c n else 0) + (if Y₁ < n then c n else 0) := fun n ↦ by
    by_cases h1 : X < n <;> by_cases h2 : n ≤ Y₁
    · simp [mem_Ioc, h1, h2, not_lt.mpr h2]
    · simp [mem_Ioc, h1, h2, Nat.lt_of_not_le h2]
    · simp [mem_Ioc, h1, h2, not_lt.mpr h2]
    · omega
  have htail_summ : Summable fun n : ℕ ↦ if Y₁ < n then c n else 0 := by
    rw [show (fun n : ℕ ↦ if Y₁ < n then c n else 0) =
        fun n ↦ (if X < n then c n else 0) - (if n ∈ Ioc X Y₁ then c n else 0) from
      funext fun n ↦ eq_sub_of_add_eq' (hsplit_pt n).symm]
    exact hc_summ.sub hfin_summ
  have hW_inv : (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, K t = inghamSmoothingWeight Y⁻¹ := by
    rw [inghamSmoothingWeight_eq_integral_inv (inv_pos.mpr hY_pos), inv_inv]
  have hint_split : (∫ t : ℝ,
      χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ, K t) + ∫ t : ℝ, ∑' n : ℕ, F n t := by
    rw [← MeasureTheory.integral_add hK_int htsum_int]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun t ↦ by simpa only [w, K, mul_assoc] using hpt t)
  have hfin_eq : (∑' n : ℕ, if n ∈ Ioc X Y₁ then c n else 0) = ∑ n ∈ Ioc X Y₁, c n :=
    (tsum_eq_sum fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn).trans
      (sum_congr rfl fun _ hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h)
  rw [hint_split, mul_add, hW_inv, ← hexchange, ← tsum_mul_left,
    tsum_congr hterm_eq, funext hsplit_pt, hfin_summ.tsum_add htail_summ, hfin_eq, add_assoc]

private lemma norm_ingham_tail_le {l : ℕ} (χ : DirichletCharacter ℂ l)
    {R : ℝ} (hR : 1 ≤ R) (X : ℕ) {ρ : ℂ} (hρ : 0 ≤ ρ.re) :
    ‖∑' n : ℕ,
        if ⌊R ^ (21 / 10 : ℝ)⌋₊ < n then
          inghamCoeff X (R ^ (2 : ℝ)) n * χ n * (n : ℂ) ^ (-ρ)
        else 0‖ ≤
      (Real.exp (100 ^ 2) * ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹) * R ^ (-(1 : ℝ)) := by
  have hR_pos : 0 < R := by linarith
  set Y : ℝ := R ^ (2 : ℝ)
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hR_pos _
  set Y₁ : ℕ := ⌊R ^ (21 / 10 : ℝ)⌋₊
  have hS2 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  have hterm : ∀ n : ℕ,
      ‖if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ ≤
        (Real.exp (100 ^ 2) * R ^ (-(1 : ℝ))) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := fun n ↦ by
    by_cases hn : Y₁ < n
    · have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn_gt : R ^ (21 / 10 : ℝ) < (n : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn)
      have hW_bd := norm_inghamSmoothingWeight_div_le_rpow hY_pos hn1 (A := 100) (by norm_num)
      have hdiv_bd : ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ ≤
          (n : ℝ) :=
        (norm_inghamCoeff_divisor_part_le X n).trans (Nat.cast_le.mpr (Nat.card_divisors_le_self n))
      have hnp : ‖(n : ℂ) ^ (-ρ)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith : -ρ.re ≤ 0)
      have hcoeff : ‖inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖ ≤
          Real.exp (100 ^ 2) * (n : ℝ) * (Y / (n : ℝ)) ^ (100 : ℝ) := by
        rw [inghamCoeff_def, norm_mul, norm_mul, norm_mul]
        calc _ ≤ (n : ℝ) * (Real.exp (100 ^ 2) * (Y / (n : ℝ)) ^ (100 : ℝ)) * 1 * 1 := by
              gcongr; exact χ.norm_le_one n
          _ = Real.exp (100 ^ 2) * (n : ℝ) * (Y / (n : ℝ)) ^ (100 : ℝ) := by ring
      have hpow_alg : (n : ℝ) * (Y / (n : ℝ)) ^ (100 : ℝ) =
          Y ^ (100 : ℝ) * (n : ℝ) ^ (-(97 : ℝ)) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [Real.div_rpow hY_pos.le hn_pos.le, ← Real.rpow_neg hn_pos.le (2 : ℝ)]
        have h1 : (n : ℝ) * (Y ^ (100 : ℝ) / (n : ℝ) ^ (100 : ℝ)) =
            Y ^ (100 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(100 : ℝ))) := by
          rw [Real.rpow_one, Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
        rw [h1, ← Real.rpow_add hn_pos, mul_assoc, ← Real.rpow_add hn_pos]; congr 2; norm_num
      have hn_rpow : (n : ℝ) ^ (-(97 : ℝ)) ≤ (R ^ (21 / 10 : ℝ)) ^ (-(97 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR_pos _) hn_gt.le (by norm_num)
      have hYR : Y ^ (100 : ℝ) * (R ^ (21 / 10 : ℝ)) ^ (-(97 : ℝ)) ≤ R ^ (-(1 : ℝ)) := by
        dsimp only [Y]; rw [← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hR_pos.le,
          ← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
      calc ‖inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖
          ≤ Real.exp (100 ^ 2) * (Y ^ (100 : ℝ) * (n : ℝ) ^ (-(97 : ℝ)) *
              ((n : ℝ) ^ (2 : ℝ))⁻¹) := by rw [← hpow_alg]; exact hcoeff.trans_eq (by ring)
        _ ≤ Real.exp (100 ^ 2) * (Y ^ (100 : ℝ) * (R ^ (21 / 10 : ℝ)) ^ (-(97 : ℝ)) *
              ((n : ℝ) ^ (2 : ℝ))⁻¹) := by gcongr
        _ ≤ Real.exp (100 ^ 2) * (R ^ (-(1 : ℝ)) * ((n : ℝ) ^ (2 : ℝ))⁻¹) := by gcongr
        _ = (Real.exp (100 ^ 2) * R ^ (-(1 : ℝ))) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, norm_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hsumm : Summable fun n : ℕ ↦
      ‖if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ :=
    (hS2.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc _ ≤ ∑' n : ℕ, ‖if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' n : ℕ, (Real.exp (100 ^ 2) * R ^ (-(1 : ℝ))) * ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
        hsumm.tsum_le_tsum hterm (hS2.mul_left _)
    _ = (Real.exp (100 ^ 2) * ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹) * R ^ (-(1 : ℝ)) := by
        rw [tsum_mul_left]; ring

private lemma exists_norm_ingham_left_integral_le :
    ∃ C_L > (0 : ℝ), ∀ {Q q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} {ρ : ℂ},
      1 ≤ Q → 1 ≤ q → q ≤ Q → 1 ≤ T → χ.IsPrimitive → χ ≠ 1 →
      99 / 100 ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ T →
        let R : ℝ := (Q : ℝ) ^ 2 * T
        let X : ℕ := ⌈R ^ (1 / 4 : ℝ)⌉₊
        let Y : ℝ := R ^ (2 : ℝ)
        ‖(2 * (Real.pi : ℂ))⁻¹ *
          ∫ t : ℝ,
            χ.LFunction (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              truncatedMoebiusMollifier χ X
                (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              (Complex.exp ((((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
                (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
              (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_L * R ^ (-(7 / 25 : ℝ)) := by
  obtain ⟨C_c, hCc_pos, hCc⟩ := exists_norm_LFunction_half_add_mul_I_le (η := 1 / 10)
    (by norm_num) (by norm_num)
  set J₀ : ℝ := ∫ t : ℝ, 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hJ₀_int : Integrable fun t : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  have hJ₀_pos : 0 < J₀ := by
    have hval : ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.sqrt (Real.pi / (1 / 2)) := by
      simpa only [neg_mul] using integral_gaussian (1 / 2 : ℝ)
    dsimp only [J₀]; rw [MeasureTheory.integral_const_mul, hval]; positivity
  refine ⟨(2 * Real.pi)⁻¹ * (16 * C_c * Real.exp 1 * J₀), by positivity, ?_⟩
  intro Q q _ χ T ρ hQ hq1 hqQ hT hprim hne hre_lo hre_hi him
  dsimp only
  set R : ℝ := (Q : ℝ) ^ 2 * T
  set X : ℕ := ⌈R ^ (1 / 4 : ℝ)⌉₊
  set Y : ℝ := R ^ (2 : ℝ)
  set a : ℝ := 1 / 2 - ρ.re
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hR1 : 1 ≤ R := by dsimp only [R]; nlinarith
  have hR_pos : 0 < R := by linarith
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hR_pos _
  have ha_neg : a ≤ -(49 / 100 : ℝ) := by dsimp only [a]; linarith
  have ha_lo : -(1 / 2 : ℝ) < a := by dsimp only [a]; linarith
  have ha_ne : a ≠ 0 := by linarith
  have ha_abs : 1 / 4 ≤ |a| := by rw [abs_of_neg (by linarith)]; linarith
  have ha_sq : a ^ 2 ≤ 1 := by nlinarith
  have hX_le : (X : ℝ) ≤ 2 * R ^ (1 / 4 : ℝ) := by
    have h1 : (X : ℝ) < R ^ (1 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ R ^ (1 / 4 : ℝ) := Real.one_le_rpow hR1 (by norm_num)
    linarith
  have hq_le_Rhalf : (q : ℝ) ≤ R ^ (1 / 2 : ℝ) := by
    have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hqQ
    have hQ_sq : (Q : ℝ) ^ 2 ≤ R := by dsimp only [R]; nlinarith
    calc (q : ℝ) ≤ (Q : ℝ) := hq_le_Q
      _ = ((Q : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Q)]; norm_num
      _ ≤ R ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) hQ_sq (by norm_num)
  have hshift : ∀ t : ℝ, ρ + ((a : ℂ) + (t : ℂ) * Complex.I) =
      (1 / 2 : ℂ) + ((ρ.im + t : ℝ) : ℂ) * Complex.I := fun t ↦ by
    apply Complex.ext <;> simp [a]
  let f : ℝ → ℂ := fun t ↦
    χ.LFunction (ρ + ((a : ℂ) + (t : ℂ) * Complex.I)) *
      truncatedMoebiusMollifier χ X (ρ + ((a : ℂ) + (t : ℂ) * Complex.I)) *
      (Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((a : ℂ) + (t : ℂ) * Complex.I)) *
      (Y : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)
  set M_R : ℝ := 16 * C_c * Real.exp 1 * R ^ (-(7 / 25 : ℝ))
  have hpt : ∀ t : ℝ, ‖f t‖ ≤ M_R * (2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := fun t ↦ by
    have hL_bd : ‖χ.LFunction (ρ + ((a : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        2 * C_c * R ^ (9 / 20 : ℝ) * (1 + |t|) := by
      rw [hshift t]
      have h1 := hCc χ hprim hne (ρ.im + t)
      rw [show (1 / 4 : ℝ) + (1 / 10 : ℝ) / 2 = 3 / 10 by norm_num] at h1
      have hq310 : (q : ℝ) ^ (3 / 10 : ℝ) ≤ R ^ (3 / 20 : ℝ) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le_Rhalf (by norm_num)).trans
          (by rw [← Real.rpow_mul hR_pos.le]; norm_num)
      have hT_le_R : T ≤ R := by
        have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
        dsimp only [R]; nlinarith
      have harg : 1 + |ρ.im + t| ≤ 2 * R * (1 + |t|) := by
        have htri : |ρ.im + t| ≤ T + |t| := (abs_add_le _ _).trans (by linarith)
        nlinarith [abs_nonneg t]
      have h2pow : (2 : ℝ) ^ (3 / 10 : ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 10 : ℝ) ≤
            1)
      have h1t : (1 + |t|) ^ (3 / 10 : ℝ) ≤ 1 + |t| := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t|)
            (by norm_num : (3 / 10 : ℝ) ≤ 1)
      have ht310 : (1 + |ρ.im + t|) ^ (3 / 10 : ℝ) ≤ 2 * R ^ (3 / 10 : ℝ) * (1 + |t|) :=
        calc (1 + |ρ.im + t|) ^ (3 / 10 : ℝ)
            ≤ (2 * R * (1 + |t|)) ^ (3 / 10 : ℝ) :=
              Real.rpow_le_rpow (by positivity) harg (by norm_num)
          _ = (2 : ℝ) ^ (3 / 10 : ℝ) * R ^ (3 / 10 : ℝ) * (1 + |t|) ^ (3 / 10 : ℝ) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by norm_num) hR_pos.le]
          _ ≤ 2 * R ^ (3 / 10 : ℝ) * (1 + |t|) := by gcongr
      calc _ ≤ C_c * (q : ℝ) ^ (3 / 10 : ℝ) * (1 + |ρ.im + t|) ^ (3 / 10 : ℝ) := h1
        _ ≤ C_c * R ^ (3 / 20 : ℝ) * (2 * R ^ (3 / 10 : ℝ) * (1 + |t|)) := by gcongr
        _ = 2 * C_c * (R ^ (3 / 20 : ℝ) * R ^ (3 / 10 : ℝ)) * (1 + |t|) := by ring
        _ = 2 * C_c * R ^ (9 / 20 : ℝ) * (1 + |t|) := by
            rw [← Real.rpow_add hR_pos]; congr 2; norm_num
    have hM_bd : ‖truncatedMoebiusMollifier χ X (ρ + ((a : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        2 * R ^ (1 / 4 : ℝ) := by
      rw [hshift t]; exact (norm_truncatedMoebiusMollifier_le χ X (by simp)).trans hX_le
    have hK_bd : ‖(Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
          ((a : ℂ) + (t : ℂ) * Complex.I)) * (Y : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        4 * Real.exp 1 * R ^ (-(98 / 100 : ℝ)) * Real.exp (-t ^ 2) := by
      have h1 := norm_gaussianMellinKernel_le hY_pos ha_ne t
      have hYa : Y ^ a ≤ R ^ (-(98 / 100 : ℝ)) := by
        dsimp only [Y]; rw [← Real.rpow_mul hR_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
      have hexpa : Real.exp (a ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr ha_sq
      have hdiv : Real.exp (a ^ 2) * Y ^ a / |a| ≤ 4 * Real.exp 1 * R ^ (-(98 / 100 : ℝ)) := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < |a|)]
        have hmul := mul_le_mul hexpa hYa (Real.rpow_nonneg hY_pos.le a) (Real.exp_pos 1).le
        have hpos : 0 ≤ Real.exp 1 * R ^ (-(98 / 100 : ℝ)) := by positivity
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le)
    have ht_exp : (1 + |t|) * Real.exp (-t ^ 2) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      have h1t : 1 + |t| ≤ 2 * Real.exp ((1 / 2 : ℝ) * t ^ 2) := by
        have hsq : |t| ≤ 1 / 2 + (1 / 2 : ℝ) * t ^ 2 := by
          nlinarith [sq_nonneg (|t| - 1), sq_abs t]
        have hexp := Real.add_one_le_exp ((1 / 2 : ℝ) * t ^ 2)
        nlinarith [sq_nonneg t]
      calc (1 + |t|) * Real.exp (-t ^ 2)
          ≤ 2 * Real.exp ((1 / 2 : ℝ) * t ^ 2) * Real.exp (-t ^ 2) :=
            mul_le_mul_of_nonneg_right h1t (Real.exp_pos _).le
        _ = 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hpow_comb : R ^ (9 / 20 : ℝ) * R ^ (1 / 4 : ℝ) * R ^ (-(98 / 100 : ℝ)) =
        R ^ (-(7 / 25 : ℝ)) := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; norm_num
    dsimp only [f]
    rw [mul_assoc (χ.LFunction _ * _), norm_mul, norm_mul]
    calc _ ≤ (2 * C_c * R ^ (9 / 20 : ℝ) * (1 + |t|)) * (2 * R ^ (1 / 4 : ℝ)) *
            (4 * Real.exp 1 * R ^ (-(98 / 100 : ℝ)) * Real.exp (-t ^ 2)) := by gcongr
      _ = 16 * C_c * Real.exp 1 *
            (R ^ (9 / 20 : ℝ) * R ^ (1 / 4 : ℝ) * R ^ (-(98 / 100 : ℝ))) *
            ((1 + |t|) * Real.exp (-t ^ 2)) := by ring
      _ = M_R * ((1 + |t|) * Real.exp (-t ^ 2)) := by rw [hpow_comb]
      _ ≤ M_R * (2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left ht_exp (by positivity)
  have hf_meas : AEStronglyMeasurable f volume := by
    have hL_cont : Continuous fun t : ℝ ↦ χ.LFunction (ρ + ((a : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [show (fun t : ℝ ↦ χ.LFunction (ρ + ((a : ℂ) + (t : ℂ) * Complex.I))) =
          fun t : ℝ ↦ χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + t : ℝ) : ℂ) * Complex.I) from
        funext fun t ↦ by rw [hshift t]]
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hne1 : (1 / 2 : ℂ) + ((ρ.im + t : ℝ) : ℂ) * Complex.I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      exact ContinuousAt.comp (g := χ.LFunction)
        (differentiableAt_LFunction χ _ (.inl hne1)).continuousAt (by fun_prop)
    have hM_cont : Continuous fun t : ℝ ↦
        truncatedMoebiusMollifier χ X (ρ + ((a : ℂ) + (t : ℂ) * Complex.I)) := by
      rw [show (fun t : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + ((a : ℂ) + (t : ℂ) * Complex.I))) =
          fun t : ℝ ↦ ∑ m ∈ Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * χ m *
            (m : ℂ) ^ (-(ρ + ((a : ℂ) + (t : ℂ) * Complex.I))) from
        funext fun t ↦ truncatedMoebiusMollifier_def χ X _]
      refine continuous_finsetSum _ fun m hm ↦ ?_
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(mem_Icc.mp hm).1])
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).continuousAt.comp
        (by fun_prop)
    have hw_cont : Continuous fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I := by fun_prop
    have hK_cont : Continuous fun t : ℝ ↦
        (Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((a : ℂ) + (t : ℂ) * Complex.I)) *
          (Y : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I) :=
      (Continuous.div (Complex.continuous_exp.comp (hw_cont.pow 2)) hw_cont fun t h0 ↦ by
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at this
        exact ha_ne this).mul
        (continuous_iff_continuousAt.mpr fun t ↦
          (DifferentiableAt.const_cpow differentiableAt_id
            (Or.inl (Complex.ofReal_ne_zero.mpr hY_pos.ne'))).continuousAt.comp
            hw_cont.continuousAt)
    have hf_cont : Continuous f := by
      rw [show f = fun t : ℝ ↦ (χ.LFunction (ρ + ((a : ℂ) + (t : ℂ) * Complex.I)) *
          truncatedMoebiusMollifier χ X (ρ + ((a : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((a : ℂ) + (t : ℂ) * Complex.I)) *
            (Y : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) from funext fun t ↦ by dsimp only [f]; ring]
      exact (hL_cont.mul hM_cont).mul hK_cont
    exact hf_cont.aestronglyMeasurable
  have hf_int : Integrable f :=
    (hJ₀_int.const_mul M_R).mono' hf_meas (Filter.Eventually.of_forall hpt)
  have hint_bd : ‖∫ t : ℝ, f t‖ ≤ M_R * J₀ :=
    (MeasureTheory.norm_integral_le_integral_norm f).trans
      ((MeasureTheory.integral_mono hf_int.norm (hJ₀_int.const_mul M_R) hpt).trans_eq
        (MeasureTheory.integral_const_mul M_R _))
  have hpref : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  calc ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, f t‖
      = (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, f t‖ := by rw [norm_mul, hpref]
    _ ≤ (2 * Real.pi)⁻¹ * (M_R * J₀) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (2 * Real.pi)⁻¹ * (16 * C_c * Real.exp 1 * J₀) * R ^ (-(7 / 25 : ℝ)) := by
        dsimp only [M_R]; ring

private lemma exists_zero_detection_typeI_only :
    ∃ R₀ : ℝ, 10000 ≤ R₀ ∧ ∀ {Q q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ T : ℝ} {ρ : ℂ},
      1 ≤ Q → 1 ≤ q → q ≤ Q → 99 / 100 ≤ σ → σ ≤ 1 → 1 ≤ T →
      R₀ ≤ (Q : ℝ) ^ 2 * T → χ.IsPrimitive → χ ≠ 1 → ρ ∈ zeroDensityFinset χ σ T →
        let R : ℝ := (Q : ℝ) ^ 2 * T
        let X : ℕ := ⌈R ^ (1 / 4 : ℝ)⌉₊
        let Y : ℝ := R ^ (2 : ℝ)
        let Y₁ : ℕ := ⌊R ^ (21 / 10 : ℝ)⌋₊
        1 ≤ X ∧ X ≤ Y₁ ∧
          (1 / 4 : ℝ) ≤ ‖∑ n ∈ Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖ := by
  obtain ⟨C_L, hCL_pos, hCL⟩ := exists_norm_ingham_left_integral_le
  set C_T : ℝ := Real.exp (100 ^ 2) * ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  have hCT_nn : 0 ≤ C_T := mul_nonneg (Real.exp_pos _).le
    (tsum_nonneg fun n ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  set R₀ : ℝ := max 10000 (max (4 * Real.exp 1) (max (4 * C_T + 1) ((4 * C_L + 1) ^ (4 : ℕ))))
  refine ⟨R₀, le_max_left _ _, ?_⟩
  intro Q q _ χ σ T ρ hQ hq1 hqQ hσ_lo _hσ_hi hT hR_ge hprim hne hρ
  dsimp only
  set R : ℝ := (Q : ℝ) ^ 2 * T
  set X : ℕ := ⌈R ^ (1 / 4 : ℝ)⌉₊
  set Y : ℝ := R ^ (2 : ℝ)
  set Y₁ : ℕ := ⌊R ^ (21 / 10 : ℝ)⌋₊
  have hR10000 : 10000 ≤ R := (le_max_left _ _).trans hR_ge
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hR1 (by norm_num)
  have hX1 : 1 ≤ X :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hR_pos _)).ne'
  have hXY₁ : X ≤ Y₁ := by
    have hX_lt : (X : ℝ) < R ^ (1 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hR14 : R ^ (1 / 4 : ℝ) ≤ R := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hR2_le : R ^ 2 ≤ R ^ (21 / 10 : ℝ) := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    exact Nat.le_floor (by nlinarith)
  refine ⟨hX1, hXY₁, ?_⟩
  rcases (mem_zeroDensityFinset).mp hρ with ⟨hL, _, hre_hi, hre_lo, him⟩
  have hre_99 : 99 / 100 ≤ ρ.re := hσ_lo.trans hre_lo
  have hre_half : 1 / 2 < ρ.re := by linarith
  have hcontour := norm_ingham_contour_left_integral_le_of_ne_one hne X hY1 hL hre_half hre_hi
  rw [ingham_right_line_expansion χ hX1 hXY₁ hY1 hre_half.le] at hcontour
  have hW_err : ‖inghamSmoothingWeight Y⁻¹ - 1‖ ≤ 1 / 4 := by
    have hR_exp : 4 * Real.exp 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
    have hY_ge_R : R ≤ Y := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1 : ℝ) ≤ 2)
    refine (norm_inghamSmoothingWeight_inv_sub_one_le hY1).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < Y)]; linarith
  have htail_err : ‖∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ ≤
      1 / 4 := by
    have h1 := norm_ingham_tail_le χ hR1 X (by linarith)
    rw [Real.rpow_neg_one] at h1
    have hR_ct : 4 * C_T + 1 ≤ R :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hR_pos]; dsimp only [C_T] at hR_ct; linarith
  have hleft_err : ‖(2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ,
        χ.LFunction (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          truncatedMoebiusMollifier χ X (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          (Complex.exp ((((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
            (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 / 4 := by
    have h1 := hCL χ hQ hq1 hqQ hT hprim hne hre_99 hre_hi him
    have hR_cl : (4 * C_L + 1) ^ (4 : ℕ) ≤ R :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_ge
    have hpow14 : 4 * C_L + 1 ≤ R ^ (1 / 4 : ℝ) :=
      calc 4 * C_L + 1 = ((4 * C_L + 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ R ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hR_cl (by norm_num)
    have hneg : R ^ (-(7 / 25 : ℝ)) ≤ (R ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hR_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    refine h1.trans ((mul_le_mul_of_nonneg_left hneg hCL_pos.le).trans ?_)
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]; linarith
  set S_I : ℂ := ∑ n ∈ Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)
  set W_tail : ℂ := ∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0
  have hid : (1 : ℂ) = -(inghamSmoothingWeight Y⁻¹ - 1) +
      (inghamSmoothingWeight Y⁻¹ + S_I + W_tail) + (-S_I) + (-W_tail) := by ring
  have h1 : (1 : ℝ) ≤ ‖inghamSmoothingWeight Y⁻¹ - 1‖ +
      ‖inghamSmoothingWeight Y⁻¹ + S_I + W_tail‖ + ‖S_I‖ + ‖W_tail‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖-(inghamSmoothingWeight Y⁻¹ - 1) +
            (inghamSmoothingWeight Y⁻¹ + S_I + W_tail) + (-S_I) + (-W_tail)‖ := congrArg norm hid
      _ ≤ ‖-(inghamSmoothingWeight Y⁻¹ - 1) +
            (inghamSmoothingWeight Y⁻¹ + S_I + W_tail) + (-S_I)‖ + ‖-W_tail‖ := norm_add_le _ _
      _ ≤ ‖-(inghamSmoothingWeight Y⁻¹ - 1) +
            (inghamSmoothingWeight Y⁻¹ + S_I + W_tail)‖ + ‖-S_I‖ + ‖-W_tail‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖-(inghamSmoothingWeight Y⁻¹ - 1)‖ +
            ‖inghamSmoothingWeight Y⁻¹ + S_I + W_tail‖ + ‖-S_I‖ + ‖-W_tail‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖inghamSmoothingWeight Y⁻¹ - 1‖ +
            ‖inghamSmoothingWeight Y⁻¹ + S_I + W_tail‖ + ‖S_I‖ + ‖W_tail‖ := by simp only [norm_neg]
  linarith [hcontour.trans hleft_err]

/-! ### Section 3: 1-separated reduction, dyadic blocks, and main theorem -/

private lemma exists_zeroDensityCount_le_two_separated :
    ∃ C_u > (0 : ℝ), ∀ {Q q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ T : ℝ},
      1 ≤ Q → 1 ≤ q → q ≤ Q → 1 ≤ T → χ.IsPrimitive → χ ≠ 1 →
        ∃ S₀ S₁ : Finset ℂ,
          S₀ ⊆ zeroDensityFinset χ σ T ∧
          S₁ ⊆ zeroDensityFinset χ σ T ∧
          ((S₀ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|) ∧
          ((S₁ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|) ∧
          (zeroDensityCount χ σ T : ℝ) ≤
            C_u * Real.log ((Q : ℝ) * T + 2) * ((S₀.card : ℝ) + (S₁.card : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dirichletZeroCount_unit_band_le
  refine ⟨3 * C, by positivity, ?_⟩
  intro Q q _ χ σ T hQ hq1 hqQ hT hprim hne
  classical
  set Z : Finset ℂ := zeroDensityFinset χ σ T
  let I : Finset ℤ := Z.image (fun ρ ↦ ⌊ρ.im⌋)
  let I₀ : Finset ℤ := I.filter (fun n ↦ n % 2 = 0)
  let I₁ : Finset ℤ := I.filter (fun n ↦ n % 2 ≠ 0)
  have hnonempty : ∀ n ∈ I, (Z.filter (fun ρ ↦ ⌊ρ.im⌋ = n)).Nonempty := fun n hn ↦ by
    rcases mem_image.mp hn with ⟨ρ, hρZ, hρn⟩
    exact ⟨ρ, mem_filter.mpr ⟨hρZ, hρn⟩⟩
  let pick : ℤ → ℂ := fun n ↦
    if h : (Z.filter (fun ρ ↦ ⌊ρ.im⌋ = n)).Nonempty then h.choose else 0
  have hpick_mem : ∀ n ∈ I, pick n ∈ Z ∧ ⌊(pick n).im⌋ = n := fun n hn ↦ by
    have hne' := hnonempty n hn
    have hval : pick n = hne'.choose := by simp only [pick, hne', ↓reduceDIte]
    rw [hval]
    exact mem_filter.mp hne'.choose_spec
  let S₀ : Finset ℂ := I₀.image pick
  let S₁ : Finset ℂ := I₁.image pick
  have hS₀_sub : S₀ ⊆ Z := image_subset_iff.mpr fun n hn ↦ (hpick_mem n (mem_filter.mp hn).1).1
  have hS₁_sub : S₁ ⊆ Z := image_subset_iff.mpr fun n hn ↦ (hpick_mem n (mem_filter.mp hn).1).1
  have hsep_of : ∀ (J : Finset ℤ), J ⊆ I → (∀ n₁ ∈ J, ∀ n₂ ∈ J, n₁ ≠ n₂ → 2 ≤ |n₁ - n₂|) →
      ((J.image pick : Finset ℂ) : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im| := by
    intro J hJI hgap ρ₁ hρ₁ ρ₂ hρ₂ hneρ
    rcases mem_image.mp (Finset.mem_coe.mp hρ₁) with ⟨n₁, hn₁, rfl⟩
    rcases mem_image.mp (Finset.mem_coe.mp hρ₂) with ⟨n₂, hn₂, rfl⟩
    have hn_ne : n₁ ≠ n₂ := fun h ↦ hneρ (by rw [h])
    have h2 : (2 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by exact_mod_cast hgap n₁ hn₁ n₂ hn₂ hn_ne
    have hf1 := (hpick_mem n₁ (hJI hn₁)).2
    have hf2 := (hpick_mem n₂ (hJI hn₂)).2
    have h1_lo := Int.floor_le (pick n₁).im; rw [hf1] at h1_lo
    have h1_hi := Int.lt_floor_add_one (pick n₁).im; rw [hf1] at h1_hi
    have h2_lo := Int.floor_le (pick n₂).im; rw [hf2] at h2_lo
    have h2_hi := Int.lt_floor_add_one (pick n₂).im; rw [hf2] at h2_hi
    rcases le_or_gt (n₁ : ℝ) (n₂ : ℝ) with hle | hgt
    · rw [abs_of_nonpos (by linarith)] at h2
      have : 1 ≤ (pick n₂).im - (pick n₁).im := by linarith
      exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [abs_of_pos (by linarith)] at h2
      have : 1 ≤ (pick n₁).im - (pick n₂).im := by linarith
      exact this.trans (le_abs_self _)
  have hS₀_sep : (S₀ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im| :=
    hsep_of I₀ (filter_subset _ _) fun n₁ h₁ n₂ h₂ hne' ↦ by
      have hm1 := (mem_filter.mp h₁).2; have hm2 := (mem_filter.mp h₂).2
      rcases le_or_gt n₁ n₂ with hle | hgt
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
  have hS₁_sep : (S₁ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im| :=
    hsep_of I₁ (filter_subset _ _) fun n₁ h₁ n₂ h₂ hne' ↦ by
      have hm1 := (mem_filter.mp h₁).2; have hm2 := (mem_filter.mp h₂).2
      rcases le_or_gt n₁ n₂ with hle | hgt
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
  have hcard_eq : I.card = S₀.card + S₁.card := by
    have hinj : ∀ J : Finset ℤ, J ⊆ I → (J.image pick).card = J.card := fun J hJI ↦
      card_image_of_injOn fun n₁ h₁ n₂ h₂ heq ↦ by
        have e1 := (hpick_mem n₁ (hJI h₁)).2; have e2 := (hpick_mem n₂ (hJI h₂)).2
        rw [← e1, ← e2, heq]
    have hdisj : Disjoint I₀ I₁ := Finset.disjoint_left.mpr fun n h0 h1 ↦
      (mem_filter.mp h1).2 (mem_filter.mp h0).2
    have hunion : I₀ ∪ I₁ = I := by
      ext n; simp only [I₀, I₁, mem_union, mem_filter]; tauto
    rw [hinj I₀ (filter_subset _ _), hinj I₁ (filter_subset _ _),
      ← card_union_of_disjoint hdisj, hunion]
  have hlog_bd : ∀ n ∈ I,
      (∑ ρ ∈ Z.filter (fun ρ ↦ ⌊ρ.im⌋ = n), (zeroDensityOrder χ ρ : ℝ)) ≤
        3 * C * Real.log ((Q : ℝ) * T + 2) := fun n hn ↦ by
    have hsub_band : Z.filter (fun ρ ↦ ⌊ρ.im⌋ = n) ⊆
        dirichletZeroFinset χ ((n : ℝ) - 1) ((n : ℝ) + 1) := fun ρ hρ ↦ by
      rcases mem_filter.mp hρ with ⟨hρZ, hfl⟩
      rcases (mem_zeroDensityFinset).mp hρZ with ⟨hL, hre0, hre1, _, _⟩
      rw [mem_dirichletZeroFinset hne]
      have hlo := Int.floor_le ρ.im; rw [hfl] at hlo
      have hhi := Int.lt_floor_add_one ρ.im; rw [hfl] at hhi
      exact ⟨hL, hre0, hre1, by linarith, by linarith⟩
    have hsum_le : (∑ ρ ∈ Z.filter (fun ρ ↦ ⌊ρ.im⌋ = n), (zeroDensityOrder χ ρ : ℝ)) ≤
        (dirichletZeroCount χ ((n : ℝ) - 1) ((n : ℝ) + 1) : ℝ) := by
      rw [sum_congr rfl fun ρ _ ↦ by rw [zeroDensityOrder_of_ne_one hne],
        dirichletZeroCount_def, Nat.cast_sum]
      exact sum_le_sum_of_subset_of_nonneg hsub_band fun _ _ _ ↦ Nat.cast_nonneg _
    have hn_abs : |(n : ℝ)| ≤ T + 1 := by
      rcases hnonempty n hn with ⟨ρ, hρ⟩
      rcases mem_filter.mp hρ with ⟨hρZ, hfl⟩
      have him := abs_le.mp ((mem_zeroDensityFinset).mp hρZ).2.2.2.2
      have hlo := Int.floor_le ρ.im; rw [hfl] at hlo
      have hhi := Int.lt_floor_add_one ρ.im; rw [hfl] at hhi
      rw [abs_le]; constructor <;> linarith
    have hlog_comp : Real.log ((q : ℝ) * (|(n : ℝ)| + 4)) ≤ 3 * Real.log ((Q : ℝ) * T + 2) := by
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
      have hq_le : (q : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hqQ
      have harg : (q : ℝ) * (|(n : ℝ)| + 4) ≤ ((Q : ℝ) * T + 2) ^ 3 := by
        have h1 : (q : ℝ) * (|(n : ℝ)| + 4) ≤ (Q : ℝ) * (T + 5) :=
          mul_le_mul hq_le (by linarith) (by positivity) (by positivity)
        have h2 : (Q : ℝ) * (T + 5) ≤ 6 * ((Q : ℝ) * T) := by nlinarith
        have h3 : 6 * ((Q : ℝ) * T) ≤ ((Q : ℝ) * T + 2) ^ 3 := by
          have hu : (1 : ℝ) ≤ (Q : ℝ) * T := by nlinarith
          nlinarith [sq_nonneg ((Q : ℝ) * T - 1)]
        linarith
      exact (Real.log_le_log (by positivity) harg).trans (by rw [Real.log_pow]; norm_num)
    calc _ ≤ (dirichletZeroCount χ ((n : ℝ) - 1) ((n : ℝ) + 1) : ℝ) := hsum_le
      _ ≤ C * Real.log ((q : ℝ) * (|(n : ℝ)| + 4)) := hC χ hprim hne (n : ℝ)
      _ ≤ C * (3 * Real.log ((Q : ℝ) * T + 2)) := mul_le_mul_of_nonneg_left hlog_comp hC_pos.le
      _ = 3 * C * Real.log ((Q : ℝ) * T + 2) := by ring
  refine ⟨S₀, S₁, hS₀_sub, hS₁_sub, hS₀_sep, hS₁_sep, ?_⟩
  rw [zeroDensityCount_def, Nat.cast_sum,
    ← sum_fiberwise_of_maps_to (g := fun ρ : ℂ ↦ ⌊ρ.im⌋)
      (fun ρ hρ ↦ mem_image_of_mem (fun ρ : ℂ ↦ ⌊ρ.im⌋) hρ)]
  calc _ ≤ ∑ _n ∈ I, 3 * C * Real.log ((Q : ℝ) * T + 2) := sum_le_sum hlog_bd
    _ = (I.card : ℝ) * (3 * C * Real.log ((Q : ℝ) * T + 2)) := by rw [sum_const, nsmul_eq_mul]
    _ = 3 * C * Real.log ((Q : ℝ) * T + 2) * ((S₀.card : ℝ) + (S₁.card : ℝ)) := by
        rw [hcard_eq, Nat.cast_add]; ring

private lemma biUnion_Ioc_pow_two_mul_eq (M₀ : ℕ) :
    ∀ k : ℕ, (range k).biUnion (fun i ↦ Ioc (2 ^ i * M₀) (2 ^ (i + 1) * M₀)) =
      Ioc M₀ (2 ^ k * M₀) := by
  intro k
  induction k with
  | zero => simp
  | succ j ih =>
    rw [range_add_one, biUnion_insert, ih]; ext n; simp only [mem_union, mem_Ioc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left M₀ (by positivity)) h1, h2⟩
      · exact ⟨h1, h2.trans (Nat.mul_le_mul_right M₀
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : n ≤ 2 ^ j * M₀
      · exact Or.inr ⟨h1, hle⟩
      · exact Or.inl ⟨Nat.lt_of_not_le hle, h2⟩

private lemma pairwiseDisjoint_Ioc_pow_two_mul_local (M₀ k : ℕ) :
    ((range k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i ↦ Ioc (2 ^ i * M₀) (2 ^ (i + 1) * M₀)) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro n hi hj; rw [mem_Ioc] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : 2 ^ (i + 1) * M₀ ≤ 2 ^ j * M₀ :=
      Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by norm_num) hlt)
    omega
  · have hle : 2 ^ (j + 1) * M₀ ≤ 2 ^ i * M₀ :=
      Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by norm_num) hgt)
    omega

private lemma one_le_log_QT_add_two {Q : ℕ} (hQ : 1 ≤ Q) {T : ℝ} (hT : 1 ≤ T) :
    1 ≤ Real.log ((Q : ℝ) * T + 2) := by
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (by nlinarith))

private lemma exists_separated_family_zeros_le :
    ∃ R₀ : ℝ, 10000 ≤ R₀ ∧ ∃ C_sep > (0 : ℝ), ∀ (Q : ℕ) (σ T : ℝ),
      1 ≤ Q → 99 / 100 ≤ σ → σ ≤ 1 → 1 ≤ T → R₀ ≤ (Q : ℝ) ^ 2 * T →
      ∀ (S : ∀ q : ℕ, DirichletCharacter ℂ q → Finset ℂ),
        (∀ q : ℕ, ∀ hq : q ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ q,
          χ.IsPrimitive → χ ≠ 1 →
            S q χ ⊆ @zeroDensityFinset q ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩ χ σ T) →
        (∀ q ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
          (S q χ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|) →
        (∑ q ∈ Icc 1 Q,
          ∑ χ ∈ @Finset.filter (DirichletCharacter ℂ q)
            (fun χ ↦ χ.IsPrimitive ∧ χ ≠ 1) (Classical.decPred _) univ,
            ((S q χ).card : ℝ)) ≤
          C_sep * (Real.log ((Q : ℝ) * T + 2)) ^ 81 *
            (((Q : ℝ) ^ 2 * T) ^ ((5 : ℝ) * (1 - σ))) := by
  classical
  obtain ⟨R₀, hR₀_ge, hdet⟩ := exists_zero_detection_typeI_only
  set C_blk : ℝ := 4194304 * (30 : ℝ) ^ 64
  set C_sep : ℝ := C_blk * (48 : ℝ) ^ 8 * (10 * Real.exp 2) ^ 8 * 12
  refine ⟨R₀, hR₀_ge, C_sep, by positivity, ?_⟩
  intro Q σ T hQ hσ_lo hσ_hi hT hR_ge S hS_sub hS_sep
  set R : ℝ := (Q : ℝ) ^ 2 * T
  set X : ℕ := ⌈R ^ (1 / 4 : ℝ)⌉₊
  set Y : ℝ := R ^ (2 : ℝ)
  set Y₁ : ℕ := ⌊R ^ (21 / 10 : ℝ)⌋₊
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hR10000 : 10000 ≤ R := hR₀_ge.trans hR_ge
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hR1 (by norm_num)
  have hX1 : 1 ≤ X :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hR_pos _)).ne'
  have hXY₁ : X ≤ Y₁ := by
    have hX_lt : (X : ℝ) < R ^ (1 / 4 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hR14 : R ^ (1 / 4 : ℝ) ≤ R := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hR2_le : R ^ 2 ≤ R ^ (21 / 10 : ℝ) := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    exact Nat.le_floor (by nlinarith)
  have hlog1 : 1 ≤ Real.log ((Q : ℝ) * T + 2) := one_le_log_QT_add_two hQ hT
  set K : ℕ := Nat.log 2 (Y₁ / X) + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_le : (K : ℝ) ≤ 12 * Real.log ((Q : ℝ) * T + 2) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 (Y₁ / X)) ≤ (Y₁ : ℝ) := by
      exact_mod_cast (Nat.pow_log_le_self 2 (Nat.div_pos hXY₁ hX1).ne').trans (Nat.div_le_self Y₁ X)
    have hY1_le : (Y₁ : ℝ) ≤ ((Q : ℝ) * T + 2) ^ 5 := by
      have hR_le : R ≤ ((Q : ℝ) * T + 2) ^ 2 := by dsimp only [R]; nlinarith
      exact (Nat.floor_le (by positivity)).trans
        ((Real.rpow_le_rpow (by linarith) hR_le (by norm_num)).trans (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          exact (Real.rpow_le_rpow_of_exponent_le (by nlinarith)
            (by norm_num : ((2 : ℕ) : ℝ) * (21 / 10 : ℝ) ≤ (5 : ℕ))).trans
            (Real.rpow_natCast _ 5).le))
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog_ineq : (Nat.log 2 (Y₁ / X) : ℝ) * Real.log 2 ≤ 5 * Real.log ((Q : ℝ) * T + 2) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (Y₁ / X)))
        (h2pow.trans hY1_le)
      rw [Real.log_pow, Real.log_pow] at h1; simpa using h1
    have hnat_le : (Nat.log 2 (Y₁ / X) : ℝ) ≤ 10 * Real.log ((Q : ℝ) * T + 2) := by nlinarith
    have hK_cast : (K : ℝ) = (Nat.log 2 (Y₁ / X) : ℝ) + 1 := by dsimp only [K]; push_cast; ring
    linarith
  let b_tr : ℕ → ℂ := fun n ↦ if n ≤ Y₁ then inghamCoeff X Y n else 0
  set W : ℝ := 2 * Real.exp 2 * Real.log (2 * Y)
  have hW_ge1 : 1 ≤ W := by
    have hlog2Y : 1 ≤ Real.log (2 * Y) := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hY_big : R ≤ Y := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1 : ℝ) ≤ 2)
      exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (by linarith))
    have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    dsimp only [W]; nlinarith
  have hW_le : W ≤ 10 * Real.exp 2 * Real.log ((Q : ℝ) * T + 2) := by
    have h2Y : 2 * Y ≤ ((Q : ℝ) * T + 2) ^ 5 := by
      have hR_le : R ≤ ((Q : ℝ) * T + 2) ^ 2 := by dsimp only [R]; nlinarith
      have h2_le : (2 : ℝ) ≤ (Q : ℝ) * T + 2 := by nlinarith
      calc 2 * Y = 2 * R ^ 2 := by dsimp only [Y]; rw [Real.rpow_two]
        _ ≤ ((Q : ℝ) * T + 2) * (((Q : ℝ) * T + 2) ^ 2) ^ 2 := by gcongr
        _ = ((Q : ℝ) * T + 2) ^ 5 := by ring
    have hlog2Y : Real.log (2 * Y) ≤ 5 * Real.log ((Q : ℝ) * T + 2) :=
      (Real.log_le_log (by positivity) h2Y).trans (by rw [Real.log_pow]; norm_num)
    dsimp only [W]; nlinarith [Real.exp_pos 2]
  have hb_bd : ∀ n : ℕ, 1 ≤ n → ‖b_tr n‖ ≤ W * (n.divisors.card : ℝ) := fun n hn ↦ by
    dsimp only [b_tr]; split_ifs
    · rw [inghamCoeff_def, norm_mul, mul_comm W]
      exact mul_le_mul (norm_inghamCoeff_divisor_part_le X n)
        (norm_inghamSmoothingWeight_div_le_log hY1 hn) (norm_nonneg _) (Nat.cast_nonneg _)
    · simp only [norm_zero]; positivity
  set V : ℝ := (4 * (K : ℝ))⁻¹
  have hV_pos : 0 < V := by positivity
  have hV_le1 : V ≤ 1 := by
    dsimp only [V]; rw [inv_le_one₀ (by positivity)]
    have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
    linarith
  let R_j : ℕ → ∀ q : ℕ, DirichletCharacter ℂ q → Finset ℂ := fun j q χ ↦
    if χ ≠ 1 then
      (S q χ).filter fun ρ ↦
        V ≤ ‖∑ n ∈ Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
          b_tr n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖
    else ∅
  have hcover : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun χ ↦ χ.IsPrimitive ∧ χ ≠ 1),
      S q χ ⊆ (range K).biUnion (fun j ↦ R_j j q χ) := fun q hq χ hχ ρ hρ ↦ by
    rcases (mem_filter.mp hχ).2 with ⟨hprim, hne⟩
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    have hρZ := hS_sub q hq χ hprim hne hρ
    have hdet' :=
      (hdet χ hQ (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hσ_lo hσ_hi hT hR_ge hprim hne hρZ).2.2
    have hY1_lt : Y₁ < 2 ^ K * X := by
      have hlt : Y₁ / X < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) (Y₁ / X)
      have hdiv : Y₁ = X * (Y₁ / X) + Y₁ % X := (Nat.div_add_mod Y₁ X).symm
      have hmod : Y₁ % X < X := Nat.mod_lt Y₁ hX1
      nlinarith
    have hIoc_eq : (∑ n ∈ Ioc X Y₁, inghamCoeff X Y n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)) =
        ∑ j ∈ range K, ∑ n ∈ Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
          b_tr n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ) := by
      have h1 : (∑ n ∈ Ioc X Y₁, inghamCoeff X Y n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)) =
          ∑ n ∈ Ioc X (2 ^ K * X), b_tr n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ) := by
        rw [← sum_subset (Ioc_subset_Ioc_right hY1_lt.le)]
        · refine sum_congr rfl fun n hn ↦ ?_
          dsimp only [b_tr]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioc.mp hn).2 h]
        · intro n hn hnot
          dsimp only [b_tr]
          have hgt : ¬ n ≤ Y₁ := fun hle ↦ hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, hle⟩)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, zero_mul, zero_mul]
      rw [h1, ← biUnion_Ioc_pow_two_mul_eq X K,
        sum_biUnion (pairwiseDisjoint_Ioc_pow_two_mul_local X K)]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [show 2 ^ (j + 1) * X = 2 * (2 ^ j * X) by ring]
    rw [hIoc_eq] at hdet'
    have htri : (1 / 4 : ℝ) ≤ ∑ j ∈ range K,
        ‖∑ n ∈ Ioc (2 ^ j * X) (2 * (2 ^ j * X)), b_tr n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ :=
      hdet'.trans (norm_sum_le _ _)
    by_contra hnone
    have hall_lt : ∀ j ∈ range K,
        ‖∑ n ∈ Ioc (2 ^ j * X) (2 * (2 ^ j * X)),
          b_tr n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ < V := by
      intro j hj; by_contra hge
      exact hnone (mem_biUnion.mpr ⟨j, hj, by
        dsimp only [R_j]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
        exact mem_filter.mpr ⟨hρ, not_lt.mp hge⟩⟩)
    have hsum_lt := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) hall_lt
    rw [sum_const, card_range, nsmul_eq_mul] at hsum_lt
    have hKV : (K : ℝ) * V = 1 / 4 := by
      dsimp only [V]; field_simp [(Nat.cast_ne_zero.mpr (by omega : K ≠ 0))]
    linarith
  have hj_bd : ∀ j ∈ range K,
      (∑ q ∈ Icc 1 Q,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          ((R_j j q χ).card : ℝ)) ≤
        C_blk * (48 : ℝ) ^ 8 * (10 * Real.exp 2) ^ 8 *
          (Real.log ((Q : ℝ) * T + 2)) ^ 80 * R ^ ((5 : ℝ) * (1 - σ)) := fun j hj ↦ by
    set M := 2 ^ j * X
    have hM_lo : R ^ (1 / 4 : ℝ) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_mul_of_pos_left X (by positivity))
    have hM_hi : (M : ℝ) ≤ R ^ (21 / 10 : ℝ) := by
      have hj_le : j ≤ Nat.log 2 (Y₁ / X) := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h2j : 2 ^ j ≤ Y₁ / X :=
        (Nat.pow_le_pow_right (by norm_num) hj_le).trans
          (Nat.pow_log_le_self 2 (Nat.div_pos hXY₁ hX1).ne')
      exact (Nat.cast_le.mpr ((Nat.mul_le_mul_right X h2j).trans (Nat.div_mul_le_self Y₁ X))).trans
        (Nat.floor_le (by positivity))
    have hblk := LargeSieve.largeValues_dyadic_divisorBound_le (M := M) hQ hσ_lo hσ_hi hT hW_ge1
      hV_pos hV_le1 hM_lo hM_hi b_tr (fun n hn ↦ hb_bd n (by have := (mem_Ioc.mp hn).1; omega))
      (R_j j)
      (fun q hq χ hχ ρ hρ ↦ by
        dsimp only [R_j] at hρ; split_ifs at hρ with hne
        · have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
          have hmem := (mem_zeroDensityFinset).mp
            (hS_sub q hq χ (mem_filter.mp hχ).2 hne (mem_filter.mp hρ).1)
          exact ⟨hmem.2.2.2.1, hmem.2.2.1.le⟩
        · simp at hρ)
      (fun q hq χ hχ ρ hρ ↦ by
        dsimp only [R_j] at hρ; split_ifs at hρ with hne
        · have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
          exact ((mem_zeroDensityFinset).mp
            (hS_sub q hq χ (mem_filter.mp hχ).2 hne (mem_filter.mp hρ).1)).2.2.2.2
        · simp at hρ)
      (fun q hq χ hχ ↦ by
        dsimp only [R_j]; split_ifs with hne
        · exact (hS_sep q hq χ (mem_filter.mp hχ).2 hne).mono
            (Finset.coe_subset.mpr (filter_subset _ _))
        · simp)
      (fun q _ χ _ ρ hρ ↦ by
        dsimp only [R_j] at hρ; split_ifs at hρ with hne
        · exact (mem_filter.mp hρ).2
        · simp at hρ)
    have hVinv : V⁻¹ ≤ 48 * Real.log ((Q : ℝ) * T + 2) := by dsimp only [V]; rw [inv_inv]; linarith
    calc _ ≤ C_blk * V⁻¹ ^ 8 * W ^ 8 * (Real.log ((Q : ℝ) * T + 2)) ^ 64 *
            R ^ ((5 : ℝ) * (1 - σ)) := hblk
      _ ≤ C_blk * (48 * Real.log ((Q : ℝ) * T + 2)) ^ 8 *
            (10 * Real.exp 2 * Real.log ((Q : ℝ) * T + 2)) ^ 8 *
            (Real.log ((Q : ℝ) * T + 2)) ^ 64 * R ^ ((5 : ℝ) * (1 - σ)) := by gcongr
      _ = C_blk * (48 : ℝ) ^ 8 * (10 * Real.exp 2) ^ 8 *
            (Real.log ((Q : ℝ) * T + 2)) ^ 80 * R ^ ((5 : ℝ) * (1 - σ)) := by ring
  have hcard_le :
      (∑ q ∈ Icc 1 Q,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.IsPrimitive ∧ χ ≠ 1),
          ((S q χ).card : ℝ)) ≤
        ∑ j ∈ range K, ∑ q ∈ Icc 1 Q,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            ((R_j j q χ).card : ℝ) := by
    have hswap :
        (∑ j ∈ range K, ∑ q ∈ Icc 1 Q,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            ((R_j j q χ).card : ℝ)) =
        ∑ q ∈ Icc 1 Q,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            ∑ j ∈ range K, ((R_j j q χ).card : ℝ) := by
      rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]
    rw [hswap]
    refine sum_le_sum fun q hq ↦ ?_
    have hsub_fil : (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.IsPrimitive ∧
      χ ≠ 1) ⊆
        (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive :=
      fun χ hχ ↦ mem_filter.mpr ⟨mem_univ χ, (mem_filter.mp hχ).2.1⟩
    calc _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.IsPrimitive ∧ χ ≠ 1),
              ∑ j ∈ range K, ((R_j j q χ).card : ℝ) :=
          sum_le_sum fun χ hχ ↦ by
            exact_mod_cast (card_le_card (hcover q hq χ hχ)).trans card_biUnion_le
      _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            ∑ j ∈ range K, ((R_j j q χ).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub_fil fun _ _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  calc _ ≤ ∑ j ∈ range K, ∑ q ∈ Icc 1 Q,
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
              ((R_j j q χ).card : ℝ) := by convert hcard_le
    _ ≤ ∑ _j ∈ range K,
          (C_blk * (48 : ℝ) ^ 8 * (10 * Real.exp 2) ^ 8 *
            (Real.log ((Q : ℝ) * T + 2)) ^ 80 * R ^ ((5 : ℝ) * (1 - σ))) := sum_le_sum hj_bd
    _ = (K : ℝ) * (C_blk * (48 : ℝ) ^ 8 * (10 * Real.exp 2) ^ 8 *
          (Real.log ((Q : ℝ) * T + 2)) ^ 80 * R ^ ((5 : ℝ) * (1 - σ))) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (12 * Real.log ((Q : ℝ) * T + 2)) *
          (C_blk * (48 : ℝ) ^ 8 * (10 * Real.exp 2) ^ 8 *
            (Real.log ((Q : ℝ) * T + 2)) ^ 80 * R ^ ((5 : ℝ) * (1 - σ))) := by gcongr
    _ = C_sep * (Real.log ((Q : ℝ) * T + 2)) ^ 81 * R ^ ((5 : ℝ) * (1 - σ)) := by
        dsimp only [C_sep]; ring

/-- **Family log-power zero-density theorem near $\sigma = 1$**: there exist $B_1 \in \mathbb{N}$
and $C > 0$ such that for all $Q \ge 1$, $99/100 \le \sigma \le 1$, and $T \ge 1$,
$$\sum_{1 \le q \le Q} \sum_{\substack{\chi \bmod q \\ \chi \text{ primitive},\, \chi \ne 1}}
  N(\sigma, T, \chi)
  \le C (\log(Q T + 2))^{B_1} (Q^2 T)^{5(1 - \sigma)}.$$ -/
theorem exists_familyPrimitiveZeroDensitySum_highSigma_le :
    ∃ B₁ : ℕ, ∃ C > (0 : ℝ), ∀ (Q : ℕ) (σ T : ℝ),
      1 ≤ Q → 99 / 100 ≤ σ → σ ≤ 1 → 1 ≤ T →
        familyPrimitiveZeroDensitySum Q σ T ≤
          C * (Real.log ((Q : ℝ) * T + 2)) ^ B₁ *
            (((Q : ℝ) ^ 2 * T) ^ ((5 : ℝ) * (1 - σ))) := by
  classical
  obtain ⟨R₀, hR₀_ge, C_sep, hCsep_pos, hsep_bd⟩ := exists_separated_family_zeros_le
  obtain ⟨C_u, hCu_pos, hCu⟩ := exists_zeroDensityCount_le_two_separated
  obtain ⟨C_triv, hCtriv_pos, htriv⟩ := exists_familyPrimitiveZeroDensitySum_trivial_le
  refine ⟨82, max (3 * C_triv * R₀) (2 * C_u * C_sep),
    lt_max_of_lt_right (by positivity), ?_⟩
  intro Q σ T hQ hσ_lo hσ_hi hT
  set R : ℝ := (Q : ℝ) ^ 2 * T
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hR1 : 1 ≤ R := by dsimp only [R]; nlinarith
  have hlog1 : 1 ≤ Real.log ((Q : ℝ) * T + 2) := one_le_log_QT_add_two hQ hT
  by_cases hR : R₀ ≤ R
  · have hchoose : ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
        ∃ p : Finset ℂ × Finset ℂ,
          ∀ hq : q ∈ Icc 1 Q, χ.IsPrimitive → χ ≠ 1 →
            p.1 ⊆ @zeroDensityFinset q ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩ χ σ T ∧
            p.2 ⊆ @zeroDensityFinset q ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩ χ σ T ∧
            ((p.1 : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|) ∧
            ((p.2 : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|) ∧
            (@zeroDensityCount q ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩ χ σ T : ℝ) ≤
              C_u * Real.log ((Q : ℝ) * T + 2) * ((p.1.card : ℝ) + (p.2.card : ℝ)) := by
      intro q χ
      by_cases hcond : q ∈ Icc 1 Q ∧ χ.IsPrimitive ∧ χ ≠ 1
      · rcases hcond with ⟨hq, hprim, hne⟩
        have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
        obtain ⟨S₀, S₁, h0, h1, hs0, hs1, hbd⟩ :=
          hCu χ hQ (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hT hprim hne
        exact ⟨(S₀, S₁), fun _ _ _ ↦ ⟨h0, h1, hs0, hs1, hbd⟩⟩
      · exact ⟨(∅, ∅), fun hq hprim hne ↦ absurd ⟨hq, hprim, hne⟩ hcond⟩
    let S₀ : ∀ q : ℕ, DirichletCharacter ℂ q → Finset ℂ := fun q χ ↦ (hchoose q χ).choose.1
    let S₁ : ∀ q : ℕ, DirichletCharacter ℂ q → Finset ℂ := fun q χ ↦ (hchoose q χ).choose.2
    have hspec := fun q χ ↦ (hchoose q χ).choose_spec
    have hbd0 := hsep_bd Q σ T hQ hσ_lo hσ_hi hT hR S₀
      (fun q hq χ hprim hne ↦ (hspec q χ hq hprim hne).1)
      (fun q hq χ hprim hne ↦ (hspec q χ hq hprim hne).2.2.1)
    have hbd1 := hsep_bd Q σ T hQ hσ_lo hσ_hi hT hR S₁
      (fun q hq χ hprim hne ↦ (hspec q χ hq hprim hne).2.1)
      (fun q hq χ hprim hne ↦ (hspec q χ hq hprim hne).2.2.2.1)
    have hsum_le : familyPrimitiveZeroDensitySum Q σ T ≤
        C_u * Real.log ((Q : ℝ) * T + 2) *
          ((∑ q ∈ Icc 1 Q,
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.IsPrimitive ∧ χ ≠ 1),
              ((S₀ q χ).card : ℝ)) +
          (∑ q ∈ Icc 1 Q,
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ ↦ χ.IsPrimitive ∧ χ ≠ 1),
              ((S₁ q χ).card : ℝ))) := by
      rw [familyPrimitiveZeroDensitySum_def, ← sum_add_distrib, mul_sum, ← sum_attach (Icc 1 Q)]
      refine sum_le_sum fun q _ ↦ ?_
      rw [← sum_add_distrib, mul_sum]
      refine (sum_congr (filter_congr_decidable ..) fun _ _ ↦ rfl).le.trans ?_
      refine sum_le_sum fun χ hχ ↦ ?_
      rcases (mem_filter.mp hχ).2 with ⟨hprim, hne⟩
      exact (hspec q.val χ q.property hprim hne).2.2.2.2
    calc familyPrimitiveZeroDensitySum Q σ T
        ≤ C_u * Real.log ((Q : ℝ) * T + 2) *
            (C_sep * (Real.log ((Q : ℝ) * T + 2)) ^ 81 * R ^ ((5 : ℝ) * (1 - σ)) +
             C_sep * (Real.log ((Q : ℝ) * T + 2)) ^ 81 * R ^ ((5 : ℝ) * (1 - σ))) :=
          hsum_le.trans
            (mul_le_mul_of_nonneg_left (by convert add_le_add hbd0 hbd1) (by positivity))
      _ = (2 * C_u * C_sep) * (Real.log ((Q : ℝ) * T + 2)) ^ 82 * R ^ ((5 : ℝ) * (1 - σ)) := by
          ring
      _ ≤ max (3 * C_triv * R₀) (2 * C_u * C_sep) * (Real.log ((Q : ℝ) * T + 2)) ^ 82 *
            R ^ ((5 : ℝ) * (1 - σ)) := by gcongr; exact le_max_right _ _
  · have hR_lt : R ≤ R₀ := (not_le.mp hR).le
    have h1 := htriv Q σ T hQ (by linarith) hT
    have hlog_nn : 0 ≤ Real.log ((Q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
    have hlog_comp : Real.log ((Q : ℝ) * (T + 4)) ≤ 3 * Real.log ((Q : ℝ) * T + 2) := by
      have harg : (Q : ℝ) * (T + 4) ≤ ((Q : ℝ) * T + 2) ^ 3 := by
        have h1' : (Q : ℝ) * (T + 4) ≤ 5 * ((Q : ℝ) * T) := by nlinarith
        nlinarith [sq_nonneg ((Q : ℝ) * T - 1)]
      exact (Real.log_le_log (by positivity) harg).trans (by rw [Real.log_pow]; norm_num)
    have hlog_pow : Real.log ((Q : ℝ) * T + 2) ≤ (Real.log ((Q : ℝ) * T + 2)) ^ 82 := by
      simpa only [pow_one] using pow_le_pow_right₀ hlog1 (by omega : 1 ≤ 82)
    have hR_rpow : (1 : ℝ) ≤ R ^ ((5 : ℝ) * (1 - σ)) := Real.one_le_rpow hR1 (by linarith)
    calc familyPrimitiveZeroDensitySum Q σ T
        ≤ C_triv * R * Real.log ((Q : ℝ) * (T + 4)) := h1
      _ ≤ C_triv * R₀ * (3 * Real.log ((Q : ℝ) * T + 2)) := by gcongr
      _ = (3 * C_triv * R₀) * Real.log ((Q : ℝ) * T + 2) * 1 := by ring
      _ ≤ max (3 * C_triv * R₀) (2 * C_u * C_sep) * (Real.log ((Q : ℝ) * T + 2)) ^ 82 *
            R ^ ((5 : ℝ) * (1 - σ)) := by gcongr; exact le_max_left _ _

end PaperLib.DirichletCharacter
