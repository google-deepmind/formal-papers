module

public import PaperLib.Statistics.SampleCovariance.LedoitWolf
public import PaperLib.Statistics.SampleCovariance.ScaledFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Non-Asymptotic Moment Bounds for the Ledoit–Wolf Estimator

Non-asymptotic quadratic-mean and fourth-moment bounds for independent sums, the empirical
second-moment matrix, and the sample mean eigenvalue in the Ledoit–Wolf covariance shrinkage
framework (Ledoit and Wolf 2004).

## Main declarations

* `ProbabilityTheory.memLp_coord_mul_of_memLp_norm_sq`,
  `ProbabilityTheory.integral_centered_sq_le`,
  `ProbabilityTheory.integral_sq_sum_le_of_iIndepFun`,
  `ProbabilityTheory.integral_pow_four_sum_le_of_iIndepFun`: $L^2$/$L^4$ integrability and
  second/fourth-moment bounds for sums of centered independent random variables.
* `ProbabilityTheory.sampleSecondMoment_eq_inv_sum`,
  `ProbabilityTheory.sampleSecondMoment_sub_eq_inv_sum`,
  `ProbabilityTheory.memLp_sampleSecondMoment_apply`,
  `ProbabilityTheory.integral_sampleSecondMoment_apply`: algebraic outer-product expansion,
  $L^4$ entry integrability, and unbiasedness of `TauCeti.sampleSecondMoment`.
* `ProbabilityTheory.ledoitWolf_sampleSecondMoment_betaSq_eq`,
  `ProbabilityTheory.ledoitWolf_sampleSecondMoment_betaSq_le`,
  `ProbabilityTheory.ledoitWolf_meanEig_mse_le`,
  `ProbabilityTheory.ledoitWolf_meanEig_fourth_le`: exact independence decomposition and
  non-asymptotic bounds on $\beta_n^2$, $\mathbb{E}[(m_n - \mu_n)^2]$, and
  $\mathbb{E}[(m_n - \mu_n)^4]$.

## References

* Javier Enrique Aguilar, Paul-Christian Bürkner, *Dependency-Aware Shrinkage Priors for High
  Dimensional Regression*, arXiv:2505.10715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Moment Bounds for Independent Sums -/

section MomentHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma am_gm_four_nonneg (a b c d : ℝ) :
    a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]

private lemma memLp_div_const_real {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (c : ℝ) :
    MemLp (fun ω ↦ f ω / c) p P := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

private lemma pair_eq_of_no_unique {κ : Type*} (a b c d : κ)
    (ha : ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d)) (hb : ¬ (b ≠ a ∧ b ≠ c ∧ b ≠ d))
    (hc : ¬ (c ≠ a ∧ c ≠ b ∧ c ≠ d)) (hd : ¬ (d ≠ a ∧ d ≠ b ∧ d ≠ c)) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hab : a = b
  · by_cases hcd : c = d
    · exact Or.inl ⟨hab, hcd⟩
    · subst hab
      by_cases hac : a = c
      · subst hac; exact absurd ⟨Ne.symm hcd, Ne.symm hcd, Ne.symm hcd⟩ hd
      · exact absurd ⟨Ne.symm hac, Ne.symm hac, hcd⟩ hc
  · by_cases hac : a = c
    · by_cases hbd : b = d
      · exact Or.inr (Or.inl ⟨hac, hbd⟩)
      · subst hac
        by_cases had : a = d
        · subst had; exact absurd ⟨Ne.symm hab, Ne.symm hab, Ne.symm hab⟩ hb
        · exact absurd ⟨Ne.symm had, Ne.symm hbd, Ne.symm had⟩ hd
    · by_cases had : a = d
      · by_cases hbc : b = c
        · exact Or.inr (Or.inr ⟨had, hbc⟩)
        · subst had
          by_cases hbd : b = a
          · exact absurd hbd.symm hab
          · exact absurd ⟨Ne.symm hac, Ne.symm hbc, Ne.symm hac⟩ hc
      · exact absurd ⟨hab, hac, had⟩ ha

private lemma sum_pow_four_eq {κ : Type*} [Fintype κ] (f : κ → ℝ) :
    (∑ j : κ, f j) ^ 4 =
      ∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, f a * f b * f c * f d := by
  calc (∑ j : κ, f j) ^ 4
      = (((∑ a : κ, f a) * (∑ b : κ, f b)) * (∑ c : κ, f c)) * (∑ d : κ, f d) := by ring
    _ = ((∑ a : κ, ∑ b : κ, f a * f b) * (∑ c : κ, f c)) * (∑ d : κ, f d) := by
          congr 2; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ = (∑ a : κ, ∑ b : κ, ∑ c : κ, f a * f b * f c) * (∑ d : κ, f d) := by
          congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, f a * f b * f c * f d := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- Coordinate products of a vector `Y` with `‖Y‖ ^ 2 ∈ L⁴(P)` belong to `L⁴(P)`. -/
theorem memLp_coord_mul_of_memLp_norm_sq {ι : Type*} [Fintype ι]
    {Y : Ω → EuclideanSpace ℝ ι} (hYm : Measurable Y)
    (hY : MemLp (fun ω ↦ ‖Y ω‖ ^ 2) 4 P) (i₁ i₂ : ι) :
    MemLp (fun ω ↦ Y ω i₁ * Y ω i₂) 4 P := by
  have hle : ∀ ω, ‖Y ω i₁ * Y ω i₂‖ ≤ ‖‖Y ω‖ ^ 2‖ := fun ω ↦ by
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖Y ω i₁‖ * ‖Y ω i₂‖ ≤ ‖Y ω‖ * ‖Y ω‖ :=
          mul_le_mul (PiLp.norm_apply_le (Y ω) i₁) (PiLp.norm_apply_le (Y ω) i₂)
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖Y ω‖ ^ 2 := (sq _).symm
  exact hY.mono (by fun_prop) (ae_of_all _ hle)

private lemma memLp_entry_sub_of_memLp {ι : Type*} [Fintype ι] [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hXm : Measurable X)
    (hX : MemLp (fun ω ↦ ‖X ω‖ ^ 2) 4 P) (Sig : Matrix ι ι ℝ) (i₁ i₂ : ι) :
    MemLp (fun ω ↦ X ω i₁ * X ω i₂ - Sig i₁ i₂) 4 P :=
  (memLp_coord_mul_of_memLp_norm_sq hXm hX i₁ i₂).sub (memLp_const _)

private lemma integral_sub_pow4_le [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 4 P) (c : ℝ) :
    ∫ ω, (f ω - c) ^ 4 ∂P ≤ 8 * ∫ ω, f ω ^ 4 ∂P + 8 * c ^ 4 := by
  have hf4 := integrable_pow_four_of_memLp_four hf
  have hsub4 := integrable_pow_four_of_memLp_four (hf.sub (memLp_const c))
  have hint : Integrable (fun ω ↦ 8 * f ω ^ 4 + 8 * c ^ 4) P :=
    (hf4.const_mul 8).add (integrable_const _)
  have hle : ∀ ω, (f ω - c) ^ 4 ≤ 8 * f ω ^ 4 + 8 * c ^ 4 := fun ω ↦ by
    have ha : (f ω - c) ^ 2 ≤ 2 * f ω ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (f ω + c)]
    rw [show (f ω - c) ^ 4 = ((f ω - c) ^ 2) ^ 2 by ring]
    have hb := pow_le_pow_left₀ (sq_nonneg _) ha 2
    nlinarith [sq_nonneg (f ω ^ 2 - c ^ 2)]
  have hadd := integral_add (hf4.const_mul 8) (integrable_const (8 * c ^ 4))
  calc ∫ ω, (f ω - c) ^ 4 ∂P
      ≤ ∫ ω, 8 * f ω ^ 4 + 8 * c ^ 4 ∂P := integral_mono hsub4 hint hle
    _ = 8 * ∫ ω, f ω ^ 4 ∂P + 8 * c ^ 4 := by
        rw [hadd, integral_const_mul, integral_const, probReal_univ, one_smul]

/-- Centering an `L²(P)` random variable at its mean does not increase its second moment. -/
theorem integral_centered_sq_le [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 2 P) {c : ℝ} (hc : ∫ ω, f ω ∂P = c) :
    ∫ ω, (f ω - c) ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hi1 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hi2 : Integrable (fun ω ↦ 2 * c * f ω) P := (hf.integrable one_le_two).const_mul _
  have hint12 : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) P := hi1.sub hi2
  have heq : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * c * f ω) + c ^ 2 := by
    ext ω; ring
  have hadd := integral_add hint12 (integrable_const (c ^ 2))
  have hsub := integral_sub hi1 hi2
  rw [heq, hadd, hsub, integral_const_mul, hc, integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg c]

/-- Variance bound for a finite sum of independent zero-mean `L²(P)` random variables. -/
theorem integral_sq_sum_le_of_iIndepFun {κ : Type*} [Fintype κ]
    {u : κ → Ω → ℝ} (hu_meas : ∀ j, Measurable (u j))
    (hu_indep : iIndepFun u P) (hu_mem : ∀ j, MemLp (u j) 2 P)
    (hu_zero : ∀ j, ∫ ω, u j ω ∂P = 0) {B : ℝ} (hB2 : ∀ j, ∫ ω, u j ω ^ 2 ∂P ≤ B) :
    ∫ ω, (∑ j : κ, u j ω) ^ 2 ∂P ≤ (Fintype.card κ : ℝ) * B := by
  classical
  have hint : ∀ a b : κ, Integrable (fun ω ↦ u a ω * u b ω) P :=
    fun a b ↦ (hu_mem a).integrable_mul (hu_mem b)
  have hsq : (fun ω ↦ (∑ j : κ, u j ω) ^ 2) =
      fun ω ↦ ∑ a : κ, ∑ b : κ, u a ω * u b ω := by
    ext ω; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
  rw [hsq, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  have hstep : (∑ a : κ, ∫ ω, ∑ b : κ, u a ω * u b ω ∂P) =
      ∑ a : κ, ∑ b : κ, ∫ ω, u a ω * u b ω ∂P :=
    Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hint a b
  rw [hstep]
  have hterm : ∀ a b : κ, ∫ ω, u a ω * u b ω ∂P ≤ if a = b then B else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simpa [sq] using hB2 a
    · rw [(hu_indep.indepFun hab).integral_fun_mul_eq_mul_integral
        (hu_meas a).aestronglyMeasurable (hu_meas b).aestronglyMeasurable, hu_zero a, zero_mul]
      simp [hab]
  refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b).trans_eq ?_
  simp

/-- Fourth-moment bound `E[(∑ u_j)^4] ≤ 3 * (card κ)^2 * B` for independent zero-mean `L⁴(P)`
random variables. -/
theorem integral_pow_four_sum_le_of_iIndepFun [IsProbabilityMeasure P] {κ : Type*} [Fintype κ]
    {u : κ → Ω → ℝ} (hu_meas : ∀ j, Measurable (u j))
    (hu_indep : iIndepFun u P) (hu_mem : ∀ j, MemLp (u j) 4 P)
    (hu_zero : ∀ j, ∫ ω, u j ω ∂P = 0) {B : ℝ} (hB4 : ∀ j, ∫ ω, u j ω ^ 4 ∂P ≤ B) :
    ∫ ω, (∑ j : κ, u j ω) ^ 4 ∂P ≤ 3 * (Fintype.card κ : ℝ) ^ 2 * B := by
  classical
  rcases isEmpty_or_nonempty κ with hE | ⟨⟨j₀⟩⟩
  · simp
  have hB_nn : 0 ≤ B := (integral_nonneg fun _ ↦ by positivity).trans (hB4 j₀)
  have hB2 : ∀ j, ∫ ω, u j ω ^ 2 ∂P ≤ √B := fun j ↦ by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt ((sq_integral_sq_le_integral_pow_four (hu_mem j)).trans (hB4 j))
  have hi4 : ∀ a b c d : κ, Integrable (fun ω ↦ u a ω * u b ω * u c ω * u d ω) P :=
    fun a b c d ↦ by
      have ha4 := integrable_pow_four_of_memLp_four (hu_mem a)
      have hb4 := integrable_pow_four_of_memLp_four (hu_mem b)
      have hc4 := integrable_pow_four_of_memLp_four (hu_mem c)
      have hd4 := integrable_pow_four_of_memLp_four (hu_mem d)
      refine ((((ha4.add hb4).add hc4).add hd4).div_const 4).mono'
        (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
      have hpow : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ by
        rw [pow_abs, abs_of_nonneg (by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]; exact sq_nonneg _)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      simpa only [Pi.add_apply, Pi.div_apply, hpow] using
        am_gm_four_nonneg |u a ω| |u b ω| |u c ω| |u d ω|
  have hind_iso : ∀ r a b c : κ, r ≠ a → r ≠ b → r ≠ c →
      ∫ ω, u r ω * (u a ω * u b ω * u c ω) ∂P = 0 := fun r a b c hra hrb hrc ↦ by
    let S : Finset κ := {a, b, c}
    have hrS : Disjoint ({r} : Finset κ) S := by
      simp [S, Finset.disjoint_singleton_left, hra, hrb, hrc]
    let φ : (↥({r} : Finset κ) → ℝ) → ℝ := fun f ↦ f ⟨r, Finset.mem_singleton_self r⟩
    let ψ : (↥S → ℝ) → ℝ := fun f ↦
      f ⟨a, by simp [S]⟩ * f ⟨b, by simp [S]⟩ * f ⟨c, by simp [S]⟩
    have hφ : Measurable φ := by dsimp [φ]; fun_prop
    have hψ : Measurable ψ := by dsimp [ψ]; fun_prop
    have hind := (hu_indep.indepFun_finset {r} S hrS hu_meas).comp hφ hψ
    have hi := hind.integral_fun_mul_eq_mul_integral
      (hφ.comp (Measurable.of_eval fun j ↦ hu_meas j.val)).aestronglyMeasurable
      (hψ.comp (Measurable.of_eval fun j ↦ hu_meas j.val)).aestronglyMeasurable
    change ∫ ω, u r ω * (u a ω * u b ω * u c ω) ∂P =
        (∫ ω, u r ω ∂P) * ∫ ω, u a ω * u b ω * u c ω ∂P at hi
    rw [hi, hu_zero r, zero_mul]
  have hpair_sq : ∀ x y : κ, ∫ ω, u x ω ^ 2 * u y ω ^ 2 ∂P ≤ B := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy
      simpa only [show (fun ω ↦ u x ω ^ 2 * u x ω ^ 2) = fun ω ↦ u x ω ^ 4 by ext ω; ring] using
        hB4 x
    · have hsq_m : Measurable (fun t : ℝ ↦ t ^ 2) := by fun_prop
      have hind2 := (hu_indep.indepFun hxy).comp hsq_m hsq_m
      have hi := hind2.integral_fun_mul_eq_mul_integral
        (hsq_m.comp (hu_meas x)).aestronglyMeasurable (hsq_m.comp (hu_meas y)).aestronglyMeasurable
      change ∫ ω, u x ω ^ 2 * u y ω ^ 2 ∂P = (∫ ω, u x ω ^ 2 ∂P) * (∫ ω, u y ω ^ 2 ∂P) at hi
      rw [hi]
      have hm := mul_le_mul (hB2 x) (hB2 y) (integral_nonneg fun _ ↦ sq_nonneg _)
        (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hB_nn] at hm
  have hterm : ∀ a b c d : κ,
      ∫ ω, u a ω * u b ω * u c ω * u d ω ∂P ≤
        (if a = b ∧ c = d then B else 0) +
          (if a = c ∧ b = d then B else 0) +
          (if a = d ∧ b = c then B else 0) := fun a b c d ↦ by
    have hRHS_nn : 0 ≤ (if a = b ∧ c = d then B else 0) +
        (if a = c ∧ b = d then B else 0) + (if a = d ∧ b = c then B else 0) := by
      split_ifs <;> linarith
    by_cases ha : a ≠ b ∧ a ≠ c ∧ a ≠ d
    · rw [show (fun ω ↦ u a ω * u b ω * u c ω * u d ω) =
          fun ω ↦ u a ω * (u b ω * u c ω * u d ω) by ext ω; ring,
        hind_iso a b c d ha.1 ha.2.1 ha.2.2]; exact hRHS_nn
    · by_cases hb : b ≠ a ∧ b ≠ c ∧ b ≠ d
      · rw [show (fun ω ↦ u a ω * u b ω * u c ω * u d ω) =
            fun ω ↦ u b ω * (u a ω * u c ω * u d ω) by ext ω; ring,
          hind_iso b a c d hb.1 hb.2.1 hb.2.2]; exact hRHS_nn
      · by_cases hc : c ≠ a ∧ c ≠ b ∧ c ≠ d
        · rw [show (fun ω ↦ u a ω * u b ω * u c ω * u d ω) =
              fun ω ↦ u c ω * (u a ω * u b ω * u d ω) by ext ω; ring,
            hind_iso c a b d hc.1 hc.2.1 hc.2.2]; exact hRHS_nn
        · by_cases hd : d ≠ a ∧ d ≠ b ∧ d ≠ c
          · rw [show (fun ω ↦ u a ω * u b ω * u c ω * u d ω) =
                fun ω ↦ u d ω * (u a ω * u b ω * u c ω) by ext ω; ring,
              hind_iso d a b c hd.1 hd.2.1 hd.2.2]; exact hRHS_nn
          · rcases pair_eq_of_no_unique a b c d ha hb hc hd with
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [show (fun ω ↦ u a ω * u a ω * u c ω * u c ω) =
                  fun ω ↦ u a ω ^ 2 * u c ω ^ 2 by ext ω; ring]
              refine (hpair_sq a c).trans ?_
              simp only [and_self, ↓reduceIte]; split_ifs <;> linarith
            · rw [show (fun ω ↦ u a ω * u b ω * u a ω * u b ω) =
                  fun ω ↦ u a ω ^ 2 * u b ω ^ 2 by ext ω; ring]
              refine (hpair_sq a b).trans ?_
              simp only [and_self, ↓reduceIte]; split_ifs <;> linarith
            · rw [show (fun ω ↦ u a ω * u b ω * u b ω * u a ω) =
                  fun ω ↦ u a ω ^ 2 * u b ω ^ 2 by ext ω; ring]
              refine (hpair_sq a b).trans ?_
              simp only [and_self, ↓reduceIte]; split_ifs <;> linarith
  have hquad_exp : (fun ω ↦ (∑ j : κ, u j ω) ^ 4) =
      fun ω ↦ ∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, u a ω * u b ω * u c ω * u d ω := by
    ext ω; exact sum_pow_four_eq fun j ↦ u j ω
  rw [hquad_exp, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hi4 a b c d]
  have hstep : ∀ a : κ,
      ∫ ω, ∑ b : κ, ∑ c : κ, ∑ d : κ, u a ω * u b ω * u c ω * u d ω ∂P =
        ∑ b : κ, ∑ c : κ, ∑ d : κ, ∫ ω, u a ω * u b ω * u c ω * u d ω ∂P := fun a ↦ by
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
      integrable_finsetSum _ fun d _ ↦ hi4 a b c d]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hi4 a b c d]
    exact Finset.sum_congr rfl fun c _ ↦ integral_finsetSum _ fun d _ ↦ hi4 a b c d
  simp_rw [hstep]
  refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ hterm a b c d).trans_eq ?_
  simp only [Finset.sum_add_distrib]
  have ha : (∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, if a = b ∧ c = d then B else 0) =
      (Fintype.card κ : ℝ) ^ 2 * B := by
    simp_rw [show ∀ a b c d : κ, (if a = b ∧ c = d then B else 0) =
        if c = d then (if a = b then B else 0) else 0 by
      intro a b c d; split_ifs <;> simp_all]
    simp [sq, mul_assoc]
  have hb : (∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, if a = c ∧ b = d then B else 0) =
      (Fintype.card κ : ℝ) ^ 2 * B := by
    simp_rw [show ∀ a b c d : κ, (if a = c ∧ b = d then B else 0) =
        if b = d then (if a = c then B else 0) else 0 by
      intro a b c d; split_ifs <;> simp_all]
    simp [sq, mul_assoc]
  have hc : (∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, if a = d ∧ b = c then B else 0) =
      (Fintype.card κ : ℝ) ^ 2 * B := by
    simp_rw [show ∀ a b c d : κ, (if a = d ∧ b = c then B else 0) =
        if a = d then (if b = c then B else 0) else 0 by
      intro a b c d; split_ifs <;> simp_all]
    simp [sq, mul_assoc]
  rw [ha, hb, hc]
  ring

end MomentHelpers

/-! ### 2. Sample Second-Moment Algebra and Non-Asymptotic Bounds -/

section SampleMoments

/-- Outer-product sum representation of `TauCeti.sampleSecondMoment`. -/
theorem sampleSecondMoment_eq_inv_sum {κ ι : Type*} [Fintype κ] (X : κ → EuclideanSpace ℝ ι) :
    TauCeti.sampleSecondMoment (fun j i ↦ (X j) i) =
      ((Fintype.card κ : ℝ)⁻¹) • ∑ j : κ, Matrix.vecMulVec (X j).ofLp (X j).ofLp := by
  ext i₁ i₂
  simp only [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_trivial]

/-- Centered outer-product sum representation of `TauCeti.sampleSecondMoment - Sig`. -/
theorem sampleSecondMoment_sub_eq_inv_sum {κ ι : Type*} [Fintype κ] [Nonempty κ]
    (X : κ → EuclideanSpace ℝ ι) (Sig : Matrix ι ι ℝ) :
    TauCeti.sampleSecondMoment (fun j i ↦ (X j) i) - Sig =
      ((Fintype.card κ : ℝ)⁻¹) • ∑ j : κ, (Matrix.vecMulVec (X j).ofLp (X j).ofLp - Sig) := by
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i₁ i₂
  simp only [sampleSecondMoment_eq_inv_sum, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  field_simp [hk]

private lemma sampleMeanEig_eq_avg_norm_sq {Ω κ ι : Type*} [Fintype κ] [Fintype ι]
    (X : κ → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    ledoitWolfSampleMeanEig (TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i) =
      (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, ‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ) := by
  rw [ledoitWolfSampleMeanEig_def, sampleSecondMoment_eq_inv_sum]
  simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, div_eq_inv_mul]
  have htr : ∀ j : κ, (Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp).trace = ‖X j ω‖ ^ 2 :=
    fun j ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  simp_rw [htr, Finset.mul_sum]
  ring_nf

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype κ] [Fintype ι]

omit [IsProbabilityMeasure P] in
/-- Each entry of `TauCeti.sampleSecondMoment` belongs to `L⁴(P)` when `‖X j‖^2 ∈ L⁴(P)`. -/
theorem memLp_sampleSecondMoment_apply {X : κ → Ω → EuclideanSpace ℝ ι}
    (hX_meas : ∀ j, Measurable (X j)) (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (i₁ i₂ : ι) :
    MemLp (fun ω ↦ TauCeti.sampleSecondMoment (fun j i ↦ (X j ω) i) i₁ i₂) 4 P := by
  have heq : (fun ω ↦ TauCeti.sampleSecondMoment (fun j i ↦ (X j ω) i) i₁ i₂) =
      fun ω ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, X j ω i₁ * X j ω i₂ := by
    ext ω
    simp only [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
      star_trivial]
  rw [heq]
  exact (memLp_finsetSum Finset.univ fun j _ ↦
    memLp_coord_mul_of_memLp_norm_sq (hX_meas j) (hX_mem j) i₁ i₂).const_mul _

/-- Unbiasedness of `TauCeti.sampleSecondMoment` for the common population matrix `Sig`. -/
theorem integral_sampleSecondMoment_apply [Nonempty κ]
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂) (i₁ i₂ : ι) :
    ∫ ω, TauCeti.sampleSecondMoment (fun j i ↦ (X j ω) i) i₁ i₂ ∂P = Sig i₁ i₂ := by
  have hi : ∀ j : κ, Integrable (fun ω ↦ X j ω i₁ * X j ω i₂) P := fun j ↦
    (memLp_coord_mul_of_memLp_norm_sq (hX_meas j) (hX_mem j) i₁ i₂).integrable (by norm_num)
  have heq : (fun ω ↦ TauCeti.sampleSecondMoment (fun j i ↦ (X j ω) i) i₁ i₂) =
      fun ω ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, X j ω i₁ * X j ω i₂ := by
    ext ω
    simp only [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
      star_trivial]
  rw [heq, integral_const_mul, integral_finsetSum _ fun j _ ↦ hi j]
  simp_rw [hX_cov _ i₁ i₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hk]

omit [Fintype κ] in
private lemma avg_norm_sq_integral_eq {Y : Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hYm : Measurable Y) (hY : MemLp (fun ω ↦ ‖Y ω‖ ^ 2) 4 P)
    (hY_cov : ∀ i₁ i₂ : ι, ∫ ω, Y ω i₁ * Y ω i₂ ∂P = Sig i₁ i₂) :
    ∫ ω, ‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ) ∂P = ledoitWolfMu Sig := by
  have heq : (fun ω ↦ ‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) =
      fun ω ↦ (∑ i : ι, Y ω i * Y ω i) / (Fintype.card ι : ℝ) := by
    ext ω
    rw [EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [heq, integral_div, integral_finsetSum _ fun i _ ↦
    (memLp_coord_mul_of_memLp_norm_sq hYm hY i i).integrable (by norm_num)]
  simp_rw [hY_cov _ _, ledoitWolfMu_def, Matrix.trace, Matrix.diag]

omit [Fintype κ] in
private lemma expected_norm_sq_div_sq_le {Y : Ω → EuclideanSpace ℝ ι}
    (hY : MemLp (fun ω ↦ ‖Y ω‖ ^ 2) 4 P) {C₈ : ℝ}
    (hM8 : ∫ ω, (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈) :
    ∫ ω, (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P ≤ √C₈ := by
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt
    ((sq_integral_sq_le_integral_pow_four (memLp_div_const_real hY _)).trans hM8)

omit [Fintype κ] in
private lemma integral_scaledFrobeniusNormSq_sub_le [DecidableEq ι] [Nonempty ι]
    {Y : Ω → EuclideanSpace ℝ ι} (hYm : Measurable Y)
    (hY : MemLp (fun ω ↦ ‖Y ω‖ ^ 2) 4 P) (Sig : Matrix ι ι ℝ)
    {C₈ CSig : ℝ} (hM8 : ∫ ω, (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) :
    ∫ ω, Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig) ∂P ≤
      2 * (Fintype.card ι : ℝ) * √C₈ + 2 * CSig ^ 2 := by
  have hS_norm : Matrix.scaledFrobeniusNormSq Sig ≤ CSig ^ 2 :=
    (Matrix.scaledFrobeniusNormSq_le_l2_opNorm_sq Sig).trans
      (pow_le_pow_left₀ (norm_nonneg _) hSig 2)
  have hM_norm : ∀ ω, Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp) =
      (Fintype.card ι : ℝ) * (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 := fun ω ↦ by
    rw [Matrix.scaledFrobeniusNormSq_vecMulVec]
    have hp : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hp]
  have hpt : ∀ ω, Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig) ≤
      2 * (Fintype.card ι : ℝ) * (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 + 2 * CSig ^ 2 :=
    fun ω ↦ by
      have htri := Matrix.scaledFrobeniusNormSq_add_le
        (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp) (-Sig)
      rw [← sub_eq_add_neg, Matrix.scaledFrobeniusNormSq_neg, hM_norm ω] at htri
      linarith
  have hi_norm : Integrable (fun ω ↦
      Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig)) P := by
    have heq : (fun ω ↦
        Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig)) =
        fun ω ↦ (∑ i : ι, ∑ j : ι, (Y ω i * Y ω j - Sig i j) ^ 2) / (Fintype.card ι : ℝ) := by
      ext ω
      rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_sq_of_memLp_four (memLp_entry_sub_of_memLp hYm hY Sig i j)).div_const _
  have hi2 := integrable_sq_of_memLp_four (memLp_div_const_real hY (Fintype.card ι : ℝ))
  have hadd := integral_add (hi2.const_mul (2 * (Fintype.card ι : ℝ)))
    (integrable_const (2 * CSig ^ 2))
  calc ∫ ω, Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig) ∂P
      ≤ ∫ ω, 2 * (Fintype.card ι : ℝ) * (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 +
          2 * CSig ^ 2 ∂P :=
        integral_mono hi_norm ((hi2.const_mul _).add (integrable_const _)) hpt
    _ = 2 * (Fintype.card ι : ℝ) *
          (∫ ω, (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P) + 2 * CSig ^ 2 := by
        rw [hadd, integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (Fintype.card ι : ℝ) * √C₈ + 2 * CSig ^ 2 := by
        have hp : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        gcongr
        exact expected_norm_sq_div_sq_le hY hM8

/-- Exact independence decomposition of `β²` for the empirical second-moment matrix. -/
theorem ledoitWolf_sampleSecondMoment_betaSq_eq [Nonempty κ]
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    let Z : κ → Ω → Matrix ι ι ℝ :=
      fun j ω ↦ Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp - Sig
    ledoitWolfBetaSq P S Sig =
      ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
        ∑ j : κ, ∫ ω, Matrix.scaledFrobeniusNormSq (Z j ω) ∂P := by
  intro S Z
  have hZ_mem2 : ∀ j i₁ i₂, MemLp (fun ω ↦ Z j ω i₁ i₂) 2 P := fun j i₁ i₂ ↦
    (memLp_entry_sub_of_memLp (hX_meas j) (hX_mem j) Sig i₁ i₂).mono_exponent (by norm_num)
  have hZ_zero : ∀ j i₁ i₂, ∫ ω, Z j ω i₁ i₂ ∂P = 0 := fun j i₁ i₂ ↦ by
    simp only [Z, Matrix.sub_apply, Matrix.vecMulVec_apply]
    have hi := (memLp_coord_mul_of_memLp_norm_sq (hX_meas j) (hX_mem j) i₁ i₂).integrable
      (by norm_num)
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      hX_cov j i₁ i₂, sub_self]
  have heq : ∀ ω, Matrix.scaledFrobeniusNormSq (S ω - Sig) =
      ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
        ((∑ i₁ : ι, ∑ i₂ : ι, (∑ j : κ, Z j ω i₁ i₂) ^ 2) / (Fintype.card ι : ℝ)) := fun ω ↦ by
    rw [show S ω - Sig = ((Fintype.card κ : ℝ)⁻¹) • ∑ j : κ, Z j ω from
        sampleSecondMoment_sub_eq_inv_sum (fun j ↦ X j ω) Sig,
      Matrix.scaledFrobeniusNormSq_smul, Matrix.scaledFrobeniusNormSq_eq_sum_sq]
    congr 2
    simp [Matrix.sum_apply]
  rw [ledoitWolfBetaSq_def]
  simp_rw [heq]
  have hi_sum : ∀ i₁ i₂ : ι, Integrable (fun ω ↦ (∑ j : κ, Z j ω i₁ i₂) ^ 2) P :=
    fun i₁ i₂ ↦ (memLp_finsetSum Finset.univ fun j _ ↦ hZ_mem2 j i₁ i₂).integrable_sq
  rw [integral_const_mul, integral_div,
    integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hi_sum i₁ i₂]
  have houter : (∑ i₁ : ι, ∫ ω, ∑ i₂ : ι, (∑ j : κ, Z j ω i₁ i₂) ^ 2 ∂P) =
      ∑ i₁ : ι, ∑ i₂ : ι, ∫ ω, (∑ j : κ, Z j ω i₁ i₂) ^ 2 ∂P :=
    Finset.sum_congr rfl fun i₁ _ ↦ integral_finsetSum _ fun i₂ _ ↦ hi_sum i₁ i₂
  rw [houter]
  have hcoord_sq : ∀ i₁ i₂ : ι,
      ∫ ω, (∑ j : κ, Z j ω i₁ i₂) ^ 2 ∂P = ∑ j : κ, ∫ ω, Z j ω i₁ i₂ ^ 2 ∂P :=
    fun i₁ i₂ ↦ by
      have hint_pair : ∀ a b : κ, Integrable (fun ω ↦ Z a ω i₁ i₂ * Z b ω i₁ i₂) P :=
        fun a b ↦ (hZ_mem2 a i₁ i₂).integrable_mul (hZ_mem2 b i₁ i₂)
      have hexp : (fun ω ↦ (∑ j : κ, Z j ω i₁ i₂) ^ 2) =
          fun ω ↦ ∑ a : κ, ∑ b : κ, Z a ω i₁ i₂ * Z b ω i₁ i₂ := by
        ext ω; rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      rw [hexp, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_pair a b]
      have hstep : (∑ a : κ, ∫ ω, ∑ b : κ, Z a ω i₁ i₂ * Z b ω i₁ i₂ ∂P) =
          ∑ a : κ, ∑ b : κ, ∫ ω, Z a ω i₁ i₂ * Z b ω i₁ i₂ ∂P :=
        Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hint_pair a b
      rw [hstep]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a (fun b _ hba ↦ ?_) fun hm ↦ absurd (Finset.mem_univ a) hm]
      · simp [sq]
      · have hfz : Measurable (fun v : EuclideanSpace ℝ ι ↦ v i₁ * v i₂ - Sig i₁ i₂) := by
          fun_prop
        have hind := (hX_indep.indepFun hba.symm).comp hfz hfz
        have hi := hind.integral_fun_mul_eq_mul_integral
          (hZ_mem2 a i₁ i₂).aestronglyMeasurable (hZ_mem2 b i₁ i₂).aestronglyMeasurable
        change ∫ ω, Z a ω i₁ i₂ * Z b ω i₁ i₂ ∂P =
            (∫ ω, Z a ω i₁ i₂ ∂P) * (∫ ω, Z b ω i₁ i₂ ∂P) at hi
        rw [hi, hZ_zero a i₁ i₂, zero_mul]
  have hRHS :
      (∑ i₁ : ι, ∑ i₂ : ι, ∫ ω, (∑ j : κ, Z j ω i₁ i₂) ^ 2 ∂P) / (Fintype.card ι : ℝ) =
        ∑ j : κ, ∫ ω, Matrix.scaledFrobeniusNormSq (Z j ω) ∂P := by
    simp_rw [hcoord_sq]
    have hswap1 : (∑ i₁ : ι, ∑ i₂ : ι, ∑ j : κ, ∫ ω, Z j ω i₁ i₂ ^ 2 ∂P) =
        ∑ j : κ, ∑ i₁ : ι, ∑ i₂ : ι, ∫ ω, Z j ω i₁ i₂ ^ 2 ∂P := by
      have hcomm : ∀ i₁ : ι, (∑ i₂ : ι, ∑ j : κ, ∫ ω, Z j ω i₁ i₂ ^ 2 ∂P) =
          ∑ j : κ, ∑ i₂ : ι, ∫ ω, Z j ω i₁ i₂ ^ 2 ∂P := fun _ ↦ Finset.sum_comm
      simp_rw [hcomm]
      exact Finset.sum_comm
    rw [hswap1, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heqZ : (fun ω ↦ Matrix.scaledFrobeniusNormSq (Z j ω)) =
        fun ω ↦ (∑ i₁ : ι, ∑ i₂ : ι, Z j ω i₁ i₂ ^ 2) / (Fintype.card ι : ℝ) := by
      ext ω; rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
    rw [heqZ, integral_div, integral_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ (hZ_mem2 j i₁ i₂).integrable_sq]
    congr 1
    exact Finset.sum_congr rfl fun i₁ _ ↦
      (integral_finsetSum _ fun i₂ _ ↦ (hZ_mem2 j i₁ i₂).integrable_sq).symm
  rw [hRHS]

/-- Non-asymptotic upper bound on `β²` for the empirical second-moment matrix. -/
theorem ledoitWolf_sampleSecondMoment_betaSq_le [Nonempty κ] [DecidableEq ι] [Nonempty ι]
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ CSig : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    ledoitWolfBetaSq P S Sig ≤
      ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) * (2 * √C₈) +
        2 * CSig ^ 2 / (Fintype.card κ : ℝ) := by
  intro S
  rw [ledoitWolf_sampleSecondMoment_betaSq_eq hX_meas hX_indep hX_mem hX_cov]
  have hsum : (∑ j : κ, ∫ ω, Matrix.scaledFrobeniusNormSq
      (Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp - Sig) ∂P) ≤
      (Fintype.card κ : ℝ) * (2 * (Fintype.card ι : ℝ) * √C₈ + 2 * CSig ^ 2) :=
    (Finset.sum_le_sum fun j _ ↦
      integral_scaledFrobeniusNormSq_sub_le (hX_meas j) (hX_mem j) Sig (hM8 j) hSig).trans_eq
      (by simp; ring)
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 * _
      ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
          ((Fintype.card κ : ℝ) * (2 * (Fintype.card ι : ℝ) * √C₈ + 2 * CSig ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) * (2 * √C₈) +
          2 * CSig ^ 2 / (Fintype.card κ : ℝ) := by
        field_simp [hk]

/-- Non-asymptotic second-moment error bound for `m_n - μ_n`. -/
theorem ledoitWolf_meanEig_mse_le [Nonempty κ]
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    ∫ ω, (ledoitWolfSampleMeanEig (S ω) - ledoitWolfMu Sig) ^ 2 ∂P ≤
      √C₈ / (Fintype.card κ : ℝ) := by
  intro S
  let u : κ → Ω → ℝ := fun j ω ↦ ‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ) - ledoitWolfMu Sig
  have hu_meas : ∀ j, Measurable (u j) := fun j ↦ by dsimp [u]; fun_prop
  have hu_ind : iIndepFun u P :=
    hX_indep.comp (fun _ v ↦ ‖v‖ ^ 2 / (Fintype.card ι : ℝ) - ledoitWolfMu Sig)
      fun _ ↦ by fun_prop
  have hu_mem : ∀ j, MemLp (u j) 2 P := fun j ↦
    ((memLp_div_const_real (hX_mem j) _).sub (memLp_const _)).mono_exponent (by norm_num)
  have hu_int : ∀ j, ∫ ω, ‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ) ∂P = ledoitWolfMu Sig := fun j ↦
    avg_norm_sq_integral_eq (hX_meas j) (hX_mem j) (hX_cov j)
  have hu_zero : ∀ j, ∫ ω, u j ω ∂P = 0 := fun j ↦ by
    dsimp [u]
    rw [integral_sub ((memLp_div_const_real (hX_mem j) _).integrable (by norm_num))
      (integrable_const _), integral_const, probReal_univ, one_smul, hu_int j, sub_self]
  have hu_var : ∀ j, ∫ ω, u j ω ^ 2 ∂P ≤ √C₈ := fun j ↦
    (integral_centered_sq_le ((memLp_div_const_real (hX_mem j) _).mono_exponent (by norm_num))
      (hu_int j)).trans (expected_norm_sq_div_sq_le (hX_mem j) (hM8 j))
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (fun ω ↦ (ledoitWolfSampleMeanEig (S ω) - ledoitWolfMu Sig) ^ 2) =
      fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 2 * (∑ j : κ, u j ω) ^ 2 := by
    ext ω
    rw [show S ω = TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i from rfl,
      sampleMeanEig_eq_avg_norm_sq]
    have hsub : (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, ‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ) -
        ledoitWolfMu Sig = (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, u j ω := by
      dsimp [u]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
      field_simp [hk]
    rw [hsub, mul_pow]
  rw [heq, integral_const_mul]
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∫ ω, (∑ j : κ, u j ω) ^ 2 ∂P
      ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ((Fintype.card κ : ℝ) * √C₈) :=
        mul_le_mul_of_nonneg_left
          (integral_sq_sum_le_of_iIndepFun hu_meas hu_ind hu_mem hu_zero hu_var) (sq_nonneg _)
    _ = √C₈ / (Fintype.card κ : ℝ) := by field_simp [hk]

/-- Non-asymptotic fourth-moment error bound for `m_n - μ_n`. -/
theorem ledoitWolf_meanEig_fourth_le [Nonempty κ] [DecidableEq ι] [Nonempty ι]
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ CSig : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    ∫ ω, (ledoitWolfSampleMeanEig (S ω) - ledoitWolfMu Sig) ^ 4 ∂P ≤
      24 * (C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 2 := by
  intro S
  let u : κ → Ω → ℝ := fun j ω ↦ ‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ) - ledoitWolfMu Sig
  have hu_meas : ∀ j, Measurable (u j) := fun j ↦ by dsimp [u]; fun_prop
  have hu_ind : iIndepFun u P :=
    hX_indep.comp (fun _ v ↦ ‖v‖ ^ 2 / (Fintype.card ι : ℝ) - ledoitWolfMu Sig)
      fun _ ↦ by fun_prop
  have hu_mem : ∀ j, MemLp (u j) 4 P := fun j ↦
    (memLp_div_const_real (hX_mem j) _).sub (memLp_const _)
  have hu_int : ∀ j, ∫ ω, ‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ) ∂P = ledoitWolfMu Sig := fun j ↦
    avg_norm_sq_integral_eq (hX_meas j) (hX_mem j) (hX_cov j)
  have hu_zero : ∀ j, ∫ ω, u j ω ∂P = 0 := fun j ↦ by
    dsimp [u]
    rw [integral_sub ((memLp_div_const_real (hX_mem j) _).integrable (by norm_num))
      (integrable_const _), integral_const, probReal_univ, one_smul, hu_int j, sub_self]
  have hμ_abs : |ledoitWolfMu Sig| ≤ CSig := by
    have h1 : ledoitWolfMu Sig ^ 2 ≤ Matrix.scaledFrobeniusNormSq Sig := by
      have hpy := Matrix.scaledFrobeniusNormSq_eq_sub_sq_add Sig 0
      simp only [zero_smul, sub_zero, ledoitWolfMu_def] at hpy ⊢
      linarith [Matrix.scaledFrobeniusNormSq_nonneg (Sig - (Sig.trace / (Fintype.card ι : ℝ)) • 1)]
    have h2 := h1.trans ((Matrix.scaledFrobeniusNormSq_le_l2_opNorm_sq Sig).trans
      (pow_le_pow_left₀ (norm_nonneg _) hSig 2))
    rw [← sq_abs (ledoitWolfMu Sig)] at h2
    exact le_of_pow_le_pow_left₀ two_ne_zero ((norm_nonneg Sig).trans hSig) h2
  have hμ4 : ledoitWolfMu Sig ^ 4 ≤ CSig ^ 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hμ_abs 4
    have h4 : 0 ≤ ledoitWolfMu Sig ^ 4 := by
      rw [show ledoitWolfMu Sig ^ 4 = (ledoitWolfMu Sig ^ 2) ^ 2 by ring]; exact sq_nonneg _
    rwa [pow_abs, abs_of_nonneg h4] at h1
  have hu4 : ∀ j, ∫ ω, u j ω ^ 4 ∂P ≤ 8 * (C₈ + CSig ^ 4) := fun j ↦ by
    have h := integral_sub_pow4_le (memLp_div_const_real (hX_mem j) (Fintype.card ι : ℝ))
      (ledoitWolfMu Sig)
    linarith [hM8 j, hμ4]
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : (fun ω ↦ (ledoitWolfSampleMeanEig (S ω) - ledoitWolfMu Sig) ^ 4) =
      fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 4 * (∑ j : κ, u j ω) ^ 4 := by
    ext ω
    rw [show S ω = TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i from rfl,
      sampleMeanEig_eq_avg_norm_sq]
    have hsub : (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, ‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ) -
        ledoitWolfMu Sig = (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, u j ω := by
      dsimp [u]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
      field_simp [hk]
    rw [hsub, mul_pow]
  rw [heq, integral_const_mul]
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 4 * ∫ ω, (∑ j : κ, u j ω) ^ 4 ∂P
      ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 4 *
          (3 * (Fintype.card κ : ℝ) ^ 2 * (8 * (C₈ + CSig ^ 4))) :=
        mul_le_mul_of_nonneg_left
          (integral_pow_four_sum_le_of_iIndepFun hu_meas hu_ind hu_mem hu_zero hu4) (by positivity)
    _ = 24 * (C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 2 := by field_simp [hk]; ring

end SampleMoments

end ProbabilityTheory
