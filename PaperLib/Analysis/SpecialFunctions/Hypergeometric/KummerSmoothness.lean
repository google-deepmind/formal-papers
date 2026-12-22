module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerParamDeriv

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Joint Parameter Smoothness and Middle-Parameter Beta Integral for Kummer's Function

This module develops higher spatial derivatives, joint three-variable `C^∞` regularity,
middle-parameter Euler Beta integral representation, and terminating polynomial specializations of
Kummer's confluent hypergeometric function `Real.kummerM a b z` (`M(a, b, z) = ₁F₁(a; b; z)`).
Declarations live in `namespace Real` to extend `Real.kummerM` consistently across the Kummer
hypergeometric suite:

1. **Nonnegative-parameter nonvanishing and higher spatial derivatives**:
   nonvanishing `M(a, b, z) ≠ 0` for `0 ≤ a`, `0 < b`, and `0 ≤ z`, and the `N`-th spatial
   derivative identity
   `iteratedDeriv N (kummerM a b) z = (a)_N / (b)_N * kummerM (a + N) (b + N) z`.
2. **Joint `C^∞` smoothness in `(a, b, z)`**:
   `ContDiffOn ℝ ∞` regularity of `(a, b, z) ↦ kummerM a b z` on the open half-space
   `{p : ℝ × ℝ × ℝ | 0 < p.2.1}`, established via parametric Fréchet Taylor series of Euler's
   Beta-kernel integral in the regime `2 < a` and `2 < b - a` followed by inductive parameter
   shifts in `a` and `b - a`.
3. **Koshliakov's middle-parameter Beta integral**:
   for `0 < b < b'`, `M(a, b', z)` equals `(Γ(b') / (Γ(b) Γ(b' - b))) * ∫ t in 0..1,
   t^(b - 1) * (1 - t)^(b' - b - 1) * M(a, b, t * z)`.
4. **Terminating polynomial evaluations**:
   finite-sum reduction of `M(-m, b, z)` for `m : ℕ` and explicit linear and quadratic formulas
   for `M(-1, b, z)` and `M(-2, b, z)`.

## Main declarations

* `Real.kummerM_ne_zero_of_nonneg`, `Real.iteratedDeriv_kummerM`.
* `Real.contDiffOn_kummerM_uncurry`, `Real.contDiff_kummerM_uncurry`,
  `Real.contDiff_kummerM_left`.
* `Real.kummerM_eq_beta_integral_middle`.
* `Real.kummerM_neg_nat`, `Real.kummerM_neg_one`, `Real.kummerM_neg_two`.

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff Interval Nat

namespace Real

/-! ### 1. Nonnegative-Parameter Nonvanishing and Higher Derivatives -/

private lemma add_natCast_ne_zero_of_pos' {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ascPochhammer_eval_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_pos_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma abs_ascPochhammer_eval_le (a : ℝ) (n : ℕ) :
    |(ascPochhammer ℝ n).eval a| ≤ (ascPochhammer ℝ n).eval |a| := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    refine mul_le_mul ih ?_ (abs_nonneg _)
      (ascPochhammer_eval_nonneg_of_nonneg (abs_nonneg a) k)
    exact (abs_add_le a k).trans (by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)])

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

/-- Nonvanishing `Real.kummerM a b z ≠ 0` for `0 ≤ a`, `0 < b`, and `0 ≤ z`. -/
theorem kummerM_ne_zero_of_nonneg {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z) :
    kummerM a b z ≠ 0 :=
  (kummerM_pos_of_nonneg ha hb hz).ne'

/-- Higher spatial derivative formula: for `0 < b` and every `N : ℕ`,
`iteratedDeriv N (Real.kummerM a b) z = (a)_N / (b)_N * Real.kummerM (a + N) (b + N) z`. -/
theorem iteratedDeriv_kummerM (N : ℕ) {b : ℝ} (hb : 0 < b) (a z : ℝ) :
    iteratedDeriv N (kummerM a b) z =
      (ascPochhammer ℝ N).eval a / (ascPochhammer ℝ N).eval b *
        kummerM (a + N) (b + N) z := by
  induction N generalizing z with
  | zero => simp
  | succ k ih =>
    have hbk : 0 < b + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hbp_ne : (ascPochhammer ℝ k).eval b ≠ 0 := (ascPochhammer_eval_pos_of_pos hb k).ne'
    have hpa : (ascPochhammer ℝ (k + 1)).eval a = (ascPochhammer ℝ k).eval a * (a + k) := by
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    have hpb : (ascPochhammer ℝ (k + 1)).eval b = (ascPochhammer ℝ k).eval b * (b + k) := by
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    rw [iteratedDeriv_succ, funext ih,
      deriv_const_mul _ (hasDerivAt_kummerM (a + k) (add_natCast_ne_zero_of_pos' hbk) z
        |>.differentiableAt),
      deriv_kummerM (a + k) (add_natCast_ne_zero_of_pos' hbk) z]
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, hpa, hpb]
    field_simp [hbp_ne, hbk.ne']

/-! ### 2. Joint `C^∞` Smoothness of `Real.kummerM` on `{p : ℝ × ℝ × ℝ | 0 < p.2.1}` -/

private lemma contDiffOn_Gamma_Ioi : ContDiffOn ℝ ∞ Gamma (Ioi 0) := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw ↦
    (Complex.differentiableAt_Gamma w fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [mem_ofPred_eq.mp hw, Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
  have hc : ContDiffOn ℝ ∞ Complex.Gamma {w : ℂ | 0 < w.re} :=
    (hdiff.contDiffOn (n := ∞) hopen).restrict_scalars ℝ
  have hcomp : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (Complex.Gamma (x : ℂ)).re) (Ioi 0) :=
    Complex.reCLM.contDiff.comp_contDiffOn
      (hc.comp Complex.ofRealCLM.contDiff.contDiffOn fun x hx ↦ by
        simp [mem_Ioi.mp hx])
  exact hcomp.congr fun x _ ↦ by rw [Complex.Gamma_ofReal, Complex.ofReal_re]

private def eulerLinMap (t : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  log t • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    log (1 - t) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ |>.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
    t • (ContinuousLinearMap.snd ℝ ℝ ℝ |>.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private lemma eulerLinMap_apply (t : ℝ) (x : ℝ × ℝ × ℝ) :
    eulerLinMap t x = x.1 * log t + x.2.1 * log (1 - t) + x.2.2 * t := by
  simp only [eulerLinMap, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

private lemma norm_eulerLinMap_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖eulerLinMap t‖ ≤ |log t| + |log (1 - t)| + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [eulerLinMap_apply, Real.norm_eq_abs]
  have hx1 : |x.1| ≤ ‖x‖ := le_max_left |x.1| ‖x.2‖
  have hx21 : |x.2.1| ≤ ‖x‖ := (le_max_left |x.2.1| |x.2.2|).trans (le_max_right |x.1| ‖x.2‖)
  have hx22 : |x.2.2| ≤ ‖x‖ := (le_max_right |x.2.1| |x.2.2|).trans (le_max_right |x.1| ‖x.2‖)
  calc |x.1 * log t + x.2.1 * log (1 - t) + x.2.2 * t|
      ≤ |x.1 * log t| + |x.2.1 * log (1 - t)| + |x.2.2 * t| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |log t| * |x.1| + |log (1 - t)| * |x.2.1| + t * |x.2.2| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht.1]; ring
    _ ≤ |log t| * ‖x‖ + |log (1 - t)| * ‖x‖ + 1 * ‖x‖ := by
        gcongr; exact ht.2.le
    _ = (|log t| + |log (1 - t)| + 1) * ‖x‖ := by ring

private lemma mul_sub_mul_log_pow_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (i : ℕ) :
    t * (1 - t) * (|log t| + |log (1 - t)| + 1) ^ i ≤ (2 * (i : ℝ) + 3) ^ i := by
  set r : ℝ := 1 / ((i : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have htr_ge : 1 ≤ t ^ (-r) := by
    rw [rpow_neg ht.1.le]
    exact one_le_inv₀ (rpow_pos_of_pos ht.1 r) |>.mpr (rpow_le_one ht.1.le ht.2.le hr_pos.le)
  have h1tr_ge : 1 ≤ (1 - t) ^ (-r) := by
    rw [rpow_neg ht1.le]
    exact one_le_inv₀ (rpow_pos_of_pos ht1 r) |>.mpr (rpow_le_one ht1.le (by linarith [ht.1])
      hr_pos.le)
  have hlog_t : |log t| ≤ ((i : ℝ) + 1) * t ^ (-r) := by
    rw [abs_of_neg (log_neg ht.1 ht.2)]
    have hlog_rpow : log (t ^ (-r)) = -r * log t := log_rpow ht.1 (-r)
    have hle := (log_le_sub_one_of_pos (rpow_pos_of_pos ht.1 (-r))).trans
      (sub_le_self _ zero_le_one)
    rw [hlog_rpow] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (i : ℝ) + 1)
    have hcancel : ((i : ℝ) + 1) * (-r * log t) = -log t := by
      dsimp only [r]; field_simp
    rwa [hcancel] at hmul
  have hlog_1t : |log (1 - t)| ≤ ((i : ℝ) + 1) * (1 - t) ^ (-r) := by
    rw [abs_of_neg (log_neg ht1 (by linarith [ht.1]))]
    have hlog_rpow : log ((1 - t) ^ (-r)) = -r * log (1 - t) := log_rpow ht1 (-r)
    have hle := (log_le_sub_one_of_pos (rpow_pos_of_pos ht1 (-r))).trans
      (sub_le_self _ zero_le_one)
    rw [hlog_rpow] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (i : ℝ) + 1)
    have hcancel : ((i : ℝ) + 1) * (-r * log (1 - t)) = -log (1 - t) := by
      dsimp only [r]; field_simp
    rwa [hcancel] at hmul
  set w : ℝ := (t * (1 - t)) ^ (-r)
  have hw_eq : w = t ^ (-r) * (1 - t) ^ (-r) := mul_rpow ht.1.le ht1.le
  have hsum_le : |log t| + |log (1 - t)| + 1 ≤ (2 * (i : ℝ) + 3) * w := by
    rw [hw_eq]
    have h1 : |log t| ≤ ((i : ℝ) + 1) * (t ^ (-r) * (1 - t) ^ (-r)) :=
      hlog_t.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (rpow_nonneg ht.1.le _) h1tr_ge) (by positivity))
    have h2 : |log (1 - t)| ≤ ((i : ℝ) + 1) * (t ^ (-r) * (1 - t) ^ (-r)) :=
      hlog_1t.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (rpow_nonneg ht1.le _) htr_ge) (by positivity))
    have h3 : 1 ≤ t ^ (-r) * (1 - t) ^ (-r) := one_le_mul_of_one_le_of_one_le htr_ge h1tr_ge
    linarith
  have hprod_pos : 0 < t * (1 - t) := mul_pos ht.1 ht1
  have hprod_le : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
  calc t * (1 - t) * (|log t| + |log (1 - t)| + 1) ^ i
      ≤ t * (1 - t) * ((2 * (i : ℝ) + 3) * w) ^ i := by gcongr
    _ = (2 * (i : ℝ) + 3) ^ i * ((t * (1 - t)) * w ^ i) := by rw [mul_pow]; ring
    _ = (2 * (i : ℝ) + 3) ^ i * (t * (1 - t)) ^ (1 - r * (i : ℝ)) := by
        congr 1
        rw [← rpow_natCast w i, ← rpow_mul hprod_pos.le, ← rpow_one_add' hprod_pos.le]
        · congr 1; ring
        · have : 1 + -r * (i : ℝ) = 1 / ((i : ℝ) + 1) := by dsimp only [r]; field_simp; ring
          rw [this]; positivity
    _ ≤ (2 * (i : ℝ) + 3) ^ i * 1 := by
        gcongr
        refine rpow_le_one hprod_pos.le hprod_le ?_
        have : 1 - r * (i : ℝ) = 1 / ((i : ℝ) + 1) := by dsimp only [r]; field_simp; ring
        rw [this]; positivity
    _ = (2 * (i : ℝ) + 3) ^ i := mul_one _

private lemma isOpen_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsOpen {x | P x}) (hQ : IsOpen {x | Q x}) : IsOpen {x | P x ∧ Q x} :=
  hP.inter hQ

private lemma contDiffOn_eulerKernelIntegral :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦
      ∫ t in Ioo (0 : ℝ) 1, exp (x.1 * log t + x.2.1 * log (1 - t) + x.2.2 * t))
      {x : ℝ × ℝ × ℝ | 1 < x.1 ∧ 1 < x.2.1} := by
  have hU : IsOpen {x : ℝ × ℝ × ℝ | 1 < x.1 ∧ 1 < x.2.1} :=
    isOpen_and (isOpen_lt continuous_const continuous_fst)
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
  rw [hU.contDiffOn_iff]
  intro x₀ hx₀
  set R : ℝ := |x₀.2.2| + 1
  let s : Set (ℝ × ℝ × ℝ) := {x : ℝ × ℝ × ℝ | 1 < x.1 ∧ 1 < x.2.1 ∧ |x.2.2| < R}
  have hs_open : IsOpen s :=
    isOpen_and (isOpen_lt continuous_const continuous_fst)
      (isOpen_and (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
        (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hx₀s : x₀ ∈ s := ⟨hx₀.1, hx₀.2, by simp [R]⟩
  have hexp_ft :
      HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : ℕ∞ω) exp (ftaylorSeriesWithin ℝ exp univ) univ :=
    (contDiff_exp.contDiffOn (s := univ)).ftaylorSeriesWithin uniqueDiffOn_univ
  have hexp_norm : ∀ (y : ℝ) (i : ℕ), ‖ftaylorSeriesWithin ℝ exp univ y i‖ = exp y := fun y i ↦ by
    rw [ftaylorSeriesWithin, iteratedFDerivWithin_univ,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs, abs_of_pos (exp_pos y)]
  have hL_cont : ContinuousOn eulerLinMap (Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact (continuousOn_log.mono fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ht.1.ne').smul
        continuousOn_const
    · exact (continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
        fun t (ht : t ∈ Ioo (0 : ℝ) 1) ↦ (sub_pos.mpr ht.2).ne').smul continuousOn_const
    · exact continuousOn_id.smul continuousOn_const
  have hser := hasFTaylorSeriesUpToOn_integral_of_le_bound (n := ((⊤ : ℕ∞) : ℕ∞ω))
    (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun x t ↦ exp (eulerLinMap t x))
    (p := fun x t i ↦
      (ftaylorSeriesWithin ℝ exp univ (eulerLinMap t x) i).compContinuousLinearMap
        fun _ ↦ eulerLinMap t)
    (bound := fun i _ ↦ exp R * (2 * (i : ℝ) + 3) ^ i)
    hs_open
    (fun x _ i _ ↦ by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have h1 : ContinuousOn (fun t : ℝ ↦ ftaylorSeriesWithin ℝ exp univ (eulerLinMap t x) i)
          (Ioo 0 1) := (hexp_ft.cont i (by simp)).comp
          ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn hL_cont)
          (mapsTo_univ _ _)
      have hA : ContinuousOn (fun t : ℝ ↦
          ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
            (fun _ : Fin i ↦ ℝ × ℝ × ℝ) (fun _ : Fin i ↦ ℝ) ℝ (fun _ ↦ eulerLinMap t))
          (Ioo 0 1) :=
        (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin i ↦ ℝ × ℝ × ℝ) (fun _ : Fin i ↦ ℝ) ℝ).cont.comp_continuousOn
          (continuousOn_pi.mpr fun _ ↦ hL_cont)
      exact hA.clm_apply h1)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht x hx i _ ↦ by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hexp_norm]
      have hlin_lt : eulerLinMap t x < log t + log (1 - t) + R := by
        rw [eulerLinMap_apply]
        have hlt1 : x.1 * log t < 1 * log t :=
          mul_lt_mul_of_neg_right hx.1 (log_neg ht.1 ht.2)
        have hlt2 : x.2.1 * log (1 - t) < 1 * log (1 - t) :=
          mul_lt_mul_of_neg_right hx.2.1 (log_neg (sub_pos.mpr ht.2) (by linarith [ht.1]))
        have hlt3 : x.2.2 * t < R := by
          calc x.2.2 * t ≤ |x.2.2| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.1.le
            _ < R * 1 := mul_lt_mul'' hx.2.2 ht.2 (abs_nonneg _) ht.1.le
            _ = R := mul_one R
        linarith
      have hexp_le : exp (eulerLinMap t x) ≤ exp R * (t * (1 - t)) := by
        refine (exp_le_exp.mpr hlin_lt.le).trans ?_
        rw [exp_add, exp_add, exp_log ht.1, exp_log (sub_pos.mpr ht.2)]
        ring_nf; rfl
      calc exp (eulerLinMap t x) * ‖eulerLinMap t‖ ^ i
          ≤ (exp R * (t * (1 - t))) * (|log t| + |log (1 - t)| + 1) ^ i := by
            gcongr
            · exact mul_nonneg (exp_pos R).le (mul_nonneg ht.1.le (sub_pos.mpr ht.2).le)
            · exact norm_eulerLinMap_le ht
        _ = exp R * (t * (1 - t) * (|log t| + |log (1 - t)| + 1) ^ i) := by ring
        _ ≤ exp R * (2 * (i : ℝ) + 3) ^ i :=
            mul_le_mul_of_nonneg_left (mul_sub_mul_log_pow_le ht i) (exp_pos R).le)
    (fun i _ ↦ integrableOn_const (by simp))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦
      (hexp_ft.compContinuousLinearMap (eulerLinMap t)).mono (subset_univ _))
  have hcd : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦
      ∫ t in Ioo (0 : ℝ) 1, exp (x.1 * log t + x.2.1 * log (1 - t) + x.2.2 * t)) s :=
    (HasFTaylorSeriesUpToOn.contDiffOn (n := (⊤ : ℕ∞)) hser).congr fun x _ ↦
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [eulerLinMap_apply]
  exact hcd.contDiffAt (hs_open.mem_nhds hx₀s)

private lemma contDiffOn_kummerM_base :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ kummerM p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 2 < p.1 ∧ 2 < p.2.1 - p.1} := by
  let V : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 2 < p.1 ∧ 2 < p.2.1 - p.1}
  let f_map : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1 - 1, p.2.1 - p.1 - 1, p.2.2)
  have hf_map : ContDiff ℝ ∞ f_map := by fun_prop
  have hf_maps : MapsTo f_map V {x : ℝ × ℝ × ℝ | 1 < x.1 ∧ 1 < x.2.1} := fun p hp ↦
    ⟨by dsimp [f_map]; linarith [hp.1], by dsimp [f_map]; linarith [hp.2]⟩
  have hint_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦
      ∫ t in Ioo (0 : ℝ) 1,
        exp ((p.1 - 1) * log t + (p.2.1 - p.1 - 1) * log (1 - t) + p.2.2 * t)) V :=
    contDiffOn_eulerKernelIntegral.comp hf_map.contDiffOn hf_maps
  have hGb : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ Gamma p.2.1) V :=
    contDiffOn_Gamma_Ioi.comp (by fun_prop) fun p hp ↦ by
      change 0 < p.2.1; linarith [hp.1, hp.2]
  have hGa : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ Gamma p.1) V :=
    contDiffOn_Gamma_Ioi.comp (by fun_prop) fun p hp ↦ by change 0 < p.1; linarith [hp.1]
  have hGba : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ Gamma (p.2.1 - p.1)) V :=
    contDiffOn_Gamma_Ioi.comp (by fun_prop) fun p hp ↦ by change 0 < p.2.1 - p.1; linarith [hp.2]
  have hpref : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦
      Gamma p.2.1 / (Gamma p.1 * Gamma (p.2.1 - p.1))) V :=
    hGb.div (hGa.mul hGba) fun p hp ↦ mul_ne_zero
      (Gamma_pos_of_pos (by linarith [hp.1])).ne' (Gamma_pos_of_pos (by linarith [hp.2])).ne'
  refine (hpref.mul hint_cd).congr fun p hp ↦ ?_
  have ha : 0 < p.1 := by linarith [hp.1]
  have hab : p.1 < p.2.1 := by linarith [hp.2]
  rw [kummerM_eq_euler_integral ha hab p.2.2, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [rpow_def_of_pos ht.1, rpow_def_of_pos (sub_pos.mpr ht.2), ← exp_add, ← exp_add]
  congr 1; ring

private lemma kummerM_eq_one_add_setIntegral (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    kummerM a b z = 1 + a / b * z * ∫ s in Ioc (0 : ℝ) 1, kummerM (a + 1) (b + 1) (z * s) := by
  have hb' := add_natCast_ne_zero_of_pos' hb
  have hb1 : 0 < b + 1 := by linarith
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ kummerM a b (z * t))
        (a / b * z * kummerM (a + 1) (b + 1) (z * s)) s := fun s _ ↦ by
    refine ((hasDerivAt_kummerM a hb' (z * s)).comp s
      (((hasDerivAt_id s).const_mul z).congr_deriv (mul_one z))).congr_deriv ?_
    ring
  have hcont : Continuous (fun s : ℝ ↦ a / b * z * kummerM (a + 1) (b + 1) (z * s)) :=
    continuous_const.mul ((continuous_kummerM (a + 1)
      (add_natCast_ne_zero_of_pos' hb1)).comp (continuous_const.mul continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)
  rw [mul_one, mul_zero, kummerM_zero_right, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one] at hftc
  linarith

private lemma kummerM_eq_sub_one_add_div_mul (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    kummerM a b z = kummerM (a - 1) b z + z / b * kummerM a (b + 1) z := by
  have hb1 : 0 < b + 1 := by linarith
  have h1 := hasSum_kummerM_of_pos a hb z
  have h2 := hasSum_kummerM_of_pos (a - 1) hb z
  have h3 := (hasSum_kummerM_of_pos a hb1 z).mul_left (z / b)
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  simp only [Finset.range_one, Finset.sum_singleton, ascPochhammer_zero, eval_one,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_zero] at h1 h2
  have hsum := h2.add h3
  have heq : (fun m : ℕ ↦ (ascPochhammer ℝ (m + 1)).eval a /
        ((ascPochhammer ℝ (m + 1)).eval b * ((m + 1)! : ℝ)) * z ^ (m + 1)) =
      fun m : ℕ ↦ (ascPochhammer ℝ (m + 1)).eval (a - 1) /
        ((ascPochhammer ℝ (m + 1)).eval b * ((m + 1)! : ℝ)) * z ^ (m + 1) +
        z / b * ((ascPochhammer ℝ m).eval a /
          ((ascPochhammer ℝ m).eval (b + 1) * (m ! : ℝ)) * z ^ m) := by
    ext m
    have hpa : (ascPochhammer ℝ (m + 1)).eval (a - 1) =
        (a - 1) * (ascPochhammer ℝ m).eval a := by
      rw [eval_ascPochhammer_succ_left_real, sub_add_cancel]
    have hpa' : (ascPochhammer ℝ (m + 1)).eval a = (ascPochhammer ℝ m).eval a * (a + m) := by
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    have hpb : (ascPochhammer ℝ (m + 1)).eval b = b * (ascPochhammer ℝ m).eval (b + 1) :=
      eval_ascPochhammer_succ_left_real m b
    have hbp_ne : (ascPochhammer ℝ m).eval (b + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos hb1 m).ne'
    have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [hpa, hpa', hpb, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hb.ne', hbp_ne, hfac_ne, hm1_ne]
    ring
  rw [heq] at h1
  linarith [h1.unique hsum]

private lemma contDiffOn_kummerM_of_two_lt_sub :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ kummerM p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ 2 < p.2.1 - p.1} := by
  suffices hstep : ∀ N : ℕ, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ kummerM p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ 2 < p.2.1 - p.1 ∧ 2 < p.1 + N} by
    have hU : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ 2 < p.2.1 - p.1} :=
      isOpen_and (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
        (isOpen_lt continuous_const ((continuous_fst.comp continuous_snd).sub continuous_fst))
    rw [hU.contDiffOn_iff]
    intro p₀ hp₀
    obtain ⟨N, hN⟩ := exists_nat_gt (2 - p₀.1)
    have hUN : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ 2 < p.2.1 - p.1 ∧ 2 < p.1 + N} :=
      isOpen_and (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
        (isOpen_and
          (isOpen_lt continuous_const ((continuous_fst.comp continuous_snd).sub continuous_fst))
          (isOpen_lt continuous_const (continuous_fst.add continuous_const)))
    exact (hstep N).contDiffAt (hUN.mem_nhds ⟨hp₀.1, hp₀.2, by linarith⟩)
  intro N
  induction N with
  | zero =>
    exact contDiffOn_kummerM_base.mono fun p hp ↦ ⟨by simpa using hp.2.2, hp.2.1⟩
  | succ N ih =>
    let U : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1 ∧ 2 < p.2.1 - p.1 ∧ 2 < p.1 + ↑(N + 1)}
    have hU_open : IsOpen U :=
      isOpen_and (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
        (isOpen_and
          (isOpen_lt continuous_const ((continuous_fst.comp continuous_snd).sub continuous_fst))
          (isOpen_lt continuous_const (continuous_fst.add continuous_const)))
    let F : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun p s ↦ kummerM (p.1 + 1) (p.2.1 + 1) (p.2.2 * s)
    have hF_cd : ContDiffOn ℝ ∞ F.uncurry (U ×ˢ Icc (0 : ℝ) 1) := by
      let g_map : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ :=
        fun q ↦ (q.1.1 + 1, q.1.2.1 + 1, q.1.2.2 * q.2)
      have hg_map : ContDiff ℝ ∞ g_map := by fun_prop
      exact ih.comp hg_map.contDiffOn fun q hq ↦ by
        rcases hq with ⟨⟨hp1, hp2, hp3⟩, _⟩
        refine ⟨by dsimp [g_map]; linarith, by dsimp [g_map]; linarith, ?_⟩
        dsimp [g_map]; push_cast at hp3; linarith
    have hint_cd : ContDiffOn ℝ ∞ (fun p ↦ ∫ s in Ioc (0 : ℝ) 1, F p s) U :=
      ContDiffOn.parametric_integral hU_open isCompact_Icc Ioc_subset_Icc_self hF_cd (by simp)
    have hcomb : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦
        1 + p.1 / p.2.1 * p.2.2 * ∫ s in Ioc (0 : ℝ) 1, F p s) U := by
      refine contDiffOn_const.add (((contDiffOn_fst.div
        (contDiff_fst.comp contDiff_snd).contDiffOn fun p (hp : p ∈ U) ↦ hp.1.ne').mul
        (contDiff_snd.comp contDiff_snd).contDiffOn).mul hint_cd)
    exact hcomb.congr fun p hp ↦ kummerM_eq_one_add_setIntegral p.1 hp.1 p.2.2

/-- Joint `C^∞` smoothness of `(a, b, z) ↦ Real.kummerM a b z` on the open half-space
`{p : ℝ × ℝ × ℝ | 0 < p.2.1}`. -/
theorem contDiffOn_kummerM_uncurry :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ kummerM p.1 p.2.1 p.2.2) {p | 0 < p.2.1} := by
  suffices hstep : ∀ K : ℕ, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ kummerM p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ 2 < p.2.1 - p.1 + K} by
    have hU : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
    rw [hU.contDiffOn_iff]
    intro p₀ hp₀
    obtain ⟨K, hK⟩ := exists_nat_gt (2 - (p₀.2.1 - p₀.1))
    have hUK : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ 2 < p.2.1 - p.1 + K} :=
      isOpen_and (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
        (isOpen_lt continuous_const
          (((continuous_fst.comp continuous_snd).sub continuous_fst).add continuous_const))
    exact (hstep K).contDiffAt (hUK.mem_nhds ⟨hp₀, by linarith⟩)
  intro K
  induction K with
  | zero =>
    exact contDiffOn_kummerM_of_two_lt_sub.mono fun p hp ↦ ⟨hp.1, by simpa using hp.2⟩
  | succ K ih =>
    let W : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1 ∧ 2 < p.2.1 - p.1 + ↑(K + 1)}
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ kummerM (p.1 - 1) p.2.1 p.2.2) W :=
      ih.comp (show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ (p.1 - 1, p.2.1, p.2.2)) by
        fun_prop).contDiffOn fun p (hp : p ∈ W) ↦ by
        have hp2 := hp.2; push_cast at hp2
        exact ⟨hp.1, by dsimp; linarith⟩
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ kummerM p.1 (p.2.1 + 1) p.2.2) W :=
      ih.comp (show ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1 + 1, p.2.2)) by
        fun_prop).contDiffOn fun p (hp : p ∈ W) ↦ by
        have hp1 := hp.1; have hp2 := hp.2; push_cast at hp2
        exact ⟨by dsimp; linarith, by dsimp; linarith⟩
    have hcomb : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦
        kummerM (p.1 - 1) p.2.1 p.2.2 +
          p.2.2 / p.2.1 * kummerM p.1 (p.2.1 + 1) p.2.2) W :=
      h1.add (((contDiff_snd.comp contDiff_snd).contDiffOn.div
        (contDiff_fst.comp contDiff_snd).contDiffOn fun p (hp : p ∈ W) ↦ hp.1.ne').mul h2)
    exact hcomb.congr fun p hp ↦ kummerM_eq_sub_one_add_div_mul p.1 hp.1 p.2.2

/-- Joint `C^∞` smoothness of `(a, z) ↦ Real.kummerM a b z` on `ℝ × ℝ` for every fixed `0 < b`. -/
theorem contDiff_kummerM_uncurry {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ kummerM p.1 b p.2) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_kummerM_uncurry.comp
    (show ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1, b, p.2)) by fun_prop).contDiffOn
    fun _ _ ↦ hb

/-- `C^∞` smoothness of `a ↦ Real.kummerM a b z` on `ℝ` for every `0 < b` and `z : ℝ`. -/
theorem contDiff_kummerM_left {b : ℝ} (hb : 0 < b) (z : ℝ) :
    ContDiff ℝ ∞ (fun a : ℝ ↦ kummerM a b z) :=
  (contDiff_kummerM_uncurry hb).comp (contDiff_id.prodMk contDiff_const)

/-! ### 3. Koshliakov's Middle-Parameter Beta Integral and Terminating Polynomials -/

private lemma beta_eq_Gamma_mul_div_of_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ProbabilityTheory.beta u v = Gamma u * Gamma v / Gamma (u + v) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal u v hu hv,
    Complex.betaIntegral_eq_Gamma_mul_div (u := (u : ℂ)) (v := (v : ℂ)) (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

/-- **Koshliakov's middle-parameter Beta integral**: for all `a : ℝ`, `0 < b < b'`, and `z : ℝ`,
`Real.kummerM a b' z` equals the normalized Euler Beta integral of `t ↦ Real.kummerM a b (t * z)`
over `[0, 1]`. -/
theorem kummerM_eq_beta_integral_middle (a : ℝ) {b b' : ℝ} (hb : 0 < b) (hbb' : b < b')
    (z : ℝ) :
    kummerM a b' z =
      (Gamma b' / (Gamma b * Gamma (b' - b))) *
        ∫ t in (0 : ℝ)..1,
          t ^ (b - 1) * (1 - t) ^ (b' - b - 1) * kummerM a b (t * z) := by
  have hb' : 0 < b' := hb.trans hbb'
  have hq : 0 < b' - b := sub_pos.mpr hbb'
  let c : ℕ → ℝ := fun n ↦
    (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * z ^ n
  have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hasSum_kummerM_of_pos |a| hb |z|).summable
    have hden : 0 < (ascPochhammer ℝ n).eval b * (n ! : ℝ) :=
      mul_pos (ascPochhammer_eval_pos_of_pos hb n) (Nat.cast_pos.mpr n.factorial_pos)
    dsimp only [c]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hden]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_ascPochhammer_eval_le a n) hden.le)
      (pow_nonneg (abs_nonneg z) n)
  have hbeta := hasSum_beta_power_series hb hq hc_sum
    (f := fun t ↦ t ^ (b - 1) * (1 - t) ^ (b' - b - 1) * kummerM a b (t * z))
    fun t _ ↦ by
      refine ((hasSum_kummerM_of_pos a hb (t * z)).mul_left
        (t ^ (b - 1) * (1 - t) ^ (b' - b - 1))).congr_fun fun n ↦ ?_
      dsimp only [c]
      rw [smul_eq_mul, mul_pow]; ring
  refine (hasSum_kummerM_of_pos a hb' z).unique
    ((hbeta.mul_left (Gamma b' / (Gamma b * Gamma (b' - b)))).congr_fun fun n ↦ ?_)
  have hbn : 0 < b + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGb : Gamma b ≠ 0 := (Gamma_pos_of_pos hb).ne'
  have hGb' : Gamma b' ≠ 0 := (Gamma_pos_of_pos hb').ne'
  have hGq : Gamma (b' - b) ≠ 0 := (Gamma_pos_of_pos hq).ne'
  have hGbn : Gamma (b + n) = (ascPochhammer ℝ n).eval b * Gamma b :=
    (div_eq_iff hGb).mp
      (Gamma_add_nat_div_Gamma_eq b fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGb'n : Gamma (b' + n) = (ascPochhammer ℝ n).eval b' * Gamma b' :=
    (div_eq_iff hGb').mp
      (Gamma_add_nat_div_Gamma_eq b' fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hbp_ne : (ascPochhammer ℝ n).eval b ≠ 0 := (ascPochhammer_eval_pos_of_pos hb n).ne'
  have hb'p_ne : (ascPochhammer ℝ n).eval b' ≠ 0 := (ascPochhammer_eval_pos_of_pos hb' n).ne'
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  dsimp only [c]
  rw [smul_eq_mul, beta_eq_Gamma_mul_div_of_pos hbn hq,
    show b + (n : ℝ) + (b' - b) = b' + n by ring, hGbn, hGb'n]
  field_simp [hGb, hGb', hGq, hbp_ne, hb'p_ne, hfac_ne]

/-- Terminating polynomial evaluation of `Real.kummerM (-(m : ℝ)) b z` for `m : ℕ` and `0 < b`. -/
theorem kummerM_neg_nat (m : ℕ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    kummerM (-(m : ℝ)) b z =
      ∑ k ∈ Finset.range (m + 1),
        (ascPochhammer ℝ k).eval (-(m : ℝ)) /
          ((ascPochhammer ℝ k).eval b * (k ! : ℝ)) * z ^ k := by
  rw [kummerM_eq_tsum_of_pos (-(m : ℝ)) hb z]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hmk : m < k := by
    simp only [Finset.mem_range, not_lt] at hk; omega
  have hzero : (ascPochhammer ℝ k).eval (-(m : ℝ)) = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    clear hk hmk
    induction d with
    | zero => simp [ascPochhammer_succ_eval]
    | succ d ih => rw [Nat.add_succ, ascPochhammer_succ_eval, ih, zero_mul]
  rw [hzero, zero_div, zero_mul]

/-- Linear polynomial evaluation `Real.kummerM (-1) b z = 1 - z / b` for `b ≠ 0`. -/
theorem kummerM_neg_one (b : ℝ) (hb : b ≠ 0) (z : ℝ) :
    kummerM (-1) b z = 1 - z / b := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  rw [kummerM_def, show ((-1 : ℝ) : ℂ) = -((1 : ℕ) : ℂ) by norm_num,
    Polynomial.kummerM_neg_natCast_eq_sum 1 (b : ℂ) (z : ℂ)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_zero,
    ascPochhammer_one, eval_X, Nat.factorial_one, pow_one]
  have heq : (1 : ℂ) + (-1 : ℂ) / (b : ℂ) * (z : ℂ) = ((1 - z / b : ℝ) : ℂ) := by
    push_cast; field_simp [hbC]; ring
  rw [heq, Complex.ofReal_re]

/-- Quadratic polynomial evaluation
`Real.kummerM (-2) b z = 1 - 2 / b * z + 1 / (b * (b + 1)) * z ^ 2` for `b ≠ 0` and
`b + 1 ≠ 0`. -/
theorem kummerM_neg_two (b : ℝ) (hb : b ≠ 0) (hb1 : b + 1 ≠ 0) (z : ℝ) :
    kummerM (-2) b z = 1 - 2 / b * z + 1 / (b * (b + 1)) * z ^ 2 := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hb1C : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast hb1
  rw [kummerM_def, show ((-2 : ℝ) : ℂ) = -((2 : ℕ) : ℂ) by norm_num,
    Polynomial.kummerM_neg_natCast_eq_sum 2 (b : ℂ) (z : ℂ)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_zero,
    ascPochhammer_one, eval_X, Nat.factorial_one, pow_one, ascPochhammer_succ_eval,
    Nat.factorial_two, Nat.cast_ofNat]
  have heq : (1 : ℂ) + -(2 : ℂ) / (b : ℂ) * (z : ℂ) +
      (-(2 : ℂ) * (-(2 : ℂ) + 1)) / (((b : ℂ) * ((b : ℂ) + 1)) * 2) * (z : ℂ) ^ 2 =
      ((1 - 2 / b * z + 1 / (b * (b + 1)) * z ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hbC, hb1C]; ring
  rw [heq, Complex.ofReal_re]

end Real
