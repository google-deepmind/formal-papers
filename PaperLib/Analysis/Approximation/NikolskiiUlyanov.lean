module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.Approximation.HpProjector
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Polynomial

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Nikol'skii and Ul'yanov Inequalities on `[-1, 1]`

Develops the best $L^2([-1, 1])$ algebraic polynomial approximation functional
`Approximation.bestL2ApproxIcc`, proves the algebraic Nikol'skii $L^2 \to L^\infty$ and
$L^2 \to L^q$ inequalities on `[-1, 1]` via Legendre polynomial expansion together with a sharp
extremal witness, and establishes the Ditzian–Tikhonov $L^2 \to L^q$ Ul'yanov inequality
(`2 < q ≤ ∞`) from best $L^2([-1, 1])$ polynomial approximation rates.

## Main declarations

* `Approximation.bestL2ApproxIcc`, `Approximation.bestL2ApproxIcc_nonneg`,
  `Approximation.bestL2ApproxIcc_antitone`,
  `Approximation.bestL2ApproxIcc_eq_eLpNorm_sub_legendreProjIcc`,
  `Approximation.bestL2ApproxIcc_poly_eq_zero`.
* `Approximation.abs_eval_le_of_natDegree_le`, `Approximation.nikolskii_poly_uniform_le_l2`,
  `Approximation.nikolskii_poly_eLpNorm_le`, `Approximation.nikolskii_uniform_sharp_witness`.
* `Approximation.ulyanovExp`, `Approximation.ulyanovConst`, `Approximation.ulyanovConst_pos`,
  `Approximation.memLp_and_eLpNorm_le_of_bestL2ApproxIcc_summable`.

## References

* Maksym Kyselov, *Error Analysis of Truncation Legendre Method for Solving Numerical
  Differentiation*, arXiv:2506.11529 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Polynomial ENNReal Topology

namespace Approximation

private abbrev muIcc : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)

private lemma isFiniteMeasure_muIcc : IsFiniteMeasure muIcc :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

private lemma muIcc_univ : muIcc Set.univ = 2 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma continuousOn_memLp {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (q : ℝ≥0∞) : MemLp f q muIcc := by
  have := isFiniteMeasure_muIcc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact (memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)).mono_exponent le_top

private lemma memLp_poly (P : ℝ[X]) (q : ℝ≥0∞) : MemLp (fun t ↦ P.eval t) q muIcc :=
  continuousOn_memLp P.continuous.continuousOn q

private lemma memLp_two_intervalIntegrable {f : ℝ → ℝ} (hf : MemLp f 2 muIcc) :
    IntervalIntegrable f volume (-1) 1 ∧
      IntervalIntegrable (fun t ↦ (f t) ^ 2) volume (-1) 1 := by
  have := isFiniteMeasure_muIcc
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (IntegrableOn.mono_set (hf.integrable one_le_two) Ioc_subset_Icc_self),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      (IntegrableOn.mono_set hf.integrable_sq Ioc_subset_Icc_self)⟩

private lemma eLpNorm_two_sq_eq_integral {f : ℝ → ℝ} (hf : MemLp f 2 muIcc) :
    (ENNReal.toReal (eLpNorm f 2 muIcc)) ^ 2 = ∫ t in (-1 : ℝ)..1, (f t) ^ 2 := by
  have hnorm := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have hnn : 0 ≤ ∫ t, ‖f t‖ ^ (2 : ℝ≥0∞).toReal ∂muIcc :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hnorm, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
    ← Real.rpow_mul hnn, ENNReal.toReal_ofNat,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma eLpNorm_two_le_of_integral_le {f g : ℝ → ℝ} (hf : MemLp f 2 muIcc)
    (hg : MemLp g 2 muIcc)
    (hle : ∫ t in (-1 : ℝ)..1, (f t) ^ 2 ≤ ∫ t in (-1 : ℝ)..1, (g t) ^ 2) :
    ENNReal.toReal (eLpNorm f 2 muIcc) ≤ ENNReal.toReal (eLpNorm g 2 muIcc) := by
  have hsq : (ENNReal.toReal (eLpNorm f 2 muIcc)) ^ 2 ≤
      (ENNReal.toReal (eLpNorm g 2 muIcc)) ^ 2 := by
    rwa [eLpNorm_two_sq_eq_integral hf, eLpNorm_two_sq_eq_integral hg]
  exact le_of_sq_le_sq hsq ENNReal.toReal_nonneg

private lemma toReal_eLpNorm_two_add_le {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 muIcc) (hf₂ : MemLp f₂ 2 muIcc) :
    ENNReal.toReal (eLpNorm (fun t ↦ f₁ t + f₂ t) 2 muIcc) ≤
      ENNReal.toReal (eLpNorm f₁ 2 muIcc) + ENNReal.toReal (eLpNorm f₂ 2 muIcc) :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁.eLpNorm_ne_top, hf₂.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (p := 2) (by norm_num))).trans_eq
    (ENNReal.toReal_add hf₁.eLpNorm_ne_top hf₂.eLpNorm_ne_top)

private lemma toReal_eLpNorm_top_le_of_ae_bound {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f muIcc) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ t ∂muIcc, ‖f t‖ ≤ C) :
    ENNReal.toReal (eLpNorm f ⊤ muIcc) ≤ C :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((eLpNorm_le_of_ae_bound (p := ⊤) hf hbd).trans_eq
    (by simp))).trans_eq (ENNReal.toReal_ofReal hC)

-- ## 1. Best L^2([-1, 1]) Polynomial Approximation

section BestL2Approx

/-- Best $L^2([-1, 1])$ approximation error $\mathbb{E}_N(g)_2$ of `g : ℝ → ℝ` by real
polynomials of degree at most `N`. -/
@[expose] def bestL2ApproxIcc (g : ℝ → ℝ) (N : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ N ∧
    d = ENNReal.toReal (eLpNorm (fun t ↦ g t - P.eval t) 2 (volume.restrict (Icc (-1 : ℝ) 1)))}

/-- Definitional unfolding of `Approximation.bestL2ApproxIcc`. -/
lemma bestL2ApproxIcc_def (g : ℝ → ℝ) (N : ℕ) :
    bestL2ApproxIcc g N =
      sInf {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ N ∧
        d = ENNReal.toReal (eLpNorm (fun t ↦ g t - P.eval t) 2
          (volume.restrict (Icc (-1 : ℝ) 1)))} := rfl

/-- Nonnegativity of `bestL2ApproxIcc`. -/
theorem bestL2ApproxIcc_nonneg (g : ℝ → ℝ) (N : ℕ) : 0 ≤ bestL2ApproxIcc g N := by
  rw [bestL2ApproxIcc_def]; exact Real.sInf_nonneg fun _ ⟨_, _, hd⟩ ↦ hd ▸ ENNReal.toReal_nonneg

private lemma bestL2ApproxIcc_bddBelow (g : ℝ → ℝ) (N : ℕ) :
    BddBelow {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ N ∧
      d = ENNReal.toReal (eLpNorm (fun t ↦ g t - P.eval t) 2 muIcc)} :=
  ⟨0, fun _ ⟨_, _, hd⟩ ↦ hd ▸ ENNReal.toReal_nonneg⟩

private lemma bestL2ApproxIcc_nonempty (g : ℝ → ℝ) (N : ℕ) :
    {d : ℝ | ∃ P : ℝ[X], P.natDegree ≤ N ∧
      d = ENNReal.toReal (eLpNorm (fun t ↦ g t - P.eval t) 2 muIcc)}.Nonempty :=
  ⟨_, 0, by simp, rfl⟩

/-- `bestL2ApproxIcc` depends only on the `volume.restrict (Set.Icc (-1) 1)`-a.e. class
of `g`. -/
theorem bestL2ApproxIcc_congr_ae {g h : ℝ → ℝ}
    (hgh : g =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] h) (N : ℕ) :
    bestL2ApproxIcc g N = bestL2ApproxIcc h N := by
  rw [bestL2ApproxIcc_def, bestL2ApproxIcc_def]; congr 1; ext d
  constructor <;> rintro ⟨P, hP, rfl⟩ <;> refine ⟨P, hP, ?_⟩ <;>
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hgh.mono fun t ht ↦ by simp [ht]))

/-- Monotonicity of `bestL2ApproxIcc` in the polynomial degree `N`. -/
theorem bestL2ApproxIcc_antitone {g : ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n) :
    bestL2ApproxIcc g n ≤ bestL2ApproxIcc g m := by
  rw [bestL2ApproxIcc_def, bestL2ApproxIcc_def]
  exact csInf_le_csInf (bestL2ApproxIcc_bddBelow g n) (bestL2ApproxIcc_nonempty g m)
    fun _ ⟨P, hP, hd⟩ ↦ ⟨P, hP.trans hmn, hd⟩

/-- Upper bound on `bestL2ApproxIcc g N` from any competing polynomial `P` of degree `≤ N`. -/
theorem bestL2ApproxIcc_le_eLpNorm_sub {g : ℝ → ℝ} {N : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ N) :
    bestL2ApproxIcc g N ≤
      ENNReal.toReal (eLpNorm (fun t ↦ g t - P.eval t) 2 (volume.restrict (Icc (-1 : ℝ) 1))) := by
  rw [bestL2ApproxIcc_def]; exact csInf_le (bestL2ApproxIcc_bddBelow g N) ⟨P, hP, rfl⟩

/-- For `g ∈ L²([-1, 1])`, the degree-`N` Legendre projection `legendreProjIcc N g` attains the
best $L^2([-1, 1])$ polynomial approximation error `bestL2ApproxIcc g N`. -/
theorem bestL2ApproxIcc_eq_eLpNorm_sub_legendreProjIcc {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Icc (-1 : ℝ) 1))) (N : ℕ) :
    bestL2ApproxIcc g N =
      ENNReal.toReal (eLpNorm (fun t ↦ g t - (legendreProjIcc N g).eval t) 2
        (volume.restrict (Icc (-1 : ℝ) 1))) := by
  let u := legendreProjIcc N g
  have hu_deg : u.natDegree ≤ N := natDegree_legendreProjIcc_le N g
  refine le_antisymm (bestL2ApproxIcc_le_eLpNorm_sub hu_deg) ?_
  rw [bestL2ApproxIcc_def]; refine le_csInf (bestL2ApproxIcc_nonempty g N) ?_
  rintro d ⟨P, hP, rfl⟩
  have hgu : MemLp (fun t ↦ g t - u.eval t) 2 muIcc := hg.sub (memLp_poly u 2)
  refine eLpNorm_two_le_of_integral_le hgu (hg.sub (memLp_poly P 2)) ?_
  obtain ⟨hg_int, _⟩ := memLp_two_intervalIntegrable hg
  obtain ⟨hgu_int, hgu2_int⟩ := memLp_two_intervalIntegrable hgu
  let q : ℝ[X] := u - P
  have horth : ∫ t in (-1 : ℝ)..1, (g t - u.eval t) * q.eval t = 0 :=
    integral_sub_legendreProjIcc_mul_eval hg_int
      ((Polynomial.natDegree_sub_le u P).trans (max_le hu_deg hP))
  have hq2 : IntervalIntegrable (fun t ↦ (q.eval t) ^ 2) volume (-1) 1 :=
    (by fun_prop : Continuous fun t ↦ (q.eval t) ^ 2).intervalIntegrable (-1) 1
  have hint_eq : ∫ t in (-1 : ℝ)..1, (g t - P.eval t) ^ 2 =
      (∫ t in (-1 : ℝ)..1, (g t - u.eval t) ^ 2) + ∫ t in (-1 : ℝ)..1, (q.eval t) ^ 2 := by
    rw [show (fun t ↦ (g t - P.eval t) ^ 2) = fun t ↦
          ((g t - u.eval t) ^ 2 + (q.eval t) ^ 2) + 2 * ((g t - u.eval t) * q.eval t) by
        ext t; dsimp [q]; rw [Polynomial.eval_sub]; ring,
      intervalIntegral.integral_add (hgu2_int.add hq2)
        ((hgu_int.mul_continuousOn q.continuous.continuousOn).const_mul 2),
      intervalIntegral.integral_add hgu2_int hq2,
      intervalIntegral.integral_const_mul, horth, mul_zero, add_zero]
  linarith [intervalIntegral.integral_nonneg (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    fun t _ ↦ sq_nonneg (q.eval t)]

/-- Base-case vanishing of `bestL2ApproxIcc` on polynomials of degree at most `N`. -/
theorem bestL2ApproxIcc_poly_eq_zero {P : ℝ[X]} {N : ℕ} (hP : P.natDegree ≤ N) :
    bestL2ApproxIcc (fun t ↦ P.eval t) N = 0 :=
  le_antisymm ((bestL2ApproxIcc_le_eLpNorm_sub hP).trans_eq (by simp))
    (bestL2ApproxIcc_nonneg _ N)

/-- Constant functions have zero `L²([-1, 1])` polynomial approximation error for every `N`. -/
theorem bestL2ApproxIcc_const (c : ℝ) (N : ℕ) :
    bestL2ApproxIcc (fun _ ↦ c) N = 0 := by
  simpa using bestL2ApproxIcc_poly_eq_zero (P := Polynomial.C c) (N := N) (by simp)

/-- The zero function has zero `L²([-1, 1])` polynomial approximation error for every `N`. -/
@[simp, grind =] theorem bestL2ApproxIcc_zero (N : ℕ) :
    bestL2ApproxIcc (fun _ ↦ 0) N = 0 :=
  bestL2ApproxIcc_const 0 N

end BestL2Approx

-- ## 2. Nikol'skii Inequality on [-1, 1]

section Nikolskii

private lemma eval_sum_C_mul_legendre (n : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.legendre k).eval t =
      ∑ k ∈ Finset.range n, c k * (Polynomial.legendre k).eval t := by
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
    map_sum (Polynomial.evalRingHom t) (fun k ↦ Polynomial.C (c k) * Polynomial.legendre k) _

private lemma integral_sum_legendre_sq (n : ℕ) (c : ℕ → ℝ) :
    ∫ t in (-1 : ℝ)..1,
        ((∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.legendre k).eval t) ^ 2 =
      ∑ k ∈ Finset.range n, (2 / (2 * (k : ℝ) + 1)) * (c k) ^ 2 := by
  rw [show (fun t ↦
        ((∑ k ∈ Finset.range n, Polynomial.C (c k) * Polynomial.legendre k).eval t) ^ 2) =
      fun t ↦ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (c j * c k) * ((Polynomial.legendre j).eval t * (Polynomial.legendre k).eval t) by
      ext t; rw [eval_sum_C_mul_legendre, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun j _ ↦
      (by fun_prop : Continuous fun t ↦ _).intervalIntegrable (-1) 1]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun t ↦ _).intervalIntegrable (-1) 1,
    Finset.sum_eq_single j (fun k _ hkj ↦ by
      rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkj), mul_zero])
      (fun h ↦ absurd hj h),
    intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring

private lemma sum_range_two_mul_add_one (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (2 * (k : ℝ) + 1) / 2 = ((N : ℝ) + 1) ^ 2 / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Sharp Nikol'skii $L^2([-1, 1]) \to L^\infty([-1, 1])$ inequality for real polynomials of
degree at most `N` (`Ditzian–Tikhonov 2005`, Theorem 6.6). -/
theorem abs_eval_le_of_natDegree_le {P : ℝ[X]} {N : ℕ} (hP : P.natDegree ≤ N) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |P.eval t| ≤ ((N : ℝ) + 1) / Real.sqrt 2 *
      ENNReal.toReal (eLpNorm (fun x ↦ P.eval x) 2 (volume.restrict (Icc (-1 : ℝ) 1))) := by
  have hdeg : P.degree < ((N + 1 : ℕ) : WithBot ℕ) := by
    by_cases hP0 : P = 0; · simp [hP0]
    · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt]; omega
  obtain ⟨c, rfl⟩ := Polynomial.exists_eq_sum_legendre hdeg
  let d : ℕ → ℝ := fun k ↦ Real.sqrt (2 / (2 * (k : ℝ) + 1)) * c k
  have hl2_sq :
      (ENNReal.toReal (eLpNorm (fun x ↦
        (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.legendre k).eval x) 2
        muIcc)) ^ 2 = ∑ k ∈ Finset.range (N + 1), (d k) ^ 2 := by
    rw [eLpNorm_two_sq_eq_integral (memLp_poly _ 2), integral_sum_legendre_sq]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [d]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hpt :
      |(∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.legendre k).eval t| ≤
        ∑ k ∈ Finset.range (N + 1), |d k| * Real.sqrt ((2 * (k : ℝ) + 1) / 2) := by
    rw [eval_sum_C_mul_legendre]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hck : |c k| = |d k| * Real.sqrt ((2 * (k : ℝ) + 1) / 2) := by
      have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      calc |c k| = |c k| * Real.sqrt ((2 / (2 * (k : ℝ) + 1)) * ((2 * (k : ℝ) + 1) / 2)) := by
            rw [show (2 / (2 * (k : ℝ) + 1)) * ((2 * (k : ℝ) + 1) / 2) = 1 by field_simp [hk],
              Real.sqrt_one, mul_one]
        _ = |d k| * Real.sqrt ((2 * (k : ℝ) + 1) / 2) := by
            rw [Real.sqrt_mul (by positivity)]; dsimp [d]
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    rw [abs_mul, hck]
    exact mul_le_of_le_one_right (by positivity) (Polynomial.abs_legendre_eval_le_one k ht)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1))
    (fun k ↦ |d k|) (fun k ↦ Real.sqrt ((2 * (k : ℝ) + 1) / 2))
  have hrhs : (∑ k ∈ Finset.range (N + 1), (Real.sqrt ((2 * (k : ℝ) + 1) / 2)) ^ 2) =
      ((N : ℝ) + 1) ^ 2 / 2 := by
    rw [← sum_range_two_mul_add_one N]
    exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (by positivity)
  rw [Finset.sum_congr rfl (fun k _ ↦ sq_abs (d k)), hrhs, ← hl2_sq] at hcs
  have hsq_le :
      |(∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.legendre k).eval t| ^ 2 ≤
        (((N : ℝ) + 1) / Real.sqrt 2 *
          ENNReal.toReal (eLpNorm (fun x ↦
            (∑ k ∈ Finset.range (N + 1), Polynomial.C (c k) * Polynomial.legendre k).eval x) 2
            muIcc)) ^ 2 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hpt 2).trans (hcs.trans_eq ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Nikol'skii $L^2([-1, 1]) \to L^\infty([-1, 1])$ inequality for `1 ≤ N`. -/
theorem nikolskii_poly_uniform_le_l2 {P : ℝ[X]} {N : ℕ} (hN : 1 ≤ N) (hP : P.natDegree ≤ N)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |P.eval t| ≤ Real.sqrt 2 * (N : ℝ) *
      ENNReal.toReal (eLpNorm (fun x ↦ P.eval x) 2 (volume.restrict (Icc (-1 : ℝ) 1))) := by
  refine (abs_eval_le_of_natDegree_le hP ht).trans
    (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  calc (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    _ = (Real.sqrt 2 * Real.sqrt 2) * (N : ℝ) := by rw [← hsq2]
    _ = Real.sqrt 2 * (N : ℝ) * Real.sqrt 2 := by ring

/-- Nikol'skii $L^2([-1, 1]) \to L^q([-1, 1])$ inequality (`2 ≤ q ≤ ∞`, `1 ≤ N`). -/
theorem nikolskii_poly_eLpNorm_le {q : ℝ≥0∞} (hq : 2 ≤ q) {P : ℝ[X]} {N : ℕ} (hN : 1 ≤ N)
    (hP : P.natDegree ≤ N) :
    ENNReal.toReal (eLpNorm (fun t ↦ P.eval t) q (volume.restrict (Icc (-1 : ℝ) 1))) ≤
      Real.sqrt 2 * (N : ℝ) ^ (1 - 2 * (if q = ⊤ then (0 : ℝ) else 1 / q.toReal)) *
        ENNReal.toReal (eLpNorm (fun t ↦ P.eval t) 2 (volume.restrict (Icc (-1 : ℝ) 1))) := by
  set L2 : ℝ := ENNReal.toReal (eLpNorm (fun t ↦ P.eval t) 2 muIcc)
  set M : ℝ := Real.sqrt 2 * (N : ℝ) * L2
  have hM_nn : 0 ≤ M := by positivity
  have hae : ∀ᵐ t ∂muIcc, ‖P.eval t‖ ≤ M :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      simpa only [Real.norm_eq_abs] using nikolskii_poly_uniform_le_l2 hN hP ht
  by_cases htop : q = ⊤
  · subst htop; simp only [↓reduceIte, mul_zero, sub_zero, Real.rpow_one]
    exact toReal_eLpNorm_top_le_of_ae_bound P.continuous.aestronglyMeasurable hM_nn hae
  · simp only [htop, ↓reduceIte]
    have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hq).ne'
    have hr2 : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono htop hq
    have hr0 : 0 < q.toReal := by linarith
    have hL2_nn : 0 ≤ L2 := ENNReal.toReal_nonneg
    have hlint2 : ∫⁻ t, ‖P.eval t‖ₑ ^ (2 : ℝ) ∂muIcc = ENNReal.ofReal (L2 ^ 2) := by
      have hsq := congrArg (· ^ (2 : ℝ)) (eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := muIcc)
        (p := 2) (by norm_num) (by norm_num) P.continuous.aestronglyMeasurable)
      rw [← ENNReal.rpow_mul, ENNReal.toReal_ofNat,
        show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
      rw [← hsq, (ENNReal.ofReal_toReal (memLp_poly P 2).eLpNorm_ne_top).symm,
        ENNReal.ofReal_rpow_of_nonneg hL2_nn (by norm_num), Real.rpow_two]
    have hint_le : ∫⁻ t, ‖P.eval t‖ₑ ^ q.toReal ∂muIcc ≤
        ENNReal.ofReal (M ^ (q.toReal - 2) * L2 ^ 2) := by
      have hsub : 0 ≤ q.toReal - 2 := sub_nonneg.mpr hr2
      have hpt : ∫⁻ t, ‖P.eval t‖ₑ ^ q.toReal ∂muIcc ≤
          ∫⁻ t, ENNReal.ofReal (M ^ (q.toReal - 2)) * ‖P.eval t‖ₑ ^ (2 : ℝ) ∂muIcc := by
        refine lintegral_mono_ae (hae.mono fun t ht ↦ ?_)
        have ht' : ‖P.eval t‖ₑ ≤ ENNReal.ofReal M := by
          simpa [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal ht
        conv_lhs =>
          rw [show q.toReal = (q.toReal - 2) + 2 by ring,
            ENNReal.rpow_add_of_nonneg (q.toReal - 2) 2 hsub (by norm_num)]
        rw [← ENNReal.ofReal_rpow_of_nonneg hM_nn hsub]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow ht' hsub) _
      refine hpt.trans_eq ?_
      rw [lintegral_const_mul _ (P.continuous.measurable.eNorm.pow_const _), hlint2,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _)]
    have halg : M ^ (q.toReal - 2) * L2 ^ 2 =
        ((Real.sqrt 2 * (N : ℝ)) ^ (1 - 2 * (1 / q.toReal)) * L2) ^ q.toReal := by
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hL2_nn,
        ← Real.rpow_mul (by positivity),
        show (1 - 2 * (1 / q.toReal)) * q.toReal = q.toReal - 2 by field_simp [hr0.ne']]
      dsimp [M]; rw [Real.mul_rpow (by positivity) hL2_nn, mul_assoc, ← Real.rpow_two L2,
        ← Real.rpow_add' hL2_nn (show q.toReal - 2 + 2 ≠ 0 by linarith),
        show q.toReal - 2 + 2 = q.toReal by ring]
    have hpow : eLpNorm (fun t ↦ P.eval t) q muIcc ≤
        ENNReal.ofReal ((Real.sqrt 2 * (N : ℝ)) ^ (1 - 2 * (1 / q.toReal)) * L2) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 htop P.continuous.aestronglyMeasurable]
      have hbase_nn : 0 ≤ ((Real.sqrt 2 * (N : ℝ)) ^ (1 - 2 * (1 / q.toReal)) * L2) ^ q.toReal :=
        by positivity
      refine (ENNReal.rpow_le_rpow (hint_le.trans_eq (by rw [halg]))
        (div_nonneg zero_le_one hr0.le)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg hbase_nn (div_nonneg zero_le_one hr0.le),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hr0.ne', Real.rpow_one]
    have hsqrt_le : (Real.sqrt 2) ^ (1 - 2 * (1 / q.toReal)) ≤ Real.sqrt 2 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (Real.rpow_le_rpow_of_exponent_le h1
        (by linarith [show 0 ≤ 2 * (1 / q.toReal) by positivity])).trans_eq (Real.rpow_one _)
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity), Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg (by positivity) _)) hL2_nn

/-- Sharpness witness for `abs_eval_le_of_natDegree_le`: the polynomial
$Q_N(t) = \sum_{k=0}^N (k + 1/2) P_k(t)$ attains equality at $t = 1$. -/
theorem nikolskii_uniform_sharp_witness (N : ℕ) :
    let Q : ℝ[X] := ∑ k ∈ Finset.range (N + 1),
      Polynomial.C ((k : ℝ) + 1 / 2) * Polynomial.legendre k
    Q.natDegree ≤ N ∧
      Q.eval 1 = ((N : ℝ) + 1) / Real.sqrt 2 *
        ENNReal.toReal (eLpNorm (fun t ↦ Q.eval t) 2 (volume.restrict (Icc (-1 : ℝ) 1))) := by
  intro Q
  have hdeg : Q.natDegree ≤ N :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_legendre k).le).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hval : Q.eval 1 = ((N : ℝ) + 1) ^ 2 / 2 := by
    dsimp [Q]; rw [eval_sum_C_mul_legendre]
    simp only [Polynomial.legendre_eval_one, mul_one]
    rw [show (fun k : ℕ ↦ (k : ℝ) + 1 / 2) = fun k : ℕ ↦ (2 * (k : ℝ) + 1) / 2 by ext k; ring]
    exact sum_range_two_mul_add_one N
  have hl2_sq : (ENNReal.toReal (eLpNorm (fun t ↦ Q.eval t) 2 muIcc)) ^ 2 =
      ((N : ℝ) + 1) ^ 2 / 2 := by
    rw [eLpNorm_two_sq_eq_integral (memLp_poly Q 2)]
    dsimp [Q]; rw [integral_sum_legendre_sq]
    rw [show (fun k : ℕ ↦ (2 / (2 * (k : ℝ) + 1)) * ((k : ℝ) + 1 / 2) ^ 2) =
        fun k : ℕ ↦ (2 * (k : ℝ) + 1) / 2 by
      ext k; rw [show (k : ℝ) + 1 / 2 = (2 * (k : ℝ) + 1) / 2 by ring]
      have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]]
    exact sum_range_two_mul_add_one N
  have hl2 : ENNReal.toReal (eLpNorm (fun t ↦ Q.eval t) 2 muIcc) =
      ((N : ℝ) + 1) / Real.sqrt 2 := by
    have hsq : (((N : ℝ) + 1) / Real.sqrt 2) ^ 2 = ((N : ℝ) + 1) ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    exact le_antisymm (le_of_sq_le_sq (hl2_sq.trans hsq.symm).le (by positivity))
      (le_of_sq_le_sq (hsq.trans hl2_sq.symm).le ENNReal.toReal_nonneg)
  refine ⟨hdeg, ?_⟩
  rw [hval, hl2, div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (by norm_num)]

end Nikolskii

-- ## 3. Ditzian-Tikhonov / Ul'yanov Inequality

section Ulyanov

/-- Ul'yanov integrability exponent: `1` for `q = ⊤` and `q.toReal` for finite `q`. -/
@[expose] def ulyanovExp (q : ℝ≥0∞) : ℝ := if q = ⊤ then 1 else q.toReal

/-- Definitional unfolding of `Approximation.ulyanovExp`. -/
lemma ulyanovExp_def (q : ℝ≥0∞) :
    ulyanovExp q = if q = ⊤ then 1 else q.toReal := rfl

/-- Evaluation of `ulyanovExp` at `⊤`. -/
@[simp, grind =] theorem ulyanovExp_top : ulyanovExp ⊤ = 1 := rfl

/-- Evaluation of `ulyanovExp` at a finite exponent `q ≠ ⊤`. -/
@[simp, grind =] theorem ulyanovExp_of_ne_top {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    ulyanovExp q = q.toReal := by
  rw [ulyanovExp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]

/-- Explicit constant depending only on `q` in the Ditzian–Tikhonov / Ul'yanov inequality. -/
@[expose] def ulyanovConst (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 12 * Real.sqrt 2
  else if 2 < q then 512 * Real.sqrt 2 / ((2 : ℝ) ^ (1 / (q.toReal - 1)) - 1)
  else 1

/-- Definitional unfolding of `Approximation.ulyanovConst`. -/
lemma ulyanovConst_def (q : ℝ≥0∞) :
    ulyanovConst q =
      if q = ⊤ then 12 * Real.sqrt 2
      else if 2 < q then 512 * Real.sqrt 2 / ((2 : ℝ) ^ (1 / (q.toReal - 1)) - 1)
      else 1 := rfl

/-- Positivity of `Approximation.ulyanovConst` for every `q : ℝ≥0∞`. -/
theorem ulyanovConst_pos (q : ℝ≥0∞) : 0 < ulyanovConst q := by
  rw [ulyanovConst_def]; split_ifs with h1 h2
  · positivity
  · have hq2 : 2 < q.toReal := by
      rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp]; exact ENNReal.toReal_strict_mono h1 h2
    have hden : 0 < (2 : ℝ) ^ (1 / (q.toReal - 1)) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos zero_lt_one (by linarith)))
    positivity
  · norm_num

private lemma legendreProjIcc_dyadic_diff_le {g : ℝ → ℝ} (hg : MemLp g 2 muIcc) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(legendreProjIcc (2 ^ (j + 1)) g).eval t - (legendreProjIcc (2 ^ j) g).eval t| ≤
      4 * Real.sqrt 2 * ((2 : ℝ) ^ j * bestL2ApproxIcc g (2 ^ j)) := by
  let P := legendreProjIcc (2 ^ (j + 1)) g - legendreProjIcc (2 ^ j) g
  have hP_deg : P.natDegree ≤ 2 ^ (j + 1) :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_legendreProjIcc_le (2 ^ (j + 1)) g)
      ((natDegree_legendreProjIcc_le (2 ^ j) g).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))))
  have hL2 : ENNReal.toReal (eLpNorm (fun x ↦ P.eval x) 2 muIcc) ≤
      2 * bestL2ApproxIcc g (2 ^ j) := by
    let f₁ : ℝ → ℝ := fun x ↦ g x - (legendreProjIcc (2 ^ j) g).eval x
    let f₂ : ℝ → ℝ := fun x ↦ g x - (legendreProjIcc (2 ^ (j + 1)) g).eval x
    have heq : (fun x ↦ P.eval x) = fun x ↦ f₁ x + (-f₂) x := by
      ext x; dsimp [P, f₁, f₂]; rw [Polynomial.eval_sub]; ring
    have htri := toReal_eLpNorm_two_add_le
      (hg.sub (memLp_poly (legendreProjIcc (2 ^ j) g) 2))
      (hg.sub (memLp_poly (legendreProjIcc (2 ^ (j + 1)) g) 2)).neg
    change ENNReal.toReal (eLpNorm (fun x ↦ f₁ x + (-f₂) x) 2 muIcc) ≤
      ENNReal.toReal (eLpNorm f₁ 2 muIcc) + ENNReal.toReal (eLpNorm (-f₂) 2 muIcc) at htri
    rw [eLpNorm_neg, ← bestL2ApproxIcc_eq_eLpNorm_sub_legendreProjIcc hg (2 ^ j),
      ← bestL2ApproxIcc_eq_eLpNorm_sub_legendreProjIcc hg (2 ^ (j + 1)), ← heq] at htri
    linarith [bestL2ApproxIcc_antitone (g := g)
      (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.le_succ j))]
  rw [← Polynomial.eval_sub _ _ t]
  refine (nikolskii_poly_uniform_le_l2 (Nat.one_le_pow _ _ (by norm_num)) hP_deg ht).trans ?_
  rw [show ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j by push_cast; rw [pow_succ']]
  exact (mul_le_mul_of_nonneg_left hL2 (by positivity)).trans_eq (by ring)

private lemma legendreProjIcc_dyadic_eval_le {g : ℝ → ℝ} (hg : MemLp g 2 muIcc) (m : ℕ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(legendreProjIcc (2 ^ m) g).eval t| ≤
      Real.sqrt 2 * ENNReal.toReal (eLpNorm g 2 muIcc) +
        4 * Real.sqrt 2 * ∑ j ∈ Finset.range m, (2 : ℝ) ^ j * bestL2ApproxIcc g (2 ^ j) := by
  induction m with
  | zero =>
    obtain ⟨hg_int, hg2_int⟩ := memLp_two_intervalIntegrable hg
    have h0 := nikolskii_poly_uniform_le_l2 (P := legendreProjIcc 1 g) (N := 1) le_rfl
      (natDegree_legendreProjIcc_le 1 g) ht
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    simp only [Nat.cast_one, mul_one] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (eLpNorm_two_le_of_integral_le (memLp_poly _ 2) hg
      (integral_legendreProjIcc_sq_le hg_int hg2_int 1)) (by positivity))
  | succ m ih =>
    rw [show (legendreProjIcc (2 ^ (m + 1)) g).eval t =
        (legendreProjIcc (2 ^ m) g).eval t +
          ((legendreProjIcc (2 ^ (m + 1)) g).eval t - (legendreProjIcc (2 ^ m) g).eval t) by ring,
      Finset.sum_range_succ, mul_add, ← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add ih (legendreProjIcc_dyadic_diff_le hg m ht))

private lemma sum_Ioc_dyadic_eq {f : ℕ → ℝ} :
    ∀ M : ℕ, ∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), f k =
      ∑ k ∈ Finset.Ioc (1 : ℕ) (2 ^ M), f k
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, sum_Ioc_dyadic_eq M, ← Finset.sum_union (Finset.disjoint_left.mpr
      fun _ hA hB ↦ by simp only [Finset.mem_Ioc] at hA hB; omega)]
    exact Finset.sum_congr (by
      have h1 : 1 ≤ 2 ^ M := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)
      ext k; simp only [Finset.mem_union, Finset.mem_Ioc]; omega) fun _ _ ↦ rfl

private lemma sum_range_dyadic_weight_le {g : ℝ → ℝ} (p s : ℝ) (hp : 0 ≤ p)
    (hsumm : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
      (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p)) (N : ℕ) :
    ∑ j ∈ Finset.range N, (2 : ℝ) ^ (s * (j : ℝ)) * (bestL2ApproxIcc g (2 ^ j)) ^ p ≤
      2 * max 1 ((2 : ℝ) ^ (s - 1)) *
        ∑' k : ℕ, (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p) := by
  set S : ℝ := ∑' k : ℕ, (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p)
  set C : ℝ := max 1 ((2 : ℝ) ^ (s - 1))
  have hC1 : 1 ≤ C := le_max_left _ _
  cases N with
  | zero =>
    have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦ by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity)
        (Real.rpow_nonneg (bestL2ApproxIcc_nonneg g k) _)]
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ N =>
    rw [Finset.sum_range_succ']
    have htail : ∑ m ∈ Finset.range N, (2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ)) *
        (bestL2ApproxIcc g (2 ^ (m + 1))) ^ p ≤
        2 * C * ∑ k ∈ Finset.Ioc (1 : ℕ) (2 ^ N),
          (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p := by
      rw [← sum_Ioc_dyadic_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hblk : ∑ k ∈ Finset.Ioc ((2 ^ m : ℕ)) (2 ^ (m + 1)),
          (2 : ℝ) ^ ((s - 1) * ((m + 1 : ℕ) : ℝ)) * (bestL2ApproxIcc g (2 ^ (m + 1))) ^ p ≤
          C * ∑ k ∈ Finset.Ioc ((2 ^ m : ℕ)) (2 ^ (m + 1)),
            (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have ha_le : (bestL2ApproxIcc g (2 ^ (m + 1))) ^ p ≤ (bestL2ApproxIcc g k) ^ p :=
          Real.rpow_le_rpow (bestL2ApproxIcc_nonneg g _) (bestL2ApproxIcc_antitone hk2) hp
        have hp_le : (2 : ℝ) ^ ((s - 1) * ((m + 1 : ℕ) : ℝ)) ≤ C * (k : ℝ) ^ (s - 1) := by
          rcases le_or_gt (s - 1) 0 with hs | hs
          · rw [mul_comm, Real.rpow_mul (by norm_num)]
            exact (Real.rpow_le_rpow_of_nonpos hk_pos
              (by rw [Real.rpow_natCast]; exact_mod_cast hk2) hs).trans
              (le_mul_of_one_le_left (by positivity) hC1)
          · have hpow : (2 : ℝ) ^ ((s - 1) * (m : ℝ)) ≤ (k : ℝ) ^ (s - 1) := by
              rw [mul_comm, Real.rpow_mul (by norm_num)]
              exact Real.rpow_le_rpow (by positivity)
                (by rw [Real.rpow_natCast]; exact_mod_cast hk1.le) hs.le
            calc (2 : ℝ) ^ ((s - 1) * ((m + 1 : ℕ) : ℝ))
                = (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ ((s - 1) * (m : ℝ)) := by
                  rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
              _ ≤ C * (k : ℝ) ^ (s - 1) := mul_le_mul (le_max_right _ _) hpow
                  (Real.rpow_nonneg zero_le_two _) (zero_le_one.trans hC1)
        exact (mul_le_mul hp_le ha_le
          (Real.rpow_nonneg (bestL2ApproxIcc_nonneg g _) _)
          (mul_nonneg (zero_le_one.trans hC1) (Real.rpow_nonneg hk_pos.le _))).trans_eq
          (by ring)
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
        show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ, mul_two, Nat.add_sub_cancel]] at hblk
      have h2eq : (2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ)) =
          2 * (((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ ((s - 1) * ((m + 1 : ℕ) : ℝ))) := by
        calc (2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ))
            = (2 : ℝ) ^ ((1 : ℝ) + ((m : ℝ) + (s - 1) * ((m + 1 : ℕ) : ℝ))) := by
              congr 1; push_cast; ring
          _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((m : ℝ) + (s - 1) * ((m + 1 : ℕ) : ℝ)) :=
              Real.rpow_add (by norm_num) _ _
          _ = 2 * ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ ((s - 1) * ((m + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_one, Real.rpow_add (by norm_num)]
          _ = 2 * (((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ ((s - 1) * ((m + 1 : ℕ) : ℝ))) := by
              rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      calc (2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ)) * (bestL2ApproxIcc g (2 ^ (m + 1))) ^ p
          = 2 * (((2 ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ ((s - 1) * ((m + 1 : ℕ) : ℝ)) *
              (bestL2ApproxIcc g (2 ^ (m + 1))) ^ p)) := by rw [h2eq]; ring
        _ ≤ 2 * (C * ∑ k ∈ Finset.Ioc ((2 ^ m : ℕ)) (2 ^ (m + 1)),
              (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p) :=
            mul_le_mul_of_nonneg_left hblk (by norm_num)
        _ = 2 * C * ∑ k ∈ Finset.Ioc ((2 ^ m : ℕ)) (2 ^ (m + 1)),
              (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p := by ring
    have hcomb : (1 : ℝ) ^ (s - 1) * (bestL2ApproxIcc g 1) ^ p +
        ∑ k ∈ Finset.Ioc (1 : ℕ) (2 ^ N), (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p ≤ S := by
      have hsub := hsumm.sum_le_tsum ({1} ∪ Finset.Ioc (1 : ℕ) (2 ^ N)) fun k _ ↦ by
        split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity)
          (Real.rpow_nonneg (bestL2ApproxIcc_nonneg g k) _)]
      rw [Finset.sum_union (by simp : Disjoint ({1} : Finset ℕ) (Finset.Ioc 1 (2 ^ N))),
        Finset.sum_singleton] at hsub
      have hsub2 : ∑ k ∈ Finset.Ioc (1 : ℕ) (2 ^ N), (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p =
          ∑ k ∈ Finset.Ioc (1 : ℕ) (2 ^ N), if k = 0 then 0 else
            (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p :=
        Finset.sum_congr rfl fun k hk ↦ by
          have : k ≠ 0 := by have := (Finset.mem_Ioc.mp hk).1; omega
          simp [this]
      simpa [hsub2] using hsub
    have h0' : (2 : ℝ) ^ (s * (0 : ℕ)) * (bestL2ApproxIcc g (2 ^ 0)) ^ p =
        (1 : ℝ) ^ (s - 1) * (bestL2ApproxIcc g 1) ^ p := by simp
    have h0_nn : 0 ≤ (1 : ℝ) ^ (s - 1) * (bestL2ApproxIcc g 1) ^ p :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (bestL2ApproxIcc_nonneg g 1) p)
    calc ∑ k ∈ Finset.range N, (2 : ℝ) ^ (s * ((k + 1 : ℕ) : ℝ)) *
            (bestL2ApproxIcc g (2 ^ (k + 1))) ^ p +
          (2 : ℝ) ^ (s * (0 : ℕ)) * (bestL2ApproxIcc g (2 ^ 0)) ^ p
        ≤ 2 * C * ∑ k ∈ Finset.Ioc (1 : ℕ) (2 ^ N), (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p +
            2 * C * ((1 : ℝ) ^ (s - 1) * (bestL2ApproxIcc g 1) ^ p) := by
          rw [h0']; linarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 2 * C) h0_nn]
      _ = 2 * C * ((1 : ℝ) ^ (s - 1) * (bestL2ApproxIcc g 1) ^ p +
            ∑ k ∈ Finset.Ioc (1 : ℕ) (2 ^ N),
              (k : ℝ) ^ (s - 1) * (bestL2ApproxIcc g k) ^ p) := by ring
      _ ≤ 2 * C * S := mul_le_mul_of_nonneg_left hcomb (by positivity)

private lemma ulyanov_top_case {g : ℝ → ℝ} (hg : MemLp g 2 muIcc)
    (hsumm : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
      (k : ℝ) ^ ((1 - 2 * (0 : ℝ)) * 1 - 1) * (bestL2ApproxIcc g k) ^ (1 : ℝ))) :
    MemLp g ⊤ muIcc ∧ ENNReal.toReal (eLpNorm g ⊤ muIcc) ≤ 12 * Real.sqrt 2 *
      ((∑' k : ℕ, if k = 0 then (0 : ℝ) else (k : ℝ) ^ ((1 - 2 * (0 : ℝ)) * 1 - 1) *
        (bestL2ApproxIcc g k) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) +
        ENNReal.toReal (eLpNorm g 2 muIcc)) := by
  have hsumm' : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
      (k : ℝ) ^ ((1 : ℝ) - 1) * (bestL2ApproxIcc g k) ^ (1 : ℝ)) :=
    hsumm.congr fun k ↦ by split_ifs <;> simp
  set S : ℝ := ∑' k : ℕ, (if k = 0 then (0 : ℝ) else
    (k : ℝ) ^ ((1 : ℝ) - 1) * (bestL2ApproxIcc g k) ^ (1 : ℝ))
  have hS_eq : (∑' k : ℕ, if k = 0 then (0 : ℝ) else
      (k : ℝ) ^ ((1 - 2 * (0 : ℝ)) * 1 - 1) * (bestL2ApproxIcc g k) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) =
      S := by rw [div_one, Real.rpow_one]; exact tsum_congr fun k ↦ by split_ifs <;> simp
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦ by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (Real.rpow_nonneg
      (bestL2ApproxIcc_nonneg g k) _)]
  let u : ℕ → ℝ[X] := fun m ↦ legendreProjIcc (2 ^ m) g
  let f : ℕ → ℝ → ℝ := fun j t ↦ (u (j + 1)).eval t - (u j).eval t
  have hdyad_bd (N : ℕ) : ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * bestL2ApproxIcc g (2 ^ j) ≤
      2 * S := by
    have h := sum_range_dyadic_weight_le 1 1 zero_le_one hsumm' N
    rw [show (2 : ℝ) * max 1 ((2 : ℝ) ^ ((1 : ℝ) - 1)) = 2 by norm_num] at h
    simpa only [one_mul, Real.rpow_natCast, Real.rpow_one, S] using h
  have hdyad_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ j * bestL2ApproxIcc g (2 ^ j)) :=
    summable_of_sum_range_le (fun _ ↦ mul_nonneg (by positivity) (bestL2ApproxIcc_nonneg g _))
      hdyad_bd
  have htu : TendstoUniformlyOn (fun N t ↦ ∑ j ∈ Finset.range N, f j t)
      (fun t ↦ ∑' j : ℕ, f j t) atTop (Icc (-1 : ℝ) 1) :=
    tendstoUniformlyOn_tsum_nat (hdyad_sum.mul_left _) fun j t ht ↦ by
      simpa only [Real.norm_eq_abs] using legendreProjIcc_dyadic_diff_le hg j ht
  let h : ℝ → ℝ := fun t ↦ (u 0).eval t + ∑' j : ℕ, f j t
  have hpart (N : ℕ) (t : ℝ) : (u 0).eval t + ∑ j ∈ Finset.range N, f j t = (u N).eval t := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; dsimp [f]; ring
  have htu0 : TendstoUniformlyOn (fun _ : ℕ ↦ fun t ↦ (u 0).eval t)
      (fun t ↦ (u 0).eval t) atTop (Icc (-1 : ℝ) 1) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  have htu_u : TendstoUniformlyOn (fun N t ↦ (u N).eval t) h atTop (Icc (-1 : ℝ) 1) :=
    (htu0.add htu).congr (Eventually.of_forall fun N t _ ↦ by dsimp; exact hpart N t)
  have hh_mem : MemLp h 2 muIcc := continuousOn_memLp
    (htu_u.continuousOn (Eventually.of_forall fun N ↦ (u N).continuous.continuousOn).frequently) 2
  have ha_tend : Tendsto (fun N ↦ bestL2ApproxIcc g (2 ^ N)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdyad_sum.tendsto_atTop_zero
      (fun _ ↦ bestL2ApproxIcc_nonneg g _)
      (fun _ ↦ le_mul_of_one_le_left (bestL2ApproxIcc_nonneg g _) (one_le_pow₀ (by norm_num)))
  have hgh_zero : ENNReal.toReal (eLpNorm (fun t ↦ g t - h t) 2 muIcc) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ENNReal.toReal_nonneg
    rw [zero_add]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ha_tend.eventually (gt_mem_nhds (half_pos hε)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp htu_u)
      (ε / (2 * Real.sqrt 2)) (by positivity))
    set N := max N₁ N₂
    have htri := toReal_eLpNorm_two_add_le (hg.sub (memLp_poly (u N) 2))
      ((memLp_poly (u N) 2).sub hh_mem)
    change ENNReal.toReal (eLpNorm (fun t ↦ (g t - (u N).eval t) + ((u N).eval t - h t)) 2 muIcc) ≤
      ENNReal.toReal (eLpNorm (fun t ↦ g t - (u N).eval t) 2 muIcc) +
        ENNReal.toReal (eLpNorm (fun t ↦ (u N).eval t - h t) 2 muIcc) at htri
    rw [show (fun t ↦ (g t - (u N).eval t) + ((u N).eval t - h t)) = fun t ↦ g t - h t by
        ext t; ring,
      ← bestL2ApproxIcc_eq_eLpNorm_sub_legendreProjIcc hg (2 ^ N)] at htri
    have hpt : ∀ᵐ t ∂muIcc, ‖(u N).eval t - h t‖ ≤ ε / (2 * Real.sqrt 2) :=
      ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
        exact (hN₂ N (le_max_right N₁ N₂) t ht).le
    have hbd1 : eLpNorm (fun t ↦ (u N).eval t - h t) 2 muIcc ≤ ENNReal.ofReal (ε / 2) := by
      refine (eLpNorm_le_of_ae_bound (p := 2)
        ((memLp_poly (u N) 2).sub hh_mem).aestronglyMeasurable hpt).trans_eq ?_
      rw [muIcc_univ, ENNReal.toReal_ofNat, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← one_div, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      congr 1; field_simp [hsq]
    have hbd2 : ENNReal.toReal (eLpNorm (fun t ↦ (u N).eval t - h t) 2 muIcc) ≤ ε / 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd1).trans_eq
        (ENNReal.toReal_ofReal (half_pos hε).le)
    linarith [hN₁ N (le_max_left N₁ N₂)]
  have hgh_ae : g =ᵐ[muIcc] h := by
    have hsub_mem : MemLp (fun t ↦ g t - h t) 2 muIcc := hg.sub hh_mem
    have hz : eLpNorm (fun t ↦ g t - h t) 2 muIcc = 0 := by
      rw [← ENNReal.ofReal_toReal hsub_mem.eLpNorm_ne_top, hgh_zero, ENNReal.ofReal_zero]
    exact ((eLpNorm_eq_zero_iff (by norm_num)).mp hz).mono fun _ ht ↦ sub_eq_zero.mp ht
  set C : ℝ := 12 * Real.sqrt 2 * (S + ENNReal.toReal (eLpNorm g 2 muIcc))
  have hh_bd : ∀ t ∈ Icc (-1 : ℝ) 1, ‖h t‖ ≤ C := fun t ht ↦ by
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (htu_u.tendsto_at ht))
      (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs]
    refine (legendreProjIcc_dyadic_eval_le hg N ht).trans ?_
    have hsum_le : ∑ j ∈ Finset.range N, (2 : ℝ) ^ j * bestL2ApproxIcc g (2 ^ j) ≤ 3 * S :=
      (hdyad_bd N).trans (by linarith)
    dsimp [C]; nlinarith [Real.sqrt_nonneg 2, ENNReal.toReal_nonneg (a := eLpNorm g 2 muIcc)]
  have hg_bd : ∀ᵐ t ∂muIcc, ‖g t‖ ≤ C := by
    filter_upwards [hgh_ae, ae_restrict_of_forall_mem measurableSet_Icc hh_bd] with t h1 h2
    rwa [h1]
  refine ⟨memLp_top_of_bound hg.aestronglyMeasurable C hg_bd, ?_⟩
  rw [hS_eq]
  exact toReal_eLpNorm_top_le_of_ae_bound hg.aestronglyMeasurable (by positivity) hg_bd

private lemma discrete_hardy_le {r : ℝ} (hr : 2 < r) {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 / 4 : ℝ) ^ m *
        (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j * a j) ^ r ≤
      2 * ((2 : ℝ) ^ (1 / (r - 1)) / ((2 : ℝ) ^ (1 / (r - 1)) - 1)) ^ (r - 1) *
        ∑ j ∈ Finset.range N, (2 : ℝ) ^ ((r - 2) * (j : ℝ)) * (a j) ^ r := by
  set c : ℝ := (2 : ℝ) ^ (1 / (r - 1))
  have hr1 : 0 < r - 1 := by linarith
  have hr0 : r ≠ 0 := by linarith
  have hc1 : 1 < c := Real.one_lt_rpow (by norm_num) (by positivity)
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hc_sub_pos : 0 < c - 1 := sub_pos.mpr hc1
  set p : ℝ := r / (r - 1)
  have hpq : p.HolderConjugate r := by
    rw [Real.holderConjugate_iff]; refine ⟨by rw [one_lt_div hr1]; linarith, ?_⟩
    dsimp [p]; field_simp [hr1.ne']; ring
  have hstep (m : ℕ) : (1 / 4 : ℝ) ^ m *
      (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j * a j) ^ r ≤
      (c / (c - 1)) ^ (r - 1) * ∑ j ∈ Finset.range (m + 1),
        (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r) := by
    let f : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((j : ℝ) / r)
    let h : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((1 - 1 / r) * (j : ℝ)) * a j
    have hf_nn (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
    have hh_nn (j : ℕ) : 0 ≤ h j := by dsimp [h]; exact mul_nonneg (by positivity) (ha j)
    have hprod (j : ℕ) : f j * h j = (2 : ℝ) ^ j * a j := by
      dsimp [f, h]; rw [← mul_assoc, ← Real.rpow_add (by norm_num),
        show (j : ℝ) / r + (1 - 1 / r) * (j : ℝ) = (j : ℝ) by ring, Real.rpow_natCast]
    have hhol := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range (m + 1)) (f := f) (g := h)
      hpq (fun j _ ↦ hf_nn j) (fun j _ ↦ hh_nn j)
    simp_rw [hprod] at hhol
    have hfp_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1), (f j) ^ p :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hf_nn j) _
    have hhr_nn : 0 ≤ ∑ j ∈ Finset.range (m + 1), (h j) ^ r :=
      Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hh_nn j) _
    have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by positivity) (ha j)) hhol (by linarith : 0 ≤ r)
    rw [Real.mul_rpow (Real.rpow_nonneg hfp_nn _) (Real.rpow_nonneg hhr_nn _),
      ← Real.rpow_mul hfp_nn, ← Real.rpow_mul hhr_nn, one_div_mul_cancel hr0, Real.rpow_one,
      show 1 / p * r = r - 1 by dsimp [p]; field_simp [hr1.ne', hr0]] at hrpow
    have hX_pow : (∑ j ∈ Finset.range (m + 1), (f j) ^ p) ^ (r - 1) ≤
        (c / (c - 1)) ^ (r - 1) * (2 : ℝ) ^ m := by
      have hX : ∑ j ∈ Finset.range (m + 1), (f j) ^ p ≤ (c / (c - 1)) * c ^ m := by
        simp_rw [show ∀ j : ℕ, (f j) ^ p = c ^ j by
          intro j; dsimp [f, c, p]
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast c, ← Real.rpow_mul (by norm_num)]
          congr 1; field_simp [hr1.ne', hr0]]
        rw [geom_sum_eq hc1.ne']
        exact (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hc_sub_pos.le).trans_eq
          (by rw [pow_succ']; ring)
      refine (Real.rpow_le_rpow hfp_nn hX hr1.le).trans_eq ?_
      rw [Real.mul_rpow (div_nonneg hc_pos.le hc_sub_pos.le) (pow_nonneg hc_pos.le m),
        ← Real.rpow_natCast c m, ← Real.rpow_mul hc_pos.le, mul_comm (m : ℝ) (r - 1),
        Real.rpow_mul hc_pos.le, show c ^ (r - 1) = 2 by
          dsimp [c]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hr1.ne', Real.rpow_one],
        Real.rpow_natCast]
    simp_rw [show ∀ j : ℕ, (h j) ^ r = (2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r by
      intro j; dsimp [h]; rw [Real.mul_rpow (by positivity) (ha j), ← Real.rpow_mul (by norm_num)]
      congr 2; field_simp [hr0]] at hrpow
    have h42m : (1 / 4 : ℝ) ^ m * (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    calc (1 / 4 : ℝ) ^ m * (∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j * a j) ^ r
        ≤ (1 / 4 : ℝ) ^ m * (((c / (c - 1)) ^ (r - 1) * (2 : ℝ) ^ m) *
            ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r) :=
          mul_le_mul_of_nonneg_left (hrpow.trans (mul_le_mul_of_nonneg_right hX_pow
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (ha _) _))))
            (by positivity)
      _ = (c / (c - 1)) ^ (r - 1) * ∑ j ∈ Finset.range (m + 1),
            (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r) := by
          rw [← Finset.mul_sum, ← h42m]; ring
  refine (Finset.sum_le_sum fun m _ ↦ hstep m).trans ?_; rw [← Finset.mul_sum]
  have hswap : ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1),
      (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r) =
      ∑ j ∈ Finset.range N, ((2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r) *
        ∑ m ∈ Finset.range N, if j ≤ m then (1 / 2 : ℝ) ^ m else 0 := by
    have hsplit (m : ℕ) (hm : m ∈ Finset.range N) :
        ∑ j ∈ Finset.range (m + 1),
          (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r) =
        ∑ j ∈ Finset.range N, if j ≤ m then
          (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r) else 0 := by
      have hmN := Finset.mem_range.mp hm
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega)
        fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
  rw [hswap]
  have hgeo (j : ℕ) : ∑ m ∈ Finset.range N, (if j ≤ m then (1 / 2 : ℝ) ^ m else 0) ≤
      2 * (1 / 2 : ℝ) ^ j := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact Finset.mem_Ico.mpr ⟨hm.2, hm.1⟩)
      fun _ _ _ ↦ by positivity).trans ?_
    rcases le_or_gt N j with hNj | hjN
    · rw [Finset.Ico_eq_empty_of_le hNj, Finset.sum_empty]; positivity
    · rw [Finset.sum_Ico_eq_sum_range]
      simp_rw [pow_add, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hle2 : ((1 / 2 : ℝ) ^ (N - j) - 1) / (1 / 2 - 1) ≤ 2 := by
        rw [show ((1 / 2 : ℝ) ^ (N - j) - 1) / (1 / 2 - 1) =
          2 * (1 - (1 / 2 : ℝ) ^ (N - j)) by ring]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N - j)]
      exact (mul_le_mul_of_nonneg_left hle2 (pow_nonneg (by norm_num) j)).trans_eq (mul_comm _ _)
  have hsum_j : ∑ j ∈ Finset.range N, ((2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r) *
      ∑ m ∈ Finset.range N, (if j ≤ m then (1 / 2 : ℝ) ^ m else 0) ≤
      ∑ j ∈ Finset.range N, 2 * ((2 : ℝ) ^ ((r - 2) * (j : ℝ)) * (a j) ^ r) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine (mul_le_mul_of_nonneg_left (hgeo j)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (ha j) _))).trans_eq ?_
    have hpow2 : (2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (1 / 2 : ℝ) ^ j =
        (2 : ℝ) ^ ((r - 2) * (j : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_add (by norm_num)]; congr 1; ring
    calc (2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (a j) ^ r * (2 * (1 / 2 : ℝ) ^ j)
        = 2 * ((2 : ℝ) ^ ((r - 1) * (j : ℝ)) * (1 / 2 : ℝ) ^ j * (a j) ^ r) := by ring
      _ = 2 * ((2 : ℝ) ^ ((r - 2) * (j : ℝ)) * (a j) ^ r) := by rw [hpow2]
  have hfactor : 0 ≤ (c / (c - 1)) ^ (r - 1) :=
    Real.rpow_nonneg (div_nonneg hc_pos.le hc_sub_pos.le) _
  refine (mul_le_mul_of_nonneg_left hsum_j hfactor).trans_eq ?_
  rw [← Finset.mul_sum]; ring

private lemma ulyanov_finite_case {q : ℝ≥0∞} (hq2 : 2 < q) (hqtop : q ≠ ⊤) {g : ℝ → ℝ}
    (hg : MemLp g 2 muIcc)
    (hsumm : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
      (k : ℝ) ^ ((1 - 2 * (1 / q.toReal)) * q.toReal - 1) * (bestL2ApproxIcc g k) ^ q.toReal)) :
    MemLp g q muIcc ∧ ENNReal.toReal (eLpNorm g q muIcc) ≤
      (512 * Real.sqrt 2 / ((2 : ℝ) ^ (1 / (q.toReal - 1)) - 1)) *
        ((∑' k : ℕ, if k = 0 then (0 : ℝ) else
          (k : ℝ) ^ ((1 - 2 * (1 / q.toReal)) * q.toReal - 1) * (bestL2ApproxIcc g k) ^ q.toReal) ^
            (1 / q.toReal) +
          ENNReal.toReal (eLpNorm g 2 muIcc)) := by
  set r : ℝ := q.toReal
  have hr2 : 2 < r := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp]; exact ENNReal.toReal_strict_mono hqtop hq2
  have hr0 : 0 < r := by linarith
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hq2.le).ne'
  have hexp_eq : (1 - 2 * (1 / r)) * r - 1 = (r - 2) - 1 := by field_simp [hr0.ne']
  have hsumm' : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
      (k : ℝ) ^ ((r - 2) - 1) * (bestL2ApproxIcc g k) ^ r) := by
    simpa only [hexp_eq] using hsumm
  set S : ℝ := ∑' k : ℕ, (if k = 0 then (0 : ℝ) else
    (k : ℝ) ^ ((r - 2) - 1) * (bestL2ApproxIcc g k) ^ r)
  have hS_nn : 0 ≤ S := tsum_nonneg fun k ↦ by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity)
      (Real.rpow_nonneg (bestL2ApproxIcc_nonneg g k) _)]
  set L2 : ℝ := ENNReal.toReal (eLpNorm g 2 muIcc)
  have hL2_nn : 0 ≤ L2 := ENNReal.toReal_nonneg
  set a : ℕ → ℝ := fun j ↦ bestL2ApproxIcc g (2 ^ j)
  set B : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ j * a j
  set M : ℕ → ℝ := fun m ↦ Real.sqrt 2 * L2 + 4 * Real.sqrt 2 * B m
  have ha_nn (j : ℕ) : 0 ≤ a j := bestL2ApproxIcc_nonneg g (2 ^ j)
  have hB_nn (m : ℕ) : 0 ≤ B m := Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (ha_nn j)
  have hM_nn (m : ℕ) : 0 ≤ M m := add_nonneg (by positivity) (mul_nonneg (by positivity) (hB_nn m))
  let u : ℕ → ℝ[X] := fun m ↦ legendreProjIcc (2 ^ m) g
  have hu_bd (m : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : |(u m).eval t| ≤ M m := by
    refine (legendreProjIcc_dyadic_eval_le hg m ht).trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ m)) (f := fun j ↦ (2 : ℝ) ^ j * a j)
      fun _ _ _ ↦ mul_nonneg (by positivity) (ha_nn _)) (by positivity)
  have hM_ge (m : ℕ) : (2 : ℝ) ^ (m + 1) * a m ≤ M m := by
    have hterm := Finset.single_le_sum (f := fun j ↦ (2 : ℝ) ^ j * a j)
      (fun _ _ ↦ mul_nonneg (by positivity) (ha_nn _)) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have h42 : 2 ≤ 4 * Real.sqrt 2 := by
      have : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    calc (2 : ℝ) ^ (m + 1) * a m = 2 * ((2 : ℝ) ^ m * a m) := by ring
      _ ≤ 4 * Real.sqrt 2 * B m :=
          mul_le_mul h42 hterm (mul_nonneg (by positivity) (ha_nn m)) (by positivity)
      _ ≤ M m := le_add_of_nonneg_left (by positivity)
  let g₀ : ℝ → ℝ := hg.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_abs : Measurable fun t ↦ |g₀ t| := continuous_abs.measurable.comp hg₀_meas
  have hgg₀ : g =ᵐ[muIcc] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  let E : ℕ → Set ℝ := fun m ↦ {t ∈ Icc (-1 : ℝ) 1 | 2 * M m < |g₀ t|}
  have hE_le (m : ℕ) : muIcc (E m) ≤ (1 / 4 : ℝ≥0∞) ^ (m + 1) := by
    have he_am : eLpNorm (fun t ↦ g₀ t - (u m).eval t) 2 muIcc = ENNReal.ofReal (a m) := by
      have hcongr : eLpNorm (fun t ↦ g₀ t - (u m).eval t) 2 muIcc =
          eLpNorm (fun t ↦ g t - (u m).eval t) 2 muIcc :=
        eLpNorm_congr_ae (hgg₀.symm.mono fun t ht ↦ by simp [ht])
      rw [hcongr]
      have hsub_ne : eLpNorm (fun t ↦ g t - (legendreProjIcc (2 ^ m) g).eval t) 2 muIcc ≠ ⊤ :=
        (hg.sub (memLp_poly (legendreProjIcc (2 ^ m) g) 2)).eLpNorm_ne_top
      exact (ENNReal.ofReal_toReal hsub_ne).symm.trans
        (congrArg ENNReal.ofReal (bestL2ApproxIcc_eq_eLpNorm_sub_legendreProjIcc hg (2 ^ m)).symm)
    rcases eq_or_lt_of_le (ha_nn m) with ha0 | ha_pos
    · have hz : eLpNorm (fun t ↦ g₀ t - (u m).eval t) 2 muIcc = 0 := by rw [he_am, ← ha0]; simp
      have hae : g₀ =ᵐ[muIcc] fun t ↦ (u m).eval t :=
        ((eLpNorm_eq_zero_iff (by norm_num)).mp hz).mono fun _ h ↦ sub_eq_zero.mp h
      have hnull : ∀ᵐ t ∂muIcc, t ∉ E m := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht hIcc hE
        dsimp [E] at hE; have := hu_bd m hIcc; rw [ht] at hE; linarith [hE.2, hM_nn m]
      rw [measure_eq_zero_iff_ae_notMem.mpr hnull]; simp
    · have hM_pos : 0 < M m := lt_of_lt_of_le (mul_pos (by positivity) ha_pos) (hM_ge m)
      have hsub : E m ⊆ {t | ENNReal.ofReal (M m) ≤ ‖g₀ t - (u m).eval t‖ₑ} := by
        intro t ⟨htIcc, htgt⟩
        have hdiff : M m ≤ |g₀ t - (u m).eval t| := by
          have := hu_bd m htIcc; have := abs_sub_abs_le_abs_sub (g₀ t) ((u m).eval t); linarith
        simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hdiff
      have hcheb := mul_meas_ge_le_pow_eLpNorm' (μ := muIcc) (p := 2) (by norm_num) (by norm_num)
        (f := fun t ↦ g₀ t - (u m).eval t) (ENNReal.ofReal (M m))
      rw [ENNReal.toReal_ofNat, he_am, ENNReal.rpow_two, ENNReal.rpow_two] at hcheb
      have hdiv : muIcc (E m) ≤ ENNReal.ofReal (a m) ^ 2 / ENNReal.ofReal (M m) ^ 2 := by
        refine (measure_mono hsub).trans ((ENNReal.le_div_iff_mul_le
          (Or.inl (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hM_pos).ne'))
          (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mpr ?_)
        rw [mul_comm]; exact hcheb
      refine hdiv.trans ?_
      rw [← ENNReal.ofReal_pow (ha_nn m), ← ENNReal.ofReal_pow hM_pos.le,
        ← ENNReal.ofReal_div_of_pos (pow_pos hM_pos 2), ← div_pow]
      have hrat : (a m / M m) ^ 2 ≤ (1 / 4 : ℝ) ^ (m + 1) := by
        have h1 : a m / M m ≤ (1 / 2 : ℝ) ^ (m + 1) := by
          rw [div_le_iff₀ hM_pos]
          calc a m = (1 / 2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * a m) := by
                rw [← mul_assoc, ← mul_pow]; norm_num
            _ ≤ (1 / 2 : ℝ) ^ (m + 1) * M m := mul_le_mul_of_nonneg_left (hM_ge m) (by positivity)
        refine (pow_le_pow_left₀ (div_nonneg (ha_nn m) hM_pos.le) h1 2).trans_eq ?_
        rw [← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num
      refine (ENNReal.ofReal_le_ofReal hrat).trans_eq ?_
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat, ← one_div]
  let Sinf : Set ℝ := ⋂ m : ℕ, E m
  have hSinf_null : muIcc Sinf = 0 := by
    have htend : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ≥0∞) ^ (m + 1)) atTop (nhds 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1 / 4 : ℝ≥0∞) < 1)).comp
        (tendsto_add_atTop_nat 1)
    have hle0 : muIcc Sinf ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall fun m ↦
        (measure_mono (μ := muIcc) (Set.iInter_subset E m)).trans (hE_le m))
    exact le_antisymm hle0 (by simp)
  let A0 : Set ℝ := {t ∈ Icc (-1 : ℝ) 1 | |g₀ t| ≤ 2 * M 0}
  let A : ℕ → Set ℝ := fun m ↦ {t ∈ Icc (-1 : ℝ) 1 | 2 * M m < |g₀ t| ∧ |g₀ t| ≤ 2 * M (m + 1)}
  have hA0_meas : MeasurableSet A0 :=
    measurableSet_Icc.inter (measurableSet_le hg₀_abs measurable_const)
  have hA_meas (m : ℕ) : MeasurableSet (A m) := measurableSet_Icc.inter
    ((measurableSet_lt measurable_const hg₀_abs).inter (measurableSet_le hg₀_abs measurable_const))
  have hae_cover : ∀ᵐ t ∂muIcc, t ∈ A0 ∪ ⋃ m : ℕ, A m := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      compl_mem_ae_iff.mpr hSinf_null] with t htIcc htS
    have hex : ∃ m : ℕ, |g₀ t| ≤ 2 * M m := by
      by_contra hnone; push Not at hnone; exact htS (mem_iInter.mpr fun m ↦ ⟨htIcc, hnone m⟩)
    classical
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hm0 | hmpos
    · have hspec := Nat.find_spec hex; rw [hm0] at hspec; exact Or.inl ⟨htIcc, hspec⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
      have hspec := Nat.find_spec hex; rw [hm] at hspec
      refine Or.inr (mem_iUnion.mpr ⟨m, htIcc,
        lt_of_not_ge (Nat.find_min hex (by rw [hm]; exact Nat.lt_succ_self m)), hspec⟩)
  let F : ℝ → ℝ≥0∞ := fun t ↦ ‖g₀ t‖ₑ ^ r
  have hF_meas : Measurable F := hg₀_meas.eNorm.pow_const r
  have hlint_cover : ∫⁻ t, F t ∂muIcc ≤
      (∫⁻ t, A0.indicator F t ∂muIcc) + ∑' m : ℕ, ∫⁻ t, (A m).indicator F t ∂muIcc := by
    have h2 : ∀ t, (A0 ∪ ⋃ m : ℕ, A m).indicator F t ≤
        A0.indicator F t + ∑' m : ℕ, (A m).indicator F t := fun t ↦ by
      by_cases h0 : t ∈ A0
      · simp [h0]
      · by_cases hu : t ∈ ⋃ m : ℕ, A m
        · obtain ⟨m, hm⟩ := mem_iUnion.mp hu
          rw [indicator_of_mem (Or.inr hu), indicator_of_notMem h0, zero_add]
          calc F t = (A m).indicator F t := (indicator_of_mem hm F).symm
            _ ≤ ∑' k : ℕ, (A k).indicator F t := le_tsum (fun k ↦ (A k).indicator F t) m
        · simp [h0, hu]
    rw [lintegral_congr_ae (hae_cover.mono fun t ht ↦ (indicator_of_mem ht F).symm)]
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_add_left (hF_meas.indicator hA0_meas),
      lintegral_tsum fun m ↦ (hF_meas.indicator (hA_meas m)).aemeasurable]
  have hA0_int : ∫⁻ t, A0.indicator F t ∂muIcc ≤ ENNReal.ofReal (2 * (2 * M 0) ^ r) := by
    refine (lintegral_mono (g := A0.indicator fun _ ↦ ENNReal.ofReal ((2 * M 0) ^ r))
      fun t ↦ ?_).trans ?_
    · by_cases h : t ∈ A0
      · rw [indicator_of_mem h, indicator_of_mem h]
        have : ‖g₀ t‖ₑ ≤ ENNReal.ofReal (2 * M 0) := by
          simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal h.2
        rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (hM_nn 0)) hr0.le]
        exact ENNReal.rpow_le_rpow this hr0.le
      · simp [h]
    · rw [lintegral_indicator hA0_meas, setLIntegral_const, mul_comm,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact mul_le_mul_of_nonneg_right ((measure_mono (Set.subset_univ _)).trans_eq muIcc_univ)
        zero_le
  have hA_int (m : ℕ) : ∫⁻ t, (A m).indicator F t ∂muIcc ≤
      ENNReal.ofReal ((2 * M (m + 1)) ^ r * (1 / 4 : ℝ) ^ (m + 1)) := by
    refine (lintegral_mono (g := (A m).indicator fun _ ↦ ENNReal.ofReal ((2 * M (m + 1)) ^ r))
      fun t ↦ ?_).trans ?_
    · by_cases h : t ∈ A m
      · rw [indicator_of_mem h, indicator_of_mem h]
        have : ‖g₀ t‖ₑ ≤ ENNReal.ofReal (2 * M (m + 1)) := by
          simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal h.2.2
        rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (hM_nn (m + 1))) hr0.le]
        exact ENNReal.rpow_le_rpow this hr0.le
      · simp [h]
    · rw [lintegral_indicator (hA_meas m), setLIntegral_const]
      refine (mul_le_mul_of_nonneg_left
        ((measure_mono (μ := muIcc) (s := A m) (t := E m)
          fun _ ht ↦ ⟨ht.1, ht.2.1⟩).trans (hE_le m)) zero_le).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (by norm_num) (hM_nn (m + 1))) _),
        ENNReal.ofReal_pow (by norm_num)]
      simp
  set c : ℝ := (2 : ℝ) ^ (1 / (r - 1))
  have hc1 : 1 < c := Real.one_lt_rpow (by norm_num) (div_pos zero_lt_one (by linarith))
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hc_lt2 : c < 2 := by
    have : 1 / (r - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) this).trans_eq (Real.rpow_one 2)
  have hc_sub_pos : 0 < c - 1 := sub_pos.mpr hc1
  set K : ℝ := 512 * Real.sqrt 2 / (c - 1)
  have hK_pos : 0 < K := div_pos (by positivity) hc_sub_pos
  let G : ℕ → ℝ := fun m ↦ (1 / 4 : ℝ) ^ m * (B m) ^ r
  have hdyad_bd (N : ℕ) : ∑ j ∈ Finset.range N, (2 : ℝ) ^ ((r - 2) * (j : ℝ)) * (a j) ^ r ≤
      2 * max 1 ((2 : ℝ) ^ ((r - 2) - 1)) * S :=
    sum_range_dyadic_weight_le r (r - 2) hr0.le hsumm' N
  have hc_fac_nn : 0 ≤ 2 * (c / (c - 1)) ^ (r - 1) :=
    mul_nonneg zero_le_two (Real.rpow_nonneg (div_nonneg hc_pos.le hc_sub_pos.le) _)
  have hB_sum : Summable G := summable_of_sum_range_le
    (fun m ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hB_nn m) r)) fun N ↦
      (discrete_hardy_le hr2 ha_nn N).trans (mul_le_mul_of_nonneg_left (hdyad_bd N) hc_fac_nn)
  have hB_tsum : ∑' m : ℕ, G m ≤
      4 * (c / (c - 1)) ^ (r - 1) * max 1 ((2 : ℝ) ^ ((r - 2) - 1)) * S :=
    (hB_sum.tsum_le_of_sum_range_le fun N ↦ (discrete_hardy_le hr2 ha_nn N).trans
      (mul_le_mul_of_nonneg_left (hdyad_bd N) hc_fac_nn)).trans_eq (by ring)
  have hM_rpow (m : ℕ) : (2 * M m) ^ r ≤
      (4 * Real.sqrt 2) ^ r * L2 ^ r + (16 * Real.sqrt 2) ^ r * (B m) ^ r := by
    have hmax : 2 * M m ≤ 2 * max (2 * Real.sqrt 2 * L2) (8 * Real.sqrt 2 * B m) := by
      dsimp [M]; linarith [le_max_left (2 * Real.sqrt 2 * L2) (8 * Real.sqrt 2 * B m),
        le_max_right (2 * Real.sqrt 2 * L2) (8 * Real.sqrt 2 * B m)]
    refine (Real.rpow_le_rpow (by linarith [hM_nn m]) hmax hr0.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (le_max_iff.mpr (Or.inl (by positivity)))]
    rcases le_total (2 * Real.sqrt 2 * L2) (8 * Real.sqrt 2 * B m) with h | h
    · rw [max_eq_right h, Real.mul_rpow (by positivity) (hB_nn m), ← mul_assoc,
        ← Real.mul_rpow (by norm_num) (by positivity),
        show (2 : ℝ) * (8 * Real.sqrt 2) = 16 * Real.sqrt 2 by ring]
      exact le_add_of_nonneg_left
        (mul_nonneg (Real.rpow_nonneg (by positivity) r) (Real.rpow_nonneg hL2_nn r))
    · rw [max_eq_left h, Real.mul_rpow (by positivity) hL2_nn, ← mul_assoc,
        ← Real.mul_rpow (by norm_num) (by positivity),
        show (2 : ℝ) * (2 * Real.sqrt 2) = 4 * Real.sqrt 2 by ring]
      exact le_add_of_nonneg_right
        (mul_nonneg (Real.rpow_nonneg (by positivity) r) (Real.rpow_nonneg (hB_nn m) r))
  have hterm_bd (m : ℕ) : (2 * M (m + 1)) ^ r * (1 / 4 : ℝ) ^ (m + 1) ≤
      (4 * Real.sqrt 2) ^ r * L2 ^ r * (1 / 4 : ℝ) ^ (m + 1) +
        (16 * Real.sqrt 2) ^ r * G (m + 1) := by
    refine (mul_le_mul_of_nonneg_right (hM_rpow (m + 1)) (by positivity)).trans_eq ?_
    dsimp [G]; ring
  have hq4_sum : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hB_succ : Summable (fun m : ℕ ↦ G (m + 1)) := hB_sum.comp_injective Nat.succ_injective
  have hterm_sum : Summable (fun m : ℕ ↦ (2 * M (m + 1)) ^ r * (1 / 4 : ℝ) ^ (m + 1)) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.rpow_nonneg (by linarith [hM_nn (m + 1)]) _)
      (by positivity)) hterm_bd ((hq4_sum.mul_left _).add (hB_succ.mul_left _))
  have hreal_bd : 2 * (2 * M 0) ^ r + ∑' m : ℕ, (2 * M (m + 1)) ^ r * (1 / 4 : ℝ) ^ (m + 1) ≤
      K ^ r * (S + L2 ^ r) := by
    have htail : ∑' m : ℕ, (2 * M (m + 1)) ^ r * (1 / 4 : ℝ) ^ (m + 1) ≤
        (1 / 3) * (4 * Real.sqrt 2) ^ r * L2 ^ r + (16 * Real.sqrt 2) ^ r * ∑' m : ℕ, G m := by
      refine (hterm_sum.tsum_le_tsum hterm_bd
        ((hq4_sum.mul_left _).add (hB_succ.mul_left _))).trans ?_
      rw [(hq4_sum.mul_left _).tsum_add (hB_succ.mul_left _), tsum_mul_left, tsum_mul_left]
      have hq4_le : ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) ≤ 1 / 3 := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hdrop : ∑' m : ℕ, G (m + 1) ≤ ∑' m : ℕ, G m := by
        have := hB_sum.tsum_eq_zero_add
        have hG0 : 0 ≤ G 0 := by
          dsimp [G]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (hB_nn 0) r)
        linarith
      have h1 : (4 * Real.sqrt 2) ^ r * L2 ^ r * ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) ≤
          (1 / 3) * (4 * Real.sqrt 2) ^ r * L2 ^ r := by
        have hfac : 0 ≤ (4 * Real.sqrt 2) ^ r * L2 ^ r :=
          mul_nonneg (Real.rpow_nonneg (by positivity) r) (Real.rpow_nonneg hL2_nn r)
        nlinarith [hq4_le]
      have h2 : (16 * Real.sqrt 2) ^ r * ∑' m : ℕ, G (m + 1) ≤
          (16 * Real.sqrt 2) ^ r * ∑' m : ℕ, G m :=
        mul_le_mul_of_nonneg_left hdrop (by positivity)
      linarith
    have h0_le : 2 * (2 * M 0) ^ r ≤
        2 * (4 * Real.sqrt 2) ^ r * L2 ^ r + 2 * (16 * Real.sqrt 2) ^ r * ∑' m : ℕ, G m := by
      have hB0 : (B 0) ^ r ≤ ∑' m : ℕ, G m := by
        simpa [G] using hB_sum.le_tsum 0 fun k _ ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (hB_nn k) r)
      nlinarith [hM_rpow 0, Real.rpow_nonneg (by positivity : 0 ≤ 16 * Real.sqrt 2) r]
    have hL2_c : (7 / 3 : ℝ) * (4 * Real.sqrt 2) ^ r ≤ K ^ r := by
      have h34 : (7 / 3 : ℝ) ≤ (4 : ℝ) ^ r := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hr2.le
        norm_num at this; linarith
      have hc2 : 16 * Real.sqrt 2 ≤ K := by
        dsimp [K]; rw [le_div_iff₀ hc_sub_pos]; nlinarith [Real.sqrt_nonneg 2]
      calc (7 / 3 : ℝ) * (4 * Real.sqrt 2) ^ r ≤ (4 : ℝ) ^ r * (4 * Real.sqrt 2) ^ r :=
            mul_le_mul_of_nonneg_right h34 (by positivity)
        _ = (16 * Real.sqrt 2) ^ r := by rw [← Real.mul_rpow (by norm_num) (by positivity)]; ring_nf
        _ ≤ K ^ r := Real.rpow_le_rpow (by positivity) hc2 hr0.le
    have hS_c : 3 * (16 * Real.sqrt 2) ^ r *
        (4 * (c / (c - 1)) ^ (r - 1) * max 1 ((2 : ℝ) ^ ((r - 2) - 1))) ≤ K ^ r := by
      have h12 : (12 : ℝ) ≤ (4 : ℝ) ^ r := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hr2.le
        norm_num at this; linarith
      have hmax : max 1 ((2 : ℝ) ^ ((r - 2) - 1)) ≤ (2 : ℝ) ^ r :=
        max_le (Real.one_le_rpow (by norm_num) hr0.le)
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
      have hfrac : (c / (c - 1)) ^ (r - 1) ≤ (2 / (c - 1)) ^ r := by
        have h2c : 1 ≤ 2 / (c - 1) := by rw [one_le_div hc_sub_pos]; linarith
        exact (Real.rpow_le_rpow (div_nonneg hc_pos.le hc_sub_pos.le)
          (div_le_div_of_nonneg_right hc_lt2.le hc_sub_pos.le) (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le h2c (by linarith))
      have hK_ge : 256 * Real.sqrt 2 / (c - 1) ≤ K :=
        div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 2]) hc_sub_pos.le
      calc 3 * (16 * Real.sqrt 2) ^ r *
            (4 * (c / (c - 1)) ^ (r - 1) * max 1 ((2 : ℝ) ^ ((r - 2) - 1)))
          ≤ (4 : ℝ) ^ r * (16 * Real.sqrt 2) ^ r * (2 / (c - 1)) ^ r * (2 : ℝ) ^ r := by
            rw [show 3 * (16 * Real.sqrt 2) ^ r *
                (4 * (c / (c - 1)) ^ (r - 1) * max 1 ((2 : ℝ) ^ ((r - 2) - 1))) =
              12 * (16 * Real.sqrt 2) ^ r * (c / (c - 1)) ^ (r - 1) *
                max 1 ((2 : ℝ) ^ ((r - 2) - 1)) by ring]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h12 (by positivity)) hfrac
              (Real.rpow_nonneg (div_nonneg hc_pos.le hc_sub_pos.le) _) (by positivity)) hmax
              (by positivity) (by positivity)
        _ = (256 * Real.sqrt 2 / (c - 1)) ^ r := by
            rw [← Real.mul_rpow (by norm_num) (by positivity),
              ← Real.mul_rpow (by positivity) (div_nonneg zero_le_two hc_sub_pos.le),
              ← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
        _ ≤ K ^ r := Real.rpow_le_rpow (div_nonneg (by positivity) hc_sub_pos.le) hK_ge hr0.le
    calc 2 * (2 * M 0) ^ r + ∑' m : ℕ, (2 * M (m + 1)) ^ r * (1 / 4 : ℝ) ^ (m + 1)
        ≤ (7 / 3 : ℝ) * (4 * Real.sqrt 2) ^ r * L2 ^ r +
            3 * (16 * Real.sqrt 2) ^ r * ∑' m : ℕ, G m := by linarith
      _ ≤ K ^ r * L2 ^ r + K ^ r * S :=
          add_le_add (mul_le_mul_of_nonneg_right hL2_c (by positivity))
            ((mul_le_mul_of_nonneg_left hB_tsum (by positivity)).trans
              (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hS_c hS_nn))
      _ = K ^ r * (S + L2 ^ r) := by ring
  have hlint_bd : ∫⁻ t, F t ∂muIcc ≤ ENNReal.ofReal (K ^ r * (S + L2 ^ r)) := by
    refine hlint_cover.trans ((add_le_add hA0_int (tsum_le_tsum hA_int)).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg
        (Real.rpow_nonneg (mul_nonneg (by norm_num) (hM_nn (m + 1))) _) (by positivity)) hterm_sum,
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (Real.rpow_nonneg
        (mul_nonneg (by norm_num) (hM_nn 0)) _)) (tsum_nonneg fun m ↦ mul_nonneg
        (Real.rpow_nonneg (mul_nonneg (by norm_num) (hM_nn (m + 1))) _) (by positivity))]
    exact ENNReal.ofReal_le_ofReal hreal_bd
  have he_le : eLpNorm g q muIcc ≤ ENNReal.ofReal (K * (S + L2 ^ r) ^ (1 / r)) := by
    rw [eLpNorm_congr_ae hgg₀,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hg₀_meas.aestronglyMeasurable]
    change (∫⁻ t, F t ∂muIcc) ^ (1 / r) ≤ ENNReal.ofReal (K * (S + L2 ^ r) ^ (1 / r))
    have hbase_nn : 0 ≤ K ^ r * (S + L2 ^ r) :=
      mul_nonneg (Real.rpow_nonneg hK_pos.le r) (add_nonneg hS_nn (Real.rpow_nonneg hL2_nn r))
    refine (ENNReal.rpow_le_rpow hlint_bd (div_nonneg zero_le_one hr0.le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hbase_nn (div_nonneg zero_le_one hr0.le),
      Real.mul_rpow (Real.rpow_nonneg hK_pos.le r) (add_nonneg hS_nn (Real.rpow_nonneg hL2_nn r)),
      ← Real.rpow_mul hK_pos.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero hq0).mpr (he_le.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  have hrpow_sum : (S + L2 ^ r) ^ (1 / r) ≤ S ^ (1 / r) + L2 := by
    refine (Real.rpow_add_le_add_rpow hS_nn (by positivity) (by positivity)
      (by rw [div_le_one hr0]; linarith)).trans_eq ?_
    rw [← Real.rpow_mul hL2_nn, mul_one_div_cancel hr0.ne', Real.rpow_one]
  have hS_rew : (∑' k : ℕ, if k = 0 then (0 : ℝ) else
      (k : ℝ) ^ ((1 - 2 * (1 / r)) * r - 1) * (bestL2ApproxIcc g k) ^ r) = S := by
    simp only [hexp_eq]; rfl
  rw [hS_rew]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le).trans
    (by rw [ENNReal.toReal_ofReal (mul_nonneg hK_pos.le (Real.rpow_nonneg (add_nonneg hS_nn
      (by positivity)) _))]; exact mul_le_mul_of_nonneg_left hrpow_sum hK_pos.le)

/-- **Ditzian–Tikhonov / Ul'yanov inequality** (`Ditzian–Tikhonov 2005`, Theorem 11.1):
if $g \in L^2([-1, 1])$ and the weighted $\ell^q$ series of best $L^2([-1, 1])$ polynomial
approximation errors $\mathbb{E}_k(g)_2$ converges for $2 < q \le \infty$, then
$g \in L^q([-1, 1])$ and $\|g\|_{L^q([-1, 1])}$ is bounded by `ulyanovConst q` times the sum
of the weighted approximation series and $\|g\|_{L^2([-1, 1])}$. -/
theorem memLp_and_eLpNorm_le_of_bestL2ApproxIcc_summable {q : ℝ≥0∞} (hq : 2 < q) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Icc (-1 : ℝ) 1)))
    (hsumm : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
      (k : ℝ) ^ ((1 - 2 * (if q = ⊤ then (0 : ℝ) else 1 / q.toReal)) * ulyanovExp q - 1) *
        (bestL2ApproxIcc g k) ^ ulyanovExp q)) :
    MemLp g q (volume.restrict (Icc (-1 : ℝ) 1)) ∧
      ENNReal.toReal (eLpNorm g q (volume.restrict (Icc (-1 : ℝ) 1))) ≤
        ulyanovConst q *
          ((∑' k : ℕ, if k = 0 then (0 : ℝ) else
            (k : ℝ) ^ ((1 - 2 * (if q = ⊤ then (0 : ℝ) else 1 / q.toReal)) * ulyanovExp q - 1) *
              (bestL2ApproxIcc g k) ^ ulyanovExp q) ^ (1 / ulyanovExp q) +
            ENNReal.toReal (eLpNorm g 2 (volume.restrict (Icc (-1 : ℝ) 1)))) := by
  by_cases htop : q = ⊤
  · subst htop
    simpa only [ulyanovConst_def, ulyanovExp_top, ↓reduceIte] using
      ulyanov_top_case hg (by simpa using hsumm)
  · simpa [ulyanovConst_def, htop, hq, ulyanovExp_of_ne_top htop] using
      ulyanov_finite_case hq htop hg (by simpa [htop] using hsumm)

end Ulyanov

end Approximation
